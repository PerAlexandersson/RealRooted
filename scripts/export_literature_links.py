#!/usr/bin/env python3
"""Export source-recorded citations as Literature Links 1.x annotations.

This is a source-only correspondence exporter, not a mathematical equivalence
checker. Catalog references and attached declaration docstrings give relatedMatch
links. Module-wide references do not imply links to every declaration.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
from urllib.parse import quote, unquote

sys.dont_write_bytecode = True

from challenge_catalog import (
    CatalogError, SourceDeclaration, extract_citations, load_catalog,
    load_symcat_snapshots, source_declarations, strip_comments_and_strings,
    validate_sources,
)

REPOSITORY = "https://github.com/PerAlexandersson/RealRooted"
PROVENANCE = "org.realrooted.citations"
INPUT_PATHS = ("RealRooted", "website/symcat")
ARXIV_RE = re.compile(
    r"(?:arxiv\s*:\s*|(?:https?://)?(?:www\.)?arxiv\.org/(?:abs|pdf|html)/)"
    r"(?P<id>(?:[a-z-]+(?:\.[A-Z]{2})?/\d{7}|\d{4}\.\d{4,5}))"
    r"(?P<version>v\d+)?", re.I,
)
DOI_RE = re.compile(
    r"(?:https?://(?:dx\.)?doi\.org/|\bdoi\s*:\s*)"
    r"(?P<id>10\.\d{4,9}/[^\s<>\"{}]+)", re.I,
)


@dataclass(frozen=True)
class Reference:
    paper: str
    version: str | None = None
    locator: str | None = None


@dataclass
class Paper:
    key: str
    uri: str
    citation: dict[str, Any] | None = None
    arxiv: str | None = None


def encoded_identifier(value: str) -> str:
    """Keep identifier slashes while encoding URI delimiters and whitespace."""
    return quote(unquote(value), safe="/():;.-_~")


def direct_identifiers(text: str) -> list[tuple[str, str, str | None]]:
    """Read explicit DOI/arXiv identifiers, never bare numbers or guessed titles."""
    result = []
    for match in ARXIV_RE.finditer(text):
        result.append(("arxiv", match["id"].lower(), match["version"]))
    for match in DOI_RE.finditer(text):
        value = unquote(match["id"]).rstrip(".,;")
        # Markdown link punctuation and sentence-final parentheses are not DOI bytes.
        while value.endswith(")") and value.count(")") > value.count("("):
            value = value[:-1]
        if value:
            result.append(("doi", value.lower(), None))
    return list(dict.fromkeys(result))


class Bibliography:
    def __init__(self, entries: dict[str, Any]) -> None:
        self.papers: dict[str, Paper] = {}
        self.aliases: dict[tuple[str, str], str] = {}
        self.entries = entries
        self.keys: dict[str, Reference] = {}
        for key, entry in sorted(entries.items()):
            csl = entry["csl"]
            identifiers = direct_identifiers(entry["bibtex"] + "\n" + csl.get("URL", ""))
            if csl.get("DOI"):
                identifiers.insert(0, ("doi", csl["DOI"].lower(), None))
            # Some BibTeX entries record only eprint = {number}.
            for match in re.finditer(r"\beprint\s*=\s*[{\"]([^}\"]+)[}\"]", entry["bibtex"], re.I):
                identifiers.extend(direct_identifiers("arXiv:" + match[1]))
            if not identifiers:
                continue
            chosen = next((x for x in identifiers if x[0] == "doi"), identifiers[0])
            kind, identifier, version = chosen
            canonical = self.aliases.get((kind, identifier), key)
            if canonical not in self.papers:
                uri = ("https://doi.org/" if kind == "doi" else "https://arxiv.org/abs/")
                citation = dict(csl, id=key)
                # The snapshot may have an empty CSL type (e.g. @misc). Do not
                # invent one: the identifier still supports the annotation.
                self.papers[canonical] = Paper(
                    canonical, uri + encoded_identifier(identifier),
                    citation if citation.get("type") else None,
                )
            for alias_kind, alias_id, _ in identifiers:
                self.aliases[(alias_kind, alias_id)] = canonical
                if alias_kind == "arxiv":
                    self.papers[canonical].arxiv = alias_id
            self.keys[key] = Reference(canonical, version if kind == "arxiv" else None)

    def direct(self, kind: str, identifier: str, version: str | None) -> Reference:
        key = self.aliases.get((kind, identifier))
        if key is None:
            key = kind + "-" + identifier.replace("/", "-")
            uri = "https://arxiv.org/abs/" if kind == "arxiv" else "https://doi.org/"
            self.papers[key] = Paper(key, uri + encoded_identifier(identifier),
                                     arxiv=identifier if kind == "arxiv" else None)
            self.aliases[(kind, identifier)] = key
        # An arXiv revision must never be attached to a published DOI edition.
        if kind == "arxiv" and version and not self.papers[key].uri.startswith("https://arxiv.org/"):
            key = "arxiv-" + identifier.replace("/", "-")
            self.papers.setdefault(key, Paper(key, "https://arxiv.org/abs/" + identifier,
                                              arxiv=identifier))
        return Reference(key, version)

    def references(self, text: str, skipped: set[str]) -> list[Reference]:
        result = []
        for citation in extract_citations(text):
            ref = self.keys.get(citation.key)
            if ref is None:
                reason = "no DOI/arXiv identifier" if citation.key in self.entries else "unknown bibliography key"
                skipped.add(f"{citation.key}: {reason}")
            else:
                result.append(Reference(ref.paper, ref.version, citation.at))
        identifiers = direct_identifiers(text)
        for kind, identifier, version in identifiers:
            result.append(self.direct(kind, identifier, version))
        # Only attribute prose locators to a paper when its identity is unambiguous.
        if len(set(identifiers)) == 1:
            locators = re.findall(
                r"\b(?:Theorem|Thm\.|Lemma|Corollary|Proposition|Section|Sec\.|Chapter)"
                r"\s+\d+(?:\.\d+)*(?:\([a-z0-9]+\))?", text, re.I,
            )
            if locators:
                base = result[-1]
                result[-1:] = [Reference(base.paper, base.version, loc) for loc in locators]
        return sorted(set(result), key=lambda r: (r.paper, r.version or "", r.locator or ""))


def doc_comments(text: str) -> list[tuple[int, int, str, str]]:
    """Find real doc comments with spans, respecting strings and nested comments."""
    result = []
    cursor = 0
    while cursor < len(text):
        if text.startswith("--", cursor):
            end = text.find("\n", cursor)
            cursor = len(text) if end < 0 else end + 1
        elif text[cursor] == '"':
            cursor += 1
            while cursor < len(text):
                if text[cursor] == "\\":
                    cursor += 2
                elif text[cursor] == '"':
                    cursor += 1
                    break
                else:
                    cursor += 1
        elif text.startswith("/-", cursor):
            start = cursor
            marker = text[cursor:cursor + 3]
            depth = 1
            cursor += 2
            while cursor < len(text) and depth:
                if text.startswith("/-", cursor):
                    depth += 1
                    cursor += 2
                elif text.startswith("-/", cursor):
                    depth -= 1
                    cursor += 2
                else:
                    cursor += 1
            if depth:
                raise CatalogError("unterminated block comment")
            if marker in {"/--", "/-!"}:
                result.append((start, cursor, marker, text[start + 3:cursor - 2]))
        else:
            cursor += 1
    return result


def attached_docs(text: str, declarations: dict[str, SourceDeclaration]) -> dict[str, str]:
    """Attach only /-- comments followed by whitespace, comments and attributes."""
    comments = doc_comments(text)
    clean_lines = strip_comments_and_strings(text).splitlines(keepends=True)
    offsets = [0]
    for line in text.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    result = {}
    for declaration in declarations.values():
        line = clean_lines[declaration.source_line - 1]
        start = offsets[declaration.source_line - 1] + len(line) - len(line.lstrip())
        previous = next((c for c in reversed(comments) if c[1] <= start), None)
        if previous is None or previous[2] != "/--":
            continue
        gap = strip_comments_and_strings(text[previous[1]:start])
        gap = re.sub(r"@\[[^\]]*\]", "", gap, flags=re.S)
        if not gap.strip():
            result[declaration.name] = previous[3]
    return result


def source_paths(root: Path) -> list[Path]:
    """Use exactly the tracked Lean input set, as the catalog source guard does."""
    result = subprocess.run(["git", "ls-files", "-z", "--", "RealRooted"],
                            cwd=root, capture_output=True, check=True)
    return sorted(root / p.decode() for p in result.stdout.split(b"\0") if p.endswith(b".lean"))


def source_revision(root: Path) -> str:
    """Pin a stable source commit, avoiding an export/HEAD self-reference cycle."""
    shallow = subprocess.run(["git", "rev-parse", "--is-shallow-repository"],
                             cwd=root, capture_output=True, text=True, check=True)
    if shallow.stdout.strip() == "true":
        raise CatalogError("source pin requires full Git history (CI checkout: fetch-depth: 0)")
    result = subprocess.run(["git", "log", "-1", "--format=%H", "--", *INPUT_PATHS],
                            cwd=root, capture_output=True, text=True, check=True)
    revision = result.stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise CatalogError("cannot determine full source commit")
    dirty = subprocess.run(["git", "diff", "--quiet", revision, "--", *INPUT_PATHS], cwd=root)
    untracked = subprocess.run(["git", "ls-files", "--others", "--exclude-standard", "--", *INPUT_PATHS],
                               cwd=root, capture_output=True, text=True, check=True)
    if dirty.returncode != 0 or untracked.stdout.strip():
        raise CatalogError("citation inputs differ from their source commit; commit source changes first")
    return revision


def render_export(root: Path, revision: str) -> tuple[dict[str, str], dict[str, Any]]:
    """Render deterministic files plus a report; perform no writes or network I/O."""
    pages = load_catalog(root)
    resolved = validate_sources(root, pages)
    labels, entries = load_symcat_snapshots(root)
    bibliography = Bibliography(entries)
    skipped: set[str] = set()
    # One annotation per work/version/locator/declaration; combine evidence paths.
    links: dict[tuple[Reference, str, str], set[str]] = defaultdict(set)
    symcat: dict[str, set[str]] = defaultdict(set)
    for page in pages:
        references = []
        # Keep located inline citations even when the bibliography list names the
        # same key without a locator (CatalogPage.citations collapses by key).
        for citation in page.references:
            ref = bibliography.keys.get(citation.key)
            if ref is None:
                skipped.add(f"{citation.key}: no DOI/arXiv identifier")
            else:
                references.append(Reference(ref.paper, ref.version, citation.at))
        references.extend(bibliography.references(page.content, skipped))
        for item in page.items:
            declaration = resolved[item.name]
            for ref in set(references):
                links[(ref, item.name, declaration.source_path)].add(page.source_path)
            for label in (item.symcat,) if item.symcat else ():
                if label not in labels:
                    raise CatalogError(f"unknown SymCat label {label}")
                symcat[item.name].add("https://www.symmetricfunctions.com/" + labels[label])
        if not references:
            skipped.add(f"{page.source_path}: no resolvable paper citation")

    declaration_docs = 0
    module_only = []
    for path in source_paths(root):
        text = path.read_text(encoding="utf-8")
        declarations = source_declarations(root, path, include_source=False)
        docs = attached_docs(text, declarations)
        for name, doc in docs.items():
            refs = bibliography.references(doc, skipped)
            if refs:
                declaration_docs += 1
            for ref in refs:
                owner = declarations[name].source_path
                links[(ref, name, owner)].add(f"{owner}:{declarations[name].source_line} docstring")
        relative = path.relative_to(root).as_posix()
        for _, _, marker, doc in doc_comments(text):
            if marker == "/-!" and "realrooted-catalog" not in doc and (
                direct_identifiers(doc) or extract_citations(doc)
            ):
                module_only.append(relative)
                break

    grouped: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for (ref, name, owner), evidence in sorted(
        links.items(), key=lambda pair: (pair[0][0].paper, pair[0][0].version or "",
                                        pair[0][0].locator or "", pair[0][1], pair[0][2]),
    ):
        paper = bibliography.papers[ref.paper]
        # DOI/arXiv identifiers name the publication, not a particular PDF/HTML
        # rendition. Generic locations retain repository-recorded locators verbatim.
        subject: dict[str, Any] = {"type": "generic", "uri": paper.uri}
        if paper.citation:
            subject["citation"] = paper.citation
        if paper.arxiv:
            subject["identifiers"] = {"arxiv": paper.arxiv}
        if ref.version:
            subject["version"] = ref.version
        if ref.locator:
            subject["location"] = {"locator": ref.locator}
        provenance: dict[str, Any] = {"evidence": sorted(evidence)}
        if name in symcat:
            provenance["symcat"] = sorted(symcat[name])
        grouped[paper.key].append({
            "subject": [subject],
            "object": [{"location": {"declaration": name,
                                       "module": owner.removesuffix(".lean").replace("/", ".")}}],
            "relation": "relatedMatch",
            "note": "Source-recorded citation; correspondence has not been reviewed for equivalence.",
            "extensions": {PROVENANCE: provenance},
        })
    defaults = {"object": {"type": "lean", "uri": REPOSITORY, "version": revision}}
    files = {"_defaults.json": json.dumps(defaults, ensure_ascii=False, indent=2) + "\n"}
    for key, annotations in sorted(grouped.items()):
        filename = re.sub(r"[^A-Za-z0-9_.-]", "-", key) + ".jsonl"
        if filename in files:
            raise CatalogError(f"duplicate export filename {filename}")
        files[filename] = "".join(json.dumps(a, ensure_ascii=False, sort_keys=True) + "\n"
                                  for a in annotations)
    stats = {
        "revision": revision, "catalog_pages": len(pages),
        "catalog_declarations": len(resolved), "cited_declaration_docstrings": declaration_docs,
        "papers": len(grouped), "annotations": sum(map(len, grouped.values())),
        "relations": dict(Counter(a["relation"] for rows in grouped.values() for a in rows)),
        "skipped": sorted(skipped), "module_references_not_expanded": sorted(set(module_only)),
        "papers_used": sorted(grouped),
        "citation_metadata_omitted": sorted(
            key for key in grouped
            if key in entries and not entries[key]["csl"].get("type")
        ),
    }
    return files, stats


def synchronize(output: Path, files: dict[str, str], *, check: bool) -> list[str]:
    """Check all generated files, or update them and remove obsolete annotations."""
    if any(path.is_symlink() for path in (output, *output.parents)):
        raise CatalogError(f"refusing output through a symlink: {output}")
    existing = set()
    if output.exists():
        for path in output.rglob("*"):
            if path.is_symlink():
                raise CatalogError(f"refusing symlink in output: {path}")
            if path.is_file() and path.suffix.lower() in {".json", ".jsonl", ".ndjson"}:
                existing.add(path.relative_to(output).as_posix())
    stale = sorted(existing - files.keys())
    changed = sorted(name for name, content in files.items()
                     if not (output / name).is_file()
                     or (output / name).read_bytes() != content.encode("utf-8"))
    if not check:
        output.mkdir(parents=True, exist_ok=True)
        for name in stale:
            (output / name).unlink()
        for name in changed:
            (output / name).write_text(files[name], encoding="utf-8")
    return sorted(set(stale + changed))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, help="generated folder (default: REPO/literature-links)")
    parser.add_argument("--check", action="store_true", help="fail if generated annotations are stale")
    parser.add_argument("--report", type=Path, help="write detailed JSON coverage report outside the export")
    args = parser.parse_args(argv)
    root = args.repo_root.resolve()
    output = args.output or root / "literature-links"
    try:
        resolved_output = output.resolve()
        if resolved_output != root / "literature-links" and (
            resolved_output == root or resolved_output in root.parents
            or resolved_output.is_relative_to(root)
        ):
            raise CatalogError("custom output must be outside the repository and its ancestors")
        if args.report and args.report.resolve().is_relative_to(resolved_output):
            raise CatalogError("coverage report must be outside the annotation folder")
        files, stats = render_export(root, source_revision(root))
        differences = synchronize(output, files, check=args.check)
        if args.report:
            args.report.write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        if args.check and differences:
            print("stale literature-links files: " + ", ".join(differences), file=sys.stderr)
            return 1
        action = "checked" if args.check else "wrote"
        print(f"ok: {action} {stats['annotations']} annotations for {stats['papers']} papers; "
              f"relations={stats['relations']}; source={stats['revision']}")
        print(f"coverage: {len(stats['skipped'])} skipped keys/pages; "
              f"{len(stats['module_references_not_expanded'])} module-only reference blocks not expanded")
        return 0
    except (CatalogError, OSError, subprocess.CalledProcessError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
