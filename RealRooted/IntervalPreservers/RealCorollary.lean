module

public import RealRooted.IntervalPreservers.Main

/-!
# The real-linear interval-preserver criterion

We complexify a real operator on each finite input degree and combine
`t:main` through degree `n`. This is the `MapsRealRootedIn` interface of
Alexandersson–Brändén–Shapiro Problem 1.1; the zero-output alternative stays explicit.
-/

open Polynomial Set RealRooted

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The complex-linear extension of a real operator on bounded inputs
(`t:main`, real specialization). -/
def complexOperator (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    degreeLT ℂ (n + 1) →ₗ[ℂ] ℂ[X] :=
  (degreeLT.basis ℂ (n + 1)).constr ℂ (fun j => complexify (T (X ^ (j : ℕ))))

/-- Complexification commutes with the bounded operator on real inputs
(`t:main`, real specialization). -/
theorem complexOperator_apply (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (p : degreeLT ℝ (n + 1)) :
    complexOperator n T (complexifyBounded n p) = complexify (T p.val) := by
  have hmaps : ((complexOperator n T).restrictScalars ℝ).comp (complexifyBounded n) =
      complexify.comp (T.comp (degreeLT ℝ (n + 1)).subtype) := by
    apply (degreeLT.basis ℝ (n + 1)).ext
    intro j
    have hb : complexifyBounded n (degreeLT.basis ℝ (n + 1) j) =
        degreeLT.basis ℂ (n + 1) j := by
      apply Subtype.ext
      simp only [complexifyBounded_val, degreeLT.basis_val]
      change (X ^ (j : ℕ) : ℝ[X]).map Complex.ofRealHom = X ^ (j : ℕ)
      simp
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hb,
      complexOperator, Module.Basis.constr_basis, Submodule.subtype_apply,
      degreeLT.basis_val]
  exact LinearMap.congr_fun hmaps p

/-- The full truncation extension has the expected value on every real
input of degree at most `n` (`t:main`, real specialization). -/
theorem extend_complexOperator (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (p : ℝ[X])
    (hdeg : p.natDegree ≤ n) :
    extend n (complexOperator n T) (complexify p) = complexify (T p) := by
  let p' : degreeLT ℝ (n + 1) := ⟨p, by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)⟩
  have heq : complexify p = (complexifyBounded n p').val := rfl
  rw [heq, extend_coe, complexOperator_apply]

/-- The real exact-degree implication follows from the complex theorem
without a real-rank or column-positivity assumption (`t:main`). -/
theorem real_exact_degree_of_tests (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (htest : PassesRealTests n J T)
    (p : ℝ[X]) (hrooted : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hmonic : p.Monic)
    (hdeg : p.natDegree = n) : T p = 0 ∨ IsRealRootedIn J (T p) := by
  have hCtests : PassesTests n J (extend n (complexOperator n T)) := by
    intro i j m hsum t ht
    have hmap : complexify (X ^ i * (X - 1) ^ j * (X - C t) ^ m) =
        X ^ i * (X - 1) ^ j * (X - C (t : ℂ)) ^ m := by simp [complexify]
    rw [← hmap, extend_complexOperator n T _ (by rw [test_natDegree, hsum])]
    exact (admissible_complexify_iff J _).mpr (htest i j m hsum t ht)
  have hpres := preservesExactDegree_of_tests n J hJ (complexOperator n T) hCtests
  let p' : degreeLT ℝ (n + 1) := ⟨p, by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by rw [hdeg]; norm_cast; lia)⟩
  have hCrooted := (admissible_complexify_iff _ _).mpr (Or.inr hrooted)
  have hCne : complexify p ≠ 0 := by simpa [complexify] using hmonic.ne_zero
  have h := hpres (complexifyBounded n p')
    (by change (p.map Complex.ofRealHom).Monic; exact hmonic.map _)
    (by change (p.map Complex.ofRealHom).natDegree = n; simpa using hdeg)
    (hCrooted.resolve_left hCne)
  rw [complexOperator_apply] at h
  exact (admissible_complexify_iff J (T p)).mp h

/-- The public real-linear criterion in the exact requested
`MapsRealRootedIn` shape (`t:main`, Alexandersson–Brändén–Shapiro Problem 1.1). -/
theorem mapsRealRootedIn_iff_tests (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ)
    (J : Set ℝ) (hJ : IsCompact J) :
    MapsRealRootedIn T n (Icc 0 1) J ↔
      ∀ (i j m : ℕ), i + j + m ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
        let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) := by
  constructor
  · intro h i j m hsum t ht
    apply h _ (by rw [test_natDegree]; exact hsum)
    have h0 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 0) (by simp)).pow i
    have h1 := (IsRealRootedIn.X_sub_C (S := Icc (0 : ℝ) 1) (r := 1) (by simp)).pow j
    simpa using (h0.mul h1).mul ((IsRealRootedIn.X_sub_C ht).pow m)
  · intro h p hp hrooted
    obtain ⟨u, hlen, hu, heq⟩ := exists_input_scaled _ p hrooted
    have htests : PassesRealTests u.length J T := by
      intro i j m hsum t ht
      exact h i j m (by lia) t ht
    have hout := real_exact_degree_of_tests u.length J hJ T htests (input u)
      (input_rooted _ u hu) (input_monic u) (input_natDegree u)
    rw [heq, map_smul]
    rcases hout with hzero | hr
    · left
      rw [hzero, smul_zero]
    · right
      rw [smul_eq_C_mul]
      exact hr.C_mul (leadingCoeff_ne_zero.mpr hrooted.ne_zero)

end

end

end RealRooted.IntervalPreservers
