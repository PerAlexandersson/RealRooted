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
    refine (degreeLT.basis ℝ (n + 1)).ext fun j => ?_
    have hb : complexifyBounded n (degreeLT.basis ℝ (n + 1) j) = degreeLT.basis ℂ (n + 1) j :=
      Subtype.ext (by
        simp only [complexifyBounded_val, degreeLT.basis_val]
        change (X ^ (j : ℕ) : ℝ[X]).map Complex.ofRealHom = X ^ (j : ℕ)
        simp)
    simp [complexOperator, hb]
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

/-- Admissibility of the complex extension at a complexified real input of degree at most `n`
is the zero-or-rooted condition for the real output (`t:main`). -/
theorem admissible_extend_complexOperator_iff (n : ℕ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (J : Set ℝ)
    (p : ℝ[X]) (hdeg : p.natDegree ≤ n) :
    Admissible J (extend n (complexOperator n T) (complexify p)) ↔
      T p = 0 ∨ IsRealRootedIn J (T p) := by
  rw [extend_complexOperator n T p hdeg, admissible_complexify_iff]

/-- A real operator maps `I`-rooted inputs of degree at most `n` to zero or to `J`-rooted
outputs once its complex extension preserves admissibility through degree `n`
(`thm:interval`, `thm:ray`). -/
theorem mapsRealRootedIn_of_complexOperator (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (I J : Set ℝ)
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → Admissible I p →
      Admissible J (extend n (complexOperator n T) p)) :
    MapsRealRootedIn T n I J := fun p hpd hp =>
  (admissible_extend_complexOperator_iff n T J p hpd).mp (h _ (natDegree_map_le.trans hpd)
    ((admissible_complexify_iff I p).mpr (Or.inr hp)))

/-- The real exact-degree implication follows, for the complexified operator, from any
sufficiency direction of the complex theorem, with no real-rank or column-positivity
assumption (`t:main`, `thm:interval`). -/
theorem real_exact_degree_of_complex (n : ℕ) (J : Set ℝ) (T : ℝ[X] →ₗ[ℝ] ℝ[X])
    (hcx : PassesTests n J (extend n (complexOperator n T)) →
      PreservesExactDegree n J (complexOperator n T))
    (htest : PassesRealTests n J T)
    (p : ℝ[X]) (hrooted : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hmonic : p.Monic)
    (hdeg : p.natDegree = n) : T p = 0 ∨ IsRealRootedIn J (T p) := by
  have hCtests : PassesTests n J (extend n (complexOperator n T)) := by
    intro i j m hsum t ht
    convert (admissible_extend_complexOperator_iff n T J _ (by rw [test_natDegree, hsum])).mpr
      (htest i j m hsum t ht)
    simp [complexify]
  let p' : degreeLT ℝ (n + 1) := ⟨p, mem_degreeLT.2 (degree_le_natDegree.trans_lt
    (by rw [hdeg]; norm_cast; lia))⟩
  have h := hcx hCtests (complexifyBounded n p') (hmonic.map _) ((natDegree_map _).trans hdeg)
    (((admissible_complexify_iff _ _).mpr (Or.inr hrooted)).resolve_left
      (by simpa [complexify] using hmonic.ne_zero))
  exact (admissible_complexify_iff J (T p)).mp (complexOperator_apply n T p' ▸ h)

/-- The real exact-degree implication follows from the complex theorem
without a real-rank or column-positivity assumption (`t:main`). -/
theorem real_exact_degree_of_tests (n : ℕ) (J : Set ℝ) (hJ : IsCompact J)
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (htest : PassesRealTests n J T)
    (p : ℝ[X]) (hrooted : IsRealRootedIn (Icc (0 : ℝ) 1) p) (hmonic : p.Monic)
    (hdeg : p.natDegree = n) : T p = 0 ∨ IsRealRootedIn J (T p) :=
  real_exact_degree_of_complex n J T (preservesExactDegree_of_tests n J hJ _) htest p hrooted
    hmonic hdeg

/-- The `MapsRealRootedIn` criterion follows from the exact-degree implication in every
degree: the tests through `n` are necessary, and arbitrary nonzero input scalars are
removed (`t:main`, `thm:interval`). -/
theorem mapsRealRootedIn_iff_tests_of_exact (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (J : Set ℝ)
    (hexact : ∀ k, PassesRealTests k J T → ∀ p : ℝ[X], IsRealRootedIn (Icc (0 : ℝ) 1) p →
      p.Monic → p.natDegree = k → T p = 0 ∨ IsRealRootedIn J (T p)) :
    MapsRealRootedIn T n (Icc 0 1) J ↔
      ∀ (i j m : ℕ), i + j + m ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
        let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) := by
  refine ⟨fun h i j m hsum t ht => h _ (by rw [test_natDegree]; exact hsum)
    (real_test_rooted i j m t ht), fun h p _ hrooted => ?_⟩
  obtain ⟨u, hlen, hu, heq⟩ := exists_input_scaled _ p hrooted
  have hout := hexact u.length (fun i j m hsum t ht => h i j m (by lia) t ht) (input u)
    (input_rooted _ u hu) (input_monic u) (input_natDegree u)
  rw [heq, map_smul, smul_eq_C_mul]
  exact hout.imp (fun h0 => by simp [h0])
    fun hr => hr.C_mul (leadingCoeff_ne_zero.mpr hrooted.ne_zero)

/-- The public real-linear criterion in the exact requested
`MapsRealRootedIn` shape (`t:main`, Alexandersson–Brändén–Shapiro Problem 1.1). -/
theorem mapsRealRootedIn_iff_tests (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ)
    (J : Set ℝ) (hJ : IsCompact J) :
    MapsRealRootedIn T n (Icc 0 1) J ↔
      ∀ (i j m : ℕ), i + j + m ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
        let p := X ^ i * (X - 1) ^ j * (X - C t) ^ m
        T p = 0 ∨ IsRealRootedIn J (T p) :=
  mapsRealRootedIn_iff_tests_of_exact T n J fun k => real_exact_degree_of_tests k J hJ T

end

end

end RealRooted.IntervalPreservers
