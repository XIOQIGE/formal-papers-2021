module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.Basic

import PaperLib.Algebra.LinearRecurrence.BinetOperator
import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation

/-!
# Dominant Binet Expansions, Exponential Error Bounds, and Baker Lower Bounds

This module formalizes the asymptotic decomposition and Baker-type lower bounds in Section 3 of
Pethő (`arXiv:2111.11081`):

1. **Real dominant Binet expansion (`exists_real_dominant_binet_asymptotics`)**:
   For an integer linear recurrence $(a_n)$ with characteristic polynomial $A(X)$ having a unique
   simple dominant real root $\alpha$ ($|\alpha| > 1$) that is a root of the minimal polynomial of
   $(a_n)$, the dominant Binet coefficient $A_1 \in \mathbb{R}$ is nonzero and lies in
   $\mathbb{Q}(\alpha)$, and equations `\eqref{e:valoskorlat2}` and `\eqref{e:valoskorlat3}` hold
   for all sufficiently large $n$.
2. **Complex conjugate dominant Binet expansion (`exists_complex_dominant_binet_asymptotics`)**:
   For an integer linear recurrence $(b_n)$ with characteristic polynomial $B(X)$ having a simple
   conjugate dominant pair $(\beta, \bar{\beta})$ ($|\beta| > 1$) with $\beta$ a root of the
   minimal polynomial of $(b_n)$, the dominant Binet coefficients are
   $B_1 \in \mathbb{C} \setminus \{0\}$ (algebraic over $\mathbb{Q}$) and $B_2 = \bar{B}_1$, and
   `\eqref{e:komplexkorlat2}` holds for all sufficiently large $m$.
3. **Baker–Wüstholz lower bound on the oscillatory dominant term
   (`exists_baker_lower_bound_complex_pair`)**:
   When $\bar{\beta}/\beta$ is not a root of unity, equations `\eqref{e:komplexkorlat1}` and
   `\eqref{e:komplexkorlat3}` hold for all sufficiently large $m$.
4. **Non-vanishing of the 3-term dominant difference (`exists_dominant_three_term_ne_zero`)**:
   Via the Evertse–Schlickewei–Schmidt finiteness theorem for $S$-unit equations,
   $A_1 \alpha^n \neq B_1 \beta^m + \bar{B}_1 \bar{\beta}^m$ for all sufficiently large $n$ and all
   $m \ge 0$.

## Main declarations

* `Papers.arxiv_2111_11081.isRoot_minCharPoly_of_irreducible_of_ne_zero`
* `Papers.arxiv_2111_11081.exists_real_dominant_binet_asymptotics`
* `Papers.arxiv_2111_11081.exists_complex_dominant_binet_asymptotics`
* `Papers.arxiv_2111_11081.exists_baker_lower_bound_complex_pair`
* `Papers.arxiv_2111_11081.exists_dominant_three_term_ne_zero`

## Source correspondence

* `main.tex` (`arXiv:2111.11081`, Section 3):
  - Equations `\eqref{e:valoskorlat2}` and `\eqref{e:valoskorlat3}`:
    `exists_real_dominant_binet_asymptotics`
  - Equation `\eqref{e:komplexkorlat2}`: `exists_complex_dominant_binet_asymptotics`
  - Equations `\eqref{e:komplexkorlat1}` and `\eqref{e:komplexkorlat3}`:
    `exists_baker_lower_bound_complex_pair`
  - Non-vanishing of $A_1 \alpha^n - (B_1 \beta^m + B_2 \bar{\beta}^m)$ (`\Gamma \neq 0`):
    `exists_dominant_three_term_ne_zero`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology NumberField

namespace Papers.arxiv_2111_11081

/-! ### 1. Irreducibility Criterion for Minimal Characteristic Polynomials -/

/-- If `P : ℤ[X]` is monic and irreducible over `ℚ`, and a nonzero sequence `u : ℕ → ℤ` solves
`LinearRecurrence.ofMonic P`, then every complex root `z` of `P` is a root of the minimal
characteristic polynomial of `n ↦ (u n : ℚ)`. -/
theorem isRoot_minCharPoly_of_irreducible_of_ne_zero {P : ℤ[X]} (hP_monic : P.Monic)
    (hP_irred : Irreducible (P.map (algebraMap ℤ ℚ))) {u : ℕ → ℤ} (hu_ne : u ≠ 0)
    (hu_sol : (LinearRecurrence.ofMonic P).IsSolution u) {z : ℂ}
    (hz : (P.map (algebraMap ℤ ℂ)).IsRoot z) :
    ((LinearRecurrence.minCharPoly (fun n ↦ (u n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot z := by
  let uQ : ℕ → ℚ := fun n ↦ (u n : ℚ)
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hPQ_monic : PQ.Monic := hP_monic.map _
  have huQ_sol : (LinearRecurrence.ofMonic PQ).IsSolution uQ := by
    have hmap := hu_sol.map (algebraMap ℤ ℚ)
    have hrec : (LinearRecurrence.ofMonic P).map (algebraMap ℤ ℚ) =
        LinearRecurrence.ofMonic PQ := by
      rw [← LinearRecurrence.ofMonic_charPoly (R := ℚ) ((LinearRecurrence.ofMonic P).map _),
        LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hP_monic]
    rwa [hrec] at hmap
  have hdvd : LinearRecurrence.minCharPoly uQ ∣ PQ := by
    rw [← LinearRecurrence.charPoly_ofMonic hPQ_monic]
    exact (LinearRecurrence.minCharPoly_dvd_charPoly_iff _ _).mpr huQ_sol
  have hmin_monic : (LinearRecurrence.minCharPoly uQ).Monic :=
    LinearRecurrence.monic_minCharPoly huQ_sol.isCFinite
  have hmin_not_unit : ¬ IsUnit (LinearRecurrence.minCharPoly uQ) := by
    intro hunit
    have hone : LinearRecurrence.minCharPoly uQ = 1 :=
      eq_one_of_monic_natDegree_zero hmin_monic (natDegree_eq_zero_of_isUnit hunit)
    have h1_mem : (1 : ℚ[X]) ∈ LinearRecurrence.annihilatorIdeal uQ := by
      rw [← hone, ← LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [LinearRecurrence.mem_annihilatorIdeal_iff, map_one, one_apply_eq_self] at h1_mem
    apply hu_ne
    ext n
    have h0 : (u n : ℚ) = 0 := congrFun h1_mem n
    exact Int.cast_eq_zero.mp h0
  have heq : LinearRecurrence.minCharPoly uQ = PQ := by
    obtain ⟨Q, hQ⟩ := hdvd
    rcases hP_irred.isUnit_or_isUnit hQ with h1 | h2
    · exact False.elim (hmin_not_unit h1)
    · have hQ1 : Q = 1 :=
        eq_one_of_monic_natDegree_zero (hmin_monic.of_mul_monic_left (hQ ▸ hPQ_monic))
          (natDegree_eq_zero_of_isUnit h2)
      rw [hQ, hQ1, mul_one]
  rw [heq]
  have hmap : PQ.map (algebraMap ℚ ℂ) = P.map (algebraMap ℤ ℂ) := by
    dsimp only [PQ]
    rw [Polynomial.map_map]
    congr 1
  rwa [hmap]

/-! ### 2. Real Dominant Binet Asymptotics (`\eqref{e:valoskorlat2}` & `\eqref{e:valoskorlat3}`) -/

private lemma exists_bound_eval_mul_pow' (Q : ℂ[X]) {θ : ℂ} {R : ℝ}
    (hR : 0 < R) (hθ : ‖θ‖ < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖Q.eval (n : ℂ) * θ ^ n‖ ≤ B * R ^ n := by
  have hr_nonneg : 0 ≤ ‖θ‖ / R := div_nonneg (norm_nonneg θ) hR.le
  have hr_lt : ‖θ‖ / R < 1 := (div_lt_one hR).mpr hθ
  have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n))
      atTop (nhds 0) := fun j ↦ by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one j hr_nonneg hr_lt).const_mul ‖Q.coeff j‖
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n))
      atTop (nhds 0) := by
    induction Finset.range (Q.natDegree + 1) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simpa only [Finset.sum_cons, add_zero] using (hterm a).add ih
  obtain ⟨B, hB⟩ := hsum.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  have hQ_bound : ‖Q.eval (n : ℂ)‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
    rw [eval_eq_sum_range]
    calc ‖∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (n : ℂ) ^ j‖
        ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j * (n : ℂ) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hfrac : ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n ≤ max B 0 := by
    have h1 : ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n ≤
        (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j) * (‖θ‖ / R) ^ n :=
      mul_le_mul_of_nonneg_right hQ_bound (pow_nonneg hr_nonneg n)
    rw [Finset.sum_mul] at h1
    have h2 : ∑ j ∈ Finset.range (Q.natDegree + 1),
        ‖Q.coeff j‖ * (n : ℝ) ^ j * (‖θ‖ / R) ^ n ≤ B := by
      have hmem : (∑ j ∈ Finset.range (Q.natDegree + 1),
          ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / R) ^ n)) ∈ Set.range (fun k : ℕ ↦
            ∑ j ∈ Finset.range (Q.natDegree + 1),
              ‖Q.coeff j‖ * ((k : ℝ) ^ j * (‖θ‖ / R) ^ k)) := ⟨n, rfl⟩
      simpa only [mul_assoc] using hB hmem
    exact (h1.trans h2).trans (le_max_left B 0)
  have hRn : 0 < R ^ n := pow_pos hR n
  calc ‖Q.eval (n : ℂ) * θ ^ n‖ = ‖Q.eval (n : ℂ)‖ * ‖θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ = ‖Q.eval (n : ℂ)‖ * (‖θ‖ / R) ^ n * R ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ hRn.ne']
    _ ≤ max B 0 * R ^ n := mul_le_mul_of_nonneg_right hfrac hRn.le

private lemma tendsto_aeval_shift_div_pow_zero
    (Q : ℂ[X]) {u : ℕ → ℂ} {θ : ℂ} (hθ_ne : θ ≠ 0)
    (hu : Tendsto (fun n : ℕ ↦ u n / θ ^ n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) Q u n) / θ ^ n)
      atTop (nhds 0) := by
  have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ Q.coeff j * (u (n + j) / θ ^ n))
      atTop (nhds 0) := by
    intro j
    have hshift : Tendsto (fun n : ℕ ↦ u (n + j) / θ ^ (n + j)) atTop (nhds 0) :=
      hu.comp (tendsto_add_atTop_nat j)
    have hmul : Tendsto (fun n : ℕ ↦ (Q.coeff j * θ ^ j) * (u (n + j) / θ ^ (n + j)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using hshift.const_mul (Q.coeff j * θ ^ j)
    refine hmul.congr fun n ↦ ?_
    rw [pow_add]
    field_simp [pow_ne_zero n hθ_ne, pow_ne_zero j hθ_ne]
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (u (n + j) / θ ^ n))
      atTop (nhds 0) := by
    induction Finset.range (Q.natDegree + 1) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simpa only [Finset.sum_cons, add_zero] using (hterm a).add ih
  refine hsum.congr fun n ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply,
    one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply, smul_eq_mul, mul_div_assoc]

private lemma aeval_shift_geom_apply (Q : ℂ[X]) (θ : ℂ) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) Q (fun m ↦ θ ^ m) n =
      Q.eval θ * θ ^ n := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply,
    Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply,
    one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply, smul_eq_mul]
  dsimp only
  rw [pow_add]
  ring

private lemma aeval_shift_mem_subalgebra (K : IntermediateField ℚ ℂ) (Q : K[X])
    (u : ℕ → ℚ) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) (Q.map (algebraMap K ℂ))
      (fun m ↦ (u m : ℂ)) n ∈ K := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Subalgebra.sum_mem K.toSubalgebra fun j _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply,
    one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply, smul_eq_mul,
    Polynomial.coeff_map]
  refine Subalgebra.mul_mem K.toSubalgebra (Q.coeff j).2 ?_
  exact Subalgebra.algebraMap_mem K.toSubalgebra (u (n + j))

/-- **Real dominant Binet expansion (`\eqref{e:valoskorlat2}` & `\eqref{e:valoskorlat3}`)**:
For an integer recurrence `a : ℕ → ℤ` solving `LinearRecurrence.ofMonic A` where `A` has a unique
simple dominant real root `α` (`1 < |α|`) that is a root of `minCharPoly a`, the dominant Binet
coefficient `A₁ = LinearRecurrence.dominantCoeff (fun n ↦ (a n : ℚ)) α` is nonzero and lies in
`IntermediateField.adjoin ℚ {(α : ℂ)}`, and there exist `δ_a ∈ (0, 1)`, `c₂, c₃, c₄ > 0`, and
`N_a : ℕ` satisfying `\eqref{e:valoskorlat2}` and `\eqref{e:valoskorlat3}` for all `n ≥ N_a`. -/
theorem exists_real_dominant_binet_asymptotics {A : ℤ[X]} (hA_monic : A.Monic)
    {α : ℝ} (hA_dom : (A.map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ))
    (hα_gt : 1 < |α|) {a : ℕ → ℤ} (hA_sol : (LinearRecurrence.ofMonic A).IsSolution a)
    (hα_min : ((LinearRecurrence.minCharPoly (fun n ↦ (a n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot
      (α : ℂ)) :
    let A₁ : ℝ := LinearRecurrence.dominantCoeff (fun n ↦ (a n : ℚ)) α
    A₁ ≠ 0 ∧ (A₁ : ℂ) ∈ IntermediateField.adjoin ℚ ({(α : ℂ)} : Set ℂ) ∧
      ∃ (δ_a c₂ c₃ c₄ : ℝ) (N_a : ℕ),
        0 < δ_a ∧ δ_a < 1 ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
        ∀ n ≥ N_a,
          |(a n : ℝ) - A₁ * α ^ n| ≤ c₂ * |α| ^ (δ_a * (n : ℝ)) ∧
          c₃ * |α| ^ n ≤ |(a n : ℝ)| ∧
          |(a n : ℝ)| ≤ c₄ * |α| ^ n := by
  let aQ : ℕ → ℚ := fun n ↦ (a n : ℚ)
  let A₁ : ℝ := LinearRecurrence.dominantCoeff aQ α
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hα_gt
    linarith
  have hαℂ_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_ne
  have haQ_sol : (LinearRecurrence.ofMonic (A.map (algebraMap ℤ ℚ))).IsSolution aQ := by
    have hmap := hA_sol.map (algebraMap ℤ ℚ)
    have hrec : (LinearRecurrence.ofMonic A).map (algebraMap ℤ ℚ) =
        LinearRecurrence.ofMonic (A.map (algebraMap ℤ ℚ)) := by
      rw [← LinearRecurrence.ofMonic_charPoly (R := ℚ) ((LinearRecurrence.ofMonic A).map _),
        LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hA_monic]
    rwa [hrec] at hmap
  have hdvd_min : LinearRecurrence.minCharPoly aQ ∣ A.map (algebraMap ℤ ℚ) := by
    rw [← LinearRecurrence.charPoly_ofMonic (hA_monic.map (algebraMap ℤ ℚ))]
    exact (LinearRecurrence.minCharPoly_dvd_charPoly_iff _ _).mpr haQ_sol
  have hmin_monic : (LinearRecurrence.minCharPoly aQ).Monic :=
    LinearRecurrence.monic_minCharPoly haQ_sol.isCFinite
  have hdvd_ℂ :
      (LinearRecurrence.minCharPoly aQ).map (algebraMap ℚ ℂ) ∣ A.map (algebraMap ℤ ℂ) := by
    have h := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd_min
    have hmap : (A.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = A.map (algebraMap ℤ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rwa [hmap] at h
  have hmin_domℂ :
      ((LinearRecurrence.minCharPoly aQ).map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot
        (α : ℂ) := by
    obtain ⟨Q, hQ⟩ := hdvd_ℂ
    have hμ_ne : (LinearRecurrence.minCharPoly aQ).map (algebraMap ℚ ℂ) ≠ 0 :=
      (hmin_monic.map _).ne_zero
    rw [Polynomial.isUniqueSimpleDominantRoot_iff]
    refine ⟨hμ_ne, ?_, fun w hw hne ↦ ?_⟩
    · have hmult1 := hA_dom.rootMultiplicity_eq_one
      rw [hQ, rootMultiplicity_mul (hQ ▸ hA_dom.ne_zero)] at hmult1
      have hpos : 0 < ((LinearRecurrence.minCharPoly aQ).map (algebraMap ℚ ℂ)).rootMultiplicity
          (α : ℂ) := (rootMultiplicity_pos hμ_ne).mpr hα_min
      omega
    · refine hA_dom.norm_lt ?_ hne
      rw [mem_rootSet_of_ne hA_dom.ne_zero, aeval_def, eval₂_eq_eval_map]
      change ((A.map (algebraMap ℤ ℂ)).map (RingHom.id ℂ)).eval w = 0
      rw [Polynomial.map_id, hQ, eval_mul]
      have hw0 := (mem_rootSet_of_ne hμ_ne).mp hw
      rw [aeval_def, eval₂_eq_eval_map] at hw0
      change (((LinearRecurrence.minCharPoly aQ).map (algebraMap ℚ ℂ)).map
        (RingHom.id ℂ)).eval w = 0 at hw0
      rw [Polynomial.map_id] at hw0
      rw [hw0, zero_mul]
  have haQ_dom : LinearRecurrence.HasUniqueSimpleDominantRoot aQ α :=
    (LinearRecurrence.hasUniqueSimpleDominantRoot_iff _ _).mpr
      ((Polynomial.hasUniqueSimpleDominantRealRoot_iff _ _).mpr hmin_domℂ)
  have hA₁_ne : A₁ ≠ 0 := LinearRecurrence.dominantCoeff_ne_zero haQ_dom hα_ne
  have hA₁_mem : (A₁ : ℂ) ∈ IntermediateField.adjoin ℚ ({(α : ℂ)} : Set ℂ) := by
    let K := IntermediateField.adjoin ℚ ({(α : ℂ)} : Set ℂ)
    let αK : K := ⟨(α : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    let AK : K[X] := A.map (algebraMap ℤ K)
    have hAK_map : AK.map (algebraMap K ℂ) = A.map (algebraMap ℤ ℂ) := by
      dsimp only [AK]
      rw [Polynomial.map_map]
      congr 1
    have hAK_root : AK.IsRoot αK := by
      rw [IsRoot.def, Subtype.ext_iff, ZeroMemClass.coe_zero]
      change algebraMap K ℂ (AK.eval αK) = 0
      have hev : algebraMap K ℂ (AK.eval αK) = (AK.map (algebraMap K ℂ)).eval (α : ℂ) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), map_sum]
        have hdeg : AK.natDegree = A.natDegree := by
          dsimp only [AK]
          exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ K).injective_int _
        rw [hdeg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [AK, αK]
      rw [hev, hAK_map]
      exact hA_dom.isRoot.eq_zero
    obtain ⟨gK, hgK⟩ := dvd_iff_isRoot.mpr hAK_root
    let gℂ : ℂ[X] := gK.map (algebraMap K ℂ)
    have hAℂ_fac : A.map (algebraMap ℤ ℂ) = (X - C (α : ℂ)) * gℂ := by
      have h1 := congrArg (Polynomial.map (algebraMap K ℂ)) hgK
      rw [hAK_map, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h1
      exact h1
    have hgℂ_ne : gℂ.eval (α : ℂ) ≠ 0 := by
      intro h0
      have hmult1 := hA_dom.rootMultiplicity_eq_one
      rw [hAℂ_fac, rootMultiplicity_mul (hAℂ_fac ▸ hA_dom.ne_zero),
        rootMultiplicity_X_sub_C_self] at hmult1
      have hg_ne0 : gℂ ≠ 0 := right_ne_zero_of_mul (hAℂ_fac ▸ hA_dom.ne_zero)
      have hpos : 0 < gℂ.rootMultiplicity (α : ℂ) := (rootMultiplicity_pos hg_ne0).mpr h0
      omega
    let S := LinearMap.funLeft ℂ ℂ Nat.succ
    let aℂ : ℕ → ℂ := fun n ↦ (a n : ℂ)
    let w : ℕ → ℂ := Polynomial.aeval S gℂ aℂ
    have haℂ_sol : ((LinearRecurrence.ofMonic A).map (algebraMap ℤ ℂ)).IsSolution aℂ :=
      hA_sol.map (algebraMap ℤ ℂ)
    have hAℂ_ann : Polynomial.aeval S (A.map (algebraMap ℤ ℂ)) aℂ = 0 := by
      rw [← LinearRecurrence.charPoly_ofMonic hA_monic, ← LinearRecurrence.charPoly_map]
      exact ((LinearRecurrence.ofMonic A).map (algebraMap ℤ ℂ)
        |>.isSolution_iff_aeval_charPoly_apply).mp haℂ_sol
    have hw_step : ∀ n : ℕ, w (n + 1) = (α : ℂ) * w n := by
      intro n
      have h0 : Polynomial.aeval S ((X - C (α : ℂ)) * gℂ) aℂ n = 0 := by
        rw [← hAℂ_fac, hAℂ_ann, Pi.zero_apply]
      rw [map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        LinearMap.sub_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Pi.smul_apply, one_apply_eq_self, smul_eq_mul, sub_eq_zero] at h0
      exact h0
    have hw_eq : ∀ n : ℕ, w n = w 0 * (α : ℂ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hw_step n, ih, pow_succ]
        ring
    have ha_tendsto : Tendsto (fun n : ℕ ↦ (aℂ n - (A₁ : ℂ) * (α : ℂ) ^ n) / (α : ℂ) ^ n)
        atTop (nhds 0) := by
      have hreal := (LinearRecurrence.tendsto_div_pow_dominantCoeff haQ_dom hα_ne).sub_const A₁
      rw [sub_self] at hreal
      have hℂ := (Complex.continuous_ofReal.continuousAt.tendsto).comp hreal
      simp only [Complex.ofReal_zero] at hℂ
      refine hℂ.congr fun n ↦ ?_
      simp only [Function.comp_apply, aℂ, aQ, A₁]
      push_cast
      rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero n hαℂ_ne)]
    have hw_tendsto :
        Tendsto (fun n : ℕ ↦ w n / (α : ℂ) ^ n) atTop (nhds ((A₁ : ℂ) * gℂ.eval (α : ℂ))) := by
      have herr := tendsto_aeval_shift_div_pow_zero gℂ hαℂ_ne ha_tendsto
      have hlim := herr.add_const ((A₁ : ℂ) * gℂ.eval (α : ℂ))
      rw [zero_add] at hlim
      refine hlim.congr fun n ↦ ?_
      have hlin : w n = Polynomial.aeval S gℂ (fun m ↦ aℂ m - (A₁ : ℂ) * (α : ℂ) ^ m) n +
          (A₁ : ℂ) * Polynomial.aeval S gℂ (fun m ↦ (α : ℂ) ^ m) n := by
        have hfun : aℂ = (fun m ↦ aℂ m - (A₁ : ℂ) * (α : ℂ) ^ m) +
            (A₁ : ℂ) • (fun m ↦ (α : ℂ) ^ m) := by
          ext m
          simp [Pi.add_apply, Pi.smul_apply]
        dsimp only [w]
        conv_lhs => rw [hfun]
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin, aeval_shift_geom_apply, add_div]
      congr 1
      field_simp [pow_ne_zero n hαℂ_ne]
    have hw_const : Tendsto (fun n : ℕ ↦ w n / (α : ℂ) ^ n) atTop (nhds (w 0)) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hw_eq n, mul_div_cancel_right₀ _ (pow_ne_zero n hαℂ_ne)]
    have hA₁_formula : (A₁ : ℂ) * gℂ.eval (α : ℂ) = w 0 :=
      tendsto_nhds_unique hw_tendsto hw_const
    have hA₁_div : (A₁ : ℂ) = w 0 / gℂ.eval (α : ℂ) :=
      eq_div_of_mul_eq hgℂ_ne hA₁_formula
    rw [hA₁_div]
    have hw0_mem : w 0 ∈ K := aeval_shift_mem_subalgebra K gK (fun m ↦ (a m : ℚ)) 0
    have hgα_mem : gℂ.eval (α : ℂ) ∈ K := by
      have hev : gℂ.eval (α : ℂ) = algebraMap K ℂ (gK.eval αK) := by
        dsimp only [gℂ, αK]
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hev]
      exact (gK.eval αK).2
    exact K.div_mem hw0_mem hgα_mem
  refine ⟨hA₁_ne, hA₁_mem, ?_⟩
  let r_sub := LinearRecurrence.subdominantRootNorm aQ α
  have hrat_lt : r_sub / |α| < 1 := haQ_dom.subdominantRootNorm_div_abs_lt_one hα_ne
  set q_a : ℝ := (r_sub / |α| + 1) / 2
  have hqa_gt : r_sub / |α| < q_a := by dsimp only [q_a]; linarith
  have hqa_lt : q_a < 1 := by dsimp only [q_a]; linarith
  have hqa_pos : 0 < q_a :=
    lt_of_le_of_lt
      (div_nonneg (LinearRecurrence.subdominantRootNorm_nonneg aQ α) (abs_nonneg α)) hqa_gt
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    LinearRecurrence.exists_pos_abs_sub_dominantCoeff_mul_pow_le haQ_dom hα_ne hqa_gt
  have hlogα_pos : 0 < Real.log |α| := Real.log_pos hα_gt
  have hlogqa_neg : Real.log q_a < 0 := Real.log_neg hqa_pos hqa_lt
  set δ_a : ℝ := max (1 / 2 : ℝ) (Real.log q_a / Real.log |α| + 1)
  have hδ_pos : 0 < δ_a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_lt : δ_a < 1 := by
    refine max_lt (by norm_num) ?_
    have hdiv_neg : Real.log q_a / Real.log |α| < 0 := div_neg_of_neg_of_pos hlogqa_neg hlogα_pos
    linarith
  have hqa_le_rpow : ∀ n : ℕ, (q_a * |α|) ^ n ≤ |α| ^ (δ_a * (n : ℝ)) := by
    intro n
    have hq_le : q_a * |α| ≤ |α| ^ δ_a := by
      have h1 : Real.log (q_a * |α|) ≤ δ_a * Real.log |α| := by
        rw [Real.log_mul hqa_pos.ne' (abs_pos.mpr hα_ne).ne']
        have h2 : Real.log q_a / Real.log |α| + 1 ≤ δ_a := le_max_right _ _
        have h4 : (Real.log q_a / Real.log |α| + 1) * Real.log |α| =
            Real.log q_a + Real.log |α| := by
          field_simp [hlogα_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_right h2 hlogα_pos.le]
      rw [Real.rpow_def_of_pos (abs_pos.mpr hα_ne), mul_comm (Real.log |α|) δ_a,
        ← Real.exp_log (mul_pos hqa_pos (abs_pos.mpr hα_ne))]
      exact Real.exp_le_exp.mpr h1
    calc (q_a * |α|) ^ n ≤ (|α| ^ δ_a) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hqa_pos.le (abs_nonneg α)) hq_le n
      _ = |α| ^ (δ_a * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg α)]
  have hlim_zero : Tendsto (fun n : ℕ ↦ c₂ * q_a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqa_pos.le hqa_lt).const_mul c₂
  obtain ⟨N_a, hN_a⟩ := eventually_atTop.mp
    (hlim_zero.eventually
      (gt_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (abs_pos.mpr hA₁_ne))))
  refine ⟨δ_a, c₂, |A₁| / 2, 2 * |A₁|, N_a, hδ_pos, hδ_lt, hc₂_pos,
    half_pos (abs_pos.mpr hA₁_ne), mul_pos two_pos (abs_pos.mpr hA₁_ne), fun n hn ↦ ?_⟩
  have h1 : |(a n : ℝ) - A₁ * α ^ n| ≤ c₂ * |α| ^ (δ_a * (n : ℝ)) :=
    (hc₂ n).trans (mul_le_mul_of_nonneg_left (hqa_le_rpow n) hc₂_pos.le)
  have herr_small : c₂ * (q_a * |α|) ^ n ≤ (|A₁| / 2) * |α| ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hN_a n hn]) (pow_nonneg (abs_nonneg α) n)
  have htri1 : |A₁ * α ^ n| - |(a n : ℝ)| ≤ |(a n : ℝ) - A₁ * α ^ n| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  have htri2 : |(a n : ℝ)| - |A₁ * α ^ n| ≤ |(a n : ℝ) - A₁ * α ^ n| :=
    abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_pow] at htri1 htri2
  have h2 : |(a n : ℝ) - A₁ * α ^ n| ≤ (|A₁| / 2) * |α| ^ n := (hc₂ n).trans herr_small
  exact ⟨h1, by linarith, by linarith⟩

/-! ### 3. Complex Conjugate Dominant Binet Expansion (`\eqref{e:komplexkorlat2}`) -/

/-- **Complex conjugate dominant Binet expansion (`\eqref{e:komplexkorlat2}`)**:
For an integer recurrence `b : ℕ → ℤ` solving `LinearRecurrence.ofMonic B` where `B` has a simple
conjugate dominant pair `(β, conj β)` (`1 < ‖β‖`) with `β` a root of `minCharPoly b`, there exists
a nonzero algebraic complex number `B₁` (`B₁ ∈ IntermediateField.adjoin ℚ {β, starRingEnd ℂ β}`),
`δ_b ∈ (0, 1)`, `c₅ > 0`, and `N_b : ℕ` such that for all `m ≥ N_b`,
`‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤ c₅ * ‖β‖ ^ (δ_b * m)`. -/
theorem exists_complex_dominant_binet_asymptotics {B : ℤ[X]} (hB_monic : B.Monic)
    {β : ℂ} (hB_pair : HasSimpleConjugateDominantPair (B.map (algebraMap ℤ ℂ)) β)
    (hβ_gt : 1 < ‖β‖) {b : ℕ → ℤ} (hB_sol : (LinearRecurrence.ofMonic B).IsSolution b)
    (hβ_min : ((LinearRecurrence.minCharPoly (fun n ↦ (b n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot β) :
    ∃ (B₁ : ℂ) (δ_b c₅ : ℝ) (N_b : ℕ),
      B₁ ≠ 0 ∧ B₁ ∈ IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β} : Set ℂ) ∧
      0 < δ_b ∧ δ_b < 1 ∧ 0 < c₅ ∧
      ∀ m ≥ N_b,
        ‖(b m : ℂ) - (B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m)‖ ≤
          c₅ * ‖β‖ ^ (δ_b * (m : ℝ)) := by
  classical
  have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ_gt; linarith
  have hβc_ne : starRingEnd ℂ β ≠ 0 := star_ne_zero.mpr hβ_ne
  let Eℂ : LinearRecurrence ℂ := (LinearRecurrence.ofMonic B).map (algebraMap ℤ ℂ)
  have hEℂ_char : Eℂ.charPoly = B.map (algebraMap ℤ ℂ) := by
    rw [LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hB_monic]
  let bℂ : ℕ → ℂ := fun m ↦ (b m : ℂ)
  have hEℂ_sol : Eℂ.IsSolution bℂ := hB_sol.map (algebraMap ℤ ℂ)
  have hsplit : Eℂ.charPoly.Splits := IsAlgClosed.splits Eℂ.charPoly
  obtain ⟨P, hPdeg, hPeq⟩ :=
    (LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      Eℂ hsplit).mp hEℂ_sol
  have hβ_roots : β ∈ Eℂ.charPoly.roots :=
    (mem_roots Eℂ.charPoly_monic.ne_zero).mpr (hEℂ_char ▸ hB_pair.isRoot)
  have hβc_roots : starRingEnd ℂ β ∈ Eℂ.charPoly.roots :=
    (mem_roots Eℂ.charPoly_monic.ne_zero).mpr (hEℂ_char ▸ hB_pair.isRoot_conj)
  have hPβ_deg : (P β).degree ≤ 0 := by
    have hlt := hPdeg β hβ_roots hβ_ne
    rw [hEℂ_char, hB_pair.2.2.1] at hlt
    cases hdeg : (P β).degree with
    | bot => exact bot_le
    | coe d =>
      have hd : d < 1 := WithBot.coe_lt_coe.mp (hdeg ▸ hlt)
      exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp hd).le
  have hPβc_deg : (P (starRingEnd ℂ β)).degree ≤ 0 := by
    have hlt := hPdeg (starRingEnd ℂ β) hβc_roots hβc_ne
    rw [hEℂ_char, hB_pair.2.2.2.1] at hlt
    cases hdeg : (P (starRingEnd ℂ β)).degree with
    | bot => exact bot_le
    | coe d =>
      have hd : d < 1 := WithBot.coe_lt_coe.mp (hdeg ▸ hlt)
      exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp hd).le
  let B₁ : ℂ := (P β).coeff 0
  let B₂ : ℂ := (P (starRingEnd ℂ β)).coeff 0
  have hPβ_eq : P β = C B₁ := eq_C_of_degree_le_zero hPβ_deg
  have hPβc_eq : P (starRingEnd ℂ β) = C B₂ := eq_C_of_degree_le_zero hPβc_deg
  let S_rem : Finset ℂ := ((Eℂ.charPoly.roots.toFinset.erase 0).erase β).erase (starRingEnd ℂ β)
  let r_max : ℝ := S_rem.fold max 0 norm
  have hr_max_nonneg : 0 ≤ r_max := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  have hr_max_lt : r_max < ‖β‖ := by
    dsimp only [r_max]
    rw [Finset.fold_max_lt]
    refine ⟨norm_pos_iff.mpr hβ_ne, fun θ hθ ↦ ?_⟩
    have hne1 : θ ≠ starRingEnd ℂ β := (Finset.mem_erase.mp hθ).1
    have hne2 : θ ≠ β := (Finset.mem_erase.mp (Finset.mem_erase.mp hθ).2).1
    have hθr : θ ∈ Eℂ.charPoly.roots :=
      Multiset.mem_toFinset.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hθ).2).2).2
    have hθ_set : θ ∈ (B.map (algebraMap ℤ ℂ)).rootSet ℂ := by
      rw [← hEℂ_char, mem_rootSet_of_ne Eℂ.charPoly_monic.ne_zero, aeval_def, eval₂_eq_eval_map]
      change (Eℂ.charPoly.map (RingHom.id ℂ)).eval θ = 0
      rw [Polynomial.map_id]
      exact ((mem_roots Eℂ.charPoly_monic.ne_zero).mp hθr).eq_zero
    exact hB_pair.norm_lt hθ_set hne2 hne1
  set q_b : ℝ := (r_max / ‖β‖ + 1) / 2
  have hqb_gt : r_max / ‖β‖ < q_b := by
    have h1 : r_max / ‖β‖ < 1 := (div_lt_one (norm_pos_iff.mpr hβ_ne)).mpr hr_max_lt
    dsimp only [q_b]
    linarith
  have hqb_lt : q_b < 1 := by
    have h1 : r_max / ‖β‖ < 1 := (div_lt_one (norm_pos_iff.mpr hβ_ne)).mpr hr_max_lt
    dsimp only [q_b]
    linarith
  have hqb_pos : 0 < q_b :=
    lt_of_le_of_lt (div_nonneg hr_max_nonneg (norm_nonneg β)) hqb_gt
  have hqbR_gt : r_max < q_b * ‖β‖ := (div_lt_iff₀ (norm_pos_iff.mpr hβ_ne)).mp hqb_gt
  have hqbR_pos : 0 < q_b * ‖β‖ := mul_pos hqb_pos (norm_pos_iff.mpr hβ_ne)
  have hbound_rem : ∀ θ ∈ S_rem, ∃ Cθ : ℝ, 0 ≤ Cθ ∧
      ∀ m : ℕ, ‖(P θ).eval (m : ℂ) * θ ^ m‖ ≤ Cθ * (q_b * ‖β‖) ^ m := by
    intro θ hθ
    have hθ_le : ‖θ‖ ≤ r_max := (Finset.le_fold_max ‖θ‖).mpr (Or.inr ⟨θ, hθ, le_rfl⟩)
    exact exists_bound_eval_mul_pow' (P θ) hqbR_pos (hθ_le.trans_lt hqbR_gt)
  choose Cθ hCθ_nonneg hCθ_le using hbound_rem
  set C_rem : ℝ := ∑ θ ∈ S_rem.attach, Cθ θ.1 θ.2
  have hC_rem_nonneg : 0 ≤ C_rem := Finset.sum_nonneg fun θ _ ↦ hCθ_nonneg θ.1 θ.2
  set k₀ : ℕ := Eℂ.charPoly.rootMultiplicity 0
  have hmem_β : β ∈ Eℂ.charPoly.roots.toFinset.erase 0 :=
    Finset.mem_erase.mpr ⟨hβ_ne, Multiset.mem_toFinset.mpr hβ_roots⟩
  have hmem_βc : starRingEnd ℂ β ∈ (Eℂ.charPoly.roots.toFinset.erase 0).erase β :=
    Finset.mem_erase.mpr ⟨hB_pair.ne_conj.symm,
      Finset.mem_erase.mpr ⟨hβc_ne, Multiset.mem_toFinset.mpr hβc_roots⟩⟩
  have hdecomp : ∀ m ≥ k₀, bℂ m = B₁ * β ^ m + B₂ * (starRingEnd ℂ β) ^ m +
      ∑ θ ∈ S_rem, (P θ).eval (m : ℂ) * θ ^ m := by
    intro m hm
    have h1 := hPeq m hm
    rw [← Finset.add_sum_erase _ _ hmem_β, ← Finset.add_sum_erase _ _ hmem_βc,
      hPβ_eq, hPβc_eq, eval_C, eval_C] at h1
    dsimp only [S_rem]
    rw [h1, ← add_assoc]
  have hrem_bound : ∀ m ≥ k₀,
      ‖bℂ m - (B₁ * β ^ m + B₂ * (starRingEnd ℂ β) ^ m)‖ ≤ C_rem * (q_b * ‖β‖) ^ m := by
    intro m hm
    rw [hdecomp m hm, add_sub_cancel_left]
    calc ‖∑ θ ∈ S_rem, (P θ).eval (m : ℂ) * θ ^ m‖
        ≤ ∑ θ ∈ S_rem, ‖(P θ).eval (m : ℂ) * θ ^ m‖ := norm_sum_le _ _
      _ = ∑ θ ∈ S_rem.attach, ‖(P θ.1).eval (m : ℂ) * θ.1 ^ m‖ := (Finset.sum_attach S_rem _).symm
      _ ≤ ∑ θ ∈ S_rem.attach, Cθ θ.1 θ.2 * (q_b * ‖β‖) ^ m :=
          Finset.sum_le_sum fun θ _ ↦ hCθ_le θ.1 θ.2 m
      _ = C_rem * (q_b * ‖β‖) ^ m := (Finset.sum_mul _ _ _).symm
  have hB₂_eq : B₂ = starRingEnd ℂ B₁ := by
    let err : ℕ → ℂ := fun m ↦ bℂ m - (B₁ * β ^ m + B₂ * (starRingEnd ℂ β) ^ m)
    let d : ℕ → ℂ := fun m ↦ starRingEnd ℂ (err m) - err m
    have hd_id : ∀ m : ℕ,
        d m = (B₁ - starRingEnd ℂ B₂) * β ^ m +
          (B₂ - starRingEnd ℂ B₁) * (starRingEnd ℂ β) ^ m := fun m ↦ by
      dsimp only [d, err, bℂ]
      simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_conj, map_intCast]
      ring
    have hd_step : ∀ m : ℕ,
        d (m + 1) - β * d m =
          (B₂ - starRingEnd ℂ B₁) * (starRingEnd ℂ β - β) * (starRingEnd ℂ β) ^ m := fun m ↦ by
      rw [hd_id (m + 1), hd_id m, pow_succ, pow_succ]
      ring
    have hd_bound : ∀ m ≥ k₀,
        ‖d (m + 1) - β * d m‖ ≤ (2 * C_rem * (q_b * ‖β‖) + 2 * ‖β‖ * C_rem) *
          (q_b * ‖β‖) ^ m := by
      intro m hm
      have hd_m : ‖d m‖ ≤ 2 * C_rem * (q_b * ‖β‖) ^ m := by
        calc ‖starRingEnd ℂ (err m) - err m‖
            ≤ ‖starRingEnd ℂ (err m)‖ + ‖err m‖ := norm_sub_le _ _
          _ = 2 * ‖err m‖ := by rw [Complex.norm_conj]; ring
          _ ≤ 2 * (C_rem * (q_b * ‖β‖) ^ m) := by gcongr; exact hrem_bound m hm
          _ = 2 * C_rem * (q_b * ‖β‖) ^ m := by ring
      have hd_m1 : ‖d (m + 1)‖ ≤ 2 * C_rem * (q_b * ‖β‖) ^ (m + 1) := by
        calc ‖starRingEnd ℂ (err (m + 1)) - err (m + 1)‖
            ≤ ‖starRingEnd ℂ (err (m + 1))‖ + ‖err (m + 1)‖ := norm_sub_le _ _
          _ = 2 * ‖err (m + 1)‖ := by rw [Complex.norm_conj]; ring
          _ ≤ 2 * (C_rem * (q_b * ‖β‖) ^ (m + 1)) := by
              gcongr; exact hrem_bound (m + 1) (Nat.le_succ_of_le hm)
          _ = 2 * C_rem * (q_b * ‖β‖) ^ (m + 1) := by ring
      calc ‖d (m + 1) - β * d m‖
          ≤ ‖d (m + 1)‖ + ‖β * d m‖ := norm_sub_le _ _
        _ = ‖d (m + 1)‖ + ‖β‖ * ‖d m‖ := by rw [norm_mul]
        _ ≤ 2 * C_rem * (q_b * ‖β‖) ^ (m + 1) + ‖β‖ * (2 * C_rem * (q_b * ‖β‖) ^ m) := by
            gcongr
        _ = (2 * C_rem * (q_b * ‖β‖) + 2 * ‖β‖ * C_rem) * (q_b * ‖β‖) ^ m := by
            rw [pow_succ]
            ring
    set C_d : ℝ := 2 * C_rem * (q_b * ‖β‖) + 2 * ‖β‖ * C_rem
    have hdiff_ne : starRingEnd ℂ β - β ≠ 0 := sub_ne_zero.mpr hB_pair.ne_conj.symm
    have hlim_rhs : Tendsto (fun m : ℕ ↦ (C_d / ‖starRingEnd ℂ β - β‖) * q_b ^ m)
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hqb_pos.le hqb_lt).const_mul
          (C_d / ‖starRingEnd ℂ β - β‖)
    have hlim_zero : Tendsto (fun m : ℕ ↦
        (d (m + 1) - β * d m) / ((starRingEnd ℂ β - β) * (starRingEnd ℂ β) ^ m))
        atTop (nhds 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
      filter_upwards [eventually_ge_atTop k₀] with m hm
      rw [sub_zero, norm_div, norm_mul, norm_pow, Complex.norm_conj]
      have hden_pos : 0 < ‖starRingEnd ℂ β - β‖ * ‖β‖ ^ m :=
        mul_pos (norm_pos_iff.mpr hdiff_ne) (pow_pos (norm_pos_iff.mpr hβ_ne) m)
      rw [div_le_iff₀ hden_pos]
      calc ‖d (m + 1) - β * d m‖
          ≤ C_d * (q_b * ‖β‖) ^ m := hd_bound m hm
        _ = C_d * (q_b ^ m * ‖β‖ ^ m) := by rw [mul_pow]
        _ = C_d / ‖starRingEnd ℂ β - β‖ * q_b ^ m * (‖starRingEnd ℂ β - β‖ * ‖β‖ ^ m) := by
            field_simp [(norm_pos_iff.mpr hdiff_ne).ne']
    have hlim_const : Tendsto (fun m : ℕ ↦
        (d (m + 1) - β * d m) / ((starRingEnd ℂ β - β) * (starRingEnd ℂ β) ^ m))
        atTop (nhds (B₂ - starRingEnd ℂ B₁)) := by
      refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [hd_step m]
      field_simp [hdiff_ne, pow_ne_zero m hβc_ne]
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim_const hlim_zero)
  let K := IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β} : Set ℂ)
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βcK : K := ⟨starRingEnd ℂ β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let BK : K[X] := B.map (algebraMap ℤ K)
  have hBK_map : BK.map (algebraMap K ℂ) = B.map (algebraMap ℤ ℂ) := by
    dsimp only [BK]
    rw [Polynomial.map_map]
    congr 1
  have hBK_deg : BK.natDegree = B.natDegree := by
    dsimp only [BK]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ K).injective_int _
  have hBK_root₁ : BK.IsRoot βK := by
    rw [IsRoot.def, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change algebraMap K ℂ (BK.eval βK) = 0
    have hev : algebraMap K ℂ (BK.eval βK) = (BK.map (algebraMap K ℂ)).eval β := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hBK_deg, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [BK, βK]
    rw [hev, hBK_map]
    exact hB_pair.isRoot.eq_zero
  obtain ⟨QK, hQK⟩ := dvd_iff_isRoot.mpr hBK_root₁
  have hQK_root₂ : QK.IsRoot βcK := by
    have hB_root₂ : BK.IsRoot βcK := by
      rw [IsRoot.def, Subtype.ext_iff, ZeroMemClass.coe_zero]
      change algebraMap K ℂ (BK.eval βcK) = 0
      have hev : algebraMap K ℂ (BK.eval βcK) =
          (BK.map (algebraMap K ℂ)).eval (starRingEnd ℂ β) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hBK_deg, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [BK, βcK]
      rw [hev, hBK_map]
      exact hB_pair.isRoot_conj.eq_zero
    rw [IsRoot.def, hQK, eval_mul, eval_sub, eval_X, eval_C] at hB_root₂
    refine (mul_eq_zero.mp hB_root₂).resolve_left (sub_ne_zero.mpr fun h ↦ hB_pair.ne_conj ?_)
    exact congrArg Subtype.val h.symm
  obtain ⟨RK, hRK⟩ := dvd_iff_isRoot.mpr hQK_root₂
  let Rℂ : ℂ[X] := RK.map (algebraMap K ℂ)
  let Qℂ : ℂ[X] := QK.map (algebraMap K ℂ)
  have hQℂ_eq : Qℂ = (X - C (starRingEnd ℂ β)) * Rℂ := by
    have h1 := congrArg (Polynomial.map (algebraMap K ℂ)) hRK
    simpa [Qℂ, Rℂ, βcK, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] using h1
  have hBℂ_fac : B.map (algebraMap ℤ ℂ) = (X - C β) * Qℂ := by
    have h1 := congrArg (Polynomial.map (algebraMap K ℂ)) hQK
    rw [hBK_map, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h1
    exact h1
  have hRℂ_ne_β : Rℂ.eval β ≠ 0 := by
    intro h0
    have hmult1 := hB_pair.2.2.1
    have hfac3 : B.map (algebraMap ℤ ℂ) =
        (X - C β) * ((X - C (starRingEnd ℂ β)) * Rℂ) := by
      rw [hBℂ_fac, hQℂ_eq]
    rw [hfac3, rootMultiplicity_mul (hfac3 ▸ hB_pair.ne_zero),
      rootMultiplicity_X_sub_C_self] at hmult1
    have h2_ne : (X - C (starRingEnd ℂ β)) * Rℂ ≠ 0 :=
      right_ne_zero_of_mul (hfac3 ▸ hB_pair.ne_zero)
    have hR_ne0 : Rℂ ≠ 0 := right_ne_zero_of_mul h2_ne
    have hpos : 0 < ((X - C (starRingEnd ℂ β)) * Rℂ).rootMultiplicity β := by
      rw [rootMultiplicity_mul h2_ne]
      exact Nat.add_pos_right _ ((rootMultiplicity_pos hR_ne0).mpr h0)
    omega
  have hQℂ_ne_β : Qℂ.eval β ≠ 0 := by
    rw [hQℂ_eq, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr hB_pair.ne_conj) hRℂ_ne_β
  have hB₁_mem : B₁ ∈ K := by
    let S := LinearMap.funLeft ℂ ℂ Nat.succ
    let w : ℕ → ℂ := Polynomial.aeval S Qℂ bℂ
    have hBℂ_ann : Polynomial.aeval S (B.map (algebraMap ℤ ℂ)) bℂ = 0 := by
      rw [← hEℂ_char]
      exact (Eℂ.isSolution_iff_aeval_charPoly_apply).mp hEℂ_sol
    have hw_step : ∀ m : ℕ, w (m + 1) = β * w m := by
      intro m
      have h0 : Polynomial.aeval S ((X - C β) * Qℂ) bℂ m = 0 := by
        rw [← hBℂ_fac, hBℂ_ann, Pi.zero_apply]
      rw [map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        LinearMap.sub_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Pi.smul_apply, one_apply_eq_self, smul_eq_mul, sub_eq_zero] at h0
      exact h0
    have hw_eq : ∀ m : ℕ, w m = w 0 * β ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [hw_step m, ih, pow_succ]
        ring
    have herr_lim : Tendsto (fun m : ℕ ↦
        (bℂ m - (B₁ * β ^ m + B₂ * (starRingEnd ℂ β) ^ m)) / β ^ m)
        atTop (nhds 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hqb_pos.le hqb_lt).const_mul C_rem)
      filter_upwards [eventually_ge_atTop k₀] with m hm
      rw [sub_zero, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hβ_ne) m)]
      simpa only [mul_pow, mul_assoc] using hrem_bound m hm
    have hw_tendsto : Tendsto (fun m : ℕ ↦ w m / β ^ m) atTop (nhds (B₁ * Qℂ.eval β)) := by
      have herr := tendsto_aeval_shift_div_pow_zero Qℂ hβ_ne herr_lim
      have hlim := herr.add_const (B₁ * Qℂ.eval β)
      rw [zero_add] at hlim
      refine hlim.congr fun m ↦ ?_
      have hfun : bℂ = (fun n ↦ bℂ n - (B₁ * β ^ n + B₂ * (starRingEnd ℂ β) ^ n)) +
          (B₁ • (fun n ↦ β ^ n) + B₂ • (fun n ↦ (starRingEnd ℂ β) ^ n)) := by
        ext n
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hQ_conj : Polynomial.aeval S Qℂ (fun n ↦ (starRingEnd ℂ β) ^ n) m = 0 := by
        rw [aeval_shift_geom_apply, hQℂ_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self,
          zero_mul, zero_mul]
      have hlin : w m =
          Polynomial.aeval S Qℂ (fun n ↦ bℂ n - (B₁ * β ^ n + B₂ * (starRingEnd ℂ β) ^ n)) m +
            B₁ * Polynomial.aeval S Qℂ (fun n ↦ β ^ n) m := by
        dsimp only [w]
        conv_lhs => rw [hfun]
        rw [map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hQ_conj, mul_zero, add_zero]
      rw [hlin, aeval_shift_geom_apply, add_div]
      congr 1
      field_simp [pow_ne_zero m hβ_ne]
    have hw_const : Tendsto (fun m : ℕ ↦ w m / β ^ m) atTop (nhds (w 0)) := by
      refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [hw_eq m, mul_div_cancel_right₀ _ (pow_ne_zero m hβ_ne)]
    have hB₁_formula : B₁ * Qℂ.eval β = w 0 := tendsto_nhds_unique hw_tendsto hw_const
    rw [eq_div_of_mul_eq hQℂ_ne_β hB₁_formula]
    have hw0_mem : w 0 ∈ K := aeval_shift_mem_subalgebra K QK (fun n ↦ (b n : ℚ)) 0
    have hQβ_mem : Qℂ.eval β ∈ K := by
      have hev : Qℂ.eval β = algebraMap K ℂ (QK.eval βK) := by
        dsimp only [Qℂ, βK]
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hev]
      exact (QK.eval βK).2
    exact K.div_mem hw0_mem hQβ_mem
  have hB₁_ne : B₁ ≠ 0 := by
    intro hB₁_zero
    have hB₂_zero : B₂ = 0 := by rw [hB₂_eq, hB₁_zero, map_zero]
    let bQ : ℕ → ℚ := fun n ↦ (b n : ℚ)
    let μQ : ℚ[X] := LinearRecurrence.minCharPoly bQ
    let μℂ : ℂ[X] := μQ.map (algebraMap ℚ ℂ)
    have hbQ_sol : (LinearRecurrence.ofMonic (B.map (algebraMap ℤ ℚ))).IsSolution bQ := by
      have hmap := hB_sol.map (algebraMap ℤ ℚ)
      have hrec : (LinearRecurrence.ofMonic B).map (algebraMap ℤ ℚ) =
          LinearRecurrence.ofMonic (B.map (algebraMap ℤ ℚ)) := by
        rw [← LinearRecurrence.ofMonic_charPoly (R := ℚ) ((LinearRecurrence.ofMonic B).map _),
          LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hB_monic]
      rwa [hrec] at hmap
    have hμ_monic : μQ.Monic := LinearRecurrence.monic_minCharPoly hbQ_sol.isCFinite
    have hμℂ_monic : μℂ.Monic := hμ_monic.map _
    let S := LinearMap.funLeft ℂ ℂ Nat.succ
    have hμℂ_ann : Polynomial.aeval S μℂ bℂ = 0 := by
      have hsol_μ := LinearRecurrence.isSolution_minRecurrence hbQ_sol.isCFinite
      have hsol_ℂ := hsol_μ.map (algebraMap ℚ ℂ)
      have hann_ℂ := (((LinearRecurrence.minRecurrence bQ).map (algebraMap ℚ ℂ)
        ).isSolution_iff_aeval_charPoly_apply).mp hsol_ℂ
      rwa [LinearRecurrence.charPoly_map,
        LinearRecurrence.charPoly_minRecurrence hbQ_sol.isCFinite] at hann_ℂ
    have hR_ann : Polynomial.aeval S (X ^ k₀ * Rℂ) bℂ = 0 := by
      have hR_monic : Rℂ.Monic := by
        have hfac3 : (B.map (algebraMap ℤ ℂ)).Monic := hB_monic.map _
        have h3 : ((X - C β) * ((X - C (starRingEnd ℂ β)) * Rℂ)).Monic := by
          rwa [← hQℂ_eq, ← hBℂ_fac]
        exact (monic_X_sub_C _).of_mul_monic_left ((monic_X_sub_C _).of_mul_monic_left h3)
      have hθ_sol : ∀ θ ∈ S_rem,
          (LinearRecurrence.ofMonic Rℂ).IsSolution (fun m ↦ (P θ).eval (m : ℂ) * θ ^ m) := by
        intro θ hθ
        have hne1 : θ ≠ starRingEnd ℂ β := (Finset.mem_erase.mp hθ).1
        have hne2 : θ ≠ β := (Finset.mem_erase.mp (Finset.mem_erase.mp hθ).2).1
        have hθ0 : θ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hθ).2).2).1
        have hθr : θ ∈ Eℂ.charPoly.roots :=
          Multiset.mem_toFinset.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hθ).2).2).2
        have hmult_eq : Rℂ.rootMultiplicity θ = Eℂ.charPoly.rootMultiplicity θ := by
          have hfac3 : Eℂ.charPoly = (X - C β) * ((X - C (starRingEnd ℂ β)) * Rℂ) := by
            rw [hEℂ_char, hBℂ_fac, hQℂ_eq]
          have h1 : (X - C β).rootMultiplicity θ = 0 :=
            rootMultiplicity_eq_zero (by simpa [IsRoot.def, sub_eq_zero] using hne2)
          have h2 : (X - C (starRingEnd ℂ β)).rootMultiplicity θ = 0 :=
            rootMultiplicity_eq_zero (by simpa [IsRoot.def, sub_eq_zero] using hne1)
          rw [hfac3, rootMultiplicity_mul (hfac3 ▸ Eℂ.charPoly_monic.ne_zero),
            rootMultiplicity_mul (right_ne_zero_of_mul (hfac3 ▸ Eℂ.charPoly_monic.ne_zero)),
            h1, h2, zero_add, zero_add]
        have hdeg_lt :
            (P θ).degree < (LinearRecurrence.ofMonic Rℂ).charPoly.rootMultiplicity θ := by
          rw [LinearRecurrence.charPoly_ofMonic hR_monic, hmult_eq]
          exact hPdeg θ hθr hθ0
        exact (LinearRecurrence.ofMonic Rℂ).isSolution_eval_mul_pow hdeg_lt
      ext m
      rw [Pi.zero_apply, mul_comm, map_mul, mul_apply_eq_comp, map_pow, Polynomial.aeval_X,
        LinearRecurrence.funLeft_succ_pow_apply]
      have hshift_eq : (fun n : ℕ ↦ bℂ (n + k₀)) =
          fun n : ℕ ↦ ∑ θ ∈ S_rem, (P θ).eval ((n + k₀ : ℕ) : ℂ) * θ ^ (n + k₀) := by
        ext n
        have h1 := hdecomp (n + k₀) (Nat.le_add_left k₀ n)
        rw [hB₁_zero, hB₂_zero, zero_mul, zero_mul, add_zero, zero_add] at h1
        exact h1
      rw [hshift_eq]
      have hsol_sum : (LinearRecurrence.ofMonic Rℂ).IsSolution
          (fun n : ℕ ↦ ∑ θ ∈ S_rem, (P θ).eval ((n + k₀ : ℕ) : ℂ) * θ ^ (n + k₀)) := by
        have hmem : (fun n : ℕ ↦ ∑ θ ∈ S_rem, (P θ).eval ((n + k₀ : ℕ) : ℂ) * θ ^ (n + k₀)) ∈
            (LinearRecurrence.ofMonic Rℂ).solSpace := by
          have heq_sum :
              (fun n : ℕ ↦ ∑ θ ∈ S_rem, (P θ).eval ((n + k₀ : ℕ) : ℂ) * θ ^ (n + k₀)) =
              ∑ θ ∈ S_rem, fun n : ℕ ↦ (P θ).eval ((n + k₀ : ℕ) : ℂ) * θ ^ (n + k₀) := by
            ext n
            simp [Finset.sum_apply]
          rw [heq_sum]
          refine Submodule.sum_mem _ fun θ hθ ↦ ?_
          exact LinearRecurrence.shift_mem_solSpace
            (((LinearRecurrence.ofMonic Rℂ).is_sol_iff_mem_solSpace _).mp (hθ_sol θ hθ)) k₀
        exact ((LinearRecurrence.ofMonic Rℂ).is_sol_iff_mem_solSpace _).mpr hmem
      have hann := ((LinearRecurrence.ofMonic Rℂ).isSolution_iff_aeval_charPoly_apply).mp hsol_sum
      rw [LinearRecurrence.charPoly_ofMonic hR_monic] at hann
      exact congrFun hann m
    let g_raw : ℂ[X] := EuclideanDomain.gcd μℂ (X ^ k₀ * Rℂ)
    have hg_raw_ne : g_raw ≠ 0 :=
      fun h ↦ hμℂ_monic.ne_zero (eq_zero_of_zero_dvd (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    let gℂ : ℂ[X] := C g_raw.leadingCoeff⁻¹ * g_raw
    have hg_monic : gℂ.Monic := by
      have hlc : gℂ.leadingCoeff = 1 := by
        dsimp only [gℂ]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_raw_ne)
      exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ le_rfl hlc
    have hg_ann : Polynomial.aeval S gℂ bℂ = 0 := by
      have hraw_ann : Polynomial.aeval S g_raw bℂ = 0 := by
        dsimp only [g_raw]
        rw [EuclideanDomain.gcd_eq_gcd_ab μℂ (X ^ k₀ * Rℂ), mul_comm μℂ, mul_comm (X ^ k₀ * Rℂ),
          map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          hμℂ_ann, hR_ann, map_zero, map_zero, add_zero]
      dsimp only [gℂ]
      rw [map_mul, mul_apply_eq_comp, hraw_ann, map_zero]
    have hg_dvd_raw : gℂ ∣ g_raw := by
      refine ⟨C g_raw.leadingCoeff, ?_⟩
      dsimp only [gℂ]
      rw [mul_comm (C g_raw.leadingCoeff⁻¹), mul_assoc, ← C_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_raw_ne), map_one, mul_one]
    have hg_dvd : gℂ ∣ μℂ := hg_dvd_raw.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_not_root : ¬ gℂ.IsRoot β := by
      intro hr
      have hdvd2 : gℂ ∣ X ^ k₀ * Rℂ := hg_dvd_raw.trans (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨Q', hQ'⟩ := hdvd2
      have h0 : (X ^ k₀ * Rℂ).eval β = 0 := by
        rw [hQ', eval_mul, hr.eq_zero, zero_mul]
      rw [eval_mul, eval_pow, eval_X] at h0
      exact mul_ne_zero (pow_ne_zero k₀ hβ_ne) hRℂ_ne_β h0
    have hg_deg_lt : gℂ.natDegree < μℂ.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd hg_dvd hμℂ_monic.ne_zero
      refine lt_of_le_of_ne hle fun heq_deg ↦ ?_
      have heq_poly : gℂ = μℂ := by
        obtain ⟨q, hq⟩ := hg_dvd
        have hq_monic : q.Monic := hg_monic.of_mul_monic_left (hq ▸ hμℂ_monic)
        have hdeg_mul : μℂ.natDegree = gℂ.natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hg_monic.ne_zero hq_monic.ne_zero]
        have hq_deg0 : q.natDegree = 0 := by omega
        have hq_eq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_monic hq_deg0
        rw [hq, hq_eq1, mul_one]
      exact hg_not_root (heq_poly ▸ hβ_min)
    obtain ⟨L, hL⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
    have hL_rat : ∀ r : ℚ, L (r : ℂ) = r := fun r ↦ by
      have := LinearMap.congr_fun hL r
      simpa [Algebra.linearMap_apply] using this
    have hL_mul_rat : ∀ (z : ℂ) (r : ℚ), L (z * (r : ℂ)) = L z * r := fun z r ↦ by
      have hsmul : z * (r : ℂ) = r • z := by
        rw [Algebra.smul_def, mul_comm, eq_ratCast]
      rw [hsmul, map_smul, smul_eq_mul, mul_comm]
    let F : LinearRecurrence ℚ := ⟨gℂ.natDegree, fun i ↦ L (-gℂ.coeff i)⟩
    have hF_sol : F.IsSolution bQ := by
      intro m
      have hstep := ((LinearRecurrence.ofMonic gℂ).isSolution_iff_aeval_charPoly_apply).mpr
        (by rwa [LinearRecurrence.charPoly_ofMonic hg_monic]) m
      simp only [LinearRecurrence.ofMonic_order] at hstep
      have hstep' : (bQ (m + gℂ.natDegree) : ℂ) =
          ∑ i : Fin gℂ.natDegree, (-gℂ.coeff i) * (bQ (m + i) : ℂ) := by
        dsimp only [bℂ] at hstep
        simp only [bQ, Rat.cast_intCast]
        exact hstep
      have hL_eq := congrArg L hstep'
      rw [hL_rat, map_sum] at hL_eq
      change bQ (m + gℂ.natDegree) = ∑ i : Fin gℂ.natDegree, L (-gℂ.coeff i) * bQ (m + i)
      rw [hL_eq]
      exact Finset.sum_congr rfl fun i _ ↦ hL_mul_rat (-gℂ.coeff i) (bQ (m + i))
    have hord_le : (LinearRecurrence.minRecurrence bQ).order ≤ F.order :=
      LinearRecurrence.minRecurrence_order_le hF_sol
    rw [LinearRecurrence.minRecurrence_order, ← hμ_monic.natDegree_map (algebraMap ℚ ℂ)] at hord_le
    change μℂ.natDegree ≤ gℂ.natDegree at hord_le
    omega
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hlogqb_neg : Real.log q_b < 0 := Real.log_neg hqb_pos hqb_lt
  set δ_b : ℝ := max (1 / 2 : ℝ) (Real.log q_b / Real.log ‖β‖ + 1)
  have hδ_pos : 0 < δ_b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_lt : δ_b < 1 := by
    refine max_lt (by norm_num) ?_
    have hdiv_neg : Real.log q_b / Real.log ‖β‖ < 0 := div_neg_of_neg_of_pos hlogqb_neg hlogβ_pos
    linarith
  have hqb_le_rpow : ∀ m : ℕ, (q_b * ‖β‖) ^ m ≤ ‖β‖ ^ (δ_b * (m : ℝ)) := by
    intro m
    have hq_le : q_b * ‖β‖ ≤ ‖β‖ ^ δ_b := by
      have h1 : Real.log (q_b * ‖β‖) ≤ δ_b * Real.log ‖β‖ := by
        rw [Real.log_mul hqb_pos.ne' (norm_pos_iff.mpr hβ_ne).ne']
        have h2 : Real.log q_b / Real.log ‖β‖ + 1 ≤ δ_b := le_max_right _ _
        have h4 : (Real.log q_b / Real.log ‖β‖ + 1) * Real.log ‖β‖ =
            Real.log q_b + Real.log ‖β‖ := by
          field_simp [hlogβ_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_right h2 hlogβ_pos.le]
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hβ_ne), mul_comm (Real.log ‖β‖) δ_b,
        ← Real.exp_log (mul_pos hqb_pos (norm_pos_iff.mpr hβ_ne))]
      exact Real.exp_le_exp.mpr h1
    calc (q_b * ‖β‖) ^ m ≤ (‖β‖ ^ δ_b) ^ m :=
          pow_le_pow_left₀ (mul_nonneg hqb_pos.le (norm_nonneg β)) hq_le m
      _ = ‖β‖ ^ (δ_b * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg β)]
  refine ⟨B₁, δ_b, C_rem + 1, k₀, hB₁_ne, hB₁_mem, hδ_pos, hδ_lt, by linarith, fun m hm ↦ ?_⟩
  rw [← hB₂_eq]
  calc ‖(b m : ℂ) - (B₁ * β ^ m + B₂ * (starRingEnd ℂ β) ^ m)‖
      ≤ C_rem * (q_b * ‖β‖) ^ m := hrem_bound m hm
    _ ≤ (C_rem + 1) * (q_b * ‖β‖) ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hqbR_pos.le m)
    _ ≤ (C_rem + 1) * ‖β‖ ^ (δ_b * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (hqb_le_rpow m) (by linarith)

/-! ### 4. Baker–Wüstholz Lower Bound on `‖B₁ β^m + conj(B₁) conj(β)^m‖`
(`\eqref{e:komplexkorlat1}`) -/

private lemma isAlgebraic_starRingEnd {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (starRingEnd ℂ z) := by
  obtain ⟨p, hp0, hpz⟩ := hz
  refine ⟨p, hp0, ?_⟩
  have hconj_hom : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
    RingHom.ext_rat _ _
  rw [Polynomial.aeval_def, ← hconj_hom, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpz,
    map_zero]

/-- **Baker–Wüstholz lower bound on the oscillatory dominant pair (`\eqref{e:komplexkorlat1}`)**:
When `B₁ ≠ 0` and `β` (`1 < ‖β‖`) are algebraic over `ℚ` and `starRingEnd ℂ β / β` is not a root
of unity, there exist `c₆ > 0`, `c₇ > 0`, and `M₀ : ℕ` such that for all `m ≥ M₀`,
`‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) ≤ ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖`
and `‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ c₇ * ‖β‖ ^ m`. -/
theorem exists_baker_lower_bound_complex_pair {B₁ β : ℂ} (hB₁_ne : B₁ ≠ 0)
    (hB₁_alg : IsAlgebraic ℚ B₁) (hβ_alg : IsAlgebraic ℚ β) (hβ_gt : 1 < ‖β‖)
    (hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β)) :
    ∃ (c₆ c₇ : ℝ) (M₀ : ℕ),
      0 < c₆ ∧ 0 < c₇ ∧
      ∀ m ≥ M₀,
        ‖β‖ ^ ((m : ℝ) - c₆ * Real.log m) ≤
          ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ∧
        ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ c₇ * ‖β‖ ^ m := by
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hβ_gt
    linarith
  have hβc_ne : starRingEnd ℂ β ≠ 0 := star_ne_zero.mpr hβ_ne
  have hB₁c_ne : starRingEnd ℂ B₁ ≠ 0 := star_ne_zero.mpr hB₁_ne
  obtain ⟨u₁, hu₁_def⟩ : ∃ x : ℂ, x = -B₁ / starRingEnd ℂ B₁ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂_def⟩ : ∃ x : ℂ, x = β / starRingEnd ℂ β := ⟨_, rfl⟩
  have hu₁_ne : u₁ ≠ 0 := hu₁_def ▸ div_ne_zero (neg_ne_zero.mpr hB₁_ne) hB₁c_ne
  have hu₂_ne : u₂ ≠ 0 := hu₂_def ▸ div_ne_zero hβ_ne hβc_ne
  have hu₁_alg : IsAlgebraic ℚ u₁ := by
    rw [hu₁_def, div_eq_mul_inv]
    exact hB₁_alg.neg.mul (isAlgebraic_starRingEnd hB₁_alg).inv
  have hu₂_alg : IsAlgebraic ℚ u₂ := by
    rw [hu₂_def, div_eq_mul_inv]
    exact hβ_alg.mul (isAlgebraic_starRingEnd hβ_alg).inv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({u₁, u₂} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact hu₁_alg.isIntegral
      · exact hu₂_alg.isIntegral
  let K := IntermediateField.adjoin ℚ ({u₁, u₂} : Set ℂ)
  let : NumberField K := {}
  let u₁K : K := ⟨u₁, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let u₂K : K := ⟨u₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let αK : Fin 2 → K := ![u₁K, u₂K]
  have hαK_ne : ∀ i : Fin 2, αK i ≠ 0 := by
    intro i
    fin_cases i
    · intro h0
      exact hu₁_ne (congrArg Subtype.val h0)
    · intro h0
      exact hu₂_ne (congrArg Subtype.val h0)
  let C_mult : ℝ := NumberField.bakerWustholzMultConst (algebraMap K ℂ) αK
  have hC_pos : 0 < C_mult := NumberField.bakerWustholzMultConst_pos (algebraMap K ℂ) αK
  have hnot_u₂_fin : ¬ IsOfFinOrder u₂ := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hinv : (starRingEnd ℂ β / β) ^ k = 1 := by
      have h1 : (u₂⁻¹) ^ k = 1 := by rw [inv_pow, hpow, inv_one]
      simpa [hu₂_def, inv_div] using h1
    exact hnot_conj (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hinv⟩)
  have hex_prod_one : ∀ m₁ m₂ : ℕ, u₁ * u₂ ^ m₁ = 1 → u₁ * u₂ ^ m₂ = 1 → m₁ = m₂ := by
    have haux : ∀ a b : ℕ, a ≤ b → u₁ * u₂ ^ a = 1 → u₁ * u₂ ^ b = 1 → a = b := by
      intro a b hle h1 h2
      by_contra hne
      have hsub_pos : 0 < b - a := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
      have hpow : u₂ ^ (b - a) = 1 := by
        have hpow_b : u₂ ^ b = u₂ ^ a * u₂ ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        rw [hpow_b, ← mul_assoc, h1, one_mul] at h2
        exact h2
      exact hnot_u₂_fin (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, hsub_pos, hpow⟩)
    intro m₁ m₂ h1 h2
    rcases le_total m₁ m₂ with hle | hge
    · exact haux m₁ m₂ hle h1 h2
    · exact (haux m₂ m₁ hge h2 h1).symm
  have hM₁ : ∃ M₁ : ℕ, 2 ≤ M₁ ∧ ∀ m ≥ M₁, u₁ * u₂ ^ m ≠ 1 := by
    by_cases hex : ∃ m₀ : ℕ, u₁ * u₂ ^ m₀ = 1
    · obtain ⟨m₀, hm₀⟩ := hex
      exact ⟨max (m₀ + 1) 2, le_max_right _ _, fun m hm heq ↦
        by have := hex_prod_one m₀ m hm₀ heq; omega⟩
    · push Not at hex
      exact ⟨2, le_rfl, fun m _ ↦ hex m⟩
  obtain ⟨M₁, hM₁_ge2, hprod_ne1⟩ := hM₁
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hB₁_pos : 0 < ‖B₁‖ := norm_pos_iff.mpr hB₁_ne
  set c₆ : ℝ := (2 * C_mult + |Real.log ‖B₁‖| + C_mult) / Real.log ‖β‖ + 1
  have hc₆_pos : 0 < c₆ := by
    have : 0 ≤ (2 * C_mult + |Real.log ‖B₁‖| + C_mult) / Real.log ‖β‖ := by positivity
    dsimp only [c₆]
    linarith
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨c₆, 2 * ‖B₁‖, max M₁ (max M₂ 3), hc₆_pos, by positivity, fun m hm ↦ ?_⟩
  have hm_ge_M₁ : M₁ ≤ m := le_of_max_le_left hm
  have hm_ge_M₂ : M₂ ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  have hm_ge_3 : 3 ≤ m := le_of_max_le_right (le_of_max_le_right hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
    have hm_ge_e : Real.exp 1 ≤ (m : ℝ) := hM₂.le.trans (Nat.cast_le.mpr hm_ge_M₂)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm_ge_e
  have hupper : ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ ≤ 2 * ‖B₁‖ * ‖β‖ ^ m := by
    calc ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖
        ≤ ‖B₁ * β ^ m‖ + ‖starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := norm_add_le _ _
      _ = ‖B₁‖ * ‖β‖ ^ m + ‖B₁‖ * ‖β‖ ^ m := by
          simp only [norm_mul, norm_pow, Complex.norm_conj]
      _ = 2 * ‖B₁‖ * ‖β‖ ^ m := by ring
  refine ⟨?_, hupper⟩
  let b_vec : Fin 2 → ℤ := ![1, (m : ℤ)]
  have hprod_eq : (∏ i : Fin 2, algebraMap K ℂ (αK i) ^ b_vec i) = u₁ * u₂ ^ m := by
    simp [Fin.prod_univ_two, αK, u₁K, u₂K, b_vec]
  have hBW := NumberField.bakerWustholz_norm_prod_zpow_sub_one (algebraMap K ℂ) αK hαK_ne b_vec
    (by rw [hprod_eq]; exact hprod_ne1 m hm_ge_M₁)
  rw [hprod_eq] at hBW
  have hsup_eq : ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) = (m : ℝ) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ (b_vec i).natAbs) = m := by
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp only [b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.natAbs_one, Int.natAbs_natCast]
      omega
    rw [hsup]
  have hmax_eq : max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) =
      (m : ℝ) := by
    rw [hsup_eq]
    exact max_eq_right (by exact_mod_cast (by omega : 1 ≤ m))
  rw [hmax_eq] at hBW
  have hdecomp : B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m =
      (-starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) * (u₁ * u₂ ^ m - 1) := by
    rw [hu₁_def, hu₂_def, div_pow, mul_sub, mul_one]
    field_simp [hB₁c_ne, pow_ne_zero m hβc_ne]
    ring
  have hnorm_fac : ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ =
      ‖B₁‖ * ‖β‖ ^ m * ‖u₁ * u₂ ^ m - 1‖ := by
    rw [hdecomp, norm_mul, norm_mul, norm_neg, Complex.norm_conj, norm_pow, Complex.norm_conj]
  have hlow_prod : ‖B₁‖ * ‖β‖ ^ m * (Real.exp 1 * (m : ℝ)) ^ (-C_mult) ≤
      ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := by
    rw [hnorm_fac]
    exact mul_le_mul_of_nonneg_left hBW (by positivity)
  have hlow_pos : 0 < ‖B₁‖ * ‖β‖ ^ m * (Real.exp 1 * (m : ℝ)) ^ (-C_mult) := by
    have : 0 < Real.exp 1 * (m : ℝ) := mul_pos (Real.exp_pos 1) hm_pos
    positivity
  have hlog_step : Real.log ‖B₁‖ + (m : ℝ) * Real.log ‖β‖ -
      C_mult * (1 + Real.log (m : ℝ)) ≤
      Real.log ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := by
    have hlog := Real.log_le_log hlow_pos hlow_prod
    rw [Real.log_mul (mul_ne_zero hB₁_pos.ne' (pow_ne_zero m (norm_pos_iff.mpr hβ_ne).ne'))
      (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hm_pos) _).ne',
      Real.log_mul hB₁_pos.ne' (pow_ne_zero m (norm_pos_iff.mpr hβ_ne).ne'),
      Real.log_pow, Real.log_rpow (mul_pos (Real.exp_pos 1) hm_pos),
      Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp] at hlog
    linarith
  have hexp_bound : ((m : ℝ) - c₆ * Real.log m) * Real.log ‖β‖ ≤
      Real.log ‖B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m‖ := by
    have hc₆_mul : c₆ * Real.log ‖β‖ =
        (2 * C_mult + |Real.log ‖B₁‖| + C_mult) + Real.log ‖β‖ := by
      dsimp only [c₆]
      field_simp [hlogβ_pos.ne']
    have h1 : Real.log ‖B₁‖ ≥ -|Real.log ‖B₁‖| := neg_abs_le _
    have h2 : C_mult * (1 + Real.log (m : ℝ)) ≤ 2 * C_mult * Real.log (m : ℝ) := by nlinarith
    have h3 : |Real.log ‖B₁‖| ≤ |Real.log ‖B₁‖| * Real.log (m : ℝ) := by
      nlinarith [abs_nonneg (Real.log ‖B₁‖)]
    have h4 : 0 ≤ (C_mult + Real.log ‖β‖) * Real.log (m : ℝ) := by positivity
    have h_expand : ((m : ℝ) - c₆ * Real.log m) * Real.log ‖β‖ =
        (m : ℝ) * Real.log ‖β‖ - (c₆ * Real.log ‖β‖) * Real.log m := by ring
    rw [h_expand, hc₆_mul]
    linarith
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hβ_ne),
    mul_comm (Real.log ‖β‖) ((m : ℝ) - c₆ * Real.log m),
    ← Real.exp_log (lt_of_lt_of_le hlow_pos hlow_prod)]
  exact Real.exp_le_exp.mpr hexp_bound

/-! ### 5. Non-Vanishing of the 3-Term Dominant Difference (`\Gamma \neq 0`) -/

/-- **Non-vanishing of the 3-term dominant difference (`\Gamma \neq 0`)**:
If `A₁ ≠ 0`, `B₁ ≠ 0`, `1 < |α|`, `1 < ‖β‖`, and `starRingEnd ℂ β / β` is not a root of unity,
then there exists `N₀ : ℕ` such that for all `n ≥ N₀` and all `m : ℕ`,
`(A₁ : ℂ) * (α : ℂ) ^ n ≠ B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m`. -/
theorem exists_dominant_three_term_ne_zero {A₁ : ℝ} {B₁ : ℂ} {α : ℝ} {β : ℂ}
    (hA₁_ne : A₁ ≠ 0) (hB₁_ne : B₁ ≠ 0) (hα_gt : 1 < |α|) (hβ_gt : 1 < ‖β‖)
    (hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ,
      (A₁ : ℂ) * (α : ℂ) ^ n ≠ B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m := by
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hα_gt
    linarith
  have hαℂ_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_ne
  have hA₁ℂ_ne : (A₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA₁_ne
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hβ_gt
    linarith
  have hβc_ne : starRingEnd ℂ β ≠ 0 := star_ne_zero.mpr hβ_ne
  have hB₁c_ne : starRingEnd ℂ B₁ ≠ 0 := star_ne_zero.mpr hB₁_ne
  let uα : ℂˣ := Units.mk0 (α : ℂ) hαℂ_ne
  let uβ : ℂˣ := Units.mk0 β hβ_ne
  let uβc : ℂˣ := Units.mk0 (starRingEnd ℂ β) hβc_ne
  let Γ₀ : Subgroup ℂˣ := Subgroup.closure ({uα, uβ, uβc} : Set ℂˣ)
  have hΓ₀_fg : Γ₀.FG := by
    let guα : Γ₀ := ⟨uα, Subgroup.subset_closure (by simp)⟩
    let guβ : Γ₀ := ⟨uβ, Subgroup.subset_closure (by simp)⟩
    let guβc : Γ₀ := ⟨uβc, Subgroup.subset_closure (by simp)⟩
    let S_gen : Finset Γ₀ := {1, guα, guβ, guβc, guα⁻¹, guβ⁻¹, guβc⁻¹}
    have hinv_closed : ∀ g : Γ₀, g ∈ Subsemigroup.closure (S_gen : Set Γ₀) →
        g⁻¹ ∈ Subsemigroup.closure (S_gen : Set Γ₀) := by
      intro g hg
      induction hg using Subsemigroup.closure_induction with
      | mem y hy =>
        simp only [S_gen, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [inv_one]
          exact Subsemigroup.subset_closure (by simp [S_gen])
        · exact Subsemigroup.subset_closure (by simp [S_gen])
        · exact Subsemigroup.subset_closure (by simp [S_gen])
        · exact Subsemigroup.subset_closure (by simp [S_gen])
        · rw [inv_inv]
          exact Subsemigroup.subset_closure (by simp [S_gen])
        · rw [inv_inv]
          exact Subsemigroup.subset_closure (by simp [S_gen])
        · rw [inv_inv]
          exact Subsemigroup.subset_closure (by simp [S_gen])
      | mul a b _ _ iha ihb =>
        rw [mul_inv_rev]
        exact Subsemigroup.mul_mem _ ihb iha
    refine ⟨S_gen, ?_⟩
    rw [Subsemigroup.eq_top_iff']
    rintro ⟨x, hx⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact Subsemigroup.subset_closure (by simp [S_gen, guα])
      · exact Subsemigroup.subset_closure (by simp [S_gen, guβ])
      · exact Subsemigroup.subset_closure (by simp [S_gen, guβc])
    | one => exact Subsemigroup.subset_closure (by simp [S_gen])
    | mul a b _ _ iha ihb => exact Subsemigroup.mul_mem _ iha ihb
    | inv a _ iha => exact hinv_closed _ iha
  let coeffs : Fin 2 → ℂ := ![B₁ / (A₁ : ℂ), starRingEnd ℂ B₁ / (A₁ : ℂ)]
  have hcoeffs : ∀ i : Fin 2, coeffs i ≠ 0 := by
    intro i
    fin_cases i
    · exact div_ne_zero hB₁_ne hA₁ℂ_ne
    · exact div_ne_zero hB₁c_ne hA₁ℂ_ne
  let solSet : Set (Fin 2 → Γ₀) :=
    {x : Fin 2 → Γ₀ | TauCeti.IsNondegenerateSolution coeffs (fun i ↦ ((x i : ℂˣ) : ℂ))}
  have hsolSet_fin : solSet.Finite :=
    TauCeti.hasFiniteNondegenerateSolutions_of_fg hΓ₀_fg 2 coeffs hcoeffs
  let toRatio : (Fin 2 → Γ₀) → ℂ := fun x ↦ ((x 0 : ℂˣ) : ℂ) / ((x 1 : ℂˣ) : ℂ)
  have hratio_fin : (toRatio '' solSet).Finite := hsolSet_fin.image toRatio
  have hnot_conj_inv : ¬ IsOfFinOrder (β / starRingEnd ℂ β) := by
    intro hfin_inv
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_inv
    have h1 : (starRingEnd ℂ β / β) ^ k = 1 := by
      have h2 : ((β / starRingEnd ℂ β)⁻¹) ^ k = 1 := by rw [inv_pow, hpow, inv_one]
      simpa [inv_div] using h2
    exact hnot_conj (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, h1⟩)
  have hinj_m : Function.Injective (fun m : ℕ ↦ (β / starRingEnd ℂ β) ^ m) := by
    have haux : ∀ a b : ℕ, a ≤ b →
        (β / starRingEnd ℂ β) ^ a = (β / starRingEnd ℂ β) ^ b → a = b := by
      intro a b hle h12
      by_contra hne
      have hsub_pos : 0 < b - a := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
      have hpow : (β / starRingEnd ℂ β) ^ (b - a) = 1 := by
        have hmul : (β / starRingEnd ℂ β) ^ b =
            (β / starRingEnd ℂ β) ^ a * (β / starRingEnd ℂ β) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        have hne0 : (β / starRingEnd ℂ β) ^ a ≠ 0 :=
          pow_ne_zero a (div_ne_zero hβ_ne hβc_ne)
        apply mul_left_cancel₀ hne0
        rw [← hmul, h12, mul_one]
      exact hnot_conj_inv (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, hsub_pos, hpow⟩)
    intro m₁ m₂ h12
    rcases le_total m₁ m₂ with hle | hge
    · exact haux m₁ m₂ hle h12
    · exact (haux m₂ m₁ hge h12.symm).symm
  let M_set : Set ℕ :=
    {m : ℕ | ∃ n : ℕ,
      (A₁ : ℂ) * (α : ℂ) ^ n = B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m}
  have hM_sub : (fun m : ℕ ↦ (β / starRingEnd ℂ β) ^ m) '' M_set ⊆ toRatio '' solSet := by
    rintro _ ⟨m, ⟨n, hnm⟩, rfl⟩
    let x₀ : Γ₀ := ⟨uβ ^ m * uα⁻¹ ^ n,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) m)
        (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) n)⟩
    let x₁ : Γ₀ := ⟨uβc ^ m * uα⁻¹ ^ n,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) m)
        (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) n)⟩
    let x : Fin 2 → Γ₀ := ![x₀, x₁]
    refine ⟨x, ?_, ?_⟩
    · change TauCeti.IsNondegenerateSolution coeffs (fun i ↦ ((x i : ℂˣ) : ℂ))
      rw [TauCeti.isNondegenerateSolution_fin_two_iff]
      simp only [x, x₀, x₁, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        uα, uβ, uβc, Units.val_mk0]
      have hc0 : B₁ / (A₁ : ℂ) * (β ^ m * ((α : ℂ)⁻¹) ^ n) ≠ 0 :=
        mul_ne_zero (div_ne_zero hB₁_ne hA₁ℂ_ne)
          (mul_ne_zero (pow_ne_zero m hβ_ne) (pow_ne_zero n (inv_ne_zero hαℂ_ne)))
      have hc1 : starRingEnd ℂ B₁ / (A₁ : ℂ) * ((starRingEnd ℂ β) ^ m * ((α : ℂ)⁻¹) ^ n) ≠ 0 :=
        mul_ne_zero (div_ne_zero hB₁c_ne hA₁ℂ_ne)
          (mul_ne_zero (pow_ne_zero m hβc_ne) (pow_ne_zero n (inv_ne_zero hαℂ_ne)))
      refine ⟨?_, hc0, hc1⟩
      have hmul := congrArg (fun z : ℂ ↦ z * ((α : ℂ)⁻¹) ^ n / (A₁ : ℂ)) hnm
      have hα_cancel : (A₁ : ℂ) * (α : ℂ) ^ n * ((α : ℂ)⁻¹) ^ n / (A₁ : ℂ) = 1 := by
        rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hαℂ_ne), mul_one,
          div_self hA₁ℂ_ne]
      rw [hα_cancel, add_mul, add_div] at hmul
      convert hmul.symm using 2 <;> ring
    · simp only [toRatio, x, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Units.val_mul, Units.val_pow_eq_pow_val, uβ, uβc, Units.val_mk0,
        div_pow]
      have hden : ((uα⁻¹ ^ n : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      field_simp [hden, pow_ne_zero m hβc_ne]
  have hM_fin : M_set.Finite :=
    Set.Finite.of_finite_image (hratio_fin.subset hM_sub) hinj_m.injOn
  have hinj_n : ∀ m : ℕ, Function.Injective
      (fun n : ℕ ↦ (A₁ : ℂ) * (α : ℂ) ^ n) := by
    intro _ n₁ n₂ h12
    have hnorm := congrArg norm h12
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow] at hnorm
    have hpow_eq : |α| ^ n₁ = |α| ^ n₂ := mul_left_cancel₀ (abs_ne_zero.mpr hA₁_ne) hnorm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hpow_eq (pow_lt_pow_right₀ hα_gt hlt).ne
    · exact absurd hpow_eq (pow_lt_pow_right₀ hα_gt hgt).ne'
  let N_set : Set ℕ :=
    {n : ℕ | ∃ m : ℕ,
      (A₁ : ℂ) * (α : ℂ) ^ n = B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m}
  have hN_sub : (fun n : ℕ ↦ (A₁ : ℂ) * (α : ℂ) ^ n) '' N_set ⊆
      (fun m : ℕ ↦ B₁ * β ^ m + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ m) '' M_set := by
    rintro _ ⟨n, ⟨m, hnm⟩, rfl⟩
    exact ⟨m, ⟨n, hnm⟩, hnm.symm⟩
  have hN_fin : N_set.Finite :=
    Set.Finite.of_finite_image ((hM_fin.image _).subset hN_sub) (hinj_n 0).injOn
  obtain ⟨N₀, hN₀⟩ := hN_fin.bddAbove.exists_ge 0
  refine ⟨N₀ + 1, fun n hn m hnm ↦ ?_⟩
  have hmem : n ∈ N_set := ⟨m, hnm⟩
  have hle := hN₀.2 n hmem
  omega

end Papers.arxiv_2111_11081
