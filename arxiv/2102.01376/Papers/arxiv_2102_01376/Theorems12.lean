module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Dubinin, "Some remarks on rotation
   theorems for complex polynomials", arXiv:2102.01376, https://arxiv.org/abs/2102.01376.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.GoryainovMercer
public import Papers.arxiv_2102_01376.Prelims

/-!
# Theorems 1 and 2 for Complex Polynomial Rotation

This module formalizes Dubinin's first two rotation theorems for complex polynomials whose zeros
lie in the closed unit disk, together with their equality cases, coefficient-derivative cross
bound, and the deductions of the earlier coefficient-ratio rotation lower bound.

## Main declarations

- `Papers.arxiv_2102_01376.theorem_1`: sharp boundary rotation estimate involving $P(z)$ and
  $c_0, c_n$.
- `Papers.arxiv_2102_01376.theorem_1_equality`: equality attainment at $z = 1$ for polynomials
  with one interior root and $n - 1$ unit-circle roots distinct from $1$.
- `Papers.arxiv_2102_01376.lambdaRot_ge_coeff_ratio_of_theorem_1`: deduction of the
  coefficient-ratio lower bound directly from `theorem_1`.
- `Papers.arxiv_2102_01376.theorem_2`: second-order boundary rotation estimate involving
  $c_0, c_1, c_{n-1}, c_n$.
- `Papers.arxiv_2102_01376.theorem_2_equality`: equality when every root lies on the unit
  circle.
- `Papers.arxiv_2102_01376.norm_coeff_cross_le_sq_sub`: Mercer-type coefficient bound
  $\|\overline{c}_n c_1 - c_0 \overline{c}_{n-1}\| \le \|c_n\|^2 - \|c_0\|^2$.
- `Papers.arxiv_2102_01376.coeff_ratio_le_theorem_2_rhs`: comparison showing the lower bound
  of `theorem_2` dominates the coefficient-ratio lower bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.01376v1`, lines 77–148):
- Section 2, Theorem 1, equation (5): `theorem_1`.
- Section 2, Theorem 1, equation (6): `theorem_1_equality`.
- Section 2, lines 114–118 (deduction of (4) from (5)): `lambdaRot_ge_coeff_ratio_of_theorem_1`.
- Section 2, Theorem 2, equation (8) (and Footnote 1): `theorem_2`.
- Section 2, Theorem 2, equality case (line 123): `theorem_2_equality`.
- Section 2, line 147: `norm_coeff_cross_le_sq_sub`.
- Section 2, line 148 (deduction of (4) from (8)): `coeff_ratio_le_theorem_2_rhs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_01376

open Complex Metric Polynomial Set
open PaperLib
open scoped ComplexConjugate Polynomial Topology

private lemma ne_zero_of_natDegree_eq_of_one_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) : p ≠ 0 := by
  rintro rfl
  simp at hp_deg
  omega

private lemma coeff_natDegree_ne_zero {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) : p.coeff n ≠ 0 := by
  rw [← hp_deg, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0

/-- Sharp boundary rotation inequality relating the normalized rotation functional $\Lambda(P, z)$
to $P(z)$, $c_0$, and $c_n$: for a degree-$n$ polynomial $P$ ($n \ge 1$) with all zeros in
$\{\|w\| \le 1\}$, and any $\|z\| = 1$ with $P(z) \ne 0$,
$\left\|(\Lambda(P, z) + 1) \frac{\overline{c_0} P(z)}{c_n z^n \overline{P(z)}} - 1\right\| \le
\Lambda(P, z)$. -/
theorem theorem_1 {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ‖((lambdaRot p n z + 1 : ℝ) : ℂ) *
        (starRingEnd ℂ (p.coeff 0) * p.eval z /
          (p.coeff n * z ^ n * starRingEnd ℂ (p.eval z))) - 1‖ ≤
      lambdaRot p n z := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  let q : ℂ[X] := tildePoly p z
  have hq_deg : q.natDegree = n := (tildePoly_natDegree hz0).trans hp_deg
  have hq0 : q ≠ 0 := tildePoly_ne_zero hp0 hz0
  have hq_roots : ∀ α ∈ q.roots, ‖α‖ ≤ 1 := tildePoly_roots_norm_le_one hz hroots
  have hq1 : q.eval 1 ≠ 0 := by simpa [q] using hpz
  have hq_c0 : q.coeff 0 = p.coeff 0 := by simp [q]
  have hq_cn : q.coeff n = p.coeff n * z ^ n := by simp [q]
  have hq_ev1 : q.eval 1 = p.eval z := by simp [q]
  have hq_lam : lambdaRot q n 1 = lambdaRot p n z := by
    rw [lambdaRot_tildePoly, mul_one]
  let f : ℂ → ℂ := fun w ↦ w * polyBlaschkeFixedOne q w
  have hf : Complex.IsSchwarzMap f := isSchwarzMap_mul_polyBlaschkeFixedOne q
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    rw [one_mul, polyBlaschkeFixedOne_one]
  have hdf : HasDerivWithinAt f ((lambdaRot p n z + 1 : ℝ) : ℂ) (ball (0 : ℂ) 1) 1 := by
    have hd := (hasDerivAt_mul_polyBlaschkeFixedOne hq_deg hq0 hq_roots hq1 norm_one
      hq1).hasDerivWithinAt (s := ball (0 : ℂ) 1)
    rw [polyBlaschkeFixedOne_one, mul_one, hq_lam] at hd
    exact hd
  have hgor := Complex.norm_deriv_zero_sub_inv_le_of_hasDerivWithinAt_ball hf hf1 hdf
  have hc_nonneg : 0 ≤ lambdaRot p n z := lambdaRot_nonneg hp_deg hp0 hroots hz hpz
  have hc_pos : 0 < lambdaRot p n z + 1 := by linarith
  set c : ℂ := ((lambdaRot p n z + 1 : ℝ) : ℂ) with hc_def
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hnorm_c : ‖c‖ = lambdaRot p n z + 1 := by
    rw [hc_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hmul := mul_le_mul_of_nonneg_left hgor hc_pos.le
  rw [← hnorm_c, ← norm_mul, mul_sub, mul_inv_cancel₀ hc_ne] at hmul
  have hrhs : ‖c‖ * (1 - ‖c‖⁻¹) = lambdaRot p n z := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ (hnorm_c ▸ hc_pos.ne'), hnorm_c]
    ring
  rw [hrhs] at hmul
  have hd0 : deriv f 0 = p.coeff 0 * starRingEnd ℂ (p.eval z) /
      (starRingEnd ℂ (p.coeff n * z ^ n) * p.eval z) := by
    dsimp only [f]
    rw [deriv_mul_polyBlaschkeFixedOne_zero hq_deg hq0 hq_roots hq1, hq_c0, hq_cn, hq_ev1]
  have hconj_eq : starRingEnd ℂ (c * deriv f 0 - 1) =
      c * (starRingEnd ℂ (p.coeff 0) * p.eval z /
        (p.coeff n * z ^ n * starRingEnd ℂ (p.eval z))) - 1 := by
    rw [hd0, map_sub, map_one, map_mul, map_div₀, map_mul, map_mul,
      starRingEnd_self_apply, starRingEnd_self_apply,
      show starRingEnd ℂ c = c from Complex.conj_ofReal _]
  rwa [← Complex.norm_conj, hconj_eq] at hmul

/-- Equality attainment in `theorem_1` at $z = 1$ for polynomials having one root $\alpha_1$ in the
open unit disk and $n - 1$ roots on the unit circle distinct from $1$. -/
theorem theorem_1_equality {n : ℕ} (hn : 1 ≤ n) {α₁ : ℂ} (hα₁ : ‖α₁‖ < 1)
    {α : Fin (n - 1) → ℂ} (hα : ∀ k, ‖α k‖ = 1 ∧ α k ≠ 1) :
    let p := (Polynomial.X - Polynomial.C α₁) * ∏ k, (Polynomial.X - Polynomial.C (α k))
    p.natDegree = n ∧ (∀ β ∈ p.roots, ‖β‖ ≤ 1) ∧ p.eval 1 ≠ 0 ∧
      ‖((lambdaRot p n 1 + 1 : ℝ) : ℂ) *
          (starRingEnd ℂ (p.coeff 0) * p.eval 1 /
            (p.coeff n * (1 : ℂ) ^ n * starRingEnd ℂ (p.eval 1))) - 1‖ =
        lambdaRot p n 1 := by
  intro p
  set p₁ : ℂ[X] := Polynomial.X - Polynomial.C α₁
  set p₂ : ℂ[X] := ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (α k))
  have hp_eq : p = p₁ * p₂ := rfl
  have hp₁_monic : p₁.Monic := Polynomial.monic_X_sub_C α₁
  have hp₂_monic : p₂.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun k _ ↦ Polynomial.monic_X_sub_C (α k)
  have hp₂_deg : p₂.natDegree = n - 1 := by simp [p₂]
  have hp₁_ne : p₁ ≠ 0 := hp₁_monic.ne_zero
  have hp₂_ne : p₂ ≠ 0 := hp₂_monic.ne_zero
  have hp_ne : p ≠ 0 := (hp₁_monic.mul hp₂_monic).ne_zero
  have hp_deg : p.natDegree = n := by
    rw [hp_eq, Polynomial.natDegree_mul hp₁_ne hp₂_ne, Polynomial.natDegree_X_sub_C, hp₂_deg]
    omega
  have hp₂_roots_norm : ∀ β ∈ p₂.roots, ‖β‖ = 1 := by
    intro β hβ
    have hev : p₂.eval β = 0 := (Polynomial.mem_roots hp₂_ne).mp hβ
    have hprod : ∏ k : Fin (n - 1), (β - α k) = 0 := by
      simpa [p₂, Polynomial.eval_prod] using hev
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
    rw [sub_eq_zero.mp hk]
    exact (hα k).1
  have hp_roots_add : p.roots = {α₁} + p₂.roots := by
    rw [hp_eq, Polynomial.roots_mul hp_ne, Polynomial.roots_X_sub_C]
  have hroots_le : ∀ β ∈ p.roots, ‖β‖ ≤ 1 := by
    intro β hβ
    rw [hp_roots_add, Multiset.mem_add, Multiset.mem_singleton] at hβ
    rcases hβ with rfl | hβ₂
    · exact hα₁.le
    · exact (hp₂_roots_norm β hβ₂).le
  have hp1 : p.eval 1 ≠ 0 := by
    have h1 : (1 : ℂ) - α₁ ≠ 0 := fun h0 ↦ by
      have ha1 : α₁ = 1 := (sub_eq_zero.mp h0).symm
      rw [ha1, norm_one] at hα₁
      exact lt_irrefl 1 hα₁
    have h2 : ∏ k : Fin (n - 1), ((1 : ℂ) - α k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (Ne.symm (hα k).2)
    simpa [p, Polynomial.eval_mul, Polynomial.eval_prod] using mul_ne_zero h1 h2
  refine ⟨hp_deg, hroots_le, hp1, ?_⟩
  have hint_roots : interiorRoots p = {α₁} := by
    classical
    rw [interiorRoots_def, hp_roots_add, Multiset.filter_add]
    have hf1 : ({α₁} : Multiset ℂ).filter (fun β ↦ ‖β‖ < 1) = {α₁} := by
      simp [hα₁]
    have hf2 : p₂.roots.filter (fun β ↦ ‖β‖ < 1) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro β hβ
      have hmem := Multiset.mem_filter.mp hβ
      linarith [hp₂_roots_norm β hmem.1]
    rw [hf1, hf2, add_zero]
  have hfun_eq : (fun w ↦ w * polyBlaschkeFixedOne p w) = Complex.goryainovExtremal α₁ := by
    ext w
    rw [polyBlaschkeFixedOne_apply, Complex.blaschkeProduct_def, coe_phaseFixedOne, hint_roots,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_singleton,
      Multiset.prod_singleton, Complex.blaschkeFactor_def, Complex.goryainovExtremal_apply]
  have hd_bl : HasDerivAt (Complex.goryainovExtremal α₁) ((lambdaRot p n 1 + 1 : ℝ) : ℂ) 1 := by
    have hd := hasDerivAt_mul_polyBlaschkeFixedOne hp_deg hp_ne hroots_le hp1 norm_one hp1
    rw [hfun_eq, polyBlaschkeFixedOne_one, mul_one] at hd
    exact hd
  set c_real : ℝ := 1 + (1 - ‖α₁‖ ^ 2) / ‖1 - α₁‖ ^ 2 with hc_real_def
  have hc_eq : ((lambdaRot p n 1 + 1 : ℝ) : ℂ) = (c_real : ℂ) :=
    hd_bl.unique (Complex.hasDerivAt_goryainovExtremal_one hα₁)
  have heq_gor := Complex.norm_deriv_zero_sub_inv_eq_of_goryainovExtremal hα₁
  rw [← hfun_eq, ← hc_real_def, ← hc_eq] at heq_gor
  have hc_pos : 0 < lambdaRot p n 1 + 1 := by
    linarith [lambdaRot_nonneg hp_deg hp_ne hroots_le norm_one hp1]
  set c : ℂ := ((lambdaRot p n 1 + 1 : ℝ) : ℂ) with hc_def
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hnorm_c : ‖c‖ = lambdaRot p n 1 + 1 := by
    rw [hc_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hmul := congrArg (‖c‖ * ·) heq_gor
  rw [← norm_mul, mul_sub, mul_inv_cancel₀ hc_ne] at hmul
  have hrhs : ‖c‖ * (1 - ‖c‖⁻¹) = lambdaRot p n 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ (hnorm_c ▸ hc_pos.ne'), hnorm_c]
    ring
  rw [hrhs] at hmul
  have hd0 : deriv (fun w ↦ w * polyBlaschkeFixedOne p w) 0 =
      p.coeff 0 * starRingEnd ℂ (p.eval 1) / (starRingEnd ℂ (p.coeff n) * p.eval 1) :=
    deriv_mul_polyBlaschkeFixedOne_zero hp_deg hp_ne hroots_le hp1
  have hconj_eq : starRingEnd ℂ (c * deriv (fun w ↦ w * polyBlaschkeFixedOne p w) 0 - 1) =
      c * (starRingEnd ℂ (p.coeff 0) * p.eval 1 /
        (p.coeff n * (1 : ℂ) ^ n * starRingEnd ℂ (p.eval 1))) - 1 := by
    rw [hd0, map_sub, map_one, map_mul, map_div₀, map_mul, map_mul,
      starRingEnd_self_apply, starRingEnd_self_apply,
      show starRingEnd ℂ c = c from Complex.conj_ofReal _, one_pow, mul_one]
  rwa [← Complex.norm_conj, hconj_eq] at hmul

/-- Deduction of the coefficient-ratio rotation lower bound directly from `theorem_1`. -/
theorem lambdaRot_ge_coeff_ratio_of_theorem_1 {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp_deg : p.natDegree = n) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z ≠ 0) :
    (‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖) ≤ lambdaRot p n z := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hcn_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr (coeff_natDegree_ne_zero hp_deg hp0)
  have hsum_pos : 0 < ‖p.coeff n‖ + ‖p.coeff 0‖ := by positivity
  have ht1 := theorem_1 hn hp_deg hroots hz hpz
  set w : ℂ := ((lambdaRot p n z + 1 : ℝ) : ℂ) *
    (starRingEnd ℂ (p.coeff 0) * p.eval z /
      (p.coeff n * z ^ n * starRingEnd ℂ (p.eval z))) with hw_def
  have hrev : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rwa [norm_one, norm_sub_rev] at h
  have hc_nonneg : 0 ≤ lambdaRot p n z := lambdaRot_nonneg hp_deg hp0 hroots hz hpz
  have hc1_nonneg : 0 ≤ lambdaRot p n z + 1 := by linarith
  have hnorm_w : ‖w‖ = (lambdaRot p n z + 1) * (‖p.coeff 0‖ / ‖p.coeff n‖) := by
    rw [hw_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc1_nonneg,
      norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
      norm_pow, hz, one_pow, mul_one]
    have hpz_norm : ‖p.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr hpz
    field_simp [hpz_norm]
  have hineq : 1 - (lambdaRot p n z + 1) * (‖p.coeff 0‖ / ‖p.coeff n‖) ≤ lambdaRot p n z := by
    linarith [hrev, ht1]
  have hmul := mul_le_mul_of_nonneg_right hineq hcn_pos.le
  have hlin : ‖p.coeff n‖ - ‖p.coeff 0‖ ≤ lambdaRot p n z * (‖p.coeff n‖ + ‖p.coeff 0‖) := by
    have hcn_ne : ‖p.coeff n‖ ≠ 0 := hcn_pos.ne'
    field_simp [hcn_ne] at hmul
    linarith
  exact (div_le_iff₀ hsum_pos).mpr hlin

/-- Second-order boundary rotation inequality involving $c_0, c_1, c_{n-1}, c_n$: for a degree-$n$
polynomial $P$ ($n \ge 1$) with all zeros in $\{\|w\| \le 1\}$, and any $\|z\| = 1$ with
$P(z) \ne 0$,
$\frac{2 (\|c_0\| - \|c_n\|)^2}{\|c_n\|^2 - \|c_0\|^2 +
\|\overline{c_n} c_1 - c_0 \overline{c_{n-1}}\|} \le \Lambda(P, z)$. -/
theorem theorem_2 {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
        (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
          ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖) ≤
      lambdaRot p n z := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  by_cases h_eq : ‖p.coeff 0‖ = ‖p.coeff n‖
  · rw [h_eq, sub_self, sq, mul_zero, mul_zero, zero_div]
    exact lambdaRot_nonneg hp_deg hp0 hroots hz hpz
  · have hcn_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr (coeff_natDegree_ne_zero hp_deg hp0)
    have hc_le : ‖p.coeff 0‖ ≤ ‖p.coeff n‖ := norm_coeff_zero_le_norm_coeff_natDegree hp_deg hroots
    have hc_lt : ‖p.coeff 0‖ < ‖p.coeff n‖ := lt_of_le_of_ne hc_le h_eq
    let f : ℂ → ℂ := fun w ↦ w * polyBlaschke p w
    have hf : Complex.IsSchwarzMap f := isSchwarzMap_mul_polyBlaschke p
    have hd0 : deriv f 0 = p.coeff 0 / starRingEnd ℂ (p.coeff n) :=
      deriv_mul_polyBlaschke_zero hp_deg hp0 hroots
    have hnorm_d0 : ‖deriv f 0‖ = ‖p.coeff 0‖ / ‖p.coeff n‖ := by
      rw [hd0, norm_div, Complex.norm_conj]
    have hrot : ‖deriv f 0‖ ≠ 1 := by
      rw [hnorm_d0]
      intro h
      rw [div_eq_one_iff_eq hcn_pos.ne'] at h
      exact h_eq h
    have hfz : ‖f z‖ = 1 := by
      dsimp only [f]
      rw [norm_mul, hz, one_mul, norm_polyBlaschke_eq_one p (mem_sphere_zero_iff_norm.mpr hz)]
    have hf_diff : DifferentiableAt ℂ f z := differentiableAt_id.mul
      ((analyticOnNhd_polyBlaschke p z (mem_closedBall_zero_iff.mpr hz.le)).differentiableAt)
    have hdm :=
      Complex.dubinin_mercer_boundary_schwarz_le_of_differentiableAt hf hrot hz hfz hf_diff
    have hnorm_dz : ‖deriv f z‖ = lambdaRot p n z + 1 :=
      norm_deriv_mul_polyBlaschke_eq_lambdaRot_add_one hp_deg hp0 hroots hz hpz
    have hd2 : ‖iteratedDeriv 2 f 0 / 2‖ =
        ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ / ‖p.coeff n‖ ^ 2 := by
      dsimp only [f]
      rw [iteratedDeriv_two_mul_polyBlaschke_zero_div_two hn hp_deg hroots, norm_div, norm_pow,
        Complex.norm_conj, mul_comm (p.coeff 1) (starRingEnd ℂ (p.coeff n))]
    rw [hnorm_dz, hnorm_d0, hd2] at hdm
    have hsq_pos : 0 < ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 := by
      nlinarith [norm_nonneg (p.coeff 0), norm_nonneg (p.coeff n)]
    have hden_pos : 0 < ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
        ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
          p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ := by
      positivity
    have hfrac : 2 * (1 - ‖p.coeff 0‖ / ‖p.coeff n‖) ^ 2 /
          (1 - (‖p.coeff 0‖ / ‖p.coeff n‖) ^ 2 +
            ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
              p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ / ‖p.coeff n‖ ^ 2) =
        2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
          (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
            ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
              p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖) := by
      have hcn_ne : ‖p.coeff n‖ ≠ 0 := hcn_pos.ne'
      have hden_ne : ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
          ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ ≠ 0 := hden_pos.ne'
      have hden2_ne : 1 - (‖p.coeff 0‖ / ‖p.coeff n‖) ^ 2 +
          ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ / ‖p.coeff n‖ ^ 2 ≠ 0 := by
        have hpos1 : 0 < 1 - (‖p.coeff 0‖ / ‖p.coeff n‖) ^ 2 := by
          have hlt1 : ‖p.coeff 0‖ / ‖p.coeff n‖ < 1 := (div_lt_one hcn_pos).mpr hc_lt
          nlinarith [div_nonneg (norm_nonneg (p.coeff 0)) hcn_pos.le]
        positivity
      field_simp [hcn_ne, hden_ne, hden2_ne]
      ring
    rw [hfrac] at hdm
    linarith

/-- Equality holds in `theorem_2` when every zero of $P$ lies on the unit circle. -/
theorem theorem_2_equality {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
        (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
          ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖) =
      lambdaRot p n z := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hroots_le : ∀ α ∈ p.roots, ‖α‖ ≤ 1 := fun α hα ↦ (hroots α hα).le
  have hc_eq : ‖p.coeff 0‖ = ‖p.coeff n‖ :=
    (norm_coeff_zero_eq_norm_coeff_natDegree_iff hp_deg hp0 hroots_le).mpr hroots
  have hlam : lambdaRot p n z = 0 :=
    (lambdaRot_eq_zero_iff_forall_root_norm_eq_one hp_deg hp0 hroots_le hz hpz).mpr hroots
  rw [hc_eq, hlam]
  simp

/-- Mercer-type coefficient cross-term bound: for a degree-$n$ polynomial $P$ ($n \ge 1$) with all
zeros in $\{\|w\| \le 1\}$,
$\|\overline{c_n} c_1 - c_0 \overline{c_{n-1}}\| \le \|c_n\|^2 - \|c_0\|^2$. -/
theorem norm_coeff_cross_le_sq_sub {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 - p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ ≤
      ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_of_one_le hn hp_deg
  have hcn_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr (coeff_natDegree_ne_zero hp_deg hp0)
  have hm := Complex.norm_iteratedDeriv_two_div_two_le_one_sub_sq_norm_deriv_zero
    (isSchwarzMap_mul_polyBlaschke p)
  rw [iteratedDeriv_two_mul_polyBlaschke_zero_div_two hn hp_deg hroots,
    deriv_mul_polyBlaschke_zero hp_deg hp0 hroots, norm_div, norm_div, norm_pow,
    Complex.norm_conj, mul_comm (p.coeff 1) (starRingEnd ℂ (p.coeff n))] at hm
  have hcn2_pos : 0 < ‖p.coeff n‖ ^ 2 := sq_pos_of_pos hcn_pos
  have hmul := mul_le_mul_of_nonneg_right hm hcn2_pos.le
  have hcn_ne : ‖p.coeff n‖ ≠ 0 := hcn_pos.ne'
  field_simp [hcn_ne] at hmul
  linarith

/-- Comparison showing that the lower bound of `theorem_2` is at least the coefficient-ratio lower
bound $(\|c_n\| - \|c_0\|) / (\|c_n\| + \|c_0\|)$. -/
theorem coeff_ratio_le_theorem_2_rhs {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp_deg : p.natDegree = n)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) :
    (‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖) ≤
      2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
        (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
          ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
            p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖) := by
  by_cases h_eq : ‖p.coeff 0‖ = ‖p.coeff n‖
  · simp [h_eq]
  · have hc_le : ‖p.coeff 0‖ ≤ ‖p.coeff n‖ := norm_coeff_zero_le_norm_coeff_natDegree hp_deg hroots
    have hc_lt : ‖p.coeff 0‖ < ‖p.coeff n‖ := lt_of_le_of_ne hc_le h_eq
    have hsum_pos : 0 < ‖p.coeff n‖ + ‖p.coeff 0‖ := by
      linarith [norm_nonneg (p.coeff 0), norm_nonneg (p.coeff n)]
    have hsq_pos : 0 < ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 := by
      nlinarith [norm_nonneg (p.coeff 0), norm_nonneg (p.coeff n)]
    have hcross : ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
        p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ ≤ ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 :=
      norm_coeff_cross_le_sq_sub hn hp_deg hroots
    have hden_pos : 0 < ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
        ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
          p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ := by
      positivity
    have hden_le : ‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
        ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
          p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖ ≤
        2 * (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2) := by
      linarith
    have hdiv_le : 2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
          (2 * (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2)) ≤
        2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 /
          (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2 +
            ‖starRingEnd ℂ (p.coeff n) * p.coeff 1 -
              p.coeff 0 * starRingEnd ℂ (p.coeff (n - 1))‖) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hlhs_eq : (‖p.coeff n‖ - ‖p.coeff 0‖) / (‖p.coeff n‖ + ‖p.coeff 0‖) =
        2 * (‖p.coeff 0‖ - ‖p.coeff n‖) ^ 2 / (2 * (‖p.coeff n‖ ^ 2 - ‖p.coeff 0‖ ^ 2)) := by
      field_simp [hsum_pos.ne', hsq_pos.ne']
      ring
    rwa [hlhs_eq]

end Papers.arxiv_2102_01376
