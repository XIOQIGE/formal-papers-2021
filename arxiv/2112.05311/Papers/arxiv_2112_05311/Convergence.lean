module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Tomohiro Sogabe, "Adaptive
   projected SOR algorithms for nonnegative quadratic programming", arXiv:2112.05311,
   https://arxiv.org/abs/2112.05311. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05311.Defs

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Convergence Theory for PSOR and APSOR on SPD and SPSD Nonnegative QPs

Convergence theorems for the Projected SOR (PSOR) and Adaptive Projected SOR (APSOR) methods
from Section 2, Section 3.2, and Appendix A of Yuto Miyatake and Tomohiro Sogabe,
*"Adaptive projected SOR algorithms for nonnegative quadratic programming"* (`arXiv:2112.05311`,
submitted 2021-12-09):

1. **Mangasarian's Lemma**: equivalence between KKT / linear
   complementarity solutions of `(P1)` and projected-gradient fixed points for some or all
   `α > 0` under positive diagonal scaling `E` (`mangasarian_lemma`).
2. **Strictly convex (`PosDef`) convergence**:
   global convergence of `apsorIter` when `ω k ∈ [ε_ω, M_ω] ⊂ (0, 2)`
   (`apsorIter_tendsto_of_posDef`), constant-parameter specialization
   (`psorIter_tendsto_of_posDef`), and exact `ω ∈ (0, 2)` characterization
   (`psorIter_spd_converges_iff_mem_Ioo`).
3. **Positive semidefinite (`PosSemidef`) convergence**: global convergence of `apsorIter` and
`psorIter` for all feasible
   SPSD problems with positive diagonal entries and nonempty optimal set `X*` under safeguarded
   parameters `ω k ∈ [ε_ω, M_ω] ⊂ (0, 2)` via the Luo–Tseng polyhedral Hoffman error bound
   (`apsorIter_tendsto_of_posSemidef`, `psorIter_tendsto_of_posSemidef`), together with the exact
   `ω ∈ (0, 2)` characterization (`psorIter_spsd_converges_iff_mem_Ioo`).
4. **Limit dependence witness (`\label{sec:psor}` remark)**: concrete singular `Fin 2` witness
   demonstrating dependence of the PSOR limit on both `ω` and `x₀`
   (`exists_spsd_psor_limit_depends_on_omega_and_init`).

## Source correspondence

`draft_nqp.tex` (`arXiv:2112.05311`):

- `\label{lemma:ma77}`: `mangasarian_lemma`.
- `\label{thm:convergence2}`: `apsorIter_tendsto_of_posDef`.
- `\label{thm:psor_spd}`: `psorIter_tendsto_of_posDef`, `psorIter_spd_converges_iff_mem_Ioo`.
- `\label{rem:semi}`: `apsorIter_tendsto_of_posSemidef`.
- `\label{thm:psor_spsd}`: `psorIter_tendsto_of_posSemidef`,
  `psorIter_spsd_converges_iff_mem_Ioo`.
- Section 2 limit-dependence remark (`L327`): `exists_spsd_psor_limit_depends_on_omega_and_init`.

## Formalization Notes

See `README.md#formalization-notes` for documented compiled-source discrepancies in
Theorem 1 (quantifier scope over `(b, x₀)`) and Theorem 2 (nonemptiness of `X*`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05311

open Filter Matrix Set
open scoped BigOperators Topology RealInnerProductSpace

/-! ### Shared Algebraic, Monotonicity & Counterexample Helpers -/

section Helpers

private lemma posSemidef_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hA.isHermitian.eq i) j

private lemma step_h_le_of_le {ω M : ℝ} (hωM : ω ≤ M) (hM2 : M < 2) :
    2 * ω / (2 - ω) ≤ 2 * M / (2 - M) := by
  have h2ω : 0 < 2 - ω := by linarith
  have h2M : 0 < 2 - M := by linarith
  rw [div_le_div_iff₀ h2ω h2M]
  nlinarith

private lemma apsorIter_shift {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    apsorIter A b ω x₀ (k + 1) =
      apsorIter A b (fun j ↦ ω (j + 1)) (apsorIter A b ω x₀ 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [apsorIter_succ, ih]
    exact (apsorIter_succ A b (fun j ↦ ω (j + 1)) (apsorIter A b ω x₀ 1) k).symm

private lemma isLCPSolution_iff_isQPPrimalOpt {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i)
    (b x : ι → ℝ) :
    Complementarity.IsLCPSolution A (-b) x ↔
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x := by
  rw [← psorStep_eq_self_iff_isLCPSolution hdiag b one_pos x,
    ← psorStep_eq_self_iff_isQPPrimalOpt hA hdiag b one_pos x]

private lemma qpObj_le_psorSingleStep_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) {ω : ℝ} (hω : ω < 0)
    {x : ι → ℝ} {i : ι} (hii : 0 < A i i) (hxi : 0 ≤ x i) :
    Optimization.qpObj A (-b) x ≤
      Optimization.qpObj A (-b) (psorSingleStep A b ω x i) := by
  let vSor : ℝ := sorSingleStep A b ω x i i
  let v : ℝ := psorSingleStep A b ω x i i
  let u : ι → ℝ := psorSingleStep A b ω x i
  have hu_sub : ∀ j : ι, (u - x) j = if j = i then v - x i else 0 := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [u, v]
    · simp [u, hj]
  have h1 : (-b + A *ᵥ x) ⬝ᵥ (u - x) = (A *ᵥ x - b) i * (v - x i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [hu_sub i, ite_true, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    · intro j _ hji; simp [hu_sub j, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (u - x) ⬝ᵥ (A *ᵥ (u - x)) = A i i * (v - x i) ^ 2 := by
    have hAu : (A *ᵥ (u - x)) i = A i i * (v - x i) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [hu_sub i]
      · intro j _ hji; simp [hu_sub j, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [hu_sub i, hAu]; ring
    · intro j _ hji; simp [hu_sub j, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hgrad : (A *ᵥ x - b) i = -(A i i / ω) * (vSor - x i) := by
    have hmulVec : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ A i j * x j) (Finset.mem_univ i)]
    simp only [vSor, sorSingleStep_apply_self, Pi.sub_apply, hmulVec]
    field_simp [hii.ne', hω.ne]
    ring
  have hdiff := Optimization.qpObj_sub_eq hA (-b) x u
  rw [h1, h2, hgrad, ← mul_assoc (1 / 2 : ℝ) (A i i)] at hdiff
  have hid : -(A i i / ω) * (vSor - x i) * (v - x i) + (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 =
      A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 + (A i i / ω) * (v - x i) * (v - vSor) := by
    field_simp [hω.ne]; ring
  rw [hid] at hdiff
  have hv_def : v = max vSor 0 := by
    simp [v, vSor, psorSingleStep_apply_self, sorSingleStep_apply_self]
  have hterm1 : 0 ≤ A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 := by
    have hinv : 1 / ω < 0 := one_div_neg.mpr hω
    exact mul_nonneg (mul_nonneg hii.le (by linarith)) (sq_nonneg _)
  have hterm2 : 0 ≤ (A i i / ω) * (v - x i) * (v - vSor) := by
    by_cases hv : 0 ≤ vSor
    · rw [hv_def, max_eq_left hv, sub_self, mul_zero]
    · push Not at hv
      have hv0 : v = 0 := hv_def.trans (max_eq_right hv.le)
      rw [hv0, zero_sub, zero_sub, mul_assoc]
      have hdiv : A i i / ω ≤ 0 := div_nonpos_of_nonneg_of_nonpos hii.le hω.le
      have hprod : (-x i) * (-vSor) ≤ 0 := by
        rw [neg_mul_neg]
        exact mul_nonpos_of_nonneg_of_nonpos hxi hv.le
      exact mul_nonneg_of_nonpos_of_nonpos hdiv hprod
  linarith

private lemma qpObj_le_psorStep_of_nonpos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    {ω : ℝ} (hω : ω ≤ 0) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Optimization.qpObj A (-b) x ≤ Optimization.qpObj A (-b) (psorStep A b ω x) := by
  rcases hω.eq_or_lt with rfl | hneg
  · have hfix : psorStep A b 0 x = x := by
      have hsingle : ∀ (y : ι → ℝ), (∀ j, 0 ≤ y j) → ∀ i,
          psorSingleStep A b 0 y i = y := fun y hy i ↦ by
        ext j
        by_cases hj : j = i <;> simp [hj, hy]
      have hfold : ∀ (l : List ι) (y : ι → ℝ), (∀ j, 0 ≤ y j) →
          l.foldl (psorSingleStep A b 0) y = y := fun l ↦ by
        induction l with
        | nil => intro y _; rfl
        | cons a t ih => intro y hy; rw [List.foldl_cons, hsingle y hy a, ih y hy]
      rw [psorStep_def]; exact hfold _ x hx
    rw [hfix]
  · have hfold : ∀ (l : List ι) (y : ι → ℝ), (∀ j, 0 ≤ y j) →
        Optimization.qpObj A (-b) y ≤
          Optimization.qpObj A (-b) (l.foldl (psorSingleStep A b ω) y) := fun l ↦ by
      induction l with
      | nil => intro y _; exact le_rfl
      | cons a t ih =>
        intro y hy
        rw [List.foldl_cons]
        have hy1 := qpObj_le_psorSingleStep_of_neg hA b hneg (hdiag a) (hy a)
        have hy_nn : ∀ j, 0 ≤ psorSingleStep A b ω y a j := fun j ↦ by
          by_cases hj : j = a
          · subst hj; rw [psorSingleStep_apply_self]; exact le_max_right _ _
          · rw [psorSingleStep_apply_ne _ _ _ _ hj]; exact hy j
        exact hy1.trans (ih _ hy_nn)
    rw [psorStep_def]; exact hfold _ x hx

private lemma exists_nonopt_lim_psorIter_of_nonpos {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hdiag : ∀ i, 0 < A i i) {ω : ℝ} (hω : ω ≤ 0) :
    ∃ x₀ : ι → ℝ, (∀ i, 0 ≤ x₀ i) ∧
      {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-0) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty ∧
      ¬ ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-0) (-1 : Matrix ι ι ℝ) 0 xStar ∧
        Filter.Tendsto (psorIter A 0 ω x₀) Filter.atTop (𝓝 xStar) := by
  have hSymm : A.IsSymm := posSemidef_isSymm hA
  let i₀ : ι := Classical.arbitrary ι
  let x₀ : ι → ℝ := Pi.single i₀ 1
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ by by_cases hi : i = i₀ <;> simp [x₀, hi]
  have h0_opt : Optimization.IsQPPrimalOpt A (-0) (-1 : Matrix ι ι ℝ) 0 0 := by
    refine ⟨fun i ↦ by simp, fun q _ ↦ ?_⟩
    rw [Optimization.qpObj_zero, Optimization.qpObj_def, neg_zero, zero_dotProduct, zero_add]
    have hnn : 0 ≤ q ⬝ᵥ (A *ᵥ q) := by simpa using hA.dotProduct_mulVec_nonneg q
    linarith
  refine ⟨x₀, hx₀_nn, ⟨0, h0_opt⟩, ?_⟩
  rintro ⟨xStar, hxStar, htend⟩
  have hV_nondec : ∀ k, Optimization.qpObj A (-0) x₀ ≤
      Optimization.qpObj A (-0) (psorIter A 0 ω x₀ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [psorIter_succ]
      exact ih.trans (qpObj_le_psorStep_of_nonpos hSymm hdiag 0 hω
        (psorIter_nonneg A 0 ω x₀ (Or.inr hx₀_nn)))
  have hV_lim : Optimization.qpObj A (-0) x₀ ≤ Optimization.qpObj A (-0) xStar :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((Optimization.continuous_qpObj A (-0)).tendsto xStar |>.comp htend) hV_nondec
  have hV_star_le : Optimization.qpObj A (-0) xStar ≤ Optimization.qpObj A (-0) 0 :=
    hxStar.le_of_feasible fun i ↦ by simp
  have hV_x0 : Optimization.qpObj A (-0) x₀ = (1 / 2 : ℝ) * A i₀ i₀ := by
    simp [Optimization.qpObj_def, x₀, dotProduct, mulVec, Pi.single_apply]
  rw [hV_x0] at hV_lim
  rw [Optimization.qpObj_zero] at hV_star_le
  have hpos : 0 < (1 / 2 : ℝ) * A i₀ i₀ := mul_pos (by norm_num) (hdiag i₀)
  exact absurd (hpos.trans_le (hV_lim.trans hV_star_le)) (lt_irrefl 0)

private lemma psorStep_zero_below_max {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ) {ω : ℝ} (hω_pos : 0 < ω)
    {i₀ : ι} {x : ι → ℝ} (hx_lt : ∀ j, j < i₀ → x j = 0)
    (hx_top : ∀ j, j < i₀ → b j - A j i₀ * x i₀ ≤ 0) (hi₀_max : ∀ k, k ≤ i₀)
    {j : ι} (hj : j < i₀) :
    psorStep A b ω x j = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [psorStep_apply]
    have hsum1 : ∑ k ∈ Finset.univ.filter (· < j), A j k *
        psorStep A b ω x k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkj := (Finset.mem_filter.mp hk).2
        rw [ih k hkj (hkj.trans hj), mul_zero]
    have hsum2 : ∑ k ∈ Finset.univ.filter (j < ·), A j k * x k = A j i₀ * x i₀ := by
      refine Finset.sum_eq_single i₀ ?_ ?_
      · intro k hk hki
        have hk_le : k ≤ i₀ := hi₀_max k
        have hk_lt : k < i₀ := lt_of_le_of_ne hk_le hki
        rw [hx_lt k hk_lt, mul_zero]
      · intro hi0
        exact False.elim (hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    have hnonpos : (1 - ω) * x j + (ω / A j j) * (b j - 0 - A j i₀ * x i₀) ≤ 0 := by
      rw [hx_lt j hj, mul_zero, zero_add]
      have hdiv : 0 ≤ ω / A j j := div_nonneg hω_pos.le (hdiag j).le
      have hdiff : b j - 0 - A j i₀ * x i₀ ≤ 0 := by linarith [hx_top j hj]
      exact mul_nonpos_of_nonneg_of_nonpos hdiv hdiff
    simpa [hsum1, hsum2] using hnonpos

private lemma exists_nonconv_psorIter_of_ge_two {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hdiag : ∀ i, 0 < A i i) {ω : ℝ} (hω2 : 2 ≤ ω) :
    ∃ b : ι → ℝ,
      {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty ∧
      ¬ ∃ xStar : ι → ℝ,
        Filter.Tendsto (psorIter A b ω 0) Filter.atTop (𝓝 xStar) := by
  have hω_pos : 0 < ω := by linarith
  let i₀ : ι := Finset.univ.max' Finset.univ_nonempty
  have hi₀_max : ∀ k : ι, k ≤ i₀ := fun k ↦ Finset.le_max' Finset.univ k (Finset.mem_univ k)
  let b : ι → ℝ := fun j ↦ if j = i₀ then A i₀ i₀ else -(|A j i₀| * ω + 1)
  have hb_lt : ∀ j, j < i₀ → b j ≤ 0 := fun j hj ↦ by
    simp only [b, hj.ne, ↓reduceIte]
    nlinarith [abs_nonneg (A j i₀), hω_pos]
  have hopt_witness : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 (Pi.single i₀ 1) := by
    rw [← isLCPSolution_iff_isQPPrimalOpt hA hdiag b, Complementarity.isLCPSolution_iff]
    refine ⟨fun j ↦ by by_cases hj : j = i₀ <;> simp [hj], fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simp [b]
      · simp only [Pi.add_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
          Matrix.col_apply, Pi.neg_apply, b, hj, ↓reduceIte]
        nlinarith [neg_le_abs (A j i₀), abs_nonneg (A j i₀), hω2]
    · by_cases hj : j = i₀
      · subst hj; simp [b]
      · simp [hj]
  have hsum2_top : Finset.univ.filter (i₀ < ·) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact hi₀_max k
  have hstep0 : psorStep A b ω 0 = Pi.single i₀ ω := by
    have hlt : ∀ j, j < i₀ → psorStep A b ω 0 j = 0 := fun j hj ↦
      psorStep_zero_below_max hdiag b hω_pos (fun _ _ ↦ rfl)
        (fun k hk ↦ by simpa using hb_lt k hk) hi₀_max hj
    ext j
    rcases lt_trichotomy j i₀ with hji | rfl | hij
    · simp [hlt j hji, hji.ne]
    · rw [psorStep_apply]
      have hsum1 : ∑ k ∈ Finset.univ.filter (· < i₀), A i₀ k *
          psorStep A b ω 0 k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hlt k (Finset.mem_filter.mp hk).2, mul_zero]
      rw [hsum1, hsum2_top, Finset.sum_empty, sub_zero]
      simp [b, div_mul_cancel₀ _ (hdiag i₀).ne', max_eq_left hω_pos.le]
    · exact False.elim (lt_irrefl i₀ (lt_of_lt_of_le hij (hi₀_max j)))
  have hstep1 : psorStep A b ω (Pi.single i₀ ω) = 0 := by
    have hlt : ∀ j, j < i₀ → psorStep A b ω (Pi.single i₀ ω) j = 0 := fun j hj ↦
      psorStep_zero_below_max hdiag b hω_pos (fun k hk ↦ Pi.single_eq_of_ne hk.ne _)
        (fun k hk ↦ by
          simp only [b, hk.ne, ↓reduceIte, Pi.single_eq_same]
          nlinarith [neg_le_abs (A k i₀), hω_pos]) hi₀_max hj
    ext j
    rcases lt_trichotomy j i₀ with hji | rfl | hij
    · simp [hlt j hji]
    · rw [psorStep_apply]
      have hsum1 : ∑ k ∈ Finset.univ.filter (· < i₀), A i₀ k *
          psorStep A b ω (Pi.single i₀ ω) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hlt k (Finset.mem_filter.mp hk).2, mul_zero]
      simp only [Pi.single_eq_same, hsum1, hsum2_top, Finset.sum_empty, sub_zero, b, ↓reduceIte,
        div_mul_cancel₀ _ (hdiag i₀).ne', Pi.zero_apply]
      exact max_eq_right (by nlinarith)
    · exact False.elim (lt_irrefl i₀ (lt_of_lt_of_le hij (hi₀_max j)))
  have hcycle : ∀ k : ℕ, psorIter A b ω 0 (2 * k) = 0 ∧
      psorIter A b ω 0 (2 * k + 1) = Pi.single i₀ ω := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [mul_zero, zero_add, psorIter_succ, psorIter_zero, hstep0]
    | succ k ih =>
      have heven : psorIter A b ω 0 (2 * (k + 1)) = 0 := by
        rw [Nat.mul_succ, psorIter_succ, ih.2, hstep1]
      refine ⟨heven, ?_⟩
      rw [psorIter_succ, heven, hstep0]
  refine ⟨b, ⟨Pi.single i₀ 1, hopt_witness⟩, ?_⟩
  rintro ⟨xStar, htend⟩
  have ht2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have ht2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have h0eq : (0 : ι → ℝ) = xStar :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hcycle k).1.symm) (htend.comp ht2k)
  have h1eq : Pi.single i₀ ω = xStar :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hcycle k).2.symm) (htend.comp ht2k1)
  have hcontr := congr_fun (h0eq.trans h1eq.symm) i₀
  simp at hcontr
  linarith

end Helpers

/-! ### Mangasarian's Lemma -/

section Mangasarian

/-- **Mangasarian's lemma**: for any matrix `A : Matrix ι ι ℝ`,
vector `b : ι → ℝ`, and strictly positive diagonal scaling `E : ι → ℝ`, the linear
complementarity condition `Complementarity.IsLCPSolution A (-b) x` (explicitly
`(∀ i, 0 ≤ (A *ᵥ x - b) i) ∧ (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ (A *ᵥ x - b) = 0`) is equivalent both to
the existence of `α > 0` and to the universal condition `∀ α > 0` such that
`(fun i ↦ max (x i - α * E i * (A *ᵥ x - b) i) 0) - x = 0`. -/
theorem mangasarian_lemma {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b E : ι → ℝ)
    (hE : ∀ i, 0 < E i) (x : ι → ℝ) :
    (Complementarity.IsLCPSolution A (-b) x ↔
      (∀ i, 0 ≤ (A *ᵥ x - b) i) ∧ (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ (A *ᵥ x - b) = 0) ∧
    (Complementarity.IsLCPSolution A (-b) x ↔
      ∃ α : ℝ, 0 < α ∧ (fun i ↦ max (x i - α * E i * (A *ᵥ x - b) i) 0) - x = 0) ∧
    (Complementarity.IsLCPSolution A (-b) x ↔
      ∀ α : ℝ, 0 < α → (fun i ↦ max (x i - α * E i * (A *ᵥ x - b) i) 0) - x = 0) := by
  have hsub : A *ᵥ x + (-b) = A *ᵥ x - b := (sub_eq_add_neg (A *ᵥ x) b).symm
  have h1 : Complementarity.IsLCPSolution A (-b) x ↔
      (∀ i, 0 ≤ (A *ᵥ x - b) i) ∧ (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ (A *ᵥ x - b) = 0 := by
    rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero, hsub]
    tauto
  have hα_iff : ∀ {α : ℝ}, 0 < α →
      (Complementarity.IsLCPSolution A (-b) x ↔
        (fun i ↦ max (x i - α * E i * (A *ᵥ x - b) i) 0) - x = 0) := fun {α} hα ↦ by
    have hη : ∀ i : ι, 0 < α * E i := fun i ↦ mul_pos hα (hE i)
    rw [Complementarity.isLCPSolution_def, Complementarity.isNCPSolution_iff_max_eq hη,
      sub_eq_zero, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, mul_assoc]
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · intro hsol
      exact ⟨1, one_pos, (hα_iff one_pos).mp hsol⟩
    · rintro ⟨α, hα, heq⟩
      exact (hα_iff hα).mpr heq
  · exact ⟨fun hsol _ hα ↦ (hα_iff hα).mp hsol,
      fun hforall ↦ (hα_iff one_pos).mpr (hforall 1 one_pos)⟩

end Mangasarian

/-! ### SPD Convergence -/

section SPDConvergence

private lemma apsorIter_tendsto_of_posDef_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ω k ∧ ω k ≤ M_ω) {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (apsorIter A b ω x₀) Filter.atTop (𝓝 xStar) := by
  have hdiag : ∀ i, 0 < A i i := fun _ ↦ hA.diag_pos
  have hSymm : A.IsSymm := posSemidef_isSymm hA.posSemidef
  have hω_02 : ∀ k, 0 < ω k ∧ ω k < 2 := fun k ↦
    ⟨lt_of_lt_of_le hε (hω k).1, lt_of_le_of_lt (hω k).2 hM⟩
  have hεM : ε_ω ≤ M_ω := (hω 0).1.trans (hω 0).2
  have hM0 : 0 < M_ω := lt_of_lt_of_le hε hεM
  let M_h : ℝ := 2 * M_ω / (2 - M_ω)
  have hM_h : ∀ k, 2 * ω k / (2 - ω k) ≤ M_h := fun k ↦ step_h_le_of_le (hω k).2 hM
  have hM_h_pos : 0 < M_h := div_pos (by linarith) (by linarith)
  have hfeas0 : Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 0 := fun i ↦ by simp
  obtain ⟨xStar, hxStar⟩ :=
    Optimization.exists_isQPPrimalOpt_of_posDef hA (-b) (-1 : Matrix ι ι ℝ) 0 ⟨0, hfeas0⟩
  let x : ℕ → ι → ℝ := apsorIter A b ω x₀
  let V : ℕ → ℝ := fun k ↦ nqpObj A b (x k)
  have hx_nonneg : ∀ k i, 0 ≤ x k i := fun k ↦
    apsorIter_nonneg A b ω x₀ (Or.inr hx₀)
  have hx_feas : ∀ k, Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 (x k) := fun k i ↦ by
    simp [Matrix.neg_mulVec, hx_nonneg k i]
  have hV_anti : Antitone V :=
    nqpObj_apsorIter_antitone hSymm hdiag b hω_02 hx₀
  have hV_bdd : BddBelow (Set.range V) := ⟨nqpObj A b xStar, by
    rintro _ ⟨k, rfl⟩
    dsimp only [V]
    rw [nqpObj_def, nqpObj_def]
    exact hxStar.le_of_feasible (hx_feas k)⟩
  have hVL : Tendsto V atTop (𝓝 (⨅ k, V k)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_diff : Tendsto (fun k ↦ V (k + 1) - V k) atTop (𝓝 0) := by
    have h1 := (hVL.comp (tendsto_add_atTop_nat 1)).sub hVL
    simpa [sub_self] using h1
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
  let γ : ℝ := (1 / M_h) * m
  have hγ_pos : 0 < γ := mul_pos (one_div_pos.mpr hM_h_pos) hm_pos
  have hsq_tend : Tendsto (fun k ↦ ∑ i : ι, (x (k + 1) i - x k i) ^ 2) atTop (𝓝 0) := by
    have hneg_tend : Tendsto (fun k ↦ -γ * ∑ i : ι, (x (k + 1) i - x k i) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hV_diff tendsto_const_nhds (fun k ↦ ?_)
        (fun k ↦ ?_)
      · exact lemma2_apsor_dissipation hSymm hdiag b hω_02 hM_h x₀ k (Or.inr hx₀)
      · rw [neg_mul, neg_nonpos]
        exact mul_nonneg hγ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul := hneg_tend.const_mul (-γ)⁻¹
    simpa [hγ_pos.ne'] using hmul
  have hstep_zero : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hi_sq : Tendsto (fun k ↦ (x (k + 1) i - x k i) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
        (fun k ↦ sq_nonneg _) fun k ↦
          Finset.single_le_sum (f := fun j : ι ↦ (x (k + 1) j - x k j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hi_abs : Tendsto (fun k ↦ |x (k + 1) i - x k i|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hi_sq
      simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hi_abs)
  let K : Set (ι → ℝ) :=
    Optimization.qpFeasibleSet (-1 : Matrix ι ι ℝ) 0 ∩
      {z : ι → ℝ | Optimization.qpObj A (-b) z ≤ Optimization.qpObj A (-b) x₀}
  have hK_compact : IsCompact K :=
    Optimization.isCompact_inter_qpSublevel_of_posDef hA (-b) (-1 : Matrix ι ι ℝ) 0
      (Optimization.qpObj A (-b) x₀)
  have hxK : ∀ k, x k ∈ K := fun k ↦ by
    refine ⟨hx_feas k, ?_⟩
    have hle : V k ≤ V 0 := hV_anti (Nat.zero_le k)
    dsimp only [V] at hle
    rw [nqpObj_def, nqpObj_def] at hle
    exact hle
  refine ⟨xStar, hxStar, tendsto_of_subseq_tendsto fun φ hφ ↦ ?_⟩
  obtain ⟨z, _, ψ, hψ, hz⟩ := hK_compact.tendsto_subseq fun n ↦ hxK (φ n)
  obtain ⟨ωBar, hωBar_mem, σ, hσ, hω_lim⟩ :=
    isCompact_Icc.tendsto_subseq fun n ↦ hω (φ (ψ n))
  let sub := fun n ↦ φ (ψ (σ n))
  have hsub_tend : Tendsto sub atTop atTop := hφ.comp (hψ.comp hσ).tendsto_atTop
  have hz_sub : Tendsto (fun n ↦ x (sub n)) atTop (𝓝 z) := hz.comp hσ.tendsto_atTop
  have hstep_sub : Tendsto (fun n ↦ x (sub n + 1) - x (sub n)) atTop (𝓝 0) :=
    hstep_zero.comp hsub_tend
  have hz_succ : Tendsto (fun n ↦ x (sub n + 1)) atTop (𝓝 z) := by
    have hadd := hz_sub.add hstep_sub
    simpa [add_sub_cancel] using hadd
  have hpsor_lim : Tendsto (fun n ↦ x (sub n + 1)) atTop (𝓝 (psorStep A b ωBar z)) := by
    have hpair : Tendsto (fun n ↦ (ω (sub n), x (sub n))) atTop (𝓝 (ωBar, z)) :=
      hω_lim.prodMk_nhds hz_sub
    have hcont := (continuous_psorStep A b).tendsto (ωBar, z)
    simpa [x, apsorIter_succ, Function.comp_def] using hcont.comp hpair
  have hfix : psorStep A b ωBar z = z := tendsto_nhds_unique hpsor_lim hz_succ
  have hωBar_pos : 0 < ωBar := lt_of_lt_of_le hε hωBar_mem.1
  have hz_opt : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 z :=
    (psorStep_eq_self_iff_isQPPrimalOpt hA.posSemidef hdiag b hωBar_pos z).mp hfix
  have hz_eq : z = xStar := Optimization.eq_of_isQPPrimalOpt_of_posDef hA hz_opt hxStar
  exact ⟨ψ ∘ σ, hz_eq ▸ hz_sub⟩

/-- **APSOR global convergence for SPD problems**: when `A` is
symmetric positive definite and `ω k ∈ [ε_ω, M_ω]` with `0 < ε_ω` and `M_ω < 2`,
`apsorIter A b ω x₀` converges from any initial vector `x₀` to the unique optimal solution of
`(P1)`. -/
theorem apsorIter_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) (hω : ∀ k, ε_ω ≤ ω k ∧ ω k ≤ M_ω) (x₀ : ι → ℝ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (apsorIter A b ω x₀) Filter.atTop (𝓝 xStar) := by
  by_cases hne : Nonempty ι
  · let x₁ : ι → ℝ := apsorIter A b ω x₀ 1
    have hx₁ : ∀ i, 0 ≤ x₁ i := apsorIter_nonneg A b ω x₀ (Or.inl Nat.one_pos)
    obtain ⟨xStar, hxStar, htend⟩ := apsorIter_tendsto_of_posDef_nonneg hA b hε hM
      (fun k ↦ hω (k + 1)) hx₁
    have htend' : Tendsto (fun k ↦ apsorIter A b ω x₀ (k + 1)) atTop (𝓝 xStar) :=
      htend.congr fun k ↦ (apsorIter_shift A b ω x₀ k).symm
    exact ⟨xStar, hxStar, (tendsto_add_atTop_iff_nat 1).mp htend'⟩
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, ⟨fun i ↦ isEmptyElim i, fun q _ ↦ ?_⟩, tendsto_const_nhds.congr fun k ↦ ?_⟩
    · have hq0 : q = 0 := Subsingleton.elim q 0
      rw [hq0]
    · exact Subsingleton.elim 0 (apsorIter A b ω x₀ k)

/-- **PSOR convergence for SPD problems** (`\label{thm:psor_spd}`, sufficiency): when `A` is
symmetric positive definite and `0 < ω < 2`, `psorIter A b ω x₀` converges from any initial
vector `x₀` to the unique optimal solution of `(P1)`. -/
theorem psorIter_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (x₀ : ι → ℝ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (psorIter A b ω x₀) Filter.atTop (𝓝 xStar) := by
  have heq : psorIter A b ω x₀ = apsorIter A b (fun _ ↦ ω) x₀ :=
    funext (psorIter_eq_apsorIter A b ω x₀)
  rw [heq]
  exact apsorIter_tendsto_of_posDef hA b hω0 hω2 (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀

/-- **PSOR convergence equivalence for SPD problems**: for any symmetric
positive definite `A`, `psorIter A b ω x₀` converges to the unique solution of `(P1)` for all
`b` and all `x₀ ≥ 0` if and only if `0 < ω ∧ ω < 2`. -/
theorem psorIter_spd_converges_iff_mem_Ioo {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (ω : ℝ) :
    (0 < ω ∧ ω < 2) ↔
      ∀ (b x₀ : ι → ℝ), (∀ i, 0 ≤ x₀ i) →
        ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
          Filter.Tendsto (psorIter A b ω x₀) Filter.atTop (𝓝 xStar) := by
  refine ⟨fun hω b x₀ _ ↦ psorIter_tendsto_of_posDef hA b hω.1 hω.2 x₀, fun hconv ↦ ?_⟩
  have hdiag : ∀ i, 0 < A i i := fun _ ↦ hA.diag_pos
  by_contra hnot
  rcases le_or_gt ω 0 with hω_le | hω_pos
  · obtain ⟨x₀, hx₀_nn, -, hno⟩ := exists_nonopt_lim_psorIter_of_nonpos hA.posSemidef hdiag hω_le
    exact hno (hconv 0 x₀ hx₀_nn)
  · have hω2 : 2 ≤ ω := by
      by_contra hlt
      exact hnot ⟨hω_pos, lt_of_not_ge hlt⟩
    obtain ⟨b, -, hno⟩ := exists_nonconv_psorIter_of_ge_two hA.posSemidef hdiag hω2
    obtain ⟨xStar, _, htend⟩ := hconv b 0 (fun _ ↦ le_rfl)
    exact hno ⟨xStar, htend⟩

end SPDConvergence

/-! ### Symmetric Positive Semidefinite Convergence -/

section SPSDConvergence

private lemma farkas_gap_of_empty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (rhs : κ → ℝ) (hempty : M.halfspacePolyhedron rhs = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ι → ℝ, δ ≤ ∑ r : κ, max ((M *ᵥ z) r - rhs r) 0 := by
  have hno : ¬ ∃ x : ι → ℝ, M *ᵥ x ≤ rhs := by
    rintro ⟨x, hx⟩
    exact Set.eq_empty_iff_forall_notMem.mp hempty x
      ((Matrix.mem_halfspacePolyhedron_iff).mpr hx)
  have hdual : ∃ w : κ → ℝ, 0 ≤ w ∧ Mᵀ *ᵥ w = 0 ∧ w ⬝ᵥ rhs < 0 := by
    by_contra hn
    exact hno ((Matrix.exists_mulVec_le_iff_not_exists_dual M rhs).mpr hn)
  obtain ⟨w, hw_nn, hw_vec, hw_dot⟩ := hdual
  let t : ℝ := -(w ⬝ᵥ rhs)
  have ht_pos : 0 < t := neg_pos.mpr hw_dot
  let μ : κ → ℝ := t⁻¹ • w
  have hμ_nn : ∀ r, 0 ≤ μ r := fun r ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw_nn r)
  have hμ_vec : Mᵀ *ᵥ μ = 0 := by simp [μ, Matrix.mulVec_smul, hw_vec]
  have hμ_dot : μ ⬝ᵥ rhs = -1 := by
    have hw_eq : w ⬝ᵥ rhs = -t := by dsimp [t]; ring
    simp [μ, smul_dotProduct, smul_eq_mul, hw_eq, mul_neg, inv_mul_cancel₀ ht_pos.ne']
  let S : ℝ := ∑ r : κ, μ r
  have hS_pos : 0 < S := by
    by_contra hle
    push Not at hle
    have hS0 : S = 0 := le_antisymm hle (Finset.sum_nonneg fun r _ ↦ hμ_nn r)
    have hμ0 : ∀ r, μ r = 0 := fun r ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hμ_nn s)).mp hS0 r (Finset.mem_univ r)
    have hdot0 : μ ⬝ᵥ rhs = 0 := by simp [dotProduct, hμ0]
    linarith
  refine ⟨1 / S, one_div_pos.mpr hS_pos, fun z ↦ ?_⟩
  have hcomb : 1 ≤ μ ⬝ᵥ (M *ᵥ z - rhs) := by
    have htr : μ ⬝ᵥ (M *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hμ_vec, zero_dotProduct]
    rw [dotProduct_sub, htr, zero_sub]
    linarith
  have hle_viol : μ ⬝ᵥ (M *ᵥ z - rhs) ≤
      S * ∑ r : κ, max ((M *ᵥ z) r - rhs r) 0 := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 : (M *ᵥ z - rhs) r ≤ max ((M *ᵥ z) r - rhs r) 0 := le_max_left _ _
    have h2 : max ((M *ᵥ z) r - rhs r) 0 ≤ ∑ s : κ, max ((M *ᵥ z) s - rhs s) 0 :=
      Finset.single_le_sum (f := fun s : κ ↦ max ((M *ᵥ z) s - rhs s) 0)
        (fun s _ ↦ le_max_right _ _) (Finset.mem_univ r)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (hμ_nn r)
  exact (div_le_iff₀' hS_pos).mpr (hcomb.trans hle_viol)

private lemma halfspace_hoffman_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (rhs : κ → ℝ) (hne : (M.halfspacePolyhedron rhs).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ι → ℝ, ∃ y ∈ M.halfspacePolyhedron rhs,
      ‖WithLp.toLp 2 (z - y)‖ ≤ C * ∑ r : κ, max ((M *ᵥ z) r - rhs r) 0 := by
  let a : κ → EuclideanSpace ℝ ι := fun r ↦ WithLp.toLp 2 (M r)
  have hinner : ∀ (r : κ) (u : EuclideanSpace ℝ ι), ⟪a r, u⟫ = (M *ᵥ u.ofLp) r := by
    intro r u
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, inner, mul_comm]
  have hneE : ({u : EuclideanSpace ℝ ι | ∀ r, ⟪a r, u⟫ ≤ rhs r}).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨WithLp.toLp 2 x₀, fun r ↦ ?_⟩
    rw [hinner]
    exact (Matrix.mem_halfspacePolyhedron_iff).mp hx₀ r
  obtain ⟨C, hC_pos, hC_le⟩ := TauCeti.exists_hoffman_bound a rhs hneE
  refine ⟨C, hC_pos, fun z ↦ ?_⟩
  let P : Set (EuclideanSpace ℝ ι) := {u : EuclideanSpace ℝ ι | ∀ r, ⟪a r, u⟫ ≤ rhs r}
  have hP := TauCeti.isConvexPolyhedron_halfspaceInter a rhs
  let zE : EuclideanSpace ℝ ι := WithLp.toLp 2 z
  let p : EuclideanSpace ℝ ι :=
    GameTheory.hilbertProjection P hneE hP.isClosed.isComplete hP.convex zE
  have hp_mem : p ∈ P :=
    GameTheory.hilbertProjection_mem P hneE hP.isClosed.isComplete hP.convex zE
  refine ⟨p.ofLp, (Matrix.mem_halfspacePolyhedron_iff).mpr fun r ↦ ?_, ?_⟩
  · simpa [P, hinner r p] using hp_mem r
  · have hsub_eq : WithLp.toLp 2 (z - p.ofLp) = zE - p := by ext i; rfl
    have hsqrt_le : Real.sqrt (∑ r : κ, (max 0 (⟪a r, zE⟫ - rhs r)) ^ 2) ≤
        ∑ r : κ, max ((M *ᵥ z) r - rhs r) 0 := by
      have hv_nn : ∀ r : κ, 0 ≤ max ((M *ᵥ z) r - rhs r) 0 := fun r ↦ le_max_right _ _
      have heq_sum : ∑ r : κ, (max 0 (⟪a r, zE⟫ - rhs r)) ^ 2 =
          ∑ r : κ, (max ((M *ᵥ z) r - rhs r) 0) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hinner r zE, max_comm]
      rw [heq_sum]
      exact (Real.sqrt_le_left (Finset.sum_nonneg fun r _ ↦ hv_nn r)).mpr
        (Finset.sum_sq_le_sq_sum_of_nonneg fun r _ ↦ hv_nn r)
    rw [hsub_eq]
    exact (hC_le zE).trans (mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le)

private def luoTsengMat {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (J : Finset ι) :
    Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ι ℝ :=
  Matrix.of (Sum.elim
    (Sum.elim (fun i j ↦ if i = j then -1 else 0)
      (fun i j ↦ if i ∈ J then (if i = j then 1 else 0) else 0))
    (Sum.elim (fun i j ↦ -A i j) (fun i j ↦ if i ∉ J then A i j else 0)))

private def luoTsengRhs {ι : Type*} [DecidableEq ι] (b : ι → ℝ) (J : Finset ι) :
    ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
    (Sum.elim (fun i ↦ -b i) (fun i ↦ if i ∉ J then b i else 0))

private lemma luoTsengMat_mulVec_sub_rhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (J : Finset ι) (y : ι → ℝ) :
    (∀ i, (luoTsengMat A J *ᵥ y) (Sum.inl (Sum.inl i)) -
        luoTsengRhs b J (Sum.inl (Sum.inl i)) = -y i) ∧
    (∀ i, (luoTsengMat A J *ᵥ y) (Sum.inl (Sum.inr i)) -
        luoTsengRhs b J (Sum.inl (Sum.inr i)) = if i ∈ J then y i else 0) ∧
    (∀ i, (luoTsengMat A J *ᵥ y) (Sum.inr (Sum.inl i)) -
        luoTsengRhs b J (Sum.inr (Sum.inl i)) = -(A *ᵥ y - b) i) ∧
    (∀ i, (luoTsengMat A J *ᵥ y) (Sum.inr (Sum.inr i)) -
        luoTsengRhs b J (Sum.inr (Sum.inr i)) = if i ∉ J then (A *ᵥ y - b) i else 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [luoTsengMat, luoTsengRhs, mulVec, dotProduct]
  · by_cases hi : i ∈ J <;> simp [luoTsengMat, luoTsengRhs, hi, mulVec, dotProduct]
  · simp [luoTsengMat, luoTsengRhs, mulVec, dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib]
    ring
  · by_cases hi : i ∈ J <;> simp [luoTsengMat, luoTsengRhs, hi, mulVec, dotProduct]

private lemma mem_luoTsengPolyhedron_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (J : Finset ι) (y : ι → ℝ) :
    y ∈ (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J) ↔
      (∀ i, 0 ≤ y i) ∧ (∀ i ∈ J, y i ≤ 0) ∧
        (∀ i, 0 ≤ (A *ᵥ y - b) i) ∧ (∀ i ∉ J, (A *ᵥ y - b) i ≤ 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := luoTsengMat_mulVec_sub_rhs A b J y
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · intro hy
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have h := sub_nonpos.mpr (hy (Sum.inl (Sum.inl i)))
      rw [h1] at h; linarith
    · have h := sub_nonpos.mpr (hy (Sum.inl (Sum.inr i)))
      rw [h2] at h; simp only [hi, ↓reduceIte] at h; exact h
    · have h := sub_nonpos.mpr (hy (Sum.inr (Sum.inl i)))
      rw [h3] at h; linarith
    · have h := sub_nonpos.mpr (hy (Sum.inr (Sum.inr i)))
      rw [h4] at h; simp only [hi] at h; exact h
  · rintro ⟨hy1, hy2, hy3, hy4⟩ r
    rw [← sub_nonpos]
    rcases r with (i | i) | (i | i)
    · rw [h1]; linarith [hy1 i]
    · rw [h2]; by_cases hi : i ∈ J <;> simp [hi, hy2]
    · rw [h3]; linarith [hy3 i]
    · rw [h4]; by_cases hi : i ∉ J
      · simpa [hi] using hy4 i hi
      · simp [hi]

private lemma isLCPSolution_of_mem_luoTsengPolyhedron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {J : Finset ι} {y : ι → ℝ}
    (hy : y ∈ (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J)) :
    Complementarity.IsLCPSolution A (-b) y ∧
      (∀ i ∈ J, y i = 0) ∧ (∀ i ∉ J, (A *ᵥ y - b) i = 0) := by
  obtain ⟨hy1, hy2, hy3, hy4⟩ := (mem_luoTsengPolyhedron_iff A b J y).mp hy
  have hyJ : ∀ i ∈ J, y i = 0 := fun i hi ↦ le_antisymm (hy2 i hi) (hy1 i)
  have hAyJ : ∀ i ∉ J, (A *ᵥ y - b) i = 0 := fun i hi ↦ le_antisymm (hy4 i hi) (hy3 i)
  refine ⟨?_, hyJ, hAyJ⟩
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨hy1, fun i ↦ by simpa [sub_eq_add_neg] using hy3 i, fun i ↦ ?_⟩
  by_cases hi : i ∈ J
  · simp [hyJ i hi]
  · have h := hAyJ i hi
    simp only [Pi.sub_apply, sub_eq_add_neg] at h
    have h0 : (A *ᵥ y + -b) i = 0 := h
    simp [h0]

private lemma luoTseng_psorStep_viol_le {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ) {ε_ω M_ω ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) (hω : ε_ω ≤ ω ∧ ω ≤ M_ω) (x : ι → ℝ) :
    let x' := psorStep A b ω x
    let J : Finset ι := Finset.univ.filter fun i ↦ x' i = 0
    let K : ℝ := 2 * ∑ i : ι, (A i i / ε_ω + ∑ j : ι, |A i j|)
    ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
        max ((luoTsengMat A J *ᵥ x') r - luoTsengRhs b J r) 0 ≤
      K * ‖WithLp.toLp 2 (x' - x)‖ := by
  intro x' J K
  have hω0 : 0 < ω := lt_of_lt_of_le hε hω.1
  have h1ω : |1 - ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2, h3, h4⟩ := luoTsengMat_mulVec_sub_rhs A b J x'
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∑ i : ι, max ((luoTsengMat A J *ᵥ x') (Sum.inl (Sum.inl i)) -
      luoTsengRhs b J (Sum.inl (Sum.inl i))) 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [h1]
    exact max_eq_right (neg_nonpos.mpr (psorStep_nonneg A b ω x i))
  have hs2 : ∑ i : ι, max ((luoTsengMat A J *ᵥ x') (Sum.inl (Sum.inr i)) -
      luoTsengRhs b J (Sum.inl (Sum.inr i))) 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [h2]
    by_cases hi : i ∈ J
    · have hxi0 : x' i = 0 := (Finset.mem_filter.mp hi).2
      simp [hi, hxi0]
    · simp [hi]
  let rTerm : ι → ℝ := fun i ↦
    -(A i i * (1 - ω) / ω) * (x' i - x i) +
      ∑ j ∈ Finset.univ.filter (i < ·), A i j * (x' j - x j)
  have hcoord_norm : ∀ j : ι, |x' j - x j| ≤ ‖WithLp.toLp 2 (x' - x)‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (x' - x)) j
  have hr_abs : ∀ i : ι, |rTerm i| ≤
      (A i i / ε_ω + ∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ := fun i ↦ by
    have hdiv_le : |A i i * (1 - ω) / ω| ≤ A i i / ε_ω := by
      rw [abs_div, abs_mul, abs_of_pos (hdiag i), abs_of_pos hω0]
      have hnum : A i i * |1 - ω| ≤ A i i := by
        simpa using mul_le_mul_of_nonneg_left h1ω (hdiag i).le
      exact (div_le_div_of_nonneg_right hnum hω0.le).trans
        (div_le_div_of_nonneg_left (hdiag i).le hε hω.1)
    have hsum_le : |∑ j ∈ Finset.univ.filter (i < ·), A i j * (x' j - x j)| ≤
        (∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ := by
      calc |∑ j ∈ Finset.univ.filter (i < ·), A i j * (x' j - x j)|
          ≤ ∑ j ∈ Finset.univ.filter (i < ·), |A i j * (x' j - x j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |A i j * (x' j - x j)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ abs_nonneg _
        _ ≤ ∑ j : ι, |A i j| * ‖WithLp.toLp 2 (x' - x)‖ :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hcoord_norm j) (abs_nonneg _)
        _ = (∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ := (Finset.sum_mul _ _ _).symm
    calc |rTerm i|
        ≤ |-(A i i * (1 - ω) / ω) * (x' i - x i)| +
            |∑ j ∈ Finset.univ.filter (i < ·), A i j * (x' j - x j)| := abs_add_le _ _
      _ ≤ A i i / ε_ω * ‖WithLp.toLp 2 (x' - x)‖ +
            (∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ := by
          gcongr
          rw [abs_mul, abs_neg]
          exact mul_le_mul hdiv_le (hcoord_norm i) (abs_nonneg _)
            (div_nonneg (hdiag i).le hε.le)
      _ = (A i i / ε_ω + ∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ := by ring
  have hA_rel : ∀ i : ι,
      let u := (1 - ω) * x i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x' j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)
      (A *ᵥ x' - b) i = (A i i / ω) * (x' i - u) + rTerm i := fun i ↦ by
    intro u
    have hsplit : (A *ᵥ x') i =
        (∑ j ∈ Finset.univ.filter (· < i), A i j * x' j) + A i i * x' i +
          (∑ j ∈ Finset.univ.filter (i < ·), A i j * x' j) := by
      have hunion : Finset.univ.erase i =
          Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and, ne_iff_lt_or_gt]
      have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
        rw [Finset.disjoint_filter]
        intro j _ hlt hgt
        exact lt_asymm hlt hgt
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ A i j * x' j) (Finset.mem_univ i), hunion, Finset.sum_union hdisj]
      ring
    have hsub_sum : (∑ j ∈ Finset.univ.filter (i < ·), A i j * x' j) -
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) =
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * (x' j - x j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Pi.sub_apply, hsplit, u, rTerm]
    have hii := (hdiag i).ne'
    have hωne := hω0.ne'
    rw [← hsub_sum]
    field_simp [hii, hωne]
    ring
  have hs3 : ∑ i : ι, max ((luoTsengMat A J *ᵥ x') (Sum.inr (Sum.inl i)) -
      luoTsengRhs b J (Sum.inr (Sum.inl i))) 0 ≤
      (∑ i : ι, (A i i / ε_ω + ∑ j : ι, |A i j|)) * ‖WithLp.toLp 2 (x' - x)‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [h3]
    have hrel := hA_rel i
    dsimp only at hrel
    have hxu : 0 ≤ x' i - ((1 - ω) * x i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x' j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) := by
      have hx'i : x' i = max _ 0 := psorStep_apply A b ω x i
      linarith [le_max_left ((1 - ω) * x i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x' j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) 0]
    have hnonneg_term : 0 ≤ (A i i / ω) * _ :=
      mul_nonneg (div_nonneg (hdiag i).le hω0.le) hxu
    have hneg_le : -(A *ᵥ x' - b) i ≤ |rTerm i| := by
      have : rTerm i ≤ (A *ᵥ x' - b) i := by linarith
      linarith [neg_le_abs (rTerm i)]
    exact max_le hneg_le (abs_nonneg _) |>.trans (hr_abs i)
  have hs4 : ∑ i : ι, max ((luoTsengMat A J *ᵥ x') (Sum.inr (Sum.inr i)) -
      luoTsengRhs b J (Sum.inr (Sum.inr i))) 0 ≤
      (∑ i : ι, (A i i / ε_ω + ∑ j : ι, |A i j|)) * ‖WithLp.toLp 2 (x' - x)‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [h4]
    have hterm_nn : 0 ≤ (A i i / ε_ω + ∑ j : ι, |A i j|) * ‖WithLp.toLp 2 (x' - x)‖ :=
      mul_nonneg (add_nonneg (div_nonneg (hdiag i).le hε.le)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg _)
    by_cases hi : i ∉ J
    · simp only [hi]
      have hx'ne : x' i ≠ 0 := by simpa [J] using hi
      have hrel := hA_rel i
      dsimp only at hrel
      have hx'eq : x' i = (1 - ω) * x i + (ω / A i i) *
          (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x' j -
            ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
        have hx'i : x' i = max _ 0 := psorStep_apply A b ω x i
        rcases le_total ((1 - ω) * x i + (ω / A i i) *
            (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x' j -
              ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) 0 with hle | hge
        · exfalso; apply hx'ne; rw [hx'i, max_eq_right hle]
        · rw [hx'i, max_eq_left hge]
      rw [hx'eq, sub_self, mul_zero, zero_add] at hrel
      rw [hrel]
      exact max_le ((le_abs_self _).trans (hr_abs i)) hterm_nn
    · simp only [hi, ↓reduceIte, max_self]
      exact hterm_nn
  rw [hs1, hs2, zero_add, zero_add]
  calc _ ≤ _ := add_le_add hs3 hs4
    _ = K * ‖WithLp.toLp 2 (x' - x)‖ := by simp only [K]; ring

private lemma apsorIter_tendsto_of_posSemidef_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ω k ∧ ω k ≤ M_ω) {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (apsorIter A b ω x₀) Filter.atTop (𝓝 xLim) := by
  have hSymm : A.IsSymm := posSemidef_isSymm hA
  have hω_02 : ∀ k, 0 < ω k ∧ ω k < 2 := fun k ↦
    ⟨lt_of_lt_of_le hε (hω k).1, lt_of_le_of_lt (hω k).2 hM⟩
  have hεM : ε_ω ≤ M_ω := (hω 0).1.trans (hω 0).2
  have hM0 : 0 < M_ω := lt_of_lt_of_le hε hεM
  let M_h : ℝ := 2 * M_ω / (2 - M_ω)
  have hM_h : ∀ k, 2 * ω k / (2 - ω k) ≤ M_h := fun k ↦ step_h_le_of_le (hω k).2 hM
  have hM_h_pos : 0 < M_h := div_pos (by linarith) (by linarith)
  obtain ⟨xRef, hxRef⟩ := hXne
  let vStar : ℝ := nqpObj A b xRef
  have hvStar_eq : ∀ y : ι → ℝ,
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 y →
      nqpObj A b y = vStar := fun y hy ↦ by
    dsimp only [vStar]
    rw [nqpObj_def, nqpObj_def]
    exact le_antisymm (hy.le_of_feasible hxRef.feasible) (hxRef.le_of_feasible hy.feasible)
  let x : ℕ → ι → ℝ := apsorIter A b ω x₀
  let V : ℕ → ℝ := fun k ↦ nqpObj A b (x k)
  let Δ : ℕ → ℝ := fun k ↦ V k - vStar
  have hx_nonneg : ∀ k i, 0 ≤ x k i := fun k ↦
    apsorIter_nonneg A b ω x₀ (Or.inr hx₀)
  have hx_feas : ∀ k, Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 (x k) := fun k i ↦ by
    simp [Matrix.neg_mulVec, hx_nonneg k i]
  have hΔ_nonneg : ∀ k, 0 ≤ Δ k := fun k ↦ by
    dsimp only [Δ, V, vStar]
    rw [nqpObj_def, nqpObj_def, sub_nonneg]
    exact hxRef.le_of_feasible (hx_feas k)
  have hV_anti : Antitone V :=
    nqpObj_apsorIter_antitone hSymm hdiag b hω_02 hx₀
  have hV_bdd : BddBelow (Set.range V) := ⟨vStar, by
    rintro _ ⟨k, rfl⟩
    dsimp only [V, vStar]
    rw [nqpObj_def, nqpObj_def]
    exact hxRef.le_of_feasible (hx_feas k)⟩
  have hVL : Tendsto V atTop (𝓝 (⨅ k, V k)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_diff : Tendsto (fun k ↦ V (k + 1) - V k) atTop (𝓝 0) := by
    simpa [sub_self] using (hVL.comp (tendsto_add_atTop_nat 1)).sub hVL
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
  let γ : ℝ := (1 / M_h) * m
  have hγ_pos : 0 < γ := mul_pos (one_div_pos.mpr hM_h_pos) hm_pos
  have hdiss : ∀ k, γ * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 ≤ Δ k - Δ (k + 1) := fun k ↦ by
    have hsq : ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 = ∑ i : ι, (x (k + 1) i - x k i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hd := lemma2_apsor_dissipation hSymm hdiag b hω_02 hM_h x₀ k (Or.inr hx₀)
    rw [hsq]
    change V (k + 1) - V k ≤ -γ * ∑ i : ι, (x (k + 1) i - x k i) ^ 2 at hd
    dsimp only [Δ]
    linarith
  have hnorm_tend : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x (k + 1) - x k)‖) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun k ↦ ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2) atTop (𝓝 0) := by
      have hle : Tendsto (fun k ↦ (V k - V (k + 1)) / γ) atTop (𝓝 0) := by
        have hneg : Tendsto (fun k ↦ -(V (k + 1) - V k) / γ) atTop (𝓝 0) := by
          simpa using (hV_diff.neg.div_const γ)
        exact hneg.congr fun k ↦ by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hle
        (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      have hd := hdiss k
      dsimp only [Δ] at hd
      rw [le_div_iff₀ hγ_pos]
      linarith
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hfarkas_all : ∀ J : Finset ι, ∃ δ : ℝ, 0 < δ ∧
      ((luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J) = ∅ →
        ∀ z : ι → ℝ, δ ≤ ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
          max ((luoTsengMat A J *ᵥ z) r - luoTsengRhs b J r) 0) := fun J ↦ by
    by_cases hempty : (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J) = ∅
    · obtain ⟨δ, hδ_pos, hδ_le⟩ := farkas_gap_of_empty (luoTsengMat A J) (luoTsengRhs b J) hempty
      exact ⟨δ, hδ_pos, fun _ ↦ hδ_le⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hempty h)⟩
  choose δFn hδFn_pos hδFn_le using hfarkas_all
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δFn
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun J _ ↦ hδFn_pos J
  have hδ_bound : ∀ J : Finset ι,
      (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J) = ∅ →
      ∀ z : ι → ℝ, δ ≤ ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
        max ((luoTsengMat A J *ᵥ z) r - luoTsengRhs b J r) 0 := fun J hJ z ↦
    (Finset.inf'_le δFn (Finset.mem_univ J)).trans (hδFn_le J hJ z)
  have hhoff_all : ∀ J : Finset ι, ∃ C : ℝ, 0 < C ∧
      (((luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J)).Nonempty →
        ∀ z : ι → ℝ, ∃ y ∈ (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J),
          ‖WithLp.toLp 2 (z - y)‖ ≤ C * ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
            max ((luoTsengMat A J *ᵥ z) r - luoTsengRhs b J r) 0) := fun J ↦ by
    by_cases hne : ((luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J)).Nonempty
    · obtain ⟨C, hC_pos, hC_le⟩ :=
        halfspace_hoffman_bound (luoTsengMat A J) (luoTsengRhs b J) hne
      exact ⟨C, hC_pos, fun _ ↦ hC_le⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hne h)⟩
  choose CFn hCFn_pos hCFn_le using hhoff_all
  let C_H : ℝ := Finset.univ.sup' Finset.univ_nonempty CFn
  have hCH_pos : 0 < C_H := (hCFn_pos ∅).trans_le (Finset.le_sup' CFn (Finset.mem_univ ∅))
  have hCH_bound : ∀ J : Finset ι,
      ((luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J)).Nonempty →
      ∀ z : ι → ℝ, ∃ y ∈ (luoTsengMat A J).halfspacePolyhedron (luoTsengRhs b J),
        ‖WithLp.toLp 2 (z - y)‖ ≤ C_H * ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
          max ((luoTsengMat A J *ᵥ z) r - luoTsengRhs b J r) 0 := fun J hJ z ↦ by
    obtain ⟨y, hyP, hy_le⟩ := hCFn_le J hJ z
    have hviol_nn : 0 ≤ ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
        max ((luoTsengMat A J *ᵥ z) r - luoTsengRhs b J r) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    exact ⟨y, hyP, hy_le.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' CFn (Finset.mem_univ J)) hviol_nn)⟩
  let K : ℝ := 2 * ∑ i : ι, (A i i / ε_ω + ∑ j : ι, |A i j|)
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    add_nonneg (div_nonneg (hdiag i).le hε.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hK_tend : Tendsto (fun k ↦ K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖) atTop (𝓝 0) := by
    simpa using hnorm_tend.const_mul K
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hK_tend.eventually (gt_mem_nhds hδ_pos))
  let Jk : ℕ → Finset ι := fun k ↦ Finset.univ.filter fun i ↦ x (k + 1) i = 0
  have hP_ne : ∀ k ≥ K₀,
      ((luoTsengMat A (Jk k)).halfspacePolyhedron (luoTsengRhs b (Jk k))).Nonempty := fun k hk ↦ by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have h1 := hδ_bound (Jk k) hempty (x (k + 1))
    have h2 : ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
        max ((luoTsengMat A (Jk k) *ᵥ x (k + 1)) r - luoTsengRhs b (Jk k) r) 0 ≤
        K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ :=
      luoTseng_psorStep_viol_le hdiag b hε hM (hω k) (x k)
    linarith [hK₀ k hk]
  have hy_all : ∀ k, ∃ y : ι → ℝ, (K₀ ≤ k →
      y ∈ (luoTsengMat A (Jk k)).halfspacePolyhedron (luoTsengRhs b (Jk k)) ∧
      ‖WithLp.toLp 2 (x (k + 1) - y)‖ ≤ C_H * K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖) := by
    intro k
    by_cases hk : K₀ ≤ k
    · obtain ⟨y, hyP, hy_le⟩ := hCH_bound (Jk k) (hP_ne k hk) (x (k + 1))
      have hviol : ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
          max ((luoTsengMat A (Jk k) *ᵥ x (k + 1)) r - luoTsengRhs b (Jk k) r) 0 ≤
          K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ :=
        luoTseng_psorStep_viol_le hdiag b hε hM (hω k) (x k)
      have hy_bound : ‖WithLp.toLp 2 (x (k + 1) - y)‖ ≤
          C_H * K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ := by
        calc ‖WithLp.toLp 2 (x (k + 1) - y)‖
            ≤ C_H * ∑ r : (ι ⊕ ι) ⊕ (ι ⊕ ι),
                max ((luoTsengMat A (Jk k) *ᵥ x (k + 1)) r - luoTsengRhs b (Jk k) r) 0 := hy_le
          _ ≤ C_H * (K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖) :=
              mul_le_mul_of_nonneg_left hviol hCH_pos.le
          _ = C_H * K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ := by ring
      exact ⟨y, fun _ ↦ ⟨hyP, hy_bound⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hk h)⟩
  choose y hy_spec using hy_all
  let C₁ : ℝ := C_H * K
  let normA : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hnormA_nn : 0 ≤ normA :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C₂ : ℝ := ((1 / 2 : ℝ) * normA * C₁ ^ 2) / γ
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let θ : ℝ := C₂ / (1 + C₂)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_lt : θ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hΔ_decay : ∀ k, K₀ ≤ k → Δ (k + 1) ≤ θ * Δ k := fun k hk ↦ by
    obtain ⟨hyP, hy_bound⟩ := hy_spec k hk
    obtain ⟨hy_lcp, hyJ, hAyJ⟩ := isLCPSolution_of_mem_luoTsengPolyhedron hyP
    have hy_opt : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 (y k) :=
      (isLCPSolution_iff_isQPPrimalOpt hA hdiag b (y k)).mp hy_lcp
    have hVy : Optimization.qpObj A (-b) (y k) = vStar := by
      rw [← nqpObj_def]
      exact hvStar_eq (y k) hy_opt
    have hsub := Optimization.qpObj_sub_eq hSymm (-b) (y k) (x (k + 1))
    have hlin0 : (-b + A *ᵥ y k) ⬝ᵥ (x (k + 1) - y k) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ Jk k
      · have hxi : x (k + 1) i = 0 := (Finset.mem_filter.mp hi).2
        have hyi : y k i = 0 := hyJ i hi
        simp [hxi, hyi]
      · have hAyi := hAyJ i hi
        simp only [Pi.sub_apply] at hAyi
        have hgrad : (-b + A *ᵥ y k) i = 0 := by
          simp only [Pi.add_apply, Pi.neg_apply]
          linarith
        simp [hgrad]
    let d : ι → ℝ := x (k + 1) - y k
    have hquad_bound : d ⬝ᵥ (A *ᵥ d) ≤ normA * ‖WithLp.toLp 2 d‖ ^ 2 := by
      have heq : d ⬝ᵥ (A *ᵥ d) = ∑ i : ι, ∑ j : ι, A i j * (d i * d j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcoord : ∀ i : ι, |d i| ≤ ‖WithLp.toLp 2 d‖ := fun i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 d) i
      rw [heq]
      calc ∑ i : ι, ∑ j : ι, A i j * (d i * d j)
          ≤ ∑ i : ι, ∑ j : ι, |A i j| * ‖WithLp.toLp 2 d‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              calc A i j * (d i * d j)
                  ≤ |A i j * (d i * d j)| := le_abs_self _
                _ = |A i j| * (|d i| * |d j|) := by rw [abs_mul, abs_mul]
                _ ≤ |A i j| * (‖WithLp.toLp 2 d‖ * ‖WithLp.toLp 2 d‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (hcoord i) (hcoord j)
                      (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
                _ = |A i j| * ‖WithLp.toLp 2 d‖ ^ 2 := by ring
        _ = normA * ‖WithLp.toLp 2 d‖ ^ 2 := by
            simp only [normA, Finset.sum_mul]
    have hΔ_le_step : Δ (k + 1) ≤ C₂ * (Δ k - Δ (k + 1)) := by
      have h1 : Δ (k + 1) = (1 / 2 : ℝ) * (d ⬝ᵥ (A *ᵥ d)) := by
        dsimp only [Δ, V, d]
        rw [nqpObj_def, ← hVy, hsub, hlin0, zero_add]
      have h2 : (1 / 2 : ℝ) * (d ⬝ᵥ (A *ᵥ d)) ≤
          ((1 / 2 : ℝ) * normA * C₁ ^ 2) * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 := by
        calc (1 / 2 : ℝ) * (d ⬝ᵥ (A *ᵥ d))
            ≤ (1 / 2 : ℝ) * (normA * ‖WithLp.toLp 2 d‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hquad_bound (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (normA * (C₁ * ‖WithLp.toLp 2 (x (k + 1) - x k)‖) ^ 2) := by
              gcongr
          _ = ((1 / 2 : ℝ) * normA * C₁ ^ 2) * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 := by ring
      have h3 : ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 ≤ (Δ k - Δ (k + 1)) / γ :=
        (le_div_iff₀' hγ_pos).mpr (hdiss k)
      calc Δ (k + 1)
          ≤ ((1 / 2 : ℝ) * normA * C₁ ^ 2) * ‖WithLp.toLp 2 (x (k + 1) - x k)‖ ^ 2 :=
            h1.le.trans h2
        _ ≤ ((1 / 2 : ℝ) * normA * C₁ ^ 2) * ((Δ k - Δ (k + 1)) / γ) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C₂ * (Δ k - Δ (k + 1)) := by simp only [C₂]; ring
    have hmul : (1 + C₂) * Δ (k + 1) ≤ C₂ * Δ k := by linarith
    rw [show θ * Δ k = C₂ * Δ k / (1 + C₂) by simp only [θ]; ring]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hΔ_geom : ∀ m : ℕ, Δ (K₀ + m) ≤ θ ^ m * Δ K₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      calc Δ (K₀ + m + 1)
          ≤ θ * Δ (K₀ + m) := hΔ_decay (K₀ + m) (Nat.le_add_right K₀ m)
        _ ≤ θ * (θ ^ m * Δ K₀) := mul_le_mul_of_nonneg_left ih hθ_nn
        _ = θ ^ (m + 1) * Δ K₀ := by rw [pow_succ']; ring
  let r : ℝ := Real.sqrt θ
  have hr_lt : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hθ_nn hθ_lt
  let C_step : ℝ := Real.sqrt (Δ K₀ / γ)
  have hdist_geom : ∀ m : ℕ,
      dist (WithLp.toLp 2 (x (K₀ + m))) (WithLp.toLp 2 (x (K₀ + (m + 1)))) ≤
        C_step * r ^ m := fun m ↦ by
    rw [dist_comm, dist_eq_norm]
    have hnorm_sq : ‖WithLp.toLp 2 (x (K₀ + (m + 1))) - WithLp.toLp 2 (x (K₀ + m))‖ ^ 2 ≤
        (Δ K₀ / γ) * θ ^ m := by
      have hsub_eq : WithLp.toLp 2 (x (K₀ + (m + 1))) - WithLp.toLp 2 (x (K₀ + m)) =
          WithLp.toLp 2 (x (K₀ + m + 1) - x (K₀ + m)) := by
        ext i; simp [add_assoc]
      rw [hsub_eq]
      have hd := hdiss (K₀ + m)
      have hle : Δ (K₀ + m) - Δ (K₀ + m + 1) ≤ θ ^ m * Δ K₀ := by
        linarith [hΔ_geom m, hΔ_nonneg (K₀ + m + 1)]
      have hdiv : ‖WithLp.toLp 2 (x (K₀ + m + 1) - x (K₀ + m))‖ ^ 2 ≤
          (θ ^ m * Δ K₀) / γ := (le_div_iff₀' hγ_pos).mpr (hd.trans hle)
      linarith [show (θ ^ m * Δ K₀) / γ = (Δ K₀ / γ) * θ ^ m by ring]
    have hrhs_eq : (C_step * r ^ m) ^ 2 = (Δ K₀ / γ) * θ ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
        Real.sq_sqrt (div_nonneg (hΔ_nonneg K₀) hγ_pos.le), Real.sq_sqrt hθ_nn]
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)),
      hrhs_eq]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hcauchy : CauchySeq fun m : ℕ ↦ WithLp.toLp 2 (x (K₀ + m)) :=
    cauchySeq_of_le_geometric r C_step hr_lt hdist_geom
  obtain ⟨xLimE, hxLimE⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_tendE : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (x k)) atTop (𝓝 xLimE) :=
    (tendsto_add_atTop_iff_nat K₀).mp (hxLimE.congr fun m ↦ by simp only [add_comm K₀ m])
  have hx_tend : Tendsto x atTop (𝓝 xLimE.ofLp) :=
    ((EuclideanSpace.equiv ι ℝ).continuous.tendsto xLimE).comp hx_tendE
  have hy_tendE : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (y k)) atTop (𝓝 xLimE) := by
    have hdiffE : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (y k))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hKC_tend : Tendsto (fun k ↦ C_H * K * ‖WithLp.toLp 2 (x (k + 1) - x k)‖)
          atTop (𝓝 0) := by
        simpa using hnorm_tend.const_mul (C_H * K)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKC_tend
        (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
      rw [eventually_atTop]
      refine ⟨K₀, fun k hk ↦ ?_⟩
      exact (hy_spec k hk).2
    have hsub := (hx_tendE.comp (tendsto_add_atTop_nat 1)).sub hdiffE
    simpa using hsub
  have hy_tend : Tendsto y atTop (𝓝 xLimE.ofLp) :=
    ((EuclideanSpace.equiv ι ℝ).continuous.tendsto xLimE).comp hy_tendE
  have hxLim_feas : Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 xLimE.ofLp :=
    (Optimization.isClosed_qpFeasibleSet (-1 : Matrix ι ι ℝ) 0).mem_of_tendsto hx_tend
      (Eventually.of_forall hx_feas)
  have hy_obj : ∀ k ≥ K₀, Optimization.qpObj A (-b) (y k) = vStar := fun k hk ↦ by
    obtain ⟨hy_lcp, -, -⟩ := isLCPSolution_of_mem_luoTsengPolyhedron (hy_spec k hk).1
    rw [← nqpObj_def]
    exact hvStar_eq (y k) ((isLCPSolution_iff_isQPPrimalOpt hA hdiag b (y k)).mp hy_lcp)
  have hxLim_obj : Optimization.qpObj A (-b) xLimE.ofLp = vStar := by
    have hobj_tend : Tendsto (fun k ↦ Optimization.qpObj A (-b) (y k)) atTop
        (𝓝 (Optimization.qpObj A (-b) xLimE.ofLp)) :=
      ((Optimization.continuous_qpObj A (-b)).tendsto xLimE.ofLp).comp hy_tend
    have hconst : Tendsto (fun k ↦ Optimization.qpObj A (-b) (y k)) atTop (𝓝 vStar) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hy_obj k hk).symm⟩)
    exact tendsto_nhds_unique hobj_tend hconst
  have hxLim_opt : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLimE.ofLp :=
    ⟨hxLim_feas, fun q hq ↦ hxLim_obj.symm ▸ hxRef.le_of_feasible hq⟩
  exact ⟨xLimE.ofLp, hxLim_opt, hx_tend⟩

/-- **APSOR convergence for feasible SPSD problems**: when `A` is
symmetric positive semidefinite with strictly positive diagonal entries, the optimal set of `(P1)`
is nonempty, and `ω k ∈ [ε_ω, M_ω]` with `0 < ε_ω` and `M_ω < 2`, `apsorIter A b ω x₀` converges
from any `x₀` to an optimal solution of `(P1)`. -/
theorem apsorIter_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ω k ∧ ω k ≤ M_ω) (x₀ : ι → ℝ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (apsorIter A b ω x₀) Filter.atTop (𝓝 xLim) := by
  by_cases hne : Nonempty ι
  · let x₁ : ι → ℝ := apsorIter A b ω x₀ 1
    have hx₁ : ∀ i, 0 ≤ x₁ i := apsorIter_nonneg A b ω x₀ (Or.inl Nat.one_pos)
    obtain ⟨xLim, hxLim, htend⟩ := apsorIter_tendsto_of_posSemidef_nonneg hA hdiag b hXne hε hM
      (fun k ↦ hω (k + 1)) hx₁
    have htend' : Tendsto (fun k ↦ apsorIter A b ω x₀ (k + 1)) atTop (𝓝 xLim) :=
      htend.congr fun k ↦ (apsorIter_shift A b ω x₀ k).symm
    exact ⟨xLim, hxLim, (tendsto_add_atTop_iff_nat 1).mp htend'⟩
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, ⟨fun i ↦ isEmptyElim i, fun q _ ↦ ?_⟩, tendsto_const_nhds.congr fun k ↦ ?_⟩
    · have hq0 : q = 0 := Subsingleton.elim q 0
      rw [hq0]
    · exact Subsingleton.elim 0 (apsorIter A b ω x₀ k)

/-- **PSOR convergence for feasible SPSD problems** (`\label{thm:psor_spsd}`, sufficiency): when
`A` is symmetric positive semidefinite with strictly positive diagonal entries, the optimal set of
`(P1)` is nonempty, and `0 < ω < 2`, `psorIter A b ω x₀` converges from any `x₀` to an optimal
solution of `(P1)`. -/
theorem psorIter_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x₀ : ι → ℝ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (psorIter A b ω x₀) Filter.atTop (𝓝 xLim) := by
  have heq : psorIter A b ω x₀ = apsorIter A b (fun _ ↦ ω) x₀ :=
    funext (psorIter_eq_apsorIter A b ω x₀)
  rw [heq]
  exact apsorIter_tendsto_of_posSemidef hA hdiag b hXne hω0 hω2 (fun _ ↦ ⟨le_rfl, le_rfl⟩) x₀

/-- **PSOR convergence equivalence for feasible SPSD problems**: for any
symmetric positive semidefinite `A` with strictly positive diagonal entries,
`psorIter A b ω x₀` converges to an optimal solution of `(P1)` for all feasible-optimum `b` and
all `x₀ ≥ 0` if and only if `0 < ω ∧ ω < 2`. -/
theorem psorIter_spsd_converges_iff_mem_Ioo {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (ω : ℝ) :
    (0 < ω ∧ ω < 2) ↔
      ∀ (b x₀ : ι → ℝ), (∀ i, 0 ≤ x₀ i) →
        {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty →
        ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
          Filter.Tendsto (psorIter A b ω x₀) Filter.atTop (𝓝 xLim) := by
  refine ⟨fun hω b x₀ _ hXne ↦ psorIter_tendsto_of_posSemidef hA hdiag b hXne hω.1 hω.2 x₀,
    fun hconv ↦ ?_⟩
  by_contra hnot
  rcases le_or_gt ω 0 with hω_le | hω_pos
  · obtain ⟨x₀, hx₀_nn, hXne, hno⟩ := exists_nonopt_lim_psorIter_of_nonpos hA hdiag hω_le
    exact hno (hconv 0 x₀ hx₀_nn hXne)
  · have hω2 : 2 ≤ ω := by
      by_contra hlt
      exact hnot ⟨hω_pos, lt_of_not_ge hlt⟩
    obtain ⟨b, hXne, hno⟩ := exists_nonconv_psorIter_of_ge_two hA hdiag hω2
    obtain ⟨xLim, _, htend⟩ := hconv b 0 (fun _ ↦ le_rfl) hXne
    exact hno ⟨xLim, htend⟩

end SPSDConvergence

/-! ### Limit Dependence on `(ω, x₀)` for Singular SPSD Problems -/

section LimitDependenceWitness

private lemma spsdWitness_filter_lt0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
private lemma spsdWitness_filter_gt0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
private lemma spsdWitness_filter_lt1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
private lemma spsdWitness_filter_gt1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide

/-- **Limit dependence witness** (Section 2, L327): on the singular symmetric positive
semidefinite matrix `A = Matrix.of ![![1, 1], ![1, 1]]` (`∀ i, 0 < A i i`) and `b = ![1, 1]`,
`psorIter A b 1 0 → ![1, 0]`, `psorIter A b (1 / 2) 0 → ![2 / 3, 1 / 3]`
(via the explicit closed form `![(2 / 3) * (1 - (1 / 4)^k), (1 / 3) * (1 - (1 / 4)^k)]`), and
`psorIter A b 1 ![0, 1] → ![0, 1]`, producing three pairwise distinct optimal solutions of
`(P1)`. -/
theorem exists_spsd_psor_limit_depends_on_omega_and_init :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let b : Fin 2 → ℝ := ![1, 1]
    let y : ℕ → Fin 2 → ℝ :=
      fun k ↦ ![(2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k), (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)]
    A.PosSemidef ∧ (∀ i : Fin 2, 0 < A i i) ∧
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 0] ∧
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![2 / 3, 1 / 3] ∧
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![0, 1] ∧
      Filter.Tendsto (psorIter A b 1 0) Filter.atTop (𝓝 ![1, 0]) ∧
      (∀ k : ℕ, psorIter A b (1 / 2) 0 k = y k) ∧
      Filter.Tendsto (psorIter A b (1 / 2) 0) Filter.atTop (𝓝 ![2 / 3, 1 / 3]) ∧
      Filter.Tendsto (psorIter A b 1 ![0, 1]) Filter.atTop (𝓝 ![0, 1]) ∧
      (![(1 : ℝ), 0] ≠ ![2 / 3, 1 / 3]) ∧
      (![(1 : ℝ), 0] ≠ ![0, 1]) ∧
      (![(2 / 3 : ℝ), 1 / 3] ≠ ![0, 1]) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let b : Fin 2 → ℝ := ![1, 1]
  let y : ℕ → Fin 2 → ℝ :=
    fun k ↦ ![(2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k), (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)]
  have hA : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose]
    · simp only [star_trivial]
      have hq : x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 := by
        simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      exact sq_nonneg _
  have hdiag : ∀ i : Fin 2, 0 < A i i := fun i ↦ by fin_cases i <;> norm_num [A]
  have hopt_of_sum : ∀ z : Fin 2 → ℝ, (∀ i, 0 ≤ z i) → z 0 + z 1 = 1 →
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 z := fun z hz hsum ↦ by
    rw [← isLCPSolution_iff_isQPPrimalOpt hA hdiag b z, Complementarity.isLCPSolution_iff]
    have hAz : ∀ i : Fin 2, (A *ᵥ z + (-b)) i = 0 := fun i ↦ by
      fin_cases i <;> simp [A, b, dotProduct, Fin.sum_univ_two, hsum]
    exact ⟨hz, fun i ↦ by simp [hAz i], fun i ↦ by simp [hAz i]⟩
  have hopt1 : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 0] :=
    hopt_of_sum ![1, 0] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  have hopt2 :
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![2 / 3, 1 / 3] :=
    hopt_of_sum ![2 / 3, 1 / 3] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  have hopt3 : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![0, 1] :=
    hopt_of_sum ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  have hstep_eval : ∀ (ω : ℝ) (x : Fin 2 → ℝ),
      psorStep A b ω x 0 = max ((1 - ω) * x 0 + ω * (1 - x 1)) 0 ∧
      psorStep A b ω x 1 = max ((1 - ω) * x 1 + ω * (1 - psorStep A b ω x 0)) 0 :=
    fun ω x ↦ by
      constructor
      · rw [psorStep_apply, spsdWitness_filter_lt0, spsdWitness_filter_gt0]
        simp [A, b]
      · rw [psorStep_apply, spsdWitness_filter_lt1, spsdWitness_filter_gt1]
        simp [A, b]
  have hstep_10 : psorStep A b 1 0 = ![1, 0] := by
    obtain ⟨h0, h1⟩ := hstep_eval 1 0
    simp only [Pi.zero_apply, sub_self, zero_mul, sub_zero, one_mul, zero_add] at h0 h1
    ext i
    fin_cases i <;> dsimp
    · rw [h0]; norm_num
    · rw [h1, h0]; norm_num
  have hfix_10 : psorStep A b 1 ![1, 0] = ![1, 0] :=
    (psorStep_eq_self_iff_isQPPrimalOpt hA hdiag b one_pos _).mpr hopt1
  have htraj1 : ∀ k ≥ 1, psorIter A b 1 0 k = ![1, 0] := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp [hstep_10]
    | succ m ih => rw [psorIter_succ, ih (by omega), hfix_10]
  have htend1 : Tendsto (psorIter A b 1 0) atTop (𝓝 ![1, 0]) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ (htraj1 k hk).symm⟩)
  have hpow_le : ∀ k : ℕ, (1 / 4 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have htraj2 : ∀ k : ℕ, psorIter A b (1 / 2) 0 k = y k := fun k ↦ by
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp [y]
    | succ k ih =>
      rw [psorIter_succ, ih]
      obtain ⟨h0, h1⟩ := hstep_eval (1 / 2) (y k)
      have h0_eq : psorStep A b (1 / 2) (y k) 0 = y (k + 1) 0 := by
        rw [h0]
        have heq : (1 - (1 / 2 : ℝ)) * y k 0 + (1 / 2 : ℝ) * (1 - y k 1) = y (k + 1) 0 := by
          simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ']
          ring
        have hnn : 0 ≤ y (k + 1) 0 := by
          simp only [y, Matrix.cons_val_zero]
          exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hpow_le (k + 1)))
        rw [heq, max_eq_left hnn]
      have h1_eq : psorStep A b (1 / 2) (y k) 1 = y (k + 1) 1 := by
        rw [h1, h0_eq]
        have heq : (1 - (1 / 2 : ℝ)) * y k 1 + (1 / 2 : ℝ) * (1 - y (k + 1) 0) =
            y (k + 1) 1 := by
          simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ']
          ring
        have hnn : 0 ≤ y (k + 1) 1 := by
          simp only [y, Matrix.cons_val_one]
          exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hpow_le (k + 1)))
        rw [heq, max_eq_left hnn]
      ext i
      fin_cases i <;> dsimp
      · exact h0_eq
      · exact h1_eq
  have hy_tend : Tendsto y atTop (𝓝 ![2 / 3, 1 / 3]) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have ht : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) atTop
          (𝓝 ((2 / 3 : ℝ) * (1 - 0))) := (tendsto_const_nhds.sub hpow).const_mul (2 / 3)
      simpa [y] using ht
    · have ht : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) atTop
          (𝓝 ((1 / 3 : ℝ) * (1 - 0))) := (tendsto_const_nhds.sub hpow).const_mul (1 / 3)
      simpa [y] using ht
  have htend2 : Tendsto (psorIter A b (1 / 2) 0) atTop (𝓝 ![2 / 3, 1 / 3]) :=
    hy_tend.congr fun k ↦ (htraj2 k).symm
  have hfix_01 : psorStep A b 1 ![0, 1] = ![0, 1] :=
    (psorStep_eq_self_iff_isQPPrimalOpt hA hdiag b one_pos _).mpr hopt3
  have htraj3 : ∀ k : ℕ, psorIter A b 1 ![0, 1] k = ![0, 1] := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [psorIter_succ, ih, hfix_01]
  have htend3 : Tendsto (psorIter A b 1 ![0, 1]) atTop (𝓝 ![0, 1]) :=
    tendsto_const_nhds.congr fun k ↦ (htraj3 k).symm
  refine ⟨hA, hdiag, hopt1, hopt2, hopt3, htend1, htraj2, htend2, htend3, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · intro h; have h0 := congr_fun h 0; norm_num at h0

end LimitDependenceWitness

end Papers.arxiv_2112_05311
