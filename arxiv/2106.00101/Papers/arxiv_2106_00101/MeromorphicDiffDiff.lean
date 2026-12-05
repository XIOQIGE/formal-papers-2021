module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2106_00101.Defs

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.LowerOrderSet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_2106_00101.PrelimLemmas

/-!
# Order Lower Bounds for Meromorphic Differential-Difference Equations

Formalization of Theorem `1.2` and Theorem `D` (repaired together with a genuine-carrier
counterexample to the printed statement) from Bellaama and Belaïdi
(`main.tex`, `arXiv:2106.00101v1`) under standard Lean axioms.

1. **Non-homogeneous and homogeneous meromorphic-coefficient bounds** (`theorem_1_2_general`,
   `theorem_1_2`, `theorem_1_2_nonhomogeneous`, `theorem_1_2_homogeneous`):
   establishes `lowerOrder (A l 0) ≤ nevanlinnaOrder f` when `¬ (F =ᶠ[codiscrete ℂ] 0)` and
   `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f` when `F =ᶠ[codiscrete ℂ] 0` and
   `¬ (f =ᶠ[codiscrete ℂ] 0)` under maximal lower-order or dominant lower-type hypotheses on
   `A l 0` together with `poleConvergenceExponent (A l 0) < lowerOrder (A l 0)`.
2. **Deficiency-weighted homogeneous meromorphic-coefficient bound and disproof**
   (`theorem_D_repaired`, `not_theorem_D_unrepaired`):
   proves `lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f` when the sum of Nevanlinna types of other
   maximal-order coefficients (plus `lowerType (A a b)` when `lowerOrder (A l 0) =
   lowerOrder (A a b)`) is strictly bounded by `nevanlinnaDeficiency (A l 0) ⊤ *
   lowerType (A l 0)`, and exhibits an explicit non-zero entire system with non-zero distinct
   shifts and a periodic exponential solution disproving the printed `max`-type condition.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:

* `theorem_1_2_general`: generalized meromorphic-coefficient order lower bound conditioning the
  type contribution of `F` on `nevanlinnaOrder F = lowerOrder (A l 0)` without requiring
  `lowerType (A l 0) < ⊤`.
* `theorem_1_2`: printed five-condition meromorphic-coefficient order lower bound.
* `theorem_1_2_nonhomogeneous`: non-homogeneous projection of `theorem_1_2`.
* `theorem_1_2_homogeneous`: homogeneous specialization (`F = 0`) of `theorem_1_2_general`.
* `theorem_D_repaired`: repaired deficiency-weighted homogeneous order lower bound summing the
  Nevanlinna types of maximal-order coefficients.
* `not_theorem_D_unrepaired`: counterexample disproving the printed `max`-type statement of
  Theorem `D` on non-zero entire coefficients with non-zero distinct shifts.

## Source correspondence

* `main.tex`:
  - Theorem `D` (lines 213–233): `theorem_D_repaired`, `not_theorem_D_unrepaired`
  - Theorem `1.2` (lines 275–311) and proof (lines 873–1294, Eqs. `(3.21)`–`(3.41)`):
    `theorem_1_2_general`, `theorem_1_2`, `theorem_1_2_nonhomogeneous`, `theorem_1_2_homogeneous`

## Formalization Notes

* In Theorem `D` (`main.tex`, lines 213–233, citing Chen–Zheng),
  condition `(4)` bounds only `max {τ(A_{ij}) : ρ(A_{ij}) = μ(A_{l0}), (i, j) ≠ (a, b), (l, 0)}`
  by `δ(∞, A_{l0}) τ̲(A_{l0})` and omits the joint condition when both `μ(A_{l0}) = μ(A_{ab})`
  and `μ(A_{l0}) = max ρ(A_{ij})`. Unlike maximum-modulus log-type on entire functions,
  Nevanlinna proximity is only additive up to `O(1)` across sums of meromorphic terms, so types
  must be summed (as in Theorem `1.2` conditions `(3)`–`(4)`). `not_theorem_D_unrepaired`
  constructs an explicit `n = 3, m = 0` homogeneous equation with non-zero distinct shifts
  `c = ![1, 2, 3, 4]`, non-zero entire coefficients `A 0 0 z = -(exp z + exp (-z) + 1)`,
  `A 1 0 z = 1`, `A 2 0 z = exp z`, `A 3 0 z = exp (-z)`, and solution `f z = exp (2 π i z)`
  satisfying all standing and printed assumptions of Theorem `D` (`δ(∞, A 0 0) = 1`,
  `μ(A 0 0) = 1`, `τ̲(A 0 0) = 2 / π`, `τ(A 2 0) = τ(A 3 0) = 1 / π < 2 / π`), while
  `ρ(f) = 1 < 2 = μ(A 0 0) + 1`. `theorem_D_repaired` proves the sharp summed-type statement.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology ValueDistribution
open scoped ENNReal Finset NNReal

attribute [local instance 10] Classical.propDecidable

/-! ### Section 1: Private Asymptotic and Proximity Bounds -/

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma characteristic_eq_add_logCounting {f : ℂ → ℂ} (r : ℝ) :
    characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl

private lemma proximity_le_characteristic {f : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r) :
    proximity f ⊤ r ≤ characteristic f ⊤ r := by
  rw [characteristic_eq_add_logCounting]
  linarith [logCounting_nonneg (f := f) (e := ⊤) hr]

private lemma nevanlinnaDeficiency_top_le_one (f : ℂ → ℂ) :
    nevanlinnaDeficiency f ⊤ ≤ 1 := by
  rw [nevanlinnaDeficiency_def]
  refine liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
  obtain ⟨r, hr1, hcr⟩ := ((eventually_ge_atTop (1 : ℝ)).and hc).exists
  have hdiv : proximity f ⊤ r / characteristic f ⊤ r ≤ 1 :=
    div_le_one_of_le₀ (proximity_le_characteristic hr1) (characteristic_nonneg hr1)
  exact hcr.trans ((ENNReal.ofReal_le_ofReal hdiv).trans_eq ENNReal.ofReal_one)

private lemma eventually_all_finset {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ i ∈ s, ∀ᶠ r : ℝ in atTop, P i r) :
    ∀ᶠ r : ℝ in atTop, ∀ i ∈ s, P i r := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with r har hsr i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact har
    · exact hsr i his

private lemma isLittleO_const_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) :
    (fun _ : ℝ ↦ C) =o[atTop] fun r : ℝ ↦ r ^ α := by
  rw [isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr h0 ↦
    absurd h0 (Real.rpow_pos_of_pos hr α).ne')]
  have h0 : Tendsto (fun r : ℝ ↦ C * r ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]

private lemma isLittleO_rpow_rpow {α β : ℝ} (h : α < β) :
    (fun r : ℝ ↦ r ^ α) =o[atTop] fun r : ℝ ↦ r ^ β := by
  rw [isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr h0 ↦
    absurd h0 (Real.rpow_pos_of_pos hr β).ne')]
  have h0 : Tendsto (fun r : ℝ ↦ r ^ (-(β - α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr h)
  refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only
  rw [show -(β - α) = α - β by ring, Real.rpow_sub hr]

private lemma eventually_sum_isBigO_le_rpow {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {w : ℝ → ℝ} (hO : ∀ i ∈ s, g i =O[atTop] w) {α : ℝ}
    (hw : w =o[atTop] fun r : ℝ ↦ r ^ α) :
    ∀ᶠ r : ℝ in atTop, ∑ i ∈ s, g i r ≤ (1 / 9 : ℝ) * r ^ α := by
  have hsum_O : (fun r : ℝ ↦ ∑ i ∈ s, g i r) =O[atTop] w :=
    (IsBigO.sum fun i hi ↦ hO i hi).congr_left fun r ↦ Finset.sum_apply r s g
  have hsum_o : (fun r : ℝ ↦ ∑ i ∈ s, g i r) =o[atTop] fun r : ℝ ↦ r ^ α :=
    hsum_O.trans_isLittleO hw
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsum_o.bound (by positivity : (0 : ℝ) < 1 / 9)]
    with r hr hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.le α)] at hbd
  exact (le_abs_self _).trans hbd

private lemma meromorphic_logDeriv_shift {f : ℂ → ℂ} (hf : Meromorphic f) (w : ℂ) (j : ℕ) :
    Meromorphic (fun z ↦ iteratedDeriv j f (z + w) / f (z + w)) := by
  have hg : Meromorphic (fun z ↦ f (z + w)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hd : Meromorphic (iteratedDeriv j (fun z ↦ f (z + w))) := by
    rw [iteratedDeriv_eq_iterate]
    exact hg.iterated_deriv
  have heq : (fun z ↦ iteratedDeriv j f (z + w) / f (z + w)) =
      fun z ↦ iteratedDeriv j (fun u ↦ f (u + w)) z / f (z + w) := by
    ext z; rw [iteratedDeriv_comp_add_const]
  rw [heq]
  exact hd.div hg

private lemma proximity_sum_erase_coeff_le {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} (hA : ∀ i j, Meromorphic (A i j))
    {c : Fin (n + 1) → ℂ} {f : ℂ → ℂ} (hf : Meromorphic f) (hf_fin : nevanlinnaOrder f < ⊤)
    (l : Fin (n + 1)) {σ : ℝ} (hσ0 : 0 ≤ σ) (hρ : (nevanlinnaOrder f).toReal - 1 ≤ σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      proximity (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
        fun z ↦ A q.1 q.2 z * (iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)) *
          (f (z + c q.1) / f (z + c l))) ⊤ r ≤
        (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) +
          (1 / 3 : ℝ) * r ^ (σ + 2 * ε) := by
  set S := Finset.univ.erase (l, (0 : Fin (m + 1)))
  let L : Fin (n + 1) × Fin (m + 1) → ℂ → ℂ :=
    fun q z ↦ iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)
  let Q : Fin (n + 1) × Fin (m + 1) → ℂ → ℂ :=
    fun q z ↦ f (z + c q.1) / f (z + c l)
  let T : Fin (n + 1) × Fin (m + 1) → ℂ → ℂ := fun q ↦ A q.1 q.2 * L q * Q q
  have hL_mero : ∀ q, Meromorphic (L q) := fun q ↦ meromorphic_logDeriv_shift hf (c q.1) q.2
  have hQ_mero : ∀ q, Meromorphic (Q q) := fun q ↦
    (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf)
  have hT_mero : ∀ q ∈ S, Meromorphic (T q) := fun q _ ↦
    ((hA q.1 q.2).mul (hL_mero q)).mul (hQ_mero q)
  have hL_O : ∀ q ∈ S, proximity (L q) ⊤ =O[atTop] Real.log := by
    intro q _
    let g : ℂ → ℂ := fun z ↦ f (z + c q.1)
    have hg_mero : Meromorphic g :=
      Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
    have hg_fin : nevanlinnaOrder g < ⊤ := (lemma_2_3_nevanlinnaOrder hf (c q.1)).trans_lt hf_fin
    have heq : L q = fun z ↦ iteratedDeriv (q.2 : ℕ) g z / g z := by
      ext z; dsimp [L, g]; rw [iteratedDeriv_comp_add_const]
    rw [heq]
    exact lemma_2_8_finite_order hg_mero hg_fin q.2
  have hQ_O : ∀ q ∈ S,
      proximity (Q q) ⊤ =O[atTop] fun r : ℝ ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε) :=
    fun q _ ↦ lemma_2_7 hf hf_fin (c q.1) (c l) hε
  have hlog_o : Real.log =o[atTop] fun r : ℝ ↦ r ^ (σ + 2 * ε) :=
    isLittleO_log_rpow_atTop (by linarith)
  have hrpow_o : (fun r : ℝ ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε)) =o[atTop]
      fun r : ℝ ↦ r ^ (σ + 2 * ε) := isLittleO_rpow_rpow (by linarith)
  have hconst_o : (fun _ : ℝ ↦ Real.log (#S : ℝ)) =o[atTop] fun r : ℝ ↦ r ^ (σ + 2 * ε) :=
    isLittleO_const_rpow (by linarith) (Real.log (#S : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_sum_isBigO_le_rpow S hL_O hlog_o,
    eventually_sum_isBigO_le_rpow S hQ_O hrpow_o,
    hconst_o.bound (by positivity : (0 : ℝ) < 1 / 9)]
    with r hr1 hL_bd hQ_bd hC_bd
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hC_bd
  have hC_le := (le_abs_self _).trans hC_bd
  have hsum := proximity_sum_top_le S T hT_mero r
  simp only [Pi.add_apply, Finset.sum_apply] at hsum
  have hterm : ∀ q ∈ S, proximity (T q) ⊤ r ≤
      characteristic (A q.1 q.2) ⊤ r + proximity (L q) ⊤ r + proximity (Q q) ⊤ r := by
    intro q _
    have h1 := proximity_mul_top_le ((hA q.1 q.2).mul (hL_mero q)) (hQ_mero q) r
    have h2 := proximity_mul_top_le (hA q.1 q.2) (hL_mero q) r
    simp only [Pi.add_apply] at h1 h2
    linarith [proximity_le_characteristic (f := A q.1 q.2) hr1]
  have htot := hsum.trans (add_le_add (Finset.sum_le_sum hterm) le_rfl)
  simp only [Finset.sum_add_distrib] at htot
  have hrp_nn : 0 ≤ r ^ (σ + 2 * ε) := Real.rpow_nonneg hr_pos.le _
  change proximity (∑ q ∈ S, T q) ⊤ r ≤
    (∑ q ∈ S, characteristic (A q.1 q.2) ⊤ r) + (1 / 3 : ℝ) * r ^ (σ + 2 * ε)
  linarith

private lemma eventually_characteristic_inv_shift_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_fin : nevanlinnaOrder f < ⊤) (w : ℂ) {σ : ℝ} (hρ : (nevanlinnaOrder f).toReal ≤ σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      characteristic (fun z ↦ (f (z + w))⁻¹) ⊤ r + Real.log 2 ≤
        (1 / 3 : ℝ) * r ^ (σ + 2 * ε) := by
  let g : ℂ → ℂ := fun z ↦ f (z + w)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg_ord : nevanlinnaOrder g = nevanlinnaOrder f := lemma_2_3_nevanlinnaOrder hf w
  have hg_fin : nevanlinnaOrder g < ⊤ := hg_ord.trans_lt hf_fin
  let C_inv : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| + Real.log 2
  have ho₁ : (fun r : ℝ ↦ r ^ ((nevanlinnaOrder g).toReal + ε)) =o[atTop]
      fun r : ℝ ↦ r ^ (σ + 2 * ε) := isLittleO_rpow_rpow (by rw [hg_ord]; linarith)
  have ho₂ : (fun _ : ℝ ↦ C_inv) =o[atTop] fun r : ℝ ↦ r ^ (σ + 2 * ε) :=
    isLittleO_const_rpow (by linarith [ENNReal.toReal_nonneg (a := nevanlinnaOrder f)]) C_inv
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_characteristic_le_rpow hg_fin hε,
    ho₁.bound (by positivity : (0 : ℝ) < 1 / 6),
    ho₂.bound (by positivity : (0 : ℝ) < 1 / 6)] with r hr1 hgr hb1 hb2
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hb1 hb2
  have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1
  have hb1' := (le_abs_self _).trans hb1
  have hb2' := (le_abs_self _).trans hb2
  dsimp [C_inv] at hb2'
  change characteristic g⁻¹ ⊤ r + Real.log 2 ≤ (1 / 3 : ℝ) * r ^ (σ + 2 * ε)
  linarith

/-! ### Section 2: Unified Four-Case Asymptotic Contradiction Engine -/

private lemma exists_real_lt_of_forall_lt {ι : Type*} (s : Finset ι) {g : ι → ℝ≥0∞}
    {μ : ℝ≥0∞} (hμ_pos : 0 < μ) (hμ_fin : μ < ⊤) (hlt : ∀ q ∈ s, g q < μ) :
    ∃ α : ℝ, α < μ.toReal ∧ ∀ q ∈ s, (g q).toReal ≤ α := by
  have hsup_lt : s.sup g < μ := (Finset.sup_lt_iff hμ_pos).mpr hlt
  have hsup_fin : s.sup g < ⊤ := hsup_lt.trans hμ_fin
  exact ⟨(s.sup g).toReal, (ENNReal.toReal_lt_toReal hsup_fin.ne hμ_fin.ne).mpr hsup_lt,
    fun q hq ↦ ENNReal.toReal_mono hsup_fin.ne (Finset.le_sup hq)⟩

private lemma eventually_sum_subleading_le_mul_rpow {ι : Type*} (s : Finset ι)
    {H : ι → ℂ → ℂ} {μ : ℝ≥0∞} (hμ_pos : 0 < μ) (hμ_fin : μ < ⊤)
    (hlt : ∀ q ∈ s, nevanlinnaOrder (H q) < μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop,
      ∑ q ∈ s, characteristic (H q) ⊤ r ≤ δ * r ^ μ.toReal := by
  have hsup_lt : s.sup (fun q ↦ nevanlinnaOrder (H q)) < μ :=
    (Finset.sup_lt_iff hμ_pos).mpr hlt
  have hsup_fin : s.sup (fun q ↦ nevanlinnaOrder (H q)) < ⊤ := hsup_lt.trans hμ_fin
  have hβ_lt : (s.sup (fun q ↦ nevanlinnaOrder (H q))).toReal < μ.toReal :=
    (ENNReal.toReal_lt_toReal hsup_fin.ne hμ_fin.ne).mpr hsup_lt
  set β := (s.sup (fun q ↦ nevanlinnaOrder (H q))).toReal
  set ε := (μ.toReal - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev_each : ∀ q ∈ s, ∀ᶠ r : ℝ in atTop, characteristic (H q) ⊤ r ≤ r ^ (β + ε) := by
    intro q hq
    have hq_fin : nevanlinnaOrder (H q) < ⊤ := (hlt q hq).trans hμ_fin
    have hq_le : (nevanlinnaOrder (H q)).toReal ≤ β :=
      ENNReal.toReal_mono hsup_fin.ne (Finset.le_sup (f := fun q ↦ nevanlinnaOrder (H q)) hq)
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_characteristic_le_rpow hq_fin hε]
      with r hr1 hbd
    exact hbd.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  have hev_all : ∀ᶠ r : ℝ in atTop, ∀ q ∈ s, characteristic (H q) ⊤ r ≤ r ^ (β + ε) :=
    eventually_all_finset s hev_each
  have ho : (fun r : ℝ ↦ (#s : ℝ) * r ^ (β + ε)) =o[atTop] fun r : ℝ ↦ r ^ μ.toReal :=
    (isLittleO_rpow_rpow (by dsimp [ε]; linarith)).const_mul_left (#s : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_all, ho.bound hδ] with r hr hall hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hbd
  have hsum : ∑ q ∈ s, characteristic (H q) ⊤ r ≤ (#s : ℝ) * r ^ (β + ε) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s (fun q ↦ characteristic (H q) ⊤ r)
      (r ^ (β + ε)) hall
  exact hsum.trans ((le_abs_self _).trans hbd)

private lemma four_case_contradiction {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {F : ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)} {Φ : ℝ → ℝ} {L_enn : ℝ≥0∞} {σ₀ : ℝ}
    (hA : ∀ i j, Meromorphic (A i j))
    (h0_lt_mu : 0 < lowerOrder (A l 0))
    (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) → lowerType (A k p) < L_enn)
    (h3 : ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) +
        (if nevanlinnaOrder F = lowerOrder (A l 0) then nevanlinnaType F else 0) < L_enn)
    (h4 : lowerOrder (A l 0) = lowerOrder (A k p) →
      ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) +
        (if nevanlinnaOrder F = lowerOrder (A l 0) then nevanlinnaType F else 0) +
        lowerType (A k p) < L_enn)
    (hσ_lt : σ₀ < (lowerOrder (A l 0)).toReal)
    (hΦ_ord : ∀ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      c₀ * r ^ ((lowerOrder (A l 0)).toReal - ε) ≤ Φ r)
    (hΦ_type : ∀ S : ℝ≥0∞, S < L_enn → ∃ τ₀ : ℝ≥0, S < (τ₀ : ℝ≥0∞) ∧
      ∀ᶠ r : ℝ in atTop, (τ₀ : ℝ) * r ^ (lowerOrder (A l 0)).toReal ≤ Φ r)
    (hΦ_ub : ∀ ε > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      Φ r ≤ (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p), characteristic (A q.1 q.2) ⊤ r) +
        characteristic (A k p) ⊤ r + characteristic F ⊤ r + r ^ (σ₀ + 2 * ε)) :
    False := by
  set μ_enn := lowerOrder (A l 0)
  set μ := μ_enn.toReal
  set S_other : Finset (Fin (n + 1) × Fin (m + 1)) :=
    {q ∈ Finset.univ | q ≠ (l, 0) ∧ q ≠ (k, p)}
  let P_max : Prop :=
    (∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧ nevanlinnaOrder (A i j) = μ_enn) ∨
      nevanlinnaOrder F = μ_enn
  by_cases hP : P_max
  · -- Cases (iii) and (iv): maximal order attained among S_other ∪ {F}
    set J : Finset (Fin (n + 1) × Fin (m + 1)) :=
      {q ∈ Finset.univ | q ≠ (l, 0) ∧ q ≠ (k, p) ∧ nevanlinnaOrder (A q.1 q.2) = μ_enn}
    set S_sub : Finset (Fin (n + 1) × Fin (m + 1)) :=
      {q ∈ S_other | nevanlinnaOrder (A q.1 q.2) ≠ μ_enn}
    have hJ_eq : J = {q ∈ S_other | nevanlinnaOrder (A q.1 q.2) = μ_enn} := by
      ext q; simp [J, S_other, and_assoc]
    have hS_sub_lt : ∀ q ∈ S_sub, nevanlinnaOrder (A q.1 q.2) < μ_enn := by
      intro q hq
      simp only [S_sub, S_other, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact lt_of_le_of_ne (h1_ij q.1 q.2 hq.1.1 hq.1.2) hq.2
    set τ₁_enn : ℝ≥0∞ :=
      (∑ q ∈ J, nevanlinnaType (A q.1 q.2)) +
        if nevanlinnaOrder F = μ_enn then nevanlinnaType F else 0
    have hJ_F_bound : ∀ {δ : ℝ}, 0 < δ → τ₁_enn < ⊤ →
        ∀ᶠ r : ℝ in atTop,
          (∑ q ∈ S_other, characteristic (A q.1 q.2) ⊤ r) + characteristic F ⊤ r ≤
            (τ₁_enn.toReal + ((#J : ℝ) + 2) * δ) * r ^ μ := by
      intro δ hδ hτ₁_lt
      have hsum_ne : (∑ q ∈ J, nevanlinnaType (A q.1 q.2)) ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt le_self_add hτ₁_lt)
      have hF_part_ne : (if nevanlinnaOrder F = μ_enn then nevanlinnaType F else 0) ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt le_add_self hτ₁_lt)
      have hJ_ne : ∀ q ∈ J, nevanlinnaType (A q.1 q.2) ≠ ⊤ := fun q hq ↦
        ne_top_of_le_ne_top hsum_ne
          (Finset.single_le_sum (f := fun q ↦ nevanlinnaType (A q.1 q.2)) (fun _ _ ↦ zero_le) hq)
      have hτ₁_real : τ₁_enn.toReal =
          (∑ q ∈ J, (nevanlinnaType (A q.1 q.2)).toReal) +
            (if nevanlinnaOrder F = μ_enn then nevanlinnaType F else 0).toReal := by
        dsimp [τ₁_enn]
        rw [ENNReal.toReal_add hsum_ne hF_part_ne, ENNReal.toReal_sum hJ_ne]
      have hJ_ev : ∀ᶠ r : ℝ in atTop, ∀ q ∈ J,
          characteristic (A q.1 q.2) ⊤ r ≤
            ((nevanlinnaType (A q.1 q.2)).toReal + δ) * r ^ μ := by
        refine eventually_all_finset J fun q hq ↦ ?_
        have hq_ord : nevanlinnaOrder (A q.1 q.2) = μ_enn := by
          simp only [J, Finset.mem_filter] at hq; exact hq.2.2.2
        simpa [hq_ord, μ] using
          eventually_characteristic_le_type_mul (hq_ord ▸ h0_lt_mu) (hq_ord ▸ h1_fin)
            (lt_top_iff_ne_top.mpr (hJ_ne q hq)) hδ
      have hF_ev : ∀ᶠ r : ℝ in atTop, characteristic F ⊤ r ≤
          ((if nevanlinnaOrder F = μ_enn then nevanlinnaType F else 0).toReal + δ) * r ^ μ := by
        by_cases hF_eq : nevanlinnaOrder F = μ_enn
        · have hFt : nevanlinnaType F < ⊤ := by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hF_eq h] at hF_part_ne
            exact lt_top_iff_ne_top.mpr hF_part_ne
          simpa [hF_eq, μ] using
            eventually_characteristic_le_type_mul (hF_eq ▸ h0_lt_mu) (hF_eq ▸ h1_fin) hFt hδ
        · have hF_lt : nevanlinnaOrder F < μ_enn := lt_of_le_of_ne h1_F hF_eq
          have h1 := eventually_sum_subleading_le_mul_rpow ({()} : Finset Unit)
            (H := fun _ ↦ F) h0_lt_mu h1_fin (fun _ _ ↦ hF_lt) hδ
          simpa [hF_eq] using h1
      filter_upwards [eventually_gt_atTop (0 : ℝ), hJ_ev,
        eventually_sum_subleading_le_mul_rpow S_sub h0_lt_mu h1_fin hS_sub_lt hδ, hF_ev]
        with r hr hJr hSr hFr
      have hsplit : ∑ q ∈ S_other, characteristic (A q.1 q.2) ⊤ r =
          (∑ q ∈ J, characteristic (A q.1 q.2) ⊤ r) +
            ∑ q ∈ S_sub, characteristic (A q.1 q.2) ⊤ r := by
        rw [hJ_eq]
        exact (Finset.sum_filter_add_sum_filter_not S_other
          (fun q ↦ nevanlinnaOrder (A q.1 q.2) = μ_enn) _).symm
      have hJ_sum : ∑ q ∈ J, characteristic (A q.1 q.2) ⊤ r ≤
          ((∑ q ∈ J, (nevanlinnaType (A q.1 q.2)).toReal) + (#J : ℝ) * δ) * r ^ μ := by
        calc ∑ q ∈ J, characteristic (A q.1 q.2) ⊤ r
            ≤ ∑ q ∈ J, ((nevanlinnaType (A q.1 q.2)).toReal + δ) * r ^ μ :=
              Finset.sum_le_sum hJr
          _ = ((∑ q ∈ J, (nevanlinnaType (A q.1 q.2)).toReal) + (#J : ℝ) * δ) * r ^ μ := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, hτ₁_real]
      linarith
    set ε_σ := (μ - σ₀) / 4
    have hε_σ : 0 < ε_σ := by dsimp [ε_σ]; linarith
    have ho_σ : (fun r : ℝ ↦ r ^ (σ₀ + 2 * ε_σ)) =o[atTop] fun r : ℝ ↦ r ^ μ :=
      isLittleO_rpow_rpow (by dsimp [ε_σ]; linarith)
    have hK_pos : 0 < (#J : ℝ) + 5 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)
    by_cases hkp_eq : μ_enn = lowerOrder (A k p)
    · -- Case (iv): lowerOrder (A l 0) = lowerOrder (A k p) and P_max
      obtain ⟨τ₀, hτ₀_gt, hτ₀_lb⟩ := hΦ_type (τ₁_enn + lowerType (A k p)) (h4 hkp_eq hP)
      have hτ₁_lt : τ₁_enn < ⊤ :=
        lt_of_le_of_lt le_self_add (hτ₀_gt.trans ENNReal.coe_lt_top)
      have hkp_tau : lowerType (A k p) < ⊤ :=
        lt_of_le_of_lt le_add_self (hτ₀_gt.trans ENNReal.coe_lt_top)
      have hgap : τ₁_enn.toReal + (lowerType (A k p)).toReal < (τ₀ : ℝ) := by
        have hne : τ₁_enn + lowerType (A k p) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨hτ₁_lt.ne, hkp_tau.ne⟩
        have hlt := (ENNReal.toReal_lt_toReal hne ENNReal.coe_ne_top).mpr hτ₀_gt
        rwa [ENNReal.toReal_add hτ₁_lt.ne hkp_tau.ne, ENNReal.coe_toReal] at hlt
      let δ := ((τ₀ : ℝ) - (τ₁_enn.toReal + (lowerType (A k p)).toReal)) / ((#J : ℝ) + 5)
      have hδ : 0 < δ := div_pos (by linarith) hK_pos
      obtain ⟨E₈, _, hE₈_inf, hE₈_bd⟩ :=
        lemma_2_10_toReal (hA k p) (hkp_eq ▸ h0_lt_mu) (hkp_eq ▸ h1_fin) hkp_tau hδ
      have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₈_inf
        hasFiniteLogMeasure_empty
      obtain ⟨r, ⟨hrE₈, _⟩, hr_pos, hlb, hub, hJF, hσ_bd⟩ :=
        (hfreq.and_eventually ((eventually_gt_atTop (0 : ℝ)).and
          (hτ₀_lb.and ((hΦ_ub ε_σ hε_σ).and ((hJ_F_bound hδ hτ₁_lt).and
            (ho_σ.bound hδ)))))).exists
      have hrp_pos : 0 < r ^ μ := Real.rpow_pos_of_pos hr_pos μ
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrp_pos.le] at hσ_bd
      have hkp_r : characteristic (A k p) ⊤ r < ((lowerType (A k p)).toReal + δ) * r ^ μ := by
        simpa [← hkp_eq, μ] using hE₈_bd r hrE₈
      have hσ_r : r ^ (σ₀ + 2 * ε_σ) ≤ δ * r ^ μ := (le_abs_self _).trans hσ_bd
      have hsum_lt : (τ₁_enn.toReal + (lowerType (A k p)).toReal + ((#J : ℝ) + 4) * δ) <
          (τ₀ : ℝ) := by
        have hmul : ((#J : ℝ) + 4) * δ < ((#J : ℝ) + 5) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
        have heq : ((#J : ℝ) + 5) * δ =
            (τ₀ : ℝ) - (τ₁_enn.toReal + (lowerType (A k p)).toReal) :=
          mul_div_cancel₀ _ hK_pos.ne'
        linarith
      have hcoeff_lt := mul_lt_mul_of_pos_right hsum_lt hrp_pos
      linarith
    · -- Case (iii): lowerOrder (A k p) < lowerOrder (A l 0) and P_max
      have hkp_lt : lowerOrder (A k p) < μ_enn := lt_of_le_of_ne h1_kp (Ne.symm hkp_eq)
      have hkp_real : (lowerOrder (A k p)).toReal < μ :=
        (ENNReal.toReal_lt_toReal (hkp_lt.trans h1_fin).ne h1_fin.ne).mpr hkp_lt
      obtain ⟨τ₀, hτ₀_gt, hτ₀_lb⟩ := hΦ_type τ₁_enn (h3 hP)
      have hτ₁_lt : τ₁_enn < ⊤ := hτ₀_gt.trans ENNReal.coe_lt_top
      have hgap : τ₁_enn.toReal < (τ₀ : ℝ) := by
        simpa using (ENNReal.toReal_lt_toReal hτ₁_lt.ne ENNReal.coe_ne_top).mpr hτ₀_gt
      let δ := ((τ₀ : ℝ) - τ₁_enn.toReal) / ((#J : ℝ) + 5)
      have hδ : 0 < δ := div_pos (by linarith) hK_pos
      set ε_kp := (μ - (lowerOrder (A k p)).toReal) / 2
      have hε_kp : 0 < ε_kp := by dsimp [ε_kp]; linarith
      obtain ⟨E₇, _, hE₇_inf, hE₇_bd⟩ := lemma_2_9 (hA k p) (hkp_lt.trans h1_fin) hε_kp
      have ho_kp : (fun r : ℝ ↦ r ^ ((lowerOrder (A k p)).toReal + ε_kp)) =o[atTop]
          fun r : ℝ ↦ r ^ μ := isLittleO_rpow_rpow (by dsimp [ε_kp]; linarith)
      have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₇_inf
        hasFiniteLogMeasure_empty
      obtain ⟨r, ⟨hrE₇, _⟩, hr_pos, hlb, hub, hJF, hkp_o, hσ_bd⟩ :=
        (hfreq.and_eventually ((eventually_gt_atTop (0 : ℝ)).and
          (hτ₀_lb.and ((hΦ_ub ε_σ hε_σ).and ((hJ_F_bound hδ hτ₁_lt).and
            ((ho_kp.bound hδ).and (ho_σ.bound hδ))))))).exists
      have hrp_pos : 0 < r ^ μ := Real.rpow_pos_of_pos hr_pos μ
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrp_pos.le] at hkp_o hσ_bd
      have hkp_r : characteristic (A k p) ⊤ r < δ * r ^ μ :=
        (hE₇_bd r hrE₇).trans_le ((le_abs_self _).trans hkp_o)
      have hσ_r : r ^ (σ₀ + 2 * ε_σ) ≤ δ * r ^ μ := (le_abs_self _).trans hσ_bd
      have hsum_lt : τ₁_enn.toReal + ((#J : ℝ) + 4) * δ < (τ₀ : ℝ) := by
        have hmul : ((#J : ℝ) + 4) * δ < ((#J : ℝ) + 5) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
        have heq : ((#J : ℝ) + 5) * δ = (τ₀ : ℝ) - τ₁_enn.toReal :=
          mul_div_cancel₀ _ hK_pos.ne'
        linarith
      have hcoeff_lt := mul_lt_mul_of_pos_right hsum_lt hrp_pos
      linarith
  · -- Cases (i) and (ii): strictly submaximal order on all of S_other ∪ {F}
    dsimp [P_max] at hP
    push Not at hP
    have hS_lt : ∀ q ∈ S_other, nevanlinnaOrder (A q.1 q.2) < μ_enn := by
      intro q hq
      simp only [S_other, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact lt_of_le_of_ne (h1_ij q.1 q.2 hq.1 hq.2) (hP.1 q.1 q.2 hq.1 hq.2)
    have hF_lt : nevanlinnaOrder F < μ_enn := lt_of_le_of_ne h1_F hP.2
    by_cases hkp_eq : μ_enn = lowerOrder (A k p)
    · -- Case (ii): lowerOrder (A l 0) = lowerOrder (A k p) and ¬ P_max
      obtain ⟨τ₀, hτ₀_gt, hτ₀_lb⟩ := hΦ_type (lowerType (A k p)) (h2 hkp_eq)
      have hkp_tau : lowerType (A k p) < ⊤ := hτ₀_gt.trans ENNReal.coe_lt_top
      have hgap : (lowerType (A k p)).toReal < (τ₀ : ℝ) := by
        simpa using (ENNReal.toReal_lt_toReal hkp_tau.ne ENNReal.coe_ne_top).mpr hτ₀_gt
      set δ := ((τ₀ : ℝ) - (lowerType (A k p)).toReal) / 5
      have hδ : 0 < δ := by dsimp [δ]; linarith
      set ε_σ := (μ - σ₀) / 4
      have hε_σ : 0 < ε_σ := by dsimp [ε_σ]; linarith
      have ho_σ : (fun r : ℝ ↦ r ^ (σ₀ + 2 * ε_σ)) =o[atTop] fun r : ℝ ↦ r ^ μ :=
        isLittleO_rpow_rpow (by dsimp [ε_σ]; linarith)
      obtain ⟨E₈, _, hE₈_inf, hE₈_bd⟩ :=
        lemma_2_10_toReal (hA k p) (hkp_eq ▸ h0_lt_mu) (hkp_eq ▸ h1_fin) hkp_tau hδ
      have hF_ev := eventually_sum_subleading_le_mul_rpow ({()} : Finset Unit)
        (H := fun _ ↦ F) h0_lt_mu h1_fin (fun _ _ ↦ hF_lt) hδ
      have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₈_inf
        hasFiniteLogMeasure_empty
      obtain ⟨r, ⟨hrE₈, _⟩, hr_pos, hlb, hub, hSr, hFr, hσ_bd⟩ :=
        (hfreq.and_eventually ((eventually_gt_atTop (0 : ℝ)).and
          (hτ₀_lb.and ((hΦ_ub ε_σ hε_σ).and
            ((eventually_sum_subleading_le_mul_rpow S_other h0_lt_mu h1_fin hS_lt hδ).and
              (hF_ev.and (ho_σ.bound hδ))))))).exists
      have hrp_pos : 0 < r ^ μ := Real.rpow_pos_of_pos hr_pos μ
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrp_pos.le] at hσ_bd
      simp only [Finset.sum_singleton] at hFr
      have hkp_r : characteristic (A k p) ⊤ r < ((lowerType (A k p)).toReal + δ) * r ^ μ := by
        simpa [← hkp_eq, μ] using hE₈_bd r hrE₈
      have hσ_r : r ^ (σ₀ + 2 * ε_σ) ≤ δ * r ^ μ := (le_abs_self _).trans hσ_bd
      have hsum_lt : (lowerType (A k p)).toReal + 4 * δ < (τ₀ : ℝ) := by dsimp [δ]; linarith
      have hcoeff_lt := mul_lt_mul_of_pos_right hsum_lt hrp_pos
      linarith
    · -- Case (i): strictly submaximal order on S_other ∪ {F} and lowerOrder (A k p) < μ_enn
      have hkp_lt : lowerOrder (A k p) < μ_enn := lt_of_le_of_ne h1_kp (Ne.symm hkp_eq)
      have hkp_real : (lowerOrder (A k p)).toReal < μ :=
        (ENNReal.toReal_lt_toReal (hkp_lt.trans h1_fin).ne h1_fin.ne).mpr hkp_lt
      have hF_fin : nevanlinnaOrder F < ⊤ := hF_lt.trans h1_fin
      have hF_real : (nevanlinnaOrder F).toReal < μ :=
        (ENNReal.toReal_lt_toReal hF_fin.ne h1_fin.ne).mpr hF_lt
      obtain ⟨α_S, hα_S_lt, hα_S_le⟩ :=
        exists_real_lt_of_forall_lt S_other h0_lt_mu h1_fin hS_lt
      let β : ℝ := max (max σ₀ (lowerOrder (A k p)).toReal) (max (nevanlinnaOrder F).toReal α_S)
      have hβ_lt : β < μ := max_lt (max_lt hσ_lt hkp_real) (max_lt hF_real hα_S_lt)
      have hσ_le_β : σ₀ ≤ β := (le_max_left _ _).trans (le_max_left _ _)
      have hkp_le_β : (lowerOrder (A k p)).toReal ≤ β :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hF_le_β : (nevanlinnaOrder F).toReal ≤ β :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hα_le_β : α_S ≤ β := (le_max_right _ _).trans (le_max_right _ _)
      let ε := (μ - β) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := hΦ_ord ε hε
      obtain ⟨E₇, _, hE₇_inf, hE₇_bd⟩ := lemma_2_9 (hA k p) (hkp_lt.trans h1_fin) hε
      have hS_ev : ∀ᶠ r : ℝ in atTop,
          ∀ q ∈ S_other, characteristic (A q.1 q.2) ⊤ r ≤ r ^ (β + 2 * ε) := by
        refine eventually_all_finset S_other fun q hq ↦ ?_
        have hq_le : (nevanlinnaOrder (A q.1 q.2)).toReal ≤ β := (hα_S_le q hq).trans hα_le_β
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          eventually_characteristic_le_rpow ((hS_lt q hq).trans h1_fin) hε] with r hr1 hbd
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      have hF_ev : ∀ᶠ r : ℝ in atTop, characteristic F ⊤ r ≤ r ^ (β + 2 * ε) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_characteristic_le_rpow hF_fin hε]
          with r hr1 hbd
        exact hbd.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      have ho : (fun r : ℝ ↦ ((#S_other : ℝ) + 3) * r ^ (β + 2 * ε)) =o[atTop]
          fun r : ℝ ↦ r ^ (μ - ε) :=
        (isLittleO_rpow_rpow (by dsimp [ε]; linarith)).const_mul_left _
      have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₇_inf
        hasFiniteLogMeasure_empty
      obtain ⟨r, ⟨hrE₇, _⟩, hr1, hlb, hub, hSr, hFr, ho_bd⟩ :=
        (hfreq.and_eventually ((eventually_ge_atTop (1 : ℝ)).and
          (hc₀_lb.and ((hΦ_ub ε hε).and (hS_ev.and (hF_ev.and
            (ho.bound (half_pos hc₀_pos)))))))).exists
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hrp_pos : 0 < r ^ (μ - ε) := Real.rpow_pos_of_pos hr_pos _
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrp_pos.le] at ho_bd
      have hS_sum : ∑ q ∈ S_other, characteristic (A q.1 q.2) ⊤ r ≤
          (#S_other : ℝ) * r ^ (β + 2 * ε) := by
        simpa [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul S_other (fun q ↦ characteristic (A q.1 q.2) ⊤ r) _ hSr
      have hkp_r : characteristic (A k p) ⊤ r ≤ r ^ (β + 2 * ε) :=
        (hE₇_bd r hrE₇).le.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      have hσ_r : r ^ (σ₀ + 2 * ε) ≤ r ^ (β + 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      have htot_le : Φ r ≤ ((#S_other : ℝ) + 3) * r ^ (β + 2 * ε) := by linarith
      have ho_le := (le_abs_self _).trans ho_bd
      have hc_lt : c₀ / 2 * r ^ (μ - ε) < c₀ * r ^ (μ - ε) :=
        mul_lt_mul_of_pos_right (half_lt_self hc₀_pos) hrp_pos
      linarith

/-! ### Section 3: Meromorphic-Coefficient Differential-Difference Order Lower Bounds -/

/-- Generalized order lower bound for meromorphic solutions of a linear differential-difference
equation with meromorphic coefficients, conditioning the Nevanlinna type contribution of `F` on
`nevanlinnaOrder F = lowerOrder (A l 0)` and allowing `lowerType (A l 0) = ⊤`. -/
theorem theorem_1_2_general {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hA : ∀ i j, Meromorphic (A i j))
    (hF : Meromorphic F)
    (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      lowerType (A k p) < lowerType (A l 0))
    (h3 : ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) +
        (if nevanlinnaOrder F = lowerOrder (A l 0) then nevanlinnaType F else 0) <
        lowerType (A l 0))
    (h4 : lowerOrder (A l 0) = lowerOrder (A k p) →
      ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) +
        (if nevanlinnaOrder F = lowerOrder (A l 0) then nevanlinnaType F else 0) +
        lowerType (A k p) < lowerType (A l 0))
    (h5 : poleConvergenceExponent (A l 0) < lowerOrder (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c F f) :
    (¬ (F =ᶠ[codiscrete ℂ] 0) → lowerOrder (A l 0) ≤ nevanlinnaOrder f) ∧
      (F =ᶠ[codiscrete ℂ] 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) →
        lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f) := by
  have h0_lt_mu : 0 < lowerOrder (A l 0) := lt_of_le_of_lt zero_le h5
  have h5_fin : poleConvergenceExponent (A l 0) < ⊤ := h5.trans h1_fin
  have h5_real : (poleConvergenceExponent (A l 0)).toReal < (lowerOrder (A l 0)).toReal :=
    (ENNReal.toReal_lt_toReal h5_fin.ne h1_fin.ne).mpr h5
  have hkp_ne : (k, p) ≠ (l, 0) := by
    rintro h
    injection h with hk hp
    subst hk hp
    exact (h2 rfl).false
  have hsplit_sum : ∀ r : ℝ,
      (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) =
        characteristic (A k p) ⊤ r +
          ∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p), characteristic (A q.1 q.2) ⊤ r := by
    intro r
    have hmem : (k, p) ∈ Finset.univ.erase (l, (0 : Fin (m + 1))) :=
      Finset.mem_erase.mpr ⟨hkp_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp [and_comm]
  have hΦ_ord : ∀ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      c₀ * r ^ ((lowerOrder (A l 0)).toReal - ε) ≤ characteristic (A l 0) ⊤ r :=
    fun ε hε ↦ ⟨1, one_pos, by simpa using eventually_rpow_le_characteristic h0_lt_mu h1_fin hε⟩
  have hΦ_type : ∀ S : ℝ≥0∞, S < lowerType (A l 0) → ∃ τ₀ : ℝ≥0, S < (τ₀ : ℝ≥0∞) ∧
      ∀ᶠ r : ℝ in atTop, (τ₀ : ℝ) * r ^ (lowerOrder (A l 0)).toReal ≤
        characteristic (A l 0) ⊤ r := by
    intro S hS
    obtain ⟨τ₀, hgt, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hS
    exact ⟨τ₀, hgt, eventually_mul_le_characteristic_of_lt_lowerType τ₀.coe_nonneg
      (by rwa [ENNReal.ofReal_coe_nnreal])⟩
  have hf_mero : Meromorphic f := hsol.meromorphic
  refine ⟨?_, ?_⟩
  · intro hF0
    rcases eq_or_lt_of_le (le_top : nevanlinnaOrder f ≤ ⊤) with htop | hf_fin
    · simp [htop]
    have hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0) := by
      intro hf_eq
      apply hF0
      have h1 := (linDiffDiffEval_congr_codiscrete A c hf_eq).symm.trans hsol.eventuallyEq
      exact h1.symm.trans (Eventually.of_forall fun z ↦ linDiffDiffEval_zero n m A c z)
    by_contra! hlt_ord
    have hρ_lt : (nevanlinnaOrder f).toReal < (lowerOrder (A l 0)).toReal :=
      (ENNReal.toReal_lt_toReal hf_fin.ne h1_fin.ne).mpr hlt_ord
    set σ₀ := max (nevanlinnaOrder f).toReal (poleConvergenceExponent (A l 0)).toReal
    have hσ_nn : 0 ≤ σ₀ := ENNReal.toReal_nonneg.trans (le_max_left _ _)
    have hσ_lt : σ₀ < (lowerOrder (A l 0)).toReal := max_lt hρ_lt h5_real
    refine four_case_contradiction hA h0_lt_mu h1_fin h1_kp h1_F h1_ij h2 h3 h4 hσ_lt
      hΦ_ord hΦ_type fun ε hε ↦ ?_
    have heq_cod := eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution hsol hf0 l
    let S_sum : ℂ → ℂ := ∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
      fun z ↦ A q.1 q.2 z * (iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)) *
        (f (z + c q.1) / f (z + c l))
    let g_l : ℂ → ℂ := fun z ↦ f (z + c l)
    have hg_l : Meromorphic g_l :=
      Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf_mero
    have hS_mero : Meromorphic S_sum := by
      have heq_S : S_sum = fun z ↦ ∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
          A q.1 q.2 z * (iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)) *
            (f (z + c q.1) / f (z + c l)) := by ext z; simp [S_sum]
      rw [heq_S]
      exact Meromorphic.fun_sum fun (q : Fin (n + 1) × Fin (m + 1)) _ ↦
        ((hA q.1 q.2).fun_mul (meromorphic_logDeriv_shift hf_mero (c q.1) q.2)).fun_mul
          ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf_mero).div hg_l)
    have hpole : ∀ᶠ r : ℝ in atTop,
        logCounting (A l 0) ⊤ r ≤ (1 / 3 : ℝ) * r ^ (σ₀ + 2 * ε) := by
      have hle_p : (poleConvergenceExponent (A l 0)).toReal ≤ σ₀ := le_max_right _ _
      have ho : (fun r : ℝ ↦ r ^ ((poleConvergenceExponent (A l 0)).toReal + ε)) =o[atTop]
          fun r : ℝ ↦ r ^ (σ₀ + 2 * ε) := isLittleO_rpow_rpow (by linarith)
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_logCounting_le_rpow h5_fin hε,
        ho.bound (by positivity : (0 : ℝ) < 1 / 3)] with r hr hN hbd
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hbd
      exact hN.trans ((le_abs_self _).trans hbd)
    have hle_f : (nevanlinnaOrder f).toReal ≤ σ₀ := le_max_left _ _
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      proximity_sum_erase_coeff_le hA hf_mero hf_fin l hσ_nn (by linarith) hε,
      eventually_characteristic_inv_shift_le hf_mero hf_fin (c l) hle_f hε,
      hpole] with r hr1 hS_bd hinv_bd hN_bd
    have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcongr : proximity (A l 0) ⊤ r = proximity (S_sum + -(F * g_l⁻¹)) ⊤ r := by
      rw [← proximity_neg (A l 0), proximity_congr_codiscrete (a := ⊤) (r := r) ?_ hr_ne]
      filter_upwards [heq_cod] with z hz
      simp only [Pi.neg_apply, S_sum, g_l, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
        Pi.inv_apply]
      rw [hz, sub_eq_add_neg, div_eq_mul_inv]
    have hadd := proximity_add_top_le hS_mero (hF.mul hg_l.inv).neg r
    have hmul := proximity_mul_top_le hF hg_l.inv r
    simp only [Pi.add_apply, proximity_neg] at hadd hmul
    have hF_le := proximity_le_characteristic (f := F) hr1
    have hginv_le : proximity g_l⁻¹ ⊤ r ≤ characteristic (fun z ↦ (f (z + c l))⁻¹) ⊤ r :=
      proximity_le_characteristic (f := g_l⁻¹) hr1
    have hS_le : proximity S_sum ⊤ r ≤
        (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) +
          (1 / 3 : ℝ) * r ^ (σ₀ + 2 * ε) := hS_bd
    rw [characteristic_eq_add_logCounting, hcongr]
    have hsp := hsplit_sum r
    linarith
  · intro hF_zero hf0
    rcases eq_or_lt_of_le (le_top : nevanlinnaOrder f ≤ ⊤) with htop | hf_fin
    · simp [htop]
    by_contra! hlt_ord
    have hadd_ne : lowerOrder (A l 0) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h1_fin.ne, ENNReal.one_ne_top⟩
    have hρ_lt : (nevanlinnaOrder f).toReal < (lowerOrder (A l 0)).toReal + 1 := by
      have h1 := (ENNReal.toReal_lt_toReal hf_fin.ne hadd_ne).mpr hlt_ord
      rwa [ENNReal.toReal_add h1_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    have hmu_pos : 0 < (lowerOrder (A l 0)).toReal := ENNReal.toReal_pos h0_lt_mu.ne' h1_fin.ne
    set σ₀ := max (max ((nevanlinnaOrder f).toReal - 1) 0)
      (poleConvergenceExponent (A l 0)).toReal
    have hσ_nn : 0 ≤ σ₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hσ_lt : σ₀ < (lowerOrder (A l 0)).toReal :=
      max_lt (max_lt (by linarith) hmu_pos) h5_real
    refine four_case_contradiction hA h0_lt_mu h1_fin h1_kp h1_F h1_ij h2 h3 h4 hσ_lt
      hΦ_ord hΦ_type fun ε hε ↦ ?_
    have heq_cod :=
      eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution_zero hsol hF_zero hf0 l
    let S_sum : ℂ → ℂ := ∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
      fun z ↦ A q.1 q.2 z * (iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)) *
        (f (z + c q.1) / f (z + c l))
    have hpole : ∀ᶠ r : ℝ in atTop,
        logCounting (A l 0) ⊤ r ≤ (1 / 3 : ℝ) * r ^ (σ₀ + 2 * ε) := by
      have hle_p : (poleConvergenceExponent (A l 0)).toReal ≤ σ₀ := le_max_right _ _
      have ho : (fun r : ℝ ↦ r ^ ((poleConvergenceExponent (A l 0)).toReal + ε)) =o[atTop]
          fun r : ℝ ↦ r ^ (σ₀ + 2 * ε) := isLittleO_rpow_rpow (by linarith)
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_logCounting_le_rpow h5_fin hε,
        ho.bound (by positivity : (0 : ℝ) < 1 / 3)] with r hr hN hbd
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hbd
      exact hN.trans ((le_abs_self _).trans hbd)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      proximity_sum_erase_coeff_le hA hf_mero hf_fin l hσ_nn
        ((le_max_left _ _).trans (le_max_left _ _)) hε, hpole] with r hr1 hS_bd hN_bd
    have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcongr : proximity (A l 0) ⊤ r = proximity S_sum ⊤ r := by
      rw [← proximity_neg (A l 0), proximity_congr_codiscrete (a := ⊤) (r := r) ?_ hr_ne]
      filter_upwards [heq_cod] with z hz
      simpa [S_sum, Finset.sum_apply] using hz
    have hS_le : proximity S_sum ⊤ r ≤
        (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) +
          (1 / 3 : ℝ) * r ^ (σ₀ + 2 * ε) := hS_bd
    have hrp_nn : 0 ≤ r ^ (σ₀ + 2 * ε) := Real.rpow_nonneg (zero_lt_one.trans_le hr1).le _
    rw [characteristic_eq_add_logCounting, hcongr,
      characteristic_congr_codiscrete hF_zero hr_ne, characteristic_zero]
    have hsp := hsplit_sum r
    linarith

/-- Order lower bound for meromorphic solutions of a linear differential-difference equation with
meromorphic coefficients under the five dominant lower-order, lower-type, and pole-convergence
conditions. -/
theorem theorem_1_2 {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hA : ∀ i j, Meromorphic (A i j))
    (hF : Meromorphic F)
    (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      lowerType (A k p) < lowerType (A l 0))
    (h3 : ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + nevanlinnaType F < lowerType (A l 0) ∧
        lowerType (A l 0) < ⊤)
    (h4 : lowerOrder (A l 0) = lowerOrder (A k p) →
      ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + nevanlinnaType F + lowerType (A k p) <
        lowerType (A l 0) ∧ lowerType (A l 0) < ⊤)
    (h5 : poleConvergenceExponent (A l 0) < lowerOrder (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c F f) :
    (¬ (F =ᶠ[codiscrete ℂ] 0) → lowerOrder (A l 0) ≤ nevanlinnaOrder f) ∧
      (F =ᶠ[codiscrete ℂ] 0 → ¬ (f =ᶠ[codiscrete ℂ] 0) →
        lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f) := by
  have hif_le : (if nevanlinnaOrder F = lowerOrder (A l 0) then nevanlinnaType F else 0) ≤
      nevanlinnaType F := by split_ifs <;> simp
  exact theorem_1_2_general hA hF h1_fin h1_kp h1_F h1_ij h2
    (fun hP ↦ (add_le_add le_rfl hif_le).trans_lt (h3 hP).1)
    (fun hkp hP ↦ (add_le_add (add_le_add le_rfl hif_le) le_rfl).trans_lt (h4 hkp hP).1)
    h5 hsol

/-- Non-homogeneous specialization of the meromorphic-coefficient order lower bound when the
right-hand side `F` is not codiscretely zero. -/
theorem theorem_1_2_nonhomogeneous {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {F f : ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hA : ∀ i j, Meromorphic (A i j))
    (hF : Meromorphic F)
    (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_F : nevanlinnaOrder F ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      lowerType (A k p) < lowerType (A l 0))
    (h3 : ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + nevanlinnaType F < lowerType (A l 0) ∧
        lowerType (A l 0) < ⊤)
    (h4 : lowerOrder (A l 0) = lowerOrder (A k p) →
      ((∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) ∨
        nevanlinnaOrder F = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + nevanlinnaType F + lowerType (A k p) <
        lowerType (A l 0) ∧ lowerType (A l 0) < ⊤)
    (h5 : poleConvergenceExponent (A l 0) < lowerOrder (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c F f)
    (hF0 : ¬ (F =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l 0) ≤ nevanlinnaOrder f :=
  (theorem_1_2 hA hF h1_fin h1_kp h1_F h1_ij h2 h3 h4 h5 hsol).1 hF0

/-- Homogeneous specialization (`F = 0`) of the meromorphic-coefficient order lower bound for any
meromorphic solution `f` that is not codiscretely zero. -/
theorem theorem_1_2_homogeneous {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {f : ℂ → ℂ}
    {k l : Fin (n + 1)} {p : Fin (m + 1)}
    (hA : ∀ i j, Meromorphic (A i j))
    (h1_fin : lowerOrder (A l 0) < ⊤)
    (h1_kp : lowerOrder (A k p) ≤ lowerOrder (A l 0))
    (h1_ij : ∀ i j, (i, j) ≠ (l, 0) → (i, j) ≠ (k, p) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h2 : lowerOrder (A l 0) = lowerOrder (A k p) →
      lowerType (A k p) < lowerType (A l 0))
    (h3 : (∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) < lowerType (A l 0))
    (h4 : lowerOrder (A l 0) = lowerOrder (A k p) →
      (∃ i j, (i, j) ≠ (l, 0) ∧ (i, j) ≠ (k, p) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (k, p) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + lowerType (A k p) < lowerType (A l 0))
    (h5 : poleConvergenceExponent (A l 0) < lowerOrder (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c 0 f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f := by
  have h0_ord : nevanlinnaOrder (0 : ℂ → ℂ) = 0 := nevanlinnaOrder_const 0
  have h0_lt : 0 < lowerOrder (A l 0) := lt_of_le_of_lt zero_le h5
  have h0_ne : nevanlinnaOrder (0 : ℂ → ℂ) ≠ lowerOrder (A l 0) := by
    rw [h0_ord]; exact h0_lt.ne
  refine (theorem_1_2_general (F := (0 : ℂ → ℂ)) hA (Meromorphic.const 0) h1_fin h1_kp
    (by rw [h0_ord]; exact zero_le) h1_ij h2 ?_ ?_ h5 hsol).2 EventuallyEq.rfl hf0
  · rintro (hex | hF_eq)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne, add_zero]; exact h3 hex
    · exact absurd hF_eq h0_ne
  · intro hkp hdisj
    rcases hdisj with hex | hF_eq
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne, add_zero]; exact h4 hkp hex
    · exact absurd hF_eq h0_ne

/-! ### Section 4: Deficiency-Weighted Homogeneous Bound and Counterexample -/

private lemma exists_nnreal_lt_deficiency_mul_lowerType {f : ℂ → ℂ} {S : ℝ≥0∞}
    (hδ_pos : 0 < nevanlinnaDeficiency f ⊤)
    (hS : S < nevanlinnaDeficiency f ⊤ * lowerType f) :
    ∃ τ₀ : ℝ≥0, S < (τ₀ : ℝ≥0∞) ∧
      ∀ᶠ r : ℝ in atTop, (τ₀ : ℝ) * r ^ (lowerOrder f).toReal ≤ proximity f ⊤ r := by
  have hδ_le1 : nevanlinnaDeficiency f ⊤ ≤ 1 := nevanlinnaDeficiency_top_le_one f
  have hδ_fin : nevanlinnaDeficiency f ⊤ < ⊤ := hδ_le1.trans_lt ENNReal.one_lt_top
  obtain ⟨γ, hS_lt, hγ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hS
  rcases eq_or_lt_of_le (le_top : lowerType f ≤ ⊤) with hτ_top | hτ_fin
  · lift nevanlinnaDeficiency f ⊤ to ℝ≥0 using hδ_fin.ne with d hd
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (hd ▸ hδ_pos : (0 : ℝ≥0∞) < d)
    let c_δ : ℝ≥0 := ⟨(d : ℝ) / 2, by positivity⟩
    have hc_δ_pos : 0 < (c_δ : ℝ) := half_pos hd_pos
    let c_τ : ℝ≥0 := ⟨((γ : ℝ) + 1) / (c_δ : ℝ), by positivity⟩
    refine ⟨c_δ * c_τ, ?_, ?_⟩
    · have hmul_eq : ((c_δ * c_τ : ℝ≥0) : ℝ) = (γ : ℝ) + 1 := by
        change (c_δ : ℝ) * (((γ : ℝ) + 1) / (c_δ : ℝ)) = (γ : ℝ) + 1
        exact mul_div_cancel₀ _ hc_δ_pos.ne'
      have hlt_coe : (γ : ℝ≥0∞) < ((c_δ * c_τ : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast (by linarith : (γ : ℝ) < ((c_δ * c_τ : ℝ≥0) : ℝ))
      exact hS_lt.trans hlt_coe
    · have h1 := eventually_mul_characteristic_le_proximity_of_lt_deficiency (f := f) (a := ⊤)
        c_δ.coe_nonneg (by
          rw [← hd, ENNReal.ofReal_coe_nnreal]
          exact_mod_cast (show (d : ℝ) / 2 < (d : ℝ) by linarith))
      have h2 := eventually_mul_le_characteristic_of_lt_lowerType (f := f) c_τ.coe_nonneg
        (by rw [hτ_top]; exact ENNReal.ofReal_lt_top)
      filter_upwards [h1, h2] with r hr1 hr2
      change ((c_δ : ℝ) * (c_τ : ℝ)) * r ^ (lowerOrder f).toReal ≤ proximity f ⊤ r
      calc ((c_δ : ℝ) * (c_τ : ℝ)) * r ^ (lowerOrder f).toReal
          = (c_δ : ℝ) * ((c_τ : ℝ) * r ^ (lowerOrder f).toReal) := mul_assoc _ _ _
        _ ≤ (c_δ : ℝ) * characteristic f ⊤ r :=
            mul_le_mul_of_nonneg_left hr2 c_δ.coe_nonneg
        _ ≤ proximity f ⊤ r := hr1
  · lift nevanlinnaDeficiency f ⊤ to ℝ≥0 using hδ_fin.ne with d hd
    lift lowerType f to ℝ≥0 using hτ_fin.ne with t ht
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (hd ▸ hδ_pos : (0 : ℝ≥0∞) < d)
    have hdt_gt : (γ : ℝ) < (d : ℝ) * (t : ℝ) := by exact_mod_cast hγ_lt
    have ht_pos : 0 < (t : ℝ) := by
      by_contra! ht0
      have ht_eq : (t : ℝ) = 0 := le_antisymm ht0 t.coe_nonneg
      rw [ht_eq, mul_zero] at hdt_gt
      linarith [γ.coe_nonneg]
    set θ : ℝ := min (min ((d : ℝ) / 2) ((t : ℝ) / 2))
      (((d : ℝ) * (t : ℝ) - (γ : ℝ)) / (2 * ((d : ℝ) + (t : ℝ))))
    have hθ_pos : 0 < θ := lt_min (lt_min (half_pos hd_pos) (half_pos ht_pos))
      (div_pos (by linarith) (by positivity))
    have hθ_le_d : θ ≤ (d : ℝ) / 2 :=
      (min_le_left _ _).trans (min_le_left ((d : ℝ) / 2) ((t : ℝ) / 2))
    have hθ_le_t : θ ≤ (t : ℝ) / 2 :=
      (min_le_left _ _).trans (min_le_right ((d : ℝ) / 2) ((t : ℝ) / 2))
    have hdθ : 0 < (d : ℝ) - θ := by linarith
    have htθ : 0 < (t : ℝ) - θ := by linarith
    let c_δ : ℝ≥0 := ⟨(d : ℝ) - θ, hdθ.le⟩
    let c_τ : ℝ≥0 := ⟨(t : ℝ) - θ, htθ.le⟩
    refine ⟨c_δ * c_τ, ?_, ?_⟩
    · have hθ_prod : θ * ((d : ℝ) + (t : ℝ)) ≤ ((d : ℝ) * (t : ℝ) - (γ : ℝ)) / 2 := by
        have hle : θ ≤ ((d : ℝ) * (t : ℝ) - (γ : ℝ)) / (2 * ((d : ℝ) + (t : ℝ))) :=
          min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (d : ℝ) + (t : ℝ))
        have hrhs : (((d : ℝ) * (t : ℝ) - (γ : ℝ)) / (2 * ((d : ℝ) + (t : ℝ)))) *
            ((d : ℝ) + (t : ℝ)) = ((d : ℝ) * (t : ℝ) - (γ : ℝ)) / 2 := by
          field_simp [(by positivity : (d : ℝ) + (t : ℝ) ≠ 0)]
        linarith
      have hgt_real : (γ : ℝ) < ((c_δ * c_τ : ℝ≥0) : ℝ) := by
        change (γ : ℝ) < ((d : ℝ) - θ) * ((t : ℝ) - θ)
        nlinarith [sq_nonneg θ]
      exact hS_lt.trans (by exact_mod_cast hgt_real)
    · have h1 := eventually_mul_characteristic_le_proximity_of_lt_deficiency (f := f) (a := ⊤)
        c_δ.coe_nonneg (by
          rw [← hd, ENNReal.ofReal_coe_nnreal]
          exact_mod_cast (show (d : ℝ) - θ < (d : ℝ) by linarith))
      have h2 := eventually_mul_le_characteristic_of_lt_lowerType (f := f) c_τ.coe_nonneg (by
        rw [← ht, ENNReal.ofReal_coe_nnreal]
        exact_mod_cast (show (t : ℝ) - θ < (t : ℝ) by linarith))
      filter_upwards [h1, h2] with r hr1 hr2
      change ((c_δ : ℝ) * (c_τ : ℝ)) * r ^ (lowerOrder f).toReal ≤ proximity f ⊤ r
      calc ((c_δ : ℝ) * (c_τ : ℝ)) * r ^ (lowerOrder f).toReal
          = (c_δ : ℝ) * ((c_τ : ℝ) * r ^ (lowerOrder f).toReal) := mul_assoc _ _ _
        _ ≤ (c_δ : ℝ) * characteristic f ⊤ r :=
            mul_le_mul_of_nonneg_left hr2 c_δ.coe_nonneg
        _ ≤ proximity f ⊤ r := hr1

/-- Repaired deficiency-weighted order lower bound for homogeneous linear differential-difference
equations with meromorphic coefficients, summing the Nevanlinna types of maximal-order
coefficients against `nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0)`. -/
theorem theorem_D_repaired {n m : ℕ}
    {A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ} {c : Fin (n + 1) → ℂ} {f : ℂ → ℂ}
    {a l : Fin (n + 1)} {b : Fin (m + 1)}
    (hA : ∀ i j, Meromorphic (A i j))
    (h1 : 0 < nevanlinnaDeficiency (A l 0) ⊤)
    (h2_pos : 0 < lowerOrder (A l 0))
    (h2_fin : lowerOrder (A l 0) < ⊤)
    (h2_ab : lowerOrder (A a b) ≤ lowerOrder (A l 0))
    (h2_ij : ∀ i j, (i, j) ≠ (a, b) → (i, j) ≠ (l, 0) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0))
    (h3 : lowerOrder (A l 0) = lowerOrder (A a b) →
      lowerType (A a b) < nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0))
    (h4 : (∃ i j, (i, j) ≠ (a, b) ∧ (i, j) ≠ (l, 0) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (a, b) ∧ q ≠ (l, 0) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) <
        nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0))
    (h5 : lowerOrder (A l 0) = lowerOrder (A a b) →
      (∃ i j, (i, j) ≠ (a, b) ∧ (i, j) ≠ (l, 0) ∧
        nevanlinnaOrder (A i j) = lowerOrder (A l 0)) →
      (∑ q ∈ Finset.univ with q ≠ (a, b) ∧ q ≠ (l, 0) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) + lowerType (A a b) <
        nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0))
    (hsol : IsMeroDiffDiffSolution n m A c 0 f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) :
    lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f := by
  rcases eq_or_lt_of_le (le_top : nevanlinnaOrder f ≤ ⊤) with htop | hf_fin
  · simp [htop]
  have hab_ne : (a, b) ≠ (l, 0) := by
    rintro h
    injection h with ha hb
    subst ha hb
    have hlt := h3 rfl
    have hle : nevanlinnaDeficiency (A a 0) ⊤ * lowerType (A a 0) ≤ 1 * lowerType (A a 0) :=
      mul_le_mul_of_nonneg_right (nevanlinnaDeficiency_top_le_one (A a 0)) zero_le
    rw [one_mul] at hle
    exact (hlt.trans_le hle).false
  by_contra! hlt_ord
  have hadd_ne : lowerOrder (A l 0) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h2_fin.ne, ENNReal.one_ne_top⟩
  have hρ_lt : (nevanlinnaOrder f).toReal < (lowerOrder (A l 0)).toReal + 1 := by
    have h1' := (ENNReal.toReal_lt_toReal hf_fin.ne hadd_ne).mpr hlt_ord
    rwa [ENNReal.toReal_add h2_fin.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h1'
  have hmu_pos : 0 < (lowerOrder (A l 0)).toReal := ENNReal.toReal_pos h2_pos.ne' h2_fin.ne
  set σ₀ := max ((nevanlinnaOrder f).toReal - 1) 0
  have hσ_nn : 0 ≤ σ₀ := le_max_right _ _
  have hσ_lt : σ₀ < (lowerOrder (A l 0)).toReal := max_lt (by linarith) hmu_pos
  have hsum_swap :
      (∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (a, b) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) =
      (∑ q ∈ Finset.univ with q ≠ (a, b) ∧ q ≠ (l, 0) ∧
          nevanlinnaOrder (A q.1 q.2) = lowerOrder (A l 0),
        nevanlinnaType (A q.1 q.2)) := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp [and_left_comm]
  have h0_ord : nevanlinnaOrder (0 : ℂ → ℂ) = 0 := nevanlinnaOrder_const 0
  have h0_ne : nevanlinnaOrder (0 : ℂ → ℂ) ≠ lowerOrder (A l 0) := by
    rw [h0_ord]; exact h2_pos.ne
  have hΦ_ord : ∀ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      c₀ * r ^ ((lowerOrder (A l 0)).toReal - ε) ≤ proximity (A l 0) ⊤ r := by
    intro ε hε
    have hδ_fin : nevanlinnaDeficiency (A l 0) ⊤ < ⊤ :=
      (nevanlinnaDeficiency_top_le_one (A l 0)).trans_lt ENNReal.one_lt_top
    have hd_pos : 0 < (nevanlinnaDeficiency (A l 0) ⊤).toReal :=
      ENNReal.toReal_pos h1.ne' hδ_fin.ne
    set c₀ := (nevanlinnaDeficiency (A l 0) ⊤).toReal / 2
    have hc₀_pos : 0 < c₀ := half_pos hd_pos
    have hc₀_lt : ENNReal.ofReal c₀ < nevanlinnaDeficiency (A l 0) ⊤ := by
      rw [← ENNReal.ofReal_toReal hδ_fin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by dsimp [c₀]; linarith)
    refine ⟨c₀, hc₀_pos, ?_⟩
    filter_upwards [eventually_mul_characteristic_le_proximity_of_lt_deficiency hc₀_pos.le hc₀_lt,
      eventually_rpow_le_characteristic h2_pos h2_fin hε] with r hr1 hr2
    exact (mul_le_mul_of_nonneg_left hr2 hc₀_pos.le).trans hr1
  have hf_mero : Meromorphic f := hsol.meromorphic
  refine four_case_contradiction (F := (0 : ℂ → ℂ)) (k := a) (p := b)
    (Φ := proximity (A l 0) ⊤)
    (L_enn := nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0))
    hA h2_pos h2_fin h2_ab (by rw [h0_ord]; exact zero_le)
    (fun i j hl hab ↦ h2_ij i j hab hl) h3 ?_ ?_ hσ_lt hΦ_ord
    (fun S hS ↦ exists_nnreal_lt_deficiency_mul_lowerType h1 hS) ?_
  · rintro (⟨i, j, hl, hab, hord⟩ | hF_eq)
    · rw [hsum_swap, ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne, add_zero]
      exact h4 ⟨i, j, hab, hl, hord⟩
    · exact absurd hF_eq h0_ne
  · rintro hkp (⟨i, j, hl, hab, hord⟩ | hF_eq)
    · rw [hsum_swap, ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne, add_zero]
      exact h5 hkp ⟨i, j, hab, hl, hord⟩
    · exact absurd hF_eq h0_ne
  · intro ε hε
    have heq_cod := eventuallyEq_codiscrete_neg_coeff_of_isMeroDiffDiffSolution_zero hsol
      (Eventually.of_forall fun _ ↦ rfl) hf0 l
    let S_sum : ℂ → ℂ := ∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))),
      fun z ↦ A q.1 q.2 z * (iteratedDeriv (q.2 : ℕ) f (z + c q.1) / f (z + c q.1)) *
        (f (z + c q.1) / f (z + c l))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      proximity_sum_erase_coeff_le (c := c) hA hf_mero hf_fin l hσ_nn (le_max_left _ _) hε]
      with r hr1 hS_bd
    have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcongr : proximity (A l 0) ⊤ r = proximity S_sum ⊤ r := by
      rw [← proximity_neg (A l 0), proximity_congr_codiscrete (a := ⊤) (r := r) ?_ hr_ne]
      filter_upwards [heq_cod] with z hz
      simpa [S_sum, Finset.sum_apply] using hz
    have hmem : (a, b) ∈ Finset.univ.erase (l, (0 : Fin (m + 1))) :=
      Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ _⟩
    have hsp : (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) =
        characteristic (A a b) ⊤ r +
          ∑ q ∈ Finset.univ with q ≠ (l, 0) ∧ q ≠ (a, b), characteristic (A q.1 q.2) ⊤ r := by
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp [and_comm]
    have hS_le : proximity S_sum ⊤ r ≤
        (∑ q ∈ Finset.univ.erase (l, (0 : Fin (m + 1))), characteristic (A q.1 q.2) ⊤ r) +
          (1 / 3 : ℝ) * r ^ (σ₀ + 2 * ε) := hS_bd
    have hrp_nn : 0 ≤ r ^ (σ₀ + 2 * ε) := Real.rpow_nonneg (zero_lt_one.trans_le hr1).le _
    rw [hcongr, characteristic_zero]
    linarith

/-! ### Section 5: Counterexample to the Unrepaired Max-Type Statement -/

private lemma not_eventuallyEq_codiscrete_zero_of_apply_ne_zero {g : ℂ → ℂ}
    (hg : Continuous g) {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) :
    ¬ (g =ᶠ[codiscrete ℂ] 0) := by
  intro heq
  have h0 : ∀ᶠ w in 𝓝[≠] z₀, g w = 0 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp heq z₀
  have hne : ∀ᶠ w in 𝓝[≠] z₀, g w ≠ 0 :=
    ((isOpen_ne.preimage hg).mem_nhds hz₀ |> eventually_of_mem <| fun _ hw ↦ hw).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨w, hw0, hwne⟩ := (h0.and hne).exists
  exact hwne hw0

private lemma posLog_exp_add_posLog_exp_neg_le (z : ℂ) :
    Real.posLog ‖Complex.exp z‖ + Real.posLog ‖Complex.exp (-z)‖ ≤
      Real.posLog ‖Complex.exp z + Complex.exp (-z)‖ + Real.log 2 := by
  have hnorm_le : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ‖w + w⁻¹‖ + 1 := by
    intro w hw
    rcases le_or_gt ‖w‖ 1 with hle1 | hgt1
    · linarith [norm_nonneg (w + w⁻¹)]
    · have hinv : ‖w⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hgt1.le
      have hsub : ‖w‖ ≤ ‖w + w⁻¹‖ + ‖w⁻¹‖ := by
        simpa using norm_sub_le (w + w⁻¹) w⁻¹
      linarith
  have hw := Complex.exp_ne_zero z
  have hmax_le : max ‖Complex.exp z‖ ‖Complex.exp (-z)‖ ≤
      ‖Complex.exp z + Complex.exp (-z)‖ + 1 := by
    rw [Complex.exp_neg]
    refine max_le (hnorm_le _ hw) ?_
    have h2 := hnorm_le (Complex.exp z)⁻¹ (inv_ne_zero hw)
    rw [inv_inv, add_comm _ (Complex.exp z)] at h2
    exact h2
  have hpl_max : Real.posLog ‖Complex.exp z‖ + Real.posLog ‖Complex.exp (-z)‖ =
      Real.posLog (max ‖Complex.exp z‖ ‖Complex.exp (-z)‖) := by
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
    rcases le_total 0 z.re with hz | hz
    · have h1 : Real.posLog (Real.exp (-z.re)) = 0 :=
        (Real.posLog_eq_zero_iff _).mpr (by
          rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith))
      have h2 : max (Real.exp z.re) (Real.exp (-z.re)) = Real.exp z.re :=
        max_eq_left (Real.exp_le_exp.mpr (by linarith))
      rw [h1, h2, add_zero]
    · have h1 : Real.posLog (Real.exp z.re) = 0 :=
        (Real.posLog_eq_zero_iff _).mpr (by
          rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr hz)
      have h2 : max (Real.exp z.re) (Real.exp (-z.re)) = Real.exp (-z.re) :=
        max_eq_right (Real.exp_le_exp.mpr (by linarith))
      rw [h1, h2, zero_add]
  rw [hpl_max]
  have hmon := Real.posLog_le_posLog
    (by linarith [norm_nonneg (Complex.exp z), le_max_left ‖Complex.exp z‖ ‖Complex.exp (-z)‖])
    hmax_le
  have hadd := Real.posLog_add (x := ‖Complex.exp z + Complex.exp (-z)‖) (y := 1)
  rw [Real.posLog_one, add_zero] at hadd
  linarith

private lemma lowerOrder_and_lowerType_cosh_two :
    lowerOrder (Complex.exp + fun z : ℂ ↦ Complex.exp (-z)) = 1 ∧
      lowerType (Complex.exp + fun z : ℂ ↦ Complex.exp (-z)) =
        ENNReal.ofReal (2 / Real.pi) := by
  let e_neg : ℂ → ℂ := fun z ↦ Complex.exp (-z)
  let g : ℂ → ℂ := Complex.exp + e_neg
  have he_pos_mero : Meromorphic Complex.exp :=
    meromorphic_of_differentiable Complex.differentiable_exp
  have he_neg_diff : Differentiable ℂ e_neg := by dsimp [e_neg]; fun_prop
  have he_neg_mero : Meromorphic e_neg := meromorphic_of_differentiable he_neg_diff
  have hg_diff : Differentiable ℂ g := Complex.differentiable_exp.add he_neg_diff
  have hg_mero : Meromorphic g := meromorphic_of_differentiable hg_diff
  have he_neg_eq : e_neg = fun z : ℂ ↦ Complex.exp ((-1 : ℂ) * z ^ 1) := by ext z; simp [e_neg]
  have he_pos_eq : Complex.exp = fun z : ℂ ↦ Complex.exp ((1 : ℂ) * z ^ 1) := by ext z; simp
  have hchar_sandwich : ∀ {r : ℝ}, 1 ≤ r →
      |characteristic g ⊤ r - 2 / Real.pi * r| ≤ Real.log 2 := by
    intro r hr1
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hT_pos : characteristic Complex.exp ⊤ r = 1 / Real.pi * r := by
      rw [he_pos_eq, characteristic_cexp_mul_pow 1 le_rfl hr0]; simp
    have hT_neg : characteristic e_neg ⊤ r = 1 / Real.pi * r := by
      rw [he_neg_eq, characteristic_cexp_mul_pow (-1) le_rfl hr0]; simp
    have hub := characteristic_add_top_le he_pos_mero he_neg_mero hr1
    have hlb : characteristic Complex.exp ⊤ r + characteristic e_neg ⊤ r ≤
        characteristic g ⊤ r + Real.log 2 := by
      rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r,
        characteristic_top_eq_proximity_of_differentiable he_neg_diff r,
        characteristic_top_eq_proximity_of_differentiable hg_diff r,
        proximity_top, proximity_top, proximity_top]
      have hi₁ : CircleIntegrable (fun z ↦ Real.posLog ‖Complex.exp z‖) 0 r :=
        he_pos_mero.meromorphicOn.circleIntegrable_posLog_norm
      have hi₂ : CircleIntegrable (fun z ↦ Real.posLog ‖e_neg z‖) 0 r :=
        he_neg_mero.meromorphicOn.circleIntegrable_posLog_norm
      have hi₃ : CircleIntegrable (fun z ↦ Real.posLog ‖g z‖) 0 r :=
        hg_mero.meromorphicOn.circleIntegrable_posLog_norm
      have hi₄ : CircleIntegrable (fun _ : ℂ ↦ Real.log 2) 0 r :=
        circleIntegrable_const (Real.log 2) 0 r
      rw [← circleAverage_add hi₁ hi₂, ← circleAverage_const (Real.log 2) 0 r,
        ← circleAverage_add hi₃ hi₄]
      exact circleAverage_mono (hi₁.add hi₂) (hi₃.add hi₄) fun z _ ↦
        posLog_exp_add_posLog_exp_neg_le z
    change |characteristic (Complex.exp + e_neg) ⊤ r - 2 / Real.pi * r| ≤ Real.log 2
    change characteristic Complex.exp ⊤ r + characteristic e_neg ⊤ r ≤
      characteristic (Complex.exp + e_neg) ⊤ r + Real.log 2 at hlb
    rw [hT_pos, hT_neg] at hub hlb
    have htwo : 1 / Real.pi * r + 1 / Real.pi * r = 2 / Real.pi * r := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hord_le : lowerOrder g ≤ 1 := by
    refine (lowerOrder_le_nevanlinnaOrder g).trans ?_
    have h1 := nevanlinnaOrder_add_le he_pos_mero he_neg_mero
    have h2 : nevanlinnaOrder e_neg = 1 := by
      rw [he_neg_eq, nevanlinnaOrder_cexp_mul_pow (by norm_num) le_rfl]; simp
    simpa [g, nevanlinnaOrder_cexp, h2] using h1
  have hord_ge : 1 ≤ lowerOrder g := by
    rw [← maxModLowerOrder_eq_lowerOrder hg_diff, ← maxModLowerOrder_cexp]
    rw [maxModLowerOrder_def, maxModLowerOrder_def]
    refine liminf_le_liminf ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hmax_exp : maxMod Complex.exp r = Real.exp r := by
      rw [he_pos_eq, maxMod_cexp_mul_pow 1 le_rfl hr0]; simp
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [Real.norm_of_nonneg hr0]
    have hnorm_g : ‖g (r : ℂ)‖ = Real.exp r + Real.exp (-r) := by
      have heq : g (r : ℂ) = ((Real.exp r + Real.exp (-r) : ℝ) : ℂ) := by
        simp [g, e_neg, Complex.ofReal_exp]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmax_le : maxMod Complex.exp r ≤ maxMod g r := by
      rw [hmax_exp]
      linarith [Real.exp_pos (-r), hnorm_g ▸ norm_le_maxMod_of_mem_sphere hg_diff.continuous hmem]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_nonneg hr1))
    exact Real.posLog_le_posLog (by linarith [Real.posLog_nonneg (x := maxMod Complex.exp r)])
      (Real.posLog_le_posLog (by linarith [maxMod_nonneg Complex.exp r]) hmax_le)
  have hord_eq : lowerOrder g = 1 := le_antisymm hord_le hord_ge
  refine ⟨hord_eq, ?_⟩
  rw [lowerType_eq_of_pos_of_lt_top (by rw [hord_eq]; exact zero_lt_one)
    (by rw [hord_eq]; exact ENNReal.one_lt_top), hord_eq, ENNReal.toReal_one]
  have hlim_real : Tendsto (fun r : ℝ ↦ characteristic g ⊤ r / r ^ (1 : ℝ))
      atTop (𝓝 (2 / Real.pi)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlog_div : Tendsto (fun r : ℝ ↦ Real.log 2 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hlog_div.eventually (Iio_mem_nhds hε)] with r hr1 hlt
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    rw [Real.rpow_one, Real.dist_eq, show characteristic g ⊤ r / r - 2 / Real.pi =
      (characteristic g ⊤ r - 2 / Real.pi * r) / r by field_simp [hr_pos.ne'],
      abs_div, abs_of_pos hr_pos]
    exact (div_le_div_of_nonneg_right (hchar_sandwich hr1) hr_pos.le).trans_lt
      (Set.mem_Iio.mp hlt)
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim_real).liminf_eq

/-- Explicit counterexample disproving the unrepaired `max`-type statement of the
deficiency-weighted homogeneous order lower bound even when all shifts are non-zero and distinct,
all coefficients are non-zero entire functions, `(a, b) ≠ (l, 0)`, and the solution `f` is a
non-zero entire function. -/
theorem not_theorem_D_unrepaired :
    ∃ (n m : ℕ) (A : Fin (n + 1) → Fin (m + 1) → ℂ → ℂ) (c : Fin (n + 1) → ℂ)
      (f : ℂ → ℂ) (a l : Fin (n + 1)) (b : Fin (m + 1)),
      (∀ i, c i ≠ 0) ∧
      Function.Injective c ∧
      (∀ i j, Differentiable ℂ (A i j) ∧ Meromorphic (A i j) ∧
        ¬ (A i j =ᶠ[codiscrete ℂ] 0)) ∧
      Differentiable ℂ f ∧
      (a, b) ≠ (l, 0) ∧
      0 < nevanlinnaDeficiency (A l 0) ⊤ ∧
      0 < lowerOrder (A l 0) ∧
      lowerOrder (A l 0) < ⊤ ∧
      lowerOrder (A a b) ≤ lowerOrder (A l 0) ∧
      (∀ i j, (i, j) ≠ (a, b) → (i, j) ≠ (l, 0) →
        nevanlinnaOrder (A i j) ≤ lowerOrder (A l 0)) ∧
      (lowerOrder (A l 0) = lowerOrder (A a b) →
        lowerType (A a b) < nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0)) ∧
      (∀ i j, (i, j) ≠ (a, b) → (i, j) ≠ (l, 0) →
        nevanlinnaOrder (A i j) = lowerOrder (A l 0) →
        nevanlinnaType (A i j) < nevanlinnaDeficiency (A l 0) ⊤ * lowerType (A l 0)) ∧
      IsMeroDiffDiffSolution n m A c 0 f ∧
      ¬ (f =ᶠ[codiscrete ℂ] 0) ∧
      ¬ (lowerOrder (A l 0) + 1 ≤ nevanlinnaOrder f) := by
  let g : ℂ → ℂ := Complex.exp + fun z ↦ Complex.exp (-z)
  let A : Fin 4 → Fin 1 → ℂ → ℂ :=
    ![fun _ z ↦ -(g z + 1),
      fun _ _ ↦ 1,
      fun _ z ↦ Complex.exp z,
      fun _ z ↦ Complex.exp (-z)]
  let c : Fin 4 → ℂ := ![1, 2, 3, 4]
  let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
  obtain ⟨hg_ord, hg_type⟩ := lowerOrder_and_lowerType_cosh_two
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.add (by fun_prop : Differentiable ℂ fun z ↦ Complex.exp (-z))
  have hg_mero : Meromorphic g := meromorphic_of_differentiable hg_diff
  have h1_mero : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := Meromorphic.const 1
  have hg1_ord : lowerOrder (g + fun _ ↦ (1 : ℂ)) = 1 := by
    rw [lowerOrder_add_eq_left_of_nevanlinnaOrder_lt hg_mero h1_mero
      (by rw [nevanlinnaOrder_const, hg_ord]; exact zero_lt_one), hg_ord]
  have hg1_type : lowerType (g + fun _ ↦ (1 : ℂ)) = ENNReal.ofReal (2 / Real.pi) := by
    rw [lowerType_add_of_nevanlinnaOrder_lt hg_mero h1_mero
      (by rw [hg_ord]; exact zero_lt_one) (by rw [hg_ord]; exact ENNReal.one_lt_top)
      (by rw [nevanlinnaOrder_const, hg_ord]; exact zero_lt_one), hg_type]
  have hA0_eq : A 0 0 = -(g + fun _ ↦ (1 : ℂ)) := by ext z; simp [A]
  have hA0_ord : lowerOrder (A 0 0) = 1 := by
    rw [hA0_eq, lowerOrder_def, characteristic_neg, ← lowerOrder_def, hg1_ord]
  have hA0_type : lowerType (A 0 0) = ENNReal.ofReal (2 / Real.pi) := by
    have hneg_ord : lowerOrder (-(g + fun _ ↦ (1 : ℂ))) = lowerOrder (g + fun _ ↦ (1 : ℂ)) := by
      simp_rw [lowerOrder_def, characteristic_neg]
    rw [hA0_eq, lowerType_def, hneg_ord]; simp_rw [characteristic_neg]
    rw [← lowerType_def, hg1_type]
  have hA0_diff : Differentiable ℂ (A 0 0) := by
    change Differentiable ℂ (fun z ↦ -(g z + 1)); exact (hg_diff.add (differentiable_const 1)).neg
  have hA0_def : nevanlinnaDeficiency (A 0 0) ⊤ = 1 := by
    refine nevanlinnaDeficiency_top_eq_one_of_differentiable hA0_diff ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_rpow_le_characteristic (f := A 0 0) (by rw [hA0_ord]; exact zero_lt_one)
        (by rw [hA0_ord]; exact ENNReal.one_lt_top) (by norm_num : (0 : ℝ) < 1 / 2)] with r hr hle
    exact (Real.rpow_pos_of_pos hr _).trans_le hle
  have hA2_ord : nevanlinnaOrder (A 2 0) = 1 := nevanlinnaOrder_cexp
  have hA2_type : nevanlinnaType (A 2 0) = ENNReal.ofReal (1 / Real.pi) := by
    have heq : A 2 0 = fun z : ℂ ↦ Complex.exp ((1 : ℂ) * z ^ 1) := by ext z; simp [A]
    rw [heq, nevanlinnaType_cexp_mul_pow one_ne_zero le_rfl]; simp
  have hA3_eq : A 3 0 = fun z : ℂ ↦ Complex.exp ((-1 : ℂ) * z ^ 1) := by ext z; simp [A]
  have hA3_ord : nevanlinnaOrder (A 3 0) = 1 := by
    rw [hA3_eq, nevanlinnaOrder_cexp_mul_pow (by norm_num) le_rfl]; simp
  have hA3_type : nevanlinnaType (A 3 0) = ENNReal.ofReal (1 / Real.pi) := by
    rw [hA3_eq, nevanlinnaType_cexp_mul_pow (by norm_num) le_rfl]; simp
  have hf_ord : nevanlinnaOrder f = 1 := by
    have heq : f = fun z : ℂ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * z ^ 1) := by
      ext z; simp [f]
    have ha : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [heq, nevanlinnaOrder_cexp_mul_pow ha le_rfl]; simp
  refine ⟨3, 0, A, c, f, 1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [c]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  · intro i j
    fin_cases j
    fin_cases i <;> dsimp only
    · refine ⟨hA0_diff, meromorphic_of_differentiable hA0_diff,
        not_eventuallyEq_codiscrete_zero_of_apply_ne_zero hA0_diff.continuous (z₀ := 0) ?_⟩
      norm_num [A, g]
    · have hd : Differentiable ℂ (A 1 0) := differentiable_const 1
      exact ⟨hd, meromorphic_of_differentiable hd,
        not_eventuallyEq_codiscrete_zero_of_apply_ne_zero hd.continuous (z₀ := 0) one_ne_zero⟩
    · have hd : Differentiable ℂ (A 2 0) := Complex.differentiable_exp
      exact ⟨hd, meromorphic_of_differentiable hd,
        not_eventuallyEq_codiscrete_zero_of_apply_ne_zero hd.continuous (z₀ := 0) (by simp [A])⟩
    · have hd : Differentiable ℂ (A 3 0) := by
        change Differentiable ℂ (fun z ↦ Complex.exp (-z)); fun_prop
      exact ⟨hd, meromorphic_of_differentiable hd,
        not_eventuallyEq_codiscrete_zero_of_apply_ne_zero hd.continuous (z₀ := 0) (by simp [A])⟩
  · dsimp [f]; fun_prop
  · decide
  · rw [hA0_def]; exact zero_lt_one
  · rw [hA0_ord]; exact zero_lt_one
  · rw [hA0_ord]; exact ENNReal.one_lt_top
  · change lowerOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ lowerOrder (A 0 0)
    rw [lowerOrder_const, hA0_ord]; exact zero_le_one
  · intro i j hab hl
    fin_cases j
    fin_cases i <;> dsimp only at hab hl ⊢
    · exact absurd rfl hl
    · exact absurd rfl hab
    · change nevanlinnaOrder (A 2 0) ≤ lowerOrder (A 0 0); rw [hA2_ord, hA0_ord]
    · change nevanlinnaOrder (A 3 0) ≤ lowerOrder (A 0 0); rw [hA3_ord, hA0_ord]
  · intro h_eq
    change lowerOrder (A 0 0) = lowerOrder (fun _ : ℂ ↦ (1 : ℂ)) at h_eq
    rw [hA0_ord, lowerOrder_const] at h_eq
    exact absurd h_eq one_ne_zero
  · intro i j hab hl _
    have hlt_pi : ENNReal.ofReal (1 / Real.pi) < 1 * ENNReal.ofReal (2 / Real.pi) := by
      rw [one_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (div_lt_div_of_pos_right one_lt_two Real.pi_pos)
    fin_cases j
    fin_cases i <;> dsimp only at hab hl ⊢
    · exact absurd rfl hl
    · exact absurd rfl hab
    · change nevanlinnaType (A 2 0) < nevanlinnaDeficiency (A 0 0) ⊤ * lowerType (A 0 0)
      rw [hA2_type, hA0_def, hA0_type]; exact hlt_pi
    · change nevanlinnaType (A 3 0) < nevanlinnaDeficiency (A 0 0) ⊤ * lowerType (A 0 0)
      rw [hA3_type, hA0_def, hA0_type]; exact hlt_pi
  · refine IsMeroDiffDiffSolution.of_differentiable_forall (by dsimp [f]; fun_prop) fun z ↦ ?_
    have hper : ∀ k : ℕ, f (z + (k : ℂ)) = f z := by
      intro k
      dsimp [f]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z + (k : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * z + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [linDiffDiffEval_apply, Fin.sum_univ_four, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_zero, Pi.zero_apply]
    have h1 : f (z + c 0) = f z := by simpa [c] using hper 1
    have h2 : f (z + c 1) = f z := by simpa [c] using hper 2
    have h3' : f (z + c 2) = f z := by simpa [c] using hper 3
    have h4' : f (z + c 3) = f z := by simpa [c] using hper 4
    rw [h1, h2, h3', h4']
    simp only [A, g, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change -(Complex.exp z + Complex.exp (-z) + 1) * f z + 1 * f z +
      Complex.exp z * f z + Complex.exp (-z) * f z = 0
    ring
  · exact not_eventuallyEq_codiscrete_zero_of_apply_ne_zero (by dsimp [f]; fun_prop) (z₀ := 0)
      (by simp [f])
  · rw [hA0_ord, hf_ord]
    norm_num

end Papers.arxiv_2106_00101
