module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2108_07209.Preliminaries

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Upper Assouad Codimension and Codimensional Hausdorff Content

This module formalizes Section 4 of Bartłomiej Dyda, Juha Lehrbäck, and Antti V. Vähäkangas,
*Fractional Poincaré and localized Hardy inequalities on metric spaces* (`arXiv:2108.07209`),
together with Lehrbäck's uniform Hausdorff content lower bound (`[Leh17, Lemma 5.1]`), in Lean with
standard axioms:
1. Open $r$-neighborhoods $E_r = \mathrm{thickening}_r(E) = \{x \in X : \mathrm{dist}(x, E) < r\}$,
   quantitative codimension bounds (`Papers.arxiv_2108_07209.IsAssouadCodimBoundWith`), and upper
   Assouad codimension $\overline{\mathrm{codim}}_{\mathrm{A}}(E)$
   (`Papers.arxiv_2108_07209.upperAssouadCodim`).
2. Doubling and Ahlfors $Q$-regular codimension bounds, exact singleton evaluations on unbounded
   Ahlfors $Q$-regular spaces, $\mathbb{R}$, and `EuclideanSpace ℝ (Fin n)`, and exact evaluation
   on the unbounded closed coordinate line $\{x \in \mathbb{R}^2 : x_0 = 0\}$.
3. The $\rho$-restricted Hausdorff content $\mathcal{H}^{\mu,\eta}_\rho(E)$ of codimension $\eta$
   (`Papers.arxiv_2108_07209.hausdorffContentCodim`), universe-polymorphic cover bounds, compact
   finite-cover reduction, and bounded-set scale comparison on doubling metric measure spaces.
4. The uniform Hausdorff content lower bound
   $r^{-\gamma}\mu(B(w, r)) \le C\,\mathcal{H}^{\mu,\gamma}_r(\overline{B}(w, r) \cap E)$ for
   closed sets $E$ with $\overline{\mathrm{codim}}_{\mathrm{A}}(E) < \gamma$ in complete doubling
   metric measure spaces via Vitali covering and finite-depth stopping-time induction.

## Main declarations

* `Papers.arxiv_2108_07209.mem_thickening_iff_infDist_lt`,
  `Papers.arxiv_2108_07209.thickening_eq_setOf_infDist_lt`,
  `Papers.arxiv_2108_07209.IsAssouadCodimBoundWith`,
  `Papers.arxiv_2108_07209.upperAssouadCodim`.
* `Papers.arxiv_2108_07209.IsQuantDoublingWith.isAssouadCodimBoundWith`,
  `Papers.arxiv_2108_07209.IsQuantDoublingWith.upperAssouadCodim_le`,
  `MeasureTheory.IsAhlforsRegularWith.upperAssouadCodim_le`,
  `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith.upperAssouadCodim_singleton`.
* `Papers.arxiv_2108_07209.upperAssouadCodim_volume_singleton_real`,
  `Papers.arxiv_2108_07209.upperAssouadCodim_volume_singleton_zero_real`,
  `Papers.arxiv_2108_07209.upperAssouadCodim_volume_singleton_euclideanSpace`,
  `Papers.arxiv_2108_07209.isClosed_coordZeroHyperplane_fin_two`,
  `Papers.arxiv_2108_07209.zero_mem_coordZeroHyperplane_fin_two`,
  `Papers.arxiv_2108_07209.ediam_coordZeroHyperplane_fin_two`,
  `Papers.arxiv_2108_07209.upperAssouadCodim_volume_coordZeroHyperplane_fin_two`,
  `Papers.arxiv_2108_07209.upperAssouadCodim_volume_coordZeroHyperplane_fin_two_le_one`.
* `Papers.arxiv_2108_07209.hausdorffContentCodim`,
  `Papers.arxiv_2108_07209.hausdorffContentCodim_le_tsum`,
  `Papers.arxiv_2108_07209.hausdorffContentCodim_le_sum`,
  `Papers.arxiv_2108_07209.hausdorffContentCodim_eq_iInf_finset_of_isCompact`,
  `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.exists_hausdorffContentCodim_scale_le`,
  `Papers.arxiv_2108_07209.exists_hausdorffContentCodim_scale_le`.
* `IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim`,
  `Papers.arxiv_2108_07209.exists_rpow_mul_measure_ball_le_hausdorffContentCodim`,
  `IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul`,
  `Papers.arxiv_2108_07209.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul`.

## Source correspondence

* `main.tex`, Section 4:
  * Definition 4.4 (`\label{def.ucodima}`, lines 1309–1324):
    `Papers.arxiv_2108_07209.mem_thickening_iff_infDist_lt`,
    `Papers.arxiv_2108_07209.thickening_eq_setOf_infDist_lt`,
    `Papers.arxiv_2108_07209.IsAssouadCodimBoundWith`,
    `Papers.arxiv_2108_07209.upperAssouadCodim`.
  * Ahlfors $Q$-regular and Euclidean remarks (lines 1327–1335):
    `Papers.arxiv_2108_07209.IsQuantDoublingWith.upperAssouadCodim_le`,
    `MeasureTheory.IsAhlforsRegularWith.upperAssouadCodim_le`,
    `Papers.arxiv_2108_07209.IsOpenBallAhlforsRegularWith.upperAssouadCodim_singleton`,
    `Papers.arxiv_2108_07209.upperAssouadCodim_volume_singleton_real`,
    `Papers.arxiv_2108_07209.upperAssouadCodim_volume_singleton_zero_real`,
    `Papers.arxiv_2108_07209.upperAssouadCodim_volume_coordZeroHyperplane_fin_two`.
  * Definition 4.5 (`\label{def.Hcont}`, lines 1346–1353):
    `Papers.arxiv_2108_07209.hausdorffContentCodim`,
    `Papers.arxiv_2108_07209.hausdorffContentCodim_eq_iInf_finset_of_isCompact`.
  * Hausdorff content lower bound (`[Leh17, Lemma 5.1]`, lines 1431–1433, 1491–1495) and scale
    comparison (lines 1495–1496):
    `IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim`,
    `Papers.arxiv_2108_07209.IsOpenBallDoublingWith.exists_hausdorffContentCodim_scale_le`, and
    `IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

private lemma inv_coe_mul_coe_mul {C : ℝ≥0} (hC : 0 < C) (B : ℝ≥0∞) :
    ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ((C : ℝ≥0∞) * B) = B := by
  rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hC.ne', ENNReal.coe_one, one_mul]
private lemma le_coe_mul_of_inv_mul_le {C : ℝ≥0} (hC : 0 < C) {A B : ℝ≥0∞}
    (h : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * A ≤ B) : A ≤ (C : ℝ≥0∞) * B :=
  (by rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hC.ne', ENNReal.coe_one, one_mul] :
    A = (C : ℝ≥0∞) * (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * A)).trans_le (mul_le_mul_right h _)
private lemma ofReal_rpow_neg_le_mul {a b s η : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hη : 0 ≤ η) (hab : s * b ≤ a) :
    ENNReal.ofReal (a ^ (-η)) ≤
      ((Real.toNNReal (s ^ (-η)) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (b ^ (-η)) := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.rpow_nonneg hs.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hs hb) η)
    (Real.rpow_le_rpow (mul_pos hs hb).le hab hη)
  rw [Real.mul_rpow hs.le hb.le, mul_inv] at hinv
  rw [Real.rpow_neg ha.le, Real.rpow_neg hs.le, Real.rpow_neg hb.le]; exact hinv

/-! ### 1. Open `r`-Neighborhoods and Upper Assouad Codimension -/

section AssouadCodimension
variable {X : Type*} [PseudoMetricSpace X]

/-- For a nonempty set `E ⊆ X`, `x ∈ Metric.thickening r E` holds iff `Metric.infDist x E < r`. -/
protected theorem mem_thickening_iff_infDist_lt {E : Set X} {r : ℝ} {x : X} (hE : E.Nonempty) :
    x ∈ Metric.thickening r E ↔ Metric.infDist x E < r := Metric.mem_thickening_iff_infDist_lt hE
/-- For a nonempty set `E ⊆ X`, `Metric.thickening r E = {x : X | Metric.infDist x E < r}`. -/
theorem thickening_eq_setOf_infDist_lt {E : Set X} (hE : E.Nonempty) (r : ℝ) :
    Metric.thickening r E = {x : X | Metric.infDist x E < r} :=
  Set.ext fun _ ↦ Metric.mem_thickening_iff_infDist_lt hE

variable [MeasurableSpace X]

/-- Quantitative upper Assouad codimension bound on `E ⊆ X` with exponent `Q ≥ 0` and `c > 0`: for
every `x ∈ E` and `0 < r < R` satisfying `ENNReal.ofReal R < Metric.ediam E` or `E.Subsingleton`,
`c * (r / R) ^ Q * μ (ball x R) ≤ μ (thickening r E ∩ ball x R)`. -/
def IsAssouadCodimBoundWith (μ : Measure X) (Q : ℝ) (c : ℝ≥0) (E : Set X) : Prop :=
  0 ≤ Q ∧ 0 < c ∧ ∀ x ∈ E, ∀ {r R : ℝ}, 0 < r → r < R →
    (ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton) →
      (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
        μ (Metric.thickening r E ∩ Metric.ball x R)
theorem isAssouadCodimBoundWith_def (μ : Measure X) (Q : ℝ) (c : ℝ≥0) (E : Set X) :
    IsAssouadCodimBoundWith μ Q c E = (0 ≤ Q ∧ 0 < c ∧ ∀ x ∈ E, ∀ {r R : ℝ}, 0 < r → r < R →
      (ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton) →
        (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
          μ (Metric.thickening r E ∩ Metric.ball x R)) := rfl
@[grind =] theorem isAssouadCodimBoundWith_iff {μ : Measure X} {Q : ℝ} {c : ℝ≥0} {E : Set X} :
    IsAssouadCodimBoundWith μ Q c E ↔ 0 ≤ Q ∧ 0 < c ∧ ∀ x ∈ E, ∀ {r R : ℝ}, 0 < r → r < R →
      (ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton) →
        (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
          μ (Metric.thickening r E ∩ Metric.ball x R) := Iff.rfl
/-- Ratio characterization of `IsAssouadCodimBoundWith` when open balls centered in `E` have
strictly positive finite measure. -/
theorem isAssouadCodimBoundWith_iff_le_div {μ : Measure X} {Q : ℝ} {c : ℝ≥0} {E : Set X}
    (hball : ∀ x ∈ E, ∀ {R : ℝ}, 0 < R → 0 < μ (Metric.ball x R) ∧ μ (Metric.ball x R) < ∞) :
    IsAssouadCodimBoundWith μ Q c E ↔ 0 ≤ Q ∧ 0 < c ∧ ∀ x ∈ E, ∀ {r R : ℝ}, 0 < r → r < R →
      (ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton) →
        (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q ≤
          μ (Metric.thickening r E ∩ Metric.ball x R) / μ (Metric.ball x R) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun r R ↦ imp_congr_right fun hr ↦
      imp_congr_right fun hrR ↦ imp_congr_right fun _ ↦ ?_
  obtain ⟨hpos, htop⟩ := hball x hx (hr.trans hrR)
  exact (ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inl htop.ne)).symm

namespace IsAssouadCodimBoundWith
variable {μ : Measure X} {Q : ℝ} {c : ℝ≥0} {E : Set X}
theorem exp_nonneg (h : IsAssouadCodimBoundWith μ Q c E) : 0 ≤ Q := h.1
theorem const_pos (h : IsAssouadCodimBoundWith μ Q c E) : 0 < c := h.2.1
theorem mul_rpow_measure_ball_le (h : IsAssouadCodimBoundWith μ Q c E) {x : X} (hx : x ∈ E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdiam : ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton) :
    (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
      μ (Metric.thickening r E ∩ Metric.ball x R) := h.2.2 x hx hr hrR hdiam
theorem mul_rpow_measure_ball_le_of_lt_ediam (h : IsAssouadCodimBoundWith μ Q c E) {x : X}
    (hx : x ∈ E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hdiam : ENNReal.ofReal R < Metric.ediam E) :
    (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
      μ (Metric.thickening r E ∩ Metric.ball x R) :=
  h.mul_rpow_measure_ball_le hx hr hrR (.inl hdiam)
theorem mul_rpow_measure_ball_le_of_subsingleton (h : IsAssouadCodimBoundWith μ Q c E) {x : X}
    (hx : x ∈ E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hsub : E.Subsingleton) :
    (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
      μ (Metric.thickening r E ∩ Metric.ball x R) :=
  h.mul_rpow_measure_ball_le hx hr hrR (.inr hsub)
theorem le_measure_thickening_inter_div (h : IsAssouadCodimBoundWith μ Q c E) {x : X} (hx : x ∈ E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdiam : ENNReal.ofReal R < Metric.ediam E ∨ E.Subsingleton)
    (hpos : 0 < μ (Metric.ball x R)) (htop : μ (Metric.ball x R) < ∞) :
    (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q ≤
      μ (Metric.thickening r E ∩ Metric.ball x R) / μ (Metric.ball x R) :=
  (ENNReal.le_div_iff_mul_le (.inl hpos.ne') (.inl htop.ne)).mpr
    (h.mul_rpow_measure_ball_le hx hr hrR hdiam)
/-- Monotonicity of `IsAssouadCodimBoundWith` in the codimension exponent `Q`. -/
theorem mono_exp (h : IsAssouadCodimBoundWith μ Q c E) {Q' : ℝ} (hQQ' : Q ≤ Q') :
    IsAssouadCodimBoundWith μ Q' c E := by
  refine ⟨h.exp_nonneg.trans hQQ', h.const_pos, fun x hx {r R} hr hrR hdiam ↦ ?_⟩
  have hpow : ENNReal.ofReal (r / R) ^ Q' ≤ ENNReal.ofReal (r / R) ^ Q :=
    ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr ((div_le_one (hr.trans hrR)).mpr hrR.le)) hQQ'
  exact (by gcongr : (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q' * μ (Metric.ball x R) ≤
    (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)).trans
      (h.mul_rpow_measure_ball_le hx hr hrR hdiam)
/-- Antitonicity of `IsAssouadCodimBoundWith` in the prefactor constant `c > 0`. -/
theorem anti_const (h : IsAssouadCodimBoundWith μ Q c E) {c' : ℝ≥0} (hc' : 0 < c')
    (hle : c' ≤ c) : IsAssouadCodimBoundWith μ Q c' E :=
  ⟨h.exp_nonneg, hc', fun x hx {r R} hr hrR hdiam ↦
    (by gcongr : (c' : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ Q * μ (Metric.ball x R)).trans
        (h.mul_rpow_measure_ball_le hx hr hrR hdiam)⟩
end IsAssouadCodimBoundWith

/-- The upper Assouad codimension $\overline{\mathrm{codim}}_{\mathrm{A}}(E) \in [0, \infty]$ of
`E ⊆ X` with respect to `μ`. -/
noncomputable def upperAssouadCodim (μ : Measure X) (E : Set X) : ℝ≥0∞ :=
  ⨅ (Q : ℝ) (_ : ∃ c : ℝ≥0, IsAssouadCodimBoundWith μ Q c E), ENNReal.ofReal Q
theorem upperAssouadCodim_def (μ : Measure X) (E : Set X) :
    upperAssouadCodim μ E =
      ⨅ (Q : ℝ) (_ : ∃ c : ℝ≥0, IsAssouadCodimBoundWith μ Q c E), ENNReal.ofReal Q := rfl
/-- Any witness `IsAssouadCodimBoundWith μ Q c E` gives `upperAssouadCodim μ E ≤ ofReal Q`. -/
theorem upperAssouadCodim_le_of_isAssouadCodimBoundWith {μ : Measure X} {Q : ℝ} {c : ℝ≥0}
    {E : Set X} (h : IsAssouadCodimBoundWith μ Q c E) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal Q := iInf₂_le Q ⟨c, h⟩
theorem le_upperAssouadCodim_iff {μ : Measure X} {E : Set X} {t : ℝ≥0∞} :
    t ≤ upperAssouadCodim μ E ↔
      ∀ (Q : ℝ) (c : ℝ≥0), IsAssouadCodimBoundWith μ Q c E → t ≤ ENNReal.ofReal Q := by
  simp only [upperAssouadCodim, le_iInf_iff, forall_exists_index]
/-- Witness extraction from `upperAssouadCodim μ E < t`. -/
theorem exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt {μ : Measure X} {E : Set X}
    {t : ℝ≥0∞} (ht : upperAssouadCodim μ E < t) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ENNReal.ofReal Q < t ∧ ∃ c : ℝ≥0, IsAssouadCodimBoundWith μ Q c E := by
  simp only [upperAssouadCodim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨Q, ⟨c, hc⟩, hQt⟩; exact ⟨Q, hc.exp_nonneg, hQt, c, hc⟩
/-- Real-threshold extraction from `upperAssouadCodim μ E < ENNReal.ofReal γ`. -/
theorem exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt_ofReal {μ : Measure X} {E : Set X}
    {γ : ℝ} (ht : upperAssouadCodim μ E < ENNReal.ofReal γ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q < γ ∧ ∃ c : ℝ≥0, IsAssouadCodimBoundWith μ Q c E := by
  obtain ⟨Q, hQ0, hQlt, c, hc⟩ := exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt ht
  exact ⟨Q, hQ0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hQ0).mp hQlt, c, hc⟩
@[simp] theorem upperAssouadCodim_empty (μ : Measure X) : upperAssouadCodim μ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  have h0 : IsAssouadCodimBoundWith μ 0 1 (∅ : Set X) := ⟨le_rfl, zero_lt_one, fun _ hx ↦ hx.elim⟩
  simpa using upperAssouadCodim_le_of_isAssouadCodimBoundWith h0
@[simp] theorem upperAssouadCodim_univ (μ : Measure X) :
    upperAssouadCodim μ (Set.univ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  have h0 : IsAssouadCodimBoundWith μ 0 1 (Set.univ : Set X) :=
    ⟨le_rfl, zero_lt_one, fun _ _ {r _} hr _ _ ↦ by simpa using measure_mono (subset_inter
      (fun y _ ↦ Metric.mem_thickening_iff.mpr ⟨y, mem_univ y, by simpa using hr⟩) Subset.rfl)⟩
  simpa using upperAssouadCodim_le_of_isAssouadCodimBoundWith h0
end AssouadCodimension

/-! ### 2. Ahlfors Regularity, Quantitative Doubling, and Concrete Euclidean Evaluations -/

section AhlforsAndEuclidean

private lemma le_exp_of_forall_const_mul_rpow_le {Q Q₀ K : ℝ} (hK : 0 < K)
    (h : ∀ r : ℝ, 0 < r → r < 1 → K * r ^ Q ≤ r ^ Q₀) : Q₀ ≤ Q := by
  by_contra hlt
  have hδ : 0 < Q₀ - Q := sub_pos.mpr (not_le.mp hlt)
  let r : ℝ := min (1 / 2) ((K / 2) ^ (1 / (Q₀ - Q)))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hK) _)
  have hpow_le : r ^ (Q₀ - Q) ≤ K / 2 := calc
    r ^ (Q₀ - Q) ≤ ((K / 2) ^ (1 / (Q₀ - Q))) ^ (Q₀ - Q) :=
      Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hδ.le
    _ = K / 2 := by rw [← Real.rpow_mul (half_pos hK).le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hmul : K ≤ r ^ (Q₀ - Q) := by
    have h1 := mul_le_mul_of_nonneg_right (h r hr_pos ((min_le_left _ _).trans_lt (by norm_num)))
      (Real.rpow_pos_of_pos hr_pos (-Q)).le
    rwa [mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add hr_pos, ← sub_eq_add_neg] at h1
  linarith

section GeneralBounds
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every quantitative doubling measure `IsQuantDoublingWith Q c_Q μ` satisfies
`IsAssouadCodimBoundWith μ Q c_Q E` for every subset `E ⊆ X`. -/
theorem IsQuantDoublingWith.isAssouadCodimBoundWith {Q : ℝ} {c_Q : ℝ≥0} {μ : Measure X}
    (h : IsQuantDoublingWith Q c_Q μ) (E : Set X) : IsAssouadCodimBoundWith μ Q c_Q E :=
  ⟨h.exp_pos.le, h.const_pos, fun _ hx {_ _} hr hrR _ ↦
    (h.mul_rpow_measure_ball_le (Metric.mem_ball_self (hr.trans hrR)) hr hrR).trans <|
      measure_mono (subset_inter (Metric.ball_subset_thickening hx _)
        (Metric.ball_subset_ball hrR.le))⟩
/-- Under `IsQuantDoublingWith Q c_Q μ`, every `E ⊆ X` has `upperAssouadCodim μ E ≤ ofReal Q`. -/
theorem IsQuantDoublingWith.upperAssouadCodim_le {Q : ℝ} {c_Q : ℝ≥0} {μ : Measure X}
    (h : IsQuantDoublingWith Q c_Q μ) (E : Set X) : upperAssouadCodim μ E ≤ ENNReal.ofReal Q :=
  upperAssouadCodim_le_of_isAssouadCodimBoundWith (h.isAssouadCodimBoundWith E)
/-- On any Ahlfors `Q`-regular space (`0 < Q`) of positive diameter, every subset `E ⊆ X` has
`upperAssouadCodim μ E ≤ ENNReal.ofReal Q`. -/
theorem IsAhlforsRegularWith.upperAssouadCodim_le {Q : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : IsAhlforsRegularWith Q C₁ C₂ μ) (hQ : 0 < Q)
    (hdiam : 0 < Metric.ediam (Set.univ : Set X)) (E : Set X) :
    upperAssouadCodim μ E ≤ ENNReal.ofReal Q :=
  let ⟨_, hcQ⟩ := IsAhlforsRegularWith.isQuantDoublingWith h hQ hdiam; hcQ.upperAssouadCodim_le E

/-- In any unbounded open-ball Ahlfors `Q`-regular space (`Metric.ediam Set.univ = ⊤`), every
singleton `{x₀}` has exact upper Assouad codimension `ENNReal.ofReal Q`. -/
theorem IsOpenBallAhlforsRegularWith.upperAssouadCodim_singleton {Q : ℝ} {C : ℝ≥0} {μ : Measure X}
    (h : IsOpenBallAhlforsRegularWith Q C μ) (htop : Metric.ediam (Set.univ : Set X) = ⊤)
    (x₀ : X) : upperAssouadCodim μ ({x₀} : Set X) = ENNReal.ofReal Q := by
  have hC : 0 < C := h.2.1; have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  refine le_antisymm
    (IsAhlforsRegularWith.upperAssouadCodim_le
      (h.isAhlforsRegularWith_of_ediam_eq_top htop) h.1 (by simp [htop]) _)
    (le_upperAssouadCodim_iff.mpr fun Q' c' hc' ↦ ?_)
  refine ENNReal.ofReal_le_ofReal (le_exp_of_forall_const_mul_rpow_le
    (K := (c' : ℝ) / (C : ℝ) ^ 2) (div_pos hc'.const_pos (pow_pos hC 2)) fun r hr0 hr1 ↦ ?_)
  have hstep := hc'.mul_rpow_measure_ball_le_of_subsingleton (mem_singleton x₀) hr0 hr1
    subsingleton_singleton
  rw [Metric.thickening_singleton, inter_eq_left.mpr (Metric.ball_subset_ball hr1.le),
    div_one] at hstep
  have hlow1 := (h.2.2 x₀ zero_lt_one (htop ▸ ENNReal.ofReal_lt_top)).1
  have hup_r := (h.2.2 x₀ hr0 (htop ▸ ENNReal.ofReal_lt_top)).2
  have hcomb : (c' : ℝ≥0∞) * ENNReal.ofReal r ^ Q' * ((C⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal r ^ Q :=
    ((by simp : _ = (c' : ℝ≥0∞) * ENNReal.ofReal r ^ Q' *
      (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal 1 ^ Q)).trans_le (by gcongr)).trans
        (hstep.trans hup_r)
  rw [ENNReal.ofReal_rpow_of_pos hr0, ENNReal.ofReal_rpow_of_pos hr0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  calc ((c' : ℝ) / (C : ℝ) ^ 2) * r ^ Q'
    = ((c' : ℝ) * r ^ Q' * (C : ℝ)⁻¹) * (C : ℝ)⁻¹ := by field_simp [hC_pos.ne']
  _ ≤ r ^ Q := (mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hC_pos.le)).trans_eq
      (by field_simp [hC_pos.ne'])
end GeneralBounds

private lemma ediam_eq_top_of_single_mem {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ E) (i₀ : Fin n)
    (hi : ∀ t : ℝ, EuclideanSpace.single i₀ t ∈ E) : Metric.ediam E = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_); lift b to ℝ≥0 using hb.ne
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ ((b : ℝ) + 1)
  have hdist : dist v 0 = (b : ℝ) + 1 := by
    rw [dist_zero_right, show v = PiLp.single 2 i₀ ((b : ℝ) + 1) from rfl,
      PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hed : ((b : ℝ≥0) : ℝ≥0∞) < edist v 0 := by
    rw [edist_dist, hdist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  exact hed.trans_le (Metric.edist_le_ediam_of_mem (hi _) h0)
/-- Every `E ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) has `upperAssouadCodim volume E ≤ n`. -/
theorem upperAssouadCodim_volume_euclideanSpace_le (n : ℕ) [NeZero n]
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin n))) E ≤ n := by
  obtain ⟨_, hob, hreg⟩ := isOpenBallAhlforsRegularWith_volume_euclideanSpace n
  have htop := ediam_eq_top_of_single_mem (mem_univ _) ⟨0, NeZero.pos n⟩ fun _ ↦ mem_univ _
  simpa using IsAhlforsRegularWith.upperAssouadCodim_le hreg hob.1 (by simp [htop]) E
/-- Every singleton `{x₀}` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) has codimension `n`. -/
@[simp] theorem upperAssouadCodim_volume_singleton_euclideanSpace (n : ℕ) [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ({x₀} : Set (EuclideanSpace ℝ (Fin n))) = n := by
  obtain ⟨_, hob, -⟩ := isOpenBallAhlforsRegularWith_volume_euclideanSpace n
  have htop := ediam_eq_top_of_single_mem (mem_univ _) ⟨0, NeZero.pos n⟩ fun _ ↦ mem_univ _
  simpa using hob.upperAssouadCodim_singleton htop x₀

/-- Every singleton `{x₀}` in `(ℝ, volume)` has exact upper Assouad codimension `1`. -/
@[simp] theorem upperAssouadCodim_volume_singleton_real (x₀ : ℝ) :
    upperAssouadCodim (volume : Measure ℝ) ({x₀} : Set ℝ) = 1 := by
  refine le_antisymm ?_ (le_upperAssouadCodim_iff.mpr fun Q c hc ↦ ?_)
  · have h1 : IsAssouadCodimBoundWith (volume : Measure ℝ) 1 1 ({x₀} : Set ℝ) := by
      refine ⟨zero_le_one, zero_lt_one, fun x hx {r R} hr hrR _ ↦ ?_⟩
      rcases mem_singleton_iff.mp hx with rfl
      rw [Metric.thickening_singleton, inter_eq_left.mpr (Metric.ball_subset_ball hrR.le),
        Real.volume_ball, Real.volume_ball, ENNReal.coe_one, one_mul, ENNReal.rpow_one,
        ← ENNReal.ofReal_mul (div_nonneg hr.le (hr.trans hrR).le)]
      exact ENNReal.ofReal_le_ofReal (by field_simp [(hr.trans hrR).ne']; exact le_rfl)
    simpa using upperAssouadCodim_le_of_isAssouadCodimBoundWith h1
  · have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc.const_pos
    have hle : (1 : ℝ) ≤ Q := le_exp_of_forall_const_mul_rpow_le hc_pos fun r hr0 hr1 ↦ by
      have hstep := hc.mul_rpow_measure_ball_le_of_subsingleton (mem_singleton x₀) hr0 hr1
        subsingleton_singleton
      rw [Metric.thickening_singleton, inter_eq_left.mpr (Metric.ball_subset_ball hr1.le),
        div_one, Real.volume_ball, Real.volume_ball, ENNReal.ofReal_rpow_of_pos hr0,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)] at hstep
      have hr_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
      rw [Real.rpow_one]; rw [mul_one, mul_comm _ 2] at hr_real
      exact (mul_le_mul_iff_right₀ zero_lt_two).mp hr_real
    simpa using ENNReal.ofReal_le_ofReal hle

/-- The singleton `{0}` in `(ℝ, volume)` has exact upper Assouad codimension `1`. -/
theorem upperAssouadCodim_volume_singleton_zero_real :
    upperAssouadCodim (volume : Measure ℝ) ({0} : Set ℝ) = 1 :=
  upperAssouadCodim_volume_singleton_real 0
/-- The two-point set `{0, 1}` in `ℝ` is closed. -/
theorem isClosed_pair_zero_one_real : IsClosed ({0, 1} : Set ℝ) :=
  ({0, 1} : Set ℝ).toFinite.isClosed
/-- The two-point set `{0, 1}` in `ℝ` has extended diameter `1`. -/
theorem ediam_pair_zero_one_real : Metric.ediam ({0, 1} : Set ℝ) = 1 := by
  refine le_antisymm
    ((Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_).trans_eq ENNReal.ofReal_one) ?_
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Real.dist_eq]
  · simpa [edist_dist] using Metric.edist_le_ediam_of_mem
      (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)) (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
/-- The two-point set `{0, 1}` in `(ℝ, volume)` has upper Assouad codimension at most `1`. -/
theorem upperAssouadCodim_volume_pair_zero_one_real_le_one :
    upperAssouadCodim (volume : Measure ℝ) ({0, 1} : Set ℝ) ≤ 1 := by
  have h1 : IsAssouadCodimBoundWith (volume : Measure ℝ) 1 1 ({0, 1} : Set ℝ) := by
    refine ⟨zero_le_one, zero_lt_one, fun x hx {r R} hr hrR _ ↦ ?_⟩
    have hsub : Metric.ball x r ⊆ Metric.thickening r ({0, 1} : Set ℝ) ∩ Metric.ball x R :=
      subset_inter (Metric.ball_subset_thickening hx r) (Metric.ball_subset_ball hrR.le)
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_ball, Real.volume_ball, ENNReal.coe_one, one_mul, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (div_nonneg hr.le (hr.trans hrR).le)]
    exact ENNReal.ofReal_le_ofReal (by field_simp [(hr.trans hrR).ne']; exact le_rfl)
  simpa using upperAssouadCodim_le_of_isAssouadCodimBoundWith h1
/-- The coordinate hyperplane `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}` in `ℝ²` is closed. -/
theorem isClosed_coordZeroHyperplane_fin_two :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
/-- The origin belongs to `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}`. -/
theorem zero_mem_coordZeroHyperplane_fin_two :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := rfl
/-- The coordinate hyperplane `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}` has `ediam = ⊤`. -/
theorem ediam_coordZeroHyperplane_fin_two :
    Metric.ediam {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = ⊤ :=
  ediam_eq_top_of_single_mem zero_mem_coordZeroHyperplane_fin_two (1 : Fin 2) fun t ↦ by
    change (PiLp.single 2 (1 : Fin 2) t : EuclideanSpace ℝ (Fin 2)) 0 = 0; simp

private lemma volume_preimage_ofLp_box_fin_two (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ ≤ b₀) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then Set.Ioo a₀ b₀ else Set.Ioo a₁ b₁)) =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  have hmeas : MeasurableSet (Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then Set.Ioo a₀ b₀ else Set.Ioo a₁ b₁) :=
    MeasurableSet.univ_pi fun i ↦ by by_cases hi : i = 0 <;> simp [hi, measurableSet_Ioo]
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ioo, ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]
/-- The unbounded closed coordinate line `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}` in
`(EuclideanSpace ℝ (Fin 2), volume)` has exact upper Assouad codimension `1`. -/
theorem upperAssouadCodim_volume_coordZeroHyperplane_fin_two :
    upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 1 := by
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}
  refine le_antisymm ?_ (le_upperAssouadCodim_iff.mpr fun Q c hc ↦ ?_)
  · let c₀ : ℝ≥0 := Real.toNNReal Real.pi⁻¹
    have hc₀_pos : 0 < c₀ := Real.toNNReal_pos.mpr (inv_pos.mpr Real.pi_pos)
    have hbound : IsAssouadCodimBoundWith (volume : Measure (EuclideanSpace ℝ (Fin 2))) 1 c₀ E := by
      refine ⟨zero_le_one, hc₀_pos, fun x hx {r R} hr hrR _ ↦ ?_⟩
      have hR : 0 < R := hr.trans hrR; have hx0 : x 0 = 0 := hx
      let B_in : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin 2 ↦
        if i = 0 then Set.Ioo (-r / 2) (r / 2) else Set.Ioo (x 1 - R / 2) (x 1 + R / 2))
      have hsub : B_in ⊆ Metric.thickening r E ∩ Metric.ball x R := fun y hy ↦ by
        have hy0 : y 0 ∈ Set.Ioo (-r / 2) (r / 2) := by simpa [B_in] using hy 0 (mem_univ 0)
        have hy1 : y 1 ∈ Set.Ioo (x 1 - R / 2) (x 1 + R / 2) := by
          simpa [B_in] using hy 1 (mem_univ 1)
        have hay0 : |y 0| < r / 2 := abs_lt.mpr ⟨by linarith [hy0.1], hy0.2⟩
        have hay1 : |y 1 - x 1| < R / 2 := abs_lt.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
        refine ⟨?_, ?_⟩
        · let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else y 1
          refine Metric.mem_thickening_iff.mpr ⟨z, by simp [E, z], ?_⟩
          have hz0 : z 0 = 0 := rfl; have hz1 : z 1 = y 1 := rfl
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hz0, hz1, Real.dist_0_eq_abs, dist_self,
            zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_abs]; linarith
        · rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, hx0, Real.dist_0_eq_abs,
            Real.dist_eq]
          have hsq0 : |y 0| ^ 2 < (r / 2) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (y 0)]) hay0
          have hsq1 : |y 1 - x 1| ^ 2 < (R / 2) ^ 2 :=
            sq_lt_sq' (by linarith [abs_nonneg (y 1 - x 1)]) hay1
          exact (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq hR.le)
      have hvol_box : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B_in =
          ENNReal.ofReal (r * R) := by
        dsimp [B_in]; rw [volume_preimage_ofLp_box_fin_two (-r / 2) (r / 2) (x 1 - R / 2)
          (x 1 + R / 2) (by linarith)]; congr 1; ring
      have hlhs : (c₀ : ℝ≥0∞) * ENNReal.ofReal (r / R) ^ (1 : ℝ) * volume (Metric.ball x R) =
          ENNReal.ofReal (r * R) := by
        rw [EuclideanSpace.volume_ball_fin_two, ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le), ← ENNReal.ofReal_pow hR.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hR.ne', Real.pi_pos.ne']
      exact hlhs.le.trans (hvol_box.symm.le.trans (measure_mono hsub))
    simpa using upperAssouadCodim_le_of_isAssouadCodimBoundWith hbound
  · have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc.const_pos
    have hle : (1 : ℝ) ≤ Q := le_exp_of_forall_const_mul_rpow_le (K := (c : ℝ) * Real.pi / 4)
        (div_pos (mul_pos hc_pos Real.pi_pos) (by norm_num)) fun r hr0 hr1 ↦ by
      have hstep := hc.mul_rpow_measure_ball_le_of_lt_ediam zero_mem_coordZeroHyperplane_fin_two
        hr0 hr1 (ediam_coordZeroHyperplane_fin_two ▸ ENNReal.ofReal_lt_top)
      let B_out : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin 2 ↦
        if i = 0 then Set.Ioo (-r) r else Set.Ioo (-1) 1)
      have hsub_out : Metric.thickening r E ∩ Metric.ball 0 1 ⊆ B_out :=
          fun y ⟨hy_th, hy_b⟩ i _ ↦ by
        by_cases hi : i = 0
        · subst hi; dsimp [B_out]; rw [mem_Ioo]
          obtain ⟨z, hzE, hyz⟩ := Metric.mem_thickening_iff.mp hy_th; have hz0 : z 0 = 0 := hzE
          exact abs_lt.mp (by simpa [hz0, dist_eq_norm] using
            (PiLp.norm_apply_le (y - z) 0).trans_lt hyz)
        · have hi1 : i = 1 := by fin_cases i <;> tauto
          subst hi1; dsimp [B_out]; rw [mem_Ioo]
          have hy_norm : ‖y‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy_b
          exact abs_lt.mp (by simpa using (PiLp.norm_apply_le y 1).trans_lt hy_norm)
      have hvol_out : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B_out =
          ENNReal.ofReal (4 * r) := by
        dsimp [B_out]; rw [volume_preimage_ofLp_box_fin_two (-r) r (-1) 1 (by linarith)]
        congr 1; ring
      have hcomb := hstep.trans ((measure_mono hsub_out).trans_eq hvol_out)
      rw [div_one, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.ofReal_rpow_of_pos hr0, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul c.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)] at hcomb
      have hr_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
      rw [Real.rpow_one]; nlinarith
    simpa using ENNReal.ofReal_le_ofReal hle
/-- Upper bound form: `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}` has codimension at most `1`. -/
theorem upperAssouadCodim_volume_coordZeroHyperplane_fin_two_le_one :
    upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ≤ 1 :=
  upperAssouadCodim_volume_coordZeroHyperplane_fin_two.le
end AhlforsAndEuclidean

/-! ### 3. Codimensional Hausdorff Content -/

section HausdorffContentCodim
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `ρ`-restricted Hausdorff content $\mathcal{H}^{\mu,\eta}_\rho(E) \in [0, \infty]$ of
codimension `η` of `E ⊆ X`, defined over all `Type 0`-indexed countable open-ball covers
`E ⊆ ⋃ i, ball (c i) (r i)` with `0 < r i ≤ ρ`. -/
noncomputable def hausdorffContentCodim (μ : Measure X) (η ρ : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (ι : Type) (_ : Countable ι) (c : ι → X) (r : ι → ℝ)
    (_ : ∀ i, 0 < r i ∧ r i ≤ ρ) (_ : E ⊆ ⋃ i, Metric.ball (c i) (r i)),
    ∑' i : ι, μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η))
theorem hausdorffContentCodim_def (μ : Measure X) (η ρ : ℝ) (E : Set X) :
    hausdorffContentCodim μ η ρ E =
      ⨅ (ι : Type) (_ : Countable ι) (c : ι → X) (r : ι → ℝ)
        (_ : ∀ i, 0 < r i ∧ r i ≤ ρ) (_ : E ⊆ ⋃ i, Metric.ball (c i) (r i)),
        ∑' i : ι, μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)) := rfl

/-- Universe-polymorphic countable-cover upper bound for `hausdorffContentCodim`. -/
theorem hausdorffContentCodim_le_tsum {κ : Type*} [Countable κ] {μ : Measure X} {η ρ : ℝ}
    {E : Set X} (c : κ → X) (r : κ → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ ρ)
    (hcov : E ⊆ ⋃ i, Metric.ball (c i) (r i)) :
    hausdorffContentCodim μ η ρ E ≤
      ∑' i : κ, μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat κ
  let ι : Type := Set.range f; let e : κ ≃ ι := Equiv.ofInjective f hf
  have hcov' : E ⊆ ⋃ j : ι, Metric.ball (c (e.symm j)) (r (e.symm j)) := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx); exact mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  have hle : hausdorffContentCodim μ η ρ E ≤
      ∑' j : ι, μ (Metric.ball (c (e.symm j)) (r (e.symm j))) *
        ENNReal.ofReal (r (e.symm j) ^ (-η)) :=
    iInf_le_of_le ι <| iInf_le_of_le inferInstance <| iInf_le_of_le (fun j ↦ c (e.symm j)) <|
      iInf_le_of_le (fun j ↦ r (e.symm j)) <| iInf_le_of_le (fun j ↦ hr (e.symm j)) <|
        iInf_le _ hcov'
  exact hle.trans_eq (e.symm.tsum_eq fun i ↦
    μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)))
/-- Finite-cover upper bound for `hausdorffContentCodim` over any `Finset` in any universe. -/
theorem hausdorffContentCodim_le_sum {κ : Type*} {μ : Measure X} {η ρ : ℝ} {E : Set X}
    (s : Finset κ) (c : κ → X) (r : κ → ℝ) (hr : ∀ i ∈ s, 0 < r i ∧ r i ≤ ρ)
    (hcov : E ⊆ ⋃ i ∈ s, Metric.ball (c i) (r i)) :
    hausdorffContentCodim μ η ρ E ≤
      ∑ i ∈ s, μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)) := by
  have hcov' : E ⊆ ⋃ i : s, Metric.ball (c i.1) (r i.1) := fun x hx ↦ by
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hcov hx); exact mem_iUnion.mpr ⟨⟨i, his⟩, hxi⟩
  refine (hausdorffContentCodim_le_tsum (fun i : s ↦ c i.1) (fun i : s ↦ r i.1)
    (fun i ↦ hr i.1 i.2) hcov').trans_eq ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach s (fun i ↦ μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)))
/-- Single-ball upper bound for `hausdorffContentCodim`. -/
theorem hausdorffContentCodim_le_single_ball {μ : Measure X} {η ρ : ℝ} {E : Set X} (x : X) {r : ℝ}
    (hr0 : 0 < r) (hrρ : r ≤ ρ) (hcov : E ⊆ Metric.ball x r) :
    hausdorffContentCodim μ η ρ E ≤ μ (Metric.ball x r) * ENNReal.ofReal (r ^ (-η)) := by
  have hcov' : E ⊆ ⋃ _ ∈ ({()} : Finset Unit), Metric.ball x r := fun z hz ↦
    mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self (), hcov hz⟩
  simpa using hausdorffContentCodim_le_sum ({()} : Finset Unit) (fun _ ↦ x) (fun _ ↦ r)
    (fun _ _ ↦ ⟨hr0, hrρ⟩) hcov'
theorem le_hausdorffContentCodim_iff {μ : Measure X} {η ρ : ℝ} {E : Set X} {t : ℝ≥0∞} :
    t ≤ hausdorffContentCodim μ η ρ E ↔
      ∀ (ι : Type) [Countable ι] (c : ι → X) (r : ι → ℝ),
        (∀ i, 0 < r i ∧ r i ≤ ρ) → (E ⊆ ⋃ i, Metric.ball (c i) (r i)) →
          t ≤ ∑' i : ι, μ (Metric.ball (c i) (r i)) * ENNReal.ofReal (r i ^ (-η)) := by
  simp only [hausdorffContentCodim, le_iInf_iff]
/-- Subset monotonicity of `hausdorffContentCodim`. -/
@[gcongr] theorem hausdorffContentCodim_mono {μ : Measure X} {η ρ : ℝ} {E₁ E₂ : Set X}
    (h : E₁ ⊆ E₂) : hausdorffContentCodim μ η ρ E₁ ≤ hausdorffContentCodim μ η ρ E₂ :=
  le_hausdorffContentCodim_iff.mpr fun _ _ c r hr hcov ↦
    hausdorffContentCodim_le_tsum c r hr (h.trans hcov)
/-- Scale antitonicity of `hausdorffContentCodim`. -/
theorem hausdorffContentCodim_anti_scale {μ : Measure X} {η ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (E : Set X) :
    hausdorffContentCodim μ η ρ₂ E ≤ hausdorffContentCodim μ η ρ₁ E :=
  le_hausdorffContentCodim_iff.mpr fun _ _ c r hr hcov ↦
    hausdorffContentCodim_le_tsum c r (fun i ↦ ⟨(hr i).1, (hr i).2.trans hρ⟩) hcov
@[simp] theorem hausdorffContentCodim_empty (μ : Measure X) (η ρ : ℝ) :
    hausdorffContentCodim μ η ρ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  have h0 := hausdorffContentCodim_le_tsum (μ := μ) (η := η) (ρ := ρ) (κ := Empty)
    Empty.elim Empty.elim (fun i ↦ i.elim) (empty_subset _)
  simpa using h0
private lemma finset_sum_image_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (g : β → ℝ≥0∞) : ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans le_add_self
    · rw [Finset.sum_insert hmem]; gcongr
/-- Finite-cover reduction for compact sets: if `K ⊆ X` is compact, `hausdorffContentCodim μ η ρ K`
equals the infimum over finite covers `F : Finset (X × ℝ)` of `K` with radii in `(0, ρ]`. -/
theorem hausdorffContentCodim_eq_iInf_finset_of_isCompact {μ : Measure X} {η ρ : ℝ} {K : Set X}
    (hK : IsCompact K) :
    hausdorffContentCodim μ η ρ K =
      ⨅ (F : Finset (X × ℝ)) (_ : ∀ p ∈ F, 0 < p.2 ∧ p.2 ≤ ρ)
        (_ : K ⊆ ⋃ p ∈ F, Metric.ball p.1 p.2),
        ∑ p ∈ F, μ (Metric.ball p.1 p.2) * ENNReal.ofReal (p.2 ^ (-η)) := by
  refine le_antisymm (le_iInf₂ fun F hF_rad ↦ le_iInf fun hF_cov ↦
    hausdorffContentCodim_le_sum F Prod.fst Prod.snd hF_rad hF_cov) ?_
  refine le_hausdorffContentCodim_iff.mpr fun ι _ c r hr hcov ↦ ?_
  classical
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun i ↦ Metric.ball (c i) (r i))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let F : Finset (X × ℝ) := s.image fun i ↦ (c i, r i)
  have hF_rad : ∀ p ∈ F, 0 < p.2 ∧ p.2 ≤ ρ := fun p hp ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact hr i
  have hF_cov : K ⊆ ⋃ p ∈ F, Metric.ball p.1 p.2 := fun x hx ↦ by
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨(c i, r i), Finset.mem_image_of_mem _ his, hxi⟩
  let g : X × ℝ → ℝ≥0∞ := fun p ↦ μ (Metric.ball p.1 p.2) * ENNReal.ofReal (p.2 ^ (-η))
  exact (iInf_le_of_le F <| iInf_le_of_le hF_rad <| iInf_le _ hF_cov).trans
    ((finset_sum_image_le_ennreal s (fun i ↦ (c i, r i)) g).trans (sum_le_tsum s))

/-- Bounded-set scale comparison for codimensional Hausdorff content: given
`IsOpenBallDoublingWith c_D μ` (with measurable open sets), `0 ≤ η`, and `1 ≤ M`, there exists
`C : ℝ≥0` (`0 < C`, depending only on `c_D, η, M`) such that for every `w : X`, `0 < r`, and
`F ⊆ Metric.closedBall w r`,
`hausdorffContentCodim μ η r F ≤ C * hausdorffContentCodim μ η (M * r) F`. -/
theorem IsOpenBallDoublingWith.exists_hausdorffContentCodim_scale_le [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {η M : ℝ} (hη : 0 ≤ η)
    (hM : 1 ≤ M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (w : X) {r : ℝ}, 0 < r → ∀ ⦃F : Set X⦄, F ⊆ Metric.closedBall w r →
      hausdorffContentCodim μ η r F ≤ (C : ℝ≥0∞) * hausdorffContentCodim μ η (M * r) F := by
  let N : ℕ := ⌊((c_D : ℝ) ^ 2) ^ 4⌋₊
  have hMet : Metric.IsDoublingWith N X := hD.isDoublingMetricMeasureWith.metric_isDoublingWith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let mCoeff : ℝ≥0 := Real.toNNReal ((M⁻¹) ^ (-η))
  let C : ℝ≥0 := max 1 ((N : ℝ≥0) * c_D ^ 4 * mCoeff)
  have hC1 : (1 : ℝ≥0) ≤ C := le_max_left _ _; have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC_pos, fun w {r} hr F hF_sub ↦ ?_⟩
  have hcoarse : hausdorffContentCodim μ η r F ≤
      ((N : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 2 *
        (μ (Metric.ball w r) * ENNReal.ofReal (r ^ (-η))) := by
    classical
    obtain ⟨s, hs_card, hs_cov⟩ := hMet w hr
    let s' : Finset X :=
      s.filter fun y ↦ (Metric.closedBall y (r / 2) ∩ Metric.closedBall w r).Nonempty
    have hs'_cov : F ⊆ ⋃ y ∈ s', Metric.ball y r := fun x hx ↦ by
      obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cov (hF_sub hx))
      exact mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, ⟨x, hxy, hF_sub hx⟩⟩,
        Metric.closedBall_subset_ball (half_lt_self hr) hxy⟩
    have hball_le : ∀ y ∈ s', μ (Metric.ball y r) ≤ (c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball w r) := by
      intro y hy; obtain ⟨_, z, hzy, hzw⟩ := Finset.mem_filter.mp hy
      have hsub_4 : Metric.ball y r ⊆ Metric.ball w ((2 : ℝ) ^ 2 * r) := fun u hu ↦ by
        rw [Metric.mem_ball] at hu ⊢; rw [Metric.mem_closedBall] at hzy hzw
        rw [dist_comm z y] at hzy; have h4 : (2 : ℝ) ^ 2 * r = 4 * r := by ring
        linarith [dist_triangle u y z, dist_triangle u z w]
      exact (measure_mono hsub_4).trans (hD.measure_ball_two_pow_mul_le 2 w hr)
    have hcard : (s'.card : ℝ≥0∞) ≤ ((N : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_filter_le s _).trans hs_card
    calc hausdorffContentCodim μ η r F
      _ ≤ ∑ _y ∈ s', ((c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball w r)) * ENNReal.ofReal (r ^ (-η)) :=
        (hausdorffContentCodim_le_sum s' (fun y ↦ y) (fun _ ↦ r) (fun _ _ ↦ ⟨hr, le_rfl⟩)
          hs'_cov).trans (Finset.sum_le_sum fun y hy ↦ by have hb := hball_le y hy; gcongr)
      _ = (s'.card : ℝ≥0∞) *
            (((c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball w r)) * ENNReal.ofReal (r ^ (-η))) := by simp
      _ ≤ ((N : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 2 *
            (μ (Metric.ball w r) * ENNReal.ofReal (r ^ (-η))) :=
        (mul_le_mul_left hcard _).trans_eq (by ring)
  refine le_coe_mul_of_inv_mul_le hC_pos <|
    le_hausdorffContentCodim_iff.mpr fun ι _ c rad hrad hcov ↦ ?_
  let J : Set ι := {i : ι | (F ∩ Metric.ball (c i) (rad i)).Nonempty}
  by_cases hsmall : ∀ j : J, rad j.1 ≤ r
  · have hcovJ : F ⊆ ⋃ j : J, Metric.ball (c j.1) (rad j.1) := fun x hx ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx); exact mem_iUnion.mpr ⟨⟨i, ⟨x, hx, hxi⟩⟩, hxi⟩
    have h1 := hausdorffContentCodim_le_tsum (μ := μ) (η := η) (fun j : J ↦ c j.1)
      (fun j : J ↦ rad j.1) (fun j ↦ ⟨(hrad j.1).1, hsmall j⟩) hcovJ
    have h2 := tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun i ↦ i ∈ J))
      (fun i ↦ μ (Metric.ball (c i) (rad i)) * ENNReal.ofReal (rad i ^ (-η)))
    have hCinv_le1 : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hC1
    exact (mul_le_mul_left hCinv_le1 _).trans ((one_mul _).le.trans (h1.trans h2))
  · push Not at hsmall; obtain ⟨⟨i₀, z, hzF, hzi₀⟩, hri₀⟩ := hsmall
    have hsub_ball : Metric.ball w r ⊆ Metric.ball (c i₀) ((2 : ℝ) ^ 2 * rad i₀) := fun u hu ↦ by
      rw [Metric.mem_ball] at hu hzi₀ ⊢; have hzw := Metric.mem_closedBall.mp (hF_sub hzF)
      have h4 : (2 : ℝ) ^ 2 * rad i₀ = 4 * rad i₀ := by ring
      rw [dist_comm z w] at hzw; linarith [dist_triangle u w z, dist_triangle u z (c i₀)]
    have hmeas_w : μ (Metric.ball w r) ≤ (c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball (c i₀) (rad i₀)) :=
      (measure_mono hsub_ball).trans (hD.measure_ball_two_pow_mul_le 2 (c i₀) (hrad i₀).1)
    have hrpow_le : ENNReal.ofReal (r ^ (-η)) ≤
        (mCoeff : ℝ≥0∞) * ENNReal.ofReal (rad i₀ ^ (-η)) :=
      ofReal_rpow_neg_le_mul hr (hrad i₀).1 (inv_pos.mpr hM_pos) hη
        ((inv_mul_le_iff₀ hM_pos).mpr (hrad i₀).2)
    have hCinv_mul : ((C⁻¹ : ℝ≥0) : ℝ≥0∞) *
        (((N : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 4 * (mCoeff : ℝ≥0∞)) ≤ 1 := by
      have h1 : C⁻¹ * ((N : ℝ≥0) * c_D ^ 4 * mCoeff) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le).trans_eq (inv_mul_cancel₀ hC_pos.ne')
      simpa [ENNReal.coe_mul, ENNReal.coe_pow] using ENNReal.coe_le_coe.mpr h1
    have hsingle := le_tsum (fun i : ι ↦ μ (Metric.ball (c i) (rad i)) *
      ENNReal.ofReal (rad i ^ (-η))) i₀
    calc ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * hausdorffContentCodim μ η r F
      _ ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * (((N : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 2 *
            (((c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball (c i₀) (rad i₀))) *
              ((mCoeff : ℝ≥0∞) * ENNReal.ofReal (rad i₀ ^ (-η))))) :=
        mul_le_mul_right (hcoarse.trans (by gcongr)) _
      _ = (((C⁻¹ : ℝ≥0) : ℝ≥0∞) * (((N : ℝ≥0) : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 4 * (mCoeff : ℝ≥0∞))) *
            (μ (Metric.ball (c i₀) (rad i₀)) * ENNReal.ofReal (rad i₀ ^ (-η))) := by ring
      _ ≤ ∑' i : ι, μ (Metric.ball (c i) (rad i)) * ENNReal.ofReal (rad i ^ (-η)) :=
        (mul_le_mul hCinv_mul hsingle zero_le zero_le).trans_eq (one_mul _)
/-- Typeclass form of `IsOpenBallDoublingWith.exists_hausdorffContentCodim_scale_le`. -/
theorem exists_hausdorffContentCodim_scale_le [OpensMeasurableSpace X] (μ : Measure X)
    [IsOpenBallDoubling μ] {η M : ℝ} (hη : 0 ≤ η) (hM : 1 ≤ M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (w : X) {r : ℝ}, 0 < r → ∀ ⦃F : Set X⦄, F ⊆ Metric.closedBall w r →
      hausdorffContentCodim μ η r F ≤ (C : ℝ≥0∞) * hausdorffContentCodim μ η (M * r) F :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ).exists_hausdorffContentCodim_scale_le hη hM
end HausdorffContentCodim

/-! ### 4. Uniform Hausdorff Content Lower Bound from Upper Assouad Codimension -/

section HausdorffContentLowerBound
variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

private lemma exists_tau_single_scale_subdivision {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {Q γ : ℝ} {c : ℝ≥0} {E : Set X}
    (hA : IsAssouadCodimBoundWith μ Q c E) (hQγ : Q < γ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 8 ∧
      ∀ {z : X}, z ∈ E → ∀ {R : ℝ}, 0 < R → ENNReal.ofReal R < Metric.ediam E →
        ∃ J : Finset X, (∀ y ∈ J, y ∈ E) ∧ (∀ y ∈ J, Metric.ball y (τ * R) ⊆ Metric.ball z R) ∧
          (J : Set X).PairwiseDisjoint (fun y ↦ Metric.ball y (τ * R)) ∧
          ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R) ≤
            ∑ y ∈ J, ENNReal.ofReal ((τ * R) ^ (-γ)) * μ (Metric.ball y (τ * R)) := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : ProperSpace X := IsOpenBallDoubling.toProperSpace μ
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hA.const_pos
  have hcD_pos : (0 : ℝ) < c_D := by exact_mod_cast hD.pos
  let δ : ℝ := γ - Q; have hδ : 0 < δ := sub_pos.mpr hQγ
  let K : ℝ := (c_D : ℝ) ^ 3 / ((c : ℝ) * (2 : ℝ) ^ Q); let M : ℝ := max 9 (K ^ (1 / δ))
  have hM_ge9 : 9 ≤ M := le_max_left _ _; have hM_pos : 0 < M := by linarith
  let τ : ℝ := M⁻¹; have hτ_pos : 0 < τ := inv_pos.mpr hM_pos
  have hτ_lt : τ < 1 / 8 := by
    rw [show (1 / 8 : ℝ) = 8⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hcoeff_real : (c_D : ℝ) ^ 3 ≤ (c : ℝ) * (2 * τ) ^ Q * τ ^ (-γ) := by
    have hK_pos : 0 < K := by positivity
    have hMδ : K ≤ M ^ δ := (by rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hδ.ne',
      Real.rpow_one] : K = (K ^ (1 / δ)) ^ δ).trans_le
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ.le)
    have hmul := (div_le_iff₀ (by positivity : 0 < (c : ℝ) * (2 : ℝ) ^ Q)).mp hMδ
    have halg : M ^ δ * ((c : ℝ) * (2 : ℝ) ^ Q) = (c : ℝ) * (2 * τ) ^ Q * τ ^ (-γ) := by
      have hMτ : M ^ δ = τ ^ (Q - γ) := by
        dsimp [τ, δ]; rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_sub]
      rw [hMτ, Real.mul_rpow zero_le_two hτ_pos.le,
        show (c : ℝ) * ((2 : ℝ) ^ Q * τ ^ Q) * τ ^ (-γ) =
          (c : ℝ) * (2 : ℝ) ^ Q * (τ ^ Q * τ ^ (-γ)) by ring,
        ← Real.rpow_add hτ_pos, ← sub_eq_add_neg]; ring
    exact hmul.trans_eq halg
  refine ⟨τ, hτ_pos, hτ_lt, fun {z} hzE {R} hR hR_diam ↦ ?_⟩
  let t : Set X := E ∩ Metric.ball z (3 * R / 4)
  obtain ⟨u, hut, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t id (fun _ ↦ τ * R) (τ * R)
      (fun _ _ ↦ le_rfl) 4 (by norm_num)
  have hu_fin : u.Finite := by
    classical
    obtain ⟨G, hG_cov⟩ := (isCompact_closedBall z (3 * R / 4)).elim_finite_subcover
      (fun x : X ↦ Metric.ball x (τ * R / 2)) (fun _ ↦ Metric.isOpen_ball) fun x _ ↦
        mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (mul_pos hτ_pos hR))⟩
    have hmemG : ∀ y : u, ∃ g ∈ G, (y : X) ∈ Metric.ball g (τ * R / 2) := fun y ↦ by
      obtain ⟨g, hgG, hgy⟩ := mem_iUnion₂.mp (hG_cov (Metric.ball_subset_closedBall (hut y.2).2))
      exact ⟨g, hgG, hgy⟩
    choose g hgG hgy using hmemG; let f : u → G := fun y ↦ ⟨g y, hgG y⟩
    have hf_inj : Function.Injective f := fun y₁ y₂ hfeq ↦ by
      by_contra hne
      have hge : g y₁ = g y₂ := by simpa [f] using congrArg Subtype.val hfeq
      have hd : dist (y₁ : X) (y₂ : X) < τ * R := by
        have h1 := Metric.mem_ball.mp (hgy y₁); have h2 := Metric.mem_ball.mp (hgy y₂)
        rw [hge] at h1; linarith [dist_triangle_right (y₁ : X) (y₂ : X) (g y₂)]
      exact Set.disjoint_left.mp (hu_disj y₁.2 y₂.2 (Subtype.coe_injective.ne hne))
        (Metric.mem_ball_self (mul_pos hτ_pos hR)) (Metric.mem_ball.mpr hd)
    have : Finite u := Finite.of_injective f hf_inj; exact Set.toFinite u
  let J : Finset X := hu_fin.toFinset; have hJ_coe : (J : Set X) = u := hu_fin.coe_toFinset
  refine ⟨J, fun y hy ↦ (hut (hJ_coe ▸ hy)).1, fun y hy w' hw' ↦ ?_, hJ_coe ▸ hu_disj, ?_⟩
  · have hyz : dist y z < 3 * R / 4 := Metric.mem_ball.mp (hut (hJ_coe ▸ hy)).2
    have hw'y : dist w' y < τ * R := Metric.mem_ball.mp hw'
    exact Metric.mem_ball.mpr ((dist_triangle w' y z).trans_lt (by nlinarith))
  · have hcov_th : Metric.thickening (τ * R) E ∩ Metric.ball z (R / 2) ⊆
        ⋃ b ∈ J, Metric.ball b (4 * (τ * R)) := fun x ⟨hx_th, hx_b⟩ ↦ by
      obtain ⟨y, hyE, hxy⟩ := Metric.mem_thickening_iff.mp hx_th
      have hy_t : y ∈ t := ⟨hyE, Metric.mem_ball.mpr <| by
        have hxz : dist x z < R / 2 := Metric.mem_ball.mp hx_b
        have htri := dist_triangle y x z; rw [dist_comm y x] at htri; nlinarith⟩
      obtain ⟨b, hbu, hsub_b⟩ := hu_cov y hy_t
      exact mem_iUnion₂.mpr ⟨b, hu_fin.mem_toFinset.mpr hbu, hsub_b (Metric.mem_ball.mpr hxy)⟩
    have hassouad := hA.mul_rpow_measure_ball_le_of_lt_ediam hzE (mul_pos hτ_pos hR) (by nlinarith)
      ((ENNReal.ofReal_le_ofReal (half_le_self hR.le)).trans_lt hR_diam)
    rw [show (τ * R) / (R / 2) = 2 * τ by field_simp [hR.ne']] at hassouad
    have hball_R : μ (Metric.ball z R) ≤ (c_D : ℝ≥0∞) * μ (Metric.ball z (R / 2)) := by
      simpa [mul_div_cancel₀ R two_ne_zero] using hD.measure_ball_two_mul_le z (half_pos hR)
    have h4_le : μ (Metric.thickening (τ * R) E ∩ Metric.ball z (R / 2)) ≤
        (c_D : ℝ≥0∞) ^ 2 * ∑ y ∈ J, μ (Metric.ball y (τ * R)) :=
      ((measure_mono hcov_th).trans (measure_biUnion_finset_le J _)).trans <|
        (Finset.sum_le_sum fun y _ ↦ by
          simpa [show (4 : ℝ) * (τ * R) = (2 : ℝ) ^ 2 * (τ * R) by ring] using
            hD.measure_ball_two_pow_mul_le 2 y (mul_pos hτ_pos hR)).trans_eq
              (Finset.mul_sum _ _ _).symm
    have hstep1 : (c : ℝ≥0∞) * ENNReal.ofReal (2 * τ) ^ Q * μ (Metric.ball z R) ≤
        (c_D : ℝ≥0∞) ^ 3 * ∑ y ∈ J, μ (Metric.ball y (τ * R)) := calc
      (c : ℝ≥0∞) * ENNReal.ofReal (2 * τ) ^ Q * μ (Metric.ball z R)
        ≤ (c_D : ℝ≥0∞) * ((c : ℝ≥0∞) * ENNReal.ofReal (2 * τ) ^ Q * μ (Metric.ball z (R / 2))) := by
          grw [hball_R]; exact le_of_eq (by ring)
      _ ≤ (c_D : ℝ≥0∞) ^ 3 * ∑ y ∈ J, μ (Metric.ball y (τ * R)) :=
        (mul_le_mul_right (hassouad.trans h4_le) _).trans_eq (by ring)
    have hcD3_le : (c_D : ℝ≥0∞) ^ 3 ≤
        (c : ℝ≥0∞) * ENNReal.ofReal (2 * τ) ^ Q * ENNReal.ofReal (τ ^ (-γ)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.coe_pow,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa [NNReal.coe_pow] using hcoeff_real)
    have hrpow_split : ENNReal.ofReal ((τ * R) ^ (-γ)) =
        ENNReal.ofReal (τ ^ (-γ)) * ENNReal.ofReal (R ^ (-γ)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _), ← Real.mul_rpow hτ_pos.le hR.le]
    have hcD3_mul : (c_D : ℝ≥0∞) ^ 3 * (ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R)) ≤
        (c_D : ℝ≥0∞) ^ 3 * ∑ y ∈ J,
          ENNReal.ofReal ((τ * R) ^ (-γ)) * μ (Metric.ball y (τ * R)) := calc
      (c_D : ℝ≥0∞) ^ 3 * (ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R))
        ≤ ENNReal.ofReal (τ ^ (-γ)) * ENNReal.ofReal (R ^ (-γ)) *
            ((c : ℝ≥0∞) * ENNReal.ofReal (2 * τ) ^ Q * μ (Metric.ball z R)) :=
          (mul_le_mul_left hcD3_le _).trans_eq (by ring)
      _ ≤ (c_D : ℝ≥0∞) ^ 3 * ∑ y ∈ J,
            ENNReal.ofReal ((τ * R) ^ (-γ)) * μ (Metric.ball y (τ * R)) :=
        (mul_le_mul_right hstep1 _).trans_eq (by rw [← Finset.mul_sum, hrpow_split]; ring)
    exact (ENNReal.mul_le_mul_iff_right
      (pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD.pos.ne'))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp hcD3_mul

omit [CompleteSpace X] [OpensMeasurableSpace X] in
private def IsStoppedLeafFamily (μ : Measure X) (F : Finset (X × ℝ)) (γ τ : ℝ) (z : X) (R : ℝ)
    (A : Finset (X × ℝ)) : Prop :=
  (∀ a ∈ A, 0 < a.2 ∧ Metric.ball a.1 a.2 ⊆ Metric.ball z R) ∧
  (A : Set (X × ℝ)).PairwiseDisjoint (fun a ↦ Metric.ball a.1 a.2) ∧
  (∀ a ∈ A, ∃ p ∈ F, (Metric.ball a.1 a.2 ∩ Metric.ball p.1 p.2).Nonempty ∧
    τ * p.2 ≤ a.2 ∧ a.2 ≤ p.2) ∧
  ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R) ≤
    ∑ a ∈ A, ENNReal.ofReal (a.2 ^ (-γ)) * μ (Metric.ball a.1 a.2)

omit [CompleteSpace X] [OpensMeasurableSpace X] in
private lemma exists_stopped_leaves_of_subdivision {μ : Measure X} {E : Set X} {γ τ r r_min : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt1 : τ < 1) (hr : 0 < r) (hr_diam : ENNReal.ofReal r < Metric.ediam E)
    (hsubdiv : ∀ {z : X}, z ∈ E → ∀ {R : ℝ}, 0 < R → ENNReal.ofReal R < Metric.ediam E →
      ∃ J : Finset X, (∀ y ∈ J, y ∈ E) ∧ (∀ y ∈ J, Metric.ball y (τ * R) ⊆ Metric.ball z R) ∧
        (J : Set X).PairwiseDisjoint (fun y ↦ Metric.ball y (τ * R)) ∧
        ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R) ≤
          ∑ y ∈ J, ENNReal.ofReal ((τ * R) ^ (-γ)) * μ (Metric.ball y (τ * R)))
    {w : X} {F : Finset (X × ℝ)} (hF_cov : Metric.closedBall w r ∩ E ⊆ ⋃ p ∈ F, Metric.ball p.1 p.2)
    (hF_min : ∀ p ∈ F, r_min ≤ p.2) {N : ℕ} (hτN_le : τ ^ N * r ≤ r_min) :
    ∀ (n : ℕ), n ≤ N → ∀ {z : X}, z ∈ E → Metric.ball z (τ ^ (N - n) * r) ⊆ Metric.ball w r →
      (∀ p ∈ F, (Metric.ball z (τ ^ (N - n) * r) ∩ Metric.ball p.1 p.2).Nonempty →
        τ * p.2 ≤ τ ^ (N - n) * r) →
      ∃ A : Finset (X × ℝ), IsStoppedLeafFamily μ F γ τ z (τ ^ (N - n) * r) A := by
  classical
  let Stops : X → ℝ → Prop := fun z R ↦
    ∃ p ∈ F, (Metric.ball z R ∩ Metric.ball p.1 p.2).Nonempty ∧ R ≤ p.2
  have hleaf : ∀ (z : X) {R : ℝ}, 0 < R → Stops z R →
      (∀ p ∈ F, (Metric.ball z R ∩ Metric.ball p.1 p.2).Nonempty → τ * p.2 ≤ R) →
      ∃ A : Finset (X × ℝ), IsStoppedLeafFamily μ F γ τ z R A := by
    intro z R hR_pos ⟨p, hpF, hne, hRp⟩ hlow; refine ⟨{(z, R)}, ?_, by simp, ?_, by simp⟩
    · intro a ha; rcases Finset.mem_singleton.mp ha with rfl; exact ⟨hR_pos, Subset.rfl⟩
    · intro a ha; rcases Finset.mem_singleton.mp ha with rfl
      exact ⟨p, hpF, hne, hlow p hpF hne, hRp⟩
  intro n; induction n with
  | zero =>
    intro _ z hzE hsub_w hlow; rw [Nat.sub_zero]
    have hR_pos : 0 < τ ^ N * r := mul_pos (pow_pos hτ_pos N) hr
    obtain ⟨p, hpF, hzp⟩ := mem_iUnion₂.mp
      (hF_cov ⟨Metric.ball_subset_closedBall (hsub_w (Metric.mem_ball_self hR_pos)), hzE⟩)
    exact hleaf z hR_pos ⟨p, hpF, ⟨z, Metric.mem_ball_self hR_pos, hzp⟩,
      hτN_le.trans (hF_min p hpF)⟩ hlow
  | succ n ih =>
    intro hn z hzE hsub_w hlow
    let R : ℝ := τ ^ (N - (n + 1)) * r; have hR_pos : 0 < R := mul_pos (pow_pos hτ_pos _) hr
    by_cases hstop : Stops z R
    · exact hleaf z hR_pos hstop hlow
    · have hR_le_r : R ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hτ_pos.le hτ_lt1.le)
      obtain ⟨J, hJE, hJ_sub, hJ_disj, hJ_sum⟩ :=
        hsubdiv hzE hR_pos ((ENNReal.ofReal_le_ofReal hR_le_r).trans_lt hr_diam)
      have hscale_eq : τ ^ (N - n) * r = τ * R := by
        dsimp [R]; rw [show N - n = (N - (n + 1)) + 1 by omega, pow_succ', mul_assoc]
      have hchild : ∀ y : J, ∃ Ay, IsStoppedLeafFamily μ F γ τ y.1 (τ * R) Ay := fun y ↦ by
        have hy_sub_z : Metric.ball y.1 (τ * R) ⊆ Metric.ball z R := hJ_sub y.1 y.2
        have hy_low : ∀ p ∈ F, (Metric.ball y.1 (τ * R) ∩ Metric.ball p.1 p.2).Nonempty →
            τ * p.2 ≤ τ * R := fun p hpF hne_y ↦
          mul_le_mul_of_nonneg_left
            (not_le.mp fun hRp ↦ hstop ⟨p, hpF, hne_y.mono (inter_subset_inter_left _ hy_sub_z),
              hRp⟩).le hτ_pos.le
        simpa [hscale_eq] using ih (by omega) (hJE y.1 y.2)
          (hscale_eq ▸ hy_sub_z.trans hsub_w) (hscale_eq.symm ▸ hy_low)
      choose Ay hAy using hchild
      let A : Finset (X × ℝ) := J.attach.biUnion Ay
      have hAy_fdisj : (J.attach : Set {y // y ∈ J}).PairwiseDisjoint Ay := fun y₁ _ y₂ _ hy12 ↦
        Finset.disjoint_left.mpr fun a ha1 ha2 ↦
          Set.disjoint_left.mp (hJ_disj y₁.2 y₂.2 (Subtype.coe_injective.ne hy12))
            (((hAy y₁).1 a ha1).2 (Metric.mem_ball_self ((hAy y₁).1 a ha1).1))
            (((hAy y₂).1 a ha2).2 (Metric.mem_ball_self ((hAy y₂).1 a ha2).1))
      refine ⟨A, ?_, ?_, ?_, ?_⟩
      · intro a ha; obtain ⟨y, -, hay⟩ := Finset.mem_biUnion.mp ha
        exact ⟨((hAy y).1 a hay).1, ((hAy y).1 a hay).2.trans (hJ_sub y.1 y.2)⟩
      · intro a₁ ha₁ a₂ ha₂ hne12
        obtain ⟨y₁, -, hay₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha₁)
        obtain ⟨y₂, -, hay₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha₂)
        by_cases hy12 : y₁ = y₂
        · subst hy12; exact (hAy y₁).2.1 hay₁ hay₂ hne12
        · exact (hJ_disj y₁.2 y₂.2 (Subtype.coe_injective.ne hy12)).mono
            ((hAy y₁).1 a₁ hay₁).2 ((hAy y₂).1 a₂ hay₂).2
      · intro a ha; obtain ⟨y, -, hay⟩ := Finset.mem_biUnion.mp ha; exact (hAy y).2.2.1 a hay
      · calc ENNReal.ofReal (R ^ (-γ)) * μ (Metric.ball z R)
          ≤ ∑ y ∈ J.attach, ENNReal.ofReal ((τ * R) ^ (-γ)) * μ (Metric.ball y.1 (τ * R)) :=
            hJ_sum.trans_eq (Finset.sum_attach J _).symm
        _ ≤ ∑ a ∈ A, ENNReal.ofReal (a.2 ^ (-γ)) * μ (Metric.ball a.1 a.2) :=
          (Finset.sum_le_sum fun y _ ↦ (hAy y).2.2.2).trans_eq (Finset.sum_biUnion hAy_fdisj).symm

/-- Uniform Hausdorff content lower bound from upper Assouad codimension: in a complete space with
measurable open sets and `IsOpenBallDoublingWith c_D μ`, if `E` is closed and
`upperAssouadCodim μ E < ENNReal.ofReal γ`, there exists `C : ℝ≥0` (`0 < C`, independent of `w`
and `r`) such that for every `w ∈ E` and `0 < r` with `ENNReal.ofReal r < Metric.ediam E`,
`ENNReal.ofReal (r ^ (-γ)) * μ (ball w r) ≤
  C * hausdorffContentCodim μ γ r (closedBall w r ∩ E)`. -/
theorem IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {E : Set X} (hE : IsClosed E)
    {γ : ℝ} (hcodim : upperAssouadCodim μ E < ENNReal.ofReal γ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (r ^ (-γ)) * μ (Metric.ball w r) ≤
        (C : ℝ≥0∞) * hausdorffContentCodim μ γ r (Metric.closedBall w r ∩ E) := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : ProperSpace X := IsOpenBallDoubling.toProperSpace μ
  have hγ : 0 < γ := ENNReal.ofReal_pos.mp (zero_le.trans_lt hcodim)
  obtain ⟨Q, _, hQγ, c, hA⟩ := exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt_ofReal hcodim
  obtain ⟨τ, hτ_pos, hτ_lt8, hsubdiv⟩ := exists_tau_single_scale_subdivision hD hA hQγ
  have hτ_lt1 : τ < 1 := hτ_lt8.trans (by norm_num)
  let tCoeff : ℝ≥0 := Real.toNNReal (τ ^ (-γ)); let C : ℝ≥0 := tCoeff * c_D ^ 2
  have hC_pos : 0 < C := mul_pos (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hτ_pos _))
    (pow_pos hD.pos 2)
  have hC_coe : (C : ℝ≥0∞) = (tCoeff : ℝ≥0∞) * (c_D : ℝ≥0∞) ^ 2 := by
    change ((tCoeff * c_D ^ 2 : ℝ≥0) : ℝ≥0∞) = _; rw [ENNReal.coe_mul, ENNReal.coe_pow]
  refine ⟨C, hC_pos, fun w hwE {r} hr hr_diam ↦ ?_⟩
  rw [hausdorffContentCodim_eq_iInf_finset_of_isCompact ((isCompact_closedBall w r).inter_right hE)]
  refine le_coe_mul_of_inv_mul_le hC_pos <| le_iInf₂ fun F hF_rad ↦ le_iInf fun hF_cov ↦ ?_
  classical
  obtain ⟨p₀, hp₀F, -⟩ := mem_iUnion₂.mp (hF_cov ⟨Metric.mem_closedBall_self hr.le, hwE⟩)
  have hF_ne : F.Nonempty := ⟨p₀, hp₀F⟩; let r_min : ℝ := F.inf' hF_ne Prod.snd
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hF_ne).mpr fun p hp ↦ (hF_rad p hp).1
  obtain ⟨N, hN_gt⟩ := pow_unbounded_of_one_lt (r / r_min) ((one_lt_inv₀ hτ_pos).mpr hτ_lt1)
  have hτN_le : τ ^ N * r ≤ r_min := by
    rw [inv_pow] at hN_gt
    have hmul := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr_min_pos).mp hN_gt).le
      (pow_nonneg hτ_pos.le N)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hτ_pos.ne'), one_mul] at hmul
  have hroot_low : ∀ p ∈ F, (Metric.ball w (τ ^ (N - N) * r) ∩ Metric.ball p.1 p.2).Nonempty →
      τ * p.2 ≤ τ ^ (N - N) * r := fun p hpF _ ↦ by
    rw [Nat.sub_self, pow_zero, one_mul]
    exact (mul_le_mul hτ_lt1.le (hF_rad p hpF).2 (hF_rad p hpF).1.le zero_le_one).trans_eq
      (one_mul r)
  obtain ⟨A, hA_sub, hA_disj, hA_wit, hA_sum⟩ :=
    exists_stopped_leaves_of_subdivision hτ_pos hτ_lt1 hr hr_diam hsubdiv hF_cov
      (fun _ hp ↦ Finset.inf'_le Prod.snd hp) hτN_le N le_rfl hwE (by simp) hroot_low
  rw [Nat.sub_self, pow_zero, one_mul] at hA_sum
  choose φ hφF hφ_inter hφ_low hφ_up using fun a : A ↦ hA_wit a.1 a.2
  let ψ : X × ℝ → X × ℝ := fun a ↦ if ha : a ∈ A then φ ⟨a, ha⟩ else p₀
  have hψ_maps : ∀ a ∈ A, ψ a ∈ F := fun a ha ↦ by simp [ψ, ha, hφF ⟨a, ha⟩]
  have hfiber_bound : ∀ p ∈ F,
      (∑ a ∈ A with ψ a = p, ENNReal.ofReal (a.2 ^ (-γ)) * μ (Metric.ball a.1 a.2)) ≤
        (C : ℝ≥0∞) * (μ (Metric.ball p.1 p.2) * ENNReal.ofReal (p.2 ^ (-γ))) := by
    intro p hpF; let Ap : Finset (X × ℝ) := {a ∈ A | ψ a = p}
    have hAp_disj : (Ap : Set (X × ℝ)).PairwiseDisjoint (fun a ↦ Metric.ball a.1 a.2) :=
      hA_disj.subset fun a ha ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hAp_ball : (⋃ a ∈ Ap, Metric.ball a.1 a.2) ⊆
        Metric.ball p.1 ((2 : ℝ) ^ 2 * p.2) := fun v hv ↦ by
      obtain ⟨a, haAp, hva⟩ := mem_iUnion₂.mp hv; obtain ⟨haA, hψa⟩ := Finset.mem_filter.mp haAp
      have hφa : φ ⟨a, haA⟩ = p := by simpa [ψ, haA] using hψa
      obtain ⟨u, hua, hup⟩ := hφ_inter ⟨a, haA⟩; have ha_le_p : a.2 ≤ p.2 := hφa ▸ hφ_up ⟨a, haA⟩
      have hua' : dist a.1 u < a.2 := by simpa [dist_comm] using Metric.mem_ball.mp hua
      have hup' : dist u p.1 < p.2 := Metric.mem_ball.mp (hφa ▸ hup)
      have hva' : dist v a.1 < a.2 := Metric.mem_ball.mp hva
      have hp_pos : 0 < p.2 := (hF_rad p hpF).1; have h4 : (2 : ℝ) ^ 2 * p.2 = 4 * p.2 := by ring
      exact Metric.mem_ball.mpr (by linarith [dist_triangle v a.1 u, dist_triangle v u p.1])
    have hAp_rpow : ∀ a ∈ Ap, ENNReal.ofReal (a.2 ^ (-γ)) ≤
        (tCoeff : ℝ≥0∞) * ENNReal.ofReal (p.2 ^ (-γ)) := fun a haAp ↦ by
      obtain ⟨haA, hψa⟩ := Finset.mem_filter.mp haAp
      have hφa : φ ⟨a, haA⟩ = p := by simpa [ψ, haA] using hψa
      exact ofReal_rpow_neg_le_mul (hA_sub a haA).1 (hF_rad p hpF).1 hτ_pos hγ.le
        (hφa ▸ hφ_low ⟨a, haA⟩)
    have hAp_meas : ∑ a ∈ Ap, μ (Metric.ball a.1 a.2) ≤
        (c_D : ℝ≥0∞) ^ 2 * μ (Metric.ball p.1 p.2) :=
      (measure_biUnion_finset hAp_disj fun _ _ ↦ measurableSet_ball).symm.le.trans <|
        (measure_mono hAp_ball).trans (hD.measure_ball_two_pow_mul_le 2 p.1 (hF_rad p hpF).1)
    exact ((Finset.sum_le_sum fun a ha ↦ by have hrp := hAp_rpow a ha; gcongr).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_right hAp_meas _).trans_eq (by rw [hC_coe]; ring))
  have htot := (hA_sum.trans_eq (Finset.sum_fiberwise_of_maps_to hψ_maps _).symm).trans
    ((Finset.sum_le_sum hfiber_bound).trans_eq (Finset.mul_sum _ _ _).symm)
  exact (mul_le_mul_right htot _).trans_eq (inv_coe_mul_coe_mul hC_pos _)
/-- Typeclass form of
`IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim`. -/
theorem exists_rpow_mul_measure_ball_le_hausdorffContentCodim (μ : Measure X)
    [IsOpenBallDoubling μ] {E : Set X} (hE : IsClosed E) {γ : ℝ}
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal γ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (r ^ (-γ)) * μ (Metric.ball w r) ≤
        (C : ℝ≥0∞) * hausdorffContentCodim μ γ r (Metric.closedBall w r ∩ E) :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ)
    |>.exists_rpow_mul_measure_ball_le_hausdorffContentCodim hE hcodim
/-- Chained lower bound at dilated scale `M * r` (`1 ≤ M`) under `IsOpenBallDoublingWith c_D μ`. -/
theorem IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {E : Set X} (hE : IsClosed E)
    {γ M : ℝ} (hcodim : upperAssouadCodim μ E < ENNReal.ofReal γ) (hM : 1 ≤ M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (r ^ (-γ)) * μ (Metric.ball w r) ≤
        (C : ℝ≥0∞) * hausdorffContentCodim μ γ (M * r) (Metric.closedBall w r ∩ E) := by
  have hγ : 0 < γ := ENNReal.ofReal_pos.mp (zero_le.trans_lt hcodim)
  obtain ⟨C₁, hC₁, hb₁⟩ := hD.exists_rpow_mul_measure_ball_le_hausdorffContentCodim hE hcodim
  obtain ⟨C₂, hC₂, hb₂⟩ := hD.exists_hausdorffContentCodim_scale_le hγ.le hM
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun w hw {r} hr hdiam ↦ ?_⟩
  exact ((hb₁ w hw hr hdiam).trans (mul_le_mul_right (hb₂ w hr inter_subset_left) _)).trans_eq
    (by rw [ENNReal.coe_mul, mul_assoc])
/-- Typeclass form of
`IsOpenBallDoublingWith.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul`. -/
theorem exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul (μ : Measure X)
    [IsOpenBallDoubling μ] {E : Set X} (hE : IsClosed E) {γ M : ℝ}
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal γ) (hM : 1 ≤ M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
      ENNReal.ofReal (r ^ (-γ)) * μ (Metric.ball w r) ≤
        (C : ℝ≥0∞) * hausdorffContentCodim μ γ (M * r) (Metric.closedBall w r ∩ E) :=
  (isOpenBallDoublingWith_openBallDoublingConstant μ)
    |>.exists_rpow_mul_measure_ball_le_hausdorffContentCodim_mul hE hcodim hM
end HausdorffContentLowerBound
end Papers.arxiv_2108_07209
end
