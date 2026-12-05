module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2108_03642.WellPosedness

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Convergence Rates under A Priori Parameter Choice and Morozov's Discrepancy Principle

This module proves the Bregman-distance convergence rates for the mixed Poisson-Gaussian
total-variation variational regularisation problem under standard Lean axioms:

1. **Quantitative non-asymptotic Bregman estimate** (`genBregmanDist_le_of_isVarRegMinimizer`):
   under the source condition `L* μ† ∈ ∂TV(u†)` and fidelity noise bound `Φ(f_bar, f) ≤ δ`,
   every minimiser `u_α` satisfies
   `D_TV^{L* μ†}(u_α, u†) ≤ δ / α + (‖μ†‖ / √C) √δ + (‖μ†‖² / (4 C)) α`,
   where `C = infConvCoercivityConst Ω`.
2. **A priori parameter choice rules** (`genBregmanDist_le_of_apriori_param`,
   `isBigO_genBregmanDist_apriori`): under mixed-noise bound `Φ(f_bar, f) ≤ σ_G² / 2 + γ` and
   two-sided linear scaling `c₁ (σ_G + √γ) ≤ α ≤ c₂ (σ_G + √γ)` (`0 < c₁`), the Bregman distance
   obeys the explicit bound `O(σ_G + √γ)`.
3. **Morozov's discrepancy principle** (`tvExtended_le_and_infConvFidelity_le_of_isVarRegMinimizer`,
   `discrepancySet_nonempty`, `discrepancyParam_pos`, `exists_pos_bddAbove_discrepancySet`,
   `discrepancySet_eq_Ioi_of_tvExtended_eq_zero`, `discrepancyParam_mem_and_infConvFidelity_eq`,
   `genBregmanDist_le_of_discrepancyParam`, `genBregmanDist_le_of_discrepancyParam_mixed_noise`,
   `exists_threshold_genBregmanDist_le_of_discrepancyParam`,
   `isBigO_genBregmanDist_discrepancy`): monotonicity of regularised solutions, nonemptiness and
   small-noise boundedness above of `discrepancySet` for non-constant `u†` (with sharpness for
   `TV(u†) = 0`), exact attainment `Φ(L u*, f) = τ δ` at `α* = discrepancyParam`, and
   `O(σ_G + √γ)` Bregman convergence rates under the discrepancy principle.

## Main declarations

* `Papers.arxiv_2108_03642.genBregmanDist_le_of_isVarRegMinimizer`: non-asymptotic Bregman
  error bound for variational regularisation minimisers.
* `Papers.arxiv_2108_03642.aprioriRateConst`,
  `Papers.arxiv_2108_03642.genBregmanDist_le_of_apriori_param`,
  `Papers.arxiv_2108_03642.isBigO_genBregmanDist_apriori`: explicit and asymptotic `O(σ_G + √γ)`
  Bregman convergence rates under two-sided linear a priori parameter choice rules.
* `Papers.arxiv_2108_03642.tvExtended_le_and_infConvFidelity_le_of_isVarRegMinimizer`,
  `Papers.arxiv_2108_03642.discrepancySet_nonempty`,
  `Papers.arxiv_2108_03642.discrepancyParam_pos`,
  `Papers.arxiv_2108_03642.exists_pos_bddAbove_discrepancySet`,
  `Papers.arxiv_2108_03642.discrepancySet_eq_Ioi_of_tvExtended_eq_zero`,
  `Papers.arxiv_2108_03642.discrepancyParam_mem_and_infConvFidelity_eq`: structural properties
  and exact discrepancy attainment for Morozov's discrepancy principle.
* `Papers.arxiv_2108_03642.discrepancyRateConst`,
  `Papers.arxiv_2108_03642.genBregmanDist_le_of_discrepancyParam`,
  `Papers.arxiv_2108_03642.genBregmanDist_le_of_discrepancyParam_mixed_noise`,
  `Papers.arxiv_2108_03642.exists_threshold_genBregmanDist_le_of_discrepancyParam`,
  `Papers.arxiv_2108_03642.isBigO_genBregmanDist_discrepancy`: non-asymptotic and asymptotic
  `O(σ_G + √γ)` Bregman convergence rates under Morozov's discrepancy principle.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.2 (``): ``, ``,
  a priori parameter choice convergence rate theorem, Morozov discrepancy principle
  ``, and discrepancy principle convergence rate theorem.

## Formalization Notes

* In `arXiv:2108.03642v1`, Section 3.2, the a priori parameter choice theorem states only the
  one-sided upper bound `α(σ_G, γ) = O(σ_G + √γ)`, which allows `α` to decay too rapidly for the
  `δ / α` term in the Bregman estimate to remain `O(σ_G + √γ)`; the sharp two-sided linear rule
  `c₁ (σ_G + √γ) ≤ α ≤ c₂ (σ_G + √γ)` (`0 < c₁`) is proved in
  `genBregmanDist_le_of_apriori_param` and `isBigO_genBregmanDist_apriori`.
* In `arXiv:2108.03642v1`, Section 3.2, the discrepancy principle theorem omits the non-constancy
  condition `0 < TV(u†)` required for `discrepancySet` to be bounded above at small noise levels
  (when `TV(u†) = 0`, `discrepancySet = Set.Ioi 0` by
  `discrepancySet_eq_Ioi_of_tvExtended_eq_zero`); boundedness above for `0 < TV(u†)` and the
  resulting discrepancy rate are proved in `exists_pos_bddAbove_discrepancySet`,
  `exists_threshold_genBregmanDist_le_of_discrepancyParam`, and
  `isBigO_genBregmanDist_discrepancy`.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace Asymptotics
open scoped ENNReal NNReal Topology

/-! ### Private Helpers for Extended-Real Objectives and Stability of Minimisers -/

private lemma varRegObjective_nonneg_of_pos {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 ≤ α)
    (u : LpSpace Ω p) :
    0 ≤ varRegObjective Ω p L f α u := by
  by_cases hmem : u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u
  · rw [varRegObjective_of_mem hmem.1 hmem.2]
    exact add_nonneg (infConvFidelity_nonneg Ω (L u) f)
      (EReal.coe_nonneg.mpr (mul_nonneg hα ENNReal.toReal_nonneg))
  · rw [varRegObjective_of_not_mem hmem]; exact le_top

private lemma varRegObjective_ne_bot_of_nonneg {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 ≤ α)
    (u : LpSpace Ω p) :
    varRegObjective Ω p L f α u ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (varRegObjective_nonneg_of_pos L f hα u))

private lemma varRegObjective_eq_fid_add_mul_tv {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) {α : ℝ} (hα : 0 < α)
    {u : LpSpace Ω p} (hu : u ∈ lpNonnegCone Ω p) :
    varRegObjective Ω p L f α u =
      infConvFidelity Ω (L u) f + (α : EReal) * tvExtended Ω p u := by
  by_cases hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · rw [varRegObjective_of_mem hu hbv, tvExtended_of_memBV hbv]
    have hfin : TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) ≠ ∞ :=
      hbv.totalVariationOn_lt_top.ne
    have hcoe : (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toEReal =
        (((TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal : ℝ) : EReal) := by
      have h1 : (ENNReal.ofReal
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal).toEReal =
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toEReal := by
        rw [ENNReal.ofReal_toReal hfin]
      rw [← h1, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hcoe, ← EReal.coe_mul]
  · rw [varRegObjective_of_not_mem fun h ↦ hbv h.2, tvExtended_of_not_memBV hbv,
      EReal.coe_mul_top_of_pos hα, EReal.add_top_of_ne_bot (infConvFidelity_ne_bot Ω (L u) f)]

private lemma memBV_of_tvExtended_ne_top {Ω : Opens Space3} {p : ℝ≥0∞} {u : LpSpace Ω p}
    (htop : tvExtended Ω p u ≠ ⊤) :
    TauCeti.MemBV volume Ω (u : Space3 → ℝ) := by
  by_contra hnot
  exact htop (tvExtended_of_not_memBV hnot)

private lemma tvExtended_ne_top_of_varRegObjective_ne_top' {Ω : Opens Space3} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} (h : varRegObjective Ω p L f α u ≠ ⊤) :
    tvExtended Ω p u ≠ ⊤ := by
  obtain ⟨_, hbv, _, _⟩ := apply_mem_l1ProbSimplex_of_varRegObjective_ne_top h
  rw [tvExtended_of_memBV hbv]
  exact EReal.coe_ennreal_eq_top_iff.not.mpr hbv.totalVariationOn_lt_top.ne

private lemma varRegObjective_ne_top_of_ne_top {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} {u : LpSpace Ω p}
    (hu_cone : u ∈ lpNonnegCone Ω p) (htv : tvExtended Ω p u ≠ ⊤)
    (hfid : infConvFidelity Ω (L u) f ≠ ⊤) :
    varRegObjective Ω p L f α u ≠ ⊤ := by
  rw [varRegObjective_of_mem hu_cone (memBV_of_tvExtended_ne_top htv)]
  exact EReal.add_ne_top hfid (EReal.coe_ne_top _)

private lemma toReal_varRegObjective_eq {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} (hα : 0 < α)
    {u : LpSpace Ω p} (hobj : varRegObjective Ω p L f α u ≠ ⊤) :
    (varRegObjective Ω p L f α u).toReal =
      (infConvFidelity Ω (L u) f).toReal + α * (tvExtended Ω p u).toReal := by
  obtain ⟨hu_cone, _, hfid_top, _⟩ := apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hobj
  have htv_top := tvExtended_ne_top_of_varRegObjective_ne_top' hobj
  have h := varRegObjective_eq_fid_add_mul_tv L f hα hu_cone
  rw [← EReal.coe_toReal hobj (varRegObjective_ne_bot_of_nonneg L f hα.le u),
    ← EReal.coe_toReal hfid_top (infConvFidelity_ne_bot Ω (L u) f),
    ← EReal.coe_toReal htv_top (tvExtended_ne_bot Ω p u),
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  exact h

private lemma fid_add_mul_tv_le_of_min {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} (hα : 0 < α)
    {u u₀ : LpSpace Ω p} (hmin : IsVarRegMinimizer Ω p L f α u)
    (hu₀_cone : u₀ ∈ lpNonnegCone Ω p) (hu₀_tv : tvExtended Ω p u₀ ≠ ⊤)
    (hu₀_fid : infConvFidelity Ω (L u₀) f ≠ ⊤) :
    (infConvFidelity Ω (L u) f).toReal + α * (tvExtended Ω p u).toReal ≤
      (infConvFidelity Ω (L u₀) f).toReal + α * (tvExtended Ω p u₀).toReal := by
  rcases isVarRegMinimizer_iff.mp hmin with ⟨_, hu_obj_top, hu_min⟩
  have hu₀_obj_top : varRegObjective Ω p L f α u₀ ≠ ⊤ :=
    varRegObjective_ne_top_of_ne_top hu₀_cone hu₀_tv hu₀_fid
  have hopt := hu_min u₀ hu₀_cone
  rw [← EReal.coe_toReal hu_obj_top (varRegObjective_ne_bot_of_nonneg L f hα.le u),
    ← EReal.coe_toReal hu₀_obj_top (varRegObjective_ne_bot_of_nonneg L f hα.le u₀),
    EReal.coe_le_coe_iff, toReal_varRegObjective_eq hα hu_obj_top,
    toReal_varRegObjective_eq hα hu₀_obj_top] at hopt
  exact hopt

private lemma infConvFidelity_le_of_min {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α α_hi : ℝ}
    (hα : 0 < α) (hα_hi : α ≤ α_hi) {u u₀ : LpSpace Ω p}
    (hmin : IsVarRegMinimizer Ω p L f α u) (hu₀_cone : u₀ ∈ lpNonnegCone Ω p)
    (hu₀_tv : tvExtended Ω p u₀ ≠ ⊤) (hu₀_fid : infConvFidelity Ω (L u₀) f ≠ ⊤) :
    infConvFidelity Ω (L u) f ≤
      (((infConvFidelity Ω (L u₀) f).toReal + α_hi * (tvExtended Ω p u₀).toReal : ℝ) : EReal) := by
  have hopt := fid_add_mul_tv_le_of_min hα hmin hu₀_cone hu₀_tv hu₀_fid
  have hu_fid_top : infConvFidelity Ω (L u) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top
      (isVarRegMinimizer_iff.mp hmin).2.1).2.2.1
  rw [← EReal.coe_toReal hu_fid_top (infConvFidelity_ne_bot Ω (L u) f), EReal.coe_le_coe_iff]
  have htu : 0 ≤ (tvExtended Ω p u).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u)
  have ht0 : 0 ≤ (tvExtended Ω p u₀).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u₀)
  nlinarith

private lemma tvExtended_le_div_of_min {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α α_lo α_hi : ℝ}
    (hα_lo_pos : 0 < α_lo) (hα_lo : α_lo ≤ α) (hα_hi : α ≤ α_hi)
    {u u₀ : LpSpace Ω p} (hmin : IsVarRegMinimizer Ω p L f α u)
    (hu₀_cone : u₀ ∈ lpNonnegCone Ω p) (hu₀_tv : tvExtended Ω p u₀ ≠ ⊤)
    (hu₀_fid : infConvFidelity Ω (L u₀) f ≠ ⊤) :
    tvExtended Ω p u ≤
      ((((infConvFidelity Ω (L u₀) f).toReal +
        α_hi * (tvExtended Ω p u₀).toReal) / α_lo : ℝ) : EReal) := by
  have hα : 0 < α := hα_lo_pos.trans_le hα_lo
  have hopt := fid_add_mul_tv_le_of_min hα hmin hu₀_cone hu₀_tv hu₀_fid
  have hu_tv_top : tvExtended Ω p u ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' (isVarRegMinimizer_iff.mp hmin).2.1
  rw [← EReal.coe_toReal hu_tv_top (tvExtended_ne_bot Ω p u), EReal.coe_le_coe_iff]
  have hfu : 0 ≤ (infConvFidelity Ω (L u) f).toReal :=
    EReal.toReal_nonneg (infConvFidelity_nonneg Ω (L u) f)
  have htu : 0 ≤ (tvExtended Ω p u).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u)
  have ht0 : 0 ≤ (tvExtended Ω p u₀).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u₀)
  exact (le_div_iff₀' hα_lo_pos).mpr (by nlinarith)

private lemma norm_sub_l2ToL1_le_sqrt_div {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    (f : LpSpace Ω 2) (g : LpSpace Ω 1) {b : ℝ} (hb : 0 ≤ b)
    (hle : infConvFidelity Ω g f ≤ (b : EReal)) :
    ‖g - l2ToL1 Ω f‖ ≤ Real.sqrt b / Real.sqrt (infConvCoercivityConst Ω) := by
  have hC_pos : 0 < infConvCoercivityConst Ω := infConvCoercivityConst_pos hvol_pos hvol_fin
  have hcoerc : ((infConvCoercivityConst Ω * ‖g - l2ToL1 Ω f‖ ^ 2 : ℝ) : EReal) ≤ (b : EReal) :=
    (coercive_infConvFidelity hvol_pos hvol_fin f g).trans hle
  rw [EReal.coe_le_coe_iff] at hcoerc
  have hsq : ‖g - l2ToL1 Ω f‖ ^ 2 ≤ b / infConvCoercivityConst Ω :=
    (le_div_iff₀' hC_pos).mpr hcoerc
  calc ‖g - l2ToL1 Ω f‖ ≤ Real.sqrt (b / infConvCoercivityConst Ω) := Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt b / Real.sqrt (infConvCoercivityConst Ω) := Real.sqrt_div hb _

private lemma norm_le_of_fid_and_tv {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {C_coerc B M : ℝ}
    (hC_nn : 0 ≤ C_coerc)
    (hcoerc : ∀ u : LpSpace Ω p,
      tvExtended Ω p u ≠ ⊤ → ‖u‖ ≤ C_coerc * (‖L u‖ + (tvExtended Ω p u).toReal))
    {u : LpSpace Ω p} (hB : 0 ≤ B)
    (hfid : infConvFidelity Ω (L u) f ≤ (B : EReal))
    (htv : tvExtended Ω p u ≤ (M : EReal)) :
    ‖u‖ ≤ C_coerc * (Real.sqrt B / Real.sqrt (infConvCoercivityConst Ω) + ‖l2ToL1 Ω f‖ + M) := by
  have hdiff := norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f (L u) hB hfid
  have hLu : ‖L u‖ ≤ Real.sqrt B / Real.sqrt (infConvCoercivityConst Ω) + ‖l2ToL1 Ω f‖ := by
    calc ‖L u‖ = ‖(L u - l2ToL1 Ω f) + l2ToL1 Ω f‖ := by abel_nf
      _ ≤ ‖L u - l2ToL1 Ω f‖ + ‖l2ToL1 Ω f‖ := norm_add_le _ _
      _ ≤ Real.sqrt B / Real.sqrt (infConvCoercivityConst Ω) + ‖l2ToL1 Ω f‖ :=
          add_le_add hdiff le_rfl
  have htv_top : tvExtended Ω p u ≠ ⊤ := (htv.trans_lt (EReal.coe_lt_top M)).ne
  have htv_tr : (tvExtended Ω p u).toReal ≤ M := by
    rwa [← EReal.coe_toReal htv_top (tvExtended_ne_bot Ω p u), EReal.coe_le_coe_iff] at htv
  exact (hcoerc u htv_top).trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn)

private lemma sqrt_mixed_noise_le {σ_G γ : ℝ} (hσ : 0 ≤ σ_G) (hγ : 0 ≤ γ) :
    Real.sqrt (σ_G ^ 2 / 2 + γ) ≤ σ_G + Real.sqrt γ := by
  have hsq : σ_G ^ 2 / 2 + γ ≤ (σ_G + Real.sqrt γ) ^ 2 := by
    have h1 : (σ_G + Real.sqrt γ) ^ 2 = σ_G ^ 2 + 2 * σ_G * Real.sqrt γ + γ := by
      rw [add_sq, Real.sq_sqrt hγ]
    nlinarith [sq_nonneg σ_G, Real.sqrt_nonneg γ]
  calc Real.sqrt (σ_G ^ 2 / 2 + γ) ≤ Real.sqrt ((σ_G + Real.sqrt γ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = σ_G + Real.sqrt γ := Real.sqrt_sq (add_nonneg hσ (Real.sqrt_nonneg γ))

private lemma norm_toReal_genBregmanDist_le {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {u u_dag : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    {C η : ℝ} (hη : 0 ≤ η) (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hle : genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u u_dag ≤
      ((C * η : ℝ) : EReal)) :
    ‖(genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u u_dag).toReal‖ ≤
      C * ‖η‖ := by
  have hnn : 0 ≤ genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u u_dag :=
    genBregmanDist_nonneg_of_mem_subdifferential (satisfiesSourceCondition_iff.mp hsc)
  have hne_top : genBregmanDist (tvExtended Ω p)
      (adjointL1Linfty Ω p L μ_dag) u u_dag ≠ ⊤ :=
    (hle.trans_lt (EReal.coe_lt_top _)).ne
  have hne_bot : genBregmanDist (tvExtended Ω p)
      (adjointL1Linfty Ω p L μ_dag) u u_dag ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  rw [Real.norm_of_nonneg (EReal.toReal_nonneg hnn), Real.norm_of_nonneg hη]
  exact hle

/-- Stability of variational regularisation minimisers along convergent parameter and primal
sequences. -/
private lemma isVarRegMinimizer_of_tendsto {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2}
    {α_seq : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hα_pos : ∀ k, 0 < α_seq k)
    (hα_lim : Tendsto α_seq atTop (𝓝 α))
    {u_seq : ℕ → LpSpace Ω p} {u : LpSpace Ω p} (hu_lim : Tendsto u_seq atTop (𝓝 u))
    (hmin : ∀ k, IsVarRegMinimizer Ω p L f (α_seq k) (u_seq k))
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p,
      tvExtended Ω p u₀ ≠ ⊤ ∧ infConvFidelity Ω (L u₀) f ≠ ⊤) :
    IsVarRegMinimizer Ω p L f α u := by
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  have hu_cone : u ∈ lpNonnegCone Ω p :=
    (isClosed_lpNonnegCone Ω p).mem_of_tendsto hu_lim
      (Eventually.of_forall fun k ↦ (isVarRegMinimizer_iff.mp (hmin k)).1)
  have hlsc_fid : LowerSemicontinuous (fun w : LpSpace Ω p ↦ infConvFidelity Ω (L w) f) :=
    (lowerSemicontinuous_infConvFidelity_left hvol_fin f).comp L.continuous
  have hlsc_tv : LowerSemicontinuous (tvExtended Ω p) := lowerSemicontinuous_tvExtended hbdd p
  obtain ⟨u₀, hu₀_cone, hu₀_tv, hu₀_fid⟩ := hfeas
  have hα_band : ∀ᶠ k in atTop, α / 2 ≤ α_seq k ∧ α_seq k ≤ 2 * α :=
    (hα_lim.eventually (Ici_mem_nhds (by linarith : α / 2 < α))).and
      (hα_lim.eventually (Iic_mem_nhds (by linarith : α < 2 * α)))
  let B : ℝ := (infConvFidelity Ω (L u₀) f).toReal + 2 * α * (tvExtended Ω p u₀).toReal
  have hfid_u_top : infConvFidelity Ω (L u) f ≠ ⊤ := by
    have hcl := hlsc_fid.isClosed_preimage (B : EReal)
    have hev : ∀ᶠ k in atTop,
        u_seq k ∈ (fun w ↦ infConvFidelity Ω (L w) f) ⁻¹' Iic (B : EReal) := by
      filter_upwards [hα_band] with k ⟨_, hk_hi⟩
      exact infConvFidelity_le_of_min (hα_pos k) hk_hi (hmin k) hu₀_cone hu₀_tv hu₀_fid
    exact ((hcl.mem_of_tendsto hu_lim hev).trans_lt (EReal.coe_lt_top B)).ne
  have htv_u_top : tvExtended Ω p u ≠ ⊤ := by
    have hcl := hlsc_tv.isClosed_preimage ((B / (α / 2) : ℝ) : EReal)
    have hev : ∀ᶠ k in atTop, u_seq k ∈ tvExtended Ω p ⁻¹' Iic ((B / (α / 2) : ℝ) : EReal) := by
      filter_upwards [hα_band] with k ⟨hk_lo, hk_hi⟩
      exact tvExtended_le_div_of_min (by linarith) hk_lo hk_hi (hmin k) hu₀_cone hu₀_tv hu₀_fid
    exact ((hcl.mem_of_tendsto hu_lim hev).trans_lt (EReal.coe_lt_top _)).ne
  have hu_obj_top : varRegObjective Ω p L f α u ≠ ⊤ :=
    varRegObjective_ne_top_of_ne_top hu_cone htv_u_top hfid_u_top
  refine isVarRegMinimizer_iff.mpr ⟨hu_cone, hu_obj_top, fun u' hu' ↦ ?_⟩
  by_cases hu'_top : varRegObjective Ω p L f α u' = ⊤
  · rw [hu'_top]; exact le_top
  obtain ⟨_, _, hfid'_top, _⟩ := apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu'_top
  have htv'_top := tvExtended_ne_top_of_varRegObjective_ne_top' hu'_top
  rw [← EReal.coe_toReal hu_obj_top (varRegObjective_ne_bot_of_nonneg L f hα.le u),
    ← EReal.coe_toReal hu'_top (varRegObjective_ne_bot_of_nonneg L f hα.le u'),
    EReal.coe_le_coe_iff, toReal_varRegObjective_eq hα hu_obj_top,
    toReal_varRegObjective_eq hα hu'_top]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let a : ℝ := (infConvFidelity Ω (L u) f).toReal - ε / 3
  let b : ℝ := (tvExtended Ω p u).toReal - ε / (6 * α)
  let M : ℝ := (tvExtended Ω p u).toReal + (tvExtended Ω p u').toReal + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ (tvExtended Ω p u).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u)
    have h2 : 0 ≤ (tvExtended Ω p u').toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u')
    dsimp [M]; linarith
  have hopen_fid : IsOpen ((fun w ↦ infConvFidelity Ω (L w) f) ⁻¹' Ioi (a : EReal)) :=
    hlsc_fid.isOpen_preimage (a : EReal)
  have hu_fid : u ∈ (fun w ↦ infConvFidelity Ω (L w) f) ⁻¹' Ioi (a : EReal) := by
    change (a : EReal) < infConvFidelity Ω (L u) f
    rw [← EReal.coe_toReal hfid_u_top (infConvFidelity_ne_bot Ω (L u) f), EReal.coe_lt_coe_iff]
    dsimp [a]; linarith
  have hopen_tv : IsOpen (tvExtended Ω p ⁻¹' Ioi (b : EReal)) :=
    hlsc_tv.isOpen_preimage (b : EReal)
  have hu_tv : u ∈ tvExtended Ω p ⁻¹' Ioi (b : EReal) := by
    change (b : EReal) < tvExtended Ω p u
    rw [← EReal.coe_toReal htv_u_top (tvExtended_ne_bot Ω p u), EReal.coe_lt_coe_iff]
    have hstep : 0 < ε / (6 * α) := by positivity
    dsimp [b]; linarith
  have hα_close : ∀ᶠ k in atTop, |α_seq k - α| < ε / (3 * M) := by
    have h := (Metric.tendsto_atTop.mp hα_lim) (ε / (3 * M)) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr h] with k hk
    simpa [Real.dist_eq] using hk
  obtain ⟨k, hfk, htk, hαk⟩ := ((hu_lim.eventually (hopen_fid.mem_nhds hu_fid)).and
    ((hu_lim.eventually (hopen_tv.mem_nhds hu_tv)).and hα_close)).exists
  have hk_obj_top : varRegObjective Ω p L f (α_seq k) (u_seq k) ≠ ⊤ :=
    (isVarRegMinimizer_iff.mp (hmin k)).2.1
  have hk_fid_top : infConvFidelity Ω (L (u_seq k)) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hk_obj_top).2.2.1
  have hk_tv_top : tvExtended Ω p (u_seq k) ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hk_obj_top
  change (a : EReal) < infConvFidelity Ω (L (u_seq k)) f at hfk
  change (b : EReal) < tvExtended Ω p (u_seq k) at htk
  rw [← EReal.coe_toReal hk_fid_top (infConvFidelity_ne_bot Ω (L (u_seq k)) f),
    EReal.coe_lt_coe_iff] at hfk
  rw [← EReal.coe_toReal hk_tv_top (tvExtended_ne_bot Ω p (u_seq k)),
    EReal.coe_lt_coe_iff] at htk
  have hopt_k := fid_add_mul_tv_le_of_min (hα_pos k) (hmin k) hu' htv'_top hfid'_top
  let b0 : ℝ := max b 0
  have hb0_nn : 0 ≤ b0 := le_max_right b 0
  have hb0_le_u : b0 ≤ (tvExtended Ω p u).toReal := by
    have hstep : 0 < ε / (6 * α) := by positivity
    exact max_le (by dsimp [b]; linarith) (EReal.toReal_nonneg (tvExtended_nonneg Ω p u))
  have hb0_le_k : b0 ≤ (tvExtended Ω p (u_seq k)).toReal :=
    max_le htk.le (EReal.toReal_nonneg (tvExtended_nonneg Ω p (u_seq k)))
  have hdiff_tv : α * (tvExtended Ω p u).toReal - α_seq k * (tvExtended Ω p (u_seq k)).toReal ≤
      |α_seq k - α| * (tvExtended Ω p u).toReal + ε / 6 := by
    have h1 : α_seq k * b0 ≤ α_seq k * (tvExtended Ω p (u_seq k)).toReal :=
      mul_le_mul_of_nonneg_left hb0_le_k (hα_pos k).le
    have h2 : (α - α_seq k) * b0 ≤ |α_seq k - α| * (tvExtended Ω p u).toReal := by
      have hα_abs : α - α_seq k ≤ |α_seq k - α| := by rw [abs_sub_comm]; exact le_abs_self _
      exact (mul_le_mul_of_nonneg_right hα_abs hb0_nn).trans
        (mul_le_mul_of_nonneg_left hb0_le_u (abs_nonneg _))
    have h3 : α * ((tvExtended Ω p u).toReal - b0) ≤ ε / 6 := by
      have hb_le : b ≤ b0 := le_max_left b 0
      have h4 : (tvExtended Ω p u).toReal - b0 ≤ ε / (6 * α) := by dsimp [b] at hb_le; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hα.le
      have h6 : α * (ε / (6 * α)) = ε / 6 := by field_simp [hα.ne']
      linarith
    linarith
  have hdiff_u' : (α_seq k - α) * (tvExtended Ω p u').toReal ≤
      |α_seq k - α| * (tvExtended Ω p u').toReal :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (EReal.toReal_nonneg (tvExtended_nonneg Ω p u'))
  have hM_mul : |α_seq k - α| * M < ε / 3 := by
    have h := mul_lt_mul_of_pos_right hαk hM_pos
    have h1 : ε / (3 * M) * M = ε / 3 := by field_simp [hM_pos.ne']
    linarith
  have hM_sum : |α_seq k - α| * ((tvExtended Ω p u).toReal + (tvExtended Ω p u').toReal) ≤
      |α_seq k - α| * M :=
    mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (abs_nonneg _)
  dsimp [a] at hfk
  linarith

/-! ### 1. Quantitative Non-Asymptotic Bregman Error Estimate -/

/-- Quantitative non-asymptotic Bregman convergence bound for any variational regularisation
minimiser `u_α` under the source condition `L* μ† ∈ ∂TV(u†)` and fidelity noise bound
`infConvFidelity Ω f_bar f ≤ δ`. -/
theorem genBregmanDist_le_of_isVarRegMinimizer {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1}
    {f_bar : LpSpace Ω 1} {f : LpSpace Ω 2} {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {u_dag u_α : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    (hdag_cone : u_dag ∈ lpNonnegCone Ω p) (hdag_L : L u_dag = f_bar)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hfid : infConvFidelity Ω f_bar f ≤ (δ : EReal))
    (hmin : IsVarRegMinimizer Ω p L f α u_α) :
    genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u_α u_dag ≤
      ((δ / α + (‖μ_dag‖ / Real.sqrt (infConvCoercivityConst Ω)) * Real.sqrt δ +
        (‖μ_dag‖ ^ 2 / (4 * infConvCoercivityConst Ω)) * α : ℝ) : EReal) := by
  have hdag_tv_top : tvExtended Ω p u_dag ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (dualPairing (LpSpace Ω p))
      (satisfiesSourceCondition_iff.mp hsc)
  have hdag_fid_top : infConvFidelity Ω (L u_dag) f ≠ ⊤ := by
    rw [hdag_L]; exact (hfid.trans_lt (EReal.coe_lt_top δ)).ne
  rcases isVarRegMinimizer_iff.mp hmin with ⟨_, hα_obj_top, _⟩
  have hα_fid_top : infConvFidelity Ω (L u_α) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hα_obj_top).2.2.1
  have hα_tv_top : tvExtended Ω p u_α ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hα_obj_top
  set Φ_α : ℝ := (infConvFidelity Ω (L u_α) f).toReal
  set t_α : ℝ := (tvExtended Ω p u_α).toReal
  set t_dag : ℝ := (tvExtended Ω p u_dag).toReal
  set C : ℝ := infConvCoercivityConst Ω
  have hC_pos : 0 < C := infConvCoercivityConst_pos hvol_pos hvol_fin
  have hΦ_α_nn : 0 ≤ Φ_α := EReal.toReal_nonneg (infConvFidelity_nonneg Ω (L u_α) f)
  have hΦ_dag_le : (infConvFidelity Ω (L u_dag) f).toReal ≤ δ := by
    have h := hfid
    rw [← hdag_L, ← EReal.coe_toReal hdag_fid_top (infConvFidelity_ne_bot Ω (L u_dag) f),
      EReal.coe_le_coe_iff] at h
    exact h
  have hopt_real : Φ_α + α * t_α ≤ δ + α * t_dag := by
    have hopt := fid_add_mul_tv_le_of_min hα hmin hdag_cone hdag_tv_top hdag_fid_top
    linarith
  have hnorm_α : ‖L u_α - l2ToL1 Ω f‖ ≤ Real.sqrt Φ_α / Real.sqrt C :=
    norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f (L u_α) hΦ_α_nn
      (by rw [← EReal.coe_toReal hα_fid_top (infConvFidelity_ne_bot Ω (L u_α) f)])
  have hnorm_bar : ‖f_bar - l2ToL1 Ω f‖ ≤ Real.sqrt δ / Real.sqrt C :=
    norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f f_bar hδ hfid
  have hnorm_diff : ‖L u_α - f_bar‖ ≤ (Real.sqrt Φ_α + Real.sqrt δ) / Real.sqrt C := by
    calc ‖L u_α - f_bar‖ = ‖(L u_α - l2ToL1 Ω f) - (f_bar - l2ToL1 Ω f)‖ := by abel_nf
      _ ≤ ‖L u_α - l2ToL1 Ω f‖ + ‖f_bar - l2ToL1 Ω f‖ := norm_sub_le _ _
      _ ≤ Real.sqrt Φ_α / Real.sqrt C + Real.sqrt δ / Real.sqrt C := add_le_add hnorm_α hnorm_bar
      _ = (Real.sqrt Φ_α + Real.sqrt δ) / Real.sqrt C := (add_div _ _ _).symm
  have hadj : |adjointL1Linfty Ω p L μ_dag (u_α - u_dag)| ≤
      ‖μ_dag‖ * ((Real.sqrt Φ_α + Real.sqrt δ) / Real.sqrt C) := by
    calc |adjointL1Linfty Ω p L μ_dag (u_α - u_dag)|
        ≤ ‖μ_dag‖ * ‖L (u_α - u_dag)‖ :=
          abs_adjointL1Linfty_apply_le_mul_norm_apply Ω p L μ_dag (u_α - u_dag)
      _ = ‖μ_dag‖ * ‖L u_α - f_bar‖ := by rw [map_sub, hdag_L]
      _ ≤ ‖μ_dag‖ * ((Real.sqrt Φ_α + Real.sqrt δ) / Real.sqrt C) :=
          mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg μ_dag)
  have hyoung : α * (‖μ_dag‖ / Real.sqrt C) * Real.sqrt Φ_α ≤
      (α ^ 2 * ‖μ_dag‖ ^ 2) / (4 * C) + Φ_α := by
    have hsq : 0 ≤ (α * ‖μ_dag‖ / (2 * Real.sqrt C) - Real.sqrt Φ_α) ^ 2 := sq_nonneg _
    have hCsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC_pos.le
    have hΦsq : Real.sqrt Φ_α ^ 2 = Φ_α := Real.sq_sqrt hΦ_α_nn
    have hCne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
    have h1 : (α * ‖μ_dag‖ / (2 * Real.sqrt C)) ^ 2 = (α ^ 2 * ‖μ_dag‖ ^ 2) / (4 * C) := by
      rw [div_pow, mul_pow, mul_pow, hCsq]; ring
    have h2 : 2 * (α * ‖μ_dag‖ / (2 * Real.sqrt C)) * Real.sqrt Φ_α =
        α * (‖μ_dag‖ / Real.sqrt C) * Real.sqrt Φ_α := by
      field_simp [hCne]
    nlinarith
  have hneg_adj : -adjointL1Linfty Ω p L μ_dag (u_α - u_dag) ≤
      (‖μ_dag‖ / Real.sqrt C) * Real.sqrt Φ_α + (‖μ_dag‖ / Real.sqrt C) * Real.sqrt δ := by
    have h1 : -adjointL1Linfty Ω p L μ_dag (u_α - u_dag) ≤
        |adjointL1Linfty Ω p L μ_dag (u_α - u_dag)| := neg_le_abs _
    have h2 : ‖μ_dag‖ * ((Real.sqrt Φ_α + Real.sqrt δ) / Real.sqrt C) =
        (‖μ_dag‖ / Real.sqrt C) * Real.sqrt Φ_α + (‖μ_dag‖ / Real.sqrt C) * Real.sqrt δ := by
      ring
    linarith
  have hmul_breg : α * (t_α - t_dag - adjointL1Linfty Ω p L μ_dag (u_α - u_dag)) ≤
      δ + α * ((‖μ_dag‖ / Real.sqrt C) * Real.sqrt δ) + (α ^ 2 * ‖μ_dag‖ ^ 2) / (4 * C) := by
    have h1 := mul_le_mul_of_nonneg_left hneg_adj hα.le
    linarith
  have hbreg_real : t_α - t_dag - adjointL1Linfty Ω p L μ_dag (u_α - u_dag) ≤
      δ / α + (‖μ_dag‖ / Real.sqrt C) * Real.sqrt δ + (‖μ_dag‖ ^ 2 / (4 * C)) * α := by
    refine ((le_div_iff₀' hα).mpr hmul_breg).trans_eq ?_
    field_simp [hα.ne']
  rw [genBregmanDist_apply,
    ← EReal.coe_toReal hα_tv_top (tvExtended_ne_bot Ω p u_α),
    ← EReal.coe_toReal hdag_tv_top (tvExtended_ne_bot Ω p u_dag),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hbreg_real

/-! ### 2. Convergence Rates under A Priori Parameter Choice Rules -/

/-- Explicit linear convergence-rate constant for the a priori parameter choice rule
`c₁ (σ_G + √γ) ≤ α ≤ c₂ (σ_G + √γ)`. -/
noncomputable def aprioriRateConst (Ω : Opens Space3) (μ_dag : LpSpace Ω ∞)
    (c₁ c₂ : ℝ) : ℝ :=
  1 / c₁ + ‖μ_dag‖ / Real.sqrt (infConvCoercivityConst Ω) +
    c₂ * ‖μ_dag‖ ^ 2 / (4 * infConvCoercivityConst Ω)

theorem aprioriRateConst_def (Ω : Opens Space3) (μ_dag : LpSpace Ω ∞) (c₁ c₂ : ℝ) :
    aprioriRateConst Ω μ_dag c₁ c₂ =
      1 / c₁ + ‖μ_dag‖ / Real.sqrt (infConvCoercivityConst Ω) +
        c₂ * ‖μ_dag‖ ^ 2 / (4 * infConvCoercivityConst Ω) := by rfl

/-- Nonnegativity of `aprioriRateConst Ω μ_dag c₁ c₂` when `0 < volume Ω < ∞`, `0 < c₁`, and
`0 ≤ c₂`. -/
theorem aprioriRateConst_nonneg {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    (μ_dag : LpSpace Ω ∞) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ aprioriRateConst Ω μ_dag c₁ c₂ := by
  have hC_pos : 0 < infConvCoercivityConst Ω := infConvCoercivityConst_pos hvol_pos hvol_fin
  rw [aprioriRateConst_def]
  positivity

/-- Non-asymptotic Bregman convergence rate under a two-sided linear a priori parameter choice
rule `c₁ (σ_G + √γ) ≤ α ≤ c₂ (σ_G + √γ)` and mixed-noise fidelity bound
`infConvFidelity Ω f_bar f ≤ σ_G² / 2 + γ`. -/
theorem genBregmanDist_le_of_apriori_param {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1}
    {f_bar : LpSpace Ω 1} {f : LpSpace Ω 2} {u_dag u_α : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    {σ_G γ α c₁ c₂ : ℝ} (hσ : 0 < σ_G) (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hα_lo : c₁ * (σ_G + Real.sqrt γ) ≤ α) (hα_hi : α ≤ c₂ * (σ_G + Real.sqrt γ))
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hfid : infConvFidelity Ω f_bar f ≤ ((σ_G ^ 2 / 2 + γ : ℝ) : EReal))
    (hmin : IsVarRegMinimizer Ω p L f α u_α) :
    genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u_α u_dag ≤
      ((aprioriRateConst Ω μ_dag c₁ c₂ * (σ_G + Real.sqrt γ) : ℝ) : EReal) := by
  set η : ℝ := σ_G + Real.sqrt γ
  set δ : ℝ := σ_G ^ 2 / 2 + γ
  set C : ℝ := infConvCoercivityConst Ω
  have hC_pos : 0 < C := infConvCoercivityConst_pos hvol_pos hvol_fin
  have hη_pos : 0 < η := add_pos hσ (Real.sqrt_pos.mpr hγ)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hc₁ hη_pos) hα_lo
  have hbound := genBregmanDist_le_of_isVarRegMinimizer hvol_pos hvol_fin hα_pos hδ_nn
    (isTVMinimizingSolution_iff.mp hdag).1 (isTVMinimizingSolution_iff.mp hdag).2.2.1
    hsc hfid hmin
  refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hsqrt_δ : Real.sqrt δ ≤ η := sqrt_mixed_noise_le hσ.le hγ.le
  have hδ_le_ηsq : δ ≤ η ^ 2 := by
    have h1 : η ^ 2 = σ_G ^ 2 + 2 * σ_G * Real.sqrt γ + γ := by
      dsimp [η]; rw [add_sq, Real.sq_sqrt hγ.le]
    dsimp [δ]; nlinarith [sq_nonneg σ_G, Real.sqrt_nonneg γ]
  have hterm1 : δ / α ≤ (1 / c₁) * η := by
    calc δ / α ≤ η ^ 2 / (c₁ * η) :=
          div_le_div₀ (sq_nonneg η) hδ_le_ηsq (mul_pos hc₁ hη_pos) hα_lo
      _ = (1 / c₁) * η := by field_simp [hc₁.ne', hη_pos.ne']
  have hterm2 : (‖μ_dag‖ / Real.sqrt C) * Real.sqrt δ ≤ (‖μ_dag‖ / Real.sqrt C) * η :=
    mul_le_mul_of_nonneg_left hsqrt_δ (by positivity)
  have hterm3 : (‖μ_dag‖ ^ 2 / (4 * C)) * α ≤ (c₂ * ‖μ_dag‖ ^ 2 / (4 * C)) * η := by
    have h1 := mul_le_mul_of_nonneg_left hα_hi (show 0 ≤ ‖μ_dag‖ ^ 2 / (4 * C) by positivity)
    linarith [show (‖μ_dag‖ ^ 2 / (4 * C)) * (c₂ * η) = (c₂ * ‖μ_dag‖ ^ 2 / (4 * C)) * η by ring]
  rw [aprioriRateConst_def]
  linarith

/-- Asymptotic `O(σ_G + √γ)` Bregman convergence rate along any filter `l` under a two-sided
linear a priori parameter choice rule. -/
theorem isBigO_genBregmanDist_apriori {ι : Type*} {l : Filter ι} {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1}
    {u_dag : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    {σ_seq γ_seq α_seq : ι → ℝ} {f_seq : ι → LpSpace Ω 2} {u_seq : ι → LpSpace Ω p}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hev : ∀ᶠ i in l,
      0 < σ_seq i ∧ 0 < γ_seq i ∧
      c₁ * (σ_seq i + Real.sqrt (γ_seq i)) ≤ α_seq i ∧
      α_seq i ≤ c₂ * (σ_seq i + Real.sqrt (γ_seq i)) ∧
      infConvFidelity Ω f_bar (f_seq i) ≤ ((σ_seq i ^ 2 / 2 + γ_seq i : ℝ) : EReal) ∧
      IsVarRegMinimizer Ω p L (f_seq i) (α_seq i) (u_seq i)) :
    (fun i ↦ (genBregmanDist (tvExtended Ω p)
        (adjointL1Linfty Ω p L μ_dag) (u_seq i) u_dag).toReal) =O[l]
      (fun i ↦ σ_seq i + Real.sqrt (γ_seq i)) := by
  refine isBigO_iff.mpr ⟨aprioriRateConst Ω μ_dag c₁ c₂, ?_⟩
  filter_upwards [hev] with i ⟨hσ, hγ, hlo, hhi, hfid, hmin⟩
  have hle := genBregmanDist_le_of_apriori_param hvol_pos hvol_fin hσ hγ hc₁ hlo hhi hdag hsc
    hfid hmin
  exact norm_toReal_genBregmanDist_le (add_nonneg hσ.le (Real.sqrt_nonneg _)) hsc hle

/-! ### 3. Morozov's Discrepancy Principle and Convergence Rates -/

/-- Monotonicity of variational regularisation minimisers with respect to the regularisation
parameter: for `0 < α₁ ≤ α₂` on a finite-volume open domain `Ω`, total variation is antitone and
data fidelity is monotone in `α`. -/
theorem tvExtended_le_and_infConvFidelity_le_of_isVarRegMinimizer {Ω : Opens Space3}
    (hvol_fin : volume (Ω : Set Space3) < ∞) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2}
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα12 : α₁ ≤ α₂)
    {u₁ u₂ : LpSpace Ω p} (hu₁ : IsVarRegMinimizer Ω p L f α₁ u₁)
    (hu₂ : IsVarRegMinimizer Ω p L f α₂ u₂) :
    tvExtended Ω p u₂ ≤ tvExtended Ω p u₁ ∧
      infConvFidelity Ω (L u₁) f ≤ infConvFidelity Ω (L u₂) f := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα12
  rcases isVarRegMinimizer_iff.mp hu₁ with ⟨hu₁_cone, hu₁_top, _⟩
  rcases isVarRegMinimizer_iff.mp hu₂ with ⟨hu₂_cone, hu₂_top, _⟩
  have hfid₁_top : infConvFidelity Ω (L u₁) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu₁_top).2.2.1
  have hfid₂_top : infConvFidelity Ω (L u₂) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu₂_top).2.2.1
  have htv₁_top : tvExtended Ω p u₁ ≠ ⊤ := tvExtended_ne_top_of_varRegObjective_ne_top' hu₁_top
  have htv₂_top : tvExtended Ω p u₂ ≠ ⊤ := tvExtended_ne_top_of_varRegObjective_ne_top' hu₂_top
  have h12 := fid_add_mul_tv_le_of_min hα₁ hu₁ hu₂_cone htv₂_top hfid₂_top
  have h21 := fid_add_mul_tv_le_of_min hα₂ hu₂ hu₁_cone htv₁_top hfid₁_top
  rw [← EReal.coe_toReal htv₂_top (tvExtended_ne_bot Ω p u₂),
    ← EReal.coe_toReal htv₁_top (tvExtended_ne_bot Ω p u₁),
    ← EReal.coe_toReal hfid₁_top (infConvFidelity_ne_bot Ω (L u₁) f),
    ← EReal.coe_toReal hfid₂_top (infConvFidelity_ne_bot Ω (L u₂) f),
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  rcases eq_or_lt_of_le hα12 with rfl | hlt
  · have hLeq : L u₁ = L u₂ :=
      (apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer hvol_fin hα₁.le hu₁ hu₂).1
    rw [hLeq] at h12 h21 ⊢
    exact ⟨by nlinarith, le_rfl⟩
  · have htv_le : (tvExtended Ω p u₂).toReal ≤ (tvExtended Ω p u₁).toReal := by
      have hdiff : 0 < α₂ - α₁ := sub_pos.mpr hlt
      nlinarith
    exact ⟨htv_le, by nlinarith⟩

/-- Nonemptiness of the Morozov discrepancy set `discrepancySet Ω p L f τ δ` for `1 < τ` and
`0 < δ` whenever a feasible finite-TV exact solution `u_dag` satisfies
`infConvFidelity Ω f_bar f ≤ δ`. -/
theorem discrepancySet_nonempty {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1} {f : LpSpace Ω 2}
    {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    {u_dag : LpSpace Ω p} (hdag_cone : u_dag ∈ lpNonnegCone Ω p)
    (hdag_tv : tvExtended Ω p u_dag ≠ ⊤) (hdag_L : L u_dag = f_bar)
    (hfid : infConvFidelity Ω f_bar f ≤ (δ : EReal)) :
    (discrepancySet Ω p L f τ δ).Nonempty := by
  set t₀ : ℝ := (tvExtended Ω p u_dag).toReal
  have ht₀_nn : 0 ≤ t₀ := EReal.toReal_nonneg (tvExtended_nonneg Ω p u_dag)
  let α₀ : ℝ := (τ - 1) * δ / (t₀ + 1)
  have hα₀_pos : 0 < α₀ := div_pos (mul_pos (sub_pos.mpr hτ) hδ) (by linarith)
  have hdag_fid_top : infConvFidelity Ω (L u_dag) f ≠ ⊤ := by
    rw [hdag_L]; exact (hfid.trans_lt (EReal.coe_lt_top δ)).ne
  have hdag_obj_top : varRegObjective Ω p L f α₀ u_dag ≠ ⊤ :=
    varRegObjective_ne_top_of_ne_top hdag_cone hdag_tv hdag_fid_top
  obtain ⟨u₀, hu₀⟩ := exists_isVarRegMinimizer hne hbdd hconn hlip hp L f hα₀_pos hker
    ⟨u_dag, hdag_cone, hdag_obj_top⟩
  refine ⟨α₀, mem_discrepancySet_iff.mpr ⟨hα₀_pos, u₀, hu₀, ?_⟩⟩
  have hfid_le := infConvFidelity_le_of_min hα₀_pos le_rfl hu₀ hdag_cone hdag_tv hdag_fid_top
  refine hfid_le.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hdag_fid_le : (infConvFidelity Ω (L u_dag) f).toReal ≤ δ := by
    have h := hfid
    rw [← hdag_L, ← EReal.coe_toReal hdag_fid_top (infConvFidelity_ne_bot Ω (L u_dag) f),
      EReal.coe_le_coe_iff] at h
    exact h
  have hfrac : α₀ * t₀ ≤ (τ - 1) * δ := by
    dsimp [α₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < t₀ + 1)]
    have hpos : 0 < (τ - 1) * δ := mul_pos (sub_pos.mpr hτ) hδ
    nlinarith
  linarith

/-- Strict positivity of `discrepancyParam Ω p L f τ δ` whenever `discrepancySet Ω p L f τ δ` is
nonempty and bounded above. -/
theorem discrepancyParam_pos {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ : ℝ}
    (hS_ne : (discrepancySet Ω p L f τ δ).Nonempty)
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ δ)) :
    0 < discrepancyParam Ω p L f τ δ := by
  obtain ⟨α₀, hα₀⟩ := hS_ne
  rw [discrepancyParam_def]
  exact lt_of_lt_of_le (mem_discrepancySet_iff.mp hα₀).1 (le_csSup hS_bdd hα₀)

private lemma exists_dist_pos_from_nonneg_const_ray {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    {u_dag : LpSpace Ω p} (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (htv_pos : 0 < tvExtended Ω p u_dag) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ c : ℝ, 0 ≤ c → d₀ ≤ ‖c • L (constOneLp Ω hbdd p) - f_bar‖ := by
  let e₁ : LpSpace Ω p := constOneLp Ω hbdd p
  have hLe₁_ne : L e₁ ≠ 0 := fun h0 ↦ hker (LinearMap.mem_ker.mpr h0)
  have hLe₁_pos : 0 < ‖L e₁‖ := norm_pos_iff.mpr hLe₁_ne
  let R : Set (LpSpace Ω 1) := {g | ∃ c : ℝ, 0 ≤ c ∧ g = c • L e₁}
  have hfbar_notMem : f_bar ∉ R := by
    rintro ⟨c, hc, hfbar_eq⟩
    have hce_cone : c • e₁ ∈ lpNonnegCone Ω p := by
      rw [mem_lpNonnegCone_iff]
      filter_upwards [Lp.coeFn_smul c e₁,
        mem_lpNonnegCone_iff.mp (constOneLp_mem_lpNonnegCone Ω hbdd p)] with x hx h1
      rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc h1
    have hce_L : L (c • e₁) = f_bar := by rw [map_smul, hfbar_eq]
    have hce_tv : tvExtended Ω p (c • e₁) = 0 := by
      rw [tvExtended_smul_of_nonneg hc e₁, tvExtended_constOneLp, mul_zero]
    have hle := (isTVMinimizingSolution_iff.mp hdag).2.2.2 (c • e₁) hce_cone hce_L
    rw [hce_tv] at hle
    exact not_lt_of_ge hle htv_pos
  have hR_closed : IsClosed R := by
    refine IsSeqClosed.isClosed fun g_seq g hg_mem hg_lim ↦ ?_
    choose c_seq hc_nn hc_eq using hg_mem
    have hc_val : ∀ n, c_seq n = ‖g_seq n‖ / ‖L e₁‖ := fun n ↦ by
      have hnorm : ‖g_seq n‖ = c_seq n * ‖L e₁‖ := by
        rw [hc_eq n, norm_smul, Real.norm_of_nonneg (hc_nn n)]
      rw [hnorm, mul_div_cancel_right₀ _ hLe₁_pos.ne']
    have hc_lim : Tendsto c_seq atTop (𝓝 (‖g‖ / ‖L e₁‖)) := by
      have hfn : c_seq = fun n ↦ ‖g_seq n‖ / ‖L e₁‖ := funext hc_val
      rw [hfn]
      exact hg_lim.norm.div_const ‖L e₁‖
    have hg_smul : Tendsto g_seq atTop (𝓝 ((‖g‖ / ‖L e₁‖) • L e₁)) := by
      have h1 : Tendsto (fun n ↦ c_seq n • L e₁) atTop (𝓝 ((‖g‖ / ‖L e₁‖) • L e₁)) :=
        hc_lim.smul_const (L e₁)
      simpa [← hc_eq] using h1
    exact ⟨‖g‖ / ‖L e₁‖, div_nonneg (norm_nonneg g) hLe₁_pos.le,
      tendsto_nhds_unique hg_lim hg_smul⟩
  obtain ⟨d₀, hd₀_pos, hd₀_ball⟩ := Metric.isOpen_iff.mp hR_closed.isOpen_compl f_bar hfbar_notMem
  refine ⟨d₀, hd₀_pos, fun c hc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hd₀_ball (by rwa [Metric.mem_ball, dist_eq_norm]) ⟨c, hc, rfl⟩

/-- Boundedness above of the Morozov discrepancy set for non-constant TV-minimising ground truth:
if `0 < tvExtended Ω p u_dag` and `IsTVMinimizingSolution Ω p L f_bar u_dag`, there exists a
positive noise threshold `δ₀ > 0` such that `BddAbove (discrepancySet Ω p L f τ δ)` holds for all
`0 < δ ≤ δ₀` and all `f : LpSpace Ω 2` with `infConvFidelity Ω f_bar f ≤ δ`. -/
theorem exists_pos_bddAbove_discrepancySet {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1)
    {u_dag : LpSpace Ω p} (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (htv_pos : 0 < tvExtended Ω p u_dag) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ} {f : LpSpace Ω 2},
      0 < δ → δ ≤ δ₀ → infConvFidelity Ω f_bar f ≤ (δ : EReal) →
        BddAbove (discrepancySet Ω p L f τ δ) := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  obtain ⟨d₀, hd₀_pos, hd₀_dist⟩ :=
    exists_dist_pos_from_nonneg_const_ray hbdd hker hdag htv_pos
  let C_fid : ℝ := infConvCoercivityConst Ω
  have hC_fid_pos : 0 < C_fid := infConvCoercivityConst_pos hvol_pos hvol_fin
  let δ₀ : ℝ := C_fid * (d₀ / 2) ^ 2 / (Real.sqrt τ + 1) ^ 2
  have hδ₀_pos : 0 < δ₀ := by
    have : 0 < Real.sqrt τ + 1 := by linarith [Real.sqrt_nonneg τ]
    positivity
  refine ⟨δ₀, hδ₀_pos, fun {δ} {f} hδ_pos hδ_le hfid ↦ ?_⟩
  by_contra hnot_bdd
  have hex : ∀ n : ℕ, ∃ α ∈ discrepancySet Ω p L f τ δ, (n : ℝ) + 1 < α := by
    intro n; by_contra hno; push Not at hno
    exact hnot_bdd ⟨(n : ℝ) + 1, fun α hα ↦ hno α hα⟩
  choose α_seq hα_mem hα_gt using hex
  have hu_ex : ∀ n, ∃ u, IsVarRegMinimizer Ω p L f (α_seq n) u ∧
      infConvFidelity Ω (L u) f ≤ ((τ * δ : ℝ) : EReal) :=
    fun n ↦ (mem_discrepancySet_iff.mp (hα_mem n)).2
  choose u_seq hu_min hu_fid using hu_ex
  obtain ⟨c₀, hc₀_pos, hc₀_cone, -, hLc₀_simplex, -⟩ :=
    exists_feasible_const_of_mapsTo_lpNonnegCone hbdd L hker hpos
  let u_c : LpSpace Ω p := c₀ • constOneLp Ω hbdd p
  have huc_fid_top : infConvFidelity Ω (L u_c) f ≠ ⊤ :=
    infConvFidelity_ne_top hvol_fin hLc₀_simplex f
  have huc_tv0 : tvExtended Ω p u_c = 0 := by
    dsimp [u_c]; rw [tvExtended_smul_of_nonneg hc₀_pos.le _, tvExtended_constOneLp, mul_zero]
  have huc_tv_top : tvExtended Ω p u_c ≠ ⊤ := by rw [huc_tv0]; exact EReal.zero_ne_top
  set M_f : ℝ := (infConvFidelity Ω (L u_c) f).toReal
  have hMf_nn : 0 ≤ M_f := EReal.toReal_nonneg (infConvFidelity_nonneg Ω (L u_c) f)
  have htv_n_le : ∀ n, tvExtended Ω p (u_seq n) ≤ ((M_f / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have h1 := tvExtended_le_div_of_min (by positivity : (0 : ℝ) < (n : ℝ) + 1) (hα_gt n).le
      le_rfl (hu_min n) hc₀_cone huc_tv_top huc_fid_top
    rwa [huc_tv0, EReal.toReal_zero, mul_zero, add_zero] at h1
  have htv_bdd : ∀ n, tvExtended Ω p (u_seq n) ≤ (M_f : EReal) := fun n ↦
    (htv_n_le n).trans (EReal.coe_le_coe_iff.mpr
      (div_le_self hMf_nn (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  obtain ⟨C_coerc, hC_coerc_pos, hcoerc⟩ :=
    exists_norm_le_apply_add_tvExtended hlip hbdd hconn hp.le L hker
  have hnorm_bdd : ∀ n, ‖u_seq n‖ ≤
      C_coerc * (Real.sqrt (τ * δ) / Real.sqrt C_fid + ‖l2ToL1 Ω f‖ + M_f) := fun n ↦
    norm_le_of_fid_and_tv hvol_pos hvol_fin hC_coerc_pos.le hcoerc (mul_nonneg hτ hδ_pos.le)
      (hu_fid n) (htv_bdd n)
  obtain ⟨u_inf, φ, hφ, hlim, htv_inf_bdd⟩ :=
    exists_convergent_subseq_of_bdd_norm_and_tvExtended hlip hbdd hp hnorm_bdd htv_bdd
  have hu_inf_cone : u_inf ∈ lpNonnegCone Ω p :=
    (isClosed_lpNonnegCone Ω p).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (isVarRegMinimizer_iff.mp (hu_min (φ k))).1)
  have hu_inf_tv0 : tvExtended Ω p u_inf = 0 := by
    have htop : tvExtended Ω p u_inf ≠ ⊤ := (htv_inf_bdd.trans_lt (EReal.coe_lt_top M_f)).ne
    have htr0 : (tvExtended Ω p u_inf).toReal ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hcl := (lowerSemicontinuous_tvExtended hbdd p).isClosed_preimage (ε : EReal)
      have htend : Tendsto (fun k ↦ M_f / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        simpa [div_eq_mul_inv, one_div] using h1.const_mul M_f
      have hev : ∀ᶠ k in atTop, u_seq (φ k) ∈ tvExtended Ω p ⁻¹' Iic (ε : EReal) := by
        filter_upwards [htend.eventually (Iic_mem_nhds hε)] with k hk
        exact (htv_n_le (φ k)).trans (EReal.coe_le_coe_iff.mpr hk)
      have hmem := hcl.mem_of_tendsto hlim hev
      change tvExtended Ω p u_inf ≤ (ε : EReal) at hmem
      rwa [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p u_inf), EReal.coe_le_coe_iff] at hmem
    refine le_antisymm ?_ (tvExtended_nonneg Ω p u_inf)
    rw [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p u_inf)]
    exact EReal.coe_le_coe_iff.mpr htr0
  obtain ⟨c, hc_eq⟩ := (tvExtended_eq_zero_iff hlip hbdd hconn u_inf).mp hu_inf_tv0
  have hc_nn : 0 ≤ c := by
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set Space3), 0 ≤ c := by
      filter_upwards [mem_lpNonnegCone_iff.mp hu_inf_cone,
        show (u_inf : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun _ ↦ c by
          rw [hc_eq]
          filter_upwards [Lp.coeFn_smul c (constOneLp Ω hbdd p),
            coeFn_constOneLp Ω hbdd p] with x hsm h1
          rw [hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]] with x h0 hx
      simpa [hx] using h0
    by_contra hlt; push Not at hlt
    have hzero : volume.restrict (Ω : Set Space3) Set.univ = 0 := by
      have hnull := ae_iff.mp hae; convert hnull using 2; ext x; simp [not_le.mpr hlt]
    rw [Measure.restrict_apply_univ] at hzero
    exact hvol_pos.ne' hzero
  have hu_inf_fid : infConvFidelity Ω (L u_inf) f ≤ ((τ * δ : ℝ) : EReal) :=
    ((lowerSemicontinuous_infConvFidelity_left hvol_fin f).comp L.continuous
      |>.isClosed_preimage ((τ * δ : ℝ) : EReal)).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hu_fid (φ k))
  have hnorm1 := norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f (L u_inf)
    (mul_nonneg hτ hδ_pos.le) hu_inf_fid
  have hnorm2 := norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f f_bar hδ_pos.le hfid
  have hdist_le : d₀ ≤ (Real.sqrt τ + 1) * (Real.sqrt δ / Real.sqrt C_fid) := by
    calc d₀ ≤ ‖L u_inf - f_bar‖ := by rw [hc_eq, map_smul]; exact hd₀_dist c hc_nn
      _ = ‖(L u_inf - l2ToL1 Ω f) - (f_bar - l2ToL1 Ω f)‖ := by abel_nf
      _ ≤ ‖L u_inf - l2ToL1 Ω f‖ + ‖f_bar - l2ToL1 Ω f‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (τ * δ) / Real.sqrt C_fid + Real.sqrt δ / Real.sqrt C_fid :=
          add_le_add hnorm1 hnorm2
      _ = (Real.sqrt τ + 1) * (Real.sqrt δ / Real.sqrt C_fid) := by
          rw [Real.sqrt_mul hτ]; ring
  have hsq : d₀ ^ 2 ≤ (Real.sqrt τ + 1) ^ 2 * (δ / C_fid) := by
    have h1 := pow_le_pow_left₀ hd₀_pos.le hdist_le 2
    rwa [mul_pow, div_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hC_fid_pos.le] at h1
  have hsq_le : (Real.sqrt τ + 1) ^ 2 * (δ / C_fid) ≤ (d₀ / 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ_le hC_fid_pos.le)
      (sq_nonneg (Real.sqrt τ + 1))
    have h2 : (Real.sqrt τ + 1) ^ 2 * (δ₀ / C_fid) = (d₀ / 2) ^ 2 := by
      have hne1 : Real.sqrt τ + 1 ≠ 0 := by linarith [Real.sqrt_nonneg τ]
      dsimp [δ₀]; field_simp [hC_fid_pos.ne', hne1]
    linarith
  nlinarith

/-- Sharpness of the non-constancy condition `0 < tvExtended Ω p u_dag`: if a feasible solution
`u_dag ∈ lpNonnegCone Ω p` has `tvExtended Ω p u_dag = 0` and `infConvFidelity Ω (L u_dag) f ≤ δ`
with `1 ≤ τ` and `0 ≤ δ`, then `discrepancySet Ω p L f τ δ = Set.Ioi 0` and is not bounded above. -/
theorem discrepancySet_eq_Ioi_of_tvExtended_eq_zero {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ : ℝ}
    (hτ : 1 ≤ τ) (hδ : 0 ≤ δ)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    {u_dag : LpSpace Ω p} (hdag_cone : u_dag ∈ lpNonnegCone Ω p)
    (htv0 : tvExtended Ω p u_dag = 0)
    (hfid : infConvFidelity Ω (L u_dag) f ≤ (δ : EReal)) :
    discrepancySet Ω p L f τ δ = Set.Ioi 0 ∧ ¬ BddAbove (discrepancySet Ω p L f τ δ) := by
  have heq : discrepancySet Ω p L f τ δ = Set.Ioi 0 := by
    ext α
    simp only [mem_discrepancySet_iff, Set.mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, ?_⟩⟩
    have hdag_tv_top : tvExtended Ω p u_dag ≠ ⊤ := by rw [htv0]; exact EReal.zero_ne_top
    have hdag_fid_top : infConvFidelity Ω (L u_dag) f ≠ ⊤ :=
      (hfid.trans_lt (EReal.coe_lt_top δ)).ne
    have hdag_obj_top : varRegObjective Ω p L f α u_dag ≠ ⊤ :=
      varRegObjective_ne_top_of_ne_top hdag_cone hdag_tv_top hdag_fid_top
    obtain ⟨u_α, hu_α⟩ := exists_isVarRegMinimizer hne hbdd hconn hlip hp L f hα hker
      ⟨u_dag, hdag_cone, hdag_obj_top⟩
    refine ⟨u_α, hu_α, ?_⟩
    have hfid_le := infConvFidelity_le_of_min hα le_rfl hu_α hdag_cone hdag_tv_top hdag_fid_top
    have hdag_fid_le : (infConvFidelity Ω (L u_dag) f).toReal ≤ δ := by
      rwa [← EReal.coe_toReal hdag_fid_top (infConvFidelity_ne_bot Ω (L u_dag) f),
        EReal.coe_le_coe_iff] at hfid
    refine hfid_le.trans (EReal.coe_le_coe_iff.mpr ?_)
    have ht0 : (tvExtended Ω p u_dag).toReal = 0 := by rw [htv0, EReal.toReal_zero]
    rw [ht0, mul_zero, add_zero]
    nlinarith
  exact ⟨heq, by rw [heq]; exact not_bddAbove_Ioi (0 : ℝ)⟩

private lemma exists_varRegMinimizer_le_discrepancy {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (hconn : IsPreconnected (Ω : Set Space3))
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 3 / 2) {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ : ℝ}
    (hvol_pos : 0 < volume (Ω : Set Space3))
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hS_ne : (discrepancySet Ω p L f τ δ).Nonempty)
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ δ))
    {u₀ : LpSpace Ω p} (hu₀_cone : u₀ ∈ lpNonnegCone Ω p)
    (hu₀_tv_top : tvExtended Ω p u₀ ≠ ⊤) (hu₀_fid_top : infConvFidelity Ω (L u₀) f ≠ ⊤)
    (hτδ_nn : 0 ≤ τ * δ) :
    ∃ u_minus, IsVarRegMinimizer Ω p L f (discrepancyParam Ω p L f τ δ) u_minus ∧
      infConvFidelity Ω (L u_minus) f ≤ ((τ * δ : ℝ) : EReal) := by
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  let α_star : ℝ := discrepancyParam Ω p L f τ δ
  have hα_pos : 0 < α_star := discrepancyParam_pos hS_ne hS_bdd
  obtain ⟨C_coerc, hC_coerc_pos, hcoerc⟩ :=
    exists_norm_le_apply_add_tvExtended hlip hbdd hconn hp.le L hker
  have hex_lo : ∀ n : ℕ, ∃ α ∈ discrepancySet Ω p L f τ δ,
      max (α_star / 2) (α_star - 1 / ((n : ℝ) + 1)) < α := fun n ↦
    exists_lt_of_lt_csSup hS_ne (by
      have hpos_step : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : max (α_star / 2) (α_star - 1 / ((n : ℝ) + 1)) < α_star :=
        max_lt (by linarith) (by linarith)
      simpa [α_star, discrepancyParam_def] using hlt)
  choose α_seq hα_mem hα_gt using hex_lo
  have hα_le : ∀ n, α_seq n ≤ α_star := fun n ↦ by
    dsimp [α_star]; rw [discrepancyParam_def]; exact le_csSup hS_bdd (hα_mem n)
  have hα_lim : Tendsto α_seq atTop (𝓝 α_star) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ α_star - 1 / ((n : ℝ) + 1))
      (h := fun _ ↦ α_star) ?_ tendsto_const_nhds
      (fun n ↦ (le_max_right _ _).trans (hα_gt n).le) hα_le
    simpa [one_div] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  choose u_lo hu_lo_min hu_lo_fid using fun n ↦ (mem_discrepancySet_iff.mp (hα_mem n)).2
  let M_lo : ℝ := ((infConvFidelity Ω (L u₀) f).toReal +
    α_star * (tvExtended Ω p u₀).toReal) / (α_star / 2)
  have htv_lo_bdd : ∀ n, tvExtended Ω p (u_lo n) ≤ (M_lo : EReal) := fun n ↦
    tvExtended_le_div_of_min (by linarith) ((le_max_left _ _).trans (hα_gt n).le)
      (hα_le n) (hu_lo_min n) hu₀_cone hu₀_tv_top hu₀_fid_top
  have hnorm_lo_bdd : ∀ n, ‖u_lo n‖ ≤
      C_coerc * (Real.sqrt (τ * δ) / Real.sqrt (infConvCoercivityConst Ω) +
        ‖l2ToL1 Ω f‖ + M_lo) := fun n ↦
    norm_le_of_fid_and_tv hvol_pos hvol_fin hC_coerc_pos.le hcoerc hτδ_nn
      (hu_lo_fid n) (htv_lo_bdd n)
  obtain ⟨u_minus, φ, hφ, hlim_lo, _⟩ :=
    exists_convergent_subseq_of_bdd_norm_and_tvExtended hlip hbdd hp hnorm_lo_bdd htv_lo_bdd
  refine ⟨u_minus, isVarRegMinimizer_of_tendsto hbdd hα_pos
      (fun k ↦ (mem_discrepancySet_iff.mp (hα_mem (φ k))).1)
      (hα_lim.comp hφ.tendsto_atTop) hlim_lo (fun k ↦ hu_lo_min (φ k))
      ⟨u₀, hu₀_cone, hu₀_tv_top, hu₀_fid_top⟩, ?_⟩
  exact ((lowerSemicontinuous_infConvFidelity_left hvol_fin f).comp L.continuous
    |>.isClosed_preimage ((τ * δ : ℝ) : EReal)).mem_of_tendsto hlim_lo
    (Eventually.of_forall fun k ↦ hu_lo_fid (φ k))

private lemma exists_varRegMinimizer_ge_discrepancy {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ : ℝ}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hα_pos : 0 < discrepancyParam Ω p L f τ δ)
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ δ))
    {u₀ : LpSpace Ω p} (hu₀_cone : u₀ ∈ lpNonnegCone Ω p)
    (hu₀_tv_top : tvExtended Ω p u₀ ≠ ⊤) (hu₀_fid_top : infConvFidelity Ω (L u₀) f ≠ ⊤) :
    ∃ u_plus, IsVarRegMinimizer Ω p L f (discrepancyParam Ω p L f τ δ) u_plus ∧
      ((τ * δ : ℝ) : EReal) ≤ infConvFidelity Ω (L u_plus) f := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  let α_star : ℝ := discrepancyParam Ω p L f τ δ
  obtain ⟨C_coerc, hC_coerc_pos, hcoerc⟩ :=
    exists_norm_le_apply_add_tvExtended hlip hbdd hconn hp.le L hker
  let β_seq : ℕ → ℝ := fun k ↦ α_star + 1 / ((k : ℝ) + 1)
  have hβ_gt : ∀ k, α_star < β_seq k := fun k ↦ by
    have hpos_step : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp [β_seq]; linarith
  have hβ_pos : ∀ k, 0 < β_seq k := fun k ↦ hα_pos.trans (hβ_gt k)
  have hβ_le : ∀ k, β_seq k ≤ α_star + 1 := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    dsimp [β_seq]; linarith
  have hβ_lim : Tendsto β_seq atTop (𝓝 α_star) := by
    simpa [β_seq, one_div] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0))
  choose w_seq hw_min using fun k ↦
    exists_isVarRegMinimizer hne hbdd hconn hlip hp L f (hβ_pos k) hker
      ⟨u₀, hu₀_cone, varRegObjective_ne_top_of_ne_top hu₀_cone hu₀_tv_top hu₀_fid_top⟩
  have hw_fid_gt : ∀ k, ((τ * δ : ℝ) : EReal) < infConvFidelity Ω (L (w_seq k)) f := by
    intro k; by_contra hle; push Not at hle
    have hmem : β_seq k ∈ discrepancySet Ω p L f τ δ :=
      mem_discrepancySet_iff.mpr ⟨hβ_pos k, w_seq k, hw_min k, hle⟩
    have hsup_le : β_seq k ≤ α_star := by
      dsimp [α_star]; rw [discrepancyParam_def]; exact le_csSup hS_bdd hmem
    exact not_lt_of_ge hsup_le (hβ_gt k)
  let B_hi : ℝ := (infConvFidelity Ω (L u₀) f).toReal +
    (α_star + 1) * (tvExtended Ω p u₀).toReal
  have hB_hi_nn : 0 ≤ B_hi := by
    have : 0 ≤ (infConvFidelity Ω (L u₀) f).toReal :=
      EReal.toReal_nonneg (infConvFidelity_nonneg Ω (L u₀) f)
    have : 0 ≤ (tvExtended Ω p u₀).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u₀)
    dsimp [B_hi]; positivity
  have hw_fid_bdd : ∀ k, infConvFidelity Ω (L (w_seq k)) f ≤ (B_hi : EReal) := fun k ↦
    infConvFidelity_le_of_min (hβ_pos k) (hβ_le k) (hw_min k) hu₀_cone hu₀_tv_top hu₀_fid_top
  have hw_tv_bdd : ∀ k, tvExtended Ω p (w_seq k) ≤ ((B_hi / α_star : ℝ) : EReal) := fun k ↦
    tvExtended_le_div_of_min hα_pos (hβ_gt k).le (hβ_le k)
      (hw_min k) hu₀_cone hu₀_tv_top hu₀_fid_top
  have hw_norm_bdd : ∀ k, ‖w_seq k‖ ≤
      C_coerc * (Real.sqrt B_hi / Real.sqrt (infConvCoercivityConst Ω) +
        ‖l2ToL1 Ω f‖ + B_hi / α_star) := fun k ↦
    norm_le_of_fid_and_tv hvol_pos hvol_fin hC_coerc_pos.le hcoerc hB_hi_nn
      (hw_fid_bdd k) (hw_tv_bdd k)
  obtain ⟨u_plus, ψ, hψ, hlim_hi, _⟩ :=
    exists_convergent_subseq_of_bdd_norm_and_tvExtended hlip hbdd hp hw_norm_bdd hw_tv_bdd
  have hu_plus_min : IsVarRegMinimizer Ω p L f α_star u_plus :=
    isVarRegMinimizer_of_tendsto hbdd hα_pos (fun k ↦ hβ_pos (ψ k))
      (hβ_lim.comp hψ.tendsto_atTop) hlim_hi (fun k ↦ hw_min (ψ k))
      ⟨u₀, hu₀_cone, hu₀_tv_top, hu₀_fid_top⟩
  refine ⟨u_plus, hu_plus_min, ?_⟩
  have hu_plus_cone : u_plus ∈ lpNonnegCone Ω p := (isVarRegMinimizer_iff.mp hu_plus_min).1
  have hu_plus_obj_top : varRegObjective Ω p L f α_star u_plus ≠ ⊤ :=
    (isVarRegMinimizer_iff.mp hu_plus_min).2.1
  have hu_plus_fid_top : infConvFidelity Ω (L u_plus) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu_plus_obj_top).2.2.1
  have hu_plus_tv_top : tvExtended Ω p u_plus ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hu_plus_obj_top
  rw [← EReal.coe_toReal hu_plus_fid_top (infConvFidelity_ne_bot Ω (L u_plus) f),
    EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := (tvExtended Ω p u_plus).toReal - ε / (2 * (α_star + 1))
  have hopen : IsOpen (tvExtended Ω p ⁻¹' Ioi (c : EReal)) :=
    (lowerSemicontinuous_tvExtended hbdd p).isOpen_preimage (c : EReal)
  have hmem : u_plus ∈ tvExtended Ω p ⁻¹' Ioi (c : EReal) := by
    change (c : EReal) < tvExtended Ω p u_plus
    rw [← EReal.coe_toReal hu_plus_tv_top (tvExtended_ne_bot Ω p u_plus), EReal.coe_lt_coe_iff]
    have hstep : 0 < ε / (2 * (α_star + 1)) := by positivity
    dsimp [c]; linarith
  obtain ⟨k, hk_tv⟩ := (hlim_hi.eventually (hopen.mem_nhds hmem)).exists
  change (c : EReal) < tvExtended Ω p (w_seq (ψ k)) at hk_tv
  have hk_obj_top : varRegObjective Ω p L f (β_seq (ψ k)) (w_seq (ψ k)) ≠ ⊤ :=
    (isVarRegMinimizer_iff.mp (hw_min (ψ k))).2.1
  have hk_fid_top : infConvFidelity Ω (L (w_seq (ψ k))) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hk_obj_top).2.2.1
  have hk_tv_top : tvExtended Ω p (w_seq (ψ k)) ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hk_obj_top
  rw [← EReal.coe_toReal hk_tv_top (tvExtended_ne_bot Ω p (w_seq (ψ k))),
    EReal.coe_lt_coe_iff] at hk_tv
  have hk_gt := hw_fid_gt (ψ k)
  rw [← EReal.coe_toReal hk_fid_top (infConvFidelity_ne_bot Ω (L (w_seq (ψ k))) f),
    EReal.coe_lt_coe_iff] at hk_gt
  have hopt_k := fid_add_mul_tv_le_of_min (hβ_pos (ψ k)) (hw_min (ψ k))
    hu_plus_cone hu_plus_tv_top hu_plus_fid_top
  have htv_diff : (tvExtended Ω p u_plus).toReal - (tvExtended Ω p (w_seq (ψ k))).toReal ≤
      ε / (2 * (α_star + 1)) := by
    dsimp [c] at hk_tv; linarith
  have hmul : β_seq (ψ k) * ((tvExtended Ω p u_plus).toReal -
      (tvExtended Ω p (w_seq (ψ k))).toReal) ≤ ε / 2 := by
    calc β_seq (ψ k) * ((tvExtended Ω p u_plus).toReal - (tvExtended Ω p (w_seq (ψ k))).toReal)
        ≤ β_seq (ψ k) * (ε / (2 * (α_star + 1))) :=
          mul_le_mul_of_nonneg_left htv_diff (hβ_pos (ψ k)).le
      _ ≤ (α_star + 1) * (ε / (2 * (α_star + 1))) :=
          mul_le_mul_of_nonneg_right (hβ_le (ψ k)) (by positivity)
      _ = ε / 2 := by field_simp [show α_star + 1 ≠ 0 by linarith]
  linarith

/-- Exact discrepancy attainment at `α* = discrepancyParam Ω p L f τ δ`: whenever
`discrepancySet Ω p L f τ δ` is nonempty and bounded above under the existence hypotheses, we have
`0 < α*`, `α* ∈ discrepancySet Ω p L f τ δ`, and every minimiser `u*` at `α*` satisfies
`infConvFidelity Ω (L u*) f = τ δ`. -/
theorem discrepancyParam_mem_and_infConvFidelity_eq {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ : ℝ}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hS_ne : (discrepancySet Ω p L f τ δ).Nonempty)
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ δ)) :
    0 < discrepancyParam Ω p L f τ δ ∧
      discrepancyParam Ω p L f τ δ ∈ discrepancySet Ω p L f τ δ ∧
      ∀ u, IsVarRegMinimizer Ω p L f (discrepancyParam Ω p L f τ δ) u →
        infConvFidelity Ω (L u) f = ((τ * δ : ℝ) : EReal) := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  have hα_pos : 0 < discrepancyParam Ω p L f τ δ := discrepancyParam_pos hS_ne hS_bdd
  obtain ⟨α₀, hα₀_mem⟩ := hS_ne
  have hS_ne' : (discrepancySet Ω p L f τ δ).Nonempty := ⟨α₀, hα₀_mem⟩
  obtain ⟨_, u₀, hu₀_min, hu₀_fid⟩ := mem_discrepancySet_iff.mp hα₀_mem
  have hu₀_cone : u₀ ∈ lpNonnegCone Ω p := (isVarRegMinimizer_iff.mp hu₀_min).1
  have hu₀_obj_top : varRegObjective Ω p L f α₀ u₀ ≠ ⊤ := (isVarRegMinimizer_iff.mp hu₀_min).2.1
  have hu₀_fid_top : infConvFidelity Ω (L u₀) f ≠ ⊤ :=
    (apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hu₀_obj_top).2.2.1
  have hu₀_tv_top : tvExtended Ω p u₀ ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hu₀_obj_top
  have hτδ_nn : 0 ≤ τ * δ :=
    EReal.coe_nonneg.mp ((infConvFidelity_nonneg Ω (L u₀) f).trans hu₀_fid)
  obtain ⟨u_minus, hu_minus_min, hu_minus_fid⟩ :=
    exists_varRegMinimizer_le_discrepancy hbdd hconn hlip hp hvol_pos hker hS_ne' hS_bdd
      hu₀_cone hu₀_tv_top hu₀_fid_top hτδ_nn
  obtain ⟨u_plus, hu_plus_min, hu_plus_fid⟩ :=
    exists_varRegMinimizer_ge_discrepancy hne hbdd hconn hlip hp hker hα_pos hS_bdd
      hu₀_cone hu₀_tv_top hu₀_fid_top
  refine ⟨hα_pos, mem_discrepancySet_iff.mpr ⟨hα_pos, u_minus, hu_minus_min, hu_minus_fid⟩,
    fun u hu_min ↦ ?_⟩
  have hLeq_minus : L u = L u_minus :=
    (apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer hvol_fin hα_pos.le hu_min hu_minus_min).1
  have hLeq_plus : L u = L u_plus :=
    (apply_eq_and_infConvMinimizer_eq_of_isVarRegMinimizer hvol_fin hα_pos.le hu_min hu_plus_min).1
  exact le_antisymm (hLeq_minus ▸ hu_minus_fid) (hLeq_plus ▸ hu_plus_fid)

/-- Explicit convergence-rate constant for Morozov's discrepancy principle with parameter `τ`. -/
noncomputable def discrepancyRateConst (Ω : Opens Space3) (μ_dag : LpSpace Ω ∞) (τ : ℝ) : ℝ :=
  ‖μ_dag‖ * (Real.sqrt τ + 1) / Real.sqrt (infConvCoercivityConst Ω)

theorem discrepancyRateConst_def (Ω : Opens Space3) (μ_dag : LpSpace Ω ∞) (τ : ℝ) :
    discrepancyRateConst Ω μ_dag τ =
      ‖μ_dag‖ * (Real.sqrt τ + 1) / Real.sqrt (infConvCoercivityConst Ω) := by rfl

/-- Nonnegativity of `discrepancyRateConst Ω μ_dag τ` when `0 < volume Ω < ∞`. -/
theorem discrepancyRateConst_nonneg {Ω : Opens Space3}
    (hvol_pos : 0 < volume (Ω : Set Space3)) (hvol_fin : volume (Ω : Set Space3) < ∞)
    (μ_dag : LpSpace Ω ∞) (τ : ℝ) :
    0 ≤ discrepancyRateConst Ω μ_dag τ := by
  have hC_pos : 0 < infConvCoercivityConst Ω := infConvCoercivityConst_pos hvol_pos hvol_fin
  have : 0 ≤ Real.sqrt τ + 1 := by linarith [Real.sqrt_nonneg τ]
  rw [discrepancyRateConst_def]
  positivity

/-- Non-asymptotic Bregman convergence rate under Morozov's discrepancy principle for general
fidelity noise level `δ > 0`. -/
theorem genBregmanDist_le_of_discrepancyParam {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1} {f : LpSpace Ω 2}
    {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    {u_dag u_star : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hfid : infConvFidelity Ω f_bar f ≤ (δ : EReal))
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ δ))
    (hmin : IsVarRegMinimizer Ω p L f (discrepancyParam Ω p L f τ δ) u_star) :
    genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u_star u_dag ≤
      ((discrepancyRateConst Ω μ_dag τ * Real.sqrt δ : ℝ) : EReal) := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  rcases isTVMinimizingSolution_iff.mp hdag with ⟨hdag_cone, -, hdag_L, -⟩
  have hdag_tv_top : tvExtended Ω p u_dag ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (dualPairing (LpSpace Ω p))
      (satisfiesSourceCondition_iff.mp hsc)
  have hS_ne : (discrepancySet Ω p L f τ δ).Nonempty :=
    discrepancySet_nonempty hne hbdd hconn hlip hp hτ hδ hker hdag_cone hdag_tv_top hdag_L hfid
  obtain ⟨hα_pos, -, hfid_eq⟩ :=
    discrepancyParam_mem_and_infConvFidelity_eq hne hbdd hconn hlip hp hker hS_ne hS_bdd
  have hfid_star : infConvFidelity Ω (L u_star) f = ((τ * δ : ℝ) : EReal) := hfid_eq u_star hmin
  have hdag_fid_top : infConvFidelity Ω (L u_dag) f ≠ ⊤ := by
    rw [hdag_L]; exact (hfid.trans_lt (EReal.coe_lt_top δ)).ne
  rcases isVarRegMinimizer_iff.mp hmin with ⟨_, hstar_obj_top, _⟩
  have hstar_tv_top : tvExtended Ω p u_star ≠ ⊤ :=
    tvExtended_ne_top_of_varRegObjective_ne_top' hstar_obj_top
  have htv_le : (tvExtended Ω p u_star).toReal ≤ (tvExtended Ω p u_dag).toReal := by
    have hopt := fid_add_mul_tv_le_of_min hα_pos hmin hdag_cone hdag_tv_top hdag_fid_top
    rw [hfid_star, EReal.toReal_coe] at hopt
    have hdag_fid_le : (infConvFidelity Ω (L u_dag) f).toReal ≤ δ := by
      rwa [← hdag_L, ← EReal.coe_toReal hdag_fid_top (infConvFidelity_ne_bot Ω (L u_dag) f),
        EReal.coe_le_coe_iff] at hfid
    have hδ_lt : δ < τ * δ := by nlinarith
    nlinarith
  have hnorm1 := norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f (L u_star)
    (mul_nonneg (by linarith) hδ.le) hfid_star.le
  have hnorm2 := norm_sub_l2ToL1_le_sqrt_div hvol_pos hvol_fin f f_bar hδ.le hfid
  have hadj : -adjointL1Linfty Ω p L μ_dag (u_star - u_dag) ≤
      discrepancyRateConst Ω μ_dag τ * Real.sqrt δ := by
    calc -adjointL1Linfty Ω p L μ_dag (u_star - u_dag)
        ≤ |adjointL1Linfty Ω p L μ_dag (u_star - u_dag)| := neg_le_abs _
      _ ≤ ‖μ_dag‖ * ‖L (u_star - u_dag)‖ :=
          abs_adjointL1Linfty_apply_le_mul_norm_apply Ω p L μ_dag (u_star - u_dag)
      _ = ‖μ_dag‖ * ‖(L u_star - l2ToL1 Ω f) - (f_bar - l2ToL1 Ω f)‖ := by
          rw [map_sub, hdag_L]; congr 1; abel_nf
      _ ≤ ‖μ_dag‖ * (‖L u_star - l2ToL1 Ω f‖ + ‖f_bar - l2ToL1 Ω f‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg μ_dag)
      _ ≤ ‖μ_dag‖ * (Real.sqrt (τ * δ) / Real.sqrt (infConvCoercivityConst Ω) +
            Real.sqrt δ / Real.sqrt (infConvCoercivityConst Ω)) :=
          mul_le_mul_of_nonneg_left (add_le_add hnorm1 hnorm2) (norm_nonneg μ_dag)
      _ = discrepancyRateConst Ω μ_dag τ * Real.sqrt δ := by
          rw [discrepancyRateConst_def, Real.sqrt_mul (by linarith : 0 ≤ τ)]; ring
  rw [genBregmanDist_apply,
    ← EReal.coe_toReal hstar_tv_top (tvExtended_ne_bot Ω p u_star),
    ← EReal.coe_toReal hdag_tv_top (tvExtended_ne_bot Ω p u_dag),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- Non-asymptotic `O(σ_G + √γ)` Bregman convergence rate under Morozov's discrepancy principle
at mixed noise level `δ = σ_G² / 2 + γ`. -/
theorem genBregmanDist_le_of_discrepancyParam_mixed_noise {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1} {f : LpSpace Ω 2}
    {τ σ_G γ : ℝ} (hτ : 1 < τ) (hσ : 0 < σ_G) (hγ : 0 < γ)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    {u_dag u_star : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    (hfid : infConvFidelity Ω f_bar f ≤ ((σ_G ^ 2 / 2 + γ : ℝ) : EReal))
    (hS_bdd : BddAbove (discrepancySet Ω p L f τ (σ_G ^ 2 / 2 + γ)))
    (hmin : IsVarRegMinimizer Ω p L f
      (discrepancyParam Ω p L f τ (σ_G ^ 2 / 2 + γ)) u_star) :
    genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u_star u_dag ≤
      ((discrepancyRateConst Ω μ_dag τ * (σ_G + Real.sqrt γ) : ℝ) : EReal) := by
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  have hbound := genBregmanDist_le_of_discrepancyParam hne hbdd hconn hlip hp hτ
    (by positivity : 0 < σ_G ^ 2 / 2 + γ) hker hdag hsc hfid hS_bdd hmin
  refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
  exact mul_le_mul_of_nonneg_left (sqrt_mixed_noise_le hσ.le hγ.le)
    (discrepancyRateConst_nonneg hvol_pos hvol_fin μ_dag τ)

/-- Small-noise threshold theorem for Morozov's discrepancy principle with non-constant ground
truth `0 < tvExtended Ω p u_dag`: there exists `δ₀ > 0` such that for all `0 < σ_G`, `0 < γ` with
`σ_G² / 2 + γ ≤ δ₀` and all `f` with `infConvFidelity Ω f_bar f ≤ σ_G² / 2 + γ`, a regularised
minimiser exists at `α* = discrepancyParam Ω p L f τ (σ_G² / 2 + γ)` and every such minimiser
satisfies the explicit `O(σ_G + √γ)` Bregman bound. -/
theorem exists_threshold_genBregmanDist_le_of_discrepancyParam {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1)
    {u_dag : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (htv_pos : 0 < tvExtended Ω p u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    {τ : ℝ} (hτ : 1 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {σ_G γ : ℝ} {f : LpSpace Ω 2},
      0 < σ_G → 0 < γ → σ_G ^ 2 / 2 + γ ≤ δ₀ →
      infConvFidelity Ω f_bar f ≤ ((σ_G ^ 2 / 2 + γ : ℝ) : EReal) →
        (∃ u_star, IsVarRegMinimizer Ω p L f
          (discrepancyParam Ω p L f τ (σ_G ^ 2 / 2 + γ)) u_star) ∧
        ∀ u_star, IsVarRegMinimizer Ω p L f
            (discrepancyParam Ω p L f τ (σ_G ^ 2 / 2 + γ)) u_star →
          genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) u_star u_dag ≤
            ((discrepancyRateConst Ω μ_dag τ * (σ_G + Real.sqrt γ) : ℝ) : EReal) := by
  obtain ⟨δ₀, hδ₀_pos, hbdd_above⟩ :=
    exists_pos_bddAbove_discrepancySet hne hbdd hconn hlip hp hker hpos hdag htv_pos
      (by linarith : 0 ≤ τ)
  refine ⟨δ₀, hδ₀_pos, fun {σ_G} {γ} {f} hσ hγ hδ_le hfid ↦ ?_⟩
  have hδ_pos : 0 < σ_G ^ 2 / 2 + γ := by positivity
  have hS_bdd : BddAbove (discrepancySet Ω p L f τ (σ_G ^ 2 / 2 + γ)) :=
    hbdd_above hδ_pos hδ_le hfid
  rcases isTVMinimizingSolution_iff.mp hdag with ⟨hdag_cone, hdag_tv_top, hdag_L, _⟩
  have hS_ne : (discrepancySet Ω p L f τ (σ_G ^ 2 / 2 + γ)).Nonempty :=
    discrepancySet_nonempty hne hbdd hconn hlip hp hτ hδ_pos hker hdag_cone hdag_tv_top hdag_L
      hfid
  obtain ⟨_, hmem_star, _⟩ :=
    discrepancyParam_mem_and_infConvFidelity_eq hne hbdd hconn hlip hp hker hS_ne hS_bdd
  obtain ⟨_, u_ex, hu_ex, _⟩ := mem_discrepancySet_iff.mp hmem_star
  exact ⟨⟨u_ex, hu_ex⟩, fun u_star hu_star ↦
    genBregmanDist_le_of_discrepancyParam_mixed_noise hne hbdd hconn hlip hp hτ hσ hγ hker
      hdag hsc hfid hS_bdd hu_star⟩

/-- Asymptotic `O(σ_G + √γ)` Bregman convergence rate under Morozov's discrepancy principle along
any filter `l` with vanishing mixed noise `σ_seq → 0` and `γ_seq → 0`, for non-constant
TV-minimising ground truth `0 < tvExtended Ω p u_dag`. -/
theorem isBigO_genBregmanDist_discrepancy {ι : Type*} {l : Filter ι} {Ω : Opens Space3}
    (hne : (Ω : Set Space3).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < 3 / 2)
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1}
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1)
    {u_dag : LpSpace Ω p} {μ_dag : LpSpace Ω ∞}
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag)
    (htv_pos : 0 < tvExtended Ω p u_dag)
    (hsc : SatisfiesSourceCondition Ω p L u_dag μ_dag)
    {τ : ℝ} (hτ : 1 < τ)
    {σ_seq γ_seq : ι → ℝ} {f_seq : ι → LpSpace Ω 2} {u_seq : ι → LpSpace Ω p}
    (hσ_lim : Tendsto σ_seq l (𝓝 0)) (hγ_lim : Tendsto γ_seq l (𝓝 0))
    (hev : ∀ᶠ i in l,
      0 < σ_seq i ∧ 0 < γ_seq i ∧
      infConvFidelity Ω f_bar (f_seq i) ≤ ((σ_seq i ^ 2 / 2 + γ_seq i : ℝ) : EReal) ∧
      IsVarRegMinimizer Ω p L (f_seq i)
        (discrepancyParam Ω p L (f_seq i) τ (σ_seq i ^ 2 / 2 + γ_seq i)) (u_seq i)) :
    (fun i ↦ (genBregmanDist (tvExtended Ω p)
        (adjointL1Linfty Ω p L μ_dag) (u_seq i) u_dag).toReal) =O[l]
      (fun i ↦ σ_seq i + Real.sqrt (γ_seq i)) := by
  obtain ⟨δ₀, hδ₀_pos, hthresh⟩ :=
    exists_threshold_genBregmanDist_le_of_discrepancyParam hne hbdd hconn hlip hp hker hpos
      hdag htv_pos hsc hτ
  have hδ_lim : Tendsto (fun i ↦ σ_seq i ^ 2 / 2 + γ_seq i) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ σ_seq i ^ 2 / 2) l (𝓝 (0 ^ 2 / 2)) :=
      (hσ_lim.pow 2).div_const 2
    simpa using h1.add hγ_lim
  refine isBigO_iff.mpr ⟨discrepancyRateConst Ω μ_dag τ, ?_⟩
  filter_upwards [hev, hδ_lim.eventually (Iic_mem_nhds hδ₀_pos)] with i
    ⟨hσ, hγ, hfid, hmin⟩ hδ_le
  have hle := (hthresh hσ hγ hδ_le hfid).2 (u_seq i) hmin
  exact norm_toReal_genBregmanDist_le (add_nonneg hσ.le (Real.sqrt_nonneg _)) hsc hle

end Papers.arxiv_2108_03642
