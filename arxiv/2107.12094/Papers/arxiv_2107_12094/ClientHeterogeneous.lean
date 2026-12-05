module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Heterogeneous Client Problem (`arXiv:2107.12094`, Section 2, Appendix A)

Formalizes Section 2 (`\label{thm:schedules het}`), Example `\label{ex:counter}`, and repaired
Lemma A.2(2) (`\label{eq:lem:oli:estimate}`) from `July26.tex`.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2107_12094

section SlopeLimitsAndMarginalInverse
/-- Generalized inverse `(P')⁻¹(m)` on `ℝ \ {0}` (`July26.tex:271`). -/
noncomputable def marginalInv (P : ℝ → ℝ) (m : EReal) : EReal :=
  sInf ((fun n : ℝ ↦ (n : EReal)) '' {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)})
/-- Definitional unfolding lemma for `marginalInv`. -/
theorem marginalInv_def (P : ℝ → ℝ) (m : EReal) : marginalInv P m =
    sInf ((fun n : ℝ ↦ (n : EReal)) '' {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)}) := by
  rfl
/-- `marginalInv P` is monotone nondecreasing on `EReal` for any `P : ℝ → ℝ`. -/
theorem monotone_marginalInv (P : ℝ → ℝ) : Monotone (marginalInv P) := fun _ _ hm ↦
  sInf_le_sInf fun _ ⟨n, hn, h⟩ ↦ ⟨n, ⟨hn.1, hm.trans hn.2⟩, h⟩
private lemma exists_deriv_near {P : ℝ → ℝ} (hPs : IsPriceSchedule P) {n : ℝ} (hn : n ≠ 0)
    {s u : Set ℝ} [(𝓝[s] n).NeBot] (hu : u ∈ 𝓝 (deriv P n)) :
    ∃ x, deriv P x ∈ u ∧ x ∈ s ∧ x ≠ 0 :=
  ((((hPs.continuousOn_deriv.continuousAt (isOpen_compl_singleton.mem_nhds hn)
    ).tendsto.mono_left nhdsWithin_le_nhds).eventually hu).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hn)))).exists

section
variable {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P)
include hK hγc hP
/-- For admissible `P` (`2 ≤ K`, `0 < γc`), `deriv P` is strictly increasing on `ℝ \ {0}`. -/
theorem deriv_strictMonoOn_of_isAdmissible : StrictMonoOn (deriv P) ({0}ᶜ) :=
  let c := ((isAdmissible_two_le_iff hK hγc).mp hP).2; fun _ x _ y h ↦
  (c.deriv_lt_slope (mem_univ _) (mem_univ _) h (hP.isPriceSchedule.differentiableAt x)).trans
    (c.slope_lt_deriv (mem_univ _) (mem_univ _) h (hP.isPriceSchedule.differentiableAt y))
private lemma dl0 : Tendsto (deriv P) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) :=
  tendsto_deriv_left_zero_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
private lemma dr0 : Tendsto (deriv P) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) :=
  tendsto_deriv_right_zero_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
/-- For admissible `P` (`2 ≤ K`, `0 < γc`) and `n ≠ 0`, `leftSlopeLim P < (deriv P n : EReal)`. -/
theorem leftSlopeLim_lt_deriv {n : ℝ} (hn : n ≠ 0) :
    leftSlopeLim P < ((deriv P n : ℝ) : EReal) :=
  have h₀ : min (-1 : ℝ) (n - 1) < 0 := (min_le_left _ _).trans_lt (by norm_num)
  (by rw [leftSlopeLim_def]; exact sInf_le ⟨_, h₀, rfl⟩ : leftSlopeLim P ≤ _).trans_lt
    (EReal.coe_lt_coe_iff.mpr (deriv_strictMonoOn_of_isAdmissible hK hγc hP h₀.ne hn
      ((min_le_right _ _).trans_lt (sub_one_lt n))))
/-- For admissible `P` (`2 ≤ K`, `0 < γc`), `n ≠ 0 → (deriv P n : EReal) < rightSlopeLim P`. -/
theorem deriv_lt_rightSlopeLim {n : ℝ} (hn : n ≠ 0) :
    ((deriv P n : ℝ) : EReal) < rightSlopeLim P :=
  have h₁ : 0 < max (1 : ℝ) (n + 1) := one_pos.trans_le (le_max_left _ _)
  (EReal.coe_lt_coe_iff.mpr (deriv_strictMonoOn_of_isAdmissible hK hγc hP hn h₁.ne'
    ((lt_add_one n).trans_le (le_max_right _ _)))).trans_le (by
      rw [rightSlopeLim_def]; exact le_sSup ⟨_, h₁, rfl⟩)
/-- `deriv P n → leftSlopeLim P` in `EReal` as `n → -∞`. -/
theorem tendsto_deriv_atBot_leftSlopeLim :
    Tendsto (fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) atBot (𝓝 (leftSlopeLim P)) :=
  tendsto_order.2 ⟨fun _ h ↦ (eventually_lt_atBot 0).mono fun _ (hn : _ < 0) ↦ h.trans_le (by
      rw [leftSlopeLim_def]; exact sInf_le ⟨_, hn, rfl⟩), fun _ b ↦ by
    rw [gt_iff_lt, leftSlopeLim_def, sInf_lt_iff] at b; obtain ⟨_, ⟨n₀, h₀, rfl⟩, nb⟩ := b
    exact (eventually_le_atBot n₀).mono fun _ n ↦ (EReal.coe_le_coe_iff.mpr
      ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn (n.trans_lt h₀).ne h₀.ne
        n)).trans_lt nb⟩
/-- `deriv P n → rightSlopeLim P` in `EReal` as `n → +∞`. -/
theorem tendsto_deriv_atTop_rightSlopeLim :
    Tendsto (fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) atTop (𝓝 (rightSlopeLim P)) :=
  tendsto_order.2 ⟨fun _ a ↦ by
    rw [rightSlopeLim_def, lt_sSup_iff] at a; obtain ⟨_, ⟨n₀, h₀, rfl⟩, an⟩ := a
    exact (eventually_ge_atTop n₀).mono fun _ n ↦ an.trans_le (EReal.coe_le_coe_iff.mpr
      ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn h₀.ne' (h₀.trans_le n).ne' n)),
    fun _ h ↦ (eventually_gt_atTop 0).mono fun _ (hn : 0 < _) ↦
      (by rw [rightSlopeLim_def]; exact le_sSup ⟨_, hn, rfl⟩ : _ ≤ rightSlopeLim P).trans_lt h⟩
private lemma deriv_lt_limUnder_left_zero {n : ℝ} (hn : n < 0) :
    deriv P n < limUnder (𝓝[<] 0) (deriv P) :=
  let h := deriv_strictMonoOn_of_isAdmissible hK hγc hP; have h2 : n / 2 < 0 := by linarith
  (h hn.ne h2.ne (by linarith)).trans_le (ge_of_tendsto (dl0 hK hγc hP)
    (eventually_of_mem (Ioo_mem_nhdsLT h2) fun _ t ↦ h.monotoneOn h2.ne t.2.ne t.1.le))
private lemma limUnder_right_zero_lt_deriv {n : ℝ} (hn : 0 < n) :
    limUnder (𝓝[>] 0) (deriv P) < deriv P n :=
  let h := deriv_strictMonoOn_of_isAdmissible hK hγc hP; have h2 : 0 < n / 2 := by linarith
  (le_of_tendsto (dr0 hK hγc hP) (eventually_of_mem (Ioo_mem_nhdsGT h2) fun _ t ↦
    h.monotoneOn t.1.ne' h2.ne' t.2.le)).trans_lt (h h2.ne' hn.ne' (by linarith))
/-- Strict lower bound `leftSlopeLim P < (P'(0-) : EReal)` for admissible `P` (`2 ≤ K`). -/
theorem leftSlopeLim_lt_leftZeroDeriv :
    leftSlopeLim P < ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) :=
  (leftSlopeLim_lt_deriv hK hγc hP (by norm_num : (-1 : ℝ) ≠ 0)).trans
    (EReal.coe_lt_coe_iff.mpr (deriv_lt_limUnder_left_zero hK hγc hP (by norm_num)))
/-- Non-strict lower bound `leftSlopeLim P ≤ (P'(0-) : EReal)`. -/
theorem leftSlopeLim_le_leftZeroDeriv :
    leftSlopeLim P ≤ ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) :=
  (leftSlopeLim_lt_leftZeroDeriv hK hγc hP).le
/-- Strict upper bound `(P'(0+) : EReal) < rightSlopeLim P` for admissible `P` (`2 ≤ K`). -/
theorem rightZeroDeriv_lt_rightSlopeLim :
    ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) < rightSlopeLim P :=
  (EReal.coe_lt_coe_iff.mpr (limUnder_right_zero_lt_deriv hK hγc hP one_pos)).trans
    (deriv_lt_rightSlopeLim hK hγc hP one_ne_zero)
/-- Non-strict upper bound `(P'(0+) : EReal) ≤ rightSlopeLim P`. -/
theorem rightZeroDeriv_le_rightSlopeLim :
    ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) ≤ rightSlopeLim P :=
  (rightZeroDeriv_lt_rightSlopeLim hK hγc hP).le
/-- Left-to-right zero derivative inequality `P'(0-) ≤ P'(0+)` for admissible `P` (`2 ≤ K`). -/
theorem leftZeroDeriv_le_rightZeroDeriv :
    limUnder (𝓝[<] 0) (deriv P) ≤ limUnder (𝓝[>] 0) (deriv P) :=
  limUnder_deriv_left_le_right_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
/-- `marginalInv P m = ⊥` whenever `m ≤ leftSlopeLim P`. -/
theorem marginalInv_of_le_leftSlopeLim {m : EReal} (hm : m ≤ leftSlopeLim P) :
    marginalInv P m = ⊥ := (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦
  have hn : min (-1 : ℝ) (y - 1) < 0 := (min_le_left _ _).trans_lt (by norm_num)
  (show marginalInv P m ≤ ((min (-1 : ℝ) (y - 1) : ℝ) : EReal) from marginalInv_def P m ▸
    sInf_le ⟨_, ⟨hn.ne, hm.trans (leftSlopeLim_lt_deriv hK hγc hP hn.ne).le⟩, rfl⟩).trans_lt
    (EReal.coe_lt_coe_iff.mpr ((min_le_right _ _).trans_lt (sub_one_lt y)))
/-- `marginalInv P m = ⊤` whenever `rightSlopeLim P ≤ m`. -/
theorem marginalInv_of_rightSlopeLim_le {m : EReal} (hm : rightSlopeLim P ≤ m) :
    marginalInv P m = ⊤ := by
  have he : {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)} = ∅ := eq_empty_of_forall_notMem
    fun _ ⟨hn, h⟩ ↦ (deriv_lt_rightSlopeLim hK hγc hP hn).not_ge (hm.trans h)
  rw [marginalInv_def, he, image_empty, sInf_empty]
/-- `marginalInv P m = 0` whenever `m` lies in `[P'(0-), P'(0+)]`. -/
theorem marginalInv_of_mem_Icc_zeroDeriv {m : EReal}
    (hmL : ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) ≤ m)
    (hmR : m ≤ ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) : marginalInv P m = 0 := by
  rw [marginalInv_def]
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (le_sInf fun _ ⟨_, ⟨hx, h⟩, e⟩ ↦
    e ▸ EReal.coe_nonneg.mpr ((lt_or_gt_of_ne hx).resolve_left fun h0 ↦
      (deriv_lt_limUnder_left_zero hK hγc hP h0).not_ge
        (EReal.coe_le_coe_iff.mp (hmL.trans h))).le)
  obtain ⟨ε, hε0, hε⟩ := EReal.exists_between_coe_real hlt
  exact hε.not_ge (sInf_le ⟨ε, ⟨(EReal.coe_pos.mp hε0).ne', hmR.trans (EReal.coe_le_coe_iff.mpr
    (limUnder_right_zero_lt_deriv hK hγc hP (EReal.coe_pos.mp hε0)).le)⟩, rfl⟩)
/-- `(marginalInv P m).toReal = 0` when `m ∈ [P'(0-), P'(0+)]`. -/
theorem toReal_marginalInv_eq_zero_of_mem_Icc {m : ℝ}
    (hm : m ∈ Set.Icc (limUnder (𝓝[<] 0) (deriv P)) (limUnder (𝓝[>] 0) (deriv P))) :
    (marginalInv P (m : EReal)).toReal = 0 := by
  rw [marginalInv_of_mem_Icc_zeroDeriv hK hγc hP (EReal.coe_le_coe_iff.mpr hm.1)
    (EReal.coe_le_coe_iff.mpr hm.2), EReal.toReal_zero]
/-- At any nonzero point `n ≠ 0`, `marginalInv P (deriv P n : EReal) = (n : EReal)`. -/
theorem marginalInv_deriv {n : ℝ} (hn : n ≠ 0) :
    marginalInv P ((deriv P n : ℝ) : EReal) = (n : EReal) :=
  marginalInv_def P _ ▸ le_antisymm (sInf_le ⟨n, ⟨hn, le_rfl⟩, rfl⟩)
    (le_sInf fun _ ⟨_, ⟨hx, h⟩, e⟩ ↦ e ▸ EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦
      (deriv_strictMonoOn_of_isAdmissible hK hγc hP hx hn hlt).not_ge
        (EReal.coe_le_coe_iff.mp h)))
/-- If `m ∈ (leftSlopeLim P, P'(0-))`, there exists `n < 0` with `(deriv P n : EReal) = m`. -/
theorem exists_neg_deriv_eq_of_mem_Ioo {m : EReal} (hmL : leftSlopeLim P < m)
    (hmR : m < ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)) :
    ∃ n < 0, ((deriv P n : ℝ) : EReal) = m := by
  have hr := EReal.coe_toReal (hmR.trans (EReal.coe_lt_top _)).ne (bot_le.trans_lt hmL).ne'
  obtain ⟨n₂, h2g, h20⟩ := (((dl0 hK hγc hP).eventually (Ioi_mem_nhds
    (EReal.coe_lt_coe_iff.mp (hr.symm ▸ hmR)))).and eventually_mem_nhdsWithin).exists
  obtain ⟨n₁, h1l, h12⟩ := (((tendsto_deriv_atBot_leftSlopeLim hK hγc hP).eventually
    (Iio_mem_nhds hmL)).and (eventually_le_atBot n₂)).exists
  obtain ⟨n, hm, hd⟩ := intermediate_value_Icc h12
    (hP.isPriceSchedule.continuousOn_deriv.mono fun _ hx ↦ (hx.2.trans_lt h20).ne)
    ⟨EReal.coe_le_coe_iff.mp (hr.symm ▸ h1l.le), h2g.le⟩
  exact ⟨n, hm.2.trans_lt h20, by rw [← hr, hd]⟩
/-- If `m ∈ (P'(0+), rightSlopeLim P)`, there exists `n > 0` with `(deriv P n : EReal) = m`. -/
theorem exists_pos_deriv_eq_of_mem_Ioo {m : EReal}
    (hmL : ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) < m) (hmR : m < rightSlopeLim P) :
    ∃ n > 0, ((deriv P n : ℝ) : EReal) = m := by
  have hr := EReal.coe_toReal (hmR.trans_le le_top).ne ((EReal.bot_lt_coe _).trans hmL).ne'
  obtain ⟨n₁, h1l, h10⟩ := (((dr0 hK hγc hP).eventually (Iio_mem_nhds
    (EReal.coe_lt_coe_iff.mp (hr.symm ▸ hmL)))).and eventually_mem_nhdsWithin).exists
  obtain ⟨n₂, h2g, h12⟩ := (((tendsto_deriv_atTop_rightSlopeLim hK hγc hP).eventually
    (Ioi_mem_nhds hmR)).and (eventually_ge_atTop n₁)).exists
  obtain ⟨n, hm, hd⟩ := intermediate_value_Icc h12
    (hP.isPriceSchedule.continuousOn_deriv.mono fun _ hx ↦ (h10.trans_le hx.1).ne')
    ⟨h1l.le, EReal.coe_le_coe_iff.mp (hr.symm ▸ h2g.le)⟩
  exact ⟨n, h10.trans_le hm.1, by rw [← hr, hd]⟩
/-- For `leftSlopeLim P < m`, `marginalInv P m ≠ ⊥`. -/
theorem marginalInv_ne_bot_of_mem_Ioo {m : EReal} (hmL : leftSlopeLim P < m) :
    marginalInv P m ≠ ⊥ := (lt_or_ge m ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)).elim
  (fun h ↦ let ⟨n, hn, hd⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hP hmL h
    hd ▸ marginalInv_deriv hK hγc hP hn.ne ▸ EReal.coe_ne_bot n)
  fun h ↦ ((by simp : (⊥ : EReal) < 0).trans_le ((marginalInv_of_mem_Icc_zeroDeriv hK hγc hP
    le_rfl (EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP))) ▸
    monotone_marginalInv P h)).ne'
/-- For `m < rightSlopeLim P`, `marginalInv P m ≠ ⊤`. -/
theorem marginalInv_ne_top_of_mem_Ioo {m : EReal} (hmR : m < rightSlopeLim P) :
    marginalInv P m ≠ ⊤ := (le_or_gt m ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)).elim
  (fun h ↦ ((monotone_marginalInv P h).trans_lt ((marginalInv_of_mem_Icc_zeroDeriv hK hγc hP
    (EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)) le_rfl).symm ▸
    EReal.zero_lt_top)).ne)
  fun h ↦ let ⟨n, hn, hd⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hP h hmR
    hd ▸ marginalInv_deriv hK hγc hP hn.ne' ▸ EReal.coe_ne_top n
private lemma marginalInv_eq_coe_of_not_Icc {m : EReal}
    (hm : m ∈ Ioo (leftSlopeLim P) (rightSlopeLim P)) (hnm : m ∉ Icc ((limUnder (𝓝[<] 0)
      (deriv P) : ℝ) : EReal) ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) :
    ∃ n : ℝ, n ≠ 0 ∧ ((deriv P n : ℝ) : EReal) = m ∧ marginalInv P m = (n : EReal) := by
  rcases not_and_or.mp hnm with h | h
  · obtain ⟨n, hn, hd⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hP hm.1 (not_le.mp h)
    exact ⟨n, hn.ne, hd, hd ▸ marginalInv_deriv hK hγc hP hn.ne⟩
  · obtain ⟨n, hn, hd⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hP (not_le.mp h) hm.2
    exact ⟨n, hn.ne', hd, hd ▸ marginalInv_deriv hK hγc hP hn.ne'⟩
private lemma deriv_toReal_marginalInv_of_ne_zero {m : ℝ} (hmL : leftSlopeLim P < (m : EReal))
    (hmR : (m : EReal) < rightSlopeLim P) (hn : (marginalInv P (m : EReal)).toReal ≠ 0) :
    deriv P (marginalInv P (m : EReal)).toReal = m :=
  let ⟨_, _, hdx, hmx⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP ⟨hmL, hmR⟩ fun hm ↦
    hn (by rw [marginalInv_of_mem_Icc_zeroDeriv hK hγc hP hm.1 hm.2, EReal.toReal_zero])
  EReal.coe_eq_coe_iff.mp (hmx ▸ EReal.toReal_coe _ ▸ hdx)
/-- Strict monotonicity of `marginalInv P` off `[P'(0-), P'(0+)]`. -/
theorem strictMonoOn_marginalInv_of_strict :
    StrictMonoOn (marginalInv P) (Set.Ioo (leftSlopeLim P) (rightSlopeLim P) \
      Set.Icc ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)
        ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) := fun _ h₁ _ h₂ hlt ↦
  let ⟨_, hn₁, hd₁, hr₁⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP h₁.1 h₁.2
  let ⟨_, hn₂, hd₂, hr₂⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP h₂.1 h₂.2
  hr₁ ▸ hr₂ ▸ EReal.coe_lt_coe_iff.mpr (not_le.mp fun hle ↦ hlt.not_ge (hd₁ ▸ hd₂ ▸
    EReal.coe_le_coe_iff.mpr ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn
      hn₂ hn₁ hle)))
/-- `(marginalInv P (m : EReal)).toReal` is continuous on `(leftSlopeLim P, rightSlopeLim P)`. -/
theorem continuousOn_toReal_marginalInv :
    ContinuousOn (fun m : ℝ ↦ (marginalInv P (m : EReal)).toReal)
      {m : ℝ | leftSlopeLim P < (m : EReal) ∧ (m : EReal) < rightSlopeLim P} := fun _ hm ↦
  let s := {m : ℝ | leftSlopeLim P < (m : EReal) ∧ (m : EReal) < rightSlopeLim P}
  have himg : (fun m : ℝ ↦ (marginalInv P (m : EReal)).toReal) '' s = univ :=
    eq_univ_iff_forall.mpr fun n ↦ (eq_or_ne n 0).elim (fun h0 ↦ ⟨limUnder (𝓝[<] 0) (deriv P),
      ⟨leftSlopeLim_lt_leftZeroDeriv hK hγc hP, (EReal.coe_le_coe_iff.mpr
        (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)).trans_lt
        (rightZeroDeriv_lt_rightSlopeLim hK hγc hP)⟩, h0.symm ▸
        toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hP
          ⟨le_rfl, leftZeroDeriv_le_rightZeroDeriv hK hγc hP⟩⟩)
      fun hn ↦ ⟨deriv P n, ⟨leftSlopeLim_lt_deriv hK hγc hP hn,
        deriv_lt_rightSlopeLim hK hγc hP hn⟩,
        (congrArg EReal.toReal (marginalInv_deriv hK hγc hP hn)).trans (EReal.toReal_coe n)⟩
  (continuousAt_of_monotoneOn_of_image_mem_nhds (s := s) (fun _ h₁ _ h₂ h ↦
      EReal.toReal_le_toReal (monotone_marginalInv P (EReal.coe_le_coe_iff.mpr h))
        (marginalInv_ne_bot_of_mem_Ioo hK hγc hP h₁.1)
        (marginalInv_ne_top_of_mem_Ioo hK hγc hP h₂.2))
    ((isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds hm)
    (himg ▸ univ_mem)).continuousWithinAt
/-- `marginalInv P` is continuous on `Set.Ioo (leftSlopeLim P) (rightSlopeLim P)`. -/
theorem continuousOn_marginalInv :
    ContinuousOn (marginalInv P) (Set.Ioo (leftSlopeLim P) (rightSlopeLim P)) :=
  ((continuous_coe_real_ereal.continuousOn.comp (continuousOn_toReal_marginalInv hK hγc hP)
    fun _ _ ↦ mem_univ _).comp (EReal.continuousOn_toReal.mono fun _ hm h ↦ h.elim (fun e ↦
      (e ▸ hm.1).not_ge bot_le) fun e ↦ (e ▸ hm.2).not_ge le_top) fun _ hm ↦ by dsimp; rwa
      [EReal.coe_toReal (hm.2.trans_le le_top).ne (bot_le.trans_lt hm.1).ne']).congr fun _ hm ↦
    by dsimp only [Function.comp_apply]; rw [EReal.coe_toReal (hm.2.trans_le le_top).ne
      (bot_le.trans_lt hm.1).ne', EReal.coe_toReal (marginalInv_ne_top_of_mem_Ioo hK hγc hP hm.2)
      (marginalInv_ne_bot_of_mem_Ioo hK hγc hP hm.1)]
private lemma marginalInv_lt_iff_lt_deriv {ℓ n : ℝ} (hn : n ≠ 0) :
    marginalInv P (ℓ : EReal) < (n : EReal) ↔ (ℓ : EReal) < ((deriv P n : ℝ) : EReal) :=
  ⟨fun h ↦ EReal.coe_lt_coe_iff.mpr (not_le.mp fun e ↦ h.not_ge ((marginalInv_deriv hK hγc hP
    hn).symm.trans_le (monotone_marginalInv P (EReal.coe_le_coe_iff.mpr e)))), fun hlt ↦ by
    obtain ⟨x, hxd, hxn, hx0⟩ := exists_deriv_near hP.isPriceSchedule hn (s := Iio n)
      (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hlt))
    exact (by rw [marginalInv_def]; exact sInf_le ⟨x, ⟨hx0, EReal.coe_le_coe_iff.mpr hxd.le⟩,
      rfl⟩ : marginalInv P (ℓ : EReal) ≤ (x : EReal)).trans_lt (EReal.coe_lt_coe_iff.mpr hxn)⟩
private lemma lt_marginalInv_iff_deriv_lt {r n : ℝ} (hn : n ≠ 0) :
    (n : EReal) < marginalInv P (r : EReal) ↔ ((deriv P n : ℝ) : EReal) < (r : EReal) :=
  ⟨fun h ↦ EReal.coe_lt_coe_iff.mpr (not_le.mp fun e ↦ h.not_ge ((monotone_marginalInv P
    (EReal.coe_le_coe_iff.mpr e)).trans_eq (marginalInv_deriv hK hγc hP hn))), fun hlt ↦ by
    obtain ⟨x, hxd, hnx, hx0⟩ := exists_deriv_near hP.isPriceSchedule hn (s := Ioi n)
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hlt))
    rw [marginalInv_def]; refine (EReal.coe_lt_coe_iff.mpr hnx).trans_le (le_sInf ?_)
    rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (not_lt.mp fun hzx ↦ (hxd.trans_le (EReal.coe_le_coe_iff.mp
      hzr)).not_ge ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn hz hx0 hzx.le))⟩
private lemma convex_deriv_mul_sub_le {x n : ℝ} (hx : x ≠ 0) :
    deriv P x * (n - x) ≤ P n - P x ∧ (n ≠ x → deriv P x * (n - x) < P n - P x) :=
  have hPs := hP.isPriceSchedule; have hc := ((isAdmissible_two_le_iff hK hγc).mp hP).2
  have hlt (hne : n ≠ x) : deriv P x * (n - x) < P n - P x := (lt_or_gt_of_ne hne).elim
    (fun h ↦ by linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp (slope_def_field P n x ▸
      hc.slope_lt_deriv (mem_univ n) (mem_univ x) h (hPs.differentiableAt hx))])
    fun h ↦ (lt_div_iff₀ (sub_pos.mpr h)).mp (slope_def_field P x n ▸
      hc.deriv_lt_slope (mem_univ x) (mem_univ n) h (hPs.differentiableAt hx))
  ⟨(eq_or_ne n x).elim (fun e ↦ by simp [e]) fun h ↦ (hlt h).le, hlt⟩
private lemma convex_zero_mul_le {m n : ℝ} (hL : limUnder (𝓝[<] 0) (deriv P) ≤ m)
    (hR : m ≤ limUnder (𝓝[>] 0) (deriv P)) : m * n ≤ P n - P 0 ∧ (n ≠ 0 → m * n < P n - P 0) :=
  have hPs := hP.isPriceSchedule
  have hlt (hn : n ≠ 0) : m * n < P n - P 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨_, hc, he⟩ := exists_deriv_eq_slope P h hPs.continuous.continuousOn
        fun _ z ↦ (hPs.differentiableAt z.2.ne).differentiableWithinAt
      linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp (he ▸ deriv_lt_limUnder_left_zero hK hγc hP
        hc.2), mul_le_mul_of_nonpos_right hL h.le]
    · obtain ⟨_, hc, he⟩ := exists_deriv_eq_slope P h hPs.continuous.continuousOn
        fun _ z ↦ (hPs.differentiableAt z.1.ne').differentiableWithinAt
      linarith [(lt_div_iff₀ (sub_pos.mpr h)).mp (he ▸ limUnder_right_zero_lt_deriv hK hγc hP
        hc.1), mul_le_mul_of_nonneg_right hR h.le]
  ⟨(eq_or_ne n 0).elim (fun e ↦ by simp [e]) fun h ↦ (hlt h).le, hlt⟩
end
end SlopeLimitsAndMarginalInverse

section HeterogeneousClientTheorem28
/-- Compatibility lower threshold `\ol \ell = \max_k \ell_k` (`\label{eq:ol:lr}`). -/
noncomputable def compatLeftLim {K : ℕ} (P : Fin K → ℝ → ℝ) : EReal := ⨆ k, leftSlopeLim (P k)
/-- Definitional unfolding lemma for `compatLeftLim`. -/
theorem compatLeftLim_def {K : ℕ} (P : Fin K → ℝ → ℝ) :
    compatLeftLim P = ⨆ k : Fin K, leftSlopeLim (P k) := by rfl
/-- Compatibility upper threshold `\ol r = \min_k r_k` (`\label{eq:ol:lr}`). -/
noncomputable def compatRightLim {K : ℕ} (P : Fin K → ℝ → ℝ) : EReal := ⨅ k, rightSlopeLim (P k)
/-- Definitional unfolding lemma for `compatRightLim`. -/
theorem compatRightLim_def {K : ℕ} (P : Fin K → ℝ → ℝ) :
    compatRightLim P = ⨅ k : Fin K, rightSlopeLim (P k) := by rfl
private lemma leftSlopeLim_le_compat {K : ℕ} (P : Fin K → ℝ → ℝ) (k : Fin K) :
    leftSlopeLim (P k) ≤ compatLeftLim P := compatLeftLim_def P ▸ le_iSup (leftSlopeLim ∘ P) k
private lemma compat_le_rightSlopeLim {K : ℕ} (P : Fin K → ℝ → ℝ) (k : Fin K) :
    compatRightLim P ≤ rightSlopeLim (P k) := compatRightLim_def P ▸ iInf_le (rightSlopeLim ∘ P) k
private lemma exists_argmax_compatLeftLim {K : ℕ} (hK : 1 ≤ K) (P : Fin K → ℝ → ℝ) :
    ∃ k₁ : Fin K, compatLeftLim P = leftSlopeLim (P k₁) :=
  let ⟨k₁, _, hk₁⟩ := Finset.exists_max_image Finset.univ (leftSlopeLim ∘ P) ⟨⟨0, hK⟩, by simp⟩
  ⟨k₁, le_antisymm (iSup_le fun k ↦ hk₁ k (Finset.mem_univ k)) (leftSlopeLim_le_compat P k₁)⟩
private lemma exists_argmin_compatRightLim {K : ℕ} (hK : 1 ≤ K) (P : Fin K → ℝ → ℝ) :
    ∃ k₂ : Fin K, compatRightLim P = rightSlopeLim (P k₂) :=
  let ⟨k₂, _, hk₂⟩ := Finset.exists_min_image Finset.univ (rightSlopeLim ∘ P) ⟨⟨0, hK⟩, by simp⟩
  ⟨k₂, le_antisymm (compat_le_rightSlopeLim P k₂) (le_iInf fun k ↦ hk₂ k (Finset.mem_univ k))⟩
private lemma continuousOn_sum_fin {K : ℕ} {f : Fin K → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ k, ContinuousOn (f k) s) : ContinuousOn (fun m ↦ ∑ k, f k m) s :=
  Finset.induction (by simpa using continuousOn_const)
    (fun a _ ha ih ↦ by simpa [Finset.sum_insert ha] using (hf a).fun_add ih) Finset.univ
private noncomputable def hetYield (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (m : ℝ) : ℝ :=
  m + γc * ∑ k : Fin K, (marginalInv (P k) (m : EReal)).toReal
private noncomputable def hetMarginal (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P ∧
      hetYield K γc P m = y then Classical.choose h else 0
private lemma sum_update_apply {K : ℕ} (P : Fin K → ℝ → ℝ) (f : Fin K → ℝ) (k : Fin K) (a : ℝ) :
    ∑ j : Fin K, P j (Function.update f k a j) = ∑ j : Fin K, P j (f j) - P k (f k) + P k a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun j ↦
    P j (f j)) (Finset.mem_univ k), Function.update_self, Finset.sum_congr rfl fun j hj ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring

section
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hP : ∀ k : Fin K, IsAdmissible K γc (P k))
include hK hγc hP
private lemma toReal_marginalInv_mono_of_compat (k : Fin K) {a b : ℝ} (hab : a ≤ b)
    (haL : compatLeftLim P < (a : EReal)) (hbR : (b : EReal) < compatRightLim P) :
    (marginalInv (P k) (a : EReal)).toReal ≤ (marginalInv (P k) (b : EReal)).toReal :=
  EReal.toReal_le_toReal (monotone_marginalInv (P k) (EReal.coe_le_coe_iff.mpr hab))
    (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP k) ((leftSlopeLim_le_compat P k).trans_lt haL))
    (marginalInv_ne_top_of_mem_Ioo hK hγc (hP k) (hbR.trans_le (compat_le_rightSlopeLim P k)))
private lemma hetYield_strictMonoOn : StrictMonoOn (hetYield K γc P)
    {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P} := fun _ h₁ _ h₂ h ↦
  by dsimp [hetYield]; linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun k _ ↦ toReal_marginalInv_mono_of_compat hK hγc hP k h.le h₁.1 h₂.2) hγc.le]
private lemma hetYield_surj (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    ∃ m : ℝ, compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P ∧
      hetYield K γc P m = y := by
  obtain ⟨m₀, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real hlim
  obtain ⟨k₁, hk₁⟩ := exists_argmax_compatLeftLim (by omega : 1 ≤ K) P
  obtain ⟨k₂, hk₂⟩ := exists_argmin_compatRightLim (by omega : 1 ≤ K) P
  let M k := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
  obtain ⟨n₁, hd₁, hn₁, hb₁⟩ := (((tendsto_deriv_atBot_leftSlopeLim hK hγc (hP k₁)).eventually
    (Iio_mem_nhds (hk₁ ▸ hm₀L))).and ((eventually_lt_atBot (0 : ℝ)).and
      (eventually_le_atBot ((y - m₀ - γc * M k₁) / γc)))).exists
  obtain ⟨n₂, hd₂, hn₂, hb₂⟩ := (((tendsto_deriv_atTop_rightSlopeLim hK hγc (hP k₂)).eventually
    (Ioi_mem_nhds (hk₂ ▸ hm₀R))).and ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_ge_atTop ((y - m₀ - γc * M k₂) / γc)))).exists
  have hm₁ := hk₁ ▸ leftSlopeLim_lt_deriv hK hγc (hP k₁) hn₁.ne
  have hm₂ := hk₂ ▸ deriv_lt_rightSlopeLim hK hγc (hP k₂) hn₂.ne'
  have hle₁ := EReal.coe_le_coe_iff.mp hd₁.le; have hge₂ := EReal.coe_le_coe_iff.mp hd₂.le
  let s := {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P}
  have hsub : Icc (deriv (P k₁) n₁) (deriv (P k₂) n₂) ⊆ s := fun _ ⟨h1, h2⟩ ↦
    ⟨hm₁.trans_le (EReal.coe_le_coe_iff.mpr h1), (EReal.coe_le_coe_iff.mpr h2).trans_lt hm₂⟩
  have hL : hetYield K γc P (deriv (P k₁) n₁) ≤ y := by
    dsimp [hetYield]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
      marginalInv_deriv hK hγc (hP k₁) hn₁.ne, EReal.toReal_coe]
    nlinarith [(le_div_iff₀ hγc).mp hb₁, Finset.sum_le_sum (s := Finset.univ.erase k₁) fun j _ ↦
      toReal_marginalInv_mono_of_compat hK hγc hP j hle₁ hm₁ hm₀R]
  have hR : y ≤ hetYield K γc P (deriv (P k₂) n₂) := by
    dsimp [hetYield]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₂),
      marginalInv_deriv hK hγc (hP k₂) hn₂.ne', EReal.toReal_coe]
    nlinarith [(div_le_iff₀ hγc).mp hb₂, Finset.sum_le_sum (s := Finset.univ.erase k₂) fun j _ ↦
      toReal_marginalInv_mono_of_compat hK hγc hP j hge₂ hm₀L hm₂]
  have hcont : ContinuousOn (hetYield K γc P) s := continuousOn_id.add (continuousOn_const.mul
    (continuousOn_sum_fin fun k ↦ (continuousOn_toReal_marginalInv hK hγc (hP k)).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨(leftSlopeLim_le_compat P k).trans_lt h1,
        h2.trans_le (compat_le_rightSlopeLim P k)⟩))
  let ⟨m, hm, hm_eq⟩ := intermediate_value_Icc (hle₁.trans hge₂) (hcont.mono hsub) ⟨hL, hR⟩
  exact ⟨m, (hsub hm).1, (hsub hm).2, hm_eq⟩
private lemma hetMarginal_spec (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    compatLeftLim P < (hetMarginal K γc P y : EReal) ∧ (hetMarginal K γc P y : EReal) <
      compatRightLim P ∧ hetYield K γc P (hetMarginal K γc P y) = y := by
  classical
  have hex := hetYield_surj hK hγc hP hlim y
  simpa [hetMarginal, dite_eq_left_of_eq_true (eq_true hex)] using Classical.choose_spec hex
private lemma hetMarginal_eq_of_mem (hlim : compatLeftLim P < compatRightLim P) {m y : ℝ}
    (hmL : compatLeftLim P < (m : EReal)) (hmR : (m : EReal) < compatRightLim P)
    (hy : hetYield K γc P m = y) : hetMarginal K γc P y = m :=
  let h := hetMarginal_spec hK hγc hP hlim y
  (hetYield_strictMonoOn hK hγc hP).injOn ⟨h.1, h.2.1⟩ ⟨hmL, hmR⟩ (h.2.2.trans hy.symm)
private lemma hetMarginal_strictMono (hlim : compatLeftLim P < compatRightLim P) :
    StrictMono (hetMarginal K γc P) := fun y₁ y₂ _ ↦ by
  have h1 := hetMarginal_spec hK hγc hP hlim y₁; have h2 := hetMarginal_spec hK hγc hP hlim y₂
  by_contra! hle; linarith [(hetYield_strictMonoOn hK hγc hP).monotoneOn
    ⟨h2.1, h2.2.1⟩ ⟨h1.1, h1.2.1⟩ hle, h1.2.2, h2.2.2]
private lemma hetMarginal_isMaxOn_and_unique (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    let n_opt : Fin K → ℝ := fun k ↦ (marginalInv (P k) (hetMarginal K γc P y : EReal)).toReal
    IsMaxOn (clientPayoff K γc P y) univ n_opt ∧
      ∀ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n → n = n_opt := by
  intro n_opt; have hsp := hetMarginal_spec hK hγc hP hlim y; let m := hetMarginal K γc P y
  have hterm (n : Fin K → ℝ) (k : Fin K) : m * (n k - n_opt k) ≤ P k (n k) - P k (n_opt k) ∧
      (n k ≠ n_opt k → m * (n k - n_opt k) < P k (n k) - P k (n_opt k)) := by
    have hmL := (leftSlopeLim_le_compat P k).trans_lt hsp.1
    have hmR := hsp.2.1.trans_le (compat_le_rightSlopeLim P k)
    rcases eq_or_ne (n_opt k) 0 with hk0 | hkne
    · have hmIcc : (m : EReal) ∈ Icc ((limUnder (𝓝[<] 0) (deriv (P k)) : ℝ) : EReal)
          ((limUnder (𝓝[>] 0) (deriv (P k)) : ℝ) : EReal) := by_contra fun hnm ↦
        let ⟨_, hx, _, hmx⟩ := marginalInv_eq_coe_of_not_Icc hK hγc (hP k) ⟨hmL, hmR⟩ hnm
        hx (hk0 ▸ by dsimp [n_opt, m]; rw [hmx, EReal.toReal_coe])
      simpa [hk0] using convex_zero_mul_le hK hγc (hP k) (n := n k)
        (EReal.coe_le_coe_iff.mp hmIcc.1) (EReal.coe_le_coe_iff.mp hmIcc.2)
    · have hd : deriv (P k) (n_opt k) = m :=
        deriv_toReal_marginalInv_of_ne_zero hK hγc (hP k) hmL hmR hkne
      exact hd ▸ convex_deriv_mul_sub_le hK hγc (hP k) hkne (n := n k)
  have hdiff (n : Fin K → ℝ) : clientPayoff K γc P y n_opt - clientPayoff K γc P y n =
      (∑ k, (P k (n k) - P k (n_opt k) - m * (n k - n_opt k))) +
        (γc / 2) * (∑ k, n k - ∑ k, n_opt k) ^ 2 := by
    have hy_eq : y = m + γc * ∑ k, n_opt k := hsp.2.2.symm
    simp only [clientPayoff_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_eq]; ring
  refine ⟨fun n _ ↦ sub_nonneg.mp (hdiff n ▸ add_nonneg (Finset.sum_nonneg fun k _ ↦
      sub_nonneg.mpr (hterm n k).1) (by positivity)), fun n hn ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  exact (hdiff n ▸ add_pos_of_pos_of_nonneg ((sub_pos.mpr ((hterm n k₀).2 hk₀)).trans_le
    (Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hterm n k).1) (Finset.mem_univ k₀)))
    (by positivity)).not_ge (sub_nonpos.mpr (hn (mem_univ n_opt)))
/-- **Theorem 2.8 (`\label{thm:schedules het}`)**: compatibility via limiting slopes. -/
theorem areCompatible_iff_slopeLims :
    AreCompatible K γc P ↔ compatLeftLim P < compatRightLim P := by
  refine ⟨fun hcomp ↦ ?_, fun hlim ↦ areCompatible_iff.mpr
    ⟨hP, 0, _, (hetMarginal_isMaxOn_and_unique hK hγc hP hlim 0).1⟩⟩
  obtain ⟨_, ybar, nbar, hnbar⟩ := areCompatible_iff.mp hcomp
  let m := ybar - γc * ∑ j : Fin K, nbar j
  have hmem (k : Fin K) :
      leftSlopeLim (P k) < (m : EReal) ∧ (m : EReal) < rightSlopeLim (P k) := by
    have hineq (t : ℝ) : m * t - (γc / 2) * t ^ 2 ≤ P k (nbar k + t) - P k (nbar k) := by
      have hn' := hnbar (mem_univ (Function.update nbar k (nbar k + t)))
      simp only [clientPayoff_apply, sum_update_apply (fun _ x ↦ x), sum_update_apply P,
        Set.mem_ofPred_eq] at hn'; dsimp [m]; nlinarith
    have hPs := (hP k).isPriceSchedule; have hc := ((isAdmissible_two_le_iff hK hγc).mp (hP k)).2
    rcases eq_or_ne (nbar k) 0 with hk0 | hk0
    · rw [hk0] at hineq; simp only [zero_add] at hineq
      have hmt (S : Set ℝ) : Tendsto (fun t : ℝ ↦ m - (γc / 2) * t) (𝓝[S] 0) (𝓝 m) := by
        simpa using (tendsto_const_nhds (x := m)).sub
          ((tendsto_const_nhds (x := γc / 2)).mul (continuousWithinAt_id (s := S) (x := 0)))
      have hL : limUnder (𝓝[<] 0) (deriv (P k)) ≤ m := le_of_tendsto_of_tendsto
        (dl0 hK hγc (hP k)) (hmt _) (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
          have hs := (lt_div_iff₀ (sub_pos.mpr ht)).mp (slope_def_field (P k) t 0 ▸
            hc.deriv_lt_slope (mem_univ t) (mem_univ 0) ht (hPs.differentiableAt ht.ne))
          exact le_of_mul_le_mul_right (by linarith [hineq t, hs]) (neg_pos.mpr ht))
      have hR : m ≤ limUnder (𝓝[>] 0) (deriv (P k)) := le_of_tendsto_of_tendsto (hmt _)
        (dr0 hK hγc (hP k)) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
          have hs : P k t - P k 0 < deriv (P k) t * t := (div_lt_iff₀ ht).mp (by
            simpa [slope_def_field] using
              hc.slope_lt_deriv (mem_univ 0) (mem_univ t) ht (hPs.differentiableAt ht.ne'))
          exact le_of_mul_le_mul_right (by linarith [hineq t, hs]) ht)
      exact ⟨(leftSlopeLim_lt_leftZeroDeriv hK hγc (hP k)).trans_le (EReal.coe_le_coe_iff.mpr hL),
        (EReal.coe_le_coe_iff.mpr hR).trans_lt (rightZeroDeriv_lt_rightSlopeLim hK hγc (hP k))⟩
    · have hd : HasDerivAt (fun x ↦ -P k x + m * x - (γc / 2) * (x - nbar k) ^ 2)
          (-deriv (P k) (nbar k) + m) (nbar k) := by
        convert ((hPs.differentiableAt hk0).hasDerivAt.neg.add ((hasDerivAt_id' _).const_mul
          m)).sub ((((hasDerivAt_id' _).sub_const (nbar k)).pow 2).const_mul (γc / 2)) using 1
        simp
      have hmax : IsMaxOn (fun x ↦ -P k x + m * x - (γc / 2) * (x - nbar k) ^ 2) univ
          (nbar k) := fun x _ ↦ by
        have := hineq (x - nbar k); rw [add_sub_cancel] at this; dsimp; linarith
      exact (show deriv (P k) (nbar k) = m by
          linarith [(hmax.isLocalMax univ_mem).hasDerivAt_eq_zero hd]) ▸
        ⟨leftSlopeLim_lt_deriv hK hγc (hP k) hk0, deriv_lt_rightSlopeLim hK hγc (hP k) hk0⟩
  let ⟨k₁, hk₁⟩ := exists_argmax_compatLeftLim (by omega : 1 ≤ K) P
  let ⟨k₂, hk₂⟩ := exists_argmin_compatRightLim (by omega : 1 ≤ K) P
  exact (hk₁ ▸ (hmem k₁).1).trans (hk₂ ▸ (hmem k₂).2)
end
private lemma comp_adm {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (h : AreCompatible K γc P) :
    ∀ k, IsAdmissible K γc (P k) := (areCompatible_iff.mp h).1
private lemma comp_lim {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    (h : AreCompatible K γc P) : compatLeftLim P < compatRightLim P :=
  (areCompatible_iff_slopeLims hK hγc (comp_adm h)).mp h

section
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hcomp : AreCompatible K γc P)
include hK hγc hcomp
/-- Under `AreCompatible K γc P`, `optTradeHet K γc P y` maximizes `clientPayoff K γc P y`. -/
theorem isMaxOn_optTradeHet (y : ℝ) :
    IsMaxOn (clientPayoff K γc P y) univ (optTradeHet K γc P y) :=
  optTradeHet_isMaxOn ⟨_, (hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp)
    (comp_lim hK hγc hcomp) y).1⟩
/-- Under `AreCompatible K γc P`, any maximizer of `clientPayoff K γc P y` is `optTradeHet`. -/
theorem eq_optTradeHet_of_isMaxOn {y : ℝ} {n : Fin K → ℝ}
    (hn : IsMaxOn (clientPayoff K γc P y) univ n) : n = optTradeHet K γc P y :=
  let h := hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y
  (h.2 n hn).trans (h.2 _ (isMaxOn_optTradeHet hK hγc hcomp y)).symm
/-- **Theorem 2.8(a) (`\label{thm:schedules het}`)**: unique maximizer on `ℝ^K`. -/
theorem thm_schedules_het_unique (y : ℝ) :
    ∃! n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) Set.univ n :=
  ⟨optTradeHet K γc P y, isMaxOn_optTradeHet hK hγc hcomp y,
    fun _ hn ↦ eq_optTradeHet_of_isMaxOn hK hγc hcomp hn⟩
private lemma optTradeHet_eq_hetMarginal (y : ℝ) (k : Fin K) :
    optTradeHet K γc P y k = (marginalInv (P k) (hetMarginal K γc P y : EReal)).toReal :=
  congrFun ((hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp)
    (comp_lim hK hγc hcomp) y).2 _ (isMaxOn_optTradeHet hK hγc hcomp y)) k
private lemma deriv_optTradeHet_eq_hetMarginal {y : ℝ} {k : Fin K}
    (hk : optTradeHet K γc P y k ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) = hetMarginal K γc P y := by
  have hm := hetMarginal_spec hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y
  rw [optTradeHet_eq_hetMarginal hK hγc hcomp y k] at hk ⊢
  exact deriv_toReal_marginalInv_of_ne_zero hK hγc (comp_adm hcomp k) ((leftSlopeLim_le_compat P
    k).trans_lt hm.1) (hm.2.1.trans_le (compat_le_rightSlopeLim P k)) hk
/-- **Theorem 2.8(b) (`\label{thm:schedules het}`)**: `optTradeHet K γc P · k` is continuous. -/
theorem continuous_optTradeHet (k : Fin K) : Continuous (fun y : ℝ ↦ optTradeHet K γc P y k) :=
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  have himg : hetMarginal K γc P '' univ =
      {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P} := Set.ext fun m ↦
    ⟨fun ⟨z, _, hz⟩ ↦ let h := hetMarginal_spec hK hγc hP hlim z; hz ▸ ⟨h.1, h.2.1⟩,
      fun h ↦ ⟨hetYield K γc P m, mem_univ _, hetMarginal_eq_of_mem hK hγc hP hlim h.1 h.2 rfl⟩⟩
  (funext fun y ↦ optTradeHet_eq_hetMarginal hK hγc hcomp y k) ▸
    (continuousOn_toReal_marginalInv hK hγc (hP k)).comp_continuous
      (continuous_iff_continuousAt.mpr fun y ↦ continuousAt_of_monotoneOn_of_image_mem_nhds
        ((hetMarginal_strictMono hK hγc hP hlim).monotone.monotoneOn univ) univ_mem
        (himg ▸ (isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds
          ⟨(hetMarginal_spec hK hγc hP hlim y).1, (hetMarginal_spec hK hγc hP hlim y).2.1⟩))
      fun y ↦ ⟨(leftSlopeLim_le_compat P k).trans_lt (hetMarginal_spec hK hγc hP hlim y).1,
        (hetMarginal_spec hK hγc hP hlim y).2.1.trans_le (compat_le_rightSlopeLim P k)⟩
/-- **Theorem 2.8(b) (`\label{thm:schedules het}`)**: `optTradeHet K γc P · k` is monotone. -/
theorem monotone_optTradeHet (k : Fin K) :
    Monotone (fun y : ℝ ↦ optTradeHet K γc P y k) := fun y₁ y₂ hle ↦ by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp; dsimp only
  rw [optTradeHet_eq_hetMarginal hK hγc hcomp y₁ k, optTradeHet_eq_hetMarginal hK hγc hcomp y₂ k]
  exact toReal_marginalInv_mono_of_compat hK hγc hP k ((hetMarginal_strictMono hK hγc hP
    hlim).monotone hle) (hetMarginal_spec hK hγc hP hlim y₁).1
    (hetMarginal_spec hK hγc hP hlim y₂).2.1
/-- **Theorem 2.8(b)**: `optTradeHet K γc P · k` strictly increases on `{y | optTradeHet ≠ 0}`. -/
theorem strictMonoOn_optTradeHet_tradeSet (k : Fin K) :
    StrictMonoOn (fun y : ℝ ↦ optTradeHet K γc P y k) {y : ℝ | optTradeHet K γc P y k ≠ 0} :=
  fun _ hy₁ _ hy₂ hlt ↦ not_le.mp fun hle ↦
  (hetMarginal_strictMono hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) hlt).not_ge
    (deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy₁ ▸ deriv_optTradeHet_eq_hetMarginal hK hγc
      hcomp hy₂ ▸ (deriv_strictMonoOn_of_isAdmissible hK hγc (comp_adm hcomp k)).monotoneOn
        hy₂ hy₁ hle)
/-- First-order condition for `optTradeHet K γc P y`: `P'_k(n_k) + γc ∑_j n_j = y` (`n_k ≠ 0`). -/
theorem optTradeHet_foc {y : ℝ} {k : Fin K} (hk : optTradeHet K γc P y k ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) + γc * ∑ j : Fin K, optTradeHet K γc P y j = y := by
  rw [deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hk, Finset.sum_congr rfl fun j _ ↦
    optTradeHet_eq_hetMarginal hK hγc hcomp y j]
  exact (hetMarginal_spec hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y).2.2
/-- Whenever dealers `k, j` have nonzero optimal trades at `y`, their marginal prices agree. -/
theorem optTradeHet_deriv_eq {y : ℝ} {k j : Fin K} (hk : optTradeHet K γc P y k ≠ 0)
    (hj : optTradeHet K γc P y j ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) = deriv (P j) (optTradeHet K γc P y j) := by
  linarith [optTradeHet_foc hK hγc hcomp hk, optTradeHet_foc hK hγc hcomp hj]
/-- Expresses every dealer `j`'s trade at `y` via `(P'_j)⁻¹(P'_k(n_k(y)))` when `n_k(y) ≠ 0`. -/
theorem optTradeHet_eq_marginalInv_of_ne_zero {y : ℝ} {k : Fin K}
    (hk : optTradeHet K γc P y k ≠ 0) (j : Fin K) :
    optTradeHet K γc P y j =
      (marginalInv (P j) ((deriv (P k) (optTradeHet K γc P y k) : ℝ) : EReal)).toReal := by
  rw [deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hk, optTradeHet_eq_hetMarginal hK hγc hcomp]
/-- Inverse-marginal FOC (`July26.tex:701`): `y = P'_k(n_k) + γc n_k + γc ∑_{j≠k} (P'_j)⁻¹`. -/
theorem optTradeHet_foc_erase {y : ℝ} {k : Fin K} (hk : optTradeHet K γc P y k ≠ 0) :
    y = deriv (P k) (optTradeHet K γc P y k) + γc * optTradeHet K γc P y k +
      γc * ∑ j ∈ Finset.univ.erase k,
        (marginalInv (P j) ((deriv (P k) (optTradeHet K γc P y k) : ℝ) : EReal)).toReal := by
  have hf := optTradeHet_foc hK hγc hcomp hk; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Finset.sum_congr rfl fun j _ ↦ optTradeHet_eq_marginalInv_of_ne_zero hK hγc hcomp hk j] at hf
  linarith
/-- **Theorem 2.8(c) (`\label{thm:schedules het}`, derivative form)**: active image. -/
theorem image_optTradeHet_tradeSet_eq_deriv (k : Fin K) :
    (fun y : ℝ ↦ optTradeHet K γc P y k) '' {y : ℝ | optTradeHet K γc P y k ≠ 0} =
      {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k) n : ℝ) : EReal) ∧
        ((deriv (P k) n : ℝ) : EReal) < compatRightLim P} := by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  ext n; simp only [mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨y, hy, rfl⟩; have hm := hetMarginal_spec hK hγc hP hlim y
    exact ⟨hy, deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy ▸ hm.1,
      deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy ▸ hm.2.1⟩
  · rintro ⟨hn, hL, hR⟩; let y := hetYield K γc P (deriv (P k) n)
    have hq : optTradeHet K γc P y k = n := by rw [optTradeHet_eq_hetMarginal hK hγc hcomp y k,
      hetMarginal_eq_of_mem hK hγc hP hlim hL hR rfl, marginalInv_deriv hK hγc (hP k) hn,
      EReal.toReal_coe]
    exact ⟨y, hq ▸ hn, hq⟩
/-- **Theorem 2.8(c) (`\label{thm:schedules het}`, `July26.tex:270`)**: image of active set. -/
theorem image_optTradeHet_tradeSet (k : Fin K) :
    (fun y : ℝ ↦ optTradeHet K γc P y k) '' {y : ℝ | optTradeHet K γc P y k ≠ 0} =
      {n : ℝ | n ≠ 0 ∧ marginalInv (P k) (compatLeftLim P) < (n : EReal) ∧
        (n : EReal) < marginalInv (P k) (compatRightLim P)} := by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k]; ext n; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hn ↦ and_congr ?_ ?_
  · rcases eq_or_ne (compatLeftLim P) ⊥ with hbot | hnbot
    · rw [hbot, marginalInv_of_le_leftSlopeLim hK hγc (hP k) bot_le]; exact ⟨fun _ ↦
        EReal.bot_lt_coe n, fun _ ↦ bot_le.trans_lt (leftSlopeLim_lt_deriv hK hγc (hP k) hn)⟩
    · rw [← EReal.coe_toReal (hlim.trans_le le_top).ne hnbot]
      exact (marginalInv_lt_iff_lt_deriv hK hγc (hP k) hn).symm
  · rcases eq_or_ne (compatRightLim P) ⊤ with htop | hntop
    · rw [htop, marginalInv_of_rightSlopeLim_le hK hγc (hP k) le_top]; exact ⟨fun _ ↦
        EReal.coe_lt_top n, fun _ ↦ (deriv_lt_rightSlopeLim hK hγc (hP k) hn).trans_le le_top⟩
    · rw [← EReal.coe_toReal hntop (bot_le.trans_lt hlim).ne']
      exact (lt_marginalInv_iff_deriv_lt hK hγc (hP k) hn).symm
end
end HeterogeneousClientTheorem28

section ExampleA1
/-- First price schedule `P_1(x) = ∫_0^x arctan(t) dt` in Example A.1 (`\label{ex:counter}`). -/
noncomputable def exCounterP1 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.arctan t
/-- Definitional unfolding lemma for `exCounterP1`. -/
theorem exCounterP1_def (x : ℝ) : exCounterP1 x = ∫ t in (0 : ℝ)..x, Real.arctan t := by rfl
/-- Second price schedule `P_2(x) = ∫_0^x (arctan(t) + π) dt` in Example A.1. -/
noncomputable def exCounterP2 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (Real.arctan t + Real.pi)
/-- Definitional unfolding lemma for `exCounterP2`. -/
theorem exCounterP2_def (x : ℝ) :
    exCounterP2 x = ∫ t in (0 : ℝ)..x, (Real.arctan t + Real.pi) := by rfl
private noncomputable def exAux (c x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (Real.arctan t + c)
private lemma exAux_props {γc : ℝ} (hγc : 0 < γc) (c : ℝ) : IsAdmissible 2 γc (exAux c) ∧
    leftSlopeLim (exAux c) = ((-Real.pi / 2 + c : ℝ) : EReal) ∧
    rightSlopeLim (exAux c) = ((Real.pi / 2 + c : ℝ) : EReal) := by
  have h1 x : HasDerivAt (exAux c) (Real.arctan x + c) x :=
    ((Real.continuous_arctan.add continuous_const).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hc : Continuous (exAux c) := continuous_iff_continuousAt.mpr fun x ↦ (h1 x).continuousAt
  have hd : deriv (exAux c) = fun x ↦ Real.arctan x + c := funext fun x ↦ (h1 x).deriv
  have hc2 : ContDiff ℝ 2 (exAux c) := (show (2 : WithTop ℕ∞) = 1 + 1 from rfl) ▸
    contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (h1 x).differentiableAt, fun h ↦ absurd h (by decide),
      hd ▸ (Real.contDiff_arctan.of_le le_top).add contDiff_const⟩
  have ha : IsAdmissible 2 γc (exAux c) := (isAdmissible_two_le_iff (K := 2) le_rfl hγc).mpr
    ⟨isPriceSchedule_iff.mpr ⟨hc, intervalIntegral.integral_same, hc2.contDiffOn⟩,
      StrictMono.strictConvexOn_univ_of_deriv hc fun _ _ h ↦ by
        rw [hd]; linarith [Real.arctan_strictMono h]⟩
  refine ⟨ha, tendsto_nhds_unique (tendsto_deriv_atBot_leftSlopeLim (K := 2) le_rfl hγc ha)
      (EReal.tendsto_coe.mpr ?_), tendsto_nhds_unique (tendsto_deriv_atTop_rightSlopeLim (K := 2)
      le_rfl hγc ha) (EReal.tendsto_coe.mpr ?_)⟩
  · rw [hd, neg_div]
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).add tendsto_const_nhds
  · rw [hd]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add tendsto_const_nhds
private lemma exCounterP1_eq : exCounterP1 = exAux 0 :=
  funext fun _ ↦ by simp [exCounterP1_def, exAux]
private lemma exCounterP2_eq : exCounterP2 = exAux Real.pi := funext exCounterP2_def
/-- `exCounterP1` is admissible for `K = 2` dealers and any `γc > 0`. -/
theorem isAdmissible_exCounterP1 {γc : ℝ} (hγc : 0 < γc) : IsAdmissible 2 γc exCounterP1 :=
  exCounterP1_eq ▸ (exAux_props hγc 0).1
/-- `exCounterP2` is admissible for `K = 2` dealers and any `γc > 0`. -/
theorem isAdmissible_exCounterP2 {γc : ℝ} (hγc : 0 < γc) : IsAdmissible 2 γc exCounterP2 :=
  exCounterP2_eq ▸ (exAux_props hγc Real.pi).1
/-- `leftSlopeLim exCounterP1 = (-π / 2 : EReal)`. -/
theorem leftSlopeLim_exCounterP1 : leftSlopeLim exCounterP1 = ((-Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP1_eq, (exAux_props one_pos 0).2.1, add_zero]
/-- `rightSlopeLim exCounterP1 = (π / 2 : EReal)`. -/
theorem rightSlopeLim_exCounterP1 : rightSlopeLim exCounterP1 = ((Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP1_eq, (exAux_props one_pos 0).2.2, add_zero]
/-- `leftSlopeLim exCounterP2 = (π / 2 : EReal)`. -/
theorem leftSlopeLim_exCounterP2 : leftSlopeLim exCounterP2 = ((Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP2_eq, (exAux_props one_pos Real.pi).2.1]; congr 1; ring
/-- `rightSlopeLim exCounterP2 = (3 * π / 2 : EReal)`. -/
theorem rightSlopeLim_exCounterP2 :
    rightSlopeLim exCounterP2 = ((3 * Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP2_eq, (exAux_props one_pos Real.pi).2.2]; congr 1; ring
/-- **Example A.1 (`\label{ex:counter}`, `July26.tex:659-665`)**: incompatible admissible pair. -/
theorem not_areCompatible_exCounter {γc : ℝ} (hγc : 0 < γc) :
    ¬ AreCompatible 2 γc ![exCounterP1, exCounterP2] := fun hcomp ↦
  have hP := Fin.forall_fin_two.mpr ⟨isAdmissible_exCounterP1 hγc, isAdmissible_exCounterP2 hγc⟩
  have hlt := (areCompatible_iff_slopeLims (K := 2) le_rfl hγc hP).mp hcomp
  have h1 := leftSlopeLim_exCounterP2 ▸ leftSlopeLim_le_compat ![exCounterP1, exCounterP2] 1
  have h2 := rightSlopeLim_exCounterP1 ▸ compat_le_rightSlopeLim ![exCounterP1, exCounterP2] 0
  (h1.trans_lt (hlt.trans_le h2)).false
end ExampleA1

section RepairedLemmaA2
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hcomp : AreCompatible K γc P)
include hK hγc hcomp
/-- **Repaired Lemma A.2(2)**: signed and symmetric lower bounds (cf. `July26.tex:680`). -/
theorem lem_oli_estimate_lower (k : Fin K) (y : ℝ) :
    let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
    let p0p := limUnder (𝓝[>] 0) (deriv (P k))
    n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
      n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n := by
  dsimp only; set n := optTradeHet K γc P y k
  set p0m := limUnder (𝓝[<] 0) (deriv (P k)); set p0p := limUnder (𝓝[>] 0) (deriv (P k))
  have hPk := comp_adm hcomp k; have hle0 := leftZeroDeriv_le_rightZeroDeriv hK hγc hPk
  have hsub {m : ℝ} (h1 : p0m ≤ m) (h2 : m ≤ p0p) : m * n ≤ P k n := by
    simpa [hPk.isPriceSchedule.map_zero] using (convex_zero_mul_le hK hγc hPk h1 h2 (n := n)).1
  have hsharp : n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [abs_of_neg hn]; linarith [hsub le_rfl hle0]
    · simp [hn, hPk.isPriceSchedule.map_zero]
    · rw [abs_of_pos hn]; linarith [hsub hle0 le_rfl]
  have hb1 : -max |p0m| |p0p| ≤ (p0m + p0p) / 2 := by
    linarith [neg_le_abs p0m, neg_le_abs p0p, le_max_left |p0m| |p0p|, le_max_right |p0m| |p0p|]
  have hb2 : (p0m + p0p) / 2 ≤ max |p0m| |p0p| := by
    linarith [le_abs_self p0m, le_abs_self p0p, le_max_left |p0m| |p0p|, le_max_right |p0m| |p0p|]
  have hc := neg_le_abs (n * ((p0m + p0p) / 2)); rw [abs_mul, mul_comm |n|] at hc
  have hnn : 0 ≤ |n| * ((p0p - p0m) / 2) := mul_nonneg (abs_nonneg n) (by linarith)
  exact ⟨hsharp, by linarith, by nlinarith [abs_nonneg n, abs_le.mpr ⟨hb1, hb2⟩]⟩
/-- Lemma A.2(2) upper bound anchored at `m₀ ∈ (compatLeftLim P, compatRightLim P)`. -/
theorem lem_oli_estimate_upper_of_mem_Ioo (k : Fin K) {m₀ : ℝ}
    (hm₀L : compatLeftLim P < (m₀ : EReal)) (hm₀R : (m₀ : EReal) < compatRightLim P) (y : ℝ) :
    let B := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
    let n₀ := (marginalInv (P k) (m₀ : EReal)).toReal
    P k (optTradeHet K γc P y k) ≤
      y ^ 2 / (2 * γc) + max ((γc / 2) * B ^ 2) (|m₀| * |n₀|) := by
  dsimp only; set n := optTradeHet K γc P y k; set m := deriv (P k) n
  set B := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
  set n₀ := (marginalInv (P k) (m₀ : EReal)).toReal
  have hP := comp_adm hcomp; have hy2 : 0 ≤ y ^ 2 / (2 * γc) := by positivity
  rcases eq_or_ne n 0 with hn0 | hn_ne
  · rw [hn0, (hP k).isPriceSchedule.map_zero]
    exact add_nonneg hy2 ((mul_nonneg (abs_nonneg m₀) (abs_nonneg n₀)).trans (le_max_right _ _))
  have hm_sp := hetMarginal_spec hK hγc hP (comp_lim hK hγc hcomp) y
  have hd : m = hetMarginal K γc P y := deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hn_ne
  have hP_le : P k n ≤ m * n := by linarith [(convex_deriv_mul_sub_le hK hγc (hP k) hn_ne
    (n := 0)).1, (hP k).isPriceSchedule.map_zero]
  have hn_inv : n = (marginalInv (P k) (m : EReal)).toReal := by
    rw [marginalInv_deriv hK hγc (hP k) hn_ne, EReal.toReal_coe]
  have hm_n : m * n = y * n - γc * n ^ 2 - (γc * ∑ j ∈ Finset.univ.erase k,
      (marginalInv (P j) (m : EReal)).toReal) * n := by
    linear_combination -n * optTradeHet_foc_erase hK hγc hcomp hn_ne
  suffices h : -(γc * ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal) * n ≤
      -(γc * B) * n ∨ (m * n ≤ m₀ * n ∧ |n| ≤ |n₀|) by
    rcases h with h | ⟨hmn, ha⟩
    · have h1 : y * n - (γc / 2) * n ^ 2 ≤ y ^ 2 / (2 * γc) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (γc * n - y)]
      linarith [mul_nonneg (half_pos hγc).le (sq_nonneg (n + B)),
        le_max_left ((γc / 2) * B ^ 2) (|m₀| * |n₀|)]
    · have h2 : m₀ * n ≤ |m₀| * |n| := (le_abs_self (m₀ * n)).trans (by rw [abs_mul])
      linarith [hmn.trans (h2.trans (mul_le_mul_of_nonneg_left ha (abs_nonneg m₀))),
        le_max_right ((γc / 2) * B ^ 2) (|m₀| * |n₀|)]
  let mono j {a b : ℝ} (hab : a ≤ b) (ha : compatLeftLim P < (a : EReal))
      (hb : (b : EReal) < compatRightLim P) :=
    toReal_marginalInv_mono_of_compat hK hγc hP j hab ha hb
  rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
  · rcases le_or_gt m m₀ with h | h
    · have hs : ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal ≤ B :=
        Finset.sum_le_sum fun j _ ↦ mono j h (hd ▸ hm_sp.1) hm₀R
      have hmul := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hs hγc.le) hn_neg.le
      exact Or.inl (by linarith)
    · have hk := mono k h.le hm₀L (hd ▸ hm_sp.2.1)
      refine Or.inr ⟨by nlinarith, ?_⟩; rw [abs_of_neg hn_neg, hn_inv]
      linarith [neg_le_abs n₀]
  · rcases le_or_gt m₀ m with h | h
    · have hs : B ≤ ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal :=
        Finset.sum_le_sum fun j _ ↦ mono j h hm₀L (hd ▸ hm_sp.2.1)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hγc.le) hn_pos.le
      exact Or.inl (by linarith)
    · refine Or.inr ⟨by nlinarith, ?_⟩; rw [abs_of_pos hn_pos, hn_inv]
      exact (mono k h.le (hd ▸ hm_sp.1) hm₀R).trans (le_abs_self n₀)
/-- **Repaired Lemma A.2(2) (general)**: universal linear lower + quadratic upper bound. -/
theorem lem_oli_estimate_general (k : Fin K) :
    (∀ y : ℝ,
      let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
      let p0p := limUnder (𝓝[>] 0) (deriv (P k))
      n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
        n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n) ∧
      ∃ C : ℝ, ∀ y : ℝ, P k (optTradeHet K γc P y k) ≤ y ^ 2 / (2 * γc) + C :=
  let ⟨_, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real (comp_lim hK hγc hcomp)
  ⟨lem_oli_estimate_lower hK hγc hcomp k,
    _, lem_oli_estimate_upper_of_mem_Ioo hK hγc hcomp k hm₀L hm₀R⟩
/-- **Repaired Lemma A.2(2) (`0 ∈ (compatLeftLim P, compatRightLim P)`, `July26.tex:680`)**. -/
theorem lem_oli_estimate_zero_mem (h0L : compatLeftLim P < (0 : EReal))
    (h0R : (0 : EReal) < compatRightLim P) (k : Fin K) (y : ℝ) :
    let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
    let p0p := limUnder (𝓝[>] 0) (deriv (P k))
    n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
      n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n ∧
      P k n ≤ y ^ 2 / (2 * γc) +
        (γc / 2) * (∑ j ∈ Finset.univ.erase k, (marginalInv (P j) 0).toReal) ^ 2 := by
  have hlow := lem_oli_estimate_lower hK hγc hcomp k y
  have hup := lem_oli_estimate_upper_of_mem_Ioo hK hγc hcomp k (m₀ := 0) h0L h0R y
  simp only [abs_zero, zero_mul, EReal.coe_zero,
    max_eq_left (mul_nonneg (half_pos hγc).le (sq_nonneg _))] at hup
  exact ⟨hlow.1, hlow.2.1, hlow.2.2, hup⟩
end RepairedLemmaA2

end Papers.arxiv_2107_12094
