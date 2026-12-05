module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PathFunctionals
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Continuity Sets, Boundaries, and Level-Set Continuity Criteria (Section 4 & Appendix A)

Formalizes the functional event families, topological boundaries, and level-set continuity criteria
from Hörmann, Kuenzer, and Rice (Sections 1, 4, and Appendix A):

1. **Event families (`Example`s in Sections 1 & 4)**:
   * `levelSet` (Example `E:levelsets`), matching `posOccupation` (`levelSet_eq_posOccupation`)
     and `supVal ≤ α` at `z = 0` (`levelSet_zero_iff`).
   * `contrastSet` on a real inner product space `H₂` and `contrastSetC` on `C(unitInterval, ℝ)`,
     with `frontier_contrastSet` and `frontier_contrastSetC` (carrying the erratum repair `γ ≠ 0`).
   * `extremalSet` (Example `E:extremalsets`), with `frontier_extremalSet`.
   * `excursionSet` (openness `isOpen_excursionSet`).
   * `boundarySet` $B_{\alpha,\beta}$, with `isClosed_boundarySet`, `interior_boundarySet`, and
     `frontier_boundarySet` (carrying the erratum repairs `y ∈ boundarySet α β` and `α ≤ β`).
2. **Level-set continuity criteria (`l:helplemm1` and Proposition `l:level1`)**:
   * `tendsto_measureReal_gt_of_tendsto_of_null` (`l:helplemm1`).
   * `frontier_levelSet_subset`, `frontier_levelSet_zero`, `measure_frontier_levelSet_eq_zero`,
     and `measure_frontier_levelSet_zero_eq_zero` (`l:level1`).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped RealInnerProductSpace

public section

section Helpers

/-- Any nonempty open subset of `unitInterval` has positive Lebesgue measure. -/
private lemma measure_pos_of_isOpen_nonempty_unitInterval
    {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure unitInterval) U := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  by_cases ht1 : (t₀ : ℝ) < 1
  · let b : unitInterval :=
      ⟨min 1 ((t₀ : ℝ) + r / 2),
        le_min zero_le_one (by linarith [t₀.2.1]), min_le_left _ _⟩
    have htb : t₀ < b := by
      change (t₀ : ℝ) < min 1 ((t₀ : ℝ) + r / 2)
      exact lt_min ht1 (by linarith)
    have hsub : Set.Icc t₀ b ⊆ U := by
      intro t ht
      refine hball ?_
      have h0 : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr ht.1
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h0]
      have h1 : (t : ℝ) ≤ (t₀ : ℝ) + r / 2 :=
        le_trans ht.2 (min_le_right _ _)
      linarith
    have hpos : 0 < (volume : Measure unitInterval) (Set.Icc t₀ b) := by
      rw [unitInterval.volume_Icc, ENNReal.ofReal_pos]
      exact sub_pos.mpr htb
    exact hpos.trans_le (measure_mono hsub)
  · have ht1' : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.mp ht1)
    let a : unitInterval :=
      ⟨max 0 (1 - r / 2), le_max_left _ _, max_le zero_le_one (by linarith)⟩
    have hat : a < t₀ := by
      change max 0 (1 - r / 2) < (t₀ : ℝ)
      rw [ht1']
      exact max_lt zero_lt_one (by linarith)
    have hsub : Set.Icc a t₀ ⊆ U := by
      intro t ht
      refine hball ?_
      have h0 : (t : ℝ) - (t₀ : ℝ) ≤ 0 := sub_nonpos.mpr ht.2
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos h0]
      have h1 : 1 - r / 2 ≤ (t : ℝ) := le_trans (le_max_right _ _) ht.1
      linarith
    have hpos : 0 < (volume : Measure unitInterval) (Set.Icc a t₀) := by
      rw [unitInterval.volume_Icc, ENNReal.ofReal_pos]
      exact sub_pos.mpr hat
    exact hpos.trans_le (measure_mono hsub)

/-- Shifting a continuous path on `unitInterval` by a constant shifts `supVal` by the same
constant. -/
private lemma supVal_add_const (y : C(unitInterval, ℝ)) (c : ℝ) :
    (y + ContinuousMap.const unitInterval c).supVal = y.supVal + c := by
  obtain ⟨t₁, ht₁⟩ := (y + ContinuousMap.const unitInterval c).exists_apply_eq_supVal
  obtain ⟨t₂, ht₂⟩ := y.exists_apply_eq_supVal
  refine le_antisymm ?_ ?_
  · rw [← ht₁, ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [y.apply_le_supVal t₁]
  · rw [← ht₂]
    have hle := (y + ContinuousMap.const unitInterval c).apply_le_supVal t₂
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hle
    exact hle

/-- Shifting a continuous path on `unitInterval` by a constant shifts `infVal` by the same
constant. -/
private lemma infVal_sub_const (y : C(unitInterval, ℝ)) (c : ℝ) :
    (y - ContinuousMap.const unitInterval c).infVal = y.infVal - c := by
  have h := supVal_add_const (-y) c
  rw [ContinuousMap.supVal_neg] at h
  have heq :
      -(y - ContinuousMap.const unitInterval c) = -y + ContinuousMap.const unitInterval c := by
    ext t; simp [sub_eq_add_neg]; ring
  have hneg := congrArg ContinuousMap.supVal heq
  rw [ContinuousMap.supVal_neg, h] at hneg
  linarith

/-- Adding a small constant path stays inside an open ball in `C(unitInterval, ℝ)`. -/
private lemma add_const_mem_ball (y : C(unitInterval, ℝ)) {c r : ℝ} (hc : |c| < r) :
    y + ContinuousMap.const unitInterval c ∈ Metric.ball y r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : y + ContinuousMap.const unitInterval c - y = ContinuousMap.const unitInterval c := by
    ext t; simp
  rw [hsub]
  have hle : ‖ContinuousMap.const unitInterval c‖ ≤ |c| :=
    (ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun _ ↦ by simp [Real.norm_eq_abs]
  exact hle.trans_lt hc

/-- On `unitInterval`, the `L²`-norm squared of a nonzero continuous function is strictly
positive. -/
private lemma integral_mul_self_pos_of_ne_zero {γ : C(unitInterval, ℝ)} (hγ : γ ≠ 0) :
    0 < ∫ t : unitInterval, γ t * γ t := by
  have hcont : Continuous (fun t : unitInterval ↦ γ t * γ t) := γ.continuous.mul γ.continuous
  have hint : Integrable (fun t : unitInterval ↦ γ t * γ t) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hne : ∃ t₀ : unitInterval, γ t₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hγ (ContinuousMap.ext h)
  obtain ⟨t₀, ht₀⟩ := hne
  let c : ℝ := γ t₀ * γ t₀ / 2
  have hc : 0 < c := half_pos (mul_self_pos.mpr ht₀)
  let U : Set unitInterval := {t : unitInterval | c < γ t * γ t}
  have hU_open : IsOpen U := isOpen_Ioi.preimage hcont
  have hU_ne : U.Nonempty := ⟨t₀, half_lt_self (mul_self_pos.mpr ht₀)⟩
  have hU_pos : 0 < (volume : Measure unitInterval) U :=
    measure_pos_of_isOpen_nonempty_unitInterval hU_open hU_ne
  have hU_real_pos : 0 < (volume : Measure unitInterval).real U :=
    ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hsub :
      ∫ t : unitInterval, U.indicator (fun _ ↦ c) t ≤ ∫ t : unitInterval, γ t * γ t := by
    refine integral_mono (integrable_const c |>.indicator hU_open.measurableSet) hint fun t ↦ ?_
    by_cases ht : t ∈ U
    · simp only [U, Set.indicator_of_mem ht]
      exact le_of_lt (by simpa [U] using ht)
    · simp only [Set.indicator_of_notMem ht]
      exact mul_self_nonneg (γ t)
  have hind_eq : ∫ t : unitInterval, U.indicator (fun _ ↦ c) t =
      c * (volume : Measure unitInterval).real U := by
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos hc hU_real_pos]

end Helpers

section ExampleSets

/-- **Example `E:levelsets` (Level sets):** curves staying above `α` for Lebesgue measure at most
`z`. -/
noncomputable def levelSet (α z : ℝ) : Set C(unitInterval, ℝ) :=
  {y | (volume : Measure unitInterval).real {t : unitInterval | α < y t} ≤ z}

theorem mem_levelSet_iff (α z : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ levelSet α z ↔ (volume : Measure unitInterval).real {t : unitInterval | α < y t} ≤ z :=
  Iff.rfl

/-- Characterization of `levelSet α z` via Lévy's positive occupation functional `posOccupation`. -/
theorem levelSet_eq_posOccupation (α z : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ levelSet α z ↔ (y - ContinuousMap.const unitInterval α).posOccupation ≤ z := by
  rw [mem_levelSet_iff, ContinuousMap.posOccupation_eq_measureReal]
  have hset : {t : unitInterval | 0 < (y - ContinuousMap.const unitInterval α) t} =
      {t : unitInterval | α < y t} := by
    ext t
    simp [sub_pos]
  rw [hset]

/-- At `z = 0`, `y ∈ levelSet α 0` if and only if `y.supVal ≤ α`. -/
theorem levelSet_zero_iff (α : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ levelSet α 0 ↔ y.supVal ≤ α := by
  rw [mem_levelSet_iff, y.supVal_le_iff]
  constructor
  · intro h t
    by_contra hlt
    push Not at hlt
    have hU : IsOpen {s : unitInterval | α < y s} := isOpen_Ioi.preimage y.continuous
    have hne : {s : unitInterval | α < y s}.Nonempty := ⟨t, hlt⟩
    have hpos : 0 < (volume : Measure unitInterval) {s : unitInterval | α < y s} :=
      measure_pos_of_isOpen_nonempty_unitInterval hU hne
    have hreal : 0 < (volume : Measure unitInterval).real {s : unitInterval | α < y s} :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    linarith
  · intro h
    have hempty : {s : unitInterval | α < y s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h s
    rw [hempty, measureReal_empty]

/-- **Contrast sets (Hilbert space `H₂`, Section 4):** `{y ∈ H₂ | c < ⟪y, γ⟫_ℝ}`. -/
def contrastSet {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (γ : H₂) (c : ℝ) : Set H₂ :=
  {y | c < ⟪y, γ⟫_ℝ}

theorem mem_contrastSet_iff {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (γ : H₂) (c : ℝ) (y : H₂) :
    y ∈ contrastSet γ c ↔ c < ⟪y, γ⟫_ℝ :=
  Iff.rfl

/-- **Boundary of a contrast set on a Hilbert space (with erratum repair `γ ≠ 0`):**
`∂ {y | c < ⟪y, γ⟫_ℝ} = {y | ⟪y, γ⟫_ℝ = c}`. -/
theorem frontier_contrastSet {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {γ : H₂} (hγ : γ ≠ 0) (c : ℝ) :
    frontier (contrastSet γ c) = {y | ⟪y, γ⟫_ℝ = c} := by
  have hcont : Continuous (fun y : H₂ ↦ ⟪y, γ⟫_ℝ) := continuous_id.inner continuous_const
  have hopen : IsOpen (contrastSet γ c) := isOpen_Ioi.preimage hcont
  have hinter : interior (contrastSet γ c) = contrastSet γ c := hopen.interior_eq
  have hclos : closure (contrastSet γ c) = {y : H₂ | c ≤ ⟪y, γ⟫_ℝ} := by
    refine subset_antisymm ?_ ?_
    · exact closure_minimal (fun y hy ↦ show c ≤ ⟪y, γ⟫_ℝ from le_of_lt hy)
        (isClosed_Ici.preimage hcont)
    · intro y hy
      change c ≤ ⟪y, γ⟫_ℝ at hy
      have hnorm : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ)
      let u : ℕ → H₂ := fun n ↦ y + (1 / ((n : ℝ) + 1)) • γ
      have hu_tend : Tendsto u atTop (𝓝 y) := by
        have hsmul : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • γ) atTop (𝓝 ((0 : ℝ) • γ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.smul_const γ
        simpa [u, zero_smul, add_zero] using tendsto_const_nhds.add hsmul
      have hu_mem : ∀ n : ℕ, u n ∈ contrastSet γ c := by
        intro n
        rw [mem_contrastSet_iff]
        dsimp only [u]
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have hpos : 0 < 1 / ((n : ℝ) + 1) * ‖γ‖ ^ 2 := by positivity
        linarith
      exact mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  rw [frontier, hclos, hinter]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_contrastSet_iff, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- **Contrast sets on `C[0, 1]` (Section 4):** `{y | c < ∫ t : unitInterval, γ t * y t}`. -/
noncomputable def contrastSetC (γ : C(unitInterval, ℝ)) (c : ℝ) : Set C(unitInterval, ℝ) :=
  {y | c < ∫ t : unitInterval, γ t * y t}

theorem mem_contrastSetC_iff (γ : C(unitInterval, ℝ)) (c : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ contrastSetC γ c ↔ c < ∫ t : unitInterval, γ t * y t :=
  Iff.rfl

/-- **Boundary of a contrast set on `C[0, 1]` (with erratum repair `γ ≠ 0`):**
`∂ {y | c < ∫ t, γ t * y t} = {y | ∫ t, γ t * y t = c}`. -/
theorem frontier_contrastSetC {γ : C(unitInterval, ℝ)} (hγ : γ ≠ 0) (c : ℝ) :
    frontier (contrastSetC γ c) = {y | ∫ t : unitInterval, γ t * y t = c} := by
  let L : C(unitInterval, ℝ) → ℝ := fun y ↦ (γ * y).unitIntegral
  have hL_eq : ∀ y : C(unitInterval, ℝ), L y = ∫ t : unitInterval, γ t * y t := by
    intro y
    simp only [L, ContinuousMap.unitIntegral_def, ContinuousMap.mul_apply]
  have hset_eq : contrastSetC γ c = {y : C(unitInterval, ℝ) | c < L y} := by
    ext y
    simp only [mem_contrastSetC_iff, Set.mem_ofPred_eq, hL_eq y]
  have hcont : Continuous L :=
    ContinuousMap.continuous_unitIntegral.comp (continuous_const.mul continuous_id)
  have hopen : IsOpen (contrastSetC γ c) := by
    rw [hset_eq]
    exact isOpen_Ioi.preimage hcont
  have hinter : interior (contrastSetC γ c) = contrastSetC γ c := hopen.interior_eq
  have hclos : closure (contrastSetC γ c) = {y : C(unitInterval, ℝ) | c ≤ L y} := by
    refine subset_antisymm ?_ ?_
    · refine closure_minimal ?_ (isClosed_Ici.preimage hcont)
      intro y hy
      change c ≤ L y
      rw [hL_eq y]
      exact le_of_lt hy
    · intro y hy
      change c ≤ L y at hy
      have hpos_int : 0 < ∫ t : unitInterval, γ t * γ t := integral_mul_self_pos_of_ne_zero hγ
      let u : ℕ → C(unitInterval, ℝ) := fun n ↦ y + (1 / ((n : ℝ) + 1)) • γ
      have hu_tend : Tendsto u atTop (𝓝 y) := by
        have hsmul :
            Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • γ) atTop
              (𝓝 ((0 : ℝ) • γ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.smul_const γ
        simpa [u, zero_smul, add_zero] using tendsto_const_nhds.add hsmul
      have hu_mem : ∀ n : ℕ, u n ∈ contrastSetC γ c := by
        intro n
        rw [mem_contrastSetC_iff, ← hL_eq (u n)]
        have hmul : γ * u n = γ * y + (1 / ((n : ℝ) + 1)) • (γ * γ) := by
          ext t
          simp [u, mul_add, smul_eq_mul]
        have hLu : L (u n) = L y + (1 / ((n : ℝ) + 1)) * (γ * γ).unitIntegral := by
          dsimp only [L]
          rw [hmul, ContinuousMap.unitIntegral_add, ContinuousMap.unitIntegral_smul]
        rw [hLu, ContinuousMap.unitIntegral_def]
        simp only [ContinuousMap.mul_apply]
        have hpos_term : 0 < 1 / ((n : ℝ) + 1) * ∫ t : unitInterval, γ t * γ t :=
          mul_pos (by positivity) hpos_int
        linarith
      exact mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  rw [frontier, hclos, hinter]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_contrastSetC_iff, ← hL_eq y, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- **Example `E:extremalsets` (Extremal sets):** `{y ∈ C[0, 1] | d < sup_{u ∈ [0,1]} y(u)}`. -/
noncomputable def extremalSet (d : ℝ) : Set C(unitInterval, ℝ) :=
  {y | d < y.supVal}

theorem mem_extremalSet_iff (d : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ extremalSet d ↔ d < y.supVal :=
  Iff.rfl

/-- **Boundary of an extremal set:** `∂ {y | d < y.supVal} = {y | y.supVal = d}`. -/
theorem frontier_extremalSet (d : ℝ) :
    frontier (extremalSet d) = {y | y.supVal = d} := by
  have hopen : IsOpen (extremalSet d) := isOpen_Ioi.preimage ContinuousMap.continuous_supVal
  have hinter : interior (extremalSet d) = extremalSet d := hopen.interior_eq
  have hclos : closure (extremalSet d) = {y : C(unitInterval, ℝ) | d ≤ y.supVal} := by
    refine subset_antisymm ?_ ?_
    · exact closure_minimal (fun y hy ↦ show d ≤ y.supVal from le_of_lt hy)
        (isClosed_Ici.preimage ContinuousMap.continuous_supVal)
    · intro y hy
      change d ≤ y.supVal at hy
      let u : ℕ → C(unitInterval, ℝ) :=
        fun n ↦ y + ContinuousMap.const unitInterval (1 / ((n : ℝ) + 1))
      have hu_tend : Tendsto u atTop (𝓝 y) := by
        have hc : Tendsto (fun n : ℕ ↦ ContinuousMap.const unitInterval (1 / ((n : ℝ) + 1)))
            atTop (𝓝 (ContinuousMap.const unitInterval 0)) :=
          (ContinuousMap.continuous_const' (X := unitInterval) (Y := ℝ)).continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [u] using tendsto_const_nhds.add hc
      have hu_mem : ∀ n : ℕ, u n ∈ extremalSet d := by
        intro n
        rw [mem_extremalSet_iff]
        dsimp only [u]
        rw [supVal_add_const]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  rw [frontier, hclos, hinter]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_extremalSet_iff, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- **Excursion sets (Section 4):** curves remaining strictly above `d` on some subinterval `[a, b]`
of length at least `c`. -/
def excursionSet (d c : ℝ) : Set C(unitInterval, ℝ) :=
  {y | ∃ a b : unitInterval, a < b ∧ c ≤ (b : ℝ) - (a : ℝ) ∧ ∀ u ∈ Set.Icc a b, d < y u}

theorem mem_excursionSet_iff (d c : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ excursionSet d c ↔
      ∃ a b : unitInterval, a < b ∧ c ≤ (b : ℝ) - (a : ℝ) ∧ ∀ u ∈ Set.Icc a b, d < y u :=
  Iff.rfl

/-- Every `excursionSet d c` is open in `C(unitInterval, ℝ)`. -/
theorem isOpen_excursionSet (d c : ℝ) : IsOpen (excursionSet d c) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨a, b, hab, hcab, hy⟩
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne y.continuous.continuousOn
  have hr : 0 < y u₀ - d := sub_pos.mpr (hy u₀ hu₀)
  refine ⟨y u₀ - d, hr, fun y' hy' ↦ ?_⟩
  refine ⟨a, b, hab, hcab, fun u hu ↦ ?_⟩
  have hdist : |y' u - y u| < y u₀ - d := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist u).trans_lt (Metric.mem_ball.mp hy')
  have hle : y u₀ ≤ y u := hmin hu
  linarith [(abs_sub_lt_iff.mp hdist).2]

/-- **Boundary sets $B_{\alpha,\beta}$ (Section 4):** curves with values in `[α, β]`. -/
def boundarySet (α β : ℝ) : Set C(unitInterval, ℝ) :=
  {y | ∀ t : unitInterval, α ≤ y t ∧ y t ≤ β}

theorem mem_boundarySet_iff (α β : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ boundarySet α β ↔ ∀ t : unitInterval, α ≤ y t ∧ y t ≤ β :=
  Iff.rfl

theorem boundarySet_eq_infVal_supVal (α β : ℝ) (y : C(unitInterval, ℝ)) :
    y ∈ boundarySet α β ↔ α ≤ y.infVal ∧ y.supVal ≤ β := by
  rw [mem_boundarySet_iff, y.le_infVal_iff, y.supVal_le_iff]
  exact ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩, fun h t ↦ ⟨h.1 t, h.2 t⟩⟩

/-- `boundarySet α β` is closed in `C(unitInterval, ℝ)`. -/
theorem isClosed_boundarySet (α β : ℝ) : IsClosed (boundarySet α β) := by
  have heq : boundarySet α β =
      {y : C(unitInterval, ℝ) | α ≤ y.infVal} ∩ {y : C(unitInterval, ℝ) | y.supVal ≤ β} := by
    ext y
    exact boundarySet_eq_infVal_supVal α β y
  rw [heq]
  exact (isClosed_Ici.preimage ContinuousMap.continuous_infVal).inter
    (isClosed_Iic.preimage ContinuousMap.continuous_supVal)

/-- Interior of `boundarySet α β`: `{y | α < y.infVal ∧ y.supVal < β}`. -/
theorem interior_boundarySet (α β : ℝ) :
    interior (boundarySet α β) = {y : C(unitInterval, ℝ) | α < y.infVal ∧ y.supVal < β} := by
  let S : Set C(unitInterval, ℝ) := {y | α < y.infVal ∧ y.supVal < β}
  have hS_open : IsOpen S :=
    (isOpen_Ioi.preimage ContinuousMap.continuous_infVal).inter
      (isOpen_Iio.preimage ContinuousMap.continuous_supVal)
  have hS_sub : S ⊆ boundarySet α β := by
    intro y hy
    rw [boundarySet_eq_infVal_supVal]
    exact ⟨hy.1.le, hy.2.le⟩
  refine subset_antisymm ?_ (interior_maximal hS_sub hS_open)
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hy_mem : y ∈ boundarySet α β := interior_subset hy
  rw [boundarySet_eq_infVal_supVal] at hy_mem
  have hinf : α < y.infVal := by
    refine lt_of_le_of_ne hy_mem.1 ?_
    intro heq
    let y' := y - ContinuousMap.const unitInterval (r / 2)
    have hy'_eq : y' = y + ContinuousMap.const unitInterval (-(r / 2)) := by
      ext t; simp [y', sub_eq_add_neg]
    have hy'_ball : y' ∈ Metric.ball y r := by
      rw [hy'_eq]
      exact add_const_mem_ball y (by rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    have hy'_mem := (boundarySet_eq_infVal_supVal α β y').mp (interior_subset (hball hy'_ball))
    have hinf' : y'.infVal = y.infVal - r / 2 := infVal_sub_const y (r / 2)
    linarith [hy'_mem.1]
  have hsup : y.supVal < β := by
    refine lt_of_le_of_ne hy_mem.2 ?_
    intro heq
    let y' := y + ContinuousMap.const unitInterval (r / 2)
    have hy'_ball : y' ∈ Metric.ball y r :=
      add_const_mem_ball y (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    have hy'_mem := (boundarySet_eq_infVal_supVal α β y').mp (interior_subset (hball hy'_ball))
    have hsup' : y'.supVal = y.supVal + r / 2 := supVal_add_const y (r / 2)
    linarith [hy'_mem.2]
  exact ⟨hinf, hsup⟩

/-- **Boundary of `boundarySet α β` (with erratum repairs `y ∈ boundarySet α β` and `α ≤ β`):**
`∂ B_{α,β} = {y ∈ B_{α,β} | y.supVal = β ∨ y.infVal = α}`. -/
theorem frontier_boundarySet {α β : ℝ} (hαβ : α ≤ β) :
    frontier (boundarySet α β) =
      {y ∈ boundarySet α β | y.supVal = β ∨ y.infVal = α} := by
  rw [frontier, (isClosed_boundarySet α β).closure_eq]
  rcases hαβ.lt_or_eq with _ | rfl
  · rw [interior_boundarySet]
    ext y
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, boundarySet_eq_infVal_supVal, not_and, not_lt]
    constructor
    · rintro ⟨⟨hinf, hsup⟩, hnot⟩
      refine ⟨⟨hinf, hsup⟩, ?_⟩
      by_cases h1 : α = y.infVal
      · exact Or.inr h1.symm
      · have hinf_lt : α < y.infVal := lt_of_le_of_ne hinf h1
        exact Or.inl (le_antisymm hsup (hnot hinf_lt))
    · rintro ⟨⟨hinf, hsup⟩, h | h⟩
      · exact ⟨⟨hinf, hsup⟩, fun _ ↦ h.ge⟩
      · exact ⟨⟨hinf, hsup⟩, fun hinf_lt ↦ absurd h.symm hinf_lt.ne⟩
  · have hinter_empty : interior (boundarySet α α) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      let y' := y + ContinuousMap.const unitInterval (r / 2)
      have hy'_ball : y' ∈ Metric.ball y r :=
        add_const_mem_ball y (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      have hy'_mem := (boundarySet_eq_infVal_supVal α α y').mp (interior_subset (hball hy'_ball))
      have hy_mem := (boundarySet_eq_infVal_supVal α α y).mp (interior_subset hy)
      have hsup' : y'.supVal = y.supVal + r / 2 := supVal_add_const y (r / 2)
      have h_le := y.infVal_le_supVal
      linarith [hy_mem.1, hy_mem.2, hy'_mem.2]
    rw [hinter_empty, Set.sdiff_empty]
    ext y
    simp only [Set.mem_ofPred_eq, boundarySet_eq_infVal_supVal]
    constructor
    · intro ⟨hinf, hsup⟩
      have h_le := y.infVal_le_supVal
      exact ⟨⟨hinf, hsup⟩, Or.inl (by linarith)⟩
    · intro ⟨h, _⟩
      exact h

end ExampleSets

section LevelSetContinuity

/-- **Lemma `l:helplemm1`:** If `y → y₀` in `C(unitInterval, ℝ)` and
`volume {t | y₀ t = α} = 0`, then `volume.real {t | α < y n t} → volume.real {t | α < y₀ t}`. -/
theorem tendsto_measureReal_gt_of_tendsto_of_null
    {ι : Type*} {l : Filter ι} {y : ι → C(unitInterval, ℝ)} {y₀ : C(unitInterval, ℝ)}
    (α : ℝ) (hy : Tendsto y l (𝓝 y₀))
    (hnull : (volume : Measure unitInterval) {t : unitInterval | y₀ t = α} = 0) :
    Tendsto (fun n ↦ (volume : Measure unitInterval).real {t : unitInterval | α < y n t})
      l (𝓝 ((volume : Measure unitInterval).real {t : unitInterval | α < y₀ t})) := by
  have hsub : Tendsto (fun n ↦ y n - ContinuousMap.const unitInterval α)
      l (𝓝 (y₀ - ContinuousMap.const unitInterval α)) :=
    hy.sub tendsto_const_nhds
  have hnull' : (volume : Measure unitInterval)
      {t : unitInterval | (y₀ - ContinuousMap.const unitInterval α) t = 0} = 0 := by
    have hset : {t : unitInterval | (y₀ - ContinuousMap.const unitInterval α) t = 0} =
        {t : unitInterval | y₀ t = α} := by
      ext t
      simp [sub_eq_zero]
    rwa [hset]
  have hcont : ContinuousAt ContinuousMap.posOccupation
      (y₀ - ContinuousMap.const unitInterval α) :=
    ContinuousMap.continuousAt_posOccupation_of_volume_zero hnull'
  have hlim := hcont.tendsto.comp hsub
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · simp [ContinuousMap.posOccupation_eq_measureReal, sub_pos]
  · simp [ContinuousMap.posOccupation_eq_measureReal, sub_pos]

/-- **Boundary inclusion for level sets (`l:level1`, part (a)):**
`∂ (levelSet α z) ⊆ {y | volume.real {t | α < y t} = z} ∪ {y | 0 < volume {t | y t = α}}`. -/
theorem frontier_levelSet_subset (α z : ℝ) :
    frontier (levelSet α z) ⊆
      {y : C(unitInterval, ℝ) |
        (volume : Measure unitInterval).real {t : unitInterval | α < y t} = z} ∪
      {y : C(unitInterval, ℝ) |
        0 < (volume : Measure unitInterval) {t : unitInterval | y t = α}} := by
  intro y hy
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, nonpos_iff_eq_zero] at hnot
  rcases hnot with ⟨hne, hnull⟩
  have hcont : ContinuousAt
      (fun u : C(unitInterval, ℝ) ↦
        (volume : Measure unitInterval).real {t : unitInterval | α < u t}) y :=
    tendsto_measureReal_gt_of_tendsto_of_null α tendsto_id hnull
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : ∀ᶠ u in 𝓝 y, u ∈ levelSet α z := by
      filter_upwards [hcont.tendsto (Iio_mem_nhds hlt)] with u hu
      exact hu.le
    exact hy.2 (mem_interior_iff_mem_nhds.mpr hev)
  · have hev : ∀ᶠ u in 𝓝 y, u ∉ levelSet α z := by
      filter_upwards [hcont.tendsto (Ioi_mem_nhds hgt)] with u hu
      exact not_le.mpr hu
    have hdisj : Disjoint (levelSet α z) {u | u ∉ levelSet α z} := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext u; simp
    exact mem_closure_iff_nhds.mp hy.1 {u | u ∉ levelSet α z} hev
      |>.ne_empty (Set.inter_comm _ _ ▸ Set.disjoint_iff_inter_eq_empty.mp hdisj)

/-- **Exact boundary of `levelSet α 0` (`l:level1`, part (b)):**
`∂ (levelSet α 0) = {y | y.supVal = α}`. -/
theorem frontier_levelSet_zero (α : ℝ) :
    frontier (levelSet α 0) = {y : C(unitInterval, ℝ) | y.supVal = α} := by
  have heq : levelSet α 0 = {y : C(unitInterval, ℝ) | y.supVal ≤ α} := by
    ext y
    exact levelSet_zero_iff α y
  rw [heq]
  have hclosed : IsClosed {y : C(unitInterval, ℝ) | y.supVal ≤ α} :=
    isClosed_Iic.preimage ContinuousMap.continuous_supVal
  have hinter : interior {y : C(unitInterval, ℝ) | y.supVal ≤ α} =
      {y : C(unitInterval, ℝ) | y.supVal < α} := by
    refine subset_antisymm ?_ ?_
    · intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hy_le : y.supVal ≤ α := interior_subset hy
      refine lt_of_le_of_ne hy_le ?_
      intro hyeq
      let y' := y + ContinuousMap.const unitInterval (r / 2)
      have hy'_ball : y' ∈ Metric.ball y r :=
        add_const_mem_ball y (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      have hy'_mem : y'.supVal ≤ α := interior_subset (hball hy'_ball)
      rw [supVal_add_const] at hy'_mem
      linarith
    · exact interior_maximal (fun y hy ↦ show y.supVal ≤ α from le_of_lt hy)
        (isOpen_Iio.preimage ContinuousMap.continuous_supVal)
  rw [frontier, hclosed.closure_eq, hinter]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- **Proposition `l:level1` (a):** For any `α, z : ℝ` (in particular `z ∈ (0, 1)`), if
`P(λ(Y = α) > 0) = 0` and `P(λ(Y > α) = z) = 0`, then `P(Y ∈ ∂ (levelSet α z)) = 0`. -/
theorem measure_frontier_levelSet_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(unitInterval, ℝ)} {α z : ℝ}
    (hnull : P {ω | 0 < (volume : Measure unitInterval) {t : unitInterval | Y ω t = α}} = 0)
    (hlevel : P {ω | (volume : Measure unitInterval).real {t : unitInterval | α < Y ω t} = z} = 0) :
    P {ω | Y ω ∈ frontier (levelSet α z)} = 0 := by
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hlevel hnull)
  exact frontier_levelSet_subset α z hω

/-- **Proposition `l:level1` (b):** For `z = 0`, if `P(sup_{t ∈ [0, 1]} Y(t) = α) = 0`, then
`P(Y ∈ ∂ (levelSet α 0)) = 0`. -/
theorem measure_frontier_levelSet_zero_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(unitInterval, ℝ)} {α : ℝ}
    (hsup : P {ω | (Y ω).supVal = α} = 0) :
    P {ω | Y ω ∈ frontier (levelSet α 0)} = 0 := by
  simpa only [frontier_levelSet_zero α, Set.mem_ofPred_eq] using hsup

end LevelSetContinuity

end

end Papers.arxiv_2105_01412
