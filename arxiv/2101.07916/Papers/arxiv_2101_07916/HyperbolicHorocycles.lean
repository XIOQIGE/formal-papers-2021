module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2101_07916.SolitonODESystem
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Qualitative Analysis of Soliton ODE Solutions on `H ∪ C` (Lemmas `l2`–`lb8`)

This module formalizes the qualitative phase-space and asymptotic analysis of maximal solutions
`ψ(s) = (α(s), τ(s), η(s))` to the soliton ODE system `\eqref{s1}` (`solitonODE`) with initial
condition `ψ(0) ∈ H ∪ C` (`invariantH ∪ invariantC`), corresponding to hyperbolic and horocyclic
solitons on the 2-dimensional hyperbolic plane.

## Main declarations

- `Papers.«arxiv-2101.07916».leftEndFilter`, `Papers.«arxiv-2101.07916».rightEndFilter`: endpoint
  filters approaching `ω_-` (`𝓝[>] (sInf I)` or `atBot`) and `ω_+` (`𝓝[<] (sSup I)` or `atTop`).
- `Papers.«arxiv-2101.07916».lemma_l2_alpha_crit`,
  `Papers.«arxiv-2101.07916».lemma_l2_alpha_monotone_intervals`,
  `Papers.«arxiv-2101.07916».lemma_l2_tau_crit`: critical-point analysis of `α` and `τ` on `H ∪ C`.
- `Papers.«arxiv-2101.07916».lemma_l3_pos`, `Papers.«arxiv-2101.07916».lemma_l3_neg`: monotonicity,
  boundedness of `τ`, origin asymptotics, and blow-up limits for constant-sign `τ` in `C`.
- `Papers.«arxiv-2101.07916».lemma_l4_unique_crit`: unique critical point of `α` on `H`.
- `Papers.«arxiv-2101.07916».exists_unique_alpha_crit_iff`,
  `Papers.«arxiv-2101.07916».lemma_l5_alpha_tendsto`,
  `Papers.«arxiv-2101.07916».lemma_l6_eta_tendsto`: blow-up limits `α(s) → +∞` and `η(s) → ±∞`.
- `Papers.«arxiv-2101.07916».lemma_l7_tau_bounded_two_crit`,
  `Papers.«arxiv-2101.07916».erratum_lemma_l7_unbounded_counterexample`: boundedness and two
  critical points of `τ`, plus a counterexample refuting the printed word `"unbounded"`.
- `Papers.«arxiv-2101.07916».lemma_lb8_global`, `Papers.«arxiv-2101.07916».tau_bounded_of_mem_HC`,
  `Papers.«arxiv-2101.07916».tau_crit_finite_of_mem_HC`: global existence `I = ℝ` (`univ`) and
  global boundedness/finite-critical-set specializations on `H ∪ C`.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 3:
  Lemma 3.5 (L428–L456), Lemma 3.6 (L458–L487), Lemma 3.7 (L489–L497), Lemma 3.8 (L502–L509),
  Lemma 3.9 (L511–L533), Lemma 3.10 (L535–L583), and Lemma 3.11 (L586–L597), proved under
  standard Lean axioms.
-/

open Set Filter Topology

namespace Papers.arxiv_2101_07916

public noncomputable section

/-! ### Endpoint Filters for Maximal Open Intervals `I = (ω_-, ω_+)` -/

/-- Filter approaching the left endpoint `ω_-` of an interval `I ⊆ ℝ`: `𝓝[>] (sInf I)` when `I`
is bounded below, and `atBot` otherwise. -/
def leftEndFilter (I : Set ℝ) : Filter ℝ :=
  (⨅ (_ : BddBelow I), 𝓝[>] (sInf I)) ⊓ ⨅ (_ : ¬ BddBelow I), atBot

/-- Filter approaching the right endpoint `ω_+` of an interval `I ⊆ ℝ`: `𝓝[<] (sSup I)` when `I`
is bounded above, and `atTop` otherwise. -/
def rightEndFilter (I : Set ℝ) : Filter ℝ :=
  (⨅ (_ : BddAbove I), 𝓝[<] (sSup I)) ⊓ ⨅ (_ : ¬ BddAbove I), atTop

lemma leftEndFilter_def (I : Set ℝ) :
    leftEndFilter I = (⨅ (_ : BddBelow I), 𝓝[>] (sInf I)) ⊓ ⨅ (_ : ¬ BddBelow I), atBot := by
  rfl

lemma rightEndFilter_def (I : Set ℝ) :
    rightEndFilter I = (⨅ (_ : BddAbove I), 𝓝[<] (sSup I)) ⊓ ⨅ (_ : ¬ BddAbove I), atTop := by
  rfl

theorem leftEndFilter_of_bddBelow {I : Set ℝ} (h : BddBelow I) :
    leftEndFilter I = 𝓝[>] (sInf I) := by simp [leftEndFilter_def, h]

theorem leftEndFilter_of_not_bddBelow {I : Set ℝ} (h : ¬ BddBelow I) :
    leftEndFilter I = atBot := by simp [leftEndFilter_def, h]

theorem rightEndFilter_of_bddAbove {I : Set ℝ} (h : BddAbove I) :
    rightEndFilter I = 𝓝[<] (sSup I) := by simp [rightEndFilter_def, h]

theorem rightEndFilter_of_not_bddAbove {I : Set ℝ} (h : ¬ BddAbove I) :
    rightEndFilter I = atTop := by simp [rightEndFilter_def, h]

@[simp] theorem leftEndFilter_univ : leftEndFilter univ = atBot :=
  leftEndFilter_of_not_bddBelow not_bddBelow_univ

@[simp] theorem rightEndFilter_univ : rightEndFilter univ = atTop :=
  rightEndFilter_of_not_bddAbove not_bddAbove_univ

/-- The left endpoint filter of any subset `I ⊆ ℝ` is nontrivial (`NeBot`). -/
instance leftEndFilter_neBot (I : Set ℝ) : (leftEndFilter I).NeBot := by
  by_cases h : BddBelow I
  · rw [leftEndFilter_of_bddBelow h]; infer_instance
  · rw [leftEndFilter_of_not_bddBelow h]; infer_instance

/-- The right endpoint filter of any subset `I ⊆ ℝ` is nontrivial (`NeBot`). -/
instance rightEndFilter_neBot (I : Set ℝ) : (rightEndFilter I).NeBot := by
  by_cases h : BddAbove I
  · rw [rightEndFilter_of_bddAbove h]; infer_instance
  · rw [rightEndFilter_of_not_bddAbove h]; infer_instance

private lemma exists_gt_mem_of_isOpen {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ r ∈ I, s₀ < r :=
  (nhdsGT_neBot s₀).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hs₀)) self_mem_nhdsWithin)

private lemma sSup_gt_and_Ioo_subset_of_bddAbove {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hbdd : BddAbove I) :
    s₀ < sSup I ∧ Ioo s₀ (sSup I) ⊆ I := by
  obtain ⟨r, hrI, hr_gt⟩ := exists_gt_mem_of_isOpen hψ.isOpen hs₀
  refine ⟨lt_of_lt_of_le hr_gt (le_csSup hbdd hrI), fun t ht ↦ ?_⟩
  obtain ⟨u, huI, htu⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ ht.2
  exact hψ.ordConnected.out hs₀ huI ⟨ht.1.le, htu.le⟩

private lemma Ici_subset_of_not_bddAbove {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hunb : ¬ BddAbove I) :
    Ici s₀ ⊆ I := fun s hs ↦ by
  obtain ⟨r, hrI, hsr⟩ := not_bddAbove_iff.mp hunb s
  exact hψ.ordConnected.out hs₀ hrI ⟨hs, hsr.le⟩

private lemma inter_Ioi_mem_rightEndFilter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    I ∩ Ioi s₀ ∈ rightEndFilter I := by
  by_cases hbdd : BddAbove I
  · rw [rightEndFilter_of_bddAbove hbdd]
    obtain ⟨hlt, hsub⟩ := sSup_gt_and_Ioo_subset_of_bddAbove hψ hs₀ hbdd
    exact mem_of_superset (Ioo_mem_nhdsLT hlt) fun s hs ↦ ⟨hsub hs, hs.1⟩
  · rw [rightEndFilter_of_not_bddAbove hbdd]
    have hsub := Ici_subset_of_not_bddAbove hψ hs₀ hbdd
    exact mem_of_superset (Ioi_mem_atTop s₀) fun s hs ↦ ⟨hsub hs.le, hs⟩

/-- Any open convex interval `I ∋ 0` supporting a solution of `\eqref{s1}` belongs to
`rightEndFilter I`. -/
theorem IsSolitonODESol.mem_rightEndFilter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : I ∈ rightEndFilter I :=
  mem_of_superset (inter_Ioi_mem_rightEndFilter hψ hψ.zero_mem) inter_subset_left

private lemma bddAbove_preimage_neg_iff {I : Set ℝ} :
    BddAbove ((Neg.neg) ⁻¹' I) ↔ BddBelow I :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨-m, fun _ hs ↦ by linarith [hm (show - -_ ∈ I by simpa using hs)]⟩,
    fun ⟨m, hm⟩ ↦ ⟨-m, fun _ hs ↦ by linarith [hm (show -_ ∈ I from hs)]⟩⟩

private lemma bddBelow_preimage_neg_iff {I : Set ℝ} :
    BddBelow ((Neg.neg) ⁻¹' I) ↔ BddAbove I :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨-m, fun _ hs ↦ by linarith [hm (show - -_ ∈ I by simpa using hs)]⟩,
    fun ⟨m, hm⟩ ↦ ⟨-m, fun _ hs ↦ by linarith [hm (show -_ ∈ I from hs)]⟩⟩

private lemma tendsto_neg_leftEndFilter (I : Set ℝ) :
    Tendsto (fun s : ℝ ↦ -s) (leftEndFilter I) (rightEndFilter ((Neg.neg) ⁻¹' I)) := by
  by_cases hbdd : BddBelow I
  · rw [leftEndFilter_of_bddBelow hbdd,
      rightEndFilter_of_bddAbove (bddAbove_preimage_neg_iff.mpr hbdd)]
    rw [show sSup ((Neg.neg) ⁻¹' I) = -sInf I from Real.sSup_neg I]
    exact tendsto_nhdsWithin_iff.mpr ⟨(tendsto_neg (sInf I)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : sInf I < _) ↦ neg_lt_neg hs⟩
  · rw [leftEndFilter_of_not_bddBelow hbdd,
      rightEndFilter_of_not_bddAbove (mt bddAbove_preimage_neg_iff.mp hbdd)]
    exact tendsto_neg_atBot_atTop

private lemma tendsto_neg_rightEndFilter (I : Set ℝ) :
    Tendsto (fun s : ℝ ↦ -s) (rightEndFilter I) (leftEndFilter ((Neg.neg) ⁻¹' I)) := by
  by_cases hbdd : BddAbove I
  · rw [rightEndFilter_of_bddAbove hbdd,
      leftEndFilter_of_bddBelow (bddBelow_preimage_neg_iff.mpr hbdd)]
    rw [show sInf ((Neg.neg) ⁻¹' I) = -sSup I from Real.sInf_neg I]
    exact tendsto_nhdsWithin_iff.mpr ⟨(tendsto_neg (sSup I)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : _ < sSup I) ↦ neg_lt_neg hs⟩
  · rw [rightEndFilter_of_not_bddAbove hbdd,
      leftEndFilter_of_not_bddBelow (mt bddBelow_preimage_neg_iff.mp hbdd)]
    exact tendsto_neg_atTop_atBot

/-- Any open convex interval `I ∋ 0` supporting a solution of `\eqref{s1}` belongs to
`leftEndFilter I`. -/
theorem IsSolitonODESol.mem_leftEndFilter {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : I ∈ leftEndFilter I := by
  filter_upwards [(tendsto_neg_leftEndFilter I).eventually hψ.timeRev.mem_rightEndFilter] with s hs
  simpa using (show - -s ∈ I by simpa using hs)

/-! ### Internal Time-Reversal and `H ∪ C` Phase-Space Helpers -/

private lemma IsMaximalSolitonODESol.sol {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) : IsSolitonODESol a ψ I :=
  (isMaximalSolitonODESol_def a ψ I ▸ hψ).1

private lemma solitonTimeRev_zero_mem_H {ψ : ℝ → ℝ × ℝ × ℝ} (h0 : ψ 0 ∈ invariantH) :
    solitonTimeRev ψ 0 ∈ invariantH := by
  rw [mem_invariantH_iff] at h0 ⊢; simpa using h0

private lemma solitonTimeRev_zero_mem_C {ψ : ℝ → ℝ × ℝ × ℝ} (h0 : ψ 0 ∈ invariantC) :
    solitonTimeRev ψ 0 ∈ invariantC := by
  rw [mem_invariantC_iff] at h0 ⊢
  refine ⟨fun hz ↦ ?_, by simpa using h0.2.1, by simpa using h0.2.2⟩
  have h1 := congrArg Prod.fst hz
  simp only [solitonTimeRev_apply, neg_zero, Prod.fst_zero] at h1
  linarith [h0.2.2]

private lemma solitonTimeRev_zero_mem_HC {ψ : ℝ → ℝ × ℝ × ℝ}
    (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    solitonTimeRev ψ 0 ∈ invariantH ∪ invariantC :=
  h0.elim (fun h ↦ Or.inl (solitonTimeRev_zero_mem_H h))
    (fun h ↦ Or.inr (solitonTimeRev_zero_mem_C h))

private lemma mem_HC_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) {s : ℝ} (hs : s ∈ I) :
    ψ s ∈ invariantH ∪ invariantC :=
  h0.elim (fun hH ↦ Or.inl (hψ.mem_invariantH_of_zero hH hs))
    (fun hC ↦ Or.inr (hψ.mem_invariantC_of_zero hC hs))

private lemma alpha_pos_of_mem_HC {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) {s : ℝ} (hs : s ∈ I) :
    0 < (ψ s).1 :=
  (mem_HC_of_zero hψ h0 hs).elim (fun hH ↦ (mem_invariantH_iff _ |>.mp hH).2)
    (fun hC ↦ (mem_invariantC_iff _ |>.mp hC).2.2)

private lemma quad_bounds_of_mem_HC {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) {s : ℝ} (hs : s ∈ I) :
    -1 ≤ -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 ∧
      -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 ≤ 0 := by
  rcases mem_HC_of_zero hψ h0 hs with hH | hC
  · have hq := (mem_invariantH_iff _ |>.mp hH).1; exact ⟨by linarith, by linarith⟩
  · have hq := (mem_invariantC_iff _ |>.mp hC).2.1; exact ⟨by linarith, by linarith⟩

private lemma abs_tau_eta_le_alpha_of_mem_HC {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) {s : ℝ} (hs : s ∈ I) :
    |(ψ s).2.1| ≤ (ψ s).1 ∧ |(ψ s).2.2| ≤ (ψ s).1 := by
  have hα := alpha_pos_of_mem_HC hψ h0 hs
  have hq := (quad_bounds_of_mem_HC hψ h0 hs).2
  have hτ2 : (ψ s).2.1 ^ 2 ≤ (ψ s).1 ^ 2 := by nlinarith [sq_nonneg (ψ s).2.2]
  have hη2 : (ψ s).2.2 ^ 2 ≤ (ψ s).1 ^ 2 := by nlinarith [sq_nonneg (ψ s).2.1]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hτ2 hα.le), abs_le.mpr (abs_le_of_sq_le_sq' hη2 hα.le)⟩

/-! ### Lemma `l2`: Critical Points of `α` and `τ` on `H ∪ C` (`soliton_v2.tex`, L428–L456) -/

private lemma continuousOn_alpha {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : ContinuousOn (fun s ↦ (ψ s).1) I :=
  continuous_fst.comp_continuousOn hψ.continuousOn

private lemma continuousOn_tau {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
  (continuous_fst.comp continuous_snd).comp_continuousOn hψ.continuousOn

private lemma continuousOn_eta {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
  (continuous_snd.comp continuous_snd).comp_continuousOn hψ.continuousOn

private lemma continuousOn_tau_deriv {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) :
    ContinuousOn (fun s ↦ a * (ψ s).2.1 * (ψ s).2.2 + (ψ s).1) I :=
  ((continuousOn_const.mul (continuousOn_tau hψ)).mul (continuousOn_eta hψ)).add
    (continuousOn_alpha hψ)

private lemma pos_on_convex_of_ne_zero {D : Set ℝ} (hD : Convex ℝ D) {g : ℝ → ℝ}
    (hg : ContinuousOn g D) (hne : ∀ x ∈ D, g x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ D)
    (hpos : 0 < g x₀) {x : ℝ} (hx : x ∈ D) : 0 < g x := by
  by_contra hle
  have hlt : g x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
  have hsub : uIcc x₀ x ⊆ D := (convex_iff_ordConnected.mp hD).uIcc_subset hx₀ hx
  have hcont : ContinuousOn g (uIcc x₀ x) := hg.mono hsub
  obtain ⟨r, hr, hrz⟩ : ∃ r ∈ uIcc x₀ x, g r = 0 := by
    rcases le_total x₀ x with h1 | h2
    · rw [uIcc_of_le h1] at hcont ⊢; exact intermediate_value_Icc' h1 hcont ⟨hlt.le, hpos.le⟩
    · rw [uIcc_of_ge h2] at hcont ⊢; exact intermediate_value_Icc h2 hcont ⟨hlt.le, hpos.le⟩
  exact hne r (hsub hr) hrz

private lemma neg_on_convex_of_ne_zero {D : Set ℝ} (hD : Convex ℝ D) {g : ℝ → ℝ}
    (hg : ContinuousOn g D) (hne : ∀ x ∈ D, g x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ D)
    (hneg : g x₀ < 0) {x : ℝ} (hx : x ∈ D) : g x < 0 := by
  have := pos_on_convex_of_ne_zero hD (g := fun y ↦ -g y) hg.neg
    (fun y hy ↦ neg_ne_zero.mpr (hne y hy)) hx₀ (neg_pos.mpr hneg) hx
  linarith

private lemma tau_const_sign_of_forall_ne_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (hne : ∀ s ∈ I, (ψ s).2.1 ≠ 0) :
    (∀ s ∈ I, 0 < (ψ s).2.1) ∨ (∀ s ∈ I, (ψ s).2.1 < 0) := by
  rcases lt_or_gt_of_ne (hne 0 hψ.zero_mem) with hneg | hpos
  · exact Or.inr fun s hs ↦
      neg_on_convex_of_ne_zero hψ.convex (continuousOn_tau hψ) hne hψ.zero_mem hneg hs
  · exact Or.inl fun s hs ↦
      pos_on_convex_of_ne_zero hψ.convex (continuousOn_tau hψ) hne hψ.zero_mem hpos hs

private lemma strict_localMin_of_deriv2_pos {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    {f f' f'' : ℝ → ℝ} (hf : ∀ r ∈ I, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ I, HasDerivAt f' (f'' r) r) (hf''_cont : ContinuousAt f'' s₀)
    (hf'0 : f' s₀ = 0) (hf''0 : 0 < f'' s₀) :
    ∃ δ > 0, Ioo (s₀ - δ) (s₀ + δ) ⊆ I ∧
      (∀ r ∈ Ioo (s₀ - δ) s₀, f' r < 0) ∧
      (∀ r ∈ Ioo s₀ (s₀ + δ), 0 < f' r) ∧
      (∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), r ≠ s₀ → f s₀ < f r) ∧
      IsLocalMin f s₀ ∧ ¬ IsLocalMax f s₀ := by
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hf''_cont (f'' s₀ / 2) (half_pos hf''0)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hdist : ∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), dist r s₀ < δ := fun r hr ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsub : Ioo (s₀ - δ) (s₀ + δ) ⊆ I := fun r hr ↦
    hb₁ ((hdist r hr).trans_le (min_le_left _ _))
  have hf_cont : ContinuousOn f I := fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' I := fun r hr ↦ (hf' r hr).continuousAt.continuousWithinAt
  have hf'_mono : StrictMonoOn f' (Ioo (s₀ - δ) (s₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hf'_cont.mono hsub) fun r hr ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hr
    rw [(hf' r (hsub hr)).deriv]
    have hd := hb₂ ((hdist r hr).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hs₀_mem : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hd_neg : ∀ r ∈ Ioo (s₀ - δ) s₀, f' r < 0 := fun r hr ↦ by
    have := hf'_mono ⟨hr.1, by linarith [hr.2]⟩ hs₀_mem hr.2; linarith
  have hd_pos : ∀ r ∈ Ioo s₀ (s₀ + δ), 0 < f' r := fun r hr ↦ by
    have := hf'_mono hs₀_mem ⟨by linarith [hr.1], hr.2⟩ hr.1; linarith
  have hleft_anti : StrictAntiOn f (Ioc (s₀ - δ) s₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (hf_cont.mono fun r hr ↦ hsub ⟨hr.1, by linarith [hr.2]⟩) fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    rw [(hf r (hsub ⟨hr.1, by linarith [hr.2]⟩)).deriv]; exact hd_neg r hr
  have hright_mono : StrictMonoOn f (Ico s₀ (s₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (hf_cont.mono fun r hr ↦ hsub ⟨by linarith [hr.1], hr.2⟩) fun r hr ↦ ?_
    rw [interior_Ico] at hr
    rw [(hf r (hsub ⟨by linarith [hr.1], hr.2⟩)).deriv]; exact hd_pos r hr
  have hstrict : ∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), r ≠ s₀ → f s₀ < f r := fun r hr hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft_anti ⟨hr.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · exact hright_mono ⟨le_rfl, by linarith⟩ ⟨hgt.le, hr.2⟩ hgt
  have hmin : IsLocalMin f s₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ)]
      with r hr
    rcases eq_or_ne r s₀ with rfl | hne
    · exact le_rfl
    · exact (hstrict r hr hne).le
  have hnmax : ¬ IsLocalMax f s₀ := fun hloc ↦ by
    have hIoo := Ioo_mem_nhds (by linarith : s₀ - δ < s₀) (by linarith : s₀ < s₀ + δ)
    obtain ⟨u, ⟨hu_le, hu_oo⟩, hu_gt⟩ := (nhdsGT_neBot s₀).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hloc hIoo)) self_mem_nhdsWithin)
    linarith [show f u ≤ f s₀ from hu_le, hstrict u hu_oo (mem_Ioi.mp hu_gt).ne']
  exact ⟨δ, hδ, hsub, hd_neg, hd_pos, hstrict, hmin, hnmax⟩

private lemma strictMonoOn_alpha_of_tau_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSolitonODESol a ψ I) (hpos : ∀ s ∈ I, 0 < (ψ s).2.1) :
    StrictMonoOn (fun s ↦ (ψ s).1) I :=
  strictMonoOn_of_deriv_pos hsol.convex (continuousOn_alpha hsol) fun s hs ↦ by
    have hsI := interior_subset hs
    rw [(hsol.hasDerivAt_alpha hsI).deriv]; exact hpos s hsI

private lemma strictAntiOn_alpha_of_tau_neg {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSolitonODESol a ψ I) (hneg : ∀ s ∈ I, (ψ s).2.1 < 0) :
    StrictAntiOn (fun s ↦ (ψ s).1) I :=
  strictAntiOn_of_deriv_neg hsol.convex (continuousOn_alpha hsol) fun s hs ↦ by
    have hsI := interior_subset hs
    rw [(hsol.hasDerivAt_alpha hsI).deriv]; exact hneg s hsI

private lemma exists_Icc_left_of_ball {f : ℝ → ℝ} {u v δ : ℝ} (huv : u < v) (hδ : 0 < δ)
    (h : ∀ r ∈ Ioo (u - δ) (u + δ), r ≠ u → f r < f u) :
    ∃ r ∈ Icc u v, f r < f u := by
  let r := u + min (δ / 2) ((v - u) / 2)
  have hr_gt : u < r := by
    dsimp [r]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr huv))]
  refine ⟨r, ⟨hr_gt.le, ?_⟩, h r ⟨by linarith, ?_⟩ hr_gt.ne'⟩
  · dsimp [r]; linarith [min_le_right (δ / 2) ((v - u) / 2)]
  · dsimp [r]; linarith [min_le_left (δ / 2) ((v - u) / 2)]

private lemma exists_Icc_right_of_ball {f : ℝ → ℝ} {u v δ : ℝ} (huv : u < v) (hδ : 0 < δ)
    (h : ∀ r ∈ Ioo (v - δ) (v + δ), r ≠ v → f r < f v) :
    ∃ r ∈ Icc u v, f r < f v := by
  let r := v - min (δ / 2) ((v - u) / 2)
  have hr_lt : r < v := by
    dsimp [r]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr huv))]
  refine ⟨r, ⟨?_, hr_lt.le⟩, h r ⟨?_, by linarith⟩ hr_lt.ne⟩
  · dsimp [r]; linarith [min_le_right (δ / 2) ((v - u) / 2)]
  · dsimp [r]; linarith [min_le_left (δ / 2) ((v - u) / 2)]

private lemma exists_interior_isLocalMin_of_strict_ends {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Icc u v))
    (hu : ∃ r ∈ Icc u v, f r < f u) (hv : ∃ r ∈ Icc u v, f r < f v) :
    ∃ m ∈ Ioo u v, IsLocalMin f m := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, le_rfl, huv.le⟩ hcont
  obtain ⟨ru, hru, hfu⟩ := hu
  obtain ⟨rv, hrv, hfv⟩ := hv
  have hmu : m ≠ u := fun h ↦ by have hle : f m ≤ f ru := hmin hru; rw [h] at hle; linarith
  have hmv : m ≠ v := fun h ↦ by have hle : f m ≤ f rv := hmin hrv; rw [h] at hle; linarith
  have hm_oo : m ∈ Ioo u v := ⟨lt_of_le_of_ne hm.1 hmu.symm, lt_of_le_of_ne hm.2 hmv⟩
  exact ⟨m, hm_oo, hmin.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2)⟩

private lemma alpha_strict_localMin_at_tau_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {t : ℝ} (ht : t ∈ I) (hτt : (ψ t).2.1 = 0) :
    ∃ δ > 0, Ioo (t - δ) (t + δ) ⊆ I ∧
      (∀ r ∈ Ioo (t - δ) t, (ψ r).2.1 < 0) ∧
      (∀ r ∈ Ioo t (t + δ), 0 < (ψ r).2.1) ∧
      (∀ r ∈ Ioo (t - δ) (t + δ), r ≠ t → (ψ t).1 < (ψ r).1) ∧
      IsLocalMin (fun s ↦ (ψ s).1) t ∧ ¬ IsLocalMax (fun s ↦ (ψ s).1) t :=
  strict_localMin_of_deriv2_pos hψ.isOpen ht
    (fun r hr ↦ hψ.hasDerivAt_alpha hr) (fun r hr ↦ hψ.hasDerivAt_tau hr)
    ((continuousOn_tau_deriv hψ).continuousAt (hψ.isOpen.mem_nhds ht)) hτt
    (by rw [hτt]; ring_nf; exact alpha_pos_of_mem_HC hψ h0 ht)

private lemma tau_pos_right_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) {s : ℝ} (hs : s ∈ I) (hlt : s₀ < s) :
    0 < (ψ s).2.1 := by
  obtain ⟨δ₀, hδ₀, hsub₀, _, hpos₀, hstr₀, _, _⟩ :=
    alpha_strict_localMin_at_tau_zero hψ h0 hs₀ hτ0
  have hne : ∀ t ∈ I ∩ Ioi s₀, (ψ t).2.1 ≠ 0 := fun t ht hτt ↦ by
    obtain ⟨δ₁, hδ₁, _, _, _, hstr₁, _, _⟩ :=
      alpha_strict_localMin_at_tau_zero hψ h0 ht.1 hτt
    have hIcc : Icc s₀ t ⊆ I := hψ.ordConnected.out hs₀ ht.1
    obtain ⟨m, hm_oo, hloc_neg⟩ := exists_interior_isLocalMin_of_strict_ends
      (f := fun r ↦ -(ψ r).1) ht.2 ((continuousOn_alpha hψ).neg.mono hIcc)
      (exists_Icc_left_of_ball ht.2 hδ₀ fun r hr hne ↦ neg_lt_neg (hstr₀ r hr hne))
      (exists_Icc_right_of_ball ht.2 hδ₁ fun r hr hne ↦ neg_lt_neg (hstr₁ r hr hne))
    have hmI : m ∈ I := hIcc ⟨hm_oo.1.le, hm_oo.2.le⟩
    have hloc_max : IsLocalMax (fun r ↦ (ψ r).1) m := by
      filter_upwards [hloc_neg] with r hr; linarith
    have hτm : (ψ m).2.1 = 0 := by
      rw [← (hψ.hasDerivAt_alpha hmI).deriv]; exact hloc_max.deriv_eq_zero
    exact (alpha_strict_localMin_at_tau_zero hψ h0 hmI hτm).choose_spec.2.2.2.2.2.2 hloc_max
  let r₀ := s₀ + δ₀ / 2
  have hr₀_mem : r₀ ∈ Ioo s₀ (s₀ + δ₀) := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hr₀_J : r₀ ∈ I ∩ Ioi s₀ := ⟨hsub₀ ⟨by linarith [hr₀_mem.1], hr₀_mem.2⟩, hr₀_mem.1⟩
  exact pos_on_convex_of_ne_zero (hψ.convex.inter (convex_Ioi s₀))
    ((continuousOn_tau hψ).mono inter_subset_left) hne hr₀_J (hpos₀ r₀ hr₀_mem) ⟨hs, hlt⟩

private lemma tau_neg_left_of_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) {s : ℝ} (hs : s ∈ I) (hlt : s < s₀) :
    (ψ s).2.1 < 0 := by
  have hpos := tau_pos_right_of_zero hψ.timeRev (solitonTimeRev_zero_mem_HC h0)
    (show -s₀ ∈ (Neg.neg) ⁻¹' I by simpa using hs₀) (by simp [hτ0])
    (show -s ∈ (Neg.neg) ⁻¹' I by simpa using hs) (neg_lt_neg hlt)
  simp only [solitonTimeRev_apply, neg_neg] at hpos; linarith

/-- If `s₀ ∈ I` is a critical point of `α(s)` for a maximal solution of `\eqref{s1}` starting in
`H ∪ C`, then `τ(s₀) = 0`, `s₀` is the strict global minimum of `α` on `I`, `τ < 0` to the left of
`s₀`, `τ > 0` to the right of `s₀`, and `α` is strictly decreasing on `I ∩ (-∞, s₀]` and strictly
increasing on `I ∩ [s₀, +∞)`. -/
theorem lemma_l2_alpha_crit {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun s ↦ (ψ s).1) s₀ = 0) :
    (ψ s₀).2.1 = 0 ∧
      IsMinOn (fun s ↦ (ψ s).1) I s₀ ∧
      (∀ s ∈ I, s ≠ s₀ → (ψ s₀).1 < (ψ s).1) ∧
      (∀ s ∈ I, s < s₀ → (ψ s).2.1 < 0) ∧
      (∀ s ∈ I, s₀ < s → 0 < (ψ s).2.1) ∧
      StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Iic s₀) ∧
      StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici s₀) := by
  have hsol := hψ.sol
  have hτ0 : (ψ s₀).2.1 = 0 := by rwa [(hsol.hasDerivAt_alpha hs₀).deriv] at hcrit
  have hneg : ∀ s ∈ I, s < s₀ → (ψ s).2.1 < 0 := fun s hs hlt ↦
    tau_neg_left_of_zero hsol h0 hs₀ hτ0 hs hlt
  have hpos : ∀ s ∈ I, s₀ < s → 0 < (ψ s).2.1 := fun s hs hlt ↦
    tau_pos_right_of_zero hsol h0 hs₀ hτ0 hs hlt
  have hanti : StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Iic s₀) := by
    refine strictAntiOn_of_deriv_neg (hsol.convex.inter (convex_Iic s₀))
      ((continuousOn_alpha hsol).mono inter_subset_left) fun s hs ↦ ?_
    have hsI : s ∈ I := (interior_subset hs).1
    have hs_lt : s < s₀ := by
      have := interior_mono inter_subset_right hs; rwa [interior_Iic] at this
    rw [(hsol.hasDerivAt_alpha hsI).deriv]; exact hneg s hsI hs_lt
  have hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici s₀) := by
    refine strictMonoOn_of_deriv_pos (hsol.convex.inter (convex_Ici s₀))
      ((continuousOn_alpha hsol).mono inter_subset_left) fun s hs ↦ ?_
    have hsI : s ∈ I := (interior_subset hs).1
    have hs_gt : s₀ < s := by
      have := interior_mono inter_subset_right hs; rwa [interior_Ici] at this
    rw [(hsol.hasDerivAt_alpha hsI).deriv]; exact hpos s hsI hs_gt
  have hstrict : ∀ s ∈ I, s ≠ s₀ → (ψ s₀).1 < (ψ s).1 := fun s hs hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hs, hlt.le⟩ ⟨hs₀, le_rfl⟩ hlt
    · exact hmono ⟨hs₀, le_rfl⟩ ⟨hs, hgt.le⟩ hgt
  refine ⟨hτ0, fun s hs ↦ ?_, hstrict, hneg, hpos, hanti, hmono⟩
  rcases eq_or_ne s s₀ with rfl | hne
  · exact le_rfl
  · exact (hstrict s hs hne).le

/-- For every maximal solution of `\eqref{s1}` starting in `H ∪ C`, there exists `sBar ∈ I` such
that `α` is strictly monotone (strictly decreasing or strictly increasing) on `I ∩ (-∞, sBar]`
and on `I ∩ [sBar, +∞)`. -/
theorem lemma_l2_alpha_monotone_intervals {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    ∃ sBar ∈ I,
      (StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Iic sBar) ∨
        StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Iic sBar)) ∧
      (StrictAntiOn (fun s ↦ (ψ s).1) (I ∩ Ici sBar) ∨
        StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici sBar)) := by
  have hsol := hψ.sol
  by_cases hex : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0
  · obtain ⟨s₀, hs₀, hτ0⟩ := hex
    have hcrit : deriv (fun s ↦ (ψ s).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
    obtain ⟨_, _, _, _, _, hanti, hmono⟩ := lemma_l2_alpha_crit hψ h0 hs₀ hcrit
    exact ⟨s₀, hs₀, Or.inl hanti, Or.inr hmono⟩
  · push Not at hex
    refine ⟨0, hsol.zero_mem, ?_⟩
    rcases tau_const_sign_of_forall_ne_zero hsol hex with hpos | hneg
    · have hmono := strictMonoOn_alpha_of_tau_pos hsol hpos
      exact ⟨Or.inr (hmono.mono inter_subset_left), Or.inr (hmono.mono inter_subset_left)⟩
    · have hanti := strictAntiOn_alpha_of_tau_neg hsol hneg
      exact ⟨Or.inl (hanti.mono inter_subset_left), Or.inl (hanti.mono inter_subset_left)⟩

private lemma tau_crit_strict_local_extr {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun s ↦ (ψ s).2.1) s₀ = 0) :
    1 < a ^ 2 * (ψ s₀).2.1 ^ 2 ∧
      ((ψ s₀).2.1 < 0 →
        (∃ δ > 0, Ioo (s₀ - δ) (s₀ + δ) ⊆ I ∧
          (∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), r ≠ s₀ → (ψ s₀).2.1 < (ψ r).2.1)) ∧
        IsLocalMin (fun s ↦ (ψ s).2.1) s₀ ∧ ¬ IsLocalMax (fun s ↦ (ψ s).2.1) s₀) ∧
      (0 < (ψ s₀).2.1 →
        (∃ δ > 0, Ioo (s₀ - δ) (s₀ + δ) ⊆ I ∧
          (∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), r ≠ s₀ → (ψ r).2.1 < (ψ s₀).2.1)) ∧
        IsLocalMax (fun s ↦ (ψ s).2.1) s₀ ∧ ¬ IsLocalMin (fun s ↦ (ψ s).2.1) s₀) := by
  have hd0 : a * (ψ s₀).2.1 * (ψ s₀).2.2 + (ψ s₀).1 = 0 := by
    rwa [(hψ.hasDerivAt_tau hs₀).deriv] at hcrit
  have hα_pos : 0 < (ψ s₀).1 := alpha_pos_of_mem_HC hψ h0 hs₀
  have hτ_ne : (ψ s₀).2.1 ≠ 0 := fun hz ↦ by rw [hz] at hd0; linarith
  have hη_ne : (ψ s₀).2.2 ≠ 0 := fun hz ↦ by rw [hz] at hd0; linarith
  have hq := (quad_bounds_of_mem_HC hψ h0 hs₀).2
  have hgt1 : 1 < a ^ 2 * (ψ s₀).2.1 ^ 2 := by
    have hα_eq : (ψ s₀).1 = -a * (ψ s₀).2.1 * (ψ s₀).2.2 := by linarith
    have hpoly : (ψ s₀).2.2 ^ 2 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) + (ψ s₀).2.1 ^ 2 ≤ 0 := by
      calc (ψ s₀).2.2 ^ 2 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) + (ψ s₀).2.1 ^ 2
          = -(ψ s₀).1 ^ 2 + (ψ s₀).2.1 ^ 2 + (ψ s₀).2.2 ^ 2 := by rw [hα_eq]; ring
        _ ≤ 0 := hq
    by_contra hle
    have hη2 := sq_pos_of_ne_zero hη_ne
    have hτ2 := sq_pos_of_ne_zero hτ_ne
    linarith [mul_nonneg hη2.le (by linarith : 0 ≤ 1 - a ^ 2 * (ψ s₀).2.1 ^ 2)]
  let g : ℝ → ℝ := fun r ↦ a * (ψ r).2.1 * (ψ r).2.2 + (ψ r).1
  let g' : ℝ → ℝ := fun r ↦
    a * g r * (ψ r).2.2 + a * (ψ r).2.1 * (-a * (ψ r).2.1 ^ 2) + (ψ r).2.1
  have hg_deriv : ∀ r ∈ I, HasDerivAt g (g' r) r := fun r hr ↦
    (((hψ.hasDerivAt_tau hr).const_mul a).mul (hψ.hasDerivAt_eta hr)).add
      (hψ.hasDerivAt_alpha hr)
  have hg'_cont : ContinuousAt g' s₀ :=
    ((((continuousOn_const.mul (continuousOn_tau_deriv hψ)).mul (continuousOn_eta hψ)).add
      ((continuousOn_const.mul (continuousOn_tau hψ)).mul
        (continuousOn_const.mul ((continuousOn_tau hψ).pow 2)))).add
          (continuousOn_tau hψ)).continuousAt (hψ.isOpen.mem_nhds hs₀)
  have hg'0 : g' s₀ = (ψ s₀).2.1 * (1 - a ^ 2 * (ψ s₀).2.1 ^ 2) := by
    dsimp [g', g]; rw [hd0]; ring
  refine ⟨hgt1, fun hτ_neg ↦ ?_, fun hτ_pos ↦ ?_⟩
  · have hg'0_pos : 0 < g' s₀ := by rw [hg'0]; exact mul_pos_of_neg_of_neg hτ_neg (by linarith)
    obtain ⟨δ, hδ, hsub, _, _, hstrict, hmin, hnmax⟩ :=
      strict_localMin_of_deriv2_pos hψ.isOpen hs₀ (fun r hr ↦ hψ.hasDerivAt_tau hr)
        hg_deriv hg'_cont hd0 hg'0_pos
    exact ⟨⟨δ, hδ, hsub, hstrict⟩, hmin, hnmax⟩
  · have hg'0_neg : g' s₀ < 0 := by rw [hg'0]; exact mul_neg_of_pos_of_neg hτ_pos (by linarith)
    obtain ⟨δ, hδ, hsub, _, _, hstrict, hmin, hnmax⟩ :=
      strict_localMin_of_deriv2_pos hψ.isOpen hs₀
        (f := fun r ↦ -(ψ r).2.1) (f' := fun r ↦ -g r) (f'' := fun r ↦ -g' r)
        (fun r hr ↦ (hψ.hasDerivAt_tau hr).neg)
        (fun r hr ↦ (hg_deriv r hr).neg) hg'_cont.neg (by linarith) (by linarith)
    refine ⟨⟨δ, hδ, hsub, fun r hr hne ↦ by linarith [hstrict r hr hne]⟩, ?_, ?_⟩
    · filter_upwards [hmin] with r hr; linarith
    · intro hloc; exact hnmax (by filter_upwards [hloc] with r hr; linarith)

/-- If `s₀ ∈ I` is a critical point of `τ(s)` for a maximal solution of `\eqref{s1}` starting in
`H ∪ C`, then `a² τ(s₀)² > 1`, `s₀` is a local minimum of `τ` if and only if `τ(s₀) < 0`, and `s₀`
is a local maximum of `τ` if and only if `τ(s₀) > 0`. -/
theorem lemma_l2_tau_crit {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun s ↦ (ψ s).2.1) s₀ = 0) :
    1 < a ^ 2 * (ψ s₀).2.1 ^ 2 ∧
      (IsLocalMin (fun s ↦ (ψ s).2.1) s₀ ↔ (ψ s₀).2.1 < 0) ∧
      (IsLocalMax (fun s ↦ (ψ s).2.1) s₀ ↔ 0 < (ψ s₀).2.1) := by
  obtain ⟨hgt1, hmin_imp, hmax_imp⟩ := tau_crit_strict_local_extr hψ.sol h0 hs₀ hcrit
  have hτ_ne : (ψ s₀).2.1 ≠ 0 := fun hz ↦ by rw [hz] at hgt1; norm_num at hgt1
  refine ⟨hgt1, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
    · exact ⟨fun _ ↦ hneg, fun _ ↦ (hmin_imp hneg).2.1⟩
    · exact ⟨fun hloc ↦ ((hmax_imp hpos).2.2 hloc).elim, fun hn ↦ absurd hn (not_lt_of_gt hpos)⟩
  · rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
    · exact ⟨fun hloc ↦ ((hmin_imp hneg).2.2 hloc).elim, fun hp ↦ absurd hp (not_lt_of_gt hneg)⟩
    · exact ⟨fun _ ↦ hpos, fun _ ↦ (hmax_imp hpos).2.1⟩

/-! ### Critical-Point Uniqueness and Endpoint Equilibrium Helpers -/

private lemma no_interior_min_tau_of_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hJI : J ⊆ I) (hJc : Convex ℝ J) (hpos : ∀ s ∈ J, 0 < (ψ s).2.1)
    {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) {m : ℝ} (hm : m ∈ Ioo u v)
    (hloc : IsLocalMin (fun r ↦ (ψ r).2.1) m) : False := by
  have hmJ : m ∈ J := (convex_iff_ordConnected.mp hJc).out hu hv ⟨hm.1.le, hm.2.le⟩
  have hm_neg := ((lemma_l2_tau_crit hψ h0 (hJI hmJ) hloc.deriv_eq_zero).2.1).mp hloc
  linarith [hpos m hmJ]

private lemma subsingleton_crit_tau_of_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hJI : J ⊆ I) (hJc : Convex ℝ J) (hpos : ∀ s ∈ J, 0 < (ψ s).2.1) :
    {s ∈ J | deriv (fun r ↦ (ψ r).2.1) s = 0}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  wlog hlt : c₁ < c₂ generalizing c₁ c₂
  · exact this hc₂ hc₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨⟨δ₁, hδ₁, _, hstr₁⟩, _, _⟩ :=
    (tau_crit_strict_local_extr hψ.sol h0 (hJI hc₁.1) hc₁.2).2.2 (hpos c₁ hc₁.1)
  obtain ⟨⟨δ₂, hδ₂, _, hstr₂⟩, _, _⟩ :=
    (tau_crit_strict_local_extr hψ.sol h0 (hJI hc₂.1) hc₂.2).2.2 (hpos c₂ hc₂.1)
  have hIcc : Icc c₁ c₂ ⊆ I := ((convex_iff_ordConnected.mp hJc).out hc₁.1 hc₂.1).trans hJI
  obtain ⟨m, hm_oo, hloc⟩ := exists_interior_isLocalMin_of_strict_ends hlt
    ((continuousOn_tau hψ.sol).mono hIcc)
    (exists_Icc_left_of_ball hlt hδ₁ hstr₁) (exists_Icc_right_of_ball hlt hδ₂ hstr₂)
  exact no_interior_min_tau_of_pos hψ h0 hJI hJc hpos hc₁.1 hc₂.1 hm_oo hloc

private lemma deriv_tau_timeRev_eq_zero {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) {c : ℝ} (hc : c ∈ I)
    (hdc : deriv (fun r ↦ (ψ r).2.1) c = 0) :
    deriv (fun r ↦ (solitonTimeRev ψ r).2.1) (-c) = 0 := by
  have hd1 := hψ.timeRev.hasDerivAt_tau (show -c ∈ (Neg.neg) ⁻¹' I by simpa using hc)
  rw [hd1.deriv]
  have hd2 := (hψ.hasDerivAt_tau hc).deriv
  rw [hdc] at hd2
  simp only [solitonTimeRev_apply, neg_neg]; linarith

private lemma subsingleton_crit_tau_of_neg {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hJI : J ⊆ I) (hJc : Convex ℝ J) (hneg : ∀ s ∈ J, (ψ s).2.1 < 0) :
    {s ∈ J | deriv (fun r ↦ (ψ r).2.1) s = 0}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  let J' : Set ℝ := (Neg.neg) ⁻¹' J
  have hpos' : ∀ s ∈ J', 0 < (solitonTimeRev ψ s).2.1 := fun s hs ↦ by
    simp only [solitonTimeRev_apply]; linarith [hneg (-s) hs]
  have heq := subsingleton_crit_tau_of_pos hψ.timeRev (solitonTimeRev_zero_mem_HC h0)
    (fun s hs ↦ hJI hs) hJc.neg hpos'
    ⟨by simpa [J'] using hc₁.1, deriv_tau_timeRev_eq_zero hψ.sol (hJI hc₁.1) hc₁.2⟩
    ⟨by simpa [J'] using hc₂.1, deriv_tau_timeRev_eq_zero hψ.sol (hJI hc₂.1) hc₂.2⟩
  linarith

private lemma tau_le_crit_of_pos {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hJI : J ⊆ I) (hJc : Convex ℝ J) (hpos : ∀ s ∈ J, 0 < (ψ s).2.1)
    {c : ℝ} (hcJ : c ∈ J) (hcrit : deriv (fun r ↦ (ψ r).2.1) c = 0)
    {s : ℝ} (hsJ : s ∈ J) : (ψ s).2.1 ≤ (ψ c).2.1 := by
  obtain ⟨⟨δ, hδ, _, hstr⟩, _, _⟩ :=
    (tau_crit_strict_local_extr hψ.sol h0 (hJI hcJ) hcrit).2.2 (hpos c hcJ)
  rcases lt_trichotomy s c with hlt | rfl | hgt
  · have hIcc : Icc s c ⊆ I := ((convex_iff_ordConnected.mp hJc).out hsJ hcJ).trans hJI
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hlt.le⟩
      ((continuousOn_tau hψ.sol).mono hIcc)
    obtain ⟨rc, hrc, hfc⟩ := exists_Icc_right_of_ball hlt hδ hstr
    have hmc : m ≠ c := fun h ↦ by have hle : (ψ m).2.1 ≤ (ψ rc).2.1 := hmin hrc; linarith [h ▸ hle]
    have hms : m = s := by
      by_contra hne
      have hm_oo : m ∈ Ioo s c := ⟨lt_of_le_of_ne hm.1 (Ne.symm hne), lt_of_le_of_ne hm.2 hmc⟩
      exact no_interior_min_tau_of_pos hψ h0 hJI hJc hpos hsJ hcJ hm_oo
        (hmin.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2))
    exact hms ▸ hmin ⟨hlt.le, le_rfl⟩
  · exact le_rfl
  · have hIcc : Icc c s ⊆ I := ((convex_iff_ordConnected.mp hJc).out hcJ hsJ).trans hJI
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hgt.le⟩
      ((continuousOn_tau hψ.sol).mono hIcc)
    obtain ⟨rc, hrc, hfc⟩ := exists_Icc_left_of_ball hgt hδ hstr
    have hmc : m ≠ c := fun h ↦ by have hle : (ψ m).2.1 ≤ (ψ rc).2.1 := hmin hrc; linarith [h ▸ hle]
    have hms : m = s := by
      by_contra hne
      have hm_oo : m ∈ Ioo c s := ⟨lt_of_le_of_ne hm.1 hmc.symm, lt_of_le_of_ne hm.2 hne⟩
      exact no_interior_min_tau_of_pos hψ h0 hJI hJc hpos hcJ hsJ hm_oo
        (hmin.isLocalMin (Icc_mem_nhds hm_oo.1 hm_oo.2))
    exact hms ▸ hmin ⟨le_rfl, hgt.le⟩

private lemma tau_ge_crit_of_neg {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I J : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hJI : J ⊆ I) (hJc : Convex ℝ J) (hneg : ∀ s ∈ J, (ψ s).2.1 < 0)
    {c : ℝ} (hcJ : c ∈ J) (hcrit : deriv (fun r ↦ (ψ r).2.1) c = 0)
    {s : ℝ} (hsJ : s ∈ J) : (ψ c).2.1 ≤ (ψ s).2.1 := by
  let J' : Set ℝ := (Neg.neg) ⁻¹' J
  have hpos' : ∀ r ∈ J', 0 < (solitonTimeRev ψ r).2.1 := fun r hr ↦ by
    simp only [solitonTimeRev_apply]; linarith [hneg (-r) hr]
  have hle := tau_le_crit_of_pos hψ.timeRev (solitonTimeRev_zero_mem_HC h0)
    (fun r hr ↦ hJI hr) hJc.neg hpos' (show -c ∈ J' by simpa [J'] using hcJ)
    (deriv_tau_timeRev_eq_zero hψ.sol (hJI hcJ) hcrit) (show -s ∈ J' by simpa [J'] using hsJ)
  simp only [solitonTimeRev_apply, neg_neg] at hle; linarith

private lemma tendsto_rightEndFilter_of_monotoneOn_bddAbove {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {f : ℝ → ℝ}
    (hf : MonotoneOn f (I ∩ Ioi s₀)) (hbdd : ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, f s ≤ B) :
    ∃ L : ℝ, Tendsto f (rightEndFilter I) (𝓝 L) := by
  obtain ⟨B, hB⟩ := hbdd
  by_cases hbddI : BddAbove I
  · rw [rightEndFilter_of_bddAbove hbddI]
    obtain ⟨hlt, hsub⟩ := sSup_gt_and_Ioo_subset_of_bddAbove hψ hs₀ hbddI
    have hsub' : Ioo s₀ (sSup I) ⊆ I ∩ Ioi s₀ := fun s hs ↦ ⟨hsub hs, hs.1⟩
    exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hlt) (hf.mono hsub')
      ⟨B, forall_mem_image.mpr fun s hs ↦ hB s (hsub' hs)⟩⟩
  · rw [rightEndFilter_of_not_bddAbove hbddI]
    have hIci : Ici s₀ ⊆ I := Ici_subset_of_not_bddAbove hψ hs₀ hbddI
    let g : ℝ → ℝ := fun t ↦ f (max (s₀ + 1) t)
    have hg_mem : ∀ t, max (s₀ + 1) t ∈ I ∩ Ioi s₀ := fun t ↦ by
      have hgt : s₀ < max (s₀ + 1) t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact ⟨hIci hgt.le, hgt⟩
    have hg_mono : Monotone g := fun x y hxy ↦
      hf (hg_mem x) (hg_mem y) (max_le_max le_rfl hxy)
    have hg_bdd : BddAbove (range g) := ⟨B, by rintro _ ⟨t, rfl⟩; exact hB _ (hg_mem t)⟩
    refine ⟨⨆ t, g t, (tendsto_atTop_ciSup hg_mono hg_bdd).congr' ?_⟩
    filter_upwards [Ici_mem_atTop (s₀ + 1)] with t (ht : s₀ + 1 ≤ t)
    dsimp [g]; rw [max_eq_right ht]

private lemma tendsto_rightEndFilter_of_antitoneOn_bddBelow {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} (hs₀ : s₀ ∈ I) {f : ℝ → ℝ}
    (hf : AntitoneOn f (I ∩ Ioi s₀)) (hbdd : ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, B ≤ f s) :
    ∃ L : ℝ, Tendsto f (rightEndFilter I) (𝓝 L) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨L, hL⟩ := tendsto_rightEndFilter_of_monotoneOn_bddAbove hψ hs₀ (f := fun s ↦ -f s)
    (fun x hx y hy hxy ↦ neg_le_neg (hf hx hy hxy)) ⟨-B, fun s hs ↦ neg_le_neg (hB s hs)⟩
  exact ⟨-L, by simpa using hL.neg⟩

private lemma tendsto_atTop_rightEndFilter_of_monotoneOn {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (I ∩ Ioi s₀)) (hunb : ¬ ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, f s ≤ B) :
    Tendsto f (rightEndFilter I) atTop := by
  rw [tendsto_atTop]
  intro b
  have hex : ∃ s₁ ∈ I ∩ Ioi s₀, b < f s₁ := by
    by_contra h; push Not at h; exact hunb ⟨b, h⟩
  obtain ⟨s₁, hs₁, hb⟩ := hex
  filter_upwards [inter_Ioi_mem_rightEndFilter hψ hs₁.1] with s hs
  exact hb.le.trans (hf hs₁ ⟨hs.1, hs₁.2.trans hs.2⟩ hs.2.le)

private lemma tendsto_atBot_rightEndFilter_of_antitoneOn {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsSolitonODESol a ψ I) {s₀ : ℝ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (I ∩ Ioi s₀)) (hunb : ¬ ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, B ≤ f s) :
    Tendsto f (rightEndFilter I) atBot := by
  have hunb' : ¬ ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, -f s ≤ B := by
    rintro ⟨B, hB⟩; exact hunb ⟨-B, fun s hs ↦ by linarith [hB s hs]⟩
  have ht := tendsto_atTop_rightEndFilter_of_monotoneOn hψ (f := fun s ↦ -f s)
    (fun x hx y hy hxy ↦ neg_le_neg (hf hx hy hxy)) hunb'
  rwa [← tendsto_neg_atTop_iff]

private lemma tendsto_zero_atTop_of_alpha_bddAbove_right {a : ℝ} (ha : 0 < a)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I)
    (h0 : ψ 0 ∈ invariantH ∪ invariantC) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hα_mono : MonotoneOn (fun s ↦ (ψ s).1) (I ∩ Ioi s₀) ∨
      AntitoneOn (fun s ↦ (ψ s).1) (I ∩ Ioi s₀))
    (hα_bdd : ∃ B : ℝ, ∀ s ∈ I ∩ Ioi s₀, (ψ s).1 ≤ B)
    (hτ_sign : (∀ s ∈ I ∩ Ioi s₀, 0 ≤ (ψ s).2.1) ∨ (∀ s ∈ I ∩ Ioi s₀, (ψ s).2.1 ≤ 0)) :
    ¬ BddAbove I ∧ ψ 0 ∈ invariantC ∧ Tendsto ψ atTop (𝓝 (0, 0, 0)) := by
  have hsol := hψ.sol
  obtain ⟨B, hB⟩ := hα_bdd
  obtain ⟨α_lim, hα_tend⟩ : ∃ α_lim : ℝ, Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) (𝓝 α_lim) :=
    hα_mono.elim (fun hm ↦ tendsto_rightEndFilter_of_monotoneOn_bddAbove hsol hs₀ hm ⟨B, hB⟩)
      (fun ha_on ↦ tendsto_rightEndFilter_of_antitoneOn_bddBelow hsol hs₀ ha_on
        ⟨0, fun s hs ↦ (alpha_pos_of_mem_HC hsol h0 hs.1).le⟩)
  have hη_anti : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Ioi s₀) :=
    (hsol.eta_antitoneOn ha.le).mono inter_subset_left
  obtain ⟨η_lim, hη_tend⟩ := tendsto_rightEndFilter_of_antitoneOn_bddBelow hsol hs₀ hη_anti
    ⟨-B, fun s hs ↦ by
      linarith [abs_le.mp (abs_tau_eta_le_alpha_of_mem_HC hsol h0 hs.1).2, hB s hs]⟩
  let δ_val : ℝ := -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2
  have hτ_sq_tend :
      Tendsto (fun s ↦ (ψ s).2.1 ^ 2) (rightEndFilter I) (𝓝 (δ_val + α_lim ^ 2 - η_lim ^ 2)) := by
    refine ((tendsto_const_nhds.add (hα_tend.pow 2)).sub (hη_tend.pow 2)).congr' ?_
    filter_upwards [hsol.mem_rightEndFilter] with s hs
    have hq := hsol.quad_invariant hs; dsimp [δ_val]; linarith
  have habs_τ_tend :
      Tendsto (fun s ↦ |(ψ s).2.1|) (rightEndFilter I)
        (𝓝 (Real.sqrt (δ_val + α_lim ^ 2 - η_lim ^ 2))) :=
    ((Real.continuous_sqrt.continuousAt.tendsto).comp hτ_sq_tend).congr fun s ↦ by
      simp [Real.sqrt_sq_eq_abs]
  obtain ⟨τ_lim, hτ_tend⟩ : ∃ τ_lim : ℝ,
      Tendsto (fun s ↦ (ψ s).2.1) (rightEndFilter I) (𝓝 τ_lim) := by
    rcases hτ_sign with hnn | hnp
    · refine ⟨_, habs_τ_tend.congr' ?_⟩
      filter_upwards [inter_Ioi_mem_rightEndFilter hsol hs₀] with s hs
      exact abs_of_nonneg (hnn s hs)
    · refine ⟨_, habs_τ_tend.neg.congr' ?_⟩
      filter_upwards [inter_Ioi_mem_rightEndFilter hsol hs₀] with s hs
      rw [abs_of_nonpos (hnp s hs), neg_neg]
  let q : ℝ × ℝ × ℝ := (α_lim, τ_lim, η_lim)
  have hψ_tend : Tendsto ψ (rightEndFilter I) (𝓝 q) :=
    hα_tend.prodMk_nhds (hτ_tend.prodMk_nhds hη_tend)
  have hunbI : ¬ BddAbove I := fun hbddI ↦ by
    rw [rightEndFilter_of_bddAbove hbddI] at hψ_tend
    have hev_out := hψ.eventually_notMem_compact_at_sSup hbddI (isCompact_closedBall q 1)
    have hev_in := hψ_tend.eventually (Metric.closedBall_mem_nhds q zero_lt_one)
    exact (hev_out.and hev_in).exists.elim fun _ ⟨h1, h2⟩ ↦ h1 h2
  rw [rightEndFilter_of_not_bddAbove hunbI] at hψ_tend hα_tend hτ_tend hη_tend
  have hIci : Ici (0 : ℝ) ⊆ I := hsol.Ici_zero_subset_of_not_bddAbove hunbI
  have hode0 : solitonODE a q = 0 := hsol.solitonODE_eq_zero_of_tendsto_atTop hIci hψ_tend
  have hτ_eq0 : τ_lim = 0 := by simpa [q] using congrArg Prod.fst hode0
  have hα_eq0 : α_lim = 0 := by
    simpa [q, hτ_eq0] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hode0
  have hq_lim : Tendsto (fun s ↦ -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2) atTop
      (𝓝 (-α_lim ^ 2 + τ_lim ^ 2 + η_lim ^ 2)) :=
    ((hα_tend.pow 2).neg.add (hτ_tend.pow 2)).add (hη_tend.pow 2)
  have hq_const : Tendsto (fun s ↦ -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2) atTop
      (𝓝 δ_val) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
      exact (hsol.quad_invariant (hIci hs)).symm)
  have hδ_eq : -α_lim ^ 2 + τ_lim ^ 2 + η_lim ^ 2 = δ_val :=
    tendsto_nhds_unique hq_lim hq_const
  rw [hα_eq0, hτ_eq0] at hδ_eq
  rcases h0 with hH | hC
  · exfalso
    have hH_eq := (mem_invariantH_iff _ |>.mp hH).1
    dsimp [δ_val] at hδ_eq; nlinarith [sq_nonneg η_lim]
  · have hC_eq := (mem_invariantC_iff _ |>.mp hC).2.1
    dsimp [δ_val] at hδ_eq
    have hη_eq0 : η_lim = 0 := by nlinarith
    have hq_zero : q = (0, 0, 0) := by simp [q, hα_eq0, hτ_eq0, hη_eq0]
    exact ⟨hunbI, hC, hq_zero ▸ hψ_tend⟩

private lemma alpha_tendsto_rightEndFilter_of_tau_pos {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hpos : ∀ s ∈ I ∩ Ioi s₀, 0 < (ψ s).2.1) :
    Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop := by
  have hsol := hψ.sol
  have hmono : StrictMonoOn (fun s ↦ (ψ s).1) (I ∩ Ici s₀) := by
    refine strictMonoOn_of_deriv_pos (hsol.convex.inter (convex_Ici s₀))
      ((continuousOn_alpha hsol).mono inter_subset_left) fun s hs ↦ ?_
    have hsI : s ∈ I := (interior_subset hs).1
    have hs_gt : s₀ < s := by
      have := interior_mono inter_subset_right hs; rwa [interior_Ici] at this
    rw [(hsol.hasDerivAt_alpha hsI).deriv]; exact hpos s ⟨hsI, hs_gt⟩
  have hmono' : MonotoneOn (fun s ↦ (ψ s).1) (I ∩ Ioi s₀) :=
    hmono.monotoneOn.mono fun s hs ↦ ⟨hs.1, hs.2.le⟩
  refine tendsto_atTop_rightEndFilter_of_monotoneOn hsol hmono' fun hbdd ↦ ?_
  obtain ⟨hunb_above, _, htend_top⟩ := tendsto_zero_atTop_of_alpha_bddAbove_right ha hψ h0 hs₀
    (Or.inl hmono') hbdd (Or.inl fun s hs ↦ (hpos s hs).le)
  have hα_top : Tendsto (fun s ↦ (ψ s).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0, 0, 0)).comp htend_top
  have hIci : Ici s₀ ⊆ I := Ici_subset_of_not_bddAbove hsol hs₀ hunb_above
  have hge : (ψ s₀).1 ≤ 0 := ge_of_tendsto hα_top (by
    filter_upwards [Ioi_mem_atTop s₀] with s hs
    exact (hmono ⟨hs₀, le_rfl⟩ ⟨hIci hs.le, hs.le⟩ hs).le)
  linarith [alpha_pos_of_mem_HC hsol h0 hs₀]

private lemma antitoneOn_linear_alpha_eta {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSolitonODESol a ψ I) (k : ℝ) {s₁ : ℝ}
    (hτ : ∀ r ∈ I ∩ Ici s₁, 0 ≤ (ψ r).2.1 ∧ k ≤ a * (ψ r).2.1) :
    AntitoneOn (fun r ↦ k * (ψ r).1 + (ψ r).2.2) (I ∩ Ici s₁) := by
  let F : ℝ → ℝ := fun r ↦ k * (ψ r).1 + (ψ r).2.2
  have hF_deriv : ∀ r ∈ I, HasDerivAt F (k * (ψ r).2.1 + -a * (ψ r).2.1 ^ 2) r := fun r hr ↦
    ((hsol.hasDerivAt_alpha hr).const_mul k).add (hsol.hasDerivAt_eta hr)
  refine antitoneOn_of_deriv_nonpos (hsol.convex.inter (convex_Ici s₁))
    (((continuousOn_const.mul (continuousOn_alpha hsol)).add
      (continuousOn_eta hsol)).mono inter_subset_left)
    (fun r hr ↦ (hF_deriv r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
    fun r hr ↦ ?_
  have hr_mem : r ∈ I ∩ Ici s₁ := interior_subset hr
  rw [(hF_deriv r hr_mem.1).deriv]
  obtain ⟨h1, h2⟩ := hτ r hr_mem
  nlinarith

private lemma absurd_alpha_tendsto_top_of_tau_ge {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hsol : IsSolitonODESol a ψ I) (k : ℝ) {s₁ : ℝ} (hs₁ : s₁ ∈ I)
    (hα_top : Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop)
    (hτ_ge : ∀ r ∈ I ∩ Ici s₁, 0 ≤ (ψ r).2.1 ∧ k ≤ a * (ψ r).2.1)
    {L : ℝ} (hη_bd : ∀ r ∈ I ∩ Ioi s₁, L ≤ (ψ r).2.2) (hpos_k : 0 < k) : False := by
  have hF_anti := antitoneOn_linear_alpha_eta hsol k hτ_ge
  let U := (k * (ψ s₁).1 + (ψ s₁).2.2 - L) / k
  have hα_bd : ∀ r ∈ I ∩ Ioi s₁, (ψ r).1 ≤ U := fun r hr ↦ by
    have hFle := hF_anti ⟨hs₁, le_rfl⟩ ⟨hr.1, hr.2.le⟩ hr.2.le
    exact (le_div_iff₀ hpos_k).mpr (by linarith [hη_bd r hr])
  obtain ⟨r, _, hr2⟩ :=
    (((tendsto_atTop.mp hα_top) (U + 1)).and (inter_Ioi_mem_rightEndFilter hsol hs₁)).exists
  linarith [hα_bd r hr2]

/-! ### Lemma `l3`: Constant-Sign `τ` Solutions on `C` (`soliton_v2.tex`, L458–L487) -/

private lemma tendsto_zero_of_timeRev {ψ : ℝ → ℝ × ℝ × ℝ} {l₁ l₂ : Filter ℝ}
    (ht : Tendsto (solitonTimeRev ψ) l₂ (𝓝 (0, 0, 0)))
    (hneg : Tendsto (fun s : ℝ ↦ -s) l₁ l₂) :
    Tendsto ψ l₁ (𝓝 (0, 0, 0)) := by
  let invMap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, -p.2.1, -p.2.2)
  have hcont : Continuous invMap :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
      (continuous_snd.comp continuous_snd).neg)
  simpa [invMap, Function.comp_def] using (hcont.tendsto (0, 0, 0)).comp (ht.comp hneg)

/-- If `ψ` is a maximal solution of `\eqref{s1}` starting in `C` (`a > 0`) with `τ(s) > 0` for all
`s ∈ I`, then `α` is strictly increasing on `I`, `τ` is bounded on `I` with at most one critical
point, `I` is unbounded below (`ω_- = -∞`), `ψ(s) → (0, 0, 0)` as `s → -∞`, and both `-η(s)` and
`α(s)` tend to `+∞` at the right endpoint `ω_+`. -/
theorem lemma_l3_pos {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantC)
    (hτ : ∀ s ∈ I, 0 < (ψ s).2.1) :
    StrictMonoOn (fun s ↦ (ψ s).1) I ∧
      (∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M) ∧
      {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0}.Subsingleton ∧
      ¬ BddBelow I ∧
      Tendsto ψ atBot (𝓝 (0, 0, 0)) ∧
      Tendsto (fun s ↦ -(ψ s).2.2) (rightEndFilter I) atTop ∧
      Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop := by
  have hsol := hψ.sol
  have h0_HC : ψ 0 ∈ invariantH ∪ invariantC := Or.inr h0
  have hα_mono := strictMonoOn_alpha_of_tau_pos hsol hτ
  have hcrit_sub := subsingleton_crit_tau_of_pos hψ h0_HC Subset.rfl hsol.convex hτ
  have hrev_anti : AntitoneOn (fun s ↦ (solitonTimeRev ψ s).1) ((Neg.neg) ⁻¹' I ∩ Ioi 0) :=
    fun x hx y hy hxy ↦ by
      simp only [solitonTimeRev_apply]; exact hα_mono.monotoneOn hy.1 hx.1 (neg_le_neg hxy)
  have hrev_bdd : ∃ B : ℝ, ∀ s ∈ (Neg.neg) ⁻¹' I ∩ Ioi 0, (solitonTimeRev ψ s).1 ≤ B :=
    ⟨(ψ 0).1, fun s hs ↦ by
      simp only [solitonTimeRev_apply]
      exact hα_mono.monotoneOn hs.1 hsol.zero_mem (neg_nonpos.mpr hs.2.le)⟩
  have hrev_τ : ∀ s ∈ (Neg.neg) ⁻¹' I ∩ Ioi 0, (solitonTimeRev ψ s).2.1 ≤ 0 := fun s hs ↦ by
    simp only [solitonTimeRev_apply]; linarith [hτ (-s) hs.1]
  obtain ⟨hunb_rev, _, htend_rev⟩ := tendsto_zero_atTop_of_alpha_bddAbove_right ha hψ.timeRev
    (Or.inr (solitonTimeRev_zero_mem_C h0)) (by simpa using hsol.zero_mem)
    (Or.inr hrev_anti) hrev_bdd (Or.inr hrev_τ)
  have hunb_below : ¬ BddBelow I := mt bddAbove_preimage_neg_iff.mpr hunb_rev
  have htend_bot : Tendsto ψ atBot (𝓝 (0, 0, 0)) :=
    tendsto_zero_of_timeRev htend_rev tendsto_neg_atBot_atTop
  have hα_tend_top : Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop :=
    alpha_tendsto_rightEndFilter_of_tau_pos ha hψ h0_HC hsol.zero_mem fun s hs ↦ hτ s hs.1
  have hIic : Iic (0 : ℝ) ⊆ I := hsol.Iic_zero_subset_of_not_bddBelow hunb_below
  have hτ_bdd : ∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M := by
    by_cases hex_c : ∃ c ∈ I, deriv (fun r ↦ (ψ r).2.1) c = 0
    · obtain ⟨c, hcI, hcrit_c⟩ := hex_c
      exact ⟨(ψ c).2.1, fun s hs ↦ (abs_of_pos (hτ s hs)).symm ▸
        tau_le_crit_of_pos hψ h0_HC Subset.rfl hsol.convex hτ hcI hcrit_c hs⟩
    · push Not at hex_c
      let g : ℝ → ℝ := fun r ↦ a * (ψ r).2.1 * (ψ r).2.2 + (ψ r).1
      have hg_ne : ∀ s ∈ I, g s ≠ 0 := fun s hs hgs ↦
        hex_c s hs (by rw [(hsol.hasDerivAt_tau hs).deriv]; exact hgs)
      have hg_pos : ∀ s ∈ I, 0 < g s := by
        rcases lt_or_gt_of_ne (hg_ne 0 hsol.zero_mem) with hg0_neg | hg0_pos
        · exfalso
          have hanti_τ : AntitoneOn (fun s ↦ (ψ s).2.1) I :=
            (strictAntiOn_of_deriv_neg hsol.convex (continuousOn_tau hsol) fun s hs ↦ by
              have hsI := interior_subset hs
              rw [(hsol.hasDerivAt_tau hsI).deriv]
              exact neg_on_convex_of_ne_zero hsol.convex (continuousOn_tau_deriv hsol)
                hg_ne hsol.zero_mem hg0_neg hsI).antitoneOn
          have hτ_bot : Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) :=
            ((continuous_fst.comp continuous_snd).tendsto (0, 0, 0)).comp htend_bot
          have hle0 : (ψ 0).2.1 ≤ 0 := ge_of_tendsto hτ_bot (by
            filter_upwards [Iic_mem_atBot (0 : ℝ)] with s hs
            exact hanti_τ (hIic hs) hsol.zero_mem hs)
          linarith [hτ 0 hsol.zero_mem]
        · exact fun s hs ↦ pos_on_convex_of_ne_zero hsol.convex (continuousOn_tau_deriv hsol)
            hg_ne hsol.zero_mem hg0_pos hs
      have hτ_mono : MonotoneOn (fun s ↦ (ψ s).2.1) I :=
        (strictMonoOn_of_deriv_pos hsol.convex (continuousOn_tau hsol) fun s hs ↦ by
          have hsI := interior_subset hs
          rw [(hsol.hasDerivAt_tau hsI).deriv]; exact hg_pos s hsI).monotoneOn
      refine ⟨2 / a, fun s hs ↦ ?_⟩
      rw [abs_of_pos (hτ s hs)]
      by_contra hgt_2a
      push Not at hgt_2a
      have hF_anti := antitoneOn_linear_alpha_eta hsol 2 (s₁ := s) fun r hr ↦ by
        have haτ := mul_le_mul_of_nonneg_left (hgt_2a.le.trans (hτ_mono hs hr.1 hr.2)) ha.le
        rw [mul_div_cancel₀ _ ha.ne'] at haτ; exact ⟨(hτ r hr.1).le, haτ⟩
      have hα_bd_on : ∀ r ∈ I ∩ Ioi s, (ψ r).1 ≤ 2 * (ψ s).1 + (ψ s).2.2 := fun r hr ↦ by
        have hFle := hF_anti ⟨hs, le_rfl⟩ ⟨hr.1, hr.2.le⟩ hr.2.le
        linarith [abs_le.mp (abs_tau_eta_le_alpha_of_mem_HC hsol h0_HC hr.1).2]
      obtain ⟨r, _, hr2⟩ := (((tendsto_atTop.mp hα_tend_top) (2 * (ψ s).1 + (ψ s).2.2 + 1)).and
        (inter_Ioi_mem_rightEndFilter hsol hs)).exists
      linarith [hα_bd_on r hr2]
  have hη_bot : Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) :=
    ((continuous_snd.comp continuous_snd).tendsto (0, 0, 0)).comp htend_bot
  have hη_nonpos : ∀ s ∈ I, (ψ s).2.2 ≤ 0 := fun s hs ↦
    ge_of_tendsto hη_bot (by
      filter_upwards [Iic_mem_atBot (min s 0)] with r hr
      exact hsol.eta_antitoneOn ha.le (hIic (hr.trans (min_le_right s 0))) hs
        (hr.trans (min_le_left s 0)))
  obtain ⟨M, hM⟩ := hτ_bdd
  have hneg_η_tend : Tendsto (fun s ↦ -(ψ s).2.2) (rightEndFilter I) atTop := by
    rw [tendsto_atTop]
    intro b
    let b' := max b 0
    filter_upwards [(tendsto_atTop.mp hα_tend_top) (Real.sqrt (b' ^ 2 + M ^ 2)),
      hsol.mem_rightEndFilter] with s hsR hsI
    have hq := (mem_invariantC_iff _ |>.mp (hsol.mem_invariantC_of_zero h0 hsI)).2.1
    have hpos_s := alpha_pos_of_mem_HC hsol h0_HC hsI
    have hα_sq : b' ^ 2 + M ^ 2 ≤ (ψ s).1 ^ 2 := by
      have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (b' ^ 2 + M ^ 2)]) hsR
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hτ_sq : (ψ s).2.1 ^ 2 ≤ M ^ 2 := by
      have habs := abs_le.mp (hM s hsI)
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM s hsI)
      nlinarith
    have hb'_nn : 0 ≤ b' := le_max_right b 0
    have hneg_η_nn : 0 ≤ -(ψ s).2.2 := neg_nonneg.mpr (hη_nonpos s hsI)
    exact (le_max_left b 0).trans (by nlinarith)
  exact ⟨hα_mono, ⟨M, hM⟩, hcrit_sub, hunb_below, htend_bot, hneg_η_tend, hα_tend_top⟩

/-- If `ψ` is a maximal solution of `\eqref{s1}` starting in `C` (`a > 0`) with `τ(s) < 0` for all
`s ∈ I`, then `α` is strictly decreasing on `I`, `τ` is bounded on `I` with at most one critical
point, `I` is unbounded above (`ω_+ = +∞`), `ψ(s) → (0, 0, 0)` as `s → +∞`, and both `η(s)` and
`α(s)` tend to `+∞` at the left endpoint `ω_-`. -/
theorem lemma_l3_neg {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantC)
    (hτ : ∀ s ∈ I, (ψ s).2.1 < 0) :
    StrictAntiOn (fun s ↦ (ψ s).1) I ∧
      (∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M) ∧
      {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0}.Subsingleton ∧
      ¬ BddAbove I ∧
      Tendsto ψ atTop (𝓝 (0, 0, 0)) ∧
      Tendsto (fun s ↦ (ψ s).2.2) (leftEndFilter I) atTop ∧
      Tendsto (fun s ↦ (ψ s).1) (leftEndFilter I) atTop := by
  have hsol := hψ.sol
  have hτ_rev : ∀ s ∈ (Neg.neg) ⁻¹' I, 0 < (solitonTimeRev ψ s).2.1 := fun s hs ↦ by
    simp only [solitonTimeRev_apply]; linarith [hτ (-s) hs]
  obtain ⟨_, ⟨M, hM⟩, _, hunb_below_rev, htend_bot_rev, hη_rev, hα_rev⟩ :=
    lemma_l3_pos ha hψ.timeRev (solitonTimeRev_zero_mem_C h0) hτ_rev
  exact ⟨strictAntiOn_alpha_of_tau_neg hsol hτ,
    ⟨M, fun s hs ↦ by simpa using hM (-s) (show - -s ∈ I by simpa using hs)⟩,
    subsingleton_crit_tau_of_neg hψ (Or.inr h0) Subset.rfl hsol.convex hτ,
    mt bddBelow_preimage_neg_iff.mpr hunb_below_rev,
    tendsto_zero_of_timeRev htend_bot_rev tendsto_neg_atTop_atBot,
    by simpa [Function.comp_def] using hη_rev.comp (tendsto_neg_leftEndFilter I),
    by simpa [Function.comp_def] using hα_rev.comp (tendsto_neg_leftEndFilter I)⟩

/-! ### Lemma `l4`: Unique Critical Point of `α` on `H` (`soliton_v2.tex`, L489–L497) -/

private lemma not_forall_tau_neg_of_mem_H {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH) :
    ¬ (∀ s ∈ I, (ψ s).2.1 < 0) := fun hneg ↦ by
  have hsol := hψ.sol
  have hanti := strictAntiOn_alpha_of_tau_neg hsol hneg
  obtain ⟨_, h0C, _⟩ := tendsto_zero_atTop_of_alpha_bddAbove_right ha hψ (Or.inl h0)
    hsol.zero_mem (Or.inr (hanti.antitoneOn.mono inter_subset_left))
    ⟨(ψ 0).1, fun s hs ↦ (hanti hsol.zero_mem hs.1 hs.2).le⟩
    (Or.inr fun s hs ↦ (hneg s hs.1).le)
  exact Set.disjoint_left.mp disjoint_invariantH_invariantC h0 h0C

/-- Every maximal solution of `\eqref{s1}` starting in `H` (`a > 0`) has a unique point `s₀ ∈ I`
where `α'(s₀) = τ(s₀) = 0`. -/
theorem lemma_l4_unique_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH) :
    ∃! s₀, s₀ ∈ I ∧ (ψ s₀).2.1 = 0 := by
  have hsol := hψ.sol
  have hex : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0 := by
    by_contra hno
    push Not at hno
    rcases tau_const_sign_of_forall_ne_zero hsol hno with hpos | hneg
    · refine not_forall_tau_neg_of_mem_H ha hψ.timeRev (solitonTimeRev_zero_mem_H h0) fun s hs ↦ ?_
      simp only [solitonTimeRev_apply]; linarith [hpos (-s) hs]
    · exact not_forall_tau_neg_of_mem_H ha hψ h0 hneg
  obtain ⟨s₀, hs₀, hτ0⟩ := hex
  refine ⟨s₀, ⟨hs₀, hτ0⟩, fun s₁ ⟨hs₁, hτ1⟩ ↦ ?_⟩
  by_contra hne
  have hcrit : deriv (fun s ↦ (ψ s).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
  have hcrit1 : deriv (fun s ↦ (ψ s).1) s₁ = 0 := by rw [(hsol.hasDerivAt_alpha hs₁).deriv, hτ1]
  linarith [(lemma_l2_alpha_crit hψ (Or.inl h0) hs₀ hcrit).2.2.1 s₁ hs₁ hne,
    (lemma_l2_alpha_crit hψ (Or.inl h0) hs₁ hcrit1).2.2.1 s₀ hs₀ (Ne.symm hne)]

private lemma hc_tau_trichotomy {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    (∃ s₀ ∈ I, (ψ s₀).2.1 = 0) ∨
      (ψ 0 ∈ invariantC ∧ ((∀ s ∈ I, 0 < (ψ s).2.1) ∨ (∀ s ∈ I, (ψ s).2.1 < 0))) := by
  by_cases hcrit : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0
  · exact Or.inl hcrit
  · rcases h0 with hH | hC
    · obtain ⟨s₀, ⟨hs₀, hτ0⟩, _⟩ := lemma_l4_unique_crit ha hψ hH
      exact (hcrit ⟨s₀, hs₀, hτ0⟩).elim
    · push Not at hcrit
      exact Or.inr ⟨hC, tau_const_sign_of_forall_ne_zero hψ.sol hcrit⟩

/-! ### Lemmas `l5` and `l6`: Endpoint Blow-Up of `α` and `η` (`soliton_v2.tex`, L502–L533) -/

/-- Equivalence between `α` having a unique critical point on `I` and `τ` vanishing at some point
of `I` for maximal solutions starting in `H ∪ C`. -/
theorem exists_unique_alpha_crit_iff {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    (∃! s₀, s₀ ∈ I ∧ deriv (fun r ↦ (ψ r).1) s₀ = 0) ↔ ∃ s₀ ∈ I, (ψ s₀).2.1 = 0 := by
  have hsol := hψ.sol
  constructor
  · rintro ⟨s₀, ⟨hs₀, hcrit⟩, _⟩
    rw [(hsol.hasDerivAt_alpha hs₀).deriv] at hcrit
    exact ⟨s₀, hs₀, hcrit⟩
  · rintro ⟨s₀, hs₀, hτ0⟩
    have hcrit : deriv (fun r ↦ (ψ r).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
    refine ⟨s₀, ⟨hs₀, hcrit⟩, fun s₁ ⟨hs₁, hcrit1⟩ ↦ ?_⟩
    by_contra hne
    linarith [(lemma_l2_alpha_crit hψ h0 hs₀ hcrit).2.2.1 s₁ hs₁ hne,
      (lemma_l2_alpha_crit hψ h0 hs₁ hcrit1).2.2.1 s₀ hs₀ (Ne.symm hne)]

private lemma alpha_tendsto_rightEndFilter_of_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) :
    Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop := by
  have hcrit : deriv (fun r ↦ (ψ r).1) s₀ = 0 := by rw [(hψ.sol.hasDerivAt_alpha hs₀).deriv, hτ0]
  obtain ⟨_, _, _, _, hpos, _, _⟩ := lemma_l2_alpha_crit hψ h0 hs₀ hcrit
  exact alpha_tendsto_rightEndFilter_of_tau_pos ha hψ h0 hs₀ fun s hs ↦ hpos s hs.1 hs.2

/-- If `α(s)` has a critical point on `I` for a maximal solution of `\eqref{s1}` starting in
`H ∪ C` (`a > 0`), then `α(s) → +∞` at both endpoints `ω_-` and `ω_+`. -/
theorem lemma_l5_alpha_tendsto {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hcrit : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0) :
    Tendsto (fun s ↦ (ψ s).1) (leftEndFilter I) atTop ∧
      Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop := by
  obtain ⟨s₀, hs₀, hτ0⟩ := hcrit
  have hright := alpha_tendsto_rightEndFilter_of_crit ha hψ h0 hs₀ hτ0
  have hrev_right := alpha_tendsto_rightEndFilter_of_crit ha hψ.timeRev
    (solitonTimeRev_zero_mem_HC h0) (show -s₀ ∈ (Neg.neg) ⁻¹' I by simpa using hs₀)
    (by simp [hτ0])
  exact ⟨by simpa [Function.comp_def] using hrev_right.comp (tendsto_neg_leftEndFilter I), hright⟩

private lemma strictMonoOn_tau_right_of_no_crit {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0)
    (hex_c : ∀ c ∈ I ∩ Ioi s₀, deriv (fun r ↦ (ψ r).2.1) c ≠ 0) :
    (∃ r₀ : ℝ, r₀ ∈ I ∩ Ioi s₀) ∧
      (∀ s ∈ I ∩ Ioi s₀, 0 < a * (ψ s).2.1 * (ψ s).2.2 + (ψ s).1) ∧
      StrictMonoOn (fun s ↦ (ψ s).2.1) (I ∩ Ioi s₀) := by
  let J : Set ℝ := I ∩ Ioi s₀
  have hJc : Convex ℝ J := hsol.convex.inter (convex_Ioi s₀)
  let g : ℝ → ℝ := fun r ↦ a * (ψ r).2.1 * (ψ r).2.2 + (ψ r).1
  have hg_ne : ∀ s ∈ J, g s ≠ 0 := fun s hs hgs ↦
    hex_c s hs (by rw [(hsol.hasDerivAt_tau hs.1).deriv]; exact hgs)
  have hg_s₀ : 0 < g s₀ := by
    dsimp [g]; rw [hτ0]; ring_nf; exact alpha_pos_of_mem_HC hsol h0 hs₀
  have hg_ev : {r | 0 < g r} ∈ 𝓝 s₀ :=
    ((continuousOn_tau_deriv hsol).continuousAt (hsol.isOpen.mem_nhds hs₀)).eventually
      (lt_mem_nhds hg_s₀)
  obtain ⟨r₀, ⟨hr₀_I, hg_r₀⟩, hr₀_gt⟩ := (nhdsGT_neBot s₀).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem (hsol.isOpen.mem_nhds hs₀) hg_ev))
      self_mem_nhdsWithin)
  have hg_pos : ∀ s ∈ J, 0 < g s := fun s hs ↦
    pos_on_convex_of_ne_zero hJc ((continuousOn_tau_deriv hsol).mono inter_subset_left) hg_ne
      ⟨hr₀_I, hr₀_gt⟩ hg_r₀ hs
  have hmono : StrictMonoOn (fun s ↦ (ψ s).2.1) J :=
    strictMonoOn_of_deriv_pos hJc ((continuousOn_tau hsol).mono inter_subset_left) fun s hs ↦ by
      have hsJ : s ∈ J := interior_subset hs
      rw [(hsol.hasDerivAt_tau hsJ.1).deriv]; exact hg_pos s hsJ
  exact ⟨⟨r₀, hr₀_I, hr₀_gt⟩, hg_pos, hmono⟩

private lemma eta_tendsto_rightEndFilter_of_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) :
    Tendsto (fun s ↦ (ψ s).2.2) (rightEndFilter I) atBot := by
  have hsol := hψ.sol
  have hcrit : deriv (fun r ↦ (ψ r).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
  obtain ⟨_, _, _, _, hpos, _, _⟩ := lemma_l2_alpha_crit hψ h0 hs₀ hcrit
  have hα_top := alpha_tendsto_rightEndFilter_of_crit ha hψ h0 hs₀ hτ0
  refine tendsto_atBot_rightEndFilter_of_antitoneOn (s₀ := s₀) hsol
    ((hsol.eta_antitoneOn ha.le).mono inter_subset_left) fun ⟨B, hB⟩ ↦ ?_
  let J : Set ℝ := I ∩ Ioi s₀
  have hposJ : ∀ s ∈ J, 0 < (ψ s).2.1 := fun s hs ↦ hpos s hs.1 hs.2
  have hnot_τ_bdd : ∀ K : ℝ, 0 ≤ K → ¬ (∀ s ∈ J, (ψ s).2.1 ≤ K) := fun K _ hK_bd ↦ by
    let Mη := max |(ψ s₀).2.2| |B|
    let R := 1 + K ^ 2 + Mη ^ 2
    have hα_sq_bd : ∀ s ∈ J, (ψ s).1 ^ 2 ≤ R := fun s hs ↦ by
      have hq := (quad_bounds_of_mem_HC hsol h0 hs.1).1
      have hτ_s : (ψ s).2.1 ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [hposJ s hs]) (hK_bd s hs)
      have hη1 : -Mη ≤ (ψ s).2.2 := by
        linarith [hB s hs, le_max_right |(ψ s₀).2.2| |B|, neg_abs_le B]
      have hη2 : (ψ s).2.2 ≤ Mη := by
        linarith [hsol.eta_antitoneOn ha.le hs₀ hs.1 hs.2.le,
          le_max_left |(ψ s₀).2.2| |B|, le_abs_self (ψ s₀).2.2]
      dsimp [R]; nlinarith
    obtain ⟨s, hs1, hs2⟩ :=
      (((tendsto_atTop.mp hα_top) (R + 1)).and (inter_Ioi_mem_rightEndFilter hsol hs₀)).exists
    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
    nlinarith [hα_sq_bd s hs2]
  by_cases hex_c : ∃ c ∈ J, deriv (fun r ↦ (ψ r).2.1) c = 0
  · obtain ⟨c, hcJ, hcrit_c⟩ := hex_c
    exact hnot_τ_bdd (ψ c).2.1 (hposJ c hcJ).le fun s hs ↦
      tau_le_crit_of_pos hψ h0 inter_subset_left (hsol.convex.inter (convex_Ioi s₀))
        hposJ hcJ hcrit_c hs
  · push Not at hex_c
    obtain ⟨_, _, hτ_smono⟩ := strictMonoOn_tau_right_of_no_crit hsol h0 hs₀ hτ0 hex_c
    have hτ_bd_1a := hnot_τ_bdd (1 / a) (by positivity)
    push Not at hτ_bd_1a
    obtain ⟨s₁, hs₁J, hgt_1a⟩ := hτ_bd_1a
    refine absurd_alpha_tendsto_top_of_tau_ge hsol 1 hs₁J.1 hα_top (fun r hr ↦ ?_)
      (fun r hr ↦ hB r ⟨hr.1, hs₁J.2.trans hr.2⟩) one_pos
    have hrJ : r ∈ J := ⟨hr.1, hs₁J.2.trans_le hr.2⟩
    have haτ := mul_le_mul_of_nonneg_left (hgt_1a.le.trans (hτ_smono.monotoneOn hs₁J hrJ hr.2))
      ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at haτ
    exact ⟨(hposJ r hrJ).le, haτ⟩

/-- If `α(s)` has a critical point on `I` for a maximal solution of `\eqref{s1}` starting in
`H ∪ C` (`a > 0`), then `η(s) → +∞` at `ω_-` and `η(s) → -∞` at `ω_+`. -/
theorem lemma_l6_eta_tendsto {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hcrit : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0) :
    Tendsto (fun s ↦ (ψ s).2.2) (leftEndFilter I) atTop ∧
      Tendsto (fun s ↦ (ψ s).2.2) (rightEndFilter I) atBot := by
  obtain ⟨s₀, hs₀, hτ0⟩ := hcrit
  have hright := eta_tendsto_rightEndFilter_of_crit ha hψ h0 hs₀ hτ0
  have hrev_right := eta_tendsto_rightEndFilter_of_crit ha hψ.timeRev
    (solitonTimeRev_zero_mem_HC h0) (show -s₀ ∈ (Neg.neg) ⁻¹' I by simpa using hs₀)
    (by simp [hτ0])
  have hleft : Tendsto (fun s ↦ (ψ s).2.2) (leftEndFilter I) atTop := by
    rw [← tendsto_neg_atBot_iff]
    simpa [Function.comp_def] using hrev_right.comp (tendsto_neg_leftEndFilter I)
  exact ⟨hleft, hright⟩

/-! ### Lemma `l7`: Boundedness and Two Critical Points of `τ` (`soliton_v2.tex`, L535–L583) -/

private lemma exists_crit_tau_right_of_alpha_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ0 : (ψ s₀).2.1 = 0) :
    ∃ s₂ ∈ I ∩ Ioi s₀, deriv (fun r ↦ (ψ r).2.1) s₂ = 0 := by
  by_contra hex_c
  push Not at hex_c
  have hsol := hψ.sol
  have hcrit : deriv (fun r ↦ (ψ r).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
  obtain ⟨_, _, _, _, hpos, _, _⟩ := lemma_l2_alpha_crit hψ h0 hs₀ hcrit
  have hα_top := alpha_tendsto_rightEndFilter_of_crit ha hψ h0 hs₀ hτ0
  have hη_bot := eta_tendsto_rightEndFilter_of_crit ha hψ h0 hs₀ hτ0
  let J : Set ℝ := I ∩ Ioi s₀
  have hposJ : ∀ s ∈ J, 0 < (ψ s).2.1 := fun s hs ↦ hpos s hs.1 hs.2
  obtain ⟨⟨r₀, hr₀J⟩, hg_pos, hτ_smono⟩ :=
    strictMonoOn_tau_right_of_no_crit hsol h0 hs₀ hτ0 hex_c
  have hclaim : ∀ r₁ ∈ J, a * (ψ r₁).2.1 < 1 := fun r₁ hr₁J ↦ by
    by_contra hge1
    push Not at hge1
    obtain ⟨r₂, hr₂_I, hr₂_gt⟩ := exists_gt_mem_of_isOpen hsol.isOpen hr₁J.1
    have hr₂J : r₂ ∈ J := ⟨hr₂_I, hr₁J.2.trans hr₂_gt⟩
    have haτ_r₂ : 1 < a * (ψ r₂).2.1 :=
      hge1.trans_lt (mul_lt_mul_of_pos_left (hτ_smono hr₁J hr₂J hr₂_gt) ha)
    let θ := a ^ 2 * (ψ r₂).2.1 ^ 2
    have hθ_sub : 0 < θ - 1 := by dsimp [θ]; nlinarith
    let Q := (1 + (ψ r₂).2.1 ^ 2) / (θ - 1)
    have hQ_pos : 0 < Q := div_pos (by positivity) hθ_sub
    let K := max (1 / a + 1) (Real.sqrt Q + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have haK : 1 < a * K := by
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (1 / a + 1) (Real.sqrt Q + 1)) ha.le
      rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at h2; linarith
    have hK_sq_gt : 1 + (ψ r₂).2.1 ^ 2 < (θ - 1) * K ^ 2 := by
      have h1 : Real.sqrt Q < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg Q]) h1
      rw [Real.sq_sqrt hQ_pos.le] at h2
      exact (div_lt_iff₀' hθ_sub).mp h2
    obtain ⟨s, hs_η, hs_gt_r₂⟩ :=
      (((tendsto_atBot.mp hη_bot) (-K)).and (inter_Ioi_mem_rightEndFilter hsol hr₂_I)).exists
    have hsJ : s ∈ J := ⟨hs_gt_r₂.1, hr₂J.2.trans hs_gt_r₂.2⟩
    have hτ_sq_ge : (ψ r₂).2.1 ^ 2 ≤ (ψ s).2.1 ^ 2 :=
      sq_le_sq' (by linarith [hposJ r₂ hr₂J, hposJ s hsJ]) (hτ_smono hr₂J hsJ hs_gt_r₂.2).le
    have hK_sq_le : K ^ 2 ≤ (ψ s).2.2 ^ 2 := by nlinarith
    have haη_gt1 : 1 < a ^ 2 * (ψ s).2.2 ^ 2 := by nlinarith
    have hprod_pos : 0 < -a * (ψ s).2.1 * (ψ s).2.2 := by
      have : 0 < a * (ψ s).2.1 := mul_pos ha (hposJ s hsJ); nlinarith
    have hineq1 : (a ^ 2 * (ψ s).2.2 ^ 2 - 1) * (ψ s).2.1 ^ 2 < 1 + (ψ s).2.2 ^ 2 := by
      nlinarith [hg_pos s hsJ, (quad_bounds_of_mem_HC hsol h0 hsJ.1).1]
    have hineq2 := mul_le_mul_of_nonneg_left hτ_sq_ge (by linarith : 0 ≤ a ^ 2 * (ψ s).2.2 ^ 2 - 1)
    have hineq3 : (θ - 1) * (ψ s).2.2 ^ 2 < 1 + (ψ r₂).2.1 ^ 2 := by dsimp [θ]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hK_sq_le hθ_sub.le]
  have hpm_mono : ∀ c : ℝ, (∀ s ∈ J, c * a * (ψ s).2.1 ≤ 1) →
      MonotoneOn (fun s ↦ (ψ s).1 + c * (ψ s).2.2) (I ∩ Ici r₀) := fun c hc_bd ↦ by
    let G : ℝ → ℝ := fun s ↦ (ψ s).1 + c * (ψ s).2.2
    have hG_deriv : ∀ s ∈ I, HasDerivAt G ((ψ s).2.1 + c * (-a * (ψ s).2.1 ^ 2)) s := fun s hs ↦
      (hsol.hasDerivAt_alpha hs).add ((hsol.hasDerivAt_eta hs).const_mul c)
    refine monotoneOn_of_deriv_nonneg (hsol.convex.inter (convex_Ici r₀))
      (((continuousOn_alpha hsol).add (continuousOn_const.mul (continuousOn_eta hsol))).mono
        inter_subset_left)
      (fun s hs ↦ (hG_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    have hsJ : s ∈ J := ⟨hs_mem.1, hr₀J.2.trans_le hs_mem.2⟩
    rw [(hG_deriv s hs_mem.1).deriv]; nlinarith [hposJ s hsJ, hc_bd s hsJ]
  let f : ℝ → ℝ := fun s ↦ (ψ s).1 + 1 * (ψ s).2.2
  let h : ℝ → ℝ := fun s ↦ (ψ s).1 + (-1) * (ψ s).2.2
  have hf_mono : MonotoneOn f (I ∩ Ici r₀) :=
    hpm_mono 1 fun s hs ↦ by linarith [hclaim s hs]
  have hh_mono : MonotoneOn h (I ∩ Ici r₀) :=
    hpm_mono (-1) fun s hs ↦ by nlinarith [hposJ s hs]
  have hfh_r₀_pos : 0 < f r₀ * h r₀ := by
    have hq := (quad_bounds_of_mem_HC hsol h0 hr₀J.1).2
    have hτ_pos : 0 < (ψ r₀).2.1 ^ 2 := sq_pos_of_pos (hposJ r₀ hr₀J)
    dsimp [f, h]; nlinarith
  have hsum_r₀_pos : 0 < f r₀ + h r₀ := by
    dsimp [f, h]; linarith [alpha_pos_of_mem_HC hsol h0 hr₀J.1]
  have hf_r₀_pos : 0 < f r₀ := by nlinarith
  have hh_r₀_pos : 0 < h r₀ := by nlinarith
  let C_prod := 1 + (1 / a) ^ 2
  let U_bd := (C_prod / h r₀ + C_prod / f r₀) / 2
  have hα_bd_on : ∀ s ∈ I ∩ Ioi r₀, (ψ s).1 ≤ U_bd := fun s hs ↦ by
    have hsJ : s ∈ J := ⟨hs.1, hr₀J.2.trans hs.2⟩
    have hfs_ge : f r₀ ≤ f s := hf_mono ⟨hr₀J.1, le_rfl⟩ ⟨hs.1, hs.2.le⟩ hs.2.le
    have hhs_ge : h r₀ ≤ h s := hh_mono ⟨hr₀J.1, le_rfl⟩ ⟨hs.1, hs.2.le⟩ hs.2.le
    have hτ_lt : (ψ s).2.1 < 1 / a := (lt_div_iff₀' ha).mpr (hclaim s hsJ)
    have hτ_sq : (ψ s).2.1 ^ 2 ≤ (1 / a) ^ 2 :=
      sq_le_sq' (by linarith [hposJ s hsJ, div_pos zero_lt_one ha]) hτ_lt.le
    have hprod_le : f s * h s ≤ C_prod := by
      dsimp [f, h, C_prod]; nlinarith [(quad_bounds_of_mem_HC hsol h0 hs.1).1]
    have hf_le : f s ≤ C_prod / h r₀ := (le_div_iff₀ hh_r₀_pos).mpr
      ((mul_le_mul_of_nonneg_left hhs_ge (hf_r₀_pos.le.trans hfs_ge)).trans hprod_le)
    have hh_le : h s ≤ C_prod / f r₀ := (le_div_iff₀ hf_r₀_pos).mpr
      ((mul_comm (h s) (f r₀) ▸
        mul_le_mul_of_nonneg_right hfs_ge (hh_r₀_pos.le.trans hhs_ge)).trans hprod_le)
    have h2α : 2 * (ψ s).1 = f s + h s := by dsimp [f, h]; ring
    dsimp [U_bd]; linarith
  obtain ⟨s, _, hs2⟩ := (((tendsto_atTop.mp hα_top) (U_bd + 1)).and
    (inter_Ioi_mem_rightEndFilter hsol hr₀J.1)).exists
  linarith [hα_bd_on s hs2]

/-- If `α(s)` has a critical point on `I` for a maximal solution of `\eqref{s1}` starting in
`H ∪ C` (`a > 0`), then `τ(s)` is **bounded** on `I` and has exactly two critical points
`s₁ < s₂` in `I`, which are the global minimum and global maximum of `τ` on `I`. -/
theorem lemma_l7_tau_bounded_two_crit {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC)
    (hcrit : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0) :
    (∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M) ∧
      {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0}.ncard = 2 ∧
      ∃ s₁ ∈ I, ∃ s₂ ∈ I, s₁ < s₂ ∧
        {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0} = {s₁, s₂} ∧
        ∀ s ∈ I, (ψ s₁).2.1 ≤ (ψ s).2.1 ∧ (ψ s).2.1 ≤ (ψ s₂).2.1 := by
  obtain ⟨s₀, hs₀, hτ0⟩ := hcrit
  have hsol := hψ.sol
  have hcrit_α : deriv (fun r ↦ (ψ r).1) s₀ = 0 := by rw [(hsol.hasDerivAt_alpha hs₀).deriv, hτ0]
  obtain ⟨_, _, _, hneg, hpos, _, _⟩ := lemma_l2_alpha_crit hψ h0 hs₀ hcrit_α
  obtain ⟨s₂, hs₂J, hcrit_s₂⟩ := exists_crit_tau_right_of_alpha_crit ha hψ h0 hs₀ hτ0
  obtain ⟨u, huJ, hcrit_u⟩ := exists_crit_tau_right_of_alpha_crit ha hψ.timeRev
    (solitonTimeRev_zero_mem_HC h0) (show -s₀ ∈ (Neg.neg) ⁻¹' I by simpa using hs₀)
    (by simp [hτ0])
  let s₁ := -u
  have hs₁I : s₁ ∈ I := by simpa [s₁] using huJ.1
  have hs₁_lt : s₁ < s₀ := by dsimp [s₁]; linarith [mem_Ioi.mp huJ.2]
  have hcrit_s₁ : deriv (fun r ↦ (ψ r).2.1) s₁ = 0 := by
    have hd := deriv_tau_timeRev_eq_zero hψ.timeRev.sol huJ.1 hcrit_u
    rwa [solitonTimeRev_involutive ψ] at hd
  have hs₁_lt_s₂ : s₁ < s₂ := hs₁_lt.trans hs₂J.2
  have hsub_pos := subsingleton_crit_tau_of_pos hψ h0 inter_subset_left
    (hsol.convex.inter (convex_Ioi s₀)) (fun s hs ↦ hpos s hs.1 hs.2)
  have hsub_neg := subsingleton_crit_tau_of_neg hψ h0 inter_subset_left
    (hsol.convex.inter (convex_Iio s₀)) (fun s hs ↦ hneg s hs.1 hs.2)
  have hset_eq : {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0} = {s₁, s₂} := by
    ext s; simp only [Set.mem_ofPred, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.elim (fun e ↦ e ▸ ⟨hs₁I, hcrit_s₁⟩) (fun e ↦ e ▸ ⟨hs₂J.1, hcrit_s₂⟩)⟩
    rintro ⟨hsI, hds⟩
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · exact Or.inl (hsub_neg ⟨⟨hsI, hlt⟩, hds⟩ ⟨⟨hs₁I, hs₁_lt⟩, hcrit_s₁⟩)
    · exfalso; rw [(hsol.hasDerivAt_tau hs₀).deriv, hτ0] at hds
      linarith [alpha_pos_of_mem_HC hsol h0 hs₀]
    · exact Or.inr (hsub_pos ⟨⟨hsI, hgt⟩, hds⟩ ⟨hs₂J, hcrit_s₂⟩)
  have hτ_s₁_neg : (ψ s₁).2.1 < 0 := hneg s₁ hs₁I hs₁_lt
  have hτ_s₂_pos : 0 < (ψ s₂).2.1 := hpos s₂ hs₂J.1 hs₂J.2
  have hbounds : ∀ s ∈ I, (ψ s₁).2.1 ≤ (ψ s).2.1 ∧ (ψ s).2.1 ≤ (ψ s₂).2.1 := fun s hsI ↦ by
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · exact ⟨tau_ge_crit_of_neg hψ h0 inter_subset_left
        (hsol.convex.inter (convex_Iio s₀)) (fun r hr ↦ hneg r hr.1 hr.2)
        ⟨hs₁I, hs₁_lt⟩ hcrit_s₁ ⟨hsI, hlt⟩, (hneg s hsI hlt).le.trans hτ_s₂_pos.le⟩
    · rw [hτ0]; exact ⟨hτ_s₁_neg.le, hτ_s₂_pos.le⟩
    · exact ⟨hτ_s₁_neg.le.trans (hpos s hsI hgt).le,
        tau_le_crit_of_pos hψ h0 inter_subset_left
          (hsol.convex.inter (convex_Ioi s₀)) (fun r hr ↦ hpos r hr.1 hr.2)
          hs₂J hcrit_s₂ ⟨hsI, hgt⟩⟩
  refine ⟨⟨max |(ψ s₁).2.1| |(ψ s₂).2.1|, fun s hsI ↦ abs_le.mpr ?_⟩,
    by rw [hset_eq]; exact Set.ncard_pair hs₁_lt_s₂.ne,
    s₁, hs₁I, s₂, hs₂J.1, hs₁_lt_s₂, hset_eq, hbounds⟩
  obtain ⟨h1, h2⟩ := hbounds s hsI
  exact ⟨by linarith [le_max_left |(ψ s₁).2.1| |(ψ s₂).2.1|, neg_abs_le (ψ s₁).2.1],
    by linarith [le_max_right |(ψ s₁).2.1| |(ψ s₂).2.1|, le_abs_self (ψ s₂).2.1]⟩

/-- Counterexample on the genuine maximal ODE carrier (`a = 1`, initial state `(1, 0, 0) ∈ H`)
showing that a maximal solution starting in `H ∪ C` whose `α`-component has one critical point has
bounded — rather than unbounded — `τ` on `I`. -/
theorem erratum_lemma_l7_unbounded_counterexample :
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsMaximalSolitonODESol 1 ψ I ∧
      ψ 0 = (1, 0, 0) ∧
      ψ 0 ∈ invariantH ∧
      (∃! s₀, s₀ ∈ I ∧ deriv (fun r ↦ (ψ r).1) s₀ = 0) ∧
      (∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M) ∧
      ¬ (∀ M : ℝ, ∃ s ∈ I, M < |(ψ s).2.1|) := by
  obtain ⟨I, ψ, hψ0, hmax, _⟩ := exists_isMaximalSolitonODESol 1 (1, 0, 0)
  have h0H : ψ 0 ∈ invariantH := by rw [hψ0, mem_invariantH_iff]; norm_num
  have hcrit_ex : ∃ s₀ ∈ I, (ψ s₀).2.1 = 0 := ⟨0, hmax.sol.zero_mem, by simp [hψ0]⟩
  have huniq := (exists_unique_alpha_crit_iff hmax (Or.inl h0H)).mpr hcrit_ex
  obtain ⟨⟨M, hM⟩, _, _⟩ := lemma_l7_tau_bounded_two_crit zero_lt_one hmax (Or.inl h0H) hcrit_ex
  refine ⟨I, ψ, hmax, hψ0, h0H, huniq, ⟨M, hM⟩, fun hunb ↦ ?_⟩
  obtain ⟨s, hsI, hgt⟩ := hunb M
  linarith [hM s hsI]

/-! ### Lemma `lb8`: Global Existence `I = ℝ` on `H ∪ C` (`soliton_v2.tex`, L586–L597) -/

private lemma not_bddAbove_of_tau_bdd_and_alpha_tendsto_top {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hsol : IsSolitonODESol a ψ I) (hτ_bdd : ∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M)
    (hα_top : Tendsto (fun s ↦ (ψ s).1) (rightEndFilter I) atTop) :
    ¬ BddAbove I := fun hbdd ↦ by
  obtain ⟨M, hM⟩ := hτ_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 hsol.zero_mem)
  obtain ⟨hsSup_pos, hIoo_sub⟩ := hsol.Ioo_zero_sSup_subset hbdd
  let F : ℝ → ℝ := fun r ↦ (ψ r).1 - M * r
  have hF_deriv : ∀ r ∈ I, HasDerivAt F ((ψ r).2.1 - M * 1) r := fun r hr ↦
    (hsol.hasDerivAt_alpha hr).sub ((hasDerivAt_id r).const_mul M)
  have hα_le : ∀ s ∈ Ioo 0 (sSup I), (ψ s).1 ≤ (ψ 0).1 + M * sSup I := fun s hs ↦ by
    have hIcc_sub : Icc 0 s ⊆ I := hsol.ordConnected.out hsol.zero_mem (hIoo_sub hs)
    have hanti : AntitoneOn F (Icc 0 s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        (((continuousOn_alpha hsol).mono hIcc_sub).sub
          (continuousOn_const.mul continuousOn_id))
        (fun r hr ↦
          (hF_deriv r (hIcc_sub (interior_subset hr))).differentiableAt.differentiableWithinAt)
        fun r hr ↦ ?_
      have hrI := hIcc_sub (interior_subset hr)
      rw [(hF_deriv r hrI).deriv]
      linarith [abs_le.mp (hM r hrI)]
    have hFle := hanti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
    dsimp [F] at hFle
    linarith [mul_le_mul_of_nonneg_left hs.2.le hM_nn]
  rw [rightEndFilter_of_bddAbove hbdd] at hα_top
  obtain ⟨s, hs1, hs2⟩ :=
    (((tendsto_atTop.mp hα_top) ((ψ 0).1 + M * sSup I + 1)).and
      (Ioo_mem_nhdsLT hsSup_pos)).exists
  linarith [hα_le s hs2]

private lemma not_bddBelow_of_tau_bdd_and_alpha_tendsto_top {a : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hsol : IsSolitonODESol a ψ I) (hτ_bdd : ∃ M : ℝ, ∀ s ∈ I, |(ψ s).2.1| ≤ M)
    (hα_top : Tendsto (fun s ↦ (ψ s).1) (leftEndFilter I) atTop) :
    ¬ BddBelow I := fun hbdd ↦ by
  obtain ⟨M, hM⟩ := hτ_bdd
  have hτ_rev_bdd : ∃ M : ℝ, ∀ s ∈ (Neg.neg) ⁻¹' I, |(solitonTimeRev ψ s).2.1| ≤ M :=
    ⟨M, fun s hs ↦ by simpa using hM (-s) hs⟩
  have hneg_tend := tendsto_neg_rightEndFilter ((Neg.neg) ⁻¹' I)
  have hpre : ((Neg.neg) ⁻¹' ((Neg.neg) ⁻¹' I) : Set ℝ) = I := by ext s; simp
  rw [hpre] at hneg_tend
  have hα_rev_top : Tendsto (fun s ↦ (solitonTimeRev ψ s).1)
      (rightEndFilter ((Neg.neg) ⁻¹' I)) atTop :=
    (hα_top.comp hneg_tend).congr fun s ↦ by simp
  exact not_bddAbove_of_tau_bdd_and_alpha_tendsto_top hsol.timeRev hτ_rev_bdd hα_rev_top
    (bddAbove_preimage_neg_iff.mpr hbdd)

/-- Every maximal solution of `\eqref{s1}` starting in `H ∪ C` (`a > 0`) is globally defined on
all of `ℝ` (`I = univ`). -/
theorem lemma_lb8_global {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    I = univ := by
  have hsol := hψ.sol
  have hunb : ¬ BddBelow I ∧ ¬ BddAbove I := by
    rcases hc_tau_trichotomy ha hψ h0 with hcrit | ⟨h0C, hpos | hneg⟩
    · obtain ⟨hτ_bdd, _, _⟩ := lemma_l7_tau_bounded_two_crit ha hψ h0 hcrit
      obtain ⟨hα_left, hα_right⟩ := lemma_l5_alpha_tendsto ha hψ h0 hcrit
      exact ⟨not_bddBelow_of_tau_bdd_and_alpha_tendsto_top hsol hτ_bdd hα_left,
        not_bddAbove_of_tau_bdd_and_alpha_tendsto_top hsol hτ_bdd hα_right⟩
    · obtain ⟨_, hτ_bdd, _, hunb_below, _, _, hα_right⟩ := lemma_l3_pos ha hψ h0C hpos
      exact ⟨hunb_below, not_bddAbove_of_tau_bdd_and_alpha_tendsto_top hsol hτ_bdd hα_right⟩
    · obtain ⟨_, hτ_bdd, _, hunb_above, _, _, hα_left⟩ := lemma_l3_neg ha hψ h0C hneg
      exact ⟨not_bddBelow_of_tau_bdd_and_alpha_tendsto_top hsol hτ_bdd hα_left, hunb_above⟩
  have hIic := hsol.Iic_zero_subset_of_not_bddBelow hunb.1
  have hIci := hsol.Ici_zero_subset_of_not_bddAbove hunb.2
  exact eq_univ_of_forall fun s ↦ (le_total s 0).elim (fun h ↦ hIic h) (fun h ↦ hIci h)

/-- Global boundedness of `τ(s)` on `ℝ` for every maximal solution of `\eqref{s1}` starting in
`H ∪ C` (`a > 0`). -/
theorem tau_bounded_of_mem_HC {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    ∃ M : ℝ, ∀ s : ℝ, |(ψ s).2.1| ≤ M := by
  have hI : I = univ := lemma_lb8_global ha hψ h0
  rcases hc_tau_trichotomy ha hψ h0 with hcrit | ⟨h0C, hpos | hneg⟩
  · obtain ⟨⟨M, hM⟩, _, _⟩ := lemma_l7_tau_bounded_two_crit ha hψ h0 hcrit
    exact ⟨M, fun s ↦ hM s (hI ▸ mem_univ s)⟩
  · obtain ⟨_, ⟨M, hM⟩, _⟩ := lemma_l3_pos ha hψ h0C hpos
    exact ⟨M, fun s ↦ hM s (hI ▸ mem_univ s)⟩
  · obtain ⟨_, ⟨M, hM⟩, _⟩ := lemma_l3_neg ha hψ h0C hneg
    exact ⟨M, fun s ↦ hM s (hI ▸ mem_univ s)⟩

/-- Finiteness of the set of critical points of `τ(s)` on `ℝ` (at most two critical points) for
every maximal solution of `\eqref{s1}` starting in `H ∪ C` (`a > 0`). -/
theorem tau_crit_finite_of_mem_HC {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsMaximalSolitonODESol a ψ I) (h0 : ψ 0 ∈ invariantH ∪ invariantC) :
    {s : ℝ | deriv (fun r ↦ (ψ r).2.1) s = 0}.Finite := by
  have hI : I = univ := lemma_lb8_global ha hψ h0
  have heq : {s : ℝ | deriv (fun r ↦ (ψ r).2.1) s = 0} =
      {s ∈ I | deriv (fun r ↦ (ψ r).2.1) s = 0} := by rw [hI]; ext s; simp
  rw [heq]
  rcases hc_tau_trichotomy ha hψ h0 with hcrit | ⟨h0C, hpos | hneg⟩
  · obtain ⟨_, _, s₁, _, s₂, _, _, hset_eq, _⟩ := lemma_l7_tau_bounded_two_crit ha hψ h0 hcrit
    rw [hset_eq]; exact (finite_singleton s₂).insert s₁
  · exact (lemma_l3_pos ha hψ h0C hpos).2.2.1.finite
  · exact (lemma_l3_neg ha hψ h0C hneg).2.2.1.finite

end

end Papers.arxiv_2101_07916
