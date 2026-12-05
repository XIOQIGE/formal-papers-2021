module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Core Definitions for Expanding Circle Maps with an Indifferent Fixed Point (`arXiv:2111.12882`)

Defines the circle transformation class $\mathscr{F}$, concave moduli of continuity
$\mathcal{M}$ and regularity spaces $\mathscr{C}_\omega(\mathbb{T})$, $T$-compatibility
(Definition 1), pointwise transfer operators $\mathscr{L}_f$, variational and open-cover
topological pressures, dynamic balls, and Jacobians on `UnitAddCircle`.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function MeasureTheory Set

/-! ### Circle Representatives and Family $\mathscr{F}$ -/

/-- Canonical representative in `[0, 1)` of a point on `UnitAddCircle`. -/
noncomputable def circleRep (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

lemma circleRep_def (x : UnitAddCircle) :
    circleRep x = (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) := by
  rw [circleRep]

lemma circleRep_mem_Ico (x : UnitAddCircle) : circleRep x ∈ Set.Ico (0 : ℝ) 1 := by
  rw [circleRep]
  simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2

lemma circleRep_nonneg (x : UnitAddCircle) : 0 ≤ circleRep x :=
  (circleRep_mem_Ico x).1

lemma circleRep_lt_one (x : UnitAddCircle) : circleRep x < 1 :=
  (circleRep_mem_Ico x).2

@[simp]
lemma coe_circleRep (x : UnitAddCircle) : ((circleRep x : ℝ) : UnitAddCircle) = x := by
  rw [circleRep]
  exact AddCircle.coe_equivIco

@[simp]
lemma circleRep_zero : circleRep (0 : UnitAddCircle) = 0 := by
  rw [circleRep]
  change (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle) : ℝ) = 0
  rw [UnitAddCircle.coe_equivIco_coe_apply]
  norm_num

@[simp]
lemma circleRep_coe_of_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleRep (x : UnitAddCircle) = x := by
  rw [circleRep, UnitAddCircle.coe_equivIco_coe_apply, sub_zero, Int.fract_eq_self.mpr hx,
    zero_add]

/-- Hypotheses on $V : [0, +\infty) \to [0, +\infty)$ defining a circle transformation
$T(x) = x(1 + V(x)) \bmod 1$ in the family $\mathscr{F}$ (`main.tex`, Section 1.1). -/
def IsIndifferentExpandingCoeff (V : ℝ → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    ContinuousOn V (Set.Ici 0) ∧
    MonotoneOn V (Set.Ici 0) ∧
    V 0 = 0 ∧
    (∃ n : ℕ, 1 ≤ n ∧ V 1 = n) ∧
    Asymptotics.IsRegularlyVaryingAtZero V σ

lemma isIndifferentExpandingCoeff_def (V : ℝ → ℝ) (σ : ℝ) :
    IsIndifferentExpandingCoeff V σ =
      (0 ≤ σ ∧ ContinuousOn V (Set.Ici 0) ∧ MonotoneOn V (Set.Ici 0) ∧ V 0 = 0 ∧
        (∃ n : ℕ, 1 ≤ n ∧ V 1 = n) ∧ Asymptotics.IsRegularlyVaryingAtZero V σ) := by
  rw [IsIndifferentExpandingCoeff]

lemma isIndifferentExpandingCoeff_iff {V : ℝ → ℝ} {σ : ℝ} :
    IsIndifferentExpandingCoeff V σ ↔
      0 ≤ σ ∧ ContinuousOn V (Set.Ici 0) ∧ MonotoneOn V (Set.Ici 0) ∧ V 0 = 0 ∧
        (∃ n : ℕ, 1 ≤ n ∧ V 1 = n) ∧ Asymptotics.IsRegularlyVaryingAtZero V σ := by
  rw [IsIndifferentExpandingCoeff]

namespace IsIndifferentExpandingCoeff

variable {V : ℝ → ℝ} {σ : ℝ}

lemma nonneg_index (hV : IsIndifferentExpandingCoeff V σ) : 0 ≤ σ := hV.1
lemma continuousOn (hV : IsIndifferentExpandingCoeff V σ) : ContinuousOn V (Set.Ici 0) := hV.2.1
lemma monotoneOn (hV : IsIndifferentExpandingCoeff V σ) : MonotoneOn V (Set.Ici 0) := hV.2.2.1
lemma map_zero (hV : IsIndifferentExpandingCoeff V σ) : V 0 = 0 := hV.2.2.2.1
lemma isRegularlyVaryingAtZero (hV : IsIndifferentExpandingCoeff V σ) :
    Asymptotics.IsRegularlyVaryingAtZero V σ := hV.2.2.2.2.2

lemma nonneg {x : ℝ} (hV : IsIndifferentExpandingCoeff V σ) (hx : 0 ≤ x) : 0 ≤ V x := by
  rw [← hV.map_zero]
  exact hV.monotoneOn (by simp) hx hx

lemma pos_of_pos {x : ℝ} (hV : IsIndifferentExpandingCoeff V σ) (hx : 0 < x) : 0 < V x := by
  have hev := hV.isRegularlyVaryingAtZero.eventually_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hpos⟩ := hev
  let u := min (x / 2) (δ / 2)
  have hu0 : 0 < u := lt_min (half_pos hx) (half_pos hδ)
  have hud : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hux : u ≤ x := (min_le_left _ _).trans (half_le_self hx.le)
  exact (hpos hud hu0).trans_le (hV.monotoneOn hu0.le hx.le hux)

end IsIndifferentExpandingCoeff

/-- Number of inverse branches $N_V := 1 + V(1)$ of a map in $\mathscr{F}$. -/
noncomputable def branchCount (V : ℝ → ℝ) : ℕ :=
  1 + Nat.floor (V 1)

lemma branchCount_def (V : ℝ → ℝ) : branchCount V = 1 + Nat.floor (V 1) := by
  rw [branchCount]

lemma branchCount_ge_two {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    2 ≤ branchCount V := by
  obtain ⟨n, hn, hV1⟩ := hV.2.2.2.2.1
  rw [branchCount, hV1, Nat.floor_natCast]
  omega

lemma coe_branchCount_eq {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    (branchCount V : ℝ) = 1 + V 1 := by
  obtain ⟨_, _, hV1⟩ := hV.2.2.2.2.1
  rw [branchCount, hV1, Nat.floor_natCast]
  push_cast
  ring

/-- Circle transformation $T(x) = x(1 + V(x)) \bmod 1$ associated to $V$. -/
noncomputable def circleMapOfCoeff (V : ℝ → ℝ) (x : UnitAddCircle) : UnitAddCircle :=
  (((circleRep x) * (1 + V (circleRep x)) : ℝ) : UnitAddCircle)

lemma circleMapOfCoeff_def (V : ℝ → ℝ) (x : UnitAddCircle) :
    circleMapOfCoeff V x = (((circleRep x) * (1 + V (circleRep x)) : ℝ) : UnitAddCircle) := by
  rw [circleMapOfCoeff]

@[simp]
lemma circleMapOfCoeff_zero (V : ℝ → ℝ) : circleMapOfCoeff V 0 = 0 := by
  simp [circleMapOfCoeff]

lemma circleMapOfCoeff_coe_of_mem (V : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleMapOfCoeff V (x : UnitAddCircle) = ((x * (1 + V x) : ℝ) : UnitAddCircle) := by
  rw [circleMapOfCoeff, circleRep_coe_of_mem hx]

/-- The family $\mathscr{F}$ of expanding circle maps with an indifferent fixed point at `0`. -/
def InFamilyF (T : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ V σ, IsIndifferentExpandingCoeff V σ ∧ T = circleMapOfCoeff V

lemma inFamilyF_def (T : UnitAddCircle → UnitAddCircle) :
    InFamilyF T = ∃ V σ, IsIndifferentExpandingCoeff V σ ∧ T = circleMapOfCoeff V := by
  rw [InFamilyF]

lemma inFamilyF_iff {T : UnitAddCircle → UnitAddCircle} :
    InFamilyF T ↔ ∃ V σ, IsIndifferentExpandingCoeff V σ ∧ T = circleMapOfCoeff V := by
  rw [InFamilyF]

/-- Real lift $G : \mathbb{R} \to \mathbb{R}$ of `circleMapOfCoeff V`, given on $[k, k+1)$ by
$k(1 + V(1)) + (x-k)(1 + V(x-k))$. -/
noncomputable def liftOfCoeff (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Int.floor x : ℝ) * (1 + V 1) + Int.fract x * (1 + V (Int.fract x))

lemma liftOfCoeff_def (V : ℝ → ℝ) (x : ℝ) :
    liftOfCoeff V x = (Int.floor x : ℝ) * (1 + V 1) + Int.fract x * (1 + V (Int.fract x)) := by
  rw [liftOfCoeff]

@[simp]
lemma liftOfCoeff_zero (V : ℝ → ℝ) : liftOfCoeff V 0 = 0 := by
  simp [liftOfCoeff]

lemma liftOfCoeff_eq_of_mem_Ico (V : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    liftOfCoeff V x = x * (1 + V x) := by
  rw [liftOfCoeff, Int.floor_eq_zero_iff.mpr hx, Int.fract_eq_self.mpr hx]
  simp

lemma liftOfCoeff_add_int (V : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    liftOfCoeff V (x + k) = liftOfCoeff V x + (k : ℝ) * (1 + V 1) := by
  simp only [liftOfCoeff, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

@[simp]
lemma liftOfCoeff_one (V : ℝ → ℝ) : liftOfCoeff V 1 = 1 + V 1 := by
  simpa using liftOfCoeff_add_int V 0 1

lemma coe_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) (x : ℝ) :
    ((liftOfCoeff V x : ℝ) : UnitAddCircle) = circleMapOfCoeff V (x : UnitAddCircle) := by
  obtain ⟨n, _, hV1⟩ := hV.2.2.2.2.1
  rw [liftOfCoeff]
  have hfrac : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    nth_rw 1 [← Int.floor_add_fract x]
    rw [add_comm]
    exact UnitAddCircle.coe_add_int (Int.fract x) ⌊x⌋
  rw [hcoe, circleMapOfCoeff_coe_of_mem V hfrac, add_comm ((⌊x⌋ : ℝ) * (1 + V 1))]
  have hk : ((⌊x⌋ : ℝ) * (1 + V 1)) = ((⌊x⌋ * (1 + (n : ℤ)) : ℤ) : ℝ) := by
    rw [hV1]
    push_cast
    ring
  rw [hk]
  exact UnitAddCircle.coe_add_int _ (⌊x⌋ * (1 + (n : ℤ)))

/-! ### Concave Moduli of Continuity and $T$-Compatibility -/

/-- Concave modulus of continuity $\omega \in \mathcal{M}$: continuous, non-decreasing on
$[0, +\infty)$, $\omega(0) = 0$, and concave on $[0, +\infty)$. -/
def IsConcaveModulus (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Set.Ici 0) ∧
    MonotoneOn ω (Set.Ici 0) ∧
    ω 0 = 0 ∧
    ConcaveOn ℝ (Set.Ici 0) ω

lemma isConcaveModulus_def (ω : ℝ → ℝ) :
    IsConcaveModulus ω =
      (ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ConcaveOn ℝ (Set.Ici 0) ω) := by
  rw [IsConcaveModulus]

lemma isConcaveModulus_iff {ω : ℝ → ℝ} :
    IsConcaveModulus ω ↔
      ContinuousOn ω (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
        ConcaveOn ℝ (Set.Ici 0) ω := by
  rw [IsConcaveModulus]

namespace IsConcaveModulus

variable {ω : ℝ → ℝ}

lemma continuousOn (hω : IsConcaveModulus ω) : ContinuousOn ω (Set.Ici 0) := hω.1
lemma monotoneOn (hω : IsConcaveModulus ω) : MonotoneOn ω (Set.Ici 0) := hω.2.1
lemma map_zero (hω : IsConcaveModulus ω) : ω 0 = 0 := hω.2.2.1
lemma concaveOn (hω : IsConcaveModulus ω) : ConcaveOn ℝ (Set.Ici 0) ω := hω.2.2.2

lemma nonneg {x : ℝ} (hω : IsConcaveModulus ω) (hx : 0 ≤ x) : 0 ≤ ω x := by
  rw [← hω.map_zero]
  exact hω.monotoneOn (by simp) hx hx

lemma subadditive {x y : ℝ} (hω : IsConcaveModulus ω) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ω (x + y) ≤ ω x + ω y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy0 | hxypos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, hω.map_zero]
  · let t := x / (x + y)
    have ht0 : 0 ≤ t := div_nonneg hx hxypos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hxypos).mpr (by linarith))
    have h1 := hω.concaveOn.2 (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hx hy)
      ht1 ht0 (by ring)
    have hx_eq : (1 - t) • (0 : ℝ) + t • (x + y) = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      field_simp [hxypos.ne']
    have h2 := hω.concaveOn.2 (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hx hy)
      ht0 ht1 (by ring)
    have hy_eq : t • (0 : ℝ) + (1 - t) • (x + y) = y := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      field_simp [hxypos.ne']
      ring
    rw [hx_eq, hω.map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at h1
    rw [hy_eq, hω.map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at h2
    linarith

lemma pos_of_pos_of_ne_zero (hω : IsConcaveModulus ω) (hne : ∃ t > 0, ω t ≠ 0)
    {x : ℝ} (hx : 0 < x) : 0 < ω x := by
  obtain ⟨t, ht, hωt⟩ := hne
  have ht_pos : 0 < ω t := lt_of_le_of_ne (hω.nonneg ht.le) hωt.symm
  rcases le_or_gt t x with htx | hxt
  · exact ht_pos.trans_le (hω.monotoneOn ht.le hx.le htx)
  · let a := x / t
    have ha0 : 0 ≤ a := div_nonneg hx.le ht.le
    have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one ht).mpr hxt.le)
    have hconc := hω.concaveOn.2 (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      ht.le ha1 ha0 (by ring)
    have hax : (1 - a) • (0 : ℝ) + a • t = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, a]
      field_simp [ht.ne']
    rw [hax, hω.map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconc
    exact (mul_pos (div_pos hx ht) ht_pos).trans_le hconc

end IsConcaveModulus

/-- Regularity class $\mathscr{C}_\omega(\mathbb{T})$: functions
$\varphi : \mathbb{T} \to \mathbb{R}$ admitting a positive multiple of $\omega$ as modulus. -/
def HasModulus (ω : ℝ → ℝ) (φ : UnitAddCircle → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : UnitAddCircle, |φ x - φ y| ≤ C * ω (dist x y)

lemma hasModulus_def (ω : ℝ → ℝ) (φ : UnitAddCircle → ℝ) :
    HasModulus ω φ =
      ∃ C : ℝ, 0 < C ∧ ∀ x y : UnitAddCircle, |φ x - φ y| ≤ C * ω (dist x y) := by
  rw [HasModulus]

lemma hasModulus_iff {ω : ℝ → ℝ} {φ : UnitAddCircle → ℝ} :
    HasModulus ω φ ↔ ∃ C : ℝ, 0 < C ∧ ∀ x y : UnitAddCircle, |φ x - φ y| ≤ C * ω (dist x y) := by
  rw [HasModulus]

/-- Seminorm $|\varphi|_\omega := \sup_{x \ne y} \frac{|\varphi(x)-\varphi(y)|}{\omega(d(x,y))}$
for $\varphi \in \mathscr{C}_\omega(\mathbb{T})$. -/
noncomputable def modulusSeminorm (ω : ℝ → ℝ) (φ : UnitAddCircle → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : UnitAddCircle, x ≠ y ∧ r = |φ x - φ y| / ω (dist x y)}

lemma modulusSeminorm_def (ω : ℝ → ℝ) (φ : UnitAddCircle → ℝ) :
    modulusSeminorm ω φ =
      sSup {r : ℝ | ∃ x y : UnitAddCircle, x ≠ y ∧ r = |φ x - φ y| / ω (dist x y)} := by
  rw [modulusSeminorm]

lemma bddAbove_modulusSeminorm_set {ω : ℝ → ℝ} (hω : IsConcaveModulus ω)
    {φ : UnitAddCircle → ℝ} (hφ : HasModulus ω φ) :
    BddAbove {r : ℝ | ∃ x y : UnitAddCircle, x ≠ y ∧ r = |φ x - φ y| / ω (dist x y)} := by
  obtain ⟨C, hC, hbound⟩ := hφ
  refine ⟨C, ?_⟩
  rintro r ⟨x, y, _, rfl⟩
  by_cases h0 : ω (dist x y) = 0
  · rw [h0, div_zero]
    exact hC.le
  · have hpos : 0 < ω (dist x y) :=
      lt_of_le_of_ne (hω.nonneg dist_nonneg) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mpr (hbound x y)

private lemma zero_ne_half_unitAddCircle :
    (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  intro heq
  have hdist : dist ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half] <;> norm_num
  change ((0 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) at heq
  rw [← heq, dist_self] at hdist
  norm_num at hdist

lemma modulusSeminorm_nonneg {ω : ℝ → ℝ} (hω : IsConcaveModulus ω) (φ : UnitAddCircle → ℝ) :
    0 ≤ modulusSeminorm ω φ := by
  let S := {r : ℝ | ∃ x y : UnitAddCircle, x ≠ y ∧ r = |φ x - φ y| / ω (dist x y)}
  by_cases hbdd : BddAbove S
  · have hmem : |φ 0 - φ ((1 / 2 : ℝ) : UnitAddCircle)| /
        ω (dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle)) ∈ S :=
      ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), zero_ne_half_unitAddCircle, rfl⟩
    exact (div_nonneg (abs_nonneg _) (hω.nonneg dist_nonneg)).trans (le_csSup hbdd hmem)
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

lemma abs_sub_le_modulusSeminorm_mul {ω : ℝ → ℝ} (hω : IsConcaveModulus ω)
    {φ : UnitAddCircle → ℝ} (hφ : HasModulus ω φ) (x y : UnitAddCircle) :
    |φ x - φ y| ≤ modulusSeminorm ω φ * ω (dist x y) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [hω.map_zero]
  · by_cases h0 : ω (dist x y) = 0
    · obtain ⟨C, _, hbound⟩ := hφ
      have hxy0 : |φ x - φ y| ≤ 0 := by simpa [h0] using hbound x y
      have hxy_eq : |φ x - φ y| = 0 := le_antisymm hxy0 (abs_nonneg _)
      simp [h0, hxy_eq]
    · have hpos : 0 < ω (dist x y) :=
        lt_of_le_of_ne (hω.nonneg dist_nonneg) (Ne.symm h0)
      refine (div_le_iff₀ hpos).mp ?_
      exact le_csSup (bddAbove_modulusSeminorm_set hω hφ) ⟨x, y, hne, rfl⟩

lemma modulusSeminorm_le {ω : ℝ → ℝ} (hω : IsConcaveModulus ω)
    {φ : UnitAddCircle → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y : UnitAddCircle, |φ x - φ y| ≤ C * ω (dist x y)) :
    modulusSeminorm ω φ ≤ C := by
  refine csSup_le ⟨_, 0, ((1 / 2 : ℝ) : UnitAddCircle), zero_ne_half_unitAddCircle, rfl⟩ ?_
  rintro r ⟨x, y, _, rfl⟩
  by_cases h0 : ω (dist x y) = 0
  · simpa [h0] using hC
  · have hpos : 0 < ω (dist x y) :=
      lt_of_le_of_ne (hω.nonneg dist_nonneg) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mpr (hbound x y)

/-- Definition 1 (`modulosepreimagens`, `main.tex:123-136`): explicit witness predicate stating
that `(ϱ₁, C₁)` realizes $T$-compatibility of $\Omega$ with respect to $\omega$. -/
def IsTCompatibleWith (T : UnitAddCircle → UnitAddCircle) (ω Ω : ℝ → ℝ) (ϱ₁ C₁ : ℝ) : Prop :=
  0 < ϱ₁ ∧ 0 < C₁ ∧
    (∀ (x : ℕ → UnitAddCircle) (y₀ : UnitAddCircle),
      (∀ k : ℕ, T (x (k + 1)) = x k) →
      dist (x 0) y₀ < ϱ₁ →
      ∃! y : ℕ → UnitAddCircle,
        y 0 = y₀ ∧
        (∀ k : ℕ, T (y (k + 1)) = y k) ∧
        (∀ k ≥ 1, dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < ϱ₁) ∧
        (∀ k ≥ 1, Ω (dist (x k) (y k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x j) (y j)) ≤
          Ω (dist (x 0) y₀))) ∧
    (∀ (x₁ x₂ : ℕ → UnitAddCircle) (y₀ : UnitAddCircle) (y₁ y₂ : ℕ → UnitAddCircle),
      (∀ k : ℕ, T (x₁ (k + 1)) = x₁ k) → (∀ k : ℕ, T (x₂ (k + 1)) = x₂ k) →
      x₁ 0 = x₂ 0 → dist (x₁ 0) y₀ < ϱ₁ →
      y₁ 0 = y₀ → y₂ 0 = y₀ →
      (∀ k : ℕ, T (y₁ (k + 1)) = y₁ k) → (∀ k : ℕ, T (y₂ (k + 1)) = y₂ k) →
      (∀ k ≥ 1, dist (x₁ k) (y₁ k) ≤ dist (x₁ 0) y₀ ∧ dist (x₁ k) (y₁ k) < ϱ₁ ∧
        Ω (dist (x₁ k) (y₁ k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x₁ j) (y₁ j)) ≤
          Ω (dist (x₁ 0) y₀)) →
      (∀ k ≥ 1, dist (x₂ k) (y₂ k) ≤ dist (x₂ 0) y₀ ∧ dist (x₂ k) (y₂ k) < ϱ₁ ∧
        Ω (dist (x₂ k) (y₂ k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x₂ j) (y₂ j)) ≤
          Ω (dist (x₂ 0) y₀)) →
      y₁ = y₂ → x₁ = x₂)

/-- $\Omega \in \mathcal{M}$ is $T$-compatible with respect to $\omega \in \mathcal{M}$
(Definition 1, `main.tex:123-136`). -/
def IsTCompatible (T : UnitAddCircle → UnitAddCircle) (ω Ω : ℝ → ℝ) : Prop :=
  ∃ ϱ₁ C₁ : ℝ, IsTCompatibleWith T ω Ω ϱ₁ C₁

lemma isTCompatible_def (T : UnitAddCircle → UnitAddCircle) (ω Ω : ℝ → ℝ) :
    IsTCompatible T ω Ω = ∃ ϱ₁ C₁ : ℝ, IsTCompatibleWith T ω Ω ϱ₁ C₁ := by
  rw [IsTCompatible]

lemma isTCompatible_iff {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ} :
    IsTCompatible T ω Ω ↔ ∃ ϱ₁ C₁ : ℝ, IsTCompatibleWith T ω Ω ϱ₁ C₁ := by
  rw [IsTCompatible]

/-! ### Transfer Operator, Topological Pressure, Dynamic Balls, and Jacobians -/

/-- Pointwise transfer operator $(\mathscr{L}_f \phi)(x) := \sum_{y \in T^{-1}(x)} e^{f(y)} \phi(y)$
for a real potential `f` and real observable `φ`. -/
noncomputable def transferOpFun (T : UnitAddCircle → UnitAddCircle)
    (f φ : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  ∑ᶠ y : UnitAddCircle, if T y = x then Real.exp (f y) * φ y else 0

lemma transferOpFun_def (T : UnitAddCircle → UnitAddCircle) (f φ : UnitAddCircle → ℝ)
    (x : UnitAddCircle) :
    transferOpFun T f φ x =
      ∑ᶠ y : UnitAddCircle, if T y = x then Real.exp (f y) * φ y else 0 := by
  rw [transferOpFun]

/-- Pointwise complex transfer operator $\mathscr{L}_f \phi(x) := \sum_{y \in T^{-1}(x)}
e^{f(y)} \phi(y)$ for a real potential `f` and complex observable `φ : UnitAddCircle → ℂ`. -/
noncomputable def transferOpComplexFun (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (φ : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ᶠ y : UnitAddCircle, if T y = x then ((Real.exp (f y) : ℝ) : ℂ) * φ y else 0

lemma transferOpComplexFun_def (T : UnitAddCircle → UnitAddCircle) (f : UnitAddCircle → ℝ)
    (φ : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    transferOpComplexFun T f φ x =
      ∑ᶠ y : UnitAddCircle, if T y = x then ((Real.exp (f y) : ℝ) : ℂ) * φ y else 0 := by
  rw [transferOpComplexFun]

/-- Free energy $h_m(T) + \int f \, dm$ for a Borel probability measure `m`. -/
noncomputable def circleMeasureFreeEnergy (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (m : Measure UnitAddCircle) : ℝ :=
  (MeasureTheory.kolmogorovSinaiEntropy T m).toReal + ∫ x, f x ∂m

lemma circleMeasureFreeEnergy_def (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (m : Measure UnitAddCircle) :
    circleMeasureFreeEnergy T f m =
      (MeasureTheory.kolmogorovSinaiEntropy T m).toReal + ∫ x, f x ∂m := by
  rw [circleMeasureFreeEnergy]

/-- Topological pressure $P(T, f) := \sup_{m \in M(\mathbb{T}, T)} \{h_m(T) + \int f \, dm\}$
defined via the variational principle (`main.tex`, eq. (2), lines 200-202). -/
noncomputable def variationalPressure (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ m : Measure UnitAddCircle,
    IsProbabilityMeasure m ∧ MeasurePreserving T m m ∧ r = circleMeasureFreeEnergy T f m}

lemma variationalPressure_def (T : UnitAddCircle → UnitAddCircle) (f : UnitAddCircle → ℝ) :
    variationalPressure T f =
      sSup {r : ℝ | ∃ m : Measure UnitAddCircle,
        IsProbabilityMeasure m ∧ MeasurePreserving T m m ∧
        r = circleMeasureFreeEnergy T f m} := by
  rw [variationalPressure]

/-- Open-cover partition sum $p_n(T, f, \mathscr{A}) := \inf_{\mathscr{B}} \sum_{B \in \mathscr{B}}
\exp(\sup_{x \in B} S_n f(x))$ (`main.tex`, line 800). -/
noncomputable def openCoverPartitionSum (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (𝒜 : Set (Set UnitAddCircle)) (n : ℕ) : ℝ := by
  classical
  exact sInf {r : ℝ | ∃ ℬ : Finset (Set UnitAddCircle),
    (ℬ : Set (Set UnitAddCircle)) ⊆ Dynamics.dynSetCover T 𝒜 n ∧
    (Set.univ ⊆ ⋃ B ∈ ℬ, B) ∧
    r = ∑ B ∈ ℬ, if B.Nonempty then Real.exp (sSup (birkhoffSum T f n '' B)) else 0}

lemma openCoverPartitionSum_def (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (𝒜 : Set (Set UnitAddCircle)) (n : ℕ) :
    openCoverPartitionSum T f 𝒜 n = by
      classical
      exact sInf {r : ℝ | ∃ ℬ : Finset (Set UnitAddCircle),
        (ℬ : Set (Set UnitAddCircle)) ⊆ Dynamics.dynSetCover T 𝒜 n ∧
        (Set.univ ⊆ ⋃ B ∈ ℬ, B) ∧
        r = ∑ B ∈ ℬ, if B.Nonempty then
          Real.exp (sSup (birkhoffSum T f n '' B)) else 0} := by
  rw [openCoverPartitionSum]

/-- Open-cover pressure for a fixed open cover $\mathscr{A}$:
$\liminf_{n \to \infty} \frac{1}{n} \log p_n(T, f, \mathscr{A})$ (matching $\lim$ when
it exists). -/
noncomputable def openCoverPressureForCover (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (𝒜 : Set (Set UnitAddCircle)) : EReal :=
  Filter.liminf (fun n : ℕ ↦
    ((Real.log (openCoverPartitionSum T f 𝒜 n) / (n : ℝ) : ℝ) : EReal)) atTop

lemma openCoverPressureForCover_def (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) (𝒜 : Set (Set UnitAddCircle)) :
    openCoverPressureForCover T f 𝒜 =
      Filter.liminf (fun n : ℕ ↦
        ((Real.log (openCoverPartitionSum T f 𝒜 n) / (n : ℝ) : ℝ) : EReal)) atTop := by
  rw [openCoverPressureForCover]

/-- Open-cover topological pressure $P_{\mathrm{cover}}(T, f) := \lim_{\varepsilon \to 0^+}
\sup_{\mathrm{diam}(\mathscr{A}) \le \varepsilon} P(T, f, \mathscr{A})$ (`main.tex:805`). -/
noncomputable def openCoverPressure (T : UnitAddCircle → UnitAddCircle)
    (f : UnitAddCircle → ℝ) : EReal :=
  ⨅ (ε : ℝ) (_ : 0 < ε), ⨆ (𝒜 : Set (Set UnitAddCircle))
    (_ : Dynamics.IsOpenCover Set.univ 𝒜 ∧ ∀ A ∈ 𝒜, Metric.diam A ≤ ε),
    openCoverPressureForCover T f 𝒜

lemma openCoverPressure_def (T : UnitAddCircle → UnitAddCircle) (f : UnitAddCircle → ℝ) :
    openCoverPressure T f =
      ⨅ (ε : ℝ) (_ : 0 < ε), ⨆ (𝒜 : Set (Set UnitAddCircle))
        (_ : Dynamics.IsOpenCover Set.univ 𝒜 ∧ ∀ A ∈ 𝒜, Metric.diam A ≤ ε),
        openCoverPressureForCover T f 𝒜 := by
  rw [openCoverPressure]

/-- Dynamic ball $B(x, n, r) := \{y \in \mathbb{T} : d(T^j(x), T^j(y)) < r, \, 0 \le j \le n\}$
(`main.tex`, line 915). -/
def dynamicBall (T : UnitAddCircle → UnitAddCircle) (x : UnitAddCircle) (n : ℕ) (r : ℝ) :
    Set UnitAddCircle :=
  {y : UnitAddCircle | ∀ j ≤ n, dist (T^[j] x) (T^[j] y) < r}

lemma dynamicBall_def (T : UnitAddCircle → UnitAddCircle) (x : UnitAddCircle) (n : ℕ) (r : ℝ) :
    dynamicBall T x n r = {y : UnitAddCircle | ∀ j ≤ n, dist (T^[j] x) (T^[j] y) < r} := by
  rw [dynamicBall]

@[simp]
lemma mem_dynamicBall_iff {T : UnitAddCircle → UnitAddCircle} {x y : UnitAddCircle}
    {n : ℕ} {r : ℝ} :
    y ∈ dynamicBall T x n r ↔ ∀ j ≤ n, dist (T^[j] x) (T^[j] y) < r := by
  rw [dynamicBall]
  rfl

/-- A measurable function $J : \mathbb{T} \to [0, \infty)$ is a Jacobian of $T$ with respect to $m$
(`main.tex:696-699`) if for every measurable set $A$ on which $T|_A$ is injective,
$m(T(A)) = \int_A J \, dm$. -/
def IsJacobian (T : UnitAddCircle → UnitAddCircle) (m : Measure UnitAddCircle)
    (J : UnitAddCircle → ℝ) : Prop :=
  Measurable J ∧
    (∀ x, 0 ≤ J x) ∧
    ∀ A : Set UnitAddCircle, MeasurableSet A → Set.InjOn T A →
      m (T '' A) = ∫⁻ x in A, ENNReal.ofReal (J x) ∂m

lemma isJacobian_def (T : UnitAddCircle → UnitAddCircle) (m : Measure UnitAddCircle)
    (J : UnitAddCircle → ℝ) :
    IsJacobian T m J =
      (Measurable J ∧ (∀ x, 0 ≤ J x) ∧
        ∀ A : Set UnitAddCircle, MeasurableSet A → Set.InjOn T A →
          m (T '' A) = ∫⁻ x in A, ENNReal.ofReal (J x) ∂m) := by
  rw [IsJacobian]

lemma isJacobian_iff {T : UnitAddCircle → UnitAddCircle} {m : Measure UnitAddCircle}
    {J : UnitAddCircle → ℝ} :
    IsJacobian T m J ↔
      Measurable J ∧ (∀ x, 0 ≤ J x) ∧
        ∀ A : Set UnitAddCircle, MeasurableSet A → Set.InjOn T A →
          m (T '' A) = ∫⁻ x in A, ENNReal.ofReal (J x) ∂m := by
  rw [IsJacobian]

end Papers.arxiv_2111_12882
