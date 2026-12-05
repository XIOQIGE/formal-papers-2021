module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, José Palacios, "Several
   consequences of adding or removing an edge from an electric network", arXiv:2104.09706,
   https://arxiv.org/abs/2104.09706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Return Times on Infinite Conductance Networks with Finite Total Conductance

Formalizes the infinite-graph extension noted in Section 2 of Markowsky–Palacios
(`arXiv:2104.09706`, `main.tex:295`): for an irreducible, locally finite conductance network `c` on
a countable vertex type `V` with summable total conductance `C = ∑' y, C_y < ∞`, the induced
Markov kernel `infConductanceKernel c` admits the stationary probability distribution
`π({y}) = C_y / C` and satisfies `E_z T_z^+ = C / C_z` for every vertex `z` with `0 < C_z`.

## Main declarations

- `meanReturnTime_infConductanceKernel_eq`: `ℝ≥0∞`-valued return-time identity
  `(infConductanceKernel c).meanReturnTime z = ENNReal.ofReal (C / C_z)`.
- `meanReturnTime_infConductanceKernel`: real-valued return-time identity
  `((infConductanceKernel c).meanReturnTime z).toReal = C / C_z`.
- `exists_infinite_network_meanReturnTime_witness`: infinite-graph witness on `ℕ` with geometric
  edge conductances `c(n, n + 1) = (1 / 2) ^ n`, verifying `C_0 = 1`, `C = 4`, and
  `E_0 T_0^+ = 4`.

## Source correspondence

- `main.tex`:
  - Section 2, infinite-graph remark (L295) and Theorem `` (L297--L302):
    `meanReturnTime_infConductanceKernel_eq`, `meanReturnTime_infConductanceKernel`.

## Formalization notes

Uses standard Lean axioms; irreducibility of `infConductanceKernel c` and positivity `0 < C_z` are
included as explicit hypotheses matching the finite-graph formulation.
-/

public section

namespace Papers.arxiv_2104_09706

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Infinite-Graph Return-Time Formula -/

section InfiniteReturnTime

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma infConductanceKernel_pow_dirac_of_not_pos {c : V → V → ℝ≥0} {x : V}
    (hx : ¬ 0 < infVertexConductance c x) (n : ℕ) :
    ((infConductanceKernel c) ^ n) x = Measure.dirac x := by
  have hdirac : infConductanceKernel c x = Measure.dirac x := by
    rw [infConductanceKernel_apply]
    exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h.2 hx
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    ext s hs
    rw [Kernel.pow_add_apply_eq_lintegral (infConductanceKernel c) n 1 x hs, pow_one, ih,
      lintegral_dirac' _ ((infConductanceKernel c).measurable_coe hs), hdirac]

private lemma infVertexConductance_pos_of_isIrreducible {c : V → V → ℝ≥0}
    (hirr : (infConductanceKernel c).IsIrreducible Measure.count)
    {z : V} (hz : 0 < infVertexConductance c z) (x : V) :
    0 < infVertexConductance c x := by
  by_cases hxz : x = z
  · subst hxz; exact hz
  · by_contra hx
    have hreach : (infConductanceKernel c).Reaches x z :=
      (Kernel.isIrreducible_count_iff_forall_reaches.mp hirr) x z
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x z).mp hreach
    rw [infConductanceKernel_pow_dirac_of_not_pos hx n,
      Measure.dirac_apply' _ (measurableSet_singleton z)] at hn
    simp [hxz] at hn

private noncomputable def stationaryConductanceMeasure (c : V → V → ℝ≥0) : Measure V :=
  Measure.sum fun y : V ↦
    ENNReal.ofReal (infVertexConductance c y / ∑' w : V, infVertexConductance c w) •
      Measure.dirac y

omit [Countable V] in
private lemma stationaryConductanceMeasure_singleton (c : V → V → ℝ≥0) (x : V) :
    stationaryConductanceMeasure c {x} =
      ENNReal.ofReal (infVertexConductance c x / ∑' w : V, infVertexConductance c w) := by
  rw [stationaryConductanceMeasure, Measure.sum_smul_dirac_singleton]

omit [MeasurableSingletonClass V] in
private lemma isProbabilityMeasure_stationaryConductanceMeasure {c : V → V → ℝ≥0}
    (hsumm : Summable (infVertexConductance c))
    (hC : 0 < ∑' w : V, infVertexConductance c w) :
    IsProbabilityMeasure (stationaryConductanceMeasure c) := by
  refine ⟨?_⟩
  rw [stationaryConductanceMeasure, Measure.sum_apply_of_countable]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ div_nonneg (infVertexConductance_nonneg c y) hC.le)
    (hsumm.div_const _)]
  rw [tsum_div_const, div_self hC.ne', ENNReal.ofReal_one]

private lemma invariant_stationaryConductanceMeasure {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c)
    (hpos : ∀ x : V, 0 < infVertexConductance c x)
    (hC : 0 < ∑' w : V, infVertexConductance c w) :
    (infConductanceKernel c).Invariant (stationaryConductanceMeasure c) := by
  classical
  rw [Kernel.invariant_iff_singleton]
  intro y
  set C := ∑' w : V, infVertexConductance c w
  have hterm : ∀ x : V,
      stationaryConductanceMeasure c {x} * infConductanceKernel c x {y} =
        ENNReal.ofReal ((c y x : ℝ) / C) := fun x ↦ by
    rw [stationaryConductanceMeasure_singleton,
      infConductanceKernel_apply_singleton_of_pos (hc.finite_support x) (hpos x),
      ← ENNReal.ofReal_mul (div_nonneg (infVertexConductance_nonneg c x) hC.le)]
    congr 1
    have hxne : infVertexConductance c x ≠ 0 := (hpos x).ne'
    rw [hc.symm x y]
    field_simp [hxne]
  simp_rw [hterm]
  have hfin := hc.finite_support y
  have htsum : ∑' x : V, ENNReal.ofReal ((c y x : ℝ) / C) =
      ∑ x ∈ hfin.toFinset, ENNReal.ofReal ((c y x : ℝ) / C) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hc0 : c y x = 0 := by
      by_contra hne
      exact hx (hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using hne))
    simp [hc0]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (NNReal.coe_nonneg _) hC.le),
    ← Finset.sum_div, ← infVertexConductance_eq_sum c y hfin.coe_toFinset.ge,
    stationaryConductanceMeasure_singleton]

/-- Expected return time on an irreducible, locally finite countable conductance network with
finite total conductance `C = ∑' y, infVertexConductance c y`, in `ℝ≥0∞`. -/
theorem meanReturnTime_infConductanceKernel_eq {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c)
    (hsumm : Summable (infVertexConductance c))
    (hirr : (infConductanceKernel c).IsIrreducible Measure.count)
    {z : V} (hz : 0 < infVertexConductance c z) :
    (infConductanceKernel c).meanReturnTime z =
      ENNReal.ofReal ((∑' y : V, infVertexConductance c y) / infVertexConductance c z) := by
  have hpos : ∀ x : V, 0 < infVertexConductance c x :=
    infVertexConductance_pos_of_isIrreducible hirr hz
  have hC : 0 < ∑' y : V, infVertexConductance c y :=
    lt_of_lt_of_le hz (hsumm.le_tsum z fun y _ ↦ infVertexConductance_nonneg c y)
  let _ : (infConductanceKernel c).IsIrreducible Measure.count := hirr
  let _ : IsProbabilityMeasure (stationaryConductanceMeasure c) :=
    isProbabilityMeasure_stationaryConductanceMeasure hsumm hC
  have hinv : (infConductanceKernel c).Invariant (stationaryConductanceMeasure c) :=
    invariant_stationaryConductanceMeasure hc hpos hC
  rw [hinv.meanReturnTime_eq_inv_apply_singleton z, stationaryConductanceMeasure_singleton,
    ← ENNReal.ofReal_inv_of_pos (div_pos hz hC), inv_div]

/-- Expected return time on an irreducible, locally finite countable conductance network with
finite total conductance `C = ∑' y, infVertexConductance c y`, as a real number:
`E_z T_z^+ = C / C_z`. -/
theorem meanReturnTime_infConductanceKernel {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c)
    (hsumm : Summable (infVertexConductance c))
    (hirr : (infConductanceKernel c).IsIrreducible Measure.count)
    {z : V} (hz : 0 < infVertexConductance c z) :
    ((infConductanceKernel c).meanReturnTime z).toReal =
      (∑' y : V, infVertexConductance c y) / infVertexConductance c z := by
  have hC : 0 ≤ ∑' y : V, infVertexConductance c y :=
    tsum_nonneg fun y ↦ infVertexConductance_nonneg c y
  rw [meanReturnTime_infConductanceKernel_eq hc hsumm hirr hz,
    ENNReal.toReal_ofReal (div_nonneg hC hz.le)]

end InfiniteReturnTime

/-! ### 2. Infinite-Graph Witness on `ℕ` -/

section InfiniteWitness

private noncomputable def geomHalfLineConductance (x y : ℕ) : ℝ≥0 :=
  if y = x + 1 then (1 / 2 : ℝ≥0) ^ x
  else if x = y + 1 then (1 / 2 : ℝ≥0) ^ y
  else 0

private lemma isLocallyFiniteConductance_geomHalfLine :
    IsLocallyFiniteConductance geomHalfLineConductance := by
  rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · unfold geomHalfLineConductance
    split_ifs <;> first | rfl | omega
  · refine (({x + 1, x - 1} : Finset ℕ).finite_toSet).subset fun y hy ↦ ?_
    simp only [Function.mem_support, geomHalfLineConductance, ne_eq] at hy
    by_cases h1 : y = x + 1
    · simp [h1]
    · by_cases h2 : x = y + 1
      · simp [show y = x - 1 by omega]
      · simp [h1, h2] at hy

private lemma infVertexConductance_geomHalfLine_zero :
    infVertexConductance geomHalfLineConductance 0 = 1 := by
  have hsub : Function.support (geomHalfLineConductance 0) ⊆ ({1} : Finset ℕ) := fun y hy ↦ by
    simp only [Function.mem_support, geomHalfLineConductance, ne_eq] at hy
    by_cases h1 : y = 1
    · simp [h1]
    · simp [h1] at hy
  rw [infVertexConductance_eq_sum _ _ hsub, Finset.sum_singleton]
  simp [geomHalfLineConductance]

private lemma infVertexConductance_geomHalfLine_succ (k : ℕ) :
    infVertexConductance geomHalfLineConductance (k + 1) =
      ((1 : ℝ) / 2) ^ k + ((1 : ℝ) / 2) ^ (k + 1) := by
  have hsub : Function.support (geomHalfLineConductance (k + 1)) ⊆ ({k, k + 2} : Finset ℕ) :=
    fun y hy ↦ by
      simp only [Function.mem_support, geomHalfLineConductance, ne_eq] at hy
      split_ifs at hy with h1 h2
      · subst h1; simp
      · have hyk : y = k := by omega
        subst hyk; simp
      · exact absurd rfl hy
  rw [infVertexConductance_eq_sum _ _ hsub, Finset.sum_pair (by omega : k ≠ k + 2)]
  have h1 : geomHalfLineConductance (k + 1) k = (1 / 2 : ℝ≥0) ^ k := by
    unfold geomHalfLineConductance
    split_ifs <;> first | rfl | omega
  have h2 : geomHalfLineConductance (k + 1) (k + 2) = (1 / 2 : ℝ≥0) ^ (k + 1) := by
    unfold geomHalfLineConductance
    split_ifs <;> first | rfl | omega
  rw [h1, h2]
  push_cast
  rfl

private lemma infVertexConductance_geomHalfLine_pos (n : ℕ) :
    0 < infVertexConductance geomHalfLineConductance n := by
  cases n with
  | zero =>
    rw [infVertexConductance_geomHalfLine_zero]
    norm_num
  | succ k =>
    rw [infVertexConductance_geomHalfLine_succ]
    positivity

private lemma summable_infVertexConductance_geomHalfLine :
    Summable (infVertexConductance geomHalfLineConductance) := by
  rw [← summable_nat_add_iff 1]
  have hshift : (fun k : ℕ ↦ infVertexConductance geomHalfLineConductance (k + 1)) =
      fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k + ((1 : ℝ) / 2) ^ (k + 1) :=
    funext infVertexConductance_geomHalfLine_succ
  rw [hshift]
  exact hasSum_geometric_two.summable.add
    ((summable_nat_add_iff 1).mpr hasSum_geometric_two.summable)

private lemma tsum_infVertexConductance_geomHalfLine :
    (∑' n : ℕ, infVertexConductance geomHalfLineConductance n) = 4 := by
  rw [summable_infVertexConductance_geomHalfLine.tsum_eq_zero_add,
    infVertexConductance_geomHalfLine_zero]
  have hshift : (fun k : ℕ ↦ infVertexConductance geomHalfLineConductance (k + 1)) =
      fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k + ((1 : ℝ) / 2) ^ (k + 1) :=
    funext infVertexConductance_geomHalfLine_succ
  rw [hshift, Summable.tsum_add hasSum_geometric_two.summable
    ((summable_nat_add_iff 1).mpr hasSum_geometric_two.summable)]
  have h1 : (∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1)) = 1 := by
    have hpow : (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1)) =
        fun k : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k :=
      funext fun k ↦ pow_succ' _ k
    rw [hpow, tsum_mul_left, tsum_geometric_two]
    norm_num
  rw [tsum_geometric_two, h1]
  norm_num

private lemma isIrreducible_infConductanceKernel_geomHalfLine :
    (infConductanceKernel geomHalfLineConductance).IsIrreducible Measure.count := by
  have hstep_up : ∀ n : ℕ, (infConductanceKernel geomHalfLineConductance).Reaches n (n + 1) := by
    intro n
    apply Kernel.reaches_of_pos
    rw [infConductanceKernel_apply_singleton_of_pos
      (isLocallyFiniteConductance_geomHalfLine.finite_support n)
      (infVertexConductance_geomHalfLine_pos n), ENNReal.ofReal_pos]
    have hc : (geomHalfLineConductance n (n + 1) : ℝ) = ((1 : ℝ) / 2) ^ n := by
      unfold geomHalfLineConductance
      split_ifs
      · push_cast; rfl
      · omega
      · omega
    rw [hc]
    exact div_pos (by positivity) (infVertexConductance_geomHalfLine_pos n)
  have hstep_down : ∀ n : ℕ, (infConductanceKernel geomHalfLineConductance).Reaches (n + 1) n := by
    intro n
    apply Kernel.reaches_of_pos
    rw [infConductanceKernel_apply_singleton_of_pos
      (isLocallyFiniteConductance_geomHalfLine.finite_support (n + 1))
      (infVertexConductance_geomHalfLine_pos (n + 1)), ENNReal.ofReal_pos]
    have hc : (geomHalfLineConductance (n + 1) n : ℝ) = ((1 : ℝ) / 2) ^ n := by
      unfold geomHalfLineConductance
      split_ifs
      · omega
      · push_cast; rfl
      · omega
    rw [hc]
    exact div_pos (by positivity) (infVertexConductance_geomHalfLine_pos (n + 1))
  have hup : ∀ a b : ℕ, a ≤ b →
      (infConductanceKernel geomHalfLineConductance).Reaches a b := by
    intro a b hab
    induction hab with
    | refl => exact Kernel.Reaches.refl _
    | step _ ih => exact ih.trans (hstep_up _)
  have hdown : ∀ a b : ℕ, b ≤ a →
      (infConductanceKernel geomHalfLineConductance).Reaches a b := by
    intro a b hba
    induction hba with
    | refl => exact Kernel.Reaches.refl _
    | step _ ih => exact (hstep_down _).trans ih
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hup x y hxy
  · exact hdown x y hyx

/-- Non-vacuity infinite-graph witness on `ℕ`: geometric half-line conductances
`c(n, n + 1) = c(n + 1, n) = (1 / 2) ^ n` form an irreducible locally finite conductance network
with `C_0 = 1`, total conductance `C = 4`, and expected return time `E_0 T_0^+ = 4`. -/
theorem exists_infinite_network_meanReturnTime_witness :
    ∃ c : ℕ → ℕ → ℝ≥0,
      IsLocallyFiniteConductance c ∧
      Summable (infVertexConductance c) ∧
      (infConductanceKernel c).IsIrreducible Measure.count ∧
      infVertexConductance c 0 = 1 ∧
      (∑' n : ℕ, infVertexConductance c n) = 4 ∧
      ((infConductanceKernel c).meanReturnTime 0).toReal = 4 := by
  refine ⟨geomHalfLineConductance, isLocallyFiniteConductance_geomHalfLine,
    summable_infVertexConductance_geomHalfLine, isIrreducible_infConductanceKernel_geomHalfLine,
    infVertexConductance_geomHalfLine_zero, tsum_infVertexConductance_geomHalfLine, ?_⟩
  rw [meanReturnTime_infConductanceKernel isLocallyFiniteConductance_geomHalfLine
    summable_infVertexConductance_geomHalfLine isIrreducible_infConductanceKernel_geomHalfLine
    (infVertexConductance_geomHalfLine_pos 0),
    tsum_infVertexConductance_geomHalfLine, infVertexConductance_geomHalfLine_zero]
  norm_num

end InfiniteWitness

end Papers.arxiv_2104_09706

end
