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

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet

/-!
# Return Times via Vertex Attachment in Electric Networks

Formalizes Section 2 of Markowsky–Palacios (`arXiv:2104.09706`), giving the attachment-network
proof of the expected return-time formulas `E_z T_z^+ = C / C_z` and `E_z T_z^+ = 2m / deg(z)`.

Given a symmetric conductance network `c : V → V → ℝ≥0` and a base vertex `z : V`, attaching a new
vertex `none : Option V` connected solely to `some z` by an edge of unit conductance defines the
extended network `attachedConductance c z` on `Option V`. We verify `\tilde C = C + 2`,
`\tilde R_{z, \tilde z} = 1`, `E_{\tilde z} \tilde T_z = 1`, derive
`E_z \tilde T_{\tilde z} = C + 1` from the commute-time identity, prove the excursion equation
`E_z \tilde T_{\tilde z} = C_z E_z T_z^+ + 1` via the finite-state Poisson uniqueness theorem,
and equate the two expressions.

## Main declarations

- `attachedConductance`: unit-conductance attachment of `none : Option V` to `some z`.
- `effectiveResistance_attachedConductance_some_none_eq_one`: `\tilde R_{z, \tilde z} = 1`.
- `meanHittingTime_attachedConductance_none_some_eq_one`: `E_{\tilde z} \tilde T_z = 1`.
- `meanHittingTime_attachedConductance_some_none_toReal`: `E_z \tilde T_{\tilde z} = C + 1`.
- `meanHittingTime_attachedConductance_eq_mul_meanReturnTime_add_one`:
  `E_z \tilde T_{\tilde z} = C_z * E_z T_z^+ + 1`.
- `meanReturnTime_conductanceKernel_toReal`, `meanReturnTime_resistorNetwork_toReal`:
  `E_z T_z^+ = C / C_z`.
- `meanReturnTime_randomWalkKernel_toReal`: `E_z T_z^+ = 2m / deg(z)`.
- `exists_connected_graph_nonirreducible_conductance_counterexample`: `Fin 4` witness on
  `pathGraph 4` showing why positive-conductance irreducibility cannot be omitted from the
  weighted return-time theorem.

## Source correspondence

- `main.tex`:
  - Section 2, `` (L280--L284): `meanReturnTime_randomWalkKernel_toReal`.
  - Section 2, `` (L297--L302): `meanReturnTime_conductanceKernel_toReal`,
    `meanReturnTime_resistorNetwork_toReal`.
  - Section 2, `` (L316--L318): `meanHittingTime_attachedConductance_some_none_toReal`.
  - Section 2, `` (L322--L324):
    `meanHittingTime_attachedConductance_eq_mul_meanReturnTime_add_one`.

## Formalization notes

- Section 2 (`main.tex:286, 297--302`) assumes connectedness of `G` and `C_{yz} ≥ 0` without
  requiring irreducibility of the positive-conductance subgraph (or `0 < C_z`). On `pathGraph 4`,
  assigning conductance `1` on `(0, 1)` and `(2, 3)` and `0` on `(1, 2)` leaves `G` connected with
  `C_y = 1 > 0` at every vertex (`C = 4`), yet `E_0 T_0^+ = 2 ≠ 4 = C / C_0`. Accordingly, the
  weighted return-time theorems include explicit irreducibility of `conductanceKernel c` and
  positivity `0 < C_z`.
-/

public section

namespace Papers.arxiv_2104_09706

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Vertex-Attachment Conductance Network on `Option V` -/

section AttachmentNetwork

variable {V : Type*}

/-- The conductance network `c̃` on `Option V` obtained from `c : V → V → ℝ≥0` by attaching a new
vertex `none` to `some z` with a single edge of unit conductance `1`. -/
noncomputable def attachedConductance (c : V → V → ℝ≥0) (z : V) (x y : Option V) : ℝ≥0 :=
  match x, y with
  | some u, some v => c u v
  | none, some v => @ite ℝ≥0 (v = z) (Classical.propDecidable _) 1 0
  | some u, none => @ite ℝ≥0 (u = z) (Classical.propDecidable _) 1 0
  | none, none => 0

/-- Definitional expansion of `attachedConductance`. -/
theorem attachedConductance_def (c : V → V → ℝ≥0) (z : V) (x y : Option V) :
    attachedConductance c z x y =
      @Option.rec V (fun _ ↦ ℝ≥0)
        (@Option.rec V (fun _ ↦ ℝ≥0) 0 (fun v ↦ @ite ℝ≥0 (v = z) (Classical.propDecidable _) 1 0) y)
        (fun u ↦ @Option.rec V (fun _ ↦ ℝ≥0)
          (@ite ℝ≥0 (u = z) (Classical.propDecidable _) 1 0) (fun v ↦ c u v) y)
        x := by
  cases x <;> cases y <;> rfl

@[simp, grind =]
theorem attachedConductance_some_some (c : V → V → ℝ≥0) (z u v : V) :
    attachedConductance c z (some u) (some v) = c u v := by rfl

@[simp, grind =]
theorem attachedConductance_none_some_self (c : V → V → ℝ≥0) (z : V) :
    attachedConductance c z none (some z) = 1 := by
  classical simp [attachedConductance]

@[simp, grind =]
theorem attachedConductance_some_none_self (c : V → V → ℝ≥0) (z : V) :
    attachedConductance c z (some z) none = 1 := by
  classical simp [attachedConductance]

@[simp, grind =]
theorem attachedConductance_none_none (c : V → V → ℝ≥0) (z : V) :
    attachedConductance c z none none = 0 := by rfl

theorem attachedConductance_none_some_of_ne (c : V → V → ℝ≥0) {z v : V} (hv : v ≠ z) :
    attachedConductance c z none (some v) = 0 := by
  classical simp [attachedConductance, hv]

theorem attachedConductance_some_none_of_ne (c : V → V → ℝ≥0) {z u : V} (hu : u ≠ z) :
    attachedConductance c z (some u) none = 0 := by
  classical simp [attachedConductance, hu]

/-- Symmetry of `attachedConductance c z` whenever `c` is a symmetric conductance network. -/
theorem isConductanceNetwork_attachedConductance {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (z : V) :
    IsConductanceNetwork (attachedConductance c z) := by
  rw [isConductanceNetwork_iff]
  intro x y
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · exact hc.symm _ _

variable [Fintype V]

/-- At the attached vertex `none`, the vertex conductance equals `1`. -/
@[simp]
theorem vertexConductance_attachedConductance_none (c : V → V → ℝ≥0) (z : V) :
    vertexConductance (attachedConductance c z) none = 1 := by
  classical
  rw [vertexConductance_def, Fintype.sum_option, attachedConductance_none_none, NNReal.coe_zero,
    zero_add, Finset.sum_eq_single z]
  · simp
  · intro v _ hv
    simp [attachedConductance_none_some_of_ne c hv]
  · intro hz; exact absurd (Finset.mem_univ z) hz

/-- At `some z`, attaching `none` increases the vertex conductance by `1`. -/
@[simp]
theorem vertexConductance_attachedConductance_some_self (c : V → V → ℝ≥0) (z : V) :
    vertexConductance (attachedConductance c z) (some z) = vertexConductance c z + 1 := by
  classical
  rw [vertexConductance_def, vertexConductance_def, Fintype.sum_option]
  simp [attachedConductance, add_comm]

/-- At `some x` with `x ≠ z`, the vertex conductance is unchanged. -/
theorem vertexConductance_attachedConductance_some_of_ne (c : V → V → ℝ≥0) {z x : V}
    (hx : x ≠ z) :
    vertexConductance (attachedConductance c z) (some x) = vertexConductance c x := by
  classical
  rw [vertexConductance_def, vertexConductance_def, Fintype.sum_option]
  simp [attachedConductance, hx]

/-- Total conductance of the attached network satisfies `\tilde C = C + 2`. -/
theorem totalConductance_attachedConductance (c : V → V → ℝ≥0) (z : V) :
    totalConductance (attachedConductance c z) = totalConductance c + 2 := by
  classical
  rw [totalConductance_def, totalConductance_def, Fintype.sum_option,
    vertexConductance_attachedConductance_none]
  have hsum : ∑ x : V, vertexConductance (attachedConductance c z) (some x) =
      (∑ x : V, vertexConductance c x) + 1 := by
    have hsplit : ∑ x : V, vertexConductance (attachedConductance c z) (some x) =
        ∑ x : V, (vertexConductance c x + if x = z then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = z
      · subst hx; simp
      · simp [vertexConductance_attachedConductance_some_of_ne c hx, hx]
    rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hsum]
  ring

/-- In the attached network, the effective resistance between `some z` and `none` equals `1`. -/
theorem effectiveResistance_attachedConductance_some_none_eq_one {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (z : V) :
    ProbabilityTheory.effectiveResistance (attachedConductance c z) (some z) none = 1 := by
  classical
  let _ : MeasurableSpace (Option V) := ⊤
  let _ : MeasurableSingletonClass (Option V) := ⟨fun _ ↦ trivial⟩
  let h : Option V → ℝ := fun w ↦ match w with | none => 0 | some _ => 1
  have hh_mem : h ∈ voltageSet ({some z} : Set (Option V)) {none} := by
    refine mem_voltageSet_iff.mpr ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hw]
    · rw [Set.mem_singleton_iff.mp hw]
  have hharm : ∀ w : Option V, w ∉ ({some z} : Set (Option V)) ∪ {none} →
      networkTransitionOp (attachedConductance c z) h w = h w := by
    intro w hw
    cases w with
    | none => exact absurd (Or.inr rfl) hw
    | some u =>
      have huz : u ≠ z := fun hEq ↦ hw (Or.inl (by simp [hEq]))
      rw [networkTransitionOp_apply, Fintype.sum_option]
      rcases eq_or_lt_of_le (vertexConductance_nonneg (attachedConductance c z) (some u)) with
        h0 | hpos
      · have hzero : vertexConductance (attachedConductance c z) (some u) = 0 := h0.symm
        rw [conductanceKernel_apply_of_eq_zero hzero]
        simp only [h, Measure.real, Measure.dirac_apply, mul_zero, zero_add, mul_one]
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hxu
          simp [hxu.symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · have hnone_zero :
            (conductanceKernel (attachedConductance c z) (some u)).real {none} = 0 := by
          rw [conductanceKernel_real_singleton_of_pos hpos,
            attachedConductance_some_none_of_ne c huz]
          simp
        rw [hnone_zero, zero_mul, zero_add]
        have hsum1 : ∑ v : V,
            (conductanceKernel (attachedConductance c z) (some u)).real {some v} * h (some v) =
            ∑ v : V, ((c u v : ℝ) / vertexConductance c u) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [conductanceKernel_real_singleton_of_pos hpos,
            vertexConductance_attachedConductance_some_of_ne c huz,
            attachedConductance_some_some]
          simp [h]
        rw [hsum1, ← Finset.sum_div]
        have hvc_pos : vertexConductance c u ≠ 0 := by
          rw [vertexConductance_attachedConductance_some_of_ne c huz] at hpos
          exact hpos.ne'
        rw [← vertexConductance_def, div_self hvc_pos]
  have heffC : ProbabilityTheory.effectiveConductance (attachedConductance c z)
      {some z} {none} = 1 := by
    rw [effectiveConductance_eq_networkEnergy_of_harmonic
        (isConductanceNetwork_attachedConductance hc z) hh_mem hharm,
      networkEnergy_eq_half_sum_sq, Fintype.sum_option]
    have hnone : ∑ y : Option V,
        ((attachedConductance c z none y : ℝ) * (h none - h y) ^ 2) = 1 := by
      rw [Fintype.sum_option]
      simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      rw [Finset.sum_eq_single z]
      · simp
      · intro v _ hv
        simp [attachedConductance_none_some_of_ne c hv]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    have hsome : ∑ u : V, ∑ y : Option V,
        ((attachedConductance c z (some u) y : ℝ) * (h (some u) - h y) ^ 2) = 1 := by
      have hterm : ∀ u : V, ∑ y : Option V,
          ((attachedConductance c z (some u) y : ℝ) * (h (some u) - h y) ^ 2) =
          if u = z then 1 else 0 := fun u ↦ by
        rw [Fintype.sum_option]
        have hright : ∑ v : V,
            ((attachedConductance c z (some u) (some v) : ℝ) * (h (some u) - h (some v)) ^ 2) =
            0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          simp [h]
        rw [hright, add_zero]
        by_cases hu : u = z
        · subst hu; simp [h]
        · simp [attachedConductance_some_none_of_ne c hu, hu]
      simp_rw [hterm]
      simp
    rw [hnone, hsome]
    norm_num
  rw [ProbabilityTheory.effectiveResistance_def, heffC, inv_one]

end AttachmentNetwork

/-! ### 2. Commute-Time and Excursion Proofs of Theorems 2 and 1 -/

section ReturnTimeProofs

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma reaches_conductanceKernel_of_pos {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] {c : W → W → ℝ≥0} {x y : W} (hxy : 0 < c x y) :
    (conductanceKernel c).Reaches x y := by
  apply Kernel.reaches_of_pos
  have hvc : 0 < vertexConductance c x := lt_of_lt_of_le (NNReal.coe_pos.mpr hxy)
    (le_vertexConductance c x y)
  rw [conductanceKernel_apply_singleton_of_pos hvc, ENNReal.ofReal_pos]
  exact div_pos (NNReal.coe_pos.mpr hxy) hvc

private lemma reaches_attached_some_of_reaches {c : V → V → ℝ≥0} (z : V)
    [MeasurableSpace (Option V)] [MeasurableSingletonClass (Option V)] {u v : V}
    (huv : (conductanceKernel c).Reaches u v) :
    (conductanceKernel (attachedConductance c z)).Reaches (some u) (some v) := by
  rw [Kernel.reaches_def] at huv
  obtain ⟨n, hn⟩ := huv
  induction n generalizing u v with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton v)] at hn
    by_cases heq : u = v
    · subst heq; exact Kernel.Reaches.refl _
    · simp [heq] at hn
  | succ n ih =>
    have hsplit : 0 < ∑ w : V, ((conductanceKernel c) ^ n) u {w} * conductanceKernel c w {v} := by
      have hpow : ((conductanceKernel c) ^ (n + 1)) u {v} =
          ∫⁻ w, conductanceKernel c w {v} ∂(((conductanceKernel c) ^ n) u) := by
        rw [Kernel.pow_add_apply_eq_lintegral (conductanceKernel c) n 1 u
          (measurableSet_singleton v)]
        simp only [pow_one]
      rw [hpow, lintegral_fintype] at hn
      simpa [mul_comm] using hn
    have hex : ∃ w : V,
        0 < ((conductanceKernel c) ^ n) u {w} ∧ 0 < conductanceKernel c w {v} := by
      by_contra hnot
      push Not at hnot
      have h0 : ∑ w : V, ((conductanceKernel c) ^ n) u {w} * conductanceKernel c w {v} = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases h1 : ((conductanceKernel c) ^ n) u {w} = 0
        · simp [h1]
        · have h2 : conductanceKernel c w {v} ≤ 0 := hnot w (pos_iff_ne_zero.mpr h1)
          simp [nonpos_iff_eq_zero.mp h2]
      exact hsplit.ne' h0
    obtain ⟨w, h1, h2⟩ := hex
    have hw_step : (conductanceKernel (attachedConductance c z)).Reaches (some w) (some v) := by
      rcases eq_or_lt_of_le (vertexConductance_nonneg c w) with hvc0 | hvc_pos
      · rw [conductanceKernel_apply_of_eq_zero hvc0.symm, Measure.dirac_apply' _
          (measurableSet_singleton v)] at h2
        by_cases hwv : w = v
        · subst hwv; exact Kernel.Reaches.refl _
        · simp [hwv] at h2
      · rw [conductanceKernel_apply_singleton_of_pos hvc_pos, ENNReal.ofReal_pos] at h2
        have hcwv : 0 < c w v := by
          have := (div_pos_iff_of_pos_right hvc_pos).mp h2
          exact_mod_cast this
        exact reaches_conductanceKernel_of_pos (x := some w) (y := some v) (by simpa using hcwv)
    exact (ih h1).trans hw_step

/-- Attaching `none` to an irreducible finite conductance network `c` preserves irreducibility. -/
theorem isIrreducible_conductanceKernel_attachedConductance {c : V → V → ℝ≥0}
    (hirr : (conductanceKernel c).IsIrreducible Measure.count) (z : V)
    [MeasurableSpace (Option V)] [MeasurableSingletonClass (Option V)] :
    (conductanceKernel (attachedConductance c z)).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches] at hirr ⊢
  have hz_none : (conductanceKernel (attachedConductance c z)).Reaches (some z) none :=
    reaches_conductanceKernel_of_pos (by simp)
  have hnone_z : (conductanceKernel (attachedConductance c z)).Reaches none (some z) :=
    reaches_conductanceKernel_of_pos (by simp)
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact Kernel.Reaches.refl none
    | some v => exact hnone_z.trans (reaches_attached_some_of_reaches z (hirr z v))
  | some u =>
    cases y with
    | none => exact (reaches_attached_some_of_reaches z (hirr u z)).trans hz_none
    | some v => exact reaches_attached_some_of_reaches z (hirr u v)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- In the attached network, the expected hitting time from `none` (`\tilde z`) to `some z`
equals `1`. -/
theorem meanHittingTime_attachedConductance_none_some_eq_one (c : V → V → ℝ≥0) (z : V)
    [MeasurableSpace (Option V)] [MeasurableSingletonClass (Option V)] :
    (conductanceKernel (attachedConductance c z)).meanHittingTime none (some z) = 1 := by
  rw [Kernel.meanHittingTime_def,
    (conductanceKernel (attachedConductance c z)).meanSetHittingTime_eq_one_add_lintegral
      (measurableSet_singleton (some z)) (by simp),
    lintegral_fintype, Fintype.sum_option]
  have hnone : (conductanceKernel (attachedConductance c z)).meanSetHittingTime
      {some z} none * conductanceKernel (attachedConductance c z) none {none} = 0 := by
    rw [conductanceKernel_apply_singleton_of_pos (by simp), attachedConductance_none_none]
    simp
  have hsome : ∑ v : V, (conductanceKernel (attachedConductance c z)).meanSetHittingTime
      {some z} (some v) * conductanceKernel (attachedConductance c z) none {some v} = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v = z
    · subst hv
      rw [(conductanceKernel (attachedConductance c v)).meanSetHittingTime_eq_zero_of_mem
        (measurableSet_singleton (some v)) (Set.mem_singleton (some v)), zero_mul]
    · rw [conductanceKernel_apply_singleton_of_pos (by simp),
        attachedConductance_none_some_of_ne c hv]
      simp
  rw [hnone, hsome, zero_add, add_zero]

/-- **Attachment commute-time equation (``).**
For an irreducible symmetric conductance network `c` on `V`,
`E_z \tilde T_{\tilde z} = totalConductance c + 1`. -/
theorem meanHittingTime_attachedConductance_some_none_toReal {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c)
    (hirr : (conductanceKernel c).IsIrreducible Measure.count) (z : V)
    [MeasurableSpace (Option V)] [MeasurableSingletonClass (Option V)] :
    ((conductanceKernel (attachedConductance c z)).meanHittingTime (some z) none).toReal =
      totalConductance c + 1 := by
  let ctilde := attachedConductance c z
  have hct_symm : IsConductanceNetwork ctilde := isConductanceNetwork_attachedConductance hc z
  have hct_irr : (conductanceKernel ctilde).IsIrreducible Measure.count :=
    isIrreducible_conductanceKernel_attachedConductance hirr z
  have hfin : ∀ w₁ w₂ : Option V, (conductanceKernel ctilde).meanHittingTime w₁ w₂ ≠ ⊤ :=
    fun w₁ w₂ ↦ (conductanceKernel ctilde).meanHittingTime_ne_top_of_isIrreducible w₁ w₂
  have hcomm_fin : (conductanceKernel ctilde).commuteTime (some z) none ≠ ⊤ :=
    commuteTime_conductanceKernel_ne_top (hfin (some z) none) (hfin none (some z))
  have hcomm := commuteTime_toReal_eq_totalConductance_mul_effectiveResistance
    hct_symm (by simp : (some z : Option V) ≠ none)
    (fun w ↦ hfin w (some z)) (fun w ↦ hfin w none) hcomm_fin
  rw [Kernel.commuteTime_def, ENNReal.toReal_add (hfin (some z) none) (hfin none (some z)),
    meanHittingTime_attachedConductance_none_some_eq_one c z, ENNReal.toReal_one,
    totalConductance_attachedConductance, effectiveResistance_attachedConductance_some_none_eq_one
      hc z,
    mul_one] at hcomm
  linarith

/-- **Attachment excursion equation (``).**
For a conductance function `c : V → V → ℝ≥0` whose `conductanceKernel c` is irreducible
and `z : V` with `0 < vertexConductance c z`,
`E_z \tilde T_{\tilde z} = vertexConductance c z * E_z T_z^+ + 1`. -/
theorem meanHittingTime_attachedConductance_eq_mul_meanReturnTime_add_one {c : V → V → ℝ≥0}
    (hirr : (conductanceKernel c).IsIrreducible Measure.count) {z : V}
    (hz : 0 < vertexConductance c z)
    [MeasurableSpace (Option V)] [MeasurableSingletonClass (Option V)] :
    ((conductanceKernel (attachedConductance c z)).meanHittingTime (some z) none).toReal =
      vertexConductance c z * ((conductanceKernel c).meanReturnTime z).toReal + 1 := by
  let _ := hirr
  let κ := conductanceKernel c
  let κtilde := conductanceKernel (attachedConductance c z)
  have hfin_ret : κ.meanReturnTime z ≠ ⊤ :=
    (κ.isPositiveRecurrent_of_finite z).meanReturnTime_ne_top
  have hfin_hit : ∀ y : V, κ.meanHittingTime y z ≠ ⊤ :=
    fun y ↦ κ.meanHittingTime_ne_top_of_isIrreducible y z
  let R : ℝ := (κ.meanReturnTime z).toReal
  let Hz : ℝ := vertexConductance c z * R + 1
  have hR_ge : 1 ≤ R := by
    have h1 := κ.one_le_meanReturnTime (x := z)
    simpa [R] using ENNReal.toReal_mono hfin_ret h1
  have hHz_nonneg : 0 ≤ Hz := by
    dsimp only [Hz]
    nlinarith [vertexConductance_nonneg c z]
  let g : V → ℝ := fun y ↦ (κ.meanHittingTime y z).toReal
  have hg_nonneg : ∀ y : V, 0 ≤ g y := fun _ ↦ ENNReal.toReal_nonneg
  have hg_z : g z = 0 := by simp [g]
  have hret_step : R = 1 + ∑ y : V, (κ z).real {y} * g y := by
    have hstep := κ.meanReturnTime_eq_one_add_lintegral_meanHittingTime z
    rw [lintegral_fintype] at hstep
    have hsum_ne : (∑ y : V, κ.meanHittingTime y z * κ z {y}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun y _ ↦ ENNReal.mul_ne_top (hfin_hit y) (measure_ne_top _ _)
    dsimp only [R]
    rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (hfin_hit y) (measure_ne_top _ _))]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  have hhit_step : ∀ x : V, x ≠ z → g x = 1 + ∑ y : V, (κ x).real {y} * g y := by
    intro x hxz
    have hstep := κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton z)
      (Set.mem_singleton_iff.not.mpr hxz)
    have hmean : ∀ y : V, κ.meanSetHittingTime {z} y = κ.meanHittingTime y z :=
      fun y ↦ (κ.meanHittingTime_def y z).symm
    rw [← κ.meanHittingTime_def x z] at hstep
    simp_rw [hmean] at hstep
    rw [lintegral_fintype] at hstep
    have hsum_ne : (∑ y : V, κ.meanHittingTime y z * κ x {y}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun y _ ↦ ENNReal.mul_ne_top (hfin_hit y) (measure_ne_top _ _)
    dsimp only [g]
    rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (hfin_hit y) (measure_ne_top _ _))]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  let F : Option V → ℝ≥0∞ := fun w ↦ match w with
    | none => 0
    | some y => ENNReal.ofReal (g y + Hz)
  have hF_meas : Measurable F := measurable_of_countable F
  have hF_fin : ∀ w : Option V, F w ≠ ⊤ := by
    intro w; cases w with
    | none => simp [F]
    | some y => simp [F]
  have hF_zero : ∀ w ∈ ({none} : Set (Option V)), F w = 0 := by
    intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hF_poisson : ∀ w ∉ ({none} : Set (Option V)), F w = 1 + ∫⁻ y, F y ∂(κtilde w) := by
    intro w hw
    cases w with
    | none => exact absurd rfl hw
    | some x =>
      rw [lintegral_fintype, Fintype.sum_option]
      have hnone_term : F none * κtilde (some x) {none} = 0 := by simp [F]
      have hsum_real : (∑ y : V, (κtilde (some x)).real {some y} * (g y + Hz)) =
          g x + Hz - 1 := by
        by_cases hxz : x = z
        · subst hxz
          have hpos_tz : 0 < vertexConductance (attachedConductance c x) (some x) := by
            rw [vertexConductance_attachedConductance_some_self]; linarith
          have hP_eq : ∀ y : V, (κtilde (some x)).real {some y} =
              (vertexConductance c x / (vertexConductance c x + 1)) * (κ x).real {y} := fun y ↦ by
            rw [conductanceKernel_real_singleton_of_pos hpos_tz,
              conductanceKernel_real_singleton_of_pos hz,
              vertexConductance_attachedConductance_some_self,
              attachedConductance_some_some]
            have hz_ne : vertexConductance c x ≠ 0 := hz.ne'
            have hz1_ne : vertexConductance c x + 1 ≠ 0 := by linarith
            field_simp [hz_ne, hz1_ne]
          simp_rw [hP_eq, mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          have hprob : ∑ y : V, (κ x).real {y} = 1 := by
            rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, Measure.real,
              measure_univ, ENNReal.toReal_one]
          rw [← Finset.sum_mul, hprob, one_mul]
          have hsum_g : ∑ y : V, (κ x).real {y} * g y = R - 1 := by linarith [hret_step]
          rw [hsum_g, hg_z, zero_add]
          have hcz1 : vertexConductance c x + 1 ≠ 0 := by linarith
          dsimp only [Hz]
          field_simp [hcz1]
          ring
        · have hP_eq : ∀ y : V, (κtilde (some x)).real {some y} = (κ x).real {y} := fun y ↦ by
            rcases eq_or_lt_of_le (vertexConductance_nonneg c x) with h0 | hx_pos
            · have hx0 : vertexConductance c x = 0 := h0.symm
              have htx0 : vertexConductance (attachedConductance c z) (some x) = 0 := by
                rwa [vertexConductance_attachedConductance_some_of_ne c hxz]
              rw [conductanceKernel_apply_of_eq_zero hx0,
                conductanceKernel_apply_of_eq_zero htx0]
              rw [Measure.real, Measure.real]
              by_cases hxy : x = y <;> simp [hxy]
            · have htx_pos : 0 < vertexConductance (attachedConductance c z) (some x) := by
                rwa [vertexConductance_attachedConductance_some_of_ne c hxz]
              rw [conductanceKernel_real_singleton_of_pos htx_pos,
                conductanceKernel_real_singleton_of_pos hx_pos,
                vertexConductance_attachedConductance_some_of_ne c hxz,
                attachedConductance_some_some]
          simp_rw [hP_eq, mul_add, Finset.sum_add_distrib]
          have hprob : ∑ y : V, (κ x).real {y} = 1 := by
            rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, Measure.real,
              measure_univ, ENNReal.toReal_one]
          rw [← Finset.sum_mul, hprob, one_mul]
          linarith [hhit_step x hxz]
      have hlhs : 1 + (F none * κtilde (some x) {none} +
          ∑ y : V, F (some y) * κtilde (some x) {some y}) =
          ENNReal.ofReal (g x + Hz) := by
        rw [hnone_term, zero_add]
        have hterm : ∀ y : V, F (some y) * κtilde (some x) {some y} =
            ENNReal.ofReal ((κtilde (some x)).real {some y} * (g y + Hz)) := fun y ↦ by
          dsimp only [F]
          rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top (κtilde (some x)) {some y}),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          rfl
        have hnonneg : ∀ y ∈ (Finset.univ : Finset V),
            0 ≤ (κtilde (some x)).real {some y} * (g y + Hz) := fun y _ ↦
          mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hg_nonneg y) hHz_nonneg)
        have hsum_nonneg : 0 ≤ g x + Hz - 1 := hsum_real ▸ Finset.sum_nonneg hnonneg
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hsum_real, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one hsum_nonneg]
        congr 1; ring
      simpa only [F] using hlhs.symm
  have hreach : ∀ w : Option V, ∃ n, 0 < (κtilde ^ n) w {none} := fun w ↦ by
    have ht_irr := isIrreducible_conductanceKernel_attachedConductance hirr z
    rw [Kernel.isIrreducible_count_iff_forall_reaches] at ht_irr
    exact (Kernel.reaches_def w none).mp (ht_irr w none)
  have huniq := κtilde.eq_meanSetHittingTime_of_finite (measurableSet_singleton none)
    hF_meas hF_fin hF_zero hF_poisson hreach (some z)
  rw [← κtilde.meanHittingTime_def (some z) none] at huniq
  have hF_val : F (some z) = ENNReal.ofReal Hz := by simp [F, hg_z]
  rw [← huniq, hF_val, ENNReal.toReal_ofReal hHz_nonneg]

/-- **Theorem 2 (``, markovian conductance form):**
For a finite irreducible symmetric conductance network `c` and a vertex `z : V` with
`0 < vertexConductance c z`,
`((conductanceKernel c).meanReturnTime z).toReal = totalConductance c / vertexConductance c z`. -/
theorem meanReturnTime_conductanceKernel_toReal {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c)
    (hirr : (conductanceKernel c).IsIrreducible Measure.count) {z : V}
    (hz : 0 < vertexConductance c z) :
    ((conductanceKernel c).meanReturnTime z).toReal =
      totalConductance c / vertexConductance c z := by
  let _ : MeasurableSpace (Option V) := ⊤
  let _ : MeasurableSingletonClass (Option V) := ⟨fun _ ↦ trivial⟩
  have h1 := meanHittingTime_attachedConductance_some_none_toReal hc hirr z
  have h2 := meanHittingTime_attachedConductance_eq_mul_meanReturnTime_add_one hirr hz
  have heq : vertexConductance c z * ((conductanceKernel c).meanReturnTime z).toReal =
      totalConductance c := by linarith
  exact (eq_div_iff hz.ne').mpr (by linarith)

/-- **Theorem 2 (``, canonical `ResistorNetwork` form):**
For a connected finite resistor network `N : ResistorNetwork V` on a nontrivial vertex type `V`,
`((conductanceKernel N.toConductance).meanReturnTime z).toReal =
totalConductance N.toConductance / vertexConductance N.toConductance z`. -/
theorem meanReturnTime_resistorNetwork_toReal [Nontrivial V]
    {N : ElectricalNetwork.ResistorNetwork V} (hN : N.Connected) (z : V) :
    ((conductanceKernel N.toConductance).meanReturnTime z).toReal =
      totalConductance N.toConductance / vertexConductance N.toConductance z := by
  have hirr : (conductanceKernel N.toConductance).IsIrreducible Measure.count := by
    rw [Kernel.isIrreducible_count_iff_forall_reaches]
    intro x y
    obtain ⟨w⟩ := hN.preconnected x y
    induction w with
    | nil => exact Kernel.Reaches.refl _
    | @cons u v _ hadj _ ih =>
      have hpos : 0 < N.toConductance u v := by
        change (0 : ℝ) < N.toConductance u v
        simpa [ElectricalNetwork.ResistorNetwork.coe_toConductance] using hadj
      exact (reaches_conductanceKernel_of_pos (x := u) (y := v) (NNReal.coe_pos.mp hpos)).trans ih
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨w⟩ := hN.preconnected z y
  have hdeg : 0 < vertexConductance N.toConductance z := by
    cases w with
    | nil => exact absurd rfl hyz
    | @cons _ v _ hadj _ =>
      have hpos : (0 : ℝ) < N.toConductance z v := by
        simpa [ElectricalNetwork.ResistorNetwork.coe_toConductance] using hadj
      exact lt_of_lt_of_le hpos (le_vertexConductance N.toConductance z v)
  exact meanReturnTime_conductanceKernel_toReal N.isConductanceNetwork_toConductance hirr hdeg

/-- **Theorem 1 (``):**
For a connected finite simple graph `G` on a nontrivial vertex type `V` (`|V| ≥ 2`) and any
vertex `z : V`,
`(G.randomWalkKernel.meanReturnTime z).toReal = 2 * (G.edgeSet.ncard : ℝ) / (G.degree z : ℝ)`. -/
theorem meanReturnTime_randomWalkKernel_toReal [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (z : V) :
    (G.randomWalkKernel.meanReturnTime z).toReal =
      2 * (G.edgeSet.ncard : ℝ) / (G.degree z : ℝ) := by
  have hvc : vertexConductance G.unitConductance z = (G.degree z : ℝ) := by
    rw [vertexConductance_unitConductance, G.ncard_neighborSet]
  have hdeg : 0 < vertexConductance G.unitConductance z := by
    rw [hvc]
    exact Nat.cast_pos.mpr (hG.preconnected.degree_pos_of_nontrivial z)
  have hirr : (conductanceKernel G.unitConductance).IsIrreducible Measure.count := by
    simpa only [SimpleGraph.randomWalkKernel_def] using isIrreducible_randomWalkKernel hG
  have hres := meanReturnTime_conductanceKernel_toReal (isConductanceNetwork_unitConductance G)
    hirr hdeg
  simpa only [SimpleGraph.randomWalkKernel_def, totalConductance_unitConductance, hvc] using hres

end ReturnTimeProofs

/-! ### 3. Non-Vacuity Witnesses and Weighted Connected-Graph Counterexample -/

section Witnesses

/-- Intended-domain witness for Theorem 1 (``) on `⊤ : SimpleGraph (Fin 3)`. -/
theorem meanReturnTime_top_fin_three_witness :
    ((⊤ : SimpleGraph (Fin 3)).randomWalkKernel.meanReturnTime 0).toReal = 3 := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    classical
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]
    decide
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by decide
  rw [meanReturnTime_randomWalkKernel_toReal connected_top 0, hcard, hdeg]
  norm_num

private def fin3WeightedConductance : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 2
  | 1, 0 => 2
  | 1, 2 => 3
  | 2, 1 => 3
  | 0, 2 => 1
  | 2, 0 => 1
  | _, _ => 0

private def fin3WeightedNetwork : ElectricalNetwork.ResistorNetwork (Fin 3) where
  conductance := fin3WeightedConductance
  conductance_nonneg x y := by fin_cases x <;> fin_cases y <;> norm_num [fin3WeightedConductance]
  conductance_symm x y := by fin_cases x <;> fin_cases y <;> rfl
  conductance_self x := by fin_cases x <;> rfl

/-- Non-vacuity witness for `meanReturnTime_resistorNetwork_toReal` on a genuinely weighted
non-uniform connected `ResistorNetwork (Fin 3)` with edge conductances `2`, `3`, and `1`, giving
vertex conductances `C_0 = 3`, `C_1 = 5`, `C_2 = 4`, total conductance `C = 12`, and expected
return time `E_0 T_0^+ = 4`. -/
theorem meanReturnTime_weighted_fin_three_witness :
    ∃ N : ElectricalNetwork.ResistorNetwork (Fin 3),
      N.Connected ∧
      N.conductance 0 1 = 2 ∧
      N.conductance 1 2 = 3 ∧
      N.conductance 0 2 = 1 ∧
      vertexConductance N.toConductance 0 = 3 ∧
      totalConductance N.toConductance = 12 ∧
      ((conductanceKernel N.toConductance).meanReturnTime 0).toReal = 4 := by
  have hconn : fin3WeightedNetwork.Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        change 0 < fin3WeightedConductance u v
        fin_cases u <;> fin_cases v <;> simp_all [fin3WeightedConductance]
  have hvc0 : vertexConductance fin3WeightedNetwork.toConductance 0 = 3 := by
    rw [vertexConductance_def, Fin.sum_univ_three]
    simp only [ElectricalNetwork.ResistorNetwork.coe_toConductance, fin3WeightedNetwork,
      fin3WeightedConductance]
    norm_num
  have htot : totalConductance fin3WeightedNetwork.toConductance = 12 := by
    rw [totalConductance_def, Fin.sum_univ_three]
    simp only [vertexConductance_def, Fin.sum_univ_three,
      ElectricalNetwork.ResistorNetwork.coe_toConductance, fin3WeightedNetwork,
      fin3WeightedConductance]
    norm_num
  refine ⟨fin3WeightedNetwork, hconn, rfl, rfl, rfl, hvc0, htot, ?_⟩
  rw [meanReturnTime_resistorNetwork_toReal hconn 0, htot, hvc0]
  norm_num

private noncomputable def fin4DisconnectedConductance : Fin 4 → Fin 4 → ℝ≥0
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 0

private lemma isConductanceNetwork_fin4DisconnectedConductance :
    IsConductanceNetwork fin4DisconnectedConductance := by
  rw [isConductanceNetwork_iff]
  intro x y
  fin_cases x <;> fin_cases y <;> rfl

private lemma vertexConductance_fin4DisconnectedConductance (x : Fin 4) :
    vertexConductance fin4DisconnectedConductance x = 1 := by
  rw [vertexConductance_def, Fin.sum_univ_four]
  fin_cases x <;> simp [fin4DisconnectedConductance]

private lemma totalConductance_fin4DisconnectedConductance :
    totalConductance fin4DisconnectedConductance = 4 := by
  rw [totalConductance_def, Fin.sum_univ_four]
  simp_rw [vertexConductance_fin4DisconnectedConductance]
  norm_num

/-- **Theorem 2 irreducibility counterexample (`main.tex:286, 297--302`)**:
On the connected simple graph `pathGraph 4` (`Fin 4`), assigning symmetric edge conductances
`c(0, 1) = c(2, 3) = 1` and `c(1, 2) = 0` yields positive vertex conductance `C_x = 1` at every
vertex (`C = 4`), yet `E_0 T_0^+ = 2 ≠ 4 = C / C_0` because the positive-conductance subgraph is
reducible. -/
theorem exists_connected_graph_nonirreducible_conductance_counterexample :
    ∃ c : Fin 4 → Fin 4 → ℝ≥0,
      (pathGraph 4).Connected ∧
      IsConductanceNetwork c ∧
      (∀ x, c x x = 0) ∧
      (∀ x y, ¬ (pathGraph 4).Adj x y → c x y = 0) ∧
      (∀ x, 0 < vertexConductance c x) ∧
      ((conductanceKernel c).meanReturnTime 0).toReal = 2 ∧
      totalConductance c / vertexConductance c 0 = 4 ∧
      ((conductanceKernel c).meanReturnTime 0).toReal ≠
        totalConductance c / vertexConductance c 0 := by
  refine ⟨fin4DisconnectedConductance, connected_pathGraph_add_one 3,
    isConductanceNetwork_fin4DisconnectedConductance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; fin_cases x <;> rfl
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [fin4DisconnectedConductance, pathGraph_adj]
  · intro x; rw [vertexConductance_fin4DisconnectedConductance]; norm_num
  · have hk0 : conductanceKernel fin4DisconnectedConductance 0 = Measure.dirac 1 := by
      have hpos : 0 < vertexConductance fin4DisconnectedConductance 0 := by
        rw [vertexConductance_fin4DisconnectedConductance]; norm_num
      ext s hs
      rw [conductanceKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
        Fin.sum_univ_four, Measure.dirac_apply' _ hs]
      simp [vertexConductance_fin4DisconnectedConductance, fin4DisconnectedConductance]
    have hk1 : conductanceKernel fin4DisconnectedConductance 1 = Measure.dirac 0 := by
      have hpos : 0 < vertexConductance fin4DisconnectedConductance 1 := by
        rw [vertexConductance_fin4DisconnectedConductance]; norm_num
      ext s hs
      rw [conductanceKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
        Fin.sum_univ_four, Measure.dirac_apply' _ hs]
      simp [vertexConductance_fin4DisconnectedConductance, fin4DisconnectedConductance]
    have hhit10 : (conductanceKernel fin4DisconnectedConductance).meanHittingTime 1 0 = 1 := by
      rw [Kernel.meanHittingTime_def,
        (conductanceKernel fin4DisconnectedConductance).meanSetHittingTime_eq_one_add_lintegral
          (measurableSet_singleton 0) (by decide),
        hk1, lintegral_dirac' _
          ((conductanceKernel fin4DisconnectedConductance).measurable_meanSetHittingTime
            (measurableSet_singleton 0)),
        (conductanceKernel fin4DisconnectedConductance).meanSetHittingTime_eq_zero_of_mem
          (measurableSet_singleton 0) (Set.mem_singleton 0),
        add_zero]
    have hret0 : (conductanceKernel fin4DisconnectedConductance).meanReturnTime 0 = 2 := by
      rw [Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime, hk0,
        lintegral_dirac' _
          ((conductanceKernel fin4DisconnectedConductance).measurable_meanHittingTime_left 0),
        hhit10]
      norm_num
    rw [hret0]
    norm_num
  · rw [totalConductance_fin4DisconnectedConductance,
      vertexConductance_fin4DisconnectedConductance]
    norm_num
  · intro h
    have hk0 : conductanceKernel fin4DisconnectedConductance 0 = Measure.dirac 1 := by
      have hpos : 0 < vertexConductance fin4DisconnectedConductance 0 := by
        rw [vertexConductance_fin4DisconnectedConductance]; norm_num
      ext s hs
      rw [conductanceKernel_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos.ne',
        Fin.sum_univ_four, Measure.dirac_apply' _ hs]
      simp [vertexConductance_fin4DisconnectedConductance, fin4DisconnectedConductance]
    have hk1 : conductanceKernel fin4DisconnectedConductance 1 = Measure.dirac 0 := by
      have hpos : 0 < vertexConductance fin4DisconnectedConductance 1 := by
        rw [vertexConductance_fin4DisconnectedConductance]; norm_num
      ext s hs
      rw [conductanceKernel_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos.ne',
        Fin.sum_univ_four, Measure.dirac_apply' _ hs]
      simp [vertexConductance_fin4DisconnectedConductance, fin4DisconnectedConductance]
    have hhit10 : (conductanceKernel fin4DisconnectedConductance).meanHittingTime 1 0 = 1 := by
      rw [Kernel.meanHittingTime_def,
        (conductanceKernel fin4DisconnectedConductance).meanSetHittingTime_eq_one_add_lintegral
          (measurableSet_singleton 0) (by decide),
        hk1, lintegral_dirac' _
          ((conductanceKernel fin4DisconnectedConductance).measurable_meanSetHittingTime
            (measurableSet_singleton 0)),
        (conductanceKernel fin4DisconnectedConductance).meanSetHittingTime_eq_zero_of_mem
          (measurableSet_singleton 0) (Set.mem_singleton 0),
        add_zero]
    have hret0 : (conductanceKernel fin4DisconnectedConductance).meanReturnTime 0 = 2 := by
      rw [Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime, hk0,
        lintegral_dirac' _
          ((conductanceKernel fin4DisconnectedConductance).measurable_meanHittingTime_left 0),
        hhit10]
      norm_num
    rw [hret0, totalConductance_fin4DisconnectedConductance,
      vertexConductance_fin4DisconnectedConductance] at h
    norm_num at h

end Witnesses

end Papers.arxiv_2104_09706

end
