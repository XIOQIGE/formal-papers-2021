/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.WeakMixing

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sharpness Counterexamples for Lemmas 3.5(ii), 3.7, and 3.8

Compiling counterexamples showing why the literal statements of Lemmas 3.5(ii), 3.7, and 3.8 in
John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 397–442) require additional
`L²`-product / `L^∞` and ergodicity hypotheses:

- `exists_mem_weakMixing_not_memLp_two_mul` (Lemma 3.5(ii)): an ergodic two-sided Bernoulli shift
  with an unbounded `f ∈ 𝒲ℳ ⊆ L²(μ)` whose pointwise square `f * T₀ f` does not lie in `L²(μ)`, so
  `P_ℐ(f * T₀ f)` is not defined on `L²(μ)`.
- `exists_ap_wm_not_memLp_two_mul` (Lemma 3.7): a fibered Bernoulli system with `f₀ ∈ ℐ ⊆ 𝒜𝒫` and
  `f₁ ∈ 𝒲ℳ` whose pointwise product `f₀ * f₁` does not lie in `L²(μ)`.
- `exists_nonErgodic_bounded_rothReduce_ne_zero` (Lemma 3.8, non-ergodic): the measure-preserving
  skew shift `n +ᵥ (x, y) = (x, y + n • x)` on `𝕋² = (ℝ / ℤ)²` with `a = 1`, `b = 2` (so both `bℤ`
  and `(b - a)ℤ` have finite index in `ℤ`) and bounded continuous `p(x, y) = e(-2y)`,
  `q(x, y) = e(y) ∈ 𝒲ℳ`, for which `T_{a g} p * T_{b g} q = e(-y)` is independent of `g` and has
  constant `L²`-norm `1` along every Følner sequence `F`.
- `exists_ergodic_unbounded_rothReduce_not_memLp_two` (Lemma 3.8, ergodic unbounded `L²`): on the
  ergodic Bernoulli shift from `exists_mem_weakMixing_not_memLp_two_mul`, with `a = 1`, `b = 2`,
  and `p = q = f ∈ 𝒲ℳ`, the `g = 0` summand `T_0 p * T_0 q` does not lie in `L²(μ)`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise symmDiff
  Topology

namespace Papers.arxiv_2108_01302.WeakMixingCounterexamples

/-! ### 1. Shared Orthogonality and Finite-Index Helpers -/

section SharedHelpers

private lemma mem_weakMixingSubspace_of_pairwise_orthogonal_shifts {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [AddAction ℤ X] [MeasurableConstVAdd ℤ X]
    [VAddInvariantMeasure ℤ X μ] {f : Lp ℂ 2 μ}
    (horth : ∀ m n : ℕ, m ≠ n →
      ⟪koopmanUnitary ℤ X μ (Multiplicative.ofAdd (m : ℤ)) f,
        koopmanUnitary ℤ X μ (Multiplicative.ofAdd (n : ℤ)) f⟫_ℂ = 0) :
    f ∈ weakMixingSubspace ℤ X μ := by
  by_cases hf : f = 0
  · rw [hf]; exact (weakMixingSubspace ℤ X μ).zero_mem
  have hfn : (0 : ℝ) < ‖f‖ := norm_pos_iff.mpr hf
  let e (n : ℕ) : Lp ℂ 2 μ :=
    ((‖f‖ : ℂ)⁻¹) • koopmanUnitary ℤ X μ (Multiplicative.ofAdd (n : ℤ)) f
  have he : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun m n ↦ by
    dsimp only [e]
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    split_ifs with hmn
    · subst hmn
      rw [(koopmanUnitary ℤ X μ (Multiplicative.ofAdd (m : ℤ))).inner_map_map,
        inner_self_eq_norm_sq_to_K]
      have hne : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfn.ne'
      field_simp [hne]
      rfl
    · rw [horth m n hmn, mul_zero, mul_zero]
  rw [mem_weakMixingSubspace_iff_forall_inner_eq_zero]
  intro χ φ hφ
  have hnorm (n : ℕ) : ‖⟪e n, φ⟫_ℂ‖ = ‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖ := by
    dsimp only [e]
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    congr 1
    have hiso := (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (-(n : ℤ)))).inner_map_map
      (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (n : ℤ)) f) φ
    rw [koopmanUnitary_neg_cancel, isActionEigenfunction_iff.mp hφ (-(n : ℤ)),
      inner_smul_right] at hiso
    have heq := congrArg norm hiso.symm
    rwa [norm_mul, Circle.norm_coe, one_mul] at heq
  have hc0 : (‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < (‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (‖φ‖ ^ 2 / (‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖) ^ 2)
    have hsum := he.sum_inner_products_le (s := Finset.range N) (x := φ)
    simp_rw [hnorm] at hsum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hgt : ‖φ‖ ^ 2 < (N : ℝ) * (‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖) ^ 2 :=
      (div_lt_iff₀ hpos).mp hN
    linarith
  have hmul0 : ‖f‖⁻¹ * ‖⟪f, φ⟫_ℂ‖ = 0 := sq_eq_zero_iff.mp hc0
  have hnorm0 : ‖⟪f, φ⟫_ℂ‖ = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hfn.ne')
  have hinner0 : ⟪f, φ⟫_ℂ = 0 := norm_eq_zero.mp hnorm0
  rw [← inner_conj_symm, hinner0, map_zero]

private lemma finiteIndex_range_zsmul_one :
    (zsmulAddGroupHom (1 : ℤ) : ℤ →+ ℤ).range.FiniteIndex := by
  let H : AddSubgroup ℤ := (zsmulAddGroupHom (1 : ℤ) : ℤ →+ ℤ).range
  have hsurj : Function.Surjective (fun _ : Unit ↦ (0 : ℤ ⧸ H)) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨(), ?_⟩
      change QuotientAddGroup.mk (0 : ℤ) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      exact ⟨x, by simp⟩
  have _ : Finite (ℤ ⧸ H) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma finiteIndex_range_zsmul_two :
    (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ).range.FiniteIndex := by
  let H : AddSubgroup ℤ := (zsmulAddGroupHom (2 : ℤ) : ℤ →+ ℤ).range
  have hsurj : Function.Surjective
      (fun b : Bool ↦ QuotientAddGroup.mk (s := H) (if b then (1 : ℤ) else 0)) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨false, ?_⟩
        change QuotientAddGroup.mk (0 : ℤ) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq]
        refine ⟨k, ?_⟩
        change (2 : ℤ) • k = -0 + x
        rw [zsmul_eq_mul, hk]; norm_num; omega
      · refine ⟨true, ?_⟩
        change QuotientAddGroup.mk (1 : ℤ) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq]
        refine ⟨k, ?_⟩
        change (2 : ℤ) • k = -1 + x
        rw [zsmul_eq_mul, hk]; norm_num
  have _ : Finite (ℤ ⧸ H) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

end SharedHelpers

/-! ### 2. Two-Sided Bernoulli Shift Carrier and Ergodicity -/

section BernoulliShift

private structure ShiftSpace (α : Type*) where
  seq : ℤ → α

private instance instMeasurableSpaceShiftSpace (α : Type*) [MeasurableSpace α] :
    MeasurableSpace (ShiftSpace α) :=
  MeasurableSpace.comap ShiftSpace.seq inferInstance

private def shiftEquiv (α : Type*) [MeasurableSpace α] : ShiftSpace α ≃ᵐ (ℤ → α) where
  toFun := ShiftSpace.seq
  invFun := ShiftSpace.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr <| by
    change MeasurableSpace.comap ShiftSpace.mk
      (MeasurableSpace.comap ShiftSpace.seq MeasurableSpace.pi) ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id MeasurableSpace.pi ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_id]

private instance instAddActionShiftSpace (α : Type*) : AddAction ℤ (ShiftSpace α) where
  vadd g x := ⟨fun i ↦ x.seq (i + g)⟩
  zero_vadd := fun ⟨s⟩ ↦ congrArg ShiftSpace.mk (funext fun i ↦ by simp)
  add_vadd := fun g₁ g₂ ⟨s⟩ ↦ congrArg ShiftSpace.mk (funext fun i ↦ by
    change s (i + (g₁ + g₂)) = s ((i + g₁) + g₂)
    rw [add_assoc])

private instance instMeasurableConstVAddShiftSpace (α : Type*) [MeasurableSpace α] :
    MeasurableConstVAdd ℤ (ShiftSpace α) where
  measurable_const_vadd g := by
    have hpi : Measurable (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + g)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i + g)
    exact (shiftEquiv α).symm.measurable.comp (hpi.comp (shiftEquiv α).measurable)

private noncomputable def shiftMeasure {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    Measure (ShiftSpace α) :=
  Measure.map (shiftEquiv α).symm (Measure.infinitePi (fun _ : ℤ ↦ ν))

private instance instIsProbabilityMeasureShiftMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] : IsProbabilityMeasure (shiftMeasure ν) :=
  ⟨by simp [shiftMeasure, Measure.map_apply (shiftEquiv α).symm.measurable MeasurableSet.univ]⟩

private lemma measurePreserving_shiftPi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (g : ℤ) :
    MeasurePreserving (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + g))
      (Measure.infinitePi (fun _ : ℤ ↦ ν)) (Measure.infinitePi (fun _ : ℤ ↦ ν)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight (-g)
  have hfun : (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + g)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e : (ℤ → α) → (ℤ → α)) := by
    funext ω i
    have hi : i = e (i + g) := by simp [e]
    conv_rhs => rw [MeasurableEquiv.coe_piCongrLeft, hi, Equiv.piCongrLeft_apply_apply]
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i + g), ?_⟩
  rw [hfun]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ ↦ ν) e

private instance instVAddInvariantMeasureShiftSpace {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    VAddInvariantMeasure ℤ (ShiftSpace α) (shiftMeasure ν) := by
  let e := shiftEquiv α
  let μ_pi : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have mp_symm : MeasurePreserving e.symm μ_pi (shiftMeasure ν) := ⟨e.symm.measurable, rfl⟩
  have mp_e : MeasurePreserving e (shiftMeasure ν) μ_pi :=
    ⟨e.measurable, by
      rw [shiftMeasure, Measure.map_map e.measurable e.symm.measurable]
      change Measure.map id μ_pi = μ_pi
      exact Measure.map_id⟩
  refine ⟨fun g s hs ↦ ?_⟩
  have heq : (g +ᵥ · : ShiftSpace α → ShiftSpace α) =
      e.symm ∘ (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + g)) ∘ e := funext fun ⟨_⟩ ↦ rfl
  rw [heq]
  exact (mp_symm.comp ((measurePreserving_shiftPi ν g).comp mp_e)).measure_preimage
    hs.nullMeasurableSet

private lemma exists_cylinder_symmDiff_lt {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {A : Set (ℤ → α)} (hA : MeasurableSet A) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C ∈ measurableCylinders (fun _ : ℤ ↦ α),
      Measure.infinitePi (fun _ : ℤ ↦ ν) (A ∆ C) < ε := by
  let μ_pi : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ ↦ ν)
  refine MeasurableSpace.induction_on_inter (s := measurableCylinders (fun _ : ℤ ↦ α))
    (C := fun A _ ↦ ∀ ε : ℝ≥0∞, 0 < ε → ∃ C ∈ measurableCylinders (fun _ : ℤ ↦ α),
      μ_pi (A ∆ C) < ε)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ A hA
  · intro ε hε
    exact ⟨∅, empty_mem_measurableCylinders _, by simpa using hε⟩
  · intro C hC ε hε
    exact ⟨C, hC, by simpa using hε⟩
  · intro s _ ih ε hε
    obtain ⟨C, hC, hlt⟩ := ih ε hε
    refine ⟨Cᶜ, compl_mem_measurableCylinders hC, ?_⟩
    have hsc : sᶜ ∆ Cᶜ = s ∆ C := by ext x; simp [Set.mem_symmDiff]
    rwa [hsc]
  · intro f hdisj hf_meas ih ε hε
    let δ : ℝ≥0∞ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let tail (N : ℕ) : Set (ℤ → α) := ⋃ k : ℕ, ⋃ (_ : N ≤ k), f k
    have htail_anti : Antitone tail := fun m n hmn ω hω ↦ by
      rcases mem_iUnion.mp hω with ⟨k, hk⟩
      rcases mem_iUnion.mp hk with ⟨hnk, hfk⟩
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hnk, hfk⟩⟩
    have htail_meas (N : ℕ) : NullMeasurableSet (tail N) μ_pi :=
      (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hf_meas k).nullMeasurableSet
    have htail_inter : (⋂ N : ℕ, tail N) = ∅ := by
      ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases h0 : ω ∈ tail 0
      · rcases mem_iUnion.mp h0 with ⟨k, hk⟩
        rcases mem_iUnion.mp hk with ⟨_, hfk⟩
        refine ⟨k + 1, fun h1 ↦ ?_⟩
        rcases mem_iUnion.mp h1 with ⟨j, hj⟩
        rcases mem_iUnion.mp hj with ⟨hkj, hfj⟩
        exact Set.disjoint_left.mp (hdisj (by omega : k ≠ j)) hfk hfj
      · exact ⟨0, h0⟩
    have htail_tend : Tendsto (fun N ↦ μ_pi (tail N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop htail_meas htail_anti ⟨0, measure_ne_top μ_pi _⟩
      rwa [htail_inter, measure_empty] at h
    have hδ2_pos : 0 < δ / 2 := ENNReal.div_pos hδ_pos.ne' (by simp)
    have hδ2_top : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδ_top (by simp)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (htail_tend.eventually (Iio_mem_nhds hδ2_pos))
    have htail_lt : μ_pi (tail N) < δ / 2 := hN N le_rfl
    have hstep_pos : 0 < δ / (2 * ((N + 1 : ℕ) : ℝ≥0∞)) :=
      ENNReal.div_pos hδ_pos.ne' (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))
    choose C hC_mem hC_lt using fun k : Fin N ↦ ih k (δ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) hstep_pos
    let C_fin : Set (ℤ → α) := ⋃ k : Fin N, C k
    have hC_fin_mem : C_fin ∈ measurableCylinders (fun _ : ℤ ↦ α) := by
      have hfin : ∀ s : Finset (Fin N),
          (⋃ k ∈ s, C k) ∈ measurableCylinders (fun _ : ℤ ↦ α) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using empty_mem_measurableCylinders (fun _ : ℤ ↦ α)
        | insert a s _ ihs =>
          rw [Finset.set_biUnion_insert]
          exact union_mem_measurableCylinders (hC_mem a) ihs
      have heq : C_fin = ⋃ k ∈ (Finset.univ : Finset (Fin N)), C k := by ext ω; simp [C_fin]
      rw [heq]; exact hfin Finset.univ
    refine ⟨C_fin, hC_fin_mem, ?_⟩
    have hsub : (⋃ k : ℕ, f k) ∆ C_fin ⊆ tail N ∪ ⋃ k : Fin N, (f k ∆ C k) := by
      intro ω hω
      rcases hω with ⟨hmem, hnot⟩ | ⟨hmem, hnot⟩
      · rcases mem_iUnion.mp hmem with ⟨k, hfk⟩
        by_cases hk : N ≤ k
        · exact Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hfk⟩⟩)
        · refine Or.inr (mem_iUnion.mpr ⟨⟨k, Nat.lt_of_not_le hk⟩, Or.inl ⟨hfk, fun hck ↦ ?_⟩⟩)
          exact hnot (mem_iUnion.mpr ⟨⟨k, Nat.lt_of_not_le hk⟩, hck⟩)
      · rcases mem_iUnion.mp hmem with ⟨k, hck⟩
        exact Or.inr (mem_iUnion.mpr ⟨k, Or.inr ⟨hck, fun hfk ↦ hnot (mem_iUnion.mpr ⟨k.1, hfk⟩)⟩⟩)
    have hsum_le : μ_pi (⋃ k : Fin N, (f k ∆ C k)) ≤ δ / 2 := by
      calc μ_pi (⋃ k : Fin N, (f k ∆ C k))
          ≤ ∑ k : Fin N, μ_pi (f k ∆ C k) := measure_iUnion_fintype_le μ_pi _
        _ ≤ ∑ _k : Fin N, (δ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) :=
            Finset.sum_le_sum fun k _ ↦ (hC_lt k).le
        _ = (N : ℝ≥0∞) * (δ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) := by simp
        _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) * (δ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) bot_le
        _ = δ / 2 := by
            rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
              ← mul_assoc, mul_comm ((N + 1 : ℕ) : ℝ≥0∞) δ, mul_assoc,
              mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc ((N + 1 : ℕ) : ℝ≥0∞),
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
                (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]
    calc μ_pi ((⋃ k : ℕ, f k) ∆ C_fin)
        ≤ μ_pi (tail N) + μ_pi (⋃ k : Fin N, (f k ∆ C k)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < δ / 2 + δ / 2 :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hδ2_top hsum_le) htail_lt hsum_le
      _ = δ := ENNReal.add_halves δ
      _ ≤ ε := min_le_left ε 1

private lemma exists_shift_disjoint_cylinder {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {C : Set (ℤ → α)} (hC : C ∈ measurableCylinders (fun _ : ℤ ↦ α)) :
    ∃ n : ℤ,
      Measure.infinitePi (fun _ : ℤ ↦ ν) (C ∩ (fun ω i ↦ ω (i + n)) ⁻¹' C) =
        Measure.infinitePi (fun _ : ℤ ↦ ν) C * Measure.infinitePi (fun _ : ℤ ↦ ν) C := by
  let μ_pi : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ ↦ ν)
  rcases (mem_measurableCylinders C).mp hC with ⟨I, S, hS, rfl⟩
  let M : ℕ := I.sup Int.natAbs
  let n : ℤ := 2 * (M : ℤ) + 1
  refine ⟨n, ?_⟩
  let T : Set ℤ := (fun i : ℤ ↦ i + n) '' (I : Set ℤ)
  have hdisj : Disjoint (I : Set ℤ) T := by
    rw [Set.disjoint_left]
    rintro (x : ℤ) hx ⟨(y : ℤ), hy, rfl⟩
    have hxM : Int.natAbs (y + n) ≤ M := Finset.le_sup (f := Int.natAbs) (by simpa using hx)
    have hyM : Int.natAbs y ≤ M := Finset.le_sup (f := Int.natAbs) (by simpa using hy)
    omega
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ ν) hdisj
  let π₁ : (↥(I : Set ℤ) → α) → (I → α) := fun f i ↦ f ⟨i.1, i.2⟩
  let π₂ : (↥T → α) → (I → α) := fun f i ↦ f ⟨i.1 + n, i.1, i.2, rfl⟩
  have hπ₁ : Measurable π₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hC1 : cylinder I S = (fun x : ℤ → α ↦ (I : Set ℤ).domRestrict x) ⁻¹' (π₁ ⁻¹' S) := by
    ext ω; rfl
  have hC2 : (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + n)) ⁻¹' cylinder I S =
      (fun x : ℤ → α ↦ T.domRestrict x) ⁻¹' (π₂ ⁻¹' S) := by
    ext ω; rfl
  have hprod := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    (π₁ ⁻¹' S) (π₂ ⁻¹' S) (hπ₁ hS) (hπ₂ hS)
  rw [← hC1, ← hC2] at hprod
  rw [hprod, (measurePreserving_shiftPi ν n).measure_preimage
    (MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders I S hS)).nullMeasurableSet]

private lemma ergodicVAdd_shiftSpace {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : ErgodicVAdd ℤ (ShiftSpace α) (shiftMeasure ν) := by
  let e := shiftEquiv α
  let μ_pi : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have mp_symm : MeasurePreserving e.symm μ_pi (shiftMeasure ν) := ⟨e.symm.measurable, rfl⟩
  refine ⟨fun {s} hs hinv ↦ ?_⟩
  let A : Set (ℤ → α) := e.symm ⁻¹' s
  have hA_meas : MeasurableSet A := e.symm.measurable hs
  have hA_inv (g : ℤ) : (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + g)) ⁻¹' A =ᵐ[μ_pi] A :=
    mp_symm.quasiMeasurePreserving.ae (hinv g)
  have hsq : μ_pi.real A = μ_pi.real A * μ_pi.real A := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨C, hC, hAC_lt⟩ := exists_cylinder_symmDiff_lt ν hA_meas _ hδ_pos
    have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    obtain ⟨n, hn⟩ := exists_shift_disjoint_cylinder ν hC
    let B : Set (ℤ → α) := (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + n)) ⁻¹' A
    let D : Set (ℤ → α) := (fun ω : ℤ → α ↦ fun i : ℤ ↦ ω (i + n)) ⁻¹' C
    have hμA_eq : μ_pi (A ∩ B) = μ_pi A := by
      have h1 : A ∩ B =ᵐ[μ_pi] A := by
        filter_upwards [hA_inv n] with ω hω
        exact ⟨And.left, fun h ↦ ⟨h, hω.mpr h⟩⟩
      exact measure_congr h1
    have hBD : μ_pi (B ∆ D) = μ_pi (A ∆ C) :=
      (measurePreserving_shiftPi ν n).measure_preimage
        (hA_meas.symmDiff hC_meas).nullMeasurableSet
    have hreal_AC : μ_pi.real (A ∆ C) < ε / 4 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ε / 4)]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top μ_pi _) ENNReal.ofReal_ne_top).mpr hAC_lt
    have hdiff_inter : |μ_pi.real (A ∩ B) - μ_pi.real (C ∩ D)| ≤
        μ_pi.real (A ∆ C) + μ_pi.real (B ∆ D) := by
      have hsub : (A ∩ B) ∆ (C ∩ D) ⊆ (A ∆ C) ∪ (B ∆ D) := by
        intro ω hω
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
        tauto
      have hle : μ_pi ((A ∩ B) ∆ (C ∩ D)) ≤ μ_pi (A ∆ C) + μ_pi (B ∆ D) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have htri : |μ_pi.real (A ∩ B) - μ_pi.real (C ∩ D)| ≤ μ_pi.real ((A ∩ B) ∆ (C ∩ D)) := by
        rw [abs_le]; constructor
        · have h1 : C ∩ D ⊆ (A ∩ B) ∪ ((A ∩ B) ∆ (C ∩ D)) := fun ω hω ↦ by
            by_cases h : ω ∈ A ∩ B
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hω, h⟩)
          have hm := (measureReal_mono (μ := μ_pi) h1).trans (measureReal_union_le (μ := μ_pi) _ _)
          linarith
        · have h1 : A ∩ B ⊆ (C ∩ D) ∪ ((A ∩ B) ∆ (C ∩ D)) := fun ω hω ↦ by
            by_cases h : ω ∈ C ∩ D
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨hω, h⟩)
          have hm := (measureReal_mono (μ := μ_pi) h1).trans (measureReal_union_le (μ := μ_pi) _ _)
          linarith
      refine htri.trans ?_
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add
        (measure_ne_top μ_pi _) (measure_ne_top μ_pi _)]
      exact (ENNReal.toReal_le_toReal (measure_ne_top μ_pi _)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ_pi _, measure_ne_top μ_pi _⟩)).mpr hle
    have hdiff_AC : |μ_pi.real A - μ_pi.real C| ≤ μ_pi.real (A ∆ C) := by
      rw [abs_le]; constructor
      · have h1 : C ⊆ A ∪ (A ∆ C) := fun ω hω ↦ by
            by_cases h : ω ∈ A
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hω, h⟩)
        have hm := (measureReal_mono (μ := μ_pi) h1).trans (measureReal_union_le (μ := μ_pi) _ _)
        linarith
      · have h1 : A ⊆ C ∪ (A ∆ C) := fun ω hω ↦ by
            by_cases h : ω ∈ C
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨hω, h⟩)
        have hm := (measureReal_mono (μ := μ_pi) h1).trans (measureReal_union_le (μ := μ_pi) _ _)
        linarith
    have hA_le1 : μ_pi.real A ≤ 1 := by simp
    have hC_le1 : μ_pi.real C ≤ 1 := by simp
    have hdiff_sq : |μ_pi.real C * μ_pi.real C - μ_pi.real A * μ_pi.real A| ≤
        2 * μ_pi.real (A ∆ C) := by
      have hfac : μ_pi.real C * μ_pi.real C - μ_pi.real A * μ_pi.real A =
          (μ_pi.real C - μ_pi.real A) * (μ_pi.real C + μ_pi.real A) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      have hpos_sum : 0 ≤ μ_pi.real C + μ_pi.real A :=
        add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [abs_of_nonneg hpos_sum]
      calc |μ_pi.real A - μ_pi.real C| * (μ_pi.real C + μ_pi.real A)
          ≤ μ_pi.real (A ∆ C) * (1 + 1) :=
            mul_le_mul hdiff_AC (add_le_add hC_le1 hA_le1) hpos_sum ENNReal.toReal_nonneg
        _ = 2 * μ_pi.real (A ∆ C) := by ring
    have hAB_real : μ_pi.real (A ∩ B) = μ_pi.real A := by simp [Measure.real, hμA_eq]
    have hCD_real : μ_pi.real (C ∩ D) = μ_pi.real C * μ_pi.real C := by
      dsimp only [D, Measure.real]
      rw [hn, ENNReal.toReal_mul]
    have hBD_real : μ_pi.real (B ∆ D) = μ_pi.real (A ∆ C) := by simp [Measure.real, hBD]
    rw [Real.dist_eq]
    calc |μ_pi.real A - μ_pi.real A * μ_pi.real A|
        = |(μ_pi.real (A ∩ B) - μ_pi.real (C ∩ D)) +
            (μ_pi.real C * μ_pi.real C - μ_pi.real A * μ_pi.real A)| := by
          rw [hAB_real, hCD_real]; ring_nf
      _ ≤ |μ_pi.real (A ∩ B) - μ_pi.real (C ∩ D)| +
            |μ_pi.real C * μ_pi.real C - μ_pi.real A * μ_pi.real A| := abs_add_le _ _
      _ ≤ (μ_pi.real (A ∆ C) + μ_pi.real (B ∆ D)) + 2 * μ_pi.real (A ∆ C) :=
          add_le_add hdiff_inter hdiff_sq
      _ = 4 * μ_pi.real (A ∆ C) := by rw [hBD_real]; ring
      _ ≤ ε := by linarith
  have h01 : μ_pi.real A = 0 ∨ μ_pi.real A = 1 := by
    have hmul : μ_pi.real A * (1 - μ_pi.real A) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hms : shiftMeasure ν s = μ_pi A := (mp_symm.measure_preimage hs.nullMeasurableSet).symm
  rw [eventuallyEmptyOrUniv_iff]
  rcases h01 with h0 | h1
  · have hμ0 : shiftMeasure ν s = 0 := by
      rw [hms]
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ_pi A)
    exact Or.inr (mem_ae_iff.mpr (by simpa [Set.compl_def] using hμ0))
  · have hμ1 : shiftMeasure ν s = 1 := by
      rw [hms]
      have hne : μ_pi A ≠ ⊤ := measure_ne_top μ_pi A
      exact (ENNReal.toReal_eq_toReal_iff' hne ENNReal.one_ne_top).mp
        (by simpa [Measure.real] using h1)
    have hc0 : shiftMeasure ν sᶜ = 0 := by
      rw [measure_compl hs (measure_ne_top _ _), measure_univ, hμ1, tsub_self]
    exact Or.inl (mem_ae_iff.mpr hc0)

end BernoulliShift

/-! ### 3. Unbounded `L² \ L⁴` Law on `Bool × ℕ` (Ergodic Counterexamples) -/

section UnboundedErgodicShift

private noncomputable def stepWeight (p : Bool × ℕ) : ℝ≥0∞ :=
  ((7 / 16 : ℝ≥0) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) ^ p.2

private noncomputable def stepMeasure : Measure (Bool × ℕ) :=
  Measure.sum fun p : Bool × ℕ ↦ stepWeight p • Measure.dirac p

private instance instIsProbabilityMeasureStepMeasure : IsProbabilityMeasure stepMeasure := by
  refine ⟨?_⟩
  rw [stepMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, stepWeight]
  rw [tsum_prod', tsum_bool]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by
    have hnn : (1 : ℝ≥0) - (1 / 8 : ℝ≥0) = (7 / 8 : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn]
  rw [hsub, ← ENNReal.coe_inv (by norm_num : (7 / 8 : ℝ≥0) ≠ 0), ← ENNReal.coe_mul,
    ← ENNReal.coe_add]
  norm_num

private def stepFn (p : Bool × ℕ) : ℂ :=
  (if p.1 then (1 : ℂ) else (-1 : ℂ)) * ((2 : ℂ) ^ p.2)

private lemma norm_stepFn (p : Bool × ℕ) : ‖stepFn p‖ = (2 : ℝ) ^ p.2 := by
  dsimp only [stepFn]
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  cases p.1 <;> simp

private lemma enorm_stepFn (p : Bool × ℕ) : ‖stepFn p‖ₑ = ((2 : ℝ≥0) : ℝ≥0∞) ^ p.2 := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  congr 1
  ext
  simpa using norm_stepFn p

private lemma memLp_two_stepFn : MemLp stepFn 2 stepMeasure := by
  have hmeas : AEStronglyMeasurable stepFn stepMeasure :=
    (measurable_of_countable stepFn).aestronglyMeasurable
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ p, ‖stepFn p‖ₑ ^ (2 : ℝ) ∂stepMeasure < ⊤ := by
    rw [stepMeasure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, enorm_stepFn, stepWeight, smul_eq_mul]
    rw [tsum_prod', tsum_bool]
    have hterm (k : ℕ) :
        ((7 / 16 : ℝ≥0) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) ^ k *
            (((2 : ℝ≥0) : ℝ≥0∞) ^ k) ^ (2 : ℝ) =
          ((7 / 16 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k := by
      have hpow : (((2 : ℝ≥0) : ℝ≥0∞) ^ k) ^ (2 : ℝ) = ((4 : ℝ≥0) : ℝ≥0∞) ^ k := by
        rw [← ENNReal.coe_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.coe_pow, ← pow_mul, mul_comm, pow_mul]
        congr 1; norm_num
      rw [hpow, mul_assoc, ← mul_pow, ← ENNReal.coe_mul]
      norm_num
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      have hnn : (1 : ℝ≥0) - (1 / 2 : ℝ≥0) = (1 / 2 : ℝ≥0) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
        norm_num
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn]
    rw [hsub]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.inv_lt_top.mpr (by simp)), ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.inv_lt_top.mpr (by simp))⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlint.ne

private lemma not_memLp_two_stepFn_mul_self :
    ¬ MemLp (fun p ↦ stepFn p * stepFn p) 2 stepMeasure := by
  intro hmem
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofNat] at hlt
  have hge (N : ℕ) :
      ((7 / 16 : ℝ≥0) : ℝ≥0∞) * ((2 : ℝ≥0) : ℝ≥0∞) ^ N ≤
        ∫⁻ p, ‖stepFn p * stepFn p‖ₑ ^ (2 : ℝ) ∂stepMeasure := by
    rw [stepMeasure, lintegral_sum_measure]
    refine le_trans ?_ (le_tsum (f := fun p : Bool × ℕ ↦
      ∫⁻ x, ‖stepFn x * stepFn x‖ₑ ^ (2 : ℝ) ∂(stepWeight p • Measure.dirac p)) (true, N))
    simp only [lintegral_smul_measure, lintegral_dirac, eNorm_mul, enorm_stepFn, stepWeight,
      smul_eq_mul]
    have hpow : (((2 : ℝ≥0) : ℝ≥0∞) ^ N * ((2 : ℝ≥0) : ℝ≥0∞) ^ N) ^ (2 : ℝ) =
        ((16 : ℝ≥0) : ℝ≥0∞) ^ N := by
      rw [← mul_pow, ← ENNReal.coe_mul, ← ENNReal.coe_pow,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.coe_pow,
        ← pow_mul, mul_comm N 2, pow_mul]
      congr 1; norm_num
    rw [hpow, mul_assoc, ← mul_pow, ← ENNReal.coe_mul]
    norm_num
  set L : ℝ≥0∞ := ∫⁻ p, ‖stepFn p * stepFn p‖ₑ ^ (2 : ℝ) ∂stepMeasure
  obtain ⟨N, hN⟩ := exists_nat_gt (L.toReal * 16 / 7)
  have hle : ((7 / 16 : ℝ≥0) : ℝ≥0∞) * ((2 : ℝ≥0) : ℝ≥0∞) ^ N ≤ L := hge N
  have hreal : (7 / 16 : ℝ) * (2 : ℝ) ^ N ≤ L.toReal := by
    have h := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hlt.ne).mpr hle
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h
  have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  linarith

private lemma integral_stepFn_eq_zero : ∫ p, stepFn p ∂stepMeasure = 0 := by
  let flip : (Bool × ℕ) ≃ᵐ (Bool × ℕ) :=
    { toFun := fun p ↦ (!p.1, p.2)
      invFun := fun p ↦ (!p.1, p.2)
      left_inv := fun ⟨b, k⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨b, k⟩ ↦ by cases b <;> rfl
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hmp : MeasurePreserving flip stepMeasure stepMeasure := by
    refine ⟨flip.measurable, ?_⟩
    ext s _
    rw [Measure.map_apply flip.measurable (MeasurableSet.of_discrete (s := s)),
      stepMeasure, Measure.sum_apply _ (flip.measurable (MeasurableSet.of_discrete (s := s))),
      Measure.sum_apply _ (MeasurableSet.of_discrete (s := s))]
    refine (Equiv.tsum_eq flip.toEquiv _).symm.trans (tsum_congr fun ⟨b, k⟩ ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, stepWeight,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    congr 1
    change (⇑flip ⁻¹' s).indicator (1 : Bool × ℕ → ℝ≥0∞) (!b, k) =
      s.indicator (1 : Bool × ℕ → ℝ≥0∞) (b, k)
    by_cases h : (b, k) ∈ s
    · have h' : (!b, k) ∈ ⇑flip ⁻¹' s := by simpa [flip] using h
      simp [h, h']
    · have h' : (!b, k) ∉ ⇑flip ⁻¹' s := by simpa [flip] using h
      simp [h, h']
  have heq : ∫ p, stepFn p ∂stepMeasure = -∫ p, stepFn p ∂stepMeasure := by
    conv_lhs => rw [← hmp.integral_comp']
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ⟨b, k⟩ ↦ ?_)
    cases b <;> simp [stepFn, flip]
  have h2 : (2 : ℂ) * ∫ p, stepFn p ∂stepMeasure = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Counterexample for literal Lemma 3.5(ii)**: there exists an ergodic probability-preserving
`ℤ`-system `(X, μ)` and `f ∈ weakMixingSubspace ℤ X μ` whose pointwise product with `T_0 f` fails
to lie in `L²(μ)`, so `P_ℐ(f * T_0 f)` is not defined on `Lp ℂ 2 μ`. -/
theorem exists_mem_weakMixing_not_memLp_two_mul :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction ℤ X) (_ : MeasurableConstVAdd ℤ X) (_ : ErgodicVAdd ℤ X μ)
      (f : Lp ℂ 2 μ),
      f ∈ weakMixingSubspace ℤ X μ ∧
      ¬ MemLp (fun x ↦
        (f : X → ℂ) x *
          (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (0 : ℤ)) f : X → ℂ) x) 2 μ := by
  let X := ShiftSpace (Bool × ℕ)
  let μ : Measure X := shiftMeasure stepMeasure
  have _ : ErgodicVAdd ℤ X μ := ergodicVAdd_shiftSpace stepMeasure
  let eval0 : X → Bool × ℕ := fun x ↦ x.seq 0
  have heval0_meas : Measurable eval0 :=
    (measurable_pi_apply (0 : ℤ)).comp (shiftEquiv _).measurable
  have heval0_mp : MeasurePreserving eval0 μ stepMeasure := by
    refine ⟨heval0_meas, ?_⟩
    dsimp only [μ, shiftMeasure]
    rw [Measure.map_map heval0_meas (shiftEquiv _).symm.measurable]
    exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ stepMeasure) (0 : ℤ)
  have hf_mem : MemLp (fun x : X ↦ stepFn (eval0 x)) 2 μ :=
    memLp_two_stepFn.comp_measurePreserving heval0_mp
  let f : Lp ℂ 2 μ := hf_mem.toLp (fun x : X ↦ stepFn (eval0 x))
  have hf_wm : f ∈ weakMixingSubspace ℤ X μ := by
    refine mem_weakMixingSubspace_of_pairwise_orthogonal_shifts fun m n hmn ↦ ?_
    let emn : X → (Bool × ℕ) × (Bool × ℕ) := fun x ↦ (x.seq m, x.seq n)
    have hemn_meas : Measurable emn :=
      ((measurable_pi_apply (m : ℤ)).comp (shiftEquiv _).measurable).prodMk
        ((measurable_pi_apply (n : ℤ)).comp (shiftEquiv _).measurable)
    have hemn_map : μ.map emn = stepMeasure.prod stepMeasure := by
      dsimp only [μ, shiftMeasure]
      rw [Measure.map_map hemn_meas (shiftEquiv _).symm.measurable]
      exact Measure.infinitePi_map_eval_prod (P := fun _ : ℤ ↦ stepMeasure)
        (i := (m : ℤ)) (j := (n : ℤ)) (by exact_mod_cast hmn)
    have hinner : ⟪koopmanUnitary ℤ X μ (Multiplicative.ofAdd (m : ℤ)) f,
        koopmanUnitary ℤ X μ (Multiplicative.ofAdd (n : ℤ)) f⟫_ℂ =
        ∫ x, conj (stepFn (x.seq m)) * stepFn (x.seq n) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [koopmanUnitary_apply_coeFn μ (m : ℤ) f,
        koopmanUnitary_apply_coeFn μ (n : ℤ) f,
        (measurePreserving_vadd (m : ℤ) μ).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp,
        (measurePreserving_vadd (n : ℤ) μ).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp]
        with x h1 h2 h3 h4
      dsimp only [Function.comp_apply, eval0] at h3 h4
      have h3' : (f : X → ℂ) ((m : ℤ) +ᵥ x) = stepFn (x.seq m) := by
        change (f : X → ℂ) ((m : ℤ) +ᵥ x) = stepFn (x.seq (0 + m)) at h3
        simpa using h3
      have h4' : (f : X → ℂ) ((n : ℤ) +ᵥ x) = stepFn (x.seq n) := by
        change (f : X → ℂ) ((n : ℤ) +ᵥ x) = stepFn (x.seq (0 + n)) at h4
        simpa using h4
      rw [h1, h2, h3', h4', RCLike.inner_apply, mul_comm]
    rw [hinner]
    have hmap : ∫ x, conj (stepFn (x.seq m)) * stepFn (x.seq n) ∂μ =
        ∫ pq : (Bool × ℕ) × (Bool × ℕ), conj (stepFn pq.1) * stepFn pq.2 ∂(μ.map emn) := by
      symm
      exact integral_map (μ := μ) hemn_meas.aemeasurable
        (f := fun pq : (Bool × ℕ) × (Bool × ℕ) ↦ conj (stepFn pq.1) * stepFn pq.2)
        (measurable_of_countable _).aestronglyMeasurable
    rw [hmap, hemn_map, integral_prod_mul (f := fun p ↦ conj (stepFn p)) (g := stepFn),
      integral_stepFn_eq_zero, mul_zero]
  have hnot_mem : ¬ MemLp (fun x : X ↦
      (f : X → ℂ) x * (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (0 : ℤ)) f : X → ℂ) x) 2 μ := by
    intro h2
    have h0 : koopmanUnitary ℤ X μ (Multiplicative.ofAdd (0 : ℤ)) f = f := by simp
    have hae : (fun x : X ↦ (f : X → ℂ) x *
        (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (0 : ℤ)) f : X → ℂ) x) =ᵐ[μ]
        fun x : X ↦ stepFn (eval0 x) * stepFn (eval0 x) := by
      rw [h0]
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx]
    have hcomp : MemLp ((fun p ↦ stepFn p * stepFn p) ∘ eval0) 2 μ := h2.ae_eq hae
    have hstep : MemLp (fun p ↦ stepFn p * stepFn p) 2 stepMeasure := by
      rw [← heval0_mp.map_eq]
      exact (memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable
        heval0_mp.measurable.aemeasurable).mpr hcomp
    exact not_memLp_two_stepFn_mul_self hstep
  exact ⟨X, inferInstance, μ, inferInstance, inferInstance, inferInstance, inferInstance,
    f, hf_wm, hnot_mem⟩

/-- **Counterexample for literal Lemma 3.8 (ergodic unbounded `L²` case)**: even for an ergodic
probability-preserving `ℤ`-system `(X, μ)` and `a = 1`, `b = 2` (so `bℤ` and `(b - a)ℤ` have
finite index in `ℤ`), there exist `p, q ∈ Lp ℂ 2 μ` with `q ∈ weakMixingSubspace ℤ X μ` whose
`g = 0` summand `T_{a·0} p * T_{b·0} q` fails to lie in `L²(μ)`. -/
theorem exists_ergodic_unbounded_rothReduce_not_memLp_two :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction ℤ X) (_ : MeasurableConstVAdd ℤ X) (_ : ErgodicVAdd ℤ X μ)
      (a b : ℤ) (p q : Lp ℂ 2 μ),
      (zsmulAddGroupHom b : ℤ →+ ℤ).range.FiniteIndex ∧
      (zsmulAddGroupHom (b - a) : ℤ →+ ℤ).range.FiniteIndex ∧
      q ∈ weakMixingSubspace ℤ X μ ∧
      ¬ MemLp (fun x ↦
        (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (a • (0 : ℤ))) p : X → ℂ) x *
        (koopmanUnitary ℤ X μ (Multiplicative.ofAdd (b • (0 : ℤ))) q : X → ℂ) x) 2 μ := by
  obtain ⟨X, mX, μ, hprob, hact, hmeas, herg, f, hf_wm, hf_not⟩ :=
    exists_mem_weakMixing_not_memLp_two_mul
  refine ⟨X, mX, μ, hprob, hact, hmeas, herg, 1, 2, f, f,
    finiteIndex_range_zsmul_two, ?_, hf_wm, ?_⟩
  · simpa using finiteIndex_range_zsmul_one
  · simpa using hf_not

end UnboundedErgodicShift

/-! ### 4. Fibered Bernoulli Counterexample for Lemma 3.7 -/

section FiberedBernoulliCounterexample

private structure FiberedBernoulli where
  fiber : ℕ
  seq : ℤ → Bool

private instance instMeasurableSpaceFiberedBernoulli : MeasurableSpace FiberedBernoulli :=
  MeasurableSpace.comap (fun x : FiberedBernoulli ↦ (x.fiber, x.seq)) inferInstance

private def fiberedEquiv : FiberedBernoulli ≃ᵐ (ℕ × (ℤ → Bool)) where
  toFun := fun x ↦ (x.fiber, x.seq)
  invFun := fun p ↦ ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr <| by
    let m : MeasurableSpace (ℕ × (ℤ → Bool)) := inferInstance
    change MeasurableSpace.comap (fun p : ℕ × (ℤ → Bool) ↦ FiberedBernoulli.mk p.1 p.2)
      (MeasurableSpace.comap (fun x : FiberedBernoulli ↦ (x.fiber, x.seq)) m) ≤ m
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id m ≤ m
    rw [MeasurableSpace.comap_id]

private instance instAddActionFiberedBernoulli : AddAction ℤ FiberedBernoulli where
  vadd g x := ⟨x.fiber, fun i ↦ x.seq (i + g)⟩
  zero_vadd := fun ⟨k, ω⟩ ↦ congrArg (FiberedBernoulli.mk k) (funext fun i ↦ by simp)
  add_vadd := fun g₁ g₂ ⟨k, ω⟩ ↦
    congrArg (FiberedBernoulli.mk k) (funext fun i ↦ by
      change ω (i + (g₁ + g₂)) = ω ((i + g₁) + g₂)
      rw [add_assoc])

private instance instMeasurableConstVAddFiberedBernoulli :
    MeasurableConstVAdd ℤ FiberedBernoulli where
  measurable_const_vadd g := by
    have hprod : Measurable (fun p : ℕ × (ℤ → Bool) ↦ (p.1, fun i : ℤ ↦ p.2 (i + g))) :=
      measurable_fst.prodMk
        ((Measurable.of_eval fun i ↦ measurable_pi_apply (i + g)).comp measurable_snd)
    exact fiberedEquiv.symm.measurable.comp (hprod.comp fiberedEquiv.measurable)

private noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    (((7 / 8 : ℝ≥0) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) ^ k) • Measure.dirac k

private instance instIsProbabilityMeasureGeomMeasure : IsProbabilityMeasure geomMeasure := by
  refine ⟨?_⟩
  rw [geomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by
    have hnn : (1 : ℝ≥0) - (1 / 8 : ℝ≥0) = (7 / 8 : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn]
  rw [hsub, ← ENNReal.coe_inv (by norm_num : (7 / 8 : ℝ≥0) ≠ 0), ← ENNReal.coe_mul]
  norm_num

private noncomputable def fairBool : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairBool : IsProbabilityMeasure fairBool := by
  refine ⟨?_⟩
  rw [fairBool, add_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]
  norm_num

private noncomputable def fiberedMeasure : Measure FiberedBernoulli :=
  Measure.map fiberedEquiv.symm (geomMeasure.prod (Measure.infinitePi (fun _ : ℤ ↦ fairBool)))

private instance instIsProbabilityMeasureFiberedMeasure : IsProbabilityMeasure fiberedMeasure :=
  ⟨by simp [fiberedMeasure, Measure.map_apply fiberedEquiv.symm.measurable MeasurableSet.univ]⟩

private instance instVAddInvariantMeasureFiberedBernoulli :
    VAddInvariantMeasure ℤ FiberedBernoulli fiberedMeasure := by
  let μ_base : Measure (ℕ × (ℤ → Bool)) :=
    geomMeasure.prod (Measure.infinitePi (fun _ : ℤ ↦ fairBool))
  have mp_symm : MeasurePreserving fiberedEquiv.symm μ_base fiberedMeasure :=
    ⟨fiberedEquiv.symm.measurable, rfl⟩
  have mp_e : MeasurePreserving fiberedEquiv fiberedMeasure μ_base :=
    ⟨fiberedEquiv.measurable, by
      rw [fiberedMeasure, Measure.map_map fiberedEquiv.measurable fiberedEquiv.symm.measurable]
      change Measure.map id μ_base = μ_base
      exact Measure.map_id⟩
  refine ⟨fun g s hs ↦ ?_⟩
  have heq : (g +ᵥ · : FiberedBernoulli → FiberedBernoulli) =
      fiberedEquiv.symm ∘ Prod.map id (fun ω : ℤ → Bool ↦ fun i : ℤ ↦ ω (i + g)) ∘ fiberedEquiv :=
    funext fun ⟨_, _⟩ ↦ rfl
  have hmp_prod : MeasurePreserving (Prod.map id (fun ω : ℤ → Bool ↦ fun i : ℤ ↦ ω (i + g)))
      μ_base μ_base :=
    (MeasurePreserving.id geomMeasure).prod (measurePreserving_shiftPi fairBool g)
  rw [heq]
  exact (mp_symm.comp (hmp_prod.comp mp_e)).measure_preimage hs.nullMeasurableSet

/-- **Counterexample for literal Lemma 3.7**: there exists a probability-preserving `ℤ`-system
`(X, μ)` with `f₀ ∈ almostPeriodicSubspace ℤ X μ` and `f₁ ∈ weakMixingSubspace ℤ X μ` whose
pointwise product `f₀ * f₁` fails to lie in `L²(μ)`. -/
theorem exists_ap_wm_not_memLp_two_mul :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction ℤ X) (_ : MeasurableConstVAdd ℤ X) (_ : VAddInvariantMeasure ℤ X μ)
      (f₀ f₁ : Lp ℂ 2 μ),
      f₀ ∈ almostPeriodicSubspace ℤ X μ ∧
      f₁ ∈ weakMixingSubspace ℤ X μ ∧
      ¬ MemLp (fun x ↦ (f₀ : X → ℂ) x * (f₁ : X → ℂ) x) 2 μ := by
  let μ : Measure FiberedBernoulli := fiberedMeasure
  let μ_bern : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ ↦ fairBool)
  have mp_e : MeasurePreserving fiberedEquiv μ (geomMeasure.prod μ_bern) :=
    ⟨fiberedEquiv.measurable, by
      dsimp only [μ, fiberedMeasure]
      rw [Measure.map_map fiberedEquiv.measurable fiberedEquiv.symm.measurable]
      change Measure.map id (geomMeasure.prod μ_bern) = geomMeasure.prod μ_bern
      exact Measure.map_id⟩
  have mp_fst : MeasurePreserving (fun x : FiberedBernoulli ↦ x.fiber) μ geomMeasure :=
    measurePreserving_fst.comp mp_e
  let spin (b : Bool) : ℂ := if b then 1 else -1
  have hspin_int : ∫ b, spin b ∂fairBool = 0 := by
    rw [integral_fintype Integrable.of_finite]
    have htrue : fairBool.real {true} = 1 / 2 := by
      simp [Measure.real, fairBool, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hfalse : fairBool.real {false} = 1 / 2 := by
      simp [Measure.real, fairBool, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [htrue, hfalse, spin]
  have hf₀_geom : MemLp (fun k : ℕ ↦ ((2 : ℂ) ^ k)) 2 geomMeasure := by
    have hmeas : AEStronglyMeasurable (fun k : ℕ ↦ ((2 : ℂ) ^ k)) geomMeasure :=
      (measurable_of_countable _).aestronglyMeasurable
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ k, ‖(2 : ℂ) ^ k‖ₑ ^ (2 : ℝ) ∂geomMeasure < ⊤ := by
      rw [geomMeasure, lintegral_sum_measure]
      simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      have hterm (k : ℕ) :
          ((7 / 8 : ℝ≥0) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) ^ k * ‖(2 : ℂ) ^ k‖ₑ ^ (2 : ℝ) =
            ((7 / 8 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k := by
        have hnorm : ‖(2 : ℂ) ^ k‖ₑ = ((2 : ℝ≥0) : ℝ≥0∞) ^ k := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
          congr 1; ext; simp
        rw [hnorm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.coe_pow (2 : ℝ≥0) k, ← ENNReal.coe_pow ((2 : ℝ≥0) ^ k) 2,
          ← pow_mul, mul_comm k 2, pow_mul]
        have h22 : ((2 : ℝ≥0) ^ 2 : ℝ≥0) = (4 : ℝ≥0) := by norm_num
        rw [h22, ← ENNReal.coe_pow (1 / 8 : ℝ≥0) k, mul_assoc, ← ENNReal.coe_mul, ← mul_pow]
        norm_num
      simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        have hnn : (1 : ℝ≥0) - (1 / 2 : ℝ≥0) = (1 / 2 : ℝ≥0) := by
          apply NNReal.coe_injective
          rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
          norm_num
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn]
      rw [hsub]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.inv_lt_top.mpr (by simp))
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlint.ne
  have hf₀_mem : MemLp (fun x : FiberedBernoulli ↦ (2 : ℂ) ^ x.fiber) 2 μ :=
    hf₀_geom.comp_measurePreserving mp_fst
  have hf₁_meas : Measurable (fun x : FiberedBernoulli ↦ (2 : ℂ) ^ x.fiber * spin (x.seq 0)) := by
    have hfib : Measurable (fun x : FiberedBernoulli ↦ x.fiber) :=
      measurable_fst.comp fiberedEquiv.measurable
    have hseq0 : Measurable (fun x : FiberedBernoulli ↦ x.seq 0) :=
      (measurable_pi_apply (0 : ℤ)).comp (measurable_snd.comp fiberedEquiv.measurable)
    exact ((measurable_of_countable (f := fun k : ℕ ↦ (2 : ℂ) ^ k)).comp hfib).mul
      ((measurable_of_countable (f := spin)).comp hseq0)
  have hf₁_mem : MemLp (fun x : FiberedBernoulli ↦ (2 : ℂ) ^ x.fiber * spin (x.seq 0)) 2 μ :=
    hf₀_mem.mono hf₁_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [norm_mul]; cases x.seq 0 <;> simp [spin])
  let f₀ : Lp ℂ 2 μ := hf₀_mem.toLp _
  let f₁ : Lp ℂ 2 μ := hf₁_mem.toLp _
  have hf₀_ap : f₀ ∈ almostPeriodicSubspace ℤ FiberedBernoulli μ := by
    refine actionInvariantSubspace_le_almostPeriodicSubspace μ
      (mem_actionInvariantSubspace_iff.mpr fun g ↦ Lp.ext ?_)
    filter_upwards [koopmanUnitary_apply_coeFn μ g f₀,
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp hf₀_mem.coeFn_toLp,
      hf₀_mem.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]; rfl
  have hf₁_wm : f₁ ∈ weakMixingSubspace ℤ FiberedBernoulli μ := by
    refine mem_weakMixingSubspace_of_pairwise_orthogonal_shifts fun m n hmn ↦ ?_
    let ψ : FiberedBernoulli → ℕ × (Bool × Bool) := fun x ↦ (x.fiber, (x.seq m, x.seq n))
    have hψ_meas : Measurable ψ := by
      have hfib : Measurable (fun x : FiberedBernoulli ↦ x.fiber) :=
        measurable_fst.comp fiberedEquiv.measurable
      have hseq : Measurable (fun x : FiberedBernoulli ↦ x.seq) :=
        measurable_snd.comp fiberedEquiv.measurable
      exact hfib.prodMk (((measurable_pi_apply (m : ℤ)).comp hseq).prodMk
        ((measurable_pi_apply (n : ℤ)).comp hseq))
    have hψ_map : μ.map ψ = geomMeasure.prod (fairBool.prod fairBool) := by
      have hfact : ψ = Prod.map id (fun ω : ℤ → Bool ↦ (ω m, ω n)) ∘ fiberedEquiv := rfl
      have h2m : Measurable (fun ω : ℤ → Bool ↦ (ω m, ω n)) :=
        (measurable_pi_apply (m : ℤ)).prodMk (measurable_pi_apply (n : ℤ))
      rw [hfact, ← Measure.map_map (measurable_id.prodMap h2m) fiberedEquiv.measurable, mp_e.map_eq,
        ← Measure.map_prod_map geomMeasure μ_bern measurable_id h2m, Measure.map_id,
        Measure.infinitePi_map_eval_prod (P := fun _ : ℤ ↦ fairBool)
          (i := (m : ℤ)) (j := (n : ℤ)) (by exact_mod_cast hmn)]
    have hinner : ⟪koopmanUnitary ℤ FiberedBernoulli μ (Multiplicative.ofAdd (m : ℤ)) f₁,
        koopmanUnitary ℤ FiberedBernoulli μ (Multiplicative.ofAdd (n : ℤ)) f₁⟫_ℂ =
        ∫ x, (4 : ℂ) ^ x.fiber * (conj (spin (x.seq m)) * spin (x.seq n)) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [koopmanUnitary_apply_coeFn μ (m : ℤ) f₁,
        koopmanUnitary_apply_coeFn μ (n : ℤ) f₁,
        (measurePreserving_vadd (m : ℤ) μ).quasiMeasurePreserving.ae_eq_comp hf₁_mem.coeFn_toLp,
        (measurePreserving_vadd (n : ℤ) μ).quasiMeasurePreserving.ae_eq_comp hf₁_mem.coeFn_toLp]
        with x h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3 h4
      have h3' : (f₁ : FiberedBernoulli → ℂ) ((m : ℤ) +ᵥ x) =
          (2 : ℂ) ^ x.fiber * spin (x.seq m) := by
        change (f₁ : FiberedBernoulli → ℂ) ((m : ℤ) +ᵥ x) =
          (2 : ℂ) ^ x.fiber * spin (x.seq (0 + m)) at h3
        simpa using h3
      have h4' : (f₁ : FiberedBernoulli → ℂ) ((n : ℤ) +ᵥ x) =
          (2 : ℂ) ^ x.fiber * spin (x.seq n) := by
        change (f₁ : FiberedBernoulli → ℂ) ((n : ℤ) +ᵥ x) =
          (2 : ℂ) ^ x.fiber * spin (x.seq (0 + n)) at h4
        simpa using h4
      rw [h1, h2, h3', h4', RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofNat]
      have h4pow : (4 : ℂ) ^ x.fiber = (2 : ℂ) ^ x.fiber * (2 : ℂ) ^ x.fiber := by
        rw [← mul_pow]; norm_num
      rw [h4pow]; ring
    rw [hinner]
    have hmap : ∫ x, (4 : ℂ) ^ x.fiber * (conj (spin (x.seq m)) * spin (x.seq n)) ∂μ =
        ∫ q : ℕ × (Bool × Bool), (4 : ℂ) ^ q.1 * (conj (spin q.2.1) * spin q.2.2)
          ∂(μ.map ψ) := by
      symm
      exact integral_map (μ := μ) hψ_meas.aemeasurable
        (f := fun q : ℕ × (Bool × Bool) ↦ (4 : ℂ) ^ q.1 * (conj (spin q.2.1) * spin q.2.2))
        (measurable_of_countable _).aestronglyMeasurable
    rw [hmap, hψ_map,
      integral_prod_mul (f := fun k : ℕ ↦ (4 : ℂ) ^ k)
        (g := fun bb : Bool × Bool ↦ conj (spin bb.1) * spin bb.2),
      integral_prod_mul (f := fun b ↦ conj (spin b)) (g := spin), hspin_int, mul_zero, mul_zero]
  have hnot_mem : ¬ MemLp (fun x : FiberedBernoulli ↦ (f₀ : FiberedBernoulli → ℂ) x *
      (f₁ : FiberedBernoulli → ℂ) x) 2 μ := by
    intro h2
    have hnorm_ae : (fun x : FiberedBernoulli ↦ (f₀ : FiberedBernoulli → ℂ) x *
        (f₁ : FiberedBernoulli → ℂ) x) =ᵐ[μ]
        fun x ↦ (2 : ℂ) ^ x.fiber * ((2 : ℂ) ^ x.fiber * spin (x.seq 0)) := by
      filter_upwards [hf₀_mem.coeFn_toLp, hf₁_mem.coeFn_toLp] with x h0 h1
      rw [h0, h1]
    have h2' := h2.ae_eq hnorm_ae
    have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h2'.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat] at hlt
    have hlint_eq : ∫⁻ x : FiberedBernoulli,
        ‖(2 : ℂ) ^ x.fiber * ((2 : ℂ) ^ x.fiber * spin (x.seq 0))‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ k : ℕ, ((16 : ℝ≥0) : ℝ≥0∞) ^ k ∂geomMeasure := by
      have hpt (x : FiberedBernoulli) :
          ‖(2 : ℂ) ^ x.fiber * ((2 : ℂ) ^ x.fiber * spin (x.seq 0))‖ₑ ^ (2 : ℝ) =
            ((16 : ℝ≥0) : ℝ≥0∞) ^ x.fiber := by
        have hnorm : ‖(2 : ℂ) ^ x.fiber * ((2 : ℂ) ^ x.fiber * spin (x.seq 0))‖ =
            (4 : ℝ) ^ x.fiber := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
          have hs : ‖spin (x.seq 0)‖ = 1 := by cases x.seq 0 <;> simp [spin]
          rw [hs, mul_one, ← mul_pow]; norm_num
        have hen : ‖(2 : ℂ) ^ x.fiber * ((2 : ℂ) ^ x.fiber * spin (x.seq 0))‖ₑ =
            ((4 : ℝ≥0) : ℝ≥0∞) ^ x.fiber := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]; congr 1; ext; simpa using hnorm
        rw [hen, ← ENNReal.coe_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.coe_pow, ← pow_mul, mul_comm x.fiber 2, pow_mul]
        congr 1; norm_num
      simp_rw [hpt]
      rw [← mp_fst.map_eq, lintegral_map (measurable_of_countable _) mp_fst.measurable]
    rw [hlint_eq] at hlt
    have hge (N : ℕ) : ((7 / 8 : ℝ≥0) : ℝ≥0∞) * ((2 : ℝ≥0) : ℝ≥0∞) ^ N ≤
        ∫⁻ k : ℕ, ((16 : ℝ≥0) : ℝ≥0∞) ^ k ∂geomMeasure := by
      rw [geomMeasure, lintegral_sum_measure]
      refine le_trans ?_ (le_tsum (f := fun k : ℕ ↦
        ∫⁻ x, ((16 : ℝ≥0) : ℝ≥0∞) ^ x ∂((((7 / 8 : ℝ≥0) : ℝ≥0∞) *
          ((1 / 8 : ℝ≥0) : ℝ≥0∞) ^ k) • Measure.dirac k)) N)
      simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      rw [mul_assoc, ← mul_pow, ← ENNReal.coe_mul]
      norm_num
    set L : ℝ≥0∞ := ∫⁻ k : ℕ, ((16 : ℝ≥0) : ℝ≥0∞) ^ k ∂geomMeasure
    obtain ⟨N, hN⟩ := exists_nat_gt (L.toReal * 8 / 7)
    have hreal : (7 / 8 : ℝ) * (2 : ℝ) ^ N ≤ L.toReal := by
      have h := (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
        hlt.ne).mpr (hge N)
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  exact ⟨FiberedBernoulli, inferInstance, μ, inferInstance, inferInstance, inferInstance,
    inferInstance, f₀, f₁, hf₀_ap, hf₁_wm, hnot_mem⟩

end FiberedBernoulliCounterexample

/-! ### 5. Skew-Shift Counterexample for Lemma 3.8 (Non-Ergodic Bounded Case) -/

section SkewTorusCounterexample

private structure SkewTorus where
  fst : AddCircle (1 : ℝ)
  snd : AddCircle (1 : ℝ)

private instance instMeasurableSpaceSkewTorus : MeasurableSpace SkewTorus :=
  MeasurableSpace.comap (fun z : SkewTorus ↦ (z.fst, z.snd)) inferInstance

private def skewEquiv : SkewTorus ≃ᵐ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) where
  toFun := fun z ↦ (z.fst, z.snd)
  invFun := fun p ↦ ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr <| by
    let m : MeasurableSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := inferInstance
    change MeasurableSpace.comap (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        SkewTorus.mk p.1 p.2)
      (MeasurableSpace.comap (fun z : SkewTorus ↦ (z.fst, z.snd)) m) ≤ m
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id m ≤ m
    rw [MeasurableSpace.comap_id]

private instance instAddActionSkewTorus : AddAction ℤ SkewTorus where
  vadd n z := ⟨z.fst, z.snd + n • z.fst⟩
  zero_vadd := fun ⟨x, y⟩ ↦ congrArg (SkewTorus.mk x) (by simp)
  add_vadd := fun m n ⟨x, y⟩ ↦ by
    change SkewTorus.mk x (y + (m + n) • x) = SkewTorus.mk x (y + n • x + m • x)
    congr 1
    rw [add_zsmul]
    abel

private instance instMeasurableConstVAddSkewTorus : MeasurableConstVAdd ℤ SkewTorus where
  measurable_const_vadd n := by
    have hcont : Continuous
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1, p.2 + n • p.1)) :=
      continuous_fst.prodMk (continuous_snd.add ((continuous_zsmul n).comp continuous_fst))
    exact skewEquiv.symm.measurable.comp (hcont.measurable.comp skewEquiv.measurable)

private noncomputable def unitCircleHaar : Measure (AddCircle (1 : ℝ)) :=
  @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩

private instance instIsProbabilityMeasureUnitCircleHaar :
    IsProbabilityMeasure unitCircleHaar := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
  infer_instance

private noncomputable def skewTorusMeasure : Measure SkewTorus :=
  Measure.map skewEquiv.symm (unitCircleHaar.prod unitCircleHaar)

private instance instIsProbabilityMeasureSkewTorusMeasure :
    IsProbabilityMeasure skewTorusMeasure :=
  ⟨by simp [skewTorusMeasure, Measure.map_apply skewEquiv.symm.measurable MeasurableSet.univ]⟩

private instance instVAddInvariantMeasureSkewTorus :
    VAddInvariantMeasure ℤ SkewTorus skewTorusMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hhaar_right : unitCircleHaar.IsAddRightInvariant := by
    change (AddCircle.haarAddCircle (T := (1 : ℝ))).IsAddRightInvariant
    infer_instance
  let μ_prod := unitCircleHaar.prod unitCircleHaar
  have mp_symm : MeasurePreserving skewEquiv.symm μ_prod skewTorusMeasure :=
    ⟨skewEquiv.symm.measurable, rfl⟩
  have mp_e : MeasurePreserving skewEquiv skewTorusMeasure μ_prod :=
    ⟨skewEquiv.measurable, by
      rw [skewTorusMeasure, Measure.map_map skewEquiv.measurable skewEquiv.symm.measurable]
      change Measure.map id μ_prod = μ_prod
      exact Measure.map_id⟩
  refine ⟨fun n s hs ↦ ?_⟩
  let f : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun p ↦ (p.1, p.2 + n • p.1)
  have hf_meas : Measurable f :=
    (continuous_fst.prodMk
      (continuous_snd.add ((continuous_zsmul n).comp continuous_fst))).measurable
  have hmp_f : MeasurePreserving f μ_prod μ_prod := by
    refine ⟨hf_meas, ?_⟩
    ext t ht
    rw [Measure.map_apply hf_meas ht, Measure.prod_apply (hf_meas ht), Measure.prod_apply ht]
    refine lintegral_congr fun x ↦ ?_
    have hslice : Prod.mk x ⁻¹' (f ⁻¹' t) = (· + n • x) ⁻¹' (Prod.mk x ⁻¹' t) := rfl
    rw [hslice, measure_preimage_add_right unitCircleHaar (n • x)]
  have heq : (n +ᵥ · : SkewTorus → SkewTorus) = skewEquiv.symm ∘ f ∘ skewEquiv :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]
  exact (mp_symm.comp (hmp_f.comp mp_e)).measure_preimage hs.nullMeasurableSet

/-- **Counterexample for literal Lemma 3.8 (non-ergodic bounded case)**: on the two-torus skew
shift `n +ᵥ (x, y) = (x, y + n • x)` with Haar probability measure `μ`, taking `a = 1`, `b = 2`
(so both `bℤ` and `(b - a)ℤ` have finite index in `ℤ`) and bounded continuous `p(x, y) = e(-2y)`,
`q(x, y) = e(y)`, we have `q ∈ weakMixingSubspace ℤ X μ`, yet along every Følner sequence `F` in
`ℤ`, the bilinear Følner averages equal the unit-norm function `e(-y)` and do not converge to `0`
in `Lp ℂ 2 μ`. -/
theorem exists_nonErgodic_bounded_rothReduce_ne_zero :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction ℤ X) (_ : MeasurableConstVAdd ℤ X) (_ : VAddInvariantMeasure ℤ X μ)
      (a b : ℤ) (p q : X → ℂ) (hp : MemLp p ⊤ μ) (hq : MemLp q ⊤ μ),
      (zsmulAddGroupHom b : ℤ →+ ℤ).range.FiniteIndex ∧
      (zsmulAddGroupHom (b - a) : ℤ →+ ℤ).range.FiniteIndex ∧
      (hq.mono_exponent le_top).toLp q ∈ weakMixingSubspace ℤ X μ ∧
      ∀ (F : ℕ → Finset ℤ), IsFolnerSeq F →
        ¬ Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
            (((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
              (measurePreserving_vadd (a • g) μ)).mul
              (hq.comp_measurePreserving (measurePreserving_vadd (b • g) μ))).toLp
              (fun x ↦ p ((a • g) +ᵥ x) * q ((b • g) +ᵥ x)))
          atTop (𝓝 (0 : Lp ℂ 2 μ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ : Measure SkewTorus := skewTorusMeasure
  have mp_e : MeasurePreserving skewEquiv μ (unitCircleHaar.prod unitCircleHaar) :=
    ⟨skewEquiv.measurable, by
      dsimp only [μ, skewTorusMeasure]
      rw [Measure.map_map skewEquiv.measurable skewEquiv.symm.measurable]
      change Measure.map id (unitCircleHaar.prod unitCircleHaar) =
        unitCircleHaar.prod unitCircleHaar
      exact Measure.map_id⟩
  let p : SkewTorus → ℂ := fun z ↦ fourier (-2) z.snd
  let q : SkewTorus → ℂ := fun z ↦ fourier 1 z.snd
  let r : SkewTorus → ℂ := fun z ↦ fourier (-1) z.snd
  have hsnd_meas : Measurable (fun z : SkewTorus ↦ z.snd) :=
    measurable_snd.comp skewEquiv.measurable
  have hp : MemLp p ⊤ μ :=
    memLp_top_of_bound ((fourier (-2)).continuous.measurable.comp hsnd_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by simp [p, fourier_apply])
  have hq : MemLp q ⊤ μ :=
    memLp_top_of_bound ((fourier 1).continuous.measurable.comp hsnd_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by simp [q, fourier_apply])
  have hr : MemLp r 2 μ :=
    (memLp_top_of_bound ((fourier (-1)).continuous.measurable.comp hsnd_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by simp [fourier_apply])).mono_exponent le_top
  have hq_wm : (hq.mono_exponent le_top).toLp q ∈ weakMixingSubspace ℤ SkewTorus μ := by
    let uq : Lp ℂ 2 μ := (hq.mono_exponent le_top).toLp q
    refine mem_weakMixingSubspace_of_pairwise_orthogonal_shifts fun m n hmn ↦ ?_
    have hinner : ⟪koopmanUnitary ℤ SkewTorus μ (Multiplicative.ofAdd (m : ℤ)) uq,
        koopmanUnitary ℤ SkewTorus μ (Multiplicative.ofAdd (n : ℤ)) uq⟫_ℂ =
        ∫ z, (conj (fourier (m : ℤ) z.fst) * fourier (n : ℤ) z.fst) *
          (conj (fourier 1 z.snd) * fourier 1 z.snd) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [koopmanUnitary_apply_coeFn μ (m : ℤ) uq,
        koopmanUnitary_apply_coeFn μ (n : ℤ) uq,
        (measurePreserving_vadd (m : ℤ) μ).quasiMeasurePreserving.ae_eq_comp
          (hq.mono_exponent le_top).coeFn_toLp,
        (measurePreserving_vadd (n : ℤ) μ).quasiMeasurePreserving.ae_eq_comp
          (hq.mono_exponent le_top).coeFn_toLp] with z h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3 h4
      have hq_shift (k : ℤ) : q (k +ᵥ z) = fourier k z.fst * fourier 1 z.snd := by
        change fourier 1 (z.snd + k • z.fst) = fourier k z.fst * fourier 1 z.snd
        simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
      rw [h1, h2, h3, h4, hq_shift, hq_shift, RCLike.inner_apply, map_mul]
      ring
    rw [hinner]
    have hmap := mp_e.integral_comp'
      (g := fun w : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        (conj (fourier (m : ℤ) w.1) * fourier (n : ℤ) w.1) *
          (conj (fourier 1 w.2) * fourier 1 w.2))
    rw [show (∫ z, (conj (fourier (m : ℤ) z.fst) * fourier (n : ℤ) z.fst) *
        (conj (fourier 1 z.snd) * fourier 1 z.snd) ∂μ) =
        ∫ w : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
          (conj (fourier (m : ℤ) w.1) * fourier (n : ℤ) w.1) *
            (conj (fourier 1 w.2) * fourier 1 w.2) ∂(unitCircleHaar.prod unitCircleHaar) from hmap]
    rw [integral_prod_mul (f := fun x ↦ conj (fourier (m : ℤ) x) * fourier (n : ℤ) x)
      (g := fun y ↦ conj (fourier 1 y) * fourier 1 y)]
    have horth_f : ∫ x : AddCircle (1 : ℝ),
        conj (fourier (m : ℤ) x) * fourier (n : ℤ) x ∂unitCircleHaar = 0 := by
      have h1 : ⟪fourierBasis (T := (1 : ℝ)) (m : ℤ),
          fourierBasis (T := (1 : ℝ)) (n : ℤ)⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp (fourierBasis (T := (1 : ℝ))).orthonormal,
          ite_eq_right (by exact_mod_cast hmn)]
      rw [← h1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 (m : ℤ),
        coeFn_fourierLp (T := (1 : ℝ)) 2 (n : ℤ)] with x hx1 hx2
      rw [coe_fourierBasis, hx1, hx2, RCLike.inner_apply, mul_comm]
    rw [horth_f, zero_mul]
  refine ⟨SkewTorus, inferInstance, μ, inferInstance, inferInstance, inferInstance, inferInstance,
    1, 2, p, q, hp, hq, finiteIndex_range_zsmul_two, ?_, hq_wm, ?_⟩
  · simpa using finiteIndex_range_zsmul_one
  · intro F hF htend
    have hpt (g : ℤ) (z : SkewTorus) :
        p (((1 : ℤ) • g) +ᵥ z) * q (((2 : ℤ) • g) +ᵥ z) = r z := by
      change fourier (-2) (z.snd + ((1 : ℤ) • g) • z.fst) *
          fourier 1 (z.snd + ((2 : ℤ) • g) • z.fst) = fourier (-1) z.snd
      simp only [fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add]
      congr 2
      simp only [zsmul_add, smul_smul]
      have h1 : (-2 : ℤ) * ((1 : ℤ) • g) + 1 * ((2 : ℤ) • g) = 0 := by
        simp only [zsmul_eq_mul]; ring
      calc (-2 : ℤ) • z.snd + ((-2 : ℤ) * ((1 : ℤ) • g)) • z.fst +
            ((1 : ℤ) • z.snd + ((1 : ℤ) * ((2 : ℤ) • g)) • z.fst)
          = ((-2 : ℤ) + 1) • z.snd +
              ((-2 : ℤ) * ((1 : ℤ) • g) + 1 * ((2 : ℤ) • g)) • z.fst := by
              rw [add_zsmul, add_zsmul]; abel
        _ = (-1 : ℤ) • z.snd := by rw [h1, zero_zsmul, add_zero]; norm_num
    have hconst (n : ℕ) :
        (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
          (((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
            (measurePreserving_vadd ((1 : ℤ) • g) μ)).mul
            (hq.comp_measurePreserving (measurePreserving_vadd ((2 : ℤ) • g) μ))).toLp
            (fun x ↦ p (((1 : ℤ) • g) +ᵥ x) * q (((2 : ℤ) • g) +ᵥ x)) = hr.toLp r := by
      have hterm (g : ℤ) :
          (((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
            (measurePreserving_vadd ((1 : ℤ) • g) μ)).mul
            (hq.comp_measurePreserving (measurePreserving_vadd ((2 : ℤ) • g) μ))).toLp
            (fun x ↦ p (((1 : ℤ) • g) +ᵥ x) * q (((2 : ℤ) • g) +ᵥ x)) = hr.toLp r := by
        apply Lp.ext
        have hmem : MemLp (fun x ↦ p (((1 : ℤ) • g) +ᵥ x) * q (((2 : ℤ) • g) +ᵥ x)) 2 μ :=
          ((hp.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).comp_measurePreserving
            (measurePreserving_vadd ((1 : ℤ) • g) μ)).mul
            (hq.comp_measurePreserving (measurePreserving_vadd ((2 : ℤ) • g) μ))
        filter_upwards [hmem.coeFn_toLp, hr.coeFn_toLp] with z hz1 hz2
        rw [hz1, hz2, hpt g z]
      have hne : ((F n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hF.card_pos n).ne'
      simp only [hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hne]
    have htend' : Tendsto (fun _ : ℕ ↦ hr.toLp r) atTop (𝓝 (0 : Lp ℂ 2 μ)) :=
      htend.congr hconst
    have hr0 : hr.toLp r = 0 := tendsto_nhds_unique tendsto_const_nhds htend'
    have hnorm1 : ‖hr.toLp r‖ = 1 := by
      rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hr.aestronglyMeasurable]
      have hpt1 (z : SkewTorus) : ‖r z‖ₑ ^ (2 : ℝ) = 1 := by simp [r, fourier_apply]
      simp [hpt1]
    rw [hr0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1

end SkewTorusCounterexample

end Papers.arxiv_2108_01302.WeakMixingCounterexamples
