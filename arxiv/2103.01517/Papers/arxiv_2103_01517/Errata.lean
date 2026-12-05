module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01517.Counting
public import Papers.arxiv_2103_01517.Defs
public import Papers.arxiv_2103_01517.ExplicitIrreps
public import Papers.arxiv_2103_01517.FaithfulAndImages
public import Papers.arxiv_2103_01517.InvariantForms
public import Papers.arxiv_2103_01517.Irreps

import Mathlib.GroupTheory.OrderOfElement

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity

This module provides compiling counterexamples witnessing the two mathematical statement
discrepancies documented in `README.md#formalization-notes` (`arXiv:2103.01517v1`), together
with concrete intended-domain instantiations verifying that all main theorems apply jointly and
non-vacuously on both odd (`DihedralGroup 5`) and even (`DihedralGroup 6`) dihedral groups under
standard Lean axioms.

## Main declarations

- `erratum1_m10_faithful_count`: at `m = 10`, `DihedralGroup 10` has `2` faithful irreducible
  representations (`Nat.totient 10 / 2 = 2`), whereas the divisor-counting expression in
  `main.tex` (``, ``) evaluates to
  `3` (so `2 ≠ 3`).
- `erratum1_m10_nonfaithful_count`: at `m = 10`, `DihedralGroup 10` has `6` irreducible
  representations with non-trivial kernel, whereas `` evaluates to `5` (so `6 ≠ 5`).
- `erratum2a_m4_pure_degOne_klein_four`: at `m = 4`, the direct sum `ρ = ρ₂ ⊕ ρ₃` of two distinct
  non-trivial degree-1 representations (`modelRep 4` with `k(.degOne 1) = k(.degOne 2) = 1` and
  `0` elsewhere) has `activeDegTwoLcm = 1`, yet its image is isomorphic to `DihedralGroup 2` of
  order `4` and is isomorphic to neither `Multiplicative (ZMod 1)`, `Multiplicative (ZMod 2)`, nor
  `DihedralGroup 1`.
- `erratum2b_m6_degOne_shifts_degTwo_lcm`: at `m = 6`, the representation `ρ = ρ₄ ⊕ ρ₆`
  (`modelRep 6` with `k(.degOne 3) = 1` and `k(.degTwo 1) = 1`, where `t.val + 1 = 2` gives
  `6 / gcd(6, 2) = 3`) has `activeDegTwoLcm = 3` and `rotOrderLcm = 6`; its image is isomorphic to
  `DihedralGroup 6` of order `12`, and is not isomorphic to `Multiplicative (ZMod 1)`,
  `Multiplicative (ZMod 2)`, or `DihedralGroup 3` (order `6`).
- `nonvacuity_d5_degree5`, `nonvacuity_d6_counts_and_forms`: concrete complex representations of
  `DihedralGroup 5` and `DihedralGroup 6` combining multiple degree-1 and degree-2 constituents,
  simultaneously witnessing all main theorems (`Counting`, `InvariantForms`, `FaithfulAndImages`).

## Source correspondence

Corresponds to `README.md#formalization-notes` (Items 1 and 2) and non-vacuity verification for
`main.tex` (`arXiv:2103.01517v1`).

## Formalization Notes

Documents and proves the exact counterexamples for Items 1 and 2 of `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_01517

private theorem sum_irrepIdx_even {m : ℕ} (hev : Even m) (f : IrrepIdx m → ℕ) :
    ∑ i : IrrepIdx m, f i =
      f (.degOne ⟨0, by simp [hev]⟩) + f (.degOne ⟨1, by simp [hev]⟩) +
        f (.degOne ⟨2, by simp [hev]⟩) + f (.degOne ⟨3, by simp [hev]⟩) +
        ∑ t : Fin ((m - 1) / 2), f (.degTwo t) := by
  let e : Fin 4 ⊕ Fin ((m - 1) / 2) ≃ IrrepIdx m :=
    { toFun := fun x ↦ match x with
        | Sum.inl j => .degOne ⟨j.val, by have := j.isLt; simp [hev]⟩
        | Sum.inr t => .degTwo t
      invFun := fun i ↦ match i with
        | .degOne j => Sum.inl ⟨j.val, by have := j.isLt; simp [hev] at this; omega⟩
        | .degTwo t => Sum.inr t
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun i ↦ by cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_four]
  rfl

private theorem sum_irrepIdx_odd {m : ℕ} (hnot : ¬ Even m) (f : IrrepIdx m → ℕ) :
    ∑ i : IrrepIdx m, f i =
      f (.degOne ⟨0, by simp [hnot]⟩) + f (.degOne ⟨1, by simp [hnot]⟩) +
        ∑ t : Fin ((m - 1) / 2), f (.degTwo t) := by
  let e : Fin 2 ⊕ Fin ((m - 1) / 2) ≃ IrrepIdx m :=
    { toFun := fun x ↦ match x with
        | Sum.inl j => .degOne ⟨j.val, by have := j.isLt; simp [hnot]; omega⟩
        | Sum.inr t => .degTwo t
      invFun := fun i ↦ match i with
        | .degOne j => Sum.inl ⟨j.val, by have := j.isLt; simp [hnot] at this; omega⟩
        | .degTwo t => Sum.inr t
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun i ↦ by cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
  rfl

section Erratum1Counterexample

/-- At `m = 10`, the divisor-counting expression `(10 - 1) / 2 + |Z(D_{10})| + 1 - d(10)`
evaluates to `3`, whereas `DihedralGroup 10` has `Nat.totient 10 / 2 = 2` faithful irreducible
representations. -/
theorem erratum1_m10_faithful_count :
    let hm10 : 1 ≤ 10 := by omega
    Nat.card {i : IrrepIdx 10 // Function.Injective (irrepRep 10 hm10 i)} = 2 ∧
      (10 - 1) / 2 + Nat.card (Subgroup.center (DihedralGroup 10)) + 1 -
        (Nat.divisors 10).card = 3 ∧
      Nat.card {i : IrrepIdx 10 // Function.Injective (irrepRep 10 hm10 i)} ≠
        (10 - 1) / 2 + Nat.card (Subgroup.center (DihedralGroup 10)) + 1 -
          (Nat.divisors 10).card := by
  intro hm10
  have h10_tot : Nat.totient 10 = 4 := by
    change Nat.totient (2 * 5) = 4
    rw [Nat.totient_mul (by decide), Nat.totient_prime Nat.prime_two,
      Nat.totient_prime (by decide : Nat.Prime 5)]
  have hfaith : Nat.card {i : IrrepIdx 10 // Function.Injective (irrepRep 10 hm10 i)} = 2 := by
    rw [card_faithful_irrep (m := 10) (hm := hm10) (by omega), h10_tot]
  have hcent : Nat.card (Subgroup.center (DihedralGroup 10)) = 2 :=
    card_center_dihedral_even (by omega) ⟨5, rfl⟩
  have hdiv : (Nat.divisors 10).card = 4 := by decide
  refine ⟨hfaith, ?_, ?_⟩
  · rw [hcent, hdiv]
  · rw [hfaith, hcent, hdiv]; decide

/-- At `m = 10`, `t = 3 : Fin 4` (with `t.val + 1 = 4 ≤ ⌊9/2⌋`) has `Nat.gcd 10 4 = 2 > 1` so
`irrepRep 10 _ (.degTwo ⟨3, _⟩)` is non-faithful, yet `4` does not divide `10`. Consequently,
`DihedralGroup 10` has `6` non-faithful irreducible representations rather than
`d(10) + |Z(D_{10})| - 1 = 5`. -/
theorem erratum1_m10_nonfaithful_count :
    let hm10 : 1 ≤ 10 := by omega
    ¬ (4 ∣ 10) ∧ ¬ Nat.Coprime 10 4 ∧
      ¬ Function.Injective (irrepRep 10 hm10 (.degTwo ⟨3, by decide⟩)) ∧
      Nat.card {i : IrrepIdx 10 // (irrepRep 10 hm10 i).ker ≠ ⊥} = 6 ∧
      (Nat.divisors 10).card + Nat.card (Subgroup.center (DihedralGroup 10)) - 1 = 5 := by
  intro hm10
  have hnot_dvd : ¬ (4 ∣ 10) := by decide
  have hnot_cop : ¬ Nat.Coprime 10 4 := by decide
  have hnot_inj : ¬ Function.Injective (irrepRep 10 hm10 (.degTwo ⟨3, by decide⟩)) := by
    rw [isFaithful_irrepRep_degTwo_iff]
    exact hnot_cop
  have h10_tot : Nat.totient 10 = 4 := by
    change Nat.totient (2 * 5) = 4
    rw [Nat.totient_mul (by decide), Nat.totient_prime Nat.prime_two,
      Nat.totient_prime (by decide : Nat.Prime 5)]
  have hnonf : Nat.card {i : IrrepIdx 10 // (irrepRep 10 hm10 i).ker ≠ ⊥} = 6 := by
    rw [card_nonfaithful_irrep (m := 10) (hm := hm10) (by omega),
      card_center_dihedral_even (by omega) ⟨5, rfl⟩, h10_tot]
  have hcent : Nat.card (Subgroup.center (DihedralGroup 10)) = 2 :=
    card_center_dihedral_even (by omega) ⟨5, rfl⟩
  have hdiv : (Nat.divisors 10).card = 4 := by decide
  refine ⟨hnot_dvd, hnot_cop, hnot_inj, hnonf, ?_⟩
  rw [hdiv, hcent]

end Erratum1Counterexample

section Erratum2Counterexamples

/-- Multiplicity tuple on `DihedralGroup 4` selecting `degOne 1` and `degOne 2` each with
multiplicity `1`, and zero degree-2 summands. -/
@[expose] def erratum2aMult : IrrepIdx 4 → ℕ
  | .degOne j => if j.val = 1 ∨ j.val = 2 then 1 else 0
  | .degTwo _ => 0

/-- Counterexample at `m = 4`, degree `2`: the representation `ρ = modelRep 4 _ erratum2aMult` of
`DihedralGroup 4` has degree `2` and `activeDegTwoLcm = 1`, yet its image subgroup is isomorphic to
`DihedralGroup 2` (Klein four-group, order `4`) and is not isomorphic to `Multiplicative (ZMod 1)`
(order `1`), `Multiplicative (ZMod 2)` (order `2`), or `DihedralGroup 1` (order `2`). -/
theorem erratum2a_m4_pure_degOne_klein_four :
    let hm : 1 ≤ 4 := by omega
    let ρ := modelRep 4 hm erratum2aMult
    Module.finrank ℂ (ModelSpace 4 erratum2aMult) = 2 ∧
      activeDegTwoLcm hm ρ = 1 ∧
      Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 2) ∧
      IsEmpty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 1)) ∧
      IsEmpty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 2)) ∧
      IsEmpty (ρ.asGroupHom.range ≃* DihedralGroup (activeDegTwoLcm hm ρ)) := by
  intro hm ρ
  have hev : Even 4 := ⟨2, rfl⟩
  have hdim : Module.finrank ℂ (ModelSpace 4 erratum2aMult) = 2 := by
    rw [finrank_modelSpace, sum_irrepIdx_even hev]
    simp [erratum2aMult]
  have hno2 : ∀ t : Fin ((4 - 1) / 2), multiplicity hm ρ (.degTwo t) = 0 := by
    intro t
    exact multiplicity_modelRep hm erratum2aMult (.degTwo t)
  have hact : activeDegTwoLcm hm ρ = 1 := by
    rw [activeDegTwoLcm_def]
    have hempty : (Finset.univ.filter fun t : Fin ((4 - 1) / 2) ↦
        0 < multiplicity hm ρ (.degTwo t)) = ∅ := by
      ext t
      simp [hno2 t]
    rw [hempty, Finset.lcm_empty]
  have hd2 : Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 2) := by
    apply image_rep_pure_degOne_two_nontrivial hm ρ hno2
    refine ⟨⟨1, by simp [hev]⟩, ⟨2, by simp [hev]⟩, ?_, by simp, by simp, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      norm_num at hv
    · rw [show multiplicity hm ρ _ = erratum2aMult _ from multiplicity_modelRep hm erratum2aMult _]
      simp [erratum2aMult]
    · rw [show multiplicity hm ρ _ = erratum2aMult _ from multiplicity_modelRep hm erratum2aMult _]
      simp [erratum2aMult]
  obtain ⟨eD2⟩ := hd2
  have hcard4 : Nat.card ρ.asGroupHom.range = 4 := by
    rw [Nat.card_congr eD2.toEquiv, DihedralGroup.nat_card]
  refine ⟨hdim, hact, ⟨eD2⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have hc := Nat.card_congr e.toEquiv
    rw [hcard4, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hc
    omega
  · have hc := Nat.card_congr e.toEquiv
    rw [hcard4, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hc
    omega
  · rw [hact] at e
    have hc := Nat.card_congr e.toEquiv
    rw [hcard4, DihedralGroup.nat_card] at hc
    omega

/-- Multiplicity tuple on `DihedralGroup 6` selecting `degOne 3` and `degTwo 1` (where `t.val + 1 =
2` has `6 / gcd(6, 2) = 3`). -/
@[expose] def erratum2bMult : IrrepIdx 6 → ℕ
  | .degOne j => if j.val = 3 then 1 else 0
  | .degTwo t => if t.val = 1 then 1 else 0

/-- Counterexample at `m = 6`, degree `3`: the representation `ρ = modelRep 6 _ erratum2bMult` of
`DihedralGroup 6` has degree `3`, `activeDegTwoLcm = 3`, and `rotOrderLcm = 6`. Its image subgroup
is isomorphic to `DihedralGroup 6` (order `12`) and is isomorphic to neither
`Multiplicative (ZMod 1)`, `Multiplicative (ZMod 2)`, nor
`DihedralGroup (activeDegTwoLcm hm ρ) = DihedralGroup 3` (order `6`). -/
theorem erratum2b_m6_degOne_shifts_degTwo_lcm :
    let hm : 1 ≤ 6 := by omega
    let ρ := modelRep 6 hm erratum2bMult
    Module.finrank ℂ (ModelSpace 6 erratum2bMult) = 3 ∧
      activeDegTwoLcm hm ρ = 3 ∧
      rotOrderLcm hm ρ = 6 ∧
      Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 6) ∧
      IsEmpty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 1)) ∧
      IsEmpty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 2)) ∧
      IsEmpty (ρ.asGroupHom.range ≃* DihedralGroup (activeDegTwoLcm hm ρ)) := by
  intro hm ρ
  have hev : Even 6 := ⟨3, rfl⟩
  have hmult : multiplicity hm ρ = erratum2bMult :=
    funext (multiplicity_modelRep hm erratum2bMult)
  have hdim : Module.finrank ℂ (ModelSpace 6 erratum2bMult) = 3 := by
    rw [finrank_modelSpace, sum_irrepIdx_even hev]
    simp [erratum2bMult, Fin.sum_univ_two]
  have hact : activeDegTwoLcm hm ρ = 3 := by
    rw [activeDegTwoLcm_def, hmult]
    have hfilt : (Finset.univ.filter fun t : Fin ((6 - 1) / 2) ↦
        0 < erratum2bMult (.degTwo t)) = {⟨1, by decide⟩} := by
      ext t
      fin_cases t <;> decide
    rw [hfilt, Finset.lcm_singleton]
    rfl
  have hrot : rotOrderLcm hm ρ = 6 := by
    rw [rotOrderLcm_def, hact, hmult]
    have hex : ∃ j : Fin (if Even 6 then 4 else 2),
        (j.val = 2 ∨ j.val = 3) ∧ 0 < erratum2bMult (.degOne j) := by
      refine ⟨⟨3, by simp [hev]⟩, Or.inr rfl, ?_⟩
      simp [erratum2bMult]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
    rfl
  obtain ⟨eRot⟩ := image_rep_of_degTwo_active hm ρ
    ⟨⟨1, by decide⟩, by rw [hmult]; simp [erratum2bMult]⟩
  have hd6 : Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 6) :=
    ⟨@Eq.ndrec ℕ (rotOrderLcm hm ρ) (fun n ↦ ρ.asGroupHom.range ≃* DihedralGroup n) eRot 6 hrot⟩
  obtain ⟨eD6⟩ := hd6
  have hcard12 : Nat.card ρ.asGroupHom.range = 12 := by
    rw [Nat.card_congr eD6.toEquiv, DihedralGroup.nat_card]
  refine ⟨hdim, hact, hrot, ⟨eD6⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have hc := Nat.card_congr e.toEquiv
    rw [hcard12, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hc
    omega
  · have hc := Nat.card_congr e.toEquiv
    rw [hcard12, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hc
    omega
  · rw [hact] at e
    have hc := Nat.card_congr e.toEquiv
    rw [hcard12, DihedralGroup.nat_card] at hc
    omega

end Erratum2Counterexamples

section IntendedDomainNonVacuity

/-- Intended-domain multiplicity tuple on odd `DihedralGroup 5`: `ρ₁ ⊕ 2ρ₃` (degree `5`, combining
one degree-1 copy and two copies of the first faithful degree-2 irrep). -/
@[expose] def sampleMultD5 : IrrepIdx 5 → ℕ
  | .degOne j => if j.val = 0 then 1 else 0
  | .degTwo t => if t.val = 0 then 2 else 0

/-- Joint non-vacuity check on odd `DihedralGroup 5` (`m = 5`, degree `5`): simultaneously
evaluates invariant-form dimensions (`1² + 2² = 5`, symmetric `1 + 3 = 4`, alternating `0 + 1 = 1`),
existence of infinitely many non-degenerate invariant forms, and dihedral image `DihedralGroup 5`.
-/
theorem nonvacuity_d5_degree5 :
    let hm : 1 ≤ 5 := by omega
    let ρ := modelRep 5 hm sampleMultD5
    Module.finrank ℂ (ModelSpace 5 sampleMultD5) = 5 ∧
      Module.finrank ℂ (TauCeti.Representation.invariantForms ρ) = 5 ∧
      Module.finrank ℂ (TauCeti.Representation.symmetricInvariantForms ρ) = 4 ∧
      Module.finrank ℂ (TauCeti.Representation.alternatingInvariantForms ρ) = 1 ∧
      ¬ IsDegenerateInvariantSpace ρ ∧
      {B : LinearMap.BilinForm ℂ (ModelSpace 5 sampleMultD5) |
        B ∈ TauCeti.Representation.invariantForms ρ ∧ B.Nondegenerate}.Infinite ∧
      Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 5) := by
  intro hm ρ
  have hnot_ev : ¬ Even 5 := by decide
  have hmult : multiplicity hm ρ = sampleMultD5 :=
    funext (multiplicity_modelRep hm sampleMultD5)
  have hdim : Module.finrank ℂ (ModelSpace 5 sampleMultD5) = 5 := by
    rw [finrank_modelSpace, sum_irrepIdx_odd hnot_ev]
    simp [sampleMultD5]
  have hinv : Module.finrank ℂ (TauCeti.Representation.invariantForms ρ) = 5 := by
    rw [finrank_invariantForms hm ρ, hmult, sum_irrepIdx_odd hnot_ev]
    simp [sampleMultD5]
  have hsym : Module.finrank ℂ (TauCeti.Representation.symmetricInvariantForms ρ) = 4 := by
    rw [finrank_symmetricInvariantForms hm ρ, hmult, sum_irrepIdx_odd hnot_ev]
    simp [sampleMultD5]
  have halt : Module.finrank ℂ (TauCeti.Representation.alternatingInvariantForms ρ) = 1 := by
    rw [finrank_alternatingInvariantForms hm ρ, hmult, sum_irrepIdx_odd hnot_ev]
    simp [sampleMultD5]
  have hrot5 : rotOrderLcm hm ρ = 5 := by
    have hodd5 : Odd 5 := ⟨2, rfl⟩
    rw [rotOrderLcm_eq_activeDegTwoLcm_of_odd hm hodd5 ρ, activeDegTwoLcm_def, hmult]
    have hfilt : (Finset.univ.filter fun t : Fin ((5 - 1) / 2) ↦
        0 < sampleMultD5 (.degTwo t)) = {⟨0, by decide⟩} := by
      ext t
      fin_cases t <;> simp [sampleMultD5]
    rw [hfilt, Finset.lcm_singleton]
    rfl
  obtain ⟨eRot⟩ := image_rep_of_degTwo_active hm ρ
    ⟨⟨0, by decide⟩, by rw [hmult]; simp [sampleMultD5]⟩
  have himg : Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 5) :=
    ⟨@Eq.ndrec ℕ (rotOrderLcm hm ρ) (fun n ↦ ρ.asGroupHom.range ≃* DihedralGroup n) eRot 5 hrot5⟩
  have hpos : 0 < Module.finrank ℂ (ModelSpace 5 sampleMultD5) := by rw [hdim]; omega
  exact ⟨hdim, hinv, hsym, halt, not_isDegenerateInvariantSpace hm ρ,
    infinite_nondegenerate_invariantForms_dihedral hm ρ hpos, himg⟩

/-- Joint non-vacuity check on even `DihedralGroup 6` (`m = 6`, degree `3`): evaluates the count of
degree-`3` representation classes (`28`), the count of non-isomorphic irreducible images
(`2 + 4 - 2 = 4`), and the invariant bilinear form dimensions on `erratum2bMult`. -/
theorem nonvacuity_d6_counts_and_forms :
    let hm : 1 ≤ 6 := by omega
    let ρ := modelRep 6 hm erratum2bMult
    Nat.card (RepClass ℂ (DihedralGroup 6) 3) = 28 ∧
      Nat.card (IrrepImageClass 6 hm) = 4 ∧
      Module.finrank ℂ (TauCeti.Representation.invariantForms ρ) = 2 ∧
      Module.finrank ℂ (TauCeti.Representation.symmetricInvariantForms ρ) = 2 ∧
      Module.finrank ℂ (TauCeti.Representation.alternatingInvariantForms ρ) = 0 := by
  intro hm ρ
  have hm3 : 3 ≤ 6 := by omega
  have hev : Even 6 := ⟨3, rfl⟩
  have hmult : multiplicity hm ρ = erratum2bMult :=
    funext (multiplicity_modelRep hm erratum2bMult)
  have hrep : Nat.card (RepClass ℂ (DihedralGroup 6) 3) = 28 := by
    rw [card_repClass_dihedral_even hm3 hev 3]
    decide
  have himg : Nat.card (IrrepImageClass 6 hm) = 4 := by
    rw [card_irrepImageClass hm3, card_center_dihedral_even hm3 hev]
    decide
  have hinv : Module.finrank ℂ (TauCeti.Representation.invariantForms ρ) = 2 := by
    rw [finrank_invariantForms hm ρ, hmult, sum_irrepIdx_even hev]
    have h2 : ∑ t : Fin 2, erratum2bMult (.degTwo t) ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      rfl
    rw [show (∑ t : Fin ((6 - 1) / 2), erratum2bMult (.degTwo t) ^ 2) = 1 from h2]
    rfl
  have hsym : Module.finrank ℂ (TauCeti.Representation.symmetricInvariantForms ρ) = 2 := by
    rw [finrank_symmetricInvariantForms hm ρ, hmult, sum_irrepIdx_even hev]
    simp [erratum2bMult, Fin.sum_univ_two]
  have halt : Module.finrank ℂ (TauCeti.Representation.alternatingInvariantForms ρ) = 0 := by
    rw [finrank_alternatingInvariantForms hm ρ, hmult, sum_irrepIdx_even hev]
    simp [erratum2bMult, Fin.sum_univ_two]
  exact ⟨hrep, himg, hinv, hsym, halt⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2103_01517
