module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Ogadoa
   Amassayoga, Babatunde Onasanya, Yuming Feng, "Existence theorem of finite Krasner
   hyperfields", arXiv:2104.08888 (v1), https://arxiv.org/abs/2104.08888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08888.Defs

import Mathlib.Algebra.Field.Rat

/-!
# Preliminaries on Hyperstructures, Krasner Hyperrings, and Hyperfields (`arXiv:2104.08888`)

This module formalizes Section 2 (`Definitions 2.1–2.8` and `Remark 2.5`) of Surdive Atamewoue
Tsafack, Ogadoa Amassayoga, Babatunde O. Onasanya, and Yuming Feng, *"Existence theorem of finite
Krasner hyperfields"* (`arXiv:2104.08888`), connecting the raw predicates in
`Papers.arxiv_2104_08888.Defs` with canonical `PaperLib.Algebra.Hyperstructure` typeclasses
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hypergroups and Marty hypergroups (`Definitions 2.1–2.3`)**:
   `isSemihypergroup_iff_isAssoc`, `isQuasihypergroup_iff_isReproductive`,
   `isHypergroup_iff_isMartyHypergroup`, `IsHypergroup.toAddMartyHypergroup`, and
   `addMartyHypergroup_isHypergroup`.
2. **Canonical hypergroups (`Definition 2.4`, `Remark 2.5`)**:
   `addCanonicalHypergroup_to_isCanonicalHypergroup`,
   `isCanonicalHypergroupToAddCanonicalHypergroup`, `addCanonicalHypergroup_iff`,
   `IsCanonicalHypergroup.isHypergroup`, `addGroup_discreteHyper_opposite_eq_neg`, and
   `addCommGroup_toAddCanonicalHypergroup_discrete`.
3. **Krasner hyperrings and hyperfields (`Definitions 2.6–2.8`)**:
   `mulZeroClass_zero_isBilaterallyAbsorbing`, `ring_zero_isBilaterallyAbsorbing`,
   `nonUnitalKrasnerHyperring_to_isKrasnerHyperring`,
   `isKrasnerHyperringToNonUnitalKrasnerHyperring`, `nonUnitalKrasnerHyperring_iff`,
   `commKrasnerHyperring_to_isCommKrasnerHyperring`,
   `isCommKrasnerHyperringToCommKrasnerHyperring`, `commKrasnerHyperring_iff`,
   `IsKrasnerHyperfield.nonzeroCommGroup`, `krasnerHyperfield_to_isKrasnerHyperfield`,
   `isKrasnerHyperfieldToKrasnerHyperfield`, `krasnerHyperfield_iff`, and the joint non-vacuity
   witness `preliminaries_defs_nonvacuous` on `DiscreteHyper ℚ`.
-/

public section

namespace Papers.arxiv_2104_08888

private theorem hyperAdd_eq_of_hadd_eq {R : Type*} {inst₁ inst₀ : HyperAdd R}
    (h : inst₁.hadd = inst₀.hadd) : inst₁ = inst₀ := by
  cases inst₁
  cases inst₀
  cases h
  rfl

private theorem mul_eq_of_mul_eq {R : Type*} {inst₁ inst₀ : Mul R}
    (h : inst₁.mul = inst₀.mul) : inst₁ = inst₀ := by
  cases inst₁
  cases inst₀
  cases h
  rfl

/-! ### Section 2.1: Hypergroupoids, Semihypergroups, Quasihypergroups, and Hypergroups -/

/-- A `[HyperAdd H]` carrier satisfies `IsSemihypergroup H` (`Definition 2.1`) if and only if
`H` is nonempty, `HyperAdd.hadd` is total, and `HyperAdd.hadd` is associative (`Hyperop.IsAssoc`).
(Totality is explicit on the right-hand side because `IsHypergroupoid H` bundles totality.) -/
theorem isSemihypergroup_iff_isAssoc (H : Type*) [HyperAdd H] :
    IsSemihypergroup H ↔
      Nonempty H ∧ Hyperop.IsTotal (HyperAdd.hadd (H := H)) ∧
        Hyperop.IsAssoc (HyperAdd.hadd (H := H)) :=
  and_assoc

/-- Over a hypergroupoid `(H, hH)`, `IsSemihypergroup H` (`Definition 2.1`) reduces directly to
`Hyperop.IsAssoc (HyperAdd.hadd (H := H))`. -/
theorem IsHypergroupoid.isSemihypergroup_iff_isAssoc {H : Type*} [HyperAdd H]
    (hH : IsHypergroupoid H) :
    IsSemihypergroup H ↔ Hyperop.IsAssoc (HyperAdd.hadd (H := H)) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hH, h⟩⟩

/-- A `[HyperAdd H]` carrier satisfies `IsQuasihypergroup H` (`Definition 2.2`) if and only if
`H` is nonempty, `HyperAdd.hadd` is total, and `HyperAdd.hadd` is reproductive
(`Hyperop.IsReproductive`). -/
theorem isQuasihypergroup_iff_isReproductive (H : Type*) [HyperAdd H] :
    IsQuasihypergroup H ↔
      Nonempty H ∧ Hyperop.IsTotal (HyperAdd.hadd (H := H)) ∧
        Hyperop.IsReproductive (HyperAdd.hadd (H := H)) :=
  and_assoc

/-- Over a hypergroupoid `(H, hH)`, `IsQuasihypergroup H` (`Definition 2.2`) reduces directly to
`Hyperop.IsReproductive (HyperAdd.hadd (H := H))`. -/
theorem IsHypergroupoid.isQuasihypergroup_iff_isReproductive {H : Type*} [HyperAdd H]
    (hH : IsHypergroupoid H) :
    IsQuasihypergroup H ↔ Hyperop.IsReproductive (HyperAdd.hadd (H := H)) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hH, h⟩⟩

/-- Exact equivalence between `IsHypergroup H` (`Definition 2.3`) and
`Nonempty H ∧ Hyperop.IsMartyHypergroup (HyperAdd.hadd (H := H))`. -/
theorem isHypergroup_iff_isMartyHypergroup (H : Type*) [HyperAdd H] :
    IsHypergroup H ↔ Nonempty H ∧ Hyperop.IsMartyHypergroup (HyperAdd.hadd (H := H)) := by
  refine ⟨fun ⟨⟨⟨hne, htot⟩, hassoc⟩, ⟨_, hreprod⟩⟩ ↦ ⟨hne, htot, hassoc, hreprod⟩, ?_⟩
  rintro ⟨hne, htot, hassoc, hreprod⟩
  exact ⟨⟨⟨hne, htot⟩, hassoc⟩, ⟨⟨hne, htot⟩, hreprod⟩⟩

/-- Every hypergroup `(H, hH)` (`Definition 2.3`) yields an `AddMartyHypergroup H` instance
extending the existing `HyperAdd H` instance. -/
@[instance_reducible] def IsHypergroup.toAddMartyHypergroup {H : Type*} [HyperAdd H]
    (hH : IsHypergroup H) : AddMartyHypergroup H where
  hadd_nonempty := hH.1.1.2
  hadd_assoc := hH.1.2
  reprod_left a := (hH.2.2 a).1
  reprod_right a := (hH.2.2 a).2

/-- Every nonempty `AddMartyHypergroup H` satisfies `IsHypergroup H` (`Definition 2.3`). -/
theorem addMartyHypergroup_isHypergroup (H : Type*) [AddMartyHypergroup H] [Nonempty H] :
    IsHypergroup H :=
  isHypergroup_iff_isMartyHypergroup H |>.mpr
    ⟨inferInstance, AddMartyHypergroup.isMartyHypergroup⟩

/-! ### Section 2.2: Canonical Hypergroups (`Definition 2.4`, `Remark 2.5`) -/

@[instance_reducible] private noncomputable def mkAddCanonicalHypergroup {R : Type*} [HyperAdd R]
    (htot : Hyperop.IsTotal (HyperAdd.hadd (H := R)))
    (hassoc : Hyperop.IsAssoc (HyperAdd.hadd (H := R)))
    (hcomm : Hyperop.IsComm (HyperAdd.hadd (H := R)))
    (z₀ : R)
    (hz₀_l : ∀ x : R, HyperAdd.hadd z₀ x = {x})
    (hopp : ∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x')
    (hrev : ∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
      z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y') :
    AddCanonicalHypergroup R := by
  classical
  let negFn : R → R := fun x ↦ Classical.choose (hopp x).exists
  have hneg_mem : ∀ x : R, z₀ ∈ HyperAdd.hadd x (negFn x) := fun x ↦
    Classical.choose_spec (hopp x).exists
  exact
    { hadd := HyperAdd.hadd
      zero := z₀
      neg := negFn
      hadd_nonempty := htot
      hadd_assoc := hassoc
      zero_hadd := hz₀_l
      hadd_zero := fun x ↦ (hcomm x z₀).trans (hz₀_l x)
      mem_hadd_rev := fun {x y z} hz ↦
        have h := hrev x y z (negFn x) (negFn y) (hneg_mem x) (hneg_mem y) hz
        ⟨h.2, h.1⟩
      hadd_comm := hcomm }

/-- Every `AddCanonicalHypergroup R` satisfies `IsCanonicalHypergroup R` (`Definition 2.4`). -/
theorem addCanonicalHypergroup_to_isCanonicalHypergroup (R : Type*) [AddCanonicalHypergroup R] :
    IsCanonicalHypergroup R := by
  refine ⟨Polygroup.hadd_nonempty, Polygroup.hadd_assoc, AddCanonicalHypergroup.hadd_comm, 0,
    Polygroup.zero_hadd, fun x ↦ ?_, fun x y z x' y' hx hy hz ↦ ?_⟩
  · exact ⟨-x, Polygroup.zero_mem_hadd_neg x, fun y hy ↦ Polygroup.zero_mem_hadd_iff.mp hy⟩
  · rw [Polygroup.zero_mem_hadd_iff] at hx hy
    subst hx hy
    have hrev := Polygroup.mem_hadd_rev hz
    exact ⟨hrev.2, hrev.1⟩

/-- Every `IsCanonicalHypergroup R` upgrades noncomputably to an `AddCanonicalHypergroup R`
instance whose hyperaddition agrees with `HyperAdd.hadd`. -/
noncomputable def isCanonicalHypergroupToAddCanonicalHypergroup {R : Type*} [HyperAdd R]
    (hR : IsCanonicalHypergroup R) :
    { inst : AddCanonicalHypergroup R // inst.hadd = HyperAdd.hadd } := by
  classical
  let z₀ := Classical.choose hR.2.2.2
  have hspec := Classical.choose_spec hR.2.2.2
  exact ⟨mkAddCanonicalHypergroup hR.1 hR.2.1 hR.2.2.1 z₀ hspec.1 hspec.2.1 hspec.2.2, rfl⟩

/-- Exact equivalence between `IsCanonicalHypergroup R` (`Definition 2.4`) and the existence of a
compatible `AddCanonicalHypergroup R` instance (`inst.hadd = HyperAdd.hadd`). -/
theorem addCanonicalHypergroup_iff (R : Type*) [HyperAdd R] :
    IsCanonicalHypergroup R ↔
      ∃ inst : AddCanonicalHypergroup R, inst.hadd = HyperAdd.hadd := by
  refine ⟨fun hR ↦ ?_, ?_⟩
  · obtain ⟨inst, hinst⟩ := isCanonicalHypergroupToAddCanonicalHypergroup hR
    exact ⟨inst, hinst⟩
  · rintro ⟨inst, hinst⟩
    exact hyperAdd_eq_of_hadd_eq hinst ▸ addCanonicalHypergroup_to_isCanonicalHypergroup R

/-- Every canonical hypergroup (`Definition 2.4`) is in particular a hypergroup
(`Definition 2.3`). -/
theorem IsCanonicalHypergroup.isHypergroup {R : Type*} [HyperAdd R]
    (hR : IsCanonicalHypergroup R) : IsHypergroup R := by
  rcases hR with ⟨htot, hassoc, hcomm, z₀, _, hopp, hrev⟩
  refine isHypergroup_iff_isMartyHypergroup R |>.mpr ⟨⟨z₀⟩, htot, hassoc, ?_⟩
  rw [Hyperop.isReproductive_iff_forall_exists]
  intro a b
  obtain ⟨a', ha'⟩ := (hopp a).exists
  obtain ⟨b', hb'⟩ := (hopp b).exists
  obtain ⟨u, hu⟩ := htot a' b
  have ha'_comm : z₀ ∈ HyperAdd.hadd a' a := (hcomm a a') ▸ ha'
  have hbu : b ∈ HyperAdd.hadd a u := (hrev a' b u a b' ha'_comm hb' hu).1
  exact ⟨⟨u, hbu⟩, ⟨u, (hcomm a u) ▸ hbu⟩⟩

/-- In any classical additive group `(G, +)` viewed via `DiscreteHyper G`, the hypergroup opposite
of `x` coincides with the group inverse `-x` (`Remark 2.5`). -/
theorem addGroup_discreteHyper_opposite_eq_neg (G : Type*) [AddGroup G] :
    (∀ x y : DiscreteHyper G, (0 : DiscreteHyper G) ∈ HyperAdd.hadd x y ↔ y = -x) ∧
      (∀ x : DiscreteHyper G, -x = ⟨-x.val⟩) ∧
      (∀ x y : DiscreteHyper G, HyperAdd.hadd x y = {⟨x.val + y.val⟩}) :=
  ⟨fun _ _ ↦ Polygroup.zero_mem_hadd_iff, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every classical abelian group `(G, +)` viewed via `DiscreteHyper G` forms a canonical
hypergroup whose opposites coincide with group inverses (`Remark 2.5`). -/
theorem addCommGroup_toAddCanonicalHypergroup_discrete (G : Type*) [AddCommGroup G] :
    IsCanonicalHypergroup (DiscreteHyper G) ∧
      (∀ x : DiscreteHyper G, -x = ⟨-x.val⟩) ∧
      (∀ x y : DiscreteHyper G, HyperAdd.hadd x y = {⟨x.val + y.val⟩}) :=
  ⟨addCanonicalHypergroup_to_isCanonicalHypergroup (DiscreteHyper G),
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ### Section 2.3: Absorbing Zero, Krasner Hyperrings, and Krasner Hyperfields -/

/-- In any multiplication-with-zero structure `(R, ·, 0)`, `0` is bilaterally absorbing
(`Definition 2.6`). -/
theorem mulZeroClass_zero_isBilaterallyAbsorbing (R : Type*) [MulZeroClass R] :
    IsBilaterallyAbsorbing (R := R) (· * ·) 0 :=
  fun x ↦ ⟨mul_zero x, zero_mul x⟩

/-- In any ring `(R, +, ·)`, `0` is bilaterally absorbing (`Definition 2.6`). -/
theorem ring_zero_isBilaterallyAbsorbing (R : Type*) [Ring R] :
    IsBilaterallyAbsorbing (R := R) (· * ·) 0 :=
  mulZeroClass_zero_isBilaterallyAbsorbing R

@[instance_reducible] private noncomputable def mkNonUnitalKrasnerHyperring {R : Type*}
    [HyperAdd R] [Mul R]
    (htot : Hyperop.IsTotal (HyperAdd.hadd (H := R)))
    (hassoc : Hyperop.IsAssoc (HyperAdd.hadd (H := R)))
    (hcomm : Hyperop.IsComm (HyperAdd.hadd (H := R)))
    (z₀ : R)
    (hz₀_l : ∀ x : R, HyperAdd.hadd z₀ x = {x})
    (hopp : ∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x')
    (hrev : ∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
      z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y')
    (hmul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c))
    (habs : IsBilaterallyAbsorbing (R := R) (· * ·) z₀)
    (hdist : Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·)) :
    NonUnitalKrasnerHyperring R :=
  { mkAddCanonicalHypergroup htot hassoc hcomm z₀ hz₀_l hopp hrev with
    mul := (· * ·)
    mul_assoc := hmul_assoc
    zero_mul := fun a ↦ (habs a).2
    mul_zero := fun a ↦ (habs a).1
    mul_hadd := hdist.1
    hadd_mul := hdist.2 }

@[instance_reducible] private noncomputable def mkCommKrasnerHyperring {R : Type*}
    [HyperAdd R] [Mul R]
    (htot : Hyperop.IsTotal (HyperAdd.hadd (H := R)))
    (hassoc : Hyperop.IsAssoc (HyperAdd.hadd (H := R)))
    (hcomm : Hyperop.IsComm (HyperAdd.hadd (H := R)))
    (z₀ u₁ : R)
    (hz₀_l : ∀ x : R, HyperAdd.hadd z₀ x = {x})
    (hopp : ∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x')
    (hrev : ∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
      z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y')
    (hmul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c))
    (habs : IsBilaterallyAbsorbing (R := R) (· * ·) z₀)
    (hdist : Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·))
    (hmul_comm : ∀ a b : R, a * b = b * a)
    (hone : ∀ a : R, u₁ * a = a ∧ a * u₁ = a) :
    CommKrasnerHyperring R :=
  { mkNonUnitalKrasnerHyperring htot hassoc hcomm z₀ hz₀_l hopp hrev
      hmul_assoc habs hdist with
    one := u₁
    one_mul := fun a ↦ (hone a).1
    mul_one := fun a ↦ (hone a).2
    mul_comm := hmul_comm }

/-- Every `NonUnitalKrasnerHyperring R` satisfies `IsKrasnerHyperring R` (`Definition 2.7`). -/
theorem nonUnitalKrasnerHyperring_to_isKrasnerHyperring (R : Type*)
    [NonUnitalKrasnerHyperring R] : IsKrasnerHyperring R := by
  refine ⟨Polygroup.hadd_nonempty, Polygroup.hadd_assoc, AddCanonicalHypergroup.hadd_comm, 0,
    Polygroup.zero_hadd, fun x ↦ ?_, fun x y z x' y' hx hy hz ↦ ?_, mul_assoc,
    fun x ↦ ⟨mul_zero x, zero_mul x⟩, NonUnitalKrasnerHyperring.isDistributive⟩
  · exact ⟨-x, Polygroup.zero_mem_hadd_neg x, fun y hy ↦ Polygroup.zero_mem_hadd_iff.mp hy⟩
  · rw [Polygroup.zero_mem_hadd_iff] at hx hy
    subst hx hy
    have hrev := Polygroup.mem_hadd_rev hz
    exact ⟨hrev.2, hrev.1⟩

/-- Every `IsKrasnerHyperring R` upgrades noncomputably to a `NonUnitalKrasnerHyperring R`
instance whose operations agree with `HyperAdd.hadd` and `(· * ·)`. -/
noncomputable def isKrasnerHyperringToNonUnitalKrasnerHyperring {R : Type*}
    [HyperAdd R] [Mul R] (hR : IsKrasnerHyperring R) :
    { inst : NonUnitalKrasnerHyperring R // inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) } := by
  classical
  let z₀ := Classical.choose hR.2.2.2
  have hspec := Classical.choose_spec hR.2.2.2
  exact ⟨mkNonUnitalKrasnerHyperring hR.1 hR.2.1 hR.2.2.1 z₀ hspec.1 hspec.2.1 hspec.2.2.1
    hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2, rfl, rfl⟩

/-- Exact equivalence between `IsKrasnerHyperring R` (`Definition 2.7`) and the existence of a
compatible `NonUnitalKrasnerHyperring R` instance. -/
theorem nonUnitalKrasnerHyperring_iff (R : Type*) [HyperAdd R] [Mul R] :
    IsKrasnerHyperring R ↔
      ∃ inst : NonUnitalKrasnerHyperring R, inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) := by
  refine ⟨fun hR ↦ ?_, ?_⟩
  · obtain ⟨inst, hinst⟩ := isKrasnerHyperringToNonUnitalKrasnerHyperring hR
    exact ⟨inst, hinst⟩
  · rintro ⟨inst, hadd_eq, hmul_eq⟩
    have h := @nonUnitalKrasnerHyperring_to_isKrasnerHyperring R inst
    have h' : @IsKrasnerHyperring R ‹HyperAdd R› inst.toMul :=
      hyperAdd_eq_of_hadd_eq hadd_eq ▸ h
    exact mul_eq_of_mul_eq hmul_eq ▸ h'

/-- Every `CommKrasnerHyperring R` satisfies `IsCommKrasnerHyperring R`. -/
theorem commKrasnerHyperring_to_isCommKrasnerHyperring (R : Type*) [CommKrasnerHyperring R] :
    IsCommKrasnerHyperring R :=
  ⟨nonUnitalKrasnerHyperring_to_isKrasnerHyperring R, mul_comm,
    1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩

/-- Every `IsCommKrasnerHyperring R` upgrades noncomputably to a `CommKrasnerHyperring R`
instance whose operations agree with `HyperAdd.hadd` and `(· * ·)`. -/
noncomputable def isCommKrasnerHyperringToCommKrasnerHyperring {R : Type*}
    [HyperAdd R] [Mul R] (hR : IsCommKrasnerHyperring R) :
    { inst : CommKrasnerHyperring R // inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) } := by
  classical
  let z₀ := Classical.choose hR.1.2.2.2
  have hspec := Classical.choose_spec hR.1.2.2.2
  let u₁ := Classical.choose hR.2.2
  have hone := Classical.choose_spec hR.2.2
  exact ⟨mkCommKrasnerHyperring hR.1.1 hR.1.2.1 hR.1.2.2.1 z₀ u₁ hspec.1 hspec.2.1
    hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2 hR.2.1 hone, rfl, rfl⟩

/-- Exact equivalence between `IsCommKrasnerHyperring R` and the existence of a compatible
`CommKrasnerHyperring R` instance. -/
theorem commKrasnerHyperring_iff (R : Type*) [HyperAdd R] [Mul R] :
    IsCommKrasnerHyperring R ↔
      ∃ inst : CommKrasnerHyperring R, inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) := by
  refine ⟨fun hR ↦ ?_, ?_⟩
  · obtain ⟨inst, hinst⟩ := isCommKrasnerHyperringToCommKrasnerHyperring hR
    exact ⟨inst, hinst⟩
  · rintro ⟨inst, hadd_eq, hmul_eq⟩
    have h := @commKrasnerHyperring_to_isCommKrasnerHyperring R inst
    have h' : @IsCommKrasnerHyperring R ‹HyperAdd R› inst.toMul :=
      hyperAdd_eq_of_hadd_eq hadd_eq ▸ h
    exact mul_eq_of_mul_eq hmul_eq ▸ h'

/-- In any Krasner hyperfield `(R, hK)` (`Definition 2.8`), the nonzero elements
`{x : R // x ≠ Classical.choose hK.2.2.2}` form a commutative multiplicative group `CommGroup`. -/
@[instance_reducible] noncomputable def IsKrasnerHyperfield.nonzeroCommGroup {R : Type*}
    [HyperAdd R] [Mul R] (hK : IsKrasnerHyperfield R) :
    CommGroup {x : R // x ≠ Classical.choose hK.2.2.2} := by
  classical
  let z₀ := Classical.choose hK.2.2.2
  have hspec₀ := Classical.choose_spec hK.2.2.2
  let u₁ := Classical.choose hspec₀
  have hspec := Classical.choose_spec hspec₀
  have hassoc := hspec.2.2.2.1
  have hcomm := hspec.2.2.2.2.2.2.1
  have hone := hspec.2.2.2.2.2.2.2.1
  have hu₁_ne := hspec.2.2.2.2.2.2.2.2.1
  have hclosed := hspec.2.2.2.2.2.2.2.2.2.1
  have hinv := hspec.2.2.2.2.2.2.2.2.2.2
  let _ : Mul {x : R // x ≠ z₀} := ⟨fun x y ↦ ⟨x.1 * y.1, hclosed x.1 y.1 x.2 y.2⟩⟩
  let _ : One {x : R // x ≠ z₀} := ⟨⟨u₁, hu₁_ne⟩⟩
  let invFn : {x : R // x ≠ z₀} → {x : R // x ≠ z₀} := fun x ↦
    ⟨Classical.choose (hinv x.1 x.2), (Classical.choose_spec (hinv x.1 x.2)).1⟩
  exact
    { mul := (· * ·)
      one := 1
      inv := invFn
      mul_assoc := fun a b c ↦ Subtype.ext (hassoc a.1 b.1 c.1)
      one_mul := fun a ↦ Subtype.ext (hone a.1).1
      mul_one := fun a ↦ Subtype.ext (hone a.1).2
      inv_mul_cancel := fun x ↦ Subtype.ext (Classical.choose_spec (hinv x.1 x.2)).2.2
      mul_comm := fun a b ↦ Subtype.ext (hcomm a.1 b.1) }

/-- Every `KrasnerHyperfield K` satisfies `IsKrasnerHyperfield K` (`Definition 2.8`). -/
theorem krasnerHyperfield_to_isKrasnerHyperfield (K : Type*) [KrasnerHyperfield K] :
    IsKrasnerHyperfield K := by
  refine ⟨Polygroup.hadd_nonempty, Polygroup.hadd_assoc, AddCanonicalHypergroup.hadd_comm, 0, 1,
    Polygroup.zero_hadd, fun x ↦ ?_, fun x y z x' y' hx hy hz ↦ ?_, mul_assoc,
    fun x ↦ ⟨mul_zero x, zero_mul x⟩, NonUnitalKrasnerHyperring.isDistributive (R := K),
    mul_comm, fun a ↦ ⟨one_mul a, mul_one a⟩, one_ne_zero,
    fun _ _ hx hy ↦ mul_ne_zero hx hy,
    fun x hx ↦ ⟨x⁻¹, inv_ne_zero hx, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩⟩
  · exact ⟨-x, Polygroup.zero_mem_hadd_neg x, fun y hy ↦ Polygroup.zero_mem_hadd_iff.mp hy⟩
  · rw [Polygroup.zero_mem_hadd_iff] at hx hy
    subst hx hy
    have hrev := Polygroup.mem_hadd_rev hz
    exact ⟨hrev.2, hrev.1⟩

/-- Every `IsKrasnerHyperfield R` upgrades noncomputably to a `KrasnerHyperfield R` instance
whose operations agree with `HyperAdd.hadd` and `(· * ·)`. -/
noncomputable def isKrasnerHyperfieldToKrasnerHyperfield {R : Type*} [HyperAdd R] [Mul R]
    (hK : IsKrasnerHyperfield R) :
    { inst : KrasnerHyperfield R // inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) } := by
  classical
  let z₀ := Classical.choose hK.2.2.2
  have hspec₀ := Classical.choose_spec hK.2.2.2
  let u₁ := Classical.choose hspec₀
  have hspec := Classical.choose_spec hspec₀
  let invFn : R → R := fun x ↦
    if hx : x = z₀ then z₀ else Classical.choose (hspec.2.2.2.2.2.2.2.2.2.2 x hx)
  have hinv_zero : invFn z₀ = z₀ := by
    dsimp [invFn]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hmul_inv : ∀ x : R, x ≠ z₀ → x * invFn x = u₁ := fun x hx ↦ by
    dsimp [invFn]
    split_ifs with h
    · exact absurd h hx
    · exact (Classical.choose_spec (hspec.2.2.2.2.2.2.2.2.2.2 x hx)).2.1
  let instComm := mkCommKrasnerHyperring hK.1 hK.2.1 hK.2.2.1 z₀ u₁
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1
    hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1
  let inst : KrasnerHyperfield R :=
    { instComm with
      inv := invFn
      exists_pair_ne := ⟨u₁, z₀, hspec.2.2.2.2.2.2.2.2.1⟩
      inv_zero := hinv_zero
      mul_inv_cancel := hmul_inv }
  exact ⟨inst, rfl, rfl⟩

/-- Exact equivalence between `IsKrasnerHyperfield R` (`Definition 2.8`) and the existence of a
compatible `KrasnerHyperfield R` instance. -/
theorem krasnerHyperfield_iff (R : Type*) [HyperAdd R] [Mul R] :
    IsKrasnerHyperfield R ↔
      ∃ inst : KrasnerHyperfield R, inst.hadd = HyperAdd.hadd ∧ inst.mul = (· * ·) := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨inst, hinst⟩ := isKrasnerHyperfieldToKrasnerHyperfield hK
    exact ⟨inst, hinst⟩
  · rintro ⟨inst, hadd_eq, hmul_eq⟩
    have h := @krasnerHyperfield_to_isKrasnerHyperfield R inst
    have h' : @IsKrasnerHyperfield R ‹HyperAdd R› inst.toMul :=
      hyperAdd_eq_of_hadd_eq hadd_eq ▸ h
    exact mul_eq_of_mul_eq hmul_eq ▸ h'

/-- Non-vacuity witness showing that `DiscreteHyper ℚ` satisfies every algebraic predicate in
`Papers.arxiv_2104_08888.Defs` (`IsHypergroupoid` through `IsKrasnerHyperfield`). -/
theorem preliminaries_defs_nonvacuous :
    IsHypergroupoid (DiscreteHyper ℚ) ∧
      IsSemihypergroup (DiscreteHyper ℚ) ∧
        IsQuasihypergroup (DiscreteHyper ℚ) ∧
          IsHypergroup (DiscreteHyper ℚ) ∧
            IsCanonicalHypergroup (DiscreteHyper ℚ) ∧
              IsBilaterallyAbsorbing (R := DiscreteHyper ℚ) (· * ·) 0 ∧
                IsKrasnerHyperring (DiscreteHyper ℚ) ∧
                  IsCommKrasnerHyperring (DiscreteHyper ℚ) ∧
                    IsKrasnerHyperfield (DiscreteHyper ℚ) := by
  have hHypergroup : IsHypergroup (DiscreteHyper ℚ) :=
    addMartyHypergroup_isHypergroup (DiscreteHyper ℚ)
  exact
    ⟨hHypergroup.1.1,
      hHypergroup.1,
      hHypergroup.2,
      hHypergroup,
      addCanonicalHypergroup_to_isCanonicalHypergroup (DiscreteHyper ℚ),
      fun x ↦ ⟨mul_zero x, zero_mul x⟩,
      nonUnitalKrasnerHyperring_to_isKrasnerHyperring (DiscreteHyper ℚ),
      commKrasnerHyperring_to_isCommKrasnerHyperring (DiscreteHyper ℚ),
      krasnerHyperfield_to_isKrasnerHyperfield (DiscreteHyper ℚ)⟩

end Papers.arxiv_2104_08888
