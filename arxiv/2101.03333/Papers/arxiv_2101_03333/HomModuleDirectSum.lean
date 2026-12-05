module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.DFinsupp.Defs
public import Papers.arxiv_2101_03333.HomSubmodule

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Direct Sums, Simple Hom-Modules, and Semisimple Hom-Modules

Formalization of the direct-sum, simple, and semisimple module/ring definitions in Section 8 of
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and Esmael Peyghan, *Free Hom-groups,
Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`, `main.tex`,
lines 2797–2822, 2848–2850).

## Main declarations

- `Prod.instLeftHomModule`, `HomModuleHom.fst`, `HomModuleHom.snd`, `HomModuleHom.inl`,
  `HomModuleHom.inr`, `HomModuleHom.prod`, `HomModuleEquiv.prodCongr`,
  `HomModuleHom.addCompat`, `homModuleHom_rawAdd_counterexample`: finite direct sums of left
  Hom-modules (Section 8) and the twisted addition map.
- `HomModuleDirectSum`: arbitrary indexed direct sums `Π₀ i, F i` of zero-closed left
  Hom-modules, with `singleHom`, `projHom`, `sumHom`, `mapRangeEquiv`, and `reindexEquiv`.
- `IsSimpleHomModule`, `IsSemisimpleHomModule`, `IsSimpleHomRing`, `IsSemisimpleHomRing`,
  `HomModuleEquiv.isSimpleHomModule_iff`, `HomModuleEquiv.isSemisimpleHomModule_iff`,
  `IsSimpleHomModule.isSemisimpleHomModule`, `IsSemisimpleHomModule.prod`: definitions,
  invariance under isomorphism, and closure properties.

## Source correspondence

- Section 8: `Prod.instLeftHomModule`, `Prod.smul_hom_fst`, `Prod.smul_hom_snd`,
  `HomModuleHom.addCompat`, `IsSimpleHomModule`, `IsSemisimpleHomModule`, `IsSimpleHomRing`,
  `IsSemisimpleHomRing`.

## Formalization Notes

- None for these definitions; note that raw addition `(m, n) ↦ m + n` on `M × M` fails to be
  `A`-Hom-linear when `α_A ≠ id` (`homModuleHom_rawAdd_counterexample`), while the twisted map
  `(m, n) ↦ β_M⁻¹(m + n)` (`HomModuleHom.addCompat`) is `A`-Hom-linear for regular
  `α`-Hom-modules. Also `IsSimpleHomModule` and `IsSemisimpleHomModule` are preserved by
  `HomModuleEquiv` when negation is preserved (e.g. for regular modules).
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-! ### Finite Direct Sums of Left Hom-Modules -/

section ProdLeftHomModule

section ProdInstance

variable {A : Type u} {M : Type v} {N : Type w}
  [UnitaryHomRingType1 A]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]

/-- Componentwise left Hom-module structure on `M × N` (`\label{mod1}`–`\label{mod4}`). -/
instance Prod.instLeftHomModule : LeftHomModule A (M × N) where
  smul a p := (a • p.1, a • p.2)
  left_smul_add a p q := Prod.ext
    (LeftHomModule.left_smul_add a p.1 q.1) (LeftHomModule.left_smul_add a p.2 q.2)
  add_smul_twist a b p := Prod.ext
    (LeftHomModule.add_smul_twist a b p.1) (LeftHomModule.add_smul_twist a b p.2)
  mul_smul_twist a b p := Prod.ext
    (LeftHomModule.mul_smul_twist a b p.1) (LeftHomModule.mul_smul_twist a b p.2)
  one_smul_hom p := Prod.ext
    (LeftHomModule.one_smul_hom p.1) (LeftHomModule.one_smul_hom p.2)

@[simp] theorem Prod.smul_hom_fst (a : A) (p : M × N) : (a • p).1 = a • p.1 := rfl
@[simp] theorem Prod.smul_hom_snd (a : A) (p : M × N) : (a • p).2 = a • p.2 := rfl

@[simp] theorem Prod.mk_smul_mk (a : A) (m : M) (n : N) :
    a • (m, n) = (a • m, a • n) := rfl

end ProdInstance

/-- First projection `M × N →ₗₕ[A] M`. -/
@[expose] def HomModuleHom.fst (A : Type u) (M : Type v) (N : Type w)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N] : M × N →ₗₕ[A] M where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_twist' _ := rfl
  map_smul' _ _ := rfl

/-- Second projection `M × N →ₗₕ[A] N`. -/
@[expose] def HomModuleHom.snd (A : Type u) (M : Type v) (N : Type w)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N] : M × N →ₗₕ[A] N where
  toFun := Prod.snd
  map_add' _ _ := rfl
  map_twist' _ := rfl
  map_smul' _ _ := rfl

/-- Left inclusion `M →ₗₕ[A] M × N` when `N` is regular over an `α`-Hom-ring. -/
@[expose] def HomModuleHom.inl (A : Type u) (M : Type v) (N : Type w)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N] :
    M →ₗₕ[A] M × N where
  toFun m := (m, 0)
  map_add' _ _ := Prod.ext rfl (by simp)
  map_twist' _ := Prod.ext rfl (by simp)
  map_smul' a _ := Prod.ext rfl (by simp)

/-- Right inclusion `N →ₗₕ[A] M × N` when `M` is regular over an `α`-Hom-ring. -/
@[expose] def HomModuleHom.inr (A : Type u) (M : Type v) (N : Type w)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N] :
    N →ₗₕ[A] M × N where
  toFun n := (0, n)
  map_add' _ _ := Prod.ext (by simp) rfl
  map_twist' _ := Prod.ext (by simp) rfl
  map_smul' a _ := Prod.ext (by simp) rfl

section Ops

variable {A : Type u} {M : Type v} {N : Type w}
  [UnitaryHomRingType1 A]
  [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
  [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]

@[simp] theorem HomModuleHom.fst_apply (p : M × N) : HomModuleHom.fst A M N p = p.1 := rfl
@[simp] theorem HomModuleHom.snd_apply (p : M × N) : HomModuleHom.snd A M N p = p.2 := rfl

@[simp] theorem HomModuleHom.inl_apply [IsAlphaHomRingType1 A] [IsRegularAddHomGroup N] (m : M) :
    HomModuleHom.inl A M N m = (m, 0) := rfl

@[simp] theorem HomModuleHom.inr_apply [IsAlphaHomRingType1 A] [IsRegularAddHomGroup M] (n : N) :
    HomModuleHom.inr A M N n = (0, n) := rfl

/-- Pairing `K →ₗₕ[A] M × N` of two Hom-module homomorphisms. -/
@[expose] def HomModuleHom.prod {K : Type*}
    [AddHomGroup K] [IsAddCommHomGroup K] [LeftHomModule A K]
    (f : K →ₗₕ[A] M) (g : K →ₗₕ[A] N) : K →ₗₕ[A] M × N where
  toFun x := (f x, g x)
  map_add' x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_twist' x := Prod.ext (f.map_twist x) (g.map_twist x)
  map_smul' a x := Prod.ext (f.map_smul a x) (g.map_smul a x)

@[simp] theorem HomModuleHom.prod_apply {K : Type*}
    [AddHomGroup K] [IsAddCommHomGroup K] [LeftHomModule A K]
    (f : K →ₗₕ[A] M) (g : K →ₗₕ[A] N) (x : K) :
    HomModuleHom.prod f g x = (f x, g x) := rfl

end Ops

/-- Product equivalence `M₁ × N₁ ≃ₗₕ[A] M₂ × N₂` from component equivalences. -/
@[expose] def HomModuleEquiv.prodCongr {A : Type u} {M₁ M₂ N₁ N₂ : Type*}
    [UnitaryHomRingType1 A]
    [AddHomGroup M₁] [IsAddCommHomGroup M₁] [LeftHomModule A M₁]
    [AddHomGroup M₂] [IsAddCommHomGroup M₂] [LeftHomModule A M₂]
    [AddHomGroup N₁] [IsAddCommHomGroup N₁] [LeftHomModule A N₁]
    [AddHomGroup N₂] [IsAddCommHomGroup N₂] [LeftHomModule A N₂]
    (e₁ : M₁ ≃ₗₕ[A] M₂) (e₂ : N₁ ≃ₗₕ[A] N₂) : M₁ × N₁ ≃ₗₕ[A] M₂ × N₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (e₁.map_add p.1 q.1) (e₂.map_add p.2 q.2)
  map_twist' p := Prod.ext (e₁.map_twist p.1) (e₂.map_twist p.2)
  map_smul' a p := Prod.ext (e₁.map_smul a p.1) (e₂.map_smul a p.2)

@[simp] theorem HomModuleEquiv.prodCongr_apply {A : Type u} {M₁ M₂ N₁ N₂ : Type*}
    [UnitaryHomRingType1 A]
    [AddHomGroup M₁] [IsAddCommHomGroup M₁] [LeftHomModule A M₁]
    [AddHomGroup M₂] [IsAddCommHomGroup M₂] [LeftHomModule A M₂]
    [AddHomGroup N₁] [IsAddCommHomGroup N₁] [LeftHomModule A N₁]
    [AddHomGroup N₂] [IsAddCommHomGroup N₂] [LeftHomModule A N₂]
    (e₁ : M₁ ≃ₗₕ[A] M₂) (e₂ : N₁ ≃ₗₕ[A] N₂) (p : M₁ × N₁) :
    HomModuleEquiv.prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- On a regular left Hom-module `M` over a unitary `α`-Hom-ring `A`, the compatible addition
`(m, n) ↦ β_M⁻¹(m + n)` is a Hom-module homomorphism `M × M →ₗₕ[A] M`. -/
@[expose] noncomputable def HomModuleHom.addCompat (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M] :
    M × M →ₗₕ[A] M where
  toFun p := (⟨p.1⟩ + ⟨p.2⟩ : RegularCompatAddGroup M).val
  map_add' p q := by
    apply AddHomGroup.twist_injective
    simp only [RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm,
      Prod.fst_add_hom, Prod.snd_add_hom, AddHomGroup.map_add_twist]
    exact AddHomGroup.add_add_add_comm p.1 q.1 p.2 q.2
  map_twist' p := by
    apply AddHomGroup.twist_injective
    simp only [RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm,
      Prod.fst_add_twist, Prod.snd_add_twist, AddHomGroup.map_add_twist]
  map_smul' a p := by
    apply AddHomGroup.twist_injective
    simp only [RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm,
      Prod.smul_hom_fst, Prod.smul_hom_snd, LeftHomModule.twist_smul]
    exact (LeftHomModule.left_smul_add a p.1 p.2).symm

@[simp] theorem HomModuleHom.addCompat_apply {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (p : M × M) :
    HomModuleHom.addCompat A M p = (⟨p.1⟩ + ⟨p.2⟩ : RegularCompatAddGroup M).val := rfl

/-- Raw addition `(m, n) ↦ m + n` on `M × M` need not preserve `A`-scalar multiplication when
`α_A ≠ id`. -/
theorem homModuleHom_rawAdd_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A) (a m n : A),
      (a • (m, n)).1 + (a • (m, n)).2 ≠ a • (m + n) := by
  let swapEquiv : (ℤ × ℤ) ≃+* (ℤ × ℤ) :=
    { toFun := Prod.swap, invFun := Prod.swap
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  let A := TwistHomRingType1 swapEquiv.toRingHom swapEquiv.toRingHom
  refine ⟨A, inferInstance, inferInstance, inferInstance, ⟨(1, 0)⟩, ⟨(1, 0)⟩, ⟨(0, 0)⟩,
    fun h => ?_⟩
  have hv := congrArg (fun x : A => x.val.1) h
  change ((swapEquiv (swapEquiv ((1, 0) * (1, 0)) + swapEquiv ((1, 0) * (0, 0)))).1 : ℤ) =
    (swapEquiv ((1, 0) * swapEquiv ((1, 0) + (0, 0)))).1 at hv
  simp [swapEquiv] at hv

end ProdLeftHomModule

/-! ### Arbitrary Direct Sums of Zero-Closed Left Hom-Modules -/

section ArbitraryDirectSum

/-- Arbitrary direct sum `⨁ i, F i` of left `A`-Hom-modules satisfying `-(0 : F i) = 0` and
`a • (0 : F i) = 0`. -/
@[ext]
structure HomModuleDirectSum (A : Type u) {ι : Type w} (F : ι → Type v)
    [UnitaryHomRingType1 A] [∀ i, AddHomGroup (F i)] [∀ i, IsAddCommHomGroup (F i)]
    [∀ i, LeftHomModule A (F i)]
    (hneg : ∀ i, -(0 : F i) = 0)
    (hsmul : ∀ i (a : A), a • (0 : F i) = 0) : Type max w v where
  /-- Underlying finitely supported dependent function. -/
  val : Π₀ i, F i

namespace HomModuleDirectSum

section Algebra

variable {A : Type u} {ι : Type w} {F : ι → Type v}
  [UnitaryHomRingType1 A] [∀ i, AddHomGroup (F i)] [∀ i, IsAddCommHomGroup (F i)]
  [∀ i, LeftHomModule A (F i)]
  {hneg : ∀ i, -(0 : F i) = 0} {hsmul : ∀ i (a : A), a • (0 : F i) = 0}

instance instAdd : Add (HomModuleDirectSum A F hneg hsmul) :=
  ⟨fun x y => ⟨DFinsupp.zipWith (fun _ a b => a + b)
    (fun i => by rw [AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]) x.val y.val⟩⟩

instance instZero : Zero (HomModuleDirectSum A F hneg hsmul) := ⟨⟨0⟩⟩

instance instNeg : Neg (HomModuleDirectSum A F hneg hsmul) :=
  ⟨fun x => ⟨DFinsupp.mapRange (fun _ => Neg.neg) hneg x.val⟩⟩

instance instSMul : SMul A (HomModuleDirectSum A F hneg hsmul) :=
  ⟨fun a x => ⟨DFinsupp.mapRange (fun _ m => a • m) (fun i => hsmul i a) x.val⟩⟩

@[simp] theorem val_add (x y : HomModuleDirectSum A F hneg hsmul) (i : ι) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp] theorem val_zero (i : ι) :
    (0 : HomModuleDirectSum A F hneg hsmul).val i = 0 := rfl

@[simp] theorem val_neg (x : HomModuleDirectSum A F hneg hsmul) (i : ι) :
    (-x).val i = -(x.val i) := rfl

@[simp] theorem val_smul (a : A) (x : HomModuleDirectSum A F hneg hsmul) (i : ι) :
    (a • x).val i = a • x.val i := rfl

private lemma iterate_twistStep (n : ℕ) (x : HomModuleDirectSum A F hneg hsmul) (i : ι) :
    ((fun u : HomModuleDirectSum A F hneg hsmul =>
      (⟨DFinsupp.mapRange (fun _ => AddHomGroup.twist) (fun _ => AddHomGroup.map_zero_twist)
        u.val⟩ : HomModuleDirectSum A F hneg hsmul))^[n] x).val i =
      AddHomGroup.twist^[n] (x.val i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

instance instAddHomGroup : AddHomGroup (HomModuleDirectSum A F hneg hsmul) where
  twist x := ⟨DFinsupp.mapRange (fun _ => AddHomGroup.twist)
    (fun _ => AddHomGroup.map_zero_twist) x.val⟩
  add_hom_assoc a b c := by
    ext i; exact AddHomGroup.add_hom_assoc_eq (a.val i) (b.val i) (c.val i)
  map_add a b := by
    ext i; exact AddHomGroup.map_add_twist (a.val i) (b.val i)
  add_zero a := by
    ext i; exact AddHomGroup.add_zero_eq (a.val i)
  zero_add a := by
    ext i; exact AddHomGroup.zero_add_eq (a.val i)
  map_zero := by ext i; exact AddHomGroup.map_zero_twist
  add_neg_rev a b := by
    ext i; exact AddHomGroup.add_neg_rev_eq (a.val i) (b.val i)
  exists_neg_index x := by
    classical
    refine ⟨x.val.support.sup (fun i => AddHomGroup.negIndex (x.val i)), ?_, ?_⟩
    · ext i
      rw [iterate_twistStep]
      change AddHomGroup.twist^[x.val.support.sup _] (x.val i + -(x.val i)) = 0
      by_cases hi : i ∈ x.val.support
      · exact AddHomGroup.twist_add_neg_eq_zero_of_le
          (Finset.le_sup (f := fun i => AddHomGroup.negIndex (x.val i)) hi)
      · rw [DFinsupp.notMem_support_iff.mp hi, hneg i, AddHomGroup.add_zero_eq,
          AddHomGroup.map_zero_twist, AddHomGroup.iterate_twist_zero]
    · ext i
      rw [iterate_twistStep]
      change AddHomGroup.twist^[x.val.support.sup _] (-(x.val i) + x.val i) = 0
      by_cases hi : i ∈ x.val.support
      · exact AddHomGroup.twist_neg_add_eq_zero_of_le
          (Finset.le_sup (f := fun i => AddHomGroup.negIndex (x.val i)) hi)
      · rw [DFinsupp.notMem_support_iff.mp hi, hneg i, AddHomGroup.add_zero_eq,
          AddHomGroup.map_zero_twist, AddHomGroup.iterate_twist_zero]

@[simp] theorem val_twist (x : HomModuleDirectSum A F hneg hsmul) (i : ι) :
    (AddHomGroup.twist x).val i = AddHomGroup.twist (x.val i) := rfl

instance instIsAddCommHomGroup : IsAddCommHomGroup (HomModuleDirectSum A F hneg hsmul) where
  add_comm x y := by ext i; exact AddHomGroup.add_comm_eq (x.val i) (y.val i)

instance instLeftHomModule : LeftHomModule A (HomModuleDirectSum A F hneg hsmul) where
  smul := (· • ·)
  left_smul_add a x y := by ext i; exact LeftHomModule.left_smul_add a (x.val i) (y.val i)
  add_smul_twist a b x := by ext i; exact LeftHomModule.add_smul_twist a b (x.val i)
  mul_smul_twist a b x := by ext i; exact LeftHomModule.mul_smul_twist a b (x.val i)
  one_smul_hom x := by ext i; exact LeftHomModule.one_smul_hom (x.val i)

instance instIsRegularAddHomGroup [∀ i, IsRegularAddHomGroup (F i)] :
    IsRegularAddHomGroup (HomModuleDirectSum A F hneg hsmul) where
  bijective_twist := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · ext i; exact AddHomGroup.twist_injective (congrArg (fun z => z.val i) h)
    · refine ⟨⟨DFinsupp.mapRange (fun i => (AddHomGroup.twistEquiv (F i)).symm)
        (fun i => AddHomGroup.twistEquiv_symm_zero) y.val⟩, ?_⟩
      ext i; exact AddHomGroup.twist_twistEquiv_symm (y.val i)

/-- Canonical `i`-th inclusion `F i →ₗₕ[A] HomModuleDirectSum A F hneg hsmul`. -/
@[expose] def singleHom [DecidableEq ι] (i : ι) :
    F i →ₗₕ[A] HomModuleDirectSum A F hneg hsmul where
  toFun m := ⟨DFinsupp.single i m⟩
  map_add' x y := by
    ext j
    by_cases hj : i = j
    · subst hj; simp [DFinsupp.single_apply]
    · simp [DFinsupp.single_apply, hj]
  map_twist' x := by
    ext j
    by_cases hj : i = j
    · subst hj; simp [DFinsupp.single_apply]
    · simp [DFinsupp.single_apply, hj]
  map_smul' a x := by
    ext j
    by_cases hj : i = j
    · subst hj; simp [DFinsupp.single_apply]
    · simp [DFinsupp.single_apply, hj, hsmul j a]

@[simp] theorem val_singleHom [DecidableEq ι] (i : ι) (x : F i) :
    (singleHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i x).val =
      DFinsupp.single i x := rfl

theorem singleHom_apply_same [DecidableEq ι] (i : ι) (x : F i) :
    (singleHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i x).val i = x := by
  simp

theorem singleHom_apply_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (x : F i) :
    (singleHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i x).val j = 0 := by
  simp [DFinsupp.single_eq_of_ne h]

/-- Canonical `i`-th projection `HomModuleDirectSum A F hneg hsmul →ₗₕ[A] F i`. -/
@[expose] def projHom (i : ι) : HomModuleDirectSum A F hneg hsmul →ₗₕ[A] F i where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_twist' _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projHom_apply (i : ι) (x : HomModuleDirectSum A F hneg hsmul) :
    projHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i x = x.val i := rfl

theorem projHom_singleHom_same [DecidableEq ι] (i : ι) (x : F i) :
    projHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i
      (singleHom i x) = x := by
  simp

private noncomputable def compatSmulHom {M : Type*} [AddHomGroup M] [IsAddCommHomGroup M]
    [IsRegularAddHomGroup M] [LeftHomModule A M] [IsAlphaHomRingType1 A] (a : A) :
    RegularCompatAddGroup M →+ RegularCompatAddGroup M where
  toFun m := ⟨(AddHomGroup.twistEquiv M).symm (a • m.val)⟩
  map_zero' := by ext; simp
  map_add' m₁ m₂ := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    simp only [RegularCompatAddGroup.val_add_def, Function.iterate_succ_apply',
      Function.iterate_zero_apply, AddHomGroup.twist_twistEquiv_symm,
      LeftHomModule.twist_smul, AddHomGroup.map_add_twist]
    exact LeftHomModule.left_smul_add a m₁.val m₂.val

/-- Universal sum homomorphism `(⨁ i, F i) →ₗₕ[A] M` into a regular left `α`-Hom-module `M`. -/
noncomputable def sumHom {M : Type*}
    [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (f : ∀ i, F i →ₗₕ[A] M) : HomModuleDirectSum A F hneg hsmul →ₗₕ[A] M where
  toFun x := by
    classical
    exact (∑ i ∈ x.val.support, (⟨f i (x.val i)⟩ : RegularCompatAddGroup M)).val
  map_add' x y := by
    classical
    let s := x.val.support ∪ y.val.support
    have hsum : ∀ (z : HomModuleDirectSum A F hneg hsmul) (hz : z.val.support ⊆ s),
        ∑ i ∈ z.val.support, (⟨f i (z.val i)⟩ : RegularCompatAddGroup M) =
          ∑ i ∈ s, (⟨f i (z.val i)⟩ : RegularCompatAddGroup M) := fun z hz =>
      Finset.sum_subset hz fun i _ hi => by
        rw [DFinsupp.notMem_support_iff.mp hi, (f i).map_zero]; rfl
    have hxy : (x + y).val.support ⊆ s := by
      intro i hi
      rw [DFinsupp.mem_support_toFun] at hi
      by_contra hni
      have h1 : x.val i = 0 :=
        DFinsupp.notMem_support_iff.mp fun h => hni (Finset.mem_union_left _ h)
      have h2 : y.val i = 0 :=
        DFinsupp.notMem_support_iff.mp fun h => hni (Finset.mem_union_right _ h)
      apply hi
      rw [val_add, h1, h2, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]
    rw [hsum (x + y) hxy, hsum x Finset.subset_union_left, hsum y Finset.subset_union_right]
    have heach : ∀ i : ι, (⟨f i ((x + y).val i)⟩ : RegularCompatAddGroup M) =
        RegularCompatAddGroup.twistAddEquiv M (⟨f i (x.val i)⟩ + ⟨f i (y.val i)⟩) := fun i => by
      ext
      rw [val_add, (f i).map_add, RegularCompatAddGroup.val_twistAddEquiv,
        RegularCompatAddGroup.hom_add_eq]
    simp_rw [heach, ← map_sum (RegularCompatAddGroup.twistAddEquiv M)]
    rw [Finset.sum_add_distrib, RegularCompatAddGroup.val_twistAddEquiv,
      RegularCompatAddGroup.hom_add_eq]
  map_twist' x := by
    classical
    let s := x.val.support
    have htw : (AddHomGroup.twist x).val.support ⊆ s := by
      intro i hi
      rw [DFinsupp.mem_support_toFun] at hi
      by_contra hni
      apply hi
      rw [val_twist, DFinsupp.notMem_support_iff.mp hni, AddHomGroup.map_zero_twist]
    rw [Finset.sum_subset htw fun i _ hi => by
      rw [DFinsupp.notMem_support_iff.mp hi, (f i).map_zero]; rfl]
    have heach : ∀ i : ι, (⟨f i ((AddHomGroup.twist x).val i)⟩ : RegularCompatAddGroup M) =
        RegularCompatAddGroup.twistAddEquiv M ⟨f i (x.val i)⟩ := fun i => by
      ext; rw [val_twist, (f i).map_twist, RegularCompatAddGroup.val_twistAddEquiv]
    simp_rw [heach, ← map_sum (RegularCompatAddGroup.twistAddEquiv M),
      RegularCompatAddGroup.val_twistAddEquiv]
    rfl
  map_smul' a x := by
    classical
    let s := x.val.support
    have hs : (a • x).val.support ⊆ s := by
      intro i hi
      rw [DFinsupp.mem_support_toFun] at hi
      by_contra hni
      apply hi
      rw [val_smul, DFinsupp.notMem_support_iff.mp hni, hsmul i a]
    rw [Finset.sum_subset hs fun i _ hi => by
      rw [DFinsupp.notMem_support_iff.mp hi, (f i).map_zero]; rfl]
    let T := (RegularCompatAddGroup.twistAddEquiv M).toAddMonoidHom.comp (compatSmulHom a)
    have heach : ∀ i : ι, (⟨f i ((a • x).val i)⟩ : RegularCompatAddGroup M) =
        T ⟨f i (x.val i)⟩ := fun i => by
      ext
      change f i (a • x.val i) =
        AddHomGroup.twist ((AddHomGroup.twistEquiv M).symm (a • f i (x.val i)))
      rw [(f i).map_smul, AddHomGroup.twist_twistEquiv_symm]
    simp_rw [heach, ← map_sum T]
    change AddHomGroup.twist ((AddHomGroup.twistEquiv M).symm (a • _)) = _
    rw [AddHomGroup.twist_twistEquiv_symm]

@[simp] theorem sumHom_single {M : Type*} [DecidableEq ι]
    [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (f : ∀ i, F i →ₗₕ[A] M) (i : ι) (x : F i) :
    sumHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) f (singleHom i x) = f i x := by
  classical
  change (∑ j ∈ (DFinsupp.single i x).support, (⟨f j (DFinsupp.single i x j)⟩ :
    RegularCompatAddGroup M)).val = f i x
  by_cases hx : x = 0
  · subst hx
    simp only [DFinsupp.single_zero, DFinsupp.support_zero, Finset.sum_empty,
      RegularCompatAddGroup.val_zero, HomModuleHom.map_zero]
  · simp [DFinsupp.support_single hx]

/-- Map a family of `HomModuleEquiv`s to an equivalence on `HomModuleDirectSum`. -/
def mapRangeEquiv {G : ι → Type*} [∀ i, AddHomGroup (G i)] [∀ i, IsAddCommHomGroup (G i)]
    [∀ i, LeftHomModule A (G i)]
    {hnegG : ∀ i, -(0 : G i) = 0} {hsmulG : ∀ i (a : A), a • (0 : G i) = 0}
    (e : ∀ i, F i ≃ₗₕ[A] G i) :
    HomModuleDirectSum A F hneg hsmul ≃ₗₕ[A] HomModuleDirectSum A G hnegG hsmulG where
  toFun x := ⟨DFinsupp.mapRange (fun i => e i) (fun i => (e i).map_zero) x.val⟩
  invFun y := ⟨DFinsupp.mapRange (fun i => (e i).symm) (fun i => (e i).symm.map_zero) y.val⟩
  left_inv x := by ext i; exact (e i).symm_apply_apply (x.val i)
  right_inv y := by ext i; exact (e i).apply_symm_apply (y.val i)
  map_add' x y := by ext i; exact (e i).map_add (x.val i) (y.val i)
  map_twist' x := by ext i; exact (e i).map_twist (x.val i)
  map_smul' a x := by ext i; exact (e i).map_smul a (x.val i)

/-- Reindex a `HomModuleDirectSum` along a bijection `σ : ι ≃ κ`. -/
def reindexEquiv {κ : Type*} (σ : ι ≃ κ) :
    HomModuleDirectSum A F hneg hsmul ≃ₗₕ[A]
      HomModuleDirectSum A (fun k => F (σ.symm k))
        (fun k => hneg (σ.symm k)) (fun k a => hsmul (σ.symm k) a) where
  toFun x := ⟨DFinsupp.equivCongrLeft σ x.val⟩
  invFun y := ⟨(DFinsupp.equivCongrLeft σ).symm y.val⟩
  left_inv x := by
    ext i; exact congrArg (fun z => z i) ((DFinsupp.equivCongrLeft (β := F) σ).left_inv x.val)
  right_inv y := by
    ext k; exact congrArg (fun z => z k) ((DFinsupp.equivCongrLeft (β := F) σ).right_inv y.val)
  map_add' _ _ := by ext _; rfl
  map_twist' _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

end Algebra

end HomModuleDirectSum

end ArbitraryDirectSum

/-! ### Simple and Semisimple Hom-Modules and Hom-Rings -/

section SimpleAndSemisimple

/-- A left `A`-Hom-module `M` is simple if it is nontrivial and has no left `A`-Hom-submodules
other than `{0}` and `M` (`main.tex:2819–2820`). -/
@[expose] def IsSimpleHomModule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] : Prop :=
  Nontrivial M ∧ ∀ N : LeftHomSubmodule A M, (N : Set M) = {(0 : M)} ∨ N = ⊤

theorem isSimpleHomModule_def (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] :
    IsSimpleHomModule A M =
      (Nontrivial M ∧ ∀ N : LeftHomSubmodule A M, (N : Set M) = {(0 : M)} ∨ N = ⊤) := rfl

theorem isSimpleHomModule_iff (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] :
    IsSimpleHomModule A M ↔
      Nontrivial M ∧ ∀ N : LeftHomSubmodule A M, (N : Set M) = {(0 : M)} ∨ N = ⊤ := Iff.rfl

theorem isSimpleHomModule_iff_bot_or_top (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M] :
    IsSimpleHomModule A M ↔
      Nontrivial M ∧ ∀ N : LeftHomSubmodule A M, N = ⊥ ∨ N = ⊤ := by
  refine and_congr_right fun _ => forall_congr' fun N => or_congr ?_ Iff.rfl
  rw [Set.ext_iff, LeftHomSubmodule.ext_iff]
  simp only [SetLike.mem_coe, Set.mem_singleton_iff, LeftHomSubmodule.mem_bot]

/-- A left `A`-Hom-module `M` is semisimple if it is isomorphic to a direct sum of simple left
`A`-Hom-submodules (`main.tex:2820–2821`). -/
@[expose] def IsSemisimpleHomModule (A : Type u) (M : Type v)
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M] : Prop :=
  ∃ (ι : Type v) (S : ι → LeftHomSubmodule A M)
    (hneg : ∀ i, -(0 : S i) = 0) (hsmul : ∀ i (a : A), a • (0 : S i) = 0),
    (∀ i, IsSimpleHomModule A (S i)) ∧
      Nonempty (HomModuleDirectSum A (fun i => S i) hneg hsmul ≃ₗₕ[A] M)

/-- A unitary `α`-Hom-ring `A` of type (1) is simple if `A` is simple as a left `A`-Hom-module
(`main.tex:2848–2850`). -/
@[expose] def IsSimpleHomRing (A : Type u) [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] : Prop :=
  IsSimpleHomModule A A

/-- A unitary `α`-Hom-ring `A` of type (1) is semisimple if `A` is semisimple as a left
`A`-Hom-module (`main.tex:2848–2850`). -/
@[expose] def IsSemisimpleHomRing (A : Type u) [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] :
    Prop :=
  IsSemisimpleHomModule A A

/-- Every semisimple left Hom-module satisfies `-(0 : M) = 0` and `∀ a, a • (0 : M) = 0`. -/
theorem IsSemisimpleHomModule.zeroClosed {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hM : IsSemisimpleHomModule A M) :
    -(0 : M) = 0 ∧ ∀ a : A, a • (0 : M) = 0 := by
  obtain ⟨ι, S, hneg, hsmul, _, ⟨e⟩⟩ := hM
  rcases isEmpty_or_nonempty ι with hι | hne
  · have : Subsingleton (HomModuleDirectSum A (fun i => S i) hneg hsmul) :=
      ⟨fun x y => by ext i; exact hι.elim i⟩
    have : Subsingleton M :=
      ⟨fun x y => by
        rw [← e.apply_symm_apply x, ← e.apply_symm_apply y,
          Subsingleton.elim (e.symm x) (e.symm y)]⟩
    exact ⟨Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨i₀⟩ := hne
    exact ⟨congrArg Subtype.val (hneg i₀), fun a => congrArg Subtype.val (hsmul i₀ a)⟩

/-- Simplicity transfers across any negation-preserving `HomModuleEquiv`. -/
theorem isSimpleHomModule_of_equiv_neg {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) (he : ∀ x : M, e (-x) = -(e x))
    (hM : IsSimpleHomModule A M) : IsSimpleHomModule A N := by
  refine ⟨?_, fun L => ?_⟩
  · obtain ⟨x, y, hxy⟩ := hM.1
    exact ⟨⟨e x, e y, fun h => hxy (EquivLike.injective e h)⟩⟩
  · let K : LeftHomSubmodule A M :=
      { carrier := {x : M | e x ∈ L}
        zero_mem' := by change e 0 ∈ L; rw [e.map_zero]; exact L.zero_mem
        add_mem' := fun hx hy => by change e (_ + _) ∈ L; rw [e.map_add]; exact L.add_mem hx hy
        neg_mem' := fun hx => by change e (-_) ∈ L; rw [he]; exact L.neg_mem hx
        smul_mem' := fun a _ hx => by change e (a • _) ∈ L; rw [e.map_smul]; exact L.smul_mem a hx }
    rcases hM.2 K with hbot | htop
    · left; ext y
      simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hyL => ?_, fun hy0 => hy0 ▸ L.zero_mem⟩
      have hesy : e.symm y ∈ (K : Set M) := by change e (e.symm y) ∈ L; simpa using hyL
      rw [hbot, Set.mem_singleton_iff] at hesy
      rw [← e.apply_symm_apply y, hesy, e.map_zero]
    · right; ext y; simp only [LeftHomSubmodule.mem_top, iff_true]
      have hyK : e.symm y ∈ K := htop.symm ▸ trivial
      change e (e.symm y) ∈ L at hyK
      simpa using hyK

/-- Simplicity transfers across any `HomModuleEquiv` into a regular Hom-module. -/
theorem isSimpleHomModule_of_equiv {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) (hM : IsSimpleHomModule A M) : IsSimpleHomModule A N :=
  isSimpleHomModule_of_equiv_neg e (fun x => e.map_neg x) hM

theorem HomModuleEquiv.isSimpleHomModule_iff {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) : IsSimpleHomModule A M ↔ IsSimpleHomModule A N :=
  ⟨isSimpleHomModule_of_equiv e, isSimpleHomModule_of_equiv e.symm⟩

/-- Semisimplicity transfers across any negation-preserving `HomModuleEquiv`. -/
theorem isSemisimpleHomModule_of_equiv_neg {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N)
    (he : ∀ x : M, e (-x) = -(e x)) (hes : ∀ y : N, e.symm (-y) = -(e.symm y))
    (hM : IsSemisimpleHomModule A M) : IsSemisimpleHomModule A N := by
  classical
  obtain ⟨ι, S, hneg, hsmul, hSimp, ⟨φ⟩⟩ := hM
  let T₀ : ι → LeftHomSubmodule A N := fun i =>
    { carrier := {y : N | e.symm y ∈ S i}
      zero_mem' := by change e.symm 0 ∈ S i; rw [e.symm.map_zero]; exact (S i).zero_mem
      add_mem' := fun hx hy => by
        change e.symm (_ + _) ∈ S i; rw [e.symm.map_add]; exact (S i).add_mem hx hy
      neg_mem' := fun hx => by
        change e.symm (-_) ∈ S i; rw [hes]; exact (S i).neg_mem hx
      smul_mem' := fun a _ hx => by
        change e.symm (a • _) ∈ S i; rw [e.symm.map_smul]; exact (S i).smul_mem a hx }
  let ψ : ∀ i, S i ≃ₗₕ[A] T₀ i := fun i =>
    { toFun := fun x => ⟨e x.1, by change e.symm (e x.1) ∈ S i; simp [x.2]⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ => Subtype.ext (e.map_add x₁.1 x₂.1)
      map_twist' := fun x => Subtype.ext (e.map_twist x.1)
      map_smul' := fun a x => Subtype.ext (e.map_smul a x.1) }
  have hnegT₀ : ∀ i, -(0 : T₀ i) = 0 := fun i => Subtype.ext <| by
    have h0 := congrArg Subtype.val (hneg i)
    change -(0 : M) = 0 at h0
    have h1 := congrArg e h0
    rw [he 0, e.map_zero] at h1
    exact h1
  have hsmulT₀ : ∀ i (a : A), a • (0 : T₀ i) = 0 := fun i a => Subtype.ext <| by
    have h0 := congrArg Subtype.val (hsmul i a)
    change a • (0 : M) = 0 at h0
    have h1 := congrArg e h0
    rw [e.map_smul, e.map_zero] at h1
    exact h1
  let pick : ∀ i : ι, {x : S i // x ≠ 0} := fun i => by
    have : Nontrivial (S i) := (hSimp i).1
    exact ⟨Classical.choose (exists_ne (0 : S i)), Classical.choose_spec (exists_ne (0 : S i))⟩
  let embed : ι → N := fun i => e (φ (HomModuleDirectSum.singleHom i (pick i).1))
  have hinj : Injective embed := fun i j hij => by
    have hs : HomModuleDirectSum.singleHom (A := A) (F := fun i => S i)
        (hneg := hneg) (hsmul := hsmul) i (pick i).1 =
        HomModuleDirectSum.singleHom j (pick j).1 :=
      EquivLike.injective φ (EquivLike.injective e hij)
    have hds := congrArg HomModuleDirectSum.val hs
    simp only [HomModuleDirectSum.val_singleHom] at hds
    by_contra hne
    have hval := congrArg (fun d : Π₀ k, S k => d i) hds
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne] at hval
    exact (pick i).2 hval
  let σ : ι ≃ Set.range embed := Equiv.ofInjective embed hinj
  let T : Set.range embed → LeftHomSubmodule A N := fun k => T₀ (σ.symm k)
  refine ⟨Set.range embed, T, fun k => hnegT₀ (σ.symm k), fun k a => hsmulT₀ (σ.symm k) a,
    fun k => isSimpleHomModule_of_equiv_neg (ψ (σ.symm k)) (fun x => Subtype.ext (he x.1))
      (hSimp (σ.symm k)), ?_⟩
  exact ⟨((HomModuleDirectSum.mapRangeEquiv ψ (hnegG := hnegT₀) (hsmulG := hsmulT₀)).trans
    (HomModuleDirectSum.reindexEquiv σ)).symm.trans (φ.trans e)⟩

/-- Semisimplicity transfers across any `HomModuleEquiv` between regular Hom-modules. -/
theorem isSemisimpleHomModule_of_equiv {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) (hM : IsSemisimpleHomModule A M) : IsSemisimpleHomModule A N :=
  isSemisimpleHomModule_of_equiv_neg e (fun x => e.map_neg x) (fun y => e.symm.map_neg y) hM

theorem HomModuleEquiv.isSemisimpleHomModule_iff {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) : IsSemisimpleHomModule A M ↔ IsSemisimpleHomModule A N :=
  ⟨isSemisimpleHomModule_of_equiv e, isSemisimpleHomModule_of_equiv e.symm⟩

/-- A zero-closed simple left Hom-module is semisimple. -/
theorem IsSimpleHomModule.isSemisimpleHomModule_of_zeroClosed {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    (hneg : -(0 : M) = 0) (hsmul : ∀ a : A, a • (0 : M) = 0)
    (hM : IsSimpleHomModule A M) : IsSemisimpleHomModule A M := by
  let S : PUnit.{v + 1} → LeftHomSubmodule A M := fun _ => ⊤
  have hnegS : ∀ i, -(0 : S i) = 0 := fun _ => Subtype.ext hneg
  have hsmulS : ∀ i (a : A), a • (0 : S i) = 0 := fun _ a => Subtype.ext (hsmul a)
  let topEquiv : M ≃ₗₕ[A] (⊤ : LeftHomSubmodule A M) :=
    { toFun := fun m => ⟨m, trivial⟩, invFun := Subtype.val
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_twist' := fun _ => rfl, map_smul' := fun _ _ => rfl }
  have hS : ∀ i : PUnit.{v + 1}, IsSimpleHomModule A (S i) := fun _ =>
    isSimpleHomModule_of_equiv_neg topEquiv (fun _ => rfl) hM
  let dEquiv : HomModuleDirectSum A (fun i => S i) hnegS hsmulS ≃ₗₕ[A] M :=
    { toFun := fun x => (x.val PUnit.unit).1
      invFun := fun m => ⟨DFinsupp.single PUnit.unit ⟨m, trivial⟩⟩
      left_inv := fun x => by
        apply HomModuleDirectSum.ext
        ext ⟨⟩
        rw [DFinsupp.single_eq_same]
      right_inv := fun _ => by simp
      map_add' := fun _ _ => rfl
      map_twist' := fun _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨PUnit.{v + 1}, S, hnegS, hsmulS, hS, ⟨dEquiv⟩⟩

/-- Every regular simple left Hom-module over an `α`-Hom-ring is semisimple. -/
theorem IsSimpleHomModule.isSemisimpleHomModule {A : Type u} {M : Type v}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    (hM : IsSimpleHomModule A M) : IsSemisimpleHomModule A M :=
  hM.isSemisimpleHomModule_of_zeroClosed AddHomGroup.neg_zero LeftHomModule.smul_zero

private def inlSubmodule {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    (K : LeftHomSubmodule A M) (hnN : -(0 : N) = 0) (hsN : ∀ a : A, a • (0 : N) = 0) :
    LeftHomSubmodule A (M × N) where
  carrier := {p : M × N | p.1 ∈ K ∧ p.2 = 0}
  zero_mem' := ⟨K.zero_mem, rfl⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨K.add_mem hx1 hy1, by
    change _ + _ = 0; rw [hx2, hy2, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]⟩
  neg_mem' := fun ⟨hx1, hx2⟩ => ⟨K.neg_mem hx1, by change -( _ ) = 0; rw [hx2, hnN]⟩
  smul_mem' a _ := fun ⟨hx1, hx2⟩ => ⟨K.smul_mem a hx1, by
    change a • _ = 0; rw [hx2, hsN a]⟩

private def inrSubmodule {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    (L : LeftHomSubmodule A N) (hnM : -(0 : M) = 0) (hsM : ∀ a : A, a • (0 : M) = 0) :
    LeftHomSubmodule A (M × N) where
  carrier := {p : M × N | p.1 = 0 ∧ p.2 ∈ L}
  zero_mem' := ⟨rfl, L.zero_mem⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨by
    change _ + _ = 0; rw [hx1, hy1, AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist],
    L.add_mem hx2 hy2⟩
  neg_mem' := fun ⟨hx1, hx2⟩ => ⟨by change -( _ ) = 0; rw [hx1, hnM], L.neg_mem hx2⟩
  smul_mem' a _ := fun ⟨hx1, hx2⟩ => ⟨by change a • _ = 0; rw [hx1, hsM a],
    L.smul_mem a hx2⟩

private def prodSubmodule {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    {ι₁ : Type v} {ι₂ : Type w}
    (S₁ : ι₁ → LeftHomSubmodule A M) (S₂ : ι₂ → LeftHomSubmodule A N)
    (hnM : -(0 : M) = 0) (hsM : ∀ a : A, a • (0 : M) = 0)
    (hnN : -(0 : N) = 0) (hsN : ∀ a : A, a • (0 : N) = 0) :
    ULift.{w, v} ι₁ ⊕ ULift.{v, w} ι₂ → LeftHomSubmodule A (M × N)
  | Sum.inl i => inlSubmodule (S₁ i.down) hnN hsN
  | Sum.inr j => inrSubmodule (S₂ j.down) hnM hsM

private noncomputable def prodSplitEquiv {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    {ι₁ : Type v} {ι₂ : Type w}
    (S₁ : ι₁ → LeftHomSubmodule A M) (S₂ : ι₂ → LeftHomSubmodule A N)
    (hneg₁ : ∀ i, -(0 : S₁ i) = 0) (hsmul₁ : ∀ i (a : A), a • (0 : S₁ i) = 0)
    (hneg₂ : ∀ j, -(0 : S₂ j) = 0) (hsmul₂ : ∀ j (a : A), a • (0 : S₂ j) = 0)
    (hnM : -(0 : M) = 0) (hsM : ∀ a : A, a • (0 : M) = 0)
    (hnN : -(0 : N) = 0) (hsN : ∀ a : A, a • (0 : N) = 0)
    (hneg : ∀ k, -(0 : prodSubmodule S₁ S₂ hnM hsM hnN hsN k) = 0)
    (hsmul : ∀ k (a : A), a • (0 : prodSubmodule S₁ S₂ hnM hsM hnN hsN k) = 0) :
    HomModuleDirectSum A (fun k => prodSubmodule S₁ S₂ hnM hsM hnN hsN k) hneg hsmul ≃ₗₕ[A]
      HomModuleDirectSum A (fun i => S₁ i) hneg₁ hsmul₁ ×
      HomModuleDirectSum A (fun j => S₂ j) hneg₂ hsmul₂ where
  toFun x :=
    (⟨DFinsupp.mapRange (fun _ (y : prodSubmodule S₁ S₂ hnM hsM hnN hsN (Sum.inl _)) =>
        ⟨y.1.1, y.2.1⟩) (fun _ => rfl)
        (DFinsupp.comapDomain (fun i => Sum.inl ⟨i⟩)
          (fun _ _ h => congrArg ULift.down (Sum.inl.inj h)) x.val)⟩,
     ⟨DFinsupp.mapRange (fun _ (z : prodSubmodule S₁ S₂ hnM hsM hnN hsN (Sum.inr _)) =>
        ⟨z.1.2, z.2.2⟩) (fun _ => rfl)
        (DFinsupp.comapDomain (fun j => Sum.inr ⟨j⟩)
          (fun _ _ h => congrArg ULift.down (Sum.inr.inj h)) x.val)⟩)
  invFun p :=
    ⟨⟨Sum.rec (fun i => ⟨((p.1.val i.down).1, 0), (p.1.val i.down).2, rfl⟩)
        (fun j => ⟨(0, (p.2.val j.down).1), rfl, (p.2.val j.down).2⟩),
      p.1.val.support'.bind fun s₁ => p.2.val.support'.map fun s₂ =>
        ⟨Multiset.map (Sum.inl ∘ ULift.up) s₁.1 + Multiset.map (Sum.inr ∘ ULift.up) s₂.1,
          fun k => match k with
          | Sum.inl ⟨i⟩ => (s₁.2 i).imp
              (fun h => Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨i, h, rfl⟩)))
              (fun h => Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl))
          | Sum.inr ⟨j⟩ => (s₂.2 j).imp
              (fun h => Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨j, h, rfl⟩)))
              (fun h => Subtype.ext (Prod.ext rfl (congrArg Subtype.val h)))⟩⟩⟩
  left_inv x := by
    apply HomModuleDirectSum.ext
    apply DFinsupp.ext
    intro k
    cases k with
    | inl i =>
        cases i with | up i =>
        exact Subtype.ext (Prod.ext rfl (x.val (Sum.inl ⟨i⟩)).2.2.symm)
    | inr j =>
        cases j with | up j =>
        exact Subtype.ext (Prod.ext (x.val (Sum.inr ⟨j⟩)).2.1.symm rfl)
  right_inv p := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_add' _ _ := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_twist' _ := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_smul' _ _ := Prod.ext (by ext _; rfl) (by ext _; rfl)

/-- The finite product of two semisimple left Hom-modules is semisimple. -/
theorem IsSemisimpleHomModule.prod {A : Type u} {M : Type v} {N : Type w}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [LeftHomModule A N]
    (hM : IsSemisimpleHomModule A M) (hN : IsSemisimpleHomModule A N) :
    IsSemisimpleHomModule A (M × N) := by
  obtain ⟨hnM, hsM⟩ := hM.zeroClosed
  obtain ⟨hnN, hsN⟩ := hN.zeroClosed
  obtain ⟨ι₁, S₁, hneg₁, hsmul₁, hSimp₁, ⟨e₁⟩⟩ := hM
  obtain ⟨ι₂, S₂, hneg₂, hsmul₂, hSimp₂, ⟨e₂⟩⟩ := hN
  let S := prodSubmodule S₁ S₂ hnM hsM hnN hsN
  have hneg : ∀ k, -(0 : S k) = 0 := fun k => by
    cases k with
    | inl i => exact Subtype.ext (Prod.ext (congrArg Subtype.val (hneg₁ i.down)) hnN)
    | inr j => exact Subtype.ext (Prod.ext hnM (congrArg Subtype.val (hneg₂ j.down)))
  have hsmul : ∀ k (a : A), a • (0 : S k) = 0 := fun k a => by
    cases k with
    | inl i => exact Subtype.ext (Prod.ext (congrArg Subtype.val (hsmul₁ i.down a)) (hsN a))
    | inr j => exact Subtype.ext (Prod.ext (hsM a) (congrArg Subtype.val (hsmul₂ j.down a)))
  have hSimp : ∀ k, IsSimpleHomModule A (S k) := fun k => by
    cases k with
    | inl i =>
        let iso : S₁ i.down ≃ₗₕ[A] prodSubmodule S₁ S₂ hnM hsM hnN hsN (Sum.inl i) :=
          { toFun := fun x => ⟨(x.1, 0), x.2, rfl⟩
            invFun := fun y => ⟨y.1.1, y.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun y => Subtype.ext (Prod.ext rfl y.2.2.symm)
            map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (by
              change (0 : N) = 0 + 0; rw [AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]))
            map_twist' := fun _ => Subtype.ext (Prod.ext rfl AddHomGroup.map_zero_twist.symm)
            map_smul' := fun a _ => Subtype.ext (Prod.ext rfl (hsN a).symm) }
        exact isSimpleHomModule_of_equiv_neg iso
          (fun _ => Subtype.ext (Prod.ext rfl hnN.symm)) (hSimp₁ i.down)
    | inr j =>
        let iso : S₂ j.down ≃ₗₕ[A] prodSubmodule S₁ S₂ hnM hsM hnN hsN (Sum.inr j) :=
          { toFun := fun y => ⟨(0, y.1), rfl, y.2⟩
            invFun := fun z => ⟨z.1.2, z.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun z => Subtype.ext (Prod.ext z.2.1.symm rfl)
            map_add' := fun _ _ => Subtype.ext (Prod.ext (by
              change (0 : M) = 0 + 0; rw [AddHomGroup.add_zero_eq, AddHomGroup.map_zero_twist]) rfl)
            map_twist' := fun _ => Subtype.ext (Prod.ext AddHomGroup.map_zero_twist.symm rfl)
            map_smul' := fun a _ => Subtype.ext (Prod.ext (hsM a).symm rfl) }
        exact isSimpleHomModule_of_equiv_neg iso
          (fun _ => Subtype.ext (Prod.ext hnM.symm rfl)) (hSimp₂ j.down)
  exact ⟨ULift.{w, v} ι₁ ⊕ ULift.{v, w} ι₂, S, hneg, hsmul, hSimp,
    ⟨(prodSplitEquiv S₁ S₂ hneg₁ hsmul₁ hneg₂ hsmul₂ hnM hsM hnN hsN hneg hsmul).trans
      (HomModuleEquiv.prodCongr e₁ e₂)⟩⟩

end SimpleAndSemisimple

end Papers.arxiv_2101_03333

end
