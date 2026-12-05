module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy Bardakov, Mahender Singh, "A Wells
   type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation",
   arXiv:2102.12709, https://arxiv.org/abs/2102.12709. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12709.CohomologyAction
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Tactic.Abel

/-!
# Abelian-Group Wells Exact Sequence and Forgetful Functor

Formalization of the abelian-group Wells exact sequence `(6.4)` and the forgetful functor
$\mathcal{F} : \mathcal{L} \to \mathcal{A}$ from Section 6 of Bardakov--Singh, *A Wells type exact
sequence for non-degenerate unitary solutions of the Yang--Baxter equation*, under standard Lean
axioms.

## Main declarations

- `actGroupZ2N`, `actSymGroupZ2N`, `instDistribMulActionGroupZ2N`,
  `instDistribMulActionSymGroupZ2N`, `instDistribMulActionGroupH2`,
  `instDistribMulActionSymGroupH2`, `SymGroupH2.toGroupH2_smul`: action of
  $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ on normalized and symmetric group 2-cocycles and
  second group cohomology.
- `groupWellsMap`, `groupWellsMapH2`, `groupWellsMap_isCocycle₁`, `groupWellsMapH2_isCocycle₁`:
  the group Wells map $\Omega$ and proof that it is a 1-cocycle.
- `AddCocycleExt`, `AddAutA`, `mem_addAutA_iff_range_inl_invariant`, `IsAddCocycleExtAutData`,
  `exists_addGroupAut_eq_iff`, `addAutAOfData`: central abelian-group cocycle extension
  $H \times_g A$ and the subgroup $\mathbf{Aut}_A(H \times_g A)$.
- `addMonoidHomEquivTrivialCocycle₁`, `groupWellsJ`, `groupWellsPhi`,
  `group_wells_exact_sequence`: the maps $j$, $\Phi$, and the abelian-group Wells exact sequence.
- `LinearCycleSetCat`, `forgetfulFunctor`, `forgetfulFunctor_obj`, `forgetfulFunctor_map`:
  the category $\mathcal{L}$ of linear cycle sets and forgetful functor to `AddCommGrpCat`.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 6 (``,
  lines 601--628): central extension $H \times_g A$, subgroup $\mathbf{Aut}_A(G)$, action on
  $\mathbf{H}^2$ and $\mathbf{H}_{\mathrm{sym}}^2$, group Wells map $\Omega$
  (``), Wells exact sequence (``), and forgetful
  functor $\mathcal{F} : \mathcal{L} \to \mathcal{A}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_12709

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section GroupCohomologyAction

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A]

/-- Action $^{(\phi, \theta)} g(x, y) = \theta(g(\phi^{-1}(x), \phi^{-1}(y)))$ on `GroupZ2N`. -/
def actGroupZ2N (p : AddGroupAut H × AddGroupAut A) (g : GroupZ2N H A) : GroupZ2N H A where
  toFun q := p.2.toAdd (g (p.1⁻¹.toAdd q.1, p.1⁻¹.toAdd q.2))
  cocycle' x y z := by
    change p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) +
        p.2.toAdd (g (p.1⁻¹.toAdd (x + y), p.1⁻¹.toAdd z)) =
      p.2.toAdd (g (p.1⁻¹.toAdd y, p.1⁻¹.toAdd z)) +
        p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd (y + z)))
    rw [AddGroupAut.map_add p.1⁻¹, AddGroupAut.map_add p.1⁻¹, ← AddGroupAut.map_add p.2,
      ← AddGroupAut.map_add p.2, g.cocycle]
  map_zero_zero' := by
    change p.2.toAdd (g (p.1⁻¹.toAdd 0, p.1⁻¹.toAdd 0)) = 0
    rw [AddGroupAut.map_zero, g.map_zero_zero, AddGroupAut.map_zero]

@[simp, grind =]
theorem actGroupZ2N_apply (p : AddGroupAut H × AddGroupAut A) (g : GroupZ2N H A) (x y : H) :
    actGroupZ2N p g (x, y) = p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) := by rfl

/-- Action $^{(\phi, \theta)} g(x, y) = \theta(g(\phi^{-1}(x), \phi^{-1}(y)))$ on `SymGroupZ2N`.
-/
def actSymGroupZ2N (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A) :
    SymGroupZ2N H A where
  toGroupZ2N := actGroupZ2N p g.toGroupZ2N
  symm' x y := by
    change p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) =
      p.2.toAdd (g (p.1⁻¹.toAdd y, p.1⁻¹.toAdd x))
    rw [g.symm]

@[simp, grind =]
theorem actSymGroupZ2N_apply (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A) (x y : H) :
    actSymGroupZ2N p g (x, y) = p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) := by rfl

@[simp, grind =]
theorem actSymGroupZ2N_toGroupZ2N (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A) :
    (actSymGroupZ2N p g).toGroupZ2N = actGroupZ2N p g.toGroupZ2N := by rfl

/-- Distributive left action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ on `GroupZ2N H A`. -/
instance instDistribMulActionGroupZ2N :
    DistribMulAction (AddGroupAut H × AddGroupAut A) (GroupZ2N H A) where
  smul := actGroupZ2N
  one_smul _ := GroupZ2N.ext fun _ _ ↦ by rfl
  mul_smul p₁ p₂ g := GroupZ2N.ext fun x y ↦ by
    change (p₁.2 * p₂.2).toAdd (g ((p₁.1 * p₂.1)⁻¹.toAdd x, (p₁.1 * p₂.1)⁻¹.toAdd y)) =
      p₁.2.toAdd (p₂.2.toAdd (g (p₂.1⁻¹.toAdd (p₁.1⁻¹.toAdd x), p₂.1⁻¹.toAdd (p₁.1⁻¹.toAdd y))))
    simp only [mul_inv_rev, AddGroupAut.mul_apply]
  smul_zero _ := GroupZ2N.ext fun _ _ ↦ by
    simp only [HSMul.hSMul, SMul.smul, actGroupZ2N_apply, GroupZ2N.zero_apply, AddGroupAut.map_zero]
  smul_add _ _ _ := GroupZ2N.ext fun _ _ ↦ by
    simp only [HSMul.hSMul, SMul.smul, actGroupZ2N_apply, GroupZ2N.add_apply, AddGroupAut.map_add]

@[simp, grind =]
theorem smul_groupZ2N_apply (p : AddGroupAut H × AddGroupAut A) (g : GroupZ2N H A) (x y : H) :
    (p • g) (x, y) = p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) := by rfl

/-- Distributive left action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ on `SymGroupZ2N H A`. -/
instance instDistribMulActionSymGroupZ2N :
    DistribMulAction (AddGroupAut H × AddGroupAut A) (SymGroupZ2N H A) where
  smul := actSymGroupZ2N
  one_smul _ := SymGroupZ2N.ext fun _ _ ↦ by rfl
  mul_smul p₁ p₂ g := SymGroupZ2N.ext fun x y ↦ by
    change (p₁.2 * p₂.2).toAdd (g ((p₁.1 * p₂.1)⁻¹.toAdd x, (p₁.1 * p₂.1)⁻¹.toAdd y)) =
      p₁.2.toAdd (p₂.2.toAdd (g (p₂.1⁻¹.toAdd (p₁.1⁻¹.toAdd x), p₂.1⁻¹.toAdd (p₁.1⁻¹.toAdd y))))
    simp only [mul_inv_rev, AddGroupAut.mul_apply]
  smul_zero _ := SymGroupZ2N.ext fun _ _ ↦ by
    simp only [HSMul.hSMul, SMul.smul, actSymGroupZ2N_apply, SymGroupZ2N.zero_apply,
      AddGroupAut.map_zero]
  smul_add _ _ _ := SymGroupZ2N.ext fun _ _ ↦ by
    simp only [HSMul.hSMul, SMul.smul, actSymGroupZ2N_apply, SymGroupZ2N.add_apply,
      AddGroupAut.map_add]

@[simp, grind =]
theorem smul_symGroupZ2N_apply (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A)
    (x y : H) :
    (p • g) (x, y) = p.2.toAdd (g (p.1⁻¹.toAdd x, p.1⁻¹.toAdd y)) := by rfl

@[simp, grind =]
theorem smul_symGroupZ2N_toGroupZ2N (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A) :
    (p • g).toGroupZ2N = p • g.toGroupZ2N := by rfl

/-- The action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ preserves `GroupB2N H A`. -/
theorem actGroupZ2N_mem_GroupB2N (p : AddGroupAut H × AddGroupAut A) {g : GroupZ2N H A}
    (hg : g ∈ GroupB2N H A) : p • g ∈ GroupB2N H A := by
  rcases (mem_GroupB2N_iff H A).mp hg with ⟨lam, h0, rfl⟩
  refine (mem_GroupB2N_iff H A).mpr ⟨fun x ↦ p.2.toAdd (lam (p.1⁻¹.toAdd x)), by simp [h0],
    GroupZ2N.ext fun x y ↦ ?_⟩
  rw [groupCoboundaryZ2N_apply, smul_groupZ2N_apply, groupCoboundaryZ2N_apply,
    AddGroupAut.map_add, AddGroupAut.map_sub, AddGroupAut.map_sub]

/-- The action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ preserves `SymGroupB2N H A`. -/
theorem actSymGroupZ2N_mem_SymGroupB2N (p : AddGroupAut H × AddGroupAut A) {g : SymGroupZ2N H A}
    (hg : g ∈ SymGroupB2N H A) : p • g ∈ SymGroupB2N H A := by
  rcases (mem_SymGroupB2N_iff H A).mp hg with ⟨lam, h0, rfl⟩
  refine (mem_SymGroupB2N_iff H A).mpr ⟨fun x ↦ p.2.toAdd (lam (p.1⁻¹.toAdd x)), by simp [h0],
    SymGroupZ2N.ext fun x y ↦ ?_⟩
  rw [symGroupCoboundaryZ2N_apply, smul_symGroupZ2N_apply, symGroupCoboundaryZ2N_apply,
    AddGroupAut.map_add, AddGroupAut.map_sub, AddGroupAut.map_sub]

/-- Distributive left action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ on $\mathbf{H}^2(H; A)$.
-/
instance instDistribMulActionGroupH2 :
    DistribMulAction (AddGroupAut H × AddGroupAut A) (GroupH2 H A) where
  smul p x := QuotientAddGroup.lift (GroupB2N H A)
    ((QuotientAddGroup.mk' (GroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actGroupZ2N_mem_GroupB2N p hg)) x
  one_smul x := Quotient.inductionOn' x fun g ↦ by
    change QuotientAddGroup.mk ((1 : AddGroupAut H × AddGroupAut A) • g) = QuotientAddGroup.mk g
    rw [one_smul]
  mul_smul p₁ p₂ x := Quotient.inductionOn' x fun g ↦ by
    change QuotientAddGroup.mk ((p₁ * p₂) • g) = QuotientAddGroup.mk (p₁ • (p₂ • g))
    rw [mul_smul]
  smul_zero p := map_zero (QuotientAddGroup.lift (GroupB2N H A)
    ((QuotientAddGroup.mk' (GroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actGroupZ2N_mem_GroupB2N p hg)))
  smul_add p x y := map_add (QuotientAddGroup.lift (GroupB2N H A)
    ((QuotientAddGroup.mk' (GroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actGroupZ2N_mem_GroupB2N p hg))) x y

@[simp, grind =]
theorem smul_mk_groupH2 (p : AddGroupAut H × AddGroupAut A) (g : GroupZ2N H A) :
    p • (QuotientAddGroup.mk g : GroupH2 H A) = QuotientAddGroup.mk (p • g) := by rfl

/-- Distributive left action of $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ on
$\mathbf{H}_{\mathrm{sym}}^2(H; A)$. -/
instance instDistribMulActionSymGroupH2 :
    DistribMulAction (AddGroupAut H × AddGroupAut A) (SymGroupH2 H A) where
  smul p x := QuotientAddGroup.lift (SymGroupB2N H A)
    ((QuotientAddGroup.mk' (SymGroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actSymGroupZ2N_mem_SymGroupB2N p hg)) x
  one_smul x := Quotient.inductionOn' x fun g ↦ by
    change QuotientAddGroup.mk ((1 : AddGroupAut H × AddGroupAut A) • g) = QuotientAddGroup.mk g
    rw [one_smul]
  mul_smul p₁ p₂ x := Quotient.inductionOn' x fun g ↦ by
    change QuotientAddGroup.mk ((p₁ * p₂) • g) = QuotientAddGroup.mk (p₁ • (p₂ • g))
    rw [mul_smul]
  smul_zero p := map_zero (QuotientAddGroup.lift (SymGroupB2N H A)
    ((QuotientAddGroup.mk' (SymGroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actSymGroupZ2N_mem_SymGroupB2N p hg)))
  smul_add p x y := map_add (QuotientAddGroup.lift (SymGroupB2N H A)
    ((QuotientAddGroup.mk' (SymGroupB2N H A)).comp
      { toFun := (p • ·), map_zero' := smul_zero p, map_add' := smul_add p })
    (fun g hg ↦ (QuotientAddGroup.eq_zero_iff (p • g)).mpr (actSymGroupZ2N_mem_SymGroupB2N p hg)))
    x y

@[simp, grind =]
theorem smul_mk_symGroupH2 (p : AddGroupAut H × AddGroupAut A) (g : SymGroupZ2N H A) :
    p • (QuotientAddGroup.mk g : SymGroupH2 H A) = QuotientAddGroup.mk (p • g) := by rfl

/-- The injection $\mathbf{H}_{\mathrm{sym}}^2(H; A) \hookrightarrow \mathbf{H}^2(H; A)$ is
$\mathbf{Aut}(H) \times \mathbf{Aut}(A)$-equivariant. -/
@[simp, grind =]
theorem SymGroupH2.toGroupH2_smul (p : AddGroupAut H × AddGroupAut A) (α : SymGroupH2 H A) :
    SymGroupH2.toGroupH2 H A (p • α) = p • SymGroupH2.toGroupH2 H A α :=
  QuotientAddGroup.induction_on α fun g ↦ by
    rw [smul_mk_symGroupH2, SymGroupH2.toGroupH2_mk, SymGroupH2.toGroupH2_mk, smul_mk_groupH2,
      smul_symGroupZ2N_toGroupZ2N]

end GroupCohomologyAction

section GroupWellsMap

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A]

/-- Group Wells map $\Omega : \mathbf{Aut}(H) \times \mathbf{Aut}(A) \to
\mathbf{H}_{\mathrm{sym}}^2(H; A)$, defined by $\Omega(p) = \alpha - {}^p \alpha$. -/
def groupWellsMap (α : SymGroupH2 H A) (p : AddGroupAut H × AddGroupAut A) : SymGroupH2 H A :=
  α - p • α

theorem groupWellsMap_def (α : SymGroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMap α p = α - p • α := by rfl

@[simp, grind =]
theorem groupWellsMap_add_smul (α : SymGroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMap α p + p • α = α := by rw [groupWellsMap_def, sub_add_cancel]

theorem eq_groupWellsMap_iff (α β : SymGroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    β = groupWellsMap α p ↔ β + p • α = α := by rw [groupWellsMap_def, eq_sub_iff_add_eq]

@[simp, grind =]
theorem groupWellsMap_eq_zero_iff (α : SymGroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMap α p = 0 ↔ p • α = α := by rw [groupWellsMap_def, sub_eq_zero, eq_comm]

@[simp, grind =]
theorem groupWellsMap_one (α : SymGroupH2 H A) : groupWellsMap α 1 = 0 := by
  rw [groupWellsMap_def, one_smul, sub_self]

/-- The group Wells map $\Omega$ on $\mathbf{H}_{\mathrm{sym}}^2(H; A)$ is a 1-cocycle. -/
theorem groupWellsMap_isCocycle₁ (α : SymGroupH2 H A) :
    groupCohomology.IsCocycle₁ (groupWellsMap α) := fun p q ↦ by
  rw [groupWellsMap_def, groupWellsMap_def, groupWellsMap_def, smul_sub, mul_smul]; abel

/-- Group Wells map $\Omega : \mathbf{Aut}(H) \times \mathbf{Aut}(A) \to \mathbf{H}^2(H; A)$,
defined by $\Omega(p) = \alpha - {}^p \alpha$. -/
def groupWellsMapH2 (α : GroupH2 H A) (p : AddGroupAut H × AddGroupAut A) : GroupH2 H A :=
  α - p • α

theorem groupWellsMapH2_def (α : GroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMapH2 α p = α - p • α := by rfl

@[simp, grind =]
theorem groupWellsMapH2_add_smul (α : GroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMapH2 α p + p • α = α := by rw [groupWellsMapH2_def, sub_add_cancel]

theorem eq_groupWellsMapH2_iff (α β : GroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    β = groupWellsMapH2 α p ↔ β + p • α = α := by rw [groupWellsMapH2_def, eq_sub_iff_add_eq]

@[simp, grind =]
theorem groupWellsMapH2_eq_zero_iff (α : GroupH2 H A) (p : AddGroupAut H × AddGroupAut A) :
    groupWellsMapH2 α p = 0 ↔ p • α = α := by rw [groupWellsMapH2_def, sub_eq_zero, eq_comm]

@[simp, grind =]
theorem groupWellsMapH2_one (α : GroupH2 H A) : groupWellsMapH2 α 1 = 0 := by
  rw [groupWellsMapH2_def, one_smul, sub_self]

/-- The group Wells map $\Omega$ on $\mathbf{H}^2(H; A)$ is a 1-cocycle. -/
theorem groupWellsMapH2_isCocycle₁ (α : GroupH2 H A) :
    groupCohomology.IsCocycle₁ (groupWellsMapH2 α) := fun p q ↦ by
  rw [groupWellsMapH2_def, groupWellsMapH2_def, groupWellsMapH2_def, smul_sub, mul_smul]; abel

@[simp, grind =]
theorem SymGroupH2.toGroupH2_groupWellsMap (α : SymGroupH2 H A)
    (p : AddGroupAut H × AddGroupAut A) :
    SymGroupH2.toGroupH2 H A (groupWellsMap α p) =
      groupWellsMapH2 (SymGroupH2.toGroupH2 H A α) p := by
  rw [groupWellsMap_def, groupWellsMapH2_def, map_sub, SymGroupH2.toGroupH2_smul]

end GroupWellsMap

section AddCocycleExtension

/-- Central extension $H \times_g A$ determined by $g \in \mathrm{SymGroupZ2N}\, H\, A$, with
addition $(x, a) + (y, b) = (x + y, a + b + g(x, y))$. -/
structure AddCocycleExt (H A : Type*) [AddCommGroup H] [AddCommGroup A]
    (_g : SymGroupZ2N H A) where
  /-- First coordinate in $H$. -/
  fst : H
  /-- Second coordinate in $A$. -/
  snd : A

namespace AddCocycleExt

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A] {g : SymGroupZ2N H A}

@[ext]
theorem ext {p q : AddCocycleExt H A g} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

/-- Abelian group structure on $H \times_g A$. -/
instance instAddCommGroup : AddCommGroup (AddCocycleExt H A g) :=
  let instZero : Zero (AddCocycleExt H A g) := ⟨⟨0, 0⟩⟩
  let instAdd : Add (AddCocycleExt H A g) :=
    ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd + g (p.fst, q.fst)⟩⟩
  let instNeg : Neg (AddCocycleExt H A g) := ⟨fun p ↦ ⟨-p.fst, -p.snd - g (p.fst, -p.fst)⟩⟩
  let instNsmul : ℕ → AddCocycleExt H A g → AddCocycleExt H A g := @nsmulRec _ instZero instAdd
  { zero := ⟨0, 0⟩
    add := fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd + g (p.fst, q.fst)⟩
    neg := fun p ↦ ⟨-p.fst, -p.snd - g (p.fst, -p.fst)⟩
    sub := fun p q ↦
      ⟨p.fst + -q.fst, p.snd + (-q.snd - g (q.fst, -q.fst)) + g (p.fst, -q.fst)⟩
    nsmul := instNsmul
    zsmul := @zsmulRec _ instZero instAdd instNeg instNsmul
    add_assoc := fun p q r ↦ ext (add_assoc p.fst q.fst r.fst) <| by
      change p.snd + q.snd + g (p.fst, q.fst) + r.snd + g (p.fst + q.fst, r.fst) =
        p.snd + (q.snd + r.snd + g (q.fst, r.fst)) + g (p.fst, q.fst + r.fst)
      have h := g.cocycle p.fst q.fst r.fst
      calc
        _ = p.snd + q.snd + r.snd + (g (p.fst, q.fst) + g (p.fst + q.fst, r.fst)) := by abel
        _ = p.snd + q.snd + r.snd + (g (q.fst, r.fst) + g (p.fst, q.fst + r.fst)) := by rw [h]
        _ = _ := by abel
    zero_add := fun p ↦ ext (zero_add p.fst) <| by
      change 0 + p.snd + g (0, p.fst) = p.snd
      rw [zero_add, ← SymGroupZ2N.toGroupZ2N_apply, g.toGroupZ2N.map_zero_left, add_zero]
    add_zero := fun p ↦ ext (add_zero p.fst) <| by
      change p.snd + 0 + g (p.fst, 0) = p.snd
      rw [add_zero, ← SymGroupZ2N.toGroupZ2N_apply, g.toGroupZ2N.map_zero_right, add_zero]
    neg_add_cancel := fun p ↦ ext (neg_add_cancel p.fst) <| by
      change -p.snd - g (p.fst, -p.fst) + p.snd + g (-p.fst, p.fst) = 0
      rw [g.symm (-p.fst) p.fst]; abel
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_comm := fun p q ↦ ext (add_comm p.fst q.fst) <| by
      change p.snd + q.snd + g (p.fst, q.fst) = q.snd + p.snd + g (q.fst, p.fst)
      rw [g.symm p.fst q.fst]; abel }

@[simp, grind =] theorem zero_fst : (0 : AddCocycleExt H A g).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : AddCocycleExt H A g).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (p q : AddCocycleExt H A g) : (p + q).fst = p.fst + q.fst := by rfl
@[simp, grind =] theorem add_snd (p q : AddCocycleExt H A g) :
    (p + q).snd = p.snd + q.snd + g (p.fst, q.fst) := by rfl
@[simp, grind =] theorem neg_fst (p : AddCocycleExt H A g) : (-p).fst = -p.fst := by rfl
@[simp, grind =] theorem neg_snd (p : AddCocycleExt H A g) :
    (-p).snd = -p.snd - g (p.fst, -p.fst) := by rfl

variable (g)

/-- Canonical inclusion $A \hookrightarrow H \times_g A$, $a \mapsto (0, a)$. -/
def inl : A →+ AddCocycleExt H A g where
  toFun a := ⟨0, a⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp [g.map_zero_zero]

@[simp, grind =] theorem inl_apply (a : A) : inl g a = ⟨0, a⟩ := by rfl

theorem inl_injective : Function.Injective (inl g) := fun _ _ h ↦ congrArg snd h

/-- Canonical projection $H \times_g A \twoheadrightarrow H$, $(x, a) \mapsto x$. -/
def rightHom : AddCocycleExt H A g →+ H where
  toFun p := p.fst
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem rightHom_apply (p : AddCocycleExt H A g) : rightHom g p = p.fst := by rfl

theorem rightHom_surjective : Function.Surjective (rightHom g) := fun x ↦ ⟨⟨x, 0⟩, rfl⟩

theorem range_inl_eq_ker_rightHom : (inl g).range = (rightHom g).ker := by
  ext p
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hp ↦ ⟨p.snd, ext (by simpa using hp.symm) rfl⟩⟩

end AddCocycleExt

end AddCocycleExtension

section GroupWellsExactSequence

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A]

private lemma addAutA_inv_formula {g : SymGroupZ2N H A} {ψ : AddGroupAut (AddCocycleExt H A g)}
    {φ : AddGroupAut H} {θ : AddGroupAut A} {lam : H → A}
    (hψ : ∀ (x : H) (a : A), ψ.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩) (x : H) (a : A) :
    ψ⁻¹.toAdd ⟨x, a⟩ = ⟨φ⁻¹.toAdd x, -θ⁻¹.toAdd (lam (φ⁻¹.toAdd x)) + θ⁻¹.toAdd a⟩ := by
  apply ψ.toAdd.injective
  rw [AddGroupAut.apply_inv_apply, hψ, AddGroupAut.apply_inv_apply, AddGroupAut.map_add,
    AddGroupAut.map_neg, AddGroupAut.apply_inv_apply, AddGroupAut.apply_inv_apply]
  exact AddCocycleExt.ext rfl (by dsimp only; abel)

private lemma addAutA_lam_zero {g : SymGroupZ2N H A} {ψ : AddGroupAut (AddCocycleExt H A g)}
    {φ : AddGroupAut H} {θ : AddGroupAut A} {lam : H → A}
    (hψ : ∀ (x : H) (a : A), ψ.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩) :
    lam 0 = 0 := by
  have h0 := congrArg AddCocycleExt.snd (hψ 0 0)
  change (ψ.toAdd 0).snd = lam 0 + θ.toAdd 0 at h0
  rw [AddGroupAut.map_zero, AddCocycleExt.zero_snd, AddGroupAut.map_zero, add_zero] at h0
  exact h0.symm

/-- Subgroup $\mathbf{Aut}_A(H \times_g A)$ of automorphisms of $H \times_g A$ of the form
$(x, a) \mapsto (\phi(x), \lambda(x) + \theta(a))$. -/
def AddAutA (g : SymGroupZ2N H A) : Subgroup (AddGroupAut (AddCocycleExt H A g)) where
  carrier :=
    {ψ | ∃ (φ : AddGroupAut H) (θ : AddGroupAut A) (lam : H → A),
      ∀ (x : H) (a : A), ψ.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩}
  one_mem' := ⟨1, 1, 0, fun x a ↦ by simp⟩
  mul_mem' := by
    rintro ψ₁ ψ₂ ⟨φ₁, θ₁, lam₁, h₁⟩ ⟨φ₂, θ₂, lam₂, h₂⟩
    refine ⟨φ₁ * φ₂, θ₁ * θ₂, fun x ↦ lam₁ (φ₂.toAdd x) + θ₁.toAdd (lam₂ x), fun x a ↦ ?_⟩
    rw [AddGroupAut.mul_apply, h₂, h₁, AddGroupAut.map_add, add_assoc]; rfl
  inv_mem' := by
    rintro ψ ⟨φ, θ, lam, hψ⟩
    exact ⟨φ⁻¹, θ⁻¹, fun x ↦ -θ⁻¹.toAdd (lam (φ⁻¹.toAdd x)), addAutA_inv_formula hψ⟩

@[simp, grind =]
theorem mem_addAutA_iff {g : SymGroupZ2N H A} {ψ : AddGroupAut (AddCocycleExt H A g)} :
    ψ ∈ AddAutA g ↔
      ∃ (φ : AddGroupAut H) (θ : AddGroupAut A) (lam : H → A),
        ∀ (x : H) (a : A), ψ.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩ := by exact Iff.rfl

private lemma addCocycleExt_eq_add_inl {g : SymGroupZ2N H A} (x : H) (a : A) :
    (⟨x, a⟩ : AddCocycleExt H A g) = ⟨x, 0⟩ + ⟨0, a⟩ :=
  AddCocycleExt.ext (by simp) (by
    simp only [AddCocycleExt.add_snd, zero_add, ← SymGroupZ2N.toGroupZ2N_apply,
      g.toGroupZ2N.map_zero_right, add_zero])

/-- Equivalence between `AddAutA g` and automorphisms of $H \times_g A$ preserving the image of
$A$ as a set. -/
theorem mem_addAutA_iff_range_inl_invariant {g : SymGroupZ2N H A}
    {ψ : AddGroupAut (AddCocycleExt H A g)} :
    ψ ∈ AddAutA g ↔
      Set.range (AddCocycleExt.inl g) = ψ.toAdd '' Set.range (AddCocycleExt.inl g) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, θ, lam, hψ⟩
    have h0 := addAutA_lam_zero hψ
    ext p
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨0, θ⁻¹.toAdd a⟩, ⟨θ⁻¹.toAdd a, rfl⟩, ?_⟩,
      fun ⟨_, ⟨a, rfl⟩, hb⟩ ↦ ⟨θ.toAdd a, ?_⟩⟩
    · rw [← ha, AddCocycleExt.inl_apply, hψ, AddGroupAut.map_zero, h0, zero_add,
        AddGroupAut.apply_inv_apply]
    · rw [← hb, AddCocycleExt.inl_apply, AddCocycleExt.inl_apply, hψ, AddGroupAut.map_zero, h0,
        zero_add]
  · intro hinv
    have hpos : ∀ a : A, (ψ.toAdd ⟨0, a⟩).fst = 0 := fun a ↦ by
      rcases (hinv ▸ ⟨⟨0, a⟩, ⟨a, rfl⟩, rfl⟩ : ψ.toAdd ⟨0, a⟩ ∈ Set.range (AddCocycleExt.inl g))
        with ⟨b, hb⟩; rw [← hb]; rfl
    have hneg : ∀ a : A, (ψ⁻¹.toAdd ⟨0, a⟩).fst = 0 := fun a ↦ by
      rcases (hinv ▸ ⟨a, rfl⟩ : (⟨0, a⟩ : AddCocycleExt H A g) ∈
          ψ.toAdd '' Set.range (AddCocycleExt.inl g)) with ⟨_, ⟨b, rfl⟩, hb⟩
      have h1 : ψ⁻¹.toAdd ⟨0, a⟩ = ⟨0, b⟩ := by
        rw [← hb, AddCocycleExt.inl_apply, AddGroupAut.inv_apply_apply]
      rw [h1]
    have hdec : ∀ (x : H) (a : A),
        ψ.toAdd ⟨x, a⟩ = ⟨(ψ.toAdd ⟨x, 0⟩).fst, (ψ.toAdd ⟨x, 0⟩).snd + (ψ.toAdd ⟨0, a⟩).snd⟩ := by
      intro x a; rw [addCocycleExt_eq_add_inl x a, AddGroupAut.map_add]
      exact AddCocycleExt.ext (by simp [hpos a]) (by
        simp only [AddCocycleExt.add_snd, hpos a, ← SymGroupZ2N.toGroupZ2N_apply,
          g.toGroupZ2N.map_zero_right, add_zero])
    have hdec' : ∀ (x : H) (a : A), (ψ⁻¹.toAdd ⟨x, a⟩).fst = (ψ⁻¹.toAdd ⟨x, 0⟩).fst := fun x a ↦ by
      rw [addCocycleExt_eq_add_inl x a, AddGroupAut.map_add, AddCocycleExt.add_fst, hneg a,
        add_zero]
    let θ : AddGroupAut A := Multiplicative.ofAdd
      { toFun := fun a ↦ (ψ.toAdd ⟨0, a⟩).snd
        invFun := fun a ↦ (ψ⁻¹.toAdd ⟨0, a⟩).snd
        left_inv := fun a ↦ by
          dsimp only
          rw [show (⟨0, (ψ.toAdd ⟨0, a⟩).snd⟩ : AddCocycleExt H A g) = ψ.toAdd ⟨0, a⟩ from
            AddCocycleExt.ext (hpos a).symm rfl, AddGroupAut.inv_apply_apply]
        right_inv := fun a ↦ by
          dsimp only
          rw [show (⟨0, (ψ⁻¹.toAdd ⟨0, a⟩).snd⟩ : AddCocycleExt H A g) = ψ⁻¹.toAdd ⟨0, a⟩ from
            AddCocycleExt.ext (hneg a).symm rfl, AddGroupAut.apply_inv_apply]
        map_add' := fun a b ↦ by
          have hab : (⟨0, a + b⟩ : AddCocycleExt H A g) = ⟨0, a⟩ + ⟨0, b⟩ := by
            ext <;> simp [g.map_zero_zero]
          rw [hab, AddGroupAut.map_add, AddCocycleExt.add_snd, hpos a, hpos b,
            g.map_zero_zero, add_zero] }
    let φ : AddGroupAut H := Multiplicative.ofAdd
      { toFun := fun x ↦ (ψ.toAdd ⟨x, 0⟩).fst
        invFun := fun x ↦ (ψ⁻¹.toAdd ⟨x, 0⟩).fst
        left_inv := fun x ↦ by
          dsimp only
          rw [← hdec' (ψ.toAdd ⟨x, 0⟩).fst (ψ.toAdd ⟨x, 0⟩).snd, AddGroupAut.inv_apply_apply]
        right_inv := fun x ↦ by
          dsimp only
          have h := congrArg AddCocycleExt.fst (hdec (ψ⁻¹.toAdd ⟨x, 0⟩).fst (ψ⁻¹.toAdd ⟨x, 0⟩).snd)
          rw [AddGroupAut.apply_inv_apply] at h; exact h.symm
        map_add' := fun x y ↦ by
          have h1 := congrArg AddCocycleExt.fst (hdec (x + y) (g (x, y)))
          have hxy : (⟨x + y, g (x, y)⟩ : AddCocycleExt H A g) = ⟨x, 0⟩ + ⟨y, 0⟩ := by
            ext <;> simp
          rw [hxy, AddGroupAut.map_add, AddCocycleExt.add_fst] at h1; exact h1.symm }
    exact ⟨φ, θ, fun x ↦ (ψ.toAdd ⟨x, 0⟩).snd, hdec⟩

/-- Compatibility condition for $(\phi, \theta, \lambda)$ to define an automorphism in `AddAutA g`.
-/
def IsAddCocycleExtAutData (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) : Prop :=
  ∀ x y : H, lam (x + y) + θ.toAdd (g (x, y)) = lam x + lam y + g (φ.toAdd x, φ.toAdd y)

theorem isAddCocycleExtAutData_def (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) :
    IsAddCocycleExtAutData g φ θ lam =
      ∀ x y : H, lam (x + y) + θ.toAdd (g (x, y)) = lam x + lam y + g (φ.toAdd x, φ.toAdd y) := by
  rfl

theorem IsAddCocycleExtAutData.map_zero {g : SymGroupZ2N H A} {φ : AddGroupAut H}
    {θ : AddGroupAut A} {lam : H → A} (h : IsAddCocycleExtAutData g φ θ lam) : lam 0 = 0 := by
  have h0 := h 0 0
  rw [add_zero, g.map_zero_zero, AddGroupAut.map_zero, AddGroupAut.map_zero, g.map_zero_zero,
    add_zero, add_zero] at h0
  exact left_eq_add.mp h0

/-- Construct an automorphism in `AddAutA g` from compatible data $(\phi, \theta, \lambda)$. -/
def addAutAOfData (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) (h : IsAddCocycleExtAutData g φ θ lam) : AddAutA g :=
  ⟨Multiplicative.ofAdd
    { toFun := fun p ↦ ⟨φ.toAdd p.fst, lam p.fst + θ.toAdd p.snd⟩
      invFun := fun p ↦ ⟨φ⁻¹.toAdd p.fst, -θ⁻¹.toAdd (lam (φ⁻¹.toAdd p.fst)) + θ⁻¹.toAdd p.snd⟩
      left_inv := fun p ↦ AddCocycleExt.ext (AddGroupAut.inv_apply_apply φ p.fst) <| by
        dsimp only; rw [AddGroupAut.inv_apply_apply, AddGroupAut.map_add,
          AddGroupAut.inv_apply_apply]; abel
      right_inv := fun p ↦ AddCocycleExt.ext (AddGroupAut.apply_inv_apply φ p.fst) <| by
        dsimp only; rw [AddGroupAut.map_add, AddGroupAut.map_neg, AddGroupAut.apply_inv_apply,
          AddGroupAut.apply_inv_apply]; abel
      map_add' := fun p q ↦ AddCocycleExt.ext (AddGroupAut.map_add φ p.fst q.fst) <| by
        change lam (p.fst + q.fst) + θ.toAdd (p.snd + q.snd + g (p.fst, q.fst)) =
          lam p.fst + θ.toAdd p.snd + (lam q.fst + θ.toAdd q.snd) +
            g (φ.toAdd p.fst, φ.toAdd q.fst)
        rw [AddGroupAut.map_add, AddGroupAut.map_add]
        have hc := h p.fst q.fst
        calc
          _ = (lam (p.fst + q.fst) + θ.toAdd (g (p.fst, q.fst))) +
              θ.toAdd p.snd + θ.toAdd q.snd := by abel
          _ = (lam p.fst + lam q.fst + g (φ.toAdd p.fst, φ.toAdd q.fst)) +
              θ.toAdd p.snd + θ.toAdd q.snd := by rw [hc]
          _ = _ := by abel },
    ⟨φ, θ, lam, fun _ _ ↦ rfl⟩⟩

@[simp, grind =]
theorem addAutAOfData_apply (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) (h : IsAddCocycleExtAutData g φ θ lam) (x : H) (a : A) :
    (addAutAOfData g φ θ lam h).1.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩ := by rfl

/-- Characterization of automorphisms of $H \times_g A$ in `AddAutA g`. -/
theorem exists_addGroupAut_eq_iff (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) :
    (∃ ψ : AddGroupAut (AddCocycleExt H A g),
      ∀ (x : H) (a : A), ψ.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩) ↔
      IsAddCocycleExtAutData g φ θ lam := by
  refine ⟨?_, fun h ↦ ⟨(addAutAOfData g φ θ lam h).1, fun _ _ ↦ rfl⟩⟩
  rintro ⟨ψ, hψ⟩ x y
  have hxy : (⟨x + y, g (x, y)⟩ : AddCocycleExt H A g) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
  have hadd := congrArg AddCocycleExt.snd (hxy ▸ AddGroupAut.map_add ψ ⟨x, 0⟩ ⟨y, 0⟩)
  rw [hψ, hψ, hψ, AddCocycleExt.add_snd, AddGroupAut.map_zero, add_zero, add_zero] at hadd
  exact hadd

end GroupWellsExactSequence

/-- For the trivial action of `Multiplicative H` on `A`, additive homomorphisms `H →+ A`
correspond bijectively to 1-cocycles `Multiplicative H → A`. -/
def addMonoidHomEquivTrivialCocycle₁ (H A : Type*) [AddCommGroup H] [AddCommGroup A] :
    (H →+ A) ≃
      {f : Multiplicative H → A //
        @groupCohomology.IsCocycle₁ (Multiplicative H) A _ _ ⟨fun _ a ↦ a⟩ f} where
  toFun lam := ⟨fun x ↦ lam x.toAdd, fun x y ↦ by
    change lam (x * y).toAdd = lam y.toAdd + lam x.toAdd; rw [toAdd_mul, map_add, add_comm]⟩
  invFun f :=
    { toFun := fun x ↦ f.1 (Multiplicative.ofAdd x)
      map_zero' := by
        have h := f.2 1 1; change f.1 (1 * 1) = f.1 1 + f.1 1 at h
        rw [mul_one] at h; exact left_eq_add.mp h
      map_add' := fun x y ↦ by
        have h := f.2 (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
        change f.1 (Multiplicative.ofAdd x * Multiplicative.ofAdd y) =
          f.1 (Multiplicative.ofAdd y) + f.1 (Multiplicative.ofAdd x) at h
        rw [← ofAdd_add, add_comm (f.1 _)] at h; exact h }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

section GroupWellsHomomorphisms

variable {H A : Type*} [AddCommGroup H] [AddCommGroup A]

/-- The monomorphism $j : \mathbf{Z}^1(H; A) \to \mathbf{Aut}_A(H \times_g A)$. -/
def groupWellsJ (g : SymGroupZ2N H A) : Multiplicative (H →+ A) →* AddAutA g where
  toFun lam :=
    addAutAOfData g 1 1 lam.toAdd fun x y ↦ by simp only [AddGroupAut.one_apply, map_add]
  map_one' := Subtype.ext <| Multiplicative.toAdd.injective <| by
    ext ⟨x, a⟩
    · rfl
    · change (0 : H →+ A) x + a = a; simp
  map_mul' lam₁ lam₂ := Subtype.ext <| Multiplicative.toAdd.injective <| by
    ext ⟨x, a⟩
    · rfl
    · change (lam₁.toAdd + lam₂.toAdd) x + a = lam₁.toAdd x + (lam₂.toAdd x + a)
      simp [add_assoc]

@[simp, grind =]
theorem groupWellsJ_apply (g : SymGroupZ2N H A) (lam : Multiplicative (H →+ A)) (x : H) (a : A) :
    (groupWellsJ g lam).1.toAdd ⟨x, a⟩ = ⟨x, lam.toAdd x + a⟩ := by rfl

private def groupWellsPhiFst (g : SymGroupZ2N H A) (ψ : AddAutA g) : AddGroupAut H :=
  Multiplicative.ofAdd
    { toFun := fun x ↦ (ψ.1.toAdd ⟨x, 0⟩).fst
      invFun := fun x ↦ (ψ.1⁻¹.toAdd ⟨x, 0⟩).fst
      left_inv := fun x ↦ by
        dsimp only; rcases ψ.2 with ⟨φ, θ, lam, hψ⟩
        rw [hψ, addAutA_inv_formula hψ, AddGroupAut.inv_apply_apply]
      right_inv := fun x ↦ by
        dsimp only; rcases ψ.2 with ⟨φ, θ, lam, hψ⟩
        rw [addAutA_inv_formula hψ, hψ, AddGroupAut.apply_inv_apply]
      map_add' := fun x y ↦ by
        rcases ψ.2 with ⟨φ, θ, lam, hψ⟩; rw [hψ, hψ, hψ, AddGroupAut.map_add] }

private def groupWellsPhiSnd (g : SymGroupZ2N H A) (ψ : AddAutA g) : AddGroupAut A :=
  Multiplicative.ofAdd
    { toFun := fun a ↦ (ψ.1.toAdd ⟨0, a⟩).snd
      invFun := fun a ↦ (ψ.1⁻¹.toAdd ⟨0, a⟩).snd
      left_inv := fun a ↦ by
        dsimp only; rcases ψ.2 with ⟨φ, θ, lam, hψ⟩; have h0 := addAutA_lam_zero hψ
        rw [hψ, addAutA_inv_formula hψ]
        simp only [h0, zero_add, AddGroupAut.map_zero, neg_zero, AddGroupAut.inv_apply_apply]
      right_inv := fun a ↦ by
        dsimp only; rcases ψ.2 with ⟨φ, θ, lam, hψ⟩; have h0 := addAutA_lam_zero hψ
        rw [addAutA_inv_formula hψ, hψ]
        simp only [h0, zero_add, AddGroupAut.map_zero, neg_zero, AddGroupAut.apply_inv_apply]
      map_add' := fun a b ↦ by
        rcases ψ.2 with ⟨φ, θ, lam, hψ⟩; have h0 := addAutA_lam_zero hψ
        rw [hψ, hψ, hψ, h0, zero_add, zero_add, zero_add, AddGroupAut.map_add] }

/-- The natural homomorphism $\Phi : \mathbf{Aut}_A(H \times_g A) \to
\mathbf{Aut}(H) \times \mathbf{Aut}(A)$. -/
def groupWellsPhi (g : SymGroupZ2N H A) : AddAutA g →* AddGroupAut H × AddGroupAut A where
  toFun ψ := (groupWellsPhiFst g ψ, groupWellsPhiSnd g ψ)
  map_one' := by ext x <;> rfl
  map_mul' ψ₁ ψ₂ := by
    rcases ψ₁.2 with ⟨φ₁, θ₁, lam₁, h₁⟩; rcases ψ₂.2 with ⟨φ₂, θ₂, lam₂, h₂⟩
    have hlam₂ := addAutA_lam_zero h₂
    ext x
    · change (ψ₁.1.toAdd (ψ₂.1.toAdd ⟨x, 0⟩)).fst =
        (ψ₁.1.toAdd ⟨(ψ₂.1.toAdd ⟨x, 0⟩).fst, 0⟩).fst
      rw [h₂, h₁, h₁]
    · change (ψ₁.1.toAdd (ψ₂.1.toAdd ⟨0, x⟩)).snd =
        (ψ₁.1.toAdd ⟨0, (ψ₂.1.toAdd ⟨0, x⟩).snd⟩).snd
      rw [h₂, AddGroupAut.map_zero, hlam₂, zero_add, h₁]

@[simp, grind =]
theorem groupWellsPhi_fst_apply (g : SymGroupZ2N H A) (ψ : AddAutA g) (x : H) :
    (groupWellsPhi g ψ).1.toAdd x = (ψ.1.toAdd ⟨x, 0⟩).fst := by rfl

@[simp, grind =]
theorem groupWellsPhi_snd_apply (g : SymGroupZ2N H A) (ψ : AddAutA g) (a : A) :
    (groupWellsPhi g ψ).2.toAdd a = (ψ.1.toAdd ⟨0, a⟩).snd := by rfl

@[simp, grind =]
theorem groupWellsPhi_addAutAOfData (g : SymGroupZ2N H A) (φ : AddGroupAut H) (θ : AddGroupAut A)
    (lam : H → A) (h : IsAddCocycleExtAutData g φ θ lam) :
    groupWellsPhi g (addAutAOfData g φ θ lam h) = (φ, θ) := by
  ext x
  · rfl
  · change lam 0 + θ.toAdd x = θ.toAdd x; rw [h.map_zero, zero_add]

private lemma groupWellsPhi_eq_of_formula {g : SymGroupZ2N H A} {ψ : AddAutA g}
    {φ : AddGroupAut H} {θ : AddGroupAut A} {lam : H → A}
    (hψ : ∀ (x : H) (a : A), ψ.1.toAdd ⟨x, a⟩ = ⟨φ.toAdd x, lam x + θ.toAdd a⟩) :
    groupWellsPhi g ψ = (φ, θ) := by
  have hlam0 := addAutA_lam_zero hψ
  ext x
  · rw [groupWellsPhi_fst_apply, hψ]
  · rw [groupWellsPhi_snd_apply, hψ, hlam0, zero_add]

/-- The map $j : \mathbf{Z}^1(H; A) \to \mathbf{Aut}_A(H \times_g A)$ is injective. -/
theorem groupWellsJ_injective (g : SymGroupZ2N H A) : Function.Injective (groupWellsJ g) := by
  intro lam₁ lam₂ h
  apply Multiplicative.toAdd.injective; ext x
  simpa only [groupWellsJ_apply, add_zero] using
    congrArg (fun ψ : AddAutA g ↦ (ψ.1.toAdd ⟨x, 0⟩).snd) h

/-- Exactness at $\mathbf{Aut}_A(H \times_g A)$: $\mathrm{im}(j) = \ker(\Phi)$. -/
theorem range_groupWellsJ_eq_ker_groupWellsPhi (g : SymGroupZ2N H A) :
    (groupWellsJ g).range = (groupWellsPhi g).ker := by
  ext ψ
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, rfl⟩
    rw [MonoidHom.mem_ker]
    exact groupWellsPhi_eq_of_formula (φ := 1) (θ := 1) (lam := lam.toAdd) (groupWellsJ_apply g lam)
  · intro hker
    rw [MonoidHom.mem_ker] at hker
    rcases ψ.2 with ⟨φ, θ, lam, hψ⟩
    have hphi := groupWellsPhi_eq_of_formula hψ
    rw [hker] at hphi
    obtain ⟨rfl, rfl⟩ : φ = 1 ∧ θ = 1 :=
      ⟨(congrArg Prod.fst hphi).symm, (congrArg Prod.snd hphi).symm⟩
    have hdata : IsAddCocycleExtAutData g 1 1 lam :=
      (exists_addGroupAut_eq_iff g 1 1 lam).mp ⟨ψ.1, hψ⟩
    let lamHom : H →+ A :=
      { toFun := lam
        map_zero' := hdata.map_zero
        map_add' := fun x y ↦ by
          have hc := hdata x y; simp only [AddGroupAut.one_apply] at hc
          exact add_right_cancel hc }
    refine ⟨Multiplicative.ofAdd lamHom, Subtype.ext <| Multiplicative.toAdd.injective ?_⟩
    ext ⟨x, a⟩ <;> rw [groupWellsJ_apply, hψ, AddGroupAut.one_apply]; rfl

/-- Exactness at $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$: $\mathrm{im}(\Phi) = \Omega^{-1}(0)$.
-/
theorem range_groupWellsPhi_eq_preimage_zero (g : SymGroupZ2N H A) :
    Set.range (groupWellsPhi g) =
      groupWellsMap (QuotientAddGroup.mk g : SymGroupH2 H A) ⁻¹' {0} := by
  ext p
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, groupWellsMap_eq_zero_iff,
    smul_mk_symGroupH2, QuotientAddGroup.eq, mem_SymGroupB2N_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, rfl⟩
    rcases ψ.2 with ⟨φ, θ, lam, hψ⟩
    rw [groupWellsPhi_eq_of_formula hψ]
    have hdata : IsAddCocycleExtAutData g φ θ lam :=
      (exists_addGroupAut_eq_iff g φ θ lam).mp ⟨ψ.1, hψ⟩
    refine ⟨fun u ↦ lam (φ⁻¹.toAdd u), by dsimp only; rw [AddGroupAut.map_zero, hdata.map_zero],
      SymGroupZ2N.ext fun u v ↦ ?_⟩
    rw [symGroupCoboundaryZ2N_apply, SymGroupZ2N.add_apply, SymGroupZ2N.neg_apply,
      smul_symGroupZ2N_apply]
    have hc := hdata (φ⁻¹.toAdd u) (φ⁻¹.toAdd v)
    rw [← AddGroupAut.map_add, AddGroupAut.apply_inv_apply, AddGroupAut.apply_inv_apply] at hc
    calc
      _ = (lam (φ⁻¹.toAdd (u + v)) + θ.toAdd (g (φ⁻¹.toAdd u, φ⁻¹.toAdd v))) -
          lam (φ⁻¹.toAdd u) - lam (φ⁻¹.toAdd v) - θ.toAdd (g (φ⁻¹.toAdd u, φ⁻¹.toAdd v)) := by abel
      _ = (lam (φ⁻¹.toAdd u) + lam (φ⁻¹.toAdd v) + g (u, v)) -
          lam (φ⁻¹.toAdd u) - lam (φ⁻¹.toAdd v) - θ.toAdd (g (φ⁻¹.toAdd u, φ⁻¹.toAdd v)) := by
        rw [hc]
      _ = _ := by abel
  · rintro ⟨μ, hμ0, hμ⟩
    have hdata : IsAddCocycleExtAutData g p.1 p.2 (fun x ↦ μ (p.1.toAdd x)) := fun x y ↦ by
      dsimp only
      have hval := congrArg (fun k : SymGroupZ2N H A ↦ k (p.1.toAdd x, p.1.toAdd y)) hμ
      simp only [symGroupCoboundaryZ2N_apply, SymGroupZ2N.add_apply, SymGroupZ2N.neg_apply,
        smul_symGroupZ2N_apply, AddGroupAut.inv_apply_apply] at hval
      rw [AddGroupAut.map_add]
      calc
        _ = (μ (p.1.toAdd x + p.1.toAdd y) - μ (p.1.toAdd x) - μ (p.1.toAdd y)) +
            μ (p.1.toAdd x) + μ (p.1.toAdd y) + p.2.toAdd (g (x, y)) := by abel
        _ = (-p.2.toAdd (g (x, y)) + g (p.1.toAdd x, p.1.toAdd y)) +
            μ (p.1.toAdd x) + μ (p.1.toAdd y) + p.2.toAdd (g (x, y)) := by rw [hval]
        _ = _ := by abel
    exact ⟨addAutAOfData g p.1 p.2 (fun x ↦ μ (p.1.toAdd x)) hdata,
      groupWellsPhi_addAutAOfData g p.1 p.2 _ hdata⟩

/-- Exactness at $\mathbf{Aut}(H) \times \mathbf{Aut}(A)$ via $\Omega$ valued in
$\mathbf{H}^2(H; A)$. -/
theorem range_groupWellsPhi_eq_preimage_zero_groupH2 (g : SymGroupZ2N H A) :
    Set.range (groupWellsPhi g) =
      groupWellsMapH2 (QuotientAddGroup.mk g.toGroupZ2N : GroupH2 H A) ⁻¹' {0} := by
  rw [range_groupWellsPhi_eq_preimage_zero]
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← SymGroupH2.toGroupH2_mk, ← SymGroupH2.toGroupH2_groupWellsMap]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦
    SymGroupH2.toGroupH2_injective H A (h.trans (map_zero _).symm)⟩

/-- Wells exact sequence `(6.4)` for central extensions of abelian groups:
$1 \to \mathbf{Z}^1(H; A) \xrightarrow{j} \mathbf{Aut}_A(H \times_g A) \xrightarrow{\Phi}
\mathbf{Aut}(H) \times \mathbf{Aut}(A) \xrightarrow{\Omega} \mathbf{H}_{\mathrm{sym}}^2(H; A)$.
-/
theorem group_wells_exact_sequence (g : SymGroupZ2N H A) :
    Function.Injective (groupWellsJ g) ∧
    (groupWellsJ g).range = (groupWellsPhi g).ker ∧
    Set.range (groupWellsPhi g) =
      groupWellsMap (QuotientAddGroup.mk g : SymGroupH2 H A) ⁻¹' {0} :=
  ⟨groupWellsJ_injective g, range_groupWellsJ_eq_ker_groupWellsPhi g,
    range_groupWellsPhi_eq_preimage_zero g⟩

end GroupWellsHomomorphisms

section CategoriesAndForgetfulFunctor

open CategoryTheory

universe u

/-- The category $\mathcal{L}$ of linear cycle sets. -/
structure LinearCycleSetCat : Type (u + 1) where
  /-- Underlying type of the linear cycle set. -/
  carrier : Type u
  /-- Linear cycle set structure on `carrier`. -/
  [str : LinearCycleSet carrier]

namespace LinearCycleSetCat

instance instLinearCycleSet (X : LinearCycleSetCat.{u}) : LinearCycleSet X.carrier := X.str

/-- Construct an object of `LinearCycleSetCat` from a type equipped with `LinearCycleSet`. -/
abbrev of (X : Type u) [LinearCycleSet X] : LinearCycleSetCat.{u} := ⟨X⟩

/-- Category structure on `LinearCycleSetCat` with morphisms `LinearCycleSetHom`. -/
instance instCategory : Category LinearCycleSetCat.{u} where
  Hom X Y := LinearCycleSetHom X.carrier Y.carrier
  id X := LinearCycleSetHom.id X.carrier
  comp f g := g.comp f
  id_comp _ := LinearCycleSetHom.comp_id _
  comp_id _ := LinearCycleSetHom.id_comp _
  assoc _ _ _ := LinearCycleSetHom.comp_assoc _ _ _

end LinearCycleSetCat

/-- The forgetful functor $\mathcal{F} : \mathcal{L} \to \mathcal{A}$ mapping a linear cycle set
to its underlying abelian group. -/
@[expose]
def forgetfulFunctor : LinearCycleSetCat.{u} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of X.carrier
  map f := AddCommGrpCat.ofHom f.toAddMonoidHom
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

@[simp, grind =]
theorem forgetfulFunctor_obj (X : LinearCycleSetCat.{u}) :
    forgetfulFunctor.obj X = AddCommGrpCat.of X.carrier := by rfl

@[simp, grind =]
theorem forgetfulFunctor_map {X Y : LinearCycleSetCat.{u}} (f : X ⟶ Y) :
    forgetfulFunctor.map f = AddCommGrpCat.ofHom f.toAddMonoidHom := by rfl

/-- The forgetful functor $\mathcal{F} : \mathcal{L} \to \mathcal{A}$ is faithful. -/
instance instFaithfulForgetfulFunctor : forgetfulFunctor.{u}.Faithful where
  map_injective h := LinearCycleSetHom.ext fun x ↦ congrArg (fun k ↦ k x) h

end CategoriesAndForgetfulFunctor

section NonVacuityWitness

/-- Non-vacuity witness for the abelian-group Wells exact sequence and forgetful functor on
nontrivial objects (`ZMod4LinearCycleSet` and `ZMod 2`). -/
theorem exists_nontrivial_group_wells_and_forgetful :
    ∃ (X : LinearCycleSetCat.{0}) (A : Type) (_ : AddCommGroup A) (g : SymGroupZ2N X.carrier A),
      Nontrivial X.carrier ∧ Nontrivial A ∧
      Function.Injective (groupWellsJ g) ∧
      (groupWellsJ g).range = (groupWellsPhi g).ker ∧
      Set.range (groupWellsPhi g) =
        groupWellsMap (QuotientAddGroup.mk g : SymGroupH2 X.carrier A) ⁻¹' {0} :=
  ⟨LinearCycleSetCat.of ZMod4LinearCycleSet, ZMod 2, inferInstance, 0, inferInstance,
    inferInstance, group_wells_exact_sequence (0 : SymGroupZ2N ZMod4LinearCycleSet (ZMod 2))⟩

end NonVacuityWitness

end Papers.arxiv_2102_12709
