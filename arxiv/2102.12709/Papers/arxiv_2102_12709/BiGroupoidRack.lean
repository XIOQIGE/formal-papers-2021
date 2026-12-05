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

public import PaperLib.Algebra.LeftBrace.CycleSet
public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.YangBaxter

/-!
# Bi-Groupoids, Racks, Abelian Inner Automorphism Groups, and Cycle Sets

Formalization of Section 2 (Lemma 2.1 and Proposition 2.2) of Bardakov--Singh,
*A Wells type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation*,
concerning set-theoretic Yang--Baxter solutions arising from bi-groupoids and racks, the
characterization of racks with abelian inner automorphism group (`IsAbelianInnRack`), and the
resulting cycle set construction.

## Main declarations

- `Papers.arxiv_2102_12709.biGroupoidMap`: the bi-groupoid map
  $S(x, y) = (x \cdot y, y \ast x)$ on $X \times X$.
- `Papers.arxiv_2102_12709.isYBESolution_biGroupoidMap_iff`: three-identity characterization of
  when a bi-groupoid map satisfies the set-theoretic Yang--Baxter equation.
- `Papers.arxiv_2102_12709.isYBESolution_biGroupoidMap_snd_iff`,
  `Papers.arxiv_2102_12709.isNondegenerateYBESolution_biGroupoidMap_snd_iff`,
  `Papers.arxiv_2102_12709.isNondegenerateYBESolution_biGroupoidMap_iff_exists_rack`:
  specialization to $x \cdot y = y$ and correspondence with left self-distributivity and racks.
- `Papers.arxiv_2102_12709.IsAbelianInnRack`,
  `Papers.arxiv_2102_12709.isAbelianInnRack_iff_comm_innerAutSubgroup`: equivalence between
  commuting left rack translations and commutativity of `Rack.innerAutSubgroup`.
- `Papers.arxiv_2102_12709.rackToCycleSetOfIsAbelianInn`,
  `Papers.arxiv_2102_12709.rackToCycleSetOfCommInn`: non-degenerate `YangBaxter.CycleSet`
  structure on any rack with abelian inner automorphism group.
- `Papers.arxiv_2102_12709.zmodTransRack`, `Papers.arxiv_2102_12709.zmodTransCycleSet`,
  `Papers.arxiv_2102_12709.zmod3TransCycleSet_sigma_zero_ne_one`,
  `Papers.arxiv_2102_12709.not_comm_innerAutSubgroup_dihedral_three`,
  `Papers.arxiv_2102_12709.exists_nontrivial_rack_isAbelianInn_and_not`: nontrivial positive and
  negative witnesses on `ZMod 3`, `Quandle.Dihedral 3`, and `Quandle.Conj (Equiv.Perm (Fin 3))`.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 2 (``, lines 146--186):
  - Lemma 2.1(1) ↔ `isYBESolution_biGroupoidMap_iff`.
  - Lemma 2.1(2) and subsequent rack remark ↔ `isYBESolution_biGroupoidMap_snd_iff`,
    `isNondegenerateYBESolution_biGroupoidMap_snd_iff`,
    `isNondegenerateYBESolution_biGroupoidMap_rack`, `rackOfIsNondegenerateBiGroupoidMap`,
    `isNondegenerateYBESolution_biGroupoidMap_iff_exists_rack`.
  - Abelian rack definition & $\mathrm{Inn}(X)$ equivalence ↔ `IsAbelianInnRack`,
    `isAbelianInnRack_iff_comm_innerAutSubgroup`.
  - Proposition 2.2 ↔ `rackToCycleSetOfIsAbelianInn`, `rackToCycleSetOfCommInn`,
    `isNondegenerate_rackToCycleSetOfIsAbelianInn`, `isNondegenerate_rackToCycleSetOfCommInn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12709

open scoped Quandles

/-! ### Section 1: Bi-Groupoid Solutions of the Yang--Baxter Equation and Racks -/

section BiGroupoid

variable {X : Type*}

/-- The map $S : X \times X \to X \times X$ associated to two binary operations `mul` and `op`
on $X$, defined by $S(x, y) = (\mathrm{mul}\, x\, y, \mathrm{op}\, y\, x)$. -/
def biGroupoidMap (mul op : X → X → X) (p : X × X) : X × X :=
  (mul p.1 p.2, op p.2 p.1)

/-- Definitional equality for `biGroupoidMap`. -/
lemma biGroupoidMap_def (mul op : X → X → X) (p : X × X) :
    biGroupoidMap mul op p = (mul p.1 p.2, op p.2 p.1) :=
  rfl

/-- Evaluation of `biGroupoidMap mul op` on a pair `(x, y)`. -/
@[simp, grind =]
lemma biGroupoidMap_apply (mul op : X → X → X) (x y : X) :
    biGroupoidMap mul op (x, y) = (mul x y, op y x) :=
  rfl

/-- The left component map $\lambda_x$ of `biGroupoidMap mul op` is `mul x`. -/
@[simp, grind =]
theorem ybeLeft_biGroupoidMap (mul op : X → X → X) (x : X) :
    YangBaxter.ybeLeft (biGroupoidMap mul op) x = mul x := by
  ext y
  rw [YangBaxter.ybeLeft_apply, biGroupoidMap_apply]

/-- The right component map $\rho_y$ of `biGroupoidMap mul op` is `op y`. -/
@[simp, grind =]
theorem ybeRight_biGroupoidMap (mul op : X → X → X) (y : X) :
    YangBaxter.ybeRight (biGroupoidMap mul op) y = op y := by
  ext x
  rw [YangBaxter.ybeRight_apply, biGroupoidMap_apply]

/-- Specialization of `biGroupoidMap` with `mul x y = y` conjugates the crossing braiding
`YangBaxter.crossingBraiding op` by `Prod.swap`. -/
theorem biGroupoidMap_snd_comp_swap {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X) :
    biGroupoidMap mul op ∘ Prod.swap = Prod.swap ∘ YangBaxter.crossingBraiding op := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk, biGroupoidMap_apply, hmul,
    YangBaxter.crossingBraiding_apply]

/-- Characterization of when the bi-groupoid map $S(x, y) = (x \cdot y, y \ast x)$ satisfies the
set-theoretic Yang--Baxter equation. -/
theorem isYBESolution_biGroupoidMap_iff (mul op : X → X → X) :
    YangBaxter.IsYBESolution (biGroupoidMap mul op) ↔
      ∀ x y z : X,
        mul x (mul y z) = mul (mul x y) (mul (op y x) z) ∧
        mul (op (mul y z) x) (op z y) = op (mul (op y x) z) (mul x y) ∧
        op (op z y) (op (mul y z) x) = op z (op y x) := by
  rw [YangBaxter.isYBESolution_iff_ybeLeft_ybeRight]
  simp only [ybeLeft_biGroupoidMap, ybeRight_biGroupoidMap]
  refine ⟨fun ⟨h1, h2, h3⟩ x y z ↦ ⟨(h1 x y z).symm, (h2 x y z).symm, (h3 x y z).symm⟩,
    fun h ↦ ⟨fun x y z ↦ (h x y z).1.symm, fun x y z ↦ (h x y z).2.1.symm,
      fun x y z ↦ (h x y z).2.2.symm⟩⟩

/-- When the first operation satisfies $x \cdot y = y$, the bi-groupoid map
$S(x, y) = (y, y \ast x)$ is a set-theoretic Yang--Baxter solution if and only if $\ast$ is left
self-distributive. -/
theorem isYBESolution_biGroupoidMap_snd_iff {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X) :
    YangBaxter.IsYBESolution (biGroupoidMap mul op) ↔
      ∀ x y z : X, op z (op y x) = op (op z y) (op z x) := by
  rw [isYBESolution_biGroupoidMap_iff]
  simp only [hmul, true_and]
  exact ⟨fun h x y z ↦ (h x y z).symm, fun h x y z ↦ (h x y z).symm⟩

/-- When $x \cdot y = y$, the bi-groupoid map $S(x, y) = (y, y \ast x)$ is a non-degenerate
set-theoretic Yang--Baxter solution if and only if $\ast$ is left self-distributive and every left
translation $y \mapsto x \ast y$ is bijective. -/
theorem isNondegenerateYBESolution_biGroupoidMap_snd_iff {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X) :
    YangBaxter.IsNondegenerateYBESolution (biGroupoidMap mul op) ↔
      (∀ x y z : X, op z (op y x) = op (op z y) (op z x)) ∧
        ∀ x : X, Function.Bijective (op x) := by
  rw [YangBaxter.isNondegenerateYBESolution_iff, isYBESolution_biGroupoidMap_snd_iff hmul]
  have hleft : ∀ x : X, Function.Bijective (YangBaxter.ybeLeft (biGroupoidMap mul op) x) := by
    intro x
    rw [ybeLeft_biGroupoidMap]
    simpa only [show mul x = id from funext (hmul x)] using Function.bijective_id
  simp only [ybeRight_biGroupoidMap, hleft, implies_true, true_and]

/-- For every shelf `S`, `biGroupoidMap (fun _ y ↦ y) Shelf.act` conjugates `Shelf.braiding S`
by `Prod.swap`. -/
theorem biGroupoidMap_shelf_comp_swap (S : Type*) [Shelf S] :
    biGroupoidMap (fun _ y ↦ y) (Shelf.act : S → S → S) ∘ Prod.swap =
      Prod.swap ∘ Shelf.braiding S := by
  rw [Shelf.braiding_def]
  exact biGroupoidMap_snd_comp_swap (fun _ _ ↦ rfl) Shelf.act

/-- For every shelf `S`, `biGroupoidMap (fun _ y ↦ y) Shelf.act` is a set-theoretic Yang--Baxter
solution. -/
theorem isYBESolution_biGroupoidMap_shelf (S : Type*) [Shelf S] :
    YangBaxter.IsYBESolution (biGroupoidMap (fun _ y ↦ y) (Shelf.act : S → S → S)) :=
  (isYBESolution_biGroupoidMap_snd_iff (fun _ _ ↦ rfl) Shelf.act).mpr fun _ _ _ ↦
    Shelf.self_distrib

/-- For every rack `R`, `biGroupoidMap (fun _ y ↦ y) Shelf.act` is a non-degenerate set-theoretic
Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_biGroupoidMap_rack (R : Type*) [Rack R] :
    YangBaxter.IsNondegenerateYBESolution (biGroupoidMap (fun _ y ↦ y) (Shelf.act : R → R → R)) :=
  (isNondegenerateYBESolution_biGroupoidMap_snd_iff (fun _ _ ↦ rfl) Shelf.act).mpr
    ⟨fun _ _ _ ↦ Shelf.self_distrib, fun x ↦ (Rack.act' x).bijective⟩

/-- Construct a `Rack` structure on `X` from a non-degenerate bi-groupoid Yang--Baxter solution
with first operation $x \cdot y = y$. -/
@[instance_reducible]
noncomputable def rackOfIsNondegenerateBiGroupoidMap {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X)
    (h : YangBaxter.IsNondegenerateYBESolution (biGroupoidMap mul op)) : Rack X :=
  let h' := (isNondegenerateYBESolution_biGroupoidMap_snd_iff hmul op).mp h
  { act := op
    self_distrib := fun {x y z} ↦ h'.1 z y x
    invAct := fun x y ↦ (Equiv.ofBijective (op x) (h'.2 x)).symm y
    left_inv := fun x y ↦ (Equiv.ofBijective (op x) (h'.2 x)).symm_apply_apply y
    right_inv := fun x y ↦ (Equiv.ofBijective (op x) (h'.2 x)).apply_symm_apply y }

/-- Evaluation of the shelf action of `rackOfIsNondegenerateBiGroupoidMap`. -/
lemma rackOfIsNondegenerateBiGroupoidMap_act {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X)
    (h : YangBaxter.IsNondegenerateYBESolution (biGroupoidMap mul op)) (x y : X) :
    @Shelf.act X (rackOfIsNondegenerateBiGroupoidMap hmul op h).toShelf x y = op x y :=
  rfl

/-- When $x \cdot y = y$, `biGroupoidMap mul op` is a non-degenerate Yang--Baxter solution if and
only if `(X, op)` is a rack. -/
theorem isNondegenerateYBESolution_biGroupoidMap_iff_exists_rack {mul : X → X → X}
    (hmul : ∀ x y : X, mul x y = y) (op : X → X → X) :
    YangBaxter.IsNondegenerateYBESolution (biGroupoidMap mul op) ↔
      ∃ inst : Rack X, ∀ x y : X, @Shelf.act X inst.toShelf x y = op x y := by
  refine ⟨fun h ↦ ⟨rackOfIsNondegenerateBiGroupoidMap hmul op h, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨inst, hop⟩
  have hact : (fun x y ↦ @Shelf.act X inst.toShelf x y) = op := funext₂ hop
  have hr : biGroupoidMap mul op =
      biGroupoidMap (fun _ y ↦ y) (fun x y ↦ @Shelf.act X inst.toShelf x y) := by
    funext ⟨x, y⟩
    simp only [biGroupoidMap_apply, hmul, hact]
  rw [hr]
  exact @isNondegenerateYBESolution_biGroupoidMap_rack X inst

end BiGroupoid

/-! ### Section 2: Racks with Abelian Inner Automorphism Group and Cycle Sets -/

section AbelianInnRack

/-- A rack $X$ is abelian in the inner-automorphism sense (Lebed--Mortier) if its elementary
inner automorphisms commute pairwise: $x \triangleright (y \triangleright z) =
y \triangleright (x \triangleright z)$ for all $x, y, z \in X$. (Distinct from mediality
`Rack.IsAbelian`.) -/
def IsAbelianInnRack (X : Type*) [Rack X] : Prop :=
  ∀ x y z : X, x ◃ (y ◃ z) = y ◃ (x ◃ z)

/-- Definitional equality for `IsAbelianInnRack`. -/
lemma isAbelianInnRack_def (X : Type*) [Rack X] :
    IsAbelianInnRack X = ∀ x y z : X, x ◃ (y ◃ z) = y ◃ (x ◃ z) :=
  rfl

/-- Characterization of `IsAbelianInnRack X` by pairwise commuting left translations. -/
@[simp, grind =]
lemma isAbelianInnRack_iff (X : Type*) [Rack X] :
    IsAbelianInnRack X ↔ ∀ x y z : X, x ◃ (y ◃ z) = y ◃ (x ◃ z) :=
  Iff.rfl

/-- If `IsAbelianInnRack X` holds, elementary inner automorphisms `Rack.innerAut x` and
`Rack.innerAut y` commute in the rack automorphism group. -/
theorem IsAbelianInnRack.innerAut_mul_comm {X : Type*} [Rack X]
    (h : IsAbelianInnRack X) (x y : X) :
    Rack.innerAut x * Rack.innerAut y = Rack.innerAut y * Rack.innerAut x :=
  ShelfEquiv.ext fun z ↦ h x y z

/-- If `IsAbelianInnRack X` holds, conjugation on inner automorphisms is trivial:
`Rack.innerAut (x ◃ y) = Rack.innerAut y`. -/
theorem IsAbelianInnRack.innerAut_act_eq {X : Type*} [Rack X]
    (h : IsAbelianInnRack X) (x y : X) :
    Rack.innerAut (x ◃ y) = Rack.innerAut y := by
  rw [Rack.innerAut_act, h.innerAut_mul_comm x y, mul_inv_cancel_right]

/-- Every rack satisfying `IsAbelianInnRack X` is also medial (`Rack.IsAbelian X`). -/
theorem IsAbelianInnRack.isAbelian {X : Type*} [Rack X]
    (h : IsAbelianInnRack X) : Rack.IsAbelian X := by
  intro x y z w
  have hy : (x ◃ y) ◃ (z ◃ w) = y ◃ (z ◃ w) := by
    simpa only [Rack.innerAut_apply] using
      DFunLike.congr_fun (h.innerAut_act_eq x y) (z ◃ w)
  have hz : (x ◃ z) ◃ (y ◃ w) = z ◃ (y ◃ w) := by
    simpa only [Rack.innerAut_apply] using
      DFunLike.congr_fun (h.innerAut_act_eq x z) (y ◃ w)
  rw [hy, hz, h y z w]

private lemma commute_of_mem_closure_innerAut {X : Type*} [Rack X]
    (hAb : IsAbelianInnRack X) {u : X ≃◃ X}
    (hu : u ∈ Subgroup.closure (Set.range (Rack.innerAut : X → X ≃◃ X))) (y : X) :
    Commute u (Rack.innerAut y) := by
  induction hu using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hAb.innerAut_mul_comm x y
  | one => exact Commute.one_left _
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_left ih₂
  | inv _ _ ih => exact ih.inv_left

/-- A rack $X$ satisfies `IsAbelianInnRack X` if and only if its inner automorphism subgroup
`Rack.innerAutSubgroup X` is abelian. -/
theorem isAbelianInnRack_iff_comm_innerAutSubgroup (X : Type*) [Rack X] :
    IsAbelianInnRack X ↔ ∀ g h : Rack.innerAutSubgroup X, g * h = h * g := by
  refine ⟨fun hAb g h ↦ Subtype.ext ?_, fun hcomm x y z ↦ ?_⟩
  · have hg : (g : X ≃◃ X) ∈ Subgroup.closure (Set.range (Rack.innerAut : X → X ≃◃ X)) := g.2
    have hh : (h : X ≃◃ X) ∈ Subgroup.closure (Set.range (Rack.innerAut : X → X ≃◃ X)) := h.2
    change Commute (g : X ≃◃ X) (h : X ≃◃ X)
    exact Subgroup.closure_induction
      (fun _ hy ↦ by
        obtain ⟨y, rfl⟩ := hy
        exact commute_of_mem_closure_innerAut hAb hg y)
      (Commute.one_right _)
      (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.mul_right ih₂)
      (fun _ _ ih ↦ ih.inv_right)
      hh
  · have hxy := congrArg (fun k : Rack.innerAutSubgroup X ↦ (k : X ≃◃ X) z)
      (hcomm ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩
             ⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩)
    simpa only [Subgroup.coe_mul, ShelfEquiv.mul_apply, Rack.innerAut_apply] using hxy

/-- Construct a `YangBaxter.CycleSet` structure on any rack $X$ satisfying `IsAbelianInnRack X`,
with left multiplication given by `Rack.act'`. -/
@[instance_reducible]
def rackToCycleSetOfIsAbelianInn (X : Type*) [Rack X]
    (h : IsAbelianInnRack X) : YangBaxter.CycleSet X where
  sigma := Rack.act'
  cycle_eq x y z := by
    change (x ◃ y) ◃ (x ◃ z) = (y ◃ x) ◃ (y ◃ z)
    rw [← Rack.self_distrib, ← Rack.self_distrib]
    exact h x y z

/-- Definitional equality for `rackToCycleSetOfIsAbelianInn`. -/
lemma rackToCycleSetOfIsAbelianInn_def (X : Type*) [Rack X] (h : IsAbelianInnRack X) :
    (rackToCycleSetOfIsAbelianInn X h).sigma = Rack.act' :=
  rfl

/-- Evaluation of left multiplication in `rackToCycleSetOfIsAbelianInn`. -/
@[simp, grind =]
lemma rackToCycleSetOfIsAbelianInn_sigma_apply (X : Type*) [Rack X]
    (h : IsAbelianInnRack X) (x y : X) :
    (rackToCycleSetOfIsAbelianInn X h).sigma x y = x ◃ y :=
  rfl

/-- The cycle set `rackToCycleSetOfIsAbelianInn X h` is automatically non-degenerate, because its
squaring map is the rack bijection `Rack.selfApplyEquiv X`. -/
theorem isNondegenerate_rackToCycleSetOfIsAbelianInn (X : Type*) [Rack X]
    (h : IsAbelianInnRack X) :
    @YangBaxter.CycleSet.IsNondegenerate X (rackToCycleSetOfIsAbelianInn X h) :=
  @YangBaxter.CycleSet.IsNondegenerate.mk X (rackToCycleSetOfIsAbelianInn X h)
    (Rack.selfApplyEquiv X).bijective

/-- Construct a `YangBaxter.CycleSet` structure on any rack $X$ whose inner automorphism subgroup
`Rack.innerAutSubgroup X` is abelian, with left multiplication given by `Rack.act'`. -/
@[instance_reducible]
def rackToCycleSetOfCommInn (X : Type*) [Rack X]
    (h : ∀ g h' : Rack.innerAutSubgroup X, g * h' = h' * g) : YangBaxter.CycleSet X :=
  rackToCycleSetOfIsAbelianInn X ((isAbelianInnRack_iff_comm_innerAutSubgroup X).mpr h)

/-- Definitional equality for `rackToCycleSetOfCommInn`. -/
lemma rackToCycleSetOfCommInn_def (X : Type*) [Rack X]
    (h : ∀ g h' : Rack.innerAutSubgroup X, g * h' = h' * g) :
    (rackToCycleSetOfCommInn X h).sigma = Rack.act' :=
  rfl

/-- Evaluation of left multiplication in `rackToCycleSetOfCommInn`. -/
@[simp, grind =]
lemma rackToCycleSetOfCommInn_sigma_apply (X : Type*) [Rack X]
    (h : ∀ g h' : Rack.innerAutSubgroup X, g * h' = h' * g) (x y : X) :
    (rackToCycleSetOfCommInn X h).sigma x y = x ◃ y :=
  rfl

/-- The cycle set `rackToCycleSetOfCommInn X h` is automatically non-degenerate. -/
theorem isNondegenerate_rackToCycleSetOfCommInn (X : Type*) [Rack X]
    (h : ∀ g h' : Rack.innerAutSubgroup X, g * h' = h' * g) :
    @YangBaxter.CycleSet.IsNondegenerate X (rackToCycleSetOfCommInn X h) :=
  isNondegenerate_rackToCycleSetOfIsAbelianInn X _

end AbelianInnRack

/-! ### Section 3: Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The translation rack structure on `ZMod n` defined by $x \triangleright y = y + 1$ and
$x \triangleright^{-1} y = y - 1$. -/
@[instance_reducible]
def zmodTransRack (n : ℕ) : Rack (ZMod n) where
  act _ y := y + 1
  self_distrib := rfl
  invAct _ y := y - 1
  left_inv _ y := add_sub_cancel_right y 1
  right_inv _ y := sub_add_cancel y 1

/-- Evaluation of the forward rack action of `zmodTransRack n`. -/
@[simp, grind =]
lemma zmodTransRack_act (n : ℕ) (x y : ZMod n) :
    @Shelf.act (ZMod n) (zmodTransRack n).toShelf x y = y + 1 :=
  rfl

/-- Evaluation of the inverse rack action of `zmodTransRack n`. -/
@[simp, grind =]
lemma zmodTransRack_invAct (n : ℕ) (x y : ZMod n) :
    @Rack.invAct (ZMod n) (zmodTransRack n) x y = y - 1 :=
  rfl

/-- Every translation rack `zmodTransRack n` has commuting left translations
(`IsAbelianInnRack`). -/
theorem isAbelianInnRack_zmodTransRack (n : ℕ) :
    @IsAbelianInnRack (ZMod n) (zmodTransRack n) :=
  fun _ _ _ ↦ rfl

/-- The inner automorphism subgroup of `zmodTransRack n` is abelian. -/
theorem comm_innerAutSubgroup_zmodTransRack (n : ℕ) :
    ∀ g h : @Rack.innerAutSubgroup (ZMod n) (zmodTransRack n), g * h = h * g :=
  (@isAbelianInnRack_iff_comm_innerAutSubgroup (ZMod n) (zmodTransRack n)).mp
    (isAbelianInnRack_zmodTransRack n)

/-- The non-degenerate cycle set on `ZMod n` induced by `zmodTransRack n`. -/
@[instance_reducible]
def zmodTransCycleSet (n : ℕ) : YangBaxter.CycleSet (ZMod n) :=
  @rackToCycleSetOfIsAbelianInn (ZMod n) (zmodTransRack n) (isAbelianInnRack_zmodTransRack n)

/-- Evaluation of left multiplication in `zmodTransCycleSet n`. -/
@[simp, grind =]
lemma zmodTransCycleSet_sigma_apply (n : ℕ) (x y : ZMod n) :
    @YangBaxter.CycleSet.sigma (ZMod n) (zmodTransCycleSet n) x y = y + 1 :=
  rfl

/-- The translation cycle set on `ZMod 3` has nontrivial left multiplication (`sigma 0 ≠ 1`). -/
theorem zmod3TransCycleSet_sigma_zero_ne_one :
    @YangBaxter.CycleSet.sigma (ZMod 3) (zmodTransCycleSet 3) 0 ≠ 1 := by
  intro h
  have h0 : (1 : ZMod 3) = 0 := by
    simpa only [Equiv.Perm.one_apply, zmodTransCycleSet_sigma_apply, zero_add] using
      Equiv.congr_fun h 0
  exact absurd h0 (by decide)

/-- The non-degenerate bi-groupoid Yang--Baxter solution of `zmodTransRack 3` is not
involutive. -/
theorem not_involutive_biGroupoidMap_zmod3TransRack :
    ¬ Function.Involutive
      (biGroupoidMap (fun _ y : ZMod 3 ↦ y)
        (fun x y ↦ @Shelf.act (ZMod 3) (zmodTransRack 3).toShelf x y)) := by
  intro h
  have h00 := congrArg Prod.fst (h (0, 0))
  simp only [biGroupoidMap_apply, zmodTransRack_act, zero_add] at h00
  exact absurd h00 (by decide)

/-- On the dihedral quandle `Quandle.Dihedral 3`, left translations do not commute
(`0 ◃ (1 ◃ 0) = 1 ≠ 2 = 1 ◃ (0 ◃ 0)`). -/
theorem not_isAbelianInnRack_dihedral_three :
    ¬ IsAbelianInnRack (Quandle.Dihedral 3) := by
  intro h
  have h01 := congrArg Quandle.Dihedral.toZMod
    (h (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 1) (Quandle.Dihedral.ofZMod 0))
  simp only [Quandle.Dihedral.ofZMod_act, Quandle.Dihedral.toZMod_ofZMod] at h01
  exact absurd h01 (by decide)

/-- The inner automorphism subgroup `Rack.innerAutSubgroup (Quandle.Dihedral 3)` is not abelian,
even though `Quandle.Dihedral 3` is medial (`Quandle.isAbelian_dihedral 3`). -/
theorem not_comm_innerAutSubgroup_dihedral_three :
    ¬ ∀ g h : Rack.innerAutSubgroup (Quandle.Dihedral 3), g * h = h * g :=
  fun hc ↦ not_isAbelianInnRack_dihedral_three
    ((isAbelianInnRack_iff_comm_innerAutSubgroup (Quandle.Dihedral 3)).mpr hc)

/-- On the conjugation quandle `Quandle.Conj (Equiv.Perm (Fin 3))`, left translations do not
commute. -/
theorem not_isAbelianInnRack_conj_perm_fin3 :
    ¬ IsAbelianInnRack (Quandle.Conj (Equiv.Perm (Fin 3))) := by
  intro h
  have h01 := h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1)
  simp only [Quandle.conj_act_eq_conj] at h01
  exact absurd h01 (by decide)

/-- The inner automorphism subgroup `Rack.innerAutSubgroup (Quandle.Conj (Equiv.Perm (Fin 3)))` is
not abelian. -/
theorem not_comm_innerAutSubgroup_conj_perm_fin3 :
    ¬ ∀ g h : Rack.innerAutSubgroup (Quandle.Conj (Equiv.Perm (Fin 3))), g * h = h * g :=
  fun hc ↦ not_isAbelianInnRack_conj_perm_fin3
    ((isAbelianInnRack_iff_comm_innerAutSubgroup (Quandle.Conj (Equiv.Perm (Fin 3)))).mpr hc)

/-- Nontrivial positive and negative witnesses separating racks with abelian inner automorphism
group from non-abelian racks: `zmodTransRack 3` yields a non-degenerate `CycleSet` with
`sigma 0 ≠ 1`, while `Quandle.Dihedral 3` is a nontrivial `Quandle` whose `innerAutSubgroup` is
non-abelian. -/
theorem exists_nontrivial_rack_isAbelianInn_and_not :
    (∃ (X : Type) (inst : Rack X) (h : @IsAbelianInnRack X inst),
      Nontrivial X ∧
      (∀ g k : @Rack.innerAutSubgroup X inst, g * k = k * g) ∧
      @YangBaxter.CycleSet.IsNondegenerate X (@rackToCycleSetOfIsAbelianInn X inst h) ∧
      ∃ x : X, @YangBaxter.CycleSet.sigma X (@rackToCycleSetOfIsAbelianInn X inst h) x ≠ 1) ∧
    (∃ (Y : Type) (_ : Quandle Y),
      Nontrivial Y ∧ ¬ ∀ g k : Rack.innerAutSubgroup Y, g * k = k * g) :=
  ⟨⟨ZMod 3, zmodTransRack 3, isAbelianInnRack_zmodTransRack 3, ⟨⟨0, 1, by decide⟩⟩,
      @comm_innerAutSubgroup_zmodTransRack 3,
      @isNondegenerate_rackToCycleSetOfIsAbelianInn (ZMod 3) (zmodTransRack 3)
        (isAbelianInnRack_zmodTransRack 3),
      0, zmod3TransCycleSet_sigma_zero_ne_one⟩,
    ⟨Quandle.Dihedral 3, inferInstance, inferInstance, not_comm_innerAutSubgroup_dihedral_three⟩⟩

/-- Nontrivial positive and negative witnesses for `YangBaxter.IsYBESolution` on bi-groupoid maps
with first operation $x \cdot y = y$. -/
theorem exists_nontrivial_biGroupoidMap_ybe_and_not :
    (∃ (X : Type) (mul op : X → X → X),
      Nontrivial X ∧ (∀ x y : X, mul x y = y) ∧
      YangBaxter.IsNondegenerateYBESolution (biGroupoidMap mul op)) ∧
    (∃ (Y : Type) (mul op : Y → Y → Y),
      Nontrivial Y ∧ (∀ x y : Y, mul x y = y) ∧
      ¬ YangBaxter.IsYBESolution (biGroupoidMap mul op)) :=
  ⟨⟨ZMod 3, fun _ y ↦ y, fun x y ↦ @Shelf.act (ZMod 3) (zmodTransRack 3).toShelf x y,
      ⟨⟨0, 1, by decide⟩⟩, fun _ _ ↦ rfl,
      @isNondegenerateYBESolution_biGroupoidMap_rack (ZMod 3) (zmodTransRack 3)⟩,
    ⟨ZMod 3, fun _ y ↦ y, (· + ·), ⟨⟨0, 1, by decide⟩⟩, fun _ _ ↦ rfl, fun h ↦ by
      have h01 := ((isYBESolution_biGroupoidMap_snd_iff (fun _ _ ↦ rfl)
        (fun x y : ZMod 3 ↦ x + y)).mp h) 0 0 1
      exact absurd h01 (by decide)⟩⟩

end Witnesses

end Papers.arxiv_2102_12709
