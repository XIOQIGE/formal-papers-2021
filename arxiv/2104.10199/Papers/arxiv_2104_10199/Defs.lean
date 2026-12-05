module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Lages, Pedro Lopes, Petr
   Vojtěchovský, "A Sufficient Condition for a Quandle to be Latin", arXiv:2104.10199,
   https://arxiv.org/abs/2104.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Composition
public import TauCeti.GroupTheory.Perm.Partition

import TauCeti.GroupTheory.Perm.Basic

/-!
# Right-Distributive Quandles, Basic Quandle Lemmas, and Concrete Finite Quandle Carriers

Formalization of the foundational definitions, Section 2 lemmas (``), and
concrete finite quandle tables (`Q62`, `Q94`, and `RemarkTwoQuandle`) of António Lages, Pedro
Lopes, and Petr Vojtěchovský, *A Sufficient Condition for a Quandle to be Latin*
(`arXiv:2104.10199`, `main.tex`, lines 114--195 and 263--306),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because Mathlib's `Quandle` class uses the left-distributive convention `x ◃ y`, the paper's
right-distributive operation `i * j` corresponds to `j ◃ i` (`rightOp`), the right translation
`R_i : j ↦ j * i` corresponds to `Rack.act' i : j ↦ i ◃ j`, and the left translation
`L_i : j ↦ i * j` corresponds to `leftTrans i : j ↦ j ◃ i`.

## Main declarations
- `Papers.arxiv_2104_10199.ofRightOp`, `Papers.arxiv_2104_10199.rightOp`,
  `Papers.arxiv_2104_10199.ofRightOp_rightOp`, `Papers.arxiv_2104_10199.rightOp_ofRightOp`:
  bidirectional equivalence between right-distributive quandle operations and `Quandle X`.
- `Papers.arxiv_2104_10199.leftTrans`, `Papers.arxiv_2104_10199.rightMulGroup`,
  `Papers.arxiv_2104_10199.isConnected_iff_rightMulGroup_isPretransitive`: left translations,
  the right multiplication group in `Equiv.Perm X`, and connectedness via `rightMulGroup`.
- `Papers.arxiv_2104_10199.aut_conj_rightTrans`, `Papers.arxiv_2104_10199.aut_conj_act'`,
  `Papers.arxiv_2104_10199.aut_permCongr_act'`,
  `Papers.arxiv_2104_10199.all_act'_same_cycleStructure_of_isConnected`,
  `Papers.arxiv_2104_10199.isPretransitive_rightMulGroup_of_isLatin`,
  `Papers.arxiv_2104_10199.isConnected_of_isLatin`,
  `Papers.arxiv_2104_10199.existsUnique_fixedPt_of_isLatin`,
  `Papers.arxiv_2104_10199.count_one_fullCycleType_of_isLatin`: automorphism conjugation of
  right translations, constancy of cycle structure on finite connected quandles, connectedness of
  latin quandles, and unique fixed points of right translations in latin quandles.
- `Papers.arxiv_2104_10199.Q62`, `Papers.arxiv_2104_10199.Q94`,
  `Papers.arxiv_2104_10199.RemarkTwoQuandle`: concrete finite quandle carriers of orders `6`,
  `9`, and `3` with pattern-matched multiplication tables and `Quandle` instances.

## Source correspondence
`main.tex` (lines 114--195 and 263--306):
- ``: `ofRightOp`, `ofRightOp_act_apply`, `ofRightOp_toRack_act'`, `rightOp`,
  `rightOp_idem`, `rightOp_existsUnique_left`, `rightOp_self_distrib`, `ofRightOp_rightOp`,
  `rightOp_ofRightOp`, `leftTrans`, `rightMulGroup`,
  `isConnected_iff_rightMulGroup_isPretransitive`.
- ``: `aut_conj_rightTrans`, `aut_conj_act'`, `aut_permCongr_act'`.
- ``: `all_act'_same_cycleStructure_of_isConnected`.
- ``: `isPretransitive_rightMulGroup_of_isLatin`, `isConnected_of_isLatin`.
- ``: `existsUnique_fixedPt_of_isLatin`, `count_one_fullCycleType_of_isLatin`.
- ``: `Q62`, `Q62.table`, `Q62.instQuandle`.
- ``: `Q94`, `Q94.table`, `Q94.alexanderUnit`, `Q94.toAlexanderEquiv`,
  `Q94.instQuandle`, `Q94.shelfEquivAlexander`, `Q94.act_eq`.
- Section 3 Remark (ii) table: `RemarkTwoQuandle`, `RemarkTwoQuandle.table`,
  `RemarkTwoQuandle.instQuandle`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2104_10199

open Quandle
open scoped Quandles

/-! ### Right-Distributive Quandles, Translations, and Right Multiplication Group -/

/-- Constructs a `Quandle` structure on `X` from a binary operation `op` that is idempotent,
right-invertible, and right self-distributive, setting `j ◃ i = op i j`. -/
@[instance_reducible]
noncomputable def ofRightOp {X : Type*} (op : X → X → X)
    (hidem : ∀ i : X, op i i = i)
    (hrinv : ∀ i j : X, ∃! x : X, op x j = i)
    (hrdist : ∀ i j k : X, op (op i j) k = op (op i k) (op j k)) : Quandle X where
  act j i := op i j
  invAct j i := Classical.choose (hrinv i j).exists
  self_distrib {x y z} := hrdist z y x
  left_inv j i :=
    (hrinv (op i j) j).unique (Classical.choose_spec (hrinv (op i j) j).exists) rfl
  right_inv j i := Classical.choose_spec (hrinv i j).exists
  fix {x} := hidem x

/-- Evaluation of `(ofRightOp op hidem hrinv hrdist).act j i` as `op i j`. -/
@[simp] theorem ofRightOp_act_apply {X : Type*} (op : X → X → X)
    (hidem : ∀ i : X, op i i = i) (hrinv : ∀ i j : X, ∃! x : X, op x j = i)
    (hrdist : ∀ i j k : X, op (op i j) k = op (op i k) (op j k)) (j i : X) :
    (ofRightOp op hidem hrinv hrdist).act j i = op i j := by rfl

/-- Evaluation of `@Rack.act' X (ofRightOp ...).toRack i` as `fun j ↦ op j i`. -/
@[simp] theorem ofRightOp_toRack_act' {X : Type*} (op : X → X → X)
    (hidem : ∀ i : X, op i i = i) (hrinv : ∀ i j : X, ∃! x : X, op x j = i)
    (hrdist : ∀ i j k : X, op (op i j) k = op (op i k) (op j k)) (i : X) :
    ⇑(@Rack.act' X (ofRightOp op hidem hrinv hrdist).toRack i) = fun j ↦ op j i := by rfl

/-- Right-distributive binary operation `i * j := j ◃ i` associated to a shelf `X`. -/
def rightOp (X : Type*) [Shelf X] (i j : X) : X := j ◃ i
/-- Unapplied definitional unfolding of `rightOp`. -/
theorem rightOp_def (X : Type*) [Shelf X] : rightOp X = fun i j ↦ j ◃ i := by rfl
/-- Pointwise evaluation of `rightOp X i j` as `j ◃ i`. -/
@[simp, grind =] theorem rightOp_apply {X : Type*} [Shelf X] (i j : X) :
    rightOp X i j = j ◃ i := by rfl

/-- Idempotency `i * i = i` of `rightOp X` on a quandle `X`. -/
theorem rightOp_idem {X : Type*} [Quandle X] (i : X) : rightOp X i i = i := Quandle.fix

/-- Right-invertibility `∃! x, x * j = i` of `rightOp X` on a rack `X`. -/
theorem rightOp_existsUnique_left {X : Type*} [Rack X] (i j : X) :
    ∃! x : X, rightOp X x j = i := by
  refine ⟨j ◃⁻¹ i, Rack.act_invAct_eq j i, fun x hx ↦ ?_⟩
  calc x = j ◃⁻¹ (j ◃ x) := (Rack.invAct_act_eq j x).symm
    _ = j ◃⁻¹ i := congrArg (j ◃⁻¹ ·) hx

/-- Right self-distributivity `(i * j) * k = (i * k) * (j * k)` of `rightOp X` on a shelf `X`. -/
theorem rightOp_self_distrib {X : Type*} [Shelf X] (i j k : X) :
    rightOp X (rightOp X i j) k = rightOp X (rightOp X i k) (rightOp X j k) :=
  Shelf.self_distrib

/-- Recovering `op` as `rightOp X` of `ofRightOp op hidem hrinv hrdist`. -/
@[simp] theorem rightOp_ofRightOp {X : Type*} (op : X → X → X)
    (hidem : ∀ i : X, op i i = i) (hrinv : ∀ i j : X, ∃! x : X, op x j = i)
    (hrdist : ∀ i j k : X, op (op i j) k = op (op i k) (op j k)) :
    @rightOp X (ofRightOp op hidem hrinv hrdist).toShelf = op := by rfl

/-- Reconstructing `inst : Quandle X` from `rightOp X` via `ofRightOp` yields `inst`. -/
theorem ofRightOp_rightOp {X : Type*} [inst : Quandle X] :
    ofRightOp (rightOp X) rightOp_idem rightOp_existsUnique_left rightOp_self_distrib = inst := by
  have hinv : (fun j i : X ↦ Classical.choose (rightOp_existsUnique_left i j).exists) =
      inst.invAct := by
    funext j i
    exact (rightOp_existsUnique_left i j).unique
      (Classical.choose_spec (rightOp_existsUnique_left i j).exists) (inst.right_inv j i)
  cases inst with
  | mk fix =>
    rename_i r; cases r with
    | mk invAct left_inv right_inv =>
      rename_i s; cases s with
      | mk act self_distrib => dsimp [ofRightOp, rightOp] at hinv ⊢; congr

/-- Left translation `L_i : j ↦ i * j = j ◃ i` in the right-distributive convention. -/
def leftTrans {X : Type*} [Shelf X] (i j : X) : X := j ◃ i
/-- Definitional unfolding of `leftTrans i` as `fun j ↦ j ◃ i`. -/
theorem leftTrans_def {X : Type*} [Shelf X] (i : X) : leftTrans i = fun j : X ↦ j ◃ i := by rfl
/-- Pointwise evaluation of `leftTrans i j` as `j ◃ i`. -/
@[simp, grind =] theorem leftTrans_apply {X : Type*} [Shelf X] (i j : X) :
    leftTrans i j = j ◃ i := by rfl

/-- A shelf `X` is latin iff every left translation `leftTrans i` is bijective. -/
theorem isLatin_iff_forall_bijective_leftTrans {X : Type*} [Shelf X] :
    Shelf.IsLatin X ↔ ∀ i : X, Function.Bijective (leftTrans i) := by
  simp only [Shelf.isLatin_iff, leftTrans_def]

/-- The right multiplication group of a rack `X`, generated inside `Equiv.Perm X` by the
translations `Rack.act' x`. -/
def rightMulGroup (X : Type*) [Rack X] : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range (Rack.act' : X → Equiv.Perm X))

/-- Definitional unfolding of `rightMulGroup`. -/
theorem rightMulGroup_def (X : Type*) [Rack X] :
    rightMulGroup X = Subgroup.closure (Set.range (Rack.act' : X → Equiv.Perm X)) := by rfl

/-- Every translation `Rack.act' x` belongs to `rightMulGroup X`. -/
theorem mem_rightMulGroup_act' {X : Type*} [Rack X] (x : X) :
    Rack.act' x ∈ rightMulGroup X :=
  Subgroup.subset_closure ⟨x, rfl⟩

/-- Pushing `Rack.innerAutSubgroup X` along `ShelfEquiv.toPermHom X` yields `rightMulGroup X`. -/
theorem map_toPermHom_innerAutSubgroup (X : Type*) [Rack X] :
    (Rack.innerAutSubgroup X).map (ShelfEquiv.toPermHom X) = rightMulGroup X := by
  rw [Rack.innerAutSubgroup_def, rightMulGroup_def, MonoidHom.map_closure, ← Set.range_comp]
  rfl

/-- A rack `X` is connected iff `X` is nonempty and `rightMulGroup X` acts pretransitively
on `X`. -/
theorem isConnected_iff_rightMulGroup_isPretransitive {X : Type*} [Rack X] :
    Rack.IsConnected X ↔ Nonempty X ∧ MulAction.IsPretransitive (rightMulGroup X) X := by
  have hmap := map_toPermHom_innerAutSubgroup X
  rw [Rack.isConnected_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hxy⟩ := h.exists_smul_eq x y
    have hmem : ShelfEquiv.toPermHom X g ∈ rightMulGroup X := by
      rw [← hmap]
      exact Subgroup.mem_map_of_mem _ hg
    exact ⟨⟨ShelfEquiv.toPermHom X g, hmem⟩, hxy⟩
  · obtain ⟨⟨σ, hσ⟩, hxy⟩ := h.exists_smul_eq x y
    rw [← hmap, Subgroup.mem_map] at hσ
    obtain ⟨g, hg, rfl⟩ := hσ
    exact ⟨⟨g, hg⟩, hxy⟩

/-! ### Basic Quandle Lemmas -/

/-- For any binary operation `op` on `X` and any automorphism `f : X ≃ X` of `(X, op)`,
conjugating the right translation `j ↦ op j i` by `f` yields the right translation by `f i`. -/
theorem aut_conj_rightTrans {X : Type*} (op : X → X → X) (f : X ≃ X)
    (hf : ∀ a b, f (op a b) = op (f a) (f b)) (i : X) :
    f ∘ (fun j ↦ op j i) ∘ f.symm = fun j ↦ op j (f i) := by
  funext j
  calc (f ∘ (fun k ↦ op k i) ∘ f.symm) j
      = f (op (f.symm j) i) := rfl
    _ = op (f (f.symm j)) (f i) := hf (f.symm j) i
    _ = op j (f i) := by rw [f.apply_symm_apply]

/-- Conjugating `Rack.act' i` in `Equiv.Perm X` by a rack automorphism `f : X ≃◃ X` yields
`Rack.act' (f i)`. -/
theorem aut_conj_act' {X : Type*} [Rack X] (f : X ≃◃ X) (i : X) :
    f.toEquiv * Rack.act' i * f.toEquiv⁻¹ = Rack.act' (f i) := by
  ext j
  calc (f.toEquiv * Rack.act' i * f.toEquiv⁻¹) j
      = f (i ◃ f.symm j) := rfl
    _ = f i ◃ f (f.symm j) := f.map_act i (f.symm j)
    _ = (Rack.act' (f i)) j := by rw [f.apply_symm_apply]; rfl

/-- Permutation-conjugation form of automorphism conjugation: `f.toEquiv.permCongr (Rack.act' i)`
equals `Rack.act' (f i)`. -/
theorem aut_permCongr_act' {X : Type*} [Rack X] (f : X ≃◃ X) (i : X) :
    f.toEquiv.permCongr (Rack.act' i) = Rack.act' (f i) := by
  ext j
  rw [Equiv.permCongr_apply]
  calc f (Rack.act' i (f.symm j))
      = f (i ◃ f.symm j) := rfl
    _ = f i ◃ f (f.symm j) := f.map_act i (f.symm j)
    _ = Rack.act' (f i) j := by rw [f.apply_symm_apply]; rfl

/-- In a finite connected quandle `X`, all right translations `Rack.act' i` have the same full
cycle type. -/
theorem all_act'_same_cycleStructure_of_isConnected {X : Type*} [Fintype X] [DecidableEq X]
    [Quandle X] (hX : Rack.IsConnected X) (i j : X) :
    Equiv.Perm.fullCycleType (Rack.act' i) = Equiv.Perm.fullCycleType (Rack.act' j) := by
  obtain ⟨g, hg⟩ := (Rack.isConnected_iff.mp hX).2 i j
  have hgi : g.1 i = j := hg
  rw [← hgi, ← aut_permCongr_act' g.1 i, Equiv.Perm.fullCycleType_permCongr]

/-- In any latin quandle `X` (without assuming nonemptiness), `rightMulGroup X` acts
pretransitively on `X`: for any `i j : X`, the inverse of left translation `L_i` produces `k`
with `Rack.act' k i = j`. -/
theorem isPretransitive_rightMulGroup_of_isLatin {X : Type*} [Quandle X]
    (hX : Shelf.IsLatin X) :
    MulAction.IsPretransitive (rightMulGroup X) X := by
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hX i).surjective j
  exact ⟨⟨Rack.act' k, mem_rightMulGroup_act' k⟩, hk⟩

/-- Every nonempty latin quandle is connected. -/
theorem isConnected_of_isLatin {X : Type*} [Quandle X] [Nonempty X] (hX : Shelf.IsLatin X) :
    Rack.IsConnected X :=
  isConnected_iff_rightMulGroup_isPretransitive.mpr
    ⟨inferInstance, isPretransitive_rightMulGroup_of_isLatin hX⟩

/-- In any latin quandle `X`, each right translation `Rack.act' i` has a unique fixed point
(namely `i`). -/
theorem existsUnique_fixedPt_of_isLatin {X : Type*} [Quandle X] (hX : Shelf.IsLatin X)
    (i : X) :
    ∃! j : X, Rack.act' i j = j := by
  refine ⟨i, Quandle.fix, fun j hj ↦ ?_⟩
  have hji : i ◃ j = j ◃ j := by
    calc i ◃ j = Rack.act' i j := rfl
      _ = j := hj
      _ = j ◃ j := Quandle.fix.symm
  exact ((hX j).injective hji).symm

/-- In any finite latin quandle `X`, the multiplicity of `1` in
`Equiv.Perm.fullCycleType (Rack.act' i)` equals `1`. -/
theorem count_one_fullCycleType_of_isLatin {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (hX : Shelf.IsLatin X) (i : X) :
    (Equiv.Perm.fullCycleType (Rack.act' i)).count 1 = 1 := by
  have hex : ∃! j : X, Rack.act' i j = j := existsUnique_fixedPt_of_isLatin hX i
  have hsupp : (Equiv.Perm.support (Rack.act' i)).card + 1 = Fintype.card X :=
    (TauCeti.card_support_add_one_eq_card_iff_existsUnique_fixedPoint (Rack.act' i)).mpr hex
  rw [Equiv.Perm.count_one_fullCycleType]
  omega

/-! ### Concrete Finite Quandle Carrier $Q_{6,2}$ -/

/-- Underlying `6`-element carrier of the connected non-latin quandle $Q_{6,2}$, indexed by
`Fin 6` (`0..5` corresponding to `1..6`). -/
@[ext]
structure Q62 where
  /-- Wraps a residue index `Fin 6` into `Q62`. -/
  ofFin ::
  /-- Underlying residue index in `Fin 6`. -/
  val : Fin 6

namespace Q62

/-- Extracting `.val` after `Q62.ofFin` recovers `i`. -/
@[simp] theorem val_ofFin (i : Fin 6) : (ofFin i).val = i := rfl
/-- Wrapping `x.val` via `Q62.ofFin` recovers `x`. -/
@[simp] theorem ofFin_val (x : Q62) : ofFin x.val = x := rfl
/-- Canonical bijection between `Q62` and `Fin 6`. -/
@[expose] def equivFinSix : Q62 ≃ Fin 6 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `Q62.equivFinSix`. -/
@[simp, grind =] theorem equivFinSix_apply (x : Q62) : equivFinSix x = x.val := rfl
/-- Evaluation of `Q62.equivFinSix.symm`. -/
@[simp, grind =] theorem equivFinSix_symm_apply (i : Fin 6) : equivFinSix.symm i = ofFin i := rfl
/-- Canonical computable `Fintype` instance on `Q62`. -/
instance instFintype : Fintype Q62 := Fintype.ofEquiv (Fin 6) equivFinSix.symm
/-- Decidable equality on `Q62` inherited from `Fin 6`. -/
instance instDecidableEq : DecidableEq Q62 := equivFinSix.decidableEq
/-- `Q62` is nonempty (`ofFin 0`). -/
instance instNonempty : Nonempty Q62 := ⟨ofFin 0⟩
/-- `Q62` is inhabited by `ofFin 0`. -/
instance instInhabited : Inhabited Q62 := ⟨ofFin 0⟩
/-- `Q62` is nontrivial (`Fintype.card Q62 = 6`). -/
instance instNontrivial : Nontrivial Q62 := equivFinSix.symm.injective.nontrivial

/-- Multiplication table of $Q_{6,2}$ (`table i j = i * j` in `0..5`, corresponding to `1..6`
shifted by `-1`). -/
@[expose]
def table : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 4 | 0, 2 => 0 | 0, 3 => 5 | 0, 4 => 3 | 0, 5 => 1
  | 1, 0 => 5 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 2
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 5 | 3, 3 => 3 | 3, 4 => 2 | 3, 5 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0 | 4, 4 => 4 | 4, 5 => 4
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 5 | 5, 5 => 5

/-- Quandle instance on `Q62`, with `x ◃ y = ofFin (table y.val x.val)` (`y * x`) and inverse
action given by the threefold right translation `x ◃ (x ◃ (x ◃ y))`. -/
instance instQuandle : Quandle Q62 where
  act x y := ofFin (table y.val x.val)
  invAct x y := ofFin (table (table (table y.val x.val) x.val) x.val)
  self_distrib {x y z} := Q62.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    dsimp only; revert y z; fin_cases x <;> decide
  left_inv x y := Q62.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    dsimp only; revert y; fin_cases x <;> decide
  right_inv x y := Q62.ext <| by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    dsimp only; revert y; fin_cases x <;> decide
  fix {x} := Q62.ext <| by
    rcases x with ⟨x⟩; dsimp only; fin_cases x <;> decide

/-- Forward quandle operation on `Q62`: `x ◃ y = ofFin (table y.val x.val)` (`y * x`). -/
@[simp, grind =] theorem act_eq (x y : Q62) : x ◃ y = ofFin (table y.val x.val) := rfl
/-- Inverse quandle operation on `Q62` via threefold application of `Q62.table`. -/
@[simp, grind =] theorem invAct_eq (x y : Q62) :
    x ◃⁻¹ y = ofFin (table (table (table y.val x.val) x.val) x.val) := rfl

end Q62

/-! ### Concrete Finite Quandle Carrier $Q_{9,4}$ -/

/-- Carrier of the connected order-`9` quandle $Q_{9,4}$, indexed by `Fin 9` (`0..8` corresponding
to `1..9`). -/
@[ext]
structure Q94 where
  /-- Wraps an index `Fin 9` into `Q94`. -/
  ofFin ::
  /-- Underlying `Fin 9` index of a `Q94` element. -/
  val : Fin 9

namespace Q94

/-- Extracting `.val` after `Q94.ofFin` recovers the `Fin 9` index. -/
@[simp] theorem val_ofFin (v : Fin 9) : (ofFin v).val = v := rfl
/-- Wrapping `x.val` via `Q94.ofFin` recovers `x`. -/
@[simp] theorem ofFin_val (x : Q94) : ofFin x.val = x := rfl
/-- Canonical bijection between `Q94` and `Fin 9`. -/
@[expose] def equivFin : Q94 ≃ Fin 9 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `Q94.equivFin`. -/
@[simp, grind =] theorem equivFin_apply (x : Q94) : equivFin x = x.val := rfl
/-- Evaluation of `Q94.equivFin.symm`. -/
@[simp, grind =] theorem equivFin_symm_apply (v : Fin 9) : equivFin.symm v = ofFin v := rfl
/-- `Q94` is nonempty (`ofFin 0`). -/
instance instNonempty : Nonempty Q94 := ⟨ofFin 0⟩
/-- `Q94` is inhabited by `ofFin 0`. -/
instance instInhabited : Inhabited Q94 := ⟨ofFin 0⟩
/-- `Q94` is nontrivial (`Fintype.card Q94 = 9`). -/
instance instNontrivial : Nontrivial Q94 := equivFin.symm.injective.nontrivial
/-- Decidable equality on `Q94` inherited from `Fin 9`. -/
instance instDecidableEq : DecidableEq Q94 := equivFin.decidableEq
/-- Canonical computable `Fintype` structure on `Q94` of cardinality `9`. -/
instance instFintype : Fintype Q94 := Fintype.ofEquiv (Fin 9) equivFin.symm

/-- Multiplication table of $Q_{9,4}$ (`0`-indexed from `1..9`): entry `(i, j)` gives `i * j` in
the right-distributive convention (corresponding to `j ◃ i`). -/
@[expose]
def table : Fin 9 → Fin 9 → Fin 9
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 8 | 0, 4 => 7
  | 0, 5 => 6 | 0, 6 => 5 | 0, 7 => 4 | 0, 8 => 3
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 7 | 1, 4 => 6
  | 1, 5 => 8 | 1, 6 => 4 | 1, 7 => 3 | 1, 8 => 5
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 6 | 2, 4 => 8
  | 2, 5 => 7 | 2, 6 => 3 | 2, 7 => 5 | 2, 8 => 4
  | 3, 0 => 6 | 3, 1 => 8 | 3, 2 => 7 | 3, 3 => 3 | 3, 4 => 5
  | 3, 5 => 4 | 3, 6 => 0 | 3, 7 => 2 | 3, 8 => 1
  | 4, 0 => 8 | 4, 1 => 7 | 4, 2 => 6 | 4, 3 => 5 | 4, 4 => 4
  | 4, 5 => 3 | 4, 6 => 2 | 4, 7 => 1 | 4, 8 => 0
  | 5, 0 => 7 | 5, 1 => 6 | 5, 2 => 8 | 5, 3 => 4 | 5, 4 => 3
  | 5, 5 => 5 | 5, 6 => 1 | 5, 7 => 0 | 5, 8 => 2
  | 6, 0 => 4 | 6, 1 => 3 | 6, 2 => 5 | 6, 3 => 1 | 6, 4 => 0
  | 6, 5 => 2 | 6, 6 => 6 | 6, 7 => 8 | 6, 8 => 7
  | 7, 0 => 3 | 7, 1 => 5 | 7, 2 => 4 | 7, 3 => 0 | 7, 4 => 2
  | 7, 5 => 1 | 7, 6 => 8 | 7, 7 => 7 | 7, 8 => 6
  | 8, 0 => 5 | 8, 1 => 4 | 8, 2 => 3 | 8, 3 => 2 | 8, 4 => 1
  | 8, 5 => 0 | 8, 6 => 7 | 8, 7 => 6 | 8, 8 => 8

/-- The unit `2 : (ZMod 9)ˣ` (with inverse `5`) defining the Alexander model of $Q_{9,4}$. -/
@[expose] def alexanderUnit : (ZMod 9)ˣ := ⟨2, 5, by decide, by decide⟩
/-- Underlying residue class of `Q94.alexanderUnit` in `ZMod 9`. -/
@[simp] theorem coe_alexanderUnit : (alexanderUnit : ZMod 9) = 2 := rfl
/-- Underlying residue class of `Q94.alexanderUnit⁻¹` in `ZMod 9`. -/
@[simp] theorem coe_alexanderUnit_inv : (↑alexanderUnit⁻¹ : ZMod 9) = 5 := rfl

/-- Explicit bijection `Q94 ≃ Alexander (ZMod 9) (ZMod 9) Q94.alexanderUnit` sending `i` to
`(i % 3) * 3 + (i / 3)` (`[0, 3, 6, 1, 4, 7, 2, 5, 8]`). -/
@[expose]
def toAlexanderEquiv : Q94 ≃ Alexander (ZMod 9) (ZMod 9) alexanderUnit where
  toFun i :=
    Alexander.ofVal (((i.val.val % 3 : ℕ) : ZMod 9) * 3 + ((i.val.val / 3 : ℕ) : ZMod 9))
  invFun a :=
    ofFin ⟨(a.val.val % 3) * 3 + (a.val.val / 3), by have := ZMod.val_lt a.val; omega⟩
  left_inv x := by
    cases x with
    | ofFin v =>
      have hv : ∀ w : Fin 9,
          ⟨((((w.val % 3 : ℕ) : ZMod 9) * 3 + ((w.val / 3 : ℕ) : ZMod 9)).val % 3) * 3 +
            ((((w.val % 3 : ℕ) : ZMod 9) * 3 + ((w.val / 3 : ℕ) : ZMod 9)).val / 3),
            by have := ZMod.val_lt (((w.val % 3 : ℕ) : ZMod 9) * 3 + ((w.val / 3 : ℕ) : ZMod 9))
               omega⟩ = w := by decide
      exact congrArg ofFin (hv v)
  right_inv a := by
    obtain ⟨z⟩ := a
    have hz : ∀ m : ZMod 9,
        (((⟨(m.val % 3) * 3 + (m.val / 3),
            by have := ZMod.val_lt m; omega⟩ : Fin 9).val % 3 : ℕ) : ZMod 9) * 3 +
          (((⟨(m.val % 3) * 3 + (m.val / 3),
            by have := ZMod.val_lt m; omega⟩ : Fin 9).val / 3 : ℕ) : ZMod 9) = m := by decide
    exact Alexander.ext (hz z)

/-- Evaluation of `Q94.toAlexanderEquiv`. -/
@[simp, grind =] theorem toAlexanderEquiv_apply (x : Q94) :
    toAlexanderEquiv x =
      Alexander.ofVal (((x.val.val % 3 : ℕ) : ZMod 9) * 3 + ((x.val.val / 3 : ℕ) : ZMod 9)) := rfl
/-- Evaluation of `Q94.toAlexanderEquiv.symm`. -/
@[simp, grind =] theorem toAlexanderEquiv_symm_apply
    (a : Alexander (ZMod 9) (ZMod 9) alexanderUnit) :
    toAlexanderEquiv.symm a =
      ofFin ⟨(a.val.val % 3) * 3 + (a.val.val / 3), by have := ZMod.val_lt a.val; omega⟩ := rfl

/-- Quandle structure on `Q94` transported along `Q94.toAlexanderEquiv` from
`Alexander (ZMod 9) (ZMod 9) Q94.alexanderUnit`. -/
instance instQuandle : Quandle Q94 where
  act x y := toAlexanderEquiv.symm (toAlexanderEquiv x ◃ toAlexanderEquiv y)
  invAct x y := toAlexanderEquiv.symm (toAlexanderEquiv x ◃⁻¹ toAlexanderEquiv y)
  self_distrib {x y z} := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Shelf.self_distrib]
  left_inv x y := by
    change toAlexanderEquiv.symm (toAlexanderEquiv x ◃⁻¹
      toAlexanderEquiv (toAlexanderEquiv.symm (toAlexanderEquiv x ◃ toAlexanderEquiv y))) = y
    rw [Equiv.apply_symm_apply, Rack.invAct_act_eq, Equiv.symm_apply_apply]
  right_inv x y := by
    change toAlexanderEquiv.symm (toAlexanderEquiv x ◃
      toAlexanderEquiv (toAlexanderEquiv.symm (toAlexanderEquiv x ◃⁻¹ toAlexanderEquiv y))) = y
    rw [Equiv.apply_symm_apply, Rack.act_invAct_eq, Equiv.symm_apply_apply]
  fix {x} := by rw [Quandle.fix, Equiv.symm_apply_apply]

/-- Bundled quandle isomorphism `Q94 ≃◃ Alexander (ZMod 9) (ZMod 9) Q94.alexanderUnit`. -/
@[expose]
def shelfEquivAlexander : Q94 ≃◃ Alexander (ZMod 9) (ZMod 9) alexanderUnit where
  toEquiv := toAlexanderEquiv
  map_act' {x y} := toAlexanderEquiv.apply_symm_apply (toAlexanderEquiv x ◃ toAlexanderEquiv y)

/-- Evaluation of `Q94.shelfEquivAlexander`. -/
@[simp, grind =] theorem shelfEquivAlexander_apply (x : Q94) :
    shelfEquivAlexander x = toAlexanderEquiv x := rfl
/-- Evaluation of `Q94.shelfEquivAlexander.symm`. -/
@[simp, grind =] theorem shelfEquivAlexander_symm_apply
    (a : Alexander (ZMod 9) (ZMod 9) alexanderUnit) :
    shelfEquivAlexander.symm a = toAlexanderEquiv.symm a := rfl

/-- The quandle action `x ◃ y` on `Q94` agrees with `Q94.table y.val x.val` across all `81`
entries. -/
@[simp, grind =] theorem act_eq (x y : Q94) : x ◃ y = ofFin (table y.val x.val) := by
  have hpair : ∀ p : Fin 9 × Fin 9,
      ofFin p.1 ◃ ofFin p.2 = ofFin (table p.2 p.1) := by decide
  exact hpair (x.val, y.val)

end Q94

/-! ### Three-Element Sharpness Counterexample Carrier -/

/-- Carrier of the `3`-element sharpness counterexample showing that uniqueness of fixed points for
every right translation is necessary for left-translation bijectivity. -/
@[ext]
structure RemarkTwoQuandle where
  /-- Wraps an index `Fin 3` into `RemarkTwoQuandle`. -/
  ofFin ::
  /-- Underlying `Fin 3` index of a `RemarkTwoQuandle` element. -/
  val : Fin 3

namespace RemarkTwoQuandle

/-- Extracting `.val` after `RemarkTwoQuandle.ofFin` recovers the `Fin 3` index. -/
@[simp] theorem val_ofFin (v : Fin 3) : (ofFin v).val = v := rfl
/-- Wrapping `x.val` via `RemarkTwoQuandle.ofFin` recovers `x`. -/
@[simp] theorem ofFin_val (x : RemarkTwoQuandle) : ofFin x.val = x := rfl
/-- Canonical bijection between `RemarkTwoQuandle` and `Fin 3`. -/
@[expose] def equivFin : RemarkTwoQuandle ≃ Fin 3 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `RemarkTwoQuandle.equivFin`. -/
@[simp, grind =] theorem equivFin_apply (x : RemarkTwoQuandle) : equivFin x = x.val := rfl
/-- Evaluation of `RemarkTwoQuandle.equivFin.symm`. -/
@[simp, grind =] theorem equivFin_symm_apply (v : Fin 3) : equivFin.symm v = ofFin v := rfl
/-- `RemarkTwoQuandle` is nonempty (`ofFin 0`). -/
instance instNonempty : Nonempty RemarkTwoQuandle := ⟨ofFin 0⟩
/-- `RemarkTwoQuandle` is inhabited by `ofFin 0`. -/
instance instInhabited : Inhabited RemarkTwoQuandle := ⟨ofFin 0⟩
/-- `RemarkTwoQuandle` is nontrivial (`Fintype.card RemarkTwoQuandle = 3`). -/
instance instNontrivial : Nontrivial RemarkTwoQuandle := equivFin.symm.injective.nontrivial
/-- Decidable equality on `RemarkTwoQuandle` inherited from `Fin 3`. -/
instance instDecidableEq : DecidableEq RemarkTwoQuandle := equivFin.decidableEq
/-- Canonical computable `Fintype` structure on `RemarkTwoQuandle` of cardinality `3`. -/
instance instFintype : Fintype RemarkTwoQuandle := Fintype.ofEquiv (Fin 3) equivFin.symm

/-- Multiplication table of `RemarkTwoQuandle` (`0`-indexed from `1..3`): entry `(i, j)` gives
`i * j` in the right-distributive convention (`j ◃ i`). -/
@[expose]
def table : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 2

/-- Quandle structure on `RemarkTwoQuandle` verified directly on all `27` triples. -/
instance instQuandle : Quandle RemarkTwoQuandle where
  act x y := ofFin (table y.val x.val)
  invAct x y := ofFin (table y.val x.val)
  self_distrib {x y z} := by revert x y z; decide
  left_inv x y := by revert x y; decide
  right_inv x y := by revert x y; decide
  fix {x} := by revert x; decide

/-- Evaluation of the quandle action `x ◃ y` on `RemarkTwoQuandle`. -/
@[simp, grind =] theorem act_eq (x y : RemarkTwoQuandle) : x ◃ y = ofFin (table y.val x.val) := rfl
/-- Evaluation of the inverse quandle action `x ◃⁻¹ y` on `RemarkTwoQuandle`. -/
@[simp, grind =] theorem invAct_eq (x y : RemarkTwoQuandle) :
    x ◃⁻¹ y = ofFin (table y.val x.val) := rfl

end RemarkTwoQuandle

end Papers.arxiv_2104_10199

end
