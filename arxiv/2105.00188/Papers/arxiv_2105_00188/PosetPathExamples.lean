module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.Quiver.Path
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.PowersetQuantale
public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.FinitaryConvolution
public import Papers.arxiv_2105_00188.ModalAlgebra

/-!
# Path Categories, Traces, Poset Segments, and Modal Incidence Algebras

Formalizes Section 9 Examples 9.1–9.2 (`ex:traces`, `ex:path-category`, `ex:segments-intervals`)
and Section 11 path-category modal operator examples (`L2859–2885`, `L2943–2956`) of Uli
Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups
and Modal Convolution Algebras* (`arXiv:2105.00188v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v w

/-! ### Internal Small-Category Helpers -/

/-- Small-category operations `(src, tgt, id, comp)` on `X` with object set `O`. -/
structure CatOps (X : Type u) (O : Type v) where
  /-- Source object map. -/ src : X → O
  /-- Target object map. -/ tgt : X → O
  /-- Identity arrow at object `o`. -/ id : O → X
  /-- Composition of composable arrows `tgt x = src y`. -/ comp : ∀ x y : X, tgt x = src y → X
  /-- Source of identity arrow. -/ src_id : ∀ o, src (id o) = o
  /-- Target of identity arrow. -/ tgt_id : ∀ o, tgt (id o) = o
  /-- Left identity law. -/ comp_id_left : ∀ x, comp (id (src x)) x (tgt_id (src x)) = x
  /-- Right identity law. -/ comp_id_right : ∀ x, comp x (id (tgt x)) (src_id (tgt x)).symm = x
  /-- Source of composite. -/ src_comp : ∀ x y (h : tgt x = src y), src (comp x y h) = src x
  /-- Target of composite. -/ tgt_comp : ∀ x y (h : tgt x = src y), tgt (comp x y h) = tgt y
  /-- Associativity of categorical composition. -/
  comp_assoc : ∀ x y z (hxy : tgt x = src y) (hyz : tgt y = src z),
    comp (comp x y hxy) z ((tgt_comp x y hxy).trans hyz) =
      comp x (comp y z hyz) (hxy.trans (src_comp y z hyz).symm)

/-- Partial multioperation induced by small-category operations `C`. -/
@[expose] def catMcomp {X : Type u} {O : Type v} (C : CatOps X O) (x y : X) : Set X :=
  {z | ∃ h : C.tgt x = C.src y, z = C.comp x y h}

lemma catMcomp_def {X : Type u} {O : Type v} (C : CatOps X O) (x y : X) :
    catMcomp C x y = {z | ∃ h : C.tgt x = C.src y, z = C.comp x y h} := by rfl
@[simp] lemma mem_catMcomp_iff {X : Type u} {O : Type v} {C : CatOps X O} {x y z : X} :
    z ∈ catMcomp C x y ↔ ∃ h : C.tgt x = C.src y, z = C.comp x y h := by rfl

lemma cat_isPartialOp {X : Type u} {O : Type v} (C : CatOps X O)
    [M : Multimagma X] (hm : M.mcomp = catMcomp C) : IsPartialOp X := by
  rw [isPartialOp_iff]; intro x y a ha b hb; rw [hm] at ha hb
  rcases mem_catMcomp_iff.mp ha with ⟨_, rfl⟩; rcases mem_catMcomp_iff.mp hb with ⟨_, rfl⟩; rfl

lemma cat_defined_imp {X : Type u} {O : Type v} (C : CatOps X O)
    [M : Multimagma X] (hm : M.mcomp = catMcomp C) {x y : X} (h : Defined x y) :
    C.id (C.tgt x) = C.id (C.src y) := by
  rcases defined_iff.mp h with ⟨_, hz⟩; rw [hm] at hz
  exact congrArg C.id (mem_catMcomp_iff.mp hz).1

lemma cat_leftMap_mcomp_self {X : Type u} {O : Type v} (C : CatOps X O)
    [M : Multimagma X] (hm : M.mcomp = catMcomp C) (x : X) : M.mcomp (C.id (C.src x)) x = {x} := by
  rw [hm]; ext r; simp only [mem_catMcomp_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ hr.trans (C.comp_id_left x),
    fun hr ↦ ⟨C.tgt_id _, hr.trans (C.comp_id_left x).symm⟩⟩

lemma cat_self_mcomp_rightMap {X : Type u} {O : Type v} (C : CatOps X O)
    [M : Multimagma X] (hm : M.mcomp = catMcomp C) (x : X) : M.mcomp x (C.id (C.tgt x)) = {x} := by
  rw [hm]; ext r; simp only [mem_catMcomp_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ hr.trans (C.comp_id_right x),
    fun hr ↦ ⟨(C.src_id _).symm, hr.trans (C.comp_id_right x).symm⟩⟩

lemma cat_mcomp_assoc {X : Type u} {O : Type v} (C : CatOps X O)
    [M : Multimagma X] (hm : M.mcomp = catMcomp C) : Hyperop.IsAssoc M.mcomp := by
  intro a b c; rw [hm]; ext z
  simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_catMcomp_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨hab, rfl⟩, hbc, rfl⟩; rw [C.tgt_comp] at hbc
    exact ⟨C.comp b c hbc, ⟨hbc, rfl⟩, hab.trans (C.src_comp b c hbc).symm,
      C.comp_assoc a b c hab hbc⟩
  · rintro ⟨_, ⟨hbc, rfl⟩, hab, rfl⟩; rw [C.src_comp] at hab
    exact ⟨C.comp a b hab, ⟨hab, rfl⟩, (C.tgt_comp a b hab).trans hbc,
      (C.comp_assoc a b c hab hbc).symm⟩

lemma cat_lr_local {X : Type u} {O : Type v} (C : CatOps X O)
    [L : LRMultimagma X] (hm : L.mcomp = catMcomp C)
    (hl : L.leftMap = fun x ↦ C.id (C.src x)) (hr : L.rightMap = fun x ↦ C.id (C.tgt x))
    (hinj : ∀ o₁ o₂, C.id o₁ = C.id o₂ → o₁ = o₂) : IsLRLocal X := by
  rw [isLRLocal_iff]; intro x y hxy; rw [hl, hr] at hxy
  have hts : C.tgt x = C.src y := hinj _ _ hxy
  rw [defined_iff, hm]; exact ⟨C.comp x y hts, mem_catMcomp_iff.mpr ⟨hts, rfl⟩⟩

/-! ### 1. Path Categories of Quivers, Traces, and Section 11 Modalities -/

/-- Path category carrier of a quiver `V`, wrapping `(src, tgt, path : Quiver.Path src tgt)`. -/
structure PathCat (V : Type u) [Quiver.{v} V] : Type max u v where
  /-- Source vertex of the path. -/ src : V
  /-- Target vertex of the path. -/ tgt : V
  /-- Underlying quiver path from `src` to `tgt`. -/ path : Quiver.Path src tgt

namespace PathCat
section Basic
variable {V : Type u} [Quiver.{v} V]

/-- Extensionality for `PathCat V`. -/
@[ext] theorem ext {p q : PathCat V} (hs : p.src = q.src) (ht : p.tgt = q.tgt)
    (hp : HEq p.path q.path) : p = q := by
  rcases p with ⟨s₁, t₁, p₁⟩; rcases q with ⟨s₂, t₂, p₂⟩
  dsimp at hs ht hp; subst hs; subst ht; cases hp; rfl

/-- Equivalence between `PathCat V` and the dependent sigma type of quiver paths. -/
def equivSigma : PathCat V ≃ (s : V) × (t : V) × Quiver.Path s t :=
  ⟨fun p ↦ ⟨p.1, p.2, p.3⟩, fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Identity (length-0) path at vertex `v`. -/
def idPath (v : V) : PathCat V := ⟨v, v, .nil⟩
lemma idPath_def (v : V) : idPath v = ⟨v, v, .nil⟩ := by rfl
@[simp] lemma src_idPath (v : V) : (idPath v).src = v := by rfl
@[simp] lemma tgt_idPath (v : V) : (idPath v).tgt = v := by rfl
lemma idPath_injective : Function.Injective (idPath (V := V)) := fun _ _ h ↦ congrArg src h

/-- Concatenation of composable paths `p.tgt = q.src`. -/
def join (p q : PathCat V) (h : p.tgt = q.src) : PathCat V :=
  ⟨p.src, q.tgt, p.path.comp (h ▸ q.path)⟩
@[simp] lemma src_join (p q : PathCat V) (h : p.tgt = q.src) : (join p q h).src = p.src := by rfl
@[simp] lemma tgt_join (p q : PathCat V) (h : p.tgt = q.src) : (join p q h).tgt = q.tgt := by rfl
lemma join_idPath_left (p : PathCat V) : join (idPath p.src) p (tgt_idPath p.src) = p := by
  rcases p with ⟨s, t, p⟩; exact ext rfl rfl (heq_of_eq (Quiver.Path.nil_comp p))
lemma join_idPath_right (p : PathCat V) : join p (idPath p.tgt) (src_idPath p.tgt).symm = p := by
  rcases p with ⟨s, t, p⟩; exact ext rfl rfl (heq_of_eq (Quiver.Path.comp_nil p))

/-- Small-category operations on `PathCat V`. -/
@[expose] def catOps : CatOps (PathCat V) V where
  src := src; tgt := tgt; id := idPath; comp := join
  src_id := src_idPath; tgt_id := tgt_idPath
  comp_id_left := join_idPath_left; comp_id_right := join_idPath_right
  src_comp := src_join; tgt_comp := tgt_join
  comp_assoc p q r hpq hqr := by
    rcases p with ⟨a, b, p'⟩; rcases q with ⟨c, d, q'⟩; rcases r with ⟨e, f, r'⟩
    dsimp at hpq hqr; subst hpq; subst hqr
    exact ext rfl rfl (heq_of_eq (Quiver.Path.comp_assoc p' q' r'))

/-- Multimagma structure on `PathCat V` via path concatenation. -/
instance instMultimagma : Multimagma (PathCat V) where mcomp := catMcomp catOps
@[simp] lemma mem_mcomp_iff {p q r : PathCat V} :
    r ∈ mcomp p q ↔ ∃ h : p.tgt = q.src, r = join p q h := by rfl
/-- Partiality (`|p ⊙ q| ≤ 1`) of path concatenation. -/
theorem isPartialOp : IsPartialOp (PathCat V) := cat_isPartialOp catOps rfl
/-- $\ell r$-multimagma structure on `PathCat V`. -/
instance instLRMultimagma : LRMultimagma (PathCat V) where
  leftMap p := idPath p.src; rightMap p := idPath p.tgt
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `PathCat V`. -/
instance instMultisemigroup : Multisemigroup (PathCat V) := ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `PathCat V`. -/
instance instLRMultisemigroup : LRMultisemigroup (PathCat V) := {}
/-- Local $\ell r$-multisemigroup structure on `PathCat V`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (PathCat V) :=
  ⟨cat_lr_local catOps rfl rfl rfl idPath_injective⟩

@[simp] lemma leftMap_eq (p : PathCat V) : leftMap p = idPath p.src := by rfl
@[simp] lemma rightMap_eq (p : PathCat V) : rightMap p = idPath p.tgt := by rfl
lemma mem_leftUnits_iff {p : PathCat V} : p ∈ leftUnits (PathCat V) ↔ ∃ v : V, p = idPath v := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_eq]
  exact ⟨fun h ↦ ⟨p.src, h.symm⟩, fun ⟨v, hv⟩ ↦ hv ▸ rfl⟩
lemma leftUnits_eq : leftUnits (PathCat V) = Set.range idPath := by
  ext p; exact mem_leftUnits_iff.trans (by simp [eq_comm])

private def splitPathAux {a : V} :
    ∀ {b : V}, Quiver.Path a b → List ((d : V) × Quiver.Path a d × Quiver.Path d b)
  | _, .nil => [⟨a, .nil, .nil⟩]
  | _, .cons q e =>
    ⟨_, q.cons e, .nil⟩ :: (splitPathAux q).map fun ⟨d, y, z⟩ ↦ ⟨d, y, z.cons e⟩

private lemma mem_splitPathAux {a : V} :
    ∀ {b : V} (p : Quiver.Path a b) {d : V} (y : Quiver.Path a d) (z : Quiver.Path d b),
      y.comp z = p → ⟨d, y, z⟩ ∈ splitPathAux p
  | _, .nil, d, y, z, hyz => by
    have hlen : y.length + z.length = 0 := by
      simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length hyz
    obtain ⟨hy0, hz0⟩ := Nat.add_eq_zero_iff.mp hlen
    obtain rfl : a = d := Quiver.Path.eq_of_length_zero y hy0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero y hy0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero z hz0
    simp [splitPathAux]
  | _, .cons q₀ e, d, y, z, hyz => by
    cases z with
    | nil => rw [Quiver.Path.comp_nil] at hyz; subst hyz; simp [splitPathAux]
    | @cons d' _ w e' =>
      rw [Quiver.Path.comp_cons] at hyz
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons hyz
      obtain rfl := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons hyz)
      obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons hyz)
      simp only [splitPathAux, List.mem_cons, List.mem_map]
      exact Or.inr ⟨⟨d, y, w⟩, mem_splitPathAux (y.comp w) y w rfl, rfl⟩

private lemma split_join {a b y₁ y₂ z₁ z₂ : V} {p : Quiver.Path a b}
    {py : Quiver.Path y₁ y₂} {pz : Quiver.Path z₁ z₂}
    (hyz : y₂ = z₁) (hEq : (⟨a, b, p⟩ : PathCat V) = ⟨y₁, z₂, py.comp (hyz ▸ pz)⟩) :
    ∃ (y : Quiver.Path a y₂) (z : Quiver.Path y₂ b),
      y.comp z = p ∧ ((⟨a, y₂, y⟩, ⟨y₂, b, z⟩) : PathCat V × PathCat V) =
        (⟨y₁, y₂, py⟩, ⟨z₁, z₂, pz⟩) := by
  subst hyz; obtain rfl : y₁ = a := congrArg src hEq.symm
  obtain rfl : z₂ = b := congrArg tgt hEq.symm
  injection hEq with _ _ hp
  exact ⟨py, pz, hp.symm, rfl⟩

/-- Every quiver path category is finitely decomposable (`IsFinitelyDecomposable`). -/
theorem isFinitelyDecomposable : IsFinitelyDecomposable (PathCat V) := by
  rw [isFinitelyDecomposable_iff]; intro ⟨a, b, p⟩
  refine (List.finite_toSet (splitPathAux p)).image
    (fun t : (d : V) × Quiver.Path a d × Quiver.Path d b ↦
      (⟨a, t.1, t.2.1⟩, ⟨t.1, b, t.2.2⟩)) |>.subset ?_
  rintro ⟨⟨y₁, y₂, py⟩, ⟨z₁, z₂, pz⟩⟩ hp
  rcases mem_mcomp_iff.mp hp with ⟨hyz, hEq⟩
  rcases split_join hyz hEq with ⟨y, z, hyzp, hpair⟩
  exact ⟨⟨y₂, y, z⟩, mem_splitPathAux p y z hyzp, hpair⟩

end Basic

/-! #### Sub-examples (2)–(4) of `ex:traces` -/

/-- One-point `n`-arrow quiver with unique vertex `pt` and edge set `Fin n`. -/
inductive OnePointQuiver (n : ℕ) : Type
  | /-- Unique vertex of the one-point quiver. -/ pt
  deriving DecidableEq

/-- Quiver structure on `OnePointQuiver n` with `n` loops at `pt`. -/
instance OnePointQuiver.instQuiver (n : ℕ) : Quiver (OnePointQuiver n) where Hom _ _ := Fin n

private def pathToRevList {n : ℕ} :
    ∀ {a b : OnePointQuiver n}, Quiver.Path a b → List (Fin n)
  | _, _, .nil => []
  | _, _, .cons q e => e :: pathToRevList q

private def revListToPath {n : ℕ} : List (Fin n) → Quiver.Path (OnePointQuiver.pt (n := n)) .pt
  | [] => .nil
  | e :: es => (revListToPath es).cons e

private lemma pathToRevList_revListToPath {n : ℕ} (l : List (Fin n)) :
    pathToRevList (revListToPath l) = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [revListToPath, pathToRevList, ih]

private lemma revListToPath_pathToRevList_aux {n : ℕ} {b : OnePointQuiver n}
    (p : Quiver.Path OnePointQuiver.pt b) : HEq (revListToPath (pathToRevList p)) p := by
  induction p with
  | nil => rfl
  | @cons b' c q e ih =>
    cases b'; cases c; exact heq_of_eq (congrArg (·.cons e) (eq_of_heq ih))

private lemma pathToRevList_comp {n : ℕ} {a b c : OnePointQuiver n}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathToRevList (p.comp q) = pathToRevList q ++ pathToRevList p := by
  induction q with
  | nil => simp [Quiver.Path.comp_nil, pathToRevList]
  | cons _ _ ih => simp [Quiver.Path.comp_cons, pathToRevList, ih]

/-- Equivalence between `PathCat (OnePointQuiver n)` and `List (Fin n)` matching concatenation. -/
def onePointEquivList (n : ℕ) : PathCat (OnePointQuiver n) ≃ List (Fin n) where
  toFun p := (pathToRevList p.path).reverse
  invFun l := ⟨.pt, .pt, revListToPath l.reverse⟩
  left_inv p := by
    rcases p with ⟨⟨⟩, ⟨⟩, q⟩; simp only [List.reverse_reverse]
    exact ext rfl rfl (revListToPath_pathToRevList_aux q)
  right_inv l := by simp [pathToRevList_revListToPath]

/-- Concatenation in `PathCat (OnePointQuiver n)` corresponds to `List.append` and is total. -/
theorem onePoint_mcomp_eq {n : ℕ} (p q : PathCat (OnePointQuiver n)) :
    mcomp p q = {(onePointEquivList n).symm (onePointEquivList n p ++ onePointEquivList n q)} := by
  rcases p with ⟨⟨⟩, ⟨⟩, p'⟩; rcases q with ⟨⟨⟩, ⟨⟩, q'⟩
  ext r; simp only [mem_mcomp_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hr ↦ ⟨trivial, ?_⟩⟩
  · rw [hr]; apply (onePointEquivList n).injective
    simp [onePointEquivList, join, pathToRevList_comp, List.reverse_append,
      pathToRevList_revListToPath]
  · rw [hr]; apply (onePointEquivList n).injective
    simp [onePointEquivList, join, pathToRevList_comp, List.reverse_append,
      pathToRevList_revListToPath]

/-- Multiplication in `PathCat (OnePointQuiver n)` is total and single-valued. -/
theorem onePoint_isTotalSingleOp (n : ℕ) : IsTotalSingleOp (PathCat (OnePointQuiver n)) :=
  isTotalSingleOp_iff.mpr fun p q ↦ ⟨_, onePoint_mcomp_eq p q⟩

/-- The unit set of `PathCat (OnePointQuiver n)` is `{idPath .pt}`. -/
theorem onePoint_leftUnits_eq_singleton (n : ℕ) :
    leftUnits (PathCat (OnePointQuiver n)) = {idPath .pt} := by
  ext ⟨⟨⟩, ⟨⟩, p⟩; simp [eq_comm]

end PathCat

/-- Vertex-sequence trace carrier `{l : List V // l ≠ []}` gluing shared endpoints. -/
structure VertexTrace (V : Type u) : Type u where
  /-- Underlying nonempty list of vertices. -/ vertices : List V
  /-- Nonemptiness witness. -/ nonempty : vertices ≠ []

namespace VertexTrace
variable {V : Type u}

/-- Extensionality for `VertexTrace V`. -/
@[ext] theorem ext {t₁ t₂ : VertexTrace V} (h : t₁.vertices = t₂.vertices) : t₁ = t₂ := by
  rcases t₁ with ⟨v₁, h₁⟩; rcases t₂ with ⟨v₂, h₂⟩; dsimp at h; subst h; rfl

/-- Equivalence between `VertexTrace V` and `{l : List V // l ≠ []}`. -/
def equivSubtype : VertexTrace V ≃ {l : List V // l ≠ []} where
  toFun t := ⟨t.vertices, t.nonempty⟩; invFun l := ⟨l.1, l.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Singleton trace `[v]`. -/
def singleton (v : V) : VertexTrace V := ⟨[v], List.cons_ne_nil v []⟩
/-- First vertex of a trace. -/
def head (t : VertexTrace V) : V := t.vertices.head t.nonempty
/-- Last vertex of a trace. -/
def last (t : VertexTrace V) : V := t.vertices.getLast t.nonempty
@[simp] lemma head_singleton (v : V) : (singleton v).head = v := by rfl
@[simp] lemma last_singleton (v : V) : (singleton v).last = v := by rfl
lemma singleton_injective : Function.Injective (singleton (V := V)) := fun _ _ h ↦
  congrArg head h

private lemma append_tail_ne_nil (t₁ t₂ : VertexTrace V) : t₁.vertices ++ t₂.vertices.tail ≠ [] :=
  fun h ↦ t₁.nonempty (List.append_eq_nil_iff.mp h).1

/-- Glue two traces `t₁`, `t₂` with `t₁.last = t₂.head`. -/
def glue (t₁ t₂ : VertexTrace V) : VertexTrace V :=
  ⟨t₁.vertices ++ t₂.vertices.tail, append_tail_ne_nil t₁ t₂⟩

lemma head_glue (t₁ t₂ : VertexTrace V) : (glue t₁ t₂).head = t₁.head := by
  rcases t₁ with ⟨_ | ⟨a, as⟩, ht₁⟩
  · exact absurd rfl ht₁
  · rfl

lemma last_glue {t₁ t₂ : VertexTrace V} (h : t₁.last = t₂.head) :
    (glue t₁ t₂).last = t₂.last := by
  rcases t₁ with ⟨l₁, h₁⟩; rcases t₂ with ⟨_ | ⟨b, bs⟩, h₂⟩
  · exact absurd rfl h₂
  · cases bs with
    | nil => simp only [last, head, List.head_cons] at h; simp [glue, last, h]
    | cons c cs =>
      simp [glue, last, List.getLast_append_of_right_ne_nil l₁ (c :: cs) (List.cons_ne_nil c cs)]

/-- Small-category operations on `VertexTrace V`. -/
@[expose] def catOps : CatOps (VertexTrace V) V where
  src := head; tgt := last; id := singleton; comp t₁ t₂ _ := glue t₁ t₂
  src_id := head_singleton; tgt_id := last_singleton
  comp_id_left t := by
    ext; rcases t with ⟨_ | ⟨a, as⟩, ht⟩
    · exact absurd rfl ht
    · rfl
  comp_id_right t := by ext; simp [glue, singleton]
  src_comp t₁ t₂ _ := head_glue t₁ t₂
  tgt_comp _ _ h := last_glue h
  comp_assoc t₁ t₂ t₃ _ _ := by
    ext; rcases t₂ with ⟨_ | ⟨b, bs⟩, h₂⟩
    · exact absurd rfl h₂
    · simp [glue, List.append_assoc]

/-- Multimagma structure on `VertexTrace V`. -/
instance instMultimagma : Multimagma (VertexTrace V) where mcomp := catMcomp catOps
@[simp] lemma mem_mcomp_iff {t₁ t₂ t : VertexTrace V} :
    t ∈ mcomp t₁ t₂ ↔ t₁.last = t₂.head ∧ t = glue t₁ t₂ :=
  ⟨fun ⟨h, ht⟩ ↦ ⟨h, ht⟩, fun ⟨h, ht⟩ ↦ ⟨h, ht⟩⟩
/-- Partiality of `VertexTrace` concatenation. -/
theorem isPartialOp : IsPartialOp (VertexTrace V) := cat_isPartialOp catOps rfl
/-- $\ell r$-multimagma structure on `VertexTrace V`. -/
instance instLRMultimagma : LRMultimagma (VertexTrace V) where
  leftMap t := singleton t.head; rightMap t := singleton t.last
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `VertexTrace V`. -/
instance instMultisemigroup : Multisemigroup (VertexTrace V) := ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `VertexTrace V`. -/
instance instLRMultisemigroup : LRMultisemigroup (VertexTrace V) := {}
/-- Local $\ell r$-multisemigroup structure on `VertexTrace V`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (VertexTrace V) :=
  ⟨cat_lr_local catOps rfl rfl rfl singleton_injective⟩

/-- Every trace admits finitely many factorizations (`IsFinitelyDecomposable`). -/
theorem isFinitelyDecomposable : IsFinitelyDecomposable (VertexTrace V) := by
  rw [isFinitelyDecomposable_iff]; intro t
  let splitAt (i : Fin t.vertices.length) : VertexTrace V × VertexTrace V :=
    (⟨t.vertices.take (i.1 + 1), by simp [t.nonempty]⟩,
     ⟨t.vertices.drop i.1, by simp [List.drop_eq_nil_iff, i.2.not_ge]⟩)
  refine (Set.finite_range splitAt).subset ?_
  rintro ⟨⟨l₁, hl₁⟩, ⟨_ | ⟨b, bs⟩, hl₂⟩⟩ hmem
  · exact absurd rfl hl₂
  · rcases mem_mcomp_iff.mp hmem with ⟨hlh, ht⟩
    have hv : t.vertices = l₁ ++ bs := by simpa [glue] using congrArg vertices ht
    have hpos : 0 < l₁.length := List.length_pos_of_ne_nil hl₁
    refine ⟨⟨l₁.length - 1, by rw [hv, List.length_append]; omega⟩, Prod.ext (ext ?_) (ext ?_)⟩
    · dsimp only [splitAt]; rw [Nat.sub_add_cancel hpos, hv, List.take_left]
    · dsimp only [splitAt]; rw [hv, List.drop_append_of_le_length (Nat.sub_le _ _)]
      have hl1_eq : l₁ = l₁.dropLast ++ [l₁.getLast hl₁] :=
        (List.dropLast_append_getLast hl₁).symm
      have hlast : l₁.drop (l₁.length - 1) = [b] := by
        conv_lhs => rw [hl1_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.drop_left' rfl, show l₁.getLast hl₁ = b from hlh]
      rw [hlast, List.singleton_append]
end VertexTrace

/-- Pair groupoid carrier wrapping `V × V` with relational pair composition. -/
structure PairGroupoid (V : Type u) : Type u where
  /-- Source component. -/ fst : V
  /-- Target component. -/ snd : V

namespace PairGroupoid
variable {V : Type u}

/-- Extensionality for `PairGroupoid V`. -/
@[ext] theorem ext {a b : PairGroupoid V} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩; dsimp at h1 h2; subst h1; subst h2; rfl
/-- Equivalence between `PairGroupoid V` and `V × V`. -/
def equivProd : PairGroupoid V ≃ V × V :=
  ⟨fun p ↦ (p.1, p.2), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Small-category operations on `PairGroupoid V`. -/
@[expose] def catOps : CatOps (PairGroupoid V) V where
  src := fst; tgt := snd; id v := ⟨v, v⟩; comp p q _ := ⟨p.fst, q.snd⟩
  src_id _ := rfl; tgt_id _ := rfl; comp_id_left _ := rfl; comp_id_right _ := rfl
  src_comp _ _ _ := rfl; tgt_comp _ _ _ := rfl; comp_assoc _ _ _ _ _ := rfl
/-- Multimagma structure on `PairGroupoid V`. -/
instance instMultimagma : Multimagma (PairGroupoid V) where mcomp := catMcomp catOps
@[simp] lemma mem_mcomp_iff {p q r : PairGroupoid V} :
    r ∈ mcomp p q ↔ p.snd = q.fst ∧ r = ⟨p.fst, q.snd⟩ :=
  ⟨fun ⟨h, hr⟩ ↦ ⟨h, hr⟩, fun ⟨h, hr⟩ ↦ ⟨h, hr⟩⟩
/-- $\ell r$-multimagma structure on `PairGroupoid V`. -/
instance instLRMultimagma : LRMultimagma (PairGroupoid V) where
  leftMap p := ⟨p.fst, p.fst⟩; rightMap p := ⟨p.snd, p.snd⟩
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `PairGroupoid V`. -/
instance instMultisemigroup : Multisemigroup (PairGroupoid V) := ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `PairGroupoid V`. -/
instance instLRMultisemigroup : LRMultisemigroup (PairGroupoid V) := {}
/-- Local $\ell r$-multisemigroup structure on `PairGroupoid V`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (PairGroupoid V) :=
  ⟨cat_lr_local catOps rfl rfl rfl fun _ _ h ↦ congrArg fst h⟩
end PairGroupoid

namespace PathCat
variable {V : Type u} [Quiver.{v} V]

/-- Endpoint projection `PathCat V → PairGroupoid V`. -/
def endpoints (p : PathCat V) : PairGroupoid V := ⟨p.src, p.tgt⟩

/-- `endpoints` is an $\ell r$-multimagma homomorphism. -/
theorem endpoints_isLRMultimagmaHom : IsLRMultimagmaHom (endpoints (V := V)) := by
  rw [isLRMultimagmaHom_iff, isMultimagmaHom_iff_mem]
  exact ⟨fun _ _ _ ⟨h, hr⟩ ↦ ⟨h, hr ▸ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unital multimagma structure on `PathCat V` with unit set `leftUnits (PathCat V)`. -/
@[instance_reducible]
def toUnitalMultimagma : UnitalMultimagma (PathCat V) where
  units := leftUnits (PathCat V)
  units_mcompLeft x := Set.ext fun y ↦ by
    simp only [mem_mcompRight_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_leftUnits he).mp hy).2,
      fun hy ↦ hy ▸ ⟨leftMap y, by simp, (LRMultimagma.leftMap_mcomp_self y).symm ▸ rfl⟩⟩
  mcompLeft_units x := Set.ext fun y ↦ by
    rw [leftUnits_eq_rightUnits]; simp only [mem_mcompLeft_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_rightUnits he).mp hy).2,
      fun hy ↦ hy ▸ ⟨rightMap y, by simp, (LRMultimagma.self_mcomp_rightMap y).symm ▸ rfl⟩⟩

/-- Unital multimagma structure on `PairGroupoid V` with unit set `leftUnits (PairGroupoid V)`. -/
@[instance_reducible]
def pairUnitalMultimagma (V : Type u) : UnitalMultimagma (PairGroupoid V) where
  units := leftUnits (PairGroupoid V)
  units_mcompLeft x := Set.ext fun y ↦ by
    simp only [mem_mcompRight_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_leftUnits he).mp hy).2,
      fun hy ↦ hy ▸ ⟨leftMap y, by simp, (LRMultimagma.leftMap_mcomp_self y).symm ▸ rfl⟩⟩
  mcompLeft_units x := Set.ext fun y ↦ by
    rw [leftUnits_eq_rightUnits]; simp only [mem_mcompLeft_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_rightUnits he).mp hy).2,
      fun hy ↦ hy ▸ ⟨rightMap y, by simp, (LRMultimagma.self_mcomp_rightMap y).symm ▸ rfl⟩⟩

/-- `endpoints` is a unital multimagma homomorphism (`IsUnitalMultimagmaHom`). -/
theorem endpoints_isUnitalMultimagmaHom :
    @IsUnitalMultimagmaHom (PathCat V) (PairGroupoid V)
      toUnitalMultimagma (pairUnitalMultimagma V) endpoints := by
  let _ := toUnitalMultimagma (V := V)
  let _ := pairUnitalMultimagma V
  rw [isUnitalMultimagmaHom_iff]
  refine ⟨(isLRMultimagmaHom_iff.mp endpoints_isLRMultimagmaHom).1, fun e he ↦ ?_⟩
  rcases mem_leftUnits_iff.mp he with ⟨v, rfl⟩
  exact (Papers.arxiv_2105_00188.mem_leftUnits_iff (X := PairGroupoid V)).mpr rfl

/-! #### Section 11 Path-Category Modalities (`L2859–2885`, `L2943–2956`) -/

/-- Embed a vertex predicate `P : Set V` as identity paths in `PowQuantale (PathCat V)`. -/
def idPaths (P : Set V) : PowQuantale (PathCat V) := PowQuantale.ofSet (idPath '' P)

@[simp] lemma mem_idPaths_iff {P : Set V} {p : PathCat V} :
    p ∈ idPaths P ↔ ∃ v ∈ P, idPath v = p := Iff.rfl

/-- `idPaths P` lies in `domElements (PowQuantale (PathCat V))`. -/
theorem idPaths_mem_domElements (P : Set V) :
    idPaths P ∈ domElements (PowQuantale (PathCat V)) := by
  rw [PowQuantale.domElements_eq_subidentities]
  rintro _ ⟨v, _, rfl⟩; exact mem_leftUnits_iff.mpr ⟨v, rfl⟩

/-- Forward diamond `|A⟩ P` on `PowQuantale (PathCat V)` computes source vertices reaching `P`. -/
theorem powQuantale_fdia_idPaths (A : PowQuantale (PathCat V)) (P : Set V) :
    ModalPrequantale.fdia A (idPaths P) =
      idPaths {v : V | ∃ p ∈ A, p.src = v ∧ p.tgt ∈ P} := by
  apply PowQuantale.ext; ext q
  simp only [ModalPrequantale.fdia_apply, PowQuantale.dom_apply, PowQuantale.toSet_powDom,
    PowQuantale.toSet_mul, mem_leftImage_iff, mem_mcompSet_iff, mem_mcomp_iff, idPaths,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, _, ⟨w, hw, rfl⟩, hpq, rfl⟩, rfl⟩
    exact ⟨p.src, ⟨p, hp, rfl, hpq ▸ hw⟩, rfl⟩
  · rintro ⟨v, ⟨p, hp, rfl, hpt⟩, rfl⟩
    exact ⟨p, ⟨p, hp, idPath p.tgt, ⟨p.tgt, hpt, rfl⟩, (src_idPath p.tgt).symm,
      (join_idPath_right p).symm⟩, rfl⟩

/-- Backward diamond `⟨A| P` on `PowQuantale (PathCat V)` computes target vertices reached from
`P`. -/
theorem powQuantale_bdia_idPaths (A : PowQuantale (PathCat V)) (P : Set V) :
    ModalPrequantale.bdia A (idPaths P) =
      idPaths {v : V | ∃ p ∈ A, p.src ∈ P ∧ p.tgt = v} := by
  apply PowQuantale.ext; ext q
  simp only [ModalPrequantale.bdia_apply, PowQuantale.cod_apply, PowQuantale.toSet_powCod,
    PowQuantale.toSet_mul, mem_rightImage_iff, mem_mcompSet_iff, mem_mcomp_iff, idPaths,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, p, hp, hwp, rfl⟩, rfl⟩
    exact ⟨p.tgt, ⟨p, hp, hwp ▸ hw, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨p, hp, hps, rfl⟩, rfl⟩
    exact ⟨p, ⟨idPath p.src, ⟨p.src, hps, rfl⟩, p, hp, tgt_idPath p.src,
      (join_idPath_left p).symm⟩, rfl⟩

/-- Forward box `[A| P`: vertices `v` whose incoming `A`-paths start in `P`. -/
theorem powQuantale_fbox_idPaths (A : PowQuantale (PathCat V)) (P : Set V) :
    ModalPrequantale.fbox A (idPaths P) =
      idPaths {v : V | ∀ p ∈ A, p.tgt = v → p.src ∈ P} := by
  apply le_antisymm
  · intro q hq
    have hsub : (ModalPrequantale.fbox A (idPaths P)).toSet ⊆ leftUnits (PathCat V) := by
      have h := ModalPrequantale.fbox_mem_domElements A (idPaths P)
      rw [PowQuantale.domElements_eq_subidentities] at h; exact h
    rcases mem_leftUnits_iff.mp (hsub hq) with ⟨v, rfl⟩
    have hle : ModalPrequantale.fdia A (idPaths {v}) ≤ idPaths P :=
      (ModalPrequantale.fdia_le_iff_le_fbox (idPaths_mem_domElements {v})).mpr
        (PowQuantale.le_iff.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hu ▸ hq))
    rw [powQuantale_fdia_idPaths] at hle
    exact ⟨v, fun p hp hpt ↦ by
      rcases mem_idPaths_iff.mp (hle ⟨p.src, ⟨p, hp, rfl, hpt⟩, rfl⟩) with ⟨u, hu, huq⟩
      exact (idPath_injective huq) ▸ hu, rfl⟩
  · rw [← ModalPrequantale.fdia_le_iff_le_fbox (idPaths_mem_domElements _),
      powQuantale_fdia_idPaths]
    rintro _ ⟨v, ⟨p, hp, rfl, hpt⟩, rfl⟩; exact ⟨p.src, hpt p hp rfl, rfl⟩

/-- Backward box `|A] P`: vertices `v` whose outgoing `A`-paths end in `P`. -/
theorem powQuantale_bbox_idPaths (A : PowQuantale (PathCat V)) (P : Set V) :
    ModalPrequantale.bbox A (idPaths P) =
      idPaths {v : V | ∀ p ∈ A, p.src = v → p.tgt ∈ P} := by
  apply le_antisymm
  · intro q hq
    have hsub : (ModalPrequantale.bbox A (idPaths P)).toSet ⊆ leftUnits (PathCat V) := by
      have h := ModalPrequantale.bbox_mem_domElements A (idPaths P)
      rw [PowQuantale.domElements_eq_subidentities] at h; exact h
    rcases mem_leftUnits_iff.mp (hsub hq) with ⟨v, rfl⟩
    have hle : ModalPrequantale.bdia A (idPaths {v}) ≤ idPaths P :=
      (ModalPrequantale.bdia_le_iff_le_bbox (idPaths_mem_domElements {v})).mpr
        (PowQuantale.le_iff.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hu ▸ hq))
    rw [powQuantale_bdia_idPaths] at hle
    exact ⟨v, fun p hp hps ↦ by
      rcases mem_idPaths_iff.mp (hle ⟨p.tgt, ⟨p, hp, hps, rfl⟩, rfl⟩) with ⟨u, hu, huq⟩
      exact (idPath_injective huq) ▸ hu, rfl⟩
  · rw [← ModalPrequantale.bdia_le_iff_le_bbox (idPaths_mem_domElements _),
      powQuantale_bdia_idPaths]
    rintro _ ⟨v, ⟨p, hp, hps, rfl⟩, rfl⟩; exact ⟨p.tgt, hps p hp rfl, rfl⟩

/-- Repaired Section 11 weighted-path forward diamond formula (`L2945–2946`), summing over paths
`w : PathCat V` rather than vertices on the right-hand side. -/
theorem conv_fdia_iSup_sdelta {Q : Type w} [CompleteLattice Q] [ModalPrequantale Q]
    (f : Conv (PathCat V) Q) (g : V → Q) (x : PathCat V) :
    ModalPrequantale.fdia f (⨆ v : V, Conv.sdelta (idPath v) (g v)) x =
      ⨆ w : PathCat V, ModalPrequantale.fdia (f w) (g w.tgt) * Conv.delta (leftMap w) x := by
  rw [Conv.fdia_apply]
  apply le_antisymm
  · refine iSup₂_le fun w z ↦ iSup_le fun hxwz ↦ ?_
    rcases mem_leftImage_iff.mp hxwz with ⟨r, hr, rfl⟩
    rcases mem_mcomp_iff.mp hr with ⟨hwz, rfl⟩
    rw [Conv.iSup_apply, ModalPrequantale.fdia_iSup]
    refine iSup_le fun v ↦ ?_
    by_cases hzv : z = idPath v
    · subst hzv
      have hvw : v = w.tgt := (src_idPath v).symm.trans hwz.symm
      rw [Conv.sdelta_apply_self]
      refine le_iSup_of_le w ?_
      rw [Conv.delta_apply, leftMap_eq, leftMap_eq, src_join, Conv.propVal_pos rfl, mul_one, hvw]
    · rw [Conv.sdelta_apply_of_ne hzv, ModalPrequantale.fdia_bot]; exact bot_le
  · refine iSup_le fun w ↦ ?_
    by_cases hwx : x = leftMap w
    · subst hwx
      have hx_mem : leftMap w ∈ leftImage (mcomp w (idPath w.tgt)) :=
        mem_leftImage_iff.mpr ⟨w, ⟨(src_idPath w.tgt).symm, (join_idPath_right w).symm⟩, rfl⟩
      refine le_trans ?_ (le_iSup₂_of_le w (idPath w.tgt) (le_iSup_of_le hx_mem le_rfl))
      rw [Conv.delta_apply, Conv.propVal_pos rfl, mul_one,
        ModalPrequantale.fdia_apply, ModalPrequantale.fdia_apply]
      refine ModalPrequantale.dom_mono (NonUnitalPrequantale.mul_mono_right _ ?_)
      rw [Conv.iSup_apply]; exact le_iSup_of_le w.tgt (by rw [Conv.sdelta_apply_self])
    · rw [Conv.delta_apply, Conv.propVal_neg hwx, NonUnitalPrequantale.mul_bot]; exact bot_le

end PathCat

/-! ### 2. Poset Segments & Modal Incidence Algebras (`ex:segments-intervals`) -/

/-- Segment `fst ≤ snd` in a preordered type `α`. -/
structure PosetSegment (α : Type u) [Preorder α] : Type u where
  /-- Lower endpoint. -/ fst : α
  /-- Upper endpoint. -/ snd : α
  /-- Order witness `fst ≤ snd`. -/ le : fst ≤ snd

namespace PosetSegment
section Basic
variable {α : Type u} [Preorder α]

/-- Extensionality for `PosetSegment α`. -/
@[ext] theorem ext {s₁ s₂ : PosetSegment α} (h1 : s₁.fst = s₂.fst) (h2 : s₁.snd = s₂.snd) :
    s₁ = s₂ := by
  rcases s₁ with ⟨_, _, _⟩; rcases s₂ with ⟨_, _, _⟩; dsimp at h1 h2; subst h1; subst h2; rfl

/-- Equivalence between `PosetSegment α` and `{p : α × α // p.1 ≤ p.2}`. -/
def equivSubtype : PosetSegment α ≃ {p : α × α // p.1 ≤ p.2} where
  toFun s := ⟨(s.fst, s.snd), s.le⟩; invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Small-category operations on `PosetSegment α`. -/
@[expose] def catOps : CatOps (PosetSegment α) α where
  src := fst; tgt := snd; id a := ⟨a, a, le_rfl⟩
  comp s₁ s₂ h := ⟨s₁.fst, s₂.snd, s₁.le.trans (h ▸ s₂.le)⟩
  src_id _ := rfl; tgt_id _ := rfl
  comp_id_left _ := rfl; comp_id_right _ := rfl
  src_comp _ _ _ := rfl; tgt_comp _ _ _ := rfl; comp_assoc _ _ _ _ _ := rfl

/-- Multimagma structure on `PosetSegment α`. -/
instance instMultimagma : Multimagma (PosetSegment α) where mcomp := catMcomp catOps
@[simp] lemma mem_mcomp_iff {s₁ s₂ t : PosetSegment α} :
    t ∈ mcomp s₁ s₂ ↔ ∃ h : s₁.snd = s₂.fst, t = ⟨s₁.fst, s₂.snd, s₁.le.trans (h ▸ s₂.le)⟩ :=
  by rfl
/-- Partiality of segment concatenation. -/
theorem isPartialOp : IsPartialOp (PosetSegment α) := cat_isPartialOp catOps rfl
/-- $\ell r$-multimagma structure on `PosetSegment α`. -/
instance instLRMultimagma : LRMultimagma (PosetSegment α) where
  leftMap s := ⟨s.fst, s.fst, le_rfl⟩; rightMap s := ⟨s.snd, s.snd, le_rfl⟩
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `PosetSegment α`. -/
instance instMultisemigroup : Multisemigroup (PosetSegment α) := ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `PosetSegment α`. -/
instance instLRMultisemigroup : LRMultisemigroup (PosetSegment α) := {}
/-- Local $\ell r$-multisemigroup structure on `PosetSegment α`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (PosetSegment α) :=
  ⟨cat_lr_local catOps rfl rfl rfl fun _ _ h ↦ congrArg fst h⟩

@[simp] lemma leftMap_eq (s : PosetSegment α) : leftMap s = ⟨s.fst, s.fst, le_rfl⟩ := by rfl
@[simp] lemma rightMap_eq (s : PosetSegment α) : rightMap s = ⟨s.snd, s.snd, le_rfl⟩ := by rfl

lemma mem_leftUnits_iff {s : PosetSegment α} : s ∈ leftUnits (PosetSegment α) ↔ s.fst = s.snd := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_eq]
  exact ⟨fun h ↦ congrArg snd h, fun h ↦ ext rfl h⟩

/-- Finite $\ell r$-fibres hold iff all principal intervals `Ici a` and `Iic a` are finite. -/
theorem hasFiniteLRFibres_iff :
    HasFiniteLRFibres (PosetSegment α) ↔
      (∀ a : α, (Set.Ici a).Finite) ∧ ∀ a : α, (Set.Iic a).Finite := by
  rw [Papers.arxiv_2105_00188.hasFiniteLRFibres_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun a ↦ ?_, fun a ↦ ?_⟩, fun ⟨hIci, hIic⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact ((hL ⟨a, a, le_rfl⟩).image snd).subset fun b hb ↦ ⟨⟨a, b, hb⟩, by simp, rfl⟩
  · exact ((hR ⟨a, a, le_rfl⟩).image fst).subset fun b hb ↦ ⟨⟨b, a, hb⟩, by simp, rfl⟩
  · refine Set.Finite.of_finite_image (f := snd) ((hIci x.fst).subset ?_) ?_
    · rintro b ⟨y, hy, rfl⟩; have hy' : leftMap y = x := hy
      rw [leftMap_eq] at hy'; exact (congrArg fst hy') ▸ y.le
    · intro y₁ hy₁ y₂ hy₂ heq; have h1 : leftMap y₁ = x := hy₁; have h2 : leftMap y₂ = x := hy₂
      rw [leftMap_eq] at h1 h2; exact ext ((congrArg fst h1).trans (congrArg fst h2).symm) heq
  · refine Set.Finite.of_finite_image (f := fst) ((hIic x.snd).subset ?_) ?_
    · rintro a ⟨y, hy, rfl⟩; have hy' : rightMap y = x := hy
      rw [rightMap_eq] at hy'; exact (congrArg snd hy') ▸ y.le
    · intro y₁ hy₁ y₂ hy₂ heq; have h1 : rightMap y₁ = x := hy₁; have h2 : rightMap y₂ = x := hy₂
      rw [rightMap_eq] at h1 h2; exact ext heq ((congrArg snd h1).trans (congrArg snd h2).symm)

/-- Under `[Finite α]`, `PosetSegment α` is finitely decomposable. -/
theorem isFinitelyDecomposable_of_finite [Finite α] : IsFinitelyDecomposable (PosetSegment α) :=
  have : Finite (PosetSegment α) := (Equiv.finite_iff equivSubtype).mpr inferInstance
  isFinitelyDecomposable_iff.mpr fun _ ↦ Set.toFinite _

/-- Under `[Finite α]`, `PosetSegment α` has finite $\ell r$-fibres. -/
theorem hasFiniteLRFibres_of_finite [Finite α] : HasFiniteLRFibres (PosetSegment α) :=
  hasFiniteLRFibres_iff.mpr ⟨fun _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _⟩

/-- Under `[Preorder α] [Finite α]`, `FinConv (PosetSegment α) S` is a `ModalSemiring`. -/
@[instance_reducible]
noncomputable def finConvModalSemiring [Finite α] {S : Type v} [ModalSemiring S] :
    ModalSemiring (FinConv (PosetSegment α) S) :=
  FinConv.modalSemiring isFinitelyDecomposable_of_finite hasFiniteLRFibres_of_finite

/-- Under `[LocallyFiniteOrder α]`, every segment decomposes finitely via `Finset.Icc`. -/
theorem isFinitelyDecomposable [LocallyFiniteOrder α] :
    IsFinitelyDecomposable (PosetSegment α) := by
  rw [isFinitelyDecomposable_iff]; intro s
  refine Set.Finite.of_finite_image (f := fun p : PosetSegment α × PosetSegment α ↦ p.1.snd)
    ((Finset.finite_toSet (Finset.Icc s.fst s.snd)).subset ?_) ?_
  · rintro b ⟨⟨p₁, p₂⟩, hp, rfl⟩
    rcases mem_mcomp_iff.mp hp with ⟨h12, hp'⟩; dsimp only at h12 hp' ⊢
    have h1 : s.fst = p₁.fst := by rw [hp']
    have h2 : s.snd = p₂.snd := by rw [hp']
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1 ▸ p₁.le, by rw [h12, h2]; exact p₂.le⟩)
  · rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
    rcases mem_mcomp_iff.mp hp with ⟨h12, hp'⟩
    rcases mem_mcomp_iff.mp hq with ⟨h12', hq'⟩; dsimp only at h12 h12' hp' hq'
    have h1p : s.fst = p₁.fst := by rw [hp']
    have h1q : s.fst = q₁.fst := by rw [hq']
    have h2p : s.snd = p₂.snd := by rw [hp']
    have h2q : s.snd = q₂.snd := by rw [hq']
    exact Prod.ext (ext (h1p.symm.trans h1q) heq)
      (ext (h12.symm.trans (heq.trans h12')) (h2p.symm.trans h2q))

end Basic

/-- Explicit ring isomorphism `FinConv (PosetSegment α) S ≃+* IncidenceAlgebra S α` under
`[LocallyFiniteOrder α]`, equipping `FinConv` with `FinConv.semiringOfPartial`. -/
noncomputable def finConvEquivIncidence (α : Type u) (S : Type v) [Preorder α]
    [LocallyFiniteOrder α] [Semiring S] :
    @RingEquiv (FinConv (PosetSegment α) S) (IncidenceAlgebra S α)
      (FinConv.semiringOfPartial (X := PosetSegment α) (S := S)
        isFinitelyDecomposable isPartialOp).toMul
      inferInstance inferInstance inferInstance :=
  let _ := FinConv.semiringOfPartial (X := PosetSegment α) (S := S)
    isFinitelyDecomposable isPartialOp
  { toFun := fun f ↦ IncidenceAlgebra.mk
      (fun a b ↦ have := Classical.propDecidable (a ≤ b); if h : a ≤ b then f ⟨a, b, h⟩ else 0)
      fun _ _ h ↦ by simp [h]
    invFun := fun g ↦ FinConv.ofFun fun s ↦ g s.fst s.snd
    left_inv := fun f ↦ FinConv.ext (funext fun s ↦ by simp [s.le])
    right_inv := fun g ↦ IncidenceAlgebra.ext fun a b hab ↦ by simp [hab]
    map_add' := fun _ _ ↦ IncidenceAlgebra.ext fun a b hab ↦ by simp [hab]
    map_mul' := fun f₁ f₂ ↦ by
      refine IncidenceAlgebra.ext fun a b hab ↦ ?_
      rw [IncidenceAlgebra.coe_mk, IncidenceAlgebra.mul_apply]
      dsimp only; simp only [hab, ↓reduceDIte]
      change (FinConv.semiringOfPartial (X := PosetSegment α) (S := S)
        isFinitelyDecomposable isPartialOp).mul f₁ f₂ ⟨a, b, hab⟩ = _
      rw [FinConv.semiringOfPartial_mul, FinConv.finMul_apply]; simp only [IncidenceAlgebra.coe_mk]
      refine Finset.sum_bij' (fun p _ ↦ p.1.snd)
        (fun x hx ↦ (⟨a, x, (Finset.mem_Icc.mp hx).1⟩, ⟨x, b, (Finset.mem_Icc.mp hx).2⟩))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp; rcases mem_decompFinset_iff.mp hp with ⟨h12, hp'⟩
        have h1 : a = p.1.fst := congrArg fst hp'
        have h2 : b = p.2.snd := congrArg snd hp'
        have hxb : p.1.snd ≤ b := by
          have h12' : p.1.snd = p.2.fst := h12
          rw [h12', h2]; exact p.2.le
        exact Finset.mem_Icc.mpr ⟨h1 ▸ p.1.le, hxb⟩
      · intro x _; exact mem_decompFinset_iff.mpr ⟨rfl, rfl⟩
      · rintro ⟨p₁, p₂⟩ hp; rcases mem_decompFinset_iff.mp hp with ⟨h12, hp'⟩
        have h1 : a = p₁.fst := congrArg fst hp'
        have h2 : b = p₂.snd := congrArg snd hp'
        exact Prod.ext (ext h1 rfl) (ext h12 h2)
      · intro x _; rfl
      · intro p hp; rcases mem_decompFinset_iff.mp hp with ⟨h12, hp'⟩
        have h1 : a = p.1.fst := congrArg fst hp'
        have h2 : b = p.2.snd := congrArg snd hp'
        have hax : a ≤ p.1.snd := h1 ▸ p.1.le
        have hxb : p.1.snd ≤ b := by
          have h12' : p.1.snd = p.2.fst := h12
          rw [h12', h2]; exact p.2.le
        simp only [hax, hxb, ↓reduceDIte]
        exact congrArg₂ (· * ·) (congrArg f₁ (ext h1.symm rfl))
          (congrArg f₂ (ext h12.symm h2.symm)) }

end PosetSegment

end Papers.arxiv_2105_00188
