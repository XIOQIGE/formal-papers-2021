module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia dal Verme, Thomas Weigel,
   "Bass-Serre theory for groupoids", arXiv:2107.09576, https://arxiv.org/abs/2107.09576, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108074. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09576.FreeGroupoid

/-!
# Graph-of-Groupoids Words, Reduced Words, and Britton's Lemma

Formalization of words, reductions, uniqueness of reduced words, and Britton's lemma in Section 7.1
of dal Verme and Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), for an arbitrary
graph of groupoids `\mathcal{G}(\Gamma)` (without any wideness or spanning-tree assumption):

* **Words and reductions (`\label{def:cosred}`, `\label{def:lenred}`)**: `GogWord`,
  `GogWord.IsReduced`, `GogWord.IsSerreReduced`, `GogWord.CosetRed`, `GogWord.LenRed`, and
  `GogWord.WordEquiv`.
* **Main theorems (`\label{thm:uniqreducedword}`, `\label{lem:brit}`)**: the Van der Waerden
  action, `unique_reduced_word`, `GraphOfGroupoids.freeVtx_totalMap_injective`,
  `britton_lemma_eqToHom`, and `britton_lemma`.
-/

public section

universe u v w w' x x'

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 3. Graph-of-Groupoids Words, Reduced Words, and Reductions -/

/-- A graph-of-groupoids word in `𝒢` (`\label{ss:fundgpd}`), written in diagrammatic order:
`nil g` represents a vertex arrow `g`, and `cons z g rest` represents `g ≫ e_z ≫ rest`. -/
inductive GogWord {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) :
    FreeObj 𝒢 → FreeObj 𝒢 → Type (max u v w w' x)
  | nil {v : Γ.V} {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) : GogWord 𝒢 ⟨v, x⟩ ⟨v, y⟩
  | cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
      (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
      {b : FreeObj 𝒢} (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
      GogWord 𝒢 ⟨Γ.src e, x⟩ b

namespace GogWord
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}

/-- Cast endpoints of a `GogWord` along object equalities. -/
@[expose] def cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b') (w : GogWord 𝒢 a b) :
    GogWord 𝒢 a' b' := by subst ha hb; exact w

@[simp] theorem cast_rfl {a b : FreeObj 𝒢} (w : GogWord 𝒢 a b) : w.cast rfl rfl = w := rfl
@[simp] theorem cast_cast {a a' a'' b b' b'' : FreeObj 𝒢} (ha : a = a') (ha' : a' = a'')
    (hb : b = b') (hb' : b' = b'') (w : GogWord 𝒢 a b) :
    (w.cast ha hb).cast ha' hb' = w.cast (ha.trans ha') (hb.trans hb') := by
  subst ha ha' hb hb'; rfl

/-- The edge length of a graph-of-groupoids word. -/
def length : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.length + 1

@[simp] theorem length_nil {v : Γ.V} {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).length = 0 := by rw [length]
@[simp] theorem length_cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
    {b : FreeObj 𝒢} (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
    (GogWord.cons z g rest).length = rest.length + 1 := by rw [length]
@[simp] theorem length_cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b')
    (w : GogWord 𝒢 a b) : (w.cast ha hb).length = w.length := by subst ha hb; rfl

/-- Evaluate a `GogWord 𝒢 a b` as a morphism `a ⟶ b` in `FreeObj 𝒢`. -/
def eval : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → (a ⟶ b)
  | _, _, .nil (v := v) g => (𝒢.freeVtx v).map g
  | _, _, .cons (e := e) z g rest =>
      (𝒢.freeVtx (Γ.src e)).map g ≫ 𝒢.freeEdge e z ≫ rest.eval

@[simp] theorem eval_nil {v : Γ.V} {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).eval = (𝒢.freeVtx v).map g := by rw [eval]
@[simp] theorem eval_cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
    {b : FreeObj 𝒢} (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
    (GogWord.cons z g rest).eval =
      (𝒢.freeVtx (Γ.src e)).map g ≫ 𝒢.freeEdge e z ≫ rest.eval := by rw [eval]
@[simp] theorem eval_cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b')
    (w : GogWord 𝒢 a b) :
    (w.cast ha hb).eval = eqToHom ha.symm ≫ w.eval ≫ eqToHom hb := by subst ha hb; simp

/-- Codomain object of the leftmost vertex arrow of a word. -/
@[expose] def headTarget {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢} :
    GogWord 𝒢 ⟨v, x⟩ b → 𝒢.vertexGroupoid v
  | .nil (y := y) _ => y
  | .cons (e := e) z _ _ => (𝒢.αSrc e).obj z

/-- The leftmost vertex arrow of a word. -/
@[expose] def headHom {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢} :
    (w : GogWord 𝒢 ⟨v, x⟩ b) → (x ⟶ w.headTarget)
  | .nil g => g
  | .cons _ g _ => g

/-- The leftmost vertex arrow packaged as a total arrow in `𝒢.vertexGroupoid v`. -/
@[expose] def headTotal {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨v, x⟩ b) : Quiver.Total (𝒢.vertexGroupoid v) :=
  ⟨x, w.headTarget, w.headHom⟩

/-- First dart appearing in a word, or `none` for length-zero words. -/
def firstEdge? : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → Option Γ.E
  | _, _, .nil _ => none
  | _, _, .cons (e := e) _ _ _ => some e

@[simp] theorem firstEdge?_nil {v : Γ.V} {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).firstEdge? = none := by unfold firstEdge?; rfl
@[simp] theorem firstEdge?_cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
    {b : FreeObj 𝒢} (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
    (GogWord.cons z g rest).firstEdge? = some e := by unfold firstEdge?; rfl
@[simp] theorem firstEdge?_cast {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b')
    (w : GogWord 𝒢 a b) : (w.cast ha hb).firstEdge? = w.firstEdge? := by subst ha hb; rfl

/-- Prepend a vertex morphism `f : x ⟶ y` onto the leftmost vertex arrow of a word. -/
@[expose] def prependHead {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢} :
    (x ⟶ y) → GogWord 𝒢 ⟨v, y⟩ b → GogWord 𝒢 ⟨v, x⟩ b
  | f, .nil g => .nil (f ≫ g)
  | f, .cons z g rest => .cons z (f ≫ g) rest

@[simp] theorem length_prependHead {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) : (w.prependHead f).length = w.length := by
  cases w <;> simp [prependHead]
@[simp] theorem eval_prependHead {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) :
    (w.prependHead f).eval = (𝒢.freeVtx v).map f ≫ w.eval := by
  cases w <;> simp [prependHead, Category.assoc]
@[simp] theorem firstEdge?_prependHead {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) : (w.prependHead f).firstEdge? = w.firstEdge? := by
  cases w <;> simp [prependHead]
@[simp] theorem prependHead_id {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨v, x⟩ b) : w.prependHead (𝟙 x) = w := by cases w <;> simp [prependHead]
@[simp] theorem prependHead_prependHead {v : Γ.V} {x y z : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (g : y ⟶ z) (w : GogWord 𝒢 ⟨v, z⟩ b) :
    (w.prependHead g).prependHead f = w.prependHead (f ≫ g) := by
  cases w <;> simp [prependHead, Category.assoc]

/-- Replace the leftmost vertex arrow of `w` with a morphism `g' : x' ⟶ w.headTarget`. -/
@[expose] def replaceHead {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢} :
    (w : GogWord 𝒢 ⟨v, x⟩ b) → (x' : 𝒢.vertexGroupoid v) → (x' ⟶ w.headTarget) →
      GogWord 𝒢 ⟨v, x'⟩ b
  | .nil _, _, g' => .nil g'
  | .cons z _ rest, _, g' => .cons z g' rest

@[simp] theorem replaceHead_headHom {v : Γ.V} {x : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨v, x⟩ b) : w.replaceHead x w.headHom = w := by cases w <;> rfl
@[simp] theorem prependHead_replaceHead {v : Γ.V} {x x' x'' : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨v, x⟩ b) (f : x'' ⟶ x') (g' : x' ⟶ w.headTarget) :
    (w.replaceHead x' g').prependHead f = w.replaceHead x'' (f ≫ g') := by cases w <;> rfl

/-- Reducedness of a tail word immediately following a dart `e : Γ.E` relative to `TS`. -/
def IsReducedTail (TS : TransversalSystem 𝒢) (e : Γ.E) :
    ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → Prop
  | _, _, .nil (v := v) (x := x) (y := y) g =>
      ∃ hv : v = Γ.tgt e, totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv) ⟨x, y, g⟩ ∈ TS.T e
  | _, _, .cons (e := e') (x := x) z' g rest =>
      (∃ hv : Γ.src e' = Γ.tgt e,
        totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv) ⟨x, (𝒢.αSrc e').obj z', g⟩ ∈ TS.T e) ∧
        (e' = Γ.rev e → ¬ (∃ hx : x = (𝒢.αSrc e').obj z', g = eqToHom hx)) ∧
        IsReducedTail TS e' rest

/-- A graph-of-groupoids word `w` is reduced relative to `TS` (`\label{ss:fundgpd}`). -/
def IsReduced (TS : TransversalSystem 𝒢) : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons (e := e) _ _ rest => IsReducedTail TS e rest

@[simp] theorem isReduced_nil (TS : TransversalSystem 𝒢) {v : Γ.V}
    {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).IsReduced TS ↔ True := by unfold IsReduced; rfl
@[simp] theorem isReduced_cons (TS : TransversalSystem 𝒢) {e : Γ.E}
    {x : 𝒢.vertexGroupoid (Γ.src e)} (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e))
    (g : x ⟶ (𝒢.αSrc e).obj z) {b : FreeObj 𝒢}
    (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
    (GogWord.cons z g rest).IsReduced TS ↔ rest.IsReducedTail TS e := by unfold IsReduced; rfl
@[simp] theorem isReducedTail_nil_tgt (TS : TransversalSystem 𝒢) (e : Γ.E)
    {x y : 𝒢.vertexGroupoid (Γ.tgt e)} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).IsReducedTail TS e ↔
      (⟨x, y, g⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e := by
  unfold IsReducedTail
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨rfl, by simpa using h⟩⟩

theorem IsReducedTail.isReduced {TS : TransversalSystem 𝒢} {e : Γ.E} {a b : FreeObj 𝒢}
    {w : GogWord 𝒢 a b} (hw : w.IsReducedTail TS e) : w.IsReduced TS := by
  cases w with
  | nil _ => simp
  | cons _ _ _ => exact hw.2.2

theorem IsReducedTail.headTotal_mem {TS : TransversalSystem 𝒢} {e : Γ.E}
    {x : 𝒢.vertexGroupoid (Γ.tgt e)} {b : FreeObj 𝒢}
    {w : GogWord 𝒢 ⟨Γ.tgt e, x⟩ b} (hw : w.IsReducedTail TS e) :
    w.headTotal ∈ TS.T e := by
  have aux : ∀ {a : FreeObj 𝒢} (w : GogWord 𝒢 a b) (ha : a = ⟨Γ.tgt e, x⟩),
      w.IsReducedTail TS e → (w.cast ha rfl).headTotal ∈ TS.T e := by
    intro a w ha hw
    cases w with
    | nil g => cases ha; exact (isReducedTail_nil_tgt TS e g).mp hw
    | @cons e' _ z' g rest =>
        obtain ⟨⟨hv, hmem⟩, _, _⟩ := hw
        have hc : ∀ {v : Γ.V} {y : 𝒢.vertexGroupoid v} (ha' : (⟨v, y⟩ : FreeObj 𝒢) = ⟨Γ.tgt e, x⟩)
            (hv' : v = Γ.tgt e) (w' : GogWord 𝒢 ⟨v, y⟩ b),
            (w'.cast ha' rfl).headTotal =
              totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv') w'.headTotal := by
          intro _ _ ha' _ _; cases ha'; rfl
        rw [hc ha hv]; exact hmem
  simpa using aux w rfl hw

theorem IsReduced.cast {TS : TransversalSystem 𝒢} {a a' b b' : FreeObj 𝒢}
    (ha : a = a') (hb : b = b') {w : GogWord 𝒢 a b} (hw : w.IsReduced TS) :
    (w.cast ha hb).IsReduced TS := by subst ha hb; exact hw

theorem IsReduced.prependHead {TS : TransversalSystem 𝒢} {v : Γ.V}
    {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢} (f : x ⟶ y) {w : GogWord 𝒢 ⟨v, y⟩ b}
    (hw : w.IsReduced TS) : (w.prependHead f).IsReduced TS := by cases w <;> exact hw

/-- Serre-reducedness of a tail word immediately following a dart `e : Γ.E`. -/
def IsSerreReducedTail (e : Γ.E) : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons (e := e') (x := x) z' g rest =>
      (e' = Γ.rev e →
        ∀ (hv : Γ.src e' = Γ.tgt e),
          (totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv)
            ⟨x, (𝒢.αSrc e').obj z', g⟩).hom ∉
            (𝒢.edgeSubgroupoid e).arrows _ _) ∧
        IsSerreReducedTail e' rest

/-- A graph-of-groupoids word is reduced in the sense of Serre (`\label{lem:brit}`). -/
def IsSerreReduced : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → Prop
  | _, _, .nil (x := x) (y := y) g => ¬ (∃ h : x = y, g = eqToHom h)
  | _, _, .cons (e := e) _ _ rest => IsSerreReducedTail e rest

@[simp] theorem isSerreReduced_nil {v : Γ.V} {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) :
    (GogWord.nil (𝒢 := 𝒢) g).IsSerreReduced ↔ ¬ (∃ h : x = y, g = eqToHom h) := by
  unfold IsSerreReduced; rfl
@[simp] theorem isSerreReduced_cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
    {b : FreeObj 𝒢} (rest : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) :
    (GogWord.cons z g rest).IsSerreReduced ↔ rest.IsSerreReducedTail e := by
  unfold IsSerreReduced; rfl
@[simp] theorem isSerreReducedTail_nil (e : Γ.E) {v : Γ.V} {x y : 𝒢.vertexGroupoid v}
    (g : x ⟶ y) : (GogWord.nil (𝒢 := 𝒢) g).IsSerreReducedTail e ↔ True := by
  unfold IsSerreReducedTail; rfl
@[simp] theorem isSerreReducedTail_cons (e : Γ.E) {e' : Γ.E}
    {x : 𝒢.vertexGroupoid (Γ.src e')} (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e'))
    (g : x ⟶ (𝒢.αSrc e').obj z') {b : FreeObj 𝒢}
    (rest : GogWord 𝒢 ⟨Γ.tgt e', (𝒢.α e').obj z'⟩ b) :
    (GogWord.cons z' g rest).IsSerreReducedTail e ↔
      (e' = Γ.rev e →
        ∀ (hv : Γ.src e' = Γ.tgt e),
          (totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv)
            ⟨x, (𝒢.αSrc e').obj z', g⟩).hom ∉
            (𝒢.edgeSubgroupoid e).arrows _ _) ∧
        rest.IsSerreReducedTail e' := by
  rw [IsSerreReducedTail]

/-- Single-step coset reduction on graph-of-groupoids words (`\label{def:cosred}`). -/
inductive CosetRed (TS : TransversalSystem 𝒢) :
    ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → GogWord 𝒢 a b → Prop
  | head {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
      {z z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z ⟶ z')
      (g : x ⟶ (𝒢.αSrc e).obj z) {b : FreeObj 𝒢}
      (tail : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z'⟩ b)
      (htail : tail.headTotal ∈ TS.T e) :
      CosetRed TS (.cons z g (tail.prependHead ((𝒢.α e).map h)))
        (.cons z' (g ≫ (𝒢.αSrc e).map h) tail)
  | cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
      (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
      {b : FreeObj 𝒢} {w₁ w₂ : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b} :
      CosetRed TS w₁ w₂ → CosetRed TS (.cons z g w₁) (.cons z g w₂)

/-- Coset reduction preserves evaluation in `FreeObj 𝒢`. -/
theorem CosetRed.eval_eq {TS : TransversalSystem 𝒢} {a b : FreeObj 𝒢}
    {w₁ w₂ : GogWord 𝒢 a b} (hr : CosetRed TS w₁ w₂) : w₁.eval = w₂.eval := by
  induction hr with
  | head h g tail _ =>
      simp only [eval_cons, eval_prependHead]
      rw [← Category.assoc (𝒢.freeEdge _ _), ← 𝒢.freeEdge_r2 _ h,
        Category.assoc, ← Category.assoc (𝒢.freeVtxMap _ _), ← GraphOfGroupoids.freeVtxMap_comp]
  | cons _ _ _ ih => simp only [eval_cons, ih]

/-- Single-step length reduction on graph-of-groupoids words (`\label{def:lenred}`). -/
inductive LenRed : ∀ {a b : FreeObj 𝒢}, GogWord 𝒢 a b → GogWord 𝒢 a b → Prop
  | head {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
      {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂)
      (g : x ⟶ (𝒢.αSrc e).obj z₁) {b : FreeObj 𝒢}
      (rest : GogWord 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z₂⟩ b) :
      LenRed
        (.cons z₁ g (.cons (𝒢.edgeRevObj e z₂)
          ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm)
          (rest.cast (𝒢.freeObj_edgeRev_tgt e z₂).symm rfl)))
        (rest.prependHead (g ≫ (𝒢.αSrc e).map h))
  | cons {e : Γ.E} {x : 𝒢.vertexGroupoid (Γ.src e)}
      (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (g : x ⟶ (𝒢.αSrc e).obj z)
      {b : FreeObj 𝒢} {w₁ w₂ : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b} :
      LenRed w₁ w₂ → LenRed (.cons z g w₁) (.cons z g w₂)

/-- Every length reduction decreases word length by `2`. -/
theorem LenRed.length_eq {a b : FreeObj 𝒢} {w₁ w₂ : GogWord 𝒢 a b}
    (hr : LenRed w₁ w₂) : w₁.length = w₂.length + 2 := by
  induction hr with
  | head _ _ _ => simp only [length, length_cast, length_prependHead]
  | cons _ _ _ ih => simp only [length_cons, ih]

/-- Length reduction preserves evaluation in `FreeObj 𝒢`. -/
theorem LenRed.eval_eq {a b : FreeObj 𝒢} {w₁ w₂ : GogWord 𝒢 a b}
    (hr : LenRed w₁ w₂) : w₁.eval = w₂.eval := by
  induction hr with
  | @head e x z₁ z₂ h g b rest =>
      have hmid : 𝒢.freeVtxMap (Γ.tgt e)
            ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm) =
          𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) ≫
            eqToHom (𝒢.freeObj_edgeRev_src e z₂).symm :=
        (𝒢.freeVtxMap_comp (Γ.tgt e) _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_map (𝒢.freeVtx (Γ.tgt e)) _))
      have heval_l : (GogWord.cons z₁ g (.cons (𝒢.edgeRevObj e z₂)
            ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm)
            (rest.cast (𝒢.freeObj_edgeRev_tgt e z₂).symm rfl))).eval =
          𝒢.freeVtxMap (Γ.src e) g ≫ 𝒢.freeEdge e z₁ ≫
            𝒢.freeVtxMap (Γ.tgt e)
              ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm) ≫
            𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₂) ≫
            (rest.cast (𝒢.freeObj_edgeRev_tgt e z₂).symm rfl).eval := rfl
      have hcast_r : (rest.cast (𝒢.freeObj_edgeRev_tgt e z₂).symm rfl).eval =
          eqToHom (𝒢.freeObj_edgeRev_tgt e z₂) ≫ rest.eval := by
        rw [eval_cast, eqToHom_refl, Category.comp_id]
      have hmid_step : 𝒢.freeEdge e z₁ ≫
            (𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) ≫
              eqToHom (𝒢.freeObj_edgeRev_src e z₂).symm) ≫
            𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₂) ≫
            eqToHom (𝒢.freeObj_edgeRev_tgt e z₂) =
          𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h) := by
        calc 𝒢.freeEdge e z₁ ≫
              (𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) ≫
                eqToHom (𝒢.freeObj_edgeRev_src e z₂).symm) ≫
              𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₂) ≫
              eqToHom (𝒢.freeObj_edgeRev_tgt e z₂)
          _ = (𝒢.freeEdge e z₁ ≫ 𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h)) ≫
              (eqToHom (𝒢.freeObj_edgeRev_src e z₂).symm ≫
                𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₂) ≫
                eqToHom (𝒢.freeObj_edgeRev_tgt e z₂)) := by simp only [Category.assoc]
          _ = (𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h) ≫ 𝒢.freeEdge e z₂) ≫
              Groupoid.inv (𝒢.freeEdge e z₂) := by
              rw [(𝒢.freeEdge_r2 e h).symm, (𝒢.freeEdge_inv_eq_rev e z₂).symm]
          _ = 𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h) := by
              rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
      calc (GogWord.cons z₁ g (.cons (𝒢.edgeRevObj e z₂)
              ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm)
              (rest.cast (𝒢.freeObj_edgeRev_tgt e z₂).symm rfl))).eval
        _ = 𝒢.freeVtxMap (Γ.src e) g ≫
              (𝒢.freeEdge e z₁ ≫
                (𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) ≫
                  eqToHom (𝒢.freeObj_edgeRev_src e z₂).symm) ≫
                𝒢.freeEdge (Γ.rev e) (𝒢.edgeRevObj e z₂) ≫
                eqToHom (𝒢.freeObj_edgeRev_tgt e z₂)) ≫ rest.eval := by
            rw [heval_l, hmid, hcast_r]
            exact congrArg (𝒢.freeVtxMap (Γ.src e) g ≫ ·)
              ((congrArg (𝒢.freeEdge e z₁ ≫ ·)
                ((congrArg ((𝒢.freeVtxMap (Γ.tgt e) ((𝒢.α e).map h) ≫ _) ≫ ·)
                  (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
                (Category.assoc _ _ _).symm)
        _ = 𝒢.freeVtxMap (Γ.src e) g ≫
              𝒢.freeVtxMap (Γ.src e) ((𝒢.αSrc e).map h) ≫ rest.eval := by
            rw [hmid_step]
        _ = (rest.prependHead (g ≫ (𝒢.αSrc e).map h)).eval := by
            rw [eval_prependHead, Functor.map_comp, Category.assoc]
  | cons _ _ _ ih => simp only [eval_cons, ih]

/-- Equivalence of graph-of-groupoids words generated by coset and length reductions
(`\label{def:lenred}`). -/
def WordEquiv (TS : TransversalSystem 𝒢) {a b : FreeObj 𝒢} :
    GogWord 𝒢 a b → GogWord 𝒢 a b → Prop :=
  Relation.EqvGen (fun w₁ w₂ ↦ CosetRed TS w₁ w₂ ∨ LenRed w₁ w₂)

theorem wordEquiv_def (TS : TransversalSystem 𝒢) {a b : FreeObj 𝒢} (w₁ w₂ : GogWord 𝒢 a b) :
    WordEquiv TS w₁ w₂ ↔
      Relation.EqvGen (fun u v ↦ CosetRed TS u v ∨ LenRed u v) w₁ w₂ := by
  unfold WordEquiv; rfl

/-- Equivalent graph-of-groupoids words evaluate to the same morphism in `FreeObj 𝒢`. -/
theorem WordEquiv.eval_eq {TS : TransversalSystem 𝒢} {a b : FreeObj 𝒢}
    {w₁ w₂ : GogWord 𝒢 a b} (heq : WordEquiv TS w₁ w₂) : w₁.eval = w₂.eval := by
  induction heq with
  | rel _ _ h => exact h.elim CosetRed.eval_eq LenRed.eval_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end GogWord

/-! ## 4. Van der Waerden Action, Unique Reduced Words, and Britton's Lemma -/

section VanDerWaerden
variable {Γ : TauCeti.SerreGraph.{u, v}} {𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ}

private def edgeRevHom (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    𝒢.edgeRevObj e z₁ ⟶ 𝒢.edgeRevObj e z₂ :=
  (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map h

private lemma eq_edgeRevObj_of_αSrc_rev_obj_eq (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    (e : Γ.E) {z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)}
    {z' : 𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e))}
    (hy : (𝒢.α e).obj z = (𝒢.αSrc (Γ.rev e)).obj z') : z' = 𝒢.edgeRevObj e z := by
  rw [← 𝒢.αSrc_rev_obj_edgeRevObj e z] at hy
  exact (𝒢.αSrc_obj_injective (Γ.rev e) hy).symm

private lemma groupoidCastFunctor_map_heq {ι : Type*} (G : ι → Type*) [∀ i, Groupoid (G i)]
    {i₁ i₂ : ι} (h : i₁ = i₂) {x y : G i₁} (f : x ⟶ y) :
    HEq ((groupoidCastFunctor G h).map f) f := by subst h; rfl

private lemma heq_eqToHom_comp {C : Type*} [Category C] {a a' b : C} (ha : a = a') (f : a' ⟶ b) :
    HEq (eqToHom ha ≫ f) f := by subst ha; simp

private lemma heq_comp_eqToHom {C : Type*} [Category C] {a b b' : C} (hb : b = b') (f : a ⟶ b) :
    HEq (f ≫ eqToHom hb) f := by subst hb; simp

private lemma heq_eqToHom {C : Type*} [Category C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    HEq (eqToHom h₁) (eqToHom h₂) := by subst ha hb; rfl

private lemma functor_map_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b₁ b₂ : C} (hb : b₁ = b₂) {k₁ : a ⟶ b₁} {k₂ : a ⟶ b₂} (hk : HEq k₁ k₂) :
    HEq (F.map k₁) (F.map k₂) := by subst hb; cases hk; rfl

private lemma heq_αSrc_map_α_rev_map (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    HEq ((𝒢.αSrc e).map h) ((𝒢.α (Γ.rev e)).map (edgeRevHom 𝒢 e h)) :=
  groupoidCastFunctor_map_heq 𝒢.vertexGroupoid (Γ.tgt_rev e) _

private lemma αSrc_rev_map_edgeRevHom (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (𝒢.αSrc (Γ.rev e)).map (edgeRevHom 𝒢 e h) =
      eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₁) ≫ (𝒢.α e).map h ≫
        eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm := by
  let F₁ : 𝒢.edgeGroupoid (Γ.toGeomEdge e) ⥤ 𝒢.vertexGroupoid (Γ.tgt e) :=
    groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙ 𝒢.αSrc (Γ.rev e)
  have hF : F₁ = 𝒢.α e :=
    (congrArg (groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm ⋙ ·)
      (𝒢.αSrc_rev e)).trans <|
      (Functor.assoc _ _ _).symm.trans <|
        (congrArg (· ⋙ 𝒢.α e) (groupoidCastFunctor_comp _ _ _)).trans <|
          (congrArg (· ⋙ 𝒢.α e) (groupoidCastFunctor_refl _ _)).trans (Functor.id_comp _)
  have hc := Functor.congr_hom hF h
  exact hc

private lemma heq_αSrc_rev_map_edgeRevHom (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    HEq ((𝒢.αSrc (Γ.rev e)).map (edgeRevHom 𝒢 e h))
      ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z₂).symm) := by
  rw [αSrc_rev_map_edgeRevHom]; exact heq_eqToHom_comp _ _

private lemma edgeRevObj_rev_heq (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    HEq z (𝒢.edgeRevObj (Γ.rev e) (𝒢.edgeRevObj e z)) :=
  ((cast_heq _ _).trans (cast_heq _ _)).symm

private lemma cons_cast_eq_cons {e₁ e₂ : Γ.E} (he : e₁ = e₂)
    {x₁ : 𝒢.vertexGroupoid (Γ.src e₁)} {x₂ : 𝒢.vertexGroupoid (Γ.src e₂)}
    {z₁ : 𝒢.edgeGroupoid (Γ.toGeomEdge e₁)} {z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e₂)}
    {g₁ : x₁ ⟶ (𝒢.αSrc e₁).obj z₁} {g₂ : x₂ ⟶ (𝒢.αSrc e₂).obj z₂} {b : FreeObj 𝒢}
    {r₁ : GogWord 𝒢 ⟨Γ.tgt e₁, (𝒢.α e₁).obj z₁⟩ b}
    {r₂ : GogWord 𝒢 ⟨Γ.tgt e₂, (𝒢.α e₂).obj z₂⟩ b}
    (ha : (⟨Γ.src e₁, x₁⟩ : FreeObj 𝒢) = ⟨Γ.src e₂, x₂⟩)
    (hz : HEq z₁ z₂) (hg : HEq g₁ g₂) (hr : HEq r₁ r₂) :
    (GogWord.cons z₁ g₁ r₁).cast ha rfl = GogWord.cons z₂ g₂ r₂ := by
  subst he; have hx : x₁ = x₂ := eq_of_heq (FreeObj.mk.inj ha).2
  subst hx; cases hz; cases hg; cases hr; rfl

private lemma prependHead_cast_eq {v₁ v₂ : Γ.V} {x₁ y₁ : 𝒢.vertexGroupoid v₁}
    {x₂ y₂ : 𝒢.vertexGroupoid v₂} {b : FreeObj 𝒢}
    (ha : (⟨v₁, y₁⟩ : FreeObj 𝒢) = ⟨v₂, y₂⟩) (hx : (⟨v₁, x₁⟩ : FreeObj 𝒢) = ⟨v₂, x₂⟩)
    {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} (hf : HEq f₁ f₂) (w : GogWord 𝒢 ⟨v₁, y₁⟩ b) :
    (w.prependHead f₁).cast hx rfl = (w.cast ha rfl).prependHead f₂ := by
  cases ha; have hxx : x₁ = x₂ := eq_of_heq (FreeObj.mk.inj hx).2; subst hxx; cases hf; rfl

private lemma word_cast_heq {a a' b b' : FreeObj 𝒢} (ha : a = a') (hb : b = b')
    (w : GogWord 𝒢 a b) : HEq (w.cast ha hb) w := by subst ha hb; rfl

private lemma headTarget_prependHead {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) : (w.prependHead f).headTarget = w.headTarget := by
  cases w <;> rfl

private lemma headHom_prependHead_heq {v : Γ.V} {x y : 𝒢.vertexGroupoid v} {b : FreeObj 𝒢}
    (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) : HEq (w.prependHead f).headHom (f ≫ w.headHom) := by
  cases w <;> rfl

private lemma replaceHead_prependHead_heq {v : Γ.V} {x y x₁ x₂ : 𝒢.vertexGroupoid v}
    {b : FreeObj 𝒢} (f : x ⟶ y) (w : GogWord 𝒢 ⟨v, y⟩ b) (hx : x₁ = x₂)
    {g₁ : x₁ ⟶ (w.prependHead f).headTarget} {g₂ : x₂ ⟶ w.headTarget} (hg : HEq g₁ g₂) :
    HEq ((w.prependHead f).replaceHead x₁ g₁) (w.replaceHead x₂ g₂) := by
  subst hx; cases w <;> (cases hg; rfl)

private lemma decomp_congr (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {y₁ y₂ : 𝒢.vertexGroupoid (Γ.tgt e)}
    (hy : y₁ = y₂) {g₁ : (𝒢.α e).obj z ⟶ y₁} {g₂ : (𝒢.α e).obj z ⟶ y₂} (hg : HEq g₁ g₂) :
    (TS.decomp e z g₁).mid = (TS.decomp e z g₂).mid ∧
    HEq (TS.decomp e z g₁).edgeHom (TS.decomp e z g₂).edgeHom ∧
    HEq (TS.decomp e z g₁).transHom (TS.decomp e z g₂).transHom := by
  subst hy; cases hg; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma decomp_prependHead_gen (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (k : z₁ ⟶ z₂) {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z₂⟩ b) :
    let d₂ := TS.decomp e z₂ w.headHom
    let w₁ := w.prependHead ((𝒢.α e).map k)
    let d₁ := TS.decomp e z₁ w₁.headHom
    d₁.mid = d₂.mid ∧ HEq d₁.edgeHom (k ≫ d₂.edgeHom) ∧ HEq d₁.transHom d₂.transHom ∧
    HEq (w₁.replaceHead ((𝒢.α e).obj d₁.mid) d₁.transHom)
      (w.replaceHead ((𝒢.α e).obj d₂.mid) d₂.transHom) := by
  intro d₂ w₁ d₁
  obtain ⟨hm, heh, hth⟩ := decomp_congr TS e (headTarget_prependHead ((𝒢.α e).map k) w)
    (headHom_prependHead_heq ((𝒢.α e).map k) w)
  have hmc := TS.decomp_map_comp e k w.headHom
  have hmid : d₁.mid = d₂.mid := hm.trans (congrArg TransversalSystem.Decomp.mid hmc)
  have htr : HEq d₁.transHom d₂.transHom := hth.trans (by rw [hmc])
  exact ⟨hmid, heh.trans (by rw [hmc]), htr,
    replaceHead_prependHead_heq ((𝒢.α e).map k) w (congrArg (𝒢.α e).obj hmid) htr⟩

private lemma eqToHom_mem_T (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {y : 𝒢.vertexGroupoid (Γ.tgt e)}
    (hy : (𝒢.α e).obj z' = y) :
    (⟨(𝒢.α e).obj z', y, eqToHom hy⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e := by
  subst hy
  exact (TS.isPartialLeftTransversal e).id_mem
    ((Subgroupoid.mem_im_objs_iff (𝒢.α e) (𝒢.α_obj_injective e) _).mpr ⟨z', rfl⟩)

private lemma isReducedTail_replaceHead (TS : TransversalSystem 𝒢) (e : Γ.E)
    {x x' : 𝒢.vertexGroupoid (Γ.tgt e)} {b : FreeObj 𝒢} (w : GogWord 𝒢 ⟨Γ.tgt e, x⟩ b)
    (hw : w.IsReduced TS) (g' : x' ⟶ w.headTarget)
    (hg' : (⟨x', w.headTarget, g'⟩ : Quiver.Total (𝒢.vertexGroupoid (Γ.tgt e))) ∈ TS.T e)
    (hno : w.firstEdge? = some (Γ.rev e) → ¬ (∃ hx : x' = w.headTarget, g' = eqToHom hx)) :
    (w.replaceHead x' g').IsReducedTail TS e := by
  have aux : ∀ {v : Γ.V} (hv : v = Γ.tgt e) {x x' : 𝒢.vertexGroupoid v} (w : GogWord 𝒢 ⟨v, x⟩ b),
      w.IsReduced TS → ∀ (g' : x' ⟶ w.headTarget),
      totalMap (groupoidCastFunctor 𝒢.vertexGroupoid hv) ⟨x', w.headTarget, g'⟩ ∈ TS.T e →
      (w.firstEdge? = some (Γ.rev e) → ¬ (∃ hx : x' = w.headTarget, g' = eqToHom hx)) →
      (w.replaceHead x' g').IsReducedTail TS e := by
    intro v hv x x' w hw g' hg' hno
    cases w with
    | nil _ => exact ⟨hv, hg'⟩
    | cons _ _ _ => exact ⟨⟨hv, hg'⟩, fun he ↦ hno (congrArg some he), hw⟩
  exact aux rfl w hw g' hg' hno

private lemma isReducedTail_not_isId {TS : TransversalSystem 𝒢} {e : Γ.E}
    {x : 𝒢.vertexGroupoid (Γ.tgt e)} {b : FreeObj 𝒢} {w : GogWord 𝒢 ⟨Γ.tgt e, x⟩ b}
    (hw : w.IsReducedTail TS e) (hfe : w.firstEdge? = some (Γ.rev e)) :
    ¬ (∃ hx : x = w.headTarget, w.headHom = eqToHom hx) := by
  have aux : ∀ {v : Γ.V} {x : 𝒢.vertexGroupoid v} (w : GogWord 𝒢 ⟨v, x⟩ b),
      w.IsReducedTail TS e → w.firstEdge? = some (Γ.rev e) →
      ¬ (∃ hx : x = w.headTarget, w.headHom = eqToHom hx) := by
    intro v x w hw hfe
    cases w with
    | nil _ => cases hfe
    | cons _ _ _ => exact hw.2.1 (Option.some.inj hfe)
  exact aux w hw hfe

/-- Predicate asserting that prepending `e_z` onto `w` triggers a length cancellation. -/
private def IsCancel (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) {b : FreeObj 𝒢}
    (w : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b) : Prop :=
  w.firstEdge? = some (Γ.rev e) ∧
    ∃ hy : (𝒢.α e).obj (TS.decomp e z w.headHom).mid = w.headTarget,
      (TS.decomp e z w.headHom).transHom = eqToHom hy

private lemma not_isCancel_of_heq (TS : TransversalSystem 𝒢) (e : Γ.E)
    {z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} {b : FreeObj 𝒢}
    {w : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b} {x₀ y₀ : 𝒢.vertexGroupoid (Γ.tgt e)}
    {τ₀ : x₀ ⟶ y₀} (hx : (𝒢.α e).obj (TS.decomp e z w.headHom).mid = x₀)
    (hy : w.headTarget = y₀) (hτ : HEq (TS.decomp e z w.headHom).transHom τ₀)
    (hnot : w.firstEdge? = some (Γ.rev e) → ¬ (∃ h : x₀ = y₀, τ₀ = eqToHom h)) :
    ¬ IsCancel TS e z w := by
  rintro ⟨hfe, hmid, htr⟩
  have hxy : x₀ = y₀ := hx.symm.trans (hmid.trans hy)
  exact hnot hfe
    ⟨hxy, eq_of_heq (hτ.symm.trans ((heq_of_eq htr).trans (heq_eqToHom hx hy hmid hxy)))⟩

private structure FiberObj {α : Type*} (F : α → Type*) where
  idx : α

private abbrev FiberHom {α : Type*} (F : α → Type*) (x y : FiberObj F) :=
  F y.idx ≃ F x.idx

private instance instGroupoidFiberObj {α : Type*} (F : α → Type*) :
    Groupoid (FiberObj F) where
  Hom := FiberHom F
  id x := Equiv.refl (F x.idx)
  comp e₁ e₂ := e₂.trans e₁
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl
  inv e := e.symm
  inv_comp e := by ext; simp
  comp_inv e := by ext; simp

private def FiberObj.toEquiv {α : Type*} {F : α → Type*} {x y : FiberObj F} (e : x ⟶ y) :
    F y.idx ≃ F x.idx := e

private lemma FiberObj.hom_ext {α : Type*} {F : α → Type*} {x y : FiberObj F} {e₁ e₂ : x ⟶ y}
    (h : ∀ w, FiberObj.toEquiv e₁ w = FiberObj.toEquiv e₂ w) : e₁ = e₂ := Equiv.ext h

private abbrev RedWord (TS : TransversalSystem 𝒢) (b a : FreeObj 𝒢) :=
  {w : GogWord 𝒢 a b // w.IsReduced TS}

private lemma redWord_eqToHom_apply {TS : TransversalSystem 𝒢} {b : FreeObj 𝒢}
    {a₁ a₂ : FiberObj (RedWord TS b)} (h : a₁ = a₂) (w : RedWord TS b a₂.idx) :
    FiberObj.toEquiv (eqToHom h) w =
      ⟨w.1.cast (congrArg FiberObj.idx h).symm rfl, w.2.cast _ _⟩ := by
  cases h; rfl

private def vtxAct (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (v : Γ.V) :
    𝒢.vertexGroupoid v ⥤ FiberObj (RedWord TS b) where
  obj x := ⟨⟨v, x⟩⟩
  map g :=
    { toFun := fun w ↦ ⟨w.1.prependHead g, w.2.prependHead g⟩
      invFun := fun w ↦ ⟨w.1.prependHead (Groupoid.inv g), w.2.prependHead _⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp) }
  map_id _ := FiberObj.hom_ext fun w ↦ Subtype.ext (GogWord.prependHead_id w.1)
  map_comp f g :=
    FiberObj.hom_ext fun w ↦ Subtype.ext (GogWord.prependHead_prependHead f g w.1).symm

private noncomputable def edgeStepAux (TS : TransversalSystem 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    ∀ {a b : FreeObj 𝒢} (w : GogWord 𝒢 a b),
      w.IsReduced TS → a = ⟨Γ.tgt e, (𝒢.α e).obj z⟩ →
      RedWord TS b ⟨Γ.src e, (𝒢.αSrc e).obj z⟩
  | _, _, .nil g, _, ha => by
      cases ha; let d := TS.decomp e z g
      exact ⟨.cons d.mid ((𝒢.αSrc e).map d.edgeHom) (.nil d.transHom), by simp [d.mem_T]⟩
  | _, _, @GogWord.cons _ _ e' _ z' g _ rest, hw, ha => by
      classical
      by_cases he : e' = Γ.rev e
      · subst he; have hx : _ = (𝒢.α e).obj z := eq_of_heq (FreeObj.mk.inj ha).2; subst hx
        let d := TS.decomp e z g
        by_cases hid : ∃ hy : (𝒢.α e).obj d.mid = (𝒢.αSrc (Γ.rev e)).obj z',
            d.transHom = eqToHom hy
        · have hz' : z' = 𝒢.edgeRevObj e d.mid := eq_edgeRevObj_of_αSrc_rev_obj_eq 𝒢 e hid.choose
          have hrest : (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj z'⟩ : FreeObj 𝒢) =
              ⟨Γ.src e, (𝒢.αSrc e).obj d.mid⟩ :=
            (congrArg (fun u ↦ (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj u⟩ : FreeObj 𝒢)) hz').trans
              (𝒢.freeObj_edgeRev_tgt e d.mid)
          exact ⟨(rest.cast hrest rfl).prependHead ((𝒢.αSrc e).map d.edgeHom),
            (hw.isReduced.cast hrest rfl).prependHead _⟩
        · exact ⟨.cons d.mid ((𝒢.αSrc e).map d.edgeHom) (.cons z' d.transHom rest),
            ⟨⟨rfl, d.mem_T⟩, fun _ ↦ hid, hw⟩⟩
      · let w' : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ _ := (GogWord.cons z' g rest).cast ha rfl
        let d := TS.decomp e z w'.headHom
        exact ⟨.cons d.mid ((𝒢.αSrc e).map d.edgeHom) (w'.replaceHead _ d.transHom),
          isReducedTail_replaceHead TS e w' (hw.cast ha rfl) d.transHom d.mem_T
            (fun hfe ↦ absurd (Option.some.inj (by simpa [w'] using hfe)) he)⟩

private noncomputable def edgeStep (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    RedWord TS b ⟨Γ.src e, (𝒢.αSrc e).obj z⟩ :=
  edgeStepAux TS e z w.1 w.2 rfl

private lemma edgeStep_eq_push (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩)
    (hno : ¬ IsCancel TS e z w.1) :
    (edgeStep TS b e z w).1 =
      .cons (TS.decomp e z w.1.headHom).mid
        ((𝒢.αSrc e).map (TS.decomp e z w.1.headHom).edgeHom)
        (w.1.replaceHead ((𝒢.α e).obj (TS.decomp e z w.1.headHom).mid)
          (TS.decomp e z w.1.headHom).transHom) := by
  have aux : ∀ {a b' : FreeObj 𝒢} (w₀ : GogWord 𝒢 a b') (hw₀ : w₀.IsReduced TS)
      (ha : a = ⟨Γ.tgt e, (𝒢.α e).obj z⟩), ¬ IsCancel TS e z (w₀.cast ha rfl) →
      (edgeStepAux TS e z w₀ hw₀ ha).1 =
        .cons (TS.decomp e z (w₀.cast ha rfl).headHom).mid
          ((𝒢.αSrc e).map (TS.decomp e z (w₀.cast ha rfl).headHom).edgeHom)
          ((w₀.cast ha rfl).replaceHead
            ((𝒢.α e).obj (TS.decomp e z (w₀.cast ha rfl).headHom).mid)
            (TS.decomp e z (w₀.cast ha rfl).headHom).transHom) := by
    intro _ _ w₀ hw₀ ha hno'
    cases w₀ with
    | nil _ => cases ha; rfl
    | @cons e' _ z' g _ rest =>
        dsimp only [edgeStepAux]
        split_ifs with he
        · subst he
          have hx : _ = (𝒢.α e).obj z := eq_of_heq (FreeObj.mk.inj ha).2; subst hx
          dsimp only
          split_ifs with hid
          · exact absurd ⟨rfl, hid⟩ hno'
          · rfl
        · rfl
  exact aux w.1 w.2 rfl hno

private lemma edgeStep_eq_cancel (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    {z z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z ⟶ z')
    (rest : GogWord 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z'⟩ b)
    (hw : (GogWord.cons (𝒢.edgeRevObj e z')
      ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
      (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl)).IsReduced TS) :
    (edgeStep TS b e z ⟨_, hw⟩).1 = rest.prependHead ((𝒢.αSrc e).map h) := by
  have hmem := eqToHom_mem_T TS e z' (𝒢.αSrc_rev_obj_edgeRevObj e z').symm
  have hd := TS.decomp_eq_mk e h _ hmem (g := (𝒢.α e).map h ≫ eqToHom _) rfl
  have hcancel : ∀ (d : TS.Decomp e z ((𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z'))
        ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)),
      d = ⟨z', h, eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm, hmem, rfl⟩ →
      (∃ hy : (𝒢.α e).obj d.mid = (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e z'),
        d.transHom = eqToHom hy) ∧
      ∀ (hc : (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z')⟩ : FreeObj 𝒢) =
        ⟨Γ.src e, (𝒢.αSrc e).obj d.mid⟩),
        ((rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl).cast hc rfl).prependHead
          ((𝒢.αSrc e).map d.edgeHom) = rest.prependHead ((𝒢.αSrc e).map h) := by
    rintro _ rfl
    exact ⟨⟨(𝒢.αSrc_rev_obj_edgeRevObj e z').symm, rfl⟩,
      fun _ ↦ by simp only [GogWord.cast_cast, GogWord.cast_rfl]⟩
  obtain ⟨hid₀, hres⟩ := hcancel _ hd
  dsimp only [edgeStep, edgeStepAux]
  split_ifs with he hid
  · exact hres _
  · exact absurd hid₀ hid
  · exact absurd rfl he

private lemma edgeStep_cases (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    ¬ IsCancel TS e z w.1 ∨
    ∃ (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (h : z ⟶ z')
      (rest : GogWord 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z'⟩ b),
      w.1 = GogWord.cons (𝒢.edgeRevObj e z')
        ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
        (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl) := by
  classical
  by_cases hcan : IsCancel TS e z w.1
  · right
    have aux : ∀ {a b' : FreeObj 𝒢} (w₀ : GogWord 𝒢 a b') (ha : a = ⟨Γ.tgt e, (𝒢.α e).obj z⟩),
        IsCancel TS e z (w₀.cast ha rfl) →
        ∃ (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (h : z ⟶ z')
          (rest : GogWord 𝒢 ⟨Γ.src e, (𝒢.αSrc e).obj z'⟩ b'),
          w₀.cast ha rfl = GogWord.cons (𝒢.edgeRevObj e z')
            ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
            (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl) := by
      rintro _ _ w₀ ha ⟨hfe', hy', hτ'⟩
      cases w₀ with
      | nil _ => cases ha; cases hfe'
      | @cons e' _ z' g _ rest =>
          have he : e' = Γ.rev e := Option.some.inj (by simpa using hfe'); subst he
          have hx : _ = (𝒢.α e).obj z := eq_of_heq (FreeObj.mk.inj ha).2; subst hx
          change (𝒢.α e).obj (TS.decomp e z g).mid = (𝒢.αSrc (Γ.rev e)).obj z' at hy'
          change (TS.decomp e z g).transHom = eqToHom hy' at hτ'
          let d := TS.decomp e z g
          have hz' : z' = 𝒢.edgeRevObj e d.mid :=
            eq_edgeRevObj_of_αSrc_rev_obj_eq 𝒢 e hy'
          have hrest : (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj z'⟩ : FreeObj 𝒢) =
              ⟨Γ.src e, (𝒢.αSrc e).obj d.mid⟩ :=
            (congrArg (fun u ↦ (⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj u⟩ : FreeObj 𝒢)) hz').trans
              (𝒢.freeObj_edgeRev_tgt e d.mid)
          refine ⟨d.mid, d.edgeHom, rest.cast hrest rfl, ?_⟩
          exact cons_cast_eq_cons rfl ha (heq_of_eq hz')
            ((heq_of_eq (d.fac.symm.trans (congrArg _ hτ'))).trans
              ((heq_comp_eqToHom hy' _).trans (heq_comp_eqToHom _ _).symm))
            ((word_cast_heq _ _ _).symm.trans (word_cast_heq _ _ _).symm)
    exact aux w.1 rfl hcan
  · exact Or.inl hcan

private lemma edgeStep_rev_edgeStep (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    ((edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z)
      ⟨(edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl,
        (edgeStep TS b e z w).2.cast _ _⟩).1.cast (𝒢.freeObj_edgeRev_src e z) rfl) = w.1 := by
  rcases edgeStep_cases TS b e z w with hpush | ⟨z', h, rest, hw_eq⟩
  · let d := TS.decomp e z w.1.headHom
    let tail := w.1.replaceHead ((𝒢.α e).obj d.mid) d.transHom
    let rest₁ : GogWord 𝒢 ⟨Γ.src (Γ.rev e), (𝒢.αSrc (Γ.rev e)).obj (𝒢.edgeRevObj e d.mid)⟩ b :=
      tail.cast (𝒢.freeObj_edgeRev_src e d.mid).symm rfl
    have hcast : (edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl =
        GogWord.cons (𝒢.edgeRevObj (Γ.rev e) (𝒢.edgeRevObj e d.mid))
          ((𝒢.α (Γ.rev e)).map (edgeRevHom 𝒢 e d.edgeHom) ≫
            eqToHom (𝒢.αSrc_rev_obj_edgeRevObj (Γ.rev e) (𝒢.edgeRevObj e d.mid)).symm)
          (rest₁.cast (𝒢.freeObj_edgeRev_tgt (Γ.rev e) (𝒢.edgeRevObj e d.mid)).symm rfl) := by
      rw [edgeStep_eq_push TS b e z w hpush]
      exact cons_cast_eq_cons (Γ.rev_rev e).symm _ (edgeRevObj_rev_heq 𝒢 e d.mid)
        ((heq_αSrc_map_α_rev_map 𝒢 e d.edgeHom).trans (heq_comp_eqToHom _ _).symm)
        ((word_cast_heq _ _ tail).symm.trans (word_cast_heq _ _ rest₁).symm)
    have hsub : (⟨(edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl,
        (edgeStep TS b e z w).2.cast _ _⟩ : RedWord TS b _) =
        ⟨_, hcast ▸ (edgeStep TS b e z w).2.cast _ _⟩ := Subtype.ext hcast
    have hstep12 : (edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z)
        ⟨(edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl,
          (edgeStep TS b e z w).2.cast _ _⟩).1 =
        rest₁.prependHead ((𝒢.αSrc (Γ.rev e)).map (edgeRevHom 𝒢 e d.edgeHom)) :=
      (congrArg (fun u ↦ (edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z) u).1) hsub).trans
        (edgeStep_eq_cancel TS b (Γ.rev e) (edgeRevHom 𝒢 e d.edgeHom) rest₁ _)
    rw [hstep12]
    rw [prependHead_cast_eq (𝒢.freeObj_edgeRev_src e d.mid) (𝒢.freeObj_edgeRev_src e z)
      ((heq_αSrc_rev_map_edgeRevHom 𝒢 e d.edgeHom).trans (heq_comp_eqToHom _ _)) rest₁]
    simp only [rest₁, tail, GogWord.cast_cast, GogWord.cast_rfl, GogWord.prependHead_replaceHead,
      d.fac, GogWord.replaceHead_headHom]
  · have hstep1 : (edgeStep TS b e z w).1 = rest.prependHead ((𝒢.αSrc e).map h) :=
      (congrArg (fun u ↦ (edgeStep TS b e z u).1)
        (Subtype.ext hw_eq : w = ⟨_, hw_eq ▸ w.2⟩)).trans (edgeStep_eq_cancel TS b e h rest _)
    let rest' : GogWord 𝒢 ⟨Γ.tgt (Γ.rev e), (𝒢.α (Γ.rev e)).obj (𝒢.edgeRevObj e z')⟩ b :=
      rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl
    have hw_tail : rest'.IsReducedTail TS (Γ.rev e) :=
      (GogWord.isReduced_cons TS _ _ rest').mp (hw_eq ▸ w.2)
    let w₂ := rest'.prependHead ((𝒢.α (Γ.rev e)).map (edgeRevHom 𝒢 e h))
    have hcast : (edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl = w₂ := by
      rw [hstep1]
      exact prependHead_cast_eq (𝒢.freeObj_edgeRev_tgt e z').symm (𝒢.freeObj_edgeRev_tgt e z).symm
        (heq_αSrc_map_α_rev_map 𝒢 e h) rest
    obtain ⟨hmid, hedge, htrans, hrep⟩ :=
      decomp_prependHead_gen TS (Γ.rev e) (edgeRevHom 𝒢 e h) rest'
    have hd₂ := TS.decomp_of_mem_T (Γ.rev e) (𝒢.edgeRevObj e z') rest'.headHom hw_tail.headTotal_mem
    have hmid' : (TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z) w₂.headHom).mid = 𝒢.edgeRevObj e z' :=
      hmid.trans (congrArg TransversalSystem.Decomp.mid hd₂)
    have hedge' : HEq (TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z) w₂.headHom).edgeHom
        (edgeRevHom 𝒢 e h) := hedge.trans (by rw [hd₂]; simp)
    have htrans' : HEq (TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z) w₂.headHom).transHom
        rest'.headHom := htrans.trans (by rw [hd₂])
    have hrep' : HEq (w₂.replaceHead ((𝒢.α (Γ.rev e)).obj
        (TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z) w₂.headHom).mid)
        (TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z) w₂.headHom).transHom) rest' :=
      hrep.trans (by
        generalize hdd : TS.decomp (Γ.rev e) (𝒢.edgeRevObj e z') rest'.headHom = d₂
        rw [hd₂] at hdd; subst hdd; rw [GogWord.replaceHead_headHom])
    have hpush2 : ¬ IsCancel TS (Γ.rev e) (𝒢.edgeRevObj e z) w₂ :=
      not_isCancel_of_heq TS (Γ.rev e) (congrArg (𝒢.α (Γ.rev e)).obj hmid')
        (headTarget_prependHead _ rest') htrans'
        (fun hfe ↦ isReducedTail_not_isId hw_tail (by simpa [w₂] using hfe))
    have hsub2 : (⟨(edgeStep TS b e z w).1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl,
        (edgeStep TS b e z w).2.cast _ _⟩ : RedWord TS b _) =
        ⟨w₂, hcast ▸ (edgeStep TS b e z w).2.cast _ _⟩ := Subtype.ext hcast
    rw [hsub2, edgeStep_eq_push TS b (Γ.rev e) (𝒢.edgeRevObj e z) _ hpush2, hw_eq]
    exact cons_cast_eq_cons rfl (𝒢.freeObj_edgeRev_src e z) (heq_of_eq hmid')
      ((functor_map_heq (𝒢.αSrc (Γ.rev e)) hmid' hedge').trans (heq_αSrc_rev_map_edgeRevHom 𝒢 e h))
      hrep'

private noncomputable def edgeAct (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) :
    (FiberObj.mk (F := RedWord TS b) ⟨Γ.src e, (𝒢.αSrc e).obj z⟩) ⟶
      FiberObj.mk (F := RedWord TS b) ⟨Γ.tgt e, (𝒢.α e).obj z⟩ where
  toFun := edgeStep TS b e z
  invFun w :=
    ⟨(edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z)
      ⟨w.1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl, w.2.cast _ _⟩).1.cast
        (𝒢.freeObj_edgeRev_src e z) rfl,
      (edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z) _).2.cast _ _⟩
  left_inv w := Subtype.ext (edgeStep_rev_edgeStep TS b e z w)
  right_inv w := by
    apply Subtype.ext
    let e' := Γ.rev e; let z' := 𝒢.edgeRevObj e z
    let w' : RedWord TS b ⟨Γ.tgt e', (𝒢.α e').obj z'⟩ :=
      ⟨w.1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl, w.2.cast _ _⟩
    have hinv := edgeStep_rev_edgeStep TS b e' z' w'
    have hstep_eq : ∀ {e₁ e₂ : Γ.E} (he : e₁ = e₂) {z₁ z₂} (hz : HEq z₁ z₂)
        (u₁ : RedWord TS b ⟨Γ.tgt e₁, (𝒢.α e₁).obj z₁⟩)
        (u₂ : RedWord TS b ⟨Γ.tgt e₂, (𝒢.α e₂).obj z₂⟩), HEq u₁.1 u₂.1 →
        HEq (edgeStep TS b e₁ z₁ u₁).1 (edgeStep TS b e₂ z₂ u₂).1 := by
      intro _ _ he _ _ hz _ _ hu; subst he; cases hz
      cases Subtype.ext (eq_of_heq hu); rfl
    have heq1 := hstep_eq (Γ.rev_rev e).symm (edgeRevObj_rev_heq 𝒢 e z)
      ⟨(edgeStep TS b e' z' w').1.cast (𝒢.freeObj_edgeRev_src e z) rfl,
        (edgeStep TS b e' z' w').2.cast _ _⟩
      ⟨(edgeStep TS b e' z' w').1.cast (𝒢.freeObj_edgeRev_tgt e' z').symm rfl,
        (edgeStep TS b e' z' w').2.cast _ _⟩
      ((word_cast_heq (𝒢.freeObj_edgeRev_src e z) rfl (edgeStep TS b e' z' w').1).trans
        (word_cast_heq (𝒢.freeObj_edgeRev_tgt e' z').symm rfl
          (edgeStep TS b e' z' w').1).symm)
    exact eq_of_heq (heq1.trans ((word_cast_heq (𝒢.freeObj_edgeRev_src e' z') rfl _).symm.trans
      ((heq_of_eq hinv).trans (word_cast_heq (𝒢.freeObj_edgeRev_tgt e z).symm rfl w.1))))

private lemma edgeAct_r2 (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂) :
    (vtxAct TS b (Γ.src e)).map ((𝒢.αSrc e).map h) ≫ edgeAct TS b e z₂ =
      edgeAct TS b e z₁ ≫ (vtxAct TS b (Γ.tgt e)).map ((𝒢.α e).map h) := by
  refine FiberObj.hom_ext fun w ↦ Subtype.ext ?_
  change ((edgeStep TS b e z₂ w).1.prependHead ((𝒢.αSrc e).map h)) =
    (edgeStep TS b e z₁ ⟨w.1.prependHead ((𝒢.α e).map h), w.2.prependHead _⟩).1
  rcases edgeStep_cases TS b e z₂ w with hpush | ⟨z', k, rest, hw_eq⟩
  · obtain ⟨hmid, hedge, htrans, hrep⟩ := decomp_prependHead_gen TS e h w.1
    have hpush1 : ¬ IsCancel TS e z₁ (w.1.prependHead ((𝒢.α e).map h)) :=
      not_isCancel_of_heq TS e (congrArg (𝒢.α e).obj hmid) (headTarget_prependHead _ w.1) htrans
        (fun hfe ⟨hy', hτ'⟩ ↦ hpush ⟨by simpa using hfe, hy', hτ'⟩)
    rw [edgeStep_eq_push TS b e z₂ w hpush,
      edgeStep_eq_push TS b e z₁ ⟨w.1.prependHead ((𝒢.α e).map h), _⟩ hpush1]
    change GogWord.cons _ ((𝒢.αSrc e).map h ≫ (𝒢.αSrc e).map _) _ = _
    rw [← Functor.map_comp]
    exact cons_cast_eq_cons rfl rfl (heq_of_eq hmid.symm)
      (functor_map_heq (𝒢.αSrc e) hmid.symm hedge.symm) hrep.symm
  · have hlhs : (edgeStep TS b e z₂ w).1 = rest.prependHead ((𝒢.αSrc e).map k) :=
      (congrArg (fun u ↦ (edgeStep TS b e z₂ u).1)
        (Subtype.ext hw_eq : w = ⟨_, hw_eq ▸ w.2⟩)).trans (edgeStep_eq_cancel TS b e k rest _)
    have hpre : w.1.prependHead ((𝒢.α e).map h) =
        GogWord.cons (𝒢.edgeRevObj e z')
          ((𝒢.α e).map (h ≫ k) ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
          (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl) := by
      rw [hw_eq]
      exact congrArg
        (fun f ↦ GogWord.cons (𝒢.edgeRevObj e z') f
          (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl))
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
            ((𝒢.α e).map_comp h k).symm))
    have hsub1 : (⟨w.1.prependHead ((𝒢.α e).map h), w.2.prependHead _⟩ : RedWord TS b _) =
        ⟨_, hpre ▸ w.2.prependHead _⟩ := Subtype.ext hpre
    have hrhs : (edgeStep TS b e z₁ ⟨w.1.prependHead ((𝒢.α e).map h), w.2.prependHead _⟩).1 =
        rest.prependHead ((𝒢.αSrc e).map (h ≫ k)) :=
      (congrArg (fun u ↦ (edgeStep TS b e z₁ u).1) hsub1).trans
        (edgeStep_eq_cancel TS b e (h ≫ k) rest _)
    rw [hlhs, hrhs, GogWord.prependHead_prependHead, Functor.map_comp]

private noncomputable def vdwAction (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) :
    FreeObj 𝒢 ⥤ FiberObj (RedWord TS b) :=
  FreeGroupoid.lift (fun a ↦ ⟨a⟩) (vtxAct TS b) (fun _ _ ↦ rfl) (edgeAct TS b)
    (fun e z ↦ FiberObj.hom_ext fun w ↦ Subtype.ext <| by
      change ((edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z)
        ⟨w.1.cast (𝒢.freeObj_edgeRev_tgt e z).symm rfl, w.2.cast _ _⟩).1.cast
          (𝒢.freeObj_edgeRev_src e z) rfl) =
        (FiberObj.toEquiv (eqToHom _)
          (edgeStep TS b (Γ.rev e) (𝒢.edgeRevObj e z) (FiberObj.toEquiv (eqToHom _) w))).1
      rw [redWord_eqToHom_apply, redWord_eqToHom_apply])
    (fun e {_ _} h ↦ FiberObj.hom_ext fun w ↦
      congrArg (fun f ↦ FiberObj.toEquiv f w) (edgeAct_r2 TS b e h))

private noncomputable def vdwApply (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢)
    {a₁ a₂ : FreeObj 𝒢} (f : a₁ ⟶ a₂) : RedWord TS b a₂ ≃ RedWord TS b a₁ :=
  FiberObj.toEquiv ((vdwAction TS b).map f)

private lemma vdwApply_id (TS : TransversalSystem 𝒢) (b a : FreeObj 𝒢) (w : RedWord TS b a) :
    vdwApply TS b (𝟙 a) w = w := by
  dsimp only [vdwApply]; rw [(vdwAction TS b).map_id]; rfl

private lemma vdwApply_comp (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢)
    {a₁ a₂ a₃ : FreeObj 𝒢} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (w : RedWord TS b a₃) :
    vdwApply TS b (f ≫ g) w = vdwApply TS b f (vdwApply TS b g w) := by
  dsimp only [vdwApply]; rw [(vdwAction TS b).map_comp]; rfl

private lemma vdwApply_freeVtx (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (v : Γ.V)
    {x y : 𝒢.vertexGroupoid v} (g : x ⟶ y) (w : RedWord TS b ⟨v, y⟩) :
    vdwApply TS b ((𝒢.freeVtx v).map g) w = ⟨w.1.prependHead g, w.2.prependHead g⟩ := by
  dsimp only [vdwApply, vdwAction]
  exact congrArg (fun f ↦ FiberObj.toEquiv f w)
    (FreeGroupoid.lift_map_freeVtx (H := FiberObj (RedWord TS b)) _ _ _ _ _ _ v g)

private lemma vdwApply_freeEdge (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    vdwApply TS b (𝒢.freeEdge e z) w = edgeStep TS b e z w := by
  dsimp only [vdwApply, vdwAction]
  exact congrArg (fun f ↦ FiberObj.toEquiv f w)
    (FreeGroupoid.lift_map_freeEdge (H := FiberObj (RedWord TS b)) _ _ _ _ _ _ e z)

private lemma eval_edgeStep (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢) (e : Γ.E)
    (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (w : RedWord TS b ⟨Γ.tgt e, (𝒢.α e).obj z⟩) :
    (edgeStep TS b e z w).1.eval = 𝒢.freeEdge e z ≫ w.1.eval := by
  rcases edgeStep_cases TS b e z w with hpush | ⟨z', h, rest, hw_eq⟩
  · rw [edgeStep_eq_push TS b e z w hpush, GogWord.eval_cons,
      ← Category.assoc, 𝒢.freeEdge_r2 e, Category.assoc]
    have hpre := GogWord.eval_prependHead ((𝒢.α e).map (TS.decomp e z w.1.headHom).edgeHom)
      (w.1.replaceHead ((𝒢.α e).obj (TS.decomp e z w.1.headHom).mid)
        (TS.decomp e z w.1.headHom).transHom)
    rw [← hpre, GogWord.prependHead_replaceHead,
      (TS.decomp e z w.1.headHom).fac, GogWord.replaceHead_headHom]
  · have hstep : (edgeStep TS b e z w).1 = rest.prependHead ((𝒢.αSrc e).map h) :=
      (congrArg (fun u ↦ (edgeStep TS b e z u).1)
        (Subtype.ext hw_eq : w = ⟨_, hw_eq ▸ w.2⟩)).trans (edgeStep_eq_cancel TS b e h rest _)
    rw [hstep, hw_eq]
    have hlen := (GogWord.eval_cons z (𝟙 ((𝒢.αSrc e).obj z))
      (GogWord.cons (𝒢.edgeRevObj e z')
        ((𝒢.α e).map h ≫ eqToHom (𝒢.αSrc_rev_obj_edgeRevObj e z').symm)
        (rest.cast (𝒢.freeObj_edgeRev_tgt e z').symm rfl))).symm.trans
      (GogWord.LenRed.eval_eq (.head h (𝟙 ((𝒢.αSrc e).obj z)) rest))
    simpa only [GraphOfGroupoids.freeVtxMap_id, Category.id_comp] using hlen.symm

private lemma eval_vdwApply (TS : TransversalSystem 𝒢) (b : FreeObj 𝒢)
    {a₁ a₂ : FreeObj 𝒢} (f : a₁ ⟶ a₂) (w : RedWord TS b a₂) :
    (vdwApply TS b f w).1.eval = f ≫ w.1.eval := by
  induction f using FreeGroupoid.hom_ind with
  | id a => rw [vdwApply_id]; simp
  | vtx v g => rw [vdwApply_freeVtx]; exact GogWord.eval_prependHead g w.1
  | edge e z => rw [vdwApply_freeEdge]; exact eval_edgeStep TS b e z w
  | comp ihf ihg => rw [vdwApply_comp, ihf, ihg, Category.assoc]
  | @inv _ _ f ih =>
      have h1 : f ≫ (vdwApply TS b (Groupoid.inv f) w).1.eval = w.1.eval := by
        rw [← ih (vdwApply TS b (Groupoid.inv f) w), ← vdwApply_comp, Groupoid.comp_inv,
          vdwApply_id]
      rw [← h1, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

private lemma vdwApply_eval_nil (TS : TransversalSystem 𝒢) {a b : FreeObj 𝒢}
    (w : GogWord 𝒢 a b) (hw : w.IsReduced TS) :
    (vdwApply TS b w.eval ⟨.nil (𝟙 b.obj), by simp⟩).1 = w := by
  induction w with
  | nil g => rw [GogWord.eval_nil, vdwApply_freeVtx]; simp [GogWord.prependHead]
  | @cons e x z g b' rest ih =>
      have hw_tail : rest.IsReducedTail TS e := (GogWord.isReduced_cons TS z g rest).mp hw
      rw [GogWord.eval_cons, vdwApply_comp, vdwApply_comp,
        show vdwApply TS b' rest.eval ⟨.nil (𝟙 b'.obj), by simp⟩ = ⟨rest, hw_tail.isReduced⟩ from
          Subtype.ext (ih hw_tail.isReduced)]
      have hd := TS.decomp_of_mem_T e z rest.headHom hw_tail.headTotal_mem
      have hpush : ¬ IsCancel TS e z rest := fun ⟨hfe, hy, hτ⟩ ↦ by
        generalize hd' : TS.decomp e z rest.headHom = d at hy hτ
        rw [hd] at hd'; subst hd'
        exact isReducedTail_not_isId hw_tail hfe ⟨hy, hτ⟩
      rw [vdwApply_freeEdge, vdwApply_freeVtx]
      change (edgeStep TS b' e z ⟨rest, hw_tail.isReduced⟩).1.prependHead g = _
      rw [edgeStep_eq_push TS b' e z ⟨rest, hw_tail.isReduced⟩ hpush]
      generalize hdd : TS.decomp e z rest.headHom = d'; rw [hd] at hdd; subst hdd
      simp [GogWord.prependHead]

/-- Unique reduced word theorem (`\label{thm:uniqreducedword}`): relative to any transversal system
`TS`, every morphism `f : a ⟶ b` in `FreeObj 𝒢` is represented by a unique `TS`-reduced word. -/
theorem unique_reduced_word (TS : TransversalSystem 𝒢) {a b : FreeObj 𝒢} (f : a ⟶ b) :
    ∃! w : GogWord 𝒢 a b, w.IsReduced TS ∧ w.eval = f := by
  let w₀ := vdwApply TS b f ⟨.nil (𝟙 b.obj), by simp⟩
  refine ⟨w₀.1, ⟨w₀.2, ?_⟩, fun w ⟨hw, h⟩ ↦ by rw [← vdwApply_eval_nil TS w hw, h]⟩
  simpa [w₀] using eval_vdwApply TS b f ⟨.nil (𝟙 b.obj), by simp⟩

/-- Every vertex groupoid embeds injectively on total arrows into `FreeObj 𝒢`. -/
theorem GraphOfGroupoids.freeVtx_totalMap_injective (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
    (v : Γ.V) : Function.Injective (totalMap (𝒢.freeVtx v)) := by
  obtain ⟨TS⟩ := TransversalSystem.nonempty 𝒢
  refine (totalMap_injective_iff_obj_injective_and_faithful (𝒢.freeVtx v)).mpr
    ⟨fun x y h ↦ eq_of_heq (FreeObj.mk.inj h).2, ⟨fun {x y} g₁ g₂ hg ↦ ?_⟩⟩
  have h12 : (GogWord.nil (𝒢 := 𝒢) g₁) = GogWord.nil g₂ :=
    (unique_reduced_word TS ((𝒢.freeVtx v).map g₁)).unique
      ⟨by simp, by simp⟩ ⟨by simp, by simpa using hg.symm⟩
  exact GogWord.nil.inj h12

private lemma exists_reduced_cons_of_isSerreReducedTail (TS : TransversalSystem 𝒢) :
    ∀ {a b : FreeObj 𝒢} (rest : GogWord 𝒢 a b) {e : Γ.E}
      {z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (ha : a = ⟨Γ.tgt e, (𝒢.α e).obj z⟩),
      rest.IsSerreReducedTail e →
      ∃ (z' : 𝒢.edgeGroupoid (Γ.toGeomEdge e)) (h : z ⟶ z')
        (tail : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z'⟩ b),
        tail.IsReducedTail TS e ∧
        𝒢.freeEdge e z ≫ (rest.cast ha rfl).eval =
          (𝒢.freeVtx (Γ.src e)).map ((𝒢.αSrc e).map h) ≫ 𝒢.freeEdge e z' ≫ tail.eval
  | _, _, .nil g, e, z, ha, _ => by
      cases ha; let d := TS.decomp e z g
      refine ⟨d.mid, d.edgeHom, .nil d.transHom, by simp [d.mem_T], ?_⟩
      simp only [GogWord.cast_rfl, GogWord.eval_nil]
      conv_lhs => rw [← d.fac]
      rw [𝒢.freeVtxMap_comp, ← Category.assoc, ← 𝒢.freeEdge_r2 e d.edgeHom, Category.assoc]
  | _, b, @GogWord.cons _ _ e' x' z₁ g₁ _ rest₁, e, z, ha, hsr => by
      obtain ⟨z₁', h₁, tail₁, htail₁, heval₁⟩ :=
        exists_reduced_cons_of_isSerreReducedTail TS rest₁ rfl hsr.2
      let w_comb : GogWord 𝒢 ⟨Γ.tgt e, (𝒢.α e).obj z⟩ b :=
        (GogWord.cons z₁' (g₁ ≫ (𝒢.αSrc e').map h₁) tail₁).cast ha rfl
      let d := TS.decomp e z w_comb.headHom
      refine ⟨d.mid, d.edgeHom, w_comb.replaceHead _ d.transHom, ?_, ?_⟩
      · refine isReducedTail_replaceHead TS e w_comb
          ((GogWord.isReduced_cons TS z₁' _ tail₁).mpr htail₁ |>.cast ha rfl)
          d.transHom d.mem_T ?_
        intro hfe hid
        have he : e' = Γ.rev e := Option.some.inj (by simpa [w_comb] using hfe); subst he
        have hx : x' = (𝒢.α e).obj z := eq_of_heq (FreeObj.mk.inj ha).2; subst hx
        have hmem_comb : g₁ ≫ (𝒢.αSrc (Γ.rev e)).map h₁ ∈
            (𝒢.edgeSubgroupoid e).arrows ((𝒢.α e).obj z) ((𝒢.αSrc (Γ.rev e)).obj z₁') :=
          (TS.decomp_transHom_isId_iff e z _).mp hid
        have hmem_h₁ : (𝒢.αSrc (Γ.rev e)).map h₁ ∈
            (𝒢.edgeSubgroupoid e).arrows ((𝒢.αSrc (Γ.rev e)).obj z₁)
              ((𝒢.αSrc (Γ.rev e)).obj z₁') := by
          rw [𝒢.αSrc_rev e]
          exact Subgroupoid.Map.Arrows.im
            ((groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e)).map h₁) trivial
        have hmem_g₁ := (𝒢.edgeSubgroupoid e).mul hmem_comb ((𝒢.edgeSubgroupoid e).inv hmem_h₁)
        have hcancel : (g₁ ≫ (𝒢.αSrc (Γ.rev e)).map h₁) ≫
            Groupoid.inv ((𝒢.αSrc (Γ.rev e)).map h₁) = g₁ :=
          (Category.assoc g₁ _ _).trans <|
            (congrArg (g₁ ≫ ·) (Groupoid.comp_inv _)).trans (Category.comp_id g₁)
        exact hsr.1 rfl rfl (hcancel ▸ hmem_g₁)
      · have hw_eval : w_comb.eval = ((GogWord.cons z₁ g₁ rest₁).cast ha rfl).eval := by
          simp only [w_comb, GogWord.eval_cast, GogWord.eval_cons]
          congr 1; congr 1
          rw [GraphOfGroupoids.freeVtxMap_comp, Category.assoc, ← heval₁, GogWord.cast_rfl]
        rw [← hw_eval, ← Category.assoc, 𝒢.freeEdge_r2 e d.edgeHom, Category.assoc]
        congr 1
        rw [← GogWord.eval_prependHead ((𝒢.α e).map d.edgeHom), GogWord.prependHead_replaceHead,
          d.fac, GogWord.replaceHead_headHom]

/-- Britton's lemma (`\label{lem:brit}`), general endpoint form: a Serre-reduced graph-of-groupoids
word never evaluates to an identity arrow `eqToHom hab` in `FreeObj 𝒢`. -/
theorem britton_lemma_eqToHom {a b : FreeObj 𝒢} (w : GogWord 𝒢 a b) (hw : w.IsSerreReduced)
    (hab : a = b) : w.eval ≠ eqToHom hab := by
  intro heq
  cases w with
  | @nil v x y g =>
      have hxy : x = y := eq_of_heq (FreeObj.mk.inj hab).2
      rw [GogWord.eval_nil] at heq
      have htot : totalMap (𝒢.freeVtx v) ⟨x, y, g⟩ = totalMap (𝒢.freeVtx v) ⟨x, y, eqToHom hxy⟩ :=
        Quiver.Total.ext rfl rfl (heq_of_eq (heq.trans (eqToHom_map (𝒢.freeVtx v) hxy).symm))
      exact (GogWord.isSerreReduced_nil g).mp hw
        ⟨hxy, eq_of_heq (Quiver.Total.mk.inj (𝒢.freeVtx_totalMap_injective v htot)).2.2⟩
  | @cons e x z g _ rest =>
      obtain ⟨TS⟩ := TransversalSystem.nonempty 𝒢
      obtain ⟨z', h, tail, htail, heval⟩ :=
        exists_reduced_cons_of_isSerreReducedTail TS rest rfl hw
      simp only [GogWord.cast_rfl] at heval; subst hab
      let w_red : GogWord 𝒢 ⟨Γ.src e, x⟩ ⟨Γ.src e, x⟩ := .cons z' (g ≫ (𝒢.αSrc e).map h) tail
      have hw_eval : w_red.eval = 𝟙 (⟨Γ.src e, x⟩ : FreeObj 𝒢) := by
        simp only [w_red, GogWord.eval_cons, GraphOfGroupoids.freeVtxMap_comp, Category.assoc]
        rw [← heval]; simpa using heq
      have hEq : w_red = GogWord.nil (𝟙 x) :=
        (unique_reduced_word TS (𝟙 (⟨Γ.src e, x⟩ : FreeObj 𝒢))).unique
          ⟨htail, hw_eval⟩ ⟨by simp, by simp⟩
      have hlen := congrArg GogWord.length hEq; simp [w_red] at hlen

/-- Britton's lemma (`\label{lem:brit}`): a Serre-reduced closed graph-of-groupoids word at `a`
never evaluates to `𝟙 a` in `FreeObj 𝒢`. -/
theorem britton_lemma {a : FreeObj 𝒢} (w : GogWord 𝒢 a a) (hw : w.IsSerreReduced) :
    w.eval ≠ 𝟙 a := by
  simpa only [eqToHom_refl] using britton_lemma_eqToHom w hw rfl

end VanDerWaerden

end Papers.arxiv_2107_09576
