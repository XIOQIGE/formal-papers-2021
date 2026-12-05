module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Goubault, Jérémy Ledent, Sergio
   Rajsbaum, "A Simplicial Model for $KB4_n$: Epistemic Logic with Agents that May Die",
   arXiv:2108.10293 (v3), https://arxiv.org/abs/2108.10293. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2108_10293.PartialEpistemic
public import Papers.arxiv_2108_10293.Simplicial

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Partial Epistemic Models, Simplicial Models, Semantics, and Knowledge Gain

Partitioned atomic propositions indexed by agents, partial epistemic models and their morphisms,
simplicial models and their morphisms, alive-agent locality and the model categories
$\mathcal{PM}_{A,\mathsf{At}}$, $\mathcal{PM}^*_{A,\mathsf{At}}$,
$\mathcal{SM}_{A,\mathsf{At}}$, and $\mathcal{SM}^*_{A,\mathsf{At}}$, epistemic logic
satisfaction on partial epistemic models and simplicial models, alive/dead modal characterizations,
guarded positive epistemic formulas, and the Knowledge Gain theorem with its logical-obstruction
corollary.

## Main declarations

- `Papers.arxiv_2108_10293.atAgent`, `Papers.arxiv_2108_10293.atSet`: agent-partitioned sets
  of atomic propositions $\mathsf{At}_a$ and $\mathsf{At}_U$.
- `Papers.arxiv_2108_10293.PartialEpistemicModel`,
  `Papers.arxiv_2108_10293.PartialEpistemicModel.Hom`,
  `Papers.arxiv_2108_10293.PartialEpistemicModel.PointedHom`,
  `Papers.arxiv_2108_10293.PartialEpistemicModel.IsLocal`: partial epistemic models, morphisms,
  pointed morphisms, and alive-agent locality.
- `Papers.arxiv_2108_10293.ProperPEModel`, `Papers.arxiv_2108_10293.PointedProperPEModel`:
  categories of proper local partial epistemic models and pointed proper local partial epistemic
  models.
- `Papers.arxiv_2108_10293.SimplicialModel`, `Papers.arxiv_2108_10293.facetColorSet`,
  `Papers.arxiv_2108_10293.SimplicialModel.Hom`,
  `Papers.arxiv_2108_10293.SimplicialModel.PointedHom`,
  `Papers.arxiv_2108_10293.SimplicialModel.IsLocal`: simplicial models, facet colour sets,
  morphisms, pointed morphisms, and alive-agent locality.
- `Papers.arxiv_2108_10293.SimplicialModelCat`,
  `Papers.arxiv_2108_10293.PointedSimplicialModelCat`: categories of local simplicial models
  and pointed local simplicial models.
- `Papers.arxiv_2108_10293.exists_simplicialModelHom_comp_not_hom`,
  `Papers.arxiv_2108_10293.exists_properPEModelHom_comp_not_hom`: concrete counterexamples
  showing unrestricted morphisms are not closed under composition without alive-agent locality.
- `Papers.arxiv_2108_10293.PartialEpistemicModel.Satisfies`,
  `Papers.arxiv_2108_10293.SimplicialModel.Satisfies`: epistemic formula satisfaction and
  characterizations of `deadFormula` and `aliveFormula`.
- `Papers.arxiv_2108_10293.IsPropFormulaOn`, `Papers.arxiv_2108_10293.aliveSetFormula`,
  `Papers.arxiv_2108_10293.IsGuardedPosFormula`, `Papers.arxiv_2108_10293.knowledge_gain`:
  guarded positive epistemic formulas and the Knowledge Gain theorem.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{def:partial-models}`,
  `\label{thm:equiv2}`, `\label{sec:aliveanddead}`, `\label{sec:knowledge-gain}`,
  `\label{thm:lose-knowledge-3}`, `arXiv:2108.10293v3`).

## Formalization notes

In `arXiv:2108.10293v3` Section 4.1 (`\label{def:partial-models}` and the unlabelled definition of
morphisms of simplicial models), morphisms require label agreement only on
$\mathsf{At}_{\overline{w}}$ (resp. $\mathsf{At}_{\chi(X)}$) without assuming alive-agent
locality on models. When dead agents in the domain become alive in an intermediate model, the
underlying frame or simplicial composite of two valid morphisms need not satisfy the
label-agreement condition, as demonstrated over `A = Fin 2` and `P = Fin 2` (`agentOf = id`) by
`exists_simplicialModelHom_comp_not_hom` and `exists_properPEModelHom_comp_not_hom`. Imposing
alive-agent locality (`IsLocal`) restores closure under composition for the categories
`ProperPEModel`, `PointedProperPEModel`, `SimplicialModelCat`, and `PointedSimplicialModelCat`
(`\label{thm:equiv2}`), while individual morphisms (`Hom`, `PointedHom`) and `knowledge_gain`
(`\label{thm:lose-knowledge-3}`) hold without locality.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory

universe u v w

/-! ### Partitioned Atomic Propositions -/

section PartitionedAtoms

variable {A : Type u} {P : Type w}

/-- The set $\mathsf{At}_a$ of atomic propositions assigned to agent `a` by `agentOf : P → A`. -/
def atAgent (agentOf : P → A) (a : A) : Set P :=
  { p : P | agentOf p = a }

lemma atAgent_def (agentOf : P → A) (a : A) :
    atAgent agentOf a = { p : P | agentOf p = a } := (rfl)

@[simp]
theorem mem_atAgent_iff {agentOf : P → A} {a : A} {p : P} :
    p ∈ atAgent agentOf a ↔ agentOf p = a := Iff.rfl

/-- The set $\mathsf{At}_U$ of atomic propositions assigned to agents in `U : Set A`. -/
def atSet (agentOf : P → A) (U : Set A) : Set P :=
  { p : P | agentOf p ∈ U }

lemma atSet_def (agentOf : P → A) (U : Set A) :
    atSet agentOf U = { p : P | agentOf p ∈ U } := (rfl)

@[simp]
theorem mem_atSet_iff {agentOf : P → A} {U : Set A} {p : P} :
    p ∈ atSet agentOf U ↔ agentOf p ∈ U := Iff.rfl

/-- Monotonicity of `atSet` in the set of agents `U`. -/
theorem atSet_mono {agentOf : P → A} {U V : Set A} (hUV : U ⊆ V) :
    atSet agentOf U ⊆ atSet agentOf V :=
  fun _ hp ↦ hUV hp

/-- Decomposition $\mathsf{At}_U = \bigcup_{a \in U} \mathsf{At}_a$. -/
theorem atSet_eq_biUnion (agentOf : P → A) (U : Set A) :
    atSet agentOf U = ⋃ a ∈ U, atAgent agentOf a := by
  ext p
  simp

@[simp]
theorem atSet_singleton (agentOf : P → A) (a : A) :
    atSet agentOf {a} = atAgent agentOf a := by
  ext p
  simp

/-- Label agreement on `atSet agentOf V` restricts to any subset `U ⊆ V`. -/
theorem inter_atSet_eq_of_subset {agentOf : P → A} {U V : Set A} {L₁ L₂ : Set P}
    (hUV : U ⊆ V) (heq : L₁ ∩ atSet agentOf V = L₂ ∩ atSet agentOf V) :
    L₁ ∩ atSet agentOf U = L₂ ∩ atSet agentOf U := by
  ext p
  simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨hp, hpU⟩ ↦ ?_, fun ⟨hp, hpU⟩ ↦ ?_⟩
  · have hmem : p ∈ L₁ ∩ atSet agentOf V := ⟨hp, atSet_mono hUV hpU⟩
    rw [heq] at hmem
    exact ⟨hmem.1, hpU⟩
  · have hmem : p ∈ L₂ ∩ atSet agentOf V := ⟨hp, atSet_mono hUV hpU⟩
    rw [← heq] at hmem
    exact ⟨hmem.1, hpU⟩

end PartitionedAtoms

/-! ### Partial Epistemic Models, Morphisms, and Locality -/

/-- A partial epistemic model over agent type `A` and atomic proposition type `P` consists of a
partial epistemic frame `frame` together with a world-labelling `label : frame.World → Set P`. -/
structure PartialEpistemicModel (A : Type u) (P : Type w) : Type (max u (v + 1) w) where
  /-- Underlying partial epistemic frame. -/
  frame : PartialEpistemicFrame.{u, v} A
  /-- Set of atomic propositions true at each world. -/
  label : frame.World → Set P

namespace PartialEpistemicModel

variable {A : Type u} {P : Type w}

/-- Standard Kripke valuation `P → Set M.frame.World` induced by `M.label`. -/
def valuation (M : PartialEpistemicModel.{u, v, w} A P) : P → Set M.frame.World :=
  fun p ↦ { x : M.frame.World | p ∈ M.label x }

lemma valuation_def (M : PartialEpistemicModel.{u, v, w} A P) :
    M.valuation = fun p ↦ { x : M.frame.World | p ∈ M.label x } := (rfl)

lemma valuation_apply (M : PartialEpistemicModel.{u, v, w} A P) (p : P) :
    M.valuation p = { x : M.frame.World | p ∈ M.label x } := (rfl)

@[simp]
theorem mem_valuation_iff (M : PartialEpistemicModel.{u, v, w} A P) {p : P}
    {x : M.frame.World} :
    x ∈ M.valuation p ↔ p ∈ M.label x := Iff.rfl

/-- A partial epistemic model is proper when its underlying frame is proper. -/
def IsProper (M : PartialEpistemicModel.{u, v, w} A P) : Prop :=
  M.frame.IsProper

lemma isProper_def (M : PartialEpistemicModel.{u, v, w} A P) :
    M.IsProper = M.frame.IsProper := (rfl)

@[simp]
theorem isProper_iff {M : PartialEpistemicModel.{u, v, w} A P} :
    M.IsProper ↔ M.frame.IsProper := Iff.rfl

/-- A morphism of partial epistemic models `f : M → N` is a morphism of the underlying partial
epistemic frames preserving truth of atomic propositions belonging to agents alive in the source
world. -/
@[ext]
structure Hom (agentOf : P → A) (M N : PartialEpistemicModel.{u, v, w} A P) : Type v where
  /-- Underlying morphism of partial epistemic frames. -/
  frameHom : M.frame ⟶ N.frame
  /-- Preservation of labels on propositions of agents alive in `x`. -/
  label_inter' : ∀ (x : M.frame.World) {x' : N.frame.World}, x' ∈ frameHom.toFun x →
    N.label x' ∩ atSet agentOf (M.frame.alive x) = M.label x ∩ atSet agentOf (M.frame.alive x)

/-- Label preservation along a morphism of partial epistemic models. -/
theorem Hom.label_inter {agentOf : P → A} {M N : PartialEpistemicModel.{u, v, w} A P}
    (f : Hom agentOf M N) (x : M.frame.World) {x' : N.frame.World}
    (hx' : x' ∈ f.frameHom.toFun x) :
    N.label x' ∩ atSet agentOf (M.frame.alive x) = M.label x ∩ atSet agentOf (M.frame.alive x) :=
  f.label_inter' x hx'

/-- A morphism of pointed partial epistemic models `(M, x) → (N, y)` is a model morphism sending
`x` to a set containing `y`. -/
@[ext]
structure PointedHom (agentOf : P → A)
    (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (N : PartialEpistemicModel.{u, v, w} A P) (y : N.frame.World) : Type v where
  /-- Underlying morphism of partial epistemic models. -/
  hom : Hom agentOf M N
  /-- Preservation of the distinguished world: `y ∈ hom.frameHom.toFun x`. -/
  mem_point : y ∈ hom.frameHom.toFun x

/-- Alive-agent locality on a partial epistemic model: whenever `(x, y) ∈ M.frame.rel a`, worlds
`x` and `y` agree on atomic propositions belonging to agent `a`. -/
def IsLocal (agentOf : P → A) (M : PartialEpistemicModel.{u, v, w} A P) : Prop :=
  ∀ (a : A) {x y : M.frame.World}, (x, y) ∈ M.frame.rel a →
    M.label x ∩ atAgent agentOf a = M.label y ∩ atAgent agentOf a

lemma isLocal_def (agentOf : P → A) (M : PartialEpistemicModel.{u, v, w} A P) :
    M.IsLocal agentOf = ∀ (a : A) {x y : M.frame.World}, (x, y) ∈ M.frame.rel a →
      M.label x ∩ atAgent agentOf a = M.label y ∩ atAgent agentOf a := (rfl)

/-- In a local partial epistemic model, any world `y` in the `U`-saturation of `x` agrees with `x`
on `atSet agentOf U`. -/
theorem IsLocal.label_inter_atSet_of_mem_sat {agentOf : P → A}
    {M : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsLocal agentOf)
    {U : Set A} {x y : M.frame.World} (hy : y ∈ M.frame.sat U x) :
    M.label y ∩ atSet agentOf U = M.label x ∩ atSet agentOf U := by
  ext p
  simp only [Set.mem_inter_iff, mem_atSet_iff]
  refine ⟨fun ⟨hp, hpU⟩ ↦ ⟨?_, hpU⟩, fun ⟨hp, hpU⟩ ↦ ⟨?_, hpU⟩⟩
  · have hrel : (x, y) ∈ M.frame.rel (agentOf p) := M.frame.mem_sat_iff.mp hy (agentOf p) hpU
    have heq := Set.ext_iff.mp (hM (agentOf p) hrel) p
    exact (heq.mpr ⟨hp, rfl⟩).1
  · have hrel : (x, y) ∈ M.frame.rel (agentOf p) := M.frame.mem_sat_iff.mp hy (agentOf p) hpU
    have heq := Set.ext_iff.mp (hM (agentOf p) hrel) p
    exact (heq.mp ⟨hp, rfl⟩).1

/-- On any proper partial epistemic model, the identity frame morphism lifts to a model morphism. -/
def Hom.id_of_isProper (agentOf : P → A) {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) : Hom agentOf M M where
  frameHom := 𝟙 M.frame
  label_inter' x x' hx' := by
    rw [M.frame.hom_id_toFun, M.frame.sat_alive_eq_singleton hM, Set.mem_singleton_iff] at hx'
    subst hx'
    rfl

@[simp]
theorem Hom.id_of_isProper_frameHom (agentOf : P → A) {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) :
    (Hom.id_of_isProper agentOf hM).frameHom = 𝟙 M.frame := (rfl)

/-- On any local partial epistemic model, the identity frame morphism lifts to a model morphism. -/
def Hom.id_of_isLocal {agentOf : P → A} {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsLocal agentOf) : Hom agentOf M M where
  frameHom := 𝟙 M.frame
  label_inter' x x' hx' := by
    rw [M.frame.hom_id_toFun] at hx'
    exact hM.label_inter_atSet_of_mem_sat hx'

@[simp]
theorem Hom.id_of_isLocal_frameHom {agentOf : P → A} {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsLocal agentOf) :
    (Hom.id_of_isLocal hM).frameHom = 𝟙 M.frame := (rfl)

/-- Composition of partial epistemic model morphisms `f : M → N` and `g : N → Q` when the codomain
model `Q` is local. -/
def Hom.comp_of_isLocal {agentOf : P → A} {M N Q : PartialEpistemicModel.{u, v, w} A P}
    (f : Hom agentOf M N) (g : Hom agentOf N Q) (hQ : Q.IsLocal agentOf) :
    Hom agentOf M Q where
  frameHom := f.frameHom ≫ g.frameHom
  label_inter' x z' hz' := by
    obtain ⟨y, hy⟩ := f.frameHom.nonempty x
    obtain ⟨z, hz⟩ := g.frameHom.nonempty y
    rw [PartialEpistemicFrame.hom_comp_toFun_eq_sat f.frameHom g.frameHom hy hz] at hz'
    have h₁ : Q.label z' ∩ atSet agentOf (M.frame.alive x) =
        Q.label z ∩ atSet agentOf (M.frame.alive x) :=
      hQ.label_inter_atSet_of_mem_sat hz'
    have h₂ : Q.label z ∩ atSet agentOf (M.frame.alive x) =
        N.label y ∩ atSet agentOf (M.frame.alive x) :=
      inter_atSet_eq_of_subset (f.frameHom.alive_subset hy) (g.label_inter y hz)
    exact h₁.trans (h₂.trans (f.label_inter x hy))

@[simp]
theorem Hom.comp_of_isLocal_frameHom {agentOf : P → A}
    {M N Q : PartialEpistemicModel.{u, v, w} A P}
    (f : Hom agentOf M N) (g : Hom agentOf N Q) (hQ : Q.IsLocal agentOf) :
    (Hom.comp_of_isLocal f g hQ).frameHom = f.frameHom ≫ g.frameHom := (rfl)

/-- Identity morphism on a pointed proper partial epistemic model `(M, x)`. -/
def PointedHom.id_of_isProper (agentOf : P → A) {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) (x : M.frame.World) : PointedHom agentOf M x M x where
  hom := Hom.id_of_isProper agentOf hM
  mem_point := by
    rw [Hom.id_of_isProper_frameHom, PartialEpistemicFrame.hom_id_toFun,
      PartialEpistemicFrame.mem_sat_iff]
    exact fun _ ha ↦ M.frame.mem_alive_iff.mp ha

@[simp]
theorem PointedHom.id_of_isProper_hom (agentOf : P → A)
    {M : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (x : M.frame.World) :
    (PointedHom.id_of_isProper agentOf hM x).hom = Hom.id_of_isProper agentOf hM := (rfl)

/-- Composition of pointed partial epistemic model morphisms when the codomain `Q` is local. -/
def PointedHom.comp_of_isLocal {agentOf : P → A} {M N Q : PartialEpistemicModel.{u, v, w} A P}
    {x : M.frame.World} {y : N.frame.World} {z : Q.frame.World}
    (f : PointedHom agentOf M x N y) (g : PointedHom agentOf N y Q z)
    (hQ : Q.IsLocal agentOf) : PointedHom agentOf M x Q z where
  hom := Hom.comp_of_isLocal f.hom g.hom hQ
  mem_point := by
    rw [Hom.comp_of_isLocal_frameHom,
      PartialEpistemicFrame.hom_comp_toFun_eq_sat f.hom.frameHom g.hom.frameHom
        f.mem_point g.mem_point,
      PartialEpistemicFrame.mem_sat_iff]
    exact fun a ha ↦ Q.frame.mem_alive_iff.mp
      (g.hom.frameHom.alive_subset g.mem_point (f.hom.frameHom.alive_subset f.mem_point ha))

@[simp]
theorem PointedHom.comp_of_isLocal_hom {agentOf : P → A}
    {M N Q : PartialEpistemicModel.{u, v, w} A P}
    {x : M.frame.World} {y : N.frame.World} {z : Q.frame.World}
    (f : PointedHom agentOf M x N y) (g : PointedHom agentOf N y Q z)
    (hQ : Q.IsLocal agentOf) :
    (PointedHom.comp_of_isLocal f g hQ).hom = Hom.comp_of_isLocal f.hom g.hom hQ := (rfl)

end PartialEpistemicModel

/-- Objects of the category $\mathcal{PM}_{A,\mathsf{At}}$ of proper local partial epistemic
models over `agentOf : P → A`. -/
structure ProperPEModel {A : Type u} {P : Type w} (agentOf : P → A) :
    Type (max u (v + 1) w) where
  /-- Underlying partial epistemic model. -/
  model : PartialEpistemicModel.{u, v, w} A P
  /-- Properness of the underlying partial epistemic frame. -/
  isProper : model.IsProper
  /-- Alive-agent locality with respect to `agentOf`. -/
  isLocal : model.IsLocal agentOf

namespace ProperPEModel

variable {A : Type u} {P : Type w} {agentOf : P → A}

instance instCategory : Category.{v, max u (v + 1) w} (ProperPEModel.{u, v, w} agentOf) where
  Hom M N := PartialEpistemicModel.Hom agentOf M.model N.model
  id M := PartialEpistemicModel.Hom.id_of_isProper agentOf M.isProper
  comp {M N Q} f g := PartialEpistemicModel.Hom.comp_of_isLocal f g Q.isLocal
  id_comp _ := by ext : 1; simp
  comp_id _ := by ext : 1; simp
  assoc _ _ _ := by ext : 1; simp

@[ext]
theorem hom_ext {M N : ProperPEModel.{u, v, w} agentOf} {f g : M ⟶ N}
    (h : f.frameHom = g.frameHom) : f = g :=
  PartialEpistemicModel.Hom.ext h

@[simp]
theorem id_frameHom (M : ProperPEModel.{u, v, w} agentOf) :
    (𝟙 M : M ⟶ M).frameHom = 𝟙 M.model.frame := (rfl)

@[simp]
theorem comp_frameHom {M N Q : ProperPEModel.{u, v, w} agentOf} (f : M ⟶ N) (g : N ⟶ Q) :
    (f ≫ g).frameHom = f.frameHom ≫ g.frameHom := (rfl)

end ProperPEModel

/-- Objects of the category $\mathcal{PM}^*_{A,\mathsf{At}}$ of pointed proper local partial
epistemic models over `agentOf : P → A`. -/
structure PointedProperPEModel {A : Type u} {P : Type w} (agentOf : P → A) :
    Type (max u (v + 1) w) where
  /-- Underlying proper local partial epistemic model. -/
  toProper : ProperPEModel.{u, v, w} agentOf
  /-- Distinguished world of the model. -/
  point : toProper.model.frame.World

namespace PointedProperPEModel

variable {A : Type u} {P : Type w} {agentOf : P → A}

instance instCategory :
    Category.{v, max u (v + 1) w} (PointedProperPEModel.{u, v, w} agentOf) where
  Hom M N := PartialEpistemicModel.PointedHom agentOf
    M.toProper.model M.point N.toProper.model N.point
  id M := PartialEpistemicModel.PointedHom.id_of_isProper agentOf M.toProper.isProper M.point
  comp {M N Q} f g :=
    PartialEpistemicModel.PointedHom.comp_of_isLocal f g Q.toProper.isLocal
  id_comp _ := by ext : 2; simp
  comp_id _ := by ext : 2; simp
  assoc _ _ _ := by ext : 2; simp

@[ext]
theorem hom_ext {M N : PointedProperPEModel.{u, v, w} agentOf} {f g : M ⟶ N}
    (h : f.hom = g.hom) : f = g :=
  PartialEpistemicModel.PointedHom.ext h

@[simp]
theorem id_hom (M : PointedProperPEModel.{u, v, w} agentOf) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.toProper := (rfl)

@[simp]
theorem comp_hom {M N Q : PointedProperPEModel.{u, v, w} agentOf} (f : M ⟶ N) (g : N ⟶ Q) :
    (f ≫ g).hom =
      ((f.hom : M.toProper ⟶ N.toProper) ≫ (g.hom : N.toProper ⟶ Q.toProper) :
        M.toProper ⟶ Q.toProper) := (rfl)

end PointedProperPEModel

/-! ### Simplicial Models, Morphisms, and Locality -/

/-- The set $\chi(X) \subseteq A$ of agent colours appearing on a facet `X` of a chromatic
simplicial complex `C`. -/
def facetColorSet {A : Type u} (C : ChromaticSimplicialComplex.{u, v} A) (X : C.Facet) : Set A :=
  { a : A | ∃ x ∈ X.1, C.color x = a }

lemma facetColorSet_def {A : Type u} (C : ChromaticSimplicialComplex.{u, v} A) (X : C.Facet) :
    facetColorSet C X = { a : A | ∃ x ∈ X.1, C.color x = a } := (rfl)

@[simp]
theorem mem_facetColorSet_iff {A : Type u} {C : ChromaticSimplicialComplex.{u, v} A}
    {X : C.Facet} {a : A} :
    a ∈ facetColorSet C X ↔ ∃ x ∈ X.1, C.color x = a := Iff.rfl

/-- If a chromatic simplicial map `f : C ⟶ D` maps all vertices of facet `X` into facet `Y`, then
`facetColorSet C X ⊆ facetColorSet D Y`. -/
theorem facetColorSet_subset_of_forall_mem {A : Type u}
    {C D : ChromaticSimplicialComplex.{u, v} A} (f : C ⟶ D)
    {X : C.Facet} {Y : D.Facet} (hXY : ∀ x ∈ X.1, f.toFun x ∈ Y.1) :
    facetColorSet C X ⊆ facetColorSet D Y := by
  rintro a ⟨x, hx, hcol⟩
  exact ⟨f.toFun x, hXY x hx, (ChromaticSimplicialMap.hom_color_apply f x).trans hcol⟩

/-- A simplicial model over agent type `A` and atomic proposition type `P` consists of a chromatic
simplicial complex `complex` together with a facet-labelling `label : complex.Facet → Set P`. -/
structure SimplicialModel (A : Type u) (P : Type w) : Type (max u (v + 1) w) where
  /-- Underlying chromatic simplicial complex. -/
  complex : ChromaticSimplicialComplex.{u, v} A
  /-- Set of atomic propositions true at each facet. -/
  label : complex.Facet → Set P

namespace SimplicialModel

variable {A : Type u} {P : Type w}

/-- A morphism of simplicial models `f : C → D` is a chromatic simplicial map preserving truth of
atomic propositions belonging to the colours `facetColorSet C.complex X` of each facet `X` on any
codomain facet `Y` containing `f(X)`. -/
@[ext]
structure Hom (agentOf : P → A) (C D : SimplicialModel.{u, v, w} A P) : Type v where
  /-- Underlying chromatic simplicial map. -/
  map : C.complex ⟶ D.complex
  /-- Preservation of labels on propositions of agents coloured in `X` whenever `f(X) ⊆ Y`. -/
  label_inter' : ∀ (X : C.complex.Facet) (Y : D.complex.Facet),
    (∀ x ∈ X.1, map.toFun x ∈ Y.1) →
      D.label Y ∩ atSet agentOf (facetColorSet C.complex X) =
        C.label X ∩ atSet agentOf (facetColorSet C.complex X)

/-- Label preservation along a morphism of simplicial models. -/
theorem Hom.label_inter {agentOf : P → A} {C D : SimplicialModel.{u, v, w} A P}
    (f : Hom agentOf C D) (X : C.complex.Facet) (Y : D.complex.Facet)
    (hXY : ∀ x ∈ X.1, f.map.toFun x ∈ Y.1) :
    D.label Y ∩ atSet agentOf (facetColorSet C.complex X) =
      C.label X ∩ atSet agentOf (facetColorSet C.complex X) :=
  f.label_inter' X Y hXY

/-- A morphism of pointed simplicial models `(C, X) → (D, Y)` is a morphism `f : C → D` mapping
every vertex of `X` into `Y`. -/
@[ext]
structure PointedHom (agentOf : P → A)
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (D : SimplicialModel.{u, v, w} A P) (Y : D.complex.Facet) : Type v where
  /-- Underlying morphism of simplicial models. -/
  hom : Hom agentOf C D
  /-- Inclusion `f(X) ⊆ Y` of the distinguished facet. -/
  map_point : ∀ x ∈ X.1, hom.map.toFun x ∈ Y.1

/-- Alive-agent locality on a simplicial model: whenever two facets `X` and `Y` share an
`a`-coloured vertex, `X` and `Y` agree on atomic propositions belonging to agent `a`. -/
def IsLocal (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) : Prop :=
  ∀ (a : A) (X Y : C.complex.Facet),
    (∃ x : C.complex.Vertex, x ∈ X.1 ∧ x ∈ Y.1 ∧ C.complex.color x = a) →
      C.label X ∩ atAgent agentOf a = C.label Y ∩ atAgent agentOf a

lemma isLocal_def (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) :
    C.IsLocal agentOf = ∀ (a : A) (X Y : C.complex.Facet),
      (∃ x : C.complex.Vertex, x ∈ X.1 ∧ x ∈ Y.1 ∧ C.complex.color x = a) →
        C.label X ∩ atAgent agentOf a = C.label Y ∩ atAgent agentOf a := (rfl)

/-- The identity chromatic simplicial map lifts to a morphism on any simplicial model. -/
def Hom.id (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) : Hom agentOf C C where
  map := 𝟙 C.complex
  label_inter' X Y hXY := by
    have hsub : X.1 ⊆ Y.1 := fun x hx ↦ by
      have hmem := hXY x hx
      rwa [ChromaticSimplicialMap.hom_id_toFun] at hmem
    have heq : Y = X := ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset Y.mem hsub)
    subst heq
    rfl

@[simp]
theorem Hom.id_map (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) :
    (Hom.id agentOf C).map = 𝟙 C.complex := (rfl)

/-- Given a chromatic simplicial map `f : C ⟶ D` over `[Finite A]` and a facet `X : C.Facet`,
there exists a facet `Y : D.Facet` containing `f(X)`. -/
theorem exists_facet_map_subset [Finite A] {C D : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) (X : C.Facet) :
    ∃ Y : D.Facet, ∀ x ∈ X.1, f.toFun x ∈ Y.1 := by
  obtain ⟨τ, hτ, hcoe⟩ := f.map_simplex' X.mem
  obtain ⟨Y, hτY⟩ := ChromaticSimplicialComplex.exists_facet_superset hτ
  refine ⟨Y, fun x hx ↦ hτY ?_⟩
  have hx_img : f.toFun x ∈ f.toFun '' (X.1 : Set C.Vertex) := ⟨x, hx, rfl⟩
  rw [← hcoe] at hx_img
  exact hx_img

/-- Composition of simplicial model morphisms `f : C → D` and `g : D → E` over `[Finite A]` when
the codomain model `E` is local. -/
def Hom.comp_of_isLocal [Finite A] {agentOf : P → A} {C D E : SimplicialModel.{u, v, w} A P}
    (f : Hom agentOf C D) (g : Hom agentOf D E) (hE : E.IsLocal agentOf) :
    Hom agentOf C E where
  map := f.map ≫ g.map
  label_inter' X Z hXZ := by
    obtain ⟨Y, hXY⟩ := exists_facet_map_subset f.map X
    obtain ⟨Z', hYZ'⟩ := exists_facet_map_subset g.map Y
    have h₁ : E.label Z ∩ atSet agentOf (facetColorSet C.complex X) =
        E.label Z' ∩ atSet agentOf (facetColorSet C.complex X) := by
      ext p
      simp only [Set.mem_inter_iff, mem_atSet_iff, mem_facetColorSet_iff]
      refine ⟨fun ⟨hp, x, hx, hcol⟩ ↦ ⟨?_, x, hx, hcol⟩,
        fun ⟨hp, x, hx, hcol⟩ ↦ ⟨?_, x, hx, hcol⟩⟩
      · have hzZ : (f.map ≫ g.map).toFun x ∈ Z.1 := hXZ x hx
        have hzZ' : (f.map ≫ g.map).toFun x ∈ Z'.1 := by
          rw [ChromaticSimplicialMap.hom_comp_toFun]
          exact hYZ' (f.map.toFun x) (hXY x hx)
        have hzcol : E.complex.color ((f.map ≫ g.map).toFun x) = agentOf p := by
          rw [ChromaticSimplicialMap.hom_color_apply, hcol]
        have heq := Set.ext_iff.mp (hE (agentOf p) Z Z' ⟨_, hzZ, hzZ', hzcol⟩) p
        exact (heq.mp ⟨hp, rfl⟩).1
      · have hzZ : (f.map ≫ g.map).toFun x ∈ Z.1 := hXZ x hx
        have hzZ' : (f.map ≫ g.map).toFun x ∈ Z'.1 := by
          rw [ChromaticSimplicialMap.hom_comp_toFun]
          exact hYZ' (f.map.toFun x) (hXY x hx)
        have hzcol : E.complex.color ((f.map ≫ g.map).toFun x) = agentOf p := by
          rw [ChromaticSimplicialMap.hom_color_apply, hcol]
        have heq := Set.ext_iff.mp (hE (agentOf p) Z Z' ⟨_, hzZ, hzZ', hzcol⟩) p
        exact (heq.mpr ⟨hp, rfl⟩).1
    have h₂ : E.label Z' ∩ atSet agentOf (facetColorSet C.complex X) =
        D.label Y ∩ atSet agentOf (facetColorSet C.complex X) :=
      inter_atSet_eq_of_subset
        (facetColorSet_subset_of_forall_mem f.map hXY) (g.label_inter Y Z' hYZ')
    exact h₁.trans (h₂.trans (f.label_inter X Y hXY))

@[simp]
theorem Hom.comp_of_isLocal_map [Finite A] {agentOf : P → A}
    {C D E : SimplicialModel.{u, v, w} A P}
    (f : Hom agentOf C D) (g : Hom agentOf D E) (hE : E.IsLocal agentOf) :
    (Hom.comp_of_isLocal f g hE).map = f.map ≫ g.map := (rfl)

/-- Identity morphism on a pointed simplicial model `(C, X)`. -/
def PointedHom.id (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) :
    PointedHom agentOf C X C X where
  hom := Hom.id agentOf C
  map_point := fun x hx ↦ by
    rw [Hom.id_map, ChromaticSimplicialMap.hom_id_toFun]
    exact hx

@[simp]
theorem PointedHom.id_hom (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P)
    (X : C.complex.Facet) :
    (PointedHom.id agentOf C X).hom = Hom.id agentOf C := (rfl)

/-- Composition of pointed simplicial model morphisms when the codomain `E` is local. -/
def PointedHom.comp_of_isLocal [Finite A] {agentOf : P → A} {C D E : SimplicialModel.{u, v, w} A P}
    {X : C.complex.Facet} {Y : D.complex.Facet} {Z : E.complex.Facet}
    (f : PointedHom agentOf C X D Y) (g : PointedHom agentOf D Y E Z)
    (hE : E.IsLocal agentOf) : PointedHom agentOf C X E Z where
  hom := Hom.comp_of_isLocal f.hom g.hom hE
  map_point := fun x hx ↦ by
    rw [Hom.comp_of_isLocal_map, ChromaticSimplicialMap.hom_comp_toFun]
    exact g.map_point _ (f.map_point x hx)

@[simp]
theorem PointedHom.comp_of_isLocal_hom [Finite A] {agentOf : P → A}
    {C D E : SimplicialModel.{u, v, w} A P}
    {X : C.complex.Facet} {Y : D.complex.Facet} {Z : E.complex.Facet}
    (f : PointedHom agentOf C X D Y) (g : PointedHom agentOf D Y E Z)
    (hE : E.IsLocal agentOf) :
    (PointedHom.comp_of_isLocal f g hE).hom = Hom.comp_of_isLocal f.hom g.hom hE := (rfl)

end SimplicialModel

/-- Objects of the category $\mathcal{SM}_{A,\mathsf{At}}$ of local simplicial models over
`agentOf : P → A`. -/
structure SimplicialModelCat {A : Type u} {P : Type w} (agentOf : P → A) :
    Type (max u (v + 1) w) where
  /-- Underlying simplicial model. -/
  model : SimplicialModel.{u, v, w} A P
  /-- Alive-agent locality with respect to `agentOf`. -/
  isLocal : model.IsLocal agentOf

namespace SimplicialModelCat

variable {A : Type u} {P : Type w} {agentOf : P → A}

instance instCategory [Finite A] :
    Category.{v, max u (v + 1) w} (SimplicialModelCat.{u, v, w} agentOf) where
  Hom C D := SimplicialModel.Hom agentOf C.model D.model
  id C := SimplicialModel.Hom.id agentOf C.model
  comp {C D E} f g := SimplicialModel.Hom.comp_of_isLocal f g E.isLocal
  id_comp _ := by ext : 1; simp
  comp_id _ := by ext : 1; simp
  assoc _ _ _ := by ext : 1; simp

@[ext]
theorem hom_ext [Finite A] {C D : SimplicialModelCat.{u, v, w} agentOf} {f g : C ⟶ D}
    (h : f.map = g.map) : f = g :=
  SimplicialModel.Hom.ext h

@[simp]
theorem id_map [Finite A] (C : SimplicialModelCat.{u, v, w} agentOf) :
    (𝟙 C : C ⟶ C).map = 𝟙 C.model.complex := (rfl)

@[simp]
theorem comp_map [Finite A] {C D E : SimplicialModelCat.{u, v, w} agentOf}
    (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).map = f.map ≫ g.map := (rfl)

end SimplicialModelCat

/-- Objects of the category $\mathcal{SM}^*_{A,\mathsf{At}}$ of pointed local simplicial models
over `agentOf : P → A`. -/
structure PointedSimplicialModelCat {A : Type u} {P : Type w} (agentOf : P → A) :
    Type (max u (v + 1) w) where
  /-- Underlying local simplicial model. -/
  toModel : SimplicialModelCat.{u, v, w} agentOf
  /-- Distinguished facet of the simplicial model. -/
  point : toModel.model.complex.Facet

namespace PointedSimplicialModelCat

variable {A : Type u} {P : Type w} {agentOf : P → A}

instance instCategory [Finite A] :
    Category.{v, max u (v + 1) w} (PointedSimplicialModelCat.{u, v, w} agentOf) where
  Hom C D := SimplicialModel.PointedHom agentOf
    C.toModel.model C.point D.toModel.model D.point
  id C := SimplicialModel.PointedHom.id agentOf C.toModel.model C.point
  comp {C D E} f g :=
    SimplicialModel.PointedHom.comp_of_isLocal f g E.toModel.isLocal
  id_comp _ := by ext : 2; simp
  comp_id _ := by ext : 2; simp
  assoc _ _ _ := by ext : 2; simp

@[ext]
theorem hom_ext [Finite A] {C D : PointedSimplicialModelCat.{u, v, w} agentOf} {f g : C ⟶ D}
    (h : f.hom = g.hom) : f = g :=
  SimplicialModel.PointedHom.ext h

@[simp]
theorem id_hom [Finite A] (C : PointedSimplicialModelCat.{u, v, w} agentOf) :
    (𝟙 C : C ⟶ C).hom = 𝟙 C.toModel := (rfl)

@[simp]
theorem comp_hom [Finite A] {C D E : PointedSimplicialModelCat.{u, v, w} agentOf}
    (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).hom =
      ((f.hom : C.toModel ⟶ D.toModel) ≫ (g.hom : D.toModel ⟶ E.toModel) :
        C.toModel ⟶ E.toModel) := (rfl)

end PointedSimplicialModelCat

/-! ### Counterexamples to Non-Local Composition -/

section CompositionCounterexamples

/-- Concrete 3-model counterexample over `A = Fin 2` and `P = Fin 2` (`agentOf = id`) showing that
morphisms between proper partial epistemic models are not closed under composition without
alive-agent locality. -/
theorem exists_properPEModelHom_comp_not_hom :
    ∃ (M₁ M₂ M₃ : PartialEpistemicModel.{0, 0, 0} (Fin 2) (Fin 2))
      (_ : M₁.IsProper) (_ : M₂.IsProper) (_ : M₃.IsProper)
      (f : PartialEpistemicModel.Hom id M₁ M₂)
      (g : PartialEpistemicModel.Hom id M₂ M₃),
      (¬ ∀ (x : M₁.frame.World) {x' : M₃.frame.World},
        x' ∈ (f.frameHom ≫ g.frameHom).toFun x →
          M₃.label x' ∩ atSet id (M₁.frame.alive x) =
            M₁.label x ∩ atSet id (M₁.frame.alive x)) ∧
      ¬ ∃ h : PartialEpistemicModel.Hom id M₁ M₃,
        h.frameHom = f.frameHom ≫ g.frameHom := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let M₁ : PartialEpistemicModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { frame :=
        { World := Unit
          rel := fun a ↦ if a = 0 then Set.univ else ∅
          isSymm_rel := fun a ↦ ⟨fun _ _ h ↦ by by_cases ha : a = 0 <;> simp [ha] at h ⊢⟩
          isTrans_rel := fun a ↦ ⟨fun _ _ _ h₁ _ ↦ by by_cases ha : a = 0 <;> simp [ha] at h₁ ⊢⟩ }
      label := fun _ ↦ {0} }
  let M₂ : PartialEpistemicModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { frame :=
        { World := Unit
          rel := fun _ ↦ Set.univ
          isSymm_rel := fun _ ↦ ⟨fun _ _ _ ↦ trivial⟩
          isTrans_rel := fun _ ↦ ⟨fun _ _ _ _ _ ↦ trivial⟩ }
      label := fun _ ↦ {0} }
  let M₃ : PartialEpistemicModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { frame :=
        { World := Bool
          rel := fun a ↦ if a = 0 then Set.univ else SetRel.id
          isSymm_rel := fun a ↦ ⟨fun x y h ↦ by
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte] at h ⊢; exact h
            · simp only [ha, ↓reduceIte, SetRel.mem_id] at h ⊢; exact h.symm⟩
          isTrans_rel := fun a ↦ ⟨fun x y z h₁ h₂ ↦ by
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte] at h₁ h₂ ⊢; exact h₁
            · simp only [ha, ↓reduceIte, SetRel.mem_id] at h₁ h₂ ⊢; exact h₁.trans h₂⟩ }
      label := fun b ↦ if b = false then {0} else ∅ }
  have hM₁ : M₁.IsProper := by
    rw [PartialEpistemicModel.isProper_iff, PartialEpistemicFrame.isProper_def]
    exact fun _ _ ↦ ⟨0, M₁.frame.mem_alive_iff.mpr trivial,
      fun hne ↦ False.elim (hne (Subsingleton.elim _ _))⟩
  have hM₂ : M₂.IsProper := by
    rw [PartialEpistemicModel.isProper_iff, PartialEpistemicFrame.isProper_def]
    exact fun _ _ ↦ ⟨0, M₂.frame.mem_alive_iff.mpr trivial,
      fun hne ↦ False.elim (hne (Subsingleton.elim _ _))⟩
  have hM₃ : M₃.IsProper := by
    rw [PartialEpistemicModel.isProper_iff, PartialEpistemicFrame.isProper_def]
    refine fun w w' ↦ ⟨1, M₃.frame.mem_alive_iff.mpr ?_, fun hne hrel ↦ hne ?_⟩
    · change (w, w) ∈ (if (1 : Fin 2) = 0 then Set.univ else SetRel.id)
      simp [h10]
    · change (w, w') ∈ (if (1 : Fin 2) = 0 then Set.univ else SetRel.id) at hrel
      simpa [h10] using hrel
  let f : PartialEpistemicModel.Hom id M₁ M₂ :=
    { frameHom :=
        { toFun := fun _ ↦ Set.univ
          map_rel' := fun _ _ _ _ _ _ _ _ ↦ trivial
          saturated' := fun _ ↦ ⟨(), trivial, by
            ext w
            rw [M₂.frame.mem_sat_iff]
            exact ⟨fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩⟩ }
      label_inter' := fun _ _ _ ↦ rfl }
  let g : PartialEpistemicModel.Hom id M₂ M₃ :=
    { frameHom :=
        { toFun := fun _ ↦ {false}
          map_rel' := fun a _ _ _ u' v' hu' hv' ↦ by
            rw [Set.mem_singleton_iff] at hu' hv'
            subst hu' hv'
            change (false, false) ∈ (if a = 0 then Set.univ else SetRel.id)
            by_cases ha : a = 0 <;> simp [ha]
          saturated' := fun _ ↦ by
            refine ⟨false, Set.mem_singleton _, ?_⟩
            ext b
            rw [Set.mem_singleton_iff, M₃.frame.mem_sat_iff]
            refine ⟨fun hb a _ ↦ ?_, fun hall ↦ ?_⟩
            · subst hb
              change (false, false) ∈ (if a = 0 then Set.univ else SetRel.id)
              by_cases ha : a = 0 <;> simp [ha]
            · have h1 : (false, b) ∈ M₃.frame.rel 1 :=
                hall 1 (M₂.frame.mem_alive_iff.mpr trivial)
              change (false, b) ∈ (if (1 : Fin 2) = 0 then Set.univ else SetRel.id) at h1
              simp only [h10, ↓reduceIte, SetRel.mem_id] at h1
              exact h1.symm }
      label_inter' := fun _ u' hu' ↦ by
        rw [Set.mem_singleton_iff] at hu'
        subst hu'
        rfl }
  refine ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, f, g, ?_⟩
  have hnot : ¬ ∀ (x : M₁.frame.World) {x' : M₃.frame.World},
      x' ∈ (f.frameHom ≫ g.frameHom).toFun x →
        M₃.label x' ∩ atSet id (M₁.frame.alive x) =
          M₁.label x ∩ atSet id (M₁.frame.alive x) := by
    intro hall
    have hcomp := PartialEpistemicFrame.hom_comp_toFun_eq_sat
      f.frameHom g.frameHom (u := ()) (v := ()) (w := false)
      trivial (Set.mem_singleton _)
    have htrue : true ∈ (f.frameHom ≫ g.frameHom).toFun () := by
      rw [hcomp, M₃.frame.mem_sat_iff]
      intro a ha
      rw [M₁.frame.mem_alive_iff] at ha
      have ha0 : a = 0 := by
        by_contra hne
        change ((), ()) ∈ (if a = 0 then Set.univ else ∅) at ha
        simp [hne] at ha
      subst ha0
      trivial
    have heq := Set.ext_iff.mp (hall () htrue) 0
    have h0_alive : (0 : Fin 2) ∈ M₁.frame.alive () := M₁.frame.mem_alive_iff.mpr trivial
    have h0_rhs : (0 : Fin 2) ∈ M₁.label () ∩ atSet id (M₁.frame.alive ()) :=
      ⟨Set.mem_singleton 0, h0_alive⟩
    have h0_lhs : (0 : Fin 2) ∉ M₃.label true ∩ atSet id (M₁.frame.alive ()) := by
      rintro ⟨hmem, -⟩
      change (0 : Fin 2) ∈ (if true = false then {0} else ∅) at hmem
      simp at hmem
    exact h0_lhs (heq.mpr h0_rhs)
  exact ⟨hnot, fun ⟨h, hfrm⟩ ↦ hnot fun x x' hx' ↦ h.label_inter x (hfrm ▸ hx')⟩

/-- Concrete 3-model counterexample over `A = Fin 2` and `P = Fin 2` (`agentOf = id`) showing that
morphisms between simplicial models are not closed under composition without alive-agent
locality. -/
theorem exists_simplicialModelHom_comp_not_hom :
    ∃ (C₁ C₂ C₃ : SimplicialModel.{0, 0, 0} (Fin 2) (Fin 2))
      (f : SimplicialModel.Hom id C₁ C₂) (g : SimplicialModel.Hom id C₂ C₃),
      (¬ ∀ (X : C₁.complex.Facet) (Z : C₃.complex.Facet),
        (∀ x ∈ X.1, (f.map ≫ g.map).toFun x ∈ Z.1) →
          C₃.label Z ∩ atSet id (facetColorSet C₁.complex X) =
            C₁.label X ∩ atSet id (facetColorSet C₁.complex X)) ∧
      ¬ ∃ h : SimplicialModel.Hom id C₁ C₃, h.map = f.map ≫ g.map := by
  let c3Color : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let map23 : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  let C₁ : SimplicialModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { complex :=
        { Vertex := Unit
          complex := (⊤ : AbstractSimplicialComplex Unit)
          color := fun _ ↦ 0
          color_injOn := fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _ }
      label := fun _ ↦ {0} }
  let C₂ : SimplicialModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { complex :=
        { Vertex := Fin 2
          complex := (⊤ : AbstractSimplicialComplex (Fin 2))
          color := id
          color_injOn := fun _ _ ↦ Function.injective_id.injOn }
      label := fun _ ↦ {0} }
  let C₃ : SimplicialModel.{0, 0, 0} (Fin 2) (Fin 2) :=
    { complex :=
        { Vertex := Fin 3
          complex :=
            { faces := { σ : Finset (Fin 3) | σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {0, 2}) }
              isRelLowerSet_faces := fun {_} hσ ↦
                ⟨hσ.1, fun {_} hτσ hne ↦ ⟨hne, hσ.2.imp hτσ.trans hτσ.trans⟩⟩
              singleton_mem := fun v ↦
                ⟨Finset.singleton_nonempty v,
                  (by decide : ∀ u : Fin 3,
                    ({u} : Finset (Fin 3)) ⊆ {0, 1} ∨ ({u} : Finset (Fin 3)) ⊆ {0, 2}) v⟩ }
          color := c3Color
          color_injOn := fun {σ} hσ x hx y hy hcol ↦ by
            rcases hσ.2 with hsub | hsub
            · exact (by decide : ∀ u v : Fin 3,
                u ∈ ({0, 1} : Finset (Fin 3)) → v ∈ ({0, 1} : Finset (Fin 3)) →
                  (if u = 0 then (0 : Fin 2) else 1) = (if v = 0 then 0 else 1) → u = v)
                x y (hsub hx) (hsub hy) hcol
            · exact (by decide : ∀ u v : Fin 3,
                u ∈ ({0, 2} : Finset (Fin 3)) → v ∈ ({0, 2} : Finset (Fin 3)) →
                  (if u = 0 then (0 : Fin 2) else 1) = (if v = 0 then 0 else 1) → u = v)
                x y (hsub hx) (hsub hy) hcol }
      label := fun Z ↦ if Z.1 = ({0, 1} : Finset (Fin 3)) then {0} else ∅ }
  let f : SimplicialModel.Hom id C₁ C₂ :=
    { map :=
        { toFun := fun _ ↦ 0
          map_simplex' := fun {σ} hσ ↦ by
            have hne : σ.Nonempty := hσ
            obtain ⟨x, hx⟩ := hne
            have hσ_eq : σ = {()} := by
              ext u
              exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim u ()),
                fun hu ↦ by
                  rw [Finset.mem_singleton.mp hu, ← Subsingleton.elim x ()]
                  exact hx⟩
            subst hσ_eq
            exact ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
          color_comp' := fun _ ↦ rfl }
      label_inter' := fun _ _ _ ↦ rfl }
  let g : SimplicialModel.Hom id C₂ C₃ :=
    { map :=
        { toFun := map23
          map_simplex' := fun {σ} hσ ↦ by
            have hne : σ.Nonempty := hσ
            refine ⟨σ.image map23, ⟨hne.image _, Or.inl ?_⟩, by simp [Finset.coe_image]⟩
            intro z hz
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
            exact (by decide : ∀ j : Fin 2,
              (if j = 0 then (0 : Fin 3) else 1) ∈ ({0, 1} : Finset (Fin 3))) i
          color_comp' := fun i ↦
            (by decide : ∀ j : Fin 2,
              (if (if j = 0 then (0 : Fin 3) else 1) = 0 then (0 : Fin 2) else 1) = j) i }
      label_inter' := fun X Z hXZ ↦ by
        have hX : X.1 = Finset.univ := by
          have huniv : (Finset.univ : Finset (Fin 2)) ∈ C₂.complex.complex :=
            Finset.univ_nonempty
          exact (X.eq_of_subset huniv (Finset.subset_univ X.1)).symm
        have h0 : (0 : Fin 3) ∈ Z.1 := hXZ 0 (hX ▸ Finset.mem_univ 0)
        have h1 : (1 : Fin 3) ∈ Z.1 := hXZ 1 (hX ▸ Finset.mem_univ 1)
        have hZ_sub : Z.1 ⊆ ({0, 1} : Finset (Fin 3)) := by
          rcases Z.mem.2 with hsub | hsub
          · exact hsub
          · exfalso
            have h1_in : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hsub h1
            revert h1_in
            decide
        have hZ_eq : Z.1 = ({0, 1} : Finset (Fin 3)) := by
          refine Finset.Subset.antisymm hZ_sub ?_
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h0
          · exact h1
        change (if Z.1 = ({0, 1} : Finset (Fin 3)) then ({0} : Set (Fin 2)) else ∅) ∩ _ =
          ({0} : Set (Fin 2)) ∩ _
        simp only [hZ_eq, ↓reduceIte] }
  refine ⟨C₁, C₂, C₃, f, g, ?_⟩
  have hnot : ¬ ∀ (X : C₁.complex.Facet) (Z : C₃.complex.Facet),
      (∀ x ∈ X.1, (f.map ≫ g.map).toFun x ∈ Z.1) →
        C₃.label Z ∩ atSet id (facetColorSet C₁.complex X) =
          C₁.label X ∩ atSet id (facetColorSet C₁.complex X) := by
    intro hall
    let X₁ : C₁.complex.Facet :=
      ⟨Finset.univ, Finset.univ_nonempty, fun Y _ _ ↦ Finset.subset_univ Y⟩
    have hZ₂_mem : ({0, 2} : Finset (Fin 3)) ∈ C₃.complex.complex :=
      ⟨by decide, Or.inr Finset.Subset.rfl⟩
    let Z₂ : C₃.complex.Facet :=
      ⟨{0, 2}, hZ₂_mem, fun Y hY hsub ↦ by
        rcases hY.2 with hY1 | hY2
        · exfalso
          have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hY1 (hsub (by decide))
          revert h2
          decide
        · exact hY2⟩
    have hmap : ∀ x ∈ X₁.1, (f.map ≫ g.map).toFun x ∈ Z₂.1 := by
      intro x _
      rw [ChromaticSimplicialMap.hom_comp_toFun]
      change map23 0 ∈ ({0, 2} : Finset (Fin 3))
      decide
    have hne02 : (Z₂.1 : Finset (Fin 3)) ≠ {0, 1} := by
      change ({0, 2} : Finset (Fin 3)) ≠ {0, 1}
      decide
    have heq := Set.ext_iff.mp (hall X₁ Z₂ hmap) 0
    have h0_col : (0 : Fin 2) ∈ facetColorSet C₁.complex X₁ :=
      ⟨(), Finset.mem_univ (), rfl⟩
    have h0_rhs : (0 : Fin 2) ∈ C₁.label X₁ ∩ atSet id (facetColorSet C₁.complex X₁) :=
      ⟨Set.mem_singleton 0, h0_col⟩
    have h0_lhs : (0 : Fin 2) ∉ C₃.label Z₂ ∩ atSet id (facetColorSet C₁.complex X₁) := by
      rintro ⟨hmem, -⟩
      change (0 : Fin 2) ∈ (if Z₂.1 = ({0, 1} : Finset (Fin 3)) then {0} else ∅) at hmem
      simp [hne02] at hmem
    exact h0_lhs (heq.mpr h0_rhs)
  exact ⟨hnot, fun ⟨h, hmap⟩ ↦ hnot fun X Z hXZ ↦ h.label_inter X Z (hmap ▸ hXZ)⟩

end CompositionCounterexamples

/-! ### Semantics of Epistemic Logic and Alive/Dead Operators -/

namespace PartialEpistemicModel

variable {A : Type u} {P : Type w}

/-- Satisfaction `M, x ⊨ φ` of an epistemic formula `φ` at world `x` of a partial epistemic model
`M`, defined via Kripke satisfaction on `(M.frame.rel, M.valuation)`. -/
def Satisfies (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ : MultiModal.Formula A P) : Prop :=
  φ.KripkeSatisfies M.frame.rel M.valuation x

lemma satisfies_def (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ : MultiModal.Formula A P) :
    M.Satisfies x φ = φ.KripkeSatisfies M.frame.rel M.valuation x := (rfl)

theorem satisfies_iff_kripkeSatisfies {M : PartialEpistemicModel.{u, v, w} A P}
    {x : M.frame.World} {φ : MultiModal.Formula A P} :
    M.Satisfies x φ ↔ φ.KripkeSatisfies M.frame.rel M.valuation x := Iff.rfl

@[simp]
theorem satisfies_bot (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) :
    M.Satisfies x .bot ↔ False := Iff.rfl

@[simp]
theorem satisfies_var (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) (p : P) :
    M.Satisfies x (.var p) ↔ p ∈ M.label x := Iff.rfl

@[simp]
theorem satisfies_neg (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ : MultiModal.Formula A P) :
    M.Satisfies x (.neg φ) ↔ ¬ M.Satisfies x φ := Iff.rfl

@[simp]
theorem satisfies_and (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ ψ : MultiModal.Formula A P) :
    M.Satisfies x (.and φ ψ) ↔ M.Satisfies x φ ∧ M.Satisfies x ψ := Iff.rfl

@[simp]
theorem satisfies_box (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) (a : A)
    (φ : MultiModal.Formula A P) :
    M.Satisfies x (.box a φ) ↔ ∀ y : M.frame.World, (x, y) ∈ M.frame.rel a → M.Satisfies y φ :=
  Iff.rfl

@[simp]
theorem satisfies_top (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) :
    M.Satisfies x .top ↔ True := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_top]

@[simp]
theorem satisfies_or (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ ψ : MultiModal.Formula A P) :
    M.Satisfies x (.or φ ψ) ↔ M.Satisfies x φ ∨ M.Satisfies x ψ := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_or]
  rfl

@[simp]
theorem satisfies_imp (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ ψ : MultiModal.Formula A P) :
    M.Satisfies x (.imp φ ψ) ↔ (M.Satisfies x φ → M.Satisfies x ψ) := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_imp]
  rfl

@[simp]
theorem satisfies_iff (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (φ ψ : MultiModal.Formula A P) :
    M.Satisfies x (.iff φ ψ) ↔ (M.Satisfies x φ ↔ M.Satisfies x ψ) := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_iff]
  rfl

@[simp]
theorem satisfies_dia (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) (a : A)
    (φ : MultiModal.Formula A P) :
    M.Satisfies x (.dia a φ) ↔ ∃ y : M.frame.World, (x, y) ∈ M.frame.rel a ∧ M.Satisfies y φ := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_dia]
  rfl

@[simp]
theorem satisfies_conjList (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (l : List (MultiModal.Formula A P)) :
    M.Satisfies x (.conjList l) ↔ ∀ φ ∈ l, M.Satisfies x φ := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_conjList]
  rfl

@[simp]
theorem satisfies_disjList (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (l : List (MultiModal.Formula A P)) :
    M.Satisfies x (.disjList l) ↔ ∃ φ ∈ l, M.Satisfies x φ := by
  rw [satisfies_def, MultiModal.Formula.kripkeSatisfies_disjList]
  rfl

/-- In a partial epistemic model `M`, `deadFormula a` holds at world `x` iff
`a ∈ M.frame.dead x`. -/
@[simp]
theorem satisfies_deadFormula (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (a : A) :
    M.Satisfies x (deadFormula a) ↔ a ∈ M.frame.dead x :=
  M.frame.kripkeSatisfies_deadFormula_iff M.valuation x a

/-- In a partial epistemic model `M`, `aliveFormula a` holds at world `x` iff `a ∈ M.frame.alive x`
(equivalently `(x, x) ∈ M.frame.rel a`). -/
@[simp]
theorem satisfies_aliveFormula (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World)
    (a : A) :
    M.Satisfies x (aliveFormula a) ↔ a ∈ M.frame.alive x :=
  M.frame.kripkeSatisfies_aliveFormula_iff M.valuation x a

end PartialEpistemicModel

namespace SimplicialModel

variable {A : Type u} {P : Type w}

/-- Satisfaction `C, X ⊨ φ` of an epistemic formula `φ` at a facet `X` of a simplicial model `C`:
`K_a φ` quantifies over facets `Y` sharing an `a`-coloured vertex with `X`. -/
def Satisfies (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) :
    MultiModal.Formula A P → Prop
  | .bot => False
  | .var p => p ∈ C.label X
  | .neg φ => ¬ Satisfies C X φ
  | .and φ ψ => Satisfies C X φ ∧ Satisfies C X ψ
  | .box a φ => ∀ Y : C.complex.Facet,
      (∃ x : C.complex.Vertex, x ∈ X.1 ∧ x ∈ Y.1 ∧ C.complex.color x = a) →
        Satisfies C Y φ

@[simp]
theorem satisfies_bot (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) :
    C.Satisfies X .bot ↔ False := Iff.rfl

@[simp]
theorem satisfies_var (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (p : P) :
    C.Satisfies X (.var p) ↔ p ∈ C.label X := Iff.rfl

@[simp]
theorem satisfies_neg (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (φ : MultiModal.Formula A P) :
    C.Satisfies X (.neg φ) ↔ ¬ C.Satisfies X φ := Iff.rfl

@[simp]
theorem satisfies_and (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (φ ψ : MultiModal.Formula A P) :
    C.Satisfies X (.and φ ψ) ↔ C.Satisfies X φ ∧ C.Satisfies X ψ := Iff.rfl

@[simp]
theorem satisfies_box (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (a : A)
    (φ : MultiModal.Formula A P) :
    C.Satisfies X (.box a φ) ↔ ∀ Y : C.complex.Facet,
      (∃ x : C.complex.Vertex, x ∈ X.1 ∧ x ∈ Y.1 ∧ C.complex.color x = a) →
        C.Satisfies Y φ := Iff.rfl

@[simp]
theorem satisfies_top (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) :
    C.Satisfies X .top ↔ True := by
  simp [MultiModal.Formula.top_def]

@[simp]
theorem satisfies_or (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (φ ψ : MultiModal.Formula A P) :
    C.Satisfies X (.or φ ψ) ↔ C.Satisfies X φ ∨ C.Satisfies X ψ := by
  rw [MultiModal.Formula.or_def]
  simp [or_iff_not_imp_left]

@[simp]
theorem satisfies_imp (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (φ ψ : MultiModal.Formula A P) :
    C.Satisfies X (.imp φ ψ) ↔ (C.Satisfies X φ → C.Satisfies X ψ) := by
  rw [MultiModal.Formula.imp_def]
  simp

@[simp]
theorem satisfies_iff (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (φ ψ : MultiModal.Formula A P) :
    C.Satisfies X (.iff φ ψ) ↔ (C.Satisfies X φ ↔ C.Satisfies X ψ) := by
  rw [MultiModal.Formula.iff_def]
  simp [iff_iff_implies_and_implies]

@[simp]
theorem satisfies_dia (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (a : A)
    (φ : MultiModal.Formula A P) :
    C.Satisfies X (.dia a φ) ↔ ∃ Y : C.complex.Facet,
      (∃ x : C.complex.Vertex, x ∈ X.1 ∧ x ∈ Y.1 ∧ C.complex.color x = a) ∧
        C.Satisfies Y φ := by
  rw [MultiModal.Formula.dia_def]
  simp only [satisfies_neg, satisfies_box, Classical.not_forall, not_not, exists_prop]

@[simp]
theorem satisfies_conjList (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (l : List (MultiModal.Formula A P)) :
    C.Satisfies X (.conjList l) ↔ ∀ φ ∈ l, C.Satisfies X φ := by
  induction l with
  | nil => simp [MultiModal.Formula.conjList_nil]
  | cons ψ tl ih => simp [MultiModal.Formula.conjList_cons, ih]

@[simp]
theorem satisfies_disjList (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (l : List (MultiModal.Formula A P)) :
    C.Satisfies X (.disjList l) ↔ ∃ φ ∈ l, C.Satisfies X φ := by
  induction l with
  | nil => simp [MultiModal.Formula.disjList_nil]
  | cons ψ tl ih => simp [MultiModal.Formula.disjList_cons, ih]

/-- In a simplicial model `C`, `deadFormula a` holds at facet `X` iff
`a ∉ facetColorSet C.complex X`. -/
@[simp]
theorem satisfies_deadFormula_iff (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (a : A) :
    C.Satisfies X (deadFormula a) ↔ a ∉ facetColorSet C.complex X := by
  rw [deadFormula_def, satisfies_box, mem_facetColorSet_iff]
  simp only [satisfies_bot, imp_false]
  exact ⟨fun h ⟨x, hx, hcol⟩ ↦ h X ⟨x, hx, hx, hcol⟩,
    fun h Y ⟨x, hxX, _, hcol⟩ ↦ h ⟨x, hxX, hcol⟩⟩

/-- In a simplicial model `C`, `aliveFormula a` holds at facet `X` iff
`a ∈ facetColorSet C.complex X`. -/
@[simp]
theorem satisfies_aliveFormula_iff (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet)
    (a : A) :
    C.Satisfies X (aliveFormula a) ↔ a ∈ facetColorSet C.complex X := by
  rw [aliveFormula_def, satisfies_neg, satisfies_deadFormula_iff, not_not]

end SimplicialModel

/-! ### Guarded Positive Epistemic Formulas and Knowledge Gain -/

section KnowledgeGain

variable {A : Type u} {P : Type w}

/-- The fragment $\mathcal{L}_{\mathrm{Prop}}(B)$ of propositional formulas whose atomic
propositions belong to `atSet agentOf B`. -/
inductive IsPropFormulaOn (agentOf : P → A) (B : Set A) :
    MultiModal.Formula A P → Prop where
  | bot : IsPropFormulaOn agentOf B .bot
  | var {p : P} (hp : p ∈ atSet agentOf B) : IsPropFormulaOn agentOf B (.var p)
  | neg {φ : MultiModal.Formula A P} :
      IsPropFormulaOn agentOf B φ → IsPropFormulaOn agentOf B (.neg φ)
  | and {φ ψ : MultiModal.Formula A P} :
      IsPropFormulaOn agentOf B φ → IsPropFormulaOn agentOf B ψ →
        IsPropFormulaOn agentOf B (.and φ ψ)

namespace IsPropFormulaOn

/-- Monotonicity of `IsPropFormulaOn` in the agent set `B`. -/
theorem mono {agentOf : P → A} {B₁ B₂ : Set A} (hB : B₁ ⊆ B₂)
    {φ : MultiModal.Formula A P} (hφ : IsPropFormulaOn agentOf B₁ φ) :
    IsPropFormulaOn agentOf B₂ φ := by
  induction hφ with
  | bot => exact .bot
  | var hp => exact .var (atSet_mono hB hp)
  | neg _ ih => exact .neg ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

theorem top {agentOf : P → A} {B : Set A} :
    IsPropFormulaOn agentOf B (.top : MultiModal.Formula A P) := by
  rw [MultiModal.Formula.top_def]
  exact .neg .bot

theorem or {agentOf : P → A} {B : Set A} {φ ψ : MultiModal.Formula A P}
    (hφ : IsPropFormulaOn agentOf B φ) (hψ : IsPropFormulaOn agentOf B ψ) :
    IsPropFormulaOn agentOf B (φ.or ψ) := by
  rw [MultiModal.Formula.or_def]
  exact .neg (.and (.neg hφ) (.neg hψ))

theorem imp {agentOf : P → A} {B : Set A} {φ ψ : MultiModal.Formula A P}
    (hφ : IsPropFormulaOn agentOf B φ) (hψ : IsPropFormulaOn agentOf B ψ) :
    IsPropFormulaOn agentOf B (φ.imp ψ) := by
  rw [MultiModal.Formula.imp_def]
  exact .neg (.and hφ (.neg hψ))

theorem iff {agentOf : P → A} {B : Set A} {φ ψ : MultiModal.Formula A P}
    (hφ : IsPropFormulaOn agentOf B φ) (hψ : IsPropFormulaOn agentOf B ψ) :
    IsPropFormulaOn agentOf B (φ.iff ψ) := by
  rw [MultiModal.Formula.iff_def]
  exact .and (hφ.imp hψ) (hψ.imp hφ)

end IsPropFormulaOn

/-- A propositional formula restricted to `B` has the same truth value on any two facets whose
labels agree on `atSet agentOf B`. -/
theorem SimplicialModel.satisfies_iff_of_isPropFormulaOn
    {agentOf : P → A} {B : Set A}
    {C : SimplicialModel.{u, v, w} A P} {X : C.complex.Facet}
    {D : SimplicialModel.{u, v, w} A P} {Y : D.complex.Facet}
    (hlbl : C.label X ∩ atSet agentOf B = D.label Y ∩ atSet agentOf B)
    {ψ : MultiModal.Formula A P} (hψ : IsPropFormulaOn agentOf B ψ) :
    C.Satisfies X ψ ↔ D.Satisfies Y ψ := by
  induction hψ with
  | bot => rfl
  | @var p hp =>
      simp only [SimplicialModel.satisfies_var]
      have heq := Set.ext_iff.mp hlbl p
      simp only [Set.mem_inter_iff] at heq
      exact ⟨fun hX ↦ (heq.mp ⟨hX, hp⟩).1, fun hY ↦ (heq.mpr ⟨hY, hp⟩).1⟩
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

/-- Conjunction $\mathsf{alive}(B) := \bigwedge_{a \in B} \mathsf{alive}(a)$ asserting that every
agent in `B : Finset A` is alive. -/
noncomputable def aliveSetFormula (B : Finset A) : MultiModal.Formula A P :=
  MultiModal.Formula.conjList (B.toList.map aliveFormula)

lemma aliveSetFormula_def (B : Finset A) :
    (aliveSetFormula B : MultiModal.Formula A P) =
      MultiModal.Formula.conjList (B.toList.map aliveFormula) := (rfl)

/-- On a simplicial model, `aliveSetFormula B` holds at facet `X` iff every `a ∈ B` appears in
`facetColorSet C.complex X`. -/
@[simp]
theorem SimplicialModel.satisfies_aliveSetFormula_iff
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (B : Finset A) :
    C.Satisfies X (aliveSetFormula B) ↔ ∀ a ∈ B, a ∈ facetColorSet C.complex X := by
  rw [aliveSetFormula_def, SimplicialModel.satisfies_conjList]
  simp

/-- On a partial epistemic model, `aliveSetFormula B` holds at world `x` iff every `a ∈ B` is
alive in `x`. -/
@[simp]
theorem PartialEpistemicModel.satisfies_aliveSetFormula_iff
    (M : PartialEpistemicModel.{u, v, w} A P) (x : M.frame.World) (B : Finset A) :
    M.Satisfies x (aliveSetFormula B) ↔ ∀ a ∈ B, a ∈ M.frame.alive x := by
  rw [aliveSetFormula_def, PartialEpistemicModel.satisfies_conjList]
  simp

/-- The fragment $\mathcal{L}^+_{K,\mathrm{alive}}$ of guarded positive epistemic formulas:
implications `aliveSetFormula B → ψ` for `ψ` propositional on `B`, closed under conjunction,
disjunction, and knowledge modalities `K_a`. -/
inductive IsGuardedPosFormula (agentOf : P → A) : MultiModal.Formula A P → Prop where
  | guarded (B : Finset A) {ψ : MultiModal.Formula A P}
      (hψ : IsPropFormulaOn agentOf (↑B) ψ) :
      IsGuardedPosFormula agentOf ((aliveSetFormula B).imp ψ)
  | and {φ₁ φ₂ : MultiModal.Formula A P} :
      IsGuardedPosFormula agentOf φ₁ → IsGuardedPosFormula agentOf φ₂ →
        IsGuardedPosFormula agentOf (φ₁.and φ₂)
  | or {φ₁ φ₂ : MultiModal.Formula A P} :
      IsGuardedPosFormula agentOf φ₁ → IsGuardedPosFormula agentOf φ₂ →
        IsGuardedPosFormula agentOf (φ₁.or φ₂)
  | box (a : A) {φ : MultiModal.Formula A P} :
      IsGuardedPosFormula agentOf φ → IsGuardedPosFormula agentOf (.box a φ)

/-- Knowledge Gain: along any morphism of pointed simplicial models `f : (C, X) → (D, Y)` over a
finite agent type `A` (without any locality assumption), every guarded positive epistemic formula
satisfied at `(D, Y)` is already satisfied at `(C, X)`. -/
theorem knowledge_gain [Finite A] {agentOf : P → A}
    {C D : SimplicialModel.{u, v, w} A P}
    {X : C.complex.Facet} {Y : D.complex.Facet}
    (f : SimplicialModel.PointedHom agentOf C X D Y)
    {φ : MultiModal.Formula A P} (hφ : IsGuardedPosFormula agentOf φ)
    (hDY : D.Satisfies Y φ) :
    C.Satisfies X φ := by
  induction hφ generalizing X Y with
  | @guarded B ψ hψ =>
      rw [SimplicialModel.satisfies_imp, SimplicialModel.satisfies_aliveSetFormula_iff] at hDY ⊢
      intro hBX
      have hsub_XY : facetColorSet C.complex X ⊆ facetColorSet D.complex Y :=
        facetColorSet_subset_of_forall_mem f.hom.map f.map_point
      have hBY : ∀ a ∈ B, a ∈ facetColorSet D.complex Y := fun a ha ↦ hsub_XY (hBX a ha)
      have hDY_ψ : D.Satisfies Y ψ := hDY hBY
      have hB_sub_X : (↑B : Set A) ⊆ facetColorSet C.complex X := fun a ha ↦ hBX a ha
      have hlbl : C.label X ∩ atSet agentOf (↑B) = D.label Y ∩ atSet agentOf (↑B) :=
        inter_atSet_eq_of_subset hB_sub_X (f.hom.label_inter X Y f.map_point).symm
      exact (SimplicialModel.satisfies_iff_of_isPropFormulaOn hlbl hψ).mpr hDY_ψ
  | and _ _ ih₁ ih₂ =>
      rw [SimplicialModel.satisfies_and] at hDY ⊢
      exact ⟨ih₁ f hDY.1, ih₂ f hDY.2⟩
  | or _ _ ih₁ ih₂ =>
      rw [SimplicialModel.satisfies_or] at hDY ⊢
      exact hDY.imp (ih₁ f) (ih₂ f)
  | box a _ ih =>
      rw [SimplicialModel.satisfies_box] at hDY ⊢
      rintro X' ⟨x, hxX, hxX', hcol⟩
      obtain ⟨Y', hX'Y'⟩ := SimplicialModel.exists_facet_map_subset f.hom.map X'
      have hfxY : f.hom.map.toFun x ∈ Y.1 := f.map_point x hxX
      have hfxY' : f.hom.map.toFun x ∈ Y'.1 := hX'Y' x hxX'
      have hfxcol : D.complex.color (f.hom.map.toFun x) = a :=
        (ChromaticSimplicialMap.hom_color_apply f.hom.map x).trans hcol
      exact ih ⟨f.hom, hX'Y'⟩ (hDY Y' ⟨f.hom.map.toFun x, hfxY, hfxY', hfxcol⟩)

/-- Logical-obstruction principle: if a guarded positive epistemic formula `φ` holds at every
facet of `D` and fails at some facet of `C`, then no morphism of simplicial models `C → D`
exists. -/
theorem isEmpty_simplicialModelHom_of_logical_obstruction [Finite A] {agentOf : P → A}
    {C D : SimplicialModel.{u, v, w} A P}
    {φ : MultiModal.Formula A P} (hφ : IsGuardedPosFormula agentOf φ)
    (hD : ∀ Y : D.complex.Facet, D.Satisfies Y φ)
    (hC : ∃ X : C.complex.Facet, ¬ C.Satisfies X φ) :
    IsEmpty (SimplicialModel.Hom agentOf C D) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨X, hnotX⟩ := hC
  obtain ⟨Y, hXY⟩ := SimplicialModel.exists_facet_map_subset f.map X
  exact hnotX (knowledge_gain ⟨f, hXY⟩ hφ (hD Y))

end KnowledgeGain

end Papers.arxiv_2108_10293
