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

public import Papers.arxiv_2108_10293.FrameEquivalence
public import Papers.arxiv_2108_10293.KB4Logic
public import Papers.arxiv_2108_10293.ModelEquivalence
public import Papers.arxiv_2108_10293.Models

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Non-Vacuity Witnesses

Formalizations of the running examples from Goubault, Ledent, and Rajsbaum (`arXiv:2108.10293v3`):
pure duality (`ex:basicDuality`), proper vs. improper partial epistemic frames (`ex:proper`),
saturated morphisms (`ex:morphisms`), the synchronous crash-failure broadcast protocol
(`ex:simpmodel0`, `ex:frame`, `ex:simpmodel`, `fig:broadcast`, `fig:frame`), its modal and
alive/dead evaluations (`ex:semantics`, `ex:alive`), and joint non-vacuity witnesses under
standard Lean axioms.

## Main declarations

- `Agent3`, `Val3`, `BroadcastAtom`, `inputFormula`: 3-agent carrier and input atoms.
- `basicDualityFrame`, `basicDualityComplex`, `basicDualityIso`: pure duality (`ex:basicDuality`).
- `properLeftFrame`, `improperRightFrame`: proper vs. improper frames (`ex:proper`).
- `morphDomComplex`, `morphCodComplex`, `morphMapG`: multi-valued $\kappa$-image (`ex:morphisms`).
- `broadcastComplex`, `broadcastFrame`, `broadcastModel`, `broadcastLocalModel`,
  `broadcastKripkeModel`, `broadcastProperPEModel`: synchronous broadcast protocol and models.
- `kb4_proper_completeness_and_independence_nonvacuous`: combined non-vacuity witness for
  $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ completeness and independence.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{ex:basicDuality}`,
  `\label{ex:simpmodel0}`, `\label{fig:broadcast}`, `\label{ex:proper}`, `\label{ex:frame}`,
  `\label{fig:frame}`, `\label{ex:morphisms}`, `\label{ex:simpmodel}`, `\label{ex:semantics}`,
  `\label{ex:alive}`, `arXiv:2108.10293v3`), plus `figures/synchronous-broadcast.tikz` and
  `figures/synchronous-broadcast-kripke.tikz`. In `\label{ex:alive}` (line 1103), the prose
  referring to $w_3$ and $w_5$ as indistinguishable from "$w_3$" instead of $w_4$ is a typo; the
  formal claim holds as stated.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory
open MultiModal (Formula)

universe u v

/-! ### Three-Agent Carrier and Broadcast Input Atoms -/

section Carriers

/-- Three-agent carrier $A = \{a, b, c\}$ used across the paper's running examples. -/
inductive Agent3 : Type where | a | b | c deriving DecidableEq, Repr

instance instFintypeAgent3 : Fintype Agent3 := ⟨{.a, .b, .c}, fun x ↦ by cases x <;> simp⟩
instance instNonemptyAgent3 : Nonempty Agent3 := ⟨.a⟩
instance instNontrivialAgent3 : Nontrivial Agent3 := ⟨⟨.a, .b, by decide⟩⟩
@[simp] theorem card_agent3 : Fintype.card Agent3 = 3 := rfl

/-- Three input values $\{1, 2, 3\}$ for the synchronous broadcast example. -/
inductive Val3 : Type where | v1 | v2 | v3 deriving DecidableEq, Repr

instance instFintypeVal3 : Fintype Val3 := ⟨{.v1, .v2, .v3}, fun x ↦ by cases x <;> simp⟩
instance instNonemptyVal3 : Nonempty Val3 := ⟨.v1⟩
@[simp] theorem card_val3 : Fintype.card Val3 = 3 := rfl

/-- Atomic propositions $\mathsf{input}_a^x$ indexed by `(ag, x) : Agent3 × Val3`. -/
abbrev BroadcastAtom : Type := Agent3 × Val3

/-- The atomic epistemic formula $\mathsf{input}_a^x$ asserting agent `ag` started with `v`. -/
@[expose] def inputFormula (ag : Agent3) (v : Val3) : Formula Agent3 BroadcastAtom := .var (ag, v)

lemma inputFormula_def (ag : Agent3) (v : Val3) : inputFormula ag v = .var (ag, v) := (rfl)

end Carriers

private def properPEFrameHomOfEquiv {A : Type u}
    {M N : PartialEpistemicFrame.ProperPEFrame.{u, v} A} (e : M.obj.World ≃ N.obj.World)
    (hrel : ∀ (ag : A) (u v : M.obj.World),
      (u, v) ∈ M.obj.rel ag ↔ (e u, e v) ∈ N.obj.rel ag) : M.obj ⟶ N.obj where
  toFun u := {e u}
  map_rel' ag u v huv _ _ hu' hv' := by
    rw [Set.mem_singleton_iff] at hu' hv'; subst hu' hv'; exact (hrel ag u v).mp huv
  saturated' u := ⟨e u, Set.mem_singleton _, by
    have halive : M.obj.alive u = N.obj.alive (e u) := by
      ext ag'; exact M.obj.mem_alive_iff.trans ((hrel ag' u u).trans N.obj.mem_alive_iff.symm)
    rw [halive, N.obj.sat_alive_eq_singleton N.property (e u)]⟩

private def properPEFrameIsoOfEquiv {A : Type u}
    {M N : PartialEpistemicFrame.ProperPEFrame.{u, v} A} (e : M.obj.World ≃ N.obj.World)
    (hrel : ∀ (ag : A) (u v : M.obj.World),
      (u, v) ∈ M.obj.rel ag ↔ (e u, e v) ∈ N.obj.rel ag) : M ≅ N :=
  let f := properPEFrameHomOfEquiv e hrel
  let g := properPEFrameHomOfEquiv e.symm fun ag u' v' ↦ by
    simpa [e.apply_symm_apply] using (hrel ag (e.symm u') (e.symm v')).symm
  ObjectProperty.isoMk (PartialEpistemicFrame.properPEFrameProperty.{u, v} A)
    { hom := f, inv := g
      hom_inv_id := PartialEpistemicFrame.hom_ext (funext fun u ↦ Set.ext fun w' ↦ by
        simpa [PartialEpistemicFrame.hom_id_toFun] using congrArg (w' ∈ ·)
          (PartialEpistemicFrame.hom_comp_toFun_eq_sat f g (Set.mem_singleton (e u))
            (Set.mem_singleton_iff.mpr (e.symm_apply_apply u).symm)))
      inv_hom_id := PartialEpistemicFrame.hom_ext (funext fun u' ↦ Set.ext fun w' ↦ by
        simpa [PartialEpistemicFrame.hom_id_toFun] using congrArg (w' ∈ ·)
          (PartialEpistemicFrame.hom_comp_toFun_eq_sat g f (Set.mem_singleton (e.symm u'))
            (Set.mem_singleton_iff.mpr (e.apply_symm_apply u').symm))) }

private noncomputable def facetEquivOfFin {A : Type u} {C : ChromaticSimplicialComplex.{u, v} A}
    {n : ℕ} (f : Fin n → Finset C.Vertex) (hf : ∀ i : Fin n, Maximal (· ∈ C.complex) (f i))
    (hsub : ∀ i j : Fin n, f i ⊆ f j → i = j)
    (hcov : ∀ X : C.Facet, ∃ i : Fin n, X.1 ⊆ f i) : Fin n ≃ C.Facet where
  toFun i := ⟨f i, hf i⟩; invFun X := Classical.choose (hcov X)
  left_inv i := (hsub i _ (Classical.choose_spec (hcov ⟨f i, hf i⟩))).symm
  right_inv X := ChromaticSimplicialComplex.Facet.ext
    (X.eq_of_subset (hf (Classical.choose (hcov X))).prop (Classical.choose_spec (hcov X)))

/-! ### Example 5 (`\label{ex:basicDuality}`): Pure Chromatic Duality -/

section BasicDuality

/-- Boolean adjacency predicate for the 3-world epistemic frame of `\label{ex:basicDuality}`. -/
@[expose] def basicDualityRelB (ag : Agent3) (u v : Fin 3) : Bool :=
  match ag with
  | .a | .b => (u == v) || (u == 0 && v == 1) || (u == 1 && v == 0)
  | .c => (u == v) || (u == 1 && v == 2) || (u == 2 && v == 1)

/-- The 3-world proper epistemic frame of Example 5 (`\label{ex:basicDuality}`). -/
@[expose] def basicDualityFrame : ProperEFrame.{0, 0} Agent3 where
  obj := { World := Fin 3, rel := fun ag ↦ { p | basicDualityRelB ag p.1 p.2 = true } }
  property := by
    change KripkeFrame.IsProperEpistemic _
    rw [KripkeFrame.isProperEpistemic_def, KripkeFrame.isEpistemic_def]
    have h : (∀ (ag' : Agent3) (x y z : Fin 3), basicDualityRelB ag' x x = true ∧
        (basicDualityRelB ag' x y = true → basicDualityRelB ag' y x = true) ∧
        (basicDualityRelB ag' x y = true → basicDualityRelB ag' y z = true →
          basicDualityRelB ag' x z = true)) ∧
        (∀ x y : Fin 3, x ≠ y → ∃ ag' : Agent3, ¬ basicDualityRelB ag' x y = true) := by decide
    exact ⟨fun ag ↦ ⟨fun x ↦ (h.1 ag x 0 0).1, fun hxy ↦ (h.1 ag _ _ 0).2.1 hxy,
      fun hxy hyz ↦ (h.1 ag _ _ _).2.2 hxy hyz⟩, h.2⟩

/-- The three facets `{0,1,2}`, `{1,2,3}`, `{3,4,5}` of `basicDualityComplexObj`. -/
@[expose] def basicDualityFacetSet : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2} | 1 => {1, 2, 3} | 2 => {3, 4, 5}

/-- Vertex colouring `c, a, b, c, a, b` on `Fin 6` for `basicDualityComplexObj`. -/
@[expose] def basicDualityColor : Fin 6 → Agent3
  | 0 => .c | 1 => .a | 2 => .b | 3 => .c | 4 => .a | 5 => .b

theorem basicDualityFacetSet_subset_eq :
    ∀ i j : Fin 3, basicDualityFacetSet i ⊆ basicDualityFacetSet j → i = j := by decide

/-- Underlying chromatic simplicial complex of Example 5 (`\label{ex:basicDuality}`). -/
@[expose] def basicDualityComplexObj : ChromaticSimplicialComplex.{0, 0} Agent3 where
  Vertex := Fin 6
  complex :=
    { faces := { σ : Finset (Fin 6) | σ.Nonempty ∧ ∃ i : Fin 3, σ ⊆ basicDualityFacetSet i }
      isRelLowerSet_faces := fun {_} ⟨hne, i, hsub⟩ ↦
        ⟨hne, fun _ hτσ hτne ↦ ⟨hτne, i, hτσ.trans hsub⟩⟩
      singleton_mem := fun v ↦
        let ⟨j, hj⟩ := (by decide : ∀ u : Fin 6, ∃ j : Fin 3, u ∈ basicDualityFacetSet j) v
        ⟨Finset.singleton_nonempty v, j, Finset.singleton_subset_iff.mpr hj⟩ }
  color := basicDualityColor
  color_injOn := fun {_} ⟨_, i, hsub⟩ _ hu₁ _ hu₂ hcol ↦
    (by decide : ∀ (j : Fin 3) (u₁ u₂ : Fin 6), u₁ ∈ basicDualityFacetSet j →
      u₂ ∈ basicDualityFacetSet j → basicDualityColor u₁ = basicDualityColor u₂ → u₁ = u₂)
      i _ _ (hsub hu₁) (hsub hu₂) hcol

theorem basicDualityFacet_maximal (i : Fin 3) :
    Maximal (· ∈ basicDualityComplexObj.complex) (basicDualityFacetSet i) :=
  ⟨⟨(by decide : ∀ j : Fin 3, (basicDualityFacetSet j).Nonempty) i, i, Finset.Subset.rfl⟩,
    fun _ ⟨_, j, hYj⟩ hij ↦ basicDualityFacetSet_subset_eq i j (hij.trans hYj) ▸ hYj⟩

/-- The three facets `{0,1,2}`, `{1,2,3}`, `{3,4,5}` of `basicDualityComplexObj`. -/
@[expose] def basicDualityFacet (i : Fin 3) : basicDualityComplexObj.Facet :=
  ⟨basicDualityFacetSet i, basicDualityFacet_maximal i⟩

/-- Bijection between `Fin 3` and the facets of `basicDualityComplexObj`. -/
noncomputable def basicDualityFacetEquiv : Fin 3 ≃ basicDualityComplexObj.Facet :=
  facetEquivOfFin basicDualityFacetSet basicDualityFacet_maximal
    basicDualityFacetSet_subset_eq (fun X ↦ X.mem.2)

private theorem basicDualityFacet_eq_of_mem (X : basicDualityComplexObj.Facet) :
    ∃ i : Fin 3, X = basicDualityFacet i :=
  let ⟨_, i, hXi⟩ := X.mem
  ⟨i, ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset (basicDualityFacet i).mem hXi).symm⟩

/-- Purity (full 2-dimensionality over `Agent3`) of `basicDualityComplexObj`. -/
theorem basicDualityComplex_isPure : IsPureChromatic Agent3 basicDualityComplexObj := by
  rw [isPureChromatic_iff_forall_facet_color]; intro X ag
  obtain ⟨i, rfl⟩ := basicDualityFacet_eq_of_mem X
  exact (by decide : ∀ (j : Fin 3) (ag' : Agent3),
    ∃ v ∈ basicDualityFacetSet j, basicDualityColor v = ag') i ag

/-- Pure chromatic simplicial complex of Example 5 (`\label{ex:basicDuality}`). -/
@[expose] def basicDualityComplex : PureSimCpx.{0, 0} Agent3 :=
  ⟨basicDualityComplexObj, basicDualityComplex_isPure⟩

/-- Explicit isomorphism between $\kappa(\mathcal{C})$ and the proper partial epistemic frame
underlying `basicDualityFrame` (`\label{ex:basicDuality}`). -/
noncomputable def basicDualityIso :
    kappaProperObj basicDualityComplex.obj ≅
      PartialEpistemicFrame.ofProperEFrame basicDualityFrame :=
  properPEFrameIsoOfEquiv basicDualityFacetEquiv.symm fun ag X Y ↦ by
    obtain ⟨i, rfl⟩ := basicDualityFacet_eq_of_mem X
    obtain ⟨j, rfl⟩ := basicDualityFacet_eq_of_mem Y
    have hs (k : Fin 3) : basicDualityFacetEquiv.symm (basicDualityFacet k) = k :=
      basicDualityFacetEquiv.symm_apply_apply k
    change (basicDualityFacet i, basicDualityFacet j) ∈
        (kappaObj basicDualityComplexObj).rel ag ↔
      basicDualityRelB ag (basicDualityFacetEquiv.symm (basicDualityFacet i))
        (basicDualityFacetEquiv.symm (basicDualityFacet j)) = true
    rw [mem_kappaObj_rel_iff, hs i, hs j]
    change (∃ x : Fin 6, x ∈ basicDualityFacetSet i ∧ x ∈ basicDualityFacetSet j ∧
        basicDualityColor x = ag) ↔ basicDualityRelB ag i j = true
    exact (by decide : ∀ (ag' : Agent3) (u v : Fin 3),
      (∃ x : Fin 6, x ∈ basicDualityFacetSet u ∧ x ∈ basicDualityFacetSet v ∧
        basicDualityColor x = ag') ↔ basicDualityRelB ag' u v = true) ag i j

theorem nonempty_basicDualityIso :
    Nonempty (kappaProperObj basicDualityComplex.obj ≅
      PartialEpistemicFrame.ofProperEFrame basicDualityFrame) := ⟨basicDualityIso⟩

end BasicDuality

/-! ### Example 9 (`\label{ex:proper}`): Proper vs. Improper Partial Epistemic Frames -/

section ProperExample

/-- Left 2-world partial epistemic frame of `\label{ex:proper}` (`false` = $w_1$, `true` = $w_2$),
which is proper. -/
@[expose] def properLeftFrame : PartialEpistemicFrame.{0, 0} Agent3 where
  World := Bool
  rel | .a => Set.univ | .b => {(false, false)} | .c => {(true, true)}
  isSymm_rel | .a => ⟨fun _ _ _ ↦ trivial⟩ | .b | .c => ⟨by rintro _ _ ⟨rfl, rfl⟩; rfl⟩
  isTrans_rel
    | .a => ⟨fun _ _ _ _ _ ↦ trivial⟩ | .b | .c => ⟨by rintro _ _ _ ⟨rfl, _⟩ h; exact h⟩

theorem properLeftFrame_isProper : properLeftFrame.IsProper := by
  rw [PartialEpistemicFrame.isProper_def]; intro w _; cases w
  · exact ⟨.b, properLeftFrame.mem_alive_iff.mpr rfl, fun hne h ↦ hne (by cases h; rfl)⟩
  · exact ⟨.c, properLeftFrame.mem_alive_iff.mpr rfl, fun hne h ↦ hne (by cases h; rfl)⟩

/-- Right 2-world partial epistemic frame of `\label{ex:proper}` (`false` = $w'_1$,
`true` = $w'_2$), which is not proper. -/
@[expose] def improperRightFrame : PartialEpistemicFrame.{0, 0} Agent3 where
  World := Bool
  rel | .a | .b => Set.univ | .c => {(false, false)}
  isSymm_rel | .a | .b => ⟨fun _ _ _ ↦ trivial⟩ | .c => ⟨by rintro _ _ ⟨rfl, rfl⟩; rfl⟩
  isTrans_rel
    | .a | .b => ⟨fun _ _ _ _ _ ↦ trivial⟩ | .c => ⟨by rintro _ _ _ ⟨rfl, _⟩ h; exact h⟩

theorem improperRightFrame_not_isProper : ¬ improperRightFrame.IsProper := by
  rw [PartialEpistemicFrame.isProper_def]; intro h; obtain ⟨ag, halive, hdist⟩ := h true false
  cases ag with
  | a | b => exact hdist Bool.false_ne_true.symm trivial
  | c => exact Bool.false_ne_true.symm (congrArg Prod.fst
      (improperRightFrame.mem_alive_iff.mp halive))

end ProperExample

/-! ### Example 11 (`\label{ex:morphisms}`): Multi-Valued Morphisms under $\kappa$ -/

section MorphismsExample

/-- Edge chromatic simplicial complex $w_0 = \{0, 1\}$ with colours $a, b$
(`\label{ex:morphisms}`). -/
@[expose] def morphDomComplex : ChromaticSimplicialComplex.{0, 0} Agent3 where
  Vertex := Fin 2
  complex := (⊤ : AbstractSimplicialComplex (Fin 2))
  color i := if i = 0 then .a else .b
  color_injOn _ _ u _ v _ hcol := by fin_cases u <;> fin_cases v <;> first | rfl | cases hcol

/-- Vertex colouring `c, a, b, c` on `Fin 4` for `morphCodComplex`. -/
@[expose] def morphCodColor : Fin 4 → Agent3 | 0 => .c | 1 => .a | 2 => .b | 3 => .c

/-- Two-triangle chromatic simplicial complex with facets $w'_1 = \{0,1,2\}$ and
$w'_2 = \{1,2,3\}$ (`\label{ex:morphisms}`). -/
@[expose] def morphCodComplex : ChromaticSimplicialComplex.{0, 0} Agent3 where
  Vertex := Fin 4
  complex :=
    { faces := { σ : Finset (Fin 4) |
        σ.Nonempty ∧ (σ ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ σ ⊆ ({1, 2, 3} : Finset (Fin 4))) }
      isRelLowerSet_faces := fun {_} hσ ↦
        ⟨hσ.1, fun {_} hτσ hne ↦ ⟨hne, hσ.2.imp hτσ.trans hτσ.trans⟩⟩
      singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, (by decide : ∀ u : Fin 4,
        ({u} : Finset (Fin 4)) ⊆ {0, 1, 2} ∨ ({u} : Finset (Fin 4)) ⊆ {1, 2, 3}) v⟩ }
  color := morphCodColor
  color_injOn := fun {_} hσ _ hu _ hv hcol ↦
    have hdec : ∀ (s : Bool) (u v : Fin 4),
        u ∈ (if s then ({0, 1, 2} : Finset (Fin 4)) else {1, 2, 3}) →
        v ∈ (if s then ({0, 1, 2} : Finset (Fin 4)) else {1, 2, 3}) →
        morphCodColor u = morphCodColor v → u = v := by decide
    hσ.2.elim (fun h ↦ hdec true _ _ (h hu) (h hv) hcol)
      (fun h ↦ hdec false _ _ (h hu) (h hv) hcol)

/-- Colour-preserving simplicial map `g : morphDomComplex ⟶ morphCodComplex` (`0 ↦ 1, 1 ↦ 2`). -/
def morphMapG : morphDomComplex ⟶ morphCodComplex where
  toFun (i : Fin 2) : Fin 4 := if i = 0 then 1 else 2
  map_simplex' (σ : Finset (Fin 2)) hσ := by
    let f : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
    refine ⟨(σ.image f : Finset (Fin 4)),
      ⟨(hσ.image f : (σ.image f : Finset (Fin 4)).Nonempty), Or.inl fun z hz ↦ ?_⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; fin_cases i <;> decide
    · change ((σ.image f : Finset (Fin 4)) : Set (Fin 4)) = f '' (σ : Set (Fin 2))
      exact Finset.coe_image
  color_comp' (i : Fin 2) := by fin_cases i <;> rfl

/-- Unique facet $w_0 = \{0, 1\}$ of `morphDomComplex`. -/
@[expose] def morphDomFacet : morphDomComplex.Facet :=
  ⟨({0, 1} : Finset (Fin 2)),
    by change ({0, 1} : Finset (Fin 2)).Nonempty; exact Finset.insert_nonempty 0 {1},
    fun _ _ _ (x : Fin 2) _ ↦ (by decide : ∀ u : Fin 2, u ∈ ({0, 1} : Finset (Fin 2))) x⟩

/-- Facet $w'_1 = \{0, 1, 2\}$ of `morphCodComplex`. -/
@[expose] def morphCodFacet₁ : morphCodComplex.Facet :=
  ⟨({0, 1, 2} : Finset (Fin 4)), ⟨Finset.insert_nonempty 0 {1, 2}, Or.inl Finset.Subset.rfl⟩,
    fun Y hY hsub ↦ hY.2.elim id fun h ↦
      absurd (h (hsub (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))))) (by decide)⟩

/-- Facet $w'_2 = \{1, 2, 3\}$ of `morphCodComplex`. -/
@[expose] def morphCodFacet₂ : morphCodComplex.Facet :=
  ⟨({1, 2, 3} : Finset (Fin 4)), ⟨Finset.insert_nonempty 1 {2, 3}, Or.inr Finset.Subset.rfl⟩,
    fun Y hY hsub ↦ hY.2.elim (fun h ↦
      absurd (h (hsub (by decide : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4))))) (by decide)) id⟩

theorem morphDomFacet_eq (X : morphDomComplex.Facet) : X = morphDomFacet :=
  ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset
    (Finset.insert_nonempty 0 {1} : ({0, 1} : Finset (Fin 2)).Nonempty)
    fun x _ ↦ (by decide : ∀ u : Fin 2, u ∈ ({0, 1} : Finset (Fin 2))) x).symm

theorem morphCodFacet_eq (Y : morphCodComplex.Facet) :
    Y = morphCodFacet₁ ∨ Y = morphCodFacet₂ :=
  Y.mem.2.imp
    (fun h ↦ ChromaticSimplicialComplex.Facet.ext (Y.eq_of_subset morphCodFacet₁.mem h).symm)
    (fun h ↦ ChromaticSimplicialComplex.Facet.ext (Y.eq_of_subset morphCodFacet₂.mem h).symm)

theorem morphCodFacet_ne : morphCodFacet₁ ≠ morphCodFacet₂ := fun h ↦ by
  have hval : ({0, 1, 2} : Finset (Fin 4)) = {1, 2, 3} := congrArg Subtype.val h
  exact absurd (hval ▸ (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))) (by decide)

/-- `kappaMap morphMapG` maps the unique facet $w_0$ of `morphDomComplex` to $\{w'_1, w'_2\}$
(all facets of `morphCodComplex`), matching $f(w_0) = \{w'_1, w'_2\}$
in `\label{ex:morphisms}`. -/
theorem kappaMap_morphMapG_apply :
    (kappaMap morphMapG).toFun morphDomFacet = {morphCodFacet₁, morphCodFacet₂} := by
  ext Y
  refine (mem_kappaMap_toFun_iff morphMapG (X := morphDomFacet) (Z := Y)).trans
    ⟨fun _ ↦ morphCodFacet_eq Y, fun h (v : Fin 2) _ ↦ ?_⟩
  rcases h with rfl | rfl
  · change (if v = 0 then (1 : Fin 4) else 2) ∈ ({0, 1, 2} : Finset (Fin 4))
    fin_cases v <;> decide
  · change (if v = 0 then (1 : Fin 4) else 2) ∈ ({1, 2, 3} : Finset (Fin 4))
    fin_cases v <;> decide

theorem kappaMap_morphMapG_apply_eq_univ :
    (kappaMap morphMapG).toFun morphDomFacet = Set.univ := by
  rw [kappaMap_morphMapG_apply]; ext Y; exact ⟨fun _ ↦ trivial, fun _ ↦ morphCodFacet_eq Y⟩

end MorphismsExample

/-! ### Synchronous Broadcast Complex, Frame, and Model (`ex:simpmodel0`, `ex:frame`) -/

section BroadcastProtocol

/-- Agent colouring of the 12 vertices of `broadcastComplex`
(`figures/synchronous-broadcast.tikz`). -/
@[expose] def broadcastColor : Fin 12 → Agent3
  | 0 => .a | 1 => .c | 2 => .b | 3 => .c | 4 => .a | 5 => .b
  | 6 => .c | 7 => .b | 8 => .a | 9 => .b | 10 => .c | 11 => .a

/-- The 13 facets $w_0, \ldots, w_{12}$ of the one-round synchronous broadcast complex
(`figures/synchronous-broadcast.tikz`). -/
@[expose] def broadcastFacetSet : Fin 13 → Finset (Fin 12)
  | 0 => {11}   | 1 => {0, 1, 2} | 2 => {0, 3} | 3 => {0, 7} | 4 => {7, 8}
  | 5 => {2, 8} | 6 => {2, 6}    | 7 => {5, 6} | 8 => {1, 5} | 9 => {1, 4}
  | 10 => {3, 4} | 11 => {9}     | 12 => {10}

/-- Equivalence-class index (or `none` if dead) for each agent across worlds `Fin 13`. -/
@[expose] def broadcastClass : Agent3 → Fin 13 → Option (Fin 4)
  | .a, 1 | .a, 2 | .a, 3 => some 0 | .a, 4 | .a, 5 => some 1
  | .a, 9 | .a, 10 => some 2 | .a, 0 => some 3 | .a, _ => none
  | .b, 1 | .b, 5 | .b, 6 => some 0 | .b, 3 | .b, 4 => some 1
  | .b, 7 | .b, 8 => some 2 | .b, 11 => some 3 | .b, _ => none
  | .c, 1 | .c, 8 | .c, 9 => some 0 | .c, 2 | .c, 10 => some 1
  | .c, 6 | .c, 7 => some 2 | .c, 12 => some 3 | .c, _ => none

theorem broadcastFacetSet_subset_eq :
    ∀ i j : Fin 13, broadcastFacetSet i ⊆ broadcastFacetSet j → i = j := by decide

/-- The impure chromatic simplicial complex $\mathcal{C}$ of the one-round 3-agent synchronous
crash-failure broadcast model (`\label{ex:simpmodel0}`, `\label{fig:broadcast}`). -/
@[expose] def broadcastComplex : ChromaticSimplicialComplex.{0, 0} Agent3 where
  Vertex := Fin 12
  complex :=
    { faces := { σ : Finset (Fin 12) | σ.Nonempty ∧ ∃ i : Fin 13, σ ⊆ broadcastFacetSet i }
      isRelLowerSet_faces := fun {_} ⟨hne, i, hsub⟩ ↦
        ⟨hne, fun _ hτσ hτne ↦ ⟨hτne, i, hτσ.trans hsub⟩⟩
      singleton_mem := fun v ↦
        let ⟨j, hj⟩ := (by decide : ∀ u : Fin 12, ∃ j : Fin 13, u ∈ broadcastFacetSet j) v
        ⟨Finset.singleton_nonempty v, j, Finset.singleton_subset_iff.mpr hj⟩ }
  color := broadcastColor
  color_injOn := fun {_} ⟨_, i, hsub⟩ _ hu _ hv hcol ↦
    (by decide : ∀ (j : Fin 13) (u₁ u₂ : Fin 12), u₁ ∈ broadcastFacetSet j →
      u₂ ∈ broadcastFacetSet j → broadcastColor u₁ = broadcastColor u₂ → u₁ = u₂)
      i _ _ (hsub hu) (hsub hv) hcol

theorem broadcastFacet_maximal (i : Fin 13) :
    Maximal (· ∈ broadcastComplex.complex) (broadcastFacetSet i) :=
  ⟨⟨(by decide : ∀ j : Fin 13, (broadcastFacetSet j).Nonempty) i, i, Finset.Subset.rfl⟩,
    fun _ ⟨_, j, hYj⟩ hij ↦ broadcastFacetSet_subset_eq i j (hij.trans hYj) ▸ hYj⟩

/-- Facet $w_i$ ($i : \mathrm{Fin}\,13$) of `broadcastComplex`. -/
@[expose] def broadcastFacet (i : Fin 13) : broadcastComplex.Facet :=
  ⟨broadcastFacetSet i, broadcastFacet_maximal i⟩

/-- Bijection between `Fin 13` ($w_0, \ldots, w_{12}$) and the facets of `broadcastComplex`. -/
noncomputable def broadcastFacetEquiv : Fin 13 ≃ broadcastComplex.Facet :=
  facetEquivOfFin broadcastFacetSet broadcastFacet_maximal
    broadcastFacetSet_subset_eq (fun X ↦ X.mem.2)

private lemma broadcastFacetEquiv_symm_facet (i : Fin 13) :
    broadcastFacetEquiv.symm (broadcastFacet i) = i := broadcastFacetEquiv.symm_apply_apply i

private theorem broadcastFacet_eq_of_mem (X : broadcastComplex.Facet) :
    ∃ i : Fin 13, X = broadcastFacet i := by
  obtain ⟨_, i, hXi⟩ := X.mem
  exact ⟨i, ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset (broadcastFacet i).mem hXi).symm⟩

noncomputable instance instFintypeBroadcastFacet : Fintype broadcastComplex.Facet :=
  Fintype.ofEquiv (Fin 13) broadcastFacetEquiv

theorem card_broadcastComplex_facet : Fintype.card broadcastComplex.Facet = 13 := by
  rw [← Fintype.card_congr broadcastFacetEquiv, Fintype.card_fin]

/-- `broadcastComplex` is impure (e.g. facet $w_0 = \{11\}$ only has colour $a$). -/
theorem broadcastComplex_not_isPure : ¬ IsPureChromatic Agent3 broadcastComplex := by
  rw [isPureChromatic_iff_forall_facet_color]; intro h
  obtain ⟨v, hv, hcol⟩ := h (broadcastFacet 0) .b
  cases Finset.mem_singleton.mp (hv : v ∈ ({11} : Finset (Fin 12))) ▸ hcol

/-- Boolean indistinguishability predicate on `Fin 13` for `broadcastFrame`. -/
@[expose] def broadcastRelBool (ag : Agent3) (u v : Fin 13) : Bool :=
  match broadcastClass ag u, broadcastClass ag v with
  | some c₁, some c₂ => c₁ == c₂ | _, _ => false

private theorem broadcastRelBool_iff_share_vertex :
    ∀ (ag : Agent3) (i j : Fin 13), broadcastRelBool ag i j = true ↔
      ∃ v : Fin 12, v ∈ broadcastFacetSet i ∧ v ∈ broadcastFacetSet j ∧
        broadcastColor v = ag := by decide

/-- The 13-world proper partial epistemic frame $M$ modelling the synchronous broadcast protocol
(`\label{ex:frame}`, `figures/synchronous-broadcast-kripke.tikz`). -/
@[expose] def broadcastFrame : PartialEpistemicFrame.ProperPEFrame.{0, 0} Agent3 where
  obj :=
    { World := Fin 13
      rel := fun ag ↦ { p : Fin 13 × Fin 13 | broadcastRelBool ag p.1 p.2 = true }
      isSymm_rel := fun ag ↦ ⟨fun _ _ h ↦ (by decide : ∀ (ag' : Agent3) (x y : Fin 13),
        broadcastRelBool ag' x y = true → broadcastRelBool ag' y x = true) ag _ _ h⟩
      isTrans_rel := fun ag ↦ ⟨fun _ _ _ h₁ h₂ ↦ (by decide : ∀ (ag' : Agent3) (x y z : Fin 13),
        broadcastRelBool ag' x y = true → broadcastRelBool ag' y z = true →
          broadcastRelBool ag' x z = true) ag _ _ _ h₁ h₂⟩ }
  property := by
    change PartialEpistemicFrame.IsProper _
    rw [PartialEpistemicFrame.isProper_def]
    simp only [PartialEpistemicFrame.mem_alive_iff]
    exact (by decide : ∀ u v : Fin 13, ∃ ag : Agent3,
      broadcastRelBool ag u u = true ∧ (u ≠ v → broadcastRelBool ag u v ≠ true))

/-- Explicit isomorphism `broadcastFrame ≅ kappaProperObj broadcastComplex` (`\label{fig:frame}`).
-/
noncomputable def broadcastFrameIsoKappa : broadcastFrame ≅ kappaProperObj broadcastComplex :=
  properPEFrameIsoOfEquiv broadcastFacetEquiv fun ag i j ↦ by
    change broadcastRelBool ag i j = true ↔
      (broadcastFacet i, broadcastFacet j) ∈ (kappaObj broadcastComplex).rel ag
    rw [mem_kappaObj_rel_iff]; exact broadcastRelBool_iff_share_vertex ag i j

/-- Boolean atomic valuation for world `i : Fin 13` in `\label{ex:simpmodel}`. -/
@[expose] def broadcastLabelBool (i : Fin 13) (p : BroadcastAtom) : Bool :=
  match p with
  | (.a, .v1) => i != 7 && i != 11 && i != 12
  | (.b, .v2) => i != 0 && i != 10 && i != 12
  | (.c, .v3) => i != 0 && i != 4 && i != 11
  | _ => false

/-- Atomic valuation set $\ell(w_i)$ on `BroadcastAtom` for world `i : Fin 13`. -/
@[expose] def broadcastFacetLabel (i : Fin 13) : Set BroadcastAtom :=
  { p : BroadcastAtom | broadcastLabelBool i p = true }

/-- The simplicial model of the one-round 3-agent synchronous broadcast protocol
(`\label{ex:simpmodel}`). -/
@[expose] noncomputable def broadcastModel : SimplicialModel.{0, 0, 0} Agent3 BroadcastAtom where
  complex := broadcastComplex
  label X := broadcastFacetLabel (broadcastFacetEquiv.symm X)

private theorem broadcastLabelBool_of_alive :
    ∀ (ag : Agent3) (i : Fin 13) (v : Val3), broadcastRelBool ag i i = true →
      (broadcastLabelBool i (ag, v) = true ↔
        (ag == .a && v == .v1) || (ag == .b && v == .v2) || (ag == .c && v == .v3) = true) := by
  decide

private lemma broadcastFacetLabel_inter_eq {ag : Agent3} {i j : Fin 13}
    (hi : broadcastRelBool ag i i = true) (hj : broadcastRelBool ag j j = true) :
    broadcastFacetLabel i ∩ atAgent Prod.fst ag =
      broadcastFacetLabel j ∩ atAgent Prod.fst ag := by
  ext ⟨ag', v⟩; simp only [Set.mem_inter_iff, mem_atAgent_iff]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨?_, h⟩, fun ⟨hp, h⟩ ↦ ⟨?_, h⟩⟩ <;> subst h
  · exact (broadcastLabelBool_of_alive _ _ v hj).mpr
      ((broadcastLabelBool_of_alive _ _ v hi).mp hp)
  · exact (broadcastLabelBool_of_alive _ _ v hi).mpr
      ((broadcastLabelBool_of_alive _ _ v hj).mp hp)

/-- Alive-agent locality holds on `broadcastModel`. -/
theorem broadcastModel_isLocal : broadcastModel.IsLocal Prod.fst := by
  rw [SimplicialModel.isLocal_def]; rintro ag X Y ⟨x, hxX, hxY, hcol⟩
  obtain ⟨i, rfl⟩ := broadcastFacet_eq_of_mem X; obtain ⟨j, rfl⟩ := broadcastFacet_eq_of_mem Y
  dsimp only [broadcastModel]
  rw [broadcastFacetEquiv_symm_facet i, broadcastFacetEquiv_symm_facet j]
  exact broadcastFacetLabel_inter_eq
    ((broadcastRelBool_iff_share_vertex ag i i).mpr ⟨x, hxX, hxX, hcol⟩)
    ((broadcastRelBool_iff_share_vertex ag j j).mpr ⟨x, hxY, hxY, hcol⟩)

/-- `broadcastModel` packaged as an object of `SimplicialModelCat Prod.fst`. -/
@[expose] noncomputable def broadcastLocalModel :
    SimplicialModelCat.{0, 0, 0} (Prod.fst : BroadcastAtom → Agent3) :=
  ⟨broadcastModel, broadcastModel_isLocal⟩

/-- The corresponding proper local partial epistemic model on `broadcastFrame`
(`\label{ex:frame}`, `\label{ex:alive}`). -/
@[expose] def broadcastKripkeModel : PartialEpistemicModel.{0, 0, 0} Agent3 BroadcastAtom :=
  ⟨broadcastFrame.obj, broadcastFacetLabel⟩

theorem broadcastKripkeModel_isProper : broadcastKripkeModel.IsProper := by
  rw [PartialEpistemicModel.isProper_iff]; exact broadcastFrame.property

theorem broadcastKripkeModel_isLocal : broadcastKripkeModel.IsLocal Prod.fst := by
  rw [PartialEpistemicModel.isLocal_def]; intro ag i j hrel
  have h : ∀ (ag' : Agent3) (u v : Fin 13), broadcastRelBool ag' u v = true →
      broadcastRelBool ag' u u = true ∧ broadcastRelBool ag' v v = true := by decide
  exact broadcastFacetLabel_inter_eq (h ag i j hrel).1 (h ag i j hrel).2

/-- `broadcastKripkeModel` packaged as an object of `ProperPEModel Prod.fst`. -/
@[expose] def broadcastProperPEModel :
    ProperPEModel.{0, 0, 0} (Prod.fst : BroadcastAtom → Agent3) :=
  ⟨broadcastKripkeModel, broadcastKripkeModel_isProper, broadcastKripkeModel_isLocal⟩

end BroadcastProtocol

/-! ### Examples 31 and 33 (`\label{ex:semantics}`, `\label{ex:alive}`) -/

section BroadcastSemantics

private lemma broadcastModel_sat_var (i : Fin 13) (p : BroadcastAtom) :
    broadcastModel.Satisfies (broadcastFacet i) (.var p) ↔ broadcastLabelBool i p = true := by
  rw [SimplicialModel.satisfies_var broadcastModel (broadcastFacet i) p]
  dsimp only [broadcastModel]; rw [broadcastFacetEquiv_symm_facet i]; rfl

private lemma broadcastModel_sat_neg (i : Fin 13) (φ : Formula Agent3 BroadcastAtom) :
    broadcastModel.Satisfies (broadcastFacet i) (.neg φ) ↔
      ¬ broadcastModel.Satisfies (broadcastFacet i) φ :=
  SimplicialModel.satisfies_neg broadcastModel (broadcastFacet i) φ

private lemma broadcastModel_sat_and (i : Fin 13) (φ ψ : Formula Agent3 BroadcastAtom) :
    broadcastModel.Satisfies (broadcastFacet i) (.and φ ψ) ↔
      broadcastModel.Satisfies (broadcastFacet i) φ ∧
        broadcastModel.Satisfies (broadcastFacet i) ψ :=
  SimplicialModel.satisfies_and broadcastModel (broadcastFacet i) φ ψ

private lemma broadcastModel_sat_box (i : Fin 13) (ag : Agent3)
    (φ : Formula Agent3 BroadcastAtom) :
    broadcastModel.Satisfies (broadcastFacet i) (.box ag φ) ↔
      ∀ j : Fin 13, broadcastRelBool ag i j = true →
        broadcastModel.Satisfies (broadcastFacet j) φ := by
  rw [SimplicialModel.satisfies_box broadcastModel (broadcastFacet i) ag φ]
  refine ⟨fun h j hj ↦ h (broadcastFacet j) ((broadcastRelBool_iff_share_vertex ag i j).mp hj),
    fun h Y ⟨v, hvi, hvY, hcol⟩ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := broadcastFacet_eq_of_mem Y
  exact h j ((broadcastRelBool_iff_share_vertex ag i j).mpr ⟨v, hvi, hvY, hcol⟩)

/-- All modal evaluations of Example 31 (`\label{ex:semantics}`) on `broadcastModel`. -/
theorem broadcastModel_ex_semantics :
    let w := broadcastFacet
    let p₁ := inputFormula .a .v1
    let p₂ := inputFormula .b .v2
    let p₃ := inputFormula .c .v3
    broadcastModel.Satisfies (w 1) (.box .a (p₁.and (p₂.and p₃))) ∧
    broadcastModel.Satisfies (w 3) (.box .a (p₁.and (p₂.and p₃))) ∧
    broadcastModel.Satisfies (w 3) (.box .b (p₁.and p₂)) ∧
    broadcastModel.Satisfies (w 3) (.neg (.box .b p₃)) ∧
    broadcastModel.Satisfies (w 4) (.box .a (p₁.and p₂)) ∧
    broadcastModel.Satisfies (w 4) (.box .b (p₁.and p₂)) ∧
    broadcastModel.Satisfies (w 4) ((Formula.neg (.box .a p₃)).and (.neg (.box .b p₃))) ∧
    broadcastModel.Satisfies (w 1) (.box .a (.box .b (p₁.and p₂))) ∧
    broadcastModel.Satisfies (w 1) (.neg (.box .a (.box .b p₃))) := by
  dsimp only
  simp only [inputFormula, broadcastModel_sat_and, broadcastModel_sat_neg,
    broadcastModel_sat_box, broadcastModel_sat_var]
  decide

/-- All alive/dead evaluations of Example 33 (`\label{ex:alive}`) on `broadcastKripkeModel`. -/
theorem broadcastKripkeModel_ex_alive :
    broadcastKripkeModel.Satisfies (3 : Fin 13) ((aliveFormula .b).and (aliveFormula .a)) ∧
    broadcastKripkeModel.Satisfies (3 : Fin 13) (deadFormula .c) ∧
    broadcastKripkeModel.Satisfies (1 : Fin 13) (.neg (.box .a (aliveFormula .c))) ∧
    broadcastKripkeModel.Satisfies (4 : Fin 13)
      ((Formula.box .b (deadFormula .c)).and (.box .a (deadFormula .c))) := by
  open PartialEpistemicModel (satisfies_and satisfies_neg satisfies_box
    satisfies_aliveFormula satisfies_deadFormula) in
  rw [satisfies_and broadcastKripkeModel (3 : Fin 13),
    satisfies_aliveFormula broadcastKripkeModel (3 : Fin 13),
    satisfies_aliveFormula broadcastKripkeModel (3 : Fin 13),
    satisfies_deadFormula broadcastKripkeModel (3 : Fin 13),
    broadcastKripkeModel.frame.mem_alive_iff (w := (3 : Fin 13)),
    broadcastKripkeModel.frame.mem_alive_iff (w := (3 : Fin 13)),
    broadcastKripkeModel.frame.mem_dead_iff (w := (3 : Fin 13)),
    satisfies_neg broadcastKripkeModel (1 : Fin 13),
    satisfies_box broadcastKripkeModel (1 : Fin 13),
    satisfies_and broadcastKripkeModel (4 : Fin 13),
    satisfies_box broadcastKripkeModel (4 : Fin 13),
    satisfies_box broadcastKripkeModel (4 : Fin 13)]
  simp_rw [PartialEpistemicModel.satisfies_aliveFormula broadcastKripkeModel,
    PartialEpistemicModel.satisfies_deadFormula broadcastKripkeModel,
    PartialEpistemicFrame.mem_alive_iff, PartialEpistemicFrame.mem_dead_iff]
  change (broadcastRelBool .b 3 3 = true ∧ broadcastRelBool .a 3 3 = true) ∧
    (¬ broadcastRelBool .c 3 3 = true) ∧
    (¬ ∀ j : Fin 13, broadcastRelBool .a 1 j = true → broadcastRelBool .c j j = true) ∧
    ((∀ j : Fin 13, broadcastRelBool .b 4 j = true → ¬ broadcastRelBool .c j j = true) ∧
     (∀ j : Fin 13, broadcastRelBool .a 4 j = true → ¬ broadcastRelBool .c j j = true))
  decide

end BroadcastSemantics

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Three-agent singleton input triangle complex on `Agent3`. -/
@[expose] def inputTriangleComplex : ChromaticSimplicialComplex.{0, 0} Agent3 :=
  ⟨Agent3, ⊤, _root_.id, fun _ _ ↦ Function.injective_id.injOn⟩

/-- The unique facet of `inputTriangleComplex`. -/
@[expose] def inputTriangleFacet : inputTriangleComplex.Facet :=
  ⟨({Agent3.a, Agent3.b, Agent3.c} : Finset Agent3),
    (Finset.insert_nonempty Agent3.a {Agent3.b, Agent3.c} :
      ({Agent3.a, Agent3.b, Agent3.c} : Finset Agent3).Nonempty),
    fun _ _ _ x _ ↦ (by decide : ∀ u : Agent3, u ∈ ({.a, .b, .c} : Finset Agent3)) x⟩

/-- Singleton input simplicial model where agents `a, b, c` hold values `v1, v2, v3`. -/
@[expose] def inputTriangleModel : SimplicialModel.{0, 0, 0} Agent3 BroadcastAtom :=
  ⟨inputTriangleComplex, fun _ ↦ {(.a, .v1), (.b, .v2), (.c, .v3)}⟩

private theorem broadcastLabelBool_and_alive_iff :
    ∀ (i : Fin 13) (ag : Agent3) (v : Val3),
      (((ag = .a ∧ v = .v1) ∨ (ag = .b ∧ v = .v2) ∨ (ag = .c ∧ v = .v3)) ∧
          ∃ x ∈ broadcastFacetSet i, broadcastColor x = ag) ↔
        (broadcastLabelBool i (ag, v) = true ∧
          ∃ x ∈ broadcastFacetSet i, broadcastColor x = ag) := by decide

/-- Concrete pointed simplicial model morphism from `(broadcastModel, w₁)` to the 3-agent
singleton input model `inputTriangleModel`. -/
noncomputable def broadcastToInputPointedHom :
    SimplicialModel.PointedHom Prod.fst broadcastModel (broadcastFacet 1)
      inputTriangleModel inputTriangleFacet where
  hom :=
    { map :=
        { toFun := broadcastColor
          map_simplex' (σ : Finset (Fin 12)) hσ :=
            ⟨(σ.image broadcastColor : Finset Agent3),
              (hσ.1.image broadcastColor : (σ.image broadcastColor : Finset Agent3).Nonempty),
              (by change ((σ.image broadcastColor : Finset Agent3) : Set Agent3) = _
                  exact Finset.coe_image)⟩
          color_comp' _ := rfl }
      label_inter' := fun X _ _ ↦ by
        obtain ⟨i, rfl⟩ := broadcastFacet_eq_of_mem X; ext ⟨ag, v⟩
        dsimp only [broadcastModel, inputTriangleModel]; rw [broadcastFacetEquiv_symm_facet i]
        simp only [Set.mem_inter_iff, mem_atSet_iff, mem_facetColorSet_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact broadcastLabelBool_and_alive_iff i ag v }
  map_point x _ :=
    (by decide : ∀ ag : Agent3, ag ∈ ({Agent3.a, Agent3.b, Agent3.c} : Finset Agent3))
      (broadcastColor x)

/-- Joint non-vacuity witness for `knowledge_gain` transferring a concrete `IsGuardedPosFormula`
from `inputTriangleModel` to `broadcastModel` at $w_1$. -/
theorem broadcast_knowledge_gain_witness :
    let φ : Formula Agent3 BroadcastAtom :=
      .box .a ((aliveSetFormula {.a, .b}).imp ((inputFormula .a .v1).and (inputFormula .b .v2)))
    IsGuardedPosFormula Prod.fst φ ∧
      inputTriangleModel.Satisfies inputTriangleFacet φ ∧
      broadcastModel.Satisfies (broadcastFacet 1) φ := by
  intro φ
  have hguard : IsGuardedPosFormula Prod.fst φ := .box .a (.guarded ({.a, .b} : Finset Agent3)
    (.and (.var (p := (Agent3.a, Val3.v1)) (by simp))
      (.var (p := (Agent3.b, Val3.v2)) (by simp))))
  have hD : inputTriangleModel.Satisfies inputTriangleFacet φ := by
    simp only [φ, inputFormula_def, SimplicialModel.satisfies_box, SimplicialModel.satisfies_imp,
      SimplicialModel.satisfies_and, SimplicialModel.satisfies_var, inputTriangleModel]
    exact fun _ _ _ ↦ by simp
  exact ⟨hguard, hD, knowledge_gain broadcastToInputPointedHom hguard hD⟩

/-- Joint non-vacuity witness for `isEmpty_simplicialModelHom_of_logical_obstruction`: no
simplicial model morphism exists from `broadcastModel` to an alternative input model. -/
theorem broadcast_logical_obstruction_witness :
    let altModel : SimplicialModel.{0, 0, 0} Agent3 BroadcastAtom :=
      ⟨inputTriangleComplex, fun _ ↦ {(.a, .v2), (.b, .v2), (.c, .v3)}⟩
    IsEmpty (SimplicialModel.Hom Prod.fst broadcastModel altModel) := by
  intro altModel
  let φ : Formula Agent3 BroadcastAtom :=
    .box .a ((aliveSetFormula {.a}).imp (inputFormula .a .v2))
  have hguard : IsGuardedPosFormula Prod.fst φ :=
    .box .a (.guarded ({.a} : Finset Agent3) (.var (p := (Agent3.a, Val3.v2)) (by simp)))
  have hD : ∀ Y : altModel.complex.Facet, altModel.Satisfies Y φ := fun Y ↦ by
    simp only [φ, inputFormula_def, SimplicialModel.satisfies_box, SimplicialModel.satisfies_imp,
      SimplicialModel.satisfies_var, altModel]
    exact fun _ _ _ ↦ by simp
  have hC : ∃ X : broadcastModel.complex.Facet, ¬ broadcastModel.Satisfies X φ :=
    ⟨broadcastFacet 0, fun h ↦ by
      have h0 := (broadcastModel_sat_box 0 .a _).mp h 0 (by decide)
      rw [SimplicialModel.satisfies_imp broadcastModel (broadcastFacet 0),
        SimplicialModel.satisfies_aliveSetFormula_iff broadcastModel (broadcastFacet 0),
        inputFormula_def, broadcastModel_sat_var] at h0
      exact Bool.false_ne_true (h0 fun ag ha ↦ (Finset.mem_singleton.mp ha).symm ▸
        mem_facetColorSet_iff.mpr
          ⟨(11 : Fin 12), (by decide : (11 : Fin 12) ∈ broadcastFacetSet 0), rfl⟩)⟩
  exact isEmpty_simplicialModelHom_of_logical_obstruction hguard hD hC

/-- Combined non-vacuity witness showing `Agent3` and `BroadcastAtom` jointly satisfy all
typeclass hypotheses of `axiomNE_notMem_logicKB4`, `axiomSA_var_notMem_logicKB4_add_NE`,
`mem_logicKB4NESA_iff_validOnProperPEFrames`, and `mem_logicKB4NESA_iff_validOnSimplicialModels`,
and that both pure (`basicDualityComplex`) and impure local (`broadcastLocalModel`,
`broadcastProperPEModel`) models exist. -/
theorem kb4_proper_completeness_and_independence_nonvacuous :
    (axiomNE ∈ logicKB4NESA Agent3 BroadcastAtom ∧
      (axiomNE : Formula Agent3 BroadcastAtom) ∉ logicKB4 Agent3 BroadcastAtom) ∧
    (axiomSA .a (inputFormula .a .v1) ∈ logicKB4NESA Agent3 BroadcastAtom ∧
      axiomSA .a (inputFormula .a .v1) ∉
        MultiModal.normalLogicClosure (kb4AxiomSet Agent3 BroadcastAtom ∪ {axiomNE})) ∧
    (axiomSA .a (inputFormula .a .v1)).KripkeSatisfies
      broadcastFrame.obj.rel (fun _ ↦ Set.univ) (0 : Fin 13) ∧
    broadcastModel.Satisfies (broadcastFacet 1) (axiomSA .a (inputFormula .a .v1)) ∧
    (IsPureChromatic Agent3 basicDualityComplex.obj ∧
      ¬ IsPureChromatic Agent3 broadcastLocalModel.model.complex ∧
      broadcastLocalModel.model.IsLocal Prod.fst ∧
      broadcastProperPEModel.model.IsProper ∧ broadcastProperPEModel.model.IsLocal Prod.fst) :=
  ⟨⟨axiomNE_mem_logicKB4NESA, axiomNE_notMem_logicKB4⟩,
    ⟨axiomSA_mem_logicKB4NESA .a (inputFormula .a .v1),
      axiomSA_var_notMem_logicKB4_add_NE Agent3.a (Agent3.a, Val3.v1)⟩,
    ((mem_logicKB4NESA_iff_validOnProperPEFrames (axiomSA .a (inputFormula .a .v1))).mp
      (axiomSA_mem_logicKB4NESA .a (inputFormula .a .v1)))
      broadcastFrame (fun _ ↦ Set.univ) (0 : Fin 13),
    ((mem_logicKB4NESA_iff_validOnSimplicialModels (axiomSA .a (inputFormula .a .v1))).mp
      (axiomSA_mem_logicKB4NESA .a (inputFormula .a .v1)))
      broadcastModel (broadcastFacet 1),
    ⟨basicDualityComplex.property, broadcastComplex_not_isPure, broadcastLocalModel.isLocal,
      broadcastProperPEModel.isProper, broadcastProperPEModel.isLocal⟩⟩

end NonVacuity

end Papers.arxiv_2108_10293
