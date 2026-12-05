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

public import PaperLib.Logic.NeighborhoodModal.CanonicalModel
public import Papers.arxiv_2108_10293.PartialEpistemic

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# The Multi-Agent Epistemic Logic $\mathbf{KB4_n}$, Unravelling, and Proper Completeness

Hilbert-style axiomatization of the multi-agent epistemic logic $\mathbf{KB4_n}$ for agents that
may die, syntactic derivation of the Euclidean axiom $\mathbf{5}$ ($\mathbf{KB4_n} =
\mathbf{KB45_n}$) and the liveness tautologies, soundness and canonical-model completeness with
respect to partial epistemic frames, independence of $\mathbf{NE}$ and $\mathbf{SA}_a$ from
$\mathbf{KB4_n}$ (and of $\mathbf{SA}_a$ from $\mathbf{KB4_n} + \mathbf{NE}$), and soundness and
completeness of $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ with respect to proper
partial epistemic frames via alternating-path unravelling.

## Main declarations

- `Papers.arxiv_2108_10293.axiomB`, `Papers.arxiv_2108_10293.axiomFive`,
  `Papers.arxiv_2108_10293.kb4AxiomSet`, `Papers.arxiv_2108_10293.logicKB4`,
  `Papers.arxiv_2108_10293.axiomFive_mem_logicKB4`,
  `Papers.arxiv_2108_10293.logicKB4_eq_logicKB45`: axioms $\mathbf{B}$ and $\mathbf{5}$, the
  logic $\mathbf{KB4_n}$, and the equivalence $\mathbf{KB4_n} = \mathbf{KB45_n}$.
- `Papers.arxiv_2108_10293.deadFormula_imp_box_mem_logicKB4`,
  `Papers.arxiv_2108_10293.box_aliveFormula_mem_logicKB4`,
  `Papers.arxiv_2108_10293.aliveFormula_imp_box_aliveFormula_mem_logicKB4`,
  `Papers.arxiv_2108_10293.aliveFormula_imp_axiomT_mem_logicKB4`,
  `Papers.arxiv_2108_10293.box_iff_aliveFormula_imp_box_mem_logicKB4`,
  `Papers.arxiv_2108_10293.box_box_iff_box_aliveFormula_imp_box_mem_logicKB4`: syntactic
  liveness derivations in $\mathbf{KB4_n}$.
- `Papers.arxiv_2108_10293.canonicalPEFrame`,
  `Papers.arxiv_2108_10293.mem_logicKB4_iff_validOnPartialEpistemicFrames`: soundness and
  completeness of $\mathbf{KB4_n}$ with respect to partial epistemic frames.
- `Papers.arxiv_2108_10293.axiomNE`, `Papers.arxiv_2108_10293.otherDeadConj`,
  `Papers.arxiv_2108_10293.axiomSA`, `Papers.arxiv_2108_10293.logicKB4NESA`,
  `Papers.arxiv_2108_10293.soundness_logicKB4NESA_properPEFrame`,
  `Papers.arxiv_2108_10293.twoWorldSingleAgentPEFrame`,
  `Papers.arxiv_2108_10293.axiomNE_notMem_logicKB4`,
  `Papers.arxiv_2108_10293.axiomSA_var_notMem_logicKB4`,
  `Papers.arxiv_2108_10293.axiomSA_var_notMem_logicKB4_add_NE`: non-emptiness and single-agent
  axioms, soundness on proper partial epistemic frames, and independence from $\mathbf{KB4_n}$.
- `Papers.arxiv_2108_10293.UnravelPath`, `Papers.arxiv_2108_10293.unravelPEFrame`,
  `Papers.arxiv_2108_10293.mem_logicKB4NESA_iff_validOnProperPEFrames`: alternating-path
  unravelling and soundness and completeness of $\mathbf{KB4_n} + \mathbf{NE} +
  (\mathbf{SA}_a)_{a \in A}$ on proper partial epistemic frames.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{sec:axiomsystem}`,
  `\label{thm:completenessKB4}`, `\label{sec:completeness}`, `\label{cor:35}`,
  `\label{conj:completeness}`, `\label{app:appA}`, `arXiv:2108.10293v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_10293

universe u v w

/-! ### Axiom System $\mathbf{KB4_n}$ and Derivation of Axiom $\mathbf{5}$ -/

section AxiomSystem

variable {A : Type u} {P : Type v} {P' : Type*}

/-- Symmetry axiom $\mathbf{B}_a(\varphi) := \varphi \to K_a \neg K_a \neg \varphi$. -/
def axiomB (a : A) (φ : MultiModal.Formula A P) : MultiModal.Formula A P :=
  φ.imp (.box a (.neg (.box a (.neg φ))))

lemma axiomB_def (a : A) (φ : MultiModal.Formula A P) :
    axiomB a φ = φ.imp (.box a (.neg (.box a (.neg φ)))) := (rfl)

@[simp]
theorem subst_axiomB (σ : P → MultiModal.Formula A P') (a : A) (φ : MultiModal.Formula A P) :
    (axiomB a φ).subst σ = axiomB a (φ.subst σ) := (rfl)

/-- Negative introspection (Euclidean) axiom
$\mathbf{5}_a(\varphi) := \neg K_a \varphi \to K_a \neg K_a \varphi$. -/
def axiomFive (a : A) (φ : MultiModal.Formula A P) : MultiModal.Formula A P :=
  (MultiModal.Formula.box a φ).neg.imp (.box a (MultiModal.Formula.box a φ).neg)

lemma axiomFive_def (a : A) (φ : MultiModal.Formula A P) :
    axiomFive a φ =
      (MultiModal.Formula.box a φ).neg.imp (.box a (MultiModal.Formula.box a φ).neg) := (rfl)

@[simp]
theorem subst_axiomFive (σ : P → MultiModal.Formula A P') (a : A) (φ : MultiModal.Formula A P) :
    (axiomFive a φ).subst σ = axiomFive a (φ.subst σ) := (rfl)

/-- Generating axiom instances of $\mathbf{KB4_n}$: all instances of $\mathbf{B}$ and
$\mathbf{4}$. -/
def kb4AxiomSet (A : Type u) (P : Type v) : Set (MultiModal.Formula A P) :=
  { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomB a φ } ∪
    { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = MultiModal.Formula.axiomFour a φ }

lemma kb4AxiomSet_def (A : Type u) (P : Type v) :
    kb4AxiomSet A P =
      { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomB a φ } ∪
        { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = MultiModal.Formula.axiomFour a φ } :=
  (rfl)

/-- The multi-agent normal modal logic $\mathbf{KB4_n}$ over agent type `A` and atomic
propositions `P`. -/
def logicKB4 (A : Type u) (P : Type v) : Set (MultiModal.Formula A P) :=
  MultiModal.normalLogicClosure (kb4AxiomSet A P)

lemma logicKB4_def (A : Type u) (P : Type v) :
    logicKB4 A P = MultiModal.normalLogicClosure (kb4AxiomSet A P) := (rfl)

/-- `logicKB4 A P` is a normal multimodal logic. -/
theorem isNormalLogic_logicKB4 (A : Type u) (P : Type v) :
    MultiModal.IsNormalLogic (logicKB4 A P) :=
  MultiModal.isNormalLogic_normalLogicClosure _

/-- Every instance of axiom $\mathbf{B}$ belongs to `logicKB4 A P`. -/
theorem axiomB_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    axiomB a φ ∈ logicKB4 A P :=
  MultiModal.subset_normalLogicClosure _ (Or.inl ⟨a, φ, rfl⟩)

/-- Every instance of axiom $\mathbf{4}$ belongs to `logicKB4 A P`. -/
theorem axiomFour_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    MultiModal.Formula.axiomFour a φ ∈ logicKB4 A P :=
  MultiModal.subset_normalLogicClosure _ (Or.inr ⟨a, φ, rfl⟩)

/-- Any normal multimodal logic containing $\mathbf{B}_a(\neg \Box_a \varphi)$ and
$\mathbf{4}_a(\varphi)$ derives $\mathbf{5}_a(\varphi)$. -/
theorem mem_axiomFive_of_axiomB_axiomFour {Λ : Set (MultiModal.Formula A P)}
    (hΛ : MultiModal.IsNormalLogic Λ) {a : A} {φ : MultiModal.Formula A P}
    (hB : axiomB a (.neg (.box a φ)) ∈ Λ) (h4 : MultiModal.Formula.axiomFour a φ ∈ Λ) :
    axiomFive a φ ∈ Λ := by
  have hdn : ((MultiModal.Formula.box a φ).imp
      (MultiModal.Formula.box a φ).neg.neg).IsPropositionalTautology := fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_neg]
    exact fun h hn ↦ hn h
  have h1 := hΛ.mem_imp_trans h4 (hΛ.mem_box_mono a (hΛ.taut _ hdn))
  exact hΛ.mem_imp_trans hB (hΛ.mem_box_mono a (hΛ.mem_contrapose h1))

/-- Every instance of the Euclidean axiom $\mathbf{5}$ is derivable in `logicKB4 A P`. -/
theorem axiomFive_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    axiomFive a φ ∈ logicKB4 A P :=
  mem_axiomFive_of_axiomB_axiomFour (isNormalLogic_logicKB4 A P)
    (axiomB_mem_logicKB4 a (.neg (.box a φ))) (axiomFour_mem_logicKB4 a φ)

/-- The multi-agent normal modal logic $\mathbf{KB45_n}$ generated by $\mathbf{B}$, $\mathbf{4}$,
and $\mathbf{5}$. -/
def logicKB45 (A : Type u) (P : Type v) : Set (MultiModal.Formula A P) :=
  MultiModal.normalLogicClosure
    (kb4AxiomSet A P ∪ { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomFive a φ })

lemma logicKB45_def (A : Type u) (P : Type v) :
    logicKB45 A P =
      MultiModal.normalLogicClosure
        (kb4AxiomSet A P ∪ { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomFive a φ }) :=
  (rfl)

/-- Equivalence of $\mathbf{KB4_n}$ and $\mathbf{KB45_n}$. -/
theorem logicKB4_eq_logicKB45 (A : Type u) (P : Type v) :
    logicKB4 A P = logicKB45 A P := by
  refine Set.Subset.antisymm (MultiModal.normalLogicClosure_mono Set.subset_union_left)
    (MultiModal.normalLogicClosure_minimal ?_ (isNormalLogic_logicKB4 A P))
  rintro _ (h | ⟨a, φ, rfl⟩)
  · exact MultiModal.subset_normalLogicClosure _ h
  · exact axiomFive_mem_logicKB4 a φ

end AxiomSystem

/-! ### Syntactic Liveness Derivations in $\mathbf{KB4_n}$ -/

section LivenessTheorems

variable {A : Type u} {P : Type v}

/-- Dead agents know everything: $\mathbf{KB4_n} \vdash \mathsf{dead}(a) \to K_a \varphi$. -/
theorem deadFormula_imp_box_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    (deadFormula a).imp (.box a φ) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  rw [deadFormula_def]
  exact hΛ.mem_box_mono a (hΛ.taut _ fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_bot]
    exact False.elim)

/-- Every agent knows its own liveness unconditionally in $\mathbf{KB4_n}$:
$\mathbf{KB4_n} \vdash K_a \mathsf{alive}(a)$. -/
theorem box_aliveFormula_mem_logicKB4 (a : A) :
    MultiModal.Formula.box a (aliveFormula a : MultiModal.Formula A P) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  have htop : (MultiModal.Formula.top : MultiModal.Formula A P) ∈ logicKB4 A P :=
    hΛ.taut _ fun v ↦ (MultiModal.Formula.propEval_top v).mpr trivial
  have hb := hΛ.mp htop (axiomB_mem_logicKB4 (P := P) a .top)
  have hbot : (MultiModal.Formula.bot : MultiModal.Formula A P).imp (.neg .top) ∈ logicKB4 A P :=
    hΛ.taut _ fun v ↦ by
      simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_bot]
      exact False.elim
  rw [aliveFormula_def, deadFormula_def]
  exact hΛ.mp hb (hΛ.mem_box_mono a (hΛ.mem_contrapose (hΛ.mem_box_mono a hbot)))

/-- Alive agents know they are alive:
$\mathbf{KB4_n} \vdash \mathsf{alive}(a) \to K_a \mathsf{alive}(a)$. -/
theorem aliveFormula_imp_box_aliveFormula_mem_logicKB4 (a : A) :
    (aliveFormula a : MultiModal.Formula A P).imp (.box a (aliveFormula a)) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  exact hΛ.mp (box_aliveFormula_mem_logicKB4 a) (hΛ.taut _ fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp]; exact fun h _ ↦ h)

/-- Alive agents satisfy axiom $\mathbf{T}$:
$\mathbf{KB4_n} \vdash \mathsf{alive}(a) \to (K_a \varphi \to \varphi)$. -/
theorem aliveFormula_imp_axiomT_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    (aliveFormula a).imp (MultiModal.Formula.axiomT a φ) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  have hdn : (φ.imp φ.neg.neg).IsPropositionalTautology := fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_neg]
    exact fun h hn ↦ hn h
  have hb2 : φ.neg.imp (.box a (.neg (.box a φ))) ∈ logicKB4 A P :=
    hΛ.mem_imp_trans (axiomB_mem_logicKB4 a φ.neg)
      (hΛ.mem_box_mono a (hΛ.mem_contrapose (hΛ.mem_box_mono a (hΛ.taut _ hdn))))
  have hand : ((MultiModal.Formula.box a φ).and φ.neg).imp
      ((MultiModal.Formula.box a (.box a φ)).and (.box a (.neg (.box a φ)))) ∈ logicKB4 A P :=
    hΛ.mem_imp_and
      (hΛ.mem_imp_trans (hΛ.taut _ fun v ↦ by
        simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and]
        exact And.left) (axiomFour_mem_logicKB4 a φ))
      (hΛ.mem_imp_trans (hΛ.taut _ fun v ↦ by
        simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and]
        exact And.right) hb2)
  have hbox_bot : ((MultiModal.Formula.box a (.box a φ)).and (.box a (.neg (.box a φ)))).imp
      (deadFormula a) ∈ logicKB4 A P := by
    rw [deadFormula_def]
    refine hΛ.mem_imp_trans
      (hΛ.mem_iff_right (hΛ.mem_box_and_iff a (.box a φ) (.neg (.box a φ))))
      (hΛ.mem_box_mono a (hΛ.taut _ fun v ↦ ?_))
    simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and,
      MultiModal.Formula.propEval_neg, MultiModal.Formula.propEval_bot]
    exact fun ⟨h1, h2⟩ ↦ h2 h1
  have hcontra := hΛ.mem_imp_trans hand hbox_bot
  rw [aliveFormula_def, MultiModal.Formula.axiomT_def]
  refine hΛ.mp hcontra (hΛ.taut _ fun v ↦ ?_)
  simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_and,
    MultiModal.Formula.propEval_neg]
  exact fun hc hal hbox ↦ Classical.byContradiction fun hnφ ↦ hal (hc ⟨hbox, hnφ⟩)

/-- Only alive agents matter for $K_a \varphi$:
$\mathbf{KB4_n} \vdash K_a \varphi \leftrightarrow (\mathsf{alive}(a) \to K_a \varphi)$. -/
theorem box_iff_aliveFormula_imp_box_mem_logicKB4 (a : A) (φ : MultiModal.Formula A P) :
    (MultiModal.Formula.box a φ).iff ((aliveFormula a).imp (.box a φ)) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  refine hΛ.mem_iff_intro (hΛ.taut _ fun v ↦ by
    simp only [MultiModal.Formula.propEval_imp]; exact fun h _ ↦ h) ?_
  have hdead := deadFormula_imp_box_mem_logicKB4 a φ
  rw [aliveFormula_def]
  refine hΛ.mp hdead (hΛ.taut _ fun v ↦ ?_)
  simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_neg]
  exact fun hd ha ↦ Classical.byContradiction fun hnb ↦ hnb (ha (fun h ↦ hnb (hd h)))

/-- Nested knowledge only depends on worlds where the inner agent is alive:
$\mathbf{KB4_n} \vdash K_a K_b \varphi \leftrightarrow
K_a (\mathsf{alive}(b) \to K_b \varphi)$. -/
theorem box_box_iff_box_aliveFormula_imp_box_mem_logicKB4 (a b : A)
    (φ : MultiModal.Formula A P) :
    (MultiModal.Formula.box a (.box b φ)).iff
      (.box a ((aliveFormula b).imp (.box b φ))) ∈ logicKB4 A P := by
  have hΛ := isNormalLogic_logicKB4 A P
  have hiff := box_iff_aliveFormula_imp_box_mem_logicKB4 b φ
  exact hΛ.mem_iff_intro
    (hΛ.mem_box_mono a (hΛ.mem_iff_left hiff))
    (hΛ.mem_box_mono a (hΛ.mem_iff_right hiff))

end LivenessTheorems

/-! ### Soundness and Completeness of $\mathbf{KB4_n}$ on Partial Epistemic Frames -/

section CompletenessKB4

variable {A : Type u} {P : Type v}

/-- Soundness of axiom $\mathbf{B}_a(\varphi)$ on any Kripke frame whose `a`-relation is
symmetric. -/
theorem kripkeValidOnFrame_axiomB_of_isSymm {W : Type w} {R : A → SetRel W W} {a : A}
    (hsym : (R a).IsSymm) (φ : MultiModal.Formula A P) :
    (axiomB a φ).KripkeValidOnFrame R := fun V x ↦ by
  rw [axiomB_def, MultiModal.Formula.kripkeSatisfies_imp, MultiModal.Formula.kripkeSatisfies_box]
  intro hφ y hxy
  rw [MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_box]
  exact fun hall ↦ (MultiModal.Formula.kripkeSatisfies_neg.mp (hall x (hsym.symm x y hxy))) hφ

/-- Correspondence for axiom $\mathbf{B}_a$: `R ⊨ p → K_a ¬ K_a ¬ p` iff `R a` is symmetric. -/
theorem kripkeValidOnFrame_axiomB_iff {W : Type w} {R : A → SetRel W W} {a : A} (p : P) :
    (axiomB a (.var p)).KripkeValidOnFrame R ↔ (R a).IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ ?_⟩, fun h ↦ kripkeValidOnFrame_axiomB_of_isSymm h (.var p)⟩
  have hy := MultiModal.Formula.kripkeSatisfies_box.mp
    ((MultiModal.Formula.kripkeSatisfies_imp.mp (h (fun _ ↦ { z : W | z = x }) x)) rfl) y hxy
  rw [MultiModal.Formula.kripkeSatisfies_neg, MultiModal.Formula.kripkeSatisfies_box] at hy
  push Not at hy
  obtain ⟨z, hyz, hz⟩ := hy
  rw [MultiModal.Formula.kripkeSatisfies_neg, not_not,
    MultiModal.Formula.kripkeSatisfies_var] at hz
  exact hz ▸ hyz

/- Soundness of axiom $\mathbf{4}_a(\varphi)$ on any Kripke frame whose `a`-relation is
transitive. -/
private theorem kripkeValidOnFrame_axiomFour_of_isTrans {W : Type w} {R : A → SetRel W W}
    {a : A} (htrans : (R a).IsTrans) (φ : MultiModal.Formula A P) :
    (MultiModal.Formula.axiomFour a φ).KripkeValidOnFrame R :=
  MultiModal.Formula.kripkeValidOnFrame_axiomFour_of_comp_subset
    (fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ htrans.trans x y z hxy hyz) φ

/-- Every generator in `kb4AxiomSet A P` belongs to the frame logic of any partial epistemic
frame. -/
theorem kb4AxiomSet_subset_kripkeFrameLogic (M : PartialEpistemicFrame.{u, w} A) :
    kb4AxiomSet A P ⊆ MultiModal.kripkeFrameLogic M.rel := by
  rintro _ (⟨a, φ, rfl⟩ | ⟨a, φ, rfl⟩)
  · exact kripkeValidOnFrame_axiomB_of_isSymm (M.isSymm_rel a) φ
  · exact kripkeValidOnFrame_axiomFour_of_isTrans (M.isTrans_rel a) φ

/-- Soundness of `logicKB4 A P` with respect to all partial epistemic frames in any universe. -/
theorem soundness_logicKB4_partialEpistemicFrame {φ : MultiModal.Formula A P}
    (hφ : φ ∈ logicKB4 A P) (M : PartialEpistemicFrame.{u, w} A)
    (V : P → Set M.World) (x : M.World) :
    φ.KripkeSatisfies M.rel V x :=
  MultiModal.normalLogicClosure_minimal (kb4AxiomSet_subset_kripkeFrameLogic M)
    (MultiModal.isNormalLogic_kripkeFrameLogic M.rel) hφ V x

/-- Canonicity of axiom $\mathbf{B}_a$: `canonicalRel Λ a` is symmetric whenever `Λ` contains all
instances of `axiomB a`. -/
theorem canonicalRel_isSymm_of_forall_axiomB {Λ : Set (MultiModal.Formula A P)}
    (hΛ : MultiModal.IsNormalLogic Λ) {a : A}
    (hB : ∀ ψ : MultiModal.Formula A P, axiomB a ψ ∈ Λ) :
    (MultiModal.canonicalRel Λ a).IsSymm := ⟨fun Γ Δ hΓΔ ψ hbox ↦ by
  by_contra hnot
  have hnψ : ψ.neg ∈ Γ.1 := (Γ.neg_mem_iff hΛ ψ).mpr hnot
  have hBmem : axiomB a ψ.neg ∈ Γ.1 := Γ.subset_of_isNormalLogic hΛ (hB ψ.neg)
  rw [axiomB_def] at hBmem
  have hneg_in_Δ : (MultiModal.Formula.box a ψ.neg.neg).neg ∈ Δ.1 := hΓΔ _ (Γ.mp hΛ hnψ hBmem)
  have hdn : (MultiModal.Formula.box a ψ).imp (.box a ψ.neg.neg) ∈ Λ :=
    hΛ.mem_box_mono a (hΛ.taut _ fun v ↦ by
      simp only [MultiModal.Formula.propEval_imp, MultiModal.Formula.propEval_neg]
      exact fun h hn ↦ hn h)
  exact (Δ.neg_mem_iff hΛ _).mp hneg_in_Δ (Δ.mp hΛ hbox (Δ.subset_of_isNormalLogic hΛ hdn))⟩

/-- Canonicity of axiom $\mathbf{4}_a$: `canonicalRel Λ a` is transitive whenever `Λ` contains all
instances of `axiomFour a`. -/
theorem canonicalRel_isTrans_of_forall_axiomFour {Λ : Set (MultiModal.Formula A P)}
    (hΛ : MultiModal.IsNormalLogic Λ) {a : A}
    (h4 : ∀ ψ : MultiModal.Formula A P, MultiModal.Formula.axiomFour a ψ ∈ Λ) :
    (MultiModal.canonicalRel Λ a).IsTrans := ⟨fun Γ Δ Ε hΓΔ hΔΕ ψ hbox ↦ by
  have h4mem : MultiModal.Formula.axiomFour a ψ ∈ Γ.1 := Γ.subset_of_isNormalLogic hΛ (h4 ψ)
  rw [MultiModal.Formula.axiomFour_def] at h4mem
  exact hΔΕ ψ (hΓΔ (.box a ψ) (Γ.mp hΛ hbox h4mem))⟩

/-- Every instance `axiomB a ψ` belongs to `kb4AxiomSet A P`. -/
theorem axiomB_mem_kb4AxiomSet (a : A) (ψ : MultiModal.Formula A P) :
    axiomB a ψ ∈ kb4AxiomSet A P := Or.inl ⟨a, ψ, rfl⟩

/-- Every instance `axiomFour a ψ` belongs to `kb4AxiomSet A P`. -/
theorem axiomFour_mem_kb4AxiomSet (a : A) (ψ : MultiModal.Formula A P) :
    MultiModal.Formula.axiomFour a ψ ∈ kb4AxiomSet A P := Or.inr ⟨a, ψ, rfl⟩

/-- `kb4AxiomSet A P` is contained in `logicKB4 A P`. -/
theorem kb4AxiomSet_subset_logicKB4 : kb4AxiomSet A P ⊆ logicKB4 A P :=
  MultiModal.subset_normalLogicClosure (kb4AxiomSet A P)

/-- Canonical partial epistemic frame associated with any normal logic `Λ` extending
`kb4AxiomSet A P`. -/
@[expose] def canonicalPEFrameOfSubset {Λ : Set (MultiModal.Formula A P)}
    (hΛ : MultiModal.IsNormalLogic Λ) (hsub : kb4AxiomSet A P ⊆ Λ) :
    PartialEpistemicFrame.{u, max u v} A where
  World := MultiModal.MaxConsistent Λ
  rel := MultiModal.canonicalRel Λ
  isSymm_rel a := canonicalRel_isSymm_of_forall_axiomB hΛ
    (fun ψ ↦ hsub (axiomB_mem_kb4AxiomSet a ψ))
  isTrans_rel a := canonicalRel_isTrans_of_forall_axiomFour hΛ
    (fun ψ ↦ hsub (axiomFour_mem_kb4AxiomSet a ψ))

/-- The canonical partial epistemic frame for $\mathbf{KB4_n}$. -/
@[expose] def canonicalPEFrame (A : Type u) (P : Type v) :
    PartialEpistemicFrame.{u, max u v} A :=
  canonicalPEFrameOfSubset (isNormalLogic_logicKB4 A P) kb4AxiomSet_subset_logicKB4

/-- Soundness and completeness of $\mathbf{KB4_n}$ with respect to partial epistemic frames. -/
theorem mem_logicKB4_iff_validOnPartialEpistemicFrames (φ : MultiModal.Formula A P) :
    φ ∈ logicKB4 A P ↔
      ∀ (M : PartialEpistemicFrame.{u, max u v} A) (V : P → Set M.World) (w : M.World),
        φ.KripkeSatisfies M.rel V w :=
  ⟨fun hφ M V w ↦ soundness_logicKB4_partialEpistemicFrame hφ M V w, fun hall ↦
    (MultiModal.canonical_completeness (isNormalLogic_logicKB4 A P) φ).mpr
      (fun Γ ↦ hall (canonicalPEFrame A P) (MultiModal.canonicalVal (logicKB4 A P)) Γ)⟩

end CompletenessKB4

/-! ### Axioms $\mathbf{NE}$ and $\mathbf{SA}_a$, Soundness, and Independence -/

section ProperFramesAndIndependence

variable {A : Type u} {P : Type v} {P' : Type*}

/-- Non-emptiness axiom $\mathbf{NE} := \bigvee_{a \in A} \mathsf{alive}(a)$ asserting that at
least one agent is alive. -/
noncomputable def axiomNE [Fintype A] : MultiModal.Formula A P :=
  MultiModal.Formula.disjList ((Finset.univ : Finset A).toList.map aliveFormula)

lemma axiomNE_def [Fintype A] :
    (axiomNE : MultiModal.Formula A P) =
      MultiModal.Formula.disjList ((Finset.univ : Finset A).toList.map aliveFormula) := (rfl)

/-- Conjunction $\bigwedge_{b \neq a} \mathsf{dead}(b)$ expressing that all agents other than `a`
are dead. -/
noncomputable def otherDeadConj [Fintype A] (a : A) : MultiModal.Formula A P := by
  classical
  exact MultiModal.Formula.conjList (((Finset.univ : Finset A).erase a).toList.map deadFormula)

lemma otherDeadConj_def [Fintype A] (a : A) :
    (otherDeadConj a : MultiModal.Formula A P) =
      @MultiModal.Formula.conjList A P
        ((@Finset.erase A (Classical.decEq A) (Finset.univ : Finset A) a).toList.map
          deadFormula) := (rfl)

/-- Single-agent axiom schema
$\mathbf{SA}_a(\varphi) := (\mathsf{alive}(a) \land \bigwedge_{b \neq a} \mathsf{dead}(b)) \to
(\varphi \to K_a \varphi)$. -/
noncomputable def axiomSA [Fintype A] (a : A) (φ : MultiModal.Formula A P) :
    MultiModal.Formula A P :=
  ((aliveFormula a).and (otherDeadConj a)).imp (φ.imp (.box a φ))

lemma axiomSA_def [Fintype A] (a : A) (φ : MultiModal.Formula A P) :
    axiomSA a φ = ((aliveFormula a).and (otherDeadConj a)).imp (φ.imp (.box a φ)) := (rfl)

private lemma subst_deadFormula (σ : P → MultiModal.Formula A P') (a : A) :
    (deadFormula a : MultiModal.Formula A P).subst σ = deadFormula a := by
  rw [deadFormula_def, deadFormula_def]; rfl

private lemma subst_conjList_map_deadFormula (σ : P → MultiModal.Formula A P') (l : List A) :
    (MultiModal.Formula.conjList (l.map (deadFormula (P := P)))).subst σ =
      MultiModal.Formula.conjList (l.map (deadFormula (P := P'))) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map_cons, MultiModal.Formula.conjList_cons, MultiModal.Formula.subst_and,
      subst_deadFormula, ih]

@[simp]
theorem subst_otherDeadConj [Fintype A] (σ : P → MultiModal.Formula A P') (a : A) :
    (otherDeadConj a : MultiModal.Formula A P).subst σ = otherDeadConj a := by
  rw [otherDeadConj_def, otherDeadConj_def]
  exact subst_conjList_map_deadFormula σ _

@[simp]
theorem subst_axiomSA [Fintype A] (σ : P → MultiModal.Formula A P') (a : A)
    (φ : MultiModal.Formula A P) :
    (axiomSA a φ).subst σ = axiomSA a (φ.subst σ) := by
  have halive : (aliveFormula a : MultiModal.Formula A P).subst σ = aliveFormula a := by
    rw [aliveFormula_def, aliveFormula_def, MultiModal.Formula.subst_neg, subst_deadFormula]
  simp only [axiomSA_def, MultiModal.Formula.subst_imp, MultiModal.Formula.subst_and,
    MultiModal.Formula.subst_box, halive, subst_otherDeadConj]

/-- In any partial epistemic frame, `axiomNE` holds at world `x` iff at least one agent is alive
in `x`. -/
@[simp]
theorem PartialEpistemicFrame.kripkeSatisfies_axiomNE_iff [Fintype A]
    (M : PartialEpistemicFrame.{u, w} A) (V : P → Set M.World) (x : M.World) :
    (axiomNE : MultiModal.Formula A P).KripkeSatisfies M.rel V x ↔ ∃ a : A, a ∈ M.alive x := by
  rw [axiomNE_def, MultiModal.Formula.kripkeSatisfies_disjList]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and, M.kripkeSatisfies_aliveFormula_iff]

/-- In any partial epistemic frame, `otherDeadConj a` holds at world `x` iff every agent `b ≠ a`
is dead in `x`. -/
@[simp]
theorem PartialEpistemicFrame.kripkeSatisfies_otherDeadConj_iff [Fintype A]
    (M : PartialEpistemicFrame.{u, w} A) (V : P → Set M.World) (x : M.World) (a : A) :
    (otherDeadConj a : MultiModal.Formula A P).KripkeSatisfies M.rel V x ↔
      ∀ b : A, b ≠ a → b ∈ M.dead x := by
  rw [otherDeadConj_def, MultiModal.Formula.kripkeSatisfies_conjList]
  refine ⟨fun h b hba ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hmem : b ∈ @Finset.erase A (Classical.decEq A) Finset.univ a :=
      @Finset.mem_erase_of_ne_of_mem A (Classical.decEq A) _ _ _ hba (Finset.mem_univ b)
    exact (M.kripkeSatisfies_deadFormula_iff V x b).mp
      (h (deadFormula b) (List.mem_map_of_mem (Finset.mem_toList.mpr hmem)))
  · rcases List.mem_map.mp hφ with ⟨b, hb, rfl⟩
    have hba : b ≠ a :=
      ((@Finset.mem_erase A (Classical.decEq A) _ _ _).mp (Finset.mem_toList.mp hb)).1
    exact (M.kripkeSatisfies_deadFormula_iff V x b).mpr (h b hba)

/-- The normal multimodal logic $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$. -/
noncomputable def logicKB4NESA (A : Type u) [Fintype A] (P : Type v) :
    Set (MultiModal.Formula A P) :=
  MultiModal.normalLogicClosure
    (kb4AxiomSet A P ∪ {axiomNE} ∪
      { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomSA a φ })

lemma logicKB4NESA_def (A : Type u) [Fintype A] (P : Type v) :
    logicKB4NESA A P =
      MultiModal.normalLogicClosure
        (kb4AxiomSet A P ∪ {axiomNE} ∪
          { χ | ∃ (a : A) (φ : MultiModal.Formula A P), χ = axiomSA a φ }) := (rfl)

/-- `logicKB4NESA A P` is a normal multimodal logic. -/
theorem isNormalLogic_logicKB4NESA (A : Type u) [Fintype A] (P : Type v) :
    MultiModal.IsNormalLogic (logicKB4NESA A P) :=
  MultiModal.isNormalLogic_normalLogicClosure _

/-- `logicKB4 A P` is contained in `logicKB4NESA A P`. -/
theorem logicKB4_subset_logicKB4NESA [Fintype A] :
    logicKB4 A P ⊆ logicKB4NESA A P :=
  MultiModal.normalLogicClosure_mono (Set.subset_union_left.trans Set.subset_union_left)

/-- `kb4AxiomSet A P` is contained in `logicKB4NESA A P`. -/
theorem kb4AxiomSet_subset_logicKB4NESA [Fintype A] :
    kb4AxiomSet A P ⊆ logicKB4NESA A P :=
  kb4AxiomSet_subset_logicKB4.trans logicKB4_subset_logicKB4NESA

/-- `axiomNE` belongs to `logicKB4NESA A P`. -/
theorem axiomNE_mem_logicKB4NESA [Fintype A] :
    (axiomNE : MultiModal.Formula A P) ∈ logicKB4NESA A P :=
  MultiModal.subset_normalLogicClosure _ (Or.inl (Or.inr rfl))

/-- Every instance `axiomSA a φ` belongs to `logicKB4NESA A P`. -/
theorem axiomSA_mem_logicKB4NESA [Fintype A] (a : A) (φ : MultiModal.Formula A P) :
    axiomSA a φ ∈ logicKB4NESA A P :=
  MultiModal.subset_normalLogicClosure _ (Or.inr ⟨a, φ, rfl⟩)

/-- One-world partial epistemic frame with empty relations (all agents dead), witnessing
unprovability of $\mathbf{NE}$ in $\mathbf{KB4_n}$. -/
@[expose] def emptyRelPEFrame (A : Type u) : PartialEpistemicFrame.{u, 0} A where
  World := Unit
  rel _ := ∅
  isSymm_rel _ := ⟨by simp⟩
  isTrans_rel _ := ⟨by simp⟩

/-- Axiom $\mathbf{NE}$ is not provable in $\mathbf{KB4_n}$. -/
theorem axiomNE_notMem_logicKB4 [Fintype A] :
    (axiomNE : MultiModal.Formula A P) ∉ logicKB4 A P := by
  intro hmem
  have hsat := soundness_logicKB4_partialEpistemicFrame hmem (emptyRelPEFrame A)
    (fun _ : P ↦ ∅) ()
  rcases ((emptyRelPEFrame A).kripkeSatisfies_axiomNE_iff (fun _ : P ↦ ∅) ()).mp hsat with ⟨a, ha⟩
  exact ((emptyRelPEFrame A).mem_alive_iff.mp ha)

/-- In a proper partial epistemic frame, if all agents other than `a` are dead in world `x`, then
the only world `a`-accessible from `x` is `x` itself. -/
theorem eq_of_isProper_of_alive_subset_singleton {M : PartialEpistemicFrame.{u, w} A}
    (hM : M.IsProper) {x u : M.World} {a : A} (hdead : ∀ b : A, b ≠ a → b ∈ M.dead x)
    (hxu : (x, u) ∈ M.rel a) : u = x := by
  by_contra hne
  rw [M.isProper_def] at hM
  obtain ⟨b, hb_alive, hb_dist⟩ := hM x u
  by_cases hba : b = a
  · subst hba
    exact hb_dist (Ne.symm hne) hxu
  · exact (M.mem_dead_iff.mp (hdead b hba)) (M.mem_alive_iff.mp hb_alive)

/-- Soundness of $\mathbf{NE}$ on any proper partial epistemic frame. -/
theorem kripkeValidOnFrame_axiomNE_of_isProper [Fintype A] {M : PartialEpistemicFrame.{u, w} A}
    (hM : M.IsProper) : (axiomNE : MultiModal.Formula A P).KripkeValidOnFrame M.rel :=
  fun V x ↦ (M.kripkeSatisfies_axiomNE_iff V x).mpr (M.exists_alive_of_isProper hM x)

/-- Soundness of $\mathbf{SA}_a(\varphi)$ on every proper partial epistemic frame. -/
theorem kripkeValidOnFrame_axiomSA_of_isProper [Fintype A]
    {M : PartialEpistemicFrame.{u, w} A} (hM : M.IsProper) (a : A)
    (φ : MultiModal.Formula A P) :
    (axiomSA a φ).KripkeValidOnFrame M.rel := fun V x ↦ by
  rw [axiomSA_def, MultiModal.Formula.kripkeSatisfies_imp,
    MultiModal.Formula.kripkeSatisfies_and, M.kripkeSatisfies_aliveFormula_iff,
    M.kripkeSatisfies_otherDeadConj_iff, MultiModal.Formula.kripkeSatisfies_imp,
    MultiModal.Formula.kripkeSatisfies_box]
  rintro ⟨-, hdead⟩ hφ u hxu
  obtain rfl := eq_of_isProper_of_alive_subset_singleton hM hdead hxu
  exact hφ

/-- Soundness of $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ with respect to all
proper partial epistemic frames. -/
theorem soundness_logicKB4NESA_properPEFrame [Fintype A] {φ : MultiModal.Formula A P}
    (hφ : φ ∈ logicKB4NESA A P) (M : PartialEpistemicFrame.ProperPEFrame.{u, w} A)
    (V : P → Set M.obj.World) (x : M.obj.World) :
    φ.KripkeSatisfies M.obj.rel V x := by
  refine MultiModal.normalLogicClosure_minimal ?_
    (MultiModal.isNormalLogic_kripkeFrameLogic M.obj.rel) hφ V x
  rintro _ ((h | rfl) | ⟨a, ψ, rfl⟩)
  · exact kb4AxiomSet_subset_kripkeFrameLogic M.obj h
  · exact kripkeValidOnFrame_axiomNE_of_isProper M.property
  · exact kripkeValidOnFrame_axiomSA_of_isProper M.property a ψ

/-- Concrete 2-world partial epistemic frame on `Bool` where `a₀` relates both worlds and all
other agents are dead everywhere; validates `kb4AxiomSet` and `axiomNE` while refuting
`axiomSA a₀ (.var p)`. -/
@[expose] noncomputable def twoWorldSingleAgentPEFrame (a₀ : A) :
    PartialEpistemicFrame.{u, 0} A where
  World := Bool
  rel b := by classical exact if b = a₀ then Set.univ else ∅
  isSymm_rel b := by classical split_ifs <;> exact ⟨by simp⟩
  isTrans_rel b := by classical split_ifs <;> exact ⟨by simp⟩

@[simp]
theorem twoWorldSingleAgentPEFrame_rel_self (a₀ : A) :
    (twoWorldSingleAgentPEFrame a₀).rel a₀ = Set.univ := by
  classical
  change (if a₀ = a₀ then Set.univ else ∅) = Set.univ
  exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)

theorem twoWorldSingleAgentPEFrame_rel_ne {a₀ b : A} (h : b ≠ a₀) :
    (twoWorldSingleAgentPEFrame a₀).rel b = ∅ := by
  classical
  change (if b = a₀ then Set.univ else ∅) = ∅
  exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)

/-- On `twoWorldSingleAgentPEFrame a₀`, `axiomSA a₀ (.var p)` fails at `true` under `{true}`. -/
theorem not_kripkeSatisfies_axiomSA_twoWorldSingleAgentPEFrame [Fintype A] (a₀ : A) (p : P) :
    ¬ (axiomSA a₀ (.var p) : MultiModal.Formula A P).KripkeSatisfies
        (twoWorldSingleAgentPEFrame a₀).rel (fun _ ↦ { w : Bool | w = true }) true := by
  intro hsat
  rw [axiomSA_def] at hsat
  have ha₀ : a₀ ∈ (twoWorldSingleAgentPEFrame a₀).alive true :=
    (twoWorldSingleAgentPEFrame a₀).mem_alive_iff.mpr (by simp)
  have hdead : ∀ b : A, b ≠ a₀ → b ∈ (twoWorldSingleAgentPEFrame a₀).dead true := fun b hb ↦
    (twoWorldSingleAgentPEFrame a₀).mem_dead_iff.mpr
      (by rw [twoWorldSingleAgentPEFrame_rel_ne hb]; exact Set.notMem_empty _)
  have hand : ((aliveFormula a₀).and (otherDeadConj a₀) :
      MultiModal.Formula A P).KripkeSatisfies (twoWorldSingleAgentPEFrame a₀).rel
        (fun _ ↦ { w : Bool | w = true }) true :=
    MultiModal.Formula.kripkeSatisfies_and.mpr
      ⟨((twoWorldSingleAgentPEFrame a₀).kripkeSatisfies_aliveFormula_iff _ true a₀).mpr ha₀,
        ((twoWorldSingleAgentPEFrame a₀).kripkeSatisfies_otherDeadConj_iff _ true a₀).mpr hdead⟩
  have himp := (MultiModal.Formula.kripkeSatisfies_imp.mp hsat) hand
  have hbox := (MultiModal.Formula.kripkeSatisfies_imp.mp himp)
    (MultiModal.Formula.kripkeSatisfies_var.mpr rfl)
  have hrel : (true, false) ∈ (twoWorldSingleAgentPEFrame a₀).rel a₀ := by
    rw [twoWorldSingleAgentPEFrame_rel_self]; trivial
  have hfalse := MultiModal.Formula.kripkeSatisfies_var.mp
    (MultiModal.Formula.kripkeSatisfies_box.mp hbox false hrel)
  exact Bool.false_ne_true hfalse

/-- `axiomSA a₀ (.var p)` is not provable in $\mathbf{KB4_n} + \mathbf{NE}$. -/
theorem axiomSA_var_notMem_logicKB4_add_NE [Fintype A] (a₀ : A) (p : P) :
    axiomSA a₀ (.var p) ∉ MultiModal.normalLogicClosure (kb4AxiomSet A P ∪ {axiomNE}) := by
  intro hmem
  have hsub : MultiModal.normalLogicClosure (kb4AxiomSet A P ∪ {axiomNE}) ⊆
      MultiModal.kripkeFrameLogic (twoWorldSingleAgentPEFrame a₀).rel := by
    refine MultiModal.normalLogicClosure_minimal ?_
      (MultiModal.isNormalLogic_kripkeFrameLogic (twoWorldSingleAgentPEFrame a₀).rel)
    rintro _ (h | rfl)
    · exact kb4AxiomSet_subset_kripkeFrameLogic (twoWorldSingleAgentPEFrame a₀) h
    · intro V w
      rw [(twoWorldSingleAgentPEFrame a₀).kripkeSatisfies_axiomNE_iff]
      exact ⟨a₀, (twoWorldSingleAgentPEFrame a₀).mem_alive_iff.mpr (by simp)⟩
  exact not_kripkeSatisfies_axiomSA_twoWorldSingleAgentPEFrame a₀ p (hsub hmem _ true)

/-- `axiomSA a₀ (.var p)` is not provable in $\mathbf{KB4_n}$. -/
theorem axiomSA_var_notMem_logicKB4 [Fintype A] (a₀ : A) (p : P) :
    axiomSA a₀ (.var p) ∉ logicKB4 A P := fun hmem ↦
  axiomSA_var_notMem_logicKB4_add_NE a₀ p
    (MultiModal.normalLogicClosure_mono Set.subset_union_left hmem)

end ProperFramesAndIndependence

/-! ### Alternating-Path Unravelling and Proper Completeness -/

section CompletenessKB4NESA

variable {A : Type u} {P : Type v}

private inductive RawUnravelPath (M : PartialEpistemicFrame.{u, w} A) : Type (max u w)
  | base (w₀ : M.World) : RawUnravelPath M
  | step (h : RawUnravelPath M) (a : A) (w' : M.World) : RawUnravelPath M

private def RawUnravelPath.rawLast {M : PartialEpistemicFrame.{u, w} A} :
    RawUnravelPath M → M.World
  | .base w₀ => w₀
  | .step _ _ w' => w'

private def RawUnravelPath.rawLastAgent {M : PartialEpistemicFrame.{u, w} A} :
    RawUnravelPath M → Option A
  | .base _ => none
  | .step _ a _ => some a

private def RawUnravelPath.rawLen {M : PartialEpistemicFrame.{u, w} A} :
    RawUnravelPath M → ℕ
  | .base _ => 0
  | .step h _ _ => h.rawLen + 1

private def IsValidRawUnravelPath {M : PartialEpistemicFrame.{u, w} A} :
    RawUnravelPath M → Prop
  | .base _ => True
  | .step h a w' =>
      IsValidRawUnravelPath h ∧ (h.rawLast, w') ∈ M.rel a ∧
        (∃ b ∈ M.alive h.rawLast, b ≠ a) ∧ h.rawLastAgent ≠ some a

private noncomputable def RawUnravelPath.rawRoot {M : PartialEpistemicFrame.{u, w} A} (a : A) :
    RawUnravelPath M → RawUnravelPath M
  | .base w₀ => .base w₀
  | .step h b w' => by classical exact if b = a then h else .step h b w'

private lemma isValidRawUnravelPath_rawRoot {M : PartialEpistemicFrame.{u, w} A} (a : A)
    {r : RawUnravelPath M} (hr : IsValidRawUnravelPath r) :
    IsValidRawUnravelPath (r.rawRoot a) := by
  cases r with
  | base _ => trivial
  | step h b w' =>
    classical
    dsimp [RawUnravelPath.rawRoot]
    split_ifs
    · exact hr.1
    · exact hr

private lemma rawLen_rawRoot_le {M : PartialEpistemicFrame.{u, w} A} (a : A)
    (r : RawUnravelPath M) : (r.rawRoot a).rawLen ≤ r.rawLen := by
  cases r with
  | base _ => exact le_rfl
  | step h b w' =>
    classical
    dsimp [RawUnravelPath.rawRoot]
    split_ifs
    · exact Nat.le_succ h.rawLen
    · exact le_rfl

/-- Alternating-path unravelling carrier of a partial epistemic frame `M`. -/
def UnravelPath (M : PartialEpistemicFrame.{u, w} A) : Type (max u w) :=
  { r : RawUnravelPath M // IsValidRawUnravelPath r }

namespace UnravelPath

variable {M : PartialEpistemicFrame.{u, w} A}

/-- Zero-step base path `(w₀)` at world `w₀`. -/
noncomputable def base (w₀ : M.World) : UnravelPath M :=
  ⟨.base w₀, trivial⟩

/-- Terminal world `w_k` of an unravelling path. -/
noncomputable def last (p : UnravelPath M) : M.World :=
  p.1.rawLast

/-- Optional last agent `a_k` of an unravelling path (`none` on base paths). -/
noncomputable def lastAgent (p : UnravelPath M) : Option A :=
  p.1.rawLastAgent

@[simp]
theorem last_base (w₀ : M.World) : (base w₀ : UnravelPath M).last = w₀ := (rfl)

@[simp]
theorem lastAgent_base (w₀ : M.World) : (base w₀ : UnravelPath M).lastAgent = none := (rfl)

/-- Canonical `a`-cluster root of an unravelling path, stripping the final step iff its label is
`a`. -/
noncomputable def root (a : A) (p : UnravelPath M) : UnravelPath M :=
  ⟨p.1.rawRoot a, isValidRawUnravelPath_rawRoot a p.2⟩

private lemma root_step_self {h : RawUnravelPath M} {a : A} {w' : M.World}
    (hr : IsValidRawUnravelPath (.step h a w')) :
    root a (⟨.step h a w', hr⟩ : UnravelPath M) = ⟨h, hr.1⟩ := by
  apply Subtype.ext
  classical
  dsimp [root, RawUnravelPath.rawRoot]
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]

private lemma root_eq_self_of_lastAgent_ne {a : A} {p : UnravelPath M}
    (hne : p.lastAgent ≠ some a) : p.root a = p := by
  rcases p with ⟨r, hr⟩
  apply Subtype.ext
  cases r with
  | base _ => rfl
  | step h b w' =>
    have hba : b ≠ a := fun heq ↦ hne (congrArg some heq)
    classical
    dsimp [root, RawUnravelPath.rawRoot]
    exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq hba)

private lemma root_last_rel {p : UnravelPath M} {a : A} (ha : a ∈ M.alive p.last) :
    ((p.root a).last, p.last) ∈ M.rel a := by
  have ha' : (p.last, p.last) ∈ M.rel a := M.mem_alive_iff.mp ha
  rcases p with ⟨r, hr⟩
  cases r with
  | base w₀ => exact ha'
  | step h b w' =>
    classical
    dsimp [root, last, RawUnravelPath.rawRoot]
    split_ifs with hba
    · subst hba; exact hr.2.1
    · exact ha'

end UnravelPath

/-- Alternating-path unravelled partial epistemic frame `U(M)` associated with `M`. -/
@[expose] noncomputable def unravelPEFrame (M : PartialEpistemicFrame.{u, w} A) :
    PartialEpistemicFrame.{u, max u w} A where
  World := UnravelPath M
  rel a := { p : UnravelPath M × UnravelPath M |
    a ∈ M.alive p.1.last ∧ a ∈ M.alive p.2.last ∧ p.1.root a = p.2.root a }
  isSymm_rel _ := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
  isTrans_rel _ := ⟨fun _ _ _ ⟨h1, _, h12⟩ ⟨_, h3, h23⟩ ↦ ⟨h1, h3, h12.trans h23⟩⟩

@[simp]
theorem unravelPEFrame_alive (M : PartialEpistemicFrame.{u, w} A) (p : UnravelPath M) :
    (unravelPEFrame M).alive p = M.alive p.last := by
  ext a
  simp [unravelPEFrame, PartialEpistemicFrame.mem_alive_iff]

/-- The endpoint projection `UnravelPath.last` from `unravelPEFrame M` to `M` is surjective. -/
theorem surjective_unravelPath_last (M : PartialEpistemicFrame.{u, w} A) :
    Function.Surjective (UnravelPath.last (M := M)) :=
  fun w ↦ ⟨UnravelPath.base w, rfl⟩

/-- When single-agent worlds in `M` have no distinct accessible worlds, `UnravelPath.last` is a
Kripke bounded morphism from `unravelPEFrame M` to `M`. -/
theorem isKripkeBoundedMorphism_unravelPEFrame_last {M : PartialEpistemicFrame.{u, w} A}
    (hSA : ∀ (w u : M.World) (a : A), (∀ b : A, b ≠ a → b ∈ M.dead w) →
      (w, u) ∈ M.rel a → u = w) :
    MultiModal.IsKripkeBoundedMorphism (unravelPEFrame M).rel M.rel UnravelPath.last where
  forth a p₁ p₂ hrel := by
    rcases hrel with ⟨ha₁, ha₂, hroot⟩
    have h1 := M.rel_symm (UnravelPath.root_last_rel ha₁)
    have h2 := UnravelPath.root_last_rel ha₂
    rw [← hroot] at h2
    exact M.rel_trans h1 h2
  back a p u hpu := by
    have ha_p : a ∈ M.alive p.last := M.mem_alive_iff.mpr (M.rel_refl_left hpu)
    have ha_u : a ∈ M.alive u := M.mem_alive_iff.mpr (M.rel_refl_right hpu)
    rcases p with ⟨r, hr⟩
    by_cases hlast : r.rawLastAgent = some a
    · cases r with
      | base _ => cases hlast
      | step h b w' =>
        injection hlast with hba; subst hba
        let q : UnravelPath M := ⟨.step h b u, hr.1, M.rel_trans hr.2.1 hpu, hr.2.2.1, hr.2.2.2⟩
        refine ⟨q, ⟨ha_p, ha_u, ?_⟩, rfl⟩
        rw [UnravelPath.root_step_self hr, UnravelPath.root_step_self q.2]
    · by_cases hmore : ∃ b ∈ M.alive r.rawLast, b ≠ a
      · let q : UnravelPath M := ⟨.step r a u, hr, hpu, hmore, hlast⟩
        refine ⟨q, ⟨ha_p, ha_u, ?_⟩, rfl⟩
        rw [UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨r, hr⟩) hlast,
          UnravelPath.root_step_self q.2]
      · push Not at hmore
        have hdead : ∀ b : A, b ≠ a → b ∈ M.dead r.rawLast := fun b hba ↦
          M.mem_dead_iff.mpr fun hbb ↦ hba (hmore b (M.mem_alive_iff.mpr hbb))
        have hu_eq : u = r.rawLast := hSA r.rawLast u a hdead hpu
        exact ⟨⟨r, hr⟩, ⟨ha_p, ha_p, rfl⟩, hu_eq.symm⟩

/-- If every world of `M` has an alive agent and single-agent worlds in `M` have no distinct
accessible worlds, then `unravelPEFrame M` is proper. -/
theorem isProper_unravelPEFrame {M : PartialEpistemicFrame.{u, w} A}
    (hNE : ∀ w : M.World, ∃ a : A, a ∈ M.alive w)
    (hSA : ∀ (w u : M.World) (a : A), (∀ b : A, b ≠ a → b ∈ M.dead w) →
      (w, u) ∈ M.rel a → u = w) :
    (unravelPEFrame M).IsProper := by
  rw [(unravelPEFrame M).isProper_def]
  intro p₁ p₂
  obtain ⟨a₀, ha₀⟩ := hNE p₁.last
  by_cases hp : p₁ = p₂
  · exact ⟨a₀, (unravelPEFrame_alive M p₁).symm ▸ ha₀, fun hne ↦ absurd hp hne⟩
  · by_contra hno
    push Not at hno
    have hall : ∀ a ∈ M.alive p₁.last, p₁.root a = p₂.root a := fun a ha ↦
      (hno a ((unravelPEFrame_alive M p₁).symm ▸ ha)).2.2.2
    have hroot₀ : p₁.root a₀ = p₂.root a₀ := hall a₀ ha₀
    rcases p₁ with ⟨r₁, hr₁⟩; rcases p₂ with ⟨r₂, hr₂⟩
    by_cases h1 : r₁.rawLastAgent = some a₀
    · cases r₁ with
      | base _ => cases h1
      | step h₁ c₁ w₁ =>
        injection h1 with hc₁; subst hc₁
        have hr₁_root := UnravelPath.root_step_self hr₁
        by_cases h2 : r₂.rawLastAgent = some c₁
        · cases r₂ with
          | base _ => cases h2
          | step h₂ c₂ w₂ =>
            injection h2 with hc₂; subst c₂
            have hh_eq : h₁ = h₂ := congrArg Subtype.val
              (hr₁_root.symm.trans (hroot₀.trans (UnravelPath.root_step_self hr₂)))
            subst hh_eq
            by_cases hmore : ∃ b ∈ M.alive w₁, b ≠ c₁
            · rcases hmore with ⟨b, hb_alive, hbc⟩
              have hb1 := UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨.step h₁ c₁ w₁, hr₁⟩)
                (fun h ↦ hbc (Option.some.inj h).symm)
              have hb2 := UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨.step h₁ c₁ w₂, hr₂⟩)
                (fun h ↦ hbc (Option.some.inj h).symm)
              exact hp (hb1.symm.trans ((hall b hb_alive).trans hb2))
            · push Not at hmore
              have hdead : ∀ b : A, b ≠ c₁ → b ∈ M.dead w₁ := fun b hbc ↦
                M.mem_dead_iff.mpr fun hbb ↦ hbc (hmore b (M.mem_alive_iff.mpr hbb))
              have hw_eq := hSA w₁ w₂ c₁ hdead (M.rel_trans (M.rel_symm hr₁.2.1) hr₂.2.1)
              subst hw_eq; exact hp rfl
        · have hh_eq : h₁ = r₂ := congrArg Subtype.val
            (hr₁_root.symm.trans (hroot₀.trans
              (UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨r₂, hr₂⟩) h2)))
          subst hh_eq
          by_cases hmore : ∃ b ∈ M.alive w₁, b ≠ c₁
          · rcases hmore with ⟨b, hb_alive, hbc⟩
            have hb1 := UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨.step h₁ c₁ w₁, hr₁⟩)
              (fun h ↦ hbc (Option.some.inj h).symm)
            have heq : h₁.rawLen + 1 = (h₁.rawRoot b).rawLen := by
              have h := hall b hb_alive
              rw [hb1] at h
              exact congrArg (fun q : UnravelPath M ↦ q.1.rawLen) h
            have hle := rawLen_rawRoot_le b h₁
            omega
          · push Not at hmore
            have hdead : ∀ b : A, b ≠ c₁ → b ∈ M.dead w₁ := fun b hbc ↦
              M.mem_dead_iff.mpr fun hbb ↦ hbc (hmore b (M.mem_alive_iff.mpr hbb))
            have hw_eq := hSA w₁ h₁.rawLast c₁ hdead (M.rel_symm hr₁.2.1)
            rcases hr₁.2.2.1 with ⟨b, hb_alive, hbc⟩
            rw [hw_eq] at hb_alive
            exact hbc (hmore b hb_alive)
    · have hr₁_root := UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨r₁, hr₁⟩) h1
      by_cases h2 : r₂.rawLastAgent = some a₀
      · cases r₂ with
        | base _ => cases h2
        | step h₂ c₂ w₂ =>
          injection h2 with hc₂; subst c₂
          have hh_eq : r₁ = h₂ := congrArg Subtype.val
            (hr₁_root.symm.trans (hroot₀.trans (UnravelPath.root_step_self hr₂)))
          subst hh_eq
          rcases hr₂.2.2.1 with ⟨b, hb_alive, hbc⟩
          have hb2 := UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨.step r₁ a₀ w₂, hr₂⟩)
            (fun h ↦ hbc (Option.some.inj h).symm)
          have heq : (r₁.rawRoot b).rawLen = r₁.rawLen + 1 := by
            have h := hall b hb_alive
            rw [hb2] at h
            exact congrArg (fun q : UnravelPath M ↦ q.1.rawLen) h
          have hle := rawLen_rawRoot_le b r₁
          omega
      · exact hp (hr₁_root.symm.trans
          (hroot₀.trans (UnravelPath.root_eq_self_of_lastAgent_ne (p := ⟨r₂, hr₂⟩) h2)))

/-- Canonical partial epistemic frame of `logicKB4NESA A P`. -/
@[expose] noncomputable def canonicalKB4NESAPEFrame (A : Type u) [Fintype A] (P : Type v) :
    PartialEpistemicFrame.{u, max u v} A :=
  canonicalPEFrameOfSubset (isNormalLogic_logicKB4NESA A P)
    kb4AxiomSet_subset_logicKB4NESA

private lemma canonicalKB4NESAPEFrame_exists_alive [Fintype A]
    (Γ : (canonicalKB4NESAPEFrame A P).World) :
    ∃ a : A, a ∈ (canonicalKB4NESAPEFrame A P).alive Γ := by
  have hΛ := isNormalLogic_logicKB4NESA A P
  have hmem : (axiomNE : MultiModal.Formula A P) ∈ Γ.1 :=
    Γ.subset_of_isNormalLogic hΛ axiomNE_mem_logicKB4NESA
  exact ((canonicalKB4NESAPEFrame A P).kripkeSatisfies_axiomNE_iff _ Γ).mp
    ((MultiModal.truth_lemma hΛ axiomNE Γ).mpr hmem)

private lemma canonicalKB4NESAPEFrame_single_agent_eq [Fintype A]
    (Γ Δ : (canonicalKB4NESAPEFrame A P).World) (a : A)
    (hdead : ∀ b : A, b ≠ a → b ∈ (canonicalKB4NESAPEFrame A P).dead Γ)
    (hrel : (Γ, Δ) ∈ (canonicalKB4NESAPEFrame A P).rel a) :
    Δ = Γ := by
  have hΛ := isNormalLogic_logicKB4NESA A P
  have ha_alive : a ∈ (canonicalKB4NESAPEFrame A P).alive Γ :=
    (canonicalKB4NESAPEFrame A P).mem_alive_iff.mpr
      ((canonicalKB4NESAPEFrame A P).rel_refl_left hrel)
  have halive_mem : (aliveFormula a : MultiModal.Formula A P) ∈ Γ.1 :=
    (MultiModal.truth_lemma hΛ (aliveFormula a) Γ).mp
      (((canonicalKB4NESAPEFrame A P).kripkeSatisfies_aliveFormula_iff _ Γ a).mpr ha_alive)
  have hdead_mem : (otherDeadConj a : MultiModal.Formula A P) ∈ Γ.1 :=
    (MultiModal.truth_lemma hΛ (otherDeadConj a) Γ).mp
      (((canonicalKB4NESAPEFrame A P).kripkeSatisfies_otherDeadConj_iff _ Γ a).mpr hdead)
  have hand_mem : ((aliveFormula a).and (otherDeadConj a) : MultiModal.Formula A P) ∈ Γ.1 :=
    (Γ.and_mem_iff hΛ _ _).mpr ⟨halive_mem, hdead_mem⟩
  have hsub : Γ.1 ⊆ Δ.1 := fun ψ hψ ↦ by
    have hsa : axiomSA a ψ ∈ Γ.1 :=
      Γ.subset_of_isNormalLogic hΛ (axiomSA_mem_logicKB4NESA a ψ)
    rw [axiomSA_def] at hsa
    exact hrel ψ (Γ.mp hΛ hψ (Γ.mp hΛ hand_mem hsa))
  exact MultiModal.MaxConsistent.ext (Γ.maximal Δ.consistent hsub)

/-- Soundness and completeness of $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$
with respect to proper partial epistemic frames. -/
theorem mem_logicKB4NESA_iff_validOnProperPEFrames [Fintype A]
    (φ : MultiModal.Formula A P) :
    φ ∈ logicKB4NESA A P ↔
      ∀ (M : PartialEpistemicFrame.ProperPEFrame.{u, max u v} A) (V : P → Set M.obj.World)
          (w : M.obj.World), φ.KripkeSatisfies M.obj.rel V w := by
  refine ⟨fun hφ M V w ↦ soundness_logicKB4NESA_properPEFrame hφ M V w, fun hall ↦ ?_⟩
  have hΛ := isNormalLogic_logicKB4NESA A P
  refine (MultiModal.canonical_completeness hΛ φ).mpr fun Γ ↦ ?_
  let M_c := canonicalKB4NESAPEFrame A P
  let U : PartialEpistemicFrame.ProperPEFrame.{u, max u v} A :=
    ⟨unravelPEFrame M_c, isProper_unravelPEFrame canonicalKB4NESAPEFrame_exists_alive
      canonicalKB4NESAPEFrame_single_agent_eq⟩
  have hbm := isKripkeBoundedMorphism_unravelPEFrame_last
    (M := M_c) canonicalKB4NESAPEFrame_single_agent_eq
  have hsat := hall U
    (fun p ↦ UnravelPath.last ⁻¹' MultiModal.canonicalVal (logicKB4NESA A P) p)
    (UnravelPath.base Γ)
  exact (hbm.satisfies_iff (MultiModal.canonicalVal (logicKB4NESA A P))
    (UnravelPath.base Γ) φ).mp hsat

end CompletenessKB4NESA

end Papers.arxiv_2108_10293
