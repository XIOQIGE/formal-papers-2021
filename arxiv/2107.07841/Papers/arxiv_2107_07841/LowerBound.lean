module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.GoelLowerBound

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Pass Streaming Lower Bound for Greedy-First Algorithms (`thm:CC_lower`, `thm:lb`)

Formalization of Section 3.2.2 (`fig:lambda+`, `thm:CC_lower`, and Theorem 1 `thm:lb`,
main.tex:373–414) of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms
for Maximum Bipartite Matching* (`arXiv:2107.07841`), proving both the one-way communication
lower bound over `λ⁺` and the two-pass greedy-first streaming space lower bound unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `LambdaPlusSetup`: data of the augmented hard distribution `λ⁺` with fixed maximal matching
  `P = M₀ ∪ M₀' ∪ F` (Figure `fig:lambda+`, main.tex:377–390).
- `LambdaPlusSetup.reduceProtocol`: Bob-side reduction from a protocol on `λ⁺` to a protocol
  on `λ`.

## Main results

- `LambdaPlusSetup.isMaximalMatching_fixedP`: `P` is a maximal matching in every `G⁺ ~ λ⁺`.
- `LambdaPlusSetup.exists_bob_matching_ge`: Bob-side replacement bound `|M_out⁺| - |F| ≤ |M̃|`.
- `two_pass_cc_lower_bound`: Theorem (`thm:CC_lower`, main.tex:393–409).
- `yao_averaging_exists`: Yao's averaging principle for `PMF` over algorithms.
- `two_pass_greedy_streaming_lower_bound`: Theorem 1 (`thm:lb`, main.tex:192–194 & 412–414).
-/

public section

namespace Papers.arxiv_2107_07841

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### 1. Hard Distribution `λ⁺` and Two-Pass Communication Lower Bound (`thm:CC_lower`) -/

/-- Configuration of Konrad–Naidu's augmented hard input distribution `λ⁺` (Figure `fig:lambda+`,
main.tex:377–390), built from a `LambdaSetup L` together with a fixed near-perfect matching
`M₀ ∪ M₀'` (disjoint from all `L.M i` and mutually induced with them) completed by `F` to a
perfect matching `P = M₀ ∪ M₀' ∪ F` on `A × B`. -/
structure LambdaPlusSetup (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    extends LambdaSetup A B where
  /-- Fixed near-perfect matching `M₀ ∪ M₀'` from the RS graph (size `2 r`). -/
  nearPerfect : Finset (A × B)
  /-- Completion edges `F` so that `P = nearPerfect ∪ F` is a perfect matching on `A × B`. -/
  completionF : Finset (A × B)
  /-- `nearPerfect` is disjoint from `completionF`. -/
  hNP_disj_F : Disjoint nearPerfect completionF
  /-- `P = nearPerfect ∪ F` is a matching on `A × B`. -/
  hP_match : (⟨nearPerfect ∪ completionF⟩ : BipartiteGraph A B).IsMatching
    (nearPerfect ∪ completionF)
  /-- `P` covers every vertex of `A` and `B` (`|P| = N`). -/
  hP_perfect : (nearPerfect ∪ completionF).card = N
  /-- Key RS-graph inducedness property: no edge of `nearPerfect` has both endpoints covered by
  `M s` (since `M s` is an induced matching in `G_RS`, main.tex:403). -/
  hNP_cross : ∀ (s : Fin t), ∀ e ∈ nearPerfect,
    e.1 ∉ BipartiteGraph.leftVerts (M s) ∨ e.2 ∉ BipartiteGraph.rightVerts (M s)

namespace LambdaPlusSetup

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The fixed perfect matching `P = M₀ ∪ M₀' ∪ F` lifted into `(A ⊕ X) × (B ⊕ Y)`. -/
@[expose]
def fixedP (LP : LambdaPlusSetup A B) :
    Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r))) :=
  (LP.nearPerfect ∪ LP.completionF).map ⟨LambdaSetup.liftEdge, LambdaSetup.liftEdge_injective⟩

/-- Cardinality of the fixed perfect matching `LP.fixedP` is `LP.N`. -/
theorem card_fixedP (LP : LambdaPlusSetup A B) : LP.fixedP.card = LP.N := by
  rw [fixedP, Finset.card_map]
  exact LP.hP_perfect

/-- The augmented input graph `G⁺ = G ∪ P` sampled from `λ⁺`. -/
@[expose]
def graphPlus (LP : LambdaPlusSetup A B) (a : LP.AliceInput) (s : Fin LP.t) :
    BipartiteGraph (A ⊕ Fin (LP.N - LP.r)) (B ⊕ Fin (LP.N - LP.r)) :=
  ⟨LP.edgesE1 a ∪ LP.edgesE2 s ∪ LP.fixedP⟩

/-- Success predicate for a matching `M_out⁺` to be a `ρ`-approximation on `G⁺ ~ λ⁺`. -/
def ApproximatesPlus (LP : LambdaPlusSetup A B) (ρ : ℝ) (a : LP.AliceInput) (s : Fin LP.t)
    (M_out : Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))) : Prop :=
  (LP.graphPlus a s).IsMatching M_out ∧
    ρ * ((LP.graphPlus a s).matchingNumber : ℝ) ≤ (M_out.card : ℝ)

/-- Logical characterization of `LambdaPlusSetup.ApproximatesPlus`. -/
theorem approximatesPlus_iff {LP : LambdaPlusSetup A B} {ρ : ℝ} {a : LP.AliceInput} {s : Fin LP.t}
    {M_out : Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))} :
    LP.ApproximatesPlus ρ a s M_out ↔
      (LP.graphPlus a s).IsMatching M_out ∧
        ρ * ((LP.graphPlus a s).matchingNumber : ℝ) ≤ (M_out.card : ℝ) :=
  Iff.rfl

/-- `fixedP` is a **maximal matching** in every graph `G⁺ ~ λ⁺` (main.tex:296). -/
theorem isMaximalMatching_fixedP (LP : LambdaPlusSetup A B) (a : LP.AliceInput) (s : Fin LP.t) :
    (LP.graphPlus a s).IsMaximalMatching LP.fixedP := by
  have hPm := BipartiteGraph.isMatching_iff.mp LP.hP_match
  have hP_cardA : (BipartiteGraph.leftVerts (LP.nearPerfect ∪ LP.completionF)).card =
      Fintype.card A := by
    rw [LP.hP_match.card_leftVerts, LP.hP_perfect, LP.cardA]
  have hP_cardB : (BipartiteGraph.rightVerts (LP.nearPerfect ∪ LP.completionF)).card =
      Fintype.card B := by
    rw [LP.hP_match.card_rightVerts, LP.hP_perfect, LP.cardB]
  have hP_allA : ∀ u : A, u ∈ BipartiteGraph.leftVerts (LP.nearPerfect ∪ LP.completionF) := by
    have heq := Finset.eq_univ_of_card _ hP_cardA
    intro u; rw [heq]; exact Finset.mem_univ u
  have hP_allB : ∀ v : B, v ∈ BipartiteGraph.rightVerts (LP.nearPerfect ∪ LP.completionF) := by
    have heq := Finset.eq_univ_of_card _ hP_cardB
    intro v; rw [heq]; exact Finset.mem_univ v
  rw [BipartiteGraph.isMaximalMatching_iff]
  refine ⟨BipartiteGraph.isMatching_iff.mpr ⟨Finset.subset_union_right, ?_, ?_⟩, ?_⟩
  · intro e₁ h₁ e₂ h₂ ha
    rcases Finset.mem_map.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨p₂, hp₂, rfl⟩
    exact congrArg LambdaSetup.liftEdge (hPm.2.1 p₁ hp₁ p₂ hp₂ (Sum.inl.inj ha))
  · intro e₁ h₁ e₂ h₂ hb
    rcases Finset.mem_map.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨p₂, hp₂, rfl⟩
    exact congrArg LambdaSetup.liftEdge (hPm.2.2 p₁ hp₁ p₂ hp₂ (Sum.inl.inj hb))
  · intro e he
    rcases Finset.mem_union.mp he with hG | hP
    · rcases Finset.mem_union.mp hG with hE1 | hE2
      · rcases Finset.mem_biUnion.mp hE1 with ⟨i, _, hi⟩
        rcases Finset.mem_map.mp hi with ⟨⟨u, v⟩, _, rfl⟩
        obtain ⟨v', hv'⟩ := BipartiteGraph.mem_leftVerts_iff.mp (hP_allA u)
        exact Or.inl (BipartiteGraph.mem_leftVerts_iff.mpr
          ⟨Sum.inl v', Finset.mem_map.mpr ⟨(u, v'), hv', rfl⟩⟩)
      · rcases Finset.mem_union.mp hE2 with hX | hY
        · rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
          obtain ⟨u', hu'⟩ := BipartiteGraph.mem_rightVerts_iff.mp (hP_allB (LP.eX s x).1)
          exact Or.inr (BipartiteGraph.mem_rightVerts_iff.mpr
            ⟨Sum.inl u', Finset.mem_map.mpr ⟨(u', (LP.eX s x).1), hu', rfl⟩⟩)
        · rcases Finset.mem_image.mp hY with ⟨y, _, rfl⟩
          obtain ⟨v', hv'⟩ := BipartiteGraph.mem_leftVerts_iff.mp (hP_allA (LP.eY s y).1)
          exact Or.inl (BipartiteGraph.mem_leftVerts_iff.mpr
            ⟨Sum.inl v', Finset.mem_map.mpr ⟨((LP.eY s y).1, v'), hv', rfl⟩⟩)
    · exact Or.inl (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, hP⟩)

/-- **Reduction lemma (proof of Theorem `thm:CC_lower`, main.tex:403)**: Given any valid matching
`M_out⁺` in `G⁺ = LP.graphPlus a s`, there exists a valid matching `\tilde{M}` inside
`E₂(s) ∪ (M_out⁺ \ P)` (which is a subset of `G.edges` computable solely by Bob!) of size at
least `|M_out⁺| - |F|`. -/
theorem exists_bob_matching_ge (LP : LambdaPlusSetup A B) (a : LP.AliceInput) (s : Fin LP.t)
    {M_out : Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))}
    (hM : (LP.graphPlus a s).IsMatching M_out) :
    ∃ Mtilde : Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r))),
      (⟨LP.edgesE2 s ∪ (M_out \ LP.fixedP)⟩ :
        BipartiteGraph (A ⊕ Fin (LP.N - LP.r)) (B ⊕ Fin (LP.N - LP.r))).IsMatching Mtilde ∧
      M_out.card ≤ Mtilde.card + LP.completionF.card := by
  classical
  have hM' := BipartiteGraph.isMatching_iff.mp hM
  let kept := M_out \ LP.fixedP
  let npLifted := LP.nearPerfect.map
    ⟨LambdaSetup.liftEdge (d := LP.N - LP.r), LambdaSetup.liftEdge_injective⟩
  let fLifted := LP.completionF.map
    ⟨LambdaSetup.liftEdge (d := LP.N - LP.r), LambdaSetup.liftEdge_injective⟩
  let toReplace := M_out ∩ npLifted
  have hex_rep : ∀ e ∈ toReplace,
      ∃ e' ∈ LP.edgesE2 s,
        (e'.1 = e.1 ∧ ∃ y, e'.2 = Sum.inr y) ∨ (e'.2 = e.2 ∧ ∃ x, e'.1 = Sum.inr x) := by
    intro e he
    have heNP := (Finset.mem_inter.mp he).2
    rcases Finset.mem_map.mp heNP with ⟨⟨u, v⟩, huv, rfl⟩
    rcases LP.hNP_cross s (u, v) huv with hu | hv
    · let y := (LP.eY s).symm ⟨u, hu⟩
      have hy : (LP.eY s y).1 = u := congrArg Subtype.val ((LP.eY s).apply_symm_apply ⟨u, hu⟩)
      refine ⟨(Sum.inl u, Sum.inr y), Finset.mem_union_right _ ?_, Or.inl ⟨rfl, y, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, by rw [hy]⟩
    · let x := (LP.eX s).symm ⟨v, hv⟩
      have hx : (LP.eX s x).1 = v := congrArg Subtype.val ((LP.eX s).apply_symm_apply ⟨v, hv⟩)
      refine ⟨(Sum.inr x, Sum.inl v), Finset.mem_union_left _ ?_, Or.inr ⟨rfl, x, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by rw [hx]⟩
  let repEdge : ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r))) →
      ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r))) := fun e =>
    if h : e ∈ toReplace then (hex_rep e h).choose else e
  have hrep_spec : ∀ e (he : e ∈ toReplace),
      repEdge e ∈ LP.edgesE2 s ∧
        (((repEdge e).1 = e.1 ∧ ∃ y, (repEdge e).2 = Sum.inr y) ∨
         ((repEdge e).2 = e.2 ∧ ∃ x, (repEdge e).1 = Sum.inr x)) := by
    intro e he
    simp only [repEdge, he, ↓reduceDIte]
    exact (hex_rep e he).choose_spec
  let replaced := toReplace.image repEdge
  let Mtilde := kept ∪ replaced
  have hE2_match :
      (LP.edgesE2 s ⊆ (LP.graphPlus a s).edges) ∧
      (∀ e₁ ∈ LP.edgesE2 s, ∀ e₂ ∈ LP.edgesE2 s, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ LP.edgesE2 s, ∀ e₂ ∈ LP.edgesE2 s, e₁.2 = e₂.2 → e₁ = e₂) := by
    refine ⟨(Finset.subset_union_right).trans Finset.subset_union_left, ?_, ?_⟩
    · intro e₁ h₁ e₂ h₂ ha
      rcases Finset.mem_union.mp h₁ with hx₁ | hy₁ <;>
        rcases Finset.mem_union.mp h₂ with hx₂ | hy₂
      · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
        have hx : x₁ = x₂ := Sum.inr.inj ha; subst hx; rfl
      · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
        exact False.elim (Sum.inr_ne_inl ha)
      · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
        exact False.elim (Sum.inl_ne_inr ha)
      · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
        have hy : y₁ = y₂ := (LP.eY s).injective (Subtype.ext (Sum.inl.inj ha)); subst hy; rfl
    · intro e₁ h₁ e₂ h₂ hb
      rcases Finset.mem_union.mp h₁ with hx₁ | hy₁ <;>
        rcases Finset.mem_union.mp h₂ with hx₂ | hy₂
      · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
        have hx : x₁ = x₂ := (LP.eX s).injective (Subtype.ext (Sum.inl.inj hb)); subst hx; rfl
      · rcases Finset.mem_image.mp hx₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
        exact False.elim (Sum.inl_ne_inr hb)
      · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨x₂, _, rfl⟩
        exact False.elim (Sum.inr_ne_inl hb)
      · rcases Finset.mem_image.mp hy₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨y₂, _, rfl⟩
        have hy : y₁ = y₂ := Sum.inr.inj hb; subst hy; rfl
  have hGplus_inr1 : ∀ e ∈ (LP.graphPlus a s).edges, ∀ x, e.1 = Sum.inr x → e ∈ LP.edgesE2 s := by
    intro e he x hx
    rcases Finset.mem_union.mp he with hG | hP
    · rcases Finset.mem_union.mp hG with hE1 | hE2
      · rcases Finset.mem_biUnion.mp hE1 with ⟨i, _, hi⟩
        rcases Finset.mem_map.mp hi with ⟨⟨u, v⟩, _, rfl⟩
        exact False.elim (Sum.inl_ne_inr hx)
      · exact hE2
    · rcases Finset.mem_map.mp hP with ⟨⟨u, v⟩, _, rfl⟩
      exact False.elim (Sum.inl_ne_inr hx)
  have hGplus_inr2 : ∀ e ∈ (LP.graphPlus a s).edges, ∀ y, e.2 = Sum.inr y → e ∈ LP.edgesE2 s := by
    intro e he y hy
    rcases Finset.mem_union.mp he with hG | hP
    · rcases Finset.mem_union.mp hG with hE1 | hE2
      · rcases Finset.mem_biUnion.mp hE1 with ⟨i, _, hi⟩
        rcases Finset.mem_map.mp hi with ⟨⟨u, v⟩, _, rfl⟩
        exact False.elim (Sum.inl_ne_inr hy)
      · exact hE2
    · rcases Finset.mem_map.mp hP with ⟨⟨u, v⟩, _, rfl⟩
      exact False.elim (Sum.inl_ne_inr hy)
  have hrep_inj : Set.InjOn repEdge toReplace := by
    intro e₁ h₁ e₂ h₂ hEq
    rcases (hrep_spec e₁ h₁).2 with ⟨h11, y₁, h12⟩ | ⟨h12, x₁, h11⟩ <;>
      rcases (hrep_spec e₂ h₂).2 with ⟨h21, y₂, h22⟩ | ⟨h22, x₂, h21⟩
    · exact hM'.2.1 e₁ (Finset.mem_inter.mp h₁).1 e₂ (Finset.mem_inter.mp h₂).1
        (h11.symm.trans ((congrArg Prod.fst hEq).trans h21))
    · exfalso
      rcases Finset.mem_map.mp (Finset.mem_inter.mp h₁).2 with ⟨⟨u, v⟩, _, rfl⟩
      have : Sum.inl u = Sum.inr x₂ := h11.symm.trans ((congrArg Prod.fst hEq).trans h21)
      exact Sum.inl_ne_inr this
    · exfalso
      rcases Finset.mem_map.mp (Finset.mem_inter.mp h₂).2 with ⟨⟨u, v⟩, _, rfl⟩
      have : Sum.inr x₁ = Sum.inl u := h11.symm.trans ((congrArg Prod.fst hEq).trans h21)
      exact Sum.inr_ne_inl this
    · exact hM'.2.2 e₁ (Finset.mem_inter.mp h₁).1 e₂ (Finset.mem_inter.mp h₂).1
        (h12.symm.trans ((congrArg Prod.snd hEq).trans h22))
  have hdisj_kr : Disjoint kept replaced := by
    rw [Finset.disjoint_left]
    intro e hk hr
    rcases Finset.mem_image.mp hr with ⟨e₀, he₀, rfl⟩
    have he₀M : e₀ ∈ M_out := (Finset.mem_inter.mp he₀).1
    have hekM : repEdge e₀ ∈ M_out := (Finset.mem_sdiff.mp hk).1
    have hneq : repEdge e₀ ≠ e₀ := by
      intro hEq
      have he₀P : e₀ ∈ LP.fixedP := by
        rcases Finset.mem_map.mp (Finset.mem_inter.mp he₀).2 with ⟨p, hp, rfl⟩
        exact Finset.mem_map.mpr ⟨p, Finset.mem_union_left _ hp, rfl⟩
      exact (Finset.mem_sdiff.mp hk).2 (by rw [hEq]; exact he₀P)
    rcases (hrep_spec e₀ he₀).2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hneq (hM'.2.1 (repEdge e₀) hekM e₀ he₀M h1)
    · exact hneq (hM'.2.2 (repEdge e₀) hekM e₀ he₀M h2)
  refine ⟨Mtilde, BipartiteGraph.isMatching_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with hk | hr
    · exact Finset.mem_union_right _ hk
    · rcases Finset.mem_image.mp hr with ⟨e₀, he₀, rfl⟩
      exact Finset.mem_union_left _ (hrep_spec e₀ he₀).1
  · intro e₁ h₁ e₂ h₂ ha
    rcases Finset.mem_union.mp h₁ with hk₁ | hr₁ <;>
      rcases Finset.mem_union.mp h₂ with hk₂ | hr₂
    · exact hM'.2.1 e₁ (Finset.mem_sdiff.mp hk₁).1 e₂ (Finset.mem_sdiff.mp hk₂).1 ha
    · rcases Finset.mem_image.mp hr₂ with ⟨e₀, he₀, rfl⟩
      exfalso
      have hekM : e₁ ∈ M_out := (Finset.mem_sdiff.mp hk₁).1
      have he₀M : e₀ ∈ M_out := (Finset.mem_inter.mp he₀).1
      have he₀P : e₀ ∈ LP.fixedP := by
        rcases Finset.mem_map.mp (Finset.mem_inter.mp he₀).2 with ⟨p, hp, rfl⟩
        exact Finset.mem_map.mpr ⟨p, Finset.mem_union_left _ hp, rfl⟩
      rcases (hrep_spec e₀ he₀).2 with ⟨h1, _⟩ | ⟨h2, x, hx⟩
      · have hEq := hM'.2.1 e₁ hekM e₀ he₀M (ha.trans h1)
        exact (Finset.mem_sdiff.mp hk₁).2 (hEq ▸ he₀P)
      · have he₁E2 := hGplus_inr1 e₁ (hM'.1 hekM) x (ha.trans hx)
        have hEq := hE2_match.2.1 e₁ he₁E2 (repEdge e₀) (hrep_spec e₀ he₀).1 ha
        have hEq2 := hM'.2.2 e₁ hekM e₀ he₀M ((congrArg Prod.snd hEq).trans h2)
        exact (Finset.mem_sdiff.mp hk₁).2 (hEq2 ▸ he₀P)
    · rcases Finset.mem_image.mp hr₁ with ⟨e₀, he₀, rfl⟩
      exfalso
      have hekM : e₂ ∈ M_out := (Finset.mem_sdiff.mp hk₂).1
      have he₀M : e₀ ∈ M_out := (Finset.mem_inter.mp he₀).1
      have he₀P : e₀ ∈ LP.fixedP := by
        rcases Finset.mem_map.mp (Finset.mem_inter.mp he₀).2 with ⟨p, hp, rfl⟩
        exact Finset.mem_map.mpr ⟨p, Finset.mem_union_left _ hp, rfl⟩
      rcases (hrep_spec e₀ he₀).2 with ⟨h1, _⟩ | ⟨h2, x, hx⟩
      · have hEq := hM'.2.1 e₂ hekM e₀ he₀M (ha.symm.trans h1)
        exact (Finset.mem_sdiff.mp hk₂).2 (hEq ▸ he₀P)
      · have he₂E2 := hGplus_inr1 e₂ (hM'.1 hekM) x (ha.symm.trans hx)
        have hEq := hE2_match.2.1 e₂ he₂E2 (repEdge e₀) (hrep_spec e₀ he₀).1 ha.symm
        have hEq2 := hM'.2.2 e₂ hekM e₀ he₀M ((congrArg Prod.snd hEq).trans h2)
        exact (Finset.mem_sdiff.mp hk₂).2 (hEq2 ▸ he₀P)
    · rcases Finset.mem_image.mp hr₁ with ⟨e₁', h₁', rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨e₂', h₂', rfl⟩
      exact hE2_match.2.1 _ (hrep_spec e₁' h₁').1 _ (hrep_spec e₂' h₂').1 ha
  · intro e₁ h₁ e₂ h₂ hb
    rcases Finset.mem_union.mp h₁ with hk₁ | hr₁ <;>
      rcases Finset.mem_union.mp h₂ with hk₂ | hr₂
    · exact hM'.2.2 e₁ (Finset.mem_sdiff.mp hk₁).1 e₂ (Finset.mem_sdiff.mp hk₂).1 hb
    · rcases Finset.mem_image.mp hr₂ with ⟨e₀, he₀, rfl⟩
      exfalso
      have hekM : e₁ ∈ M_out := (Finset.mem_sdiff.mp hk₁).1
      have he₀M : e₀ ∈ M_out := (Finset.mem_inter.mp he₀).1
      have he₀P : e₀ ∈ LP.fixedP := by
        rcases Finset.mem_map.mp (Finset.mem_inter.mp he₀).2 with ⟨p, hp, rfl⟩
        exact Finset.mem_map.mpr ⟨p, Finset.mem_union_left _ hp, rfl⟩
      rcases (hrep_spec e₀ he₀).2 with ⟨h1, y, hy⟩ | ⟨h2, _⟩
      · have he₁E2 := hGplus_inr2 e₁ (hM'.1 hekM) y (hb.trans hy)
        have hEq := hE2_match.2.2 e₁ he₁E2 (repEdge e₀) (hrep_spec e₀ he₀).1 hb
        have hEq2 := hM'.2.1 e₁ hekM e₀ he₀M ((congrArg Prod.fst hEq).trans h1)
        exact (Finset.mem_sdiff.mp hk₁).2 (hEq2 ▸ he₀P)
      · have hEq := hM'.2.2 e₁ hekM e₀ he₀M (hb.trans h2)
        exact (Finset.mem_sdiff.mp hk₁).2 (hEq ▸ he₀P)
    · rcases Finset.mem_image.mp hr₁ with ⟨e₀, he₀, rfl⟩
      exfalso
      have hekM : e₂ ∈ M_out := (Finset.mem_sdiff.mp hk₂).1
      have he₀M : e₀ ∈ M_out := (Finset.mem_inter.mp he₀).1
      have he₀P : e₀ ∈ LP.fixedP := by
        rcases Finset.mem_map.mp (Finset.mem_inter.mp he₀).2 with ⟨p, hp, rfl⟩
        exact Finset.mem_map.mpr ⟨p, Finset.mem_union_left _ hp, rfl⟩
      rcases (hrep_spec e₀ he₀).2 with ⟨h1, y, hy⟩ | ⟨h2, _⟩
      · have he₂E2 := hGplus_inr2 e₂ (hM'.1 hekM) y (hb.symm.trans hy)
        have hEq := hE2_match.2.2 e₂ he₂E2 (repEdge e₀) (hrep_spec e₀ he₀).1 hb.symm
        have hEq2 := hM'.2.1 e₂ hekM e₀ he₀M ((congrArg Prod.fst hEq).trans h1)
        exact (Finset.mem_sdiff.mp hk₂).2 (hEq2 ▸ he₀P)
      · have hEq := hM'.2.2 e₂ hekM e₀ he₀M (hb.symm.trans h2)
        exact (Finset.mem_sdiff.mp hk₂).2 (hEq ▸ he₀P)
    · rcases Finset.mem_image.mp hr₁ with ⟨e₁', h₁', rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨e₂', h₂', rfl⟩
      exact hE2_match.2.2 _ (hrep_spec e₁' h₁').1 _ (hrep_spec e₂' h₂').1 hb
  · have hMsub : M_out ⊆ kept ∪ toReplace ∪ fLifted := by
      intro e he
      by_cases hP : e ∈ LP.fixedP
      · rcases Finset.mem_map.mp hP with ⟨p, hp, rfl⟩
        rcases Finset.mem_union.mp hp with hnp | hf
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨he, Finset.mem_map.mpr ⟨p, hnp, rfl⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p, hf, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hP⟩))
    have hMle : M_out.card ≤ kept.card + toReplace.card + fLifted.card :=
      (Finset.card_le_card hMsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have htilde : Mtilde.card = kept.card + toReplace.card := by
      rw [Finset.card_union_of_disjoint hdisj_kr, Finset.card_image_of_injOn hrep_inj]
    have hfcard : fLifted.card = LP.completionF.card := Finset.card_map _
    omega

/-- Reduction from a protocol `γ⁺` solving `λ⁺` to a protocol `γ` solving `λ` with the exact
same message length `b` and error, and approximation ratio `ρ - (4 / 3) * (|F| / N)`
(main.tex:397–409). -/
noncomputable def reduceProtocol (LP : LambdaPlusSetup A B) {b : ℕ}
    (Pplus : OneWayProtocol LP.AliceInput (Fin LP.t)
      (Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))) b) :
    OneWayProtocol LP.AliceInput (Fin LP.t)
      (Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))) b where
  alice := Pplus.alice
  bob := fun msg s =>
    let M_out := Pplus.bob msg s
    let H : BipartiteGraph (A ⊕ Fin (LP.N - LP.r)) (B ⊕ Fin (LP.N - LP.r)) :=
      ⟨LP.edgesE2 s ∪ (M_out \ LP.fixedP)⟩
    (H.exists_maximum_matching).choose

/-- Correctness of the reduction `reduceProtocol` (main.tex:405–408). -/
theorem reduceProtocol_approximates (LP : LambdaPlusSetup A B) {b : ℕ}
    (Pplus : OneWayProtocol LP.AliceInput (Fin LP.t)
      (Finset ((A ⊕ Fin (LP.N - LP.r)) × (B ⊕ Fin (LP.N - LP.r)))) b)
    {ρ δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : (LP.completionF.card : ℝ) ≤ 2 * δ * (LP.N : ℝ))
    (hmu_half : (3 / 2 : ℝ) * (LP.N : ℝ) ≤ ((2 * (LP.N - LP.r) + LP.r' : ℕ) : ℝ))
    (hρδ : 0 ≤ ρ - (4 / 3) * δ)
    (a : LP.AliceInput) (s : Fin LP.t)
    (hsucc : LP.ApproximatesPlus ρ a s (Pplus.run a s)) :
    LP.toLambdaSetup.Approximates (ρ - (4 / 3) * δ) a s ((LP.reduceProtocol Pplus).run a s) := by
  obtain ⟨hMatchPlus, hApproxPlus⟩ := LambdaPlusSetup.approximatesPlus_iff.mp hsucc
  have hMatchPlus' := BipartiteGraph.isMatching_iff.mp hMatchPlus
  set M_out := Pplus.run a s
  let H : BipartiteGraph (A ⊕ Fin (LP.N - LP.r)) (B ⊕ Fin (LP.N - LP.r)) :=
    ⟨LP.edgesE2 s ∪ (M_out \ LP.fixedP)⟩
  have hH_sub : H.edges ⊆ (LP.toLambdaSetup.graph a s).edges := by
    intro e he
    rcases Finset.mem_union.mp he with hE2 | hM
    · exact Finset.mem_union_right _ hE2
    · have heGplus := hMatchPlus'.1 (Finset.mem_sdiff.mp hM).1
      rcases Finset.mem_union.mp heGplus with hG | hP
      · exact hG
      · exact False.elim ((Finset.mem_sdiff.mp hM).2 hP)
  have hspec := H.exists_maximum_matching.choose_spec
  have hspecM := BipartiteGraph.isMatching_iff.mp hspec.1
  have hMatchG : (LP.toLambdaSetup.graph a s).IsMatching ((LP.reduceProtocol Pplus).run a s) :=
    BipartiteGraph.isMatching_iff.mpr ⟨hspecM.1.trans hH_sub, hspecM.2.1, hspecM.2.2⟩
  rw [LambdaSetup.approximates_iff]
  refine ⟨hMatchG, ?_⟩
  obtain ⟨Mtilde, hMtilde, hMtilde_card⟩ := LP.exists_bob_matching_ge a s hMatchPlus
  have hcard_ge : M_out.card ≤ ((LP.reduceProtocol Pplus).run a s).card + LP.completionF.card := by
    have hle : Mtilde.card ≤ H.matchingNumber := hMtilde.card_le_matchingNumber
    have heq : ((LP.reduceProtocol Pplus).run a s).card = H.matchingNumber := hspec.2
    omega
  have hmu_le : (LP.toLambdaSetup.graph a s).matchingNumber ≤ (LP.graphPlus a s).matchingNumber :=
    BipartiteGraph.matchingNumber_mono Finset.subset_union_left
  have hmu_ge_32 : (3 / 2 : ℝ) * (LP.N : ℝ) ≤ ((LP.graphPlus a s).matchingNumber : ℝ) := by
    have h1 := LP.toLambdaSetup.matchingNumber_ge a s
    have h2 : ((2 * (LP.N - LP.r) + LP.r' : ℕ) : ℝ) ≤
        ((LP.graphPlus a s).matchingNumber : ℝ) := by exact_mod_cast (h1.trans hmu_le)
    exact hmu_half.trans h2
  have hN_le : (LP.N : ℝ) ≤ (2 / 3 : ℝ) * ((LP.graphPlus a s).matchingNumber : ℝ) := by linarith
  have hcardR : (M_out.card : ℝ) - (LP.completionF.card : ℝ) ≤
      (((LP.reduceProtocol Pplus).run a s).card : ℝ) := by
    have : (M_out.card : ℝ) ≤
        (((LP.reduceProtocol Pplus).run a s).card : ℝ) + (LP.completionF.card : ℝ) := by
      exact_mod_cast hcard_ge
    linarith
  have hF_le : (LP.completionF.card : ℝ) ≤
      (4 / 3 : ℝ) * δ * ((LP.graphPlus a s).matchingNumber : ℝ) := by nlinarith
  have h1 : (ρ - (4 / 3) * δ) * ((LP.graphPlus a s).matchingNumber : ℝ) ≤
      (((LP.reduceProtocol Pplus).run a s).card : ℝ) := by nlinarith
  have h2 : (ρ - (4 / 3) * δ) * ((LP.toLambdaSetup.graph a s).matchingNumber : ℝ) ≤
      (ρ - (4 / 3) * δ) * ((LP.graphPlus a s).matchingNumber : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hmu_le) hρδ
  exact h2.trans h1

end LambdaPlusSetup

/-- Construct a concrete family of `LambdaPlusSetup` instances for any `K ≥ 10` and `ℓ ≥ (120 K)²`,
having `|F| = 2 (N / K) = 2 δ N`, `r = (1/2 - δ) N`, `r' = (1/2 - 2δ) N`, and
`t ≥ N ^ (c / log (log N)) - 1`. -/
theorem exists_lambdaPlus_family {K : ℕ} (hK : 10 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, (120 * K) ^ 2 ≤ ℓ →
      let m := 6 * K * ℓ
      let N := m ^ (2 * m)
      ∃ LP : LambdaPlusSetup (RSVertex m) (RSVertex m),
        LP.N = N ∧
        (LP.r : ℝ) = (1 / 2 - 1 / (K : ℝ)) * (N : ℝ) ∧
        (LP.r' : ℝ) = (1 / 2 - 2 / (K : ℝ)) * (N : ℝ) ∧
        (LP.completionF.card : ℝ) = 2 * (1 / (K : ℝ)) * (N : ℝ) ∧
        (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) ≤ (LP.t : ℝ) + 1 := by
  classical
  obtain ⟨c_rs, hc_rs, hfamily⟩ := exists_rs_graph_exact_unit_frac hK
  refine ⟨c_rs, hc_rs, fun ℓ hℓ => ?_⟩
  let m := 6 * K * ℓ
  let N := m ^ (2 * m)
  let r := N / 2 - N / K
  let r' := N / 2 - 2 * (N / K)
  obtain ⟨G, t, M, M', hNcard, hr_eq, ht_ge, hMc, _, hunion, hpair_disj, hGpart, hind, _⟩ :=
    hfamily ℓ hℓ
  have hN_ge_16 : 16 ≤ N := by
    have h1 : 1200 ≤ m := by dsimp only [m]; nlinarith
    have h2 : m ≤ N := Nat.le_self_pow (by omega : 2 * m ≠ 0) m
    omega
  have ht_ge2 : 2 ≤ t := by
    have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have : (3 : ℝ) < N := by exact_mod_cast (by omega : 3 < N)
      linarith [Real.exp_one_lt_d9]
    have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
    have hgt1 : (1 : ℝ) < (N : ℝ) ^ (c_rs / Real.log (Real.log (N : ℝ))) :=
      Real.one_lt_rpow hN_gt1 (div_pos hc_rs hloglogN_pos)
    have : (1 : ℝ) < (t : ℝ) := lt_of_lt_of_le hgt1 ht_ge
    have : 1 < t := by exact_mod_cast this
    omega
  have hℓ_pos : 0 < ℓ := by nlinarith
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hdvd2 : 2 ∣ N := dvd_pow ⟨3 * K * ℓ, by dsimp only [m]; ring⟩ (by omega : 2 * m ≠ 0)
  have hdvdK : K ∣ N := dvd_pow ⟨6 * ℓ, by dsimp only [m]; ring⟩ (by omega : 2 * m ≠ 0)
  have hr'_eq : (r' : ℝ) = (1 / 2 - 2 / (K : ℝ)) * (N : ℝ) := by
    obtain ⟨q2, hq2⟩ := hdvd2
    obtain ⟨qK, hqK⟩ := hdvdK
    have h1 : N / 2 = q2 := by rw [hq2, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : N / K = qK := by rw [hqK, Nat.mul_div_cancel_left _ (by omega)]
    have hle : 2 * qK ≤ q2 := by nlinarith
    have h1R : (q2 : ℝ) = (N : ℝ) / 2 := by rw [hq2]; push_cast; ring
    have h2R : (qK : ℝ) = (N : ℝ) / (K : ℝ) := by
      rw [hqK]; push_cast; field_simp [(show (K : ℝ) ≠ 0 by positivity)]
    dsimp only [r']
    rw [h1, h2, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, h1R, h2R]
    ring
  let i0 : Fin t := ⟨0, by omega⟩
  let NP := M i0 ∪ M' i0
  have hNP_match : G.IsMatching NP := (hunion i0).1
  have hNP_match' := BipartiteGraph.isMatching_iff.mp hNP_match
  have hNP_card : NP.card = 2 * r := (hunion i0).2
  have h2r_le : 2 * r ≤ N := by
    have : ((2 * r : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hr_eq]
      nlinarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast this
  let unmA := Finset.univ \ BipartiteGraph.leftVerts NP
  let unmB := Finset.univ \ BipartiteGraph.rightVerts NP
  have hunmA_card : unmA.card = N - 2 * r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hNcard,
      hNP_match.card_leftVerts, hNP_card]
  have hunmB_card : unmB.card = N - 2 * r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ← hNcard,
      hNP_match.card_rightVerts, hNP_card]
  have hbijAB : Nonempty ({u : RSVertex m // u ∈ unmA} ≃ {v : RSVertex m // v ∈ unmB}) := by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_coe, Fintype.card_coe, hunmA_card, hunmB_card]
  let eF := hbijAB.some
  let F : Finset (RSVertex m × RSVertex m) :=
    Finset.univ.image fun u : {u : RSVertex m // u ∈ unmA} => (u.1, (eF u).1)
  have hF_card : F.card = N - 2 * r := by
    dsimp only [F]
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_univ, Fintype.card_coe, hunmA_card]
  have hF_cardR : (F.card : ℝ) = 2 * (1 / (K : ℝ)) * (N : ℝ) := by
    rw [hF_card, Nat.cast_sub h2r_le, Nat.cast_mul, Nat.cast_ofNat, hr_eq]
    ring
  have hNP_disj_F : Disjoint NP F := by
    rw [Finset.disjoint_left]
    intro e heNP heF
    rcases Finset.mem_image.mp heF with ⟨u, _, rfl⟩
    exact (Finset.mem_sdiff.mp u.2).2 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨(eF u).1, heNP⟩)
  have hP_match : (⟨NP ∪ F⟩ : BipartiteGraph (RSVertex m) (RSVertex m)).IsMatching (NP ∪ F) := by
    rw [BipartiteGraph.isMatching_iff]
    refine ⟨Finset.Subset.rfl, ?_, ?_⟩
    · intro e₁ h₁ e₂ h₂ ha
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
      · exact hNP_match'.2.1 e₁ h1 e₂ h2 ha
      · rcases Finset.mem_image.mp h2 with ⟨u, _, rfl⟩
        have ha' : e₁.1 = u.1 := ha
        exact False.elim ((Finset.mem_sdiff.mp u.2).2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₁.2, by rw [← ha']; exact h1⟩))
      · rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        have ha' : u.1 = e₂.1 := ha
        exact False.elim ((Finset.mem_sdiff.mp u.2).2
          (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e₂.2, by rw [ha']; exact h2⟩))
      · rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨u₂, _, rfl⟩
        have hu : u₁ = u₂ := Subtype.ext ha
        subst hu; rfl
    · intro e₁ h₁ e₂ h₂ hb
      rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
      · exact hNP_match'.2.2 e₁ h1 e₂ h2 hb
      · rcases Finset.mem_image.mp h2 with ⟨u, _, rfl⟩
        have hb' : e₁.2 = (eF u).1 := hb
        exact False.elim ((Finset.mem_sdiff.mp (eF u).2).2
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₁.1, by rw [← hb']; exact h1⟩))
      · rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        have hb' : (eF u).1 = e₂.2 := hb
        exact False.elim ((Finset.mem_sdiff.mp (eF u).2).2
          (BipartiteGraph.mem_rightVerts_iff.mpr ⟨e₂.1, by rw [hb']; exact h2⟩))
      · rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨u₂, _, rfl⟩
        have hu : u₁ = u₂ := eF.injective (Subtype.ext hb)
        subst hu; rfl
  have hP_perfect : (NP ∪ F).card = N := by
    rw [Finset.card_union_of_disjoint hNP_disj_F, hNP_card, hF_card]; omega
  let M_sub : Fin (t - 1) → Finset (RSVertex m × RSVertex m) :=
    fun j => M ⟨j.val + 1, by omega⟩
  let G_sub : BipartiteGraph (RSVertex m) (RSVertex m) := ⟨Finset.univ.biUnion M_sub⟩
  have hsub_edges : G_sub.edges ⊆ G.edges := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨j, _, hj⟩
    exact (hGpart e).mpr ⟨⟨j.val + 1, by omega⟩, Finset.mem_union_left _ hj⟩
  have hMsub_disj : ∀ i j, i ≠ j → Disjoint (M_sub i) (M_sub j) := fun i j hne => by
    have hne' : (⟨i.val + 1, by omega⟩ : Fin t) ≠ ⟨j.val + 1, by omega⟩ := fun h => by
      have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h
      exact hne (Fin.ext (by omega))
    exact (hpair_disj _ _ hne').mono Finset.subset_union_left Finset.subset_union_left
  have hMsub_ind : ∀ j, G_sub.IsInducedMatching (M_sub j) := fun j => by
    rw [BipartiteGraph.isInducedMatching_iff_bipartite]
    have hj := BipartiteGraph.isInducedMatching_iff_bipartite.mp (hind ⟨j.val + 1, by omega⟩).1
    have hjM := BipartiteGraph.isMatching_iff.mp hj.1
    refine ⟨BipartiteGraph.isMatching_iff.mpr
      ⟨fun e he => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩,
        hjM.2.1, hjM.2.2⟩, fun a b hab ha hb => hj.2 a b (hsub_edges hab) ha hb⟩
  have hNP_cross : ∀ (s : Fin (t - 1)), ∀ e ∈ NP,
      e.1 ∉ BipartiteGraph.leftVerts (M_sub s) ∨ e.2 ∉ BipartiteGraph.rightVerts (M_sub s) := by
    intro s e heNP
    by_contra hboth
    push Not at hboth
    have heG : e ∈ G.edges := (hGpart e).mpr ⟨i0, heNP⟩
    have hs := BipartiteGraph.isInducedMatching_iff_bipartite.mp (hind ⟨s.val + 1, by omega⟩).1
    have hmem : e ∈ M_sub s := hs.2 e.1 e.2 heG hboth.1 hboth.2
    have hne : i0 ≠ ⟨s.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp [i0] at this
    exact Finset.disjoint_left.mp (hpair_disj i0 ⟨s.val + 1, by omega⟩ hne)
      heNP (Finset.mem_union_left _ hmem)
  have heX_ex : ∀ s : Fin (t - 1),
      Nonempty (Fin (N - r) ≃ {b : RSVertex m // b ∉ BipartiteGraph.rightVerts (M_sub s)}) := by
    intro s
    refine Fintype.card_eq.mp ?_
    have hm := (BipartiteGraph.isInducedMatching_iff.mp (hMsub_ind s)).1
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ← hNcard, Fintype.card_coe,
      hm.card_rightVerts, (hMc ⟨s.val + 1, by omega⟩).1]
  have heY_ex : ∀ s : Fin (t - 1),
      Nonempty (Fin (N - r) ≃ {a : RSVertex m // a ∉ BipartiteGraph.leftVerts (M_sub s)}) := by
    intro s
    refine Fintype.card_eq.mp ?_
    have hm := (BipartiteGraph.isInducedMatching_iff.mp (hMsub_ind s)).1
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ← hNcard, Fintype.card_coe,
      hm.card_leftVerts, (hMc ⟨s.val + 1, by omega⟩).1]
  let LP : LambdaPlusSetup (RSVertex m) (RSVertex m) :=
    { N := N
      r := r
      r' := r'
      t := t - 1
      G_RS := G_sub
      M := M_sub
      cardA := hNcard.symm
      cardB := hNcard.symm
      hr' := by omega
      ht_pos := by omega
      hdisj := hMsub_disj
      hpart := fun e => by simp [G_sub]
      hcard := fun j => (hMc ⟨j.val + 1, by omega⟩).1
      hind := hMsub_ind
      eX := fun s => (heX_ex s).some
      eY := fun s => (heY_ex s).some
      nearPerfect := NP
      completionF := F
      hNP_disj_F := hNP_disj_F
      hP_match := hP_match
      hP_perfect := hP_perfect
      hNP_cross := hNP_cross }
  refine ⟨LP, rfl, hr_eq, hr'_eq, hF_cardR, ?_⟩
  have hteq : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
  simpa only [LP, hteq] using ht_ge

/-- **Theorem (`thm:CC_lower`, main.tex:393–409)**: For every `ε > 0` and constant distributional
error bound `η < 1`, there exists `c > 0` and an infinite family of hard distributions `λ⁺`
(with vertex count `n = (3 + 2 δ) N`) such that every deterministic `(2 / 3 + ε)`-approximation
one-way communication protocol with distributional error at most `η` over `λ⁺` requires a message
of length at least `n ^ (1 + c / log (log n))` bits. -/
theorem two_pass_cc_lower_bound {ε η : ℝ} (hε : 0 < ε) (hη : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ (m : ℕ) (LP : LambdaPlusSetup (RSVertex m) (RSVertex m)),
      let n := Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r)) +
               Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r))
      n₀ ≤ n ∧
      ∀ (b : ℕ) (Pplus : OneWayProtocol LP.AliceInput (Fin LP.t)
          (Finset ((RSVertex m ⊕ Fin (LP.N - LP.r)) × (RSVertex m ⊕ Fin (LP.N - LP.r)))) b),
        (LP.dist.toOuterMeasure
          {p | ¬ LP.ApproximatesPlus (2 / 3 + ε) p.1 p.2 (Pplus.run p.1 p.2)}).toReal ≤ η →
        (n : ℝ) ^ (1 + c / Real.log (Real.log (n : ℝ))) ≤ (b : ℝ) := by
  classical
  let K : ℕ := max 10 (Nat.ceil (8 / ε))
  have hK10 : 10 ≤ K := le_max_left _ _
  have hK8ε : 8 / ε ≤ (K : ℝ) :=
    (Nat.le_ceil (8 / ε)).trans (by exact_mod_cast le_max_right 10 _)
  have hδ_le : (4 / 3 : ℝ) * (1 / (K : ℝ)) ≤ ε / 2 := by
    have hKpos : (0 : ℝ) < K := by positivity
    have h1 := (div_le_iff₀ hε).mp hK8ε
    have h2 : (4 / 3 : ℝ) * (1 / (K : ℝ)) = 4 / (3 * (K : ℝ)) := by ring
    rw [h2, div_le_iff₀ (by positivity)]
    nlinarith
  have hKε' : 4 / (ε / 2) ≤ (K : ℝ) := by
    have : 4 / (ε / 2) = 8 / ε := by ring
    rwa [this]
  obtain ⟨c_rs, hc_rs, hfamily⟩ := exists_lambdaPlus_family hK10
  have h1mη : 0 < 1 - η := sub_pos.mpr hη
  let C₀ : ℝ := (ε / 2) * (1 - η) / (4 * (K : ℝ))
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨N₁, hN₁_16, htransfer⟩ := lower_bound_asymptotic_transfer hc_rs (C₀ := C₀ / 2)
    (by positivity)
  obtain ⟨N₂, _, hdom2⟩ := rpow_div_log_log_eventually_ge hc_rs (C := 2) (by norm_num)
  refine ⟨c_rs / 4, by positivity, fun n₀ => ?_⟩
  let N_min : ℕ := max (max (max N₁ N₂) n₀)
    (Nat.ceil (4 * (K : ℝ) / ((ε / 2) * (1 - η)) * (Real.log 2 - Real.log ((1 - η) / 2)) + 1) + 1)
  let ℓ : ℕ := max ((120 * K) ^ 2) (N_min + 1)
  have hℓ : (120 * K) ^ 2 ≤ ℓ := le_max_left _ _
  let m := 6 * K * ℓ
  let N := m ^ (2 * m)
  obtain ⟨LP, hN_eq, hr_eq, hr'_eq, hF_eq, ht_ge⟩ := hfamily ℓ hℓ
  have hN_ge_ℓ : ℓ ≤ N := by
    have h1 : ℓ ≤ m := by dsimp only [m]; nlinarith
    exact h1.trans (Nat.le_self_pow (by omega : 2 * m ≠ 0) m)
  have hN_ge_Nmin : N_min ≤ N := le_trans (by omega : N_min ≤ N_min + 1)
    ((le_max_right _ _).trans hN_ge_ℓ)
  have hN_ge_N1 : N₁ ≤ N :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN_ge_Nmin
  have hN_ge_N2 : N₂ ≤ N :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hN_ge_Nmin
  have hN_ge_n0 : n₀ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN_ge_Nmin
  have htot : Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r)) +
      Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r)) = 2 * N + 2 * (N - LP.r) := by
    rw [LP.toLambdaSetup.totalVertices, hN_eq]
  have hr_le_N : LP.r ≤ N := by
    have : (LP.r : ℝ) ≤ (N : ℝ) := by
      rw [hr_eq]
      nlinarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast this
  refine ⟨m, LP, ?_, ?_⟩
  · omega
  · intro b Pplus herr
    let Pred := LP.reduceProtocol Pplus
    have hmu_half : (3 / 2 : ℝ) * (LP.N : ℝ) ≤ ((2 * (LP.N - LP.r) + LP.r' : ℕ) : ℝ) := by
      have hr_le : LP.r ≤ LP.N := hN_eq.symm ▸ hr_le_N
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr_le, hr_eq, hr'_eq, hN_eq]
      ring_nf; rfl
    have hred_err : (LP.dist.toOuterMeasure
        {p | ¬ LP.toLambdaSetup.Approximates (2 / 3 + ε / 2) p.1 p.2 (Pred.run p.1 p.2)}).toReal ≤
        η := by
      refine le_trans ?_ herr
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ ?_)
      rintro ⟨a, s⟩ ⟨hnot, _⟩ hsucc
      apply hnot
      have happrox := LambdaSetup.approximates_iff.mp
        (LP.reduceProtocol_approximates Pplus (ρ := 2 / 3 + ε) (δ := 1 / (K : ℝ))
          (by positivity) (by rw [hF_eq, hN_eq]) hmu_half (by linarith) a s hsucc)
      exact LambdaSetup.approximates_iff.mpr
        ⟨happrox.1, le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          happrox.2⟩
    have hN_large : 4 * (K : ℝ) / ((ε / 2) * (1 - η)) *
        (Real.log 2 - Real.log ((1 - η) / 2)) + 1 ≤ (LP.N : ℝ) := by
      have hle : Nat.ceil (4 * (K : ℝ) / ((ε / 2) * (1 - η)) *
          (Real.log 2 - Real.log ((1 - η) / 2)) + 1) ≤ N :=
        le_trans (by omega) ((le_max_right _ _).trans hN_ge_Nmin)
      rw [hN_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hb_ge := msg_bits_ge_of_quantitative LP.toLambdaSetup hK10 (by positivity : 0 < ε / 2) hη
      hKε' (by rw [hN_eq]; exact hr_eq) (by rw [hN_eq]; exact hr'_eq) hN_large Pred hred_err
    have hb_ge' : (C₀ / 2) * (N : ℝ) * ((LP.t + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
      have ht1_le : ((LP.t + 1 : ℕ) : ℝ) ≤ 2 * (LP.t : ℝ) := by
        have : (1 : ℝ) ≤ (LP.t : ℝ) := by exact_mod_cast LP.ht_pos
        push_cast; linarith
      have h1 : C₀ * (N : ℝ) * (LP.t : ℝ) ≤ (b : ℝ) := by
        simpa only [C₀, hN_eq] using hb_ge
      have hCN_nn : 0 ≤ (C₀ / 2) * (N : ℝ) := by positivity
      have h2 : (C₀ / 2) * (N : ℝ) * ((LP.t + 1 : ℕ) : ℝ) ≤ C₀ * (N : ℝ) * (LP.t : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht1_le hCN_nn
        linarith
      exact h2.trans h1
    set n := Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r)) +
             Fintype.card (RSVertex m ⊕ Fin (LP.N - LP.r))
    have htot' : n = 2 * N + 2 * (N - LP.r) := htot
    have hNn : N ≤ n := by omega
    have hn4N : n ≤ 4 * N := by omega
    have ht1_ge : (N : ℝ) ^ (c_rs / Real.log (Real.log (N : ℝ))) ≤ ((LP.t + 1 : ℕ) : ℝ) := by
      push_cast; exact ht_ge
    exact htransfer N n (LP.t + 1) (b : ℝ) hN_ge_N1 hNn hn4N ht1_ge hb_ge'

/-! ### 2. Theorem 1 (`thm:lb`): Two-Pass Greedy-First Streaming Lower Bound -/

/-- Yao's averaging principle for a `PMF` over deterministic algorithms: if a randomized
algorithm fails with probability at most `η` on every input `x ∈ ι`, then under any finite
input distribution `ν : PMF ι`, some deterministic algorithm in `μ.support` has distributional
error at most `η` under `ν`. -/
theorem yao_averaging_exists {Ω ι : Type*} [Finite ι] (μ : PMF Ω) (ν : PMF ι)
    (Err : Ω → ι → Prop) {η : ℝ}
    (hμ : ∀ x : ι, (μ.toOuterMeasure {ω | Err ω x}).toReal ≤ η) :
    ∃ ω ∈ μ.support, (ν.toOuterMeasure {x | Err ω x}).toReal ≤ η := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, _⟩ := ν.support_nonempty
  have hη0 : 0 ≤ η := le_trans ENNReal.toReal_nonneg (hμ x₀)
  by_contra hall
  push Not at hall
  let ηe : ℝ≥0∞ := ENNReal.ofReal η
  have hηe_top : ηe ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμe : ∀ x : ι, μ.toOuterMeasure {ω | Err ω x} ≤ ηe := fun x => by
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hμ x)
  have hνgt : ∀ ω ∈ μ.support, ηe < ν.toOuterMeasure {x | Err ω x} := fun ω hω => by
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top ν _)]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hη0 (hall ω hω)) |>.mpr (hall ω hω)
  have htsum_fin : ∀ (s : Finset ι) (f : Ω → ι → ℝ≥0∞),
      (∑' ω : Ω, ∑ x ∈ s, f ω x) = ∑ x ∈ s, ∑' ω : Ω, f ω x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ih]
  have hdouble :
      (∑' ω : Ω, μ ω * ν.toOuterMeasure {x | Err ω x}) =
        ∑ x : ι, ν x * μ.toOuterMeasure {ω | Err ω x} := by
    have hL : ∀ ω : Ω, μ ω * ν.toOuterMeasure {x | Err ω x} =
        ∑ x : ι, μ ω * (ν x * if Err ω x then (1 : ℝ≥0∞) else 0) := by
      intro ω
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Err ω x <;> simp [Set.indicator, h]
    simp_rw [hL]
    rw [htsum_fin Finset.univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω => ?_
    by_cases h : Err ω x <;> simp [Set.indicator, h, mul_comm]
  have hupper : (∑ x : ι, ν x * μ.toOuterMeasure {ω | Err ω x}) ≤ ηe := by
    have hsumν : (∑ x : ι, ν x) = 1 := by
      simpa [tsum_fintype] using ν.tsum_coe
    calc (∑ x : ι, ν x * μ.toOuterMeasure {ω | Err ω x})
        ≤ ∑ x : ι, ν x * ηe :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hμe x) zero_le
      _ = (∑ x : ι, ν x) * ηe := (Finset.sum_mul _ _ _).symm
      _ = 1 * ηe := by rw [hsumν]
      _ = ηe := one_mul _
  obtain ⟨ω₀, hω₀⟩ := μ.support_nonempty
  have hμ0_ne : μ ω₀ ≠ 0 := by simpa [PMF.mem_support_iff] using hω₀
  have hμ0_top : μ ω₀ ≠ ⊤ := PMF.apply_ne_top μ ω₀
  have hstrict_pt : μ ω₀ * ηe < μ ω₀ * ν.toOuterMeasure {x | Err ω₀ x} :=
    ENNReal.mul_lt_mul_right hμ0_ne hμ0_top (hνgt ω₀ hω₀)
  have htsum_split : ∀ (f : Ω → ℝ≥0∞),
      (∑' ω : Ω, f ω) = f ω₀ + ∑' ω : Ω, if ω = ω₀ then 0 else f ω := fun f => by
    have hpt : ∀ ω : Ω, f ω = (if ω = ω₀ then f ω₀ else 0) + (if ω = ω₀ then 0 else f ω) := by
      intro ω; by_cases h : ω = ω₀ <;> simp [h]
    conv_lhs => arg 1; ext ω; rw [hpt ω]
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, tsum_ite_eq]
  have hlower : ηe < ∑' ω : Ω, μ ω * ν.toOuterMeasure {x | Err ω x} := by
    have hη_eq : ηe = ∑' ω : Ω, μ ω * ηe := by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    rw [hη_eq, htsum_split (fun ω => μ ω * ηe),
      htsum_split (fun ω => μ ω * ν.toOuterMeasure {x | Err ω x})]
    have htail_le : (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * ηe) ≤
        ∑' ω : Ω, if ω = ω₀ then 0 else μ ω * ν.toOuterMeasure {x | Err ω x} := by
      refine tsum_le_tsum fun ω => ?_
      by_cases hEq : ω = ω₀
      · simp [hEq]
      · simp only [hEq, ↓reduceIte]
        by_cases hω : ω ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hνgt ω hω).le zero_le
        · have h0 : μ ω = 0 := by simpa [PMF.mem_support_iff] using hω
          simp [h0]
    have htail_ne_top : (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * ηe) ≠ ⊤ := by
      have hle : (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * ηe) ≤ ηe := by
        conv_rhs => rw [hη_eq, htsum_split (fun ω => μ ω * ηe)]
        exact le_add_self
      exact ne_top_of_le_ne_top hηe_top hle
    exact (ENNReal.add_lt_add_right htail_ne_top hstrict_pt).trans_le
      (add_le_add le_rfl htail_le)
  rw [hdouble] at hlower
  exact not_lt_of_ge hupper hlower

/-- **Theorem 1 (`thm:lb`, main.tex:192–194 & 412–414)**: For every `ε > 0` and every constant
error probability `η < 1`, there exists `c > 0` and an infinite family of bipartite vertex sets
`(U, W)` with `n = |U| + |W|` vertices such that every (possibly randomized) two-pass streaming
algorithm for Maximum Bipartite Matching that solely runs `Greedy` in the first pass, achieves
approximation ratio `2 / 3 + ε` with error probability at most `η` on every bipartite graph and
edge stream over `(U, W)`, and uses `b` bits of space (`RandomizedTwoPassGreedy.SpaceLE`)
requires `b ≥ n ^ (1 + c / log (log n))`. -/
theorem two_pass_greedy_streaming_lower_bound {ε η : ℝ} (hε : 0 < ε) (hη : η < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W)
      (_ : DecidableEq U) (_ : DecidableEq W),
      let n := Fintype.card U + Fintype.card W
      n₀ ≤ n ∧
      ∀ {σ : Type*} (μ : RandomizedTwoPassGreedy σ U W) (b : ℕ),
        μ.SpaceLE (Fintype.card U * Fintype.card W) b →
        (∀ (G : BipartiteGraph U W) (π : List (U × W)), IsEdgeStream G π →
          (μ.toOuterMeasure {alg | ¬ (G.IsMatching (alg.run π) ∧
            (2 / 3 + ε) * (G.matchingNumber : ℝ) ≤ ((alg.run π).card : ℝ))}).toReal ≤ η) →
        (n : ℝ) ^ (1 + c / Real.log (Real.log (n : ℝ))) ≤ (b : ℝ) := by
  classical
  obtain ⟨c, hc, hcc⟩ := two_pass_cc_lower_bound hε hη
  refine ⟨c, hc, fun n₀ => ?_⟩
  obtain ⟨m, LP, hn0, hproto⟩ := hcc n₀
  let U := RSVertex m ⊕ Fin (LP.N - LP.r)
  let W := RSVertex m ⊕ Fin (LP.N - LP.r)
  refine ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance, hn0, ?_⟩
  intro σ μ b hSpace hCorrect
  let πP : List (U × W) := LP.fixedP.toList
  let πA : LP.AliceInput → List (U × W) := fun a => (LP.edgesE1 a \ LP.fixedP).toList
  let πB : Fin LP.t → List (U × W) := fun s => (LP.edgesE2 s).toList
  have hstream : ∀ a s, IsEdgeStream (LP.graphPlus a s) (πP ++ πA a ++ πB s) := by
    intro a s
    have hdisjPA : Disjoint LP.fixedP (LP.edgesE1 a \ LP.fixedP) := disjoint_sdiff_self_right
    have hdisjB : Disjoint (LP.fixedP ∪ (LP.edgesE1 a \ LP.fixedP)) (LP.edgesE2 s) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hInl : ∃ u v, e = (Sum.inl u, Sum.inl v) := by
        rcases Finset.mem_union.mp h1 with hP | hA
        · rcases Finset.mem_map.mp hP with ⟨⟨u, v⟩, _, rfl⟩
          exact ⟨u, v, rfl⟩
        · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hA).1 with ⟨i, _, hi⟩
          rcases Finset.mem_map.mp hi with ⟨⟨u, v⟩, _, rfl⟩
          exact ⟨u, v, rfl⟩
      rcases hInl with ⟨u, v, rfl⟩
      rcases Finset.mem_union.mp h2 with hX | hY
      · rcases Finset.mem_image.mp hX with ⟨x, _, hEq⟩
        exact Sum.inr_ne_inl (congrArg Prod.fst hEq)
      · rcases Finset.mem_image.mp hY with ⟨y, _, hEq⟩
        exact Sum.inr_ne_inl (congrArg Prod.snd hEq)
    rw [isEdgeStream_iff]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨LP.fixedP.nodup_toList, (LP.edgesE1 a \ LP.fixedP).nodup_toList, ?_⟩,
        (LP.edgesE2 s).nodup_toList, ?_⟩
      · intro e h1 e' h2 hEq
        subst hEq
        exact Finset.disjoint_left.mp hdisjPA (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2)
      · intro e h1 e' h2 hEq
        subst hEq
        have h1' : e ∈ LP.fixedP ∪ (LP.edgesE1 a \ LP.fixedP) := by
          rcases List.mem_append.mp h1 with hP | hA
          · exact Finset.mem_union_left _ (Finset.mem_toList.mp hP)
          · exact Finset.mem_union_right _ (Finset.mem_toList.mp hA)
        exact Finset.disjoint_left.mp hdisjB h1' (Finset.mem_toList.mp h2)
    · intro e
      simp only [πP, πA, πB, List.mem_append, Finset.mem_toList, LambdaPlusSetup.graphPlus,
        Finset.mem_union, Finset.mem_sdiff]
      tauto
  have hgreedy : ∀ a s, greedyMatching (πP ++ πA a ++ πB s) = LP.fixedP := by
    intro a s
    rw [List.append_assoc]
    refine greedyMatching_prefix_maximal (LP.isMaximalMatching_fixedP a s)
      (fun e => Finset.mem_toList) (fun e he => ?_)
    have hs := (isEdgeStream_iff.mp (hstream a s)).2 e
    exact hs.mp (by rw [List.append_assoc]; exact List.mem_append_right _ he)
  obtain ⟨alg, halg_supp, halg_err⟩ := yao_averaging_exists μ LP.dist
    (fun alg p => ¬ LP.ApproximatesPlus (2 / 3 + ε) p.1 p.2
      (alg.run (πP ++ πA p.1 ++ πB p.2)))
    (fun p => by
      have hc := hCorrect (LP.graphPlus p.1 p.2) (πP ++ πA p.1 ++ πB p.2) (hstream p.1 p.2)
      simpa only [LambdaPlusSetup.approximatesPlus_iff] using hc)
  have hpass2_space : (alg.pass2 LP.fixedP).SpaceLE (Fintype.card U * Fintype.card W) b :=
    (TwoPassGreedyStreaming.spaceLE_iff.mp
      ((RandomizedTwoPassGreedy.spaceLE_iff.mp hSpace) alg halg_supp)) LP.fixedP
  obtain ⟨enc, henc⟩ := hpass2_space
  have : Nonempty σ := ⟨(alg.pass2 LP.fixedP).init⟩
  let Pplus : OneWayProtocol LP.AliceInput (Fin LP.t) (Finset (U × W)) b :=
    { alice := fun a => enc ((alg.pass2 LP.fixedP).state (πP ++ πA a))
      bob := fun msg s =>
        (alg.pass2 LP.fixedP).output
          ((alg.pass2 LP.fixedP).stateFrom
            (Function.invFunOn enc ((alg.pass2 LP.fixedP).reachable
              (Fintype.card U * Fintype.card W)) msg)
            (πB s)) }
  have hlen : ∀ a : LP.AliceInput, (πP ++ πA a).length ≤ Fintype.card U * Fintype.card W := by
    intro a
    have hnodup : (πP ++ πA a).Nodup :=
      (List.nodup_append.mp (isEdgeStream_iff.mp (hstream a ⟨0, LP.ht_pos⟩)).1).1
    have hle := hnodup.length_le_card
    simpa [Fintype.card_prod] using hle
  have hrun_eq : ∀ a s, Pplus.run a s = alg.run (πP ++ πA a ++ πB s) := by
    intro a s
    have hreach := (alg.pass2 LP.fixedP).state_mem_reachable (hlen a)
    have hdec : Function.invFunOn enc
        ((alg.pass2 LP.fixedP).reachable (Fintype.card U * Fintype.card W))
        (enc ((alg.pass2 LP.fixedP).state (πP ++ πA a))) =
        (alg.pass2 LP.fixedP).state (πP ++ πA a) :=
      henc.leftInvOn_invFunOn hreach
    simp only [OneWayProtocol.run_eq, Pplus, TwoPassGreedyStreaming.run_eq, hgreedy,
      Cslib.Streaming.Algorithm.run]
    rw [hdec, ← Cslib.Streaming.Algorithm.state_append]
  have hPerr : (LP.dist.toOuterMeasure
      {p | ¬ LP.ApproximatesPlus (2 / 3 + ε) p.1 p.2 (Pplus.run p.1 p.2)}).toReal ≤ η := by
    simpa only [hrun_eq] using halg_err
  exact hproto b Pplus hPerr

end Papers.arxiv_2107_07841
