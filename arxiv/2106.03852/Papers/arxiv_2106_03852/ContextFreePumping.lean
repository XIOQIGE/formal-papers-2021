module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2106_03852.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Context-Free Pumping Lemma and Dyck Language Membership

This module provides self-contained proofs under standard Lean axioms for the context-free
language results used in Section 6 (``) of `arXiv:2106.03852`:

- The Bar-Hillel pumping lemma for Mathlib's `ContextFreeGrammar`, proved directly via
  minimum-size parse trees (without requiring Chomsky normal form conversion).
- Non-context-freeness of equal-count ternary languages containing `aⁿ bⁿ cⁿ`, in particular
  `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`.
- Context-freeness of the Dyck language `dyckLang`.

## Main results

- `contextFree_pumping_lemma`: the pumping lemma for `Language.IsContextFree`.
- `not_isContextFree_of_equal_counts`: any language containing `aⁿ bⁿ cⁿ` for all `n` whose
  words all satisfy `|w|_a = |w|_b = |w|_c` is not context-free.
- `dyckLang_isContextFree`: the Dyck language `dyckLang` is context-free.
-/

public section

namespace Papers.arxiv_2106_03852

section Pumping

universe u

variable {T : Type u}

mutual
  private inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → Type u
    | leaf (t : T) : ParseTree g (.terminal t)
    | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
        (cs : ParseForest g r.output) : ParseTree g (.nonterminal r.input)

  private inductive ParseForest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → Type u
    | nil : ParseForest g []
    | cons {s : Symbol T g.NT} {ss : List (Symbol T g.NT)}
        (hd : ParseTree g s) (tl : ParseForest g ss) : ParseForest g (s :: ss)
end

mutual
  private def ParseTree.yield {g : ContextFreeGrammar T} :
      {s : Symbol T g.NT} → ParseTree g s → List T
    | _, .leaf t => [t]
    | _, .node _ _ cs => cs.yield

  private def ParseForest.yield {g : ContextFreeGrammar T} :
      {ss : List (Symbol T g.NT)} → ParseForest g ss → List T
    | _, .nil => []
    | _, .cons hd tl => hd.yield ++ tl.yield
end

mutual
  private def ParseTree.size {g : ContextFreeGrammar T} : {s : Symbol T g.NT} → ParseTree g s → ℕ
    | _, .leaf _ => 1
    | _, .node _ _ cs => 1 + cs.size

  private def ParseForest.size {g : ContextFreeGrammar T} :
      {ss : List (Symbol T g.NT)} → ParseForest g ss → ℕ
    | _, .nil => 0
    | _, .cons hd tl => hd.size + tl.size
end

mutual
  private def ParseTree.height {g : ContextFreeGrammar T} : {s : Symbol T g.NT} → ParseTree g s → ℕ
    | _, .leaf _ => 0
    | _, .node _ _ cs => 1 + cs.height

  private def ParseForest.height {g : ContextFreeGrammar T} :
      {ss : List (Symbol T g.NT)} → ParseForest g ss → ℕ
    | _, .nil => 0
    | _, .cons hd tl => max hd.height tl.height
end

private def ParseForest.append {g : ContextFreeGrammar T} :
    {ss₁ ss₂ : List (Symbol T g.NT)} →
      ParseForest g ss₁ → ParseForest g ss₂ → ParseForest g (ss₁ ++ ss₂)
  | [], _, .nil, f₂ => f₂
  | _ :: _, _, .cons hd tl, f₂ => .cons hd (tl.append f₂)

private lemma ParseForest.append_yield {g : ContextFreeGrammar T} :
    ∀ {ss₁ ss₂ : List (Symbol T g.NT)} (f₁ : ParseForest g ss₁) (f₂ : ParseForest g ss₂),
      (f₁.append f₂).yield = f₁.yield ++ f₂.yield
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons hd tl, f₂ => by
    simp only [ParseForest.append, ParseForest.yield, ParseForest.append_yield tl f₂,
      List.append_assoc]

private def ParseForest.split {g : ContextFreeGrammar T} :
    (ss₁ : List (Symbol T g.NT)) → {ss₂ : List (Symbol T g.NT)} →
      ParseForest g (ss₁ ++ ss₂) → ParseForest g ss₁ × ParseForest g ss₂
  | [], _, f => (.nil, f)
  | _ :: ss₁, _, .cons hd tl =>
    let p := ParseForest.split ss₁ tl
    (.cons hd p.1, p.2)

private lemma ParseForest.split_yield {g : ContextFreeGrammar T} :
    ∀ (ss₁ : List (Symbol T g.NT)) {ss₂ : List (Symbol T g.NT)} (f : ParseForest g (ss₁ ++ ss₂)),
      (ParseForest.split ss₁ f).1.yield ++ (ParseForest.split ss₁ f).2.yield = f.yield
  | [], _, _ => rfl
  | _ :: ss₁, _, .cons hd tl => by
    simp only [ParseForest.split, ParseForest.yield, List.append_assoc,
      ParseForest.split_yield ss₁ tl]

private def ParseForest.ofTerminals (g : ContextFreeGrammar T) :
    (w : List T) → ParseForest g (w.map Symbol.terminal)
  | [] => .nil
  | t :: ts => .cons (.leaf t) (ParseForest.ofTerminals g ts)

private lemma ParseForest.ofTerminals_yield (g : ContextFreeGrammar T) :
    ∀ w : List T, (ParseForest.ofTerminals g w).yield = w
  | [] => rfl
  | t :: ts => by
    simp only [ParseForest.ofTerminals, ParseForest.yield, ParseTree.yield, List.singleton_append,
      ParseForest.ofTerminals_yield g ts]

mutual
  private lemma ParseTree.derives {g : ContextFreeGrammar T} :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s), g.Derives [s] (t.yield.map Symbol.terminal)
    | _, .leaf _ => ContextFreeGrammar.Derives.refl _
    | _, .node r hr cs =>
      have hprod : g.Produces [.nonterminal r.input] r.output :=
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      hprod.trans_derives cs.derives

  private lemma ParseForest.derives {g : ContextFreeGrammar T} :
      ∀ {ss : List (Symbol T g.NT)} (f : ParseForest g ss),
        g.Derives ss (f.yield.map Symbol.terminal)
    | _, .nil => ContextFreeGrammar.Derives.refl _
    | _, .cons (s := s) (ss := ss) hd tl => by
      simp only [ParseForest.yield, List.map_append]
      have h₁ : g.Derives ([s] ++ ss) (hd.yield.map Symbol.terminal ++ ss) :=
        hd.derives.append_right ss
      have h₂ : g.Derives (hd.yield.map Symbol.terminal ++ ss)
          (hd.yield.map Symbol.terminal ++ tl.yield.map Symbol.terminal) :=
        tl.derives.append_left _
      exact h₁.trans h₂
end

private lemma exists_forest_of_derives {g : ContextFreeGrammar T} {ss : List (Symbol T g.NT)}
    {w : List T} (h : g.Derives ss (w.map Symbol.terminal)) :
    ∃ f : ParseForest g ss, f.yield = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨ParseForest.ofTerminals g w, ParseForest.ofTerminals_yield g w⟩
  | @head u v hp _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    let f₀ : ParseForest g (p ++ (r.output ++ q)) := (List.append_assoc p r.output q) ▸ f
    let pq := ParseForest.split p f₀
    let rq := ParseForest.split r.output pq.2
    let f' : ParseForest g (p ++ ([.nonterminal r.input] ++ q)) :=
      pq.1.append (.cons (.node r hr rq.1) rq.2)
    have hcast : ∀ {l₁ l₂ : List (Symbol T g.NT)} (he : l₁ = l₂) (fl : ParseForest g l₁),
        (he ▸ fl).yield = fl.yield := by
      rintro l₁ _ rfl fl; rfl
    refine ⟨(List.append_assoc p [.nonterminal r.input] q).symm ▸ f', ?_⟩
    rw [hcast]
    simp only [f', ParseForest.append_yield, ParseForest.yield, ParseTree.yield]
    have h1 := ParseForest.split_yield p f₀
    have h2 := ParseForest.split_yield r.output pq.2
    have h3 : f₀.yield = f.yield := hcast _ f
    rw [h2, h1, h3, hf]

private lemma exists_tree_of_derives {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    {w : List T} (h : g.Derives [s] (w.map Symbol.terminal)) :
    ∃ t : ParseTree g s, t.yield = w := by
  obtain ⟨f, hf⟩ := exists_forest_of_derives h
  cases f with
  | cons hd tl =>
    cases tl with
    | nil =>
      refine ⟨hd, ?_⟩
      simpa only [ParseForest.yield, List.append_nil] using hf

private def branchBound (g : ContextFreeGrammar T) : ℕ :=
  max 2 (g.rules.sup fun r => r.output.length)

private lemma two_le_branchBound (g : ContextFreeGrammar T) : 2 ≤ branchBound g :=
  le_max_left _ _

private lemma rule_output_length_le_branchBound {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    r.output.length ≤ branchBound g :=
  le_trans (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr)
    (le_max_right _ _)

mutual
  private lemma ParseTree.yield_length_le {g : ContextFreeGrammar T} :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s),
        t.yield.length ≤ branchBound g ^ t.height
    | _, .leaf _ => by simp [ParseTree.yield, ParseTree.height]
    | _, .node r hr cs => by
      simp only [ParseTree.yield, ParseTree.height]
      calc cs.yield.length
          ≤ r.output.length * branchBound g ^ cs.height := cs.yield_length_le
        _ ≤ branchBound g * branchBound g ^ cs.height :=
          Nat.mul_le_mul_right _ (rule_output_length_le_branchBound hr)
        _ = branchBound g ^ (1 + cs.height) := by rw [Nat.add_comm, pow_succ']

  private lemma ParseForest.yield_length_le {g : ContextFreeGrammar T} :
      ∀ {ss : List (Symbol T g.NT)} (f : ParseForest g ss),
        f.yield.length ≤ ss.length * branchBound g ^ f.height
    | [], .nil => by simp [ParseForest.yield]
    | _ :: ss, .cons hd tl => by
      have hb : 1 ≤ branchBound g := le_trans (by decide) (two_le_branchBound g)
      simp only [ParseForest.yield, ParseForest.height, List.length_append, List.length_cons]
      have h1 : hd.yield.length ≤ branchBound g ^ max hd.height tl.height :=
        le_trans hd.yield_length_le (Nat.pow_le_pow_right hb (le_max_left _ _))
      have h2 : tl.yield.length ≤ ss.length * branchBound g ^ max hd.height tl.height :=
        le_trans tl.yield_length_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (le_max_right _ _)))
      calc hd.yield.length + tl.yield.length
          ≤ branchBound g ^ max hd.height tl.height +
              ss.length * branchBound g ^ max hd.height tl.height := Nat.add_le_add h1 h2
        _ = (ss.length + 1) * branchBound g ^ max hd.height tl.height := by ring
end

mutual
  private inductive TreeCtx (g : ContextFreeGrammar T) (hole : Symbol T g.NT) :
      Symbol T g.NT → Type u
    | here : TreeCtx g hole hole
    | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
        (c : ForestCtx g hole r.output) : TreeCtx g hole (.nonterminal r.input)

  private inductive ForestCtx (g : ContextFreeGrammar T) (hole : Symbol T g.NT) :
      List (Symbol T g.NT) → Type u
    | head {s : Symbol T g.NT} {ss : List (Symbol T g.NT)}
        (c : TreeCtx g hole s) (right : ParseForest g ss) : ForestCtx g hole (s :: ss)
    | tail {s : Symbol T g.NT} {ss : List (Symbol T g.NT)}
        (left : ParseTree g s) (c : ForestCtx g hole ss) : ForestCtx g hole (s :: ss)
end

mutual
  private def TreeCtx.fill {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {root : Symbol T g.NT} → TreeCtx g hole root → ParseTree g hole → ParseTree g root
    | _, .here, t => t
    | _, .node r hr c, t => .node r hr (c.fill t)

  private def ForestCtx.fill {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {ss : List (Symbol T g.NT)} → ForestCtx g hole ss → ParseTree g hole → ParseForest g ss
    | _, .head c right, t => .cons (c.fill t) right
    | _, .tail left c, t => .cons left (c.fill t)
end

mutual
  private def TreeCtx.leftYield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {root : Symbol T g.NT} → TreeCtx g hole root → List T
    | _, .here => []
    | _, .node _ _ c => c.leftYield

  private def ForestCtx.leftYield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {ss : List (Symbol T g.NT)} → ForestCtx g hole ss → List T
    | _, .head c _ => c.leftYield
    | _, .tail left c => left.yield ++ c.leftYield
end

mutual
  private def TreeCtx.rightYield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {root : Symbol T g.NT} → TreeCtx g hole root → List T
    | _, .here => []
    | _, .node _ _ c => c.rightYield

  private def ForestCtx.rightYield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {ss : List (Symbol T g.NT)} → ForestCtx g hole ss → List T
    | _, .head c right => c.rightYield ++ right.yield
    | _, .tail _ c => c.rightYield
end

mutual
  private lemma TreeCtx.fill_yield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      ∀ {root : Symbol T g.NT} (C : TreeCtx g hole root) (t : ParseTree g hole),
        (C.fill t).yield = C.leftYield ++ t.yield ++ C.rightYield
    | _, .here, _ => by simp [TreeCtx.fill, TreeCtx.leftYield, TreeCtx.rightYield]
    | _, .node _ _ c, t => by
      simp only [TreeCtx.fill, ParseTree.yield, TreeCtx.leftYield, TreeCtx.rightYield,
        c.fill_yield t]

  private lemma ForestCtx.fill_yield {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      ∀ {ss : List (Symbol T g.NT)} (c : ForestCtx g hole ss) (t : ParseTree g hole),
        (c.fill t).yield = c.leftYield ++ t.yield ++ c.rightYield
    | _, .head c right, t => by
      simp only [ForestCtx.fill, ParseForest.yield, ForestCtx.leftYield, ForestCtx.rightYield,
        c.fill_yield t, List.append_assoc]
    | _, .tail left c, t => by
      simp only [ForestCtx.fill, ParseForest.yield, ForestCtx.leftYield, ForestCtx.rightYield,
        c.fill_yield t, List.append_assoc]
end

mutual
  private def TreeCtx.ctxSize {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {root : Symbol T g.NT} → TreeCtx g hole root → ℕ
    | _, .here => 0
    | _, .node _ _ c => 1 + c.ctxSize

  private def ForestCtx.ctxSize {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      {ss : List (Symbol T g.NT)} → ForestCtx g hole ss → ℕ
    | _, .head c right => c.ctxSize + right.size
    | _, .tail left c => left.size + c.ctxSize
end

mutual
  private lemma TreeCtx.fill_size {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      ∀ {root : Symbol T g.NT} (C : TreeCtx g hole root) (t : ParseTree g hole),
        (C.fill t).size = C.ctxSize + t.size
    | _, .here, _ => by simp [TreeCtx.fill, TreeCtx.ctxSize]
    | _, .node _ _ c, t => by
      simp only [TreeCtx.fill, ParseTree.size, TreeCtx.ctxSize, c.fill_size t]
      omega

  private lemma ForestCtx.fill_size {g : ContextFreeGrammar T} {hole : Symbol T g.NT} :
      ∀ {ss : List (Symbol T g.NT)} (c : ForestCtx g hole ss) (t : ParseTree g hole),
        (c.fill t).size = c.ctxSize + t.size
    | _, .head c right, t => by
      simp only [ForestCtx.fill, ParseForest.size, ForestCtx.ctxSize, c.fill_size t]
      omega
    | _, .tail left c, t => by
      simp only [ForestCtx.fill, ParseForest.size, ForestCtx.ctxSize, c.fill_size t]
      omega
end

mutual
  private def TreeCtx.comp {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      {root : Symbol T g.NT} →
        TreeCtx g mid root → TreeCtx g hole mid → TreeCtx g hole root
    | _, .here, C₂ => C₂
    | _, .node r hr c, C₂ => .node r hr (c.comp C₂)

  private def ForestCtx.comp {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      {ss : List (Symbol T g.NT)} →
        ForestCtx g mid ss → TreeCtx g hole mid → ForestCtx g hole ss
    | _, .head c right, C₂ => .head (c.comp C₂) right
    | _, .tail left c, C₂ => .tail left (c.comp C₂)
end

mutual
  private lemma TreeCtx.comp_fill {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      ∀ {root : Symbol T g.NT} (C₁ : TreeCtx g mid root) (C₂ : TreeCtx g hole mid)
        (t : ParseTree g hole), (C₁.comp C₂).fill t = C₁.fill (C₂.fill t)
    | _, .here, _, _ => rfl
    | _, .node r hr c, C₂, t => by
      simp only [TreeCtx.comp, TreeCtx.fill, c.comp_fill C₂ t]

  private lemma ForestCtx.comp_fill {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      ∀ {ss : List (Symbol T g.NT)} (c : ForestCtx g mid ss) (C₂ : TreeCtx g hole mid)
        (t : ParseTree g hole), (c.comp C₂).fill t = c.fill (C₂.fill t)
    | _, .head c right, C₂, t => by
      simp only [ForestCtx.comp, ForestCtx.fill, c.comp_fill C₂ t]
    | _, .tail left c, C₂, t => by
      simp only [ForestCtx.comp, ForestCtx.fill, c.comp_fill C₂ t]
end

mutual
  private lemma TreeCtx.comp_ctxSize {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      ∀ {root : Symbol T g.NT} (C₁ : TreeCtx g mid root) (C₂ : TreeCtx g hole mid),
        (C₁.comp C₂).ctxSize = C₁.ctxSize + C₂.ctxSize
    | _, .here, _ => by simp [TreeCtx.comp, TreeCtx.ctxSize]
    | _, .node _ _ c, C₂ => by
      simp only [TreeCtx.comp, TreeCtx.ctxSize, c.comp_ctxSize C₂]
      omega

  private lemma ForestCtx.comp_ctxSize {g : ContextFreeGrammar T} {mid hole : Symbol T g.NT} :
      ∀ {ss : List (Symbol T g.NT)} (c : ForestCtx g mid ss) (C₂ : TreeCtx g hole mid),
        (c.comp C₂).ctxSize = c.ctxSize + C₂.ctxSize
    | _, .head c right, C₂ => by
      simp only [ForestCtx.comp, ForestCtx.ctxSize, c.comp_ctxSize C₂]
      omega
    | _, .tail left c, C₂ => by
      simp only [ForestCtx.comp, ForestCtx.ctxSize, c.comp_ctxSize C₂]
      omega
end

private def TreeCtx.iter {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    (C : TreeCtx g s s) : ℕ → ParseTree g s → ParseTree g s
  | 0, t => t
  | n + 1, t => C.fill (C.iter n t)

private lemma TreeCtx.iter_yield {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    (C : TreeCtx g s s) (t : ParseTree g s) :
    ∀ n : ℕ, (C.iter n t).yield =
      (List.replicate n C.leftYield).flatten ++ t.yield ++
        (List.replicate n C.rightYield).flatten
  | 0 => by simp [TreeCtx.iter]
  | n + 1 => by
    simp only [TreeCtx.iter, TreeCtx.fill_yield, TreeCtx.iter_yield C t n,
      List.replicate_succ, List.flatten_cons]
    have hrep : (List.replicate n C.rightYield).flatten ++ C.rightYield =
        C.rightYield ++ (List.replicate n C.rightYield).flatten := by
      clear t
      induction n with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]
    simp only [List.append_assoc, hrep]

private lemma ParseForest.height_eq_zero_of_nil {g : ContextFreeGrammar T}
    {ss : List (Symbol T g.NT)} (f : ParseForest g ss) (h : ss = []) : f.height = 0 := by
  subst h
  cases f
  rfl

private lemma ParseForest.exists_max_child {g : ContextFreeGrammar T} :
    ∀ {ss : List (Symbol T g.NT)} (f : ParseForest g ss), ss ≠ [] →
      ∃ (s : Symbol T g.NT) (fc : ForestCtx g s ss) (t : ParseTree g s),
        fc.fill t = f ∧ t.height = f.height
  | [], .nil, hne => absurd rfl hne
  | s :: [], .cons hd .nil, _ =>
    ⟨s, .head .here .nil, hd, rfl, by simp [ParseForest.height]⟩
  | s :: s' :: ss', .cons hd tl, _ => by
    obtain ⟨s₂, fc₂, t₂, hfill₂, hht₂⟩ := tl.exists_max_child (by simp)
    by_cases hle : tl.height ≤ hd.height
    · refine ⟨s, .head .here tl, hd, rfl, ?_⟩
      simp only [ParseForest.height, max_eq_left hle]
    · push Not at hle
      refine ⟨s₂, .tail hd fc₂, t₂, by simp only [ForestCtx.fill, hfill₂], ?_⟩
      simp only [ParseForest.height, max_eq_right (le_of_lt hle), hht₂]

private lemma ParseTree.exists_subtree_of_height {g : ContextFreeGrammar T} :
    ∀ {s : Symbol T g.NT} (t : ParseTree g s) (h : ℕ), 1 ≤ h → h ≤ t.height →
      ∃ (A : g.NT) (C : TreeCtx g (.nonterminal A) s) (t' : ParseTree g (.nonterminal A)),
        C.fill t' = t ∧ t'.height = h
  | _, .leaf _, h, hpos, hle => by
    simp only [ParseTree.height] at hle
    omega
  | _, .node r hr cs, h, hpos, hle => by
    by_cases heq : 1 + cs.height = h
    · exact ⟨r.input, .here, .node r hr cs, rfl, heq⟩
    · have hcs : h ≤ cs.height := by
        simp only [ParseTree.height] at hle
        omega
      have hssne : r.output ≠ [] := by
        intro hnil
        have hz := cs.height_eq_zero_of_nil hnil
        omega
      obtain ⟨s₁, fc₁, t₁, hfill₁, hht₁⟩ := cs.exists_max_child hssne
      have ht₁ : h ≤ t₁.height := by omega
      have ht₁_lt : t₁.height < (ParseTree.node r hr cs).height := by
        simp only [ParseTree.height]
        omega
      obtain ⟨A, C', t', hfill', hht'⟩ := t₁.exists_subtree_of_height h hpos ht₁
      refine ⟨A, (TreeCtx.node r hr fc₁).comp C', t', ?_, hht'⟩
      rw [TreeCtx.comp_fill, hfill', TreeCtx.fill, hfill₁]
termination_by _ t _ _ _ => t.height
decreasing_by exact ht₁_lt

private inductive NTChain (g : ContextFreeGrammar T) [DecidableEq g.NT] : ℕ → g.NT → Type u
  | base {A : g.NT} (hA : A ∈ g.rules.image ContextFreeRule.input)
      (t : ParseTree g (.nonterminal A)) : NTChain g 0 A
  | step {m : ℕ} {A B : g.NT}
      (hA : A ∈ g.rules.image ContextFreeRule.input)
      (C : TreeCtx g (.nonterminal B) (.nonterminal A)) (hpos : 0 < C.ctxSize)
      (rest : NTChain g m B) : NTChain g (m + 1) A

private def NTChain.toTree {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    {m : ℕ} → {A : g.NT} → NTChain g m A → ParseTree g (.nonterminal A)
  | _, _, .base _ t => t
  | _, _, .step _ C _ rest => C.fill rest.toTree

private def NTChain.ntAt {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    {m : ℕ} → {A : g.NT} → NTChain g m A → Fin (m + 1) → g.NT
  | 0, A, .base _ _, _ => A
  | _ + 1, A, .step _ _ _ rest, i => Fin.cases A (fun j => rest.ntAt j) i

private lemma NTChain.ntAt_mem {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ {m : ℕ} {A : g.NT} (ch : NTChain g m A) (i : Fin (m + 1)),
      ch.ntAt i ∈ g.rules.image ContextFreeRule.input
  | 0, _, .base hA _, _ => hA
  | _ + 1, _, .step hA _ _ rest, i =>
    Fin.cases hA (fun j => rest.ntAt_mem j) i

private lemma NTChain.split_head {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ {m : ℕ} {A : g.NT} (ch : NTChain g m A) (j : Fin m),
      ∃ (C : TreeCtx g (.nonterminal (ch.ntAt j.succ)) (.nonterminal A))
        (t : ParseTree g (.nonterminal (ch.ntAt j.succ))),
        0 < C.ctxSize ∧ C.fill t = ch.toTree
  | 0, _, .base _ _, j => Fin.elim0 j
  | m + 1, A, .step _ C hpos rest, j => by
    cases j using Fin.cases with
    | zero =>
      cases rest with
      | base _ t =>
        exact ⟨C, t, hpos, rfl⟩
      | step _ C' _ rest' =>
        exact ⟨C, C'.fill rest'.toTree, hpos, rfl⟩
    | succ j' =>
      obtain ⟨C', t', _, hfill'⟩ := rest.split_head j'
      have hsz : 0 < (C.comp C').ctxSize := by rw [TreeCtx.comp_ctxSize]; omega
      have hfl : (C.comp C').fill t' = C.fill rest.toTree := by rw [TreeCtx.comp_fill, hfill']
      exact ⟨C.comp C', t', hsz, hfl⟩

private lemma NTChain.split_pair {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ {m : ℕ} {A : g.NT} (ch : NTChain g m A) (i j : Fin (m + 1)), i < j →
      ∃ (C₁ : TreeCtx g (.nonterminal (ch.ntAt i)) (.nonterminal A))
        (C₂ : TreeCtx g (.nonterminal (ch.ntAt j)) (.nonterminal (ch.ntAt i)))
        (t₂ : ParseTree g (.nonterminal (ch.ntAt j))),
        0 < C₂.ctxSize ∧ C₁.fill (C₂.fill t₂) = ch.toTree
  | 0, _, .base _ _, i, j, hij => by omega
  | m + 1, A, .step hA C hpos rest, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        obtain ⟨C₂, t₂, hpos₂, hfill₂⟩ := (NTChain.step hA C hpos rest).split_head j'
        exact ⟨.here, C₂, t₂, hpos₂, hfill₂⟩
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      | succ j' =>
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
        obtain ⟨C₁, C₂, t₂, hpos₂, hfill₂⟩ := rest.split_pair i' j' hij'
        have hfl : (C.comp C₁).fill (C₂.fill t₂) = C.fill rest.toTree := by
          rw [TreeCtx.comp_fill, hfill₂]
        exact ⟨C.comp C₁, C₂, t₂, hpos₂, hfl⟩

private lemma NTChain.exists_of_height {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ (m : ℕ) {A : g.NT} (t : ParseTree g (.nonterminal A)),
      m + 1 ≤ t.height → ∃ ch : NTChain g m A, ch.toTree = t
  | 0, _, .node r hr cs, _ =>
    ⟨.base (Finset.mem_image.mpr ⟨r, hr, rfl⟩) (.node r hr cs), rfl⟩
  | m + 1, _, .node r hr cs, hm => by
    simp only [ParseTree.height] at hm
    have hA : r.input ∈ g.rules.image ContextFreeRule.input :=
      Finset.mem_image.mpr ⟨r, hr, rfl⟩
    have hssne : r.output ≠ [] := by
      intro hnil
      have hz := cs.height_eq_zero_of_nil hnil
      omega
    obtain ⟨s₁, fc₁, t₁, hfill₁, hht₁⟩ := cs.exists_max_child hssne
    cases t₁ with
    | leaf _ =>
      simp only [ParseTree.height] at hht₁
      omega
    | node r₁ hr₁ cs₁ =>
      obtain ⟨rest, hrest⟩ :=
        NTChain.exists_of_height m (.node r₁ hr₁ cs₁) (by omega)
      refine ⟨.step hA (.node r hr fc₁) (by simp [TreeCtx.ctxSize]) rest, ?_⟩
      simp only [NTChain.toTree, TreeCtx.fill, hrest, hfill₁]

private lemma treeCtx_cast_fill {g : ContextFreeGrammar T} {A B : g.NT} (h : A = B)
    (C : TreeCtx g (.nonterminal B) (.nonterminal A))
    (t : ParseTree g (.nonterminal B)) :
    (h.symm ▸ C : TreeCtx g (.nonterminal A) (.nonterminal A)).fill
      (h.symm ▸ t : ParseTree g (.nonterminal A)) = C.fill t := by
  subst h; rfl

private lemma treeCtx_cast_ctxSize {g : ContextFreeGrammar T} {A B : g.NT} (h : A = B)
    (C : TreeCtx g (.nonterminal B) (.nonterminal A)) :
    (h.symm ▸ C : TreeCtx g (.nonterminal A) (.nonterminal A)).ctxSize = C.ctxSize := by
  subst h; rfl

/-- **Bar-Hillel Pumping Lemma for Context-Free Languages**: for every context-free language `L`,
there exists a pumping length `p ≥ 1` such that every word `w ∈ L` with `p ≤ w.length` decomposes
as `w = u ++ v ++ x ++ y ++ z` with `(v ++ x ++ y).length ≤ p`, `v ++ y ≠ []`, and
`u ++ (List.replicate i v).flatten ++ x ++ (List.replicate i y).flatten ++ z ∈ L` for all `i`. -/
theorem contextFree_pumping_lemma {L : Language T} (hL : L.IsContextFree) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        (v ++ x ++ y).length ≤ p ∧
        v ++ y ≠ [] ∧
        ∀ i : ℕ,
          u ++ (List.replicate i v).flatten ++ x ++ (List.replicate i y).flatten ++ z ∈ L := by
  classical
  obtain ⟨g, rfl⟩ := hL
  let activeNTs : Finset g.NT := g.rules.image ContextFreeRule.input
  let k : ℕ := activeNTs.card
  let b : ℕ := branchBound g
  let p : ℕ := b ^ (k + 1)
  have hb2 : 2 ≤ b := two_le_branchBound g
  have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  refine ⟨p, hp1, ?_⟩
  intro w hw hlen
  have hder : g.Derives [.nonterminal g.initial] (w.map Symbol.terminal) :=
    (g.mem_language_iff w).mp hw
  have hex : ∃ n : ℕ, ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w ∧ t.size = n := by
    obtain ⟨t, ht⟩ := exists_tree_of_derives hder
    exact ⟨t.size, t, ht, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨t, htyield, htsize⟩ := Nat.find_spec hex
  have hmin : ∀ t' : ParseTree g (.nonterminal g.initial), t'.yield = w → t.size ≤ t'.size := by
    intro t' ht'
    rw [htsize]
    exact Nat.find_min' hex ⟨t', ht', rfl⟩
  have hht : k + 1 ≤ t.height := by
    by_contra hlt
    push Not at hlt
    have hle : t.height ≤ k := by omega
    have hbound : w.length ≤ b ^ k := by
      rw [← htyield]
      exact le_trans t.yield_length_le (Nat.pow_le_pow_right (by omega) hle)
    have hpow : b ^ k < b ^ (k + 1) := by
      rw [pow_succ]
      have hpos : 0 < b ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      nlinarith
    omega
  obtain ⟨A₀, C_top, t₀, hfill_top, hht₀⟩ :=
    t.exists_subtree_of_height (k + 1) (Nat.succ_pos _) hht
  obtain ⟨ch, hch⟩ := NTChain.exists_of_height k t₀ (le_of_eq hht₀.symm)
  let f : Fin (k + 1) → {A : g.NT // A ∈ activeNTs} := fun i => ⟨ch.ntAt i, ch.ntAt_mem i⟩
  have hcard : Fintype.card {A : g.NT // A ∈ activeNTs} < Fintype.card (Fin (k + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin, k]
    omega
  obtain ⟨i, j, hij_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hnt_eq_of : ∀ a b : Fin (k + 1), f a = f b → ch.ntAt a = ch.ntAt b := fun _ _ h =>
    congrArg Subtype.val h
  obtain ⟨i', j', hij, hnt_eq⟩ : ∃ i' j' : Fin (k + 1), i' < j' ∧ ch.ntAt i' = ch.ntAt j' := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j, hlt, hnt_eq_of i j hfeq⟩
    · exact ⟨j, i, hgt, (hnt_eq_of i j hfeq).symm⟩
  obtain ⟨C₁, C₂, t₂, hpos₂, hfill_ch⟩ := ch.split_pair i' j' hij
  let C₂' : TreeCtx g (.nonterminal (ch.ntAt i')) (.nonterminal (ch.ntAt i')) :=
    hnt_eq.symm ▸ C₂
  let t₂' : ParseTree g (.nonterminal (ch.ntAt i')) := hnt_eq.symm ▸ t₂
  have hC₂'_fill : C₂'.fill t₂' = C₂.fill t₂ :=
    treeCtx_cast_fill hnt_eq C₂ t₂
  have hC₂'_size : C₂'.ctxSize = C₂.ctxSize :=
    treeCtx_cast_ctxSize hnt_eq C₂
  let C_outer : TreeCtx g (.nonterminal (ch.ntAt i')) (.nonterminal g.initial) :=
    C_top.comp C₁
  have hfill_full : C_outer.fill (C₂'.fill t₂') = t := by
    rw [TreeCtx.comp_fill, hC₂'_fill, hfill_ch, hch, hfill_top]
  let u := C_outer.leftYield
  let v := C₂'.leftYield
  let x := t₂'.yield
  let y := C₂'.rightYield
  let z := C_outer.rightYield
  refine ⟨u, v, x, y, z, ?_, ?_, ?_, ?_⟩
  · have hyield := congrArg ParseTree.yield hfill_full
    rw [htyield, TreeCtx.fill_yield, TreeCtx.fill_yield] at hyield
    simpa only [u, v, x, y, z, List.append_assoc] using hyield.symm
  · have hsub_yield : (C₂'.fill t₂').yield = v ++ x ++ y := by
      simpa only [v, x, y] using C₂'.fill_yield t₂'
    have hbound₀ : t₀.yield.length ≤ p := by
      calc t₀.yield.length
          ≤ b ^ t₀.height := t₀.yield_length_le
        _ = p := by rw [hht₀]
    have ht₀_eq : C₁.fill (C₂'.fill t₂') = t₀ := by
      rw [hC₂'_fill, hfill_ch, hch]
    have ht₀_yield := congrArg ParseTree.yield ht₀_eq
    rw [TreeCtx.fill_yield, hsub_yield] at ht₀_yield
    have hle_sub : (v ++ x ++ y).length ≤ t₀.yield.length := by
      rw [← ht₀_yield]
      simp only [List.length_append]
      omega
    exact le_trans hle_sub hbound₀
  · intro hvy
    have hv : v = [] := (List.append_eq_nil_iff.mp hvy).1
    have hy : y = [] := (List.append_eq_nil_iff.mp hvy).2
    let t_small : ParseTree g (.nonterminal g.initial) := C_outer.fill t₂'
    have hsmall_yield : t_small.yield = w := by
      have hfull := congrArg ParseTree.yield hfill_full
      rw [htyield, TreeCtx.fill_yield, TreeCtx.fill_yield] at hfull
      rw [TreeCtx.fill_yield]
      change u ++ x ++ z = w
      rw [← hfull]
      simp only [u, v, x, y, z, hv, hy, List.nil_append, List.append_nil]
    have hle_size : t.size ≤ t_small.size := hmin t_small hsmall_yield
    have ht_eq_size : t.size = C_outer.ctxSize + (C₂'.ctxSize + t₂'.size) := by
      rw [← hfill_full, TreeCtx.fill_size, TreeCtx.fill_size]
    have hsmall_size : t_small.size = C_outer.ctxSize + t₂'.size :=
      C_outer.fill_size t₂'
    omega
  · intro m
    let tm : ParseTree g (.nonterminal g.initial) := C_outer.fill (C₂'.iter m t₂')
    have htm_yield : tm.yield =
        u ++ (List.replicate m v).flatten ++ x ++ (List.replicate m y).flatten ++ z := by
      simp only [tm, TreeCtx.fill_yield, TreeCtx.iter_yield, u, v, x, y, z, List.append_assoc]
    rw [g.mem_language_iff, ← htm_yield]
    exact tm.derives

/-- Any language over an alphabet containing three distinct symbols `a, b, c` that includes
`aⁿ bⁿ cⁿ` for every `n` and whose words all satisfy `|w|_a = |w|_b = |w|_c` is not context-free. -/
theorem not_isContextFree_of_equal_counts [DecidableEq T]
    {a b c : T} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {L : Language T}
    (hmem : ∀ n : ℕ, List.replicate n a ++ List.replicate n b ++ List.replicate n c ∈ L)
    (heq : ∀ w ∈ L, w.count a = w.count b ∧ w.count b = w.count c) :
    ¬ L.IsContextFree := by
  intro hcf
  obtain ⟨p, hp1, hpump⟩ := contextFree_pumping_lemma hcf
  let w := List.replicate p a ++ List.replicate p b ++ List.replicate p c
  have hwL : w ∈ L := hmem p
  have hwlen : p ≤ w.length := by
    simp only [w, List.length_append, List.length_replicate]
    omega
  obtain ⟨u, v, x, y, z, hw_eq, hvxy_len, hvy_ne, hpump_i⟩ := hpump w hwL hwlen
  have hw2 : u ++ (List.replicate 2 v).flatten ++ x ++ (List.replicate 2 y).flatten ++ z ∈ L :=
    hpump_i 2
  have hcount_eq := heq _ hw2
  have hcount_w := heq w hwL
  have hcnt : ∀ d : T,
      (u ++ (List.replicate 2 v).flatten ++ x ++ (List.replicate 2 y).flatten ++ z).count d =
        w.count d + (v ++ y).count d := by
    intro d
    rw [hw_eq]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.count_append]
    omega
  have hvy_ab : (v ++ y).count a = (v ++ y).count b := by
    have h1 := hcount_eq.1
    rw [hcnt a, hcnt b, hcount_w.1] at h1
    omega
  have hvy_bc : (v ++ y).count b = (v ++ y).count c := by
    have h2 := hcount_eq.2
    rw [hcnt b, hcnt c, hcount_w.2] at h2
    omega
  have hvy_pos : 0 < (v ++ y).count a := by
    have hmem_vy : ∃ d ∈ v ++ y, True := by
      cases h : v ++ y with
      | nil => exact absurd h hvy_ne
      | cons d _ => exact ⟨d, List.mem_cons_self, trivial⟩
    obtain ⟨d, hd, _⟩ := hmem_vy
    have hdw : d ∈ w := by
      rw [hw_eq]
      simp only [List.mem_append] at hd ⊢
      rcases hd with hv | hy
      · exact Or.inl (Or.inl (Or.inl (Or.inr hv)))
      · exact Or.inl (Or.inr hy)
    simp only [w, List.mem_append, List.mem_replicate] at hdw
    rcases hdw with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact List.count_pos_iff.mpr hd
    · rw [hvy_ab]; exact List.count_pos_iff.mpr hd
    · rw [hvy_ab, hvy_bc]; exact List.count_pos_iff.mpr hd
  have ha_vxy : a ∈ v ++ x ++ y := by
    have ha_vy : a ∈ v ++ y := List.count_pos_iff.mp hvy_pos
    simp only [List.mem_append] at ha_vy ⊢
    rcases ha_vy with hv | hy
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hy
  have hc_vxy : c ∈ v ++ x ++ y := by
    have hc_vy : c ∈ v ++ y := List.count_pos_iff.mp (by omega)
    simp only [List.mem_append] at hc_vy ⊢
    rcases hc_vy with hv | hy
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hy
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ha_vxy
  obtain ⟨ic, hic_lt, hic_eq⟩ := List.getElem_of_mem hc_vxy
  have hw_eq' : w = u ++ (v ++ x ++ y) ++ z := by
    simpa only [List.append_assoc] using hw_eq
  have hw_get : ∀ (k : ℕ) (hk : k < (v ++ x ++ y).length),
      w[u.length + k]? = some ((v ++ x ++ y)[k]'hk) := by
    intro k hk
    rw [hw_eq', List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hia_pos : u.length + ia < p := by
    by_contra hge
    push Not at hge
    have hval := hw_get ia hia_lt
    rw [hia_eq] at hval
    have hlt_w : u.length + ia < w.length := by
      rw [hw_eq']; simp only [List.length_append] at hia_lt ⊢; omega
    have hwa : w[u.length + ia]? ≠ some a := by
      rw [List.getElem?_eq_getElem hlt_w]
      intro heq_s
      have hval' := Option.some.inj heq_s
      have hwa' : w[u.length + ia]'hlt_w ≠ a := by
        simp only [w, List.append_assoc]
        rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
        by_cases hlt2 : u.length + ia - p < p
        · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hlt2),
            List.getElem_replicate]
          exact hab.symm
        · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
            List.getElem_replicate]
          exact hac.symm
      exact hwa' hval'
    exact hwa hval
  have hic_pos : 2 * p ≤ u.length + ic := by
    by_contra hlt
    push Not at hlt
    have hval := hw_get ic hic_lt
    rw [hic_eq] at hval
    have hlt_w : u.length + ic < w.length := by
      rw [hw_eq']; simp only [List.length_append] at hic_lt ⊢; omega
    have hwc : w[u.length + ic]? ≠ some c := by
      rw [List.getElem?_eq_getElem hlt_w]
      intro heq_s
      have hval' := Option.some.inj heq_s
      have hwc' : w[u.length + ic]'hlt_w ≠ c := by
        simp only [w]
        rw [List.getElem_append_left (by
          simp only [List.length_append, List.length_replicate]; omega)]
        by_cases hlt1 : u.length + ic < p
        · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hlt1),
            List.getElem_replicate]
          exact hac
        · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega),
            List.getElem_replicate]
          exact hbc
      exact hwc' hval'
    exact hwc hval
  omega

end Pumping

/-! ### Context-Freeness of the Dyck Language -/

/-- Nonterminals for the context-free grammar generating `dyckLang`. -/
private inductive DyckNT
  | S
  deriving DecidableEq

private abbrev dyckCFG : ContextFreeGrammar BinSym where
  NT := DyckNT
  initial := .S
  rules :=
    { ⟨.S, []⟩,
      ⟨.S, [.terminal .a, .nonterminal .S, .terminal .b, .nonterminal .S]⟩ }

private def termProj : List (Symbol BinSym DyckNT) → List BinSym
  | [] => []
  | .terminal t :: xs => t :: termProj xs
  | .nonterminal _ :: xs => termProj xs

private lemma termProj_append (l₁ l₂ : List (Symbol BinSym DyckNT)) :
    termProj (l₁ ++ l₂) = termProj l₁ ++ termProj l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | terminal t => simp only [List.cons_append, termProj, ih]
    | nonterminal _ => simp only [List.cons_append, termProj, ih]

private lemma termProj_map_terminal (w : List BinSym) :
    termProj (w.map Symbol.terminal) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, termProj, ih]

/-- The Dyck language `dyckLang` is context-free (`D ∈ CF`). -/
theorem dyckLang_isContextFree : dyckLang.IsContextFree := by
  classical
  refine ⟨dyckCFG, ?_⟩
  ext w
  rw [dyckCFG.mem_language_iff]
  constructor
  · intro hder
    have hstep : ∀ s s' : List (Symbol BinSym DyckNT),
        termProj s ∈ dyckLang → dyckCFG.Produces s s' → termProj s' ∈ dyckLang := by
      intro s s' hs_dyck hprod
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      have hr' : r = ⟨.S, []⟩ ∨
          r = ⟨.S, [.terminal .a, .nonterminal .S, .terminal .b, .nonterminal .S]⟩ := by
        dsimp only [dyckCFG] at hr
        rcases Finset.mem_insert.mp hr with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mp h2)
      rcases hr' with rfl | rfl
      · simpa only [termProj_append, termProj, List.nil_append, List.append_nil] using hs_dyck
      · simp only [termProj_append, termProj, List.append_nil] at hs_dyck ⊢
        set P := termProj p
        set Q := termProj q
        rw [mem_dyckLang_iff] at hs_dyck ⊢
        have hab : (BinSym.a == BinSym.b) = false := rfl
        have hba : (BinSym.b == BinSym.a) = false := rfl
        refine ⟨?_, ?_⟩
        · simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
            hab, hba, Bool.false_eq_true, List.count_nil] at hs_dyck ⊢
          omega
        · intro i
          by_cases h1 : i ≤ P.length
          · have htake : (P ++ [BinSym.a, BinSym.b] ++ Q).take i = (P ++ Q).take i := by
              rw [List.append_assoc, List.take_append_of_le_length h1,
                List.take_append_of_le_length h1]
            rw [htake]
            exact hs_dyck.2 i
          · by_cases h2 : i = P.length + 1
            · subst h2
              have htake : (P ++ [BinSym.a, BinSym.b] ++ Q).take (P.length + 1) =
                  P ++ [BinSym.a] := by
                rw [List.append_assoc, List.take_append]
                simp
              rw [htake]
              have hP := hs_dyck.2 P.length
              rw [List.take_left] at hP
              simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
                hab, Bool.false_eq_true]
              omega
            · have hge : P.length + 2 ≤ i := by omega
              have htake : (P ++ [BinSym.a, BinSym.b] ++ Q).take i =
                  P ++ [BinSym.a, BinSym.b] ++ Q.take (i - (P.length + 2)) := by
                rw [List.take_append, List.take_of_length_le (by simp; omega)]
                simp only [List.length_append, List.length_cons, List.length_nil]
              have hPQ := hs_dyck.2 (i - 2)
              have htake2 : (P ++ Q).take (i - 2) = P ++ Q.take (i - (P.length + 2)) := by
                rw [List.take_append, List.take_of_length_le (by omega)]
                congr 2
                omega
              rw [htake2] at hPQ
              rw [htake]
              simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
                hab, hba, Bool.false_eq_true, List.count_nil] at hPQ ⊢
              omega
    have hmain : ∀ s : List (Symbol BinSym DyckNT),
        dyckCFG.Derives [.nonterminal .S] s → termProj s ∈ dyckLang := by
      intro s hs
      induction hs with
      | refl => exact nil_mem_dyckLang
      | tail _ hprod ih => exact hstep _ _ ih hprod
    have hres := hmain (w.map Symbol.terminal) hder
    rwa [termProj_map_terminal] at hres
  · intro hw
    have hex : ∃ d : DyckWord, d.toList.map dyckStepToBinSym = w := by
      rcases mem_dyckLang_iff.mp hw with ⟨heq, hpref⟩
      let u := w.map dyckStepToBinSym.symm
      have hcountU : u.count DyckStep.U = w.count BinSym.a :=
        List.count_map_of_injective w dyckStepToBinSym.symm
          dyckStepToBinSym.symm.injective BinSym.a
      have hcountD : u.count DyckStep.D = w.count BinSym.b :=
        List.count_map_of_injective w dyckStepToBinSym.symm
          dyckStepToBinSym.symm.injective BinSym.b
      refine ⟨⟨u, by rw [hcountU, hcountD, heq], fun i => by
        have hU : (u.take i).count DyckStep.U = (w.take i).count BinSym.a := by
          rw [show u.take i = (w.take i).map dyckStepToBinSym.symm from (List.map_take ..).symm]
          exact List.count_map_of_injective (w.take i) dyckStepToBinSym.symm
            dyckStepToBinSym.symm.injective BinSym.a
        have hD : (u.take i).count DyckStep.D = (w.take i).count BinSym.b := by
          rw [show u.take i = (w.take i).map dyckStepToBinSym.symm from (List.map_take ..).symm]
          exact List.count_map_of_injective (w.take i) dyckStepToBinSym.symm
            dyckStepToBinSym.symm.injective BinSym.b
        rw [hU, hD]; exact hpref i⟩, by simp [u]⟩
    obtain ⟨d, rfl⟩ := hex
    have hrule_nil : (⟨.S, []⟩ : ContextFreeRule BinSym DyckNT) ∈ dyckCFG.rules :=
      Finset.mem_insert_self _ _
    have hrule_rec : (⟨.S, [.terminal .a, .nonterminal .S, .terminal .b, .nonterminal .S]⟩ :
        ContextFreeRule BinSym DyckNT) ∈ dyckCFG.rules :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    suffices ∀ n (d : DyckWord), d.semilength ≤ n →
        dyckCFG.Derives [.nonterminal .S]
          ((d.toList.map dyckStepToBinSym).map Symbol.terminal) from
      this d.semilength d le_rfl
    intro n
    induction n with
    | zero =>
      intro d hd
      have hzero : d = 0 := by
        by_contra hne
        have hpos := DyckWord.pos_iff_ne_zero.mpr hne
        have hlt := DyckWord.strictMono_semilength hpos
        simp only [DyckWord.semilength_zero] at hlt
        omega
      subst hzero
      exact ContextFreeGrammar.Produces.single ⟨_, hrule_nil, ContextFreeRule.Rewrites.input_output⟩
    | succ n ih =>
      intro d hd
      by_cases hzero : d = 0
      · subst hzero
        exact ContextFreeGrammar.Produces.single
          ⟨_, hrule_nil, ContextFreeRule.Rewrites.input_output⟩
      · have hdecomp := DyckWord.nest_insidePart_add_outsidePart (p := d) hzero
        have hin_lt : d.insidePart.semilength < d.semilength :=
          DyckWord.semilength_insidePart_lt hzero
        have hout_lt : d.outsidePart.semilength < d.semilength :=
          DyckWord.semilength_outsidePart_lt hzero
        have hin := ih d.insidePart (by omega)
        have hout := ih d.outsidePart (by omega)
        have hstep0 : dyckCFG.Derives [.nonterminal .S]
            [.terminal .a, .nonterminal .S, .terminal .b, .nonterminal .S] :=
          ContextFreeGrammar.Produces.single ⟨_, hrule_rec, ContextFreeRule.Rewrites.input_output⟩
        have hstep1 : dyckCFG.Derives
            ([.terminal .a] ++ [.nonterminal .S] ++ [.terminal .b, .nonterminal .S])
            ([.terminal .a] ++ (d.insidePart.toList.map dyckStepToBinSym).map Symbol.terminal ++
              [.terminal .b, .nonterminal .S]) :=
          (hin.append_left [.terminal .a]).append_right [.terminal .b, .nonterminal .S]
        have hstep2 : dyckCFG.Derives
            ((([.terminal .a] ++ (d.insidePart.toList.map dyckStepToBinSym).map Symbol.terminal ++
              [.terminal .b]) ++ [.nonterminal .S]))
            ((([.terminal .a] ++ (d.insidePart.toList.map dyckStepToBinSym).map Symbol.terminal ++
              [.terminal .b]) ++
              (d.outsidePart.toList.map dyckStepToBinSym).map Symbol.terminal)) :=
          hout.append_left _
        have hlist :
            (([Symbol.terminal (N := DyckNT) .a] ++
                (d.insidePart.toList.map dyckStepToBinSym).map (Symbol.terminal (N := DyckNT)) ++
              [Symbol.terminal (N := DyckNT) .b]) ++
              (d.outsidePart.toList.map dyckStepToBinSym).map (Symbol.terminal (N := DyckNT))) =
            (d.toList.map dyckStepToBinSym).map (Symbol.terminal (N := DyckNT)) := by
          rw [← hdecomp]
          change _ = (((DyckStep.U :: d.insidePart.toList ++ [DyckStep.D]) ++
            d.outsidePart.toList).map dyckStepToBinSym).map (Symbol.terminal (N := DyckNT))
          simp [List.map_append, dyckStepToBinSym_U, dyckStepToBinSym_D, List.append_assoc]
        rw [← hlist]
        exact (hstep0.trans hstep1).trans
          (by simpa only [List.append_assoc, List.singleton_append] using hstep2)

end Papers.arxiv_2106_03852
