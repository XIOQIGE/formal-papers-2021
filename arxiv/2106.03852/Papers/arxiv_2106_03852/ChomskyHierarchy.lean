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

public import Papers.arxiv_2106_03852.Defs
public import Papers.arxiv_2106_03852.ContextSensitive
import Papers.arxiv_2106_03852.ContextFreePumping
import Papers.arxiv_2106_03852.ReversalDuality
import Papers.arxiv_2106_03852.AlphabetTransfer
import Papers.arxiv_2106_03852.NonGRCOWJ
import Papers.arxiv_2106_03852.LBASimulation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Comparisons with the Chomsky Hierarchy (Section 6)

This module formalizes Section 6 (``) of `arXiv:2106.03852`, comparing the language
classes `ROWJ`, `LOWJ`, `GRCOWJ`, and `GLCOWJ` with `REG`, `CF`, and `CS`:

- Reversal and injective alphabet-embedding transfers for `REG` and `CF`.
- Lemma 6 (``): `REG ⊂ ROWJ` and `REG ⊂ LOWJ`.
- Lemma 7 (``): `CF` is incomparable with `ROWJ` and `LOWJ`.
- Proposition 4 (``): `REG ⊂ GRCOWJ` and `REG ⊂ GLCOWJ`.
- Proposition 5 (``): `CF` is incomparable with `GRCOWJ` and `GLCOWJ`.
- Proposition 6 (``): `GRCOWJ ⊂ CS` and `GLCOWJ ⊂ CS`.

## Main definitions

- `equalCountBinLang`: `{w ∈ {a, b}* | |w|_a = |w|_b}`.
- `equalCountTriLang`: `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`.

## Main results

- `REG_subset_ROWJ`, `REG_ssubset_ROWJ`, `REG_ssubset_LOWJ` (Lemma 6).
- `CF_ROWJ_incomparable`, `CF_LOWJ_incomparable` (Lemma 7).
- `REG_ssubset_GRCOWJ`, `REG_ssubset_GLCOWJ` (Proposition 4).
- `CF_GRCOWJ_incomparable`, `CF_GLCOWJ_incomparable` (Proposition 5).
- `GRCOWJ_ssubset_CS`, `GLCOWJ_ssubset_CS` (Proposition 6).
-/

public section

namespace Papers.arxiv_2106_03852

universe u v

/-! ### Reversal and Alphabet-Embedding Transfers for `REG` and `CF` -/

/-- Reversal preserves regularity of languages. -/
theorem isRegular_reverse_iff {α : Type u} {L : Language α} :
    L.reverse.IsRegular ↔ L.IsRegular := by
  have hrev : ∀ {K : Language α}, K.IsRegular → K.reverse.IsRegular := by
    intro K hK
    classical
    obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.{_, 0}.mp hK
    let Mrev : DFA α (σ → Bool) :=
      { start := fun s => decide (s ∈ M.accept)
        accept := {f | f M.start = true}
        step := fun f a t => f (M.step t a) }
    have heval : ∀ (w : List α) (f : σ → Bool) (t : σ),
        Mrev.evalFrom f w t = f (M.evalFrom t w.reverse) := by
      intro w
      induction w with
      | nil => intro f t; rfl
      | cons a w' ih =>
        intro f t
        rw [DFA.evalFrom_cons, ih]
        simp [Mrev, DFA.evalFrom_append_singleton]
    refine Language.isRegular_iff.{_, 0}.mpr ⟨σ → Bool, inferInstance, Mrev, ?_⟩
    ext w
    rw [DFA.mem_accepts, Language.mem_reverse, DFA.mem_accepts]
    change Mrev.evalFrom Mrev.start w M.start = true ↔ M.evalFrom M.start w.reverse ∈ M.accept
    rw [heval]
    simp [Mrev]
  exact ⟨fun h => by simpa using hrev h, hrev⟩

/-- Injective alphabet maps preserve and reflect regularity. -/
theorem isRegular_map_iff {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) {L : Language α} :
    (Language.map f L).IsRegular ↔ L.IsRegular := by
  classical
  constructor
  · intro h
    obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{_, 0}.mp h
    refine Language.isRegular_iff.{_, 0}.mpr ⟨σ, inferInstance, M.comap f, ?_⟩
    ext w
    rw [DFA.accepts_comap]
    change w.map f ∈ M.accepts ↔ w ∈ L
    rw [hM, mem_language_map_iff]
    constructor
    · rintro ⟨w₀, hw₀, hEq⟩
      have : w₀ = w := List.map_injective_iff.mpr hf hEq
      rwa [← this]
    · intro hw; exact ⟨w, hw, rfl⟩
  · intro h
    obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.{_, 0}.mp h
    let M' : DFA β (Option σ) :=
      { start := some M.start
        accept := {x | ∃ s ∈ M.accept, x = some s}
        step := fun
          | none, _ => none
          | some s, b => if hb : ∃ a, f a = b then some (M.step s hb.choose) else none }
    have hnone : ∀ w : List β, M'.evalFrom none w = none := by
      intro w
      induction w with
      | nil => rfl
      | cons b w' ih => rw [DFA.evalFrom_cons]; exact ih
    have heval : ∀ (w : List β) (s t : σ),
        M'.evalFrom (some s) w = some t ↔ ∃ w₀ : List α, w₀.map f = w ∧ M.evalFrom s w₀ = t := by
      intro w
      induction w with
      | nil =>
        intro s t
        simp only [DFA.evalFrom_nil, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨[], rfl, rfl⟩
        · rintro ⟨w₀, hw₀, ht⟩
          have : w₀ = [] := List.map_eq_nil_iff.mp hw₀
          subst this; simpa using ht
      | cons b w' ih =>
        intro s t
        rw [DFA.evalFrom_cons]
        by_cases hb : ∃ a, f a = b
        · have hst : M'.step (some s) b = some (M.step s hb.choose) := by simp [M', hb]
          rw [hst, ih]
          constructor
          · rintro ⟨w₀', hw₀', ht⟩
            exact ⟨hb.choose :: w₀', by simp [hb.choose_spec, hw₀'], by simpa using ht⟩
          · rintro ⟨w₀, hw₀, ht⟩
            cases w₀ with
            | nil => simp at hw₀
            | cons a w₀' =>
              simp only [List.map_cons, List.cons.injEq] at hw₀
              have ha : a = hb.choose := hf (hw₀.1.trans hb.choose_spec.symm)
              subst ha
              exact ⟨w₀', hw₀.2, by simpa using ht⟩
        · have hst : M'.step (some s) b = none := by simp [M', hb]
          rw [hst, hnone]
          constructor
          · intro h0; cases h0
          · rintro ⟨w₀, hw₀, _⟩
            cases w₀ with
            | nil => simp at hw₀
            | cons a _ =>
              simp only [List.map_cons, List.cons.injEq] at hw₀
              exact absurd ⟨a, hw₀.1⟩ hb
    refine Language.isRegular_iff.{_, 0}.mpr ⟨Option σ, inferInstance, M', ?_⟩
    ext w
    rw [DFA.mem_accepts, mem_language_map_iff]
    change (∃ s ∈ M.accept, M'.evalFrom (some M.start) w = some s) ↔
      ∃ w₀, w₀ ∈ M.accepts ∧ w₀.map f = w
    constructor
    · rintro ⟨t, ht, hev⟩
      obtain ⟨w₀, hw₀, hev₀⟩ := (heval w M.start t).mp hev
      exact ⟨w₀, by rw [DFA.mem_accepts, DFA.eval, hev₀]; exact ht, hw₀⟩
    · rintro ⟨w₀, hw₀, rfl⟩
      rw [DFA.mem_accepts] at hw₀
      exact ⟨M.eval w₀, hw₀, (heval (w₀.map f) M.start (M.eval w₀)).mpr ⟨w₀, rfl, rfl⟩⟩

private def mapCFGSym {α : Type u} {β : Type v} {N : Type} (f : α → β) :
    Symbol α N → Symbol β N
  | .terminal a => .terminal (f a)
  | .nonterminal n => .nonterminal n

private lemma mapCFGSym_injective {α : Type u} {β : Type v} {N : Type} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (mapCFGSym (N := N) f) := by
  intro x y h
  cases x with
  | terminal a =>
    cases y with
    | terminal b => simp only [mapCFGSym, Symbol.terminal.injEq] at h; exact congrArg _ (hf h)
    | nonterminal _ => simp [mapCFGSym] at h
  | nonterminal n =>
    cases y with
    | terminal _ => simp [mapCFGSym] at h
    | nonterminal m => simp only [mapCFGSym, Symbol.nonterminal.injEq] at h; exact congrArg _ h

private lemma mem_terminal_of_derives {β : Type v} {g : ContextFreeGrammar β}
    {x y : List (Symbol β g.NT)} (h : g.Derives x y) {b : β} (hb : .terminal b ∈ x) :
    .terminal b ∈ y := by
  induction h with
  | refl => exact hb
  | tail _ hprod ih =>
    obtain ⟨r, _, hrew⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
    have hmem := ih
    rw [hpq] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem ⊢
    rcases hmem with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · cases h2
    · exact Or.inr h3

/-- Injective alphabet maps preserve and reflect context-freeness. -/
theorem isContextFree_map_iff {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) {L : Language α} :
    (Language.map f L).IsContextFree ↔ L.IsContextFree := by
  classical
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h
    let okSym : Symbol β g.NT → Prop
      | .terminal b => b ∈ Set.range f
      | .nonterminal _ => True
    let unmapSym : Symbol β g.NT → Symbol α g.NT
      | .terminal b =>
          if hb : b ∈ Set.range f then .terminal hb.choose else .nonterminal g.initial
      | .nonterminal n => .nonterminal n
    have hunmap_map : ∀ s : Symbol β g.NT, okSym s → mapCFGSym f (unmapSym s) = s := by
      intro s hs
      cases s with
      | terminal b => simp [okSym] at hs; simp [unmapSym, hs, mapCFGSym, hs.choose_spec]
      | nonterminal n => rfl
    have hunmap_term : ∀ a : α, unmapSym (.terminal (f a)) = .terminal a := by
      intro a
      have ha : f a ∈ Set.range f := ⟨a, rfl⟩
      simp only [unmapSym, ha, ↓reduceDIte, Symbol.terminal.injEq]
      exact hf ha.choose_spec
    let g' : ContextFreeGrammar α :=
      { NT := g.NT
        initial := g.initial
        rules := (g.rules.filter fun r => ∀ s ∈ r.output, okSym s).image fun r =>
          ⟨r.input, r.output.map unmapSym⟩ }
    refine ⟨g', ?_⟩
    have hprod_fwd : ∀ {x y : List (Symbol α g'.NT)},
        g'.Produces x y → g.Produces (x.map (mapCFGSym f)) (y.map (mapCFGSym f)) := by
      intro x y hpr
      obtain ⟨r, hr, hrew⟩ := hpr
      simp only [g', Finset.mem_image, Finset.mem_filter] at hr
      obtain ⟨r₀, ⟨hr₀, hok⟩, rfl⟩ := hr
      have hmap_out : (r₀.output.map unmapSym).map (mapCFGSym f) = r₀.output := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id r₀.output]
        exact List.map_congr_left fun s hs => hunmap_map s (hok s hs)
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      refine ⟨r₀, hr₀, ContextFreeRule.rewrites_iff.mpr
        ⟨p.map (mapCFGSym f), q.map (mapCFGSym f), ?_, ?_⟩⟩
      · simp [List.map_append, mapCFGSym]
      · simp [List.map_append, hmap_out]
    have hder_fwd : ∀ {x y : List (Symbol α g'.NT)},
        g'.Derives x y → g.Derives (x.map (mapCFGSym f)) (y.map (mapCFGSym f)) := by
      intro x y hd
      induction hd with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hpr ih => exact ih.tail (hprod_fwd hpr)
    have hprod_bwd : ∀ {x y : List (Symbol β g.NT)},
        g.Produces x y → (∀ s ∈ y, okSym s) →
        g'.Produces (x.map unmapSym) (y.map unmapSym) := by
      intro x y hpr hoky
      obtain ⟨r₀, hr₀, hrew⟩ := hpr
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      have hok_out : ∀ s ∈ r₀.output, okSym s := fun s hs =>
        hoky s (List.mem_append_left _ (List.mem_append_right _ hs))
      have hr' : (⟨r₀.input, r₀.output.map unmapSym⟩ : ContextFreeRule α g'.NT) ∈ g'.rules := by
        simp only [g', Finset.mem_image, Finset.mem_filter]
        exact ⟨r₀, ⟨hr₀, hok_out⟩, rfl⟩
      refine ⟨⟨r₀.input, r₀.output.map unmapSym⟩, hr', ContextFreeRule.rewrites_iff.mpr
        ⟨p.map unmapSym, q.map unmapSym, ?_, ?_⟩⟩
      · simp [List.map_append, unmapSym]
      · simp [List.map_append]
    ext w
    rw [ContextFreeGrammar.mem_language_iff]
    constructor
    · intro hw
      have hd : g.Derives [.nonterminal g.initial] ((w.map f).map Symbol.terminal) := by
        have h1 := hder_fwd hw
        simpa [g', mapCFGSym, List.map_map, Function.comp_def] using h1
      have hmem : w.map f ∈ g.language := hd
      rw [hg, mem_language_map_iff] at hmem
      obtain ⟨w₀, hw₀, hEq⟩ := hmem
      have : w₀ = w := List.map_injective_iff.mpr hf hEq
      rwa [← this]
    · intro hw
      have hmem : w.map f ∈ g.language := by rw [hg, mem_language_map_iff]; exact ⟨w, hw, rfl⟩
      have hder : g.Derives [.nonterminal g.initial] ((w.map f).map Symbol.terminal) := hmem
      have hok_fin : ∀ s ∈ (w.map f).map (Symbol.terminal (N := g.NT)), okSym s := by
        intro s hs
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
        exact ⟨a, rfl⟩
      have hpull : ∀ {x y : List (Symbol β g.NT)},
          g.Derives x y → (∀ s ∈ y, okSym s) →
          g'.Derives (x.map unmapSym) (y.map unmapSym) := by
        intro x y hd
        induction hd with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail y z hxy hpr ih =>
          intro hok
          have hok_mid : ∀ s ∈ y, okSym s := by
            intro s hs
            cases s with
            | nonterminal _ => trivial
            | terminal b =>
              exact hok (.terminal b)
                (mem_terminal_of_derives (Relation.ReflTransGen.single hpr) hs)
          exact (ih hok_mid).tail (hprod_bwd hpr hok)
      have hres := hpull hder hok_fin
      have ht : ((w.map f).map (Symbol.terminal (N := g.NT))).map unmapSym =
          w.map Symbol.terminal := by
        simp [List.map_map, Function.comp_def, hunmap_term]
      simpa only [g', List.map_singleton, unmapSym, ht] using hres
  · intro h
    obtain ⟨g, rfl⟩ := h
    let g' : ContextFreeGrammar β :=
      { NT := g.NT
        initial := g.initial
        rules := g.rules.image fun r => ⟨r.input, r.output.map (mapCFGSym f)⟩ }
    refine ⟨g', ?_⟩
    have hprod_fwd : ∀ {x y : List (Symbol α g.NT)},
        g.Produces x y → g'.Produces (x.map (mapCFGSym f)) (y.map (mapCFGSym f)) := by
      intro x y hpr
      obtain ⟨r, hr, hrew⟩ := hpr
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      refine ⟨⟨r.input, r.output.map (mapCFGSym f)⟩,
        Finset.mem_image.mpr ⟨r, hr, rfl⟩, ContextFreeRule.rewrites_iff.mpr
          ⟨p.map (mapCFGSym f), q.map (mapCFGSym f), ?_, ?_⟩⟩
      · simp [List.map_append, mapCFGSym]
      · simp [List.map_append]
    have hprod_bwd : ∀ {x : List (Symbol α g.NT)} {y' : List (Symbol β g'.NT)},
        g'.Produces (x.map (mapCFGSym f)) y' →
        ∃ y : List (Symbol α g.NT), g.Produces x y ∧ y.map (mapCFGSym f) = y' := by
      intro x y' hpr
      obtain ⟨r', hr', hrew⟩ := hpr
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
      have hlen : p.length < x.length := by
        have := congrArg List.length hpq
        simp only [List.length_map, List.length_append, List.length_singleton] at this
        omega
      let x₁ := x.take p.length
      let mid := x[p.length]'hlen
      let x₂ := x.drop (p.length + 1)
      have hx_eq : x = x₁ ++ [mid] ++ x₂ := by
        have hdrop : x.drop p.length = mid :: x₂ := List.drop_eq_getElem_cons hlen
        have h := (List.take_append_drop p.length x).symm
        rw [hdrop] at h
        simpa only [x₁, x₂, List.append_assoc, List.singleton_append] using h
      have hx₁_map : x₁.map (mapCFGSym f) = p := by
        have := congrArg (List.take p.length) hpq
        rw [← List.map_take, List.append_assoc, List.take_left] at this
        exact this
      have hmid_eq : mid = .nonterminal r.input := by
        have hget := congrArg (fun l => l[p.length]?) hpq
        rw [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
          List.append_assoc, List.getElem?_append_right (le_refl _)] at hget
        simp only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        dsimp only [mid]
        generalize x[p.length]'hlen = m₀ at hget ⊢
        cases m₀ with
        | terminal _ => simp [mapCFGSym] at hget
        | nonterminal n =>
          simp only [mapCFGSym, Symbol.nonterminal.injEq] at hget
          rw [hget]
      have hx₂_map : x₂.map (mapCFGSym f) = q := by
        have := congrArg (List.drop (p.length + 1)) hpq
        rw [← List.map_drop, List.drop_left' (by simp)] at this
        exact this
      refine ⟨x₁ ++ r.output ++ x₂, ⟨r, hr, ?_⟩, ?_⟩
      · rw [hx_eq, hmid_eq]
        exact ContextFreeRule.rewrites_of_exists_parts r x₁ x₂
      · simp [List.map_append, hx₁_map, hx₂_map]
    ext w
    rw [ContextFreeGrammar.mem_language_iff, mem_language_map_iff]
    constructor
    · intro hd
      have hpull : ∀ {x' y' : List (Symbol β g'.NT)},
          g'.Derives x' y' → ∀ x : List (Symbol α g.NT), x.map (mapCFGSym f) = x' →
          ∃ y : List (Symbol α g.NT), g.Derives x y ∧ y.map (mapCFGSym f) = y' := by
        intro x' y' h
        induction h with
        | refl => intro x hx; exact ⟨x, Relation.ReflTransGen.refl, hx⟩
        | tail _ hpr ih =>
          intro x hx
          obtain ⟨z, hdz, rfl⟩ := ih x hx
          obtain ⟨y, hpry, hy⟩ := hprod_bwd hpr
          exact ⟨y, hdz.tail hpry, hy⟩
      obtain ⟨y, hdy, hy_eq⟩ := hpull hd [.nonterminal g.initial] rfl
      have hterm : ∃ w₀ : List α, y = w₀.map Symbol.terminal ∧ w₀.map f = w := by
        clear hd hdy
        induction y generalizing w with
        | nil =>
          cases w with
          | nil => exact ⟨[], rfl, rfl⟩
          | cons _ _ => simp at hy_eq
        | cons s ss ih =>
          cases w with
          | nil => simp at hy_eq
          | cons b bs =>
            cases s with
            | nonterminal _ => simp [mapCFGSym] at hy_eq
            | terminal a =>
              simp only [List.map_cons, mapCFGSym, List.cons.injEq, Symbol.terminal.injEq] at hy_eq
              obtain ⟨bs₀, rfl, hbs₀⟩ := ih bs hy_eq.2
              exact ⟨a :: bs₀, rfl, by simp [hy_eq.1, hbs₀]⟩
      obtain ⟨w₀, rfl, rfl⟩ := hterm
      exact ⟨w₀, hdy, rfl⟩
    · rintro ⟨w₀, hw₀, rfl⟩
      have hpush : ∀ {x y : List (Symbol α g.NT)},
          g.Derives x y → g'.Derives (x.map (mapCFGSym f)) (y.map (mapCFGSym f)) := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hpr ih => exact ih.tail (hprod_fwd hpr)
      have h1 := hpush hw₀
      simpa [g', mapCFGSym, List.map_map, Function.comp_def] using h1

/-! ### Lemma 6 (``): `REG ⊂ ROWJ` and `REG ⊂ LOWJ` -/

/-- Every regular language over a finite alphabet is accepted by a `ROWJFA`
(inclusion direction of Lemma 6, ``). -/
theorem REG_subset_ROWJ {α : Type u} [Finite α] : REG α ⊆ ROWJ α := by
  intro L hL
  classical
  let : Fintype α := Fintype.ofFinite α
  obtain ⟨σ, _, M, rfl⟩ := Language.isRegular_iff.{_, 0}.mp (mem_REG.mp hL)
  let A : ROWJFA α σ :=
    { start := M.start
      accept := M.accept
      rules := (Finset.univ ×ˢ Finset.univ).image fun p : σ × α =>
        LetterRule.mk p.1 p.2 (M.step p.1 p.2)
      deterministic := by
        intro p a q₁ q₂ h1 h2
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨⟨p₁, a₁⟩, he1⟩ := h1
        obtain ⟨⟨p₂, a₂⟩, he2⟩ := h2
        simp only [LetterRule.mk.injEq] at he1 he2
        rcases he1 with ⟨rfl, rfl, rfl⟩
        rcases he2 with ⟨rfl, rfl, rfl⟩
        rfl }
  have hactive : ∀ (p : σ) (a : α), a ∈ A.activeLetters p := by
    intro p a
    exact (ROWJFA.mem_activeLetters_iff A).mpr
      ⟨M.step p a, Finset.mem_image.mpr
        ⟨(p, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
  have hstep_iff : ∀ (p q : σ) (w w' : List α),
      A.Step (p, w) (q, w') ↔ ∃ a, w = a :: w' ∧ q = M.step p a := by
    intro p q w w'
    constructor
    · intro hst
      cases hst with
      | @jump _ _ a u v hr hno =>
        have hu : u = [] := by
          cases u with
          | nil => rfl
          | cons c _ => exact absurd (hactive p c) (hno c List.mem_cons_self)
        subst hu
        simp only [A, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hr
        obtain ⟨⟨p', a'⟩, heq⟩ := hr
        simp only [LetterRule.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨a', by simp, rfl⟩
    · rintro ⟨a, rfl, rfl⟩
      have hr : LetterRule.mk p a (M.step p a) ∈ A.rules :=
        Finset.mem_image.mpr
          ⟨(p, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
      simpa using ROWJFA.Step.jump (A := A) (x := []) (a := a) (y := w') hr (by simp)
  have hstar_iff : ∀ (w : List α) (p q : σ),
      A.StepStar (p, w) (q, []) ↔ M.evalFrom p w = q := by
    intro w
    induction w with
    | nil =>
      intro p q
      constructor
      · intro h
        rcases Relation.ReflTransGen.cases_head h with hEq | ⟨c, hst, _⟩
        · exact (Prod.mk.inj hEq).1
        · obtain ⟨_, hc, _⟩ := (hstep_iff _ _ _ _).mp hst; cases hc
      · rintro rfl; exact Relation.ReflTransGen.refl
    | cons a w' ih =>
      intro p q
      constructor
      · intro h
        rcases Relation.ReflTransGen.cases_head h with hEq | ⟨⟨p₁, w₁⟩, hst, hrest⟩
        · have := (Prod.mk.inj hEq).2; cases this
        · obtain ⟨a', hcons, rfl⟩ := (hstep_iff _ _ _ _).mp hst
          simp only [List.cons.injEq] at hcons
          rcases hcons with ⟨rfl, rfl⟩
          rw [DFA.evalFrom_cons]
          exact (ih (M.step p a) q).mp hrest
      · intro h
        rw [DFA.evalFrom_cons] at h
        have h1 : A.Step (p, a :: w') (M.step p a, w') := (hstep_iff _ _ _ _).mpr ⟨a, rfl, rfl⟩
        exact Relation.ReflTransGen.head h1 ((ih (M.step p a) q).mpr h)
  rw [mem_ROWJ, isROWJ_iff]
  refine ⟨σ, inferInstance, A, ?_⟩
  ext w
  rw [ROWJFA.mem_accepts_iff, DFA.mem_accepts]
  constructor
  · rintro ⟨qf, hqf, hst⟩
    rw [hstar_iff] at hst
    rw [DFA.eval, hst]
    exact hqf
  · intro hw
    exact ⟨M.eval w, hw, (hstar_iff w M.start (M.eval w)).mpr rfl⟩

/-- Every regular language over a finite alphabet is accepted by a `LOWJFA`. -/
theorem REG_subset_LOWJ {α : Type u} [Finite α] : REG α ⊆ LOWJ α := by
  intro L hL
  rw [mem_LOWJ, ← isROWJ_reverse_iff]
  exact mem_ROWJ.mp (REG_subset_ROWJ (mem_REG.mpr (isRegular_reverse_iff.mpr (mem_REG.mp hL))))

/-- The binary equal-count language `{w ∈ {a, b}* | |w|_a = |w|_b}`. -/
def equalCountBinLang : Language BinSym :=
  {w : List BinSym | w.count .a = w.count .b}

/-- Membership characterization for `equalCountBinLang`. -/
theorem mem_equalCountBinLang_iff {w : List BinSym} :
    w ∈ equalCountBinLang ↔ w.count .a = w.count .b :=
  Iff.rfl

private inductive EqBinState
  | q0
  | q1
  deriving DecidableEq

private instance : Fintype EqBinState where
  elems := {.q0, .q1}
  complete x := by cases x <;> simp

private def eqBinROWJFA : ROWJFA BinSym EqBinState where
  start := .q0
  accept := {.q0}
  rules := {LetterRule.mk .q0 .a .q1, LetterRule.mk .q1 .b .q0}
  deterministic p x q₁ q₂ h1 h2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

/-- `equalCountBinLang` is accepted by a 2-state `ROWJFA`. -/
theorem equalCountBinLang_isROWJ : IsROWJ equalCountBinLang := by
  rw [isROWJ_iff]
  refine ⟨EqBinState, inferInstance, eqBinROWJFA, ?_⟩
  have hstep_cnt : ∀ {c₁ c₂ : EqBinState × List BinSym}, eqBinROWJFA.Step c₁ c₂ →
      (c₁.1 = .q0 → c₂.1 = .q1 ∧ c₁.2.count .a = c₂.2.count .a + 1 ∧
        c₁.2.count .b = c₂.2.count .b) ∧
      (c₁.1 = .q1 → c₂.1 = .q0 ∧ c₁.2.count .a = c₂.2.count .a ∧
        c₁.2.count .b = c₂.2.count .b + 1) := by
    intro c₁ c₂ hst
    cases hst with
    | @jump p q u x v hr _ =>
      simp only [eqBinROWJFA, Finset.mem_insert, Finset.mem_singleton] at hr
      have hab : (BinSym.a == BinSym.b) = false := rfl
      have hba : (BinSym.b == BinSym.a) = false := rfl
      rcases hr with h | h <;> simp only [LetterRule.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, rfl⟩
      · refine ⟨fun _ => ⟨rfl, ?_, ?_⟩, (fun h => by cases h)⟩
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, hab, Bool.false_eq_true, ↓reduceIte]
          omega
      · refine ⟨(fun h => by cases h), fun _ => ⟨rfl, ?_, ?_⟩⟩
        · simp only [List.count_append, List.count_singleton, hba, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
          omega
  have hsound : ∀ {c₁ c₂ : EqBinState × List BinSym}, eqBinROWJFA.StepStar c₁ c₂ →
      c₂ = (.q0, []) →
      (c₁.1 = .q0 → c₁.2.count .a = c₁.2.count .b) ∧
      (c₁.1 = .q1 → c₁.2.count .a + 1 = c₁.2.count .b) := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro rfl
      exact ⟨fun _ => rfl, fun h => by cases h⟩
    | @head c₁ c₂ hst _ ih =>
      intro hfin
      obtain ⟨h0, h1⟩ := ih hfin
      obtain ⟨s0, s1⟩ := hstep_cnt hst
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨hq, ha, hb⟩ := s0 hp
        have := h1 hq; omega
      · obtain ⟨hq, ha, hb⟩ := s1 hp
        have := h0 hq; omega
  have hcompl : ∀ n (w : List BinSym), w.length = n →
      (w.count .a = w.count .b → eqBinROWJFA.StepStar (.q0, w) (.q0, [])) ∧
      (w.count .a + 1 = w.count .b → eqBinROWJFA.StepStar (.q1, w) (.q0, [])) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hlen
      have hab : (BinSym.a == BinSym.b) = false := rfl
      have hba : (BinSym.b == BinSym.a) = false := rfl
      constructor
      · intro hcnt
        cases w with
        | nil => exact Relation.ReflTransGen.refl
        | cons x xs =>
          have ha_pos : 0 < (x :: xs).count .a := by
            cases x
            · simp
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hba,
                Bool.false_eq_true] at hcnt ⊢
              omega
          have hmem_a : BinSym.a ∈ x :: xs := List.count_pos_iff.mp ha_pos
          -- Split at the first occurrence of `.a`.
          have hsplit : ∀ l : List BinSym, BinSym.a ∈ l →
              ∃ u v, l = u ++ [.a] ++ v ∧ BinSym.a ∉ u := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons c cs ihs =>
              intro hm
              cases c with
              | a => exact ⟨[], cs, rfl, by simp⟩
              | b =>
                have hcs : BinSym.a ∈ cs := by
                  rcases List.mem_cons.mp hm with h0 | h1
                  · cases h0
                  · exact h1
                obtain ⟨u, v, rfl, hu⟩ := ihs hcs
                exact ⟨.b :: u, v, rfl, by simp [hu]⟩
          obtain ⟨u, v, hEq, hu⟩ := hsplit (x :: xs) hmem_a
          have hr : LetterRule.mk .q0 .a .q1 ∈ eqBinROWJFA.rules := by simp [eqBinROWJFA]
          have hno : ∀ d ∈ u, d ∉ eqBinROWJFA.activeLetters .q0 := by
            intro d hd hact
            obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff eqBinROWJFA).mp hact
            simp only [eqBinROWJFA, Finset.mem_insert, Finset.mem_singleton,
              LetterRule.mk.injEq] at hq'
            rcases hq' with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩
            · exact hu hd
            · cases h0
          have hst : eqBinROWJFA.Step (.q0, u ++ [.a] ++ v) (.q1, v ++ u) :=
            ROWJFA.Step.jump hr hno
          rw [← hEq] at hst
          have hlen' : (v ++ u).length < n := by
            have := congrArg List.length hEq
            simp only [List.length_append, List.length_singleton] at this
            simp only [List.length_append]
            omega
          have hcnt' : (v ++ u).count .a + 1 = (v ++ u).count .b := by
            rw [hEq] at hcnt
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
              hab, Bool.false_eq_true] at hcnt ⊢
            omega
          exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl).2 hcnt')
      · intro hcnt
        have hb_pos : 0 < w.count .b := by omega
        have hmem_b : BinSym.b ∈ w := List.count_pos_iff.mp hb_pos
        have hsplit : ∀ l : List BinSym, BinSym.b ∈ l →
            ∃ u v, l = u ++ [.b] ++ v ∧ BinSym.b ∉ u := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons c cs ihs =>
            intro hm
            cases c with
            | b => exact ⟨[], cs, rfl, by simp⟩
            | a =>
              have hcs : BinSym.b ∈ cs := by
                rcases List.mem_cons.mp hm with h0 | h1
                · cases h0
                · exact h1
              obtain ⟨u, v, rfl, hu⟩ := ihs hcs
              exact ⟨.a :: u, v, rfl, by simp [hu]⟩
        obtain ⟨u, v, hEq, hu⟩ := hsplit w hmem_b
        have hr : LetterRule.mk .q1 .b .q0 ∈ eqBinROWJFA.rules := by simp [eqBinROWJFA]
        have hno : ∀ d ∈ u, d ∉ eqBinROWJFA.activeLetters .q1 := by
          intro d hd hact
          obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff eqBinROWJFA).mp hact
          simp only [eqBinROWJFA, Finset.mem_insert, Finset.mem_singleton,
            LetterRule.mk.injEq] at hq'
          rcases hq' with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩
          · cases h0
          · exact hu hd
        have hst : eqBinROWJFA.Step (.q1, u ++ [.b] ++ v) (.q0, v ++ u) :=
          ROWJFA.Step.jump hr hno
        rw [← hEq] at hst
        have hlen' : (v ++ u).length < n := by
          have := congrArg List.length hEq
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.length_append]
          omega
        have hcnt' : (v ++ u).count .a = (v ++ u).count .b := by
          rw [hEq] at hcnt
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            hba, Bool.false_eq_true] at hcnt ⊢
          omega
        exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl).1 hcnt')
  ext w
  rw [ROWJFA.mem_accepts_iff, mem_equalCountBinLang_iff]
  constructor
  · rintro ⟨qf, hqf, hst⟩
    have hq0 : qf = .q0 := by simpa [eqBinROWJFA] using hqf
    subst hq0
    exact (hsound hst rfl).1 rfl
  · intro hcnt
    exact ⟨.q0, by simp [eqBinROWJFA], (hcompl w.length w rfl).1 hcnt⟩

/-- `equalCountBinLang` is not regular (Myhill–Nerode pigeonhole argument). -/
theorem equalCountBinLang_not_isRegular : ¬ equalCountBinLang.IsRegular := by
  intro hreg
  obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{_, 0}.mp hreg
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => M.eval (List.replicate n BinSym.a))
  have h1 : List.replicate i BinSym.a ++ List.replicate i BinSym.b ∈ M.accepts := by
    rw [hM, mem_equalCountBinLang_iff]
    have hab : (BinSym.a == BinSym.b) = false := rfl
    have hba : (BinSym.b == BinSym.a) = false := rfl
    simp [List.count_append, List.count_replicate, hab, hba]
  have h2 : List.replicate j BinSym.a ++ List.replicate i BinSym.b ∈ M.accepts := by
    rw [DFA.mem_accepts] at h1 ⊢
    change M.evalFrom M.start (List.replicate j BinSym.a ++ List.replicate i BinSym.b) ∈ M.accept
    rw [DFA.evalFrom_of_append, ← show M.eval (List.replicate j BinSym.a) =
        M.evalFrom M.start (List.replicate j BinSym.a) from rfl, ← heq]
    simpa [DFA.eval, DFA.evalFrom_of_append] using h1
  rw [hM, mem_equalCountBinLang_iff] at h2
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte, hab, hba,
    Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at h2
  exact hij h2.symm

/-- **Lemma 6 (``)**: `REG ⊂ ROWJ` over any finite alphabet with at least `2`
symbols. -/
theorem REG_ssubset_ROWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    REG α ⊂ ROWJ α := by
  refine ⟨REG_subset_ROWJ, ?_⟩
  intro hsub
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hmem : Language.map f equalCountBinLang ∈ ROWJ α :=
    mem_ROWJ.mpr ((isROWJ_map_iff f).mpr equalCountBinLang_isROWJ)
  have hreg : (Language.map f equalCountBinLang).IsRegular := mem_REG.mp (hsub hmem)
  exact equalCountBinLang_not_isRegular ((isRegular_map_iff f.injective).mp hreg)

/-- Left variant of Lemma 6: `REG ⊂ LOWJ` over any finite alphabet with at least `2` symbols. -/
theorem REG_ssubset_LOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    REG α ⊂ LOWJ α := by
  refine ⟨REG_subset_LOWJ, ?_⟩
  intro hsub
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hmem : (Language.map f equalCountBinLang).reverse ∈ LOWJ α := by
    rw [mem_LOWJ, ← isROWJ_reverse_iff, Language.reverse_reverse]
    exact (isROWJ_map_iff f).mpr equalCountBinLang_isROWJ
  have hreg : (Language.map f equalCountBinLang).reverse.IsRegular := mem_REG.mp (hsub hmem)
  exact equalCountBinLang_not_isRegular
    ((isRegular_map_iff f.injective).mp (isRegular_reverse_iff.mp hreg))

/-! ### Lemma 7 (``): `CF` and `ROWJ` / `LOWJ` Are Incomparable -/

/-- The ternary equal-count language `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`. -/
def equalCountTriLang : Language TriSym :=
  {w : List TriSym | w.count .a = w.count .b ∧ w.count .b = w.count .c}

/-- Membership characterization for `equalCountTriLang`. -/
theorem mem_equalCountTriLang_iff {w : List TriSym} :
    w ∈ equalCountTriLang ↔ w.count .a = w.count .b ∧ w.count .b = w.count .c :=
  Iff.rfl

private inductive EqTriState
  | q0
  | q1
  | q2
  deriving DecidableEq

private instance : Fintype EqTriState where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

private def eqTriROWJFA : ROWJFA TriSym EqTriState where
  start := .q0
  accept := {.q0}
  rules := {LetterRule.mk .q0 .a .q1, LetterRule.mk .q1 .b .q2, LetterRule.mk .q2 .c .q0}
  deterministic p x q₁ q₂ h1 h2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp_all

/-- `equalCountTriLang` is accepted by a 3-state `ROWJFA`. -/
theorem equalCountTriLang_isROWJ : IsROWJ equalCountTriLang := by
  rw [isROWJ_iff]
  refine ⟨EqTriState, inferInstance, eqTriROWJFA, ?_⟩
  have hstep_cnt : ∀ {c₁ c₂ : EqTriState × List TriSym}, eqTriROWJFA.Step c₁ c₂ →
      (c₁.1 = .q0 → c₂.1 = .q1 ∧ c₁.2.count .a = c₂.2.count .a + 1 ∧
        c₁.2.count .b = c₂.2.count .b ∧ c₁.2.count .c = c₂.2.count .c) ∧
      (c₁.1 = .q1 → c₂.1 = .q2 ∧ c₁.2.count .a = c₂.2.count .a ∧
        c₁.2.count .b = c₂.2.count .b + 1 ∧ c₁.2.count .c = c₂.2.count .c) ∧
      (c₁.1 = .q2 → c₂.1 = .q0 ∧ c₁.2.count .a = c₂.2.count .a ∧
        c₁.2.count .b = c₂.2.count .b ∧ c₁.2.count .c = c₂.2.count .c + 1) := by
    intro c₁ c₂ hst
    cases hst with
    | @jump p q u x v hr _ =>
      simp only [eqTriROWJFA, Finset.mem_insert, Finset.mem_singleton] at hr
      have hab : (TriSym.a == TriSym.b) = false := rfl
      have hac : (TriSym.a == TriSym.c) = false := rfl
      have hba : (TriSym.b == TriSym.a) = false := rfl
      have hbc : (TriSym.b == TriSym.c) = false := rfl
      have hca : (TriSym.c == TriSym.a) = false := rfl
      have hcb : (TriSym.c == TriSym.b) = false := rfl
      rcases hr with h | h | h <;> simp only [LetterRule.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, rfl⟩
      · refine ⟨fun _ => ⟨rfl, ?_, ?_, ?_⟩, (fun h => by cases h), (fun h => by cases h)⟩
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
        · simp only [List.count_append, List.count_singleton, hab, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, hac, Bool.false_eq_true, ↓reduceIte]
          omega
      · refine ⟨(fun h => by cases h), fun _ => ⟨rfl, ?_, ?_, ?_⟩, (fun h => by cases h)⟩
        · simp only [List.count_append, List.count_singleton, hba, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
        · simp only [List.count_append, List.count_singleton, hbc, Bool.false_eq_true, ↓reduceIte]
          omega
      · refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ⟨rfl, ?_, ?_, ?_⟩⟩
        · simp only [List.count_append, List.count_singleton, hca, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, hcb, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  have hsound : ∀ {c₁ c₂ : EqTriState × List TriSym}, eqTriROWJFA.StepStar c₁ c₂ →
      c₂ = (.q0, []) →
      (c₁.1 = .q0 → c₁.2.count .a = c₁.2.count .b ∧ c₁.2.count .b = c₁.2.count .c) ∧
      (c₁.1 = .q1 → c₁.2.count .a + 1 = c₁.2.count .b ∧ c₁.2.count .b = c₁.2.count .c) ∧
      (c₁.1 = .q2 → c₁.2.count .a = c₁.2.count .b ∧ c₁.2.count .b + 1 = c₁.2.count .c) := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro rfl
      exact ⟨fun _ => ⟨rfl, rfl⟩, (fun h => by cases h), (fun h => by cases h)⟩
    | @head c₁ c₂ hst _ ih =>
      intro hfin
      obtain ⟨h0, h1, h2⟩ := ih hfin
      obtain ⟨s0, s1, s2⟩ := hstep_cnt hst
      refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨hq, ha, hb, hc⟩ := s0 hp; obtain ⟨_, _⟩ := h1 hq; omega
      · obtain ⟨hq, ha, hb, hc⟩ := s1 hp; obtain ⟨_, _⟩ := h2 hq; omega
      · obtain ⟨hq, ha, hb, hc⟩ := s2 hp; obtain ⟨_, _⟩ := h0 hq; omega
  have hsplit_first : ∀ (s : TriSym) (l : List TriSym), s ∈ l →
      ∃ u v, l = u ++ [s] ++ v ∧ s ∉ u := by
    intro s l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hm
      by_cases hx : x = s
      · subst hx; exact ⟨[], xs, rfl, by simp⟩
      · have hxs : s ∈ xs := by
          rcases List.mem_cons.mp hm with h0 | h1
          · exact absurd h0.symm hx
          · exact h1
        obtain ⟨u, v, rfl, hu⟩ := ih hxs
        exact ⟨x :: u, v, rfl, by simp [Ne.symm hx, hu]⟩
  have hcompl : ∀ n (w : List TriSym), w.length = n →
      (w.count .a = w.count .b ∧ w.count .b = w.count .c →
        eqTriROWJFA.StepStar (.q0, w) (.q0, [])) ∧
      (w.count .a + 1 = w.count .b ∧ w.count .b = w.count .c →
        eqTriROWJFA.StepStar (.q1, w) (.q0, [])) ∧
      (w.count .a = w.count .b ∧ w.count .b + 1 = w.count .c →
        eqTriROWJFA.StepStar (.q2, w) (.q0, [])) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hlen
      have hab : (TriSym.a == TriSym.b) = false := rfl
      have hac : (TriSym.a == TriSym.c) = false := rfl
      have hba : (TriSym.b == TriSym.a) = false := rfl
      have hbc : (TriSym.b == TriSym.c) = false := rfl
      have hca : (TriSym.c == TriSym.a) = false := rfl
      have hcb : (TriSym.c == TriSym.b) = false := rfl
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        cases w with
        | nil => exact Relation.ReflTransGen.refl
        | cons x xs =>
          have ha_pos : 0 < (x :: xs).count .a := by
            cases x
            · simp
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hba, hbc,
                Bool.false_eq_true] at h1 h2 ⊢
              omega
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hca, hcb,
                Bool.false_eq_true] at h1 h2 ⊢
              omega
          obtain ⟨u, v, hEq, hu⟩ := hsplit_first .a (x :: xs) (List.count_pos_iff.mp ha_pos)
          have hr : LetterRule.mk .q0 .a .q1 ∈ eqTriROWJFA.rules := by simp [eqTriROWJFA]
          have hno : ∀ d ∈ u, d ∉ eqTriROWJFA.activeLetters .q0 := by
            intro d hd hact
            obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff eqTriROWJFA).mp hact
            simp only [eqTriROWJFA, Finset.mem_insert, Finset.mem_singleton,
              LetterRule.mk.injEq] at hq'
            rcases hq' with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
            · exact hu hd
            · cases h0
            · cases h0
          have hst : eqTriROWJFA.Step (.q0, x :: xs) (.q1, v ++ u) := by
            rw [hEq]; exact ROWJFA.Step.jump hr hno
          have hlen' : (v ++ u).length < n := by
            have := congrArg List.length hEq
            simp only [List.length_append, List.length_singleton] at this
            simp only [List.length_append]
            omega
          have hcnt' : (v ++ u).count .a + 1 = (v ++ u).count .b ∧
              (v ++ u).count .b = (v ++ u).count .c := by
            rw [hEq] at h1 h2
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
              hab, hac, Bool.false_eq_true] at h1 h2 ⊢
            omega
          exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl).2.1 hcnt')
      · rintro ⟨h1, h2⟩
        have hb_pos : 0 < w.count .b := by omega
        obtain ⟨u, v, hEq, hu⟩ := hsplit_first .b w (List.count_pos_iff.mp hb_pos)
        have hr : LetterRule.mk .q1 .b .q2 ∈ eqTriROWJFA.rules := by simp [eqTriROWJFA]
        have hno : ∀ d ∈ u, d ∉ eqTriROWJFA.activeLetters .q1 := by
          intro d hd hact
          obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff eqTriROWJFA).mp hact
          simp only [eqTriROWJFA, Finset.mem_insert, Finset.mem_singleton,
            LetterRule.mk.injEq] at hq'
          rcases hq' with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h0, _, _⟩
          · cases h0
          · exact hu hd
          · cases h0
        have hst : eqTriROWJFA.Step (.q1, w) (.q2, v ++ u) := by
          rw [hEq]; exact ROWJFA.Step.jump hr hno
        have hlen' : (v ++ u).length < n := by
          have := congrArg List.length hEq
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.length_append]
          omega
        have hcnt' : (v ++ u).count .a = (v ++ u).count .b ∧
            (v ++ u).count .b + 1 = (v ++ u).count .c := by
          rw [hEq] at h1 h2
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            hba, hbc, Bool.false_eq_true] at h1 h2 ⊢
          omega
        exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl).2.2 hcnt')
      · rintro ⟨h1, h2⟩
        have hc_pos : 0 < w.count .c := by omega
        obtain ⟨u, v, hEq, hu⟩ := hsplit_first .c w (List.count_pos_iff.mp hc_pos)
        have hr : LetterRule.mk .q2 .c .q0 ∈ eqTriROWJFA.rules := by simp [eqTriROWJFA]
        have hno : ∀ d ∈ u, d ∉ eqTriROWJFA.activeLetters .q2 := by
          intro d hd hact
          obtain ⟨q', hq'⟩ := (ROWJFA.mem_activeLetters_iff eqTriROWJFA).mp hact
          simp only [eqTriROWJFA, Finset.mem_insert, Finset.mem_singleton,
            LetterRule.mk.injEq] at hq'
          rcases hq' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, _⟩
          · cases h0
          · cases h0
          · exact hu hd
        have hst : eqTriROWJFA.Step (.q2, w) (.q0, v ++ u) := by
          rw [hEq]; exact ROWJFA.Step.jump hr hno
        have hlen' : (v ++ u).length < n := by
          have := congrArg List.length hEq
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.length_append]
          omega
        have hcnt' : (v ++ u).count .a = (v ++ u).count .b ∧
            (v ++ u).count .b = (v ++ u).count .c := by
          rw [hEq] at h1 h2
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
            hca, hcb, Bool.false_eq_true] at h1 h2 ⊢
          omega
        exact Relation.ReflTransGen.head hst ((ih _ hlen' (v ++ u) rfl).1 hcnt')
  ext w
  rw [ROWJFA.mem_accepts_iff, mem_equalCountTriLang_iff]
  constructor
  · rintro ⟨qf, hqf, hst⟩
    have hq0 : qf = .q0 := by simpa [eqTriROWJFA] using hqf
    subst hq0
    exact (hsound hst rfl).1 rfl
  · intro hcnt
    exact ⟨.q0, by simp [eqTriROWJFA], (hcompl w.length w rfl).1 hcnt⟩

/-- `equalCountTriLang` is not context-free. -/
theorem equalCountTriLang_not_isContextFree : ¬ equalCountTriLang.IsContextFree :=
  not_isContextFree_of_equal_counts (a := TriSym.a) (b := TriSym.b) (c := TriSym.c)
    (by decide) (by decide) (by decide)
    (fun n => by
      rw [mem_equalCountTriLang_iff]
      have hab : (TriSym.a == TriSym.b) = false := rfl
      have hac : (TriSym.a == TriSym.c) = false := rfl
      have hba : (TriSym.b == TriSym.a) = false := rfl
      have hbc : (TriSym.b == TriSym.c) = false := rfl
      have hca : (TriSym.c == TriSym.a) = false := rfl
      have hcb : (TriSym.c == TriSym.b) = false := rfl
      simp [List.count_append, List.count_replicate, hab, hac, hba, hbc, hca, hcb])
    (fun _ hw => hw)

/-- **Lemma 7 (``)**: `CF` and `ROWJ` are incomparable over any finite alphabet
with at least `3` symbols. -/
theorem CF_ROWJ_incomparable {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ¬ CF α ⊆ ROWJ α ∧ ¬ ROWJ α ⊆ CF α := by
  constructor
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_binSym (by omega : 2 ≤ Fintype.card α)
    have hcf : Language.map f dyckLang ∈ CF α :=
      mem_CF.mpr ((isContextFree_map_iff f.injective).mpr dyckLang_isContextFree)
    have hgrc : IsGRCOWJ (Language.map f dyckLang) := mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (hsub hcf))
    exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp hgrc)
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_triSym hcard
    have hrowj : Language.map f equalCountTriLang ∈ ROWJ α :=
      mem_ROWJ.mpr ((isROWJ_map_iff f).mpr equalCountTriLang_isROWJ)
    have hcf : (Language.map f equalCountTriLang).IsContextFree := mem_CF.mp (hsub hrowj)
    exact equalCountTriLang_not_isContextFree ((isContextFree_map_iff f.injective).mp hcf)

/-- Left variant of Lemma 7: `CF` and `LOWJ` are incomparable over any finite alphabet with at
least `3` symbols. -/
theorem CF_LOWJ_incomparable {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ¬ CF α ⊆ LOWJ α ∧ ¬ LOWJ α ⊆ CF α := by
  constructor
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_binSym (by omega : 2 ≤ Fintype.card α)
    have hcf : (Language.map f dyckLang).reverse ∈ CF α :=
      mem_CF.mpr (Language.isContextFree_reverse.mpr
        ((isContextFree_map_iff f.injective).mpr dyckLang_isContextFree))
    have hlowj : IsLOWJ (Language.map f dyckLang).reverse := mem_LOWJ.mp (hsub hcf)
    rw [← isROWJ_reverse_iff, Language.reverse_reverse] at hlowj
    exact dyckLang_not_isGRCOWJ
      ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (mem_ROWJ.mpr hlowj))))
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_triSym hcard
    have hlowj : (Language.map f equalCountTriLang).reverse ∈ LOWJ α := by
      rw [mem_LOWJ, ← isROWJ_reverse_iff, Language.reverse_reverse]
      exact (isROWJ_map_iff f).mpr equalCountTriLang_isROWJ
    have hcf : (Language.map f equalCountTriLang).reverse.IsContextFree := mem_CF.mp (hsub hlowj)
    exact equalCountTriLang_not_isContextFree
      ((isContextFree_map_iff f.injective).mp (Language.isContextFree_reverse.mp hcf))

/-! ### Propositions 4, 5, and 6 (``, ``, ``) -/

/-- **Proposition 4 (``)**: `REG ⊂ GRCOWJ` over any finite alphabet with at least
`2` symbols. -/
theorem REG_ssubset_GRCOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    REG α ⊂ GRCOWJ α :=
  (REG_ssubset_ROWJ hcard).trans_subset ROWJ_subset_GRCOWJ

/-- Left variant of Proposition 4: `REG ⊂ GLCOWJ` over any finite alphabet with at least `2`
symbols. -/
theorem REG_ssubset_GLCOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    REG α ⊂ GLCOWJ α :=
  (REG_ssubset_LOWJ hcard).trans_subset LOWJ_subset_GLCOWJ

/-- **Proposition 5 (``)**: `CF` and `GRCOWJ` are incomparable over any finite
alphabet with at least `3` symbols. -/
theorem CF_GRCOWJ_incomparable {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ¬ CF α ⊆ GRCOWJ α ∧ ¬ GRCOWJ α ⊆ CF α := by
  constructor
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_binSym (by omega : 2 ≤ Fintype.card α)
    have hcf : Language.map f dyckLang ∈ CF α :=
      mem_CF.mpr ((isContextFree_map_iff f.injective).mpr dyckLang_isContextFree)
    exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp (hsub hcf)))
  · intro hsub
    exact (CF_ROWJ_incomparable hcard).2 (ROWJ_subset_GRCOWJ.trans hsub)

/-- Left variant of Proposition 5: `CF` and `GLCOWJ` are incomparable over any finite alphabet
with at least `3` symbols. -/
theorem CF_GLCOWJ_incomparable {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ¬ CF α ⊆ GLCOWJ α ∧ ¬ GLCOWJ α ⊆ CF α := by
  constructor
  · intro hsub
    obtain ⟨f⟩ := exists_embedding_binSym (by omega : 2 ≤ Fintype.card α)
    have hcf : (Language.map f dyckLang).reverse ∈ CF α :=
      mem_CF.mpr (Language.isContextFree_reverse.mpr
        ((isContextFree_map_iff f.injective).mpr dyckLang_isContextFree))
    have hglc : IsGLCOWJ (Language.map f dyckLang).reverse := mem_GLCOWJ.mp (hsub hcf)
    rw [isGLCOWJ_reverse_iff] at hglc
    exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp hglc)
  · intro hsub
    exact (CF_LOWJ_incomparable hcard).2 (LOWJ_subset_GLCOWJ.trans hsub)

/-- **Proposition 6 (``)**: `GRCOWJ ⊂ CS` over any finite alphabet with at least `2`
symbols. -/
theorem GRCOWJ_ssubset_CS {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    GRCOWJ α ⊂ CS α := by
  refine ⟨GRCOWJ_subset_CS, ?_⟩
  intro hsub
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hcs : Language.map f dyckLang ∈ CS α :=
    mem_CS.mpr (isContextSensitive_map f dyckLang_isContextSensitive)
  exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp (hsub hcs)))

/-- Left variant of Proposition 6: `GLCOWJ ⊂ CS` over any finite alphabet with at least `2`
symbols. -/
theorem GLCOWJ_ssubset_CS {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    GLCOWJ α ⊂ CS α := by
  refine ⟨GLCOWJ_subset_CS, ?_⟩
  intro hsub
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hcs : (Language.map f dyckLang).reverse ∈ CS α :=
    mem_CS.mpr (isContextSensitive_reverse_iff.mpr
      (isContextSensitive_map f dyckLang_isContextSensitive))
  have hglc : IsGLCOWJ (Language.map f dyckLang).reverse := mem_GLCOWJ.mp (hsub hcs)
  rw [isGLCOWJ_reverse_iff] at hglc
  exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp hglc)

end Papers.arxiv_2106_03852
