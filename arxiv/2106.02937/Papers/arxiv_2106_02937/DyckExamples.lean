module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.Examples

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Dyck-Family Automaton Examples (`D`, `Dc`, and `cD`)

Formalizes the Dyck-language generalized one-way jumping finite automata of `arXiv:2106.02937`:
- Section 4 Example `dyckgll` (`main.tex:213-215`): `dyckGLL` accepting the Dyck language `D`.
- Section 7 Note `dyckgrl` (`main.tex:453-455`): `dyckGRL` (and ternary embedding `dyckGRL3`)
  accepting the Dyck language `D`.
- Section 5 Example `Dc` (`main.tex:280-282`): `dcGLL` accepting `Dc`.
- Section 7 (`main.tex:491`): `cDyckGRL` accepting `cD`.
-/

public section

namespace Papers.arxiv_2106_02937

private lemma exists_first_ab_split :
    ∀ l : List Alpha2, ([Alpha2.a, Alpha2.b] <:+: l) →
      ∃ u v : List Alpha2, l = u ++ [.a, .b] ++ v ∧ ¬ ([Alpha2.a, Alpha2.b] <:+: u)
  | [], h => by
    rcases h with ⟨s, t, hst⟩
    have := congr_arg List.length hst
    simp at this
  | x :: xs, h => by
    cases xs with
    | nil =>
      exfalso
      rcases h with ⟨s, t, hst⟩
      have := congr_arg List.length hst
      simp at this
      omega
    | cons y ys =>
      by_cases hxy : x = .a ∧ y = .b
      · rcases hxy with ⟨rfl, rfl⟩
        exact ⟨[], ys, rfl, by
          rintro ⟨s, t, hst⟩
          have := congr_arg List.length hst
          simp at this⟩
      · have hxs : [Alpha2.a, Alpha2.b] <:+: (y :: ys) := by
          rcases h with ⟨s, t, hst⟩
          cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
            exact (hxy ⟨hst.1.symm, hst.2.1.symm⟩).elim
          | cons s₀ ss =>
            simp only [List.cons_append, List.cons.injEq] at hst
            exact ⟨ss, t, hst.2⟩
        rcases exists_first_ab_split (y :: ys) hxs with ⟨u, v, huv, hno⟩
        refine ⟨x :: u, v, ?_, ?_⟩
        · simpa [List.cons_append] using congr_arg (x :: ·) huv
        · rintro ⟨s, t, hst⟩
          cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
            cases u with
            | nil =>
              have := congr_arg List.length hst.2
              simp at this
            | cons u₀ us =>
              simp only [List.cons.injEq] at hst
              have hyu : y = u₀ := by
                have := congr_arg List.head? huv
                simpa using this
              exact hxy ⟨hst.1.symm, hyu.trans hst.2.1.symm⟩
          | cons s₀ ss =>
            simp only [List.cons_append, List.cons.injEq] at hst
            exact hno ⟨ss, t, hst.2⟩

private lemma noRightOverlap_ab3 (u : List Alpha3) : NoRightOverlap u [.a, .b] := by
  rw [noRightOverlap_iff]
  intro u₁ u₂ x₁ x₂ _ hx hu₂ hx₁ heq
  have hlen : u₂.length + x₁.length = 2 := by
    have := congr_arg List.length heq
    simpa [List.length_append] using this
  have hu₂pos : 1 ≤ u₂.length := List.length_pos_iff.mpr hu₂
  have hx₁pos : 1 ≤ x₁.length := List.length_pos_iff.mpr hx₁
  have hx₁len : x₁.length = 1 := by omega
  have hu₂len : u₂.length = 1 := by omega
  cases x₁ with
  | nil => simp at hx₁len
  | cons d ds =>
    cases ds with
    | cons _ _ => simp at hx₁len
    | nil =>
      cases u₂ with
      | nil => simp at hu₂len
      | cons e es =>
        cases es with
        | cons _ _ => simp at hu₂len
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx heq
          have : Alpha3.a = Alpha3.b := hx.1.trans heq.2.1
          cases this

/-! ### Dyck Language Automata (`dyckgll` `main.tex:213-215` & `dyckgrl` `main.tex:453-455`) -/

/-- The 1-state `GRLOWJFA` accepting the Dyck language `D` (Note `dyckgrl`, `main.tex:453-455`). -/
def dyckGRL : GRLOWJFA Alpha2 Unit where
  start := ()
  accept := {()}
  rules := {((), [.a, .b], ())}
  rules_finite := Set.toFinite _
  nonempty_word := by
    rintro _ _ _ h; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h; rw [h.2.1]; simp
  det := by intro _ _ _ _ _ _; rfl

/-- The 1-state `GLLOWJFA` accepting the Dyck language `D` (Example `dyckgll`,
`main.tex:213-215`). -/
def dyckGLL : GLLOWJFA Alpha2 Unit where
  start := ()
  accept := {()}
  rules := {((), [.a, .b], ())}
  rules_finite := Set.toFinite _
  nonempty_word := by
    rintro _ _ _ h; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h; rw [h.2.1]; simp
  det := by intro _ _ _ _ _ _; rfl

/-- **Section 7 Note `dyckgrl` (`main.tex:453-455`)**: `L_GRL(dyckGRL) = D`. -/
theorem dyckGRL_language : dyckGRL.language = dyckLang := by
  ext w
  rw [GRLOWJFA.mem_language_iff]
  change (∃ qf ∈ ({()} : Set Unit), dyckGRL.Steps ⟨[], (), w⟩ ⟨[], qf, []⟩) ↔ w ∈ dyckLang
  constructor
  · rintro ⟨qf, _, h⟩
    cases qf
    suffices ∀ c₁ c₂ : JumpConfig Alpha2 Unit, dyckGRL.Steps c₁ c₂ →
        c₂.left ++ c₂.right ∈ dyckLang → c₁.left ++ c₁.right ∈ dyckLang by
      simpa using this ⟨[], (), w⟩ ⟨[], (), []⟩ h nil_mem_dyckLang
    intro c₁ c₂ hs hc₂
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => exact hc₂
    | @head d₁ d₂ hstep _ ih =>
      cases hstep with
      | @jump t u x v p q hr _ _ =>
        simp only [dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, _⟩
        have h' := insert_ab_mem_dyckLang (u := t ++ u) (v := v)
          (by simpa [List.append_assoc] using ih)
        simpa [List.append_assoc] using h'
      | @wrap x y p _ _ => simpa using ih
  · intro hw
    refine ⟨(), rfl, ?_⟩
    suffices ∀ n (l r : List Alpha2), (l ++ r).length = n → l ++ r ∈ dyckLang →
        dyckGRL.Steps ⟨l, (), r⟩ ⟨[], (), []⟩ by
      exact this w.length [] w rfl hw
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l r hlen hdyck
      by_cases hinf : [Alpha2.a, Alpha2.b] <:+: r
      · rcases exists_first_ab_split r hinf with ⟨u, v, rfl, hno⟩
        have hstep : dyckGRL.Step ⟨l, (), u ++ [.a, .b] ++ v⟩ ⟨l ++ u, (), v⟩ := by
          refine .jump (by simp [dyckGRL]) ?_ (noRightOverlap_ab u)
          rw [GRLOWJFA.noActiveSubword_iff]
          intro x hx
          rw [GRLOWJFA.mem_activeWords] at hx
          rcases hx with ⟨_, hx'⟩
          simp only [dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq] at hx'
          rw [hx'.2.1]
          exact hno
        have hdyck' : (l ++ u) ++ v ∈ dyckLang :=
          delete_ab_mem_dyckLang (u := l ++ u) (v := v) (by simpa [List.append_assoc] using hdyck)
        have hlen' : ((l ++ u) ++ v).length < n := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega
        exact Relation.ReflTransGen.head hstep (ih _ hlen' (l ++ u) v rfl hdyck')
      · cases l with
        | nil =>
          cases r with
          | nil => exact .refl
          | cons d ds =>
            exfalso
            rcases exists_ab_infix_of_mem_dyckLang hdyck (by simp) with ⟨u, v, huv⟩
            exact hinf ⟨u, v, huv.symm⟩
        | cons hd tl =>
          have hwrap : dyckGRL.Step ⟨hd :: tl, (), r⟩ ⟨[], (), (hd :: tl) ++ r⟩ := by
            refine .wrap (by simp) ?_
            rw [GRLOWJFA.noActiveSubword_iff]
            intro x hx
            rw [GRLOWJFA.mem_activeWords] at hx
            rcases hx with ⟨_, hx'⟩
            simp only [dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq] at hx'
            rw [hx'.2.1]
            exact hinf
          rcases exists_ab_infix_of_mem_dyckLang hdyck (by simp) with ⟨u', v', huv'⟩
          have hinf' : [Alpha2.a, Alpha2.b] <:+: ((hd :: tl) ++ r) := ⟨u', v', huv'.symm⟩
          rcases exists_first_ab_split ((hd :: tl) ++ r) hinf' with ⟨u, v, huv, hno⟩
          have hstep : dyckGRL.Step ⟨[], (), (hd :: tl) ++ r⟩ ⟨u, (), v⟩ := by
            rw [huv]
            refine .jump (by simp [dyckGRL]) ?_ (noRightOverlap_ab u)
            rw [GRLOWJFA.noActiveSubword_iff]
            intro x hx
            rw [GRLOWJFA.mem_activeWords] at hx
            rcases hx with ⟨_, hx'⟩
            simp only [dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq] at hx'
            rw [hx'.2.1]
            exact hno
          have hdyck' : u ++ v ∈ dyckLang := by
            rw [huv] at hdyck
            exact delete_ab_mem_dyckLang hdyck
          have hlen' : (u ++ v).length < n := by
            rw [huv] at hlen
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          exact Relation.ReflTransGen.head hwrap
            (Relation.ReflTransGen.head hstep (ih _ hlen' u v rfl hdyck'))

theorem isGRLOWJ_dyckLang : IsGRLOWJ dyckLang :=
  isGRLOWJ_iff.mpr ⟨Unit, inferInstance, dyckGRL, dyckGRL_language⟩

private lemma swap_a : Alpha2.swap .a = .b := rfl
private lemma swap_b : Alpha2.swap .b = .a := rfl
private lemma swap_swap (x : Alpha2) : Alpha2.swap (Alpha2.swap x) = x := by cases x <;> rfl

private lemma count_swap_a (l : List Alpha2) : (l.map Alpha2.swap).count .a = l.count .b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => simp [List.map_cons, swap_a, ih]
    | b => simp [List.map_cons, swap_b, ih]

private lemma count_swap_b (l : List Alpha2) : (l.map Alpha2.swap).count .b = l.count .a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => simp [List.map_cons, swap_a, ih]
    | b => simp [List.map_cons, swap_b, ih]

lemma dyckLang_swap_reverse_iff (u : List Alpha2) :
    u ∈ dyckLang ↔ (u.map Alpha2.swap).reverse ∈ dyckLang := by
  have hdir : ∀ v : List Alpha2, v ∈ dyckLang → (v.map Alpha2.swap).reverse ∈ dyckLang := by
    intro v hv
    rw [mem_dyckLang_iff] at hv ⊢
    refine ⟨?_, fun p hp ↦ ?_⟩
    · simp [count_swap_a, count_swap_b, hv.1]
    · rcases hp with ⟨r, hr⟩
      have hsplit : v = r.reverse.map Alpha2.swap ++ p.reverse.map Alpha2.swap := by
        have h1 := congr_arg List.reverse hr
        simp only [List.reverse_append, List.reverse_reverse] at h1
        have h2 := congr_arg (List.map Alpha2.swap) h1
        have hinv : List.map Alpha2.swap (List.map Alpha2.swap v) = v := by
          simp [List.map_map, Function.comp_def, swap_swap]
        simpa [hinv] using h2.symm
      have hpref := hv.2 (r.reverse.map Alpha2.swap) ⟨p.reverse.map Alpha2.swap, hsplit.symm⟩
      have h1 := congr_arg (List.count Alpha2.a) hsplit
      have h2 := congr_arg (List.count Alpha2.b) hsplit
      simp only [List.count_append, count_swap_a, count_swap_b, List.count_reverse] at h1 h2 hpref
      omega
  constructor
  · exact hdir u
  · intro h
    have h' := hdir _ h
    have hinv : ((u.map Alpha2.swap).reverse.map Alpha2.swap).reverse = u := by
      simp [List.map_reverse, List.map_map, Function.comp_def, swap_swap]
    rwa [hinv] at h'

/-- **Section 4 Example `dyckgll` (`main.tex:213-215`)**: `L_GLL(dyckGLL) = D`. -/
theorem dyckGLL_language : dyckGLL.language = dyckLang := by
  have hrev : dyckGLL = (dyckGRL.mapAlphabet Alpha2.swap).reverse := by
    apply GLLOWJFA.ext
    · rfl
    · rw [GRLOWJFA.reverse_accept, GRLOWJFA.mapAlphabet_accept]; rfl
    · ext ⟨q, w, p⟩
      rw [GRLOWJFA.mem_reverse_rules_iff, GRLOWJFA.mem_mapAlphabet_rules_iff]
      simp only [dyckGLL, dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, rfl, _⟩
        exact ⟨[.a, .b], ⟨trivial, rfl, trivial⟩, by simp [swap_a, swap_b]⟩
      · rintro ⟨w', ⟨_, rfl, _⟩, hw⟩
        have h1 : w = [.a, .b] := by
          have := congr_arg List.reverse hw
          simpa [swap_a, swap_b] using this.symm
        exact ⟨trivial, h1, trivial⟩
  rw [hrev, GRLOWJFA.language_reverse, GRLOWJFA.language_mapAlphabet, dyckGRL_language]
  ext w
  rw [Language.mem_reverse]
  change (∃ u ∈ dyckLang, u.map Alpha2.swap = w.reverse) ↔ w ∈ dyckLang
  constructor
  · rintro ⟨u, hu, heq⟩
    have hw : w = (u.map Alpha2.swap).reverse := by
      simpa using congr_arg List.reverse heq.symm
    rw [hw]
    exact (dyckLang_swap_reverse_iff u).mp hu
  · intro hw
    refine ⟨(w.map Alpha2.swap).reverse, (dyckLang_swap_reverse_iff w).mp hw, ?_⟩
    simp [List.map_reverse, List.map_map, Function.comp_def, swap_swap]

theorem isGLLOWJ_dyckLang : IsGLLOWJ dyckLang :=
  isGLLOWJ_iff.mpr ⟨Unit, inferInstance, dyckGLL, dyckGLL_language⟩

/-- The 1-state `GRLOWJFA` over `Alpha3` accepting `dyckLang3`. -/
def dyckGRL3 : GRLOWJFA Alpha3 Unit where
  start := ()
  accept := {()}
  rules := {((), [.a, .b], ())}
  rules_finite := Set.toFinite _
  nonempty_word := by
    rintro _ _ _ h; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h; rw [h.2.1]; simp
  det := by intro _ _ _ _ _ _; rfl

private lemma infix_ab_of_map_toAlpha3 {u : List Alpha2}
    (h : [Alpha3.a, Alpha3.b] <:+: u.map Alpha2.toAlpha3) : [Alpha2.a, Alpha2.b] <:+: u := by
  rcases h with ⟨s, r, hsr⟩
  have hlen : s.length + 2 ≤ u.length := by
    have := congr_arg List.length hsr; simp at this; omega
  have ha : u[s.length]'(by omega) = .a := by
    have hget : (s ++ [Alpha3.a, Alpha3.b] ++ r)[s.length]'(by simp) =
        (u.map Alpha2.toAlpha3)[s.length]'(by simp; omega) := by
      congr 1
    simp only [List.append_assoc, List.getElem_append_right (le_refl s.length), Nat.sub_self,
      List.cons_append, List.getElem_cons_zero, List.getElem_map] at hget
    exact Alpha2.toAlpha3_injective hget.symm
  have hb : u[s.length + 1]'(by omega) = .b := by
    have hget : (s ++ [Alpha3.a, Alpha3.b] ++ r)[s.length + 1]'(by simp) =
        (u.map Alpha2.toAlpha3)[s.length + 1]'(by simp; omega) := by
      congr 1
    have hge : s.length ≤ s.length + 1 := by omega
    simp only [List.append_assoc, List.getElem_append_right hge, Nat.add_sub_cancel_left,
      List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map] at hget
    exact Alpha2.toAlpha3_injective hget.symm
  refine ⟨u.take s.length, u.drop (s.length + 2), ?_⟩
  have h1 : u.drop s.length = u[s.length]'(by omega) :: u.drop (s.length + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have h2 : u.drop (s.length + 1) = u[s.length + 1]'(by omega) :: u.drop (s.length + 2) :=
    List.drop_eq_getElem_cons (by omega)
  rw [ha] at h1
  rw [hb] at h2
  calc u.take s.length ++ [Alpha2.a, Alpha2.b] ++ u.drop (s.length + 2)
      = u.take s.length ++ (.a :: .b :: u.drop (s.length + 2)) := by simp [List.append_assoc]
    _ = u.take s.length ++ u.drop s.length := by rw [h1, h2]
    _ = u := List.take_append_drop s.length u

private lemma dyckGRL3_steps_map {c₁ c₂ : JumpConfig Alpha2 Unit}
    (h : dyckGRL.Steps c₁ c₂) :
    dyckGRL3.Steps ⟨c₁.left.map Alpha2.toAlpha3, (), c₁.right.map Alpha2.toAlpha3⟩
      ⟨c₂.left.map Alpha2.toAlpha3, (), c₂.right.map Alpha2.toAlpha3⟩ := by
  induction h with
  | refl => exact .refl
  | @tail d₂ d₃ _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | @jump t u x v p q hr hsub _ =>
      simp only [dyckGRL, Set.mem_singleton_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨_, rfl, _⟩
      have hsub3 : dyckGRL3.NoActiveSubword () (u.map Alpha2.toAlpha3) := by
        rw [GRLOWJFA.noActiveSubword_iff]
        intro w hw hinf
        rw [GRLOWJFA.mem_activeWords] at hw
        rcases hw with ⟨_, hw'⟩
        simp only [dyckGRL3, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
        rcases hw' with ⟨_, rfl, _⟩
        exact (GRLOWJFA.noActiveSubword_iff.mp hsub) [.a, .b]
          (GRLOWJFA.mem_activeWords.mpr ⟨(), by simp [dyckGRL]⟩) (infix_ab_of_map_toAlpha3 hinf)
      have hto_a : Alpha2.toAlpha3 .a = .a := rfl
      have hto_b : Alpha2.toAlpha3 .b = .b := rfl
      simpa [List.map_append, hto_a, hto_b] using
        GRLOWJFA.Step.jump (A := dyckGRL3) (t := t.map Alpha2.toAlpha3)
          (u := u.map Alpha2.toAlpha3) (x := [.a, .b]) (v := v.map Alpha2.toAlpha3)
          (by simp [dyckGRL3]) hsub3 (noRightOverlap_ab3 _)
    | @wrap x y p hx hsub =>
      have hsub3 : dyckGRL3.NoActiveSubword () (y.map Alpha2.toAlpha3) := by
        rw [GRLOWJFA.noActiveSubword_iff]
        intro w hw hinf
        rw [GRLOWJFA.mem_activeWords] at hw
        rcases hw with ⟨_, hw'⟩
        simp only [dyckGRL3, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
        rcases hw' with ⟨_, rfl, _⟩
        exact (GRLOWJFA.noActiveSubword_iff.mp hsub) [.a, .b]
          (GRLOWJFA.mem_activeWords.mpr ⟨(), by simp [dyckGRL]⟩) (infix_ab_of_map_toAlpha3 hinf)
      simpa [List.map_append] using GRLOWJFA.Step.wrap (A := dyckGRL3)
        (x := x.map Alpha2.toAlpha3) (y := y.map Alpha2.toAlpha3)
        (mt List.map_eq_nil_iff.mp hx) hsub3

private lemma dyckGRL3_steps_sound {c₁ c₂ : JumpConfig Alpha3 Unit}
    (h : dyckGRL3.Steps c₁ c₂) (hc₂ : c₂.left ++ c₂.right ∈ dyckLang3) :
    c₁.left ++ c₁.right ∈ dyckLang3 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc₂
  | @head d₁ d₂ hs _ ih =>
    cases hs with
    | @jump t u x v p q hr _ _ =>
      simp only [dyckGRL3, Set.mem_singleton_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨_, rfl, _⟩
      rw [mem_dyckLang3_iff] at ih ⊢
      rcases ih with ⟨w, hw, hmap⟩
      have hsplit : w = w.take (t ++ u).length ++ w.drop (t ++ u).length :=
        (List.take_append_drop _ w).symm
      have hmap1 : (w.take (t ++ u).length).map Alpha2.toAlpha3 = t ++ u := by
        rw [List.map_take, hmap]
        exact List.take_left (l₁ := t ++ u) (l₂ := v)
      have hmap2 : (w.drop (t ++ u).length).map Alpha2.toAlpha3 = v := by
        rw [List.map_drop, hmap]
        exact List.drop_left (l₁ := t ++ u) (l₂ := v)
      have hto_a : Alpha2.toAlpha3 .a = .a := rfl
      have hto_b : Alpha2.toAlpha3 .b = .b := rfl
      refine ⟨w.take (t ++ u).length ++ [.a, .b] ++ w.drop (t ++ u).length,
        insert_ab_mem_dyckLang (by rwa [← hsplit]), ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, hmap1, hmap2, hto_a, hto_b,
        List.append_assoc]
    | @wrap x y p _ _ => simpa using ih

theorem dyckGRL3_language : dyckGRL3.language = dyckLang3 := by
  ext w
  rw [GRLOWJFA.mem_language_iff]
  change (∃ qf ∈ ({()} : Set Unit), dyckGRL3.Steps ⟨[], (), w⟩ ⟨[], qf, []⟩) ↔ w ∈ dyckLang3
  constructor
  · rintro ⟨qf, _, h⟩
    cases qf
    have h0 : ([] : List Alpha3) ++ [] ∈ dyckLang3 := by
      rw [mem_dyckLang3_iff]; exact ⟨[], nil_mem_dyckLang, rfl⟩
    simpa using dyckGRL3_steps_sound h h0
  · intro hw
    rw [mem_dyckLang3_iff] at hw
    rcases hw with ⟨u, hu, rfl⟩
    have h1 : dyckGRL.Steps ⟨[], (), u⟩ ⟨[], (), []⟩ := by
      have hu' : u ∈ dyckGRL.language := by rwa [dyckGRL_language]
      rw [GRLOWJFA.mem_language_iff] at hu'
      rcases hu' with ⟨qf, _, hs⟩
      cases qf
      exact hs
    exact ⟨(), rfl, by simpa using dyckGRL3_steps_map h1⟩

theorem isGRLOWJ_dyckLang3 : IsGRLOWJ dyckLang3 :=
  isGRLOWJ_iff.mpr ⟨Unit, inferInstance, dyckGRL3, dyckGRL3_language⟩

/-! ### Section 5 Example `Dc` (`main.tex:280-282`) and Section 7 `cD` (`main.tex:491`) -/

/-- The `GLLOWJFA` of Example `Dc` (`main.tex:280-282`), with states `{0, 1, 2}`, start `0`,
accept `{1}`, and rules `(1, c, 0), (1, ab, 1), (2, a, 0), (2, b, 0)`. -/
def dcGLL : GLLOWJFA Alpha3 (Fin 3) where
  start := 0
  accept := {1}
  rules := {(1, [.c], 0), (1, [.a, .b], 1), (2, [.a], 0), (2, [.b], 0)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro q w p h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- The `GRLOWJFA` accepting `cD` (`main.tex:491`), with states `{0, 1, 2}`, start `0`,
accept `{1}`, and rules `(0, c, 1), (1, ab, 1), (0, a, 2), (0, b, 2)`. -/
def cDyckGRL : GRLOWJFA Alpha3 (Fin 3) where
  start := 0
  accept := {1}
  rules := {(0, [.c], 1), (1, [.a, .b], 1), (0, [.a], 2), (0, [.b], 2)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro p w q h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma cDyckGRL_q1_iff (u : List Alpha3) :
    cDyckGRL.Steps ⟨[], 1, u⟩ ⟨[], 1, []⟩ ↔ u ∈ dyckLang3 := by
  have hsub : ∀ v, cDyckGRL.NoActiveSubword 1 v ↔ dyckGRL3.NoActiveSubword () v := by
    intro v
    rw [GRLOWJFA.noActiveSubword_iff, GRLOWJFA.noActiveSubword_iff]
    constructor
    · intro h w hw
      rw [GRLOWJFA.mem_activeWords] at hw
      rcases hw with ⟨_, hw'⟩
      simp only [dyckGRL3, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
      rcases hw' with ⟨_, rfl, _⟩
      exact h [.a, .b] (GRLOWJFA.mem_activeWords.mpr ⟨1, by simp [cDyckGRL]⟩)
    · intro h w hw
      rw [GRLOWJFA.mem_activeWords] at hw
      rcases hw with ⟨q, hw'⟩
      simp only [cDyckGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw'
      rcases hw' with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact absurd h0 (by decide)
      · exact h [.a, .b] (GRLOWJFA.mem_activeWords.mpr ⟨(), by simp [dyckGRL3]⟩)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
  constructor
  · intro hs
    suffices ∀ c₁ c₂ : JumpConfig Alpha3 (Fin 3), cDyckGRL.Steps c₁ c₂ →
        c₁.state = 1 → c₂ = ⟨[], 1, []⟩ → dyckGRL3.Steps ⟨c₁.left, (), c₁.right⟩ ⟨[], (), []⟩ by
      rw [← dyckGRL3_language, GRLOWJFA.mem_language_iff]
      exact ⟨(), by simp [dyckGRL3], this _ _ hs rfl rfl⟩
    intro c₁ c₂ hsteps hst hc₂
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl => subst hc₂; exact .refl
    | @head d₁ d₂ hstep _ ih =>
      cases hstep with
      | @jump t v x r p q hr hno hov =>
        simp only at hst
        subst hst
        simp only [cDyckGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · exact absurd h0 (by decide)
        · exact Relation.ReflTransGen.head
            (.jump (by simp [dyckGRL3]) ((hsub v).mp hno) hov) (ih rfl)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      | @wrap x y p hx hno =>
        simp only at hst
        subst hst
        exact Relation.ReflTransGen.head (.wrap hx ((hsub y).mp hno)) (ih rfl)
  · intro hu
    rw [← dyckGRL3_language, GRLOWJFA.mem_language_iff] at hu
    rcases hu with ⟨qf, _, hsteps⟩
    cases qf
    suffices ∀ c₁ c₂ : JumpConfig Alpha3 Unit, dyckGRL3.Steps c₁ c₂ →
        cDyckGRL.Steps ⟨c₁.left, 1, c₁.right⟩ ⟨c₂.left, 1, c₂.right⟩ from
      this _ _ hsteps
    intro c₁ c₂ hsteps
    induction hsteps with
    | refl => exact .refl
    | @tail d₂ d₃ _ hstep ih =>
      refine ih.tail ?_
      cases hstep with
      | @jump t v x r p q hr hno hov =>
        simp only [dyckGRL3, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, _⟩
        exact .jump (by simp [cDyckGRL]) ((hsub v).mpr hno) hov
      | @wrap x y p hx hno =>
        exact .wrap hx ((hsub y).mpr hno)

private lemma cDyckGRL_q2_stuck (l r : List Alpha3) :
    ¬ cDyckGRL.Steps ⟨l, 2, r⟩ ⟨[], 1, []⟩ := by
  intro hs
  generalize hc₁ : (⟨l, 2, r⟩ : JumpConfig Alpha3 (Fin 3)) = d₁ at hs
  generalize hc₂ : (⟨[], 1, []⟩ : JumpConfig Alpha3 (Fin 3)) = d₂ at hs
  induction hs using Relation.ReflTransGen.head_induction_on generalizing l r with
  | refl =>
    have := hc₁.trans hc₂.symm
    simp only [JumpConfig.mk.injEq] at this
    exact absurd this.2.1 (by decide)
  | @head _ _ hs' _ ih =>
    cases hs' with
    | @jump _ _ _ _ _ _ hr' _ _ =>
      simp only [JumpConfig.mk.injEq] at hc₁
      rw [← hc₁.2.1] at hr'
      simp [cDyckGRL] at hr'
    | @wrap x' y' _ _ _ =>
      simp only [JumpConfig.mk.injEq] at hc₁
      rcases hc₁ with ⟨rfl, rfl, rfl⟩
      exact ih [] (l ++ r) rfl

/-- **Section 7 (`main.tex:491`)**: `L_GRL(cDyckGRL) = {c} * D`. -/
theorem cDyckGRL_language : cDyckGRL.language = {[.c]} * dyckLang3 := by
  ext w
  rw [GRLOWJFA.mem_language_iff, Language.mem_mul]
  change (∃ qf ∈ ({1} : Set (Fin 3)), cDyckGRL.Steps ⟨[], 0, w⟩ ⟨[], qf, []⟩) ↔
    ∃ x ∈ ({[.c]} : Language Alpha3), ∃ u ∈ dyckLang3, x ++ u = w
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head d₁ d₂ hstep hrest =>
      generalize hc₁ : (⟨[], 0, w⟩ : JumpConfig Alpha3 (Fin 3)) = e₁ at hstep
      cases hstep with
      | @jump t u x v p q hr hno _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hw⟩
        have hu : u = [] := by
          cases u with
          | nil => rfl
          | cons d ds =>
            exfalso
            have hno' := GRLOWJFA.noActiveSubword_iff.mp hno
            cases d with
            | a =>
              exact hno' [.a] (GRLOWJFA.mem_activeWords.mpr ⟨2, by simp [cDyckGRL]⟩) ⟨[], ds, rfl⟩
            | b =>
              exact hno' [.b] (GRLOWJFA.mem_activeWords.mpr ⟨2, by simp [cDyckGRL]⟩) ⟨[], ds, rfl⟩
            | c =>
              exact hno' [.c] (GRLOWJFA.mem_activeWords.mpr ⟨1, by simp [cDyckGRL]⟩) ⟨[], ds, rfl⟩
        subst hu
        simp only [cDyckGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact ⟨[.c], rfl, v, (cDyckGRL_q1_iff v).mp (by simpa using hrest),
            by simpa using hw.symm⟩
        · exact absurd h0 (by decide)
        · exact (cDyckGRL_q2_stuck [] v (by simpa using hrest)).elim
        · exact (cDyckGRL_q2_stuck [] v (by simpa using hrest)).elim
      | @wrap x y p hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.1.symm).elim
  · rintro ⟨x, hx, u, hu, rfl⟩
    have hx' : x = [.c] := hx
    subst hx'
    have hstep : cDyckGRL.Step ⟨[], 0, [.c] ++ u⟩ ⟨[], 1, u⟩ :=
      cDyckGRL.step_head (t := []) (x := [.c]) (v := u) (p := 0) (q := 1) (by simp [cDyckGRL])
    exact Relation.ReflTransGen.head hstep ((cDyckGRL_q1_iff u).mpr hu)

theorem isGRLOWJ_cDyck : IsGRLOWJ ({[.c]} * dyckLang3) :=
  isGRLOWJ_iff.mpr ⟨Fin 3, inferInstance, cDyckGRL, cDyckGRL_language⟩

/-- **Section 5 Example `Dc` (`main.tex:280-282`)**: `L_GLL(dcGLL) = Dc`. -/
theorem dcGLL_language : dcGLL.language = dyckC := by
  have hrev : dcGLL = (cDyckGRL.mapAlphabet Alpha3.swapAB).reverse := by
    apply GLLOWJFA.ext
    · rw [GRLOWJFA.reverse_start, GRLOWJFA.mapAlphabet_start]; rfl
    · rw [GRLOWJFA.reverse_accept, GRLOWJFA.mapAlphabet_accept]; rfl
    · ext ⟨q, w, p⟩
      rw [GRLOWJFA.mem_reverse_rules_iff, GRLOWJFA.mem_mapAlphabet_rules_iff]
      simp only [dcGLL, cDyckGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      have hswapAB_a : Alpha3.swapAB .a = .b := rfl
      have hswapAB_b : Alpha3.swapAB .b = .a := rfl
      have hswapAB_c : Alpha3.swapAB .c = .c := rfl
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨[.c], Or.inl ⟨rfl, rfl, rfl⟩, by simp [hswapAB_c]⟩
        · exact ⟨[.a, .b], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by simp [hswapAB_a, hswapAB_b]⟩
        · exact ⟨[.b], Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by simp [hswapAB_b]⟩
        · exact ⟨[.a], Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by simp [hswapAB_a]⟩
      · rintro ⟨w', hr, hw⟩
        have hw' : w = (w'.map Alpha3.swapAB).reverse := by
          have := congr_arg List.reverse hw
          simpa using this.symm
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · left; simp [hw', hswapAB_c]
        · right; left; simp [hw', hswapAB_a, hswapAB_b]
        · right; right; right; simp [hw', hswapAB_a]
        · right; right; left; simp [hw', hswapAB_b]
  rw [hrev, GRLOWJFA.language_reverse, GRLOWJFA.language_mapAlphabet, cDyckGRL_language]
  ext w
  rw [Language.mem_reverse, mem_dyckC_iff]
  change (∃ v ∈ ({[.c]} * dyckLang3 : Language Alpha3), v.map Alpha3.swapAB = w.reverse) ↔
    ∃ u ∈ dyckLang, w = u.map Alpha2.toAlpha3 ++ [.c]
  simp only [Language.mem_mul]
  have hswapAB_a : Alpha3.swapAB .a = .b := rfl
  have hswapAB_b : Alpha3.swapAB .b = .a := rfl
  have hswapAB_c : Alpha3.swapAB .c = .c := rfl
  have hto_a : Alpha2.toAlpha3 .a = .a := rfl
  have hto_b : Alpha2.toAlpha3 .b = .b := rfl
  have hcomm : ∀ u : List Alpha2,
      (u.map Alpha2.toAlpha3).map Alpha3.swapAB = (u.map Alpha2.swap).map Alpha2.toAlpha3 := by
    intro u
    induction u with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | a => simp [List.map_cons, hto_a, hto_b, hswapAB_a, swap_a, ih]
      | b => simp [List.map_cons, hto_a, hto_b, hswapAB_b, swap_b, ih]
  constructor
  · rintro ⟨v, ⟨x, hx, y, hy, rfl⟩, hv⟩
    have hx' : x = [.c] := hx
    subst hx'
    rw [mem_dyckLang3_iff] at hy
    rcases hy with ⟨u, hu, rfl⟩
    refine ⟨(u.map Alpha2.swap).reverse, (dyckLang_swap_reverse_iff u).mp hu, ?_⟩
    have h1 := congr_arg List.reverse hv
    simp only [List.map_append, List.map_cons, List.map_nil, hswapAB_c,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_reverse, hcomm] at h1
    simpa [List.map_reverse] using h1.symm
  · rintro ⟨u, hu, rfl⟩
    let u' := (u.map Alpha2.swap).reverse
    have hu' : u' ∈ dyckLang := (dyckLang_swap_reverse_iff u).mp hu
    refine ⟨[.c] ++ u'.map Alpha2.toAlpha3,
      ⟨[.c], rfl, u'.map Alpha2.toAlpha3, mem_dyckLang3_iff.mpr ⟨u', hu', rfl⟩, rfl⟩, ?_⟩
    simp only [u', List.map_append, List.map_cons, List.map_nil, hswapAB_c,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_reverse, List.map_map]
    congr 1
    apply congr_arg List.reverse
    apply List.map_congr_left
    intro d _
    cases d <;> rfl

theorem isGLLOWJ_dyckC : IsGLLOWJ dyckC :=
  isGLLOWJ_iff.mpr ⟨Fin 3, inferInstance, dcGLL, dcGLL_language⟩

end Papers.arxiv_2106_02937
