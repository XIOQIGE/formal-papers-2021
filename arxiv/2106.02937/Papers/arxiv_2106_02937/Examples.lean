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

public import Papers.arxiv_2106_02937.Reversal

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Concrete Automaton Examples (Sections 2–4 and Auxiliary Witnesses)

Formalizes concrete automaton constructions and language characterizations from `arXiv:2106.02937`:
- Section 2 Example (`main.tex:74-98`): `rowjfaExample1` accepting `{aw | |w|_a = |w|_b}`.
- Section 3 Example `exrl` (`main.tex:140-164`): `exrlGRL` and `exrlGLL`.
- Section 3 Example (`main.tex:170-188`) and Remark (`main.tex:190-192`): `exInterGRL`,
  `exInterGLL`, and `grlowj_inter_gllowj_nonempty`.
- Section 4 Example `nonrowj` (`main.tex:200-203`): `nonrowjGRL` accepting `nonrowjLang`.
- Auxiliary `ROWJFA` `equalABCROWJ` accepting `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Shared List and Overlap Helpers -/

lemma exists_split_first {α : Type*} (sym : α) :
    ∀ l : List α, sym ∈ l → ∃ x y : List α, l = x ++ sym :: y ∧ sym ∉ x
  | [], h => by simp at h
  | hd :: tl, h => by
    classical
    by_cases heq : hd = sym
    · subst heq; exact ⟨[], tl, rfl, by simp⟩
    · have htl : sym ∈ tl := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact (heq rfl).elim
        · exact hm
      rcases exists_split_first sym tl htl with ⟨x, y, rfl, hx⟩
      exact ⟨hd :: x, y, rfl, by simp [Ne.symm heq, hx]⟩

lemma noRightOverlap_singleton {α : Type*} (u : List α) (sym : α) :
    NoRightOverlap u [sym] := by
  rw [noRightOverlap_iff]
  intro u₁ u₂ x₁ x₂ _ _ hu₂ hx₁ heq
  have hlen := congr_arg List.length heq
  have h1 : 1 ≤ u₂.length := List.length_pos_iff.mpr hu₂
  have h2 : 1 ≤ x₁.length := List.length_pos_iff.mpr hx₁
  simp only [List.length_append, List.length_singleton] at hlen
  omega

lemma noRightOverlap_ab (u : List Alpha2) : NoRightOverlap u [.a, .b] := by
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
          have : Alpha2.a = Alpha2.b := hx.1.trans heq.2.1
          cases this

lemma noLeftOverlap_ab (u : List Alpha2) : NoLeftOverlap [.a, .b] u := by
  rw [noLeftOverlap_iff]
  intro x₁ x₂ u₁ u₂ hx _ hx₂ hu₁ heq
  have hlen : x₂.length + u₁.length = 2 := by
    have := congr_arg List.length heq
    simpa [List.length_append] using this
  have hx₂pos : 1 ≤ x₂.length := List.length_pos_iff.mpr hx₂
  have hu₁pos : 1 ≤ u₁.length := List.length_pos_iff.mpr hu₁
  have hx₂len : x₂.length = 1 := by omega
  have hu₁len : u₁.length = 1 := by omega
  cases x₂ with
  | nil => simp at hx₂len
  | cons d ds =>
    cases ds with
    | cons _ _ => simp at hx₂len
    | nil =>
      cases u₁ with
      | nil => simp at hu₁len
      | cons e es =>
        cases es with
        | cons _ _ => simp at hu₁len
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hlast := congr_arg (fun l ↦ l.getLast?) hx
          simp [List.getLast?_append] at hlast
          have : Alpha2.a = Alpha2.b := heq.1.symm.trans hlast.symm
          cases this

/-! ### Section 2 Example (`main.tex:74-98`) -/

/-- The `ROWJFA` of Section 2 Example (`main.tex:74-98`) with states `{0, 1, 2, 3}`, start `0`,
accept `{2}`, and rules `(0, b, 1), (0, a, 2), (2, a, 3), (3, b, 2)`. -/
def rowjfaExample1 : ROWJFA Alpha2 (Fin 4) where
  start := 0
  accept := {2}
  rules := {(0, .b, 1), (0, .a, 2), (2, .a, 3), (3, .b, 2)}
  det := by
    intro p sym q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma rowjfaExample1_q2_iff (w : List Alpha2) :
    rowjfaExample1.Steps (2, w) (2, []) ↔ w.count .a = w.count .b := by
  constructor
  · intro h
    suffices ∀ c₁ c₂, rowjfaExample1.Steps c₁ c₂ → c₂ = (2, []) →
        (c₁.1 = 2 → c₁.2.count .a = c₁.2.count .b) ∧
        (c₁.1 = 3 → c₁.2.count .a + 1 = c₁.2.count .b) by
      exact (this (2, w) (2, []) h rfl).1 rfl
    intro c₁ c₂ hsteps hc₂
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl =>
      subst hc₂
      exact ⟨fun _ ↦ rfl, fun h3 ↦ by simp at h3⟩
    | @head d₁ d₂ hstep _ ih =>
      have ⟨ih2, ih3⟩ := ih
      cases hstep with
      | @jump p q sym x y hrule _ =>
        simp only [rowjfaExample1, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          have h3 := ih3 rfl
          simp [List.count_append] at h3 ⊢
          omega
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          have h2 := ih2 rfl
          simp [List.count_append] at h2 ⊢
          omega
  · intro hcnt
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      cases w with
      | nil => exact .refl
      | cons d ds =>
        have ha_pos : 0 < (d :: ds).count .a := by
          cases d with
          | a => simp
          | b =>
            have hb : 0 < (Alpha2.b :: ds).count .b := by simp
            omega
        rcases exists_split_first .a (d :: ds) (List.count_pos_iff.mp ha_pos) with
          ⟨x, y, hxy, hxa⟩
        have hstep1 : rowjfaExample1.Step (2, d :: ds) (3, y ++ x) := by
          rw [hxy]
          refine .jump (by simp [rowjfaExample1]) ?_
          intro sym hsym hact
          rw [ROWJFA.mem_activeAlphabet] at hact
          rcases hact with ⟨q, hq⟩
          simp only [rowjfaExample1, Set.mem_insert_iff, Set.mem_singleton_iff,
            Prod.mk.injEq] at hq
          rcases hq with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hxa hsym
          · exact absurd h (by decide)
        have hcnt_xy : (y ++ x).count .a + 1 = (y ++ x).count .b := by
          rw [hxy] at hcnt
          simp [List.count_append] at hcnt ⊢
          omega
        have hb_pos : 0 < (y ++ x).count .b := by omega
        rcases exists_split_first .b (y ++ x) (List.count_pos_iff.mp hb_pos) with
          ⟨x', y', hxy', hxb⟩
        have hstep2 : rowjfaExample1.Step (3, y ++ x) (2, y' ++ x') := by
          rw [hxy']
          refine .jump (by simp [rowjfaExample1]) ?_
          intro sym hsym hact
          rw [ROWJFA.mem_activeAlphabet] at hact
          rcases hact with ⟨q, hq⟩
          simp only [rowjfaExample1, Set.mem_insert_iff, Set.mem_singleton_iff,
            Prod.mk.injEq] at hq
          rcases hq with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hxb hsym
        have hlen' : (y' ++ x').length < n := by
          have h1 := hstep1.length_eq
          have h2 := hstep2.length_eq
          simp only at h1 h2
          omega
        have hcnt' : (y' ++ x').count .a = (y' ++ x').count .b := by
          rw [hxy'] at hcnt_xy
          simp [List.count_append] at hcnt_xy ⊢
          omega
        exact Relation.ReflTransGen.head hstep1
          (Relation.ReflTransGen.head hstep2 (ih _ hlen' (y' ++ x') hcnt' rfl))

/-- **Section 2 Example (`main.tex:74-98`)**:
`L_R(rowjfaExample1) = {a w | |w|_a = |w|_b, w ∈ {a, b}*}`. -/
theorem rowjfaExample1_language :
    rowjfaExample1.language = {w | ∃ u, w = .a :: u ∧ u.count .a = u.count .b} := by
  ext w
  rw [ROWJFA.mem_language_iff]
  change (∃ qf ∈ ({2} : Set (Fin 4)), rowjfaExample1.Steps (0, w) (qf, [])) ↔
    ∃ u, w = .a :: u ∧ u.count .a = u.count .b
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head c₁ c₂ hstep hrest =>
      cases hstep with
      | @jump p q sym x y hrule hskip =>
        have hx : x = [] := by
          cases x with
          | nil => rfl
          | cons d ds =>
            exfalso
            apply hskip d (List.mem_cons_self ..)
            rw [ROWJFA.mem_activeAlphabet]
            cases d with
            | a => exact ⟨2, by simp [rowjfaExample1]⟩
            | b => exact ⟨1, by simp [rowjfaExample1]⟩
        subst hx
        simp only [List.nil_append, List.append_nil] at hrest ⊢
        simp only [rowjfaExample1, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hrule
        rcases hrule with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | @head _ _ hs _ =>
            cases hs with
            | @jump _ _ _ _ _ hr _ =>
              simp [rowjfaExample1] at hr
        · exact ⟨y, rfl, (rowjfaExample1_q2_iff y).mp hrest⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
  · rintro ⟨u, rfl, hcnt⟩
    have hstep : rowjfaExample1.Step (0, .a :: u) (2, u) := by
      simpa using ROWJFA.Step.jump (A := rowjfaExample1) (x := []) (y := u)
        (by simp [rowjfaExample1]) (by simp)
    exact Relation.ReflTransGen.head hstep ((rowjfaExample1_q2_iff u).mpr hcnt)

/-- Explicit membership witness from Section 2 Example (`main.tex:79`): `abbaa ∈ L_R(A)`. -/
theorem rowjfaExample1_abbaa :
    ([Alpha2.a, .b, .b, .a, .a] : List Alpha2) ∈ rowjfaExample1.language := by
  rw [rowjfaExample1_language]
  exact ⟨[.b, .b, .a, .a], rfl, rfl⟩

/-! ### Section 3 Example `exrl` (`main.tex:140-164`) -/

/-- The `GRLOWJFA` of Example `exrl` (`main.tex:140-164`) with states `{0, 1}`, start `0`,
accept `{1}`, and rules `(0, a, 0), (0, bb, 1)`. -/
def exrlGRL : GRLOWJFA Alpha2 (Fin 2) where
  start := 0
  accept := {1}
  rules := {(0, [.a], 0), (0, [.b, .b], 1)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro p w q h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨_, h2, rfl⟩ | ⟨_, h2, rfl⟩ <;>
    first | rfl | exact absurd h2 (by decide)

/-- The `GLLOWJFA` of Example `exrl` (`main.tex:161-162`), obtained as `exrlGRL.reverse`. -/
def exrlGLL : GLLOWJFA Alpha2 (Fin 2) := exrlGRL.reverse

/-- Target language of `exrlGRL` (`main.tex:160`). -/
def exrlGRLLang : Language Alpha2 :=
  {w | (∃ n, w = List.replicate n .a ++ [.b, .b]) ∨
    (∃ l m n, 1 ≤ m ∧
      w = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++ List.replicate n .a)}

/-- Target language of `exrlGLL` (`main.tex:162`). -/
def exrlGLLLang : Language Alpha2 :=
  {w | (∃ n, w = [.b, .b] ++ List.replicate n .a) ∨
    (∃ l m n, 1 ≤ m ∧
      w = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++ List.replicate n .a)}

private lemma exrlGRL_step_zero_a (t v : List Alpha2) :
    exrlGRL.Step ⟨t, 0, .a :: v⟩ ⟨t, 0, v⟩ := by
  simpa using exrlGRL.step_head (t := t) (x := [.a]) (v := v) (p := 0) (q := 0)
    (by simp [exrlGRL])

private lemma exrlGRL_steps_replicate_a (t v : List Alpha2) :
    ∀ n, exrlGRL.Steps ⟨t, 0, List.replicate n .a ++ v⟩ ⟨t, 0, v⟩
  | 0 => .refl
  | n + 1 => by
    simp only [List.replicate_succ, List.cons_append]
    exact Relation.ReflTransGen.head (exrlGRL_step_zero_a t _) (exrlGRL_steps_replicate_a t v n)

private lemma exrlGRL_step_jump_b_a (t v : List Alpha2) :
    exrlGRL.Step ⟨t, 0, .b :: .a :: v⟩ ⟨t ++ [.b], 0, v⟩ := by
  have h : exrlGRL.Step ⟨t, 0, [.b] ++ [.a] ++ v⟩ ⟨t ++ [.b], 0, v⟩ := by
    refine .jump (by simp [exrlGRL]) ?_ (noRightOverlap_singleton [Alpha2.b] Alpha2.a)
    rw [GRLOWJFA.noActiveSubword_iff]
    intro w hw ⟨s, r, hsr⟩
    rw [GRLOWJFA.mem_activeWords] at hw
    rcases hw with ⟨q, hq⟩
    simp only [exrlGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    rcases hq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · have : Alpha2.a ∈ ([Alpha2.b] : List Alpha2) := by rw [← hsr]; simp
      simp at this
    · have := congr_arg List.length hsr
      simp at this
      omega
  simpa using h

private lemma exrlGRL_q1_only_empty {l r : List Alpha2}
    (h : exrlGRL.Steps ⟨l, 1, r⟩ ⟨[], 1, []⟩) : l = [] ∧ r = [] := by
  generalize h1 : (⟨l, 1, r⟩ : JumpConfig Alpha2 (Fin 2)) = d₁ at h
  generalize h2 : (⟨[], 1, []⟩ : JumpConfig Alpha2 (Fin 2)) = d₂ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing l r with
  | refl =>
    have := h1.trans h2.symm
    simp only [JumpConfig.mk.injEq] at this
    exact ⟨this.1, this.2.2⟩
  | @head d₁ d₂ hs _ ih =>
    cases hs with
    | @jump t u x v p q hr _ _ =>
      simp only [JumpConfig.mk.injEq] at h1
      rw [← h1.2.1] at hr
      simp [exrlGRL] at hr
    | @wrap x y p hx _ =>
      simp only [JumpConfig.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have := ih rfl
      exact (hx (List.append_eq_nil_iff.mp this.2).1).elim

private lemma exrlGRL_count_b_invariant {c₁ c₂ : JumpConfig Alpha2 (Fin 2)}
    (h : exrlGRL.Steps c₁ c₂) (hc₂ : c₂ = ⟨[], 1, []⟩) :
    (c₁.state = 0 → (c₁.left ++ c₁.right).count .b = 2) ∧
    (c₁.state = 1 → (c₁.left ++ c₁.right).count .b = 0) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hc₂
    exact ⟨fun h0 ↦ by simp at h0, fun _ ↦ rfl⟩
  | @head d₁ d₂ hs _ ih =>
    have ⟨ih0, ih1⟩ := ih
    cases hs with
    | @jump t u x v p q hr _ _ =>
      simp only [exrlGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨fun _ ↦ ?_, fun h1 ↦ by simp at h1⟩
        have h0 := ih0 rfl
        simp [List.count_append] at h0 ⊢
        omega
      · refine ⟨fun _ ↦ ?_, fun h1 ↦ by simp at h1⟩
        have h1 := ih1 rfl
        simp [List.count_append] at h1 ⊢
        omega
    | @wrap x y p _ _ =>
      exact ⟨fun hp ↦ by simpa using ih0 hp, fun hp ↦ by simpa using ih1 hp⟩

private lemma split_count_b_eq_two :
    ∀ w : List Alpha2, w.count .b = 2 →
      ∃ l m n : ℕ,
        w = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++ List.replicate n .a := by
  intro w hw
  have hb1 : Alpha2.b ∈ w := List.count_pos_iff.mp (by omega)
  rcases exists_split_first .b w hb1 with ⟨x₁, y₁, rfl, hx₁⟩
  have hx₁_rep : x₁ = List.replicate x₁.length .a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ by
      cases d with | a => rfl | b => exact (hx₁ hd).elim⟩
  have hy₁_cnt : y₁.count .b = 1 := by
    have hx₁0 : x₁.count .b = 0 := List.count_eq_zero.mpr hx₁
    simp [List.count_append, hx₁0] at hw
    omega
  have hb2 : Alpha2.b ∈ y₁ := List.count_pos_iff.mp (by omega)
  rcases exists_split_first .b y₁ hb2 with ⟨x₂, y₂, rfl, hx₂⟩
  have hx₂_rep : x₂ = List.replicate x₂.length .a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ by
      cases d with | a => rfl | b => exact (hx₂ hd).elim⟩
  have hy₂_cnt : y₂.count .b = 0 := by
    have hx₂0 : x₂.count .b = 0 := List.count_eq_zero.mpr hx₂
    simp [List.count_append, hx₂0] at hy₁_cnt
    omega
  have hy₂_rep : y₂ = List.replicate y₂.length .a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ by
      cases d with | a => rfl | b => exact (List.count_eq_zero.mp hy₂_cnt hd).elim⟩
  refine ⟨x₁.length, x₂.length, y₂.length, ?_⟩
  rw [← hx₁_rep, ← hx₂_rep, ← hy₂_rep]
  simp [List.append_assoc]

private lemma exrlGRL_not_accept_bb_append_a (l n : ℕ) (hn : 1 ≤ n) :
    ¬ exrlGRL.Steps ⟨[], 0, List.replicate l .a ++ [.b, .b] ++ List.replicate n .a⟩
      ⟨[], 1, []⟩ := by
  induction l with
  | zero =>
    intro h
    simp only [List.replicate_zero, List.nil_append] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head d₁ d₂ hs hrest =>
      generalize hc₁ : (⟨[], 0, [.b, .b] ++ List.replicate n .a⟩ : JumpConfig Alpha2 (Fin 2)) =
        e₁ at hs
      cases hs with
      | @jump t u x v p q hr hsub _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hright⟩
        simp only [exrlGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · have hbb : [Alpha2.b, Alpha2.b] <:+: u := by
            have hu_len : 2 ≤ u.length := by
              by_contra hlt
              have hlen : u.length < 2 := Nat.lt_of_not_ge hlt
              cases u with
              | nil =>
                have := congr_arg List.head? hright
                simp at this
              | cons u₀ us =>
                cases us with
                | nil =>
                  have h1 := congr_arg (fun lst ↦ lst.drop 1) hright
                  simp at h1
                | cons _ _ => simp at hlen; omega
            have ht := congr_arg (List.take 2) hright
            rw [List.append_assoc, List.take_append_of_le_length hu_len] at ht
            have h2 : List.take 2 ([Alpha2.b, Alpha2.b] ++ List.replicate n Alpha2.a) =
                [.b, .b] := by simp
            rw [h2] at ht
            exact ⟨[], u.drop 2, by rw [List.nil_append, ht, List.take_append_drop]⟩
          exact (GRLOWJFA.noActiveSubword_iff.mp hsub) [.b, .b]
            (GRLOWJFA.mem_activeWords.mpr ⟨1, by simp [exrlGRL]⟩) hbb
        · have hu0 : u = [] := by
            cases u with
            | nil => rfl
            | cons u₀ us =>
              exfalso
              have hmem : Alpha2.b ∈ List.replicate n Alpha2.a := by
                have hdrop := congr_arg (List.drop 2) hright
                have h2 : List.drop 2 ([Alpha2.b, .b] ++ List.replicate n .a) =
                    List.replicate n .a := by simp
                rw [h2] at hdrop
                rw [hdrop]
                have hlast : Alpha2.b ∈ List.drop 2 ((u₀ :: us) ++ [.b, .b]) := by
                  cases us with
                  | nil => simp
                  | cons u₁ us' => simp
                rw [List.drop_append]
                exact List.mem_append_left _ hlast
              simp at hmem
          subst hu0
          have hv : v = List.replicate n .a := by simpa using hright.symm
          subst hv
          have hnil := (exrlGRL_q1_only_empty hrest).2
          have := congr_arg List.length hnil
          simp at this
          omega
      | @wrap x y p hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.1.symm).elim
  | succ l ih =>
    intro h
    simp only [List.replicate_succ, List.cons_append] at h
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head d₁ d₂ hs hrest =>
      generalize hc₁ :
        (⟨[], 0, .a :: (List.replicate l .a ++ [.b, .b] ++ List.replicate n .a)⟩ :
          JumpConfig Alpha2 (Fin 2)) = e₁ at hs
      cases hs with
      | @jump t u x v p q hr hsub _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hright⟩
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons u₀ us =>
            exfalso
            have hu₀a : u₀ = .a := by
              have := congr_arg List.head? hright
              simpa using this.symm
            subst hu₀a
            exact (GRLOWJFA.noActiveSubword_iff.mp hsub) [.a]
              (GRLOWJFA.mem_activeWords.mpr ⟨0, by simp [exrlGRL]⟩) ⟨[], us, rfl⟩
        subst hu0
        simp only [exrlGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · have hv : v = List.replicate l .a ++ [.b, .b] ++ List.replicate n .a := by
            simpa using hright.symm
          subst hv
          exact ih (by simpa using hrest)
        · have := congr_arg List.head? hright
          simp at this
      | @wrap x y p hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.1.symm).elim

/-- **Section 3 Example `exrl` (`main.tex:140-160`)**: Language accepted by `exrlGRL`. -/
theorem exrlGRL_language : exrlGRL.language = exrlGRLLang := by
  ext w
  rw [GRLOWJFA.mem_language_iff]
  change (∃ qf ∈ ({1} : Set (Fin 2)), exrlGRL.Steps ⟨[], 0, w⟩ ⟨[], qf, []⟩) ↔
    (∃ n, w = List.replicate n .a ++ [.b, .b]) ∨
    (∃ l m n, 1 ≤ m ∧
      w = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++ List.replicate n .a)
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    have hb2 : w.count .b = 2 := by
      have := (exrlGRL_count_b_invariant h rfl).1 rfl
      simpa using this
    rcases split_count_b_eq_two w hb2 with ⟨l, m, n, rfl⟩
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn
        left
        exact ⟨l, by simp [List.append_assoc]⟩
      · exfalso
        have h' : exrlGRL.Steps ⟨[], 0, List.replicate l .a ++ [.b, .b] ++ List.replicate n .a⟩
            ⟨[], 1, []⟩ := by
          simpa [List.append_assoc] using h
        exact exrlGRL_not_accept_bb_append_a l n (Nat.pos_of_ne_zero hn) h'
    · right
      exact ⟨l, m, n, Nat.pos_of_ne_zero hm, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · have h1 := exrlGRL_steps_replicate_a [] [.b, .b] n
      have h2 : exrlGRL.Step ⟨[], 0, [.b, .b]⟩ ⟨[], 1, []⟩ := by
        simpa using exrlGRL.step_head (t := []) (x := [.b, .b]) (v := []) (p := 0) (q := 1)
          (by simp [exrlGRL])
      exact h1.tail h2
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h1 := exrlGRL_steps_replicate_a []
        (.b :: .a :: (List.replicate m' .a ++ [.b] ++ List.replicate n .a)) l
      have h2 := exrlGRL_step_jump_b_a [] (List.replicate m' .a ++ [.b] ++ List.replicate n .a)
      have h3 : exrlGRL.Steps
          ⟨[.b], 0, List.replicate m' .a ++ ([.b] ++ List.replicate n .a)⟩
          ⟨[.b], 0, [.b] ++ List.replicate n .a⟩ :=
        exrlGRL_steps_replicate_a [.b] ([.b] ++ List.replicate n .a) m'
      have hmid : exrlGRL.Steps ⟨[], 0,
          List.replicate l .a ++ [.b] ++ List.replicate (m' + 1) .a ++ [.b] ++ List.replicate n .a⟩
          ⟨[.b], 0, [.b] ++ List.replicate n .a⟩ := by
        have h12 : exrlGRL.Steps ⟨[], 0,
            List.replicate l .a ++ [.b] ++ List.replicate (m' + 1) .a ++ [.b] ++
              List.replicate n .a⟩
            ⟨[.b], 0, List.replicate m' .a ++ ([.b] ++ List.replicate n .a)⟩ := by
          simpa [List.replicate_succ, List.append_assoc] using h1.tail h2
        exact h12.trans h3
      have hfinish : exrlGRL.Steps ⟨[.b], 0, [.b] ++ List.replicate n .a⟩ ⟨[], 1, []⟩ := by
        cases n with
        | zero =>
          have hw : exrlGRL.Step ⟨[.b], 0, [.b]⟩ ⟨[], 0, [.b, .b]⟩ := by
            refine .wrap (by simp) ?_
            rw [GRLOWJFA.noActiveSubword_iff]
            intro u hu ⟨s, t, hst⟩
            rw [GRLOWJFA.mem_activeWords] at hu
            rcases hu with ⟨q, hq⟩
            simp only [exrlGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
            rcases hq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · have : Alpha2.a ∈ ([Alpha2.b] : List Alpha2) := by rw [← hst]; simp
              simp at this
            · have := congr_arg List.length hst; simp at this; omega
          have hend : exrlGRL.Step ⟨[], 0, [.b, .b]⟩ ⟨[], 1, []⟩ := by
            simpa using exrlGRL.step_head (t := []) (x := [.b, .b]) (v := []) (p := 0) (q := 1)
              (by simp [exrlGRL])
          exact Relation.ReflTransGen.head hw (Relation.ReflTransGen.single hend)
        | succ n' =>
          have hj : exrlGRL.Step ⟨[.b], 0, [.b] ++ List.replicate (n' + 1) .a⟩
              ⟨[.b, .b], 0, List.replicate n' .a⟩ := by
            simpa [List.replicate_succ] using exrlGRL_step_jump_b_a [.b] (List.replicate n' .a)
          have hdel := exrlGRL_steps_replicate_a [.b, .b] [] n'
          have hwrap : exrlGRL.Step ⟨[.b, .b], 0, []⟩ ⟨[], 0, [.b, .b]⟩ := by
            simpa using GRLOWJFA.Step.wrap (A := exrlGRL) (x := [.b, .b]) (y := []) (p := 0)
              (by simp) (exrlGRL.noActiveSubword_nil 0)
          have hend : exrlGRL.Step ⟨[], 0, [.b, .b]⟩ ⟨[], 1, []⟩ := by
            simpa using exrlGRL.step_head (t := []) (x := [.b, .b]) (v := []) (p := 0) (q := 1)
              (by simp [exrlGRL])
          exact (((Relation.ReflTransGen.single hj).trans (by simpa using hdel)).tail hwrap).tail
            hend
      exact hmid.trans hfinish

/-- **Section 3 Example `exrl` (`main.tex:161-162`)**: Language accepted by `exrlGLL`. -/
theorem exrlGLL_language : exrlGLL.language = exrlGLLLang := by
  rw [exrlGLL, exrlGRL.language_reverse, exrlGRL_language]
  ext w
  rw [Language.mem_reverse]
  change ((∃ n, w.reverse = List.replicate n .a ++ [.b, .b]) ∨
      (∃ l m n, 1 ≤ m ∧
        w.reverse = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++
          List.replicate n .a)) ↔
    ((∃ n, w = [.b, .b] ++ List.replicate n .a) ∨
      (∃ l m n, 1 ≤ m ∧
        w = List.replicate l .a ++ [.b] ++ List.replicate m .a ++ [.b] ++ List.replicate n .a))
  constructor
  · rintro (⟨n, hn⟩ | ⟨l, m, n, hm, heq⟩)
    · left
      refine ⟨n, ?_⟩
      have := congr_arg List.reverse hn
      simpa [List.reverse_append] using this
    · right
      refine ⟨n, m, l, hm, ?_⟩
      have := congr_arg List.reverse heq
      simpa [List.reverse_append, List.append_assoc] using this
  · rintro (⟨n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · left
      exact ⟨n, by simp⟩
    · right
      exact ⟨n, m, l, hm, by simp [List.reverse_append, List.append_assoc]⟩

/-! ### Section 3 Example (`main.tex:170-188`) and Remark (`main.tex:190-192`) -/

/-- The `GRLOWJFA` of Section 3 Example (`main.tex:170-188`) accepting
`{b^m a b b^n | m, n ≥ 0}`. -/
def exInterGRL : GRLOWJFA Alpha2 (Fin 2) where
  start := 0
  accept := {1}
  rules := {(0, [.a, .b], 1), (1, [.b], 1)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro p w q h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, _, rfl⟩ | ⟨h1, _, rfl⟩
    · rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rfl

/-- The `GLLOWJFA` of Section 3 Example (`main.tex:185`) with rules `(1, ab, 0), (1, b, 1)`. -/
def exInterGLL : GLLOWJFA Alpha2 (Fin 2) where
  start := 0
  accept := {1}
  rules := {(1, [.a, .b], 0), (1, [.b], 1)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro q w p h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, _, h1⟩ | ⟨rfl, _, h1⟩
    · rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rfl

/-- Target language `{b^m a b b^n | m, n ≥ 0}` of Section 3 Example (`main.tex:186`). -/
def exInterLang : Language Alpha2 :=
  {w | ∃ m n : ℕ, w = List.replicate m .b ++ [.a, .b] ++ List.replicate n .b}

private lemma exInterGRL_q1_steps_b (t : List Alpha2) :
    ∀ n, exInterGRL.Steps ⟨t, 1, List.replicate n .b⟩ ⟨t, 1, []⟩
  | 0 => .refl
  | n + 1 => by
    have h1 : exInterGRL.Step ⟨t, 1, .b :: List.replicate n .b⟩ ⟨t, 1, List.replicate n .b⟩ := by
      simpa using exInterGRL.step_head (t := t) (x := [.b]) (v := List.replicate n .b)
        (p := 1) (q := 1) (by simp [exInterGRL])
    exact Relation.ReflTransGen.head h1 (exInterGRL_q1_steps_b t n)

private lemma exInterGLL_q1_steps_b (t : List Alpha2) :
    ∀ n, exInterGLL.Steps ⟨List.replicate n .b, 1, t⟩ ⟨[], 1, t⟩
  | 0 => .refl
  | n + 1 => by
    have h1 : exInterGLL.Step ⟨List.replicate n .b ++ [.b], 1, t⟩ ⟨List.replicate n .b, 1, t⟩ :=
      exInterGLL.step_head (v := List.replicate n .b) (x := [.b]) (t := t) (p := 1) (q := 1)
        (by simp [exInterGLL])
    rw [List.replicate_succ']
    exact Relation.ReflTransGen.head h1 (exInterGLL_q1_steps_b t n)

/-- **Section 3 Example (`main.tex:186`)**: `L_GRL(exInterGRL) = {b^m a b b^n | m, n ≥ 0}`. -/
theorem exInterGRL_language : exInterGRL.language = exInterLang := by
  ext w
  rw [GRLOWJFA.mem_language_iff]
  change (∃ qf ∈ ({1} : Set (Fin 2)), exInterGRL.Steps ⟨[], 0, w⟩ ⟨[], qf, []⟩) ↔
    ∃ m n : ℕ, w = List.replicate m .b ++ [.a, .b] ++ List.replicate n .b
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    have hq1_all_b : ∀ l r : List Alpha2,
        exInterGRL.Steps ⟨l, 1, r⟩ ⟨[], 1, []⟩ → ∀ d ∈ l ++ r, d = .b := by
      intro l r hs
      generalize hc₁ : (⟨l, 1, r⟩ : JumpConfig Alpha2 (Fin 2)) = d₁ at hs
      generalize hc₂ : (⟨[], 1, []⟩ : JumpConfig Alpha2 (Fin 2)) = d₂ at hs
      induction hs using Relation.ReflTransGen.head_induction_on generalizing l r with
      | refl =>
        have := hc₁.trans hc₂.symm
        simp only [JumpConfig.mk.injEq] at this
        rcases this with ⟨rfl, _, rfl⟩
        simp
      | @head d₁ d₂ hstep _ ih =>
        cases hstep with
        | @jump t u x v p q hr _ _ =>
          simp only [JumpConfig.mk.injEq] at hc₁
          rcases hc₁ with ⟨rfl, rfl, rfl⟩
          simp only [exInterGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
          rcases hr with ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · exact absurd h0 (by decide)
          · have hall := ih (l ++ u) v rfl
            intro d hd
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd hall ⊢
            rcases hd with ht | ((hu | rfl) | hv)
            · exact hall d (Or.inl (Or.inl ht))
            · exact hall d (Or.inl (Or.inr hu))
            · rfl
            · exact hall d (Or.inr hv)
        | @wrap x y p _ _ =>
          simp only [JumpConfig.mk.injEq] at hc₁
          rcases hc₁ with ⟨rfl, rfl, rfl⟩
          simpa using ih [] (l ++ r) rfl
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head d₁ d₂ hstep hrest =>
      generalize hc₁ : (⟨[], 0, w⟩ : JumpConfig Alpha2 (Fin 2)) = e₁ at hstep
      cases hstep with
      | @jump t u x v p q hr _ _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨rfl, rfl, hw⟩
        simp only [exInterGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
        · have hall := hq1_all_b u v (by simpa using hrest)
          have hu : u = List.replicate u.length .b :=
            List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ hall d (List.mem_append_left _ hd)⟩
          have hv : v = List.replicate v.length .b :=
            List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ hall d (List.mem_append_right _ hd)⟩
          exact ⟨u.length, v.length, by rw [hw, ← hu, ← hv]⟩
        · exact absurd h0 (by decide)
      | @wrap x y p hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.1.symm).elim
  · rintro ⟨m, n, rfl⟩
    have h1 : exInterGRL.Step
        ⟨[], 0, List.replicate m .b ++ [.a, .b] ++ List.replicate n .b⟩
        ⟨List.replicate m .b, 1, List.replicate n .b⟩ := by
      refine .jump (by simp [exInterGRL]) ?_ (noRightOverlap_ab _)
      rw [GRLOWJFA.noActiveSubword_iff]
      intro u hu ⟨s, t, hst⟩
      rw [GRLOWJFA.mem_activeWords] at hu
      rcases hu with ⟨q, hq⟩
      simp only [exInterGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      rcases hq with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩
      · have : Alpha2.a ∈ List.replicate m Alpha2.b := by rw [← hst]; simp
        simp at this
      · exact absurd h0 (by decide)
    have h2 := exInterGRL_q1_steps_b (List.replicate m .b) n
    have h3 : exInterGRL.Steps ⟨List.replicate m .b, 1, []⟩ ⟨[], 1, []⟩ := by
      cases m with
      | zero => exact .refl
      | succ m' =>
        have hw : exInterGRL.Step ⟨List.replicate (m' + 1) .b, 1, []⟩
            ⟨[], 1, List.replicate (m' + 1) .b⟩ := by
          simpa using GRLOWJFA.Step.wrap (A := exInterGRL) (x := List.replicate (m' + 1) .b)
            (y := []) (p := 1) (by simp) (exInterGRL.noActiveSubword_nil 1)
        exact Relation.ReflTransGen.head hw (exInterGRL_q1_steps_b [] (m' + 1))
    exact (Relation.ReflTransGen.head h1 h2).trans h3

/-- **Section 3 Example (`main.tex:186`)**: `L_GLL(exInterGLL) = {b^m a b b^n | m, n ≥ 0}`. -/
theorem exInterGLL_language : exInterGLL.language = exInterLang := by
  ext w
  rw [GLLOWJFA.mem_language_iff]
  change (∃ qf ∈ ({1} : Set (Fin 2)), exInterGLL.Steps ⟨w, 0, []⟩ ⟨[], qf, []⟩) ↔
    ∃ m n : ℕ, w = List.replicate m .b ++ [.a, .b] ++ List.replicate n .b
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    have hq1_all_b : ∀ l r : List Alpha2,
        exInterGLL.Steps ⟨l, 1, r⟩ ⟨[], 1, []⟩ → ∀ d ∈ l ++ r, d = .b := by
      intro l r hs
      generalize hc₁ : (⟨l, 1, r⟩ : JumpConfig Alpha2 (Fin 2)) = d₁ at hs
      generalize hc₂ : (⟨[], 1, []⟩ : JumpConfig Alpha2 (Fin 2)) = d₂ at hs
      induction hs using Relation.ReflTransGen.head_induction_on generalizing l r with
      | refl =>
        have := hc₁.trans hc₂.symm
        simp only [JumpConfig.mk.injEq] at this
        rcases this with ⟨rfl, _, rfl⟩
        simp
      | @head d₁ d₂ hstep _ ih =>
        cases hstep with
        | @jump v x u t p q hr _ _ =>
          simp only [JumpConfig.mk.injEq] at hc₁
          rcases hc₁ with ⟨rfl, rfl, rfl⟩
          simp only [exInterGLL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
          rcases hr with ⟨_, _, h0⟩ | ⟨rfl, rfl, _⟩
          · exact absurd h0 (by decide)
          · have hall := ih v (u ++ r) rfl
            intro d hd
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd hall ⊢
            rcases hd with ((hv | rfl) | hu) | ht
            · exact hall d (Or.inl hv)
            · rfl
            · exact hall d (Or.inr (Or.inl hu))
            · exact hall d (Or.inr (Or.inr ht))
        | @wrap y x p _ _ =>
          simp only [JumpConfig.mk.injEq] at hc₁
          rcases hc₁ with ⟨rfl, rfl, rfl⟩
          simpa using ih (l ++ r) [] rfl
    cases h using Relation.ReflTransGen.head_induction_on with
    | @head d₁ d₂ hstep hrest =>
      generalize hc₁ : (⟨w, 0, []⟩ : JumpConfig Alpha2 (Fin 2)) = e₁ at hstep
      cases hstep with
      | @jump v x u t p q hr _ _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        rcases hc₁ with ⟨hw, rfl, rfl⟩
        simp only [exInterGLL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, _⟩ | ⟨_, _, h0⟩
        · have hall := hq1_all_b v u (by simpa using hrest)
          have hv : v = List.replicate v.length .b :=
            List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ hall d (List.mem_append_left _ hd)⟩
          have hu : u = List.replicate u.length .b :=
            List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ hall d (List.mem_append_right _ hd)⟩
          exact ⟨v.length, u.length, by rw [hw, ← hv, ← hu]⟩
        · exact absurd h0 (by decide)
      | @wrap y x p hx _ =>
        simp only [JumpConfig.mk.injEq] at hc₁
        exact (hx hc₁.2.2.symm).elim
  · rintro ⟨m, n, rfl⟩
    have h1 : exInterGLL.Step
        ⟨List.replicate m .b ++ [.a, .b] ++ List.replicate n .b, 0, []⟩
        ⟨List.replicate m .b, 1, List.replicate n .b⟩ := by
      have h' : exInterGLL.Step
          ⟨List.replicate m .b ++ [.a, .b] ++ List.replicate n .b, 0, []⟩
          ⟨List.replicate m .b, 1, List.replicate n .b ++ []⟩ := by
        refine .jump (by simp [exInterGLL]) ?_ (noLeftOverlap_ab _)
        rw [GLLOWJFA.noActiveSubword_iff]
        intro u hu ⟨s, t, hst⟩
        rw [GLLOWJFA.mem_activeWords] at hu
        rcases hu with ⟨q, hq⟩
        simp only [exInterGLL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨_, rfl, _⟩ | ⟨_, _, h0⟩
        · have : Alpha2.a ∈ List.replicate n Alpha2.b := by rw [← hst]; simp
          simp at this
        · exact absurd h0 (by decide)
      simpa using h'
    have h2 := exInterGLL_q1_steps_b (List.replicate n .b) m
    have h3 : exInterGLL.Steps ⟨[], 1, List.replicate n .b⟩ ⟨[], 1, []⟩ := by
      cases n with
      | zero => exact .refl
      | succ n' =>
        have hw : exInterGLL.Step ⟨[], 1, List.replicate (n' + 1) .b⟩
            ⟨List.replicate (n' + 1) .b, 1, []⟩ := by
          simpa using GLLOWJFA.Step.wrap (A := exInterGLL) (y := [])
            (x := List.replicate (n' + 1) .b) (p := 1) (by simp) (exInterGLL.noActiveSubword_nil 1)
        exact Relation.ReflTransGen.head hw (exInterGLL_q1_steps_b [] (n' + 1))
    exact (Relation.ReflTransGen.head h1 h2).trans h3

/-- **Section 3 Remark (`main.tex:190-192`)**: `GRLOWJ ∩ GLLOWJ ≠ ∅`. -/
theorem grlowj_inter_gllowj_nonempty :
    ∃ L : Language Alpha2, IsGRLOWJ L ∧ IsGLLOWJ L :=
  ⟨exInterLang,
    isGRLOWJ_iff.mpr ⟨Fin 2, inferInstance, exInterGRL, exInterGRL_language⟩,
    isGLLOWJ_iff.mpr ⟨Fin 2, inferInstance, exInterGLL, exInterGLL_language⟩⟩

/-! ### Section 4 Example `nonrowj` (`main.tex:200-203`) -/

/-- The `GRLOWJFA` of Example `nonrowj` (`main.tex:200-203`), with states `{0, 1, 2, 3, 4}`,
start `0`, accept `{0, 1, 2, 4}`, and rules
`(0, a, 1), (1, b, 2), (2, a, 3), (3, b, 2), (0, aa, 4), (4, a, 4)`. -/
def nonrowjGRL : GRLOWJFA Alpha2 (Fin 5) where
  start := 0
  accept := {0, 1, 2, 4}
  rules := {(0, [.a], 1), (1, [.b], 2), (2, [.a], 3), (3, [.b], 2), (0, [.a, .a], 4), (4, [.a], 4)}
  rules_finite := Set.toFinite _
  nonempty_word := by
    intro p w q h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
      ⟨_, rfl, _⟩ <;> simp
  det := by
    intro p w q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
      ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma nonrowjGRL_step_del_single {p q : Fin 5} {sym : Alpha2}
    (hr : (p, [sym], q) ∈ nonrowjGRL.rules)
    (hact : ∀ w ∈ nonrowjGRL.activeWords p, sym ∈ w)
    (l r : List Alpha2) (hmem : sym ∈ l ++ r) :
    ∃ l' r', nonrowjGRL.Steps ⟨l, p, r⟩ ⟨l', q, r'⟩ ∧
      (l' ++ r').count .a + (if sym = .a then 1 else 0) = (l ++ r).count .a ∧
      (l' ++ r').count .b + (if sym = .b then 1 else 0) = (l ++ r).count .b ∧
      (l' ++ r').length + 1 = (l ++ r).length := by
  by_cases hmr : sym ∈ r
  · rcases exists_split_first sym r hmr with ⟨u, v, rfl, hua⟩
    have hno : nonrowjGRL.NoActiveSubword p u := by
      rw [GRLOWJFA.noActiveSubword_iff]
      intro w hw ⟨s, t, hst⟩
      exact hua (by rw [← hst]; exact List.mem_append_left _ (List.mem_append_right _ (hact w hw)))
    have hs : nonrowjGRL.Step ⟨l, p, u ++ [sym] ++ v⟩ ⟨l ++ u, q, v⟩ :=
      .jump hr hno (noRightOverlap_singleton u sym)
    refine ⟨l ++ u, v, Relation.ReflTransGen.single (by simpa using hs), ?_, ?_, ?_⟩
    · cases sym with
      | a => simp [List.count_append]; omega
      | b => simp [List.count_append]
    · cases sym with
      | a => simp [List.count_append]
      | b => simp [List.count_append]; omega
    · simp only [List.length_append, List.length_cons]; omega
  · have hml : sym ∈ l := by
      rcases List.mem_append.mp hmem with hl | hr'
      · exact hl
      · exact (hmr hr').elim
    have hlne : l ≠ [] := List.ne_nil_of_mem hml
    have hnor : nonrowjGRL.NoActiveSubword p r := by
      rw [GRLOWJFA.noActiveSubword_iff]
      intro w hw ⟨s, t, hst⟩
      exact hmr (by rw [← hst]; exact List.mem_append_left _ (List.mem_append_right _ (hact w hw)))
    have hw : nonrowjGRL.Step ⟨l, p, r⟩ ⟨[], p, l ++ r⟩ := .wrap hlne hnor
    rcases exists_split_first sym (l ++ r) hmem with ⟨u, v, huv, hua⟩
    have hnou : nonrowjGRL.NoActiveSubword p u := by
      rw [GRLOWJFA.noActiveSubword_iff]
      intro w hw' ⟨s, t, hst⟩
      exact hua (by rw [← hst]; exact List.mem_append_left _ (List.mem_append_right _ (hact w hw')))
    have hs : nonrowjGRL.Step ⟨[], p, l ++ r⟩ ⟨u, q, v⟩ := by
      rw [huv]
      simpa using GRLOWJFA.Step.jump (A := nonrowjGRL) (t := []) hr hnou
        (noRightOverlap_singleton u sym)
    refine ⟨u, v, Relation.ReflTransGen.head hw (Relation.ReflTransGen.single hs), ?_, ?_, ?_⟩
    · have hca := congr_arg (List.count Alpha2.a) huv
      cases sym <;> (simp [List.count_append] at hca ⊢; omega)
    · have hcb := congr_arg (List.count Alpha2.b) huv
      cases sym <;> (simp [List.count_append] at hcb ⊢; omega)
    · have hln := congr_arg List.length huv
      simp only [List.length_append, List.length_cons] at hln ⊢; omega

private lemma nonrowjGRL_q2_accept :
    ∀ n (l r : List Alpha2), (l ++ r).length = n → (l ++ r).count .a = (l ++ r).count .b →
      nonrowjGRL.Steps ⟨l, 2, r⟩ ⟨[], 2, []⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l r hlen hcnt
    cases hlr : l ++ r with
    | nil =>
      rcases List.append_eq_nil_iff.mp hlr with ⟨rfl, rfl⟩
      exact .refl
    | cons d ds =>
      have ha_pos : 0 < (l ++ r).count .a := by
        rw [hlr] at hcnt ⊢
        cases d with
        | a => simp
        | b =>
          have hb : 0 < (Alpha2.b :: ds).count .b := by simp
          omega
      have hact2 : ∀ w ∈ nonrowjGRL.activeWords 2, Alpha2.a ∈ w := by
        intro w hw
        rw [GRLOWJFA.mem_activeWords] at hw
        rcases hw with ⟨q, hq⟩
        simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      rcases nonrowjGRL_step_del_single (p := 2) (q := 3) (sym := .a) (by simp [nonrowjGRL]) hact2
        l r (List.count_pos_iff.mp ha_pos) with ⟨l₁, r₁, hs1, hca1, hcb1, hlen1⟩
      have hb_pos : 0 < (l₁ ++ r₁).count .b := by
        simp only [↓reduceIte] at hca1 hcb1
        have : (Alpha2.a = Alpha2.b) ↔ False := by decide
        simp only [this, ↓reduceIte, add_zero] at hcb1
        omega
      have hact3 : ∀ w ∈ nonrowjGRL.activeWords 3, Alpha2.b ∈ w := by
        intro w hw
        rw [GRLOWJFA.mem_activeWords] at hw
        rcases hw with ⟨q, hq⟩
        simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      rcases nonrowjGRL_step_del_single (p := 3) (q := 2) (sym := .b) (by simp [nonrowjGRL]) hact3
        l₁ r₁ (List.count_pos_iff.mp hb_pos) with ⟨l₂, r₂, hs2, hca2, hcb2, hlen2⟩
      have hlen' : (l₂ ++ r₂).length < n := by omega
      have hcnt' : (l₂ ++ r₂).count .a = (l₂ ++ r₂).count .b := by
        have hne1 : Alpha2.a ≠ Alpha2.b := by decide
        have hne2 : Alpha2.b ≠ Alpha2.a := by decide
        simp only [↓reduceIte, hne1, hne2, add_zero] at hca1 hcb1 hca2 hcb2
        omega
      exact (hs1.trans hs2).trans (ih _ hlen' l₂ r₂ rfl hcnt')

/-- **Section 4 Example `nonrowj` (`main.tex:200-203`)**:
`L_GRL(nonrowjGRL) = {w ∈ {a, b}* | |w|_a = |w|_b ∨ |w|_b = 0}`. -/
theorem nonrowjGRL_language : nonrowjGRL.language = nonrowjLang := by
  ext w
  rw [GRLOWJFA.mem_language_iff, mem_nonrowjLang_iff]
  constructor
  · rintro ⟨qf, hqf, hsteps⟩
    suffices ∀ c₁ c₂, nonrowjGRL.Steps c₁ c₂ → c₂.left = [] → c₂.right = [] →
        c₂.state ∈ nonrowjGRL.accept →
        (c₁.state = 0 → (c₁.left ++ c₁.right).count .a = (c₁.left ++ c₁.right).count .b ∨
          (c₁.left ++ c₁.right).count .b = 0) ∧
        (c₁.state = 1 → (c₁.left ++ c₁.right).count .a + 1 = (c₁.left ++ c₁.right).count .b ∨
          (c₁.left ++ c₁.right) = []) ∧
        (c₁.state = 2 → (c₁.left ++ c₁.right).count .a = (c₁.left ++ c₁.right).count .b) ∧
        (c₁.state = 3 → (c₁.left ++ c₁.right).count .a + 1 = (c₁.left ++ c₁.right).count .b) ∧
        (c₁.state = 4 → (c₁.left ++ c₁.right).count .b = 0) by
      simpa using (this ⟨[], 0, w⟩ ⟨[], qf, []⟩ hsteps rfl rfl hqf).1 rfl
    intro c₁ c₂ hs hl hr hacc
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [hl, hr]
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr rfl, fun _ ↦ rfl, fun h3 ↦ ?_, fun _ ↦ rfl⟩
      simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff] at hacc
      rw [h3] at hacc
      exfalso
      rcases hacc with h | h | h | h <;> exact absurd h (by decide)
    | @head d₁ d₂ hstep _ ih =>
      have ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih
      cases hstep with
      | @jump t u x v p q hr' _ _ =>
        simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr'
        rcases hr' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h, fun h ↦ by simp at h,
            fun h ↦ by simp at h, fun h ↦ by simp at h⟩
          rcases ih1 rfl with h | h
          · left; simp [List.count_append] at h ⊢; omega
          · right
            have h0 : (t ++ u ++ v).count .b = 0 := by rw [h]; rfl
            simp [List.count_append] at h0 ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_, fun h ↦ by simp at h,
            fun h ↦ by simp at h, fun h ↦ by simp at h⟩
          left
          have h := ih2 rfl
          simp [List.count_append] at h ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ ↦ ?_,
            fun h ↦ by simp at h, fun h ↦ by simp at h⟩
          have h := ih3 rfl
          simp [List.count_append] at h ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h,
            fun h ↦ by simp at h, fun _ ↦ ?_, fun h ↦ by simp at h⟩
          have h := ih2 rfl
          simp [List.count_append] at h ⊢; omega
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h, fun h ↦ by simp at h,
            fun h ↦ by simp at h, fun h ↦ by simp at h⟩
          right
          have h := ih4 rfl
          simp [List.count_append] at h ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h,
            fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ ↦ ?_⟩
          have h := ih4 rfl
          simp [List.count_append] at h ⊢; omega
      | @wrap x y p _ _ =>
        exact ⟨fun hp ↦ by simpa using ih0 hp, fun hp ↦ by simpa using ih1 hp,
          fun hp ↦ by simpa using ih2 hp, fun hp ↦ by simpa using ih3 hp,
          fun hp ↦ by simpa using ih4 hp⟩
  · intro hw
    rcases hw with hcnt | hb0
    · cases w with
      | nil => exact ⟨0, by simp [nonrowjGRL], .refl⟩
      | cons d ds =>
        have ha_pos : 0 < (d :: ds).count .a := by
          cases d with
          | a => simp
          | b =>
            have hb : 0 < (Alpha2.b :: ds).count .b := by simp
            omega
        have hact0 : ∀ u ∈ nonrowjGRL.activeWords 0, Alpha2.a ∈ u := by
          intro u hu
          rw [GRLOWJFA.mem_activeWords] at hu
          rcases hu with ⟨q, hq⟩
          simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rcases hq with ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩
          · simp
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · simp
          · exact absurd h (by decide)
        rcases nonrowjGRL_step_del_single (p := 0) (q := 1) (sym := .a) (by simp [nonrowjGRL]) hact0
          [] (d :: ds) (List.count_pos_iff.mp ha_pos) with ⟨l₁, r₁, hs1, hca1, hcb1, _⟩
        have hb_pos : 0 < (l₁ ++ r₁).count .b := by
          have hne1 : Alpha2.a ≠ Alpha2.b := by decide
          simp only [↓reduceIte, hne1, add_zero, List.nil_append] at hca1 hcb1
          omega
        have hact1 : ∀ u ∈ nonrowjGRL.activeWords 1, Alpha2.b ∈ u := by
          intro u hu
          rw [GRLOWJFA.mem_activeWords] at hu
          rcases hu with ⟨q, hq⟩
          simp only [nonrowjGRL, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rcases hq with ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact absurd h (by decide)
          · simp
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        rcases nonrowjGRL_step_del_single (p := 1) (q := 2) (sym := .b) (by simp [nonrowjGRL]) hact1
          l₁ r₁ (List.count_pos_iff.mp hb_pos) with ⟨l₂, r₂, hs2, hca2, hcb2, _⟩
        have hcnt2 : (l₂ ++ r₂).count .a = (l₂ ++ r₂).count .b := by
          have hne1 : Alpha2.a ≠ Alpha2.b := by decide
          have hne2 : Alpha2.b ≠ Alpha2.a := by decide
          simp only [↓reduceIte, hne1, hne2, add_zero, List.nil_append] at hca1 hcb1 hca2 hcb2
          omega
        exact ⟨2, by simp [nonrowjGRL],
          (hs1.trans hs2).trans (nonrowjGRL_q2_accept _ l₂ r₂ rfl hcnt2)⟩
    · have hw_rep : w = List.replicate w.length .a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ by
          cases d with
          | a => rfl
          | b => exact (List.count_eq_zero.mp hb0 hd).elim⟩
      rw [hw_rep]
      match w.length with
      | 0 => exact ⟨0, by simp [nonrowjGRL], .refl⟩
      | 1 =>
        refine ⟨1, by simp [nonrowjGRL], Relation.ReflTransGen.single ?_⟩
        simpa [nonrowjGRL] using nonrowjGRL.step_head (t := []) (x := [.a]) (v := []) (p := 0)
          (q := 1) (by simp [nonrowjGRL])
      | n + 2 =>
        have h1 : nonrowjGRL.Step ⟨[], 0, List.replicate (n + 2) .a⟩
            ⟨[], 4, List.replicate n .a⟩ := by
          simpa [List.replicate_succ] using nonrowjGRL.step_head (t := []) (x := [.a, .a])
            (v := List.replicate n .a) (p := 0) (q := 4) (by simp [nonrowjGRL])
        have hrest : ∀ k, nonrowjGRL.Steps ⟨[], 4, List.replicate k .a⟩ ⟨[], 4, []⟩ := by
          intro k
          induction k with
          | zero => exact .refl
          | succ k ihk =>
            have hs : nonrowjGRL.Step ⟨[], 4, List.replicate (k + 1) .a⟩
                ⟨[], 4, List.replicate k .a⟩ := by
              simpa [List.replicate_succ] using nonrowjGRL.step_head (t := []) (x := [.a])
                (v := List.replicate k .a) (p := 4) (q := 4) (by simp [nonrowjGRL])
            exact Relation.ReflTransGen.head hs ihk
        exact ⟨4, by simp [nonrowjGRL], Relation.ReflTransGen.head h1 (hrest n)⟩

theorem isGRLOWJ_nonrowjLang : IsGRLOWJ nonrowjLang :=
  isGRLOWJ_iff.mpr ⟨Fin 5, inferInstance, nonrowjGRL, nonrowjGRL_language⟩

/-! ### `ROWJFA` Witness for `equalABC` (Section 6) -/

/-- A 3-state `ROWJFA` accepting `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`. -/
def equalABCROWJ : ROWJFA Alpha3 (Fin 3) where
  start := 0
  accept := {0}
  rules := {(0, .a, 1), (1, .b, 2), (2, .c, 0)}
  det := by
    intro p sym q₁ q₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, _, rfl⟩ | ⟨h1, _, rfl⟩ | ⟨h1, _, rfl⟩ <;>
    first | rfl | exact absurd h1 (by decide)

/-- `equalABCROWJ` accepts `equalABC = {w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}`. -/
theorem equalABCROWJ_language : equalABCROWJ.language = equalABC := by
  ext w
  rw [ROWJFA.mem_language_iff, mem_equalABC_iff]
  change (∃ qf ∈ ({0} : Set (Fin 3)), equalABCROWJ.Steps (0, w) (qf, [])) ↔
    w.count .a = w.count .b ∧ w.count .b = w.count .c
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    suffices ∀ c₁ c₂, equalABCROWJ.Steps c₁ c₂ → c₂ = (0, []) →
        (c₁.1 = 0 → c₁.2.count .a = c₁.2.count .b ∧ c₁.2.count .b = c₁.2.count .c) ∧
        (c₁.1 = 1 → c₁.2.count .a + 1 = c₁.2.count .b ∧ c₁.2.count .b = c₁.2.count .c) ∧
        (c₁.1 = 2 → c₁.2.count .a = c₁.2.count .b ∧ c₁.2.count .b + 1 = c₁.2.count .c) by
      exact (this (0, w) (0, []) h rfl).1 rfl
    intro c₁ c₂ hs hc₂
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      subst hc₂
      exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
    | @head d₁ d₂ hstep _ ih =>
      have ⟨ih0, ih1, ih2⟩ := ih
      cases hstep with
      | @jump p q sym x y hr _ =>
        simp only [equalABCROWJ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
          have ⟨h1, h2⟩ := ih1 rfl
          simp [List.count_append] at h1 h2 ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_, fun h ↦ by simp at h⟩
          have ⟨h1, h2⟩ := ih2 rfl
          simp [List.count_append] at h1 h2 ⊢; omega
        · refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ ↦ ?_⟩
          have ⟨h1, h2⟩ := ih0 rfl
          simp [List.count_append] at h1 h2 ⊢; omega
  · rintro ⟨hab, hbc⟩
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      cases w with
      | nil => exact .refl
      | cons d ds =>
        have ha_pos : 0 < (d :: ds).count .a := by
          cases d with
          | a => simp
          | b =>
            have hb : 0 < (Alpha3.b :: ds).count .b := by simp
            omega
          | c =>
            have hc : 0 < (Alpha3.c :: ds).count .c := by simp
            omega
        rcases exists_split_first .a (d :: ds) (List.count_pos_iff.mp ha_pos) with
          ⟨x₁, y₁, h₁, hx₁⟩
        have hs1 : equalABCROWJ.Step (0, d :: ds) (1, y₁ ++ x₁) := by
          rw [h₁]
          refine .jump (by simp [equalABCROWJ]) ?_
          intro sym hsym hact
          rw [ROWJFA.mem_activeAlphabet] at hact
          rcases hact with ⟨q, hq⟩
          simp only [equalABCROWJ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rcases hq with ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact hx₁ hsym
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        have hcnt1 : (y₁ ++ x₁).count .a + 1 = (y₁ ++ x₁).count .b ∧
            (y₁ ++ x₁).count .b = (y₁ ++ x₁).count .c := by
          rw [h₁] at hab hbc
          simp [List.count_append] at hab hbc ⊢
          omega
        have hb_pos : 0 < (y₁ ++ x₁).count .b := by omega
        rcases exists_split_first .b (y₁ ++ x₁) (List.count_pos_iff.mp hb_pos) with
          ⟨x₂, y₂, h₂, hx₂⟩
        have hs2 : equalABCROWJ.Step (1, y₁ ++ x₁) (2, y₂ ++ x₂) := by
          rw [h₂]
          refine .jump (by simp [equalABCROWJ]) ?_
          intro sym hsym hact
          rw [ROWJFA.mem_activeAlphabet] at hact
          rcases hact with ⟨q, hq⟩
          simp only [equalABCROWJ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rcases hq with ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩
          · exact absurd h (by decide)
          · exact hx₂ hsym
          · exact absurd h (by decide)
        have hcnt2 : (y₂ ++ x₂).count .a = (y₂ ++ x₂).count .b ∧
            (y₂ ++ x₂).count .b + 1 = (y₂ ++ x₂).count .c := by
          rw [h₂] at hcnt1
          simp [List.count_append] at hcnt1 ⊢
          omega
        have hc_pos : 0 < (y₂ ++ x₂).count .c := by omega
        rcases exists_split_first .c (y₂ ++ x₂) (List.count_pos_iff.mp hc_pos) with
          ⟨x₃, y₃, h₃, hx₃⟩
        have hs3 : equalABCROWJ.Step (2, y₂ ++ x₂) (0, y₃ ++ x₃) := by
          rw [h₃]
          refine .jump (by simp [equalABCROWJ]) ?_
          intro sym hsym hact
          rw [ROWJFA.mem_activeAlphabet] at hact
          rcases hact with ⟨q, hq⟩
          simp only [equalABCROWJ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
          rcases hq with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hx₃ hsym
        have hlen' : (y₃ ++ x₃).length < n := by
          have h1 := hs1.length_eq
          have h2 := hs2.length_eq
          have h3 := hs3.length_eq
          simp only at h1 h2 h3; omega
        have hcnt3 : (y₃ ++ x₃).count .a = (y₃ ++ x₃).count .b ∧
            (y₃ ++ x₃).count .b = (y₃ ++ x₃).count .c := by
          rw [h₃] at hcnt2
          simp [List.count_append] at hcnt2 ⊢
          omega
        exact Relation.ReflTransGen.head hs1
          (Relation.ReflTransGen.head hs2
            (Relation.ReflTransGen.head hs3 (ih _ hlen' (y₃ ++ x₃) hcnt3.1 hcnt3.2 rfl)))

theorem isROWJ_equalABC : IsROWJ equalABC :=
  isROWJ_iff.mpr ⟨Fin 3, inferInstance, equalABCROWJ, equalABCROWJ_language⟩

end Papers.arxiv_2106_02937
