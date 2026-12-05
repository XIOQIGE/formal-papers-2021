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

public import Papers.arxiv_2106_03852.Examples

/-!
# Comparisons with Jumping and General Jumping Finite Automata (Notes 1 and 2)

This module formalizes the two comparative notes in Sections 2 and 3 of `arXiv:2106.03852`
comparing the automata of Example 1 and Example 2 (``) against Meduna and Zemek's
jumping finite automata (`JFA`) and general jumping finite automata (`GJFA`).

## Main definitions

- `JFA`: Jumping finite automaton (Meduna–Zemek 2012).
- `GJFA`: General jumping finite automaton (Meduna–Zemek 2012).
- `example1JFA`, `example1JFALang`: Example 1 automaton viewed as a `JFA` (Note 1).
- `example2GJFA`, `example2GJFALang`: Example 2 automaton viewed as a `GJFA` (Note 2).

## Main results

- `example1JFA_accepts`: Note 1 (`L_J(A) = {b^l a b^m c b^n} ∪ {b^l c b^m a b^n}`).
- `example2GJFA_accepts`: Note 2 (`L_{GJ}(A) = {c^l a c^m b c^n}`).
- `example2_five_models_pairwise_distinct`: Note 2 (all five models `GJFA`, `GRLOWJFA`,
  `GLLOWJFA`, `GRCOWJFA`, `GLCOWJFA` accept pairwise distinct languages on Example 2).
-/

public section

namespace Papers.arxiv_2106_03852

universe u v

/-! ### Jumping Finite Automata (`JFA`) and General Jumping Finite Automata (`GJFA`) -/

/-- A jumping finite automaton (`JFA`, Meduna–Zemek 2012) over alphabet `α` with state type `σ`. -/
@[ext]
structure JFA (α : Type u) (σ : Type v) where
  /-- Initial state `q₀`. -/
  start : σ
  /-- Set of accepting states `F`. -/
  accept : Set σ
  /-- Finite set of single-letter rules `R ⊆ Q × Σ × Q`. -/
  rules : Finset (LetterRule α σ)

namespace JFA

variable {α : Type u} {σ : Type v}

/-- One-step jumping relation on configurations `Σ* × Q × Σ*`: from `(u, p, v)` with
`u ++ v = x ++ [a] ++ z` and `(p, a, q) ∈ R`, the automaton jumps to `(x, q, z)`. -/
inductive Step (A : JFA α σ) : (List α × σ × List α) → (List α × σ × List α) → Prop
  | jump {p q : σ} {a : α} {u v x z : List α} :
      ⟨p, a, q⟩ ∈ A.rules → u ++ v = x ++ [a] ++ z → Step A (u, p, v) (x, q, z)

/-- Reflexive-transitive closure of `JFA.Step`. -/
def StepStar (A : JFA α σ) : (List α × σ × List α) → (List α × σ × List α) → Prop :=
  Relation.ReflTransGen A.Step

/-- The language accepted by a `JFA` `A`. -/
def accepts (A : JFA α σ) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, [])}

/-- Membership characterization for `JFA.accepts`. -/
theorem mem_accepts_iff (A : JFA α σ) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, []) :=
  Iff.rfl

end JFA

/-- A general jumping finite automaton (`GJFA`, Meduna–Zemek 2012) over alphabet `α` with state
type `σ`. -/
@[ext]
structure GJFA (α : Type u) (σ : Type v) where
  /-- Initial state `q₀`. -/
  start : σ
  /-- Set of accepting states `F`. -/
  accept : Set σ
  /-- Finite set of subword rules `R ⊆ Q × Σ* × Q`. -/
  rules : Finset (JumpingRule α σ)

namespace GJFA

variable {α : Type u} {σ : Type v}

/-- One-step general jumping relation on configurations `Σ* × Q × Σ*`: from `(u, p, v)` with
`u ++ v = x ++ y ++ z` and `(p, y, q) ∈ R`, the automaton jumps to `(x, q, z)`. -/
inductive Step (A : GJFA α σ) : (List α × σ × List α) → (List α × σ × List α) → Prop
  | jump {p q : σ} {u v x y z : List α} :
      ⟨p, y, q⟩ ∈ A.rules → u ++ v = x ++ y ++ z → Step A (u, p, v) (x, q, z)

/-- Reflexive-transitive closure of `GJFA.Step`. -/
def StepStar (A : GJFA α σ) : (List α × σ × List α) → (List α × σ × List α) → Prop :=
  Relation.ReflTransGen A.Step

/-- The language accepted by a `GJFA` `A`. -/
def accepts (A : GJFA α σ) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, [])}

/-- Membership characterization for `GJFA.accepts`. -/
theorem mem_accepts_iff (A : GJFA α σ) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, []) :=
  Iff.rfl

end GJFA

/-! ### Note 1 (Section 2): Example 1 Viewed as a JFA -/

/-- The automaton of Example 1 considered as a `JFA` with rules `(q₀, a, q₁)`, `(q₁, b, q₁)`,
`(q₁, c, q₂)`. -/
def example1JFA : JFA TriSym Ex1State where
  start := .q0
  accept := {.q2}
  rules := {⟨.q0, .a, .q1⟩, ⟨.q1, .b, .q1⟩, ⟨.q1, .c, .q2⟩}

/-- The language `{b^l a b^m c b^n | l, m, n ≥ 0} ∪ {b^l c b^m a b^n | l, m, n ≥ 0}`. -/
def example1JFALang : Language TriSym :=
  {w | (∃ l m n, w = List.replicate l .b ++ [.a] ++ List.replicate m .b ++ [.c] ++
          List.replicate n .b) ∨
       (∃ l m n, w = List.replicate l .b ++ [.c] ++ List.replicate m .b ++ [.a] ++
          List.replicate n .b)}

/-- Membership characterization for `example1JFALang`. -/
theorem mem_example1JFALang_iff {w : List TriSym} :
    w ∈ example1JFALang ↔
      (∃ l m n, w = List.replicate l .b ++ [.a] ++ List.replicate m .b ++ [.c] ++
          List.replicate n .b) ∨
        (∃ l m n, w = List.replicate l .b ++ [.c] ++ List.replicate m .b ++ [.a] ++
          List.replicate n .b) :=
  Iff.rfl

private lemma list_of_count_c_one_no_a (w : List TriSym) (ha : w.count .a = 0)
    (hc : w.count .c = 1) :
    ∃ l n, w = List.replicate l .b ++ [.c] ++ List.replicate n .b := by
  induction w with
  | nil => simp at hc
  | cons d ds ih =>
    cases d with
    | a => simp at ha
    | b =>
      have hab : (TriSym.b == TriSym.a) = false := rfl
      have hbc : (TriSym.b == TriSym.c) = false := rfl
      simp only [List.count_cons, hab, hbc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha hc
      obtain ⟨l, n, rfl⟩ := ih ha hc
      exact ⟨l + 1, n, by simp [List.replicate_succ, List.append_assoc]⟩
    | c =>
      have hca : (TriSym.c == TriSym.a) = false := rfl
      simp only [List.count_cons, hca, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at ha hc
      have hds_c : ds.count .c = 0 := by omega
      have hds_b : ∀ x ∈ ds, x = .b := by
        intro x hx
        cases x with
        | a => exact absurd (List.count_pos_iff.mpr hx) (by omega)
        | b => rfl
        | c => exact absurd (List.count_pos_iff.mpr hx) (by omega)
      have hrep : ds = List.replicate ds.length .b := List.eq_replicate_iff.mpr ⟨rfl, hds_b⟩
      exact ⟨0, ds.length, by rw [← hrep]; rfl⟩

private lemma list_of_count_a_one_c_one (w : List TriSym) (ha : w.count .a = 1)
    (hc : w.count .c = 1) : w ∈ example1JFALang := by
  induction w with
  | nil => simp at ha
  | cons d ds ih =>
    cases d with
    | a =>
      have hac : (TriSym.a == TriSym.c) = false := rfl
      simp only [List.count_cons, beq_self_eq_true, hac, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at ha hc
      obtain ⟨m, n, rfl⟩ := list_of_count_c_one_no_a ds (by omega) hc
      exact Or.inl ⟨0, m, n, by simp [List.append_assoc]⟩
    | b =>
      have hba : (TriSym.b == TriSym.a) = false := rfl
      have hbc : (TriSym.b == TriSym.c) = false := rfl
      simp only [List.count_cons, hba, hbc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ha hc
      rcases ih ha hc with ⟨l, m, n, rfl⟩ | ⟨l, m, n, rfl⟩
      · exact Or.inl ⟨l + 1, m, n, by simp [List.replicate_succ, List.append_assoc]⟩
      · exact Or.inr ⟨l + 1, m, n, by simp [List.replicate_succ, List.append_assoc]⟩
    | c =>
      have hca : (TriSym.c == TriSym.a) = false := rfl
      simp only [List.count_cons, hca, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at ha hc
      have hds_c : ds.count .c = 0 := by omega
      have hds_a : ds.count .a = 1 := ha
      have hswap : ∀ u : List TriSym, u.count .c = 0 → u.count .a = 1 →
          ∃ m n, u = List.replicate m .b ++ [.a] ++ List.replicate n .b := by
        intro u
        induction u with
        | nil => intro _ h1; simp at h1
        | cons e es ihu =>
          intro h0 h1
          cases e with
          | a =>
            have hac' : (TriSym.a == TriSym.c) = false := rfl
            simp only [List.count_cons, hac', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero] at h0 h1
            have hes_a : es.count .a = 0 := by omega
            have hes_b : ∀ x ∈ es, x = .b := by
              intro x hx
              cases x with
              | a => exact absurd (List.count_pos_iff.mpr hx) (by omega)
              | b => rfl
              | c => exact absurd (List.count_pos_iff.mpr hx) (by omega)
            have hrep : es = List.replicate es.length .b := List.eq_replicate_iff.mpr ⟨rfl, hes_b⟩
            exact ⟨0, es.length, by rw [← hrep]; rfl⟩
          | b =>
            have hba' : (TriSym.b == TriSym.a) = false := rfl
            have hbc' : (TriSym.b == TriSym.c) = false := rfl
            simp only [List.count_cons, hba', hbc', Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero] at h0 h1
            obtain ⟨m, n, rfl⟩ := ihu h0 h1
            exact ⟨m + 1, n, by simp [List.replicate_succ, List.append_assoc]⟩
          | c => simp at h0
      obtain ⟨m, n, rfl⟩ := hswap ds hds_c hds_a
      exact Or.inr ⟨0, m, n, by simp [List.append_assoc]⟩

private lemma ex1JFA_q1_accepts :
    ∀ k (u v : List TriSym) l n, l + n = k →
      u ++ v = List.replicate l .b ++ [.c] ++ List.replicate n .b →
      example1JFA.StepStar (u, .q1, v) ([], .q2, [])
  | 0, u, v, l, n, hk, huv => by
    have hl : l = 0 := by omega
    have hn : n = 0 := by omega
    subst hl; subst hn
    exact Relation.ReflTransGen.single
      (JFA.Step.jump (a := .c) (by simp [example1JFA]) (by simpa using huv))
  | k + 1, u, v, l, n, hk, huv => by
    cases l with
    | succ l' =>
      have hst : example1JFA.Step (u, .q1, v)
          ([], .q1, List.replicate l' .b ++ [.c] ++ List.replicate n .b) :=
        JFA.Step.jump (a := .b) (by simp [example1JFA]) (by
          rw [huv, List.replicate_succ]
          simp [List.append_assoc])
      exact Relation.ReflTransGen.head hst
        (ex1JFA_q1_accepts k [] _ l' n (by omega) rfl)
    | zero =>
      cases n with
      | zero => omega
      | succ n' =>
        have hst : example1JFA.Step (u, .q1, v)
            ([.c], .q1, List.replicate n' .b) :=
          JFA.Step.jump (a := .b) (by simp [example1JFA]) (by
            rw [huv, List.replicate_succ]
            simp)
        exact Relation.ReflTransGen.head hst
          (ex1JFA_q1_accepts k [.c] _ 0 n' (by omega) rfl)

/-- **Note 1 (Section 2)**: The automaton of Example 1, considered as a jumping finite automaton
(`JFA`), accepts `{b^l a b^m c b^n | l, m, n ≥ 0} ∪ {b^l c b^m a b^n | l, m, n ≥ 0}`. -/
theorem example1JFA_accepts : example1JFA.accepts = example1JFALang := by
  have hac : (TriSym.a == TriSym.c) = false := rfl
  have hba : (TriSym.b == TriSym.a) = false := rfl
  have hbc : (TriSym.b == TriSym.c) = false := rfl
  have hsound : ∀ c₁ c₂, example1JFA.StepStar c₁ c₂ → c₂ = ([], .q2, []) →
      match c₁.2.1 with
      | .q0 => (c₁.1 ++ c₁.2.2).count .a = 1 ∧ (c₁.1 ++ c₁.2.2).count .c = 1
      | .q1 => (c₁.1 ++ c₁.2.2).count .a = 0 ∧ (c₁.1 ++ c₁.2.2).count .c = 1
      | .q2 => c₁.1 ++ c₁.2.2 = [] := by
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => intro hEq; subst hEq; rfl
    | @head c₁ c₂ hst _ ih =>
      intro hEq
      have hih := ih hEq
      cases hst with
      | @jump p q ch u v x z hr hsplit =>
        dsimp only at hih ⊢
        simp only [example1JFA, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [hsplit]
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, hac,
            Bool.false_eq_true, ↓reduceIte]
          simp only [List.count_append] at hih
          omega
        · rw [hsplit]
          simp only [List.count_append, List.count_singleton, hba, hbc,
            Bool.false_eq_true, ↓reduceIte]
          simp only [List.count_append] at hih
          omega
        · rw [hsplit]
          have hxz : x ++ z = [] := hih
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxz
          simp
  ext w
  rw [JFA.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have hq2 : qf = .q2 := by simpa [example1JFA] using hqf
    subst hq2
    obtain ⟨ha, hc⟩ := hsound _ _ hs rfl
    simp only [List.nil_append] at ha hc
    exact list_of_count_a_one_c_one w ha hc
  · intro hw
    refine ⟨.q2, by simp [example1JFA], ?_⟩
    rcases hw with ⟨l, m, n, rfl⟩ | ⟨l, m, n, rfl⟩
    · have h1 : example1JFA.Step
          ([], .q0, List.replicate l .b ++ [.a] ++ List.replicate m .b ++
            [.c] ++ List.replicate n .b)
          (List.replicate l .b, .q1, List.replicate m .b ++ [.c] ++ List.replicate n .b) :=
        JFA.Step.jump (a := .a) (by simp [example1JFA]) (by simp [List.append_assoc])
      exact Relation.ReflTransGen.head h1
        (ex1JFA_q1_accepts (l + m + n) _ _ (l + m) n rfl (by
          simp only [List.replicate_add, List.append_assoc]))
    · have h1 : example1JFA.Step
          ([], .q0, List.replicate l .b ++ [.c] ++ List.replicate m .b ++
            [.a] ++ List.replicate n .b)
          (List.replicate l .b ++ [.c] ++ List.replicate m .b, .q1, List.replicate n .b) :=
        JFA.Step.jump (a := .a) (by simp [example1JFA]) (by simp [List.append_assoc])
      exact Relation.ReflTransGen.head h1
        (ex1JFA_q1_accepts (l + (m + n)) _ _ l (m + n) rfl (by
          simp only [List.replicate_add, List.append_assoc]))

/-! ### Note 2 (Section 3): Example 2 Viewed as a GJFA and Distinctness of Five Models -/

/-- The automaton of Example 2 (``) considered as a `GJFA` with rules `(q₀, c, q₀)`,
`(q₀, ab, q₁)`. -/
def example2GJFA : GJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := {⟨.q0, [.c], .q0⟩, ⟨.q0, [.a, .b], .q1⟩}

/-- The language `{c^l a c^m b c^n | l, m, n ≥ 0}` of Note 2. -/
def example2GJFALang : Language TriSym :=
  {w | ∃ l m n, w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++
    List.replicate n .c}

/-- Membership characterization for `example2GJFALang`. -/
theorem mem_example2GJFALang_iff {w : List TriSym} :
    w ∈ example2GJFALang ↔
      ∃ l m n, w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++
        List.replicate n .c :=
  Iff.rfl

private lemma list_of_filter_ne_c_eq_b (w : List TriSym)
    (h : w.filter (· != TriSym.c) = [.b]) :
    ∃ m n, w = List.replicate m .c ++ [.b] ++ List.replicate n .c := by
  induction w with
  | nil => simp at h
  | cons d ds ih =>
    cases d with
    | a => simp at h
    | c =>
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨m, n, rfl⟩ := ih h
      exact ⟨m + 1, n, by simp [List.replicate_succ, List.append_assoc]⟩
    | b =>
      have hbc : (TriSym.b != TriSym.c) = true := rfl
      simp only [List.filter_cons, hbc, ↓reduceIte, List.cons.injEq, true_and] at h
      have hds_c : ∀ x ∈ ds, x = .c := by
        intro x hx
        by_contra hne
        have hmem : x ∈ ds.filter (· != TriSym.c) :=
          List.mem_filter.mpr ⟨hx, by simp [hne]⟩
        rw [h] at hmem
        cases hmem
      have hrep : ds = List.replicate ds.length .c := List.eq_replicate_iff.mpr ⟨rfl, hds_c⟩
      exact ⟨0, ds.length, by rw [← hrep]; rfl⟩

private lemma list_of_filter_ne_c_eq_ab (w : List TriSym)
    (h : w.filter (· != TriSym.c) = [.a, .b]) : w ∈ example2GJFALang := by
  induction w with
  | nil => simp at h
  | cons d ds ih =>
    cases d with
    | b => simp at h
    | c =>
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨l, m, n, rfl⟩ := ih h
      exact ⟨l + 1, m, n, by simp [List.replicate_succ, List.append_assoc]⟩
    | a =>
      have hac : (TriSym.a != TriSym.c) = true := rfl
      simp only [List.filter_cons, hac, ↓reduceIte, List.cons.injEq, true_and] at h
      obtain ⟨m, n, rfl⟩ := list_of_filter_ne_c_eq_b ds h
      exact ⟨0, m, n, by simp [List.append_assoc]⟩

private lemma ex2GJFA_q0_accepts :
    ∀ k (u v : List TriSym) l m n, l + m + n = k →
      u ++ v = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c →
      example2GJFA.StepStar (u, .q0, v) ([], .q1, [])
  | 0, u, v, l, m, n, hk, huv => by
    have hl : l = 0 := by omega
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hl; subst hm; subst hn
    exact Relation.ReflTransGen.single
      (GJFA.Step.jump (y := [.a, .b]) (by simp [example2GJFA]) (by simpa using huv))
  | k + 1, u, v, l, m, n, hk, huv => by
    cases l with
    | succ l' =>
      have hst : example2GJFA.Step (u, .q0, v)
          ([], .q0, List.replicate l' .c ++ [.a] ++ List.replicate m .c ++
            [.b] ++ List.replicate n .c) :=
        GJFA.Step.jump (y := [.c]) (by simp [example2GJFA]) (by
          rw [huv, List.replicate_succ]; simp [List.append_assoc])
      exact Relation.ReflTransGen.head hst
        (ex2GJFA_q0_accepts k [] _ l' m n (by omega) rfl)
    | zero =>
      cases m with
      | succ m' =>
        have hst : example2GJFA.Step (u, .q0, v)
            ([.a], .q0, List.replicate m' .c ++ [.b] ++ List.replicate n .c) :=
          GJFA.Step.jump (y := [.c]) (by simp [example2GJFA]) (by
            rw [huv, List.replicate_succ]; simp [List.append_assoc])
        exact Relation.ReflTransGen.head hst
          (ex2GJFA_q0_accepts k [.a] _ 0 m' n (by omega) rfl)
      | zero =>
        cases n with
        | zero => omega
        | succ n' =>
          have hst : example2GJFA.Step (u, .q0, v)
              ([.a, .b], .q0, List.replicate n' .c) :=
            GJFA.Step.jump (y := [.c]) (by simp [example2GJFA]) (by
              rw [huv, List.replicate_succ]; simp)
          exact Relation.ReflTransGen.head hst
            (ex2GJFA_q0_accepts k [.a, .b] _ 0 0 n' (by omega) (by simp))

/-- **Note 2 (Section 3, part 1)**: The automaton of Example 2 (``), considered as a
general jumping finite automaton (`GJFA`), accepts `{c^l a c^m b c^n | l, m, n ≥ 0}`. -/
theorem example2GJFA_accepts : example2GJFA.accepts = example2GJFALang := by
  have hsound : ∀ c₁ c₂, example2GJFA.StepStar c₁ c₂ → c₂ = ([], .q1, []) →
      match c₁.2.1 with
      | .q0 => (c₁.1 ++ c₁.2.2).filter (· != TriSym.c) = [.a, .b]
      | .q1 => c₁.1 ++ c₁.2.2 = [] := by
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => intro hEq; subst hEq; rfl
    | @head c₁ c₂ hst _ ih =>
      intro hEq
      have hih := ih hEq
      cases hst with
      | @jump p q u v x y z hr hsplit =>
        dsimp only at hih ⊢
        simp only [example2GJFA, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [hsplit]
          simpa [List.filter_append] using hih
        · rw [hsplit]
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hih
          decide
  ext w
  rw [GJFA.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have hq1 : qf = .q1 := by simpa [example2GJFA] using hqf
    subst hq1
    have hf := hsound _ _ hs rfl
    simp only [List.nil_append] at hf
    exact list_of_filter_ne_c_eq_ab w hf
  · rintro ⟨l, m, n, rfl⟩
    refine ⟨.q1, by simp [example2GJFA], ?_⟩
    exact ex2GJFA_q0_accepts (l + m + n) [] _ l m n rfl rfl

private lemma abc_mem_gjfa : [TriSym.a, .b, .c] ∈ example2GJFALang := ⟨0, 0, 1, rfl⟩
private lemma cab_mem_gjfa : [TriSym.c, .a, .b] ∈ example2GJFALang := ⟨1, 0, 0, rfl⟩

private lemma bca_not_mem_gjfa : [TriSym.b, .c, .a] ∉ example2GJFALang := by
  rintro ⟨l, m, n, h⟩
  cases l with
  | zero => simp at h
  | succ _ => simp [List.replicate_succ] at h

private lemma abc_not_mem_grl : [TriSym.a, .b, .c] ∉ example2GRLLang := by
  rw [mem_example2GRLLang_iff]
  rintro (⟨l, h⟩ | ⟨l, m, n, hm, h⟩)
  · have hlast := congrArg (fun z => z.reverse.head?) h
    simp [List.reverse_append] at hlast
  · cases l with
    | succ _ => simp [List.replicate_succ] at h
    | zero =>
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [List.replicate_succ] at h

private lemma bca_not_mem_grl : [TriSym.b, .c, .a] ∉ example2GRLLang := by
  rw [mem_example2GRLLang_iff]
  rintro (⟨l, h⟩ | ⟨l, m, n, _, h⟩)
  · cases l with
    | zero => simp at h
    | succ _ => simp [List.replicate_succ] at h
  · cases l with
    | zero => simp at h
    | succ _ => simp [List.replicate_succ] at h

private lemma abc_mem_gll : [TriSym.a, .b, .c] ∈ example2GLLLang :=
  mem_example2GLLLang_iff.mpr (Or.inl ⟨1, rfl⟩)

private lemma cab_not_mem_gll : [TriSym.c, .a, .b] ∉ example2GLLLang := by
  rw [mem_example2GLLLang_iff]
  rintro (⟨n, h⟩ | ⟨l, m, n, hm, h⟩)
  · simp at h
  · cases l with
    | zero => simp at h
    | succ l' =>
      cases l' with
      | succ _ => simp [List.replicate_succ] at h
      | zero =>
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp [List.replicate_succ] at h

private lemma bca_not_mem_gll : [TriSym.b, .c, .a] ∉ example2GLLLang := by
  rw [mem_example2GLLLang_iff]
  rintro (⟨n, h⟩ | ⟨l, m, n, _, h⟩)
  · simp at h
  · cases l with
    | zero => simp at h
    | succ _ => simp [List.replicate_succ] at h

private lemma abc_not_mem_grc : [TriSym.a, .b, .c] ∉ example3GRCLang := by
  rw [mem_example3GRCLang_iff]
  rintro (⟨l, h⟩ | ⟨l, m, n, hm, _, h⟩ | ⟨l, m, _, h⟩)
  · have hlast := congrArg (fun z => z.reverse.head?) h
    simp [List.reverse_append] at hlast
  · cases l with
    | succ _ => simp [List.replicate_succ] at h
    | zero =>
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [List.replicate_succ] at h
  · cases l with
    | zero => simp at h
    | succ _ => simp [List.replicate_succ] at h

private lemma bca_mem_grc : [TriSym.b, .c, .a] ∈ example3GRCLang :=
  mem_example3GRCLang_iff.mpr (Or.inr (Or.inr ⟨0, 1, by omega, rfl⟩))

private lemma abc_mem_glc : [TriSym.a, .b, .c] ∈ example3GLCLang :=
  mem_example3GLCLang_iff.mpr (Or.inl ⟨1, rfl⟩)

private lemma bca_mem_glc : [TriSym.b, .c, .a] ∈ example3GLCLang :=
  mem_example3GLCLang_iff.mpr (Or.inr (Or.inr ⟨1, 0, by omega, rfl⟩))

/-- **Note 2 (Section 3, part 2)**: On the automaton of Example 2 (``), all five
models `GJFA`, `GRLOWJFA`, `GLLOWJFA`, `GRCOWJFA`, and `GLCOWJFA` accept pairwise distinct
languages. -/
theorem example2_five_models_pairwise_distinct :
    example2GJFA.accepts ≠ example2GRLOWJFA.accepts ∧
    example2GJFA.accepts ≠ example2GLLOWJFA.accepts ∧
    example2GJFA.accepts ≠ example3GRCOWJFA.accepts ∧
    example2GJFA.accepts ≠ example3GLCOWJFA.accepts ∧
    example2GRLOWJFA.accepts ≠ example2GLLOWJFA.accepts ∧
    example2GRLOWJFA.accepts ≠ example3GRCOWJFA.accepts ∧
    example2GRLOWJFA.accepts ≠ example3GLCOWJFA.accepts ∧
    example2GLLOWJFA.accepts ≠ example3GRCOWJFA.accepts ∧
    example2GLLOWJFA.accepts ≠ example3GLCOWJFA.accepts ∧
    example3GRCOWJFA.accepts ≠ example3GLCOWJFA.accepts := by
  rw [example2GJFA_accepts, example2GRLOWJFA_accepts, example2GLLOWJFA_accepts,
    example3GRCOWJFA_accepts, example3GLCOWJFA_accepts]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact abc_not_mem_grl (h ▸ abc_mem_gjfa)
  · intro h; exact cab_not_mem_gll (h ▸ cab_mem_gjfa)
  · intro h; exact bca_not_mem_gjfa (h.symm ▸ bca_mem_grc)
  · intro h; exact bca_not_mem_gjfa (h.symm ▸ bca_mem_glc)
  · intro h; exact abc_not_mem_grl (h.symm ▸ abc_mem_gll)
  · intro h; exact bca_not_mem_grl (h.symm ▸ bca_mem_grc)
  · intro h; exact bca_not_mem_grl (h.symm ▸ bca_mem_glc)
  · intro h; exact bca_not_mem_gll (h.symm ▸ bca_mem_grc)
  · intro h; exact bca_not_mem_gll (h.symm ▸ bca_mem_glc)
  · intro h; exact abc_not_mem_grc (h.symm ▸ abc_mem_glc)

end Papers.arxiv_2106_03852
