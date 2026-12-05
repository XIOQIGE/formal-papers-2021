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

public import Papers.arxiv_2106_03852.AlphabetTransfer

/-!
# Illustrative Examples from Sections 2 and 3

This module formalizes Examples 1, 2 (``), 3, the unlabelled common-language example
in Section 3, and the Note proving `GRCOWJ ∩ GLCOWJ ∩ GRLOWJ ∩ GLLOWJ ≠ ∅` from
`arXiv:2106.03852`.

## Main results

- `example1ROWJFA_accepts`: Example 1 (`L_R(A) = {a b^m c} ∪ {b^l c a b^n}`).
- `example2GRLOWJFA_accepts` and `example2GLLOWJFA_accepts`: Example 2 (``).
- `example3GRCOWJFA_accepts` and `example3GLCOWJFA_accepts`: Example 3.
- `commonGRCOWJFA_accepts`, `commonGLCOWJFA_accepts`, `commonGRLOWJFA_accepts`,
  `commonGLLOWJFA_accepts`: common-language automaton accepting `c* a b c*`.
- `cStarABCStar_mem_all_four` and `GRCOWJ_inter_GLCOWJ_inter_GRLOWJ_inter_GLLOWJ_nonempty`:
  Note in Section 3.
-/

public section

namespace Papers.arxiv_2106_03852

universe u

private lemma singleton_infix_iff_ex {α : Type*} {a : α} {u : List α} : [a] <:+: u ↔ a ∈ u := by
  constructor
  · rintro ⟨s, t, rfl⟩; simp
  · intro h; obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩

private lemma reflTransGen_invariant {α : Type*} {r : α → α → Prop} {P : α → Prop} {t : α}
    (hbase : P t) (hstep : ∀ {a b}, r a b → P b → P a) {a : α}
    (hs : Relation.ReflTransGen r a t) : P a := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact hbase
  | @head _ _ hst _ ih => exact hstep hst ih

/-- Swapping `a` and `b` while fixing `c` on `TriSym`. -/
def swapAB : TriSym ↪ TriSym where
  toFun
    | .a => .b
    | .b => .a
    | .c => .c
  inj' x y h := by cases x <;> cases y <;> simp_all

private lemma swapAB_a : swapAB .a = .b := rfl
private lemma swapAB_b : swapAB .b = .a := rfl
private lemma swapAB_c : swapAB .c = .c := rfl

private lemma swapAB_map_replicate_c (k : ℕ) :
    (List.replicate k TriSym.c).map swapAB = List.replicate k TriSym.c := by
  rw [List.map_replicate, swapAB_c]

private lemma replicate_c_eq_of_forall {w : List TriSym} (h : ∀ x ∈ w, x = .c) :
    w = List.replicate w.length .c :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

private lemma replicate_b_eq_of_forall {w : List TriSym} (h : ∀ x ∈ w, x = .b) :
    w = List.replicate w.length .b :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-! ### Example 1 (Section 2): ROWJFA Accepting `{a b^m c} ∪ {b^l c a b^n}` -/

/-- States for Example 1. -/
inductive Ex1State
  /-- Initial state `q₀`. -/
  | q0
  /-- State `q₁`. -/
  | q1
  /-- Accepting state `q₂`. -/
  | q2
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Ex1State`. -/
instance : Fintype Ex1State where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

/-- The `ROWJFA` of Example 1 with rules `(q₀, a, q₁)`, `(q₁, b, q₁)`, `(q₁, c, q₂)`. -/
def example1ROWJFA : ROWJFA TriSym Ex1State where
  start := .q0
  accept := {.q2}
  rules := {⟨.q0, .a, .q1⟩, ⟨.q1, .b, .q1⟩, ⟨.q1, .c, .q2⟩}
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, LetterRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- Language of Example 1: `{a b^m c | m ≥ 0} ∪ {b^l c a b^n | l, n ≥ 0}`. -/
def example1Lang : Language TriSym :=
  {w | (∃ m, w = [.a] ++ List.replicate m .b ++ [.c]) ∨
       (∃ l n, w = List.replicate l .b ++ [.c, .a] ++ List.replicate n .b)}

/-- Membership characterization for `example1Lang`. -/
theorem mem_example1Lang_iff {w : List TriSym} :
    w ∈ example1Lang ↔
      (∃ m, w = [.a] ++ List.replicate m .b ++ [.c]) ∨
        (∃ l n, w = List.replicate l .b ++ [.c, .a] ++ List.replicate n .b) :=
  Iff.rfl

/-- **Example 1**: `L_R(example1ROWJFA) = {a b^m c | m ≥ 0} ∪ {b^l c a b^n | l, n ≥ 0}`. -/
theorem example1ROWJFA_accepts : example1ROWJFA.accepts = example1Lang := by
  have hq1_char : ∀ w : List TriSym,
      example1ROWJFA.StepStar (.q1, w) (.q2, []) ↔ ∃ k, w = List.replicate k .b ++ [.c] := by
    intro w
    constructor
    · intro hstar
      let P : Ex1State × List TriSym → Prop := fun c₁ =>
        match c₁.1 with
        | .q2 => c₁.2 = []
        | .q1 => ∃ k, c₁.2 = List.replicate k .b ++ [.c]
        | .q0 => True
      refine reflTransGen_invariant (P := P) rfl (fun {a b} hst hih => ?_) hstar
      cases hst with
      | @jump p q s u v hr hskip =>
        dsimp only [P] at hih ⊢
        simp only [example1ROWJFA, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · trivial
        · obtain ⟨k, hvu⟩ := hih
          have hu_no_bc : ∀ x ∈ u, x = .a := by
            intro x hx
            cases x with
            | a => rfl
            | b =>
              exact absurd ((example1ROWJFA.mem_activeLetters_iff).mpr
                ⟨.q1, by simp [example1ROWJFA]⟩) (hskip .b hx)
            | c =>
              exact absurd ((example1ROWJFA.mem_activeLetters_iff).mpr
                ⟨.q2, by simp [example1ROWJFA]⟩) (hskip .c hx)
          have hu_nil : u = [] := by
            cases u with
            | nil => rfl
            | cons x xs =>
              have hxa : x = .a := hu_no_bc x List.mem_cons_self
              have hamem : TriSym.a ∈ v ++ (x :: xs) := by rw [hxa]; simp
              rw [hvu] at hamem
              simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hamem
              rcases hamem with ⟨_, h⟩ | h <;> cases h
          subst hu_nil
          simp only [List.append_nil] at hvu
          exact ⟨k + 1, by simp [List.replicate_succ, hvu]⟩
        · have hvu_nil : v ++ u = [] := hih
          have hv : v = [] := (List.append_eq_nil_iff.mp hvu_nil).1
          have hu : u = [] := (List.append_eq_nil_iff.mp hvu_nil).2
          subst hv; subst hu
          exact ⟨0, by simp⟩
    · rintro ⟨k, rfl⟩
      induction k with
      | zero =>
        refine Relation.ReflTransGen.single ?_
        simpa only [List.replicate_zero, List.nil_append, List.append_nil] using
          ROWJFA.Step.jump (A := example1ROWJFA) (p := .q1) (q := .q2) (a := .c)
            (x := []) (y := []) (by simp [example1ROWJFA]) (by simp)
      | succ k ih =>
        have hst : example1ROWJFA.Step (.q1, List.replicate (k + 1) .b ++ [.c])
            (.q1, List.replicate k .b ++ [.c]) := by
          rw [List.replicate_succ]
          simpa only [List.nil_append, List.singleton_append, List.cons_append,
            List.append_nil] using
            ROWJFA.Step.jump (A := example1ROWJFA) (p := .q1) (q := .q1) (a := .b)
              (x := []) (y := List.replicate k .b ++ [.c]) (by simp [example1ROWJFA]) (by simp)
        exact Relation.ReflTransGen.head hst ih
  ext w
  rw [ROWJFA.mem_accepts_iff]
  change (∃ qf ∈ ({Ex1State.q2} : Set Ex1State), example1ROWJFA.StepStar (.q0, w) (qf, [])) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hstar
    generalize hc : (Ex1State.q0, w) = c₀ at hstar
    cases hstar using Relation.ReflTransGen.head_induction_on with
    | refl => cases hc
    | @head _ c' hst hrest =>
      rw [← hc] at hst
      generalize hc1 : (Ex1State.q0, w) = c₁ at hst
      cases hst with
      | @jump p q s u v hr _ =>
        rcases Prod.mk.inj hc1 with ⟨rfl, rfl⟩
        simp only [example1ROWJFA, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
        obtain ⟨k, hvu⟩ := (hq1_char (v ++ u)).mp hrest
        cases hu_nil : u with
        | nil =>
          subst hu_nil
          simp only [List.append_nil] at hvu
          exact Or.inl ⟨k, by simp [hvu]⟩
        | cons x xs =>
          rw [hu_nil] at hvu
          have hvu_ne : v ++ (x :: xs) ≠ [] := by simp
          have hlast_eq : (v ++ (x :: xs)).getLast hvu_ne =
              (List.replicate k TriSym.b ++ [TriSym.c]).getLast (by simp) := by
            congr 1
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x xs),
            List.getLast_append_singleton] at hlast_eq
          have hux : x :: xs = (x :: xs).dropLast ++ [.c] := by
            rw [← hlast_eq]
            exact (List.dropLast_append_getLast (List.cons_ne_nil x xs)).symm
          have hpre : v ++ (x :: xs).dropLast = List.replicate k .b := by
            rw [hux, ← List.append_assoc] at hvu
            exact List.append_inj_left' hvu rfl
          have hv_all : ∀ z ∈ v, z = .b := fun z hz => by
            have hz' : z ∈ List.replicate k .b := by rw [← hpre]; exact List.mem_append_left _ hz
            exact (List.mem_replicate.mp hz').2
          have hu_all : ∀ z ∈ (x :: xs).dropLast, z = .b := fun z hz => by
            have hz' : z ∈ List.replicate k .b := by rw [← hpre]; exact List.mem_append_right _ hz
            exact (List.mem_replicate.mp hz').2
          refine Or.inr ⟨(x :: xs).dropLast.length, v.length, ?_⟩
          rw [← replicate_b_eq_of_forall hu_all, ← replicate_b_eq_of_forall hv_all]
          conv_lhs => rw [hux]
          simp [List.append_assoc]
  · rintro (⟨m, rfl⟩ | ⟨l, n, rfl⟩)
    · have hst : example1ROWJFA.Step (.q0, [.a] ++ List.replicate m .b ++ [.c])
          (.q1, List.replicate m .b ++ [.c]) := by
        simpa only [List.nil_append, List.append_nil, List.append_assoc] using
          ROWJFA.Step.jump (A := example1ROWJFA) (p := .q0) (q := .q1) (a := .a)
            (x := []) (y := List.replicate m .b ++ [.c]) (by simp [example1ROWJFA]) (by simp)
      exact Relation.ReflTransGen.head hst ((hq1_char _).mpr ⟨m, rfl⟩)
    · have hst : example1ROWJFA.Step
          (.q0, (List.replicate l .b ++ [.c]) ++ [.a] ++ List.replicate n .b)
          (.q1, List.replicate n .b ++ (List.replicate l .b ++ [.c])) := by
        apply ROWJFA.Step.jump (by simp [example1ROWJFA])
        intro x hx hact
        rw [ROWJFA.mem_activeLetters_iff] at hact
        obtain ⟨q', hr'⟩ := hact
        simp only [example1ROWJFA, Finset.mem_insert, Finset.mem_singleton,
          LetterRule.mk.injEq] at hr'
        rcases hr' with ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, h⟩ | h <;> cases h
      have hsrc : List.replicate l TriSym.b ++ [TriSym.c, TriSym.a] ++ List.replicate n TriSym.b =
          (List.replicate l TriSym.b ++ [TriSym.c]) ++ [TriSym.a] ++ List.replicate n TriSym.b := by
        simp [List.append_assoc]
      rw [hsrc]
      refine Relation.ReflTransGen.head hst ((hq1_char _).mpr ⟨n + l, ?_⟩)
      rw [List.replicate_add, List.append_assoc]

/-! ### Examples 2 (``) and 3 (Sections 2 and 3) -/

/-- Two-state set `{q₀, q₁}` shared by Examples 2, 3, and the common-language example. -/
inductive TwoState
  /-- State `q₀`. -/
  | q0
  /-- State `q₁`. -/
  | q1
  deriving DecidableEq, Repr

/-- `Fintype` instance for `TwoState`. -/
instance : Fintype TwoState where
  elems := {.q0, .q1}
  complete x := by cases x <;> simp

private def ex23RulesR : Finset (JumpingRule TriSym TwoState) :=
  {⟨.q0, [.c], .q0⟩, ⟨.q0, [.a, .b], .q1⟩}

private def ex23RulesL : Finset (JumpingRule TriSym TwoState) :=
  {⟨.q0, [.c], .q0⟩, ⟨.q1, [.a, .b], .q0⟩}

/-- The `GRLOWJFA` of Example 2 (``). -/
def example2GRLOWJFA : GRLOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := ex23RulesR
  nonempty_word r hr := by
    simp only [ex23RulesR, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [ex23RulesR, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The `GLLOWJFA` of Example 2 (``). -/
def example2GLLOWJFA : GLLOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := ex23RulesL
  nonempty_word r hr := by
    simp only [ex23RulesL, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [ex23RulesL, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The `GRCOWJFA` of Example 3. -/
def example3GRCOWJFA : GRCOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := ex23RulesR
  nonempty_word := example2GRLOWJFA.nonempty_word
  deterministic := example2GRLOWJFA.deterministic

/-- The `GLCOWJFA` of Example 3. -/
def example3GLCOWJFA : GLCOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := ex23RulesL
  nonempty_word := example2GLLOWJFA.nonempty_word
  deterministic := example2GLLOWJFA.deterministic

/-- Language `L_{GRL}` of Example 2 (``). -/
def example2GRLLang : Language TriSym :=
  {w | (∃ l, w = List.replicate l .c ++ [.a, .b]) ∨
       (∃ l m n, 1 ≤ m ∧
         w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c)}

/-- Membership characterization for `example2GRLLang`. -/
theorem mem_example2GRLLang_iff {w : List TriSym} :
    w ∈ example2GRLLang ↔
      (∃ l, w = List.replicate l .c ++ [.a, .b]) ∨
        (∃ l m n, 1 ≤ m ∧
          w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) :=
  Iff.rfl

/-- Language `L_{GLL}` of Example 2 (``). -/
def example2GLLLang : Language TriSym :=
  {w | (∃ n, w = [.a, .b] ++ List.replicate n .c) ∨
       (∃ l m n, 1 ≤ m ∧
         w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c)}

/-- Membership characterization for `example2GLLLang`. -/
theorem mem_example2GLLLang_iff {w : List TriSym} :
    w ∈ example2GLLLang ↔
      (∃ n, w = [.a, .b] ++ List.replicate n .c) ∨
        (∃ l m n, 1 ≤ m ∧
          w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) :=
  Iff.rfl

/-- Language `L_{GRC}` of Example 3. -/
def example3GRCLang : Language TriSym :=
  {w | (∃ l, w = List.replicate l .c ++ [.a, .b]) ∨
       (∃ l m n, 1 ≤ m ∧ 1 ≤ n ∧
         w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) ∨
       (∃ l m, 1 ≤ m ∧ w = List.replicate l .c ++ [.b] ++ List.replicate m .c ++ [.a])}

/-- Membership characterization for `example3GRCLang`. -/
theorem mem_example3GRCLang_iff {w : List TriSym} :
    w ∈ example3GRCLang ↔
      (∃ l, w = List.replicate l .c ++ [.a, .b]) ∨
        (∃ l m n, 1 ≤ m ∧ 1 ≤ n ∧
          w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) ∨
        (∃ l m, 1 ≤ m ∧ w = List.replicate l .c ++ [.b] ++ List.replicate m .c ++ [.a]) :=
  Iff.rfl

/-- Language `L_{GLC}` of Example 3. -/
def example3GLCLang : Language TriSym :=
  {w | (∃ n, w = [.a, .b] ++ List.replicate n .c) ∨
       (∃ l m n, 1 ≤ l ∧ 1 ≤ m ∧
         w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) ∨
       (∃ m n, 1 ≤ m ∧ w = [.b] ++ List.replicate m .c ++ [.a] ++ List.replicate n .c)}

/-- Membership characterization for `example3GLCLang`. -/
theorem mem_example3GLCLang_iff {w : List TriSym} :
    w ∈ example3GLCLang ↔
      (∃ n, w = [.a, .b] ++ List.replicate n .c) ∨
        (∃ l m n, 1 ≤ l ∧ 1 ≤ m ∧
          w = List.replicate l .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate n .c) ∨
        (∃ m n, 1 ≤ m ∧ w = [.b] ++ List.replicate m .c ++ [.a] ++ List.replicate n .c) :=
  Iff.rfl

private lemma rightNearest_ex2_c {u : List TriSym} (hno_c : TriSym.c ∉ u)
    (hno_ab : ¬ [TriSym.a, TriSym.b] <:+: u) :
    RightNearest (example2GRLOWJFA.activeWords .q0) u [.c] := by
  rw [rightNearest_singleton_iff]
  intro w' hw' hinf
  rw [GRLOWJFA.mem_activeWords_iff] at hw'
  obtain ⟨_, hr'⟩ := hw'
  simp only [example2GRLOWJFA, ex23RulesR, Finset.mem_insert, Finset.mem_singleton,
    JumpingRule.mk.injEq] at hr'
  rcases hr' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hno_c (singleton_infix_iff_ex.mp hinf)
  · exact hno_ab hinf

private lemma rightNearest_ex3_c {u : List TriSym} (hno_c : TriSym.c ∉ u)
    (hno_ab : ¬ [TriSym.a, TriSym.b] <:+: u) :
    RightNearest (example3GRCOWJFA.activeWords .q0) u [.c] := by
  rw [rightNearest_singleton_iff]
  intro w' hw' hinf
  rw [GRCOWJFA.mem_activeWords_iff] at hw'
  obtain ⟨_, hr'⟩ := hw'
  simp only [example3GRCOWJFA, ex23RulesR, Finset.mem_insert, Finset.mem_singleton,
    JumpingRule.mk.injEq] at hr'
  rcases hr' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hno_c (singleton_infix_iff_ex.mp hinf)
  · exact hno_ab hinf

private lemma ex2_delete_c_star (l : List TriSym) (k : ℕ) (r : List TriSym) :
    example2GRLOWJFA.StepStar (l, .q0, List.replicate k .c ++ r) (l, .q0, r) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have hst := GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q0)
      (t := l) (u := []) (x := [.c]) (v := List.replicate k .c ++ r)
      (by simp [example2GRLOWJFA, ex23RulesR])
      (rightNearest_nil (fun _ hw => example2GRLOWJFA.ne_nil_of_mem_activeWords hw) [.c])
    simp only [List.nil_append, List.append_nil, List.singleton_append] at hst
    exact Relation.ReflTransGen.head hst ih

private lemma ex3_delete_c_star (k : ℕ) (r : List TriSym) :
    example3GRCOWJFA.StepStar (.q0, List.replicate k .c ++ r) (.q0, r) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have hst := example3GRCOWJFA.step_prepend (p := .q0) (q := .q0) (x := [.c])
      (y := List.replicate k .c ++ r) (by simp [example3GRCOWJFA, ex23RulesR])
    simp only [List.singleton_append] at hst
    exact Relation.ReflTransGen.head hst ih

private lemma not_ab_infix_singleton (x : TriSym) : ¬ [TriSym.a, TriSym.b] <:+: [x] := by
  rintro ⟨s, t, h⟩
  have := congrArg List.length h
  simp at this
  omega

private lemma ex2_cons_c_mem {w : List TriSym} (h : w ∈ example2GRLLang) :
    .c :: w ∈ example2GRLLang := by
  rcases h with ⟨l, rfl⟩ | ⟨l, m, n, hm, rfl⟩
  · exact Or.inl ⟨l + 1, by simp [List.replicate_succ]⟩
  · exact Or.inr ⟨l + 1, m, n, hm, by simp [List.replicate_succ]⟩

/-- **Example 2 (``, GRLOWJFA)**: `L_{GRL}(example2GRLOWJFA) = example2GRLLang`. -/
theorem example2GRLOWJFA_accepts : example2GRLOWJFA.accepts = example2GRLLang := by
  ext w
  rw [GRLOWJFA.mem_accepts_iff]
  change (∃ qf ∈ ({TwoState.q1} : Set TwoState),
    example2GRLOWJFA.StepStar ([], .q0, w) ([], qf, [])) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hstar
    let P : List TriSym × TwoState × List TriSym → Prop := fun c₁ =>
      match c₁.2.1 with
      | .q1 => c₁.1 = [] ∧ c₁.2.2 = []
      | .q0 => TriSym.c ∉ c₁.1 →
          (c₁.1 = [] ∧ c₁.2.2 ∈ example2GRLLang) ∨
          (c₁.1 = [.a] ∧ ∃ m n, c₁.2.2 = List.replicate m .c ++ [.b] ++ List.replicate n .c) ∨
          (c₁.1 = [.a, .b] ∧ ∃ n, c₁.2.2 = List.replicate n .c)
    have hinv : P ([], .q0, w) := by
      refine reflTransGen_invariant (P := P) (t := ([], .q1, [])) ⟨rfl, rfl⟩
        (fun {a b} hst hih => ?_) hstar
      cases hst with
      | @delete p q t u x v hr hnear =>
          dsimp only [P] at hih ⊢
          simp only [example2GRLOWJFA, ex23RulesR, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · intro hct
            have hcu : TriSym.c ∉ u := fun hmem =>
              (rightNearest_iff.mp hnear).1 [.c]
                ((example2GRLOWJFA.mem_activeWords_iff).mpr
                  ⟨.q0, by simp [example2GRLOWJFA, ex23RulesR]⟩)
                (singleton_infix_iff_ex.mpr hmem)
            have hab_u : ¬ [TriSym.a, TriSym.b] <:+: u := fun hinf =>
              (rightNearest_iff.mp hnear).1 [.a, .b]
                ((example2GRLOWJFA.mem_activeWords_iff).mpr
                  ⟨.q1, by simp [example2GRLOWJFA, ex23RulesR]⟩) hinf
            have hctu : TriSym.c ∉ t ++ u := by simp [hct, hcu]
            rcases hih hctu with ⟨htu, hv⟩ | ⟨htu, m, n, rfl⟩ | ⟨htu, n, rfl⟩
            · have ht : t = [] := (List.append_eq_nil_iff.mp htu).1
              have hu : u = [] := (List.append_eq_nil_iff.mp htu).2
              subst ht; subst hu
              exact Or.inl ⟨rfl, by simpa using ex2_cons_c_mem hv⟩
            · cases t with
              | nil =>
                simp only [List.nil_append] at htu
                subst htu
                refine Or.inl ⟨rfl, Or.inr ⟨0, m + 1, n, by omega, ?_⟩⟩
                simp [List.replicate_succ, List.append_assoc]
              | cons y ys =>
                simp only [List.cons_append, List.cons.injEq] at htu
                rcases htu with ⟨rfl, hysu⟩
                have hys : ys = [] := (List.append_eq_nil_iff.mp hysu).1
                have hu : u = [] := (List.append_eq_nil_iff.mp hysu).2
                subst hys; subst hu
                exact Or.inr (Or.inl ⟨rfl, m + 1, n, by simp [List.replicate_succ]⟩)
            · cases t with
              | nil =>
                simp only [List.nil_append] at htu
                exact absurd (htu ▸ List.infix_refl _) hab_u
              | cons y ys =>
                simp only [List.cons_append, List.cons.injEq] at htu
                rcases htu with ⟨rfl, hysu⟩
                cases ys with
                | nil =>
                  simp only [List.nil_append] at hysu
                  subst hysu
                  exact Or.inr (Or.inl ⟨rfl, 0, n + 1, by simp [List.replicate_succ]⟩)
                | cons z zs =>
                  simp only [List.cons_append, List.cons.injEq] at hysu
                  rcases hysu with ⟨rfl, hzsu⟩
                  have hzs : zs = [] := (List.append_eq_nil_iff.mp hzsu).1
                  have hu : u = [] := (List.append_eq_nil_iff.mp hzsu).2
                  subst hzs; subst hu
                  exact Or.inr (Or.inr ⟨rfl, n + 1, by simp [List.replicate_succ]⟩)
          · intro _
            rcases hih with ⟨htu, rfl⟩
            have ht : t = [] := (List.append_eq_nil_iff.mp htu).1
            have hu : u = [] := (List.append_eq_nil_iff.mp htu).2
            subst ht; subst hu
            exact Or.inl ⟨rfl, Or.inl ⟨0, rfl⟩⟩
      | @wrap p x y hx hno =>
          dsimp only [P] at hih ⊢
          cases p with
          | q1 =>
            rcases hih with ⟨_, hxy⟩
            exact absurd (List.append_eq_nil_iff.mp hxy).1 hx
          | q0 =>
            intro hcx
            have hcy : TriSym.c ∉ y := fun hmem =>
              hno [.c] ((example2GRLOWJFA.mem_activeWords_iff).mpr
                ⟨.q0, by simp [example2GRLOWJFA, ex23RulesR]⟩) (singleton_infix_iff_ex.mpr hmem)
            have hih0 := hih (by simp)
            rcases hih0 with ⟨_, hxy⟩ | ⟨habs, _⟩ | ⟨habs, _⟩ <;> try cases habs
            have hcxy : TriSym.c ∉ x ++ y := by simp [hcx, hcy]
            have hxy_ab : x ++ y = [.a, .b] := by
              rcases hxy with ⟨l, hEq⟩ | ⟨l, m, n, hm, hEq⟩
              · cases l with
                | zero => simpa using hEq
                | succ l' =>
                  exfalso; apply hcxy; rw [hEq]; simp [List.replicate_succ]
              · exfalso; apply hcxy; rw [hEq]
                obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                simp [List.replicate_succ]
            cases x with
            | nil => exact absurd rfl hx
            | cons d ds =>
              simp only [List.cons_append, List.cons.injEq] at hxy_ab
              rcases hxy_ab with ⟨rfl, hdsy⟩
              cases ds with
              | nil =>
                simp only [List.nil_append] at hdsy
                exact Or.inr (Or.inl ⟨rfl, 0, 0, by simp [hdsy]⟩)
              | cons e es =>
                simp only [List.cons_append, List.cons.injEq] at hdsy
                rcases hdsy with ⟨rfl, hesy⟩
                have hes : es = [] := (List.append_eq_nil_iff.mp hesy).1
                have hy : y = [] := (List.append_eq_nil_iff.mp hesy).2
                subst hes; subst hy
                exact Or.inr (Or.inr ⟨rfl, 0, rfl⟩)
    rcases hinv (by simp) with ⟨_, hw⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hw
    · cases h
    · cases h
  · rintro (⟨l, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · have h1 := ex2_delete_c_star [] l [.a, .b]
      have h2 := GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q1)
        (t := []) (u := []) (x := [.a, .b]) (v := [])
        (by simp [example2GRLOWJFA, ex23RulesR])
        (rightNearest_nil (fun _ hw => example2GRLOWJFA.ne_nil_of_mem_activeWords hw) [.a, .b])
      simp only [List.nil_append, List.append_nil] at h2
      exact h1.tail h2
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h1 : example2GRLOWJFA.StepStar ([], .q0,
          List.replicate l .c ++ [.a] ++ List.replicate (m' + 1) .c ++ [.b] ++ List.replicate n .c)
          ([], .q0, [.a] ++ [.c] ++ (List.replicate m' .c ++ [.b] ++ List.replicate n .c)) := by
        have hsrc : List.replicate l TriSym.c ++ [TriSym.a] ++ List.replicate (m' + 1) TriSym.c ++
            [TriSym.b] ++ List.replicate n TriSym.c =
            List.replicate l TriSym.c ++
              ([TriSym.a] ++ [TriSym.c] ++ (List.replicate m' TriSym.c ++ [TriSym.b] ++
                List.replicate n TriSym.c)) := by
          simp [List.replicate_succ, List.append_assoc]
        rw [hsrc]
        exact ex2_delete_c_star [] l _
      have h2 : example2GRLOWJFA.Step
          ([], .q0, [.a] ++ [.c] ++ (List.replicate m' .c ++ [.b] ++ List.replicate n .c))
          ([.a], .q0, List.replicate m' .c ++ [.b] ++ List.replicate n .c) := by
        simpa only [List.nil_append] using
          GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q0)
            (t := []) (u := [.a]) (x := [.c])
            (v := List.replicate m' .c ++ [.b] ++ List.replicate n .c)
            (by simp [example2GRLOWJFA, ex23RulesR])
            (rightNearest_ex2_c (by simp) (not_ab_infix_singleton .a))
      have h3 : example2GRLOWJFA.StepStar
          ([.a], .q0, List.replicate m' .c ++ [.b] ++ List.replicate n .c)
          ([.a], .q0, [.b] ++ List.replicate n .c) := by
        simpa only [List.append_assoc] using ex2_delete_c_star [.a] m' ([.b] ++ List.replicate n .c)
      have hfin : example2GRLOWJFA.StepStar ([.a], .q0, [.b] ++ List.replicate n .c)
          ([], .q1, []) := by
        cases n with
        | zero =>
          have hw : example2GRLOWJFA.Step ([.a], .q0, [.b]) ([], .q0, [.a, .b]) := by
            apply GRLOWJFA.Step.wrap (by simp)
            intro w' hw' hinf
            rw [GRLOWJFA.mem_activeWords_iff] at hw'
            obtain ⟨_, hr'⟩ := hw'
            simp only [example2GRLOWJFA, ex23RulesR, Finset.mem_insert, Finset.mem_singleton,
              JumpingRule.mk.injEq] at hr'
            rcases hr' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · simp [singleton_infix_iff_ex] at hinf
            · exact not_ab_infix_singleton .b hinf
          have hd := GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q1)
            (t := []) (u := []) (x := [.a, .b]) (v := [])
            (by simp [example2GRLOWJFA, ex23RulesR])
            (rightNearest_nil (fun _ hw => example2GRLOWJFA.ne_nil_of_mem_activeWords hw) [.a, .b])
          simp only [List.nil_append, List.append_nil] at hd
          simpa using Relation.ReflTransGen.head hw (Relation.ReflTransGen.single hd)
        | succ n' =>
          have h4 : example2GRLOWJFA.Step ([.a], .q0, [.b] ++ [.c] ++ List.replicate n' .c)
              ([.a, .b], .q0, List.replicate n' .c) := by
            simpa only [List.singleton_append] using
              GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q0)
                (t := [.a]) (u := [.b]) (x := [.c]) (v := List.replicate n' .c)
                (by simp [example2GRLOWJFA, ex23RulesR])
                (rightNearest_ex2_c (by simp) (not_ab_infix_singleton .b))
          have h5 : example2GRLOWJFA.StepStar ([.a, .b], .q0, List.replicate n' .c)
              ([.a, .b], .q0, []) := by
            simpa only [List.append_nil] using ex2_delete_c_star [.a, .b] n' []
          have h6 : example2GRLOWJFA.Step ([.a, .b], .q0, []) ([], .q0, [.a, .b]) := by
            simpa only [List.append_nil] using
              GRLOWJFA.Step.wrap (A := example2GRLOWJFA) (p := .q0) (x := [.a, .b]) (y := [])
                (by simp) (fun w' hw' ⟨s, t, hst⟩ => by
                  have hne := example2GRLOWJFA.ne_nil_of_mem_activeWords hw'
                  have := congrArg List.length hst
                  simp only [List.length_append, List.length_nil] at this
                  exact hne (List.eq_nil_of_length_eq_zero (by omega)))
          have h7 := GRLOWJFA.Step.delete (A := example2GRLOWJFA) (p := .q0) (q := .q1)
            (t := []) (u := []) (x := [.a, .b]) (v := [])
            (by simp [example2GRLOWJFA, ex23RulesR])
            (rightNearest_nil (fun _ hw => example2GRLOWJFA.ne_nil_of_mem_activeWords hw) [.a, .b])
          simp only [List.nil_append, List.append_nil] at h7
          have hsrc : [TriSym.b] ++ List.replicate (n' + 1) TriSym.c =
              [TriSym.b] ++ [TriSym.c] ++ List.replicate n' TriSym.c := by
            simp [List.replicate_succ]
          rw [hsrc]
          exact (Relation.ReflTransGen.head h4 h5).trans
            (Relation.ReflTransGen.head h6 (Relation.ReflTransGen.single h7))
      exact ((h1.tail h2).trans h3).trans hfin

/-- **Example 2 (``, GLLOWJFA)**: `L_{GLL}(example2GLLOWJFA) = example2GLLLang`. -/
theorem example2GLLOWJFA_accepts : example2GLLOWJFA.accepts = example2GLLLang := by
  have heq : example2GLLOWJFA = (example2GRLOWJFA.mapSym swapAB).reverse := by
    ext r
    · simp [example2GLLOWJFA, example2GRLOWJFA]
    · simp [example2GLLOWJFA, example2GRLOWJFA]
    · rcases r with ⟨p, x, q⟩
      rw [← List.reverse_reverse x, GRLOWJFA.mem_reverse_rules_iff, GRLOWJFA.mem_mapSym_rules_iff]
      simp only [example2GLLOWJFA, example2GRLOWJFA, ex23RulesL, ex23RulesR,
        Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq]
      constructor
      · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩)
        · exact ⟨[.c], by simpa [swapAB_c] using congrArg List.reverse hx.symm,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨[.a, .b], by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx.symm,
            Or.inr ⟨rfl, rfl, rfl⟩⟩
      · rintro ⟨x₀, hx₀, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · left; exact ⟨rfl, by simpa [swapAB_c] using congrArg List.reverse hx₀.symm, rfl⟩
        · right
          exact ⟨rfl, by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx₀.symm, rfl⟩
  rw [heq, GRLOWJFA.accepts_reverse, GRLOWJFA.accepts_mapSym, example2GRLOWJFA_accepts]
  ext w
  rw [Language.mem_reverse, mem_language_map_iff]
  constructor
  · rintro ⟨u, hu, hmap⟩
    have hw : w = (u.map swapAB).reverse := by rw [hmap, List.reverse_reverse]
    rcases hu with ⟨l, rfl⟩ | ⟨l, m, n, hm, rfl⟩
    · refine Or.inl ⟨l, ?_⟩
      rw [hw]
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c]
    · refine Or.inr ⟨n, m, l, hm, ?_⟩
      rw [hw]
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
  · rintro (⟨n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · refine ⟨List.replicate n .c ++ [.a, .b], Or.inl ⟨n, rfl⟩, ?_⟩
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c]
    · refine ⟨List.replicate n .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate l .c,
        Or.inr ⟨n, m, l, hm, rfl⟩, ?_⟩
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]

/-- **Example 3 (GRCOWJFA)**: `L_{GRC}(example3GRCOWJFA) = example3GRCLang`. -/
theorem example3GRCOWJFA_accepts : example3GRCOWJFA.accepts = example3GRCLang := by
  ext w
  rw [GRCOWJFA.mem_accepts_iff]
  change (∃ qf ∈ ({TwoState.q1} : Set TwoState),
    example3GRCOWJFA.StepStar (.q0, w) (qf, [])) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hstar
    let P : TwoState × List TriSym → Prop := fun c₁ =>
      match c₁.1 with
      | .q1 => c₁.2 = []
      | .q0 => c₁.2 ∈ example3GRCLang
    refine reflTransGen_invariant (P := P) rfl (fun {a b} hst hih => ?_) hstar
    cases hst with
    | @jump p q u x v hr hnear =>
          dsimp only [P] at hih ⊢
          simp only [example3GRCOWJFA, ex23RulesR, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hcu : TriSym.c ∉ u := fun hmem =>
              (rightNearest_iff.mp hnear).1 [.c]
                ((example3GRCOWJFA.mem_activeWords_iff).mpr
                  ⟨.q0, by simp [example3GRCOWJFA, ex23RulesR]⟩) (singleton_infix_iff_ex.mpr hmem)
            have hab_u : ¬ [TriSym.a, TriSym.b] <:+: u := fun hinf =>
              (rightNearest_iff.mp hnear).1 [.a, .b]
                ((example3GRCOWJFA.mem_activeWords_iff).mpr
                  ⟨.q1, by simp [example3GRCOWJFA, ex23RulesR]⟩) hinf
            rcases hih with ⟨l, hvu⟩ | ⟨l, m, n, hm, hn, hvu⟩ | ⟨l, m, hm, hvu⟩
            · cases hu_rev : u.reverse with
              | nil =>
                have hu : u = [] := List.reverse_eq_nil_iff.mp hu_rev
                subst hu
                simp only [List.append_nil] at hvu
                exact Or.inl ⟨l + 1, by simp [hvu, List.replicate_succ]⟩
              | cons d ds =>
                have hu_eq : u = ds.reverse ++ [d] := by
                  simpa using congrArg List.reverse hu_rev
                have hd : d = .b := by
                  have hlast := congrArg (fun z => z.reverse.head?) hvu
                  rw [hu_eq] at hlast
                  simpa [List.reverse_append] using hlast
                subst hd
                cases ds with
                | nil =>
                  have hu : u = [.b] := by simpa using hu_eq
                  subst hu
                  have hv : v = List.replicate l .c ++ [.a] := by
                    have h1 : v ++ [.b] = (List.replicate l .c ++ [.a]) ++ [.b] := by
                      simpa [List.append_assoc] using hvu
                    exact List.append_inj_left' h1 rfl
                  refine Or.inr (Or.inr ⟨0, l + 1, by omega, ?_⟩)
                  rw [hv]; simp [List.replicate_succ]
                | cons e es =>
                  have hu_eq2 : u = es.reverse ++ [e, .b] := by
                    simpa [List.append_assoc] using hu_eq
                  have he : e = .a := by
                    have h1 : (v ++ es.reverse ++ [e]) ++ [.b] =
                        (List.replicate l .c ++ [.a]) ++ [.b] := by
                      rw [hu_eq2] at hvu; simpa [List.append_assoc] using hvu
                    have h2 := List.append_inj_left' h1 rfl
                    have hlast := congrArg (fun z => z.reverse.head?) h2
                    simpa [List.reverse_append] using hlast
                  subst he
                  exact absurd ⟨es.reverse, [], by simpa using hu_eq2.symm⟩ hab_u
            · cases hu_rev : u.reverse with
              | nil =>
                have hu : u = [] := List.reverse_eq_nil_iff.mp hu_rev
                subst hu
                simp only [List.append_nil] at hvu
                exact Or.inr (Or.inl ⟨l + 1, m, n, hm, hn, by simp [hvu, List.replicate_succ]⟩)
              | cons d ds =>
                obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                have hu_eq : u = ds.reverse ++ [d] := by
                  simpa using congrArg List.reverse hu_rev
                have hd : d = .c := by
                  have hlast := congrArg (fun z => z.reverse.head?) hvu
                  rw [hu_eq, List.replicate_succ'] at hlast
                  simpa [List.reverse_append] using hlast
                exact absurd (by rw [hu_eq, hd]; simp) hcu
            · cases hu_rev : u.reverse with
              | nil =>
                have hu : u = [] := List.reverse_eq_nil_iff.mp hu_rev
                subst hu
                simp only [List.append_nil] at hvu
                exact Or.inr (Or.inr ⟨l + 1, m, hm, by simp [hvu, List.replicate_succ]⟩)
              | cons d ds =>
                have hu_eq : u = ds.reverse ++ [d] := by
                  simpa using congrArg List.reverse hu_rev
                have hd : d = .a := by
                  have hlast := congrArg (fun z => z.reverse.head?) hvu
                  rw [hu_eq] at hlast
                  simpa [List.reverse_append] using hlast
                subst hd
                cases ds with
                | nil =>
                  have hu : u = [.a] := by simpa using hu_eq
                  subst hu
                  have hv : v = List.replicate l .c ++ [.b] ++ List.replicate m .c := by
                    exact List.append_inj_left' hvu rfl
                  refine Or.inr (Or.inl ⟨0, l + 1, m, by omega, hm, ?_⟩)
                  rw [hv]; simp [List.replicate_succ, List.append_assoc]
                | cons e es =>
                  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                  have hu_eq2 : u = es.reverse ++ [e, .a] := by
                    simpa [List.append_assoc] using hu_eq
                  have he : e = .c := by
                    have h1 : (v ++ es.reverse ++ [e]) ++ [.a] =
                        (List.replicate l .c ++ [.b] ++ List.replicate m' .c ++ [.c]) ++ [.a] := by
                      rw [hu_eq2, List.replicate_succ'] at hvu
                      simpa [List.append_assoc] using hvu
                    have h2 := List.append_inj_left' h1 rfl
                    have hlast := congrArg (fun z => z.reverse.head?) h2
                    simpa [List.reverse_append] using hlast
                  exact absurd (by rw [hu_eq2, he]; simp) hcu
          · have hv : v = [] := (List.append_eq_nil_iff.mp hih).1
            have hu : u = [] := (List.append_eq_nil_iff.mp hih).2
            subst hv; subst hu
            exact Or.inl ⟨0, rfl⟩
  · rintro (⟨l, rfl⟩ | ⟨l, m, n, hm, hn, rfl⟩ | ⟨l, m, hm, rfl⟩)
    · have h1 := ex3_delete_c_star l [.a, .b]
      have h2 := example3GRCOWJFA.step_prepend (p := .q0) (q := .q1) (x := [.a, .b]) (y := [])
        (by simp [example3GRCOWJFA, ex23RulesR])
      simp only [List.append_nil] at h2
      exact h1.tail h2
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hsrc : List.replicate l TriSym.c ++ [TriSym.a] ++ List.replicate (m' + 1) TriSym.c ++
          [TriSym.b] ++ List.replicate (n' + 1) TriSym.c =
          List.replicate l TriSym.c ++
            ([TriSym.a] ++ [TriSym.c] ++
              (List.replicate m' TriSym.c ++ [TriSym.b] ++ List.replicate (n' + 1) TriSym.c)) := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hsrc]
      have h1 := ex3_delete_c_star l
        ([.a] ++ [.c] ++ (List.replicate m' .c ++ [.b] ++ List.replicate (n' + 1) .c))
      have h2 : example3GRCOWJFA.Step
          (.q0, [.a] ++ [.c] ++ (List.replicate m' .c ++ [.b] ++ List.replicate (n' + 1) .c))
          (.q0, List.replicate m' .c ++ ([.b] ++ [.c] ++ (List.replicate n' .c ++ [.a]))) := by
        have hdst : (List.replicate m' TriSym.c ++ [TriSym.b] ++
            List.replicate (n' + 1) TriSym.c) ++ [TriSym.a] =
            List.replicate m' TriSym.c ++ ([TriSym.b] ++ [TriSym.c] ++
              (List.replicate n' TriSym.c ++ [TriSym.a])) := by
          simp [List.replicate_succ, List.append_assoc]
        rw [← hdst]
        exact GRCOWJFA.Step.jump (A := example3GRCOWJFA) (p := .q0) (q := .q0) (u := [.a])
          (x := [.c]) (v := List.replicate m' .c ++ [.b] ++ List.replicate (n' + 1) .c)
          (by simp [example3GRCOWJFA, ex23RulesR])
          (rightNearest_ex3_c (by simp) (not_ab_infix_singleton .a))
      have h3 := ex3_delete_c_star m' ([.b] ++ [.c] ++ (List.replicate n' .c ++ [.a]))
      have h4 : example3GRCOWJFA.Step
          (.q0, [.b] ++ [.c] ++ (List.replicate n' .c ++ [.a]))
          (.q0, List.replicate n' .c ++ [.a, .b]) := by
        have hdst : (List.replicate n' TriSym.c ++ [TriSym.a]) ++ [TriSym.b] =
            List.replicate n' TriSym.c ++ [TriSym.a, TriSym.b] := by
          simp [List.append_assoc]
        rw [← hdst]
        exact GRCOWJFA.Step.jump (A := example3GRCOWJFA) (p := .q0) (q := .q0) (u := [.b])
          (x := [.c]) (v := List.replicate n' .c ++ [.a])
          (by simp [example3GRCOWJFA, ex23RulesR])
          (rightNearest_ex3_c (by simp) (not_ab_infix_singleton .b))
      have h5 := ex3_delete_c_star n' [.a, .b]
      have h6 := example3GRCOWJFA.step_prepend (p := .q0) (q := .q1) (x := [.a, .b]) (y := [])
        (by simp [example3GRCOWJFA, ex23RulesR])
      simp only [List.append_nil] at h6
      exact (((h1.tail h2).trans h3).tail h4).trans (h5.tail h6)
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hsrc : List.replicate l TriSym.c ++ [TriSym.b] ++ List.replicate (m' + 1) TriSym.c ++
          [TriSym.a] =
          List.replicate l TriSym.c ++
            ([TriSym.b] ++ [TriSym.c] ++ (List.replicate m' TriSym.c ++ [TriSym.a])) := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hsrc]
      have h1 := ex3_delete_c_star l ([.b] ++ [.c] ++ (List.replicate m' .c ++ [.a]))
      have h2 : example3GRCOWJFA.Step
          (.q0, [.b] ++ [.c] ++ (List.replicate m' .c ++ [.a]))
          (.q0, List.replicate m' .c ++ [.a, .b]) := by
        have hdst : (List.replicate m' TriSym.c ++ [TriSym.a]) ++ [TriSym.b] =
            List.replicate m' TriSym.c ++ [TriSym.a, TriSym.b] := by
          simp [List.append_assoc]
        rw [← hdst]
        exact GRCOWJFA.Step.jump (A := example3GRCOWJFA) (p := .q0) (q := .q0) (u := [.b])
          (x := [.c]) (v := List.replicate m' .c ++ [.a])
          (by simp [example3GRCOWJFA, ex23RulesR])
          (rightNearest_ex3_c (by simp) (not_ab_infix_singleton .b))
      have h3 := ex3_delete_c_star m' [.a, .b]
      have h4 := example3GRCOWJFA.step_prepend (p := .q0) (q := .q1) (x := [.a, .b]) (y := [])
        (by simp [example3GRCOWJFA, ex23RulesR])
      simp only [List.append_nil] at h4
      exact (h1.tail h2).trans (h3.tail h4)

/-- **Example 3 (GLCOWJFA)**: `L_{GLC}(example3GLCOWJFA) = example3GLCLang`. -/
theorem example3GLCOWJFA_accepts : example3GLCOWJFA.accepts = example3GLCLang := by
  have heq : example3GLCOWJFA = (example3GRCOWJFA.mapSym swapAB).reverse := by
    ext r
    · simp [example3GLCOWJFA, example3GRCOWJFA]
    · simp [example3GLCOWJFA, example3GRCOWJFA]
    · rcases r with ⟨p, x, q⟩
      rw [← List.reverse_reverse x, GRCOWJFA.mem_reverse_rules_iff, GRCOWJFA.mem_mapSym_rules_iff]
      simp only [example3GLCOWJFA, example3GRCOWJFA, ex23RulesL, ex23RulesR,
        Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq]
      constructor
      · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩)
        · exact ⟨[.c], by simpa [swapAB_c] using congrArg List.reverse hx.symm,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨[.a, .b], by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx.symm,
            Or.inr ⟨rfl, rfl, rfl⟩⟩
      · rintro ⟨x₀, hx₀, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · left; exact ⟨rfl, by simpa [swapAB_c] using congrArg List.reverse hx₀.symm, rfl⟩
        · right
          exact ⟨rfl, by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx₀.symm, rfl⟩
  rw [heq, GRCOWJFA.accepts_reverse, GRCOWJFA.accepts_mapSym, example3GRCOWJFA_accepts]
  ext w
  rw [Language.mem_reverse, mem_language_map_iff]
  constructor
  · rintro ⟨u, hu, hmap⟩
    have hw : w = (u.map swapAB).reverse := by rw [hmap, List.reverse_reverse]
    rcases hu with ⟨l, rfl⟩ | ⟨l, m, n, hm, hn, rfl⟩ | ⟨l, m, hm, rfl⟩
    · refine Or.inl ⟨l, ?_⟩
      rw [hw]; simp [List.map_append, swapAB_a, swapAB_b, swapAB_c]
    · refine Or.inr (Or.inl ⟨n, m, l, hn, hm, ?_⟩)
      rw [hw]; simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
    · refine Or.inr (Or.inr ⟨m, l, hm, ?_⟩)
      rw [hw]; simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
  · rintro (⟨n, rfl⟩ | ⟨l, m, n, hl, hm, rfl⟩ | ⟨m, n, hm, rfl⟩)
    · refine ⟨List.replicate n .c ++ [.a, .b], Or.inl ⟨n, rfl⟩, ?_⟩
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c]
    · refine ⟨List.replicate n .c ++ [.a] ++ List.replicate m .c ++ [.b] ++ List.replicate l .c,
        Or.inr (Or.inl ⟨n, m, l, hm, hl, rfl⟩), ?_⟩
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
    · refine ⟨List.replicate n .c ++ [.b] ++ List.replicate m .c ++ [.a],
        Or.inr (Or.inr ⟨n, m, hm, rfl⟩), ?_⟩
      simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]

/-! ### Common-Language Example and Non-Empty Intersection Note (Section 3) -/

private def commonRulesR : Finset (JumpingRule TriSym TwoState) :=
  {⟨.q0, [.a, .b], .q1⟩, ⟨.q1, [.c], .q1⟩}

private def commonRulesL : Finset (JumpingRule TriSym TwoState) :=
  {⟨.q1, [.a, .b], .q0⟩, ⟨.q1, [.c], .q1⟩}

/-- The `GRCOWJFA` of the Section 3 common-language example accepting `c* a b c*`. -/
def commonGRCOWJFA : GRCOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := commonRulesR
  nonempty_word r hr := by
    simp only [commonRulesR, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [commonRulesR, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The `GLCOWJFA` of the Section 3 common-language example accepting `c* a b c*`. -/
def commonGLCOWJFA : GLCOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := commonRulesL
  nonempty_word r hr := by
    simp only [commonRulesL, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [commonRulesL, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The `GRLOWJFA` of the Section 3 common-language example accepting `c* a b c*`. -/
def commonGRLOWJFA : GRLOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := commonRulesR
  nonempty_word := commonGRCOWJFA.nonempty_word
  deterministic := commonGRCOWJFA.deterministic

/-- The `GLLOWJFA` of the Section 3 common-language example accepting `c* a b c*`. -/
def commonGLLOWJFA : GLLOWJFA TriSym TwoState where
  start := .q0
  accept := {.q1}
  rules := commonRulesL
  nonempty_word := commonGLCOWJFA.nonempty_word
  deterministic := commonGLCOWJFA.deterministic

/-- The language `c* a b c*` of the Section 3 common-language example. -/
def cStarABCStar : Language TriSym :=
  {w | ∃ l n, w = List.replicate l .c ++ [.a, .b] ++ List.replicate n .c}

private lemma rightNearest_common_ab {l : ℕ} :
    RightNearest (commonGRCOWJFA.activeWords .q0) (List.replicate l .c) [.a, .b] := by
  rw [rightNearest_iff]
  refine ⟨?_, ?_⟩
  · intro w hw ⟨s, t, hst⟩
    rw [GRCOWJFA.mem_activeWords_iff] at hw
    obtain ⟨_, hr⟩ := hw
    simp only [commonGRCOWJFA, commonRulesR, Finset.mem_insert, Finset.mem_singleton,
      JumpingRule.mk.injEq] at hr
    rcases hr with ⟨_, rfl, _⟩ | ⟨h1, _, _⟩
    · have ha : TriSym.a ∈ List.replicate l .c := by rw [← hst]; simp
      simp at ha
    · cases h1
  · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq
    have hu₂_c : ∀ z ∈ u₂, z = .c := fun z hz => by
      have : z ∈ List.replicate l .c := by rw [hu]; exact List.mem_append_right _ hz
      exact (List.mem_replicate.mp this).2
    cases u₂ with
    | nil => exact hu₂ rfl
    | cons d ds =>
      have hdc : d = .c := hu₂_c d List.mem_cons_self
      subst hdc
      cases x₁ with
      | nil => exact hx₁ rfl
      | cons e es =>
        simp only [List.cons_append, List.cons.injEq] at hx heq
        rcases hx with ⟨rfl, _⟩
        cases heq.1

/-- `L_{GRC}(commonGRCOWJFA) = c* a b c*` (Section 3 common-language example). -/
theorem commonGRCOWJFA_accepts : commonGRCOWJFA.accepts = cStarABCStar := by
  ext w
  rw [GRCOWJFA.mem_accepts_iff]
  change (∃ qf ∈ ({TwoState.q1} : Set TwoState),
    commonGRCOWJFA.StepStar (.q0, w) (qf, [])) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hstar
    have hq1 : ∀ c₁ c₂ : TwoState × List TriSym, commonGRCOWJFA.StepStar c₁ c₂ →
        c₂ = (.q1, []) → c₁.1 = .q1 → ∀ x ∈ c₁.2, x = .c := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro hEq _ x hx; rw [hEq] at hx; simp at hx
      | @head a b hst _ ih =>
        intro hEq hq1
        cases hst with
        | @jump p q u x v hr _ =>
          dsimp only at hq1 ⊢
          subst hq1
          simp only [commonGRCOWJFA, commonRulesR, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨h1, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · have hih := ih hEq rfl
            intro z hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with (hz | rfl) | hz
            · exact hih z (List.mem_append_right _ hz)
            · rfl
            · exact hih z (List.mem_append_left _ hz)
    generalize hc : (TwoState.q0, w) = c₀ at hstar
    cases hstar using Relation.ReflTransGen.head_induction_on with
    | refl => cases hc
    | @head _ c' hst hrest =>
      rw [← hc] at hst
      generalize hc1 : (TwoState.q0, w) = c₁ at hst
      cases hst with
      | @jump p q u x v hr _ =>
        rcases Prod.mk.inj hc1 with ⟨rfl, rfl⟩
        simp only [commonGRCOWJFA, commonRulesR, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩
        · have hall := hq1 _ _ hrest rfl rfl
          refine ⟨u.length, v.length, ?_⟩
          rw [← replicate_c_eq_of_forall (fun z hz => hall z (List.mem_append_right _ hz)),
              ← replicate_c_eq_of_forall (fun z hz => hall z (List.mem_append_left _ hz))]
        · cases h1
  · rintro ⟨l, n, rfl⟩
    have h1 : commonGRCOWJFA.Step (.q0, List.replicate l .c ++ [.a, .b] ++ List.replicate n .c)
        (.q1, List.replicate (n + l) .c) := by
      rw [List.replicate_add]
      exact GRCOWJFA.Step.jump (by simp [commonGRCOWJFA, commonRulesR]) rightNearest_common_ab
    have hq1_c : ∀ k, commonGRCOWJFA.StepStar (.q1, List.replicate k .c) (.q1, []) := by
      intro k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [List.replicate_succ]
        have hst := commonGRCOWJFA.step_prepend (p := .q1) (q := .q1) (x := [.c])
          (y := List.replicate k .c) (by simp [commonGRCOWJFA, commonRulesR])
        simp only [List.singleton_append] at hst
        exact Relation.ReflTransGen.head hst ih
    exact Relation.ReflTransGen.head h1 (hq1_c (n + l))

/-- `L_{GLC}(commonGLCOWJFA) = c* a b c*` (Section 3 common-language example). -/
theorem commonGLCOWJFA_accepts : commonGLCOWJFA.accepts = cStarABCStar := by
  have heq : commonGLCOWJFA = (commonGRCOWJFA.mapSym swapAB).reverse := by
    ext r
    · simp [commonGLCOWJFA, commonGRCOWJFA]
    · simp [commonGLCOWJFA, commonGRCOWJFA]
    · rcases r with ⟨p, x, q⟩
      rw [← List.reverse_reverse x, GRCOWJFA.mem_reverse_rules_iff, GRCOWJFA.mem_mapSym_rules_iff]
      simp only [commonGLCOWJFA, commonGRCOWJFA, commonRulesL, commonRulesR,
        Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq]
      constructor
      · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩)
        · exact ⟨[.a, .b], by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx.symm,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨[.c], by simpa [swapAB_c] using congrArg List.reverse hx.symm,
            Or.inr ⟨rfl, rfl, rfl⟩⟩
      · rintro ⟨x₀, hx₀, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · left
          exact ⟨rfl, by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx₀.symm, rfl⟩
        · right; exact ⟨rfl, by simpa [swapAB_c] using congrArg List.reverse hx₀.symm, rfl⟩
  rw [heq, GRCOWJFA.accepts_reverse, GRCOWJFA.accepts_mapSym, commonGRCOWJFA_accepts]
  ext w
  rw [Language.mem_reverse, mem_language_map_iff]
  constructor
  · rintro ⟨u, ⟨l, n, rfl⟩, hmap⟩
    refine ⟨n, l, ?_⟩
    have hw : w = ((List.replicate l TriSym.c ++ [TriSym.a, TriSym.b] ++
        List.replicate n TriSym.c).map swapAB).reverse := by
      rw [hmap, List.reverse_reverse]
    rw [hw]; simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
  · rintro ⟨l, n, rfl⟩
    refine ⟨List.replicate n .c ++ [.a, .b] ++ List.replicate l .c, ⟨n, l, rfl⟩, ?_⟩
    simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]

/-- `L_{GRL}(commonGRLOWJFA) = c* a b c*` (Section 3 common-language example). -/
theorem commonGRLOWJFA_accepts : commonGRLOWJFA.accepts = cStarABCStar := by
  ext w
  rw [GRLOWJFA.mem_accepts_iff]
  change (∃ qf ∈ ({TwoState.q1} : Set TwoState),
    commonGRLOWJFA.StepStar ([], .q0, w) ([], qf, [])) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hstar
    have hq1 : ∀ c₁ c₂ : List TriSym × TwoState × List TriSym, commonGRLOWJFA.StepStar c₁ c₂ →
        c₂ = ([], .q1, []) → c₁.2.1 = .q1 → ∀ x ∈ c₁.1 ++ c₁.2.2, x = .c := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro hEq _ x hx; rw [hEq] at hx; simp at hx
      | @head a b hst _ ih =>
        intro hEq hq1
        cases hst with
        | @delete p q t u x v hr _ =>
          dsimp only at hq1 ⊢
          subst hq1
          simp only [commonGRLOWJFA, commonRulesR, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨h1, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · have hih := ih hEq rfl
            intro z hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | (hz | rfl) | hz
            · exact hih z (List.mem_append_left _ (List.mem_append_left _ hz))
            · exact hih z (List.mem_append_left _ (List.mem_append_right _ hz))
            · rfl
            · exact hih z (List.mem_append_right _ hz)
        | @wrap p x y _ _ =>
          dsimp only at hq1 ⊢
          subst hq1
          simpa only [List.nil_append] using ih hEq rfl
    generalize hc : (([] : List TriSym), TwoState.q0, w) = c₀ at hstar
    cases hstar using Relation.ReflTransGen.head_induction_on with
    | refl => cases hc
    | @head _ c' hst hrest =>
      rw [← hc] at hst
      generalize hc1 : (([] : List TriSym), TwoState.q0, w) = c₁ at hst
      cases hst with
      | @delete p q t u x v hr _ =>
        rcases Prod.mk.inj hc1 with ⟨rfl, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simp only [commonGRLOWJFA, commonRulesR, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩
        · have hall := hq1 _ _ hrest rfl rfl
          simp only [List.nil_append] at hall
          refine ⟨u.length, v.length, ?_⟩
          rw [← replicate_c_eq_of_forall (fun z hz => hall z (List.mem_append_left _ hz)),
              ← replicate_c_eq_of_forall (fun z hz => hall z (List.mem_append_right _ hz))]
        · cases h1
      | @wrap p x y hx _ =>
        rcases Prod.mk.inj hc1 with ⟨rfl, _⟩
        exact absurd rfl hx
  · rintro ⟨l, n, rfl⟩
    have hnear : RightNearest (commonGRLOWJFA.activeWords .q0) (List.replicate l .c) [.a, .b] := by
      have hact : commonGRLOWJFA.activeWords .q0 = commonGRCOWJFA.activeWords .q0 := by
        ext z
        simp only [GRLOWJFA.mem_activeWords_iff, GRCOWJFA.mem_activeWords_iff,
          commonGRLOWJFA, commonGRCOWJFA]
      rw [hact]
      exact rightNearest_common_ab
    have h1 : commonGRLOWJFA.Step ([], .q0, List.replicate l .c ++ [.a, .b] ++ List.replicate n .c)
        (List.replicate l .c, .q1, List.replicate n .c) := by
      simpa only [List.nil_append] using
        GRLOWJFA.Step.delete (A := commonGRLOWJFA) (p := .q0) (q := .q1)
          (t := []) (u := List.replicate l .c) (x := [.a, .b]) (v := List.replicate n .c)
          (by simp [commonGRLOWJFA, commonRulesR]) hnear
    have hdel_c : ∀ (t : List TriSym) (k : ℕ),
        commonGRLOWJFA.StepStar (t, .q1, List.replicate k .c) (t, .q1, []) := by
      intro t k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [List.replicate_succ]
        have hst := GRLOWJFA.Step.delete (A := commonGRLOWJFA) (p := .q1) (q := .q1)
          (t := t) (u := []) (x := [.c]) (v := List.replicate k .c)
          (by simp [commonGRLOWJFA, commonRulesR])
          (rightNearest_nil (fun _ hw => commonGRLOWJFA.ne_nil_of_mem_activeWords hw) [.c])
        simp only [List.nil_append, List.append_nil, List.singleton_append] at hst
        exact Relation.ReflTransGen.head hst ih
    have h2 := hdel_c (List.replicate l .c) n
    cases l with
    | zero => exact Relation.ReflTransGen.head h1 h2
    | succ l' =>
      have hwrap : commonGRLOWJFA.Step (List.replicate (l' + 1) .c, .q1, [])
          ([], .q1, List.replicate (l' + 1) .c) := by
        simpa only [List.append_nil] using
          GRLOWJFA.Step.wrap (A := commonGRLOWJFA) (p := .q1)
            (x := List.replicate (l' + 1) .c) (y := []) (by simp)
            (fun w' hw' ⟨s, t, hst⟩ => by
              have hne := commonGRLOWJFA.ne_nil_of_mem_activeWords hw'
              have := congrArg List.length hst
              simp only [List.length_append, List.length_nil] at this
              exact hne (List.eq_nil_of_length_eq_zero (by omega)))
      exact (Relation.ReflTransGen.head h1 h2).trans
        (Relation.ReflTransGen.head hwrap (hdel_c [] (l' + 1)))

/-- `L_{GLL}(commonGLLOWJFA) = c* a b c*` (Section 3 common-language example). -/
theorem commonGLLOWJFA_accepts : commonGLLOWJFA.accepts = cStarABCStar := by
  have heq : commonGLLOWJFA = (commonGRLOWJFA.mapSym swapAB).reverse := by
    ext r
    · simp [commonGLLOWJFA, commonGRLOWJFA]
    · simp [commonGLLOWJFA, commonGRLOWJFA]
    · rcases r with ⟨p, x, q⟩
      rw [← List.reverse_reverse x, GRLOWJFA.mem_reverse_rules_iff, GRLOWJFA.mem_mapSym_rules_iff]
      simp only [commonGLLOWJFA, commonGRLOWJFA, commonRulesL, commonRulesR,
        Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq]
      constructor
      · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩)
        · exact ⟨[.a, .b], by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx.symm,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨[.c], by simpa [swapAB_c] using congrArg List.reverse hx.symm,
            Or.inr ⟨rfl, rfl, rfl⟩⟩
      · rintro ⟨x₀, hx₀, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · left
          exact ⟨rfl, by simpa [swapAB_a, swapAB_b] using congrArg List.reverse hx₀.symm, rfl⟩
        · right; exact ⟨rfl, by simpa [swapAB_c] using congrArg List.reverse hx₀.symm, rfl⟩
  rw [heq, GRLOWJFA.accepts_reverse, GRLOWJFA.accepts_mapSym, commonGRLOWJFA_accepts]
  ext w
  rw [Language.mem_reverse, mem_language_map_iff]
  constructor
  · rintro ⟨u, ⟨l, n, rfl⟩, hmap⟩
    refine ⟨n, l, ?_⟩
    have hw : w = ((List.replicate l TriSym.c ++ [TriSym.a, TriSym.b] ++
        List.replicate n TriSym.c).map swapAB).reverse := by
      rw [hmap, List.reverse_reverse]
    rw [hw]; simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]
  · rintro ⟨l, n, rfl⟩
    refine ⟨List.replicate n .c ++ [.a, .b] ++ List.replicate l .c, ⟨n, l, rfl⟩, ?_⟩
    simp [List.map_append, swapAB_a, swapAB_b, swapAB_c, List.append_assoc]

/-- The explicit language `c* a b c*` belongs to all four generalized classes simultaneously. -/
theorem cStarABCStar_mem_all_four :
    cStarABCStar ∈ GRCOWJ TriSym ∩ GLCOWJ TriSym ∩ GRLOWJ TriSym ∩ GLLOWJ TriSym := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mem_GRCOWJ, isGRCOWJ_iff]
    exact ⟨TwoState, inferInstance, commonGRCOWJFA, commonGRCOWJFA_accepts⟩
  · rw [mem_GLCOWJ, isGLCOWJ_iff]
    exact ⟨TwoState, inferInstance, commonGLCOWJFA, commonGLCOWJFA_accepts⟩
  · rw [mem_GRLOWJ, isGRLOWJ_iff]
    exact ⟨TwoState, inferInstance, commonGRLOWJFA, commonGRLOWJFA_accepts⟩
  · rw [mem_GLLOWJ, isGLLOWJ_iff]
    exact ⟨TwoState, inferInstance, commonGLLOWJFA, commonGLLOWJFA_accepts⟩

/-- **Note (Section 3)**: `GRCOWJ ∩ GLCOWJ ∩ GRLOWJ ∩ GLLOWJ ≠ ∅` for every alphabet `α`. -/
theorem GRCOWJ_inter_GLCOWJ_inter_GRLOWJ_inter_GLLOWJ_nonempty {α : Type u} :
    (GRCOWJ α ∩ GLCOWJ α ∩ GRLOWJ α ∩ GLLOWJ α).Nonempty := by
  let A : ROWJFA α Unit :=
    { start := ()
      accept := Set.univ
      rules := ∅
      deterministic := fun _ _ q₁ q₂ _ _ => Subsingleton.elim q₁ q₂ }
  have hrowj : A.accepts ∈ ROWJ α := by
    rw [mem_ROWJ, isROWJ_iff]
    exact ⟨Unit, inferInstance, A, rfl⟩
  have hrev : A.accepts.reverse = A.accepts := by
    ext w
    rw [Language.mem_reverse, ROWJFA.mem_accepts_iff, ROWJFA.mem_accepts_iff]
    have hnil : ∀ u : List α, (∃ qf ∈ A.accept, A.StepStar (A.start, u) (qf, [])) ↔ u = [] := by
      intro u
      constructor
      · rintro ⟨_, _, hs⟩
        generalize hc : (A.start, u) = c₀ at hs
        cases hs using Relation.ReflTransGen.head_induction_on with
        | refl => exact (Prod.mk.inj hc).2
        | @head _ _ hst _ =>
          cases hst with
          | @jump _ _ _ _ _ hr _ => simp [A] at hr
      · rintro rfl; exact ⟨(), trivial, Relation.ReflTransGen.refl⟩
    rw [hnil, hnil, List.reverse_eq_nil_iff]
  have hlowj : A.accepts ∈ LOWJ α := by
    rw [mem_LOWJ, ← hrev, isLOWJ_reverse_iff]
    exact mem_ROWJ.mp hrowj
  exact ⟨A.accepts, ⟨⟨⟨ROWJ_subset_GRCOWJ hrowj, LOWJ_subset_GLCOWJ hlowj⟩,
    ROWJ_subset_GRLOWJ hrowj⟩, LOWJ_subset_GLLOWJ hlowj⟩⟩

end Papers.arxiv_2106_03852
