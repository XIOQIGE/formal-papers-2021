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
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Comparisons with One-Way and Generalized Linear Jumping Automata

This module formalizes the Section 4 (``) witnesses and strict-inclusion results of
`arXiv:2106.03852`:

## Main results

- `nonRowjGRCOWJFA_accepts`, `nonRowjGRLOWJFA_accepts`, `nonRowjLang_not_isROWJ`
  (Example 4, ``).
- `ROWJ_ssubset_GRCOWJ_inter_GRLOWJ` and `LOWJ_ssubset_GLCOWJ_inter_GLLOWJ`
  (Note ``).
- `dyckGRLOWJFA_accepts` and `dyckLang_isGRLOWJ` (Example 5, ``).
-/

public section

namespace Papers.arxiv_2106_03852

universe u

private lemma singleton_infix_iff {α : Type*} {a : α} {u : List α} : [a] <:+: u ↔ a ∈ u := by
  constructor
  · rintro ⟨s, t, rfl⟩; simp
  · intro h; obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩

/-! ### Example 4 (``) and Note (``) -/

/-- States for Example 4 (``). -/
inductive NonRowjState
  /-- Initial state `q₀`. -/
  | q0
  /-- State `q₁`. -/
  | q1
  /-- State `q₂`. -/
  | q2
  /-- State `q₃`. -/
  | q3
  /-- State `q₄`. -/
  | q4
  deriving DecidableEq, Repr

/-- `Fintype` instance for `NonRowjState`. -/
instance : Fintype NonRowjState where
  elems := {.q0, .q1, .q2, .q3, .q4}
  complete x := by cases x <;> simp

/-- Language of Example 4 (``): `{w ∈ {a, b}* | |w|_a = |w|_b or |w|_b = 0}`. -/
def nonRowjLang : Language BinSym :=
  {w : List BinSym | w.count BinSym.a = w.count BinSym.b ∨ w.count BinSym.b = 0}

/-- Membership characterization for `nonRowjLang`. -/
theorem mem_nonRowjLang_iff {w : List BinSym} :
    w ∈ nonRowjLang ↔ w.count BinSym.a = w.count BinSym.b ∨ w.count BinSym.b = 0 :=
  Iff.rfl

private def nonRowjRules : Finset (JumpingRule BinSym NonRowjState) :=
  { ⟨.q0, [.a], .q1⟩, ⟨.q1, [.b], .q2⟩, ⟨.q2, [.a], .q3⟩,
    ⟨.q3, [.b], .q2⟩, ⟨.q0, [.a, .a], .q4⟩, ⟨.q4, [.a], .q4⟩ }

/-- The `GRCOWJFA` of Example 4 (``). -/
def nonRowjGRCOWJFA : GRCOWJFA BinSym NonRowjState where
  start := .q0
  accept := {.q0, .q1, .q2, .q4}
  rules := nonRowjRules
  nonempty_word r hr := by
    simp only [nonRowjRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [nonRowjRules, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq]
      at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp_all

/-- The `GRLOWJFA` of Example 4 (``). -/
def nonRowjGRLOWJFA : GRLOWJFA BinSym NonRowjState where
  start := .q0
  accept := {.q0, .q1, .q2, .q4}
  rules := nonRowjRules
  nonempty_word := nonRowjGRCOWJFA.nonempty_word
  deterministic := nonRowjGRCOWJFA.deterministic

private lemma exists_split_first_bin {w : List BinSym} {c : BinSym} (hc : c ∈ w) :
    ∃ u v : List BinSym, w = u ++ [c] ++ v ∧ c ∉ u := by
  induction w with
  | nil => simp at hc
  | cons x xs ih =>
    by_cases hxc : x = c
    · subst hxc
      exact ⟨[], xs, rfl, by simp⟩
    · rcases List.mem_cons.mp hc with rfl | hxs
      · exact absurd rfl hxc
      · obtain ⟨u, v, rfl, hu⟩ := ih hxs
        exact ⟨x :: u, v, rfl, by simp [Ne.symm hxc, hu]⟩

private lemma nonRowj_step_count_inv {q₁ q₂ : NonRowjState} {w₁ w₂ : List BinSym}
    (h : nonRowjGRCOWJFA.Step (q₁, w₁) (q₂, w₂)) :
    (q₁ = .q0 ∧ q₂ = .q1 ∧ w₁.count .a = w₂.count .a + 1 ∧ w₁.count .b = w₂.count .b) ∨
    (q₁ = .q1 ∧ q₂ = .q2 ∧ w₁.count .a = w₂.count .a ∧ w₁.count .b = w₂.count .b + 1) ∨
    (q₁ = .q2 ∧ q₂ = .q3 ∧ w₁.count .a = w₂.count .a + 1 ∧ w₁.count .b = w₂.count .b) ∨
    (q₁ = .q3 ∧ q₂ = .q2 ∧ w₁.count .a = w₂.count .a ∧ w₁.count .b = w₂.count .b + 1) ∨
    (q₁ = .q0 ∧ q₂ = .q4 ∧ w₁.count .a = w₂.count .a + 2 ∧ w₁.count .b = w₂.count .b) ∨
    (q₁ = .q4 ∧ q₂ = .q4 ∧ w₁.count .a = w₂.count .a + 1 ∧ w₁.count .b = w₂.count .b) := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  cases h with
  | @jump p q u x v hr _ =>
    simp only [nonRowjGRCOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
      JumpingRule.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine Or.inl ⟨rfl, rfl, ?_, ?_⟩ <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hab, Bool.false_eq_true]; omega
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩) <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hba, Bool.false_eq_true]; omega
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)) <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hab, Bool.false_eq_true]; omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))) <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hba, Bool.false_eq_true]; omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)))) <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hab, Bool.false_eq_true]; omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩)))) <;>
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hab, Bool.false_eq_true]; omega

/-- **Example 4 (``, GRCOWJFA)**: `L_{GRC}(nonRowjGRCOWJFA) = nonRowjLang`. -/
theorem nonRowjGRCOWJFA_accepts : nonRowjGRCOWJFA.accepts = nonRowjLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  ext w
  rw [GRCOWJFA.mem_accepts_iff, mem_nonRowjLang_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have hinv : ∀ c₁ c₂ : NonRowjState × List BinSym, nonRowjGRCOWJFA.StepStar c₁ c₂ →
        (c₂.1 ∈ nonRowjGRCOWJFA.accept ∧ c₂.2 = []) →
        match c₁.1 with
        | .q0 => c₁.2.count .a = c₁.2.count .b ∨ c₁.2.count .b = 0
        | .q1 => c₁.2.count .a + 1 = c₁.2.count .b ∨ (c₁.2.count .a = 0 ∧ c₁.2.count .b = 0)
        | .q2 => c₁.2.count .a = c₁.2.count .b
        | .q3 => c₁.2.count .a + 1 = c₁.2.count .b
        | .q4 => c₁.2.count .b = 0 := by
      intro c₁ c₂ hstar
      induction hstar using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro ⟨ha, hnil⟩
        rw [hnil]
        cases hq : c₂.1 <;> simp [nonRowjGRCOWJFA, hq] at ha ⊢
      | @head a b hst _ ih =>
        intro hend
        have hih := ih hend
        rcases nonRowj_step_count_inv hst with
          ⟨h1, h2, ha, hb⟩ | ⟨h1, h2, ha, hb⟩ | ⟨h1, h2, ha, hb⟩ |
          ⟨h1, h2, ha, hb⟩ | ⟨h1, h2, ha, hb⟩ | ⟨h1, h2, ha, hb⟩ <;>
        rw [h1] <;> rw [h2] at hih <;> omega
    exact hinv _ _ hs ⟨hqf, rfl⟩
  · intro hw
    rcases hw with heq | hb0
    · cases ha : w.count .a with
      | zero =>
        have hwnil : w = [] := by
          cases w with
          | nil => rfl
          | cons x xs =>
            cases x
            · simp at ha
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, ha] at heq; omega
        subst hwnil
        exact ⟨.q0, by simp [nonRowjGRCOWJFA], Relation.ReflTransGen.refl⟩
      | succ k =>
        have hloop : ∀ m (z : List BinSym), z.count .a = m → z.count .b = m →
            nonRowjGRCOWJFA.StepStar (.q2, z) (.q2, []) := by
          intro m
          induction m with
          | zero =>
            intro z hza hzb
            have hznil : z = [] := by
              cases z with
              | nil => rfl
              | cons x xs =>
                cases x <;> simp_all
            subst hznil
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro z hza hzb
            have hma : BinSym.a ∈ z := List.count_pos_iff.mp (by omega)
            obtain ⟨u, v, rfl, hu⟩ := exists_split_first_bin hma
            have hst1 : nonRowjGRCOWJFA.Step (.q2, u ++ [.a] ++ v) (.q3, v ++ u) := by
              apply GRCOWJFA.Step.jump (by simp [nonRowjGRCOWJFA, nonRowjRules])
              rw [rightNearest_singleton_iff]
              intro w' hw' hinf
              rw [GRCOWJFA.mem_activeWords_iff] at hw'
              obtain ⟨q', hr'⟩ := hw'
              simp only [nonRowjGRCOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hr'
              rcases hr' with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ |
                ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
              exact hu (singleton_infix_iff.mp hinf)
            have hvu_b : (v ++ u).count .b = m + 1 := by
              simp only [List.count_append, List.count_singleton, hab, Bool.false_eq_true,
                ↓reduceIte] at hzb ⊢
              omega
            have hvu_a : (v ++ u).count .a = m := by
              simp only [List.count_append, List.count_singleton, beq_self_eq_true,
                ↓reduceIte] at hza ⊢
              omega
            have hmb : BinSym.b ∈ v ++ u := List.count_pos_iff.mp (by omega)
            obtain ⟨u₂, v₂, hvu_eq, hu₂⟩ := exists_split_first_bin hmb
            have hst2 : nonRowjGRCOWJFA.Step (.q3, u₂ ++ [.b] ++ v₂) (.q2, v₂ ++ u₂) := by
              apply GRCOWJFA.Step.jump (by simp [nonRowjGRCOWJFA, nonRowjRules])
              rw [rightNearest_singleton_iff]
              intro w' hw' hinf
              rw [GRCOWJFA.mem_activeWords_iff] at hw'
              obtain ⟨q', hr'⟩ := hw'
              simp only [nonRowjGRCOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hr'
              rcases hr' with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
                ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
              exact hu₂ (singleton_infix_iff.mp hinf)
            rw [← hvu_eq] at hst2
            have hca : (v₂ ++ u₂).count .a = m := by
              rw [hvu_eq] at hvu_a
              simp only [List.count_append, List.count_singleton, hba, Bool.false_eq_true,
                ↓reduceIte] at hvu_a ⊢
              omega
            have hcb : (v₂ ++ u₂).count .b = m := by
              rw [hvu_eq] at hvu_b
              simp only [List.count_append, List.count_singleton, beq_self_eq_true,
                ↓reduceIte] at hvu_b ⊢
              omega
            exact Relation.ReflTransGen.head hst1 (Relation.ReflTransGen.head hst2 (ih _ hca hcb))
        have hma : BinSym.a ∈ w := List.count_pos_iff.mp (by omega)
        obtain ⟨u, v, rfl, hu⟩ := exists_split_first_bin hma
        have hst1 : nonRowjGRCOWJFA.Step (.q0, u ++ [.a] ++ v) (.q1, v ++ u) := by
          apply GRCOWJFA.Step.jump (by simp [nonRowjGRCOWJFA, nonRowjRules])
          rw [rightNearest_singleton_iff]
          intro w' hw' hinf
          rw [GRCOWJFA.mem_activeWords_iff] at hw'
          obtain ⟨q', hr'⟩ := hw'
          simp only [nonRowjGRCOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr'
          rcases hr' with ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
            ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
          · exact hu (singleton_infix_iff.mp hinf)
          · obtain ⟨s, t, hst⟩ := hinf
            exact hu (by rw [← hst]; simp)
        have hvu_b : (v ++ u).count .b = k + 1 := by
          rw [ha] at heq
          simp only [List.count_append, List.count_singleton, hab, Bool.false_eq_true,
            ↓reduceIte] at heq ⊢
          omega
        have hvu_a : (v ++ u).count .a = k := by
          simp only [List.count_append, List.count_singleton, beq_self_eq_true,
            ↓reduceIte] at ha ⊢
          omega
        have hmb : BinSym.b ∈ v ++ u := List.count_pos_iff.mp (by omega)
        obtain ⟨u₂, v₂, hvu_eq, hu₂⟩ := exists_split_first_bin hmb
        have hst2 : nonRowjGRCOWJFA.Step (.q1, u₂ ++ [.b] ++ v₂) (.q2, v₂ ++ u₂) := by
          apply GRCOWJFA.Step.jump (by simp [nonRowjGRCOWJFA, nonRowjRules])
          rw [rightNearest_singleton_iff]
          intro w' hw' hinf
          rw [GRCOWJFA.mem_activeWords_iff] at hw'
          obtain ⟨q', hr'⟩ := hw'
          simp only [nonRowjGRCOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr'
          rcases hr' with ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ |
            ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
          exact hu₂ (singleton_infix_iff.mp hinf)
        rw [← hvu_eq] at hst2
        have hca : (v₂ ++ u₂).count .a = k := by
          rw [hvu_eq] at hvu_a
          simp only [List.count_append, List.count_singleton, hba, Bool.false_eq_true,
            ↓reduceIte] at hvu_a ⊢
          omega
        have hcb : (v₂ ++ u₂).count .b = k := by
          rw [hvu_eq] at hvu_b
          simp only [List.count_append, List.count_singleton, beq_self_eq_true,
            ↓reduceIte] at hvu_b ⊢
          omega
        exact ⟨.q2, by simp [nonRowjGRCOWJFA],
          Relation.ReflTransGen.head hst1 (Relation.ReflTransGen.head hst2 (hloop k _ hca hcb))⟩
    · have hw_rep : w = List.replicate w.length BinSym.a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun x hx => ?_⟩
        cases x with
        | a => rfl
        | b => exact absurd (List.count_pos_iff.mpr hx) (by omega)
      rw [hw_rep]
      match hn : w.length with
      | 0 => exact ⟨.q0, by simp [nonRowjGRCOWJFA], Relation.ReflTransGen.refl⟩
      | 1 =>
        refine ⟨.q1, by simp [nonRowjGRCOWJFA], Relation.ReflTransGen.single ?_⟩
        exact nonRowjGRCOWJFA.step_prepend (p := .q0) (q := .q1) (x := [.a]) (y := [])
          (by simp [nonRowjGRCOWJFA, nonRowjRules])
      | n + 2 =>
        have hq4 : ∀ k : ℕ, nonRowjGRCOWJFA.StepStar (.q4, List.replicate k .a) (.q4, []) := by
          intro k
          induction k with
          | zero => exact Relation.ReflTransGen.refl
          | succ m ih =>
            rw [List.replicate_succ]
            have hst : nonRowjGRCOWJFA.Step (.q4, [.a] ++ List.replicate m .a)
                (.q4, List.replicate m .a) :=
              nonRowjGRCOWJFA.step_prepend (by simp [nonRowjGRCOWJFA, nonRowjRules])
            exact Relation.ReflTransGen.head hst ih
        have hst0 : nonRowjGRCOWJFA.Step (.q0, [.a, .a] ++ List.replicate n .a)
            (.q4, List.replicate n .a) :=
          nonRowjGRCOWJFA.step_prepend (by simp [nonRowjGRCOWJFA, nonRowjRules])
        have hrep2 : List.replicate (n + 2) BinSym.a = [.a, .a] ++ List.replicate n .a := by
          simp [List.replicate_succ]
        rw [hrep2]
        exact ⟨.q4, by simp [nonRowjGRCOWJFA], Relation.ReflTransGen.head hst0 (hq4 n)⟩

/-- **Example 4 (``, GRLOWJFA)**: `L_{GRL}(nonRowjGRLOWJFA) = nonRowjLang`. -/
theorem nonRowjGRLOWJFA_accepts : nonRowjGRLOWJFA.accepts = nonRowjLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  ext w
  rw [GRLOWJFA.mem_accepts_iff, mem_nonRowjLang_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have hinv : ∀ c₁ c₂ : List BinSym × NonRowjState × List BinSym,
        nonRowjGRLOWJFA.StepStar c₁ c₂ →
        (c₂.2.1 ∈ nonRowjGRLOWJFA.accept ∧ c₂.1 = [] ∧ c₂.2.2 = []) →
        let tot := c₁.1 ++ c₁.2.2
        match c₁.2.1 with
        | .q0 => tot.count .a = tot.count .b ∨ tot.count .b = 0
        | .q1 => tot.count .a + 1 = tot.count .b ∨ (tot.count .a = 0 ∧ tot.count .b = 0)
        | .q2 => tot.count .a = tot.count .b
        | .q3 => tot.count .a + 1 = tot.count .b
        | .q4 => tot.count .b = 0 := by
      intro c₁ c₂ hstar
      induction hstar using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro ⟨ha, hl, hr⟩
        simp only [hl, hr, List.append_nil]
        cases hq : c₂.2.1 <;> simp [nonRowjGRLOWJFA, hq] at ha ⊢
      | @head a b hst _ ih =>
        intro hend
        have hih := ih hend
        cases hst with
        | @delete p q t u x v hr _ =>
          simp only [nonRowjGRLOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
            ↓reduceIte, hab, hba, Bool.false_eq_true] at hih ⊢ <;>
          omega
        | @wrap p x y _ _ =>
          simpa only [List.nil_append] using hih
    simpa only [nonRowjGRLOWJFA, List.nil_append] using hinv _ _ hs ⟨hqf, rfl, rfl⟩
  · intro hw
    have hstep_single : ∀ (p q : NonRowjState) (c : BinSym) (l r : List BinSym),
        JumpingRule.mk p [c] q ∈ nonRowjGRLOWJFA.rules →
        (∀ w' ∈ nonRowjGRLOWJFA.activeWords p, w' = [c]) →
        c ∈ l ++ r →
        ∃ l' r' : List BinSym,
          nonRowjGRLOWJFA.StepStar (l, p, r) (l', q, r') ∧
          (l' ++ r').count c + 1 = (l ++ r).count c ∧
          ∀ d : BinSym, d ≠ c → (l' ++ r').count d = (l ++ r).count d := by
      intro p q c l r hr hall hmem
      by_cases hcr : c ∈ r
      · obtain ⟨u, v, rfl, hu⟩ := exists_split_first_bin hcr
        have hst : nonRowjGRLOWJFA.Step (l, p, u ++ [c] ++ v) (l ++ u, q, v) := by
          apply GRLOWJFA.Step.delete hr
          rw [rightNearest_singleton_iff]
          intro w' hw' hinf
          rw [hall w' hw'] at hinf
          exact hu (singleton_infix_iff.mp hinf)
        refine ⟨l ++ u, v, Relation.ReflTransGen.single hst, ?_, ?_⟩
        · simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
        · intro d hdc
          have hcd : (c == d) = false := beq_false_of_ne hdc.symm
          simp only [List.count_append, List.count_singleton, hcd, Bool.false_eq_true, ↓reduceIte]
          omega
      · have hcl : c ∈ l := by
          rcases List.mem_append.mp hmem with h1 | h2
          · exact h1
          · exact absurd h2 hcr
        have hlne : l ≠ [] := fun hnil => by subst hnil; simp at hcl
        have hwrap : nonRowjGRLOWJFA.Step (l, p, r) ([], p, l ++ r) := by
          apply GRLOWJFA.Step.wrap hlne
          intro w' hw' hinf
          rw [hall w' hw'] at hinf
          exact hcr (singleton_infix_iff.mp hinf)
        obtain ⟨u, v, hlr, hu⟩ := exists_split_first_bin hmem
        have hdel : nonRowjGRLOWJFA.Step ([], p, l ++ r) (u, q, v) := by
          rw [hlr]
          simpa only [List.nil_append] using GRLOWJFA.Step.delete (A := nonRowjGRLOWJFA)
            (t := []) (u := u) (x := [c]) (v := v) hr
            (rightNearest_singleton_iff.mpr (fun w' hw' hinf => by
              rw [hall w' hw'] at hinf; exact hu (singleton_infix_iff.mp hinf)))
        refine ⟨u, v, Relation.ReflTransGen.head hwrap (Relation.ReflTransGen.single hdel), ?_, ?_⟩
        · rw [hlr]
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
        · intro d hdc
          have hcd : (c == d) = false := beq_false_of_ne hdc.symm
          rw [hlr]
          simp only [List.count_append, List.count_singleton, hcd, Bool.false_eq_true, ↓reduceIte]
          omega
    rcases hw with heq | hb0
    · cases ha : w.count .a with
      | zero =>
        have hwnil : w = [] := by
          cases w with
          | nil => rfl
          | cons x xs =>
            cases x
            · simp at ha
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, ha] at heq; omega
        subst hwnil
        exact ⟨.q0, by simp [nonRowjGRLOWJFA], Relation.ReflTransGen.refl⟩
      | succ k =>
        have hloop : ∀ m (l r : List BinSym),
            (l ++ r).count .a = m → (l ++ r).count .b = m →
            nonRowjGRLOWJFA.StepStar (l, .q2, r) ([], .q2, []) := by
          intro m
          induction m with
          | zero =>
            intro l r ha0 hb0'
            have hlrnil : l ++ r = [] := by
              cases h : l ++ r with
              | nil => rfl
              | cons x xs =>
                rw [h] at ha0 hb0'
                cases x <;> simp_all
            have hl : l = [] := (List.append_eq_nil_iff.mp hlrnil).1
            have hr : r = [] := (List.append_eq_nil_iff.mp hlrnil).2
            subst hl; subst hr
            exact Relation.ReflTransGen.refl
          | succ m ih =>
            intro l r ham hbm
            have hq2_only : ∀ w' ∈ nonRowjGRLOWJFA.activeWords .q2, w' = [.a] := by
              intro w' hw'
              rw [GRLOWJFA.mem_activeWords_iff] at hw'
              obtain ⟨q', hr'⟩ := hw'
              simp only [nonRowjGRLOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hr'
              rcases hr' with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ |
                ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
              rfl
            have hq3_only : ∀ w' ∈ nonRowjGRLOWJFA.activeWords .q3, w' = [.b] := by
              intro w' hw'
              rw [GRLOWJFA.mem_activeWords_iff] at hw'
              obtain ⟨q', hr'⟩ := hw'
              simp only [nonRowjGRLOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hr'
              rcases hr' with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
                ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
              rfl
            obtain ⟨l₁, r₁, hs₁, ha₁, hb₁⟩ := hstep_single .q2 .q3 .a l r
              (by simp [nonRowjGRLOWJFA, nonRowjRules]) hq2_only (List.count_pos_iff.mp (by omega))
            have hbm₁ : (l₁ ++ r₁).count .b = m + 1 := by rw [hb₁ .b (by decide), hbm]
            obtain ⟨l₂, r₂, hs₂, hb₂, ha₂⟩ := hstep_single .q3 .q2 .b l₁ r₁
              (by simp [nonRowjGRLOWJFA, nonRowjRules]) hq3_only (List.count_pos_iff.mp (by omega))
            exact (hs₁.trans hs₂).trans
              (ih l₂ r₂ (by rw [ha₂ .a (by decide)]; omega) (by omega))
        have hma : BinSym.a ∈ w := List.count_pos_iff.mp (by omega)
        obtain ⟨u, v, rfl, hu⟩ := exists_split_first_bin hma
        have hst1 : nonRowjGRLOWJFA.Step ([], .q0, u ++ [.a] ++ v) (u, .q1, v) := by
          simpa only [List.nil_append] using GRLOWJFA.Step.delete (A := nonRowjGRLOWJFA)
            (t := []) (u := u) (x := [.a]) (v := v)
            (by simp [nonRowjGRLOWJFA, nonRowjRules]) (by
              rw [rightNearest_singleton_iff]
              intro w' hw' hinf
              rw [GRLOWJFA.mem_activeWords_iff] at hw'
              obtain ⟨q', hr'⟩ := hw'
              simp only [nonRowjGRLOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hr'
              rcases hr' with ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
                ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
              · exact hu (singleton_infix_iff.mp hinf)
              · obtain ⟨s, t, hst⟩ := hinf
                exact hu (by rw [← hst]; simp))
        have hq1_only : ∀ w' ∈ nonRowjGRLOWJFA.activeWords .q1, w' = [.b] := by
          intro w' hw'
          rw [GRLOWJFA.mem_activeWords_iff] at hw'
          obtain ⟨q', hr'⟩ := hw'
          simp only [nonRowjGRLOWJFA, nonRowjRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr'
          rcases hr' with ⟨h1, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h1, _, _⟩ |
            ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> try cases h1
          rfl
        have huv_a : (u ++ v).count .a = k := by
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at ha ⊢
          omega
        have huv_b : (u ++ v).count .b = k + 1 := by
          rw [ha] at heq
          simp only [List.count_append, List.count_singleton, hab, Bool.false_eq_true,
            ↓reduceIte] at heq ⊢
          omega
        obtain ⟨l₂, r₂, hs₂, hb₂, ha₂⟩ := hstep_single .q1 .q2 .b u v
          (by simp [nonRowjGRLOWJFA, nonRowjRules]) hq1_only (List.count_pos_iff.mp (by omega))
        exact ⟨.q2, by simp [nonRowjGRLOWJFA],
          (Relation.ReflTransGen.head hst1 hs₂).trans
            (hloop k l₂ r₂ (by rw [ha₂ .a (by decide), huv_a]) (by omega))⟩
    · have hw_rep : w = List.replicate w.length BinSym.a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun x hx => ?_⟩
        cases x with
        | a => rfl
        | b => exact absurd (List.count_pos_iff.mpr hx) (by omega)
      rw [hw_rep]
      match hn : w.length with
      | 0 => exact ⟨.q0, by simp [nonRowjGRLOWJFA], Relation.ReflTransGen.refl⟩
      | 1 =>
        refine ⟨.q1, by simp [nonRowjGRLOWJFA], Relation.ReflTransGen.single ?_⟩
        have h := GRLOWJFA.Step.delete (A := nonRowjGRLOWJFA) (p := .q0) (q := .q1)
          (t := []) (u := []) (x := [.a]) (v := [])
          (by simp [nonRowjGRLOWJFA, nonRowjRules])
          (rightNearest_nil (fun _ hw => nonRowjGRLOWJFA.ne_nil_of_mem_activeWords hw) [.a])
        simpa only [nonRowjGRLOWJFA, List.replicate_one, List.nil_append, List.append_nil] using h
      | n + 2 =>
        have hq4 : ∀ k : ℕ,
            nonRowjGRLOWJFA.StepStar ([], .q4, List.replicate k .a) ([], .q4, []) := by
          intro k
          induction k with
          | zero => exact Relation.ReflTransGen.refl
          | succ m ih =>
            rw [List.replicate_succ]
            have hst := GRLOWJFA.Step.delete (A := nonRowjGRLOWJFA) (p := .q4) (q := .q4)
              (t := []) (u := []) (x := [.a]) (v := List.replicate m .a)
              (by simp [nonRowjGRLOWJFA, nonRowjRules])
              (rightNearest_nil (fun _ hw => nonRowjGRLOWJFA.ne_nil_of_mem_activeWords hw) [.a])
            simp only [List.nil_append, List.append_nil, List.singleton_append] at hst
            exact Relation.ReflTransGen.head hst ih
        have hst0 := GRLOWJFA.Step.delete (A := nonRowjGRLOWJFA) (p := .q0) (q := .q4)
          (t := []) (u := []) (x := [.a, .a]) (v := List.replicate n .a)
          (by simp [nonRowjGRLOWJFA, nonRowjRules])
          (rightNearest_nil (fun _ hw => nonRowjGRLOWJFA.ne_nil_of_mem_activeWords hw) [.a, .a])
        have hrep2 : List.replicate (n + 2) BinSym.a = [.a, .a] ++ List.replicate n .a := by
          simp [List.replicate_succ]
        rw [hrep2]
        simp only [List.nil_append, List.append_nil] at hst0
        exact ⟨.q4, by simp [nonRowjGRLOWJFA], Relation.ReflTransGen.head hst0 (hq4 n)⟩

/-- `nonRowjLang` is not accepted by any `ROWJFA` (Beier & Holzer 2019, cited in Section 4). -/
theorem nonRowjLang_not_isROWJ : ¬ IsROWJ nonRowjLang := by
  rw [isROWJ_iff]
  rintro ⟨Q, hfin, A, hA⟩
  have hmem_a : ∀ m : ℕ, List.replicate m BinSym.a ∈ A.accepts := by
    intro m
    rw [hA, mem_nonRowjLang_iff]
    refine Or.inr ?_
    have hab : (BinSym.a == BinSym.b) = false := rfl
    simp [List.count_replicate, hab]
  have hdet_star : ∀ {c c₁ c₂ : Q × List BinSym},
      A.Step c c₁ → A.StepStar c c₂ → c₂.2 = [] → A.StepStar c₁ c₂ := by
    intro c c₁ c₂ hstep hstar hnil
    cases hstar using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hlen := hstep.length_eq
      rw [hnil] at hlen
      simp at hlen
    | @head _ c' hstep' hrest =>
      have : c' = c₁ := hstep'.unique hstep
      rwa [← this]
  have hstep_a : ∀ (r : ℕ), ∃ q : Q, ∀ v : List BinSym,
      A.StepStar (A.start, List.replicate r .a ++ v) (q, v) := by
    intro r
    induction r with
    | zero =>
      exact ⟨A.start, fun v => Relation.ReflTransGen.refl⟩
    | succ r ih =>
      obtain ⟨q, hq⟩ := ih
      have hacc : List.replicate (r + 1) BinSym.a ∈ A.accepts := hmem_a (r + 1)
      rw [ROWJFA.mem_accepts_iff] at hacc
      obtain ⟨qf, _, hstar⟩ := hacc
      have hrep : List.replicate (r + 1) BinSym.a = List.replicate r .a ++ [.a] := by
        rw [List.replicate_succ']
      rw [hrep] at hstar
      have hfrom_q : A.StepStar (q, [.a]) (qf, []) := by
        have hgen : ∀ {c₁ c₂ : Q × List BinSym}, A.StepStar c₁ c₂ →
            ∀ c₃ : Q × List BinSym, A.StepStar c₁ c₃ → c₃.2 = [] → A.StepStar c₂ c₃ := by
          intro c₁ c₂ h12
          induction h12 with
          | refl => intro c₃ h13 _; exact h13
          | tail _ hst ih' =>
            intro c₃ h13 hnil
            exact hdet_star hst (ih' c₃ h13 hnil) hnil
        exact hgen (hq [.a]) (qf, []) hstar rfl
      generalize hc0 : (q, [BinSym.a]) = c₀ at hfrom_q
      cases hfrom_q using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases Prod.mk.inj hc0 with ⟨_, hnil⟩
        simp at hnil
      | @head _ c' hst _ =>
        rw [← hc0] at hst
        generalize hc1 : (q, [BinSym.a]) = c₁ at hst
        cases hst with
        | @jump _ q' a' x y hr _ =>
          rcases Prod.mk.inj hc1 with ⟨rfl, heq⟩
          have hx : x = [] := by
            have := congrArg List.length heq
            simp only [List.length_singleton, List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hx
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨q', fun v => ?_⟩
          have hstep_v : A.Step (q, [.a] ++ v) (q', v) := by
            simpa only [List.nil_append, List.append_nil] using
              ROWJFA.Step.jump (A := A) (x := []) (y := v) hr (by simp)
          have hrepv : List.replicate (r + 1) BinSym.a ++ v =
              List.replicate r .a ++ ([.a] ++ v) := by
            rw [List.replicate_succ', List.append_assoc]
          rw [hrepv]
          exact (hq ([.a] ++ v)).tail hstep_v
  choose f hf using hstep_a
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card Q + 1) => f k.val) hcard
  obtain ⟨i', j', hij, hfij⟩ : ∃ i' j' : ℕ, i' < j' ∧ f i' = f j' := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, hfeq⟩
    · exact ⟨j.val, i.val, hgt, hfeq.symm⟩
  have hjj : List.replicate j' BinSym.a ++ List.replicate j' BinSym.b ∈ A.accepts := by
    rw [hA, mem_nonRowjLang_iff]
    left
    have hab : (BinSym.a == BinSym.b) = false := rfl
    have hba : (BinSym.b == BinSym.a) = false := rfl
    simp [List.count_replicate, hab, hba]
  rw [ROWJFA.mem_accepts_iff] at hjj
  obtain ⟨qf, hqf, hstar_jj⟩ := hjj
  have hfrom_fj : A.StepStar (f j', List.replicate j' BinSym.b) (qf, []) := by
    have hgen : ∀ {c₁ c₂ : Q × List BinSym}, A.StepStar c₁ c₂ →
        ∀ c₃ : Q × List BinSym, A.StepStar c₁ c₃ → c₃.2 = [] → A.StepStar c₂ c₃ := by
      intro c₁ c₂ h12
      induction h12 with
      | refl => intro c₃ h13 _; exact h13
      | tail _ hst ih' =>
        intro c₃ h13 hnil
        exact hdet_star hst (ih' c₃ h13 hnil) hnil
    exact hgen (hf j' (List.replicate j' BinSym.b)) (qf, []) hstar_jj rfl
  have hij_mem : List.replicate i' BinSym.a ++ List.replicate j' BinSym.b ∈ A.accepts := by
    rw [ROWJFA.mem_accepts_iff]
    refine ⟨qf, hqf, (hf i' (List.replicate j' BinSym.b)).trans ?_⟩
    rw [hfij]
    exact hfrom_fj
  rw [hA, mem_nonRowjLang_iff] at hij_mem
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte, hab, hba,
    Bool.false_eq_true] at hij_mem
  omega

/-- **Note (``)**: `ROWJ ⊂ GRCOWJ ∩ GRLOWJ` for every finite alphabet of size
at least `2`. -/
theorem ROWJ_ssubset_GRCOWJ_inter_GRLOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ROWJ α ⊂ GRCOWJ α ∩ GRLOWJ α := by
  refine ⟨ROWJ_subset_GRCOWJ_inter_GRLOWJ, fun hsub => ?_⟩
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hgrc : Language.map f nonRowjLang ∈ GRCOWJ α := by
    rw [mem_GRCOWJ, isGRCOWJ_map_iff, isGRCOWJ_iff]
    exact ⟨NonRowjState, inferInstance, nonRowjGRCOWJFA, nonRowjGRCOWJFA_accepts⟩
  have hgrl : Language.map f nonRowjLang ∈ GRLOWJ α := by
    rw [mem_GRLOWJ]
    apply isGRLOWJ_map f
    rw [isGRLOWJ_iff]
    exact ⟨NonRowjState, inferInstance, nonRowjGRLOWJFA, nonRowjGRLOWJFA_accepts⟩
  have hrowj : Language.map f nonRowjLang ∈ ROWJ α := hsub ⟨hgrc, hgrl⟩
  exact nonRowjLang_not_isROWJ ((isROWJ_map_iff f).mp (mem_ROWJ.mp hrowj))

/-- Left analogue of Note (``): `LOWJ ⊂ GLCOWJ ∩ GLLOWJ` for every finite
alphabet of size at least `2`. -/
theorem LOWJ_ssubset_GLCOWJ_inter_GLLOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    LOWJ α ⊂ GLCOWJ α ∩ GLLOWJ α := by
  refine ⟨LOWJ_subset_GLCOWJ_inter_GLLOWJ, fun hsub => ?_⟩
  obtain ⟨_, hne⟩ := ROWJ_ssubset_GRCOWJ_inter_GRLOWJ hcard
  apply hne
  intro L hL
  have hLR : L.reverse ∈ GLCOWJ α ∩ GLLOWJ α :=
    ⟨mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL.1)),
     mem_GLLOWJ.mpr (isGLLOWJ_reverse_iff.mpr (mem_GRLOWJ.mp hL.2))⟩
  exact mem_ROWJ.mpr (isLOWJ_reverse_iff.mp (mem_LOWJ.mp (hsub hLR)))

/-! ### Example 5 (``): Dyck Language in GRLOWJ -/

/-- The single-state `GRLOWJFA` of Example 5 (``) accepting the Dyck language `D`. -/
def dyckGRLOWJFA : GRLOWJFA BinSym Unit where
  start := ()
  accept := Set.univ
  rules := {⟨(), [.a, .b], ()⟩}
  nonempty_word r hr := by
    simp only [Finset.mem_singleton] at hr
    subst hr
    simp
  deterministic _ _ q₁ q₂ _ _ := Subsingleton.elim q₁ q₂

private lemma dyckLang_insert_ab {u v : List BinSym} (h : u ++ v ∈ dyckLang) :
    u ++ [.a, .b] ++ v ∈ dyckLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  rw [mem_dyckLang_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      hab, hba, Bool.false_eq_true] at h ⊢
    omega
  · intro i
    by_cases h1 : i ≤ u.length
    · have ht : (u ++ [BinSym.a, BinSym.b] ++ v).take i = (u ++ v).take i := by
        rw [List.append_assoc, List.take_append_of_le_length h1, List.take_append_of_le_length h1]
      rw [ht]; exact h.2 i
    · by_cases h2 : i = u.length + 1
      · subst h2
        have ht : (u ++ [BinSym.a, BinSym.b] ++ v).take (u.length + 1) = u ++ [BinSym.a] := by
          rw [List.append_assoc, List.take_append]; simp
        rw [ht]
        have hu := h.2 u.length
        rw [List.take_left] at hu
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
          hab, Bool.false_eq_true]
        omega
      · have ht1 : (u ++ [BinSym.a, BinSym.b] ++ v).take i =
            u ++ [BinSym.a, BinSym.b] ++ v.take (i - (u.length + 2)) := by
          rw [List.take_append, List.take_of_length_le (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil]
        have ht2 : (u ++ v).take (i - 2) = u ++ v.take (i - (u.length + 2)) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          congr 2; omega
        have huv := h.2 (i - 2)
        rw [ht2] at huv
        rw [ht1]
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
          hab, hba, Bool.false_eq_true] at huv ⊢
        omega

private lemma dyckLang_delete_ab {u v : List BinSym} (h : u ++ [.a, .b] ++ v ∈ dyckLang) :
    u ++ v ∈ dyckLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  rw [mem_dyckLang_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      hab, hba, Bool.false_eq_true] at h ⊢
    omega
  · intro i
    by_cases h1 : i ≤ u.length
    · have ht : (u ++ v).take i = (u ++ [BinSym.a, BinSym.b] ++ v).take i := by
        rw [List.append_assoc, List.take_append_of_le_length h1, List.take_append_of_le_length h1]
      rw [ht]; exact h.2 i
    · have h2 := h.2 (i + 2)
      have ht1 : (u ++ [BinSym.a, BinSym.b] ++ v).take (i + 2) =
          u ++ [BinSym.a, BinSym.b] ++ v.take (i - u.length) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
        congr 2; omega
      have ht2 : (u ++ v).take i = u ++ v.take (i - u.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [ht1] at h2
      rw [ht2]
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
        hab, hba, Bool.false_eq_true] at h2 ⊢
      omega

private lemma exists_ab_infix_of_dyck_ne_nil {w : List BinSym} (hw : w ∈ dyckLang) (hne : w ≠ []) :
    [BinSym.a, BinSym.b] <:+: w := by
  rw [mem_dyckLang_iff] at hw
  have hmb : BinSym.b ∈ w := by
    by_contra hnb
    have hcb : w.count .b = 0 := List.count_eq_zero.mpr hnb
    have hca : w.count .a = 0 := by omega
    cases w with
    | nil => exact hne rfl
    | cons x xs =>
      cases x <;> simp at hca hcb
  obtain ⟨u, v, rfl, hu⟩ := exists_split_first_bin hmb
  have hune : u ≠ [] := by
    intro hnil; subst hnil
    have h1 := hw.2 1
    simp at h1
  have hu_last : u.getLast hune = .a := by
    cases h : u.getLast hune with
    | a => rfl
    | b => exact absurd (h ▸ List.getLast_mem hune) hu
  have hu_eq : u = u.dropLast ++ [.a] := by
    rw [← hu_last]
    exact (List.dropLast_append_getLast hune).symm
  refine ⟨u.dropLast, v, ?_⟩
  conv_rhs => rw [hu_eq]
  simp only [List.append_assoc, List.singleton_append]

private lemma exists_first_ab_split {r : List BinSym} (h : [BinSym.a, BinSym.b] <:+: r) :
    ∃ u v : List BinSym, r = u ++ [.a, .b] ++ v ∧ ¬ [BinSym.a, BinSym.b] <:+: u := by
  induction r with
  | nil =>
    obtain ⟨s, t, hst⟩ := h
    have := congrArg List.length hst
    simp at this
  | cons x xs ih =>
    by_cases hhead : ∃ v, x :: xs = [.a, .b] ++ v
    · obtain ⟨v, hv⟩ := hhead
      exact ⟨[], v, hv, by rintro ⟨s, t, hst⟩; have := congrArg List.length hst; simp at this⟩
    · have hxs : [BinSym.a, BinSym.b] <:+: xs := by
        obtain ⟨s, t, hst⟩ := h
        cases s with
        | nil => exact absurd ⟨t, hst.symm⟩ hhead
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hst
          exact ⟨ys, t, hst.2⟩
      obtain ⟨u, v, hxs_eq, hu⟩ := ih hxs
      refine ⟨x :: u, v, by rw [hxs_eq]; rfl, ?_⟩
      rintro ⟨s, t, hst⟩
      cases s with
      | nil =>
        have hv : x :: xs = [.a, .b] ++ (t ++ [.a, .b] ++ v) := by
          rw [hxs_eq]
          have h1 : x :: u = [.a, .b] ++ t := by simpa only [List.nil_append] using hst.symm
          calc x :: (u ++ [.a, .b] ++ v) = (x :: u) ++ [.a, .b] ++ v := rfl
            _ = ([.a, .b] ++ t) ++ [.a, .b] ++ v := by rw [h1]
            _ = [.a, .b] ++ (t ++ [.a, .b] ++ v) := by simp only [List.append_assoc]
        exact hhead ⟨t ++ [.a, .b] ++ v, hv⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at hst
        exact hu ⟨ys, t, hst.2⟩

private lemma rightNearest_ab_of_not_infix {u : List BinSym}
    (hno : ¬ [BinSym.a, BinSym.b] <:+: u) :
    RightNearest (dyckGRLOWJFA.activeWords ()) u [.a, .b] := by
  rw [rightNearest_iff]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [GRLOWJFA.mem_activeWords_iff] at hw
    obtain ⟨_, hr⟩ := hw
    simp only [dyckGRLOWJFA, Finset.mem_singleton, JumpingRule.mk.injEq] at hr
    rcases hr with ⟨_, rfl, _⟩
    exact hno
  · intro u₁ u₂ x₁ x₂ hu₂ hx₁ _ hx heq
    cases x₁ with
    | nil => exact hx₁ rfl
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [List.singleton_append, List.cons.injEq] at hx
        rcases hx with ⟨rfl, _⟩
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hu₂_len : u₂.length = 1 := by omega
        obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hu₂_len
        simp at heq
      | cons c₂ cs₂ =>
        have hlen := congrArg List.length heq
        have hpos : 0 < u₂.length := List.length_pos_of_ne_nil hu₂
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega

/-- **Example 5 (``)**: The single-state `GRLOWJFA` `dyckGRLOWJFA` accepts the Dyck
language `dyckLang`. -/
theorem dyckGRLOWJFA_accepts : dyckGRLOWJFA.accepts = dyckLang := by
  ext w
  rw [GRLOWJFA.mem_accepts_iff]
  constructor
  · rintro ⟨_, _, hs⟩
    have hinv : ∀ c₁ c₂ : List BinSym × Unit × List BinSym, dyckGRLOWJFA.StepStar c₁ c₂ →
        (c₁.1 ++ c₁.2.2 ∈ dyckLang ↔ c₂.1 ++ c₂.2.2 ∈ dyckLang) := by
      intro c₁ c₂ hstar
      induction hstar with
      | refl => exact Iff.rfl
      | @tail b c _ hst ih =>
        rw [ih]
        cases hst with
        | @delete _ _ t u x v hr _ =>
          simp only [dyckGRLOWJFA, Finset.mem_singleton, JumpingRule.mk.injEq] at hr
          rcases hr with ⟨_, rfl, _⟩
          have heq1 : t ++ (u ++ [.a, .b] ++ v) = (t ++ u) ++ [.a, .b] ++ v := by
            simp only [List.append_assoc]
          rw [heq1]
          exact ⟨dyckLang_delete_ab, dyckLang_insert_ab⟩
        | @wrap _ x y _ _ =>
          simp only [List.nil_append]
    have h := (hinv _ _ hs).mpr nil_mem_dyckLang
    simpa only [List.nil_append] using h
  · intro hw
    suffices ∀ n (l r : List BinSym), (l ++ r).length ≤ n → l ++ r ∈ dyckLang →
        dyckGRLOWJFA.StepStar (l, (), r) ([], (), []) from
      ⟨(), trivial, this w.length [] w (by simp) hw⟩
    intro n
    induction n with
    | zero =>
      intro l r hlen _
      simp only [List.length_append] at hlen
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl; subst hr
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro l r hlen hlr
      by_cases hnil : l ++ r = []
      · have hl : l = [] := (List.append_eq_nil_iff.mp hnil).1
        have hr : r = [] := (List.append_eq_nil_iff.mp hnil).2
        subst hl; subst hr
        exact Relation.ReflTransGen.refl
      · by_cases hab : [BinSym.a, BinSym.b] <:+: r
        · obtain ⟨u, v, rfl, hno⟩ := exists_first_ab_split hab
          have hst : dyckGRLOWJFA.Step (l, (), u ++ [.a, .b] ++ v) (l ++ u, (), v) :=
            GRLOWJFA.Step.delete (Finset.mem_singleton_self _) (rightNearest_ab_of_not_infix hno)
          have hlr' : (l ++ u) ++ v ∈ dyckLang := by
            apply dyckLang_delete_ab
            simpa only [List.append_assoc] using hlr
          have hlen' : ((l ++ u) ++ v).length ≤ n := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          exact Relation.ReflTransGen.head hst (ih (l ++ u) v hlen' hlr')
        · have hlne : l ≠ [] := by
            intro hl; subst hl
            exact hab (exists_ab_infix_of_dyck_ne_nil (by simpa using hlr) (by simpa using hnil))
          have hwrap : dyckGRLOWJFA.Step (l, (), r) ([], (), l ++ r) := by
            apply GRLOWJFA.Step.wrap hlne
            intro w' hw'
            rw [GRLOWJFA.mem_activeWords_iff] at hw'
            obtain ⟨_, hr'⟩ := hw'
            simp only [dyckGRLOWJFA, Finset.mem_singleton, JumpingRule.mk.injEq] at hr'
            rcases hr' with ⟨_, rfl, _⟩
            exact hab
          have hab' : [BinSym.a, BinSym.b] <:+: l ++ r := exists_ab_infix_of_dyck_ne_nil hlr hnil
          obtain ⟨u, v, hlr_eq, hno⟩ := exists_first_ab_split hab'
          have hdel : dyckGRLOWJFA.Step ([], (), l ++ r) (u, (), v) := by
            rw [hlr_eq]
            simpa only [List.nil_append] using GRLOWJFA.Step.delete (A := dyckGRLOWJFA)
              (t := []) (u := u) (x := [.a, .b]) (v := v) (Finset.mem_singleton_self _)
              (rightNearest_ab_of_not_infix hno)
          have huv : u ++ v ∈ dyckLang := by
            rw [hlr_eq] at hlr
            exact dyckLang_delete_ab hlr
          have hlen' : (u ++ v).length ≤ n := by
            rw [hlr_eq] at hlen
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          exact Relation.ReflTransGen.head hwrap
            (Relation.ReflTransGen.head hdel (ih u v hlen' huv))

/-- **Example 5 (``)**: The Dyck language belongs to `GRLOWJ`. -/
theorem dyckLang_isGRLOWJ : IsGRLOWJ dyckLang := by
  rw [isGRLOWJ_iff]
  exact ⟨Unit, inferInstance, dyckGRLOWJFA, dyckGRLOWJFA_accepts⟩

end Papers.arxiv_2106_03852
