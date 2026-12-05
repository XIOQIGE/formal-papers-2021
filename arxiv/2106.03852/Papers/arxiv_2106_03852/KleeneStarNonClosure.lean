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

public import Papers.arxiv_2106_03852.ChomskyHierarchy
import Papers.arxiv_2106_03852.NonGRCOWJ
import Mathlib.Tactic.Linarith


/-!
# Example 8 (``) and Non-Closure under Kleene Star (Proposition 7)

This module formalizes Example 8 (``) and Proposition 7 from Section 7
(``) of `arXiv:2106.03852`, constructing `L_{ab}`, proving `c L_{ab} ∈ GRCOWJ`,
and proving `(c L_{ab})^* ∉ GRCOWJ` (together with its `GLCOWJ` dual).

## Main definitions

- `abGRCOWJFA`, `labLang`: the 2-state `GRCOWJFA` and language `L_{ab}` of Example 8 (``).
- `cLabGRCOWJFA`, `cLabLang`: the 4-state `GRCOWJFA` accepting `c L_{ab}`.

## Main results

- `anbn_mem_labLang`, `labLang_count_a_eq_b`, `labLang_isGRCOWJ` (Example 8, ``).
- `cLabLang_isGRCOWJ`, `cLabStar_not_isGRCOWJ`, `GRCOWJ_not_closed_kstar`,
  `GLCOWJ_not_closed_kstar` (Proposition 7).
-/

public section

namespace Papers.arxiv_2106_03852

open scoped Computability

universe u v

/-! ### Helper Lemmas for `Language` Operations under `map` and `reverse` -/

/-- Mapping along an injective function distributes over language intersection. -/
theorem language_map_inf {α : Type u} {β : Type v} (f : α ↪ β) (L₁ L₂ : Language α) :
    Language.map f (L₁ ⊓ L₂) = Language.map f L₁ ⊓ Language.map f L₂ := by
  ext w
  change w ∈ Language.map f (L₁ ⊓ L₂) ↔ w ∈ Language.map f L₁ ∧ w ∈ Language.map f L₂
  simp only [mem_language_map_iff]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨u, h1, rfl⟩, ⟨u, h2, rfl⟩⟩
  · rintro ⟨⟨u₁, h1, rfl⟩, ⟨u₂, h2, heq⟩⟩
    have : u₂ = u₁ := List.map_injective_iff.mpr f.injective heq
    subst this
    exact ⟨u₂, ⟨h1, h2⟩, rfl⟩

/-- Mapping distributes over language concatenation. -/
theorem language_map_mul {α : Type u} {β : Type v} (f : α → β) (L₁ L₂ : Language α) :
    Language.map f (L₁ * L₂) = Language.map f L₁ * Language.map f L₂ := by
  ext w
  simp only [mem_language_map_iff, Language.mem_mul]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x.map f, ⟨x, hx, rfl⟩, y.map f, ⟨y, hy, rfl⟩, List.map_append.symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x ++ y, ⟨x, hx, y, hy, rfl⟩, List.map_append⟩

/-- Mapping commutes with Kleene star. -/
theorem language_map_kstar {α : Type u} {β : Type v} (f : α → β) (L : Language α) :
    Language.map f (L∗) = (Language.map f L)∗ := by
  ext w
  simp only [mem_language_map_iff, Language.mem_kstar]
  constructor
  · rintro ⟨u, ⟨S, rfl, hS⟩, rfl⟩
    refine ⟨S.map (List.map f), ?_, ?_⟩
    · simp [List.map_flatten]
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact ⟨s, hS s hs, rfl⟩
  · rintro ⟨T, rfl, hT⟩
    have hlift : ∀ L₀ : List (List β), (∀ x ∈ L₀, ∃ y ∈ L, y.map f = x) →
        ∃ S : List (List α), S.flatten.map f = L₀.flatten ∧ ∀ y ∈ S, y ∈ L := by
      intro L₀
      induction L₀ with
      | nil => intro _; exact ⟨[], rfl, by simp⟩
      | cons t ts ih =>
        intro h
        obtain ⟨y, hy, rfl⟩ := h t List.mem_cons_self
        obtain ⟨S, hS_eq, hS⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        refine ⟨y :: S, ?_, ?_⟩
        · simp [List.flatten_cons, List.map_append, hS_eq]
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy
          · exact hS z hz'
    obtain ⟨S, hS_eq, hS⟩ := hlift T hT
    exact ⟨S.flatten, ⟨S, rfl, hS⟩, hS_eq⟩

/-- Language reversal distributes over intersection. -/
theorem language_reverse_inf {α : Type u} (L₁ L₂ : Language α) :
    (L₁ ⊓ L₂).reverse = L₁.reverse ⊓ L₂.reverse := by
  ext w
  rfl

/-- Language reversal anti-distributes over concatenation. -/
theorem language_reverse_mul {α : Type u} (L₁ L₂ : Language α) :
    (L₁ * L₂).reverse = L₂.reverse * L₁.reverse := by
  ext w
  simp only [Language.mem_reverse, Language.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y.reverse, by simpa [Language.mem_reverse] using hy,
      x.reverse, by simpa [Language.mem_reverse] using hx, ?_⟩
    rw [← List.reverse_append, h, List.reverse_reverse]
  · rintro ⟨y, hy, x, hx, h⟩
    refine ⟨x.reverse, hx, y.reverse, hy, ?_⟩
    rw [← List.reverse_append, h]

/-- Language reversal commutes with Kleene star. -/
theorem language_reverse_kstar {α : Type u} (L : Language α) :
    (L∗).reverse = (L.reverse)∗ := by
  ext w
  simp only [Language.mem_reverse, Language.mem_kstar]
  constructor
  · rintro ⟨S, hS_eq, hS⟩
    refine ⟨(S.map List.reverse).reverse, ?_, ?_⟩
    · rw [← List.reverse_flatten, ← hS_eq, List.reverse_reverse]
    · intro x hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      simpa [Language.mem_reverse] using hS s hs
  · rintro ⟨S, hS_eq, hS⟩
    refine ⟨(S.map List.reverse).reverse, ?_, ?_⟩
    · rw [← List.reverse_flatten, ← hS_eq]
    · intro x hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact hS s hs


/-! ### Example 7 (``): The Language `L_{ab}` -/

/-- States for Example 7 (``). -/
inductive AbState
  /-- Initial accepting state `q₀`. -/
  | q0
  /-- Accepting state `q₁`. -/
  | q1
  deriving DecidableEq, Repr

/-- `Fintype` instance for `AbState`. -/
instance : Fintype AbState where
  elems := {.q0, .q1}
  complete x := by cases x <;> simp

private def abRules : Finset (JumpingRule BinSym AbState) :=
  {⟨.q0, [.a, .b], .q1⟩, ⟨.q1, [.b, .a], .q0⟩}

/-- The 2-state `GRCOWJFA` of Example 7 (``). -/
def abGRCOWJFA : GRCOWJFA BinSym AbState where
  start := .q0
  accept := {.q0, .q1}
  rules := abRules
  nonempty_word r hr := by
    simp only [abRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  deterministic p x q₁ q₂ h1 h2 := by
    simp only [abRules, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ <;> simp_all

/-- The language `L_{ab} = L_{GRC}(abGRCOWJFA)` of Example 7 (``). -/
def labLang : Language BinSym := abGRCOWJFA.accepts

/-- `L_{ab} ∈ GRCOWJ` (Example 7, ``). -/
theorem labLang_isGRCOWJ : IsGRCOWJ labLang := by
  rw [isGRCOWJ_iff]
  exact ⟨AbState, inferInstance, abGRCOWJFA, rfl⟩

private lemma not_pair_infix_replicate {α : Type*} {a b : α} (hab : a ≠ b) (k : ℕ) :
    ¬ [a, b] <:+: List.replicate k a := by
  rintro ⟨s, t, hst⟩
  have hmem : b ∈ List.replicate k a := by
    rw [← hst]
    simp
  exact hab (List.mem_replicate.mp hmem).2.symm

private lemma rightNearest_replicate_pair {α : Type*} {S : Set (List α)} {a b : α}
    (hab : a ≠ b) (hS : ∀ w ∈ S, w = [a, b]) (k : ℕ) :
    RightNearest S (List.replicate k a) [a, b] := by
  rw [rightNearest_iff]
  refine ⟨fun w hw => (hS w hw) ▸ not_pair_infix_replicate hab k, ?_⟩
  intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq
  cases x₁ with
  | nil => exact hx₁ rfl
  | cons c cs =>
    cases cs with
    | nil =>
      have hlen := congrArg List.length heq
      have hu₂_pos : 0 < u₂.length := List.length_pos_of_ne_nil hu₂
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hu₂_len : u₂.length = 1 := by omega
      obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hu₂_len
      simp only [List.singleton_append, List.cons.injEq] at heq
      rcases heq with ⟨_, rfl, _⟩
      have hcx : c = a := by
        cases x₂ with
        | nil => simp at hx
        | cons _ _ => exact (List.cons.inj hx).1.symm
      exact hab hcx.symm
    | cons _ _ =>
      have hlen := congrArg List.length heq
      have hu₂_pos : 0 < u₂.length := List.length_pos_of_ne_nil hu₂
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega

/-- **Example 7 (``)**: `a^n b^n ∈ L_{ab}` for every `n ≥ 0`. -/
theorem anbn_mem_labLang (n : ℕ) :
    List.replicate n BinSym.a ++ List.replicate n BinSym.b ∈ labLang := by
  rw [labLang, GRCOWJFA.mem_accepts_iff]
  have hrun : ∀ n : ℕ, ∃ qf ∈ abGRCOWJFA.accept,
      abGRCOWJFA.StepStar (.q0, List.replicate n .a ++ List.replicate n .b) (qf, []) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact ⟨.q0, by simp [abGRCOWJFA], Relation.ReflTransGen.refl⟩
      | 1 =>
        refine ⟨.q1, by simp [abGRCOWJFA], Relation.ReflTransGen.single ?_⟩
        simpa using abGRCOWJFA.step_prepend (p := .q0) (q := .q1) (x := [.a, .b]) (y := [])
          (by simp [abGRCOWJFA, abRules])
      | m + 2 =>
        have hact0 : ∀ w ∈ abGRCOWJFA.activeWords .q0, w = [.a, .b] := by
          intro w hw
          obtain ⟨_, hr⟩ := (GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mp hw
          simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩
          · rfl
          · cases h0
        have hact1 : ∀ w ∈ abGRCOWJFA.activeWords .q1, w = [.b, .a] := by
          intro w hw
          obtain ⟨_, hr⟩ := (GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mp hw
          simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          rcases hr with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩
          · cases h0
          · rfl
        have h1 : abGRCOWJFA.Step (.q0, List.replicate (m + 2) .a ++ List.replicate (m + 2) .b)
            (.q1, List.replicate (m + 1) .b ++ List.replicate (m + 1) .a) := by
          have hsrc : List.replicate (m + 2) BinSym.a ++ List.replicate (m + 2) BinSym.b =
              List.replicate (m + 1) .a ++ [.a, .b] ++ List.replicate (m + 1) .b := by
            rw [List.replicate_succ' (n := m + 1) (a := BinSym.a),
              List.replicate_succ (n := m + 1) (a := BinSym.b)]
            simp [List.append_assoc]
          rw [hsrc]
          exact GRCOWJFA.Step.jump (by simp [abGRCOWJFA, abRules])
            (rightNearest_replicate_pair (by decide) hact0 (m + 1))
        have h2 : abGRCOWJFA.Step (.q1, List.replicate (m + 1) .b ++ List.replicate (m + 1) .a)
            (.q0, List.replicate m .a ++ List.replicate m .b) := by
          have hsrc : List.replicate (m + 1) BinSym.b ++ List.replicate (m + 1) BinSym.a =
              List.replicate m .b ++ [.b, .a] ++ List.replicate m .a := by
            rw [List.replicate_succ' (n := m) (a := BinSym.b),
              List.replicate_succ (n := m) (a := BinSym.a)]
            simp [List.append_assoc]
          rw [hsrc]
          exact GRCOWJFA.Step.jump (by simp [abGRCOWJFA, abRules])
            (rightNearest_replicate_pair (by decide) hact1 m)
        obtain ⟨qf, hqf, hrest⟩ := ih m (by omega)
        exact ⟨qf, hqf, Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 hrest)⟩
  exact hrun n

/-- Every word accepted by `abGRCOWJFA` has equal counts of `a` and `b`. -/
theorem labLang_count_a_eq_b {w : List BinSym} (hw : w ∈ labLang) :
    w.count .a = w.count .b := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  rw [labLang, GRCOWJFA.mem_accepts_iff] at hw
  obtain ⟨qf, _, hs⟩ := hw
  have hinv : ∀ c₁ c₂ : AbState × List BinSym, abGRCOWJFA.StepStar c₁ c₂ →
      c₂.2 = [] → c₁.2.count .a = c₁.2.count .b := by
    intro c₁ c₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hnil; simp [hnil]
    | @head c₁ c₂ hst _ ih =>
      intro hnil
      have h2 := ih hnil
      cases hst with
      | @jump p q u x v hr _ =>
        simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        dsimp only at h2 ⊢
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
            ↓reduceIte, hab, hba, Bool.false_eq_true] at h2 ⊢
          omega
  exact hinv (.q0, w) (qf, []) hs rfl

/-! ### Proposition 7: `c L_{ab} ∈ GRCOWJ` and `(c L_{ab})^* ∉ GRCOWJ` -/

/-- States for the 4-state `GRCOWJFA` accepting `c L_{ab}`. -/
inductive CLabState
  /-- Initial state `s₀` expecting a leading `c`. -/
  | s0
  /-- Mirror of `AbState.q0`. -/
  | q0
  /-- Mirror of `AbState.q1`. -/
  | q1
  /-- Non-accepting sink state. -/
  | dead
  deriving DecidableEq, Repr

/-- `Fintype` instance for `CLabState`. -/
instance : Fintype CLabState where
  elems := {.s0, .q0, .q1, .dead}
  complete x := by cases x <;> simp

private def cLabRules : Finset (JumpingRule TriSym CLabState) :=
  {⟨.s0, [.c], .q0⟩, ⟨.s0, [.a], .dead⟩, ⟨.s0, [.b], .dead⟩,
   ⟨.q0, [.a, .b], .q1⟩, ⟨.q0, [.c], .dead⟩,
   ⟨.q1, [.b, .a], .q0⟩, ⟨.q1, [.c], .dead⟩}

/-- The 4-state `GRCOWJFA` accepting `c L_{ab}`. -/
def cLabGRCOWJFA : GRCOWJFA TriSym CLabState where
  start := .s0
  accept := {.q0, .q1}
  rules := cLabRules
  nonempty_word r hr := by
    simp only [cLabRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  deterministic p x q₁ q₂ h1 h2 := by
    simp only [cLabRules, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
      ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ <;> simp_all

/-- The language `c L_{ab}` over `TriSym`. -/
def cLabLang : Language TriSym :=
  ({[TriSym.c]} : Language TriSym) * Language.map binToTri labLang

private def fromAbState : AbState → CLabState
  | .q0 => .q0
  | .q1 => .q1

private def toAbState : CLabState → AbState
  | .q1 => .q1
  | _ => .q0

private lemma cLabGRCOWJFA_dead_no_step {w : List TriSym} {c : CLabState × List TriSym}
    (h : cLabGRCOWJFA.Step (.dead, w) c) : False := by
  cases h with
  | @jump _ _ _ _ _ hr _ =>
    simp only [cLabGRCOWJFA, cLabRules, Finset.mem_insert, Finset.mem_singleton,
      JumpingRule.mk.injEq] at hr
    rcases hr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
      ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0

private lemma cLabGRCOWJFA_dead_not_acc {w : List TriSym} {qf : CLabState}
    (hqf : qf ∈ cLabGRCOWJFA.accept) (h : cLabGRCOWJFA.StepStar (.dead, w) (qf, [])) : False := by
  rcases Relation.ReflTransGen.cases_head h with hEq | ⟨_, hst, _⟩
  · have hq : CLabState.dead = qf := (Prod.mk.inj hEq).1
    rw [← hq] at hqf
    simp [cLabGRCOWJFA] at hqf
  · exact cLabGRCOWJFA_dead_no_step hst

/-- Any ternary word avoiding `TriSym.c` is the image of a binary word under `binToTri`. -/
theorem exists_map_binToTri_of_not_mem_c (w : List TriSym) (hc : TriSym.c ∉ w) :
    ∃ w₀ : List BinSym, w₀.map binToTri = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    have hxs : TriSym.c ∉ xs := fun h => hc (List.mem_cons_of_mem _ h)
    obtain ⟨xs₀, rfl⟩ := ih hxs
    cases x with
    | a => exact ⟨.a :: xs₀, rfl⟩
    | b => exact ⟨.b :: xs₀, rfl⟩
    | c => exact absurd List.mem_cons_self hc

private lemma binToTri_a : binToTri BinSym.a = TriSym.a := rfl

private lemma binToTri_b : binToTri BinSym.b = TriSym.b := rfl

private lemma binToTri_ne_c (x : BinSym) : binToTri x ≠ TriSym.c := by
  cases x <;> decide

/-- Counting `TriSym.a` in `w.map binToTri` agrees with counting `BinSym.a` in `w`. -/
theorem count_map_binToTri_a (w : List BinSym) : (w.map binToTri).count .a = w.count .a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [binToTri_a, binToTri_b, ih]

/-- Counting `TriSym.b` in `w.map binToTri` agrees with counting `BinSym.b` in `w`. -/
theorem count_map_binToTri_b (w : List BinSym) : (w.map binToTri).count .b = w.count .b := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [binToTri_a, binToTri_b, ih]

/-- The image of any binary word under `binToTri` contains no `TriSym.c`. -/
theorem not_mem_c_map_binToTri (w : List BinSym) : TriSym.c ∉ w.map binToTri := by
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact binToTri_ne_c x hx

/-- `cLabGRCOWJFA` accepts `c L_{ab}`. -/
theorem cLabGRCOWJFA_accepts : cLabGRCOWJFA.accepts = cLabLang := by
  ext w
  rw [GRCOWJFA.mem_accepts_iff, cLabLang, Language.mem_mul]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    rcases Relation.ReflTransGen.cases_head hs with hEq | ⟨⟨q₁, w₁⟩, hst0, hrest⟩
    · have hq : CLabState.s0 = qf := (Prod.mk.inj hEq).1
      rw [← hq] at hqf
      simp [cLabGRCOWJFA] at hqf
    · cases hst0 with
      | @jump _ _ u x v hr hnear =>
        have hu_nil : u = [] := by
          cases u with
          | nil => rfl
          | cons d ds =>
            exfalso
            apply (rightNearest_iff.mp hnear).1 [d]
            · rw [GRCOWJFA.mem_activeWords_iff]
              cases d with
              | a => exact ⟨.dead, by simp [cLabGRCOWJFA, cLabRules]⟩
              | b => exact ⟨.dead, by simp [cLabGRCOWJFA, cLabRules]⟩
              | c => exact ⟨.q0, by simp [cLabGRCOWJFA, cLabRules]⟩
            · exact ⟨[], ds, rfl⟩
        subst hu_nil
        simp only [List.nil_append, List.append_nil] at hrest ⊢
        simp only [cLabGRCOWJFA, cLabRules, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
          ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · have hpull : ∀ (c : CLabState × List TriSym),
              cLabGRCOWJFA.StepStar c (qf, []) → (c.1 = .q0 ∨ c.1 = .q1) →
              ∃ z₀ : List BinSym, z₀.map binToTri = c.2 ∧
                abGRCOWJFA.StepStar (toAbState c.1, z₀) (toAbState qf, []) := by
            intro c hstar
            induction hstar using Relation.ReflTransGen.head_induction_on with
            | refl =>
              intro _
              exact ⟨[], rfl, Relation.ReflTransGen.refl⟩
            | @head c₁ c₂ hst htail ih =>
              intro hc1
              cases hst with
              | @jump p q u' x' v' hr' hnear' =>
                dsimp only at hc1 ih ⊢
                simp only [cLabGRCOWJFA, cLabRules, Finset.mem_insert, Finset.mem_singleton,
                  JumpingRule.mk.injEq] at hr'
                rcases hc1 with rfl | rfl
                · rcases hr' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ |
                    ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> try cases h0
                  · obtain ⟨z₀, hz₀, hrun₀⟩ := ih (Or.inr rfl)
                    have hnoc : TriSym.c ∉ v' ++ u' := by
                      rw [← hz₀]; exact not_mem_c_map_binToTri z₀
                    have hnoc_v : TriSym.c ∉ v' := fun h => hnoc (List.mem_append_left _ h)
                    have hnoc_u : TriSym.c ∉ u' := fun h => hnoc (List.mem_append_right _ h)
                    obtain ⟨u₀, rfl⟩ := exists_map_binToTri_of_not_mem_c u' hnoc_u
                    obtain ⟨v₀, rfl⟩ := exists_map_binToTri_of_not_mem_c v' hnoc_v
                    have hz₀_eq : z₀ = v₀ ++ u₀ :=
                      List.map_injective_iff.mpr binToTri.injective
                        (by simpa [List.map_append] using hz₀)
                    subst hz₀_eq
                    have hnear₀ : RightNearest (abGRCOWJFA.activeWords .q0) u₀ [.a, .b] := by
                      rw [rightNearest_iff]
                      refine ⟨fun y hy hinf => ?_, fun u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq => ?_⟩
                      · obtain ⟨q', hq'⟩ := (GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mp hy
                        simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
                          JumpingRule.mk.injEq] at hq'
                        rcases hq' with ⟨_, rfl, _⟩ | ⟨h0, _, _⟩
                        · exact (rightNearest_iff.mp hnear').1 [.a, .b]
                            ((GRCOWJFA.mem_activeWords_iff cLabGRCOWJFA).mpr
                              ⟨.q1, by simp [cLabGRCOWJFA, cLabRules]⟩)
                            (by obtain ⟨s, t, hst⟩ := hinf
                                refine ⟨s.map binToTri, t.map binToTri, ?_⟩
                                simpa [List.map_append, binToTri_a, binToTri_b] using
                                  congrArg (List.map binToTri) hst)
                        · cases h0
                      · apply (rightNearest_iff.mp hnear').2 (u₁.map binToTri) (u₂.map binToTri)
                          (x₁.map binToTri) (x₂.map binToTri)
                          (by simpa using hu₂) (by simpa using hx₁)
                          (by rw [← List.map_append, hu])
                          (by simpa [List.map_append, binToTri_a, binToTri_b] using
                            congrArg (List.map binToTri) hx)
                        simpa [List.map_append, binToTri_a, binToTri_b] using
                          congrArg (List.map binToTri) heq
                    have hstep₀ : abGRCOWJFA.Step (.q0, u₀ ++ [.a, .b] ++ v₀) (.q1, v₀ ++ u₀) :=
                      GRCOWJFA.Step.jump (by simp [abGRCOWJFA, abRules]) hnear₀
                    refine ⟨u₀ ++ [.a, .b] ++ v₀, ?_,
                      by simpa [toAbState] using
                        Relation.ReflTransGen.head hstep₀ (by simpa [toAbState] using hrun₀)⟩
                    simp [List.map_append, binToTri_a, binToTri_b]
                  · exact False.elim (cLabGRCOWJFA_dead_not_acc hqf htail)
                · rcases hr' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
                    ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> try cases h0
                  · obtain ⟨z₀, hz₀, hrun₀⟩ := ih (Or.inl rfl)
                    have hnoc : TriSym.c ∉ v' ++ u' := by
                      rw [← hz₀]; exact not_mem_c_map_binToTri z₀
                    have hnoc_v : TriSym.c ∉ v' := fun h => hnoc (List.mem_append_left _ h)
                    have hnoc_u : TriSym.c ∉ u' := fun h => hnoc (List.mem_append_right _ h)
                    obtain ⟨u₀, rfl⟩ := exists_map_binToTri_of_not_mem_c u' hnoc_u
                    obtain ⟨v₀, rfl⟩ := exists_map_binToTri_of_not_mem_c v' hnoc_v
                    have hz₀_eq : z₀ = v₀ ++ u₀ :=
                      List.map_injective_iff.mpr binToTri.injective
                        (by simpa [List.map_append] using hz₀)
                    subst hz₀_eq
                    have hnear₀ : RightNearest (abGRCOWJFA.activeWords .q1) u₀ [.b, .a] := by
                      rw [rightNearest_iff]
                      refine ⟨fun y hy hinf => ?_, fun u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq => ?_⟩
                      · obtain ⟨q', hq'⟩ := (GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mp hy
                        simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
                          JumpingRule.mk.injEq] at hq'
                        rcases hq' with ⟨h0, _, _⟩ | ⟨_, rfl, _⟩
                        · cases h0
                        · exact (rightNearest_iff.mp hnear').1 [.b, .a]
                            ((GRCOWJFA.mem_activeWords_iff cLabGRCOWJFA).mpr
                              ⟨.q0, by simp [cLabGRCOWJFA, cLabRules]⟩)
                            (by obtain ⟨s, t, hst⟩ := hinf
                                refine ⟨s.map binToTri, t.map binToTri, ?_⟩
                                simpa [List.map_append, binToTri_a, binToTri_b] using
                                  congrArg (List.map binToTri) hst)
                      · apply (rightNearest_iff.mp hnear').2 (u₁.map binToTri) (u₂.map binToTri)
                          (x₁.map binToTri) (x₂.map binToTri)
                          (by simpa using hu₂) (by simpa using hx₁)
                          (by rw [← List.map_append, hu])
                          (by simpa [List.map_append, binToTri_a, binToTri_b] using
                            congrArg (List.map binToTri) hx)
                        simpa [List.map_append, binToTri_a, binToTri_b] using
                          congrArg (List.map binToTri) heq
                    have hstep₀ : abGRCOWJFA.Step (.q1, u₀ ++ [.b, .a] ++ v₀) (.q0, v₀ ++ u₀) :=
                      GRCOWJFA.Step.jump (by simp [abGRCOWJFA, abRules]) hnear₀
                    refine ⟨u₀ ++ [.b, .a] ++ v₀, ?_,
                      by simpa [toAbState] using
                        Relation.ReflTransGen.head hstep₀ (by simpa [toAbState] using hrun₀)⟩
                    simp [List.map_append, binToTri_a, binToTri_b]
                  · exact False.elim (cLabGRCOWJFA_dead_not_acc hqf htail)
          obtain ⟨v₀, hv₀, hrun₀⟩ := hpull (.q0, v) hrest (Or.inl rfl)
          refine ⟨[.c], rfl, v, ?_, rfl⟩
          rw [mem_language_map_iff]
          refine ⟨v₀, ?_, hv₀⟩
          rw [labLang, GRCOWJFA.mem_accepts_iff]
          exact ⟨toAbState qf, by cases qf <;> simp [abGRCOWJFA, toAbState], hrun₀⟩
        · exact False.elim (cLabGRCOWJFA_dead_not_acc hqf hrest)
        · exact False.elim (cLabGRCOWJFA_dead_not_acc hqf hrest)
        · cases h0
        · cases h0
        · cases h0
        · cases h0
  · rintro ⟨_, rfl, _, hmap, rfl⟩
    rw [mem_language_map_iff] at hmap
    obtain ⟨w₀, hw₀, rfl⟩ := hmap
    rw [labLang, GRCOWJFA.mem_accepts_iff] at hw₀
    obtain ⟨qf, _, hrun⟩ := hw₀
    have hpush : ∀ c₁ c₂ : AbState × List BinSym, abGRCOWJFA.StepStar c₁ c₂ →
        cLabGRCOWJFA.StepStar (fromAbState c₁.1, c₁.2.map binToTri)
          (fromAbState c₂.1, c₂.2.map binToTri) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hst ih =>
        apply ih.tail
        cases hst with
        | @jump p q u x v hr hnear =>
          simp only [abGRCOWJFA, abRules, Finset.mem_insert, Finset.mem_singleton,
            JumpingRule.mk.injEq] at hr
          have hlift_near : ∀ (p' : AbState) (x' : List BinSym),
              RightNearest (abGRCOWJFA.activeWords p') u x' →
              RightNearest (cLabGRCOWJFA.activeWords (fromAbState p'))
                (u.map binToTri) (x'.map binToTri) := by
            intro p' x' hn
            rw [rightNearest_iff]
            refine ⟨fun y hy hinf => ?_, fun u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq => ?_⟩
            · obtain ⟨q', hq'⟩ := (GRCOWJFA.mem_activeWords_iff cLabGRCOWJFA).mp hy
              simp only [cLabGRCOWJFA, cLabRules, Finset.mem_insert, Finset.mem_singleton,
                JumpingRule.mk.injEq] at hq'
              have hc_not : ¬ [TriSym.c] <:+: u.map binToTri := by
                rintro ⟨s, t, hst⟩
                exact not_mem_c_map_binToTri u (by rw [← hst]; simp)
              cases p' with
              | q0 =>
                rcases hq' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ |
                  ⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> try cases h0
                · obtain ⟨s, t, hst⟩ := hinf
                  have hnoc_s : TriSym.c ∉ s := fun h =>
                    not_mem_c_map_binToTri u (by rw [← hst]; simp [h])
                  have hnoc_t : TriSym.c ∉ t := fun h =>
                    not_mem_c_map_binToTri u (by rw [← hst]; simp [h])
                  obtain ⟨s₀, rfl⟩ := exists_map_binToTri_of_not_mem_c s hnoc_s
                  obtain ⟨t₀, rfl⟩ := exists_map_binToTri_of_not_mem_c t hnoc_t
                  have hu_eq : s₀ ++ [.a, .b] ++ t₀ = u :=
                    List.map_injective_iff.mpr binToTri.injective
                      (by simpa [List.map_append, binToTri_a, binToTri_b] using hst)
                  exact (rightNearest_iff.mp hn).1 [.a, .b]
                    ((GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mpr
                      ⟨.q1, by simp [abGRCOWJFA, abRules]⟩)
                    ⟨s₀, t₀, hu_eq⟩
                · exact hc_not hinf
              | q1 =>
                rcases hq' with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ |
                  ⟨h0, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> try cases h0
                · obtain ⟨s, t, hst⟩ := hinf
                  have hnoc_s : TriSym.c ∉ s := fun h =>
                    not_mem_c_map_binToTri u (by rw [← hst]; simp [h])
                  have hnoc_t : TriSym.c ∉ t := fun h =>
                    not_mem_c_map_binToTri u (by rw [← hst]; simp [h])
                  obtain ⟨s₀, rfl⟩ := exists_map_binToTri_of_not_mem_c s hnoc_s
                  obtain ⟨t₀, rfl⟩ := exists_map_binToTri_of_not_mem_c t hnoc_t
                  have hu_eq : s₀ ++ [.b, .a] ++ t₀ = u :=
                    List.map_injective_iff.mpr binToTri.injective
                      (by simpa [List.map_append, binToTri_a, binToTri_b] using hst)
                  exact (rightNearest_iff.mp hn).1 [.b, .a]
                    ((GRCOWJFA.mem_activeWords_iff abGRCOWJFA).mpr
                      ⟨.q0, by simp [abGRCOWJFA, abRules]⟩)
                    ⟨s₀, t₀, hu_eq⟩
                · exact hc_not hinf
            · have hnoc_u : TriSym.c ∉ u₁ ++ u₂ := by rw [← hu]; exact not_mem_c_map_binToTri u
              have hnoc_x : TriSym.c ∉ x₁ ++ x₂ := by rw [← hx]; exact not_mem_c_map_binToTri x'
              obtain ⟨u₁₀, rfl⟩ := exists_map_binToTri_of_not_mem_c u₁
                (fun h => hnoc_u (List.mem_append_left _ h))
              obtain ⟨u₂₀, rfl⟩ := exists_map_binToTri_of_not_mem_c u₂
                (fun h => hnoc_u (List.mem_append_right _ h))
              obtain ⟨x₁₀, rfl⟩ := exists_map_binToTri_of_not_mem_c x₁
                (fun h => hnoc_x (List.mem_append_left _ h))
              obtain ⟨x₂₀, rfl⟩ := exists_map_binToTri_of_not_mem_c x₂
                (fun h => hnoc_x (List.mem_append_right _ h))
              apply (rightNearest_iff.mp hn).2 u₁₀ u₂₀ x₁₀ x₂₀
                (by intro h; simp [h] at hu₂) (by intro h; simp [h] at hx₁)
                (List.map_injective_iff.mpr binToTri.injective
                  (by simpa [List.map_append] using hu))
                (List.map_injective_iff.mpr binToTri.injective
                  (by simpa [List.map_append] using hx))
              exact List.map_injective_iff.mpr binToTri.injective
                (by simpa [List.map_append] using heq)
          rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hst' := GRCOWJFA.Step.jump (A := cLabGRCOWJFA)
              (p := .q0) (q := .q1) (u := u.map binToTri) (x := [.a, .b]) (v := v.map binToTri)
              (by simp [cLabGRCOWJFA, cLabRules])
              (by simpa [fromAbState, binToTri_a, binToTri_b] using hlift_near .q0 [.a, .b] hnear)
            simpa [fromAbState, List.map_append, binToTri_a, binToTri_b] using hst'
          · have hst' := GRCOWJFA.Step.jump (A := cLabGRCOWJFA)
              (p := .q1) (q := .q0) (u := u.map binToTri) (x := [.b, .a]) (v := v.map binToTri)
              (by simp [cLabGRCOWJFA, cLabRules])
              (by simpa [fromAbState, binToTri_a, binToTri_b] using hlift_near .q1 [.b, .a] hnear)
            simpa [fromAbState, List.map_append, binToTri_a, binToTri_b] using hst'
    have hfirst : cLabGRCOWJFA.Step (.s0, [.c] ++ w₀.map binToTri) (.q0, w₀.map binToTri) :=
      cLabGRCOWJFA.step_prepend (by simp [cLabGRCOWJFA, cLabRules])
    refine ⟨fromAbState qf, by cases qf <;> simp [cLabGRCOWJFA, fromAbState], ?_⟩
    exact Relation.ReflTransGen.head hfirst
      (by simpa [abGRCOWJFA, fromAbState] using hpush _ _ hrun)

/-- `c L_{ab} ∈ GRCOWJ`. -/
theorem cLabLang_isGRCOWJ : IsGRCOWJ cLabLang := by
  rw [isGRCOWJ_iff]
  exact ⟨CLabState, inferInstance, cLabGRCOWJFA, cLabGRCOWJFA_accepts⟩

private lemma cLabLang_decomp {w : List TriSym} (hw : w ∈ cLabLang) :
    ∃ w₀ : List BinSym, w₀ ∈ labLang ∧ w = .c :: w₀.map binToTri := by
  rw [cLabLang, Language.mem_mul] at hw
  obtain ⟨_, rfl, _, hmap, rfl⟩ := hw
  obtain ⟨w₀, hw₀, rfl⟩ := mem_language_map_iff.mp hmap
  exact ⟨w₀, hw₀, rfl⟩

private lemma cLabLang_count_a_eq_b {w : List TriSym} (hw : w ∈ cLabLang) :
    w.count .a = w.count .b := by
  obtain ⟨w₀, hw₀, rfl⟩ := cLabLang_decomp hw
  have hca : (TriSym.c == TriSym.a) = false := rfl
  have hcb : (TriSym.c == TriSym.b) = false := rfl
  simp only [List.count_cons, hca, hcb, Bool.false_eq_true, ↓reduceIte,
    count_map_binToTri_a, count_map_binToTri_b]
  exact labLang_count_a_eq_b hw₀

private lemma cLabStar_head_c {w : List TriSym} (hw : w ∈ cLabLang∗) (hne : w ≠ []) :
    ∃ t : List TriSym, w = .c :: t := by
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
  cases S with
  | nil => exact absurd rfl hne
  | cons s ss =>
    obtain ⟨w₀, _, rfl⟩ := cLabLang_decomp (hS s List.mem_cons_self)
    exact ⟨w₀.map binToTri ++ ss.flatten, rfl⟩

private lemma cLabStar_count_a_eq_b {w : List TriSym} (hw : w ∈ cLabLang∗) :
    w.count .a = w.count .b := by
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
  clear hw
  induction S with
  | nil => rfl
  | cons s ss ih =>
    have hs := cLabLang_count_a_eq_b (hS s List.mem_cons_self)
    have hss := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.count_append]
    omega

private lemma eq_right_of_split_last_sep {α : Type*} {c : α} {p₁ q₁ p₂ q₂ : List α}
    (heq : p₁ ++ [c] ++ q₁ = p₂ ++ [c] ++ q₂) (h1 : c ∉ q₁) (h2 : c ∉ q₂) :
    q₁ = q₂ := by
  have hlen : q₁.length = q₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc_mem : c ∈ q₂ := by
        have hidx : (p₁ ++ [c] ++ q₁)[p₁.length]? = some c := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
          simp
        rw [heq] at hidx
        have hlen_all := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at hlen_all
        have hgt_p2 : p₂.length + 1 ≤ p₁.length := by omega
        rw [show p₂ ++ [c] ++ q₂ = (p₂ ++ [c]) ++ q₂ from rfl,
          List.getElem?_append_right (by simp; omega)] at hidx
        have hbound : p₁.length - (p₂ ++ [c]).length < q₂.length := by simp; omega
        rw [List.getElem?_eq_getElem hbound] at hidx
        rw [← Option.some.inj hidx]
        exact List.getElem_mem hbound
      exact h2 hc_mem
    · have hc_mem : c ∈ q₁ := by
        have hidx : (p₂ ++ [c] ++ q₂)[p₂.length]? = some c := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
          simp
        rw [← heq] at hidx
        have hlen_all := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at hlen_all
        have hgt_p1 : p₁.length + 1 ≤ p₂.length := by omega
        rw [show p₁ ++ [c] ++ q₁ = (p₁ ++ [c]) ++ q₁ from rfl,
          List.getElem?_append_right (by simp; omega)] at hidx
        have hbound : p₂.length - (p₁ ++ [c]).length < q₁.length := by simp; omega
        rw [List.getElem?_eq_getElem hbound] at hidx
        rw [← Option.some.inj hidx]
        exact List.getElem_mem hbound
      exact h1 hc_mem
  exact List.append_inj_right' heq hlen

private lemma cLabStar_last_block_balanced {u v : List TriSym}
    (hw : u ++ [.c] ++ v ∈ cLabLang∗) (hnoc : TriSym.c ∉ v) :
    v.count .a = v.count .b := by
  obtain ⟨S, hS_eq, hS⟩ := Language.mem_kstar.mp hw
  have hne : S ≠ [] := by
    intro hnil; subst hnil; simp at hS_eq
  let s := S.getLast hne
  have hs_mem : s ∈ cLabLang := hS s (List.getLast_mem hne)
  obtain ⟨w₀, hw₀, hs_eq⟩ := cLabLang_decomp hs_mem
  have hflat : S.flatten = S.dropLast.flatten ++ [.c] ++ w₀.map binToTri := by
    have hsplit : S = S.dropLast ++ [s] := (List.dropLast_append_getLast hne).symm
    conv_lhs => rw [hsplit]
    simp [List.flatten_append, hs_eq, List.append_assoc]
  rw [hflat] at hS_eq
  have hv_eq : v = w₀.map binToTri :=
    eq_right_of_split_last_sep hS_eq hnoc (not_mem_c_map_binToTri w₀)
  rw [hv_eq]
  have h1 := cLabLang_count_a_eq_b (by
    rw [cLabLang, Language.mem_mul]
    exact ⟨[.c], rfl, w₀.map binToTri, mem_language_map_iff.mpr ⟨w₀, hw₀, rfl⟩, rfl⟩)
  have hca : (TriSym.c == TriSym.a) = false := rfl
  have hcb : (TriSym.c == TriSym.b) = false := rfl
  simpa [List.count_cons, hca, hcb] using h1

private lemma not_rightNearest_replicate_suffix {α : Type*} {S : Set (List α)} {c : α}
    {u' : List α} {k : ℕ} (hk : 1 ≤ k) (hmem : List.replicate k c ∈ S) :
    ¬ RightNearest S (u' ++ [c]) (List.replicate k c) := by
  intro hn
  rw [rightNearest_iff] at hn
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      exact hn.1 [c] hmem ⟨u', [], by simp⟩
    | succ k'' =>
      apply hn.2 u' [c] (List.replicate (k'' + 1) c) [c] (by simp) (by simp) rfl
        (by rw [List.replicate_succ'])
      rw [List.singleton_append, ← List.replicate_succ]

/-- **Proposition 7 (core ternary result)**: `(c L_{ab})^* ∉ GRCOWJ`. -/
theorem cLabStar_not_isGRCOWJ : ¬ IsGRCOWJ (cLabLang∗) := by
  intro hgrc
  rw [isGRCOWJ_iff] at hgrc
  obtain ⟨Q, _, A, hA⟩ := hgrc
  let l := Fintype.card Q
  let m := A.rules.sup (fun r => r.word.length)
  let n := l * m + 2 * m + 1
  have hca_mem : [.c] ++ List.replicate n .a ++ List.replicate n .b ++ [.c] ∈ cLabLang∗ := by
    rw [Language.mem_kstar]
    refine ⟨[[.c] ++ List.replicate n .a ++ List.replicate n .b, [.c]],
      by simp [List.append_assoc], ?_⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [cLabLang, Language.mem_mul]
      refine ⟨[.c], rfl, List.replicate n .a ++ List.replicate n .b, ?_, by simp⟩
      rw [mem_language_map_iff]
      refine ⟨List.replicate n .a ++ List.replicate n .b, anbn_mem_labLang n, ?_⟩
      simp [List.map_append, List.map_replicate, binToTri_a, binToTri_b]
    · rw [cLabLang, Language.mem_mul]
      refine ⟨[.c], rfl, [], ?_, by simp⟩
      rw [mem_language_map_iff]
      exact ⟨[], by simpa using anbn_mem_labLang 0, rfl⟩
  have hacc0 : [.c] ++ List.replicate n .a ++ List.replicate n .b ++ [.c] ∈ A.accepts := by
    rw [hA]; exact hca_mem
  obtain ⟨qf, hqf, hstar0⟩ := (GRCOWJFA.mem_accepts_iff A).mp hacc0
  rcases Relation.ReflTransGen.cases_head hstar0 with hEq | ⟨⟨q₁, w₁⟩, hst0, hrest0⟩
  · have := (Prod.mk.inj hEq).2; simp at this
  · generalize hc0 :
        (A.start, [TriSym.c] ++ List.replicate n TriSym.a ++
          List.replicate n TriSym.b ++ [TriSym.c]) = c0 at hst0
    cases hst0 with
    | @jump p₀ _ u₀ x₀ v₀ hr₀ hnear₀ =>
      obtain ⟨rfl, heq0⟩ := Prod.mk.inj hc0
      have hx₀_ne : x₀ ≠ [] := A.nonempty_word _ hr₀
      have hx₀_le : x₀.length ≤ m :=
        Finset.le_sup (f := fun r : JumpingRule TriSym Q => r.word.length) hr₀
      have hm_pos : 1 ≤ m := by
        have := List.length_pos_of_ne_nil hx₀_ne
        omega
      by_cases hu₀ : u₀ = []
      · subst hu₀
        simp only [List.nil_append, List.append_nil] at heq0 hrest0
        cases x₀ with
        | nil => exact hx₀_ne rfl
        | cons xc x₀' =>
          simp only [List.cons_append, List.cons.injEq] at heq0
          rcases heq0 with ⟨rfl, heq0'⟩
          have hx₀'_le : x₀'.length ≤ n := by
            simp only [List.length_cons] at hx₀_le
            have : m ≤ n := by dsimp only [n]; omega
            omega
          have hx₀'_rep : x₀' = List.replicate x₀'.length .a := by
            have h' : x₀' ++ v₀ = List.replicate n .a ++ (List.replicate n .b ++ [.c]) := by
              simpa [List.append_assoc] using heq0'.symm
            exact replicate_split_of_prefix h' hx₀'_le
          let i₀ := x₀'.length
          have hi₀_lt : i₀ < m := by simp only [List.length_cons] at hx₀_le; dsimp only [i₀]; omega
          let n₁ := n - i₀
          have hv₀_eq : v₀ = List.replicate n₁ .a ++ (List.replicate n .b ++ [.c]) := by
            have h1 : List.replicate i₀ .a ++ v₀ =
                List.replicate i₀ .a ++
                  (List.replicate n₁ .a ++ (List.replicate n .b ++ [.c])) := by
              rw [← List.append_assoc, ← List.replicate_add,
                show i₀ + n₁ = n by dsimp only [n₁, n]; omega]
              have heq0'' : x₀' ++ v₀ = List.replicate n .a ++ (List.replicate n .b ++ [.c]) := by
                simpa [List.append_assoc] using heq0'.symm
              rwa [hx₀'_rep] at heq0''
            exact List.append_cancel_left h1
          rw [hv₀_eq] at hrest0
          have hpref0 : ∀ y : List TriSym,
              A.Step (A.start, [.c] ++ List.replicate i₀ .a ++ y) (q₁, y) := by
            intro y
            have hr₀' : JumpingRule.mk A.start (.c :: List.replicate i₀ .a) q₁ ∈ A.rules := by
              rwa [hx₀'_rep] at hr₀
            simpa [List.cons_append, List.append_assoc] using A.step_prepend (y := y) hr₀'
          have hstep_one : ∀ (t s : ℕ) (p : Q), t < Fintype.card Q →
              s ≤ t * A.rules.sup (fun r => r.word.length) →
              FrontAChain A q₁ .a s p →
              A.StepStar (p, List.replicate (n₁ - s) .a ++ (List.replicate n .b ++ [.c])) (qf, []) →
              ∃ (k : ℕ) (q : Q), 1 ≤ k ∧ k ≤ A.rules.sup (fun r => r.word.length) ∧
                FrontAChain A q₁ .a (s + k) q ∧
                A.StepStar (q, List.replicate (n₁ - (s + k)) .a ++ (List.replicate n .b ++ [.c]))
                  (qf, []) := by
            intro t s p ht hs_le hchain hstar_p
            let r := n₁ - s
            have htm : s + m ≤ l * m := by
              have h1 : t + 1 ≤ l := ht
              have h2 : (t + 1) * m ≤ l * m := Nat.mul_le_mul_right m h1
              have h3 : t * m + m = (t + 1) * m := by ring
              have hs_le' : s ≤ t * m := hs_le
              omega
            have hr_gt : m < r := by
              dsimp only [r, n₁, n]
              omega
            rcases Relation.ReflTransGen.cases_head hstar_p with hEqp | ⟨⟨q, w'⟩, hstp, hrest_p⟩
            · have := (Prod.mk.inj hEqp).2; simp at this
            · generalize hcp :
                  (p, List.replicate r TriSym.a ++
                    (List.replicate n TriSym.b ++ [TriSym.c])) = cp at hstp
              cases hstp with
              | @jump _ _ u x v hr hnear =>
                obtain ⟨rfl, heqp⟩ := Prod.mk.inj hcp
                have hx_ne : x ≠ [] := A.nonempty_word _ hr
                have hx_le : x.length ≤ m :=
                  Finset.le_sup (f := fun r : JumpingRule TriSym Q => r.word.length) hr
                have hacc_from_p : ∀ y : List TriSym, A.StepStar (p, y) (qf, []) →
                    [.c] ++ List.replicate i₀ .a ++ (List.replicate s .a ++ y) ∈ cLabLang∗ := by
                  intro y hy
                  rw [← hA, GRCOWJFA.mem_accepts_iff]
                  exact ⟨qf, hqf,
                    Relation.ReflTransGen.head (hpref0 _) ((frontAChain_apply hchain y).trans hy)⟩
                by_cases hu : u = []
                · subst hu
                  simp only [List.nil_append, List.append_nil] at heqp hrest_p
                  have hx_rep : x = List.replicate x.length .a :=
                    replicate_split_of_prefix heqp.symm (by omega)
                  have hv_eq : v = List.replicate (r - x.length) .a ++
                      (List.replicate n .b ++ [.c]) := by
                    have h1 : List.replicate x.length .a ++ v =
                        List.replicate x.length .a ++
                          (List.replicate (r - x.length) .a ++ (List.replicate n .b ++ [.c])) := by
                      rw [← List.append_assoc, ← List.replicate_add,
                        show x.length + (r - x.length) = r by omega]
                      have heqp' := heqp.symm
                      rwa [hx_rep] at heqp'
                    exact List.append_cancel_left h1
                  have hsub : n₁ - (s + x.length) = r - x.length := by dsimp only [r]; omega
                  refine ⟨x.length, q, List.length_pos_of_ne_nil hx_ne, hx_le, ?_, ?_⟩
                  · exact frontAChain_step hchain (by rwa [← hx_rep])
                  · rw [hsub, ← hv_eq]; exact hrest_p
                · exfalso
                  have hlen_p := congrArg List.length heqp
                  simp only [List.length_append, List.length_replicate,
                    List.length_singleton] at hlen_p
                  by_cases hv : v = []
                  · subst hv
                    simp only [List.append_nil] at heqp hrest_p
                    simp only [List.length_nil, Nat.add_zero] at hlen_p
                    let j := x.length - 1
                    have hx_pos : 1 ≤ x.length := List.length_pos_of_ne_nil hx_ne
                    have hj_lt : j < n := by dsimp only [j, n]; omega
                    have heq_split : List.replicate r TriSym.a ++
                        (List.replicate n TriSym.b ++ [TriSym.c]) =
                        (List.replicate r TriSym.a ++ List.replicate (n - j) TriSym.b) ++
                          (List.replicate j TriSym.b ++ [TriSym.c]) := by
                      rw [show List.replicate n TriSym.b =
                          List.replicate (n - j) TriSym.b ++ List.replicate j TriSym.b from by
                        rw [← List.replicate_add, show n - j + j = n by omega]]
                      simp only [List.append_assoc]
                    rw [heq_split] at heqp
                    have hlen_u : (List.replicate r TriSym.a ++
                        List.replicate (n - j) TriSym.b).length = u.length := by
                      simp only [List.length_append, List.length_replicate]
                      dsimp only [j]
                      omega
                    obtain ⟨hu_eq', hx_eq'⟩ := List.append_inj heqp hlen_u
                    have hu_eq : u = List.replicate r .a ++ List.replicate (n - j) .b := hu_eq'.symm
                    have hx_eq : x = List.replicate j .b ++ [.c] := hx_eq'.symm
                    let u_b := List.replicate (n - j) TriSym.b
                    have hnear_ub : RightNearest (A.activeWords p) u_b x := by
                      rw [rightNearest_iff]
                      refine ⟨fun w hw hinf => ?_, fun u₁ u₂ x₁ x₂ hu₂ hx₁ hu_eq' hx_eq' hcat => ?_⟩
                      · apply (rightNearest_iff.mp hnear).1 w hw
                        exact hinf.trans (by rw [hu_eq]; exact (List.suffix_append _ _).isInfix)
                      · cases x₂ with
                        | nil =>
                          simp only [List.append_nil] at hx_eq'
                          subst hx_eq'
                          have h1 := congrArg List.length hcat
                          have h2 := List.length_pos_of_ne_nil hu₂
                          simp only [List.length_append] at h1
                          omega
                        | cons d ds =>
                          have hc_x : TriSym.c ∈ x := by
                            rw [hx_eq]; exact List.mem_append_right _ List.mem_cons_self
                          have hc_not_u₂ : TriSym.c ∉ u₂ := by
                            intro hc
                            have hc_ub : TriSym.c ∈ u_b := by
                              rw [hu_eq']; exact List.mem_append_right _ hc
                            exact (by decide : TriSym.c ≠ .b) (List.mem_replicate.mp hc_ub).2
                          have hc_not_x₁ : TriSym.c ∉ x₁ := by
                            intro hc
                            obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hc
                            have hget : x[idx]? = some .c := by
                              rw [hx_eq', List.getElem?_append_left hidx,
                                List.getElem?_eq_getElem hidx, hval]
                            have hidx_lt_j : idx < j := by
                              have hlen_x := congrArg List.length hx_eq'
                              have hlen_x2 := congrArg List.length hx_eq
                              simp only [List.length_append, List.length_cons,
                                List.length_replicate] at hlen_x hlen_x2
                              omega
                            rw [hx_eq, List.getElem?_append_left (by simp; omega),
                              List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
                              at hget
                            cases hget
                          rw [← hcat] at hc_x
                          rcases List.mem_append.mp hc_x with h1 | h2
                          · exact hc_not_u₂ h1
                          · exact hc_not_x₁ h2
                    have hstep_rot : A.Step (p, u_b ++ x ++ List.replicate r .a)
                        (q, List.replicate r .a ++ u_b) := GRCOWJFA.Step.jump hr hnear_ub
                    have hrest_rot : A.StepStar (q, List.replicate r .a ++ u_b) (qf, []) := by
                      rwa [show List.replicate r .a ++ u_b = u from hu_eq.symm]
                    have hacc_rot : [.c] ++ List.replicate i₀ .a ++
                        (List.replicate s .a ++ (u_b ++ x ++ List.replicate r .a)) ∈ cLabLang∗ :=
                      hacc_from_p _ (Relation.ReflTransGen.head hstep_rot hrest_rot)
                    have hsplit_c : ([.c] ++ List.replicate i₀ .a ++ List.replicate s .a ++
                        u_b ++ List.replicate j .b) ++ [.c] ++ List.replicate r .a ∈ cLabLang∗ := by
                      rw [hx_eq] at hacc_rot
                      simpa only [List.append_assoc] using hacc_rot
                    have hbal := cLabStar_last_block_balanced hsplit_c (by
                      intro hc; exact (by decide : TriSym.c ≠ .a) (List.mem_replicate.mp hc).2)
                    have hab : (TriSym.a == TriSym.b) = false := rfl
                    simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, hab,
                      Bool.false_eq_true] at hbal
                    omega
                  · have hv_last : v.getLast hv = .c := by
                      have h1 := congrArg (fun z => z.reverse.head?) heqp
                      have hv_sp : v = v.dropLast ++ [v.getLast hv] :=
                        (List.dropLast_append_getLast hv).symm
                      rw [hv_sp] at h1
                      simp only [List.reverse_append, List.reverse_singleton,
                        List.cons_append, List.head?_cons, Option.some.injEq] at h1
                      exact h1.symm
                    have hv_eq : v = v.dropLast ++ [.c] := by
                      rw [← hv_last]; exact (List.dropLast_append_getLast hv).symm
                    by_cases hu_le_r : u.length ≤ r
                    · have hu_rep : u = List.replicate u.length .a := by
                        have h1 : u ++ (x ++ v) = List.replicate r .a ++
                            (List.replicate n .b ++ [.c]) := by
                          simpa [List.append_assoc] using heqp.symm
                        exact replicate_split_of_prefix h1 hu_le_r
                      have hstep_prep : A.Step (p, x ++ (v ++ u)) (q, v ++ u) := A.step_prepend hr
                      have hacc_bad : [.c] ++ List.replicate i₀ .a ++
                          (List.replicate s .a ++ (x ++ (v ++ u))) ∈ cLabLang∗ :=
                        hacc_from_p _ (Relation.ReflTransGen.head hstep_prep hrest_p)
                      have hsplit_c : ([.c] ++ List.replicate i₀ .a ++ List.replicate s .a ++
                          x ++ v.dropLast) ++ [.c] ++ u ∈ cLabLang∗ := by
                        rw [hv_eq] at hacc_bad
                        simpa only [List.append_assoc] using hacc_bad
                      have hbal := cLabStar_last_block_balanced hsplit_c (by
                        rw [hu_rep]
                        intro hc; exact (by decide : TriSym.c ≠ .a) (List.mem_replicate.mp hc).2)
                      rw [hu_rep] at hbal
                      have hab : (TriSym.a == TriSym.b) = false := rfl
                      simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, hab,
                        Bool.false_eq_true] at hbal
                      exact hu (List.eq_nil_of_length_eq_zero hbal)
                    · have hu_gt_r : r < u.length := Nat.lt_of_not_ge hu_le_r
                      have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
                      have hx_rep : x = List.replicate x.length .b := by
                        apply List.eq_replicate_iff.mpr
                        refine ⟨rfl, fun z hz => ?_⟩
                        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
                        have hget : (u ++ x ++ v)[u.length + idx]? =
                            (List.replicate r TriSym.a ++
                              (List.replicate n .b ++ [.c]))[u.length + idx]? := by
                          rw [← heqp]
                        rw [List.append_assoc, List.getElem?_append_right (by omega),
                          show u.length + idx - u.length = idx by omega,
                          List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx] at hget
                        rw [List.getElem?_append_right (by simp; omega),
                          List.length_replicate,
                          List.getElem?_append_left (by simp; omega),
                          List.getElem?_eq_getElem (by simp; omega),
                          List.getElem_replicate] at hget
                        exact Option.some.inj hget
                      have hu_last : u.getLast hu = .b := by
                        have hget : (u ++ x ++ v)[u.length - 1]? =
                            (List.replicate r TriSym.a ++
                              (List.replicate n .b ++ [.c]))[u.length - 1]? := by
                          rw [← heqp]
                        have hidx_u : u.length - 1 < u.length := by
                          have := List.length_pos_of_ne_nil hu; omega
                        rw [List.append_assoc, List.getElem?_append_left hidx_u,
                          List.getElem?_eq_getElem hidx_u,
                          ← List.getLast_eq_getElem hu] at hget
                        rw [List.getElem?_append_right (by simp; omega),
                          List.length_replicate,
                          List.getElem?_append_left (by simp; omega),
                          List.getElem?_eq_getElem (by simp; omega),
                          List.getElem_replicate] at hget
                        exact Option.some.inj hget
                      have hu_sp : u = u.dropLast ++ [.b] := by
                        rw [← hu_last]; exact (List.dropLast_append_getLast hu).symm
                      have hx_act : List.replicate x.length .b ∈ A.activeWords p := by
                        rw [← hx_rep, GRCOWJFA.mem_activeWords_iff]
                        exact ⟨q, hr⟩
                      rw [hu_sp, hx_rep] at hnear
                      exact not_rightNearest_replicate_suffix (List.length_pos_of_ne_nil hx_ne)
                        hx_act hnear
          have hn₁_ge : Fintype.card Q * A.rules.sup (fun r => r.word.length) ≤ n₁ := by
            dsimp only [n₁, n, l, m]; omega
          obtain ⟨d, hd1, hdn₁, hstar_d⟩ :=
            exists_pumped_down_of_front_a_steps A q₁ .a (List.replicate n .b ++ [.c]) qf n₁
              hrest0 hstep_one hn₁_ge
          have hmem_d : [.c] ++ List.replicate i₀ .a ++
              (List.replicate (n₁ - d) .a ++ (List.replicate n .b ++ [.c])) ∈ cLabLang∗ := by
            rw [← hA, GRCOWJFA.mem_accepts_iff]
            exact ⟨qf, hqf, Relation.ReflTransGen.head (hpref0 _) hstar_d⟩
          have hc_eq := cLabStar_count_a_eq_b hmem_d
          have hab : (TriSym.a == TriSym.b) = false := rfl
          have hba : (TriSym.b == TriSym.a) = false := rfl
          have hca : (TriSym.c == TriSym.a) = false := rfl
          have hcb : (TriSym.c == TriSym.b) = false := rfl
          simp only [List.count_append, List.count_replicate, List.count_singleton,
            beq_self_eq_true, ↓reduceIte, hab, hba, hca, hcb, Bool.false_eq_true] at hc_eq
          omega
      · have hu₀_head : u₀.head hu₀ = .c := by
          have h1 := congrArg List.head? heq0.symm
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hu₀,
            List.head?_eq_some_head hu₀] at h1
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
          exact h1
        have hc_in_u₀ : TriSym.c ∈ u₀ := by
          rw [← hu₀_head]; exact List.head_mem hu₀
        have hx₀_head_ne : x₀.head hx₀_ne ≠ .c := by
          intro hhead
          have hx₀_single : x₀ = [.c] := by
            cases x₀ with
            | nil => exact absurd rfl hx₀_ne
            | cons c₀ cs₀ =>
              simp only [List.head_cons] at hhead
              subst hhead
              cases cs₀ with
              | nil => rfl
              | cons c₁ cs₁ =>
                exfalso
                have hlen0 := congrArg List.length heq0
                simp only [List.length_append, List.length_cons, List.length_nil,
                  List.length_replicate] at hlen0
                have hidx : (u₀ ++ (.c :: c₁ :: cs₁) ++ v₀)[u₀.length]? = some .c := by
                  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
                  simp
                rw [← heq0] at hidx
                have hu₀_pos : 1 ≤ u₀.length := List.length_pos_of_ne_nil hu₀
                have hbound : u₀.length - 1 < n + n := by omega
                rw [show [TriSym.c] ++ List.replicate n TriSym.a ++
                      List.replicate n TriSym.b ++ [TriSym.c] =
                    [TriSym.c] ++ (List.replicate n TriSym.a ++
                      List.replicate n TriSym.b) ++ [TriSym.c] by
                      simp only [List.append_assoc],
                  List.append_assoc, List.getElem?_append_right (by simp; omega),
                  List.length_singleton,
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_eq_getElem (by simp; omega)] at hidx
                have hmem_ab : (List.replicate n TriSym.a ++
                    List.replicate n TriSym.b)[u₀.length - 1]'(by simp; omega) = .c :=
                  Option.some.inj hidx
                have hmem_c : TriSym.c ∈
                    List.replicate n TriSym.a ++ List.replicate n TriSym.b := by
                  rw [← hmem_ab]; exact List.getElem_mem _
                rcases List.mem_append.mp hmem_c with h1 | h2
                · exact (by decide : TriSym.c ≠ .a) (List.mem_replicate.mp h1).2
                · exact (by decide : TriSym.c ≠ .b) (List.mem_replicate.mp h2).2
          have hc_act : [.c] ∈ A.activeWords A.start := by
            rw [← hx₀_single, GRCOWJFA.mem_activeWords_iff]
            exact ⟨q₁, hr₀⟩
          obtain ⟨s, t, hst⟩ := List.append_of_mem hc_in_u₀
          exact (rightNearest_iff.mp hnear₀).1 [.c] hc_act
            ⟨s, t, by simpa [List.append_assoc] using hst.symm⟩
        have hprep : A.Step (A.start, x₀ ++ (v₀ ++ u₀)) (q₁, v₀ ++ u₀) := A.step_prepend hr₀
        have hbad : x₀ ++ (v₀ ++ u₀) ∈ cLabLang∗ := by
          rw [← hA, GRCOWJFA.mem_accepts_iff]
          exact ⟨qf, hqf, Relation.ReflTransGen.head hprep hrest0⟩
        obtain ⟨t, ht⟩ := cLabStar_head_c hbad (by simp [hx₀_ne])
        have hhd : x₀.head hx₀_ne = .c := by
          have h1 := congrArg List.head? ht
          rw [List.head?_append_of_ne_nil _ hx₀_ne, List.head?_eq_some_head hx₀_ne] at h1
          exact Option.some.inj h1
        exact hx₀_head_ne hhd

/-- **Proposition 7 (`GRCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GRCOWJ` is
not closed under Kleene star. -/
theorem GRCOWJ_not_closed_kstar {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L ∈ GRCOWJ α, L∗ ∉ GRCOWJ α := by
  obtain ⟨f⟩ := exists_embedding_triSym hcard
  refine ⟨Language.map f cLabLang, mem_GRCOWJ.mpr ((isGRCOWJ_map_iff f).mpr cLabLang_isGRCOWJ), ?_⟩
  intro hstar
  rw [← language_map_kstar] at hstar
  exact cLabStar_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp hstar))

/-- **Proposition 7 (`GLCOWJ`)**: Over any finite alphabet with at least `3` symbols, `GLCOWJ` is
not closed under Kleene star. -/
theorem GLCOWJ_not_closed_kstar {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ∃ L ∈ GLCOWJ α, L∗ ∉ GLCOWJ α := by
  obtain ⟨L, hL, hLstar⟩ := GRCOWJ_not_closed_kstar hcard
  refine ⟨L.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp hL)), ?_⟩
  intro hstar
  rw [← language_reverse_kstar] at hstar
  exact hLstar (mem_GRCOWJ.mpr (isGLCOWJ_reverse_iff.mp (mem_GLCOWJ.mp hstar)))


end Papers.arxiv_2106_03852
