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
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# LBA Simulation Core Construction and Completeness

This module defines the sliding-window predicates, tape alphabet (`SimSym`), control states
(`SimState`), transition rules (`IsSimRule`), and LBA construction (`grcowjfaToLBA`) simulating a
`GRCOWJFA`, and proves the completeness direction (`sim_grcowjfa_step`).
The soundness direction and main inclusions live in `Papers.arxiv_2106_03852.LBASimulation`.

## Main definitions

- `maxRuleLen`, `tailWin`, `slideWin`, `NoWinOverlap`: bounded sliding window tracking
  `RightNearest`.
- `SimSym`, `SimState`, `IsSimRule`, `grcowjfaToLBA`: LBA simulating a `GRCOWJFA`.

## Main results

- `sim_grcowjfa_step`: each `GRCOWJFA` transition is faithfully simulated by `grcowjfaToLBA`.
-/

public section

namespace Papers.arxiv_2106_03852

universe u v

/-! ### Bounded Lists and Sliding Windows for `RightNearest` -/

private noncomputable def finsetListsLe {α : Type u} [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => by
      classical
      exact finsetListsLe n ∪
        (Finset.univ ×ˢ finsetListsLe n).image (fun p : α × List α => p.1 :: p.2)

private lemma mem_finsetListsLe {α : Type u} [Fintype α] :
    ∀ {n : ℕ} {l : List α}, l ∈ finsetListsLe n ↔ l.length ≤ n
  | 0, l => by
    cases l <;> simp [finsetListsLe]
  | n + 1, l => by
    classical
    simp only [finsetListsLe, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, mem_finsetListsLe]
    cases l with
    | nil => simp
    | cons a l' =>
      constructor
      · rintro (h | ⟨⟨_, _⟩, hl', hEq⟩)
        · omega
        · simp only [List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          simpa using hl'
      · intro h
        exact Or.inr ⟨(a, l'), by simpa using h, rfl⟩

private noncomputable instance instFintypeBoundedList {α : Type u} [Fintype α] (m : ℕ) :
    Fintype {l : List α // l.length ≤ m} :=
  Fintype.subtype (finsetListsLe m) (fun _ => mem_finsetListsLe)

/-- Maximum length of a rule word in `A`, clamped below by `1`. -/
def maxRuleLen {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) : ℕ :=
  max 1 (A.rules.sup fun r => r.word.length)

/-- `maxRuleLen A` is at least `1`. -/
theorem one_le_maxRuleLen {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    1 ≤ maxRuleLen A := le_max_left _ _

/-- Every rule word of `A` has length at most `maxRuleLen A`. -/
theorem le_maxRuleLen {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {r : JumpingRule α Q} (hr : r ∈ A.rules) : r.word.length ≤ maxRuleLen A :=
  le_trans (Finset.le_sup (f := fun r : JumpingRule α Q => r.word.length) hr) (le_max_right _ _)

/-- Every active word of `A` in state `p` has length at most `maxRuleLen A`. -/
theorem activeWords_length_le {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p : Q} {w : List α} (hw : w ∈ A.activeWords p) : w.length ≤ maxRuleLen A := by
  obtain ⟨q, hq⟩ := (GRCOWJFA.mem_activeWords_iff A).mp hw
  exact le_maxRuleLen A hq

/-- Suffix of `u` of length `min u.length m`. -/
def tailWin {α : Type u} (m : ℕ) (u : List α) : List α :=
  u.drop (u.length - m)

/-- `tailWin` on the empty list is empty. -/
theorem tailWin_nil {α : Type u} (m : ℕ) : tailWin (α := α) m [] = [] := by
  simp [tailWin]

/-- `tailWin m u` has length at most `m`. -/
theorem tailWin_length_le {α : Type u} (m : ℕ) (u : List α) :
    (tailWin m u).length ≤ m := by
  simp only [tailWin, List.length_drop]; omega

/-- Advance a bounded window of maximum width `m` by one symbol `a`. -/
def slideWin {α : Type u} (m : ℕ) (win : List α) (a : α) : List α :=
  (win ++ [a]).drop ((win ++ [a]).length - m)

/-- `slideWin m win a` has length at most `m`. -/
theorem slideWin_length_le {α : Type u} (m : ℕ) (win : List α) (a : α) :
    (slideWin m win a).length ≤ m := by
  simp only [slideWin, List.length_drop]; omega

/-- Advancing `tailWin m u` by `a` gives `tailWin m (u ++ [a])` for `1 ≤ m`. -/
theorem slideWin_tailWin {α : Type u} {m : ℕ} (hm : 1 ≤ m) (u : List α) (a : α) :
    slideWin m (tailWin m u) a = tailWin m (u ++ [a]) := by
  simp only [slideWin, tailWin, List.length_append, List.length_singleton, List.length_drop]
  by_cases hlt : u.length < m
  · have h1 : u.length - m = 0 := by omega
    rw [h1]
    simp only [Nat.sub_zero, List.drop_zero]
  · have hge : m ≤ u.length := Nat.le_of_not_lt hlt
    have hlen : u.length - (u.length - m) = m := by omega
    have hsub1 : m + 1 - m = 1 := by omega
    have hsub2 : u.length + 1 - m = u.length - m + 1 := by omega
    rw [hlen, hsub1, hsub2]
    rw [List.drop_append_of_le_length (by simp; omega),
      List.drop_append_of_le_length (by omega), List.drop_drop]

/-- A word of length `≤ m` is a suffix of `tailWin m u` iff it is a suffix of `u`. -/
theorem suffix_tailWin_iff {α : Type u} {m : ℕ} {w u : List α} (hw : w.length ≤ m) :
    w <:+ tailWin m u ↔ w <:+ u := by
  constructor
  · intro h; exact h.trans (List.drop_suffix (u.length - m) u)
  · intro h
    obtain ⟨s, rfl⟩ := h
    have hle : (s ++ w).length - m ≤ s.length := by simp only [List.length_append]; omega
    refine ⟨s.drop ((s ++ w).length - m), ?_⟩
    simp only [tailWin]
    rw [List.drop_append_of_le_length hle]

/-- Boundary non-overlap condition for `RightNearest`: no nonempty suffix of `u` overlaps a
nonempty prefix of `x` to form `x`. -/
def NoWinOverlap {α : Type u} (u x : List α) : Prop :=
  ∀ u₁ u₂ x₁ x₂ : List α, u₂ ≠ [] → x₁ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ++ x₁ ≠ x

/-- Characterization of `NoWinOverlap`. -/
theorem noWinOverlap_iff {α : Type u} {u x : List α} :
    NoWinOverlap u x ↔
      ∀ u₁ u₂ x₁ x₂ : List α, u₂ ≠ [] → x₁ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ++ x₁ ≠ x :=
  Iff.rfl

/-- For `x.length ≤ m`, `NoWinOverlap` depends only on the `m`-symbol suffix `tailWin m u`. -/
theorem noWinOverlap_tailWin_iff {α : Type u} {m : ℕ} {u x : List α} (hx : x.length ≤ m) :
    NoWinOverlap (tailWin m u) x ↔ NoWinOverlap u x := by
  constructor
  · intro h u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx_eq hcat
    have hu₂_len : u₂.length ≤ m := by
      have := congrArg List.length hcat
      simp only [List.length_append] at this
      omega
    have hsuf : u₂ <:+ tailWin m u := (suffix_tailWin_iff hu₂_len).mpr ⟨u₁, hu.symm⟩
    obtain ⟨t, ht⟩ := hsuf
    exact h t u₂ x₁ x₂ hu₂ hx₁ ht.symm hx_eq hcat
  · intro h u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx_eq hcat
    have hsuf : u₂ <:+ u := List.IsSuffix.trans ⟨u₁, hu.symm⟩ (List.drop_suffix _ u)
    obtain ⟨t, ht⟩ := hsuf
    exact h t u₂ x₁ x₂ hu₂ hx₁ ht.symm hx_eq hcat

/-- A nonempty word is an infix of `u ++ [a]` iff it is an infix of `u` or a suffix
of `u ++ [a]`. -/
theorem infix_append_singleton_iff {α : Type u} {w u : List α} {a : α} (_ : w ≠ []) :
    w <:+: (u ++ [a]) ↔ w <:+: u ∨ w <:+ (u ++ [a]) := by
  constructor
  · rintro ⟨s, t, hst⟩
    cases t using List.reverseRecOn with
    | nil =>
      simp only [List.append_nil] at hst
      exact Or.inr ⟨s, hst⟩
    | append_singleton t' b =>
      have hst' : (s ++ w ++ t') ++ [b] = u ++ [a] := by simpa [List.append_assoc] using hst
      have heq := List.append_inj_left' hst' rfl
      exact Or.inl ⟨s, t', heq⟩
  · rintro (h | h)
    · exact h.trans (List.prefix_append u [a]).isInfix
    · exact h.isInfix

/-! ### Simulation Tape Alphabet, Priority Bubble Sort, and LBA Construction -/

/-- Tape alphabet of the LBA simulating a `GRCOWJFA` over alphabet `α`. -/
inductive SimSym (α : Type u)
  /-- Left tape endmarker. -/
  | leftM
  /-- Right tape endmarker. -/
  | rightM
  /-- Unmarked active letter `a`. -/
  | plain (a : α)
  /-- Marked skipped prefix letter `a`. -/
  | marked (a : α)
  /-- Blank cell left by a deleted subword. -/
  | blank
  deriving DecidableEq

private instance instFintypeSimSym {α : Type u} [Fintype α] : Fintype (SimSym α) := by
  let e : SimSym α ≃ Fin 3 ⊕ α ⊕ α :=
    { toFun := fun
        | .leftM => Sum.inl 0
        | .rightM => Sum.inl 1
        | .blank => Sum.inl 2
        | .plain a => Sum.inr (Sum.inl a)
        | .marked a => Sum.inr (Sum.inr a)
      invFun := fun
        | Sum.inl ⟨0, _⟩ => .leftM
        | Sum.inl ⟨1, _⟩ => .rightM
        | Sum.inl ⟨2, _⟩ => .blank
        | Sum.inr (Sum.inl a) => .plain a
        | Sum.inr (Sum.inr a) => .marked a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨k, hk⟩ | a | a
        · match k, hk with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | _ + 3, hk => omega
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

/-- `Finite` instance for `SimSym`. -/
instance {α : Type u} [Finite α] : Finite (SimSym α) := by
  let : Fintype α := Fintype.ofFinite α
  exact Finite.of_fintype _

/-- Predicate identifying non-endmarker tape symbols. -/
def IsInner {α : Type u} : SimSym α → Prop
  | .plain _ => True
  | .marked _ => True
  | .blank => True
  | _ => False

/-- `SimSym.plain a` is an inner symbol. -/
theorem isInner_plain {α : Type u} (a : α) : IsInner (SimSym.plain a) := by
  trivial

/-- `SimSym.marked a` is an inner symbol. -/
theorem isInner_marked {α : Type u} (a : α) : IsInner (SimSym.marked a) := by
  trivial

/-- `SimSym.blank` is an inner symbol. -/
theorem isInner_blank {α : Type u} : IsInner (SimSym.blank (α := α)) := by
  trivial

/-- Priority order `plain (0) < marked (1) < blank (2)` used to rotate `u` behind `v`. -/
def symPrio {α : Type u} : SimSym α → ℕ
  | .plain _ => 0
  | .marked _ => 1
  | .blank => 2
  | _ => 3

/-- Convert marked symbols back into plain symbols, leaving all other symbols fixed. -/
def unmarkSym {α : Type u} : SimSym α → SimSym α
  | .marked a => .plain a
  | s => s

/-- `unmarkSym` on `plain`. -/
theorem unmarkSym_plain {α : Type u} (a : α) : unmarkSym (SimSym.plain a) = .plain a := by
  rfl

/-- `unmarkSym` on `marked`. -/
theorem unmarkSym_marked {α : Type u} (a : α) : unmarkSym (SimSym.marked a) = .plain a := by
  rfl

/-- `unmarkSym` on `blank`. -/
theorem unmarkSym_blank {α : Type u} : unmarkSym (SimSym.blank (α := α)) = .blank := by
  rfl

/-- `unmarkSym` is idempotent. -/
theorem unmarkSym_idem {α : Type u} (s : SimSym α) : unmarkSym (unmarkSym s) = unmarkSym s := by
  cases s <;> rfl

/-- `unmarkSym s` is never a `.marked` symbol. -/
theorem unmarkSym_ne_marked {α : Type u} (s : SimSym α) (a : α) : unmarkSym s ≠ .marked a := by
  cases s <;> simp [unmarkSym]

/-- `unmarkSym` acts as the identity on a list containing no `.marked` symbols. -/
theorem map_unmarkSym_eq_self {α : Type u} {l : List (SimSym α)}
    (h : ∀ s ∈ l, ∀ a, s ≠ .marked a) : l.map unmarkSym = l := by
  induction l with
  | nil => rfl
  | cons s l' ih =>
    have hs : unmarkSym s = s := by
      cases s with
      | marked a => exact absurd rfl (h _ List.mem_cons_self a)
      | _ => rfl
    simp [hs, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `unmarkSym` preserves `IsInner`. -/
theorem isInner_unmarkSym {α : Type u} {s : SimSym α} (hs : IsInner s) :
    IsInner (unmarkSym s) := by
  cases s <;> simp [IsInner, unmarkSym] at hs ⊢

/-- Inner symbols are distinct from both endmarkers. -/
theorem isInner_ne_markers {α : Type u} {s : SimSym α} (hs : IsInner s) :
    s ≠ .leftM ∧ s ≠ .rightM := by
  cases s <;> simp [IsInner] at hs ⊢

/-- Extract the subsequence of plain letters from a simulation tape. -/
def extractPlain {α : Type u} : List (SimSym α) → List α :=
  List.filterMap fun
    | .plain a => some a
    | _ => none

/-- Extract the subsequence of marked letters from a simulation tape. -/
def extractMarked {α : Type u} : List (SimSym α) → List α :=
  List.filterMap fun
    | .marked a => some a
    | _ => none

/-- `extractPlain` on the empty list. -/
theorem extractPlain_nil {α : Type u} : extractPlain (α := α) [] = [] := by
  rfl

/-- `extractMarked` on the empty list. -/
theorem extractMarked_nil {α : Type u} : extractMarked (α := α) [] = [] := by
  rfl

/-- `extractPlain` distributes over list append. -/
theorem extractPlain_append {α : Type u} (l₁ l₂ : List (SimSym α)) :
    extractPlain (l₁ ++ l₂) = extractPlain l₁ ++ extractPlain l₂ :=
  List.filterMap_append

/-- `extractMarked` distributes over list append. -/
theorem extractMarked_append {α : Type u} (l₁ l₂ : List (SimSym α)) :
    extractMarked (l₁ ++ l₂) = extractMarked l₁ ++ extractMarked l₂ :=
  List.filterMap_append

/-- `extractPlain` on a list of plain symbols recovers the underlying word. -/
theorem extractPlain_map_plain {α : Type u} (w : List α) :
    extractPlain (w.map SimSym.plain) = w := by
  simp [extractPlain, List.filterMap_map]

/-- `extractPlain` on a list of marked symbols is empty. -/
theorem extractPlain_map_marked {α : Type u} (w : List α) :
    extractPlain (w.map SimSym.marked) = [] := by
  simp [extractPlain, List.filterMap_map]

/-- `extractPlain` on a list of blanks is empty. -/
theorem extractPlain_replicate_blank {α : Type u} (n : ℕ) :
    extractPlain (List.replicate n (SimSym.blank (α := α))) = [] := by
  simp [extractPlain]

/-- `extractMarked` on a list of plain symbols is empty. -/
theorem extractMarked_map_plain {α : Type u} (w : List α) :
    extractMarked (w.map SimSym.plain) = [] := by
  simp [extractMarked, List.filterMap_map]

/-- `extractMarked` on a list of marked symbols recovers the underlying word. -/
theorem extractMarked_map_marked {α : Type u} (w : List α) :
    extractMarked (w.map SimSym.marked) = w := by
  simp [extractMarked, List.filterMap_map]

/-- `extractMarked` on a list of blanks is empty. -/
theorem extractMarked_replicate_blank {α : Type u} (n : ℕ) :
    extractMarked (List.replicate n (SimSym.blank (α := α))) = [] := by
  simp [extractMarked]

/-- Any priority-sorted list of inner symbols decomposes canonically as
`plain ++ marked ++ blank`. -/
theorem pairwise_prio_decomp {α : Type u} [DecidableEq α] {T : List (SimSym α)}
    (hin : ∀ s ∈ T, IsInner s) (hp : T.Pairwise (fun x y => symPrio x ≤ symPrio y)) :
    T = (extractPlain T).map SimSym.plain ++ (extractMarked T).map SimSym.marked ++
      List.replicate (T.count SimSym.blank) SimSym.blank := by
  induction T with
  | nil => rfl
  | cons s T' ih =>
    have hs := hin s List.mem_cons_self
    have hin' : ∀ x ∈ T', IsInner x := fun x hx => hin x (List.mem_cons_of_mem _ hx)
    rw [List.pairwise_cons] at hp
    have hrec := ih hin' hp.2
    cases s with
    | leftM => simp [IsInner] at hs
    | rightM => simp [IsInner] at hs
    | plain a =>
      have hne : (SimSym.plain a == SimSym.blank) = false := rfl
      simp only [extractPlain, extractMarked, List.filterMap_cons_none,
        List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact congrArg (SimSym.plain a :: ·) hrec
    | marked a =>
      have hnp : extractPlain T' = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb
        obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
        have hle := hp.1 y hy
        cases y <;> simp [symPrio] at hfy hle
      have hne : (SimSym.marked a == SimSym.blank) = false := rfl
      simp only [extractPlain, extractMarked, List.filterMap_cons_none,
        List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      change SimSym.marked a :: T' = (extractPlain T').map SimSym.plain ++
        (SimSym.marked a :: (extractMarked T').map SimSym.marked) ++
        List.replicate (T'.count SimSym.blank) SimSym.blank
      rw [hnp]
      simpa [hnp] using congrArg (SimSym.marked a :: ·) hrec
    | blank =>
      have hnp : extractPlain T' = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb
        obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
        have hle := hp.1 y hy
        cases y <;> simp [symPrio] at hfy hle
      have hnm : extractMarked T' = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb
        obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
        have hle := hp.1 y hy
        cases y <;> simp [symPrio] at hfy hle
      have hcnt : (SimSym.blank :: T').count (SimSym.blank : SimSym α) =
          T'.count SimSym.blank + 1 := by simp
      change SimSym.blank :: T' = (extractPlain T').map SimSym.plain ++
        (extractMarked T').map SimSym.marked ++
        List.replicate ((SimSym.blank :: T').count SimSym.blank) SimSym.blank
      rw [hnp, hnm] at hrec ⊢
      rw [hcnt]
      simpa [List.replicate_succ] using congrArg (SimSym.blank :: ·) hrec

private def invCount {α : Type u} : List (SimSym α) → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (symPrio y < symPrio x)) + invCount xs

/-- Swapping an adjacent inverted pair preserves `extractPlain`. -/
theorem swap_preserves_plain {α : Type u} (L R : List (SimSym α)) {s₁ s₂ : SimSym α}
    (hgt : symPrio s₂ < symPrio s₁) :
    extractPlain (L ++ [s₂, s₁] ++ R) = extractPlain (L ++ [s₁, s₂] ++ R) := by
  simp only [extractPlain_append]
  congr 1; congr 1
  cases s₁ <;> cases s₂ <;> simp [symPrio] at hgt <;> rfl

/-- Swapping an adjacent inverted pair preserves `extractMarked`. -/
theorem swap_preserves_marked {α : Type u} (L R : List (SimSym α)) {s₁ s₂ : SimSym α}
    (hgt : symPrio s₂ < symPrio s₁) :
    extractMarked (L ++ [s₂, s₁] ++ R) = extractMarked (L ++ [s₁, s₂] ++ R) := by
  simp only [extractMarked_append]
  congr 1; congr 1
  cases s₁ <;> cases s₂ <;> simp [symPrio] at hgt <;> rfl

private lemma swap_preserves_blank {α : Type u} [DecidableEq α] (L R : List (SimSym α))
    (s₁ s₂ : SimSym α) :
    (L ++ [s₂, s₁] ++ R).count SimSym.blank = (L ++ [s₁, s₂] ++ R).count SimSym.blank := by
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

private lemma invCount_swap_lt {α : Type u} (L R : List (SimSym α)) {s₁ s₂ : SimSym α}
    (hgt : symPrio s₂ < symPrio s₁) :
    invCount (L ++ [s₂, s₁] ++ R) + 1 = invCount (L ++ [s₁, s₂] ++ R) := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.cons_append, invCount, List.countP_cons]
    have h1 : decide (symPrio s₁ < symPrio s₂) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have h2 : decide (symPrio s₂ < symPrio s₁) = true := by
      simp only [decide_eq_true_eq]; exact hgt
    rw [h1, h2]; simp; omega
  | cons x L' ih =>
    simp only [List.cons_append, invCount]
    have hcp : (L' ++ [s₂, s₁] ++ R).countP (fun y => decide (symPrio y < symPrio x)) =
        (L' ++ [s₁, s₂] ++ R).countP (fun y => decide (symPrio y < symPrio x)) := by
      simp only [List.countP_append, List.countP_cons, List.countP_nil]
      omega
    omega

/-- Appending `s₂` with `symPrio s₁ ≤ symPrio s₂` preserves pairwise priority order. -/
theorem pairwise_append_singleton_of_last {α : Type u} {L : List (SimSym α)}
    {s₁ s₂ : SimSym α} (hp : (L ++ [s₁]).Pairwise (fun x y => symPrio x ≤ symPrio y))
    (hle : symPrio s₁ ≤ symPrio s₂) :
    ((L ++ [s₁]) ++ [s₂]).Pairwise (fun x y => symPrio x ≤ symPrio y) := by
  rw [List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  rw [List.mem_singleton.mp hy]
  rcases List.mem_append.mp hx with hxL | hxs
  · rw [List.pairwise_append] at hp
    exact le_trans (hp.2.2 x hxL s₁ (List.mem_singleton_self s₁)) hle
  · rw [List.mem_singleton.mp hxs]; exact hle

/-- Control states of the LBA simulating a `GRCOWJFA`. -/
inductive SimState (Q : Type v) (α : Type u) (m : ℕ)
  /-- Beginning of a simulated GRCOWJFA step on `leftM`. -/
  | startStep (p : Q)
  /-- Check whether the remaining active word is empty (accepting if `p ∈ A.accept`). -/
  | checkAccept (p : Q)
  /-- Rightward `RightNearest` scan maintaining an `m`-symbol suffix window. -/
  | scan (p : Q) (win : {l : List α // l.length ≤ m})
  /-- Deterministically match and blank the remaining suffix `rem` of a chosen rule word. -/
  | matchRule (q : Q) (rem : {l : List α // l.length ≤ m})
  /-- Rewind tape head to `leftM` before a bubble-sort pass. -/
  | sortRewind (q : Q)
  /-- Start comparing at the current inner cell during bubble sort. -/
  | sortRight (q : Q) (dirty : Bool)
  /-- Compare previous cell `prev` against the current cell. -/
  | sortCmp (q : Q) (dirty : Bool) (prev : SimSym α)
  /-- Write the smaller symbol `val` into the left cell of an adjacent swap. -/
  | sortPut (q : Q) (val : SimSym α)
  /-- Sweep leftward converting `.marked` cells back to `.plain`. -/
  | unmark (q : Q)
  /-- Distinguished accepting state. -/
  | acceptState
  deriving DecidableEq

private noncomputable instance instFintypeSimState {Q : Type v} {α : Type u} {m : ℕ}
    [Fintype Q] [Fintype α] : Fintype (SimState Q α m) := by
  let W := {l : List α // l.length ≤ m}
  let e : SimState Q α m ≃
      Q ⊕ Q ⊕ (Q × W) ⊕ (Q × W) ⊕ Q ⊕ (Q × Bool) ⊕ (Q × Bool × SimSym α) ⊕
        (Q × SimSym α) ⊕ Q ⊕ Fin 1 :=
    { toFun := fun
        | .startStep p => Sum.inl p
        | .checkAccept p => Sum.inr (Sum.inl p)
        | .scan p w => Sum.inr (Sum.inr (Sum.inl (p, w)))
        | .matchRule q w => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, w))))
        | .sortRewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
        | .sortRight q d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d))))))
        | .sortCmp q d s =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, s)))))))
        | .sortPut q s =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, s))))))))
        | .unmark q =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inl q))))))))
        | .acceptState =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inr 0))))))))
      invFun := fun
        | Sum.inl p => .startStep p
        | Sum.inr (Sum.inl p) => .checkAccept p
        | Sum.inr (Sum.inr (Sum.inl (p, w))) => .scan p w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, w)))) => .matchRule q w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .sortRewind q
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d)))))) => .sortRight q d
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, s))))))) =>
            .sortCmp q d s
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, s)))))))) =>
            .sortPut q s
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl q)))))))) => .unmark q
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr _)))))))) => .acceptState
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with p | p | ⟨p, w⟩ | ⟨q, w⟩ | q | ⟨q, d⟩ | ⟨q, d, s⟩ | ⟨q, s⟩ | q | ⟨k, hk⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · match k, hk with
          | 0, _ => rfl
          | _ + 1, hk => omega }
  exact Fintype.ofEquiv _ e.symm

/-- `Finite` instance for `SimState`. -/
instance {Q : Type v} {α : Type u} {m : ℕ} [Finite Q] [Finite α] : Finite (SimState Q α m) := by
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype α := Fintype.ofFinite α
  exact Finite.of_fintype _

/-- Transition rules of the LBA simulating `A`. -/
inductive IsSimRule {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    LBARule (SimState Q α (maxRuleLen A)) (SimSym α) → Prop
  /-- Step off `leftM` to check acceptance or start scanning. -/
  | startMove (p : Q) :
      IsSimRule A ⟨.startStep p, .leftM, .checkAccept p, .leftM, .right⟩
  /-- Accept on an all-blank tape when `p ∈ A.accept`. -/
  | acceptBlank (p : Q) (hp : p ∈ A.accept) :
      IsSimRule A ⟨.checkAccept p, .blank, .acceptState, .blank, .stay⟩
  /-- Accept on the empty tape when `p ∈ A.accept`. -/
  | acceptRight (p : Q) (hp : p ∈ A.accept) :
      IsSimRule A ⟨.checkAccept p, .rightM, .acceptState, .rightM, .stay⟩
  /-- Begin scanning on a nonempty active word. -/
  | beginScan (p : Q) (a : α) :
      IsSimRule A ⟨.checkAccept p, .plain a, .scan p ⟨[], Nat.zero_le _⟩, .plain a, .stay⟩
  /-- Skip and mark `a` when no active word of `p` becomes a suffix of the window. -/
  | scanSkip (p : Q) (win : {l : List α // l.length ≤ maxRuleLen A}) (a : α)
      (hno : ∀ w ∈ A.activeWords p, ¬ w <:+ slideWin (maxRuleLen A) win.1 a) :
      IsSimRule A ⟨.scan p win, .plain a,
        .scan p ⟨slideWin (maxRuleLen A) win.1 a, slideWin_length_le _ _ _⟩, .marked a, .right⟩
  /-- Commit to matching rule `r` when `NoWinOverlap win.1 r.word` holds. -/
  | scanCommit (r : JumpingRule α Q) (hr : r ∈ A.rules)
      (win : {l : List α // l.length ≤ maxRuleLen A}) (a : α)
      (hov : NoWinOverlap win.1 r.word) :
      IsSimRule A ⟨.scan r.left win, .plain a,
        .matchRule r.right ⟨r.word, le_maxRuleLen A hr⟩, .plain a, .stay⟩
  /-- Match and blank one letter of the committed rule word. -/
  | matchCons (q : Q) (a : α) (rest : List α) (hlen : (a :: rest).length ≤ maxRuleLen A) :
      IsSimRule A ⟨.matchRule q ⟨a :: rest, hlen⟩, .plain a,
        .matchRule q ⟨rest, by simp at hlen; omega⟩, .blank, .right⟩
  /-- Finish matching and start rewinding for rotation. -/
  | matchDone (q : Q) (s : SimSym α) (hs : s ≠ .leftM) :
      IsSimRule A ⟨.matchRule q ⟨[], Nat.zero_le _⟩, s, .sortRewind q, s, .stay⟩
  /-- Rewind leftward over an inner symbol. -/
  | rewindInner (q : Q) (s : SimSym α) (hs : IsInner s) :
      IsSimRule A ⟨.sortRewind q, s, .sortRewind q, s, .left⟩
  /-- Rewind leftward off `rightM`. -/
  | rewindRight (q : Q) :
      IsSimRule A ⟨.sortRewind q, .rightM, .sortRewind q, .rightM, .left⟩
  /-- Finish rewinding on `leftM` and begin a clean bubble-sort pass. -/
  | rewindDone (q : Q) :
      IsSimRule A ⟨.sortRewind q, .leftM, .sortRight q false, .leftM, .right⟩
  /-- Pick up the current cell `s` to compare with its right neighbor. -/
  | sortStart (q : Q) (dirty : Bool) (s : SimSym α) (hs : IsInner s) :
      IsSimRule A ⟨.sortRight q dirty, s, .sortCmp q dirty s, s, .right⟩
  /-- Empty tape reaches `rightM` immediately and proceeds to `unmark`. -/
  | sortEndEmpty (q : Q) :
      IsSimRule A ⟨.sortRight q false, .rightM, .unmark q, .rightM, .left⟩
  /-- Advance rightward when `symPrio s₁ ≤ symPrio s₂`. -/
  | sortCmpOk (q : Q) (dirty : Bool) (s₁ s₂ : SimSym α) (h₁ : IsInner s₁) (h₂ : IsInner s₂)
      (hle : symPrio s₁ ≤ symPrio s₂) :
      IsSimRule A ⟨.sortCmp q dirty s₁, s₂, .sortCmp q dirty s₂, s₂, .right⟩
  /-- Initiate an adjacent swap when `symPrio s₂ < symPrio s₁`. -/
  | sortCmpSwap (q : Q) (dirty : Bool) (s₁ s₂ : SimSym α) (h₁ : IsInner s₁) (h₂ : IsInner s₂)
      (hgt : symPrio s₂ < symPrio s₁) :
      IsSimRule A ⟨.sortCmp q dirty s₁, s₂, .sortPut q s₂, s₁, .left⟩
  /-- Complete the adjacent swap by writing `s₂` on the left cell. -/
  | sortPutWrite (q : Q) (s₁ s₂ : SimSym α) (h₁ : IsInner s₁) (h₂ : IsInner s₂) :
      IsSimRule A ⟨.sortPut q s₂, s₁, .sortRight q true, s₂, .right⟩
  /-- End of a dirty bubble-sort pass: rewind for another pass. -/
  | sortCmpEndDirty (q : Q) (s₁ : SimSym α) (h₁ : IsInner s₁) :
      IsSimRule A ⟨.sortCmp q true s₁, .rightM, .sortRewind q, .rightM, .left⟩
  /-- End of a clean bubble-sort pass: tape is sorted, begin unmarking. -/
  | sortCmpEndClean (q : Q) (s₁ : SimSym α) (h₁ : IsInner s₁) :
      IsSimRule A ⟨.sortCmp q false s₁, .rightM, .unmark q, .rightM, .left⟩
  /-- Unmark the scanned cell and step left. -/
  | unmarkStep (q : Q) (s : SimSym α) (hs : IsInner s) :
      IsSimRule A ⟨.unmark q, s, .unmark q, unmarkSym s, .left⟩
  /-- Finish unmarking on `leftM` and enter `startStep q`. -/
  | unmarkDone (q : Q) :
      IsSimRule A ⟨.unmark q, .leftM, .startStep q, .leftM, .stay⟩

private noncomputable instance instFintypeLBARule {Q : Type v} {Γ : Type u}
    [Fintype Q] [Fintype Γ] : Fintype (LBARule Q Γ) := by
  let e : LBARule Q Γ ≃ Q × Γ × Q × Γ × LBADir :=
    { toFun := fun r => (r.state, r.read, r.nextState, r.write, r.dir)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun r => by cases r; rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Linear bounded automaton simulating the `GRCOWJFA` `A`. -/
noncomputable def grcowjfaToLBA {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (A : GRCOWJFA α Q) :
    LinearBoundedAutomaton α (SimState Q α (maxRuleLen A)) (SimSym α) := by
  classical
  refine
    { start := .startStep A.start
      accept := {.acceptState}
      embed := ⟨SimSym.plain, fun _ _ h => SimSym.plain.inj h⟩
      leftMarker := .leftM
      rightMarker := .rightM
      left_ne_right := by simp
      left_not_mem_range := by rintro ⟨a, ha⟩; cases ha
      right_not_mem_range := by rintro ⟨a, ha⟩; cases ha
      rules := Finset.univ.filter (IsSimRule A)
      preserve_left := ?_
      preserve_right := ?_
      no_write_markers := ?_ }
  · intro r hr hread
    have hsr : IsSimRule A r := (Finset.mem_filter.mp hr).2
    cases hsr with
    | startMove => exact ⟨rfl, by simp⟩
    | rewindDone => exact ⟨rfl, by simp⟩
    | unmarkDone => exact ⟨rfl, by simp⟩
    | matchDone _ _ hs => exact absurd hread hs
    | rewindInner _ _ hs => exact absurd hread (isInner_ne_markers hs).1
    | sortStart _ _ _ hs => exact absurd hread (isInner_ne_markers hs).1
    | sortCmpOk _ _ _ _ _ h₂ _ => exact absurd hread (isInner_ne_markers h₂).1
    | sortCmpSwap _ _ _ _ _ h₂ _ => exact absurd hread (isInner_ne_markers h₂).1
    | sortPutWrite _ _ _ h₁ _ => exact absurd hread (isInner_ne_markers h₁).1
    | unmarkStep _ _ hs => exact absurd hread (isInner_ne_markers hs).1
    | _ => cases hread
  · intro r hr hread
    have hsr : IsSimRule A r := (Finset.mem_filter.mp hr).2
    cases hsr with
    | acceptRight => exact ⟨rfl, by simp⟩
    | matchDone _ s _ => exact ⟨hread, by simp⟩
    | rewindRight => exact ⟨rfl, by simp⟩
    | sortEndEmpty => exact ⟨rfl, by simp⟩
    | sortCmpEndDirty => exact ⟨rfl, by simp⟩
    | sortCmpEndClean => exact ⟨rfl, by simp⟩
    | rewindInner _ _ hs => exact absurd hread (isInner_ne_markers hs).2
    | sortStart _ _ _ hs => exact absurd hread (isInner_ne_markers hs).2
    | sortCmpOk _ _ _ _ _ h₂ _ => exact absurd hread (isInner_ne_markers h₂).2
    | sortCmpSwap _ _ _ _ _ h₂ _ => exact absurd hread (isInner_ne_markers h₂).2
    | sortPutWrite _ _ _ h₁ _ => exact absurd hread (isInner_ne_markers h₁).2
    | unmarkStep _ _ hs => exact absurd hread (isInner_ne_markers hs).2
    | _ => cases hread
  · intro r hr hnl hnr
    have hsr : IsSimRule A r := (Finset.mem_filter.mp hr).2
    cases hsr with
    | matchDone _ s _ => exact ⟨hnl, hnr⟩
    | rewindInner _ _ hs => exact isInner_ne_markers hs
    | sortStart _ _ _ hs => exact isInner_ne_markers hs
    | sortCmpOk _ _ _ _ _ h₂ _ => exact isInner_ne_markers h₂
    | sortCmpSwap _ _ _ _ h₁ _ _ => exact isInner_ne_markers h₁
    | sortPutWrite _ _ _ _ h₂ => exact isInner_ne_markers h₂
    | unmarkStep _ _ hs => exact isInner_ne_markers (isInner_unmarkSym hs)
    | startMove => exact absurd rfl hnl
    | rewindDone => exact absurd rfl hnl
    | unmarkDone => exact absurd rfl hnl
    | acceptRight => exact absurd rfl hnr
    | rewindRight => exact absurd rfl hnr
    | sortEndEmpty => exact absurd rfl hnr
    | sortCmpEndDirty => exact absurd rfl hnr
    | sortCmpEndClean => exact absurd rfl hnr
    | _ => exact ⟨by simp, by simp⟩

/-- Membership characterization for rules of `grcowjfaToLBA A`. -/
theorem mem_grcowjfaToLBA_rules_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (A : GRCOWJFA α Q)
    {r : LBARule (SimState Q α (maxRuleLen A)) (SimSym α)} :
    r ∈ (grcowjfaToLBA A).rules ↔ IsSimRule A r := by
  classical
  simp [grcowjfaToLBA]

/-- Initial configuration of `grcowjfaToLBA A` on `w`. -/
theorem grcowjfaToLBA_initConfig {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (A : GRCOWJFA α Q) (w : List α) :
    (grcowjfaToLBA A).initConfig w =
      ([], .startStep A.start, .leftM, w.map .plain ++ [.rightM]) := by
  rw [LinearBoundedAutomaton.initConfig_eq]
  simp only [grcowjfaToLBA, Prod.mk.injEq, List.append_singleton_inj, List.map_inj_left,
    true_and, and_true]
  intro a _
  rfl

/-- Accepting states of `grcowjfaToLBA A`. -/
theorem grcowjfaToLBA_accept {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] (A : GRCOWJFA α Q) :
    (grcowjfaToLBA A).accept = {.acceptState} := by
  simp [grcowjfaToLBA]

/-! ### Completeness of `grcowjfaToLBA` -/

private def headOrLeftM {α : Type u} : List (SimSym α) → SimSym α
  | b :: _ => b
  | [] => .leftM

private def tailOrNil {α : Type u} : List (SimSym α) → List (SimSym α)
  | _ :: t => t
  | [] => []

private lemma sim_rewind {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (A : GRCOWJFA α Q) (q : Q) (L R : List (SimSym α)) (s : SimSym α)
    (hL : ∀ x ∈ L, IsInner x) (hs : IsInner s ∨ s = .rightM) :
    (grcowjfaToLBA A).StepStar
      (SimSym.leftM :: L, SimState.sortRewind q, s, R)
      ([SimSym.leftM], SimState.sortRight q false,
        headOrLeftM (L ++ [s] ++ R), tailOrNil (L ++ [s] ++ R)) := by
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  induction L using List.reverseRecOn generalizing s R with
  | nil =>
    have hstep1 : (grcowjfaToLBA A).Step ([SimSym.leftM], .sortRewind q, s, R)
        ([], .sortRewind q, .leftM, s :: R) := by
      rcases hs with hsin | rfl
      · simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A) (l := [])
          (b := .leftM) (t := R) (hrule (.rewindInner q s hsin)) rfl
      · simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A) (l := [])
          (b := .leftM) (t := R) (hrule (.rewindRight q)) rfl
    have hstep2 : (grcowjfaToLBA A).Step ([], .sortRewind q, .leftM, s :: R)
        ([.leftM], .sortRight q false, s, R) := by
      simpa using LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := []) (b := s)
        (t := R) (hrule (.rewindDone q)) rfl
    simpa [headOrLeftM, tailOrNil] using
      Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)
  | append_singleton L' x ih =>
    have hx : IsInner x := hL x (by simp)
    have hL' : ∀ y ∈ L', IsInner y := fun y hy => hL y (List.mem_append_left _ hy)
    have hstep1 : (grcowjfaToLBA A).Step (SimSym.leftM :: (L' ++ [x]), .sortRewind q, s, R)
        (SimSym.leftM :: L', .sortRewind q, x, s :: R) := by
      rcases hs with hsin | rfl
      · simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L') (b := x) (t := R) (hrule (.rewindInner q s hsin)) rfl
      · simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L') (b := x) (t := R) (hrule (.rewindRight q)) rfl
    have hrest := ih (s :: R) x hL' (Or.inl hx)
    have hcat : (L' ++ [x]) ++ [s] ++ R = L' ++ [x] ++ (s :: R) := by simp [List.append_assoc]
    rw [hcat]
    exact Relation.ReflTransGen.head hstep1 hrest

private lemma sim_unmark_inner {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (A : GRCOWJFA α Q) (q : Q) (L R : List (SimSym α)) (x : SimSym α)
    (hL : ∀ y ∈ L, IsInner y) (hx : IsInner x) :
    (grcowjfaToLBA A).StepStar (SimSym.leftM :: L, .unmark q, x, R)
      ([], .startStep q, .leftM, (L ++ [x]).map unmarkSym ++ R) := by
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  induction L using List.reverseRecOn generalizing x R with
  | nil =>
    have h1 : (grcowjfaToLBA A).Step ([.leftM], .unmark q, x, R)
        ([], .unmark q, .leftM, unmarkSym x :: R) := by
      simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A) (l := [])
        (b := .leftM) (t := R) (hrule (.unmarkStep q x hx)) rfl
    have h2 : (grcowjfaToLBA A).Step ([], .unmark q, .leftM, unmarkSym x :: R)
        ([], .startStep q, .leftM, unmarkSym x :: R) :=
      LinearBoundedAutomaton.Step.stay (hrule (.unmarkDone q)) rfl
    simpa using Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  | append_singleton L' y ih =>
    have hy : IsInner y := hL y (by simp)
    have hL' : ∀ z ∈ L', IsInner z := fun z hz => hL z (List.mem_append_left _ hz)
    have h1 : (grcowjfaToLBA A).Step (SimSym.leftM :: (L' ++ [y]), .unmark q, x, R)
        (SimSym.leftM :: L', .unmark q, y, unmarkSym x :: R) := by
      simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
        (l := SimSym.leftM :: L') (b := y) (t := R) (hrule (.unmarkStep q x hx)) rfl
    have hrest := ih (unmarkSym x :: R) y hL' hy
    simpa [List.append_assoc] using Relation.ReflTransGen.head h1 hrest

private def cfgOfCmp {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) (q : Q) (dirty : Bool)
    (L : List (SimSym α)) (s₁ : SimSym α) (R : List (SimSym α)) :
    LBAConfig (SimState Q α (maxRuleLen A)) (SimSym α) :=
  match R with
  | [] => (SimSym.leftM :: L ++ [s₁], .sortCmp q dirty s₁, .rightM, [])
  | s₂ :: R' => (SimSym.leftM :: L ++ [s₁], .sortCmp q dirty s₁, s₂, R' ++ [.rightM])

private def cfgOfSortRight {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) (q : Q)
    (T : List (SimSym α)) : LBAConfig (SimState Q α (maxRuleLen A)) (SimSym α) :=
  match T with
  | [] => ([.leftM], .sortRight q false, .rightM, [])
  | s :: T' => ([.leftM], .sortRight q false, s, T' ++ [.rightM])

private lemma sim_sort_cmp {α : Type u} {Q : Type v} [Fintype α] [DecidableEq α] [Fintype Q]
    (A : GRCOWJFA α Q) (q : Q) (R : List (SimSym α)) :
    ∀ (L : List (SimSym α)) (s₁ : SimSym α) (dirty : Bool),
      (∀ x ∈ L, IsInner x) → IsInner s₁ → (∀ x ∈ R, IsInner x) →
      ∃ (dirty' : Bool) (T' : List (SimSym α)),
        (∀ x ∈ T', IsInner x) ∧
        extractPlain T' = extractPlain (L ++ [s₁] ++ R) ∧
        extractMarked T' = extractMarked (L ++ [s₁] ++ R) ∧
        T'.count SimSym.blank = (L ++ [s₁] ++ R).count SimSym.blank ∧
        (dirty' = false → dirty = false ∧
          (L ++ [s₁]).Pairwise (fun x y => symPrio x ≤ symPrio y) →
          T'.Pairwise (fun x y => symPrio x ≤ symPrio y)) ∧
        (dirty = true → dirty' = true) ∧
        (dirty' = true → (dirty = true ∧ invCount T' ≤ invCount (L ++ [s₁] ++ R)) ∨
          invCount T' < invCount (L ++ [s₁] ++ R)) ∧
        (if dirty' then
          (grcowjfaToLBA A).StepStar (cfgOfCmp A q dirty L s₁ R) (cfgOfSortRight A q T')
        else
          (grcowjfaToLBA A).StepStar (cfgOfCmp A q dirty L s₁ R)
            ([], .startStep q, .leftM, T'.map unmarkSym ++ [.rightM])) := by
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  induction R with
  | nil =>
    intro L s₁ dirty hL hs₁ _
    have hT : ∀ x ∈ L ++ [s₁], IsInner x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hL x h1
      · rw [List.mem_singleton.mp h2]; exact hs₁
    cases dirty with
    | false =>
      refine ⟨false, L ++ [s₁], hT, by simp, by simp, by simp,
        fun _ h => h.2, by simp, by simp, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, cfgOfCmp]
      have h1 : (grcowjfaToLBA A).Step (SimSym.leftM :: L ++ [s₁], .sortCmp q false s₁, .rightM, [])
          (SimSym.leftM :: L, .unmark q, s₁, [.rightM]) := by
        simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L) (b := s₁) (t := []) (hrule (.sortCmpEndClean q s₁ hs₁)) rfl
      exact Relation.ReflTransGen.head h1 (sim_unmark_inner A q L [.rightM] s₁ hL hs₁)
    | true =>
      refine ⟨true, L ++ [s₁], hT, by simp, by simp, by simp,
        by simp, fun _ => rfl, fun _ => Or.inl ⟨rfl, by simp⟩, ?_⟩
      simp only [↓reduceIte, cfgOfCmp]
      have h1 : (grcowjfaToLBA A).Step (SimSym.leftM :: L ++ [s₁], .sortCmp q true s₁, .rightM, [])
          (SimSym.leftM :: L, .sortRewind q, s₁, [.rightM]) := by
        simpa using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L) (b := s₁) (t := []) (hrule (.sortCmpEndDirty q s₁ hs₁)) rfl
      have hrew := sim_rewind A q L [.rightM] s₁ hL (Or.inl hs₁)
      have hcfg_eq : ([SimSym.leftM], SimState.sortRight q false,
          headOrLeftM (L ++ [s₁] ++ [.rightM]), tailOrNil (L ++ [s₁] ++ [.rightM])) =
          cfgOfSortRight A q (L ++ [s₁]) := by
        cases L with
        | nil => rfl
        | cons x L' => simp [cfgOfSortRight, headOrLeftM, tailOrNil]
      rw [hcfg_eq] at hrew
      exact Relation.ReflTransGen.head h1 hrew
  | cons s₂ R' ih =>
    intro L s₁ dirty hL hs₁ hR
    have hs₂ : IsInner s₂ := hR s₂ List.mem_cons_self
    have hR' : ∀ x ∈ R', IsInner x := fun x hx => hR x (List.mem_cons_of_mem _ hx)
    have hLs₁ : ∀ x ∈ L ++ [s₁], IsInner x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hL x h1
      · rw [List.mem_singleton.mp h2]; exact hs₁
    by_cases hle : symPrio s₁ ≤ symPrio s₂
    · have hstep : (grcowjfaToLBA A).Step (cfgOfCmp A q dirty L s₁ (s₂ :: R'))
          (cfgOfCmp A q dirty (L ++ [s₁]) s₂ R') := by
        cases R' with
        | nil =>
          simpa [cfgOfCmp, List.append_assoc] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := SimSym.leftM :: L ++ [s₁]) (b := .rightM) (t := [])
              (hrule (.sortCmpOk q dirty s₁ s₂ hs₁ hs₂ hle)) rfl
        | cons s₃ R'' =>
          simpa [cfgOfCmp, List.append_assoc] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := SimSym.leftM :: L ++ [s₁]) (b := s₃) (t := R'' ++ [.rightM])
              (hrule (.sortCmpOk q dirty s₁ s₂ hs₁ hs₂ hle)) rfl
      obtain ⟨dirty', T', hT', hpl, hmk, hbl, hpw, hdt, hinv, hrun⟩ :=
        ih (L ++ [s₁]) s₂ dirty hLs₁ hs₂ hR'
      have hcat : (L ++ [s₁]) ++ [s₂] ++ R' = L ++ [s₁] ++ (s₂ :: R') := by
        simp [List.append_assoc]
      rw [hcat] at hpl hmk hbl hinv
      refine ⟨dirty', T', hT', hpl, hmk, hbl, ?_, hdt, hinv, ?_⟩
      · intro hd0 ⟨hd, hpw0⟩
        exact hpw hd0 ⟨hd, pairwise_append_singleton_of_last hpw0 hle⟩
      · cases dirty' <;> simpa using Relation.ReflTransGen.head hstep hrun
    · have hgt : symPrio s₂ < symPrio s₁ := Nat.lt_of_not_ge hle
      have hLs₂ : ∀ x ∈ L ++ [s₂], IsInner x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hL x h1
        · rw [List.mem_singleton.mp h2]; exact hs₂
      have h1 : (grcowjfaToLBA A).Step (cfgOfCmp A q dirty L s₁ (s₂ :: R'))
          (SimSym.leftM :: L, .sortPut q s₂, s₁, s₁ :: (R' ++ [.rightM])) := by
        simpa [cfgOfCmp] using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L) (b := s₁) (t := R' ++ [.rightM])
          (hrule (.sortCmpSwap q dirty s₁ s₂ hs₁ hs₂ hgt)) rfl
      have h2 : (grcowjfaToLBA A).Step
          (SimSym.leftM :: L, .sortPut q s₂, s₁, s₁ :: (R' ++ [.rightM]))
          (SimSym.leftM :: L ++ [s₂], .sortRight q true, s₁, R' ++ [.rightM]) := by
        simpa [List.append_assoc] using LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
          (l := SimSym.leftM :: L) (b := s₁) (t := R' ++ [.rightM])
          (hrule (.sortPutWrite q s₁ s₂ hs₁ hs₂)) rfl
      have h3 : (grcowjfaToLBA A).Step
          (SimSym.leftM :: L ++ [s₂], .sortRight q true, s₁, R' ++ [.rightM])
          (cfgOfCmp A q true (L ++ [s₂]) s₁ R') := by
        cases R' with
        | nil =>
          simpa [cfgOfCmp, List.append_assoc] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := SimSym.leftM :: L ++ [s₂]) (b := .rightM) (t := [])
              (hrule (.sortStart q true s₁ hs₁)) rfl
        | cons s₃ R'' =>
          simpa [cfgOfCmp, List.append_assoc] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := SimSym.leftM :: L ++ [s₂]) (b := s₃) (t := R'' ++ [.rightM])
              (hrule (.sortStart q true s₁ hs₁)) rfl
      obtain ⟨dirty', T', hT', hpl, hmk, hbl, _, hdt, hinv, hrun⟩ :=
        ih (L ++ [s₂]) s₁ true hLs₂ hs₁ hR'
      have hdtrue : dirty' = true := hdt rfl
      subst hdtrue
      have hinv_le : invCount T' ≤ invCount ((L ++ [s₂]) ++ [s₁] ++ R') := by
        rcases hinv rfl with ⟨_, h⟩ | h <;> omega
      have hinv_swap := invCount_swap_lt L R' hgt
      have hcat1 : (L ++ [s₂]) ++ [s₁] ++ R' = L ++ [s₂, s₁] ++ R' := by simp [List.append_assoc]
      have hcat2 : L ++ [s₁] ++ (s₂ :: R') = L ++ [s₁, s₂] ++ R' := by simp [List.append_assoc]
      rw [hcat1] at hpl hmk hbl hinv_le
      rw [hcat2]
      refine ⟨true, T', hT',
        hpl.trans (swap_preserves_plain L R' hgt),
        hmk.trans (swap_preserves_marked L R' hgt),
        hbl.trans (swap_preserves_blank L R' s₁ s₂),
        by simp, fun _ => rfl, fun _ => Or.inr (by omega), ?_⟩
      simp only [↓reduceIte] at hrun ⊢
      exact Relation.ReflTransGen.head h1
        (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 hrun))

private lemma sim_sort_and_unmark {α : Type u} {Q : Type v} [Fintype α] [DecidableEq α] [Fintype Q]
    (A : GRCOWJFA α Q) (q : Q) (T : List (SimSym α)) (hT : ∀ x ∈ T, IsInner x) :
    (grcowjfaToLBA A).StepStar (cfgOfSortRight A q T)
      ([], .startStep q, .leftM,
        (extractPlain T ++ extractMarked T).map .plain ++
          List.replicate (T.count .blank) .blank ++ [.rightM]) := by
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  induction hinv : invCount T using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    cases T with
    | nil =>
      have h1 : (grcowjfaToLBA A).Step (cfgOfSortRight A q [])
          ([], .unmark q, .leftM, [.rightM]) := by
        simpa [cfgOfSortRight] using LinearBoundedAutomaton.Step.left (M := grcowjfaToLBA A)
          (l := []) (b := .leftM) (t := []) (hrule (.sortEndEmpty q)) rfl
      have h2 : (grcowjfaToLBA A).Step ([], .unmark q, .leftM, [.rightM])
          ([], .startStep q, .leftM, [.rightM]) :=
        LinearBoundedAutomaton.Step.stay (hrule (.unmarkDone q)) rfl
      simpa [extractPlain, extractMarked] using
        Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
    | cons s₁ R =>
      have hs₁ : IsInner s₁ := hT s₁ List.mem_cons_self
      have hR : ∀ x ∈ R, IsInner x := fun x hx => hT x (List.mem_cons_of_mem _ hx)
      have hstart : (grcowjfaToLBA A).Step (cfgOfSortRight A q (s₁ :: R))
          (cfgOfCmp A q false [] s₁ R) := by
        cases R with
        | nil =>
          simpa [cfgOfSortRight, cfgOfCmp] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := [.leftM]) (b := .rightM)
              (t := []) (hrule (.sortStart q false s₁ hs₁)) rfl
        | cons s₂ R' =>
          simpa [cfgOfSortRight, cfgOfCmp] using
            LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := [.leftM]) (b := s₂)
              (t := R' ++ [.rightM]) (hrule (.sortStart q false s₁ hs₁)) rfl
      obtain ⟨dirty', T', hT', hpl, hmk, hbl, hpw, _, hinv', hrun⟩ :=
        sim_sort_cmp A q R [] s₁ false (by simp) hs₁ hR
      simp only [List.nil_append, List.singleton_append] at hpl hmk hbl hinv'
      cases dirty' with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        have hpwT' : T'.Pairwise (fun x y => symPrio x ≤ symPrio y) :=
          hpw rfl ⟨rfl, List.pairwise_singleton _ _⟩
        have hdec := pairwise_prio_decomp hT' hpwT'
        have hunm : T'.map unmarkSym =
            (extractPlain (s₁ :: R) ++ extractMarked (s₁ :: R)).map .plain ++
              List.replicate ((s₁ :: R).count .blank) .blank := by
          rw [hdec, hpl, hmk, hbl]
          simp [List.map_append, List.map_map, Function.comp_def, unmarkSym]
        rw [hunm] at hrun
        exact Relation.ReflTransGen.head hstart hrun
      | true =>
        simp only [↓reduceIte] at hrun
        have hlt : invCount T' < n := by
          rcases hinv' rfl with ⟨habs, _⟩ | hlt
          · cases habs
          · omega
        have hrest := ih (invCount T') hlt T' hT' rfl
        rw [hpl, hmk, hbl] at hrest
        exact (Relation.ReflTransGen.head hstart hrun).trans hrest

/-- Every single-step `GRCOWJFA` transition is simulated by `grcowjfaToLBA A`. -/
theorem sim_grcowjfa_step {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (A : GRCOWJFA α Q) {p q : Q} {z z' : List α} (k : ℕ)
    (hstep : A.Step (p, z) (q, z')) :
    ∃ k', (grcowjfaToLBA A).StepStar
      ([], .startStep p, .leftM, z.map .plain ++ List.replicate k .blank ++ [.rightM])
      ([], .startStep q, .leftM, z'.map .plain ++ List.replicate k' .blank ++ [.rightM]) := by
  classical
  have hrule : ∀ {r}, IsSimRule A r → r ∈ (grcowjfaToLBA A).rules :=
    fun h => (mem_grcowjfaToLBA_rules_iff A).mpr h
  cases hstep with
  | @jump _ _ u x v hr hnear =>
    have ⟨hnear1, hnear2⟩ := rightNearest_iff.mp hnear
    have hx_ne : x ≠ [] := A.nonempty_word ⟨p, x, q⟩ hr
    cases x with
    | nil => exact absurd rfl hx_ne
    | cons xb xrest =>
      have hne_uxv : u ++ (xb :: xrest) ++ v ≠ [] := by simp
      let headSym := (u ++ (xb :: xrest) ++ v).head hne_uxv
      let tailW := (u ++ (xb :: xrest) ++ v).tail
      have hdecomp : u ++ (xb :: xrest) ++ v = headSym :: tailW :=
        (List.cons_head_tail hne_uxv).symm
      have hstart1 : (grcowjfaToLBA A).Step
          ([], .startStep p, .leftM,
            (u ++ (xb :: xrest) ++ v).map .plain ++ List.replicate k .blank ++ [.rightM])
          ([.leftM], .checkAccept p, .plain headSym,
            tailW.map .plain ++ List.replicate k .blank ++ [.rightM]) := by
        rw [hdecomp]
        have h := LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A) (l := [])
          (b := .plain headSym) (t := tailW.map .plain ++ List.replicate k .blank ++ [.rightM])
          (hrule (.startMove p)) rfl
        simpa [List.append_assoc] using h
      have hstart2 : (grcowjfaToLBA A).Step
          ([.leftM], .checkAccept p, .plain headSym,
            tailW.map .plain ++ List.replicate k .blank ++ [.rightM])
          ([.leftM], .scan p ⟨[], Nat.zero_le _⟩, .plain headSym,
            tailW.map .plain ++ List.replicate k .blank ++ [.rightM]) :=
        LinearBoundedAutomaton.Step.stay (hrule (.beginScan p headSym)) rfl
      have hscan : ∀ (u₁ u₂ : List α), (∀ w ∈ A.activeWords p, ¬ w <:+: (u₁ ++ u₂)) →
          ∀ (a : α) (rest : List α),
            (u₂ ++ (a :: rest)) = (u₂ ++ (a :: rest)).head (by simp) :: (u₂ ++ (a :: rest)).tail →
            (grcowjfaToLBA A).StepStar
              (.leftM :: u₁.map .marked,
                .scan p ⟨tailWin (maxRuleLen A) u₁, tailWin_length_le _ _⟩,
                .plain ((u₂ ++ (a :: rest)).head (by simp)),
                ((u₂ ++ (a :: rest)).tail).map .plain ++ List.replicate k .blank ++ [.rightM])
              (.leftM :: (u₁ ++ u₂).map .marked,
                .scan p ⟨tailWin (maxRuleLen A) (u₁ ++ u₂), tailWin_length_le _ _⟩,
                .plain a, rest.map .plain ++ List.replicate k .blank ++ [.rightM]) := by
        intro u₁ u₂
        induction u₂ generalizing u₁ with
        | nil =>
          intro _ a rest _
          simpa using Relation.ReflTransGen.refl
        | cons ua u₂' ih =>
          intro hno a rest _
          have hno_suf : ∀ w ∈ A.activeWords p,
              ¬ w <:+ slideWin (maxRuleLen A) (tailWin (maxRuleLen A) u₁) ua := by
            intro w hw hsuf
            rw [slideWin_tailWin (one_le_maxRuleLen A)] at hsuf
            have hsuf' : w <:+ u₁ ++ [ua] :=
              (suffix_tailWin_iff (activeWords_length_le A hw)).mp hsuf
            have hinf : w <:+: u₁ ++ (ua :: u₂') :=
              hsuf'.isInfix.trans (by
                rw [show u₁ ++ (ua :: u₂') = (u₁ ++ [ua]) ++ u₂' by simp [List.append_assoc]]
                exact (List.prefix_append (u₁ ++ [ua]) u₂').isInfix)
            exact hno w hw hinf
          have hnext_ne : u₂' ++ (a :: rest) ≠ [] := by simp
          let hd2 := (u₂' ++ (a :: rest)).head hnext_ne
          let tl2 := (u₂' ++ (a :: rest)).tail
          have hdec2 : u₂' ++ (a :: rest) = hd2 :: tl2 := (List.cons_head_tail hnext_ne).symm
          have hstep_sk : (grcowjfaToLBA A).Step
              (.leftM :: u₁.map .marked,
                .scan p ⟨tailWin (maxRuleLen A) u₁, tailWin_length_le _ _⟩,
                .plain ua, (u₂' ++ (a :: rest)).map .plain ++ List.replicate k .blank ++ [.rightM])
              (.leftM :: (u₁ ++ [ua]).map .marked,
                .scan p ⟨tailWin (maxRuleLen A) (u₁ ++ [ua]), tailWin_length_le _ _⟩,
                .plain hd2, tl2.map .plain ++ List.replicate k .blank ++ [.rightM]) := by
            rw [hdec2]
            have hwin : (⟨slideWin (maxRuleLen A) (tailWin (maxRuleLen A) u₁) ua,
                  slideWin_length_le _ _ _⟩ : {l : List α // l.length ≤ maxRuleLen A}) =
                ⟨tailWin (maxRuleLen A) (u₁ ++ [ua]), tailWin_length_le _ _⟩ :=
              Subtype.ext (slideWin_tailWin (one_le_maxRuleLen A) u₁ ua)
            rw [← hwin]
            have h := LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := .leftM :: u₁.map .marked) (b := .plain hd2)
              (t := tl2.map .plain ++ List.replicate k .blank ++ [.rightM])
              (hrule (.scanSkip p ⟨tailWin (maxRuleLen A) u₁, tailWin_length_le _ _⟩ ua hno_suf))
              rfl
            simpa [List.map_append, List.append_assoc] using h
          have hrest := ih (u₁ ++ [ua])
            (by simpa [List.append_assoc] using hno) a rest (List.cons_head_tail hnext_ne).symm
          simpa [List.append_assoc] using Relation.ReflTransGen.head hstep_sk hrest
      have hscan_u := hscan [] u (by simpa using hnear1) xb (xrest ++ v) (by simp)
      simp only [List.nil_append, List.map_nil, tailWin, List.length_nil, Nat.zero_sub,
        List.drop_zero] at hscan_u
      have hcomm : (grcowjfaToLBA A).Step
          (.leftM :: u.map .marked, .scan p ⟨tailWin (maxRuleLen A) u, tailWin_length_le _ _⟩,
            .plain xb, (xrest ++ v).map .plain ++ List.replicate k .blank ++ [.rightM])
          (.leftM :: u.map .marked,
            .matchRule q ⟨xb :: xrest, le_maxRuleLen A hr⟩,
            .plain xb, (xrest ++ v).map .plain ++ List.replicate k .blank ++ [.rightM]) :=
        LinearBoundedAutomaton.Step.stay
          (hrule (.scanCommit ⟨p, xb :: xrest, q⟩ hr
            ⟨tailWin (maxRuleLen A) u, tailWin_length_le _ _⟩ xb
            ((noWinOverlap_tailWin_iff (le_maxRuleLen A hr)).mpr hnear2))) rfl
      have hmatch : ∀ (rem : List α) (hlen : rem.length ≤ maxRuleLen A) (done : ℕ),
          (grcowjfaToLBA A).StepStar
            (.leftM :: u.map .marked ++ List.replicate done .blank,
              .matchRule q ⟨rem, hlen⟩,
              headOrLeftM ((rem ++ v).map .plain ++ List.replicate k .blank ++ [.rightM]),
              tailOrNil ((rem ++ v).map .plain ++ List.replicate k .blank ++ [.rightM]))
            (.leftM :: u.map .marked ++ List.replicate (done + rem.length) .blank,
              .matchRule q ⟨[], Nat.zero_le _⟩,
              headOrLeftM (v.map .plain ++ List.replicate k .blank ++ [.rightM]),
              tailOrNil (v.map .plain ++ List.replicate k .blank ++ [.rightM])) := by
        intro rem
        induction rem with
        | nil => intro _ done; simpa using Relation.ReflTransGen.refl
        | cons c rem' ih =>
          intro hlen done
          have hlen' : rem'.length ≤ maxRuleLen A := by simp at hlen; omega
          have hne_next : (rem' ++ v).map SimSym.plain ++
              List.replicate k SimSym.blank ++ [SimSym.rightM] ≠ [] := by simp
          let hd_n := ((rem' ++ v).map SimSym.plain ++
            List.replicate k SimSym.blank ++ [SimSym.rightM]).head hne_next
          let tl_n := ((rem' ++ v).map SimSym.plain ++
            List.replicate k SimSym.blank ++ [SimSym.rightM]).tail
          have hdec_n : (rem' ++ v).map SimSym.plain ++
              List.replicate k SimSym.blank ++ [SimSym.rightM] = hd_n :: tl_n :=
            (List.cons_head_tail hne_next).symm
          have hstep_m : (grcowjfaToLBA A).Step
              (.leftM :: u.map .marked ++ List.replicate done .blank,
                .matchRule q ⟨c :: rem', hlen⟩, .plain c,
                (rem' ++ v).map .plain ++ List.replicate k .blank ++ [.rightM])
              (.leftM :: u.map .marked ++ List.replicate (done + 1) .blank,
                .matchRule q ⟨rem', hlen'⟩, hd_n, tl_n) := by
            rw [hdec_n]
            have h := LinearBoundedAutomaton.Step.right (M := grcowjfaToLBA A)
              (l := .leftM :: u.map .marked ++ List.replicate done .blank) (b := hd_n) (t := tl_n)
              (hrule (.matchCons q c rem' hlen)) rfl
            simpa [List.replicate_succ', List.append_assoc] using h
          have hrest := ih hlen' (done + 1)
          rw [hdec_n] at hrest
          simpa [headOrLeftM, tailOrNil, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            Relation.ReflTransGen.head hstep_m hrest
      have hmatch_all := hmatch (xb :: xrest) (le_maxRuleLen A hr) 0
      simp only [List.replicate_zero, List.append_nil, Nat.zero_add, List.cons_append,
        List.map_cons, headOrLeftM, tailOrNil] at hmatch_all
      let T : List (SimSym α) :=
        u.map .marked ++ List.replicate (xb :: xrest).length .blank ++
          v.map .plain ++ List.replicate k .blank
      have hT_in : ∀ s ∈ T, IsInner s := by
        intro s hs
        simp only [T, List.mem_append, List.mem_map, List.mem_replicate] at hs
        rcases hs with ((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩ <;> trivial
      have hne_end : v.map SimSym.plain ++
          List.replicate k SimSym.blank ++ [SimSym.rightM] ≠ [] := by simp
      let hd_e := (v.map SimSym.plain ++
        List.replicate k SimSym.blank ++ [SimSym.rightM]).head hne_end
      let tl_e := (v.map SimSym.plain ++
        List.replicate k SimSym.blank ++ [SimSym.rightM]).tail
      have hdec_e : v.map SimSym.plain ++
          List.replicate k SimSym.blank ++ [SimSym.rightM] = hd_e :: tl_e :=
        (List.cons_head_tail hne_end).symm
      have hhd_in : IsInner hd_e ∨ hd_e = .rightM := by
        have hm : hd_e ∈ v.map SimSym.plain ++
            List.replicate k SimSym.blank ++ [SimSym.rightM] := by
          rw [hdec_e]; exact List.mem_cons_self
        simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton] at hm
        rcases hm with (⟨_, _, h⟩ | ⟨_, h⟩) | h
        · rw [← h]; exact Or.inl trivial
        · rw [h]; exact Or.inl trivial
        · exact Or.inr h
      have hhd_nl : hd_e ≠ .leftM := by
        rcases hhd_in with hin | heq
        · exact (isInner_ne_markers hin).1
        · rw [heq]; simp
      have hdone : (grcowjfaToLBA A).Step
          (.leftM :: u.map .marked ++ List.replicate (xb :: xrest).length .blank,
            .matchRule q ⟨[], Nat.zero_le _⟩, hd_e, tl_e)
          (.leftM :: u.map .marked ++ List.replicate (xb :: xrest).length .blank,
            .sortRewind q, hd_e, tl_e) :=
        LinearBoundedAutomaton.Step.stay (hrule (.matchDone q hd_e hhd_nl)) rfl
      have hrew := sim_rewind A q (u.map .marked ++ List.replicate (xb :: xrest).length .blank)
        tl_e hd_e
        (by intro s hs; simp only [List.mem_append, List.mem_map, List.mem_replicate] at hs
            rcases hs with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial)
        hhd_in
      have hT_cat : (u.map .marked ++ List.replicate (xb :: xrest).length .blank) ++
          [hd_e] ++ tl_e = T ++ [.rightM] := by
        have h1 : [hd_e] ++ tl_e =
            v.map SimSym.plain ++ List.replicate k SimSym.blank ++ [SimSym.rightM] := by
          simpa using hdec_e.symm
        simp only [List.append_assoc, h1, T]
      have hrew_cfg : ([SimSym.leftM], SimState.sortRight q false,
          headOrLeftM ((u.map .marked ++ List.replicate (xb :: xrest).length .blank) ++
            [hd_e] ++ tl_e),
          tailOrNil ((u.map .marked ++ List.replicate (xb :: xrest).length .blank) ++
            [hd_e] ++ tl_e)) = cfgOfSortRight A q T := by
        rw [hT_cat]
        cases T with
        | nil => rfl
        | cons _ _ => rfl
      rw [hrew_cfg] at hrew
      have hsort := sim_sort_and_unmark A q T hT_in
      have hplT : extractPlain T = v := by
        simp [T, extractPlain_append, extractPlain_map_plain, extractPlain_map_marked,
          extractPlain_replicate_blank]
      have hmkT : extractMarked T = u := by
        simp [T, extractMarked_append, extractMarked_map_plain, extractMarked_map_marked,
          extractMarked_replicate_blank]
      rw [hplT, hmkT] at hsort
      refine ⟨T.count .blank, ?_⟩
      rw [hdec_e] at hmatch_all
      have hhead_eq : headSym = (u ++ (xb :: (xrest ++ v))).head (by simp) := by
        cases u <;> simp [headSym]
      have htail_eq : tailW = (u ++ (xb :: (xrest ++ v))).tail := by
        cases u <;> simp [tailW]
      rw [hhead_eq, htail_eq] at hstart1 hstart2
      exact (((((Relation.ReflTransGen.head hstart1 (Relation.ReflTransGen.single hstart2)).trans
        hscan_u).tail hcomm).trans hmatch_all).tail hdone).trans (hrew.trans hsort)

end Papers.arxiv_2106_03852
