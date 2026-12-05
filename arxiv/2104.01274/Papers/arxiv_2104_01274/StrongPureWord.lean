module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.WordNormalForm

/-!
# Run-Length Encoding on `P`-Syllables and Strong-Pure Continuant Injectivity

This module develops a canonical run-length encoding engine on `List PSyllable` (including cyclic
rotation invariance for cyclically valid run lists) and proves that `continuant` is injective on
strong-pure integer continuant sequences `IsStrongPureSeq`.

## Main declarations

* `expandRuns`, `IsValidRuns`, `rle`, `isValidRuns_rle`, `expandRuns_rle`, `rle_expandRuns`,
  `expandRuns_injective_on_valid`, `IsCyclicValidRuns`, `isRotated_expandRuns_iff`: run-length
  encoding on `P`-syllables, bijection with valid run lists, and cyclic rotation equivalence.
* `Has232`, `IsStrongPureSeq`, `posBlockSyllables`, `negBlockSyllables`,
  `spOfContinuant_posBlock`, `spOfContinuant_negBlock`, `strongPureSyllables`,
  `spOfContinuant_isStrongPureSeq`: exact reduced `{S, P}` word and `P`-syllable encodings for
  positive, negative, and strong-pure continuant sequences.
* `hasTwoGeTwoBeforeOneGeTwo`, `isNegBlockStart`, `strongPureSyllables_injective`,
  `eq_of_isStrongPureSeq_of_continuant_eq`: unique decoding from `P`-syllables and injectivity of
  `continuant` on `IsStrongPureSeq`.

## Source correspondence

Supports `01_ordner/06_Minimality.tex` (``,
``, ``) and
`01_ordner/07_Conjugacy.tex` (``, ``).

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup

open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Run-Length Encoding on `PSyllable` -/

/-- Expand a list of `(syllable, multiplicity)` runs into a flat list of `P`-syllables. -/
def expandRuns (rs : List (PSyllable × ℕ)) : List PSyllable :=
  rs.flatMap fun p ↦ List.replicate p.2 p.1
theorem expandRuns_def (rs : List (PSyllable × ℕ)) :
    expandRuns rs = rs.flatMap fun p ↦ List.replicate p.2 p.1 := by rfl
@[simp, grind =] theorem expandRuns_nil : expandRuns [] = [] := by rfl
@[simp, grind =] theorem expandRuns_cons (p : PSyllable × ℕ) (rs : List (PSyllable × ℕ)) :
    expandRuns (p :: rs) = List.replicate p.2 p.1 ++ expandRuns rs := by rfl
@[simp, grind =] theorem expandRuns_append (r₁ r₂ : List (PSyllable × ℕ)) :
    expandRuns (r₁ ++ r₂) = expandRuns r₁ ++ expandRuns r₂ := by simp [expandRuns]

/-- A run list is valid if every multiplicity is positive and adjacent runs carry distinct
syllables. -/
def IsValidRuns : List (PSyllable × ℕ) → Prop
  | [] => True | [p] => 0 < p.2
  | p₁ :: p₂ :: rest => 0 < p₁.2 ∧ p₁.1 ≠ p₂.1 ∧ IsValidRuns (p₂ :: rest)
theorem isValidRuns_def (rs : List (PSyllable × ℕ)) :
    IsValidRuns rs ↔ match rs with
      | [] => True | [p] => 0 < p.2
      | p₁ :: p₂ :: rest => 0 < p₁.2 ∧ p₁.1 ≠ p₂.1 ∧ IsValidRuns (p₂ :: rest) := by
  rcases rs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
@[simp] theorem isValidRuns_nil : IsValidRuns [] := trivial
@[simp, grind =] theorem isValidRuns_singleton (p : PSyllable × ℕ) :
    IsValidRuns [p] ↔ 0 < p.2 := Iff.rfl
@[simp, grind =] theorem isValidRuns_cons_cons (p₁ p₂ : PSyllable × ℕ)
    (rest : List (PSyllable × ℕ)) :
    IsValidRuns (p₁ :: p₂ :: rest) ↔ 0 < p₁.2 ∧ p₁.1 ≠ p₂.1 ∧ IsValidRuns (p₂ :: rest) := Iff.rfl
theorem isValidRuns_cons_iff (p : PSyllable × ℕ) (rs : List (PSyllable × ℕ)) :
    IsValidRuns (p :: rs) ↔ 0 < p.2 ∧ IsValidRuns rs ∧ ∀ q ∈ rs.head?, p.1 ≠ q.1 := by
  cases rs <;> simp [and_left_comm, and_comm]
theorem isValidRuns_append_iff (r₁ r₂ : List (PSyllable × ℕ)) :
    IsValidRuns (r₁ ++ r₂) ↔ IsValidRuns r₁ ∧ IsValidRuns r₂ ∧
      ∀ a ∈ r₁.getLast?, ∀ b ∈ r₂.head?, a.1 ≠ b.1 := by
  induction r₁ with
  | nil => simp
  | cons p rest ih =>
    rcases rest with _ | ⟨q, qs⟩; · simp [isValidRuns_cons_iff]
    simp only [List.cons_append, isValidRuns_cons_cons,
      show (p :: q :: qs).getLast? = (q :: qs).getLast? from rfl]
    rw [show q :: (qs ++ r₂) = (q :: qs) ++ r₂ from rfl, ih]; tauto
/-- Appending two valid run lists whose boundary syllables differ yields a valid run list. -/
theorem IsValidRuns.append {r₁ r₂ : List (PSyllable × ℕ)} (h₁ : IsValidRuns r₁)
    (h₂ : IsValidRuns r₂) (hsep : ∀ a ∈ r₁.getLast?, ∀ b ∈ r₂.head?, a.1 ≠ b.1) :
    IsValidRuns (r₁ ++ r₂) := (isValidRuns_append_iff r₁ r₂).mpr ⟨h₁, h₂, hsep⟩
/-- Prefix closure of `IsValidRuns`. -/
theorem IsValidRuns.of_append_left {r₁ r₂ : List (PSyllable × ℕ)} (h : IsValidRuns (r₁ ++ r₂)) :
    IsValidRuns r₁ := ((isValidRuns_append_iff r₁ r₂).mp h).1
/-- Suffix closure of `IsValidRuns`. -/
theorem IsValidRuns.of_append_right {r₁ r₂ : List (PSyllable × ℕ)} (h : IsValidRuns (r₁ ++ r₂)) :
    IsValidRuns r₂ := ((isValidRuns_append_iff r₁ r₂).mp h).2.1

/-- Canonical run-length encoder on `List PSyllable`. -/
def rle : List PSyllable → List (PSyllable × ℕ)
  | [] => [] | e :: rest => match rle rest with
    | (e', k) :: rs => if e = e' then (e', k + 1) :: rs else (e, 1) :: (e', k) :: rs
    | [] => [(e, 1)]
theorem rle_def (s : List PSyllable) : rle s = match s with
    | [] => [] | e :: rest => match rle rest with
      | (e', k) :: rs => if e = e' then (e', k + 1) :: rs else (e, 1) :: (e', k) :: rs
      | [] => [(e, 1)] := by cases s <;> rfl
@[simp, grind =] theorem rle_nil : rle [] = [] := by rfl
@[simp, grind =] theorem rle_singleton (e : PSyllable) : rle [e] = [(e, 1)] := by rfl
theorem rle_cons (e : PSyllable) (rest : List PSyllable) :
    rle (e :: rest) = match rle rest with
      | (e', k) :: rs => if e = e' then (e', k + 1) :: rs else (e, 1) :: (e', k) :: rs
      | [] => [(e, 1)] := by rfl
/-- The canonical run-length encoding of any syllable list is valid. -/
@[simp] theorem isValidRuns_rle : ∀ s : List PSyllable, IsValidRuns (rle s)
  | [] => by simp
  | e :: rest => by
    have ih := isValidRuns_rle rest; rw [rle_cons]; rcases hr : rle rest with _ | ⟨⟨e', k⟩, rs⟩
    · simp
    · rw [hr] at ih; dsimp only; split_ifs with heq
      · rw [isValidRuns_cons_iff] at ih ⊢; exact ⟨Nat.succ_pos k, ih.2.1, ih.2.2⟩
      · exact ⟨Nat.one_pos, heq, ih⟩
/-- Expanding `rle s` recovers `s`. -/
@[simp, grind =] theorem expandRuns_rle : ∀ s : List PSyllable, expandRuns (rle s) = s
  | [] => rfl
  | e :: rest => by
    have ih := expandRuns_rle rest; rw [rle_cons]; rcases hr : rle rest with _ | ⟨⟨e', k⟩, rs⟩
    · rw [hr] at ih; simp [← ih]
    · rw [hr] at ih; dsimp only; split_ifs with heq
      · subst heq; simpa [List.replicate_succ] using congrArg (e :: ·) ih
      · simpa using congrArg (e :: ·) ih
private lemma rle_rep (e : PSyllable) (s : List PSyllable) (hsep : ∀ q ∈ (rle s).head?, e ≠ q.1) :
    ∀ n : ℕ, rle (List.replicate (n + 1) e ++ s) = (e, n + 1) :: rle s
  | 0 => by
    rw [List.replicate_one, List.singleton_append, rle_cons]
    rcases hr : rle s with _ | ⟨⟨e', k⟩, rs⟩; · rfl
    have hne : e ≠ e' := hsep (e', k) (by rw [hr]; rfl); simp [hne]
  | n + 1 => by rw [List.replicate_succ, List.cons_append, rle_cons, rle_rep e s hsep n]; simp
/-- Run-length encoding is a left inverse to `expandRuns` on valid run lists. -/
theorem rle_expandRuns : ∀ {rs : List (PSyllable × ℕ)}, IsValidRuns rs → rle (expandRuns rs) = rs
  | [], _ => rfl
  | (e, k) :: rest, h => by
    obtain ⟨hpos, hrest, hsep⟩ := (isValidRuns_cons_iff (e, k) rest).mp h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have ih := rle_expandRuns hrest
    rw [expandRuns_cons, rle_rep e (expandRuns rest) (by rwa [ih]) n, ih]
/-- `expandRuns` is injective on valid run lists. -/
theorem expandRuns_injective_on_valid {r₁ r₂ : List (PSyllable × ℕ)} (h₁ : IsValidRuns r₁)
    (h₂ : IsValidRuns r₂) (heq : expandRuns r₁ = expandRuns r₂) : r₁ = r₂ := by
  rw [← rle_expandRuns h₁, heq, rle_expandRuns h₂]
/-- Run-length encoding distributes over concatenation when boundary run syllables differ. -/
theorem rle_append_of_ne {s₁ s₂ : List PSyllable}
    (hsep : ∀ a ∈ (rle s₁).getLast?, ∀ b ∈ (rle s₂).head?, a.1 ≠ b.1) :
    rle (s₁ ++ s₂) = rle s₁ ++ rle s₂ := by
  have hv := (isValidRuns_rle s₁).append (isValidRuns_rle s₂) hsep
  rw [← (by simp : expandRuns (rle s₁ ++ rle s₂) = s₁ ++ s₂), rle_expandRuns hv]

/-- A run list is cyclically valid if it is valid, nonempty, and its first and last runs have
distinct syllables. -/
def IsCyclicValidRuns (rs : List (PSyllable × ℕ)) : Prop :=
  IsValidRuns rs ∧ rs ≠ [] ∧ ∀ a ∈ rs.head?, ∀ b ∈ rs.getLast?, a.1 ≠ b.1
theorem isCyclicValidRuns_def (rs : List (PSyllable × ℕ)) :
    IsCyclicValidRuns rs ↔
      IsValidRuns rs ∧ rs ≠ [] ∧ ∀ a ∈ rs.head?, ∀ b ∈ rs.getLast?, a.1 ≠ b.1 := Iff.rfl
@[simp] theorem isCyclicValidRuns_iff (rs : List (PSyllable × ℕ)) :
    IsCyclicValidRuns rs ↔
      IsValidRuns rs ∧ rs ≠ [] ∧ ∀ a ∈ rs.head?, ∀ b ∈ rs.getLast?, a.1 ≠ b.1 := Iff.rfl
private lemma head?_expandRuns {rs : List (PSyllable × ℕ)} (h : IsValidRuns rs) :
    (expandRuns rs).head? = rs.head?.map Prod.fst := by
  rcases rs with _ | ⟨p, rest⟩; · rfl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt ((isValidRuns_cons_iff p rest).mp h).1); simp [hn, List.replicate_succ]
private lemma getLast?_expandRuns : ∀ {rs : List (PSyllable × ℕ)},
    IsValidRuns rs → (expandRuns rs).getLast? = rs.getLast?.map Prod.fst
  | [], _ => rfl
  | p :: rest, h => by
    rw [isValidRuns_cons_iff] at h; rcases rest with _ | ⟨q, qs⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.1)
      simp [hn, List.replicate_succ']
    · have hne : expandRuns (q :: qs) ≠ [] := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt ((isValidRuns_cons_iff q qs).mp h.2.1).1); simp [hn, List.replicate_succ]
      rw [expandRuns_cons, List.getLast?_append_of_ne_nil _ hne, getLast?_expandRuns h.2.1]; rfl
private lemma split_expandRuns :
    ∀ {rs : List (PSyllable × ℕ)} {u v : List PSyllable}, expandRuns rs = u ++ v →
      (∃ a b, rs = a ++ b ∧ u = expandRuns a ∧ v = expandRuns b) ∨
      (∃ a e k₁ k₂ b, rs = a ++ [(e, k₁ + k₂)] ++ b ∧ 0 < k₁ ∧ 0 < k₂ ∧
        u = expandRuns a ++ List.replicate k₁ e ∧ v = List.replicate k₂ e ++ expandRuns b)
  | [], _, _, h => have huv := List.append_eq_nil_iff.mp h.symm; Or.inl ⟨[], [], rfl, huv.1, huv.2⟩
  | (e, k) :: rest, u, v, h => by
    rw [expandRuns_cons] at h; dsimp only at h
    by_cases hlt : u.length < k
    · have hlen : u.length ≤ (List.replicate k e).length := by simp; omega
      have ht := congrArg (List.take u.length) h; have hd := congrArg (List.drop u.length) h
      rw [List.take_append_of_le_length hlen, List.take_left] at ht
      rw [List.drop_append_of_le_length hlen, List.drop_left] at hd
      rcases Nat.eq_zero_or_pos u.length with h0 | hpos
      · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero h0
        exact Or.inl ⟨[], (e, k) :: rest, rfl, rfl, by simpa using h.symm⟩
      · exact Or.inr ⟨[], e, u.length, k - u.length, rest,
          by simp [Nat.add_sub_of_le (Nat.le_of_lt hlt)], hpos, Nat.sub_pos_of_lt hlt,
          by simpa [Nat.min_eq_left (Nat.le_of_lt hlt)] using ht.symm, by simpa using hd.symm⟩
    · have hle : (List.replicate k e).length ≤ u.length := by simp; omega
      have ht := congrArg (List.take (List.replicate k e).length) h
      have hd := congrArg (List.drop (List.replicate k e).length) h
      rw [List.take_left, List.take_append_of_le_length hle] at ht
      rw [List.drop_left, List.drop_append_of_le_length hle] at hd
      have hu_eq : u = List.replicate k e ++ u.drop k := by
        rw [(by simpa using ht : List.replicate k e = u.take k), List.take_append_drop]
      rcases split_expandRuns (by simpa using hd) with
          ⟨a, b, rfl, hu', hv⟩ | ⟨a, e', k₁, k₂, b, rfl, hk₁, hk₂, hu', hv⟩
      · exact Or.inl ⟨(e, k) :: a, b, rfl, by rw [hu_eq, hu']; rfl, hv⟩
      · exact Or.inr ⟨(e, k) :: a, e', k₁, k₂, b, rfl, hk₁, hk₂,
          by rw [hu_eq, hu', expandRuns_cons, List.append_assoc], hv⟩
/-- Cyclic rotation invariance of `expandRuns` on cyclically valid run lists. -/
theorem isRotated_expandRuns_iff {r₁ r₂ : List (PSyllable × ℕ)}
    (h₁ : IsCyclicValidRuns r₁) (h₂ : IsCyclicValidRuns r₂) :
    List.IsRotated (expandRuns r₁) (expandRuns r₂) ↔ List.IsRotated r₁ r₂ := by
  constructor
  · intro hrot; obtain ⟨k, hk⟩ := hrot.symm; set m := k % (expandRuns r₂).length
    have h₁_eq : expandRuns r₁ = (expandRuns r₂).drop m ++ (expandRuns r₂).take m := by
      rw [← hk, List.rotate_eq_drop_append_take_mod]
    rcases split_expandRuns (List.take_append_drop m (expandRuns r₂)).symm with
        ⟨a, b, hr₂, hu, hv⟩ | ⟨a, e, k₁, k₂, b, _, hk₁, hk₂, hu, hv⟩
    · have hvalid_ba : IsValidRuns (b ++ a) := by
        rcases eq_or_ne a [] with rfl | ha; · simpa [hr₂] using h₂.1
        rcases eq_or_ne b [] with rfl | hb; · simpa [hr₂] using h₂.1
        have hab : IsValidRuns (a ++ b) := hr₂ ▸ h₂.1
        refine hab.of_append_right.append hab.of_append_left fun x hx y hy ↦
          (h₂.2.2 y (by rw [hr₂, List.head?_append_of_ne_nil a ha]; exact hy) x
            (by rw [hr₂, List.getLast?_append_of_ne_nil a hb]; exact hx)).symm
      rw [expandRuns_injective_on_valid h₁.1 hvalid_ba (by rw [h₁_eq, hv, hu, expandRuns_append]),
        hr₂]; exact List.isRotated_append
    · obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₁)
      obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₂)
      have hh : (expandRuns r₁).head? = some e := by rw [h₁_eq, hv, hm₂, List.replicate_succ]; rfl
      have hl : (expandRuns r₁).getLast? = some e := by
        rw [h₁_eq, hu, hm₁, List.replicate_succ', ← List.append_assoc, ← List.append_assoc,
          List.getLast?_concat]
      rw [head?_expandRuns h₁.1, Option.map_eq_some_iff] at hh
      rw [getLast?_expandRuns h₁.1, Option.map_eq_some_iff] at hl
      obtain ⟨a₀, ha₀, ha₀e⟩ := hh; obtain ⟨b₀, hb₀, hb₀e⟩ := hl
      exact absurd (ha₀e.trans hb₀e.symm) (h₁.2.2 a₀ ha₀ b₀ hb₀)
  · intro hrot; obtain ⟨k, rfl⟩ := hrot; set m := k % r₁.length
    rw [List.rotate_eq_drop_append_take_mod, expandRuns_append]
    conv_lhs => rw [← List.take_append_drop m r₁, expandRuns_append]
    exact List.isRotated_append

/-! ### 2. `IsStrongPureSeq` and Block `P`-Syllable Decomposition -/

/-- A sequence of integers contains a forbidden `(2, 3, ..., 3, 2)` pattern (`l ≥ 0` threes). -/
def Has232 (c : List ℤ) : Prop :=
  ∃ u v : List ℤ, ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v
theorem has232_def (c : List ℤ) :
    Has232 c ↔ ∃ u v : List ℤ, ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl
@[simp] theorem has232_iff (c : List ℤ) :
    Has232 c ↔ ∃ u v : List ℤ, ∃ l : ℕ, c = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl

/-- A strong-pure integer continuant sequence: nonempty, entries in `(-∞, -3] ∪ [2, ∞)`,
first and last entries at least `4`, and avoiding `(2, 3^l, 2)` patterns. -/
def IsStrongPureSeq (c : List ℤ) : Prop :=
  c ≠ [] ∧ (∀ x ∈ c, 2 ≤ x ∨ x ≤ -3) ∧
    (∀ h : c ≠ [], 4 ≤ c.head h ∧ 4 ≤ c.getLast h) ∧ ¬ Has232 c
theorem isStrongPureSeq_def (c : List ℤ) :
    IsStrongPureSeq c ↔ c ≠ [] ∧ (∀ x ∈ c, 2 ≤ x ∨ x ≤ -3) ∧
      (∀ h : c ≠ [], 4 ≤ c.head h ∧ 4 ≤ c.getLast h) ∧ ¬ Has232 c := Iff.rfl
@[simp] theorem isStrongPureSeq_iff (c : List ℤ) :
    IsStrongPureSeq c ↔ c ≠ [] ∧ (∀ x ∈ c, 2 ≤ x ∨ x ≤ -3) ∧
      (∀ h : c ≠ [], 4 ≤ c.head h ∧ 4 ≤ c.getLast h) ∧ ¬ Has232 c := Iff.rfl

/-- `P`-syllable block encoding of a positive continuant block `P` (`∀ x ∈ P, 2 ≤ x`), satisfying
`spOfContinuant P ++ [.S] = wordOfPSyllables (posBlockSyllables P)`. -/
def posBlockSyllables : List ℤ → List PSyllable
  | [] => []
  | x :: rest => .one :: List.replicate (x - 2).toNat .one ++ posContinuantSyllables rest ++ [.one]
theorem posBlockSyllables_def (P : List ℤ) : posBlockSyllables P = match P with
    | [] => [] | x :: rest =>
      .one :: List.replicate (x - 2).toNat .one ++ posContinuantSyllables rest ++ [.one] := by
  cases P <;> rfl
@[simp, grind =] theorem posBlockSyllables_nil : posBlockSyllables [] = [] := by rfl
@[simp, grind =] theorem posBlockSyllables_cons (x : ℤ) (rest : List ℤ) :
    posBlockSyllables (x :: rest) =
      .one :: List.replicate (x - 2).toNat .one ++ posContinuantSyllables rest ++ [.one] := by rfl
theorem posBlockSyllables_singleton {x : ℤ} (hx : 2 ≤ x) :
    posBlockSyllables [x] = List.replicate x.toNat .one := by
  rw [posBlockSyllables_cons, posContinuantSyllables_nil, List.append_nil,
    show x.toNat = (x - 2).toNat + 1 + 1 by omega, List.replicate_succ, List.replicate_succ']; rfl

/-- `P`-syllable block encoding of a negated continuant block `b.map Neg.neg` (`∀ x ∈ b, 2 ≤ x`),
satisfying `spOfContinuant (b.map Neg.neg) = [.S] ++ wordOfPSyllables (negBlockSyllables b)`. -/
def negBlockSyllables : List ℤ → List PSyllable
  | [] => []
  | x :: rest => .two :: List.replicate (x - 2).toNat .two ++ negContinuantSyllables rest ++ [.two]
theorem negBlockSyllables_def (b : List ℤ) : negBlockSyllables b = match b with
    | [] => [] | x :: rest =>
      .two :: List.replicate (x - 2).toNat .two ++ negContinuantSyllables rest ++ [.two] := by
  cases b <;> rfl
@[simp, grind =] theorem negBlockSyllables_nil : negBlockSyllables [] = [] := by rfl
@[simp, grind =] theorem negBlockSyllables_cons (x : ℤ) (rest : List ℤ) :
    negBlockSyllables (x :: rest) =
      .two :: List.replicate (x - 2).toNat .two ++ negContinuantSyllables rest ++ [.two] := by rfl
theorem negBlockSyllables_singleton {x : ℤ} (hx : 2 ≤ x) :
    negBlockSyllables [x] = List.replicate x.toNat .two := by
  rw [negBlockSyllables_cons, negContinuantSyllables_nil, List.append_nil,
    show x.toNat = (x - 2).toNat + 1 + 1 by omega, List.replicate_succ, List.replicate_succ']; rfl

private lemma replicate_PS_eq (e : PSyllable) :
    ∀ n : ℕ, (List.replicate n [e.toToken, .S]).flatten = wordOfPSyllables (List.replicate n e)
  | 0 => by simp | n + 1 => by simp [List.replicate_succ, replicate_PS_eq e n]
private lemma spSingle_pos_eq {x : ℤ} (hx : 2 ≤ x) :
    spSingle x = wordOfPSyllables (.one :: List.replicate (x - 2).toNat .one) ++ [.P1] := by
  rw [spSingle_def]; split_ifs; · omega
  · rw [show (x - 1).toNat = (x - 2).toNat + 1 by omega, List.replicate_succ, List.flatten_cons,
      ← PSyllable.toToken_one, replicate_PS_eq .one, wordOfPSyllables_cons]; simp
  · omega
private lemma spSingle_neg_eq {x : ℤ} (hx : 2 ≤ x) :
    spSingle (-x) = [.S] ++ wordOfPSyllables (negBlockSyllables [x]) := by
  rw [spSingle_def]; split_ifs; · omega
  · omega
  · rw [neg_neg, ← PSyllable.toToken_two, replicate_PS_eq .two, negBlockSyllables_singleton hx]

/-- Exact reduced `{S, P}` word identity for a positive continuant block `P`:
`spOfContinuant P ++ [.S] = wordOfPSyllables (posBlockSyllables P)`. -/
theorem spOfContinuant_posBlock {P : List ℤ} (hP : P ≠ []) (h2 : ∀ x ∈ P, 2 ≤ x) :
    spOfContinuant P ++ [.S] = wordOfPSyllables (posBlockSyllables P) := by
  rcases P with _ | ⟨x, rest⟩; · exact absurd rfl hP
  induction rest generalizing x with
  | nil =>
    rw [spOfContinuant_singleton, spSingle_pos_eq (h2 x (by simp)), posBlockSyllables_cons]
    simp [wordOfPSyllables_append]
  | cons y ys ih =>
    have hih := ih y (List.cons_ne_nil y ys) (fun z hz ↦ h2 z (by simp [hz]))
    set pre := .one :: List.replicate (x - 2).toNat .one ++ posContinuantSyllables (y :: ys)
    have hfull : IsReducedSPWord ((wordOfPSyllables pre ++ [.P1]) ++ [.S]) := by
      rw [show (wordOfPSyllables pre ++ [.P1]) ++ [.S] = wordOfPSyllables (pre ++ [.one]) by
        simp [wordOfPSyllables_append]]; exact isReducedSPWord_wordOfPSyllables _
    have hsp : spOfContinuant (x :: y :: ys) = wordOfPSyllables pre ++ [.P1] := by
      apply eq_of_isReducedSPWord_of_evalSPWord_eq (isReducedSPWord_spOfContinuant _)
        hfull.of_append_left
      apply mul_right_cancel (b := evalSPToken .S)
      rw [evalSPWord_spOfContinuant, continuant_cons, ← evalSPWord_spSingle,
        ← evalSPWord_spOfContinuant, mul_assoc, ← evalSPWord_singleton .S, ← evalSPWord_append,
        hih, spSingle_pos_eq (h2 x (by simp))]
      simp only [pre, posBlockSyllables_cons, List.cons_append, posContinuantSyllables_cons,
        wordOfPSyllables_cons, wordOfPSyllables_append, wordOfPSyllables_nil, evalSPWord_append,
        evalSPWord_cons, evalSPWord_nil, mul_one, PSyllable.toToken_one, PSyllable.toToken_two,
        ← mul_assoc]; simp only [mul_assoc, evalSPToken_P1_mul_P1]
    rw [hsp, posBlockSyllables_cons]; simp [pre, wordOfPSyllables_append]

/-- Exact reduced `{S, P}` word identity for a negated continuant block `b.map Neg.neg`:
`spOfContinuant (b.map Neg.neg) = [.S] ++ wordOfPSyllables (negBlockSyllables b)`. -/
theorem spOfContinuant_negBlock {b : List ℤ} (hb : b ≠ []) (h2 : ∀ x ∈ b, 2 ≤ x) :
    spOfContinuant (b.map Neg.neg) = [.S] ++ wordOfPSyllables (negBlockSyllables b) := by
  rcases b with _ | ⟨x, rest⟩; · exact absurd rfl hb
  induction rest generalizing x with
  | nil => rw [List.map_singleton, spOfContinuant_singleton]; exact spSingle_neg_eq (h2 x (by simp))
  | cons y ys ih =>
    have hih := ih y (List.cons_ne_nil y ys) (fun z hz ↦ h2 z (by simp [hz]))
    have hred : IsReducedSPWord ([.S] ++ wordOfPSyllables (negBlockSyllables (x :: y :: ys))) := by
      rw [isReducedSPWord_append_iff]
      refine ⟨isReducedSPWord_singleton .S, isReducedSPWord_wordOfPSyllables _, ?_⟩
      rintro _ ⟨⟩ _ hb'; simp only [negBlockSyllables_cons, List.cons_append,
        wordOfPSyllables_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
      subst hb'; simp
    apply eq_of_isReducedSPWord_of_evalSPWord_eq (isReducedSPWord_spOfContinuant _) hred
    rw [evalSPWord_spOfContinuant, List.map_cons, continuant_cons, ← evalSPWord_spSingle,
      ← evalSPWord_spOfContinuant, spSingle_neg_eq (h2 x (by simp)), hih]
    simp only [negBlockSyllables_cons, negContinuantSyllables_nil, List.append_nil,
      List.cons_append, negContinuantSyllables_cons, wordOfPSyllables_cons, wordOfPSyllables_nil,
      wordOfPSyllables_append, evalSPWord_append, evalSPWord_cons, evalSPWord_nil, mul_one,
      PSyllable.toToken_one, PSyllable.toToken_two, ← mul_assoc]
    simp only [mul_assoc, evalSPToken_S_mul_S, one_mul, evalSPToken_P2_mul_P2]

/-- Continuation of the `P`-syllable encoding of a strong-pure integer sequence, tracking whether
the immediately preceding entry was positive (`true`) or negative (`false`). -/
def strongPureTail : Bool → List ℤ → List PSyllable
  | true, [] => [.one] | false, [] => [.two]
  | prevPos, x :: rest =>
    if 0 < x then (if prevPos then [.two] else [.two, .one]) ++
        List.replicate (x - 2).toNat .one ++ strongPureTail true rest
    else (if prevPos then [.one, .two] else [.one]) ++
        List.replicate (-x - 2).toNat .two ++ strongPureTail false rest
theorem strongPureTail_def (prevPos : Bool) (c : List ℤ) :
    strongPureTail prevPos c = match prevPos, c with
      | true, [] => [.one] | false, [] => [.two]
      | prevPos, x :: rest =>
        if 0 < x then (if prevPos then [.two] else [.two, .one]) ++
            List.replicate (x - 2).toNat .one ++ strongPureTail true rest
        else (if prevPos then [.one, .two] else [.one]) ++
            List.replicate (-x - 2).toNat .two ++ strongPureTail false rest := by
  cases prevPos <;> cases c <;> rfl
@[simp, grind =] theorem strongPureTail_true_nil : strongPureTail true [] = [.one] := by rfl
@[simp, grind =] theorem strongPureTail_false_nil : strongPureTail false [] = [.two] := by rfl
@[simp, grind =] theorem strongPureTail_cons (prevPos : Bool) (x : ℤ) (rest : List ℤ) :
    strongPureTail prevPos (x :: rest) =
      if 0 < x then (if prevPos then [.two] else [.two, .one]) ++
          List.replicate (x - 2).toNat .one ++ strongPureTail true rest
      else (if prevPos then [.one, .two] else [.one]) ++
          List.replicate (-x - 2).toNat .two ++ strongPureTail false rest := by
  cases prevPos <;> rfl

/-- Direct `P`-syllable encoding of an integer continuant sequence by positive and negative
blocks, satisfying `spOfContinuant c ++ [.S] = wordOfPSyllables (strongPureSyllables c)` on every
`IsStrongPureSeq c`. -/
def strongPureSyllables : List ℤ → List PSyllable
  | [] => [] | x :: rest =>
    if 0 < x then .one :: List.replicate (x - 2).toNat .one ++ strongPureTail true rest
    else .two :: List.replicate (-x - 2).toNat .two ++ strongPureTail false rest
theorem strongPureSyllables_def (c : List ℤ) :
    strongPureSyllables c = match c with
      | [] => [] | x :: rest =>
        if 0 < x then .one :: List.replicate (x - 2).toNat .one ++ strongPureTail true rest
        else .two :: List.replicate (-x - 2).toNat .two ++ strongPureTail false rest := by
  cases c <;> rfl
@[simp, grind =] theorem strongPureSyllables_nil : strongPureSyllables [] = [] := by rfl
@[simp, grind =] theorem strongPureSyllables_cons (x : ℤ) (rest : List ℤ) :
    strongPureSyllables (x :: rest) =
      if 0 < x then .one :: List.replicate (x - 2).toNat .one ++ strongPureTail true rest
      else .two :: List.replicate (-x - 2).toNat .two ++ strongPureTail false rest := by rfl

private lemma strongPureTail_eval :
    ∀ (rest : List ℤ) (prevPos : Bool), (prevPos = false → rest ≠ []) →
      (∀ x ∈ rest, 2 ≤ x ∨ x ≤ -3) → (∀ h : rest ≠ [], 2 ≤ rest.getLast h) →
      evalSPWord (wordOfPSyllables (strongPureTail prevPos rest)) =
        (if prevPos then evalSPToken .P1 else evalSPToken .P2 * evalSPToken .S) *
          continuant rest * evalSPToken .S
  | [], true, _, _, _ => by simp | [], false, hne, _, _ => absurd rfl (hne rfl)
  | x :: rest, prevPos, _, hall, hlast => by
    have ha' : ∀ y ∈ rest, 2 ≤ y ∨ y ≤ -3 := fun y hy ↦ hall y (by simp [hy])
    have hl' : ∀ h : rest ≠ [], 2 ≤ rest.getLast h := fun h ↦ by
      have := hlast (List.cons_ne_nil x rest); rwa [List.getLast_cons h] at this
    rcases hall x (by simp) with hx2 | hx3
    · have hsp := congrArg evalSPWord (spSingle_pos_eq hx2)
      simp only [evalSPWord_spSingle, evalSPWord_append, wordOfPSyllables_cons, evalSPWord_cons,
        evalSPWord_nil, mul_one, PSyllable.toToken_one] at hsp
      simp only [strongPureTail_cons, show 0 < x by omega, ↓reduceIte, wordOfPSyllables_append,
        evalSPWord_append, strongPureTail_eval rest true (by simp) ha' hl', continuant_cons, hsp]
      cases prevPos; · simp [mul_assoc]
      · simp only [↓reduceIte, wordOfPSyllables_cons, wordOfPSyllables_nil, evalSPWord_cons,
          evalSPWord_nil, mul_one, PSyllable.toToken_two, ← mul_assoc]; simp [mul_assoc]
    · have hne : rest ≠ [] := fun h ↦ by
        subst h; have := hlast (List.cons_ne_nil x []); simp at this; omega
      have hsp := congrArg evalSPWord (spSingle_neg_eq (x := -x) (by omega))
      simp only [neg_neg, evalSPWord_spSingle, negBlockSyllables_cons, negContinuantSyllables_nil,
        List.append_nil, wordOfPSyllables_append, wordOfPSyllables_cons, wordOfPSyllables_nil,
        evalSPWord_append, evalSPWord_cons, evalSPWord_nil, mul_one, PSyllable.toToken_two] at hsp
      simp only [strongPureTail_cons, show ¬ 0 < x by omega, ↓reduceIte, wordOfPSyllables_append,
        evalSPWord_append, strongPureTail_eval rest false (fun _ ↦ hne) ha' hl', continuant_cons,
        hsp]
      cases prevPos
      · simp only [Bool.false_eq_true, ↓reduceIte, wordOfPSyllables_cons, wordOfPSyllables_nil,
          evalSPWord_cons, evalSPWord_nil, mul_one, PSyllable.toToken_one, ← mul_assoc]
        simp [mul_assoc]
      · simp [mul_assoc]

/-- For every strong-pure sequence `c`, appending `.S` to `spOfContinuant c` yields the alternating
`P`-syllable word `wordOfPSyllables (strongPureSyllables c)`. -/
theorem spOfContinuant_isStrongPureSeq {c : List ℤ} (hc : IsStrongPureSeq c) :
    spOfContinuant c ++ [.S] = wordOfPSyllables (strongPureSyllables c) := by
  rcases c with _ | ⟨x, rest⟩; · exact absurd rfl hc.1
  have hx4 : 4 ≤ x := (hc.2.2.1 hc.1).1
  have htail := strongPureTail_eval rest true (by simp) (fun y hy ↦ hc.2.1 y (by simp [hy]))
    (fun h ↦ by have := (hc.2.2.1 hc.1).2; rw [List.getLast_cons h] at this; omega)
  have hsp1 := congrArg evalSPWord (spSingle_pos_eq (x := x) (by omega))
  simp only [evalSPWord_spSingle, evalSPWord_append, wordOfPSyllables_cons, evalSPWord_cons,
    evalSPWord_nil, mul_one, PSyllable.toToken_one] at hsp1
  have heval : evalSPWord (wordOfPSyllables (strongPureSyllables (x :: rest))) =
      continuant (x :: rest) * evalSPToken .S := by
    simp only [strongPureSyllables_cons, show 0 < x by omega, ↓reduceIte, List.cons_append,
      wordOfPSyllables_cons, wordOfPSyllables_append, evalSPWord_cons, evalSPWord_append,
      PSyllable.toToken_one, htail, continuant_cons, hsp1]; simp [mul_assoc]
  have hne_s : strongPureSyllables (x :: rest) ≠ [] := by simp [show 0 < x by omega]
  set w := wordOfPSyllables (strongPureSyllables (x :: rest))
  have hw_red : IsReducedSPWord w := isReducedSPWord_wordOfPSyllables _
  have hw_last : w.getLast? = some .S := by
    conv_lhs => rw [show w = wordOfPSyllables (strongPureSyllables (x :: rest)) from rfl,
      ← List.dropLast_append_getLast hne_s]
    rw [wordOfPSyllables_append, wordOfPSyllables_cons, wordOfPSyllables_nil,
      List.getLast?_append_of_ne_nil _ (by simp)]; rfl
  have hw_split : w.dropLast ++ [.S] = w := by
    have hne_w : w ≠ [] := by simp [w, show 0 < x by omega]
    rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hw_last] :
      some (w.getLast hne_w) = some .S), List.dropLast_append_getLast hne_w]
  have hsp_eq : spOfContinuant (x :: rest) = w.dropLast := by
    apply eq_of_isReducedSPWord_of_evalSPWord_eq (isReducedSPWord_spOfContinuant _)
      (hw_split ▸ hw_red).of_append_left
    apply mul_right_cancel (b := evalSPToken .S)
    rw [evalSPWord_spOfContinuant, ← heval, ← evalSPWord_singleton .S, ← evalSPWord_append,
      hw_split]
  rw [hsp_eq, hw_split]

/-! ### 3. Unique Decoding and Injectivity on `IsStrongPureSeq` -/

/-- Scan a run list forward, returning `true` iff a run `(.two, k)` with `2 ≤ k` is encountered
strictly before any run `(.one, k)` with `2 ≤ k`. -/
def hasTwoGeTwoBeforeOneGeTwo : List (PSyllable × ℕ) → Bool
  | [] => false
  | (.one, k) :: rest => if 2 ≤ k then false else hasTwoGeTwoBeforeOneGeTwo rest
  | (.two, k) :: rest => if 2 ≤ k then true else hasTwoGeTwoBeforeOneGeTwo rest
theorem hasTwoGeTwoBeforeOneGeTwo_def (rs : List (PSyllable × ℕ)) :
    hasTwoGeTwoBeforeOneGeTwo rs = match rs with
      | [] => false
      | (.one, k) :: rest => if 2 ≤ k then false else hasTwoGeTwoBeforeOneGeTwo rest
      | (.two, k) :: rest => if 2 ≤ k then true else hasTwoGeTwoBeforeOneGeTwo rest := by
  rcases rs with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp, grind =] theorem hasTwoGeTwoBeforeOneGeTwo_nil :
    hasTwoGeTwoBeforeOneGeTwo [] = false := by rfl
@[simp, grind =] theorem hasTwoGeTwoBeforeOneGeTwo_cons_one (k : ℕ) (rest : List (PSyllable × ℕ)) :
    hasTwoGeTwoBeforeOneGeTwo ((.one, k) :: rest) =
      if 2 ≤ k then false else hasTwoGeTwoBeforeOneGeTwo rest := by rfl
@[simp, grind =] theorem hasTwoGeTwoBeforeOneGeTwo_cons_two (k : ℕ) (rest : List (PSyllable × ℕ)) :
    hasTwoGeTwoBeforeOneGeTwo ((.two, k) :: rest) =
      if 2 ≤ k then true else hasTwoGeTwoBeforeOneGeTwo rest := by rfl

/-- Boolean test identifying the start of a negative block inside the run-length encoding of a
strong-pure `P`-syllable word. -/
def isNegBlockStart : List (PSyllable × ℕ) → Bool
  | (.two, k) :: rest => decide (3 ≤ k) || (decide (2 ≤ k) && hasTwoGeTwoBeforeOneGeTwo rest)
  | _ => false
theorem isNegBlockStart_def (rs : List (PSyllable × ℕ)) :
    isNegBlockStart rs = match rs with
      | (.two, k) :: rest => decide (3 ≤ k) || (decide (2 ≤ k) && hasTwoGeTwoBeforeOneGeTwo rest)
      | _ => false := by rcases rs with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp, grind =] theorem isNegBlockStart_nil : isNegBlockStart [] = false := by rfl
@[simp, grind =] theorem isNegBlockStart_cons_one (k : ℕ) (rest : List (PSyllable × ℕ)) :
    isNegBlockStart ((.one, k) :: rest) = false := by rfl
@[simp, grind =] theorem isNegBlockStart_cons_two (k : ℕ) (rest : List (PSyllable × ℕ)) :
    isNegBlockStart ((.two, k) :: rest) =
      (decide (3 ≤ k) || (decide (2 ≤ k) && hasTwoGeTwoBeforeOneGeTwo rest)) := by rfl

private def doubleTwoFirst : List PSyllable → Bool
  | .one :: .one :: _ => false | .two :: .two :: _ => true
  | _ :: rest => doubleTwoFirst rest | [] => false
private def isNegSylls : List PSyllable → Bool
  | .two :: .two :: .two :: _ => true | .two :: .two :: rest => doubleTwoFirst rest | _ => false
private def IsTailValid (c : List ℤ) : Prop :=
  (∀ x ∈ c, 2 ≤ x ∨ x ≤ -3) ∧ (∀ h : c ≠ [], 2 ≤ c.getLast h) ∧ ¬ Has232 c
private lemma IsTailValid.tail {x : ℤ} {r : List ℤ} (h : IsTailValid (x :: r)) : IsTailValid r :=
  ⟨fun y hy ↦ h.1 y (by simp [hy]),
   fun hr ↦ by have := h.2.1 (List.cons_ne_nil x r); rwa [List.getLast_cons hr] at this,
   fun ⟨a, b, l, heq⟩ ↦ h.2.2 ⟨x :: a, b, l, by simp [heq]⟩⟩
private lemma IsTailValid.ne_nil_of_neg {x : ℤ} {r : List ℤ} (hx : x ≤ -3)
    (h : IsTailValid (x :: r)) : r ≠ [] := fun hn ↦ by
  subst hn; have := h.2.1 (List.cons_ne_nil x []); simp at this; omega
private def stepTag (b : Bool) (s : List PSyllable) : Bool :=
  let d := s.dropWhile (· == if b then .one else .two)
  if b then (d == [] || isNegSylls d) else !doubleTwoFirst d
private lemma doubleTwoFirst_pos : ∀ {c : List ℤ}, IsTailValid c → ¬ Has232 (2 :: c) →
    (c = [] ∨ ∃ x xs, c = x :: xs ∧ 2 ≤ x) → doubleTwoFirst (strongPureTail true c) = false
  | [], _, _, _ => rfl
  | x :: rest, h, hno, hpos => by
    have hx2 : 2 ≤ x := by rcases hpos with h0 | ⟨_, _, heq, h2⟩ <;> simp_all
    have hne2 : x ≠ 2 := fun h2 ↦ hno ⟨[], rest, 0, by simp [h2]⟩
    by_cases hx4 : 4 ≤ x
    · simp [show 0 < x by omega, show (x - 2).toNat = (x - 4).toNat + 2 by omega,
        List.replicate_succ, doubleTwoFirst]
    · obtain rfl : x = 3 := by omega
      have hno' : ¬ Has232 (2 :: rest) := fun ⟨u, v, l, heq⟩ ↦ by
        rcases u with _ | ⟨a, as⟩
        · exact hno ⟨[], v, l + 1, by simp only [List.nil_append, List.cons_append,
            List.cons.injEq, true_and] at heq; simp [List.replicate_succ, heq]⟩
        · simp only [List.cons_append, List.cons.injEq] at heq
          exact hno ⟨2 :: 3 :: as, v, l, by simp [heq.2]⟩
      simp only [strongPureTail_cons, show (0 : ℤ) < 3 by omega, ↓reduceIte,
        show (3 - 2 : ℤ).toNat = 1 by omega, List.replicate_one, List.cons_append, List.nil_append]
      rcases rest with _ | ⟨y, ys⟩; · rfl
      rcases h.tail.1 y (by simp) with hy2 | hy3
      · simpa [show 0 < y by omega, doubleTwoFirst] using
          doubleTwoFirst_pos h.tail hno' (Or.inr ⟨y, ys, rfl, hy2⟩)
      · simp [show ¬ 0 < y by omega, doubleTwoFirst]
private lemma doubleTwoFirst_neg : ∀ {c : List ℤ}, c ≠ [] → IsTailValid c →
    (∀ h : c ≠ [], c.head h ≤ -3) → doubleTwoFirst (strongPureTail false c) = true
  | [], hne, _, _ => absurd rfl hne
  | x :: rest, _, h, hhead => by
    have hx3 : x ≤ -3 := hhead (List.cons_ne_nil x rest)
    by_cases hx4 : x ≤ -4
    · simp [show ¬ 0 < x by omega, show (-x - 2).toNat = (-x - 4).toNat + 2 by omega,
        List.replicate_succ, doubleTwoFirst]
    · obtain rfl : x = -3 := by omega
      simp only [strongPureTail_cons, show ¬ (0 : ℤ) < -3 by omega, Bool.false_eq_true,
        ↓reduceIte, show (-(-3 : ℤ) - 2).toNat = 1 by omega, List.replicate_one, List.cons_append,
        List.nil_append]
      rcases rest with _ | ⟨y, ys⟩; · exact absurd rfl (h.ne_nil_of_neg hx3)
      rcases h.tail.1 y (by simp) with hy2 | hy3
      · simp [show 0 < y by omega, doubleTwoFirst]
      · simpa [show ¬ 0 < y by omega, doubleTwoFirst] using
          doubleTwoFirst_neg (List.cons_ne_nil y ys) h.tail (fun _ ↦ hy3)
private lemma span_rep (e : PSyllable) (t : List PSyllable) (ht : ∀ q ∈ t.head?, q ≠ e) :
    ∀ n : ℕ, (List.replicate n e ++ t).takeWhile (· == e) = List.replicate n e ∧
      (List.replicate n e ++ t).dropWhile (· == e) = t
  | 0 => by rcases t with _ | ⟨q, _⟩; · exact ⟨rfl, rfl⟩
            · have := ht q rfl; simp [this]
  | n + 1 => by simp [List.replicate_succ, span_rep e t ht n]
private lemma isNegSylls_of_pos {y : ℤ} {ys : List ℤ} (hy : 2 ≤ y) (h : IsTailValid (y :: ys)) :
    isNegSylls (strongPureTail true (y :: ys)) = false := by
  simp only [strongPureTail_cons, show 0 < y by omega, ↓reduceIte, List.cons_append,
    List.nil_append]
  by_cases hy3 : 3 ≤ y
  · rw [show (y - 2).toNat = (y - 3).toNat + 1 by omega, List.replicate_succ]; rfl
  · obtain rfl : y = 2 := by omega
    simp only [sub_self, Int.toNat_zero, List.replicate_zero, List.nil_append]
    rcases ys with _ | ⟨z, zs⟩; · rfl
    rcases h.tail.1 z (by simp) with hz | hz
    · have hz3 : 3 ≤ z := by by_contra; exact h.2.2 ⟨[], zs, 0, by simp [show z = 2 by omega]⟩
      simpa [show 0 < z by omega, show (z - 2).toNat = (z - 3).toNat + 1 by omega,
        List.replicate_succ, isNegSylls, doubleTwoFirst] using
        doubleTwoFirst_pos h.tail h.2.2 (Or.inr ⟨z, zs, rfl, hz⟩)
    · simp [show ¬ 0 < z by omega, isNegSylls]
private lemma isNegSylls_of_neg {y : ℤ} {ys : List ℤ} (hy : y ≤ -3) (h : IsTailValid (y :: ys)) :
    isNegSylls (.two :: List.replicate (-y - 2).toNat .two ++ strongPureTail false ys) = true := by
  by_cases hy4 : y ≤ -4
  · rw [show (-y - 2).toNat = (-y - 4).toNat + 2 by omega, List.replicate_succ, List.replicate_succ]
    rfl
  · obtain rfl : y = -3 := by omega
    simp only [show (-(-3 : ℤ) - 2).toNat = 1 by omega, List.replicate_one, List.cons_append,
      List.nil_append]
    rcases ys with _ | ⟨z, zs⟩; · exact absurd rfl (h.ne_nil_of_neg hy)
    rcases h.tail.1 z (by simp) with hz | hz
    · simp [show 0 < z by omega, isNegSylls]
    · simpa [show ¬ 0 < z by omega, isNegSylls, doubleTwoFirst] using
        doubleTwoFirst_neg (List.cons_ne_nil z zs) h.tail (fun _ ↦ hz)
private lemma step_split_aux (b : Bool) (x : ℤ) (r : List ℤ) (hb : b = false → r ≠ [])
    (hr : IsTailValid r) :
    let e := if b then PSyllable.one else .two; let k := (if b then x - 2 else -x - 2).toNat
    let s := List.replicate k e ++ strongPureTail b r
    (s.takeWhile (· == e)).length = if stepTag b s then k + 1 else k := by
  cases b
  · rcases r with _ | ⟨y, ys⟩; · exact absurd rfl (hb rfl)
    rcases hr.1 y (by simp) with hy | hy
    · set d := PSyllable.one :: List.replicate (y - 2).toNat .one ++ strongPureTail true ys
      have hrew : List.replicate (-x - 2).toNat PSyllable.two ++ strongPureTail false (y :: ys) =
          List.replicate ((-x - 2).toNat + 1) .two ++ d := by
        simp [show 0 < y by omega, List.replicate_succ', d]
      have htd : doubleTwoFirst d = false := by
        by_cases hy3 : 3 ≤ y
        · simp [d, show (y - 2).toNat = (y - 3).toNat + 1 by omega, List.replicate_succ,
            doubleTwoFirst]
        · obtain rfl : y = 2 := by omega
          simp only [d, sub_self, Int.toNat_zero, List.replicate_zero, List.cons_append,
            List.nil_append]
          rcases ys with _ | ⟨z, zs⟩; · rfl
          rcases hr.tail.1 z (by simp) with hz2 | hz3
          · simpa [show 0 < z by omega, doubleTwoFirst] using
              doubleTwoFirst_pos hr.tail hr.2.2 (Or.inr ⟨z, zs, rfl, hz2⟩)
          · simp [show ¬ 0 < z by omega, doubleTwoFirst]
      have hs := span_rep .two d (by simp [d]) ((-x - 2).toNat + 1)
      dsimp only [stepTag]; simp only [Bool.false_eq_true, ↓reduceIte, hrew, hs.1, hs.2, htd,
        Bool.not_false, List.length_replicate]
    · have hs := span_rep .two (strongPureTail false (y :: ys)) (by simp [show ¬ 0 < y by omega])
        (-x - 2).toNat
      have htd := doubleTwoFirst_neg (List.cons_ne_nil y ys) hr (fun _ ↦ hy)
      dsimp only [stepTag]; simp only [Bool.false_eq_true, ↓reduceIte, hs.1, hs.2, htd,
        Bool.not_true, List.length_replicate]
  · rcases r with _ | ⟨y, ys⟩; · simp [stepTag, ← List.replicate_succ']
    rcases hr.1 y (by simp) with hy | hy
    · have hs := span_rep .one (strongPureTail true (y :: ys)) (by simp [show 0 < y by omega])
        (x - 2).toNat
      have hne : (strongPureTail true (y :: ys) == []) = false := by simp [show 0 < y by omega]
      dsimp only [stepTag]; simp only [↓reduceIte, hs.1, hs.2, hne, isNegSylls_of_pos hy hr,
        Bool.or_self, Bool.false_eq_true, List.length_replicate]
    · set d := PSyllable.two :: List.replicate (-y - 2).toNat .two ++ strongPureTail false ys
      have hrew : List.replicate (x - 2).toNat PSyllable.one ++ strongPureTail true (y :: ys) =
          List.replicate ((x - 2).toNat + 1) .one ++ d := by
        simp [show ¬ 0 < y by omega, List.replicate_succ', d]
      have hs := span_rep .one d (by simp [d]) ((x - 2).toNat + 1)
      have hneg : isNegSylls d = true := isNegSylls_of_neg hy hr
      dsimp only [stepTag]; simp only [↓reduceIte, hrew, hs.1, hs.2, hneg, Bool.or_true,
        List.length_replicate]
private lemma step_split (b : Bool) {x₁ x₂ : ℤ} {r₁ r₂ : List ℤ}
    (hx₁ : if b then 2 ≤ x₁ else x₁ ≤ -3) (hx₂ : if b then 2 ≤ x₂ else x₂ ≤ -3)
    (hb₁ : b = false → r₁ ≠ []) (hb₂ : b = false → r₂ ≠ []) (h₁ : IsTailValid r₁)
    (h₂ : IsTailValid r₂)
    (heq : List.replicate (if b then x₁ - 2 else -x₁ - 2).toNat (if b then PSyllable.one else .two)
        ++ strongPureTail b r₁ = List.replicate (if b then x₂ - 2 else -x₂ - 2).toNat
          (if b then PSyllable.one else .two) ++ strongPureTail b r₂) :
    x₁ = x₂ ∧ strongPureTail b r₁ = strongPureTail b r₂ := by
  have h1 := step_split_aux b x₁ r₁ hb₁ h₁; have h2 := step_split_aux b x₂ r₂ hb₂ h₂
  dsimp only at h1 h2; rw [heq] at h1; have h12 := h1.symm.trans h2
  have hk : (if b then x₁ - 2 else -x₁ - 2).toNat = (if b then x₂ - 2 else -x₂ - 2).toNat := by
    cases htg : stepTag b (List.replicate (if b then x₂ - 2 else -x₂ - 2).toNat
      (if b then PSyllable.one else .two) ++ strongPureTail b r₂) <;>
    simp only [htg, ↓reduceIte, Bool.false_eq_true] at h12 <;> omega
  have hx : x₁ = x₂ := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hx₁ hx₂ hk <;> omega
  subst hx; exact ⟨rfl, List.append_cancel_left heq⟩
private lemma strongPureTail_ne_nil (prevPos : Bool) {y : ℤ} {r : List ℤ}
    (ha : ∀ z ∈ y :: r, 2 ≤ z ∨ z ≤ -3) :
    strongPureTail prevPos [] ≠ strongPureTail prevPos (y :: r) := by
  intro heq; rcases ha y (by simp) with hy | hy
  · cases prevPos <;> simp [show 0 < y by omega] at heq
  · cases prevPos; · simp [show ¬ 0 < y by omega] at heq
    · simp only [strongPureTail_true_nil, strongPureTail_cons, show ¬ 0 < y by omega, ↓reduceIte,
        List.cons_append, List.nil_append, List.cons.injEq] at heq; cases heq.2
private lemma strongPureTail_injective :
    ∀ (prevPos : Bool) {c₁ c₂ : List ℤ}, IsTailValid c₁ → IsTailValid c₂ →
      strongPureTail prevPos c₁ = strongPureTail prevPos c₂ → c₁ = c₂
  | _, [], [], _, _, _ => rfl
  | prevPos, [], _ :: _, _, h₂, heq => absurd heq (strongPureTail_ne_nil prevPos h₂.1)
  | prevPos, _ :: _, [], h₁, _, heq => absurd heq.symm (strongPureTail_ne_nil prevPos h₁.1)
  | prevPos, x₁ :: r₁, x₂ :: r₂, h₁, h₂, heq => by
    rcases h₁.1 x₁ (by simp) with hx₁ | hx₁ <;> rcases h₂.1 x₂ (by simp) with hx₂ | hx₂
    · simp only [strongPureTail_cons, show 0 < x₁ by omega, show 0 < x₂ by omega, ↓reduceIte] at heq
      obtain ⟨rfl, htail⟩ := step_split true hx₁ hx₂ (by simp) (by simp) h₁.tail h₂.tail
        (by cases prevPos <;> simpa using heq)
      exact congrArg (x₁ :: ·) (strongPureTail_injective true h₁.tail h₂.tail htail)
    · cases prevPos <;> simp [show 0 < x₁ by omega, show ¬ 0 < x₂ by omega] at heq
    · cases prevPos <;> simp [show ¬ 0 < x₁ by omega, show 0 < x₂ by omega] at heq
    · simp only [strongPureTail_cons, show ¬ 0 < x₁ by omega, show ¬ 0 < x₂ by omega, ↓reduceIte]
        at heq
      obtain ⟨rfl, htail⟩ := step_split false hx₁ hx₂ (fun _ ↦ h₁.ne_nil_of_neg hx₁)
        (fun _ ↦ h₂.ne_nil_of_neg hx₂) h₁.tail h₂.tail (by cases prevPos <;> simpa using heq)
      exact congrArg (x₁ :: ·) (strongPureTail_injective false h₁.tail h₂.tail htail)

/-- `strongPureSyllables` is injective on `IsStrongPureSeq`. -/
theorem strongPureSyllables_injective {c₁ c₂ : List ℤ} (h₁ : IsStrongPureSeq c₁)
    (h₂ : IsStrongPureSeq c₂) (heq : strongPureSyllables c₁ = strongPureSyllables c₂) :
    c₁ = c₂ := by
  rcases c₁ with _ | ⟨x₁, r₁⟩; · exact absurd rfl h₁.1
  rcases c₂ with _ | ⟨x₂, r₂⟩; · exact absurd rfl h₂.1
  have hx₁ : 4 ≤ x₁ := (h₁.2.2.1 h₁.1).1; have hx₂ : 4 ≤ x₂ := (h₂.2.2.1 h₂.1).1
  have ht₁ : IsTailValid r₁ :=
    IsTailValid.tail ⟨h₁.2.1, fun h ↦ by have := (h₁.2.2.1 h).2; omega, h₁.2.2.2⟩
  have ht₂ : IsTailValid r₂ :=
    IsTailValid.tail ⟨h₂.2.1, fun h ↦ by have := (h₂.2.2.1 h).2; omega, h₂.2.2.2⟩
  simp only [strongPureSyllables_cons, show 0 < x₁ by omega, show 0 < x₂ by omega, ↓reduceIte,
    List.cons_append, List.cons.injEq, true_and] at heq
  obtain ⟨rfl, htail⟩ := step_split true (show 2 ≤ x₁ by omega) (show 2 ≤ x₂ by omega) (by simp)
    (by simp) ht₁ ht₂ heq
  exact congrArg (x₁ :: ·) (strongPureTail_injective true ht₁ ht₂ htail)

/-- Two strong-pure integer continuant sequences representing the same element of `PSL(2, ℤ)` are
equal. -/
theorem eq_of_isStrongPureSeq_of_continuant_eq {c₁ c₂ : List ℤ} (h₁ : IsStrongPureSeq c₁)
    (h₂ : IsStrongPureSeq c₂) (heq : continuant c₁ = continuant c₂) : c₁ = c₂ := by
  have hsp : spOfContinuant c₁ ++ [.S] = spOfContinuant c₂ ++ [.S] :=
    congrArg (· ++ [.S]) ((continuant_eq_continuant_iff_spOfContinuant_eq c₁ c₂).mp heq)
  rw [spOfContinuant_isStrongPureSeq h₁, spOfContinuant_isStrongPureSeq h₂] at hsp
  exact strongPureSyllables_injective h₁ h₂ (by simpa using congrArg extractPSyllables hsp)

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
