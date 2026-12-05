module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Range

/-!
# Cartesian Trees, Parent-Distance Encoding, and FP Encoding

This module formalizes the foundational string definitions and combinatorial lemmas of
Nishimoto, Fujisato, Nakashima, and Inenaga (`arXiv:2106.01595`), Sections 2.1–2.2 and 3:

* Cartesian trees `cartesianTree` (`CT(S)`) on `BinaryTree Unit` (unlabeled rooted binary tree
  shape determined recursively by leftmost minimum), parent-distance encoding `pd` (`PD(S)`),
  Cartesian-tree matching `ctMatch` (`S₁ ≈ S₂`), and Problem 1 (`stringOccurrences`, `prob:string`).
* Lemma 1 (`lem:CT-PD`, `main.tex:371-374`): `cartesianTree S₁ = cartesianTree S₂ ↔ pd S₁ = pd S₂`.
* Substring-consistent equivalence relation (SCER) property and the `O(1)` substring-PD identity
  `pd_drop_getElem`.
* Zero positions `zeroPositions` (`Z_u`), front pointers `frontPointers` (`F_u`), suffix links
  `slink` (`sl(u)`), and `prependPD`.
* Lemma 2 (`lem:number_of_zeros`, `main.tex:515-524`):
  `(zeroPositions (pd S)).length ≤ alphabetSize S`.
* Front-pointer encoding `fp` (`FP(S)`) and Lemma 6 (`lem:FP_PD`, `main.tex:716-749`):
  `ctMatch S₁ S₂ ↔ fp S₁ = fp S₂`.

## Source conventions

Indexing is `0`-based on `List α` (over any `[LinearOrder α]`), matching the paper's `1`-based
indexing via `i_paper = i_lean + 1`. Because `PD(S)[i]` is a relative index difference `i - j`,
the values of `pd S` are identical in `0`-based and `1`-based indexing. A `0`-based position `k`
in `u : List ℕ` is a front pointer iff `1 ≤ k` and `u[k] = k` (matching `(k + 1) - u[k + 1] = 1`
and `k + 1 ≥ 2`).
-/

public section

namespace Papers.arxiv_2106_01595

section CoreDefinitions

variable {α : Type*} [LinearOrder α]

/-- Two strictly increasing lists of natural numbers with the same elements are equal. -/
private theorem eq_of_mem_iff_of_pairwise_lt {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      exfalso
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      exfalso
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have h1 := hp₂.1 a ha'
            have h2 := hp₁.1 b hb'
            omega
      subst hab
      congr 1
      refine ih hp₁.2 hp₂.2 fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := ne_of_gt (hp₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := ne_of_gt (hp₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

/-- Number of distinct characters occurring in `S` (`σ_S` in `main.tex:253`). -/
def alphabetSize (S : List α) : ℕ :=
  S.dedup.length

/-- `alphabetSize [] = 0`. -/
@[simp] theorem alphabetSize_nil : alphabetSize ([] : List α) = 0 := by
  simp [alphabetSize]

/-- The alphabet size of a string is at most its length. -/
theorem alphabetSize_le_length (S : List α) : alphabetSize S ≤ S.length :=
  S.dedup_sublist.length_le

/-- If every character of `S₁` occurs in `S₂`, then `alphabetSize S₁ ≤ alphabetSize S₂`. -/
theorem alphabetSize_le_of_subset {S₁ S₂ : List α} (h : ∀ x ∈ S₁, x ∈ S₂) :
    alphabetSize S₁ ≤ alphabetSize S₂ := by
  unfold alphabetSize
  have h1 : S₁.dedup.toFinset = S₁.toFinset := by ext x; simp
  have h2 : S₂.dedup.toFinset = S₂.toFinset := by ext x; simp
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup S₁),
    ← List.toFinset_card_of_nodup (List.nodup_dedup S₂), h1, h2]
  exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))

/-- Dropping a prefix cannot increase the alphabet size. -/
theorem alphabetSize_drop_le (S : List α) (i : ℕ) : alphabetSize (S.drop i) ≤ alphabetSize S :=
  alphabetSize_le_of_subset fun _ hx => List.mem_of_mem_drop hx

/-- Taking a prefix cannot increase the alphabet size. -/
theorem alphabetSize_take_le (S : List α) (i : ℕ) : alphabetSize (S.take i) ≤ alphabetSize S :=
  alphabetSize_le_of_subset fun _ hx => List.mem_of_mem_take hx

/-- Helper finding the leftmost index of the minimum element in `S` starting from index `idx`
with current best index `bestIdx` and best value `bestVal`. -/
private def leftmostMinAux : List α → ℕ → ℕ → α → ℕ
  | [], _, bestIdx, _ => bestIdx
  | a :: rest, idx, bestIdx, bestVal =>
    if a < bestVal then leftmostMinAux rest (idx + 1) idx a
    else leftmostMinAux rest (idx + 1) bestIdx bestVal

private theorem leftmostMinAux_spec (l : List α) (idx bestIdx : ℕ) (bestVal : α)
    (hbi : bestIdx < idx) :
    let r := leftmostMinAux l idx bestIdx bestVal
    (r = bestIdx ∨ (idx ≤ r ∧ r < idx + l.length)) ∧
    (r = bestIdx → ∀ j (hj : j < l.length), bestVal ≤ l[j]) ∧
    (∀ hr : idx ≤ r, ∀ hlt : r < idx + l.length,
      l[r - idx]'(by omega) < bestVal ∧
      (∀ j (hj : j < r - idx), l[r - idx]'(by omega) < l[j]'(by omega)) ∧
      (∀ j (hj : j < l.length), l[r - idx]'(by omega) ≤ l[j])) := by
  induction l generalizing idx bestIdx bestVal with
  | nil =>
    refine ⟨Or.inl rfl, fun _ j hj => by simp at hj, fun hr hlt => by simp at hlt; omega⟩
  | cons a rest ih =>
    simp only [leftmostMinAux, List.length_cons]
    split_ifs with hlt
    · have hspec := ih (idx + 1) idx a (by omega)
      rcases hspec with ⟨hpos, heq, hgt⟩
      refine ⟨?_, fun h => by rcases hpos with h1 | ⟨h1, _⟩ <;> omega, ?_⟩
      · rcases hpos with h1 | ⟨h1, h2⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · intro hlo hhi
        set r := leftmostMinAux rest (idx + 1) idx a
        rcases hpos with h1 | ⟨h1, h2⟩
        · have hsub : r - idx = 0 := by omega
          have hget : (a :: rest)[r - idx]'(by simp; omega) = a := by simp [hsub]
          refine ⟨by rw [hget]; exact hlt, fun j hj => by omega, fun j hj => ?_⟩
          rw [hget]
          cases j with
          | zero => exact le_refl a
          | succ j' => exact heq h1 j' (by omega)
        · obtain ⟨h_lt_a, h_left, h_all⟩ := hgt h1 h2
          have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
          have hget : (a :: rest)[r - idx]'(by simp; omega) =
              rest[r - (idx + 1)]'(by omega) := by
            simp [hsub]
          refine ⟨by rw [hget]; exact lt_trans h_lt_a hlt, fun j hj => ?_, fun j hj => ?_⟩
          · rw [hget]
            cases j with
            | zero => exact h_lt_a
            | succ j' => exact h_left j' (by omega)
          · rw [hget]
            cases j with
            | zero => exact le_of_lt h_lt_a
            | succ j' => exact h_all j' (by omega)
    · have hle : bestVal ≤ a := le_of_not_gt hlt
      have hspec := ih (idx + 1) bestIdx bestVal (by omega)
      rcases hspec with ⟨hpos, heq, hgt⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hpos with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, by omega⟩
      · intro h j hj
        cases j with
        | zero => exact hle
        | succ j' => exact heq h j' (by omega)
      · intro hlo hhi
        set r := leftmostMinAux rest (idx + 1) bestIdx bestVal
        have h1 : idx + 1 ≤ r := by rcases hpos with h | ⟨h, _⟩ <;> omega
        have h2 : r < idx + 1 + rest.length := by omega
        obtain ⟨h_lt_b, h_left, h_all⟩ := hgt h1 h2
        have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
        have hget : (a :: rest)[r - idx]'(by simp; omega) =
            rest[r - (idx + 1)]'(by omega) := by
          simp [hsub]
        refine ⟨by rw [hget]; exact h_lt_b, fun j hj => ?_, fun j hj => ?_⟩
        · rw [hget]
          cases j with
          | zero => exact lt_of_lt_of_le h_lt_b hle
          | succ j' => exact h_left j' (by omega)
        · rw [hget]
          cases j with
          | zero => exact le_of_lt (lt_of_lt_of_le h_lt_b hle)
          | succ j' => exact h_all j' (by omega)

/-- The `0`-based index of the leftmost minimum element of a nonempty string `S`
(`main.tex:349`). -/
def leftmostMinIdx : (S : List α) → S ≠ [] → ℕ
  | [], h => absurd rfl h
  | a :: rest, _ => leftmostMinAux rest 1 0 a

/-- `leftmostMinIdx S h` is strictly less than `S.length`. -/
theorem leftmostMinIdx_lt (S : List α) (h : S ≠ []) : leftmostMinIdx S h < S.length := by
  cases S with
  | nil => exact absurd rfl h
  | cons a rest =>
    have hspec := (leftmostMinAux_spec rest 1 0 a (by omega)).1
    simp only [leftmostMinIdx, List.length_cons]
    rcases hspec with h0 | ⟨_, h2⟩ <;> omega

private theorem getElem_cons_of_pos {a : α} {rest : List α} {r : ℕ}
    (h1 : 1 ≤ r) (hr : r < (a :: rest).length) :
    (a :: rest)[r] = rest[r - 1]'(by simp at hr; omega) := by
  cases r with
  | zero => omega
  | succ m => rfl

/-- Every element strictly to the left of `leftmostMinIdx S h` is strictly larger. -/
theorem getElem_leftmostMinIdx_lt (S : List α) (h : S ≠ []) {j : ℕ}
    (hj : j < leftmostMinIdx S h) :
    S[leftmostMinIdx S h]'(leftmostMinIdx_lt S h) < S[j]'(lt_trans hj (leftmostMinIdx_lt S h)) := by
  cases S with
  | nil => exact absurd rfl h
  | cons a rest =>
    have hspec := leftmostMinAux_spec rest 1 0 a (by omega)
    simp only [leftmostMinIdx] at hj ⊢
    set r := leftmostMinAux rest 1 0 a
    have hge : 1 ≤ r := by omega
    have hlt : r < 1 + rest.length := by rcases hspec.1 with h0 | ⟨_, h2⟩ <;> omega
    obtain ⟨hlt0, hleft, _⟩ := hspec.2.2 hge hlt
    rw [getElem_cons_of_pos hge]
    cases j with
    | zero => exact hlt0
    | succ j' => exact hleft j' (by omega)

/-- The element at `leftmostMinIdx S h` is less than or equal to every element of `S`. -/
theorem getElem_leftmostMinIdx_le (S : List α) (h : S ≠ []) {j : ℕ} (hj : j < S.length) :
    S[leftmostMinIdx S h]'(leftmostMinIdx_lt S h) ≤ S[j] := by
  cases S with
  | nil => exact absurd rfl h
  | cons a rest =>
    have hspec := leftmostMinAux_spec rest 1 0 a (by omega)
    simp only [leftmostMinIdx]
    set r := leftmostMinAux rest 1 0 a
    rcases hspec.1 with h0 | ⟨h1, h2⟩
    · have hget : (a :: rest)[r]'(by simp; omega) = a := by simp only [r, h0]; rfl
      rw [hget]
      cases j with
      | zero => exact le_refl _
      | succ j' => exact hspec.2.1 h0 j' (by simpa using hj)
    · obtain ⟨hlt0, _, hall⟩ := hspec.2.2 h1 h2
      rw [getElem_cons_of_pos h1]
      cases j with
      | zero => exact le_of_lt hlt0
      | succ j' => exact hall j' (by simpa using hj)

/-- Uniqueness of the leftmost minimum index. -/
theorem eq_leftmostMinIdx {S : List α} (h : S ≠ []) {r : ℕ} (hr : r < S.length)
    (hleft : ∀ j (hj : j < r), S[r] < S[j]'(lt_trans hj hr))
    (hall : ∀ j (hj : j < S.length), S[r] ≤ S[j]) :
    r = leftmostMinIdx S h := by
  set m := leftmostMinIdx S h
  have hm : m < S.length := leftmostMinIdx_lt S h
  rcases lt_trichotomy r m with hlt | heq | hgt
  · have h1 := getElem_leftmostMinIdx_lt S h hlt
    have h2 := hall m hm
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  · exact heq
  · have h1 := hleft m hgt
    have h2 := getElem_leftmostMinIdx_le S h hr
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

/-- The unlabeled Cartesian tree `CT(S)` of a string `S` (`main.tex:343-350`), represented as an
element of `BinaryTree Unit` whose in-order traversal recovers the leftmost-minimum
decomposition. -/
def cartesianTree (S : List α) : BinaryTree Unit :=
  if h : S = [] then
    BinaryTree.nil
  else
    let r := leftmostMinIdx S h
    have _hr : r < S.length := leftmostMinIdx_lt S h
    BinaryTree.node () (cartesianTree (S.take r)) (cartesianTree (S.drop (r + 1)))
termination_by S.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- `cartesianTree [] = BinaryTree.nil`. -/
@[simp] theorem cartesianTree_nil : cartesianTree ([] : List α) = BinaryTree.nil := by
  rw [cartesianTree]; simp

/-- Unfolding equation for `cartesianTree` on a nonempty string. -/
theorem cartesianTree_of_ne_nil {S : List α} (h : S ≠ []) :
    cartesianTree S =
      BinaryTree.node () (cartesianTree (S.take (leftmostMinIdx S h)))
        (cartesianTree (S.drop (leftmostMinIdx S h + 1))) := by
  conv_lhs => rw [cartesianTree]
  simp [h]

/-- The number of nodes in `cartesianTree S` equals `S.length` (`main.tex:344`). -/
theorem numNodes_cartesianTree (S : List α) : (cartesianTree S).numNodes = S.length := by
  fun_induction cartesianTree S with
  | case1 => simp [BinaryTree.numNodes]
  | case2 S h r _ ihL ihR =>
    simp only [BinaryTree.numNodes, ihL, ihR, List.length_take, List.length_drop]
    have hr : r < S.length := leftmostMinIdx_lt S h
    omega

/-- Two strings `S₁` and `S₂` Cartesian-tree match (`S₁ ≈ S₂`, `main.tex:377-379`) iff their
Cartesian trees coincide. -/
def ctMatch (S₁ S₂ : List α) : Prop :=
  cartesianTree S₁ = cartesianTree S₂

/-- `ctMatch` is reflexive. -/
theorem ctMatch_refl (S : List α) : ctMatch S S := by
  unfold ctMatch; rfl

/-- `ctMatch` is symmetric. -/
theorem ctMatch_symm {S₁ S₂ : List α} (h : ctMatch S₁ S₂) : ctMatch S₂ S₁ := by
  unfold ctMatch at h ⊢; exact h.symm

/-- `ctMatch` is transitive. -/
theorem ctMatch_trans {S₁ S₂ S₃ : List α} (h₁ : ctMatch S₁ S₂) (h₂ : ctMatch S₂ S₃) :
    ctMatch S₁ S₃ := by
  unfold ctMatch at h₁ h₂ ⊢; exact h₁.trans h₂

/-- Strings that Cartesian-tree match have equal length. -/
theorem ctMatch_length_eq {S₁ S₂ : List α} (h : ctMatch S₁ S₂) : S₁.length = S₂.length := by
  unfold ctMatch at h
  rw [← numNodes_cartesianTree S₁, ← numNodes_cartesianTree S₂, h]

/-- Helper scanning backwards from `j` down to `0` for the rightmost index `≤ j` whose character
in `S` is `≤ target`, returning `i - k` if found or `0` otherwise. -/
private def pdScan (S : List α) (i : ℕ) (target : α) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if h : j < S.length then
      if S[j] ≤ target then i - j
      else pdScan S i target j
    else pdScan S i target j

private theorem pdScan_eq_zero_iff (S : List α) (i : ℕ) (target : α) (n : ℕ)
    (hn : n ≤ i) (hnl : n ≤ S.length) :
    pdScan S i target n = 0 ↔ ∀ j (hj : j < n), target < S[j]'(lt_of_lt_of_le hj hnl) := by
  induction n with
  | zero => simp [pdScan]
  | succ j ih =>
    simp only [pdScan, show j < S.length by omega, ↓reduceDIte]
    split_ifs with hle
    · constructor
      · intro h; omega
      · intro hall
        exact absurd (hall j (by omega)) (not_lt_of_ge hle)
    · rw [ih (by omega) (by omega)]
      constructor
      · intro hall k hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hall k hlt
        · exact lt_of_not_ge hle
      · intro hall k hk
        exact hall k (by omega)

private theorem pdScan_eq_pos_iff (S : List α) (i : ℕ) (target : α) (n d : ℕ)
    (hn : n ≤ i) (hnl : n ≤ S.length) (hd : 0 < d) :
    pdScan S i target n = d ↔
      ∃ (j : ℕ) (hj : j < n), i - j = d ∧
        S[j]'(lt_of_lt_of_le hj hnl) ≤ target ∧
        ∀ k, j < k → (hkn : k < n) → target < S[k]'(lt_of_lt_of_le hkn hnl) := by
  induction n with
  | zero =>
    simp only [pdScan]
    constructor
    · intro h; omega
    · rintro ⟨j, hj, _⟩; omega
  | succ j ih =>
    simp only [pdScan, show j < S.length by omega, ↓reduceDIte]
    split_ifs with hle
    · constructor
      · intro h
        exact ⟨j, by omega, h, hle, fun k hk hkn => by omega⟩
      · rintro ⟨k, hkn, hkd, hkle, hgt⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkn) with hlt | rfl
        · exact absurd (hgt j hlt (by omega)) (not_lt_of_ge hle)
        · exact hkd
    · rw [ih (by omega) (by omega)]
      constructor
      · rintro ⟨k, hkj, hkd, hkle, hgt⟩
        refine ⟨k, by omega, hkd, hkle, fun m hm hmn => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hlt | rfl
        · exact hgt m hm hlt
        · exact lt_of_not_ge hle
      · rintro ⟨k, hkn, hkd, hkle, hgt⟩
        have hkj : k < j := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkn) with hlt | rfl
          · exact hlt
          · exact absurd hkle hle
        exact ⟨k, hkj, hkd, hkle, fun m hm hmj => hgt m hm (by omega)⟩

/-- Parent distance value `PD(S)[i]` at `0`-based index `i` (`main.tex:354-360`). -/
def pdAt (S : List α) (i : ℕ) : ℕ :=
  if h : i < S.length then pdScan S i S[i] i else 0

/-- Parent distance encoding `PD(S)` of a string `S` (`main.tex:352-360`). -/
def pd (S : List α) : List ℕ :=
  (List.range S.length).map (pdAt S)

/-- `pd [] = []`. -/
@[simp] theorem pd_nil : pd ([] : List α) = [] := by
  simp [pd]

/-- The length of `pd S` equals `S.length`. -/
@[simp] theorem length_pd (S : List α) : (pd S).length = S.length := by
  simp [pd]

/-- Indexing into `pd S`. -/
@[simp] theorem getElem_pd (S : List α) (i : ℕ) (hi : i < (pd S).length) :
    (pd S)[i] = pdAt S i := by
  simp only [pd, List.getElem_map, List.getElem_range]

/-- `pdAt S i = 0` iff every strictly earlier character is strictly larger than `S[i]`. -/
theorem pdAt_eq_zero_iff (S : List α) {i : ℕ} (hi : i < S.length) :
    pdAt S i = 0 ↔ ∀ j (hj : j < i), S[i] < S[j]'(lt_trans hj hi) := by
  simp only [pdAt, hi, ↓reduceDIte]
  exact pdScan_eq_zero_iff S i S[i] i (le_refl i) (le_of_lt hi)

/-- For `d > 0`, `pdAt S i = d` iff `j = i - d < i` is the rightmost index `< i` with
`S[j] ≤ S[i]`. -/
theorem pdAt_eq_pos_iff (S : List α) {i d : ℕ} (hi : i < S.length) (hd : 0 < d) :
    pdAt S i = d ↔
      ∃ (j : ℕ) (hj : j < i), i - j = d ∧
        S[j]'(lt_trans hj hi) ≤ S[i] ∧
        ∀ k, j < k → (hki : k < i) → S[i] < S[k]'(lt_trans hki hi) := by
  simp only [pdAt, hi, ↓reduceDIte]
  exact pdScan_eq_pos_iff S i S[i] i d (le_refl i) (le_of_lt hi) hd

/-- Upper bound `pdAt S i ≤ i` for all `i`. -/
theorem pdAt_le (S : List α) (i : ℕ) : pdAt S i ≤ i := by
  by_cases hi : i < S.length
  · by_cases hz : pdAt S i = 0
    · omega
    · obtain ⟨j, hj, hjd, _, _⟩ := (pdAt_eq_pos_iff S hi (by omega)).mp rfl
      omega
  · simp [pdAt, hi]

/-- At index `0`, `pdAt S 0 = 0`. -/
@[simp] theorem pdAt_zero (S : List α) : pdAt S 0 = 0 := by
  have := pdAt_le S 0; omega

/-- If `i < S.length` and `j < i` satisfies `S[j] ≤ S[i]`, then `0 < pdAt S i` and
`pdAt S i ≤ i - j`. -/
theorem pdAt_pos_and_le_of_le (S : List α) {i j : ℕ} (hi : i < S.length) (hji : j < i)
    (hle : S[j]'(lt_trans hji hi) ≤ S[i]) :
    0 < pdAt S i ∧ pdAt S i ≤ i - j := by
  have hpos : 0 < pdAt S i := by
    by_contra h0
    have hz : pdAt S i = 0 := by omega
    exact absurd ((pdAt_eq_zero_iff S hi).mp hz j hji) (not_lt_of_ge hle)
  refine ⟨hpos, ?_⟩
  obtain ⟨j', hj', hjd, _, hgt⟩ := (pdAt_eq_pos_iff S hi hpos).mp rfl
  by_contra hbig
  have hlt : j' < j := by omega
  exact absurd (hgt j hlt hji) (not_lt_of_ge hle)

/-- `pdAt` depends only on the prefix up to `i`. -/
theorem pdAt_take (S : List α) {k i : ℕ} (hi : i < k) :
    pdAt (S.take k) i = pdAt S i := by
  by_cases hS : i < S.length
  · have htk : i < (S.take k).length := by rw [List.length_take]; omega
    by_cases hz : pdAt S i = 0
    · rw [hz, pdAt_eq_zero_iff (S.take k) htk]
      intro j hj
      simpa [List.getElem_take] using (pdAt_eq_zero_iff S hS).mp hz j hj
    · have hpos : 0 < pdAt S i := by omega
      obtain ⟨j, hj, hjd, hle, hgt⟩ := (pdAt_eq_pos_iff S hS hpos).mp rfl
      exact (pdAt_eq_pos_iff (S.take k) htk hpos).mpr
        ⟨j, hj, hjd, by simpa [List.getElem_take] using hle,
          fun m hm hmi => by simpa [List.getElem_take] using hgt m hm hmi⟩
  · have htk : ¬ i < (S.take k).length := by rw [List.length_take]; omega
    simp only [pdAt, hS, htk, ↓reduceDIte]

/-- `pd (S.take k) = (pd S).take k`. -/
theorem pd_take (S : List α) (k : ℕ) : pd (S.take k) = (pd S).take k := by
  apply List.ext_getElem
  · simp [List.length_take]
  · intro i hi₁ hi₂
    have hik : i < k := by rw [length_pd, List.length_take] at hi₁; omega
    simp only [getElem_pd, List.getElem_take]
    exact pdAt_take S hik

/-- Exact `O(1)` formula relating `pd (S.drop i)` to `pd S`:
`(pd (S.drop i))[p] = if pd S[i + p] ≤ p then pd S[i + p] else 0`. -/
theorem pdAt_drop (S : List α) (i p : ℕ) :
    pdAt (S.drop i) p = if pdAt S (i + p) ≤ p then pdAt S (i + p) else 0 := by
  by_cases h : i + p < S.length
  · have hdp : p < (S.drop i).length := by rw [List.length_drop]; omega
    by_cases hz : pdAt S (i + p) = 0
    · simp only [hz, Nat.zero_le, ↓reduceIte]
      rw [pdAt_eq_zero_iff (S.drop i) hdp]
      intro j hj
      simpa [List.getElem_drop] using (pdAt_eq_zero_iff S h).mp hz (i + j) (by omega)
    · have hpos : 0 < pdAt S (i + p) := by omega
      obtain ⟨j, hj, hjd, hle, hgt⟩ := (pdAt_eq_pos_iff S h hpos).mp rfl
      split_ifs with hle_p
      · refine (pdAt_eq_pos_iff (S.drop i) hdp hpos).mpr ⟨j - i, by omega, by omega, ?_, ?_⟩
        · simpa [List.getElem_drop, show i + (j - i) = j by omega] using hle
        · intro m hm hmp
          simpa [List.getElem_drop] using hgt (i + m) (by omega) (by omega)
      · rw [pdAt_eq_zero_iff (S.drop i) hdp]
        intro m hm
        simpa [List.getElem_drop] using hgt (i + m) (by omega) (by omega)
  · have hdp : ¬ p < (S.drop i).length := by rw [List.length_drop]; omega
    simp only [pdAt, h, hdp, ↓reduceDIte, Nat.zero_le, ↓reduceIte]

/-- Indexed form of `pdAt_drop`. -/
theorem pd_drop_getElem (S : List α) (i p : ℕ) (hp : p < (pd (S.drop i)).length) :
    (pd (S.drop i))[p] =
      if (pd S)[i + p]'(by rw [length_pd] at hp ⊢; rw [List.length_drop] at hp; omega) ≤ p then
        (pd S)[i + p]'(by rw [length_pd] at hp ⊢; rw [List.length_drop] at hp; omega)
      else 0 := by
  simp only [getElem_pd]
  exact pdAt_drop S i p

/-- If `pd S₁ = pd S₂`, then `pd (S₁.drop i) = pd (S₂.drop i)`. -/
theorem pd_drop_congr {S₁ S₂ : List α} (h : pd S₁ = pd S₂) (i : ℕ) :
    pd (S₁.drop i) = pd (S₂.drop i) := by
  have hlen : S₁.length = S₂.length := by
    have := congrArg List.length h; simpa using this
  apply List.ext_getElem
  · simp [hlen]
  · intro p hp₁ hp₂
    have hip : i + p < S₁.length := by
      rw [length_pd, List.length_drop] at hp₁; omega
    have hAt : pdAt S₁ (i + p) = pdAt S₂ (i + p) := by
      have := congrArg (fun l => l[i + p]?) h
      simpa [List.getElem?_eq_getElem (by rw [length_pd]; omega : i + p < (pd S₁).length),
        List.getElem?_eq_getElem (by rw [length_pd]; omega : i + p < (pd S₂).length)] using this
    simp only [getElem_pd, pdAt_drop, hAt]

/-! ### Lemma 1 (`lem:CT-PD`, `main.tex:371-374`) -/

/-- For a nonempty string `S`, `r = leftmostMinIdx S h` satisfies `pdAt S r = 0`. -/
theorem pdAt_leftmostMinIdx_eq_zero (S : List α) (h : S ≠ []) :
    pdAt S (leftmostMinIdx S h) = 0 := by
  rw [pdAt_eq_zero_iff S (leftmostMinIdx_lt S h)]
  intro j hj
  exact getElem_leftmostMinIdx_lt S h hj

/-- Every index strictly to the right of `leftmostMinIdx S h` has positive `pdAt`. -/
theorem pdAt_pos_of_leftmostMinIdx_lt (S : List α) (h : S ≠ []) {k : ℕ}
    (hk : k < S.length) (hgt : leftmostMinIdx S h < k) :
    0 < pdAt S k :=
  (pdAt_pos_and_le_of_le S hk hgt (getElem_leftmostMinIdx_le S h hk)).1

/-- Hence `leftmostMinIdx` is uniquely determined by `pd S`. -/
theorem leftmostMinIdx_eq_of_pd_eq {S₁ S₂ : List α} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ [])
    (hpd : pd S₁ = pd S₂) :
    leftmostMinIdx S₁ h₁ = leftmostMinIdx S₂ h₂ := by
  have hlen : S₁.length = S₂.length := by
    have := congrArg List.length hpd; simpa using this
  have hAt : ∀ k < S₁.length, pdAt S₁ k = pdAt S₂ k := by
    intro k hk
    have := congrArg (fun l => l[k]?) hpd
    simpa [List.getElem?_eq_getElem (by rw [length_pd]; omega : k < (pd S₁).length),
      List.getElem?_eq_getElem (by rw [length_pd]; omega : k < (pd S₂).length)] using this
  set r₁ := leftmostMinIdx S₁ h₁
  set r₂ := leftmostMinIdx S₂ h₂
  have hr₁ : r₁ < S₁.length := leftmostMinIdx_lt S₁ h₁
  have hr₂ : r₂ < S₂.length := leftmostMinIdx_lt S₂ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hpos := pdAt_pos_of_leftmostMinIdx_lt S₁ h₁ (by omega) hlt
    rw [hAt r₂ (by omega), pdAt_leftmostMinIdx_eq_zero S₂ h₂] at hpos
    omega
  · exact heq
  · have hpos := pdAt_pos_of_leftmostMinIdx_lt S₂ h₂ (by omega) hgt
    rw [← hAt r₁ hr₁, pdAt_leftmostMinIdx_eq_zero S₁ h₁] at hpos
    omega

/-- In the right subtree after `r = leftmostMinIdx S h`, `pdAt S (r + 1 + m)` equals `m + 1`
when `pdAt (S.drop (r + 1)) m = 0`, and equals `pdAt (S.drop (r + 1)) m` otherwise. -/
theorem pdAt_right_of_leftmostMinIdx (S : List α) (h : S ≠ []) {m : ℕ}
    (hm : leftmostMinIdx S h + 1 + m < S.length) :
    pdAt S (leftmostMinIdx S h + 1 + m) =
      if pdAt (S.drop (leftmostMinIdx S h + 1)) m = 0 then m + 1
      else pdAt (S.drop (leftmostMinIdx S h + 1)) m := by
  set r := leftmostMinIdx S h
  have hr : r < S.length := leftmostMinIdx_lt S h
  have hle_r : S[r] ≤ S[r + 1 + m] := getElem_leftmostMinIdx_le S h hm
  have hpos_r : 0 < pdAt S (r + 1 + m) ∧ pdAt S (r + 1 + m) ≤ m + 1 := by
    have := pdAt_pos_and_le_of_le S hm (by omega : r < r + 1 + m) hle_r
    omega
  have hdrop := pdAt_drop S (r + 1) m
  split_ifs with hz
  · by_cases hle_m : pdAt S (r + 1 + m) ≤ m
    · simp only [hle_m, ↓reduceIte] at hdrop
      omega
    · omega
  · have hle_m : pdAt S (r + 1 + m) ≤ m := by
      by_contra hgt
      simp only [hgt, ↓reduceIte] at hdrop
      exact hz hdrop
    simp only [hle_m, ↓reduceIte] at hdrop
    exact hdrop.symm

/-- **Lemma 1 (`lem:CT-PD`, `main.tex:371-374`)**:
For any two strings `S₁` and `S₂`, `cartesianTree S₁ = cartesianTree S₂ ↔ pd S₁ = pd S₂`. -/
theorem cartesianTree_eq_iff_pd_eq (S₁ S₂ : List α) :
    cartesianTree S₁ = cartesianTree S₂ ↔ pd S₁ = pd S₂ := by
  induction hn : S₁.length using Nat.strong_induction_on generalizing S₁ S₂ with
  | ind n ih =>
    constructor
    · intro hct
      have hlen : S₁.length = S₂.length := ctMatch_length_eq hct
      by_cases h₁ : S₁ = []
      · subst h₁
        have h₂ : S₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst h₂; rfl
      · have h₂ : S₂ ≠ [] := fun h => h₁ (List.eq_nil_of_length_eq_zero (by simp [hlen, h]))
        rw [cartesianTree_of_ne_nil h₁, cartesianTree_of_ne_nil h₂] at hct
        injection hct with _ hL hR
        have hlenL : (S₁.take (leftmostMinIdx S₁ h₁)).length =
            (S₂.take (leftmostMinIdx S₂ h₂)).length := ctMatch_length_eq hL
        have hr₁ : leftmostMinIdx S₁ h₁ < S₁.length := leftmostMinIdx_lt S₁ h₁
        have hr₂ : leftmostMinIdx S₂ h₂ < S₂.length := leftmostMinIdx_lt S₂ h₂
        have hr_eq : leftmostMinIdx S₁ h₁ = leftmostMinIdx S₂ h₂ := by
          rw [List.length_take, List.length_take] at hlenL; omega
        set r := leftmostMinIdx S₁ h₁
        have hpdL : pd (S₁.take r) = pd (S₂.take r) :=
          (ih (S₁.take r).length (by rw [List.length_take]; omega)
            (S₁.take r) (S₂.take r) rfl).mp (by simpa [hr_eq] using hL)
        have hpdR : pd (S₁.drop (r + 1)) = pd (S₂.drop (r + 1)) :=
          (ih (S₁.drop (r + 1)).length (by rw [List.length_drop]; omega)
            (S₁.drop (r + 1)) (S₂.drop (r + 1)) rfl).mp (by simpa [hr_eq] using hR)
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk₁ hk₂
          rw [length_pd] at hk₁ hk₂
          simp only [getElem_pd]
          rcases lt_trichotomy k r with hlt | rfl | hgt
          · have h1 : pdAt (S₁.take r) k = pdAt (S₂.take r) k := by
              have := congrArg (fun l => l[k]?) hpdL
              have hl1 : k < (pd (S₁.take r)).length := by rw [length_pd, List.length_take]; omega
              have hl2 : k < (pd (S₂.take r)).length := by rw [length_pd, List.length_take]; omega
              simpa [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] using this
            rwa [pdAt_take S₁ hlt, pdAt_take S₂ hlt] at h1
          · rw [pdAt_leftmostMinIdx_eq_zero S₁ h₁, hr_eq, pdAt_leftmostMinIdx_eq_zero S₂ h₂]
          · set m := k - (r + 1)
            have hk_eq : k = r + 1 + m := by omega
            have hm1 : r + 1 + m < S₁.length := by omega
            have hm2 : leftmostMinIdx S₂ h₂ + 1 + m < S₂.length := by omega
            have hRm : pdAt (S₁.drop (r + 1)) m = pdAt (S₂.drop (r + 1)) m := by
              have := congrArg (fun l => l[m]?) hpdR
              have hl1 : m < (pd (S₁.drop (r + 1))).length := by
                rw [length_pd, List.length_drop]; omega
              have hl2 : m < (pd (S₂.drop (r + 1))).length := by
                rw [length_pd, List.length_drop]; omega
              simpa [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] using this
            rw [hk_eq, pdAt_right_of_leftmostMinIdx S₁ h₁ hm1]
            conv_rhs => rw [show r = leftmostMinIdx S₂ h₂ from hr_eq]
            rw [pdAt_right_of_leftmostMinIdx S₂ h₂ hm2, ← hr_eq, hRm]
    · intro hpd
      have hlen : S₁.length = S₂.length := by
        have := congrArg List.length hpd; simpa using this
      by_cases h₁ : S₁ = []
      · subst h₁
        have h₂ : S₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst h₂; rfl
      · have h₂ : S₂ ≠ [] := fun h => h₁ (List.eq_nil_of_length_eq_zero (by simp [hlen, h]))
        have hr_eq : leftmostMinIdx S₁ h₁ = leftmostMinIdx S₂ h₂ :=
          leftmostMinIdx_eq_of_pd_eq h₁ h₂ hpd
        set r := leftmostMinIdx S₁ h₁
        have hr₁ : r < S₁.length := leftmostMinIdx_lt S₁ h₁
        rw [cartesianTree_of_ne_nil h₁, cartesianTree_of_ne_nil h₂, ← hr_eq]
        congr 1
        · exact (ih (S₁.take r).length (by rw [List.length_take]; omega)
            (S₁.take r) (S₂.take r) rfl).mpr (by rw [pd_take, pd_take, hpd])
        · exact (ih (S₁.drop (r + 1)).length (by rw [List.length_drop]; omega)
            (S₁.drop (r + 1)) (S₂.drop (r + 1)) rfl).mpr (pd_drop_congr hpd (r + 1))

/-- Equal-length form of Lemma 1 (`lem:CT-PD`, `main.tex:371-374`). -/
theorem cartesianTree_eq_iff_pd_eq_of_length_eq {S₁ S₂ : List α} (_hlen : S₁.length = S₂.length) :
    cartesianTree S₁ = cartesianTree S₂ ↔ pd S₁ = pd S₂ :=
  cartesianTree_eq_iff_pd_eq S₁ S₂

/-- `ctMatch S₁ S₂ ↔ pd S₁ = pd S₂`. -/
theorem ctMatch_iff_pd_eq (S₁ S₂ : List α) : ctMatch S₁ S₂ ↔ pd S₁ = pd S₂ :=
  cartesianTree_eq_iff_pd_eq S₁ S₂

/-- Substring-consistent equivalence relation (SCER) property of `ctMatch` (`main.tex:170-174`). -/
theorem ctMatch_substring {S₁ S₂ : List α} (h : ctMatch S₁ S₂) (i len : ℕ) :
    ctMatch ((S₁.drop i).take len) ((S₂.drop i).take len) := by
  rw [ctMatch_iff_pd_eq] at h ⊢
  rw [pd_take, pd_take, pd_drop_congr h i]

/-- **Problem 1 (`prob:string`, `main.tex:396-405`)**:
All `0`-based text positions `i` where `S[i..i+m-1] ≈ P`. -/
def stringOccurrences (S P : List α) : List ℕ :=
  (List.range (S.length + 1)).filter fun i =>
    decide (i + P.length ≤ S.length ∧ pd ((S.drop i).take P.length) = pd P)

/-- Characterization of `stringOccurrences`. -/
theorem mem_stringOccurrences_iff (S P : List α) (i : ℕ) :
    i ∈ stringOccurrences S P ↔
      i + P.length ≤ S.length ∧ ctMatch ((S.drop i).take P.length) P := by
  simp only [stringOccurrences, List.mem_filter, List.mem_range, decide_eq_true_eq,
    ctMatch_iff_pd_eq]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- `stringOccurrences S P` is strictly increasing and duplicate-free. -/
theorem nodup_stringOccurrences (S P : List α) : (stringOccurrences S P).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-! ### Zero Positions, Front Pointers, Suffix Links, and Lemma 2 -/

/-- Sorted list `Z_u` of `0`-based positions `z < u.length` where `u[z] = 0`
(`main.tex:510-513`). -/
def zeroPositions (u : List ℕ) : List ℕ :=
  (List.range u.length).filter fun z => decide (u[z]? = some 0)

/-- Characterization of membership in `zeroPositions u`. -/
theorem mem_zeroPositions_iff (u : List ℕ) (z : ℕ) :
    z ∈ zeroPositions u ↔ ∃ hz : z < u.length, u[z] = 0 := by
  simp only [zeroPositions, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hz, hval⟩
    rw [List.getElem?_eq_getElem hz] at hval
    exact ⟨hz, Option.some.inj hval⟩
  · rintro ⟨hz, hval⟩
    exact ⟨hz, by rw [List.getElem?_eq_getElem hz, hval]⟩

/-- `zeroPositions u` is strictly increasing. -/
theorem pairwise_lt_zeroPositions (u : List ℕ) : (zeroPositions u).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- `zeroPositions u` is duplicate-free. -/
theorem nodup_zeroPositions (u : List ℕ) : (zeroPositions u).Nodup :=
  (pairwise_lt_zeroPositions u).imp ne_of_lt

/-- Characters at `zeroPositions (pd S)` are strictly decreasing (`main.tex:521`). -/
theorem getElem_strictAnti_on_zeroPositions (S : List α) {z₁ z₂ : ℕ}
    (hz₁ : z₁ ∈ zeroPositions (pd S)) (hz₂ : z₂ ∈ zeroPositions (pd S)) (hlt : z₁ < z₂) :
    S[z₂]'(by have := ((mem_zeroPositions_iff _ _).mp hz₂).1; simpa using this) <
    S[z₁]'(by have := ((mem_zeroPositions_iff _ _).mp hz₁).1; simpa using this) := by
  obtain ⟨h2, hv2⟩ := (mem_zeroPositions_iff (pd S) z₂).mp hz₂
  rw [length_pd] at h2
  rw [getElem_pd] at hv2
  exact (pdAt_eq_zero_iff S h2).mp hv2 z₁ hlt

/-- **Lemma 2 (`lem:number_of_zeros`, `main.tex:515-524`)**:
For any string `S`, `|Z_{PD(S)}| ≤ σ_S`. -/
theorem length_zeroPositions_pd_le (S : List α) :
    (zeroPositions (pd S)).length ≤ alphabetSize S := by
  unfold alphabetSize
  have hcard_dedup : S.dedup.length = S.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup S)]
    congr 1; ext x; simp
  rw [hcard_dedup, ← List.toFinset_card_of_nodup (nodup_zeroPositions (pd S))]
  set zs := zeroPositions (pd S)
  have hbound : ∀ z ∈ zs, z < S.length := fun z hz => by
    have := ((mem_zeroPositions_iff (pd S) z).mp hz).1
    simpa using this
  have hmaps : Set.MapsTo (fun z => S[z]?) (zs.toFinset : Set ℕ)
      (S.toFinset.image some : Set (Option α)) := by
    intro z hz
    have hz' : z ∈ zs := List.mem_toFinset.mp hz
    have hlt : z < S.length := hbound z hz'
    simp only [Finset.mem_coe, Finset.mem_image, List.mem_toFinset]
    exact ⟨S[z], List.getElem_mem hlt, (List.getElem?_eq_getElem hlt).symm⟩
  have hinj : Set.InjOn (fun z => S[z]?) (zs.toFinset : Set ℕ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have hz₁' : z₁ ∈ zs := List.mem_toFinset.mp hz₁
    have hz₂' : z₂ ∈ zs := List.mem_toFinset.mp hz₂
    have hlt₁ : z₁ < S.length := hbound z₁ hz₁'
    have hlt₂ : z₂ < S.length := hbound z₂ hz₂'
    rw [List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂] at heq
    have hval : S[z₁] = S[z₂] := Option.some.inj heq
    rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
    · exact absurd hval (ne_of_gt (getElem_strictAnti_on_zeroPositions S hz₁' hz₂' hlt))
    · rfl
    · exact absurd hval (ne_of_lt (getElem_strictAnti_on_zeroPositions S hz₂' hz₁' hgt))
  exact (Finset.card_le_card_of_injOn (fun z => S[z]?) hmaps hinj).trans Finset.card_image_le

/-! ### Front Pointers, Suffix Links, and `prependPD` -/

/-- Sorted list `F_u` of `0`-based front pointer positions `k < u.length` in `u` such that
`1 ≤ k` and `u[k] = k` (`main.tex:561-565`). -/
def frontPointers (u : List ℕ) : List ℕ :=
  (List.range u.length).filter fun k => decide (1 ≤ k ∧ u[k]? = some k)

/-- Membership characterization for `frontPointers u`. -/
theorem mem_frontPointers_iff (u : List ℕ) (k : ℕ) :
    k ∈ frontPointers u ↔ ∃ hk : k < u.length, 1 ≤ k ∧ u[k] = k := by
  simp only [frontPointers, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hk, h1, hval⟩
    rw [List.getElem?_eq_getElem hk] at hval
    exact ⟨hk, h1, Option.some.inj hval⟩
  · rintro ⟨hk, h1, hval⟩
    exact ⟨hk, h1, by rw [List.getElem?_eq_getElem hk, hval]⟩

/-- `frontPointers u` is strictly increasing. -/
theorem pairwise_lt_frontPointers (u : List ℕ) : (frontPointers u).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- `frontPointers u` is duplicate-free. -/
theorem nodup_frontPointers (u : List ℕ) : (frontPointers u).Nodup :=
  (pairwise_lt_frontPointers u).imp ne_of_lt

/-- Front pointers of `u.take m` are precisely those of `u` strictly below `m`. -/
theorem frontPointers_take (u : List ℕ) (m : ℕ) :
    frontPointers (u.take m) = (frontPointers u).filter fun k => decide (k < m) := by
  refine eq_of_mem_iff_of_pairwise_lt
    (pairwise_lt_frontPointers _) ((pairwise_lt_frontPointers _).filter _) fun k => ?_
  rw [mem_frontPointers_iff, List.mem_filter, mem_frontPointers_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hk, h1, hval⟩
    rw [List.length_take] at hk
    have hkm : k < m := lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hku : k < u.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    rw [List.getElem_take] at hval
    exact ⟨⟨hku, h1, hval⟩, hkm⟩
  · rintro ⟨⟨hku, h1, hval⟩, hkm⟩
    have hk : k < (u.take m).length := by rw [List.length_take]; omega
    exact ⟨hk, h1, by rw [List.getElem_take]; exact hval⟩

/-- Adding one element to the end of `u` increases `(frontPointers u).length` by `0` or `1`. -/
theorem length_frontPointers_append_singleton (u : List ℕ) (x : ℕ) :
    (frontPointers (u ++ [x])).length =
      (frontPointers u).length + if 1 ≤ u.length ∧ x = u.length then 1 else 0 := by
  unfold frontPointers
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.length_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [List.getElem?_append_left hk]
  · simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
    split_ifs <;> simp_all

/-- Suffix link `sl(u)` of a sequence `u` (`main.tex:587-590`): remove `u[0]` and replace
every front pointer `u[k] = k` (`k ≥ 1`) with `0`. -/
def slink (u : List ℕ) : List ℕ :=
  (List.range (u.length - 1)).map fun k =>
    let val := u.getD (k + 1) 0
    if val = k + 1 then 0 else val

/-- `slink [] = []`. -/
@[simp] theorem slink_nil : slink [] = [] := by
  simp [slink]

/-- Length of `slink u`. -/
@[simp] theorem length_slink (u : List ℕ) : (slink u).length = u.length - 1 := by
  simp [slink]

/-- Entry of `slink u` at index `k < u.length - 1`. -/
theorem getElem_slink (u : List ℕ) (k : ℕ) (hk : k < (slink u).length) :
    (slink u)[k] =
      if u[k + 1]'(by rw [length_slink] at hk; omega) = k + 1 then 0
      else u[k + 1]'(by rw [length_slink] at hk; omega) := by
  have hk' : k + 1 < u.length := by rw [length_slink] at hk; omega
  simp only [slink, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', Option.getD_some]

/-- `slink` commutes with `take` (`slink (u.take (m + 1)) = (slink u).take m`). -/
theorem slink_take (u : List ℕ) (m : ℕ) :
    slink (u.take (m + 1)) = (slink u).take m := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro k hk₁ hk₂
    have hk_u : k + 1 < u.length := by
      rw [length_slink, List.length_take] at hk₁; omega
    have hk_m : k < m := by
      rw [length_slink, List.length_take] at hk₁; omega
    simp only [getElem_slink, List.getElem_take]

/-- Prepending a character `c` to `T` shifts `pd T` via `slink`: `slink (pd (c :: T)) = pd T`. -/
theorem slink_pd_cons (c : α) (T : List α) : slink (pd (c :: T)) = pd T := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    have hkT : k < T.length := by simpa using hk₂
    rw [getElem_slink, getElem_pd, getElem_pd]
    have hdrop := pdAt_drop (c :: T) 1 k
    simp only [List.drop_succ_cons, List.drop_zero, Nat.add_comm 1 k] at hdrop
    rw [hdrop]
    have hle := pdAt_le (c :: T) (k + 1)
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
    · omega

/-- Exact formula for `pdAt (c :: T) (k + 1)` in terms of `pdAt T k` and `c ≤ T[k]`. -/
theorem pdAt_cons_succ (c : α) (T : List α) {k : ℕ} (hk : k < T.length) :
    pdAt (c :: T) (k + 1) =
      if pdAt T k = 0 then (if c ≤ T[k] then k + 1 else 0)
      else pdAt T k := by
  have hk1 : k + 1 < (c :: T).length := by simp; omega
  have hdrop := pdAt_drop (c :: T) 1 k
  simp only [List.drop_succ_cons, List.drop_zero, Nat.add_comm 1 k] at hdrop
  split_ifs with hz hle
  · have hgt : ∀ j (hj : j < k), T[k] < T[j]'(lt_trans hj hk) :=
      (pdAt_eq_zero_iff T hk).mp hz
    refine (pdAt_eq_pos_iff (c :: T) hk1 (by omega)).mpr ⟨0, by omega, by omega, ?_, ?_⟩
    · simpa using hle
    · intro m hm hm1
      cases m with
      | zero => omega
      | succ m' => simpa using hgt m' (by omega)
  · rw [pdAt_eq_zero_iff (c :: T) hk1]
    intro j hj
    cases j with
    | zero => exact lt_of_not_ge hle
    | succ j' => simpa using (pdAt_eq_zero_iff T hk).mp hz j' (by omega)
  · by_cases hle_k : pdAt (c :: T) (k + 1) ≤ k
    · simp only [hle_k, ↓reduceIte] at hdrop
      exact hdrop.symm
    · simp only [hle_k, ↓reduceIte] at hdrop
      exact absurd hdrop hz

/-- Every front pointer `k` of `u` corresponds to a zero position `k - 1` of `slink u`. -/
theorem frontPointers_subset_zeroPositions_slink (u : List ℕ) :
    ∀ k ∈ frontPointers u, k - 1 ∈ zeroPositions (slink u) := by
  intro k hk
  obtain ⟨hku, h1, hval⟩ := (mem_frontPointers_iff u k).mp hk
  rw [mem_zeroPositions_iff]
  have hlt : k - 1 < (slink u).length := by rw [length_slink]; omega
  refine ⟨hlt, ?_⟩
  rw [getElem_slink]
  have hsub : k - 1 + 1 = k := by omega
  simp [hsub, hval]

/-- Hence `|F_u| ≤ |Z_{sl(u)}|` (`main.tex:607`). -/
theorem length_frontPointers_le_zeroPositions_slink (u : List ℕ) :
    (frontPointers u).length ≤ (zeroPositions (slink u)).length := by
  rw [← List.toFinset_card_of_nodup (nodup_frontPointers u),
    ← List.toFinset_card_of_nodup (nodup_zeroPositions (slink u))]
  refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
  · intro k hk
    exact List.mem_toFinset.mpr
      (frontPointers_subset_zeroPositions_slink u k (List.mem_toFinset.mp hk))
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := ((mem_frontPointers_iff u k₁).mp (List.mem_toFinset.mp hk₁)).2.1
    have h2 := ((mem_frontPointers_iff u k₂).mp (List.mem_toFinset.mp hk₂)).2.1
    omega

/-- Given a PD encoding `v` and count `a`, `prependPD v a` prepends `0` and replaces the first `a`
zero positions of `v` with front pointers `k + 1`. -/
def prependPD (v : List ℕ) (a : ℕ) : List ℕ :=
  let firstA := (zeroPositions v).take a
  0 :: (List.range v.length).map fun k =>
    if k ∈ firstA then k + 1 else v.getD k 0

/-- Length of `prependPD v a`. -/
@[simp] theorem length_prependPD (v : List ℕ) (a : ℕ) :
    (prependPD v a).length = v.length + 1 := by
  simp [prependPD]

/-- Helper: filtering a strictly increasing list by an antitone predicate yields a prefix. -/
private theorem filter_eq_take_of_antitone :
    ∀ (l : List ℕ) (p : ℕ → Bool), l.Pairwise (· < ·) →
      (∀ x ∈ l, ∀ y ∈ l, x < y → p y = true → p x = true) →
      ∃ m ≤ l.length, l.filter p = l.take m
  | [], _, _, _ => ⟨0, le_refl 0, rfl⟩
  | x :: xs, p, hpw, hm => by
    rw [List.pairwise_cons] at hpw
    by_cases hpx : p x = true
    · obtain ⟨m, hm_le, hm_eq⟩ := filter_eq_take_of_antitone xs p hpw.2 fun a ha b hb hab hpb =>
        hm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab hpb
      exact ⟨m + 1, by simp; omega, by simp [hpx, hm_eq]⟩
    · have hfalse : p x = false := Bool.eq_false_iff.mpr hpx
      have hall : ∀ y ∈ xs, p y = false := fun y hy =>
        Bool.eq_false_iff.mpr fun hpy => hpx
          (hm x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hpw.1 y hy) hpy)
      have hnil : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [hall y hy]
      exact ⟨0, Nat.zero_le _, by simp [hfalse, hnil]⟩

/-- For any string `c :: T`, `pd (c :: T) = prependPD (pd T) (frontPointers (pd (c :: T))).length`.
This shows `pd (c :: T)` is uniquely determined by `(pd T, |F_{pd (c :: T)}|)`. -/
theorem pd_cons_eq_prependPD (c : α) (T : List α) :
    pd (c :: T) = prependPD (pd T) (frontPointers (pd (c :: T))).length := by
  set zs := zeroPositions (pd T)
  let pred : ℕ → Bool := fun z => decide (c ≤ T.getD z c)
  set fpSet := zs.filter pred
  have hanti : ∀ z₁ ∈ zs, ∀ z₂ ∈ zs, z₁ < z₂ → pred z₂ = true → pred z₁ = true := by
    intro z₁ hz₁ z₂ hz₂ hlt h2
    simp only [pred, decide_eq_true_eq] at h2 ⊢
    have h1lt : z₁ < T.length := by
      have := ((mem_zeroPositions_iff (pd T) z₁).mp hz₁).1; simpa using this
    have h2lt : z₂ < T.length := by
      have := ((mem_zeroPositions_iff (pd T) z₂).mp hz₂).1; simpa using this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2lt, Option.getD_some] at h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some]
    exact le_of_lt (lt_of_le_of_lt h2 (getElem_strictAnti_on_zeroPositions T hz₁ hz₂ hlt))
  obtain ⟨m, hm_le, hm_eq⟩ :=
    filter_eq_take_of_antitone zs pred (pairwise_lt_zeroPositions (pd T)) hanti
  have hfp_mem : ∀ k, k ∈ frontPointers (pd (c :: T)) ↔ 1 ≤ k ∧ k - 1 ∈ fpSet := by
    intro k
    rw [mem_frontPointers_iff]
    constructor
    · rintro ⟨hk, h1, hval⟩
      have hk' : k - 1 < T.length := by rw [length_pd, List.length_cons] at hk; omega
      have hsub : k - 1 + 1 = k := by omega
      rw [getElem_pd, ← hsub, pdAt_cons_succ c T hk'] at hval
      refine ⟨h1, ?_⟩
      simp only [fpSet, List.mem_filter, pred, decide_eq_true_eq]
      by_cases hz : pdAt T (k - 1) = 0
      · simp only [hz, ↓reduceIte] at hval
        by_cases hle : c ≤ T[k - 1]
        · refine ⟨(mem_zeroPositions_iff (pd T) (k - 1)).mpr
            ⟨by rw [length_pd]; exact hk', by rw [getElem_pd]; exact hz⟩, ?_⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using hle
        · simp only [hle, ↓reduceIte] at hval; omega
      · simp only [hz, ↓reduceIte] at hval
        have := pdAt_le T (k - 1); omega
    · rintro ⟨h1, hmem⟩
      simp only [fpSet, List.mem_filter, pred, decide_eq_true_eq] at hmem
      obtain ⟨hz_mem, hle⟩ := hmem
      obtain ⟨hk', hz⟩ := (mem_zeroPositions_iff (pd T) (k - 1)).mp hz_mem
      rw [length_pd] at hk'
      rw [getElem_pd] at hz
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at hle
      have hk : k < (pd (c :: T)).length := by simp; omega
      refine ⟨hk, h1, ?_⟩
      have hsub : k - 1 + 1 = k := by omega
      rw [getElem_pd, ← hsub, pdAt_cons_succ c T hk']
      simp only [hz, hle, ↓reduceIte]
  have hcard : (frontPointers (pd (c :: T))).length = fpSet.length := by
    rw [← List.toFinset_card_of_nodup (nodup_frontPointers _),
      ← List.toFinset_card_of_nodup ((nodup_zeroPositions (pd T)).filter _)]
    refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
    · intro k hk
      exact List.mem_toFinset.mpr ((hfp_mem k).mp (List.mem_toFinset.mp hk)).2
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := ((hfp_mem k₁).mp (List.mem_toFinset.mp hk₁)).1
      have h2 := ((hfp_mem k₂).mp (List.mem_toFinset.mp hk₂)).1
      omega
    · intro z hz
      have hz' : z ∈ fpSet := List.mem_toFinset.mp hz
      refine ⟨z + 1, List.mem_toFinset.mpr ((hfp_mem (z + 1)).mpr ⟨by omega, ?_⟩), by omega⟩
      simpa using hz'
  have htake_eq : zs.take (frontPointers (pd (c :: T))).length = fpSet := by
    have hml : fpSet.length = m := by
      change (zs.filter pred).length = m
      rw [hm_eq, List.length_take, Nat.min_eq_left hm_le]
    rw [hcard, hml]
    exact hm_eq.symm
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    cases i with
    | zero => simp [prependPD]
    | succ k =>
      have hkT : k < T.length := by simp at hi₁; omega
      rw [getElem_pd, pdAt_cons_succ c T hkT]
      simp only [prependPD, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      change (if pdAt T k = 0 then if c ≤ T[k] then k + 1 else 0 else pdAt T k) =
        if k ∈ zs.take (frontPointers (pd (c :: T))).length then k + 1 else (pd T).getD k 0
      rw [htake_eq]
      have hgetD : (pd T).getD k 0 = pdAt T k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_pd]; exact hkT),
          Option.getD_some, getElem_pd]
      rw [hgetD]
      by_cases hmem : k ∈ fpSet
      · simp only [hmem, ↓reduceIte]
        simp only [fpSet, List.mem_filter, pred, decide_eq_true_eq] at hmem
        obtain ⟨hz_mem, hle⟩ := hmem
        have hz : pdAt T k = 0 := by
          have := ((mem_zeroPositions_iff (pd T) k).mp hz_mem).2
          rwa [getElem_pd] at this
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkT, Option.getD_some] at hle
        simp only [hz, hle, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
        split_ifs with hz hle
        · exfalso; apply hmem
          simp only [fpSet, List.mem_filter, pred, decide_eq_true_eq]
          refine ⟨(mem_zeroPositions_iff (pd T) k).mpr
            ⟨by rw [length_pd]; exact hkT, by rw [getElem_pd]; exact hz⟩, ?_⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkT] using hle
        · exact hz.symm
        · rfl

/-- Hence any nonempty PD encoding `u = pd S` is uniquely determined by `(slink u, |F_u|)`. -/
theorem pd_eq_prependPD_slink (S : List α) (h : S ≠ []) :
    pd S = prependPD (slink (pd S)) (frontPointers (pd S)).length := by
  cases S with
  | nil => exact absurd rfl h
  | cons c T =>
    rw [slink_pd_cons]
    exact pd_cons_eq_prependPD c T

/-! ### FP Encoding and Lemma 6 (`lem:FP_PD`, `main.tex:716-749`) -/

/-- The front-pointer encoding `FP(S)` (`main.tex:709-712`):
`FP(S)[i] = |F_{PD(S[i..])}|` for `0 ≤ i < S.length`. -/
def fp (S : List α) : List ℕ :=
  (List.range S.length).map fun i => (frontPointers (pd (S.drop i))).length

/-- `fp [] = []`. -/
@[simp] theorem fp_nil : fp ([] : List α) = [] := by
  simp [fp]

/-- Length of `fp S`. -/
@[simp] theorem length_fp (S : List α) : (fp S).length = S.length := by
  simp [fp]

/-- Indexing into `fp S`. -/
@[simp] theorem getElem_fp (S : List α) (i : ℕ) (hi : i < (fp S).length) :
    (fp S)[i] = (frontPointers (pd (S.drop i))).length := by
  simp [fp]

/-- Suffix consistency of `fp` (`main.tex:864-865`): `fp (c :: T) = |F_{pd (c :: T)}| :: fp T`. -/
theorem fp_cons (c : α) (T : List α) :
    fp (c :: T) = (frontPointers (pd (c :: T))).length :: fp T := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    cases i with
    | zero => simp
    | succ k => simp

/-- Suffix consistency for arbitrary drops: `fp (S.drop i) = (fp S).drop i`. -/
theorem fp_drop (S : List α) (i : ℕ) : fp (S.drop i) = (fp S).drop i := by
  induction i generalizing S with
  | zero => simp
  | succ k ih =>
    cases S with
    | nil => simp
    | cons c T => simp [fp_cons, ih]

/-- Forward map reconstructing `FP(S)` from `PD(S)` alone by iterating `slink`
(`main.tex:732-735`). -/
def fpOfPd : List ℕ → List ℕ
  | [] => []
  | x :: xs => (frontPointers (x :: xs)).length :: fpOfPd (slink (x :: xs))
termination_by u => u.length
decreasing_by simp

/-- `fpOfPd (pd S) = fp S` for every string `S`. -/
theorem fpOfPd_pd (S : List α) : fpOfPd (pd S) = fp S := by
  induction S with
  | nil => simp [fpOfPd]
  | cons c T ih =>
    have hne : pd (c :: T) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this
    cases hpd : pd (c :: T) with
    | nil => exact absurd hpd hne
    | cons x xs =>
      rw [fpOfPd, ← hpd, slink_pd_cons, ih, fp_cons]

/-- Inverse map reconstructing `PD(S)` from `FP(S)` right-to-left (`main.tex:737-748`):
matches the DAG reconstruction algorithm by iteratively applying `prependPD`. -/
def pdOfFp : List ℕ → List ℕ
  | [] => []
  | a :: rest => prependPD (pdOfFp rest) a

/-- `pdOfFp (fp S) = pd S` for every string `S`. -/
theorem pdOfFp_fp (S : List α) : pdOfFp (fp S) = pd S := by
  induction S with
  | nil => simp [pdOfFp]
  | cons c T ih =>
    rw [fp_cons, pdOfFp, ih, ← pd_cons_eq_prependPD c T]

/-- **Lemma 6 (`lem:FP_PD`, `main.tex:716-749`)**:
For any two strings `S₁` and `S₂`, `S₁ ≈ S₂ ↔ FP(S₁) = FP(S₂)`. -/
theorem ctMatch_iff_fp_eq (S₁ S₂ : List α) : ctMatch S₁ S₂ ↔ fp S₁ = fp S₂ := by
  rw [ctMatch_iff_pd_eq]
  constructor
  · intro h
    rw [← fpOfPd_pd S₁, ← fpOfPd_pd S₂, h]
  · intro h
    rw [← pdOfFp_fp S₁, ← pdOfFp_fp S₂, h]

end CoreDefinitions

end Papers.arxiv_2106_01595
