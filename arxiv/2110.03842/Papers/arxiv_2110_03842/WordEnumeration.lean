module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2110_03842.Words

/-!
# Double-Factorial Enumeration of $\mathcal{C}_{n,0}$ and $\mathcal{H}_{n,k}$

This module formalizes Lemma 2 (double-factorial enumeration of $\mathcal{C}_{n,0}$ and
$\mathcal{H}_{n,k}$) and the Section 3 maximal-reticulation property for $\mathcal{H}_{n,n}$
from Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of
Tree-Child Networks"* (`arXiv:2110.03842v1`).

## Main declarations

- `eraseLastLetter`, `firstLastIdx`, `insertLastAt`, `cWordZeroSuccEquiv`: recursive decomposition
  $\mathcal{C}_{n+1,0} \simeq \mathcal{C}_{n,0} \times \mathrm{Fin}(2n + 1)$.
- `instUniqueCWordZero`, `card_cWord_zero`, `two_mul_factorial_eq`, `card_cWord_zero_eq_div`,
  `card_hWord`: Lemma 2 double-factorial enumeration $|\mathcal{C}_{n,0}| = (2n-1)!! =
  (2n)! / (2^n n!)$ and $|\mathcal{H}_{n,k}| = \binom{n}{k}(2n-1)!!$.
- `thirdLetterOf_univ`, `IsHWord.thirdPredecessors_self`,
  `IsHWord.exists_adjacent_second_third_of_self`, `HWord.exists_adjacent_second_third`: Section 3
  property that in $\mathcal{H}_{n,n}$ each letter's third occurrence immediately follows its
  second occurrence.

## Source correspondence

- `bij-OTCs.tex`: Lemma 2 (lines 202–214), Section 3 (line 237).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function
open scoped Nat

/-! ### Section 1: Recursive Decomposition of $\mathcal{C}_{n,0}$ and Lemma 2 -/

/-- Drop all occurrences of `Fin.last n` from `w : List (Fin (n + 1))` and project to `Fin n`. -/
def eraseLastLetter {n : ℕ} (w : List (Fin (n + 1))) : List (Fin n) :=
  w.filterMap fun x ↦ if h : x.1 < n then some ⟨x.1, h⟩ else none

/-- Index of the first occurrence of `Fin.last n` in `w : List (Fin (n + 1))`. -/
def firstLastIdx {n : ℕ} (w : List (Fin (n + 1))) : ℕ := (w.takeWhile (· ≠ Fin.last n)).length

/-- Insert two occurrences of `Fin.last n` into `w₀ : List (Fin n)`: at `idx` and at the end. -/
def insertLastAt {n : ℕ} (w₀ : List (Fin n)) (idx : ℕ) : List (Fin (n + 1)) :=
  (w₀.take idx).map Fin.castSucc ++ [Fin.last n] ++ (w₀.drop idx).map Fin.castSucc ++ [Fin.last n]

@[simp] private theorem eraseLastLetter_nil {n : ℕ} :
    eraseLastLetter ([] : List (Fin (n + 1))) = [] := rfl
@[simp] private theorem eraseLastLetter_append {n : ℕ} (w₁ w₂ : List (Fin (n + 1))) :
    eraseLastLetter (w₁ ++ w₂) = eraseLastLetter w₁ ++ eraseLastLetter w₂ := List.filterMap_append
@[simp] private theorem eraseLastLetter_cons_last {n : ℕ} (w : List (Fin (n + 1))) :
    eraseLastLetter (Fin.last n :: w) = eraseLastLetter w := by simp [eraseLastLetter]
@[simp] private theorem eraseLastLetter_cons_castSucc {n : ℕ}
    (i : Fin n) (w : List (Fin (n + 1))) :
    eraseLastLetter (Fin.castSucc i :: w) = i :: eraseLastLetter w := by simp [eraseLastLetter, i.2]
@[simp] private theorem eraseLastLetter_map_castSucc {n : ℕ} (l : List (Fin n)) :
    eraseLastLetter (l.map Fin.castSucc) = l := by
  induction l with | nil => rfl | cons i t ih => simp [ih]

/-- Erasing `Fin.last n` from `insertLastAt w₀ idx` recovers `w₀`. -/
@[simp] theorem eraseLastLetter_insertLastAt {n : ℕ} (w₀ : List (Fin n)) (idx : ℕ) :
    eraseLastLetter (insertLastAt w₀ idx) = w₀ := by
  simp only [insertLastAt, eraseLastLetter_append, eraseLastLetter_map_castSucc,
    eraseLastLetter_cons_last, eraseLastLetter_nil, List.append_nil, List.take_append_drop]

/-- In `eraseLastLetter w`, the count of `i : Fin n` equals the count of `Fin.castSucc i` in `w`. -/
@[simp] theorem count_eraseLastLetter {n : ℕ} (w : List (Fin (n + 1))) (i : Fin n) :
    (eraseLastLetter w).count i = w.count (Fin.castSucc i) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    refine Fin.lastCases (motive := fun x ↦
        (eraseLastLetter (x :: t)).count i = (x :: t).count (Fin.castSucc i))
      (by simp [ih, (Fin.castSucc_lt_last i).ne.symm])
      (fun j ↦ by simp [List.count_cons, ih, Fin.castSucc_inj]) x

/-- Every prefix `p₀ <+: eraseLastLetter w` is `eraseLastLetter p` for some prefix `p <+: w`. -/
theorem exists_prefix_of_prefix_eraseLastLetter {n : ℕ} {w : List (Fin (n + 1))}
    {p₀ : List (Fin n)} (hp₀ : p₀ <+: eraseLastLetter w) :
    ∃ p : List (Fin (n + 1)), p <+: w ∧ eraseLastLetter p = p₀ := by
  induction w generalizing p₀ with
  | nil => simp at hp₀; exact ⟨[], List.nil_prefix, hp₀.symm⟩
  | cons x t ih =>
    refine Fin.lastCases (motive := fun x ↦ ∀ {p₀ : List (Fin n)},
        p₀ <+: eraseLastLetter (x :: t) →
        ∃ p : List (Fin (n + 1)), p <+: x :: t ∧ eraseLastLetter p = p₀)
      (fun hp ↦ by
        obtain ⟨p, hpt, rfl⟩ := ih (by simpa using hp)
        exact ⟨Fin.last n :: p, List.cons_prefix_cons.mpr ⟨rfl, hpt⟩, by simp⟩)
      (fun j {p₀} hp ↦ by
        rcases p₀ with _ | ⟨i, p₀'⟩
        · exact ⟨[], List.nil_prefix, rfl⟩
        · simp only [eraseLastLetter_cons_castSucc, List.cons_prefix_cons] at hp
          obtain ⟨rfl, hp'⟩ := hp; obtain ⟨p, hpt, rfl⟩ := ih hp'
          exact ⟨Fin.castSucc i :: p, List.cons_prefix_cons.mpr ⟨rfl, hpt⟩, by simp⟩) x hp₀

/-- If `w` belongs to $\mathcal{C}_{n+1,0}$, `eraseLastLetter w` belongs to $\mathcal{C}_{n,0}$. -/
theorem IsCWord.isCWord_zero_eraseLastLetter {n : ℕ} {w : List (Fin (n + 1))}
    (hw : IsCWord (n + 1) 0 w) : IsCWord n 0 (eraseLastLetter w) := by
  rw [isCWord_zero_iff] at hw ⊢
  refine ⟨fun i ↦ by rw [count_eraseLastLetter, hw.1 (Fin.castSucc i)],
    fun p₀ hp₀ i j hij hj2 ↦ ?_⟩
  obtain ⟨p, hpw, rfl⟩ := exists_prefix_of_prefix_eraseLastLetter hp₀
  rw [count_eraseLastLetter] at hj2 ⊢
  exact hw.2 p hpw (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij) hj2

/-- `eraseLastLetter` preserves the length of `w.takeWhile (· ≠ Fin.last n)`. -/
theorem length_eraseLastLetter_takeWhile {n : ℕ} (w : List (Fin (n + 1))) :
    (eraseLastLetter (w.takeWhile (· ≠ Fin.last n))).length = firstLastIdx w := by
  unfold firstLastIdx; induction w with
  | nil => rfl
  | cons x t ih =>
    refine Fin.lastCases (motive := fun x ↦
        (eraseLastLetter ((x :: t).takeWhile (· ≠ Fin.last n))).length =
          ((x :: t).takeWhile (· ≠ Fin.last n)).length) (by simp)
      (fun j ↦ by
        rw [List.takeWhile_cons, ite_eq_left (by simp [(Fin.castSucc_lt_last j).ne]),
          eraseLastLetter_cons_castSucc, List.length_cons, List.length_cons, ih]) x

/-- For `w` satisfying `IsCWord (n + 1) 0 w`, `firstLastIdx w < 2 * n + 1`. -/
theorem IsCWord.firstLastIdx_lt {n : ℕ} {w : List (Fin (n + 1))}
    (hw : IsCWord (n + 1) 0 w) : firstLastIdx w < 2 * n + 1 := by
  have hpref : eraseLastLetter (w.takeWhile (· ≠ Fin.last n)) <+: eraseLastLetter w := by
    obtain ⟨s, hs⟩ := List.takeWhile_prefix (p := (· ≠ Fin.last n)) (l := w)
    exact ⟨eraseLastLetter s, by rw [← eraseLastLetter_append, hs]⟩
  have hle := hpref.length_le
  rw [length_eraseLastLetter_takeWhile, hw.isCWord_zero_eraseLastLetter.length_eq] at hle; omega

/-- `firstLastIdx (insertLastAt w₀ idx) = idx` whenever `idx ≤ w₀.length`. -/
@[simp] theorem firstLastIdx_insertLastAt {n : ℕ} {w₀ : List (Fin n)} {idx : ℕ}
    (hidx : idx ≤ w₀.length) : firstLastIdx (insertLastAt w₀ idx) = idx := by
  have htake : ∀ (l : List (Fin n)) (s : List (Fin (n + 1))),
      (l.map Fin.castSucc ++ Fin.last n :: s).takeWhile (· ≠ Fin.last n) =
        l.map Fin.castSucc := fun l s ↦ by
    induction l with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons, List.cons_append, List.takeWhile_cons,
        ite_eq_left (by simp [(Fin.castSucc_lt_last i).ne]), ih]
  unfold firstLastIdx insertLastAt
  have hassoc : (w₀.take idx).map Fin.castSucc ++ [Fin.last n] ++
      (w₀.drop idx).map Fin.castSucc ++ [Fin.last n] =
      (w₀.take idx).map Fin.castSucc ++
        Fin.last n :: ((w₀.drop idx).map Fin.castSucc ++ [Fin.last n]) := by
    simp [List.append_assoc]
  rw [hassoc, htake, List.length_map, List.length_take, Nat.min_eq_left hidx]

/-- For `w₀ ∈ C_{n,0}` and `idx : ℕ`, `insertLastAt w₀ idx` satisfies `IsCWord (n + 1) 0`. -/
theorem IsCWord.isCWord_zero_insertLastAt {n : ℕ} {w₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (idx : ℕ) : IsCWord (n + 1) 0 (insertLastAt w₀ idx) := by
  let u := (w₀.take idx).map Fin.castSucc ++ [Fin.last n] ++ (w₀.drop idx).map Fin.castSucc
  have hno_last : ∀ l : List (Fin n), (l.map Fin.castSucc).count (Fin.last n) = 0 := by
    intro l; rw [List.count_eq_zero]; simp [(Fin.castSucc_lt_last _).ne]
  have hu_last : u.count (Fin.last n) = 1 := by
    simp only [u, List.count_append, hno_last, List.count_singleton_self]
  have hcnt : ∀ x : Fin (n + 1), (insertLastAt w₀ idx).count x = 2 := fun x ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · change (u ++ [Fin.last n]).count (Fin.last n) = 2; rw [count_append_singleton_self, hu_last]
    · rw [← count_eraseLastLetter, eraseLastLetter_insertLastAt]
      exact (isCWord_zero_iff.mp hw₀).1 i
  rw [isCWord_zero_iff]; refine ⟨hcnt, fun p hp x y hxy hy2 ↦ ?_⟩
  refine Fin.lastCases (motive := fun y ↦ x < y → p.count y = 2 → p.count x = 2)
    (fun _ hlast2 ↦ ?_) (fun j hxj hj2 ↦ ?_) y hxy hy2
  · have hnot_le : ¬ p.length ≤ u.length := fun hle ↦ by
      have hpu : p <+: u := prefix_of_prefix_length_le hp ⟨[Fin.last n], rfl⟩ hle
      have := hpu.count_le (Fin.last n); omega
    have hpeq : p = insertLastAt w₀ idx := by
      refine hp.eq_of_length ?_; have := hp.length_le
      change p.length ≤ (u ++ [Fin.last n]).length at this
      simp only [List.length_append, List.length_singleton] at this
      change p.length = (u ++ [Fin.last n]).length; simp; omega
    rw [hpeq, hcnt x]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin n, Fin.castSucc i = x := ⟨⟨x.1, lt_trans hxj j.2⟩, rfl⟩
    have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hxj
    have hp₀ : eraseLastLetter p <+: w₀ := by
      rw [← eraseLastLetter_insertLastAt w₀ idx]; obtain ⟨s, hs⟩ := hp
      exact ⟨eraseLastLetter s, by rw [← eraseLastLetter_append, hs]⟩
    rw [← count_eraseLastLetter] at hj2 ⊢
    exact (isCWord_zero_iff.mp hw₀).2 (eraseLastLetter p) hp₀ i j hij hj2

/-- Reconstruct `u` with `u.count (Fin.last n) = 1` from `eraseLastLetter u`. -/
theorem map_take_append_last_drop_eq_of_count_last_eq_one {n : ℕ} {u : List (Fin (n + 1))}
    (hu : u.count (Fin.last n) = 1) :
    ((eraseLastLetter u).take (firstLastIdx u)).map Fin.castSucc ++ [Fin.last n] ++
        ((eraseLastLetter u).drop (firstLastIdx u)).map Fin.castSucc = u ∧
      firstLastIdx (u ++ [Fin.last n]) = firstLastIdx u := by
  induction u with
  | nil => simp at hu
  | cons x t ih =>
    refine Fin.lastCases (motive := fun x ↦ (x :: t).count (Fin.last n) = 1 →
        ((eraseLastLetter (x :: t)).take (firstLastIdx (x :: t))).map Fin.castSucc ++
            [Fin.last n] ++
            ((eraseLastLetter (x :: t)).drop (firstLastIdx (x :: t))).map Fin.castSucc =
          x :: t ∧ firstLastIdx ((x :: t) ++ [Fin.last n]) = firstLastIdx (x :: t))
      (fun h1 ↦ by
        rw [List.count_cons_self] at h1; have ht0 : t.count (Fin.last n) = 0 := by omega
        have hmap : (eraseLastLetter t).map Fin.castSucc = t := by
          clear h1 ih hu; induction t with
          | nil => rfl
          | cons y t' iht =>
            refine Fin.lastCases (motive := fun y ↦ (y :: t').count (Fin.last n) = 0 →
                (eraseLastLetter (y :: t')).map Fin.castSucc = y :: t') (fun h ↦ by simp at h)
              (fun j h ↦ by
                simp only [List.count_cons, beq_iff_eq, (Fin.castSucc_lt_last j).ne, ↓reduceIte,
                  add_zero] at h; simp [iht h]) y ht0
        simp [firstLastIdx, hmap])
      (fun j h1 ↦ by
        simp only [List.count_cons, beq_iff_eq, (Fin.castSucc_lt_last j).ne, ↓reduceIte,
          add_zero] at h1
        obtain ⟨hrec, hidx⟩ := ih h1
        have hfl₁ : firstLastIdx (Fin.castSucc j :: t) = firstLastIdx t + 1 := by
          simp [firstLastIdx, (Fin.castSucc_lt_last j).ne]
        have hfl₂ : firstLastIdx (Fin.castSucc j :: t ++ [Fin.last n]) =
            firstLastIdx (t ++ [Fin.last n]) + 1 := by
          simp [firstLastIdx, (Fin.castSucc_lt_last j).ne]
        refine ⟨?_, by rw [hfl₁, hfl₂, hidx]⟩
        rw [hfl₁, eraseLastLetter_cons_castSucc, List.take_succ_cons, List.drop_succ_cons,
          List.map_cons, List.cons_append, List.cons_append, hrec]) x hu

/-- Left-inverse: `insertLastAt (eraseLastLetter w) (firstLastIdx w) = w`. -/
theorem IsCWord.insertLastAt_eraseLastLetter {n : ℕ} {w : List (Fin (n + 1))}
    (hw : IsCWord (n + 1) 0 w) : insertLastAt (eraseLastLetter w) (firstLastIdx w) = w := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, a, hwa⟩
  · have := hw.length_eq; simp at this
  · rw [List.concat_eq_append] at hwa; subst hwa
    have ha : a = Fin.last n := by
      by_contra hne; have hlt : a < Fin.last n := lt_of_le_of_ne (Fin.le_last a) hne
      have hu_last : u.count (Fin.last n) = 2 := by
        have := (isCWord_zero_iff.mp hw).1 (Fin.last n)
        rw [count_append_singleton_of_ne u (Ne.symm hne)] at this; exact this
      have hu_a : u.count a = 2 :=
        (isCWord_zero_iff.mp hw).2 u ⟨[a], rfl⟩ a (Fin.last n) hlt hu_last
      have hwa_a := (isCWord_zero_iff.mp hw).1 a
      rw [count_append_singleton_self] at hwa_a; omega
    subst ha
    have hu1 : u.count (Fin.last n) = 1 := by
      have := (isCWord_zero_iff.mp hw).1 (Fin.last n)
      rw [count_append_singleton_self] at this; omega
    obtain ⟨hrec, hidx⟩ := map_take_append_last_drop_eq_of_count_last_eq_one hu1
    have herase : eraseLastLetter (u ++ [Fin.last n]) = eraseLastLetter u := by
      simp [eraseLastLetter]
    unfold insertLastAt; rw [herase, hidx, hrec]

/-- Recursive decomposition of $\mathcal{C}_{n+1,0}$ (Lemma 2, lines 207–214):
`CWord (n + 1) 0 ≃ CWord n 0 × Fin (2 * n + 1)`. -/
def cWordZeroSuccEquiv (n : ℕ) : CWord (n + 1) 0 ≃ CWord n 0 × Fin (2 * n + 1) where
  toFun w := (⟨eraseLastLetter w.1, w.2.isCWord_zero_eraseLastLetter⟩,
    ⟨firstLastIdx w.1, w.2.firstLastIdx_lt⟩)
  invFun p := ⟨insertLastAt p.1.1 p.2.1, p.1.2.isCWord_zero_insertLastAt p.2.1⟩
  left_inv w := by ext1; exact w.2.insertLastAt_eraseLastLetter
  right_inv p := by
    rcases p with ⟨w₀, idx⟩; ext1 <;> ext1
    · exact eraseLastLetter_insertLastAt w₀.1 idx.1
    · exact firstLastIdx_insertLastAt (by rw [w₀.2.length_eq]; omega)

/-- Base case `n = 0`: `CWord 0 0` has a unique element (the empty word `[]`). -/
instance instUniqueCWordZero : Unique (CWord 0 0) where
  default := ⟨[], by rw [isCWord_zero_iff]; exact ⟨fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩⟩
  uniq w := by ext1; exact List.eq_nil_of_length_eq_zero w.2.length_eq

/-- **Lemma 2** of `arXiv:2110.03842v1` (lines 202–214): $|\mathcal{C}_{n,0}| = (2n-1)!!$. -/
@[simp] theorem card_cWord_zero (n : ℕ) : Fintype.card (CWord n 0) = (2 * n - 1)‼ := by
  induction n with
  | zero => simp [Fintype.card_unique]
  | succ m ih =>
    rw [Fintype.card_congr (cWordZeroSuccEquiv m), Fintype.card_prod, Fintype.card_fin, ih]
    rcases m with _ | m'
    · rfl
    · have h2 : 2 * (m' + 2) - 1 = (2 * (m' + 1) - 1) + 2 := by omega
      have h1 : 2 * (m' + 1) - 1 + 2 = 2 * (m' + 1) + 1 := by omega
      rw [h2, Nat.doubleFactorial_add_two, h1, mul_comm]

/-- Factorial identity in Lemma 2 of `arXiv:2110.03842v1` (line 204): $(2n)! = 2^n n! (2n-1)!!$. -/
theorem two_mul_factorial_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have hdf : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
      rcases m with _ | m'
      · rfl
      · have h2 : 2 * (m' + 2) - 1 = (2 * (m' + 1) - 1) + 2 := by omega
        have h1 : 2 * (m' + 1) - 1 + 2 = 2 * (m' + 1) + 1 := by omega
        rw [h2, Nat.doubleFactorial_add_two, h1]
    rw [hdf, hstep, Nat.factorial_succ, Nat.factorial_succ (2 * m), ih, pow_succ,
      Nat.factorial_succ]; ring

/-- **Lemma 2** quotient form (line 204): $|\mathcal{C}_{n,0}| = (2n)! / (2^n n!)$. -/
theorem card_cWord_zero_eq_div (n : ℕ) : Fintype.card (CWord n 0) = (2 * n)! / (2 ^ n * n !) := by
  rw [card_cWord_zero, two_mul_factorial_eq,
    Nat.mul_div_right _ (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))]

/-- Equivalence between `{A : Finset α // A.card = k}` and `Finset.powersetCard k Finset.univ`. -/
def subtypeCardEquivPowersetCard (α : Type*) [Fintype α] (k : ℕ) :
    {A : Finset α // A.card = k} ≃ Finset.powersetCard k (Finset.univ : Finset α) where
  toFun A := ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
  invFun A := ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 2** (lines 202–205): $|\mathcal{H}_{n,k}| = \binom{n}{k}(2n-1)!!$. -/
@[simp] theorem card_hWord (n k : ℕ) : Fintype.card (HWord n k) = n.choose k * (2 * n - 1)‼ := by
  rw [Fintype.card_congr (hWordEquivCWordZeroProdPowersetCard n k), Fintype.card_prod,
    card_cWord_zero, Fintype.card_congr (subtypeCardEquivPowersetCard (Fin n) k),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_comm]

/-! ### Section 2: Section 3 Maximal-Reticulation Property for $\mathcal{H}_{n,n}$ -/

/-- When `A = Finset.univ : Finset (Fin n)`, `thirdLetterOf Finset.univ j = j` for `j : Fin n`. -/
@[simp] theorem thirdLetterOf_univ {n : ℕ} (j : Fin n) :
    thirdLetterOf (Finset.univ : Finset (Fin n)) j = j := by
  ext; change ((Finset.univ : Finset (Fin n)).filter (· < j)).card = j.1
  have : ((Finset.univ : Finset (Fin n)).filter (· < j)) = Finset.Iio j := by ext x; simp
  rw [this, Fin.card_Iio]

/-- Section 3 (line 237): for `w ∈ H_{n,n}`, `thirdPredecessors w = Finset.univ`. -/
@[simp] theorem IsHWord.thirdPredecessors_self {n : ℕ} {w : List (Fin n)}
    (hw : IsHWord n n w) : thirdPredecessors w = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp [hw.card_thirdPredecessors])

/-- Section 3 (line 237): in `w ∈ H_{n,n}`, the third occurrence of `j` follows its second. -/
theorem IsHWord.exists_adjacent_second_third_of_self {n : ℕ} {w : List (Fin n)}
    (hw : IsHWord n n w) (j : Fin n) :
    ∃ p s : List (Fin n), w = p ++ [j, j] ++ s ∧ (p ++ [j]).count j = 2 := by
  have hj : j ∈ thirdPredecessors w := by rw [hw.thirdPredecessors_self]; exact Finset.mem_univ j
  obtain ⟨p, x, hp, hx3⟩ := mem_thirdPredecessors.mp hj
  have hxj : x = j := by
    have := hw.thirdLetterOf_thirdPredecessors_eq hp hx3
    rw [hw.thirdPredecessors_self, thirdLetterOf_univ] at this; exact this.symm
  subst x; have hpj2 : (p ++ [j]).count j = 2 := hw.2 p j j hp hx3
  obtain ⟨s, hs⟩ := hp; exact ⟨p, s, hs.symm, hpj2⟩

/-- Section 3 (line 237): for `w : HWord n n`, the third occurrence of `j` follows its second. -/
theorem HWord.exists_adjacent_second_third {n : ℕ} (w : HWord n n) (j : Fin n) :
    ∃ p s : List (Fin n), w.1 = p ++ [j, j] ++ s ∧ (p ++ [j]).count j = 2 :=
  w.2.exists_adjacent_second_third_of_self j

end Papers.arxiv_2110_03842
