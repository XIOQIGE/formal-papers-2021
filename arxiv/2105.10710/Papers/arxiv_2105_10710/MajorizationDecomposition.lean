module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_10710.Defs
public import TauCeti.Analysis.Convex.Majorization

/-!
# Weak Majorization Bridge and Prefix-Split / Unit-Decrement Decomposition

This file bridges variable-length majorization on `PosSeq` to `TauCeti.IsWeaklyMajorizedBy`
(`Majorizes.toIsWeaklyMajorizedBy`) and establishes the inductive prefix-split and unit-decrement
decomposition (`MajorizationStep`, `majorizationStep_of_ne`) for non-increasing majorization from
Section 2 (`Project.tex`, lines 122–148) of Addea Gupta, *Diophantus Equations and Partially
Ordered Sets* (`arXiv:2105.10710`).
-/

public section

open scoped Nat

namespace Papers.arxiv_2105_10710

private theorem sum_take_add_sum_drop (l : List ℕ+) (i : ℕ) :
    (PosSeq.ofList (l.take i)).sum + (PosSeq.ofList (l.drop i)).sum = (PosSeq.ofList l).sum := by
  rw [← PosSeq.sum_append, List.take_append_drop]

private theorem prefixSum_zeroPad {n : ℕ} (l : List ℕ+) (k : ℕ) (hk : k ≤ n) :
    TauCeti.prefixSum k
      (fun j : Fin n ↦ if h : (j : ℕ) < l.length then ((l[(j : ℕ)]'h : ℕ+) : ℝ) else 0) =
      (((PosSeq.ofList (l.take k)).sum : ℕ) : ℝ) := by
  induction k with
  | zero => simp [TauCeti.prefixSum_zero]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    rw [TauCeti.prefixSum_succ hkn, ih hkn.le]
    by_cases hkl : k < l.length
    · simp only [hkl, ↓reduceDIte]
      have htake : l.take (k + 1) = l.take k ++ [l[k]'hkl] := (List.take_concat_get' l k hkl).symm
      rw [htake, PosSeq.sum_append, PosSeq.sum_cons, PosSeq.sum_nil, add_zero, Nat.cast_add]
    · simp only [hkl, ↓reduceDIte, add_zero]
      have htake : l.take (k + 1) = l.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake]

/-- Bridge connecting `Majorizes a b` (`b` majorized by `a`) on non-increasing positive-integer
sequences to `TauCeti.IsWeaklyMajorizedBy` on zero-padded `Fin b.length → ℝ` vectors. -/
theorem Majorizes.toIsWeaklyMajorizedBy {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    TauCeti.IsWeaklyMajorizedBy
      (fun j : Fin b.length ↦ ((b.toList[(j : ℕ)]'(b.length_def ▸ j.2) : ℕ+) : ℝ))
      (fun j : Fin b.length ↦
        if h : (j : ℕ) < a.length then
          ((a.toList[(j : ℕ)]'(a.length_def ▸ h) : ℕ+) : ℝ)
        else 0) := by
  rw [PosSeq.isNonIncreasing_def] at ha hb
  rw [majorizes_def] at hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact Nat.cast_le.mpr
        (List.pairwise_iff_getElem.mp hb i j (b.length_def ▸ i.2) (b.length_def ▸ j.2) hlt)
  · intro i j hij
    dsimp only
    split_ifs with hj hi
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact Nat.cast_le.mpr
          (List.pairwise_iff_getElem.mp ha i j (a.length_def ▸ hi) (a.length_def ▸ hj) hlt)
    · exfalso; exact hi (lt_of_le_of_lt hij hj)
    · positivity
    · exact le_rfl
  · intro i
    positivity
  · intro i
    dsimp only
    split_ifs <;> positivity
  · intro k
    have hb_eq :
        (fun j : Fin b.length ↦ ((b.toList[(j : ℕ)]'(b.length_def ▸ j.2) : ℕ+) : ℝ)) =
          (fun j : Fin b.length ↦
            if h : (j : ℕ) < b.toList.length then ((b.toList[(j : ℕ)]'h : ℕ+) : ℝ) else 0) := by
      ext j
      have hj : (j : ℕ) < b.toList.length := b.length_def ▸ j.2
      simp [hj]
    have ha_eq :
        (fun j : Fin b.length ↦
          if h : (j : ℕ) < a.length then
            ((a.toList[(j : ℕ)]'(a.length_def ▸ h) : ℕ+) : ℝ)
          else 0) =
          (fun j : Fin b.length ↦
            if h : (j : ℕ) < a.toList.length then ((a.toList[(j : ℕ)]'h : ℕ+) : ℝ) else 0) := by
      ext j
      simp only [a.length_def]
    rw [hb_eq, ha_eq]
    by_cases hkb : k ≤ b.length
    · rw [prefixSum_zeroPad b.toList k hkb, prefixSum_zeroPad a.toList k hkb]
      by_cases hka : k ≤ a.length
      · have hpre := hab.2.1 k hka
        rw [PosSeq.take_def, PosSeq.take_def] at hpre
        exact Nat.cast_le.mpr hpre
      · have htake_a : PosSeq.ofList (a.toList.take k) = a := by
          ext1
          simp only [PosSeq.length_def] at hka
          exact List.take_of_length_le (by omega)
        rw [htake_a]
        have htake_b : (PosSeq.ofList (b.toList.take k)).sum ≤ b.sum := by
          have hsp := sum_take_add_sum_drop b.toList k
          change (PosSeq.ofList (b.toList.take k)).sum + (PosSeq.ofList (b.toList.drop k)).sum =
            b.sum at hsp
          omega
        exact Nat.cast_le.mpr (htake_b.trans hab.2.2)
    · have hlt : b.length ≤ k := by omega
      rw [TauCeti.prefixSum_of_le hlt, TauCeti.prefixSum_of_le hlt,
        ← TauCeti.prefixSum_of_le (le_refl b.length), ← TauCeti.prefixSum_of_le (le_refl b.length),
        prefixSum_zeroPad b.toList b.length le_rfl, prefixSum_zeroPad a.toList b.length le_rfl]
      have htake_a : PosSeq.ofList (a.toList.take b.length) = a := by
        ext1
        have hlen := hab.1
        rw [PosSeq.length_def] at hlen
        exact List.take_of_length_le hlen
      have htake_b : PosSeq.ofList (b.toList.take b.length) = b := by
        ext1
        exact List.take_of_length_le (PosSeq.length_def b).symm.le
      rw [htake_a, htake_b]
      exact Nat.cast_le.mpr hab.2.2

/-! ### Prefix-Split and Unit-Decrement Decomposition for Non-Increasing Majorization -/

section Decomposition

private theorem majorizes_take_of_prefix_sum_eq {a b : PosSeq} (hab : Majorizes a b)
    {i : ℕ} (hi : i ≤ a.length) (heq : (a.take i).sum = (b.take i).sum) :
    Majorizes (a.take i) (b.take i) := by
  rw [majorizes_def] at hab ⊢
  have hib : i ≤ b.length := hi.trans hab.1
  refine ⟨?_, fun j hj ↦ ?_, le_of_eq heq.symm⟩
  · simp only [PosSeq.take_def, PosSeq.length_ofList, List.length_take]
    simp only [PosSeq.length_def] at hi hib
    omega
  · have hj_le_i : j ≤ i := by
      simp only [PosSeq.take_def, PosSeq.length_ofList, List.length_take] at hj
      omega
    rw [PosSeq.take_def, PosSeq.take_def, PosSeq.take_ofList, PosSeq.take_ofList,
      List.take_take, List.take_take, Nat.min_eq_left hj_le_i]
    have hpre := hab.2.1 j (hj_le_i.trans hi)
    rwa [PosSeq.take_def, PosSeq.take_def] at hpre

private theorem majorizes_drop_of_prefix_sum_eq {a b : PosSeq} (hab : Majorizes a b)
    {i : ℕ} (hi : i ≤ a.length) (heq : (a.take i).sum = (b.take i).sum) :
    Majorizes (a.drop i) (b.drop i) := by
  rw [majorizes_def] at hab ⊢
  have hib : i ≤ b.length := hi.trans hab.1
  have hlen : a.length ≤ b.length := hab.1
  refine ⟨?_, fun j hj ↦ ?_, ?_⟩
  · simp only [PosSeq.drop_def, PosSeq.length_ofList, List.length_drop]
    simp only [PosSeq.length_def] at hi hib hlen
    omega
  · simp only [PosSeq.drop_def, PosSeq.length_ofList, List.length_drop] at hj
    have hij : i + j ≤ a.length := by
      simp only [PosSeq.length_def] at hi ⊢
      omega
    have ha_split := sum_take_add_sum_drop (a.toList.take (i + j)) i
    have hb_split := sum_take_add_sum_drop (b.toList.take (i + j)) i
    rw [List.take_take, Nat.min_eq_left (by omega : i ≤ i + j), List.drop_take,
      Nat.add_sub_cancel_left] at ha_split hb_split
    have hpre := hab.2.1 (i + j) hij
    rw [PosSeq.take_def, PosSeq.take_def] at hpre
    rw [PosSeq.take_def, PosSeq.take_def] at heq
    rw [PosSeq.drop_def, PosSeq.drop_def, PosSeq.take_ofList, PosSeq.take_ofList]
    omega
  · have ha_split := sum_take_add_sum_drop a.toList i
    have hb_split := sum_take_add_sum_drop b.toList i
    have htot := hab.2.2
    rw [PosSeq.take_def, PosSeq.take_def] at heq
    rw [PosSeq.drop_def, PosSeq.drop_def]
    change (PosSeq.ofList b.toList).sum ≤ (PosSeq.ofList a.toList).sum at htot
    omega

private theorem splitLastMax :
    ∀ {l : List ℕ+} {x : ℕ+}, l.Pairwise (· ≥ ·) → l = x :: l.tail →
      ∃ p₁ p₂ : List ℕ+,
        l = p₁ ++ x :: p₂ ∧
        (∀ u ∈ p₁, u = x) ∧
        (∀ v ∈ p₂, v < x)
  | [], _, _, h => by simp at h
  | y :: [], x, _, h => by
    simp only [List.tail_cons, List.cons.injEq, and_true] at h
    subst h
    exact ⟨[], [], rfl, by simp, by simp⟩
  | y :: z :: zs, x, hp, h => by
    simp only [List.tail_cons, List.cons.injEq] at h
    obtain ⟨hyx, -⟩ := h
    subst hyx
    by_cases hxz : y = z
    · subst hxz
      obtain ⟨p₁, p₂, heq, hp₁, hp₂⟩ :=
        splitLastMax (l := y :: zs) (x := y) (List.Pairwise.of_cons hp) rfl
      refine ⟨y :: p₁, p₂, by simpa using heq, ?_, hp₂⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · rfl
      · exact hp₁ u hu'
    · have hge : y ≥ z := (List.pairwise_cons.mp hp).1 z (List.mem_cons_self ..)
      have hgt : z < y := lt_of_le_of_ne hge (Ne.symm hxz)
      refine ⟨[], z :: zs, rfl, by simp, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hgt
      · exact lt_of_le_of_lt ((List.pairwise_cons.mp (List.Pairwise.of_cons hp)).1 v hv') hgt

private theorem pairwise_replace_lastMax {p₁ p₂ : List ℕ+} {x : ℕ+}
    (hp : (p₁ ++ x :: p₂).Pairwise (· ≥ ·))
    (hp₁ : ∀ u ∈ p₁, u = x) (hp₂ : ∀ v ∈ p₂, v < x) (hx : 2 ≤ (x : ℕ)) :
    (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂).Pairwise (· ≥ ·) := by
  let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
  have hxx' : x ≥ x' := by change (x : ℕ) - 1 ≤ (x : ℕ); omega
  rw [List.pairwise_append] at hp ⊢
  refine ⟨hp.1, ?_, ?_⟩
  · change (x' :: p₂).Pairwise (· ≥ ·)
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun v hv ↦ ?_, hp.2.1.2⟩
    have hvlt : (v : ℕ) < (x : ℕ) := hp₂ v hv
    change (v : ℕ) ≤ (x : ℕ) - 1
    omega
  · intro u hu w hw
    have hu_eq : u = x := hp₁ u hu
    rw [hu_eq] at hu ⊢
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hxx'
    · exact hp.2.2 x hu w (List.mem_cons_of_mem x hw')

private theorem pairwise_dropLast {l : List ℕ+} (hp : l.Pairwise (· ≥ ·)) :
    l.dropLast.Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys)]
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz ↦ hp.1 z (List.dropLast_subset (y :: ys) hz), ih hp.2⟩

private theorem pairwise_replace_last {l : List ℕ+} {y y' : ℕ+}
    (hp : (l ++ [y]).Pairwise (· ≥ ·)) (hy : y' ≤ y) :
    (l ++ [y']).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append] at hp ⊢
  refine ⟨hp.1, by simp, fun u hu w hw ↦ ?_⟩
  simp only [List.mem_singleton] at hw
  subst hw
  exact hy.trans (hp.2.2 u hu y (List.mem_singleton.mpr rfl))

private theorem take_replace_lastMax_sum (p₁ p₂ : List ℕ+) (x x' : ℕ+)
    (hx : (x' : ℕ) + 1 = (x : ℕ)) (i : ℕ) :
    (PosSeq.ofList ((p₁ ++ x' :: p₂).take i)).sum =
      if i ≤ p₁.length then (PosSeq.ofList ((p₁ ++ x :: p₂).take i)).sum
      else (PosSeq.ofList ((p₁ ++ x :: p₂).take i)).sum - 1 := by
  split_ifs with hi
  · rw [List.take_append_of_le_length hi, List.take_append_of_le_length hi]
  · have hgt : p₁.length < i := by omega
    rw [List.take_append, List.take_append]
    have htake1 : p₁.take i = p₁ := List.take_of_length_le (by omega)
    rw [htake1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i - p₁.length by omega)
    rw [hm, add_comm 1 m, List.take_succ_cons, List.take_succ_cons,
      PosSeq.sum_append, PosSeq.sum_append, PosSeq.sum_cons, PosSeq.sum_cons]
    omega

private theorem take_replace_last_sum (l : List ℕ+) (y y' : ℕ+)
    (hy : (y' : ℕ) + 1 = (y : ℕ)) (i : ℕ) :
    (PosSeq.ofList ((l ++ [y']).take i)).sum =
      if i ≤ l.length then (PosSeq.ofList ((l ++ [y]).take i)).sum
      else (PosSeq.ofList ((l ++ [y]).take i)).sum - 1 := by
  simpa using take_replace_lastMax_sum l [] y y' hy i

private theorem take_dropLast_sum (l : List ℕ+) (y : ℕ+) (i : ℕ) (hi : i ≤ l.length) :
    (PosSeq.ofList (l.take i)).sum = (PosSeq.ofList ((l ++ [y]).take i)).sum := by
  rw [List.take_append_of_le_length hi]

/-- Inductive case-analysis step for non-increasing majorization `a ≻ b` with `a ≠ b`:
either `a` and `b` split at an interior prefix sum equality (`1 ≤ i < a.length`), or every
interior prefix sum is strictly greater (`(b.take i).sum < (a.take i).sum`) and decrementing the
last occurrence of `a`'s maximum preserves majorization. -/
@[nolint defsWithUnderscore]
abbrev MajorizationStep (a b : PosSeq) : Prop :=
  (∃ (a₁ a₂ b₁ b₂ : PosSeq),
    a = PosSeq.ofList (a₁.toList ++ a₂.toList) ∧
    b = PosSeq.ofList (b₁.toList ++ b₂.toList) ∧
    a₁.IsNonIncreasing ∧ a₂.IsNonIncreasing ∧
    b₁.IsNonIncreasing ∧ b₂.IsNonIncreasing ∧
    Majorizes a₁ b₁ ∧ Majorizes a₂ b₂ ∧
    a₁.sum + b₁.sum < a.sum + b.sum ∧
    a₂.sum + b₂.sum < a.sum + b.sum ∧
    (a₁ ≠ b₁ ∨ a₂ ≠ b₂)) ∨
  (∃ (p₁ p₂ b' : List ℕ+) (x y : ℕ+),
    ∃ (hx : 2 ≤ (x : ℕ)) (hy : 2 ≤ (y : ℕ)),
    (y : ℕ) < (x : ℕ) ∧
    a = PosSeq.ofList (p₁ ++ x :: p₂) ∧
    b = PosSeq.ofList (b' ++ [y]) ∧
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).IsNonIncreasing ∧
    (PosSeq.ofList (b' ++ [⟨(y : ℕ) - 1, by omega⟩])).IsNonIncreasing ∧
    Majorizes (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂))
      (PosSeq.ofList (b' ++ [⟨(y : ℕ) - 1, by omega⟩]))) ∨
  (∃ (p₁ p₂ b' : List ℕ+) (x : ℕ+),
    ∃ (hx : 2 ≤ (x : ℕ)),
    a = PosSeq.ofList (p₁ ++ x :: p₂) ∧
    b = PosSeq.ofList (b' ++ [1]) ∧
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).IsNonIncreasing ∧
    (PosSeq.ofList b').IsNonIncreasing ∧
    Majorizes (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂))
      (PosSeq.ofList b')) ∨
  (∃ (p₁ p₂ : List ℕ+) (x : ℕ+),
    ∃ (hx : 2 ≤ (x : ℕ)),
    a = PosSeq.ofList (p₁ ++ x :: p₂) ∧
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).IsNonIncreasing ∧
    Majorizes (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)) b)

private theorem sum_replace_lastMax (p₁ p₂ : List ℕ+) (x : ℕ+) (hx : 2 ≤ (x : ℕ)) :
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).sum + 1 =
      (PosSeq.ofList (p₁ ++ x :: p₂)).sum := by
  let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
  change (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = (PosSeq.ofList (p₁ ++ x :: p₂)).sum
  simp only [PosSeq.sum_append, PosSeq.sum_cons]
  have hx' : (x' : ℕ) = (x : ℕ) - 1 := rfl
  omega

private theorem sum_replace_last (l : List ℕ+) (y : ℕ+) (hy : 2 ≤ (y : ℕ)) :
    (PosSeq.ofList (l ++ [⟨(y : ℕ) - 1, by omega⟩])).sum + 1 =
      (PosSeq.ofList (l ++ [y])).sum := by
  simpa using sum_replace_lastMax l [] y hy

theorem majorizationStep_of_ne {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) (hne : a ≠ b) :
    MajorizationStep a b := by
  have hab_def := (majorizes_def a b).mp hab
  by_cases hsplit : ∃ i, 1 ≤ i ∧ i < a.length ∧ (a.take i).sum = (b.take i).sum
  · obtain ⟨i, hi1, hia, heq⟩ := hsplit
    refine Or.inl ⟨a.take i, a.drop i, b.take i, b.drop i, ?_, ?_,
      ha.take i, ha.drop i, hb.take i, hb.drop i,
      majorizes_take_of_prefix_sum_eq hab hia.le heq,
      majorizes_drop_of_prefix_sum_eq hab hia.le heq, ?_, ?_, ?_⟩
    · ext1; rw [PosSeq.take_def, PosSeq.drop_def]; exact (List.take_append_drop i a.toList).symm
    · ext1; rw [PosSeq.take_def, PosSeq.drop_def]; exact (List.take_append_drop i b.toList).symm
    · have ha_sp : (a.take i).sum + (a.drop i).sum = a.sum := by
        rw [PosSeq.take_def, PosSeq.drop_def]; exact sum_take_add_sum_drop a.toList i
      have hb_sp : (b.take i).sum + (b.drop i).sum = b.sum := by
        rw [PosSeq.take_def, PosSeq.drop_def]; exact sum_take_add_sum_drop b.toList i
      have ha_drop_pos : 1 ≤ (a.drop i).sum := by
        have h1 : (a.drop i).length ≤ (a.drop i).sum := (a.drop i).sum_ge_length
        have h2 : (a.drop i).length = a.length - i := by
          rw [PosSeq.drop_def, PosSeq.length_ofList, PosSeq.length_def, List.length_drop]
        omega
      have hb_drop_pos : 1 ≤ (b.drop i).sum := by
        have hlen := hab_def.1
        have h1 : (b.drop i).length ≤ (b.drop i).sum := (b.drop i).sum_ge_length
        have h2 : (b.drop i).length = b.length - i := by
          rw [PosSeq.drop_def, PosSeq.length_ofList, PosSeq.length_def, List.length_drop]
        omega
      omega
    · have ha_sp : (a.take i).sum + (a.drop i).sum = a.sum := by
        rw [PosSeq.take_def, PosSeq.drop_def]; exact sum_take_add_sum_drop a.toList i
      have hb_sp : (b.take i).sum + (b.drop i).sum = b.sum := by
        rw [PosSeq.take_def, PosSeq.drop_def]; exact sum_take_add_sum_drop b.toList i
      have ha_take_pos : 1 ≤ (a.take i).sum := by
        have h1 : (a.take i).length ≤ (a.take i).sum := (a.take i).sum_ge_length
        have h2 : (a.take i).length = min i a.length := by
          rw [PosSeq.take_def, PosSeq.length_ofList, PosSeq.length_def, List.length_take]
        omega
      have hb_take_pos : 1 ≤ (b.take i).sum := by
        have hlen := hab_def.1
        have h1 : (b.take i).length ≤ (b.take i).sum := (b.take i).sum_ge_length
        have h2 : (b.take i).length = min i b.length := by
          rw [PosSeq.take_def, PosSeq.length_ofList, PosSeq.length_def, List.length_take]
        omega
      omega
    · by_contra hall
      push Not at hall
      apply hne
      ext1
      rw [← List.take_append_drop i a.toList, ← List.take_append_drop i b.toList]
      have h1 : a.toList.take i = b.toList.take i := by
        have := congrArg PosSeq.toList hall.1
        rwa [PosSeq.take_def, PosSeq.take_def] at this
      have h2 : a.toList.drop i = b.toList.drop i := by
        have := congrArg PosSeq.toList hall.2
        rwa [PosSeq.drop_def, PosSeq.drop_def] at this
      rw [h1, h2]
  · push Not at hsplit
    have hstrict : ∀ i, 1 ≤ i → i < a.length → (b.take i).sum < (a.take i).sum := by
      intro i hi1 hia
      exact lt_of_le_of_ne (hab_def.2.1 i hia.le) (Ne.symm (hsplit i hi1 hia))
    have ha1 : 1 ≤ a.length := hab.one_le_length_of_ne hne
    have hb1 : 1 ≤ b.length := ha1.trans hab_def.1
    cases hla : a.toList with
    | nil => simp [PosSeq.length_def, hla] at ha1
    | cons x₀ xs =>
      have ha_eq_cons : a = PosSeq.ofList (x₀ :: xs) := by ext1; exact hla
      obtain ⟨p₁, p₂, hla_sp, hp₁, hp₂⟩ :=
        splitLastMax (l := x₀ :: xs) (x := x₀) (hla ▸ (PosSeq.isNonIncreasing_def a).mp ha) rfl
      have ha_sp : a = PosSeq.ofList (p₁ ++ x₀ :: p₂) := ha_eq_cons.trans (by rw [hla_sp])
      have hb_ne_nil : b.toList ≠ [] := by
        intro hnil; simp [PosSeq.length_def, hnil] at hb1
      have hb_len_pos : 0 < b.toList.length := List.length_pos_of_ne_nil hb_ne_nil
      have hb_eq_dl : b.toList = b.toList.dropLast ++ [b.toList.getLast hb_ne_nil] :=
        (List.dropLast_append_getLast hb_ne_nil).symm
      set b' := b.toList.dropLast
      set y := b.toList.getLast hb_ne_nil
      have hb_sp : b = PosSeq.ofList (b' ++ [y]) := by ext1; exact hb_eq_dl
      have hy_le_head : (y : ℕ) ≤ (b.toList[0]'hb_len_pos : ℕ) := by
        have hmem : y ∈ b.toList := List.getLast_mem hb_ne_nil
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        rw [← hidx_eq]
        rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp ((PosSeq.isNonIncreasing_def b).mp hb)
            0 idx hb_len_pos hidx hidx_pos
      have hy_lt_x₀ : (y : ℕ) < (x₀ : ℕ) := by
        by_cases hlen_a : a.length = 1
        · by_cases hlen_b : b.length = 1
          · have hxs_nil : xs = [] := by
              simp only [PosSeq.length_def, hla, List.length_cons] at hlen_a
              exact List.eq_nil_of_length_eq_zero (by omega)
            obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℕ+, b.toList = [y₀] := by
              rcases hbl : b.toList with _ | ⟨u, us⟩
              · simp [hbl] at hb_ne_nil
              · simp only [PosSeq.length_def, hbl, List.length_cons] at hlen_b
                have hus : us = [] := List.eq_nil_of_length_eq_zero (by omega)
                exact ⟨u, by rw [hus]⟩
            have hy_eq : y = y₀ := by
              have : [y] = [y₀] := by
                have := hb_eq_dl.symm.trans hy₀
                have hb'0 : b' = [] := by
                  have : b'.length + 1 = 1 := by
                    simpa [b'] using congrArg List.length this
                  exact List.eq_nil_of_length_eq_zero (by omega)
                simpa [b', hb'0] using this
              exact (List.singleton_inj.mp this)
            have hsum_ge : (y₀ : ℕ) ≤ (x₀ : ℕ) := by
              have h := hab_def.2.2
              rw [PosSeq.sum_def, PosSeq.sum_def, hla, hxs_nil, hy₀] at h
              simpa using h
            have hne_xy : x₀ ≠ y₀ := by
              intro hxy; apply hne; ext1; rw [hla, hxs_nil, hy₀, hxy]
            have : (x₀ : ℕ) ≠ (y₀ : ℕ) := fun h ↦ hne_xy (PNat.eq h)
            subst hy_eq
            omega
          · have hb2 : 2 ≤ b.length := by omega
            have hsum_ge := hab_def.2.2
            have ha_sum_eq : a.sum = (x₀ : ℕ) := by
              have hxs_nil : xs = [] := by
                simp only [PosSeq.length_def, hla, List.length_cons] at hlen_a
                exact List.eq_nil_of_length_eq_zero (by omega)
              rw [PosSeq.sum_def, hla, hxs_nil]
              simp
            rcases hbl : b.toList with _ | ⟨u, us⟩
            · simp [hbl] at hb_ne_nil
            · rcases us with _ | ⟨v, vs⟩
              · simp [PosSeq.length_def, hbl] at hb2
              · have hb_sum_ge : (u : ℕ) + (v : ℕ) ≤ b.sum := by
                  simp only [PosSeq.sum_def, hbl, List.map_cons, List.sum_cons]
                  omega
                have hu_eq : b.toList[0]'hb_len_pos = u := by simp [hbl]
                rw [hu_eq] at hy_le_head
                have hv_pos : 1 ≤ (v : ℕ) := v.pos
                omega
        · have ha2 : 2 ≤ a.length := by omega
          have h1 := hstrict 1 le_rfl ha2
          rcases hbl : b.toList with _ | ⟨u, us⟩
          · simp [hbl] at hb_ne_nil
          · have hu_eq : b.toList[0]'hb_len_pos = u := by simp [hbl]
            rw [hu_eq] at hy_le_head
            rw [PosSeq.take_def, PosSeq.take_def, PosSeq.sum_ofList, PosSeq.sum_ofList,
              hla, hbl] at h1
            simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero] at h1
            omega
      have hx₀ : 2 ≤ (x₀ : ℕ) := by
        have hy_pos : 1 ≤ (y : ℕ) := y.pos
        omega
      let x' : ℕ+ := ⟨(x₀ : ℕ) - 1, by omega⟩
      have ha'_ni : (PosSeq.ofList (p₁ ++ x' :: p₂)).IsNonIncreasing :=
        (PosSeq.isNonIncreasing_ofList _).mpr
          (pairwise_replace_lastMax
            (hla_sp ▸ hla ▸ (PosSeq.isNonIncreasing_def a).mp ha) hp₁ hp₂ hx₀)
      have ha_sum_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_sp]; exact sum_replace_lastMax p₁ p₂ x₀ hx₀
      have halen_eq : (PosSeq.ofList (p₁ ++ x' :: p₂)).length = a.length := by
        simp [PosSeq.length_def, ha_sp]
      by_cases hy1 : (y : ℕ) = 1
      · have hy_one : y = 1 := PNat.eq hy1
        have hb_sp1 : b = PosSeq.ofList (b' ++ [1]) := by rw [hb_sp, hy_one]
        have hblen_eq : (PosSeq.ofList b').length + 1 = b.length := by
          simp [PosSeq.length_def, hb_sp1]
        have hbsum_dec : (PosSeq.ofList b').sum + 1 = b.sum := by
          rw [hb_sp1, PosSeq.sum_append]; simp
        by_cases hlt_len : a.length < b.length
        · refine Or.inr (Or.inr (Or.inl ⟨p₁, p₂, b', x₀, hx₀, ha_sp, hb_sp1, ha'_ni,
            ((PosSeq.isNonIncreasing_ofList _).mpr
              (pairwise_dropLast ((PosSeq.isNonIncreasing_def b).mp hb))), ?_⟩))
          have hsum_le := hab_def.2.2
          change Majorizes (PosSeq.ofList (p₁ ++ x' :: p₂)) (PosSeq.ofList b')
          rw [majorizes_def]
          refine ⟨by omega, fun i hi ↦ ?_, by omega⟩
          have hib' : i ≤ b'.length := by
            have h1 : (PosSeq.ofList b').length = b'.length := PosSeq.length_ofList b'
            omega
          have h1 := take_replace_lastMax_sum p₁ p₂ x₀ x' (by simp [x']; omega) i
          have h2 := take_dropLast_sum b' 1 i hib'
          have hpre := hab_def.2.1 i (by omega)
          rw [ha_sp, hb_sp1] at hpre
          simp only [PosSeq.take_ofList] at hpre ⊢
          rw [h1, h2]
          split_ifs with hip₁
          · exact hpre
          · by_cases hi_lt : i < a.length
            · have hi_pos : 1 ≤ i := by omega
              have hst := hstrict i hi_pos hi_lt
              rw [ha_sp, hb_sp1] at hst
              simp only [PosSeq.take_ofList] at hst
              omega
            · have hi_eq : i = a.length := le_antisymm (by omega) (by omega)
              have htake_list : (p₁ ++ x₀ :: p₂).take i = p₁ ++ x₀ :: p₂ := by
                apply List.take_of_length_le
                have hlen_a : (p₁ ++ x₀ :: p₂).length = a.length := by
                  simp [PosSeq.length_def, ha_sp]
                omega
              rw [htake_list]
              have htake_a_all : (PosSeq.ofList (p₁ ++ x₀ :: p₂)).sum = a.sum := by rw [← ha_sp]
              have htake_b'_le : (PosSeq.ofList (b'.take i)).sum ≤ (PosSeq.ofList b').sum := by
                have hsp := sum_take_add_sum_drop b' i
                omega
              omega
        · have heq_len : a.length = b.length := le_antisymm hab_def.1 (by omega)
          have ha_sum_gt : b.sum < a.sum := by
            by_contra hle_sum
            have heq_sum : a.sum = b.sum := le_antisymm (by omega) hab_def.2.2
            rcases Nat.eq_zero_or_pos b'.length with hb'0 | hb'pos
            · have hb'nil : b' = [] := List.eq_nil_of_length_eq_zero hb'0
              have hblen1 : b.length = 1 := by simp [PosSeq.length_def, hb_sp1, hb'nil]
              have halen1 : a.length = 1 := heq_len.trans hblen1
              have hxs_nil : xs = [] := by
                simp only [PosSeq.length_def, hla, List.length_cons] at halen1
                exact List.eq_nil_of_length_eq_zero (by omega)
              have hasum_eq : a.sum = (x₀ : ℕ) := by
                rw [PosSeq.sum_def, hla, hxs_nil]; simp
              have hbsum_eq : b.sum = 1 := by
                rw [PosSeq.sum_def, hb_sp1, hb'nil]; simp
              omega
            · have hi_lt : b'.length < a.length := by
                have h1 : (PosSeq.ofList b').length = b'.length := PosSeq.length_ofList b'
                omega
              have hst := hstrict b'.length hb'pos hi_lt
              have ha_drop_pos : 1 ≤ (a.drop b'.length).sum := by
                have h1 : (a.drop b'.length).length ≤ (a.drop b'.length).sum :=
                  (a.drop b'.length).sum_ge_length
                have h2 : (a.drop b'.length).length = a.length - b'.length := by
                  rw [PosSeq.drop_def, PosSeq.length_ofList, PosSeq.length_def, List.length_drop]
                omega
              have ha_sp_sum := sum_take_add_sum_drop a.toList b'.length
              have hb_take_eq : (b.take b'.length).sum = (PosSeq.ofList b').sum := by
                rw [hb_sp1, PosSeq.take_ofList, List.take_append_of_le_length le_rfl,
                  List.take_length]
              rw [← PosSeq.take_def, ← PosSeq.drop_def] at ha_sp_sum
              change (a.take b'.length).sum + (a.drop b'.length).sum = a.sum at ha_sp_sum
              omega
          refine Or.inr (Or.inr (Or.inr ⟨p₁, p₂, x₀, hx₀, ha_sp, ha'_ni, ?_⟩))
          have hlen_le := hab_def.1
          change Majorizes (PosSeq.ofList (p₁ ++ x' :: p₂)) b
          rw [majorizes_def]
          refine ⟨by omega, fun i hi ↦ ?_, by omega⟩
          have h1 := take_replace_lastMax_sum p₁ p₂ x₀ x' (by simp [x']; omega) i
          have hpre := hab_def.2.1 i (by omega)
          rw [ha_sp] at hpre
          simp only [PosSeq.take_ofList] at hpre ⊢
          rw [h1]
          split_ifs with hip₁
          · exact hpre
          · by_cases hi_lt : i < a.length
            · have hi_pos : 1 ≤ i := by omega
              have hst := hstrict i hi_pos hi_lt
              rw [ha_sp] at hst
              simp only [PosSeq.take_ofList] at hst
              omega
            · have hi_eq : i = a.length := le_antisymm (by omega) (by omega)
              have htake_list : (p₁ ++ x₀ :: p₂).take i = p₁ ++ x₀ :: p₂ := by
                apply List.take_of_length_le
                have hlen_a : (p₁ ++ x₀ :: p₂).length = a.length := by
                  simp [PosSeq.length_def, ha_sp]
                omega
              rw [htake_list]
              have htake_a_all : (PosSeq.ofList (p₁ ++ x₀ :: p₂)).sum = a.sum := by rw [← ha_sp]
              have htake_b_le : (b.take i).sum ≤ b.sum := by
                have hsp := sum_take_add_sum_drop b.toList i
                rw [← PosSeq.take_def, ← PosSeq.drop_def] at hsp
                change (b.take i).sum + (b.drop i).sum = b.sum at hsp
                omega
              omega
      · have hy2 : 2 ≤ (y : ℕ) := by have := y.pos; omega
        let y' : ℕ+ := ⟨(y : ℕ) - 1, by omega⟩
        have hb'_ni : (PosSeq.ofList (b' ++ [y'])).IsNonIncreasing :=
          (PosSeq.isNonIncreasing_ofList _).mpr
            (pairwise_replace_last (hb_sp ▸ (PosSeq.isNonIncreasing_def b).mp hb)
              (by change (y : ℕ) - 1 ≤ (y : ℕ); omega))
        have hb_sum_dec : (PosSeq.ofList (b' ++ [y'])).sum + 1 = b.sum := by
          rw [hb_sp]; exact sum_replace_last b' y hy2
        have hblen_eq : (PosSeq.ofList (b' ++ [y'])).length = b.length := by
          simp [PosSeq.length_def, hb_sp]
        refine Or.inr (Or.inl ⟨p₁, p₂, b', x₀, y, hx₀, hy2, hy_lt_x₀, ha_sp, hb_sp, ha'_ni,
          hb'_ni, ?_⟩)
        change Majorizes (PosSeq.ofList (p₁ ++ x' :: p₂)) (PosSeq.ofList (b' ++ [y']))
        rw [majorizes_def]
        refine ⟨by have := hab_def.1; omega, fun i hi ↦ ?_, by have := hab_def.2.2; omega⟩
        have h1 := take_replace_lastMax_sum p₁ p₂ x₀ x' (by simp [x']; omega) i
        have h2 := take_replace_last_sum b' y y' (by simp [y']; omega) i
        have hpre := hab_def.2.1 i (by omega)
        rw [ha_sp, hb_sp] at hpre
        simp only [PosSeq.take_ofList] at hpre ⊢
        rw [h1, h2]
        split_ifs with hip₁ hib' hib''
        · exact hpre
        · omega
        · by_cases hi_lt : i < a.length
          · have hi_pos : 1 ≤ i := by omega
            have hst := hstrict i hi_pos hi_lt
            rw [ha_sp, hb_sp] at hst
            simp only [PosSeq.take_ofList] at hst
            omega
          · have hi_eq : i = a.length := le_antisymm (by omega) (by omega)
            have htake_list : (p₁ ++ x₀ :: p₂).take i = p₁ ++ x₀ :: p₂ := by
              apply List.take_of_length_le
              have hlen_a : (p₁ ++ x₀ :: p₂).length = a.length := by
                simp [PosSeq.length_def, ha_sp]
              omega
            rw [htake_list, List.take_append_of_le_length hib'']
            have htake_a_all : (PosSeq.ofList (p₁ ++ x₀ :: p₂)).sum = a.sum := by rw [← ha_sp]
            have htake_b'_le : (PosSeq.ofList (b'.take i)).sum ≤ (PosSeq.ofList b').sum := by
              have hsp := sum_take_add_sum_drop b' i
              omega
            have hb'_sum_le : (PosSeq.ofList b').sum + 1 ≤ (PosSeq.ofList (b' ++ [y'])).sum := by
              rw [PosSeq.sum_append]
              simp only [PosSeq.sum_cons, PosSeq.sum_nil, add_zero]
              exact Nat.add_le_add_left y'.pos _
            have := hab_def.2.2
            omega
        · omega

end Decomposition

end Papers.arxiv_2105_10710
