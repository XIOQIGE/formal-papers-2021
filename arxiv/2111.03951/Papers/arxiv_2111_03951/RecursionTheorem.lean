module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm
   on $S_{n}$", arXiv:2111.03951, https://arxiv.org/abs/2111.03951. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm on
$S_{n}$", arXiv:2111.03951 (v1), https://arxiv.org/abs/2111.03951. Original paper copyright (c)
2021 Paweł Zawiślak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03951.DistributionNumbers

/-!
# Recursive Decomposition Formulas and Tables (`arXiv:2111.03951`)

This module formalizes Theorem `\ref{thm:Recursion}` (`(i)`–`(vii)`), Table
`\ref{table:DecompositionNumbers}`, and Figure `\ref{fig:graphs}` of Paweł Zawiślak,
*The Lehmer factorial norm on $S_n$* (`arXiv:2111.03951v1`):

1. **Recursive formulas**:
   - `(i)` `totalDecompCount_zero`: $s(0) = 1$;
   - `(ii)` `decompCount_one_zero`, `decompCount_one_of_pos`: $s_0(1) = 1$ and $s_k(1) = 0$ for
     $k > 0$;
   - `(iii)` `decompCount_two_zero`, `decompCount_two_one`, `decompCount_two_of_gt_one`:
     $s_0(2) = 0$, $s_1(2) = 1$, and $s_k(2) = 0$ for $k > 1$;
   - `(iv)` `decompCount_self_two_pow`, `decompCount_sub_one_two_pow`,
     `decompCount_two_pow_of_ne`: closed and recursive formulas for $s_k(2^m)$;
   - `(v)` `decompCount_self_blockVal`, `decompCount_sub_one_blockVal`,
     `decompCount_blockVal_of_ne`: recursive formulas for $s_k(2^m + \dots + 2^l)$;
   - `(vi)` `decompCount_self_blockVal_add`, `decompCount_sub_one_blockVal_add`,
     `decompCount_blockVal_add_of_ne`: recursive formulas for $s_k(2^m + \dots + 2^l + r)$ with
     $0 < r < 2^{l - 1}$;
   - `(vii)` `decompCount_self_two_pow_add`, `decompCount_sub_one_two_pow_add`,
     `decompCount_two_pow_add_of_ne`: recursive formulas for $s_k(2^m + r)$ with
     $0 < r < 2^{m - 1}$.
2. **Concrete tables and plots**:
   - `table_decomposition_numbers`: exact block decomposition lists $S_k(m)$ for $m = 1, \dots, 8$;
   - `figure_graphs_sample`: exact values of $s(m)$ and $d(m) = \sum_{l=1}^m s(l)$ for
     $m = 1, \dots, 16$.

## Main declarations

- `Papers.arxiv_2111_03951.totalDecompCount_zero`,
  `Papers.arxiv_2111_03951.decompCount_one_zero`,
  `Papers.arxiv_2111_03951.decompCount_one_of_pos`,
  `Papers.arxiv_2111_03951.decompCount_two_zero`,
  `Papers.arxiv_2111_03951.decompCount_two_one`,
  `Papers.arxiv_2111_03951.decompCount_two_of_gt_one`: base cases `(i)`–`(iii)`.
- `Papers.arxiv_2111_03951.decompCount_self_two_pow`,
  `Papers.arxiv_2111_03951.decompCount_sub_one_two_pow`,
  `Papers.arxiv_2111_03951.decompCount_two_pow_of_ne`: power-of-two case `(iv)`.
- `Papers.arxiv_2111_03951.decompCount_self_blockVal`,
  `Papers.arxiv_2111_03951.decompCount_sub_one_blockVal`,
  `Papers.arxiv_2111_03951.decompCount_blockVal_of_ne`: contiguous-block case `(v)`.
- `Papers.arxiv_2111_03951.decompCount_self_blockVal_add`,
  `Papers.arxiv_2111_03951.decompCount_sub_one_blockVal_add`,
  `Papers.arxiv_2111_03951.decompCount_blockVal_add_of_ne`: block-plus-tail case `(vi)`.
- `Papers.arxiv_2111_03951.decompCount_self_two_pow_add`,
  `Papers.arxiv_2111_03951.decompCount_sub_one_two_pow_add`,
  `Papers.arxiv_2111_03951.decompCount_two_pow_add_of_ne`: isolated-top-bit case `(vii)`.
- `Papers.arxiv_2111_03951.table_decomposition_numbers`,
  `Papers.arxiv_2111_03951.figure_graphs_sample`: explicit verification of Table 2 and Figure 1.

## Source correspondence

`arXiv:2111.03951v1`:

- `\label{thm:Recursion}` `(i)`–`(vii)`: `Papers.arxiv_2111_03951.totalDecompCount_zero`,
  `Papers.arxiv_2111_03951.decompCount_one_zero`,
  `Papers.arxiv_2111_03951.decompCount_two_one`,
  `Papers.arxiv_2111_03951.decompCount_self_two_pow`,
  `Papers.arxiv_2111_03951.decompCount_self_blockVal`,
  `Papers.arxiv_2111_03951.decompCount_self_blockVal_add`,
  `Papers.arxiv_2111_03951.decompCount_self_two_pow_add`.
- `\label{table:DecompositionNumbers}`: `Papers.arxiv_2111_03951.table_decomposition_numbers`.
- `\label{fig:graphs}`: `Papers.arxiv_2111_03951.figure_graphs_sample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03951

section RecursionTheorem

/-- Theorem `\ref{thm:Recursion}` `(i)`: $s(0) = 1$. -/
theorem totalDecompCount_zero : totalDecompCount 0 = 1 := by
  simp [totalDecompCount_def]

/-- Theorem `\ref{thm:Recursion}` `(ii)` (part 1): $s_0(1) = 1$. -/
theorem decompCount_one_zero : decompCount 0 1 = 1 := by
  rw [decompCount_eq_length]
  decide

/-- Theorem `\ref{thm:Recursion}` `(ii)` (part 2): $s_k(1) = 0$ for all $k > 0$. -/
theorem decompCount_one_of_pos {k : ℕ} (hk : 0 < k) : decompCount k 1 = 0 := by
  apply decompCount_eq_zero_of_gt_log Nat.one_pos
  simpa using hk

/-- Theorem `\ref{thm:Recursion}` `(iii)` (part 1): $s_0(2) = 0$. -/
theorem decompCount_two_zero : decompCount 0 2 = 0 := by
  rw [decompCount_eq_length]
  decide

/-- Theorem `\ref{thm:Recursion}` `(iii)` (part 2): $s_1(2) = 1$. -/
theorem decompCount_two_one : decompCount 1 2 = 1 := by
  rw [decompCount_eq_length]
  decide

/-- Theorem `\ref{thm:Recursion}` `(iii)` (part 3): $s_k(2) = 0$ for all $k > 1$. -/
theorem decompCount_two_of_gt_one {k : ℕ} (hk : 1 < k) : decompCount k 2 = 0 := by
  apply decompCount_eq_zero_of_gt_log (by omega)
  have hlog : Nat.log 2 2 = 1 := by decide
  omega

/-- Common $k = m - 1$ recurrence shared by Theorem `\ref{thm:Recursion}` `(iv)`–`(vii)` for any
$m \ge 1$ and $M \ge 2^m$. -/
theorem decompCount_sub_one_of_two_pow_le {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ^ m ≤ M) :
    decompCount (m - 1) M =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - 1),
        decompCount k (M - blockVal (m - 1, m - 1 - j)) := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [decompCount_rec, hm1]
  have hzero : (∑ l₁ ∈ Finset.range m, if blockVal (m - 1, l₁) = M then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
    have hl₁' : l₁ ≤ m - 1 := by have := Finset.mem_range.mp hl₁; omega
    have hlt : blockVal (m - 1, l₁) < M := by
      have h1 := blockVal_le_two_pow_succ_sub_one hl₁'
      rw [hm1] at h1
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      omega
    rw [ite_eq_right (Nat.ne_of_lt hlt)]
  rw [hzero, zero_add]
  refine Finset.sum_bij (fun l₁ _ ↦ m - 1 - l₁)
    (fun l₁ hl₁ ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hl₁; omega))
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := Finset.mem_range.mp hl₁
      have h2 := Finset.mem_range.mp hl₂
      omega)
    (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun l₁ hl₁ ↦ ?_)
  have hl₁' : l₁ ≤ m - 1 := by have := Finset.mem_range.mp hl₁; omega
  have hlt : blockVal (m - 1, l₁) < M := by
    have h1 := blockVal_le_two_pow_succ_sub_one hl₁'
    rw [hm1] at h1
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  rw [ite_eq_left hlt]
  have heq : m - 1 - (m - 1 - l₁) = l₁ := by omega
  rw [heq]

/-- Theorem `\ref{thm:Recursion}` `(iv)` (part 1): $s_m(2^m) = 1$ for $m \ge 1$. -/
theorem decompCount_self_two_pow {m : ℕ} (_hm : 1 ≤ m) :
    decompCount m (2 ^ m) = 1 := by
  rw [decompCount_rec, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [blockVal_zero, ↓reduceIte, lt_self_iff_false, add_zero]
  have hs1 : (∑ x ∈ Finset.range m, if blockVal (m, x + 1) = 2 ^ m then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : 2 ^ m < blockVal (m, x + 1) := by
      rw [← blockVal_zero m]
      exact blockVal_strictMono (Nat.succ_pos x) (Finset.mem_range.mp hx)
    rw [ite_eq_right (Nat.ne_of_gt hlt)]
  have hs2 : (∑ x ∈ Finset.range m,
      if blockVal (m, x + 1) < 2 ^ m then
        ∑ k' ∈ Finset.range m, decompCount k' (2 ^ m - blockVal (m, x + 1))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hlt : 2 ^ m < blockVal (m, x + 1) := by
      rw [← blockVal_zero m]
      exact blockVal_strictMono (Nat.succ_pos x) (Finset.mem_range.mp hx)
    rw [ite_eq_right (Nat.not_lt_of_gt hlt)]
  rw [hs1, hs2, zero_add, add_zero]

/-- Theorem `\ref{thm:Recursion}` `(iv)` (part 2):
$s_{m-1}(2^m) = \sum_{j=0}^{m-1} \sum_{k=0}^{m-2} s_k(2^m - (2^{m-1} + \dots + 2^j))$
for $m \ge 1$. -/
theorem decompCount_sub_one_two_pow {m : ℕ} (hm : 1 ≤ m) :
    decompCount (m - 1) (2 ^ m) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - 1),
        decompCount k (2 ^ m - blockVal (m - 1, m - 1 - j)) :=
  decompCount_sub_one_of_two_pow_le hm le_rfl

/-- Theorem `\ref{thm:Recursion}` `(iv)` (part 3): $s_k(2^m) = 0$ for $k \ne m, m - 1$
($m \ge 1$). -/
theorem decompCount_two_pow_of_ne {m k : ℕ} (_hm : 1 ≤ m) (hkm : k ≠ m) (hkm1 : k ≠ m - 1) :
    decompCount k (2 ^ m) = 0 := by
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by omega) m
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · apply decompCount_eq_zero_of_lt_log_sub_one (Nat.two_pow_pos m)
    rw [hlog]
    omega
  · exact absurd rfl hkm
  · apply decompCount_eq_zero_of_gt_log (Nat.two_pow_pos m)
    rw [hlog]
    exact hgt

/-- Theorem `\ref{thm:Recursion}` `(v)` (part 1): for $0 \le l \le m - 1$,
$s_m(2^m + \dots + 2^l) = 1 + \sum_{j=l}^{m-1} \sum_{k=0}^{m-1} s_k(2^j + \dots + 2^l)$. -/
theorem decompCount_self_blockVal {m l : ℕ} (_hm : 1 ≤ m) (hl : l < m) :
    decompCount m (blockVal (m, m - l)) =
      1 + ∑ j ∈ Finset.Icc l (m - 1), ∑ k ∈ Finset.range m,
        decompCount k (blockVal (j, j - l)) := by
  set M := blockVal (m, m - l)
  rw [decompCount_rec]
  have hs1 : (∑ l₁ ∈ Finset.range (m + 1), if blockVal (m, l₁) = M then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (m - l)]
    · simp [M]
    · intro l₁ hl₁ hne
      have hl₁' : l₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (Nat.ne_of_lt (blockVal_strictMono hlt (Nat.sub_le m l)))]
      · rw [ite_eq_right (Nat.ne_of_gt (blockVal_strictMono hgt hl₁'))]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hs1]
  congr 1
  have hsplit : Finset.range (m + 1) = Finset.range (m - l) ∪ Finset.Icc (m - l) m := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (m - l)) (Finset.Icc (m - l) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail0 : (∑ l₁ ∈ Finset.Icc (m - l) m,
      if blockVal (m, l₁) < M then
        ∑ k' ∈ Finset.range m, decompCount k' (M - blockVal (m, l₁))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
    rcases Finset.mem_Icc.mp hl₁ with ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · simp [M]
    · rw [ite_eq_right (Nat.not_lt_of_gt (blockVal_strictMono hgt hhi))]
  rw [htail0, add_zero]
  refine Finset.sum_bij (fun l₁ _ ↦ m - 1 - l₁)
    (fun l₁ hl₁ ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hl₁; omega))
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := Finset.mem_range.mp hl₁
      have h2 := Finset.mem_range.mp hl₂
      omega)
    (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun l₁ hl₁ ↦ ?_)
  have hl₁' : l₁ < m - l := Finset.mem_range.mp hl₁
  have hlt : blockVal (m, l₁) < M := blockVal_strictMono hl₁' (Nat.sub_le m l)
  rw [ite_eq_left hlt]
  have hsub : M - blockVal (m, l₁) = blockVal (m - 1 - l₁, (m - 1 - l₁) - l) := by
    have heq : m - 1 - (m - 1 - l₁) = l₁ := by omega
    have hdiff :=
      blockVal_sub_blockVal (l := l) (j := m - 1 - l₁) (m := m) (by omega) (by omega)
    rw [heq] at hdiff
    exact hdiff
  rw [hsub]

/-- Theorem `\ref{thm:Recursion}` `(v)` (part 2): for $0 \le l \le m - 1$,
$s_{m-1}(2^m + \dots + 2^l) =
\sum_{j=0}^{m-1} \sum_{k=0}^{m-2} s_k((2^m + \dots + 2^l) - (2^{m-1} + \dots + 2^j))$. -/
theorem decompCount_sub_one_blockVal {m l : ℕ} (hm : 1 ≤ m) (_hl : l < m) :
    decompCount (m - 1) (blockVal (m, m - l)) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - 1),
        decompCount k (blockVal (m, m - l) - blockVal (m - 1, m - 1 - j)) :=
  decompCount_sub_one_of_two_pow_le hm (two_pow_le_blockVal (Nat.sub_le m l))

/-- Theorem `\ref{thm:Recursion}` `(v)` (part 3): for $0 \le l \le m - 1$ and $k \ne m, m - 1$,
$s_k(2^m + \dots + 2^l) = 0$. -/
theorem decompCount_blockVal_of_ne {m l k : ℕ} (_hm : 1 ≤ m) (_hl : l < m)
    (hkm : k ≠ m) (hkm1 : k ≠ m - 1) :
    decompCount k (blockVal (m, m - l)) = 0 := by
  have hge : 2 ^ m ≤ blockVal (m, m - l) := two_pow_le_blockVal (Nat.sub_le m l)
  have hlt : blockVal (m, m - l) < 2 ^ (m + 1) := by
    have h1 := blockVal_le_two_pow_succ_sub_one (Nat.sub_le m l)
    have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
    omega
  have hpos : blockVal (m, m - l) ≠ 0 := by
    have : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hlog : Nat.log 2 (blockVal (m, m - l)) = m :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hlt))
      (Nat.le_log_of_pow_le (by omega) hge)
  rcases lt_trichotomy k m with hlt_k | rfl | hgt_k
  · apply decompCount_eq_zero_of_lt_log_sub_one (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    omega
  · exact absurd rfl hkm
  · apply decompCount_eq_zero_of_gt_log (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    exact hgt_k

/-- Theorem `\ref{thm:Recursion}` `(vi)` (part 1): for $2 \le l \le m - 1$ and
$0 < r < 2^{l - 1}$ (representing $r = a_{l-2} 2^{l-2} + \dots + a_0 2^0$ with not all $a_i = 0$),
$s_m(2^m + \dots + 2^l + r) =
\sum_{k=0}^{m-1} s_k(r) + \sum_{j=l}^{m-1} \sum_{k=0}^{m-1} s_k(2^j + \dots + 2^l + r)$. -/
theorem decompCount_self_blockVal_add {m l r : ℕ} (hl2 : 2 ≤ l) (hlm : l < m)
    (_hr0 : 0 < r) (hr : r < 2 ^ (l - 1)) :
    decompCount m (blockVal (m, m - l) + r) =
      (∑ k ∈ Finset.range m, decompCount k r) +
      ∑ j ∈ Finset.Icc l (m - 1), ∑ k ∈ Finset.range m,
        decompCount k (blockVal (j, j - l) + r) := by
  set B := blockVal (m, m - l)
  set M := B + r
  have hupper : ∀ l₁ : ℕ, m - l < l₁ → l₁ ≤ m → M < blockVal (m, l₁) := by
    intro l₁ hgt hhi
    have hstep : blockVal (m, m - l + 1) ≤ blockVal (m, l₁) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (blockVal_strictMono hlt' hhi)
    have hval : blockVal (m, m - l + 1) = B + 2 ^ (l - 1) := by
      dsimp only [B]
      have e3 : m - l + 1 ≤ m := by omega
      rw [blockVal_eq_two_pow_sub e3, blockVal_eq_two_pow_sub (Nat.sub_le m l)]
      have e1 : m - (m - l + 1) = l - 1 := by omega
      have e2 : m - (m - l) = l := by omega
      have hpow : 2 ^ l = 2 ^ (l - 1) + 2 ^ (l - 1) := by
        calc 2 ^ l = 2 ^ ((l - 1) + 1) := by congr 1; omega
          _ = 2 ^ (l - 1) + 2 ^ (l - 1) := by rw [pow_succ, Nat.mul_two]
      have hle : 2 ^ l ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [e1, e2]
      omega
    omega
  rw [decompCount_rec]
  have hs1 : (∑ l₁ ∈ Finset.range (m + 1), if blockVal (m, l₁) = M then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
    have hl₁' : l₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
    rcases lt_trichotomy l₁ (m - l) with hlt | rfl | hgt
    · have h1 : blockVal (m, l₁) < M :=
        lt_trans (blockVal_strictMono hlt (Nat.sub_le m l)) (by omega)
      rw [ite_eq_right (Nat.ne_of_lt h1)]
    · rw [ite_eq_right (by dsimp only [M, B]; omega)]
    · rw [ite_eq_right (Nat.ne_of_gt (hupper l₁ hgt hl₁'))]
  rw [hs1, zero_add]
  have hsplit1 : Finset.range (m + 1) = Finset.range (m - l + 1) ∪ Finset.Icc (m - l + 1) m := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.range (m - l + 1)) (Finset.Icc (m - l + 1) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  rw [hsplit1, Finset.sum_union hdisj1]
  have hhigh : (∑ l₁ ∈ Finset.Icc (m - l + 1) m,
      if blockVal (m, l₁) < M then
        ∑ k' ∈ Finset.range m, decompCount k' (M - blockVal (m, l₁))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
    rcases Finset.mem_Icc.mp hl₁ with ⟨hlo, hhi⟩
    rw [ite_eq_right (Nat.not_lt_of_gt (hupper l₁ (by omega) hhi))]
  rw [hhigh, add_zero, Finset.sum_range_succ, add_comm]
  congr 1
  · have hlt_ml : B < M := by omega
    rw [ite_eq_left hlt_ml]
    have hsub : M - B = r := by omega
    rw [hsub]
  · refine Finset.sum_bij (fun l₁ _ ↦ m - 1 - l₁)
      (fun l₁ hl₁ ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hl₁; omega))
      (fun l₁ hl₁ l₂ hl₂ heq ↦ by
        have h1 := Finset.mem_range.mp hl₁
        have h2 := Finset.mem_range.mp hl₂
        omega)
      (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun l₁ hl₁ ↦ ?_)
    have hl₁' : l₁ < m - l := Finset.mem_range.mp hl₁
    have hlt_l₁ : blockVal (m, l₁) < B := blockVal_strictMono hl₁' (Nat.sub_le m l)
    rw [ite_eq_left (by omega : blockVal (m, l₁) < M)]
    have hsubB : B - blockVal (m, l₁) = blockVal (m - 1 - l₁, (m - 1 - l₁) - l) := by
      have heq : m - 1 - (m - 1 - l₁) = l₁ := by omega
      have hdiff :=
        blockVal_sub_blockVal (l := l) (j := m - 1 - l₁) (m := m) (by omega) (by omega)
      rw [heq] at hdiff
      exact hdiff
    have hsubM : M - blockVal (m, l₁) = blockVal (m - 1 - l₁, (m - 1 - l₁) - l) + r := by omega
    rw [hsubM]

/-- Theorem `\ref{thm:Recursion}` `(vi)` (part 2): for $2 \le l \le m - 1$ and $0 < r < 2^{l - 1}$,
$s_{m-1}(2^m + \dots + 2^l + r) =
\sum_{j=0}^{m-1} \sum_{k=0}^{m-2} s_k((2^m + \dots + 2^l + r) - (2^{m-1} + \dots + 2^j))$. -/
theorem decompCount_sub_one_blockVal_add {m l r : ℕ} (_hl2 : 2 ≤ l) (hlm : l < m)
    (_hr0 : 0 < r) (_hr : r < 2 ^ (l - 1)) :
    decompCount (m - 1) (blockVal (m, m - l) + r) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - 1),
        decompCount k (blockVal (m, m - l) + r - blockVal (m - 1, m - 1 - j)) :=
  decompCount_sub_one_of_two_pow_le (by omega)
    (le_add_right (two_pow_le_blockVal (Nat.sub_le m l)))

/-- Theorem `\ref{thm:Recursion}` `(vi)` (part 3): for $2 \le l \le m - 1$, $0 < r < 2^{l - 1}$,
and $k \ne m, m - 1$, $s_k(2^m + \dots + 2^l + r) = 0$. -/
theorem decompCount_blockVal_add_of_ne {m l r k : ℕ} (hl2 : 2 ≤ l) (hlm : l < m)
    (_hr0 : 0 < r) (hr : r < 2 ^ (l - 1)) (hkm : k ≠ m) (hkm1 : k ≠ m - 1) :
    decompCount k (blockVal (m, m - l) + r) = 0 := by
  have hge : 2 ^ m ≤ blockVal (m, m - l) + r :=
    le_add_right (two_pow_le_blockVal (Nat.sub_le m l))
  have hlt : blockVal (m, m - l) + r < 2 ^ (m + 1) := by
    rw [blockVal_eq_two_pow_sub (Nat.sub_le m l)]
    have heq : m - (m - l) = l := by omega
    rw [heq]
    have hpow : 2 ^ (l - 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    have hle : 2 ^ l ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpos : blockVal (m, m - l) + r ≠ 0 := by omega
  have hlog : Nat.log 2 (blockVal (m, m - l) + r) = m :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hlt))
      (Nat.le_log_of_pow_le (by omega) hge)
  rcases lt_trichotomy k m with hlt_k | rfl | hgt_k
  · apply decompCount_eq_zero_of_lt_log_sub_one (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    omega
  · exact absurd rfl hkm
  · apply decompCount_eq_zero_of_gt_log (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    exact hgt_k

/-- Theorem `\ref{thm:Recursion}` `(vii)` (part 1): for $m > 1$ and $0 < r < 2^{m - 1}$
(representing $r = a_{m-2} 2^{m-2} + \dots + a_0 2^0$ with not all $a_i = 0$),
$s_m(2^m + r) = \sum_{k=0}^{m-1} s_k(r)$. -/
theorem decompCount_self_two_pow_add {m r : ℕ} (hm : 1 < m) (hr0 : 0 < r) (hr : r < 2 ^ (m - 1)) :
    decompCount m (2 ^ m + r) = ∑ k ∈ Finset.range m, decompCount k r := by
  have hupper : ∀ x ∈ Finset.range m, 2 ^ m + r < blockVal (m, x + 1) := by
    intro x hx
    have hstep : blockVal (m, 1) ≤ blockVal (m, x + 1) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact le_rfl
      · exact le_of_lt (blockVal_strictMono (Nat.succ_lt_succ (Nat.pos_of_ne_zero hx0))
          (Finset.mem_range.mp hx))
    have hval : blockVal (m, 1) = 2 ^ m + 2 ^ (m - 1) := by
      rw [blockVal_eq_two_pow_sub (by omega)]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, Nat.mul_two]
      have hpow2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
          _ = 2 ^ (m - 1) + 2 ^ (m - 1) := by rw [pow_succ, Nat.mul_two]
      omega
    omega
  rw [decompCount_rec, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [blockVal_zero]
  have hs1 : (∑ x ∈ Finset.range m, if blockVal (m, x + 1) = 2 ^ m + r then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right (Nat.ne_of_gt (hupper x hx))]
  have hs2 : (∑ x ∈ Finset.range m,
      if blockVal (m, x + 1) < 2 ^ m + r then
        ∑ k' ∈ Finset.range m, decompCount k' (2 ^ m + r - blockVal (m, x + 1))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right (Nat.not_lt_of_gt (hupper x hx))]
  simp only [hs1, hs2, zero_add, add_zero, ite_eq_right (by omega : 2 ^ m ≠ 2 ^ m + r),
    ite_eq_left (by omega : 2 ^ m < 2 ^ m + r)]
  have hsub : 2 ^ m + r - 2 ^ m = r := by omega
  rw [hsub]

/-- Theorem `\ref{thm:Recursion}` `(vii)` (part 2): for $m > 1$ and $0 < r < 2^{m - 1}$,
$s_{m-1}(2^m + r) =
\sum_{j=0}^{m-1} \sum_{k=0}^{m-2} s_k((2^m + r) - (2^{m-1} + \dots + 2^j))$. -/
theorem decompCount_sub_one_two_pow_add {m r : ℕ} (hm : 1 < m) (_hr0 : 0 < r)
    (_hr : r < 2 ^ (m - 1)) :
    decompCount (m - 1) (2 ^ m + r) =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m - 1),
        decompCount k (2 ^ m + r - blockVal (m - 1, m - 1 - j)) :=
  decompCount_sub_one_of_two_pow_le (by omega) (le_add_right le_rfl)

/-- Theorem `\ref{thm:Recursion}` `(vii)` (part 3): for $m > 1$, $0 < r < 2^{m - 1}$, and
$k \ne m, m - 1$, $s_k(2^m + r) = 0$. -/
theorem decompCount_two_pow_add_of_ne {m r k : ℕ} (hm : 1 < m) (_hr0 : 0 < r)
    (hr : r < 2 ^ (m - 1)) (hkm : k ≠ m) (hkm1 : k ≠ m - 1) :
    decompCount k (2 ^ m + r) = 0 := by
  have hge : 2 ^ m ≤ 2 ^ m + r := le_add_right le_rfl
  have hlt : 2 ^ m + r < 2 ^ (m + 1) := by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
    omega
  have hpos : 2 ^ m + r ≠ 0 := by omega
  have hlog : Nat.log 2 (2 ^ m + r) = m :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hlt))
      (Nat.le_log_of_pow_le (by omega) hge)
  rcases lt_trichotomy k m with hlt_k | rfl | hgt_k
  · apply decompCount_eq_zero_of_lt_log_sub_one (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    omega
  · exact absurd rfl hkm
  · apply decompCount_eq_zero_of_gt_log (Nat.pos_of_ne_zero hpos)
    rw [hlog]
    exact hgt_k

end RecursionTheorem

section ConcreteTablesAndGraphs

/-- Verification of Table `\ref{table:DecompositionNumbers}`: all decomposition lists
$S_k(m)$ for $m = 1, 2, \dots, 8$. -/
theorem table_decomposition_numbers :
    validDecompLists 0 1 = [[(0, 0)]] ∧
    validDecompLists 1 2 = [[(1, 0)]] ∧
    validDecompLists 1 3 = [[(1, 0), (0, 0)], [(1, 1)]] ∧
    validDecompLists 1 4 = [[(1, 1), (0, 0)]] ∧
    validDecompLists 2 4 = [[(2, 0)]] ∧
    validDecompLists 2 5 = [[(2, 0), (0, 0)]] ∧
    validDecompLists 2 6 = [[(2, 0), (1, 0)], [(2, 1)]] ∧
    validDecompLists 2 7 =
      [[(2, 0), (1, 0), (0, 0)], [(2, 0), (1, 1)], [(2, 1), (0, 0)], [(2, 2)]] ∧
    validDecompLists 2 8 =
      [[(2, 0), (1, 1), (0, 0)], [(2, 1), (1, 0)], [(2, 2), (0, 0)]] ∧
    validDecompLists 3 8 = [[(3, 0)]] := by
  decide

/-- Verification of Figure `\ref{fig:graphs}` (first 16 entries): values of $s(m)$ and
$d(m) = \sum_{l=1}^m s(l)$ for $m = 1, \dots, 16$. -/
theorem figure_graphs_sample :
    (List.Ico 1 17).map (fun m ↦ (m, totalDecompCount m, cumulDecompCount m)) =
      [(1, 1, 1), (2, 1, 2), (3, 2, 4), (4, 2, 6), (5, 1, 7), (6, 2, 9), (7, 4, 13), (8, 4, 17),
       (9, 4, 21), (10, 4, 25), (11, 3, 28), (12, 3, 31), (13, 2, 33), (14, 4, 37), (15, 8, 45),
       (16, 8, 53)] := by
  simp only [totalDecompCount_def, cumulDecompCount_def, decompCount_eq_length]
  decide

end ConcreteTablesAndGraphs

end Papers.arxiv_2111_03951
