module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09125.DerangementBijections
public import Papers.arxiv_2101_09125.Preliminaries

import Mathlib.Tactic.Ring

/-!
# Excedance Distribution of Parity Alternating Derangements (Section 4)

This module formalizes Sections 4.1--4.3 (Definition 4.1 through Proposition 4.6 and Tables 8--10)
of Frether Getachew Kebede and Fanja Rakotondrajao, *Parity alternating permutations starting with
an odd integer* (`arXiv:2101.09125v1`), under standard Lean axioms. Theorem 4.7 (the bivariate
exponential generating function) and the concluding methodological remarks on pattern avoidance are
formalized in `Papers/arxiv_2101_09125/ExcedanceGenerating.lean`.

## Main declarations

- **Excedance counting functions and bounds (Definition 4.1, Remark 4.2)**:
  `derangExcedanceCount` ($d_{n,k}$), `evenDerangExcedanceCount` ($d_{n,k}^e$),
  `oddDerangExcedanceCount` ($d_{n,k}^o$), `padExcedanceCount` ($\mathfrak{d}_{n,k}$),
  `evenPadExcedanceCount` ($\mathfrak{d}_{n,k}^e$), `oddPadExcedanceCount`
  ($\mathfrak{d}_{n,k}^o$), `derangExcedanceCount_eq_even_add_odd`,
  `padExcedanceCount_eq_even_add_odd`, `padFinset_eq_empty_of_lt_four`,
  `two_le_excedanceCount_of_mem_padFinset`, `two_le_excedanceCount_of_mem_padFinset_of_one_le`,
  `padExcedanceCount_eq_zero_of_lt_two`, and `padExcedanceCount_eq_zero_of_gt`.
- **Symmetry under inversion (Proposition 4.3 / ``)**:
  `excedanceCount_add_excedanceCount_inv`, `padExcedanceCount_symm`,
  `evenPadExcedanceCount_symm`, `oddPadExcedanceCount_symm`.
- **Convolution formulas and Tables 8--9 (Proposition 4.4, Corollary 4.5 / ``)**:
  `padExcedanceCount_eq_sum`, `padExcedanceCount_eq_sum_upper`, `padExcedanceCount_eq_piecewise`,
  `evenPadExcedanceCount_eq_sum`, `evenPadExcedanceCount_eq_sum_upper`,
  `evenPadExcedanceCount_eq_piecewise`, `oddPadExcedanceCount_eq_sum`,
  `oddPadExcedanceCount_eq_sum_upper`, `oddPadExcedanceCount_eq_piecewise`, plus small-$n$
  evaluations and counterexamples at $n = 7, k = 4$ (`padExcedanceCount_seven_four`,
  `evenPadExcedanceCount_seven_four`, `oddPadExcedanceCount_seven_four`).
- **Mantaci--Rakotondrajao signed excedance identity, Proposition 4.6 (``),
  and Table 10 (``)**:
  `evenDerangExcedanceCount_sub_oddDerangExcedanceCount` ($d_{n,k}^e - d_{n,k}^o = (-1)^{n+1}$),
  `oddDerangExcedanceCount_sub_evenDerangExcedanceCount` ($d_{n,k}^o - d_{n,k}^e = (-1)^n$),
  `evenPadExcedanceCount_sub_oddPadExcedanceCount`
  ($\mathfrak{f}_{n,k} = (-1)^n \min(k - 1, n - (k + 1))$ for $n \ge 4$, $2 \le k \le n - 2$),
  and `padExcedanceDiff_eight_three_ne_max`.

## Source correspondence

- `main.tex`, Section 4 (lines 547--698):
  - Definition 4.1 and notation (`main.tex` lines 550--566): `derangExcedanceCount`,
    `evenDerangExcedanceCount`, `oddDerangExcedanceCount`, `padExcedanceCount`,
    `evenPadExcedanceCount`, `oddPadExcedanceCount`.
  - Remark 4.2 (`main.tex` lines 568--570): `one_le_excedanceCount_of_mem_derangements`,
    `two_le_excedanceCount_of_mem_padFinset`, `two_le_excedanceCount_of_mem_padFinset_of_one_le`,
    `padExcedanceCount_eq_zero_of_lt_two`, `padExcedanceCount_eq_zero_of_gt`.
  - Proposition 4.3 (``, `main.tex` lines 572--581): `padExcedanceCount_symm`,
    `evenPadExcedanceCount_symm`, `oddPadExcedanceCount_symm`.
  - Table 8 (``, lines 583--601), Table 9 (``, lines 603--638),
    Proposition 4.4 (lines 640--651), and Corollary 4.5 (``, lines 653--664):
    `padExcedanceCount_eq_piecewise`, `evenPadExcedanceCount_eq_piecewise`,
    `oddPadExcedanceCount_eq_piecewise`, `padExcedanceCount_four_two`,
    `padExcedanceCount_seven_four`, `evenPadExcedanceCount_seven_four`,
    `oddPadExcedanceCount_seven_four`.
  - Proposition 4.6 (``, lines 666--678) and Table 10
    (``, lines 680--698):
    `evenDerangExcedanceCount_sub_oddDerangExcedanceCount`,
    `oddDerangExcedanceCount_sub_evenDerangExcedanceCount`,
    `evenPadExcedanceCount_sub_oddPadExcedanceCount`, `padExcedanceDiff_eight_three_ne_max`.

## Formalization Notes

- In `arXiv:2101.09125v1` Section 4 (Proposition 4.4 and Corollary 4.5 ``,
  `main.tex` lines 640--664), the upper branch $\lfloor n/2 \rfloor < k \le n - 2$ prints
  $n - k + i$ in the second derangement subscript instead of $n - k - i$; at $n = 7, k = 4$ all
  three printed upper-branch sums evaluate to $0$, whereas $\mathfrak{d}_{7,4} = 8$,
  $\mathfrak{d}_{7,4}^e = 3$, and $\mathfrak{d}_{7,4}^o = 5$ (`padExcedanceCount_seven_four`,
  `evenPadExcedanceCount_seven_four`, `oddPadExcedanceCount_seven_four`).
- In `arXiv:2101.09125v1` Proposition 4.6 (``, `main.tex` lines 666--675),
  $\mathfrak{f}_{n,k}$ is printed with $\max\{k - 1, n - (k + 1)\}$ instead of
  $\min\{k - 1, n - (k + 1)\}$; Table 10 (``) and the proof of Theorem 4.7 use
  the $\min$ form, and at $n = 8, k = 3$ we have $\mathfrak{f}_{8,3} = 2 \ne 4$
  (`padExcedanceDiff_eight_three_ne_max`).
-/

@[expose] public section

namespace Papers.arxiv_2101_09125

/-! ### 1. Excedance counts, Remark 4.2 bounds, and Proposition 4.3 (inversion symmetry) -/

/-- Number $d_{n, k}$ of derangements of $[n]$ with $k$ excedances. -/
def derangExcedanceCount (n k : ℕ) : ℕ :=
  ((derangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem derangExcedanceCount_def (n k : ℕ) :
    derangExcedanceCount n k =
      ((derangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Number $d_{n, k}^e$ of even derangements of $[n]$ with $k$ excedances. -/
def evenDerangExcedanceCount (n k : ℕ) : ℕ :=
  ((evenDerangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem evenDerangExcedanceCount_def (n k : ℕ) :
    evenDerangExcedanceCount n k =
      ((evenDerangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Number $d_{n, k}^o$ of odd derangements of $[n]$ with $k$ excedances. -/
def oddDerangExcedanceCount (n k : ℕ) : ℕ :=
  ((oddDerangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem oddDerangExcedanceCount_def (n k : ℕ) :
    oddDerangExcedanceCount n k =
      ((oddDerangementFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Number $\mathfrak{d}_{n, k}$ of PADs of $[n]$ with $k$ excedances. -/
def padExcedanceCount (n k : ℕ) : ℕ :=
  ((padFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem padExcedanceCount_def (n k : ℕ) :
    padExcedanceCount n k =
      ((padFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Number $\mathfrak{d}_{n, k}^e$ of even PADs of $[n]$ with $k$ excedances. -/
def evenPadExcedanceCount (n k : ℕ) : ℕ :=
  ((evenPadFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem evenPadExcedanceCount_def (n k : ℕ) :
    evenPadExcedanceCount n k =
      ((evenPadFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Number $\mathfrak{d}_{n, k}^o$ of odd PADs of $[n]$ with $k$ excedances. -/
def oddPadExcedanceCount (n k : ℕ) : ℕ :=
  ((oddPadFinset n).filter fun δ ↦ δ.excedanceCount = k).card

theorem oddPadExcedanceCount_def (n k : ℕ) :
    oddPadExcedanceCount n k =
      ((oddPadFinset n).filter fun δ ↦ δ.excedanceCount = k).card := rfl

/-- Parity partition of derangement excedance counts:
$d_{n,k} = d_{n,k}^e + d_{n,k}^o$. -/
theorem derangExcedanceCount_eq_even_add_odd (n k : ℕ) :
    derangExcedanceCount n k = evenDerangExcedanceCount n k + oddDerangExcedanceCount n k := by
  rw [derangExcedanceCount_def, evenDerangExcedanceCount_def, oddDerangExcedanceCount_def,
    ← evenDerangementFinset_union_oddDerangementFinset, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun δ h1 h2 ↦ ?_)
  exact Finset.disjoint_left.mp (disjoint_evenDerangementFinset_oddDerangementFinset n)
    (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1

/-- Parity partition of PAD excedance counts:
$\mathfrak{d}_{n,k} = \mathfrak{d}_{n,k}^e + \mathfrak{d}_{n,k}^o$. -/
theorem padExcedanceCount_eq_even_add_odd (n k : ℕ) :
    padExcedanceCount n k = evenPadExcedanceCount n k + oddPadExcedanceCount n k := by
  rw [padExcedanceCount_def, evenPadExcedanceCount_def, oddPadExcedanceCount_def,
    ← evenPadFinset_union_oddPadFinset, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun δ h1 h2 ↦ ?_)
  exact Finset.disjoint_left.mp (disjoint_evenPadFinset_oddPadFinset n)
    (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1

/-- For any derangement $\delta \in D_n$, $\mathrm{exc}(\delta) + \mathrm{exc}(\delta^{-1}) = n$. -/
theorem excedanceCount_add_excedanceCount_inv {n : ℕ} {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ derangements (Fin n)) :
    δ.excedanceCount + δ⁻¹.excedanceCount = n := by
  rw [Equiv.Perm.excedanceCount_inv, Equiv.Perm.excedanceCount_def, Equiv.Perm.deficiencyCount_def]
  have hdisj : Disjoint δ.excedanceSet δ.deficiencySet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Equiv.Perm.mem_excedanceSet_iff] at hi1
    rw [Equiv.Perm.mem_deficiencySet_iff] at hi2
    exact lt_asymm hi1 hi2
  have hunion : δ.excedanceSet ∪ δ.deficiencySet = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Equiv.Perm.mem_excedanceSet_iff, Equiv.Perm.mem_deficiencySet_iff,
      Finset.mem_univ, iff_true]
    have hne : δ i ≠ i := Equiv.Perm.mem_derangements.mp hδ i
    exact lt_or_gt_of_ne hne.symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- For any derangement $\delta \in D_n$ with $n \ge 1$, $1 \le \mathrm{exc}(\delta) \le n - 1$. -/
theorem one_le_excedanceCount_of_mem_derangements {n : ℕ} (hn : 1 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ derangements (Fin n)) :
    1 ≤ δ.excedanceCount ∧ δ.excedanceCount ≤ n - 1 := by
  have hle : δ.excedanceCount ≤ n - 1 := Equiv.Perm.excedanceCount_le_pred δ
  have hle_inv : δ⁻¹.excedanceCount ≤ n - 1 := Equiv.Perm.excedanceCount_le_pred δ⁻¹
  have hsum := excedanceCount_add_excedanceCount_inv hδ
  omega

/-- For $1 \le n < 4$, there are no parity alternating derangements of $[n]$. -/
theorem padFinset_eq_empty_of_lt_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n < 4) :
    padFinset n = ∅ := by
  rw [← Finset.card_eq_zero, ← padCount_def]
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact padCount_one
  · exact padCount_two
  · exact padCount_three

/-- For any PAD $\delta \in \mathfrak{D}_n$ with $n \ge 4$,
$2 \le \mathrm{exc}(\delta) \le n - 2$. -/
theorem two_le_excedanceCount_of_mem_padFinset {n : ℕ} (hn : 4 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ padFinset n) :
    2 ≤ δ.excedanceCount ∧ δ.excedanceCount ≤ n - 2 := by
  have h1 : 1 ≤ (padSplitEquiv n ⟨δ, hδ⟩).1.1.excedanceCount ∧
      (padSplitEquiv n ⟨δ, hδ⟩).1.1.excedanceCount ≤ (n + 1) / 2 - 1 :=
    one_le_excedanceCount_of_mem_derangements (by omega)
      (mem_derangementFinset_iff.mp (padSplitEquiv n ⟨δ, hδ⟩).1.2)
  have h2 : 1 ≤ (padSplitEquiv n ⟨δ, hδ⟩).2.1.excedanceCount ∧
      (padSplitEquiv n ⟨δ, hδ⟩).2.1.excedanceCount ≤ n / 2 - 1 :=
    one_le_excedanceCount_of_mem_derangements (by omega)
      (mem_derangementFinset_iff.mp (padSplitEquiv n ⟨δ, hδ⟩).2.2)
  have hexc := excedanceCount_padSplitEquiv_symm n
    (padSplitEquiv n ⟨δ, hδ⟩).1 (padSplitEquiv n ⟨δ, hδ⟩).2
  have hinv : (((padSplitEquiv n).symm (padSplitEquiv n ⟨δ, hδ⟩) : padFinset n) :
      Equiv.Perm (Fin n)) = δ :=
    congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply ⟨δ, hδ⟩)
  rw [hinv] at hexc
  omega

/-- For any $n \ge 1$ and any PAD $\delta \in \mathfrak{D}_n$,
$2 \le \mathrm{exc}(\delta) \le n - 2$ (vacuously for $1 \le n \le 3$, where
$\mathfrak{D}_n = \emptyset$). -/
theorem two_le_excedanceCount_of_mem_padFinset_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ padFinset n) :
    2 ≤ δ.excedanceCount ∧ δ.excedanceCount ≤ n - 2 := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rw [padFinset_eq_empty_of_lt_four hn hlt] at hδ
    exact absurd hδ (Finset.notMem_empty δ)
  · exact two_le_excedanceCount_of_mem_padFinset hge hδ

/-- Lower boundary vanishing of PAD excedance counts: for $n \ge 1$ and $k < 2$,
$\mathfrak{d}_{n,k} = 0$. -/
theorem padExcedanceCount_eq_zero_of_lt_two {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2) :
    padExcedanceCount n k = 0 := by
  rw [padExcedanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ hδ hexc
  have h := two_le_excedanceCount_of_mem_padFinset_of_one_le hn hδ
  omega

/-- Upper boundary vanishing of PAD excedance counts: for $n \ge 1$ and $n - 2 < k$,
$\mathfrak{d}_{n,k} = 0$. -/
theorem padExcedanceCount_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n - 2 < k) :
    padExcedanceCount n k = 0 := by
  rw [padExcedanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ hδ hexc
  have h := two_le_excedanceCount_of_mem_padFinset_of_one_le hn hδ
  omega

/-- Lower boundary vanishing for even PAD excedances: for $n \ge 1$ and $k < 2$,
$\mathfrak{d}_{n,k}^e = 0$. -/
theorem evenPadExcedanceCount_eq_zero_of_lt_two {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2) :
    evenPadExcedanceCount n k = 0 := by
  have h := padExcedanceCount_eq_zero_of_lt_two hn hk
  rw [padExcedanceCount_eq_even_add_odd] at h
  omega

/-- Upper boundary vanishing for even PAD excedances: for $n \ge 1$ and $n - 2 < k$,
$\mathfrak{d}_{n,k}^e = 0$. -/
theorem evenPadExcedanceCount_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n - 2 < k) :
    evenPadExcedanceCount n k = 0 := by
  have h := padExcedanceCount_eq_zero_of_gt hn hk
  rw [padExcedanceCount_eq_even_add_odd] at h
  omega

/-- Lower boundary vanishing for odd PAD excedances: for $n \ge 1$ and $k < 2$,
$\mathfrak{d}_{n,k}^o = 0$. -/
theorem oddPadExcedanceCount_eq_zero_of_lt_two {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2) :
    oddPadExcedanceCount n k = 0 := by
  have h := padExcedanceCount_eq_zero_of_lt_two hn hk
  rw [padExcedanceCount_eq_even_add_odd] at h
  omega

/-- Upper boundary vanishing for odd PAD excedances: for $n \ge 1$ and $n - 2 < k$,
$\mathfrak{d}_{n,k}^o = 0$. -/
theorem oddPadExcedanceCount_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n - 2 < k) :
    oddPadExcedanceCount n k = 0 := by
  have h := padExcedanceCount_eq_zero_of_gt hn hk
  rw [padExcedanceCount_eq_even_add_odd] at h
  omega

private lemma card_filter_eq_card_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = Fintype.card {x : α // x ∈ s ∧ p x} := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      invFun := fun ⟨x, h1, h2⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private lemma padExcedance_inv_symm_aux (n k : ℕ) (hk : k ≤ n) (p : Equiv.Perm (Fin n) → Prop)
    [DecidablePred p] (hp : ∀ δ, p δ⁻¹ ↔ p δ) :
    ((padFinset n).filter fun δ ↦ p δ ∧ δ.excedanceCount = k).card =
      ((padFinset n).filter fun δ ↦ p δ ∧ δ.excedanceCount = n - k).card := by
  rw [card_filter_eq_card_subtype, card_filter_eq_card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨δ, h1, h2⟩ ↦ ⟨δ⁻¹, inv_mem_padFinset_iff.mpr h1, (hp δ).mpr h2.1, by
        have hsum := excedanceCount_add_excedanceCount_inv (mem_padFinset_iff.mp h1).2
        omega⟩
      invFun := fun ⟨δ, h1, h2⟩ ↦ ⟨δ⁻¹, inv_mem_padFinset_iff.mpr h1, (hp δ).mpr h2.1, by
        have hsum := excedanceCount_add_excedanceCount_inv (mem_padFinset_iff.mp h1).2
        omega⟩
      left_inv := fun ⟨δ, _, _⟩ ↦ Subtype.ext (inv_inv δ)
      right_inv := fun ⟨δ, _, _⟩ ↦ Subtype.ext (inv_inv δ) }

/-- Inversion symmetry for the total PAD excedance count:
$\mathfrak{d}_{n, k} = \mathfrak{d}_{n, n - k}$ for $k \le n$. -/
theorem padExcedanceCount_symm {n k : ℕ} (hk : k ≤ n) :
    padExcedanceCount n k = padExcedanceCount n (n - k) := by
  have h := padExcedance_inv_symm_aux n k hk (fun _ ↦ True) (fun _ ↦ Iff.rfl)
  simpa [padExcedanceCount_def] using h

/-- Inversion symmetry for the even PAD excedance count:
$\mathfrak{d}_{n,k}^e = \mathfrak{d}_{n, n - k}^e$ for $k \le n$. -/
theorem evenPadExcedanceCount_symm {n k : ℕ} (hk : k ≤ n) :
    evenPadExcedanceCount n k = evenPadExcedanceCount n (n - k) := by
  have h := padExcedance_inv_symm_aux n k hk (fun δ ↦ Equiv.Perm.sign δ = 1) (fun δ ↦ by simp)
  simpa [evenPadExcedanceCount_def, evenPadFinset_def, Finset.filter_filter, and_comm,
    and_left_comm, and_assoc] using h

/-- Inversion symmetry for the odd PAD excedance count:
$\mathfrak{d}_{n,k}^o = \mathfrak{d}_{n, n - k}^o$ for $k \le n$. -/
theorem oddPadExcedanceCount_symm {n k : ℕ} (hk : k ≤ n) :
    oddPadExcedanceCount n k = oddPadExcedanceCount n (n - k) := by
  have h := padExcedance_inv_symm_aux n k hk (fun δ ↦ Equiv.Perm.sign δ = -1) (fun δ ↦ by simp)
  simpa [oddPadExcedanceCount_def, oddPadFinset_def, Finset.filter_filter, and_comm,
    and_left_comm, and_assoc] using h

/-! ### 2. Excedance convolution formulas (Proposition 4.4, Corollary 4.5) and Tables 8--9 -/

private lemma padSplitEquiv_excedanceCount {n : ℕ} (δ : padFinset n) :
    (padSplitEquiv n δ).1.1.excedanceCount + (padSplitEquiv n δ).2.1.excedanceCount =
      δ.1.excedanceCount := by
  have hexc := excedanceCount_padSplitEquiv_symm n (padSplitEquiv n δ).1 (padSplitEquiv n δ).2
  have hinv : (((padSplitEquiv n).symm (padSplitEquiv n δ) : padFinset n) :
      Equiv.Perm (Fin n)) = δ.1 :=
    congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply δ)
  rw [hinv] at hexc; exact hexc.symm

private lemma padSplitEquiv_sign {n : ℕ} (δ : padFinset n) :
    Equiv.Perm.sign (padSplitEquiv n δ).1.1 * Equiv.Perm.sign (padSplitEquiv n δ).2.1 =
      Equiv.Perm.sign δ.1 := by
  have hs := sign_padSplitEquiv_symm n (padSplitEquiv n δ).1 (padSplitEquiv n δ).2
  have hinv : (((padSplitEquiv n).symm (padSplitEquiv n δ) : padFinset n) :
      Equiv.Perm (Fin n)) = δ.1 :=
    congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply δ)
  rw [hinv] at hs; exact hs.symm

private lemma derangExcedanceCount_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    derangExcedanceCount n 0 = 0 := by
  rw [derangExcedanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ hδ hexc
  have h1 := one_le_excedanceCount_of_mem_derangements hn (mem_derangementFinset_iff.mp hδ)
  omega

private lemma evenDerangExcedanceCount_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    evenDerangExcedanceCount n 0 = 0 := by
  have h := derangExcedanceCount_zero_of_one_le hn
  rw [derangExcedanceCount_eq_even_add_odd] at h; omega

private lemma oddDerangExcedanceCount_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    oddDerangExcedanceCount n 0 = 0 := by
  have h := derangExcedanceCount_zero_of_one_le hn
  rw [derangExcedanceCount_eq_even_add_odd] at h; omega

private lemma card_padExcedance_sign_eq_sum_all (n k : ℕ) (s : ℤˣ) :
    ((padFinset n).filter fun δ ↦ Equiv.Perm.sign δ = s ∧ δ.excedanceCount = k).card =
      ∑ i ∈ Finset.range (k + 1),
        (evenDerangExcedanceCount ((n + 1) / 2) i *
            (if s = 1 then evenDerangExcedanceCount (n / 2) (k - i)
              else oddDerangExcedanceCount (n / 2) (k - i)) +
          oddDerangExcedanceCount ((n + 1) / 2) i *
            (if s = 1 then oddDerangExcedanceCount (n / 2) (k - i)
              else evenDerangExcedanceCount (n / 2) (k - i))) := by
  rw [card_filter_eq_card_subtype]
  let S := (derangementFinset ((n + 1) / 2) ×ˢ derangementFinset (n / 2)).filter
    fun p : Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)) ↦
      Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 = s ∧
        p.1.excedanceCount + p.2.excedanceCount = k
  have hcard : Fintype.card {x : Equiv.Perm (Fin n) //
      x ∈ padFinset n ∧ Equiv.Perm.sign x = s ∧ x.excedanceCount = k} = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨δ, h1, h2, h3⟩ ↦
          let p := padSplitEquiv n ⟨δ, h1⟩
          ⟨(p.1.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩,
            ⟨by dsimp; rw [padSplitEquiv_sign ⟨δ, h1⟩, h2],
             by dsimp; rw [padSplitEquiv_excedanceCount ⟨δ, h1⟩, h3]⟩⟩⟩
        invFun := fun ⟨⟨δ₁, δ₂⟩, hp⟩ ↦
          let hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          let δ := (padSplitEquiv n).symm (⟨δ₁, hmem.1⟩, ⟨δ₂, hmem.2⟩)
          ⟨δ.1, δ.2, by
            have hs := sign_padSplitEquiv_symm n ⟨δ₁, hmem.1⟩ ⟨δ₂, hmem.2⟩
            have hexc := excedanceCount_padSplitEquiv_symm n ⟨δ₁, hmem.1⟩ ⟨δ₂, hmem.2⟩
            have hp2 := (Finset.mem_filter.mp hp).2
            exact ⟨by rw [hs, hp2.1], by rw [hexc, hp2.2]⟩⟩
        left_inv := fun ⟨δ, h1, _, _⟩ ↦ Subtype.ext (by
          simp only [Subtype.coe_eta]
          exact congrArg Subtype.val ((padSplitEquiv n).symm_apply_apply ⟨δ, h1⟩))
        right_inv := fun ⟨⟨δ₁, δ₂⟩, hp⟩ ↦ Subtype.ext (by
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have h := (padSplitEquiv n).apply_symm_apply (⟨δ₁, hmem.1⟩, ⟨δ₂, hmem.2⟩)
          exact Prod.ext (congrArg (fun q ↦ q.1.1) h) (congrArg (fun q ↦ q.2.1) h)) }
  rw [hcard]
  let A (i : ℕ) :=
    ((evenDerangementFinset ((n + 1) / 2)).filter fun δ₁ ↦ δ₁.excedanceCount = i) ×ˢ
      ((if s = 1 then evenDerangementFinset (n / 2) else oddDerangementFinset (n / 2)).filter
        fun δ₂ ↦ δ₂.excedanceCount = k - i)
  let B' (i : ℕ) :=
    ((oddDerangementFinset ((n + 1) / 2)).filter fun δ₁ ↦ δ₁.excedanceCount = i) ×ˢ
      ((if s = 1 then oddDerangementFinset (n / 2) else evenDerangementFinset (n / 2)).filter
        fun δ₂ ↦ δ₂.excedanceCount = k - i)
  have hfib : S = (Finset.range (k + 1)).biUnion fun i ↦ A i ∪ B' i := by
    ext ⟨δ₁, δ₂⟩
    simp only [S, A, B', Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
      Finset.mem_product, Finset.mem_filter]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [↓reduceIte, evenDerangementFinset_def, oddDerangementFinset_def, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs, he⟩
        refine ⟨δ₁.excedanceCount, by omega, ?_⟩
        rcases Int.units_eq_one_or (Equiv.Perm.sign δ₁) with hs1 | hs1
        · left; rw [hs1, one_mul] at hs; exact ⟨⟨⟨h1, hs1⟩, rfl⟩, ⟨⟨h2, hs⟩, by omega⟩⟩
        · right; rw [hs1] at hs
          have hs2 : Equiv.Perm.sign δ₂ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign δ₂) with h2s | h2s <;> simp [h2s] at hs ⊢
          exact ⟨⟨⟨h1, hs1⟩, rfl⟩, ⟨⟨h2, hs2⟩, by omega⟩⟩
      · rintro ⟨i, _, (⟨⟨⟨h1, hs1⟩, e1⟩, ⟨⟨h2, hs2⟩, e2⟩⟩ | ⟨⟨⟨h1, hs1⟩, e1⟩, ⟨⟨h2, hs2⟩, e2⟩⟩)⟩
        · exact ⟨⟨h1, h2⟩, by rw [hs1, hs2, one_mul], by omega⟩
        · exact ⟨⟨h1, h2⟩, by rw [hs1, hs2, neg_mul, one_mul, neg_neg], by omega⟩
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne1, ↓reduceIte, evenDerangementFinset_def, oddDerangementFinset_def,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs, he⟩
        refine ⟨δ₁.excedanceCount, by omega, ?_⟩
        rcases Int.units_eq_one_or (Equiv.Perm.sign δ₁) with hs1 | hs1
        · left; rw [hs1, one_mul] at hs; exact ⟨⟨⟨h1, hs1⟩, rfl⟩, ⟨⟨h2, hs⟩, by omega⟩⟩
        · right; rw [hs1] at hs
          have hs2 : Equiv.Perm.sign δ₂ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign δ₂) with h2s | h2s <;> simp [h2s] at hs ⊢
          exact ⟨⟨⟨h1, hs1⟩, rfl⟩, ⟨⟨h2, hs2⟩, by omega⟩⟩
      · rintro ⟨i, _, (⟨⟨⟨h1, hs1⟩, e1⟩, ⟨⟨h2, hs2⟩, e2⟩⟩ | ⟨⟨⟨h1, hs1⟩, e1⟩, ⟨⟨h2, hs2⟩, e2⟩⟩)⟩
        · exact ⟨⟨h1, h2⟩, by rw [hs1, hs2, one_mul], by omega⟩
        · exact ⟨⟨h1, h2⟩, by rw [hs1, hs2, neg_mul, one_mul], by omega⟩
  rw [hfib, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdisj : Disjoint (A i) (B' i) := Finset.disjoint_left.mpr fun ⟨δ₁, δ₂⟩ h1 h2 ↦
      Finset.disjoint_left.mp (disjoint_evenDerangementFinset_oddDerangementFinset _)
        (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
        (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1
    rw [Finset.card_union_of_disjoint hdisj]
    dsimp [A, B']
    rw [Finset.card_product, Finset.card_product]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [↓reduceIte, ← evenDerangExcedanceCount_def, ← oddDerangExcedanceCount_def]
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne1, ↓reduceIte, ← evenDerangExcedanceCount_def, ← oddDerangExcedanceCount_def]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun ⟨δ₁, δ₂⟩ h1 h2 ↦ ?_
    have e1 : δ₁.excedanceCount = i := by
      rcases Finset.mem_union.mp h1 with h | h <;>
        exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    have e2 : δ₁.excedanceCount = j := by
      rcases Finset.mem_union.mp h2 with h | h <;>
        exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    exact hij (e1.symm.trans e2)

/-- Even PAD excedance convolution formula (lower branch, $2 \le k$):
$\mathfrak{d}_{n,k}^e = \sum_{i=1}^{k-1}
(d_{\lceil n/2 \rceil, i}^e d_{\lfloor n/2 \rfloor, k - i}^e +
d_{\lceil n/2 \rceil, i}^o d_{\lfloor n/2 \rfloor, k - i}^o)$ for $n \ge 4$. -/
theorem evenPadExcedanceCount_eq_sum {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) :
    evenPadExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 k,
        (evenDerangExcedanceCount ((n + 1) / 2) i * evenDerangExcedanceCount (n / 2) (k - i) +
          oddDerangExcedanceCount ((n + 1) / 2) i * oddDerangExcedanceCount (n / 2) (k - i)) := by
  have hfilt : evenPadExcedanceCount n k =
      ((padFinset n).filter fun δ ↦ Equiv.Perm.sign δ = 1 ∧ δ.excedanceCount = k).card := by
    rw [evenPadExcedanceCount_def, evenPadFinset_def, Finset.filter_filter]
  rw [hfilt, card_padExcedance_sign_eq_sum_all]
  simp only [↓reduceIte]
  have hsplit : Finset.range (k + 1) = insert 0 (insert k (Finset.Ico 1 k)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    evenDerangExcedanceCount_zero_of_one_le (by omega),
    oddDerangExcedanceCount_zero_of_one_le (by omega),
    Nat.sub_self, evenDerangExcedanceCount_zero_of_one_le (by omega),
    oddDerangExcedanceCount_zero_of_one_le (by omega)]
  simp

/-- Even PAD excedance convolution formula (upper branch with corrected index $n - k - i$):
$\mathfrak{d}_{n,k}^e = \sum_{i=1}^{n - k - 1}
(d_{\lceil n/2 \rceil, i}^e d_{\lfloor n/2 \rfloor, n - k - i}^e +
d_{\lceil n/2 \rceil, i}^o d_{\lfloor n/2 \rfloor, n - k - i}^o)$ for $n \ge 4$, $k \le n - 2$. -/
theorem evenPadExcedanceCount_eq_sum_upper {n k : ℕ} (hn : 4 ≤ n) (hk_hi : k ≤ n - 2) :
    evenPadExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 (n - k),
        (evenDerangExcedanceCount ((n + 1) / 2) i * evenDerangExcedanceCount (n / 2) (n - k - i) +
          oddDerangExcedanceCount ((n + 1) / 2) i *
            oddDerangExcedanceCount (n / 2) (n - k - i)) := by
  rw [evenPadExcedanceCount_symm (by omega), evenPadExcedanceCount_eq_sum hn (by omega)]

/-- Two-branch piecewise convolution formula for the even PAD excedance distribution
$\mathfrak{d}_{n,k}^e$ ($n \ge 4$, $2 \le k \le n - 2$, with repaired subscript $n - k - i$ in the
upper branch). -/
theorem evenPadExcedanceCount_eq_piecewise {n k : ℕ} (hn : 4 ≤ n) (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ n - 2) :
    evenPadExcedanceCount n k =
      if k ≤ n / 2 then
        ∑ i ∈ Finset.Ico 1 k,
          (evenDerangExcedanceCount ((n + 1) / 2) i * evenDerangExcedanceCount (n / 2) (k - i) +
            oddDerangExcedanceCount ((n + 1) / 2) i * oddDerangExcedanceCount (n / 2) (k - i))
      else
        ∑ i ∈ Finset.Ico 1 (n - k),
          (evenDerangExcedanceCount ((n + 1) / 2) i *
              evenDerangExcedanceCount (n / 2) (n - k - i) +
            oddDerangExcedanceCount ((n + 1) / 2) i *
              oddDerangExcedanceCount (n / 2) (n - k - i)) := by
  split_ifs
  · exact evenPadExcedanceCount_eq_sum hn hk_lo
  · exact evenPadExcedanceCount_eq_sum_upper hn hk_hi

/-- Odd PAD excedance convolution formula (lower branch, $2 \le k$):
$\mathfrak{d}_{n,k}^o = \sum_{i=1}^{k-1}
(d_{\lceil n/2 \rceil, i}^e d_{\lfloor n/2 \rfloor, k - i}^o +
d_{\lceil n/2 \rceil, i}^o d_{\lfloor n/2 \rfloor, k - i}^e)$ for $n \ge 4$. -/
theorem oddPadExcedanceCount_eq_sum {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) :
    oddPadExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 k,
        (evenDerangExcedanceCount ((n + 1) / 2) i * oddDerangExcedanceCount (n / 2) (k - i) +
          oddDerangExcedanceCount ((n + 1) / 2) i * evenDerangExcedanceCount (n / 2) (k - i)) := by
  have hfilt : oddPadExcedanceCount n k =
      ((padFinset n).filter fun δ ↦ Equiv.Perm.sign δ = -1 ∧ δ.excedanceCount = k).card := by
    rw [oddPadExcedanceCount_def, oddPadFinset_def, Finset.filter_filter]
  rw [hfilt, card_padExcedance_sign_eq_sum_all]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [hne, ↓reduceIte]
  have hsplit : Finset.range (k + 1) = insert 0 (insert k (Finset.Ico 1 k)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    evenDerangExcedanceCount_zero_of_one_le (by omega),
    oddDerangExcedanceCount_zero_of_one_le (by omega),
    Nat.sub_self, evenDerangExcedanceCount_zero_of_one_le (by omega),
    oddDerangExcedanceCount_zero_of_one_le (by omega)]
  simp

/-- Odd PAD excedance convolution formula (upper branch with corrected index $n - k - i$):
$\mathfrak{d}_{n,k}^o = \sum_{i=1}^{n - k - 1}
(d_{\lceil n/2 \rceil, i}^e d_{\lfloor n/2 \rfloor, n - k - i}^o +
d_{\lceil n/2 \rceil, i}^o d_{\lfloor n/2 \rfloor, n - k - i}^e)$ for $n \ge 4$, $k \le n - 2$. -/
theorem oddPadExcedanceCount_eq_sum_upper {n k : ℕ} (hn : 4 ≤ n) (hk_hi : k ≤ n - 2) :
    oddPadExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 (n - k),
        (evenDerangExcedanceCount ((n + 1) / 2) i * oddDerangExcedanceCount (n / 2) (n - k - i) +
          oddDerangExcedanceCount ((n + 1) / 2) i *
            evenDerangExcedanceCount (n / 2) (n - k - i)) := by
  rw [oddPadExcedanceCount_symm (by omega), oddPadExcedanceCount_eq_sum hn (by omega)]

/-- Two-branch piecewise convolution formula for the odd PAD excedance distribution
$\mathfrak{d}_{n,k}^o$ ($n \ge 4$, $2 \le k \le n - 2$, with repaired subscript $n - k - i$ in the
upper branch). -/
theorem oddPadExcedanceCount_eq_piecewise {n k : ℕ} (hn : 4 ≤ n) (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ n - 2) :
    oddPadExcedanceCount n k =
      if k ≤ n / 2 then
        ∑ i ∈ Finset.Ico 1 k,
          (evenDerangExcedanceCount ((n + 1) / 2) i * oddDerangExcedanceCount (n / 2) (k - i) +
            oddDerangExcedanceCount ((n + 1) / 2) i * evenDerangExcedanceCount (n / 2) (k - i))
      else
        ∑ i ∈ Finset.Ico 1 (n - k),
          (evenDerangExcedanceCount ((n + 1) / 2) i *
              oddDerangExcedanceCount (n / 2) (n - k - i) +
            oddDerangExcedanceCount ((n + 1) / 2) i *
              evenDerangExcedanceCount (n / 2) (n - k - i)) := by
  split_ifs
  · exact oddPadExcedanceCount_eq_sum hn hk_lo
  · exact oddPadExcedanceCount_eq_sum_upper hn hk_hi

/-- Total PAD excedance convolution formula (lower branch, $2 \le k$):
$\mathfrak{d}_{n,k} = \sum_{i=1}^{k-1} d_{\lceil n/2 \rceil, i} d_{\lfloor n/2 \rfloor, k - i}$
for $n \ge 4$. -/
theorem padExcedanceCount_eq_sum {n k : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) :
    padExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 k,
        derangExcedanceCount ((n + 1) / 2) i * derangExcedanceCount (n / 2) (k - i) := by
  rw [padExcedanceCount_eq_even_add_odd, evenPadExcedanceCount_eq_sum hn hk2,
    oddPadExcedanceCount_eq_sum hn hk2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [derangExcedanceCount_eq_even_add_odd]
  ring

/-- Total PAD excedance convolution formula (upper branch):
$\mathfrak{d}_{n,k} = \sum_{i=1}^{n - k - 1}
d_{\lceil n/2 \rceil, i} d_{\lfloor n/2 \rfloor, n - k - i}$ for $n \ge 4$, $k \le n - 2$. -/
theorem padExcedanceCount_eq_sum_upper {n k : ℕ} (hn : 4 ≤ n) (hk_hi : k ≤ n - 2) :
    padExcedanceCount n k =
      ∑ i ∈ Finset.Ico 1 (n - k),
        derangExcedanceCount ((n + 1) / 2) i * derangExcedanceCount (n / 2) (n - k - i) := by
  rw [padExcedanceCount_symm (by omega), padExcedanceCount_eq_sum hn (by omega)]

/-- Two-branch piecewise convolution formula for the total PAD excedance distribution
$\mathfrak{d}_{n,k}$ ($n \ge 4$, $2 \le k \le n - 2$, with repaired subscript $n - k - i$ in the
upper branch). -/
theorem padExcedanceCount_eq_piecewise {n k : ℕ} (hn : 4 ≤ n) (hk_lo : 2 ≤ k)
    (hk_hi : k ≤ n - 2) :
    padExcedanceCount n k =
      if k ≤ n / 2 then
        ∑ i ∈ Finset.Ico 1 k,
          derangExcedanceCount ((n + 1) / 2) i * derangExcedanceCount (n / 2) (k - i)
      else
        ∑ i ∈ Finset.Ico 1 (n - k),
          derangExcedanceCount ((n + 1) / 2) i * derangExcedanceCount (n / 2) (n - k - i) := by
  split_ifs
  · exact padExcedanceCount_eq_sum hn hk_lo
  · exact padExcedanceCount_eq_sum_upper hn hk_hi

/-! ### 3. Mantaci--Rakotondrajao signed excedance identity, Proposition 4.6, and Table 10 -/

private def derangExcSigned (n k : ℕ) : ℤ :=
  ∑ δ ∈ (derangementFinset n).filter (fun δ ↦ δ.excedanceCount = k), (Equiv.Perm.sign δ : ℤ)

private lemma derangExcSigned_eq_sub (n k : ℕ) :
    derangExcSigned n k =
      (evenDerangExcedanceCount n k : ℤ) - (oddDerangExcedanceCount n k : ℤ) := by
  have hdisj := (disjoint_evenDerangementFinset_oddDerangementFinset n).mono
    (Finset.filter_subset (fun δ ↦ δ.excedanceCount = k) _)
    (Finset.filter_subset (fun δ ↦ δ.excedanceCount = k) _)
  rw [derangExcSigned, ← evenDerangementFinset_union_oddDerangementFinset, Finset.filter_union,
    Finset.sum_union hdisj]
  have he : ∑ δ ∈ (evenDerangementFinset n).filter (fun δ ↦ δ.excedanceCount = k),
      (Equiv.Perm.sign δ : ℤ) = (evenDerangExcedanceCount n k : ℤ) := by
    rw [evenDerangExcedanceCount_def, ← mul_one ((_ : Finset _).card : ℤ), ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun δ hδ ↦ by
      rw [(mem_evenDerangementFinset_iff.mp (Finset.mem_filter.mp hδ).1).2]; rfl
  have ho : ∑ δ ∈ (oddDerangementFinset n).filter (fun δ ↦ δ.excedanceCount = k),
      (Equiv.Perm.sign δ : ℤ) = -(oddDerangExcedanceCount n k : ℤ) := by
    rw [oddDerangExcedanceCount_def, ← mul_neg_one ((_ : Finset _).card : ℤ), ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun δ hδ ↦ by
      rw [(mem_oddDerangementFinset_iff.mp (Finset.mem_filter.mp hδ).1).2]; rfl
  rw [he, ho, sub_eq_add_neg]

private lemma derangExcSigned_eq_sum_ite (n k : ℕ) :
    derangExcSigned n k =
      ∑ δ ∈ derangementFinset n, if δ.excedanceCount = k then (Equiv.Perm.sign δ : ℤ) else 0 := by
  rw [derangExcSigned, Finset.sum_filter]

private lemma sum_branchOne_fiber {n k : ℕ} (δ' : derangementFinset (n + 1)) :
    (∑ i : Fin (n + 1),
      if (if i < δ'.1 i then δ'.1.excedanceCount else δ'.1.excedanceCount + 1) = k
      then (Equiv.Perm.sign δ'.1 : ℤ) else 0) =
      (if δ'.1.excedanceCount = k then (k : ℤ) * (Equiv.Perm.sign δ'.1 : ℤ) else 0) +
        (if 0 < k ∧ δ'.1.excedanceCount = k - 1 then
          ((n : ℤ) + 2 - (k : ℤ)) * (Equiv.Perm.sign δ'.1 : ℤ) else 0) := by
  by_cases heq : δ'.1.excedanceCount = k
  · have hpos : ¬ (0 < k ∧ δ'.1.excedanceCount = k - 1) := fun ⟨hk0, hkm⟩ ↦ by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), add_zero]
    have hsimp : (∑ i : Fin (n + 1),
        if (if i < δ'.1 i then δ'.1.excedanceCount else δ'.1.excedanceCount + 1) = k
        then (Equiv.Perm.sign δ'.1 : ℤ) else 0) =
        ∑ i : Fin (n + 1), if i < δ'.1 i then (Equiv.Perm.sign δ'.1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i < δ'.1 i
        · simp [hi, heq]
        · have hne : δ'.1.excedanceCount + 1 ≠ k := by omega
          simp [hi, hne]
    have hexset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < δ'.1 i) = δ'.1.excedanceSet := by
      ext i; simp [Equiv.Perm.mem_excedanceSet_iff]
    rw [hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hexset,
      ← Equiv.Perm.excedanceCount_def, heq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), zero_add]
    by_cases hpred : 0 < k ∧ δ'.1.excedanceCount = k - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpred h)]
      have hsimp : (∑ i : Fin (n + 1),
          if (if i < δ'.1 i then δ'.1.excedanceCount else δ'.1.excedanceCount + 1) = k
          then (Equiv.Perm.sign δ'.1 : ℤ) else 0) =
          ∑ i : Fin (n + 1), if ¬ i < δ'.1 i then (Equiv.Perm.sign δ'.1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i < δ'.1 i
          · simp [hi, heq]
          · have heq' : δ'.1.excedanceCount + 1 = k := by omega
            simp [hi, heq']
      have hle : δ'.1.excedanceCount ≤ n + 1 := by
        have := δ'.1.excedanceCount_le_pred; omega
      have hsdiff : (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬ i < δ'.1 i) =
          Finset.univ \ δ'.1.excedanceSet := by ext i; simp [Equiv.Perm.mem_excedanceSet_iff]
      have hcast : ((n + 1 - (k - 1) : ℕ) : ℤ) = (n : ℤ) + 2 - (k : ℤ) := by omega
      rw [hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsdiff,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        ← Equiv.Perm.excedanceCount_def, hpred.2, hcast]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpred)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i < δ'.1 i
      · simp [hi, heq]
      · have hne : δ'.1.excedanceCount + 1 ≠ k := by omega
        simp [hi, hne]

private lemma derangExcSigned_rec (n k : ℕ) :
    derangExcSigned (n + 2) k =
      -(((k : ℤ) * derangExcSigned (n + 1) k) +
        (if 0 < k then ((n : ℤ) + 2 - (k : ℤ)) * derangExcSigned (n + 1) (k - 1) else 0) +
        (if 0 < k then ((n : ℤ) + 1) * derangExcSigned n (k - 1) else 0)) := by
  rw [derangExcSigned_eq_sum_ite]
  have hsum :
      (∑ δ ∈ derangementFinset (n + 2),
          if δ.excedanceCount = k then (Equiv.Perm.sign δ : ℤ) else 0) =
        ∑ δ : derangementFinset (n + 2),
          if δ.1.excedanceCount = k then (Equiv.Perm.sign δ.1 : ℤ) else 0 := by
    rw [← Finset.sum_coe_sort (derangementFinset (n + 2))]
  rw [hsum, Fintype.sum_equiv (mantaciSplitEquiv n) _
    (fun p ↦ if (((mantaciSplitEquiv n).symm p).1).excedanceCount = k
      then (Equiv.Perm.sign (((mantaciSplitEquiv n).symm p).1) : ℤ) else 0)
    (fun δ ↦ by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fintype.sum_sum_type]
  have hb1 :
      (∑ δ' : derangementFinset (n + 1), ∑ i : Fin (n + 1),
        if (((mantaciSplitEquiv n).symm (i, Sum.inl δ')).1).excedanceCount = k
        then (Equiv.Perm.sign (((mantaciSplitEquiv n).symm (i, Sum.inl δ')).1) : ℤ) else 0) =
      -((k : ℤ) * derangExcSigned (n + 1) k +
        if 0 < k then ((n : ℤ) + 2 - (k : ℤ)) * derangExcSigned (n + 1) (k - 1) else 0) := by
    have hrewrite :
        (∑ δ' : derangementFinset (n + 1), ∑ i : Fin (n + 1),
          if (((mantaciSplitEquiv n).symm (i, Sum.inl δ')).1).excedanceCount = k
          then (Equiv.Perm.sign (((mantaciSplitEquiv n).symm (i, Sum.inl δ')).1) : ℤ) else 0) =
        -∑ δ' : derangementFinset (n + 1), ∑ i : Fin (n + 1),
          if (if i < δ'.1 i then δ'.1.excedanceCount else δ'.1.excedanceCount + 1) = k
          then (Equiv.Perm.sign δ'.1 : ℤ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun δ' _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_mantaciSplitEquiv_symm_inl, ← coe_mantaciBranchOneEquiv_symm_apply,
        excedanceCount_mantaciBranchOneEquiv_symm, sign_mantaciBranchOneEquiv_symm]
      split_ifs <;> simp
    rw [hrewrite]
    simp_rw [sum_branchOne_fiber, Finset.sum_add_distrib]
    have hs1 :
        (∑ δ' : derangementFinset (n + 1),
          if δ'.1.excedanceCount = k then (k : ℤ) * (Equiv.Perm.sign δ'.1 : ℤ) else 0) =
        (k : ℤ) * derangExcSigned (n + 1) k := by
      rw [derangExcSigned_eq_sum_ite, ← Finset.sum_coe_sort (derangementFinset (n + 1)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ' _ ↦ ?_; split_ifs <;> ring
    have hs2 :
        (∑ δ' : derangementFinset (n + 1),
          if 0 < k ∧ δ'.1.excedanceCount = k - 1
          then ((n : ℤ) + 2 - (k : ℤ)) * (Equiv.Perm.sign δ'.1 : ℤ) else 0) =
        if 0 < k then ((n : ℤ) + 2 - (k : ℤ)) * derangExcSigned (n + 1) (k - 1) else 0 := by
      by_cases hk0 : 0 < k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h), derangExcSigned_eq_sum_ite,
          ← Finset.sum_coe_sort (derangementFinset (n + 1)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ' _ ↦ ?_
        by_cases hkm : δ'.1.excedanceCount = k - 1 <;> simp [hk0, hkm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
        exact Finset.sum_eq_zero fun δ' _ ↦ by simp [hk0]
    rw [hs1, hs2]
  have hb2 :
      (∑ δ'' : derangementFinset n, ∑ i : Fin (n + 1),
        if (((mantaciSplitEquiv n).symm (i, Sum.inr δ'')).1).excedanceCount = k
        then (Equiv.Perm.sign (((mantaciSplitEquiv n).symm (i, Sum.inr δ'')).1) : ℤ) else 0) =
      -(if 0 < k then ((n : ℤ) + 1) * derangExcSigned n (k - 1) else 0) := by
    by_cases hk0 : 0 < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h), derangExcSigned_eq_sum_ite,
        ← Finset.sum_coe_sort (derangementFinset n), Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun δ'' _ ↦ ?_
      have hconst :
          (∑ i : Fin (n + 1),
            if (((mantaciSplitEquiv n).symm (i, Sum.inr δ'')).1).excedanceCount = k
            then (Equiv.Perm.sign (((mantaciSplitEquiv n).symm (i, Sum.inr δ'')).1) : ℤ) else 0) =
          ∑ _ : Fin (n + 1),
            (if δ''.1.excedanceCount = k - 1 then -(Equiv.Perm.sign δ''.1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coe_mantaciSplitEquiv_symm_inr, ← coe_mantaciBranchTwoEquiv_symm_apply,
          excedanceCount_mantaciBranchTwoEquiv_symm, sign_mantaciBranchTwoEquiv_symm]
        have heq : (δ''.1.excedanceCount + 1 = k) ↔ (δ''.1.excedanceCount = k - 1) := by omega
        by_cases h1 : δ''.1.excedanceCount + 1 = k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (heq.mp h1) h)]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (mt heq.mpr h1))]
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hc : δ''.1.excedanceCount = k - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]; push_cast; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), neg_zero]
      refine Finset.sum_eq_zero fun δ'' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coe_mantaciSplitEquiv_symm_inr, ← coe_mantaciBranchTwoEquiv_symm_apply,
        excedanceCount_mantaciBranchTwoEquiv_symm, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hb1, hb2]; ring

private lemma derangExcSigned_closed_step (m' k : ℕ)
    (ih1 : derangExcSigned (m' + 2) k =
      if 1 ≤ k ∧ k ≤ m' + 1 then (-1 : ℤ) ^ (m' + 3) else 0)
    (ih2 : derangExcSigned (m' + 2) (k - 1) =
      if 1 ≤ k - 1 ∧ k - 1 ≤ m' + 1 then (-1 : ℤ) ^ (m' + 3) else 0)
    (ih3 : derangExcSigned (m' + 1) (k - 1) =
      if 1 ≤ k - 1 ∧ k - 1 ≤ m' then (-1 : ℤ) ^ (m' + 2) else 0) :
    derangExcSigned (m' + 3) k =
      if 1 ≤ k ∧ k ≤ m' + 2 then (-1 : ℤ) ^ (m' + 4) else 0 := by
  rw [derangExcSigned_rec (m' + 1) k, ih1, ih2, ih3]
  have hexp1 : (-1 : ℤ) ^ (m' + 3) = -((-1 : ℤ) ^ (m' + 2)) := by rw [pow_succ _ (m' + 2)]; ring
  have hexp2 : (-1 : ℤ) ^ (m' + 4) = (-1 : ℤ) ^ (m' + 2) := by
    rw [pow_add _ (m' + 2) 2, neg_one_sq, mul_one]
  rw [hexp1, hexp2]
  rcases eq_or_ne k 0 with rfl | _
  · simp
  rcases eq_or_ne k 1 with rfl | _
  · split_ifs <;> omega
  rcases eq_or_ne k (m' + 2) with rfl | _ <;>
    (split_ifs <;> first | omega | (push_cast; ring))

private lemma derangExcSigned_closed (n k : ℕ) :
    derangExcSigned n k =
      if n = 0 then (if k = 0 then 1 else 0)
      else if 1 ≤ k ∧ k ≤ n - 1 then (-1 : ℤ) ^ (n + 1) else 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rcases n with _ | _ | _ | m'
    · rw [derangExcSigned, (by decide : derangementFinset 0 = {1})]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp only [↓reduceIte, Finset.filter_singleton]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk)]; simp [hk]
    · have hcard : derangementFinset 1 = ∅ := by
        ext δ; simp only [mem_derangementFinset_iff, Equiv.Perm.mem_derangements,
          Finset.notMem_empty, iff_false, not_forall, not_not]
        exact ⟨0, Subsingleton.elim _ _⟩
      rw [derangExcSigned, hcard, Finset.filter_empty, Finset.sum_empty]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    · rw [derangExcSigned_rec 0 k, ih 1 (by omega) k, ih 1 (by omega) (k - 1),
        ih 0 (by omega) (k - 1)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.one_ne_zero, Nat.sub_self]
          split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      refine derangExcSigned_closed_step m' k ?_ ?_ ?_
      · have h := ih (m' + 2) (by omega) k
        rwa [ite_eq_right_iff.mpr (fun h' ↦ by omega)] at h
      · have h := ih (m' + 2) (by omega) (k - 1)
        rwa [ite_eq_right_iff.mpr (fun h' ↦ by omega)] at h
      · have h := ih (m' + 1) (by omega) (k - 1)
        rwa [ite_eq_right_iff.mpr (fun h' ↦ by omega)] at h

/-- Mantaci--Rakotondrajao signed excedance identity: for $n \ge 2$ and $1 \le k \le n - 1$,
$d_{n,k}^e - d_{n,k}^o = (-1)^{n+1}$. -/
theorem evenDerangExcedanceCount_sub_oddDerangExcedanceCount {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (evenDerangExcedanceCount n k : ℤ) - (oddDerangExcedanceCount n k : ℤ) =
      (-1 : ℤ) ^ (n + 1) := by
  rw [← derangExcSigned_eq_sub, derangExcSigned_closed]
  have hne : n ≠ 0 := by omega
  have hr : 1 ≤ k ∧ k ≤ n - 1 := ⟨hk1, hk2⟩
  simp [hne, hr]

/-- Mantaci--Rakotondrajao signed excedance identity in the subtraction order
$d_{n,k}^o - d_{n,k}^e = (-1)^n$ for $n \ge 2$ and $1 \le k \le n - 1$. -/
theorem oddDerangExcedanceCount_sub_evenDerangExcedanceCount {n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (oddDerangExcedanceCount n k : ℤ) - (evenDerangExcedanceCount n k : ℤ) =
      (-1 : ℤ) ^ n := by
  have h := evenDerangExcedanceCount_sub_oddDerangExcedanceCount hn hk1 hk2
  have hneg : (oddDerangExcedanceCount n k : ℤ) - (evenDerangExcedanceCount n k : ℤ) =
      -((evenDerangExcedanceCount n k : ℤ) - (oddDerangExcedanceCount n k : ℤ)) := by ring
  rw [hneg, h, pow_succ]
  ring

/-- Signed PAD excedance difference: for $n \ge 4$ and $2 \le k \le n - 2$,
$\mathfrak{f}_{n, k} = \mathfrak{d}_{n, k}^e - \mathfrak{d}_{n, k}^o =
(-1)^n \min(k - 1, n - (k + 1))$. -/
theorem evenPadExcedanceCount_sub_oddPadExcedanceCount {n k : ℕ} (hn : 4 ≤ n)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ n - 2) :
    (evenPadExcedanceCount n k : ℤ) - (oddPadExcedanceCount n k : ℤ) =
      (-1 : ℤ) ^ n * ((min (k - 1) (n - (k + 1)) : ℕ) : ℤ) := by
  suffices hlow : ∀ m : ℕ, 2 ≤ m → m ≤ n / 2 →
      (evenPadExcedanceCount n m : ℤ) - (oddPadExcedanceCount n m : ℤ) =
        (-1 : ℤ) ^ n * (((m - 1 : ℕ) : ℤ)) by
    by_cases hk_le : k ≤ n / 2
    · have hmin : min (k - 1) (n - (k + 1)) = k - 1 := by omega
      rw [hmin]; exact hlow k hk_lo hk_le
    · rw [evenPadExcedanceCount_symm (by omega), oddPadExcedanceCount_symm (by omega)]
      have hmin : min (k - 1) (n - (k + 1)) = n - k - 1 := by omega
      rw [hmin]; exact hlow (n - k) (by omega) (by omega)
  intro m hm2 hm_le
  rw [evenPadExcedanceCount_eq_sum hn hm2, oddPadExcedanceCount_eq_sum hn hm2]
  push_cast
  rw [← Finset.sum_sub_distrib,
    show (∑ i ∈ Finset.Ico 1 m, _) = ∑ _ ∈ Finset.Ico 1 m, (-1 : ℤ) ^ n from
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        calc _ = ((evenDerangExcedanceCount ((n + 1) / 2) i : ℤ) -
                    (oddDerangExcedanceCount ((n + 1) / 2) i : ℤ)) *
                  ((evenDerangExcedanceCount (n / 2) (m - i) : ℤ) -
                    (oddDerangExcedanceCount (n / 2) (m - i) : ℤ)) := by ring
          _ = (-1 : ℤ) ^ ((n + 1) / 2 + 1) * (-1 : ℤ) ^ (n / 2 + 1) := by
                rw [evenDerangExcedanceCount_sub_oddDerangExcedanceCount (by omega) hi.1 (by omega),
                  evenDerangExcedanceCount_sub_oddDerangExcedanceCount (by omega) (by omega)
                    (by omega)]
          _ = (-1 : ℤ) ^ n := by
                rw [← pow_add, (by omega : (n + 1) / 2 + 1 + (n / 2 + 1) = n + 2),
                  pow_add, neg_one_sq, mul_one],
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]

/-- At $n = 8, k = 3$, the signed PAD excedance difference satisfies $\mathfrak{f}_{8, 3} = 2$,
whereas $(-1)^8 \max(3 - 1, 8 - (3 + 1)) = 4 \ne 2$. -/
theorem padExcedanceDiff_eight_three_ne_max :
    (evenPadExcedanceCount 8 3 : ℤ) - (oddPadExcedanceCount 8 3 : ℤ) = 2 ∧
      (2 : ℤ) ≠ (-1 : ℤ) ^ 8 * ((max (3 - 1) (8 - (3 + 1)) : ℕ) : ℤ) := by
  have h := evenPadExcedanceCount_sub_oddPadExcedanceCount (n := 8) (k := 3) (by omega) (by omega)
    (by omega)
  have he : (-1 : ℤ) ^ 8 * ((min (3 - 1) (8 - (3 + 1)) : ℕ) : ℤ) = 2 := by decide
  rw [he] at h
  exact ⟨h, by decide⟩

private lemma sum_derangExcedanceCount (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), derangExcedanceCount n k = numDerangements n := by
  simp_rw [derangExcedanceCount_def]
  rw [← Finset.card_biUnion]
  · rw [← card_derangementFinset]; congr 1; ext δ
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h1, _⟩ ↦ h1, fun hδ ↦
      ⟨δ.excedanceCount, by have := δ.excedanceCount_le_pred; omega, hδ, rfl⟩⟩
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun δ h1 h2 ↦
      hij (by rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2])

private lemma derangExcedanceCount_symm {n k : ℕ} (hk : k ≤ n) :
    derangExcedanceCount n k = derangExcedanceCount n (n - k) := by
  rw [derangExcedanceCount_def, derangExcedanceCount_def,
    card_filter_eq_card_subtype, card_filter_eq_card_subtype]
  let invMap {a b : ℕ} (hab : a + b = n)
      (x : {δ : Equiv.Perm (Fin n) // δ ∈ derangementFinset n ∧ δ.excedanceCount = a}) :
      {δ : Equiv.Perm (Fin n) // δ ∈ derangementFinset n ∧ δ.excedanceCount = b} :=
    ⟨x.1⁻¹, mem_derangementFinset_iff.mpr
      ((Equiv.Perm.inv_mem_derangements_iff x.1).mpr (mem_derangementFinset_iff.mp x.2.1)), by
      have hsum := excedanceCount_add_excedanceCount_inv (mem_derangementFinset_iff.mp x.2.1)
      have hx := x.2.2; omega⟩
  exact Fintype.card_congr
    { toFun := invMap (by omega)
      invFun := invMap (by omega)
      left_inv := fun ⟨δ, _, _⟩ ↦ Subtype.ext (inv_inv δ)
      right_inv := fun ⟨δ, _, _⟩ ↦ Subtype.ext (inv_inv δ) }

private lemma derangExcedanceCount_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    derangExcedanceCount n k = 0 := by
  rw [derangExcedanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro δ hδ hexc
  have h1 := one_le_excedanceCount_of_mem_derangements hn (mem_derangementFinset_iff.mp hδ)
  omega

private lemma evenDerangExcedanceCount_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    evenDerangExcedanceCount n k = 0 := by
  have h := derangExcedanceCount_eq_zero_of_ge hn hk
  rw [derangExcedanceCount_eq_even_add_odd] at h
  omega

private lemma oddDerangExcedanceCount_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    oddDerangExcedanceCount n k = 0 := by
  have h := derangExcedanceCount_eq_zero_of_ge hn hk
  rw [derangExcedanceCount_eq_even_add_odd] at h
  omega

private lemma derangExcedanceCount_n_one (n : ℕ) (hn : 2 ≤ n) :
    derangExcedanceCount n 1 = 1 := by
  rw [derangExcedanceCount_def, Finset.card_eq_one]
  let cyc : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j ↦ by
        ext; dsimp
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have hsub : n - 1 + 1 = n := by omega
          simp [hj0, Nat.mod_eq_of_lt (by omega : n - 1 < n), hsub]
        · have h1 : j.val + n - 1 = (j.val - 1) + n := by omega
          have h2 : (j.val - 1) + 1 = j.val := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < n), h2,
            Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j ↦ by
        ext; dsimp
        by_cases hj : j.val + 1 = n
        · simp [hj, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
        · have h1 : j.val + 1 + n - 1 = j.val + n := by omega
          rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n), h1, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt] }
  have hcyc_val : ∀ j : Fin n, (cyc j).val = if j.val = 0 then n - 1 else j.val - 1 := by
    intro j; dsimp [cyc]
    split_ifs with hj0
    · simp [hj0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    · have h1 : j.val + n - 1 = (j.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hcyc_der : cyc ∈ derangementFinset n := by
    rw [mem_derangementFinset_iff, Equiv.Perm.mem_derangements]
    intro j hj; have hv := congrArg Fin.val hj; rw [hcyc_val] at hv; split_ifs at hv <;> omega
  have hcyc_exc : cyc.excedanceSet = {⟨0, by omega⟩} := by
    ext j; simp only [Equiv.Perm.mem_excedanceSet_iff, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def, hcyc_val]; split_ifs <;> omega
  refine ⟨cyc, ?_⟩
  ext δ
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hmem, hexc⟩ ↦ ?_, fun h ↦ by
    subst h
    exact ⟨hcyc_der, by rw [Equiv.Perm.excedanceCount_def, hcyc_exc, Finset.card_singleton]⟩⟩
  have hder := Equiv.Perm.mem_derangements.mp (mem_derangementFinset_iff.mp hmem)
  have h0gt : (⟨0, by omega⟩ : Fin n) < δ ⟨0, by omega⟩ := by
    have hne := hder ⟨0, by omega⟩
    have h0ne : (δ ⟨0, by omega⟩).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    change 0 < (δ ⟨0, by omega⟩).val; omega
  have hexset : δ.excedanceSet = {⟨0, by omega⟩} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(Equiv.Perm.mem_excedanceSet_iff δ _).mpr h0gt, fun x hx ↦
        Finset.card_le_one.mp (by rw [← Equiv.Perm.excedanceCount_def]; omega) x hx _
          ((Equiv.Perm.mem_excedanceSet_iff δ _).mpr h0gt)⟩
  have hnonexc : ∀ j : Fin n, 0 < j.val → (δ j).val < j.val := by
    intro j hj
    have hjnot : j ∉ δ.excedanceSet := by
      rw [hexset, Finset.mem_singleton, Fin.ext_iff]; exact Nat.ne_of_gt hj
    rw [Equiv.Perm.mem_excedanceSet_iff] at hjnot
    have hvne : (δ j).val ≠ j.val := fun hv ↦ hder j (Fin.ext hv)
    have hnotlt : ¬ j.val < (δ j).val := hjnot; omega
  have hstep : ∀ m : ℕ, ∀ hm : m < n, 0 < m → (δ ⟨m, hm⟩).val = m - 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hm hpos
      have hlt : (δ ⟨m, hm⟩).val < m := hnonexc ⟨m, hm⟩ hpos
      have hge : m - 1 ≤ (δ ⟨m, hm⟩).val := by
        by_contra hlt'
        have hprev := ihm ((δ ⟨m, hm⟩).val + 1) (by omega) (by omega) (by omega)
        have hv := congrArg Fin.val (δ.injective (Fin.ext (by rw [hprev]; omega :
          (δ ⟨(δ ⟨m, hm⟩).val + 1, by omega⟩).val = (δ ⟨m, hm⟩).val)))
        have hv' : (δ ⟨m, hm⟩).val + 1 = m := by simpa using hv
        omega
      omega
  have h0eq : (δ ⟨0, by omega⟩).val = n - 1 := by
    by_contra hne
    have hlt : (δ ⟨0, by omega⟩).val < n - 1 := by have := (δ ⟨0, by omega⟩).isLt; omega
    have hprev := hstep ((δ ⟨0, by omega⟩).val + 1) (by omega) (by omega)
    have hv := congrArg Fin.val (δ.injective (Fin.ext (by rw [hprev]; omega :
      (δ ⟨(δ ⟨0, by omega⟩).val + 1, by omega⟩).val = (δ ⟨0, by omega⟩).val)))
    simp at hv
  ext j; rw [hcyc_val]
  split_ifs with hj0
  · have hjz : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hjz, h0eq]
  · exact hstep j.val j.isLt (Nat.pos_of_ne_zero hj0)

/-- Base PAD excedance evaluation at $n = 4, k = 2$:
$\mathfrak{d}_{4, 2} = 1$, $\mathfrak{d}_{4, 2}^e = 1$, $\mathfrak{d}_{4, 2}^o = 0$. -/
theorem padExcedanceCount_four_two :
    padExcedanceCount 4 2 = 1 ∧
      evenPadExcedanceCount 4 2 = 1 ∧ oddPadExcedanceCount 4 2 = 0 := by
  decide

/-- Counterexample witnessing the `n - k + i` upper-branch index typo for total PAD excedances at
$n = 7, k = 4$: $\mathfrak{d}_{7, 4} = 8$, whereas the printed upper-branch expression
$\sum_{i=1}^{7 - 4 - 1} d_{4, i} d_{3, 7 - 4 + i}$ equals $0$. -/
theorem padExcedanceCount_seven_four :
    padExcedanceCount 7 4 = 8 ∧
      ∑ i ∈ Finset.Ico 1 (7 - 4),
        derangExcedanceCount ((7 + 1) / 2) i * derangExcedanceCount (7 / 2) (7 - 4 + i) = 0 := by
  have h := padExcedanceCount_eq_sum_upper (n := 7) (k := 4) (by omega) (by omega)
  have hIco : Finset.Ico 1 (7 - 4) = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide)] at h
  have hd31 : derangExcedanceCount 3 1 = 1 := derangExcedanceCount_n_one 3 (by omega)
  have hd32 : derangExcedanceCount 3 2 = 1 := by
    rw [derangExcedanceCount_symm (n := 3) (k := 2) (by omega)]; exact hd31
  have hd41 : derangExcedanceCount 4 1 = 1 := derangExcedanceCount_n_one 4 (by omega)
  have hd43 : derangExcedanceCount 4 3 = 1 := by
    rw [derangExcedanceCount_symm (n := 4) (k := 3) (by omega)]; exact hd41
  have hd4sum := sum_derangExcedanceCount 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd4sum
  have hd4_num : numDerangements 4 = 9 := by decide
  rw [derangExcedanceCount_zero_of_one_le (n := 4) (by omega),
    derangExcedanceCount_eq_zero_of_ge (n := 4) (k := 4) (by omega) (by omega),
    hd41, hd43, hd4_num] at hd4sum
  have hd42 : derangExcedanceCount 4 2 = 7 := by omega
  refine ⟨by simpa [hd41, hd42, hd31, hd32] using h, Finset.sum_eq_zero fun i hi ↦ ?_⟩
  rw [Finset.mem_Ico] at hi
  rw [derangExcedanceCount_eq_zero_of_ge (n := 7 / 2) (k := 7 - 4 + i) (by omega) (by omega),
    mul_zero]

/-- Counterexample witnessing the `n - k + i` upper-branch index typo for even PAD excedances at
$n = 7, k = 4$: $\mathfrak{d}_{7, 4}^e = 3$, whereas the printed upper-branch expression
$\sum_{i=1}^{7 - 4 - 1} (d_{4, i}^e d_{3, 7 - 4 + i}^e + d_{4, i}^o d_{3, 7 - 4 + i}^o)$
equals $0$. -/
theorem evenPadExcedanceCount_seven_four :
    evenPadExcedanceCount 7 4 = 3 ∧
      ∑ i ∈ Finset.Ico 1 (7 - 4),
        (evenDerangExcedanceCount ((7 + 1) / 2) i *
            evenDerangExcedanceCount (7 / 2) (7 - 4 + i) +
          oddDerangExcedanceCount ((7 + 1) / 2) i *
            oddDerangExcedanceCount (7 / 2) (7 - 4 + i)) = 0 := by
  have htot : evenPadExcedanceCount 7 4 + oddPadExcedanceCount 7 4 = 8 := by
    rw [← padExcedanceCount_eq_even_add_odd, padExcedanceCount_seven_four.1]
  have hdiff := evenPadExcedanceCount_sub_oddPadExcedanceCount (n := 7) (k := 4)
    (by omega) (by omega) (by omega)
  have hrhs : (-1 : ℤ) ^ 7 * ((min (4 - 1) (7 - (4 + 1)) : ℕ) : ℤ) = -2 := by decide
  rw [hrhs] at hdiff
  refine ⟨by omega, Finset.sum_eq_zero fun i hi ↦ ?_⟩
  rw [Finset.mem_Ico] at hi
  rw [evenDerangExcedanceCount_eq_zero_of_ge (n := 7 / 2) (k := 7 - 4 + i) (by omega) (by omega),
    oddDerangExcedanceCount_eq_zero_of_ge (n := 7 / 2) (k := 7 - 4 + i) (by omega) (by omega)]
  simp

/-- Counterexample witnessing the `n - k + i` upper-branch index typo for odd PAD excedances at
$n = 7, k = 4$: $\mathfrak{d}_{7, 4}^o = 5$, whereas the printed upper-branch expression
$\sum_{i=1}^{7 - 4 - 1} (d_{4, i}^e d_{3, 7 - 4 + i}^o + d_{4, i}^o d_{3, 7 - 4 + i}^e)$
equals $0$. -/
theorem oddPadExcedanceCount_seven_four :
    oddPadExcedanceCount 7 4 = 5 ∧
      ∑ i ∈ Finset.Ico 1 (7 - 4),
        (evenDerangExcedanceCount ((7 + 1) / 2) i *
            oddDerangExcedanceCount (7 / 2) (7 - 4 + i) +
          oddDerangExcedanceCount ((7 + 1) / 2) i *
            evenDerangExcedanceCount (7 / 2) (7 - 4 + i)) = 0 := by
  have htot : evenPadExcedanceCount 7 4 + oddPadExcedanceCount 7 4 = 8 := by
    rw [← padExcedanceCount_eq_even_add_odd, padExcedanceCount_seven_four.1]
  have hdiff := evenPadExcedanceCount_sub_oddPadExcedanceCount (n := 7) (k := 4)
    (by omega) (by omega) (by omega)
  have hrhs : (-1 : ℤ) ^ 7 * ((min (4 - 1) (7 - (4 + 1)) : ℕ) : ℤ) = -2 := by decide
  rw [hrhs] at hdiff
  refine ⟨by omega, Finset.sum_eq_zero fun i hi ↦ ?_⟩
  rw [Finset.mem_Ico] at hi
  rw [oddDerangExcedanceCount_eq_zero_of_ge (n := 7 / 2) (k := 7 - 4 + i) (by omega) (by omega),
    evenDerangExcedanceCount_eq_zero_of_ge (n := 7 / 2) (k := 7 - 4 + i) (by omega) (by omega)]
  simp

end Papers.arxiv_2101_09125
