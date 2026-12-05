module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import Papers.arxiv_2112_02909.Defs
public import Papers.arxiv_2112_02909.LocalBarrier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_02909.Bottlegraphs
import Papers.arxiv_2112_02909.Properties

/-!
# Motivating Examples for Ordered Graph Tilings

Formalization of optimal bottlegraphs and Section 3 (`Motivating examples`) of Andrea Freschi and
Andrew Treglown (*Dirac-type results for tilings and coverings in ordered graphs*,
`arXiv:2112.02909`), including the inline TikZ diagrams (`\label{fig:1}` and `\label{fig:2}`),
under standard Lean axioms.

## Main declarations

- `IsOptimalBottlegraph`, `isOptimalBottlegraph_def`, `isOptimalBottlegraph_iff`.
- `example1Graph`, `example1PartSize`, `example1ExtremalSizes`, `example1ExtremalGraph`,
  `minDegree_example1ExtremalGraph`, `minDegree_example1ExtremalGraph_ge`,
  `example1_spaceBarrier_eqAB2`, `example1_spaceBarrier_eqAB1`,
  `not_hasPerfectOrderedTiling_example1ExtremalGraph`, `example1ExtremalGraph_divisible_extremal`.
- `example2Graph`, `edgeFinset_example2Graph_four_three`, `example2BottleSizes`,
  `isSimpleBottlegraph_example2Graph`, `intervalChromaticNumber_example2Graph`,
  `orderedCriticalChromaticNumber_example2Graph_le`, `hasLocalBarrier_example2Graph`.
- `example3Graph`, `edgeFinset_example3Graph_four_two`, `example3BottleSizes`,
  `isSimpleBottlegraph_example3Graph`, `intervalChromaticNumber_example3Graph`,
  `orderedCriticalChromaticNumber_example3Graph`, `isOptimalBottlegraph_example3Graph`,
  `not_hasLocalBarrier_example3Graph`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- Definition 1.5 (line 198): `IsOptimalBottlegraph`.
- Section 3.1 (`\label{example1}`, lines 660–691).
- Section 3.2 (`\label{example2}`, lines 707–742).
- Section 3.3 (`\label{example3}`, lines 743–790).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2112_02909

/-! ### 1. Optimal bottlegraphs and shared bottlegraph helpers -/

/-- A bottlegraph with part sizes `sizes : Fin k → ℕ` of an ordered graph `H` on `Fin h` is
*optimal* if its critical chromatic number equals `H.orderedCriticalChromaticNumber`. -/
def IsOptimalBottlegraph {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) : Prop :=
  H.IsBottlegraph sizes ∧ (completeMultipartiteGraph
    (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber = H.orderedCriticalChromaticNumber
theorem isOptimalBottlegraph_def {h k : ℕ} (H : SimpleGraph (Fin h)) (sizes : Fin k → ℕ) :
    IsOptimalBottlegraph H sizes = (H.IsBottlegraph sizes ∧ (completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
        H.orderedCriticalChromaticNumber) := by rfl
@[simp, grind =]
theorem isOptimalBottlegraph_iff {h k : ℕ} {H : SimpleGraph (Fin h)} {sizes : Fin k → ℕ} :
    IsOptimalBottlegraph H sizes ↔ H.IsBottlegraph sizes ∧ (completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
        H.orderedCriticalChromaticNumber := by rfl

private lemma monotone_chain_color_ge {h r m : ℕ} {H : SimpleGraph (Fin h)} {c : Fin h → Fin m}
    (hc : H.IsMonotoneIntervalColoring c) (f : ∀ s, s < r → Fin h)
    (hstep : ∀ s (hs : s + 1 < r), f s (Nat.lt_of_succ_lt hs) < f (s + 1) hs ∧
      H.Adj (f s (Nat.lt_of_succ_lt hs)) (f (s + 1) hs)) :
    ∀ (s : ℕ) (hs : s < r), (c (f 0 (Nat.zero_lt_of_lt hs))).1 + s ≤ (c (f s hs)).1
  | 0, _ => by omega
  | s + 1, hs => by
    obtain ⟨hlt, hadj⟩ := hstep s hs; have := hc.1 hlt.le
    have : (c (f s _)).1 ≠ (c (f (s + 1) hs)).1 := fun hEq ↦ hc.2 hadj (Fin.ext hEq)
    have := monotone_chain_color_ge hc f hstep s (Nat.lt_of_succ_lt hs); omega
private lemma le_intervalChromaticNumber_of_monotone_chain {h r : ℕ} (hr : 1 ≤ r)
    {H : SimpleGraph (Fin h)} (f : ∀ s, s < r → Fin h)
    (hstep : ∀ s (hs : s + 1 < r), f s (Nat.lt_of_succ_lt hs) < f (s + 1) hs ∧
      H.Adj (f s (Nat.lt_of_succ_lt hs)) (f (s + 1) hs)) : r ≤ H.intervalChromaticNumber := by
  rw [le_intervalChromaticNumber_iff]; intro m hm
  obtain ⟨c, hc⟩ := intervalColorable_iff_exists_isMonotoneIntervalColoring.mp hm
  have := monotone_chain_color_ge hc f hstep (r - 1) (by omega)
  have := (c (f (r - 1) (by omega))).isLt; omega

private lemma sum_bottlePerm {r k c : ℕ} {s' : Fin r → ℕ} (p : Fin r) (hp : s' p = c)
    (hrest : ∀ j : Fin r, j ≠ p → s' j = k) : ∑ j : Fin r, s' j = (r - 1) * k + c := by
  have : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos p).ne'
  rw [← add_sum_erase _ _ (mem_univ p), hp,
    sum_congr rfl (fun j hj ↦ hrest j (mem_erase.mp hj).1 : ∀ j ∈ univ.erase p, s' j = k),
    sum_const, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, smul_eq_mul]; omega
private lemma isSimpleBottlegraph_of_bottleSizes {r k d : ℕ} (hr : 2 ≤ r) (hdk : d + 1 ≤ k)
    {H : SimpleGraph (Fin ((r - 1) * k + (d + 1)))} {sizes : Fin r → ℕ}
    (hdef : ∀ i : Fin r, sizes i = if i.1 < r - 1 then k else d + 1)
    (hadj : ∀ (s' : Fin r → ℕ) (hsum : (r - 1) * k + (d + 1) = ∑ j : Fin r, s' j),
      (∀ j, 0 < s' j) → (∀ m : Fin r, ∀ w : Fin ((r - 1) * k + (d + 1)), w.1 = m.1 * k + d →
        intervalPart s' (Fin.cast hsum w) = m) → ∀ u v, H.Adj u v →
        intervalPart s' (Fin.cast hsum u) ≠ intervalPart s' (Fin.cast hsum v)) :
    H.IsSimpleBottlegraph sizes := by
  rw [isSimpleBottlegraph_iff]
  refine ⟨by omega, fun i ↦ by rw [hdef]; split_ifs <;> omega, fun σ ↦ ?_⟩
  let p : Fin r := σ.symm ⟨r - 1, by omega⟩; let s' : Fin r → ℕ := fun i ↦ sizes (σ i)
  have hp : s' p = d + 1 := by simp [s', p, hdef]
  have hrest : ∀ j : Fin r, j ≠ p → s' j = k := fun j hj ↦ by
    have : (σ j).1 ≠ r - 1 := fun hEq ↦
      hj (by dsimp [p]; rw [← (Fin.ext hEq : σ j = ⟨r - 1, _⟩), σ.symm_apply_apply])
    simp [s', hdef, show (σ j).1 < r - 1 by have := (σ j).isLt; omega]
  have hsum : (r - 1) * k + (d + 1) = ∑ j : Fin r, s' j := (sum_bottlePerm p hp hrest).symm
  have hpos : ∀ j : Fin r, 0 < s' j := fun j ↦ by
    by_cases h : j = p <;> [rw [h, hp]; rw [hrest j h]] <;> omega
  have hcard_lt : ∀ m : Fin r, #(univ.filter (· < m)) = m.1 := fun m ↦ by
    rw [show univ.filter (· < m) = univ.map ⟨fun a : Fin m.1 ↦ ⟨a.1, a.2.trans m.2⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.lt_def]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩,
      card_map, card_univ, Fintype.card_fin]
  have hpt : ∀ m : Fin r, ∀ w : Fin ((r - 1) * k + (d + 1)), w.1 = m.1 * k + d →
      intervalPart s' (Fin.cast hsum w) = m := fun m w hw ↦ by
    have hpre : intervalPrefixSum s' m = if m ≤ p then m.1 * k else (m.1 - 1) * k + (d + 1) := by
      rw [intervalPrefixSum_def]; split_ifs with hle
      · rw [sum_congr rfl (fun j hj ↦ hrest j (ne_of_lt ((mem_filter.mp hj).2.trans_le hle)) :
          ∀ j ∈ univ.filter (· < m), s' j = k), sum_const, hcard_lt m, smul_eq_mul]
      · have hp_mem : p ∈ univ.filter (· < m) := mem_filter.mpr ⟨mem_univ p, lt_of_not_ge hle⟩
        rw [← add_sum_erase _ _ hp_mem, hp, sum_congr rfl (fun j hj ↦ hrest j (mem_erase.mp hj).1 :
          ∀ j ∈ (univ.filter (· < m)).erase p, s' j = k), sum_const, card_erase_of_mem hp_mem,
          hcard_lt m, smul_eq_mul]; omega
    rw [intervalPart_eq_iff, hpre]; change _ ≤ w.1 ∧ w.1 < _; rw [hw]; split_ifs with hmp
    · rcases eq_or_lt_of_le hmp with rfl | hlt <;> [rw [hp]; rw [hrest m (ne_of_lt hlt)]] <;> omega
    · have hpm := lt_of_not_ge hmp; rw [hrest m hpm.ne']
      have : (m.1 - 1) * k + k = m.1 * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.one_le_of_lt hpm)]
      omega
  let e := Fin.castOrderIso hsum
  let f : H.OrderedCopy (orderedCompleteMultipartite s') :=
    OrderedCopy.ofStrictMono e e.strictMono fun huv ↦ hadj s' hsum hpos hpt _ _ huv
  have hrng : Set.range f = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ ⟨e.symm y, show f (e.symm y) = y from e.apply_symm_apply y⟩
  exact hasPerfectOrderedTiling_iff.mpr
    (HasPerfectOrderedTilingOn.of_spansOrderedCopy ⟨f, by simpa using hrng⟩)
private lemma criticalChromaticNumber_bottleSizes_aux {r k c : ℕ} (hr : 2 ≤ r) (hc0 : 0 < c)
    (hck : c ≤ k) (sizes : Fin r → ℕ)
    (hdef : ∀ i : Fin r, sizes i = if i.1 < r - 1 then k else c) :
    (completeMultipartiteGraph (fun i : Fin r ↦ Fin (sizes i))).criticalChromaticNumber =
      (r - 1 : ℝ) + (c : ℝ) / (k : ℝ) := by
  let i₀ : Fin r := ⟨r - 1, by omega⟩; have hi₀ : sizes i₀ = c := by rw [hdef]; simp [i₀]
  have hrest : ∀ i : Fin r, i ≠ i₀ → sizes i = k := fun i hi ↦ by
    have : i.1 ≠ r - 1 := fun hEq ↦ hi (Fin.ext hEq)
    rw [hdef]; simp [show i.1 < r - 1 by have := i.isLt; omega]
  rw [criticalChromaticNumber_completeMultipartite_bottlegraph hr i₀ sizes (hc0.trans_le hck)
    (hi₀ ▸ hc0) (hi₀ ▸ hck) hrest]
  have hcast : ((∑ i : Fin r, sizes i : ℕ) : ℝ) = (((r - 1) * k + c : ℕ) : ℝ) := by
    exact_mod_cast sum_bottlePerm i₀ hi₀ hrest
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one] at hcast
  rw [hcast]; field_simp [Nat.cast_ne_zero.mpr (hc0.trans_le hck).ne']

/-! ### 2. Subsection 3.1: Complete `3`-partite `![ℓ, 1, ℓ]` and space-barrier extremal graph -/

/-- The complete `3`-partite ordered graph `H` with consecutive part sizes `ℓ, 1, ℓ`. -/
def example1Graph (ℓ : ℕ) : SimpleGraph (Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i)) :=
  orderedCompleteMultipartite ![ℓ, 1, ℓ]
theorem example1Graph_def (ℓ : ℕ) :
    example1Graph ℓ = orderedCompleteMultipartite ![ℓ, 1, ℓ] := by rfl
@[simp, grind =]
theorem example1Graph_adj (ℓ : ℕ) (u v : Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i)) :
    (example1Graph ℓ).Adj u v ↔ intervalPart ![ℓ, 1, ℓ] u ≠ intervalPart ![ℓ, 1, ℓ] v := by rfl
/-- Decidable adjacency for `example1Graph ℓ`. -/
instance instDecidableRelExample1GraphAdj (ℓ : ℕ) : DecidableRel (example1Graph ℓ).Adj :=
  fun u v ↦ decidable_of_iff' _ (example1Graph_adj ℓ u v)
private lemma sum_example1Sizes (ℓ : ℕ) :
    ∑ i : Fin 3, (![ℓ, 1, ℓ] : Fin 3 → ℕ) i = 2 * ℓ + 1 := by
  simp [Fin.sum_univ_three]; omega
/-- Canonical order isomorphism `Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i) ≃o Fin (2 * ℓ + 1)`. -/
def example1VertexOrderIso (ℓ : ℕ) : Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i) ≃o Fin (2 * ℓ + 1) :=
  Fin.castOrderIso (sum_example1Sizes ℓ)
/-- For `2 ≤ ℓ`, `example1Graph ℓ` has interval chromatic number `3`. -/
theorem intervalChromaticNumber_example1Graph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (example1Graph ℓ).intervalChromaticNumber = 3 := by
  rw [example1Graph_def]
  exact intervalChromaticNumber_orderedCompleteMultipartite_of_pos fun i ↦ by
    fin_cases i <;> simp <;> omega
/-- Exact ordered critical chromatic number `(4 ℓ^2 - 1) / ℓ^2` of `example1Graph ℓ`. -/
theorem orderedCriticalChromaticNumber_example1Graph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (example1Graph ℓ).orderedCriticalChromaticNumber = (4 * (ℓ : ℝ) ^ 2 - 1) / (ℓ : ℝ) ^ 2 := by
  rw [example1Graph_def, orderedCriticalChromaticNumber_orderedCompleteMultipartite_three
    (by omega : 0 < ℓ) one_pos (by omega : 0 < ℓ), threePartiteCritFormula_def]
  have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  rw [Nat.cast_one, min_self, min_eq_left h1ℓ, min_eq_right h1ℓ]
  field_simp [show (ℓ : ℝ) ≠ 0 by positivity]; ring
/-- For `2 ≤ ℓ`, `example1Graph ℓ` satisfies `χ_<(H) < χ_cr^*(H)`. -/
theorem intervalChromaticNumber_lt_orderedCriticalChromaticNumber_example1Graph {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) : ((example1Graph ℓ).intervalChromaticNumber : ℝ) <
      (example1Graph ℓ).orderedCriticalChromaticNumber := by
  rw [intervalChromaticNumber_example1Graph hℓ, orderedCriticalChromaticNumber_example1Graph hℓ]
  have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)]; nlinarith
/-- Large part size `⌊n ℓ^2 / (4 ℓ^2 - 1)⌋ + 1` of the `4`-partite space-barrier extremal graph. -/
def example1PartSize (ℓ n : ℕ) : ℕ := (n * ℓ ^ 2) / (4 * ℓ ^ 2 - 1) + 1
theorem example1PartSize_def (ℓ n : ℕ) :
    example1PartSize ℓ n = (n * ℓ ^ 2) / (4 * ℓ ^ 2 - 1) + 1 := by rfl
/-- Part sizes `![p, p, p, n - 3 * p]` (`p = example1PartSize ℓ n`) of the space-barrier graph. -/
def example1ExtremalSizes (ℓ n : ℕ) : Fin 4 → ℕ :=
  ![example1PartSize ℓ n, example1PartSize ℓ n, example1PartSize ℓ n, n - 3 * example1PartSize ℓ n]
theorem example1ExtremalSizes_def (ℓ n : ℕ) : example1ExtremalSizes ℓ n = ![example1PartSize ℓ n,
    example1PartSize ℓ n, example1PartSize ℓ n, n - 3 * example1PartSize ℓ n] := by rfl
private lemma lt_mul_example1PartSize {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    n * ℓ ^ 2 < (4 * ℓ ^ 2 - 1) * example1PartSize ℓ n := by
  have : 4 ≤ ℓ ^ 2 := by nlinarith
  have := Nat.mod_lt (n * ℓ ^ 2) (by omega : 0 < 4 * ℓ ^ 2 - 1)
  have := Nat.div_add_mod (n * ℓ ^ 2) (4 * ℓ ^ 2 - 1)
  rw [example1PartSize_def, Nat.mul_add, mul_one]; omega
private lemma lt_four_mul_example1PartSize {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    n < 4 * example1PartSize ℓ n :=
  Nat.lt_of_mul_lt_mul_right (a := 4 * ℓ ^ 2 - 1) <|
    calc n * (4 * ℓ ^ 2 - 1) ≤ 4 * (n * ℓ ^ 2) :=
          (Nat.mul_le_mul_left n (Nat.sub_le _ _)).trans_eq (by ring)
      _ < (4 * example1PartSize ℓ n) * (4 * ℓ ^ 2 - 1) :=
          (Nat.mul_lt_mul_of_pos_left (lt_mul_example1PartSize hℓ) (by decide)).trans_eq (by ring)
/-- The fourth part `n - 3 * example1PartSize ℓ n` is nonempty when `2 ≤ ℓ` and `20 ≤ n`. -/
theorem one_le_sub_three_mul_example1PartSize {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    1 ≤ n - 3 * example1PartSize ℓ n := by
  set q := (n * ℓ ^ 2) / (4 * ℓ ^ 2 - 1)
  have hmul : (4 * ℓ ^ 2 - 1) * q ≤ n * ℓ ^ 2 := Nat.mul_div_le (n * ℓ ^ 2) (4 * ℓ ^ 2 - 1)
  have hlt : 3 * (q + 1) < n := by
    by_contra hge
    have hprod : (n - 3) * (4 * ℓ ^ 2 - 1) ≤ 3 * (n * ℓ ^ 2) :=
      (Nat.mul_le_mul_right _ (by omega : n - 3 ≤ 3 * q)).trans
        ((by ring : (3 * q) * (4 * ℓ ^ 2 - 1) = 3 * ((4 * ℓ ^ 2 - 1) * q)).trans_le
          (Nat.mul_le_mul_left 3 hmul))
    zify [show 3 ≤ n by omega, show 1 ≤ 4 * ℓ ^ 2 by nlinarith] at hprod
    nlinarith [sq_nonneg ((ℓ : ℤ) - 2), (by exact_mod_cast hℓ : (2 : ℤ) ≤ ℓ),
      (by exact_mod_cast hn : (20 : ℤ) ≤ n)]
  rw [example1PartSize_def]; change 1 ≤ n - 3 * (q + 1); omega
private lemma three_mul_example1PartSize_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    3 * example1PartSize ℓ n ≤ n := by have := one_le_sub_three_mul_example1PartSize hℓ hn; omega
/-- Strict lower bound `n / 4 < example1PartSize ℓ n` for `2 ≤ ℓ`. -/
theorem div_four_lt_example1PartSize {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    (n : ℝ) / 4 < (example1PartSize ℓ n : ℝ) := by
  linarith [show (n : ℝ) < 4 * (example1PartSize ℓ n : ℝ) from by
    exact_mod_cast lt_four_mul_example1PartSize (n := n) hℓ]
/-- The fourth part of `example1ExtremalGraph ℓ n` has size strictly less than `n / 4`. -/
theorem sub_three_mul_example1PartSize_lt_div_four {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    (n - 3 * example1PartSize ℓ n : ℝ) < (n : ℝ) / 4 ∧
      ((n - 3 * example1PartSize ℓ n : ℕ) : ℝ) < (n : ℝ) / 4 := by
  have hle := three_mul_example1PartSize_le hℓ hn; have := div_four_lt_example1PartSize (n := n) hℓ
  exact ⟨by linarith, by rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
/-- Part sizes of `example1ExtremalGraph ℓ n` sum to `n` whenever `3 * p ≤ n`. -/
theorem sum_example1ExtremalSizes_of_le {ℓ n : ℕ} (hle : 3 * example1PartSize ℓ n ≤ n) :
    ∑ i : Fin 4, example1ExtremalSizes ℓ n i = n := by
  simp [example1ExtremalSizes_def, Fin.sum_univ_four]; omega
/-- Part sizes of `example1ExtremalGraph ℓ n` sum to `n` for `2 ≤ ℓ` and `20 ≤ n`. -/
theorem sum_example1ExtremalSizes {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    ∑ i : Fin 4, example1ExtremalSizes ℓ n i = n :=
  sum_example1ExtremalSizes_of_le (three_mul_example1PartSize_le hℓ hn)
/-- The `4`-partite space-barrier extremal ordered graph `G` on `Fin n` for `example1Graph ℓ`. -/
def example1ExtremalGraph (ℓ n : ℕ) : SimpleGraph (Fin n) :=
  if hle : 3 * example1PartSize ℓ n ≤ n then (orderedCompleteMultipartite
    (example1ExtremalSizes ℓ n)).comap
      (Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle).symm) else ⊥
theorem example1ExtremalGraph_def (ℓ n : ℕ) :
    example1ExtremalGraph ℓ n = if hle : 3 * example1PartSize ℓ n ≤ n then
      (orderedCompleteMultipartite (example1ExtremalSizes ℓ n)).comap
        (Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle).symm) else ⊥ := by rfl
@[simp, grind =]
theorem example1ExtremalGraph_adj (ℓ n : ℕ) (u v : Fin n) :
    (example1ExtremalGraph ℓ n).Adj u v ↔ ∃ hle : 3 * example1PartSize ℓ n ≤ n,
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm u) ≠
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm v) := by
  rw [example1ExtremalGraph_def]; split_ifs with hle <;> simp [hle]
/-- Decidable adjacency for `example1ExtremalGraph ℓ n`. -/
instance instDecidableRelExample1ExtremalGraphAdj (ℓ n : ℕ) :
    DecidableRel (example1ExtremalGraph ℓ n).Adj :=
  fun u v ↦ decidable_of_iff' _ (example1ExtremalGraph_adj ℓ n u v)
private lemma example1ExtremalGraph_adj_of_le {ℓ n : ℕ} (hle : 3 * example1PartSize ℓ n ≤ n)
    (u v : Fin n) : (example1ExtremalGraph ℓ n).Adj u v ↔
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm u) ≠
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm v) := by simp [hle]

/-- Exact minimum degree `n - example1PartSize ℓ n` of `example1ExtremalGraph ℓ n`. -/
theorem minDegree_example1ExtremalGraph {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    (example1ExtremalGraph ℓ n).minDegree = n - example1PartSize ℓ n := by
  have hle := three_mul_example1PartSize_le hℓ hn
  have h1 := one_le_sub_three_mul_example1PartSize hℓ hn
  have hlt4 := lt_four_mul_example1PartSize (n := n) hℓ
  have hp_pos : 0 < example1PartSize ℓ n := by rw [example1PartSize_def]; exact Nat.succ_pos _
  have hpos : ∀ i : Fin 4, 0 < example1ExtremalSizes ℓ n i := fun i ↦ by
    fin_cases i <;> simp [example1ExtremalSizes_def, hp_pos]; omega
  let iso : example1ExtremalGraph ℓ n ≃g orderedCompleteMultipartite (example1ExtremalSizes ℓ n) :=
    { toEquiv := (Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle).symm).toEquiv
      map_rel_iff' := fun {a b} ↦ (example1ExtremalGraph_adj_of_le hle a b).symm }
  rw [SimpleGraph.Iso.minDegree_eq iso, minDegree_orderedCompleteMultipartite (by decide) hpos,
    sum_example1ExtremalSizes_of_le hle]
  refine congrArg (n - ·) (le_antisymm (Finset.sup_le fun i _ ↦ ?_)
    (Finset.le_sup (f := example1ExtremalSizes ℓ n) (mem_univ (0 : Fin 4))))
  fin_cases i <;> simp [example1ExtremalSizes_def]; omega
/-- Minimum degree lower bound `(1 - ℓ^2 / (4 ℓ^2 - 1)) * n - 1 ≤ δ(example1ExtremalGraph ℓ n)`.
-/
theorem minDegree_example1ExtremalGraph_ge {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    (1 - (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1)) * (n : ℝ) - 1 ≤
      ((example1ExtremalGraph ℓ n).minDegree : ℝ) := by
  have hle3 := three_mul_example1PartSize_le hℓ hn
  rw [minDegree_example1ExtremalGraph hℓ hn, Nat.cast_sub (by omega : example1PartSize ℓ n ≤ n)]
  have hd_pos : (0 : ℝ) < 4 * (ℓ : ℝ) ^ 2 - 1 := by
    nlinarith [show (2 : ℝ) ≤ ℓ from by exact_mod_cast hℓ]
  have hq_le : (((n * ℓ ^ 2) / (4 * ℓ ^ 2 - 1) : ℕ) : ℝ) ≤
      (n : ℝ) * (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1) := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    have hcast : (((4 * ℓ ^ 2 - 1) * ((n * ℓ ^ 2) / (4 * ℓ ^ 2 - 1)) : ℕ) : ℝ) ≤
        ((n * ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le (n * ℓ ^ 2) (4 * ℓ ^ 2 - 1)
    rwa [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ 4 * ℓ ^ 2), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hcast
  rw [example1PartSize_def, Nat.cast_add, Nat.cast_one]
  linarith [show (n : ℝ) - ((n : ℝ) * (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1) + 1) =
    (1 - (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1)) * (n : ℝ) - 1 by ring]

/-- The `i`-th vertex block `G_{i+1}` (`i : Fin 4`) of `example1ExtremalGraph ℓ n`. -/
def example1ExtremalBlock (ℓ n : ℕ) (i : Fin 4) : Finset (Fin n) :=
  if hle : 3 * example1PartSize ℓ n ≤ n then (intervalBlock (example1ExtremalSizes ℓ n) i).map
    (Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle)).toEquiv.toEmbedding else ∅
theorem example1ExtremalBlock_def (ℓ n : ℕ) (i : Fin 4) :
    example1ExtremalBlock ℓ n i = if hle : 3 * example1PartSize ℓ n ≤ n then
      (intervalBlock (example1ExtremalSizes ℓ n) i).map
        (Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle)).toEquiv.toEmbedding
    else ∅ := by rfl
private lemma mem_example1ExtremalBlock {ℓ n : ℕ} (hle : 3 * example1PartSize ℓ n ≤ n)
    (i : Fin 4) (v : Fin n) : v ∈ example1ExtremalBlock ℓ n i ↔
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm v) = i := by
  rw [example1ExtremalBlock_def]; split_ifs
  simp only [mem_map, mem_intervalBlock, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ by rw [← hwv]; simpa using hw, fun hv ↦ ⟨_, hv, Fin.ext rfl⟩⟩
private lemma orderedCopy_color_lt {ℓ n : ℕ} (hle : 3 * example1PartSize ℓ n ≤ n)
    (f : (example1Graph ℓ).OrderedCopy (example1ExtremalGraph ℓ n))
    {u v : Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i)}
    (hp_lt : intervalPart ![ℓ, 1, ℓ] u < intervalPart ![ℓ, 1, ℓ] v) :
    intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm (f u)) <
      intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm (f v)) := by
  let e := Fin.castOrderIso (sum_example1ExtremalSizes_of_le hle).symm
  have hc := (isMonotoneIntervalColoring_intervalPart (example1ExtremalSizes ℓ n)).comp_orderedCopy
    (OrderedCopy.ofStrictMono (e ∘ f) (e.strictMono.comp f.strictMono) fun huv ↦
      (example1ExtremalGraph_adj_of_le hle _ _).mp (f.map_adj huv))
  exact lt_of_le_of_ne (hc.1 (lt_of_mem_intervalBlock ![ℓ, 1, ℓ] hp_lt
    ((mem_intervalBlock _ _ _).mpr rfl) ((mem_intervalBlock _ _ _).mpr rfl)).le)
    (hc.2 (ne_of_lt hp_lt))
private lemma orderedCopy_extPart_ge {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hle : 3 * example1PartSize ℓ n ≤ n)
    (f : (example1Graph ℓ).OrderedCopy (example1ExtremalGraph ℓ n))
    (u : Fin (∑ i : Fin 3, ![ℓ, 1, ℓ] i)) : (intervalPart ![ℓ, 1, ℓ] u).1 ≤
      (intervalPart (example1ExtremalSizes ℓ n)
        (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm (f u))).1 := by
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (by rw [card_intervalBlock]; simp; omega :
    0 < #(intervalBlock (![ℓ, 1, ℓ] : Fin 3 → ℕ) 0))
  obtain ⟨u₁, hu₁⟩ := card_pos.mp (by rw [card_intervalBlock]; simp :
    0 < #(intervalBlock (![ℓ, 1, ℓ] : Fin 3 → ℕ) 1))
  have hp₀ := (mem_intervalBlock _ _ _).mp hu₀; have hp₁ := (mem_intervalBlock _ _ _).mp hu₁
  have hc01 := Fin.lt_def.mp (orderedCopy_color_lt hle f (u := u₀) (v := u₁)
    (by rw [hp₀, hp₁]; decide))
  generalize hq : intervalPart ![ℓ, 1, ℓ] u = q; fin_cases q
  · exact Nat.zero_le _
  · exact Nat.one_le_of_lt (Fin.lt_def.mp (orderedCopy_color_lt hle f (u := u₀) (v := u)
      (by rw [hp₀, hq]; decide)))
  · have := Fin.lt_def.mp (orderedCopy_color_lt hle f (u := u₁) (v := u)
      (by rw [hp₁, hq]; decide))
    change 2 ≤ _; omega
private lemma card_inter_eq_filter_orderedCopy {h n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {S X : Finset (Fin n)} (f : H.OrderedCopy G)
    (hf : Set.range f = (S : Set (Fin n))) : #(S ∩ X) = #(univ.filter fun u : Fin h ↦ f u ∈ X) := by
  have himg : univ.image f = S := by ext v; simp [← Finset.mem_coe, ← hf]
  rw [← himg]; refine (Finset.card_bij (fun u _ ↦ f u)
    (fun u hu ↦ mem_inter.mpr ⟨mem_image_of_mem f (mem_univ u), (mem_filter.mp hu).2⟩)
    (fun _ _ _ _ hEq ↦ f.injective hEq) fun v hv ↦ ?_).symm
  rcases mem_image.mp (mem_inter.mp hv).1 with ⟨u, -, rfl⟩
  exact ⟨u, mem_filter.mpr ⟨mem_univ u, (mem_inter.mp hv).2⟩, rfl⟩

/-- Any ordered copy `S` of `example1Graph ℓ` in `example1ExtremalGraph ℓ n` meets `G₁` in at
most `ℓ` vertices. -/
theorem card_inter_example1ExtremalBlock_zero_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n)
    {S : Finset (Fin n)}
    (hS : (example1Graph ℓ).SpansOrderedCopy (example1ExtremalGraph ℓ n) (S : Set (Fin n))) :
    #(S ∩ example1ExtremalBlock ℓ n 0) ≤ ℓ := by
  have hle := three_mul_example1PartSize_le hℓ hn; rcases hS with ⟨f, hf⟩
  rw [card_inter_eq_filter_orderedCopy f hf]
  refine (card_le_card (t := intervalBlock ![ℓ, 1, ℓ] 0) fun u hu ↦ ?_).trans_eq
    (by rw [card_intervalBlock]; simp)
  have hge := orderedCopy_extPart_ge hℓ hle f u
  rw [(mem_example1ExtremalBlock hle 0 (f u)).mp (mem_filter.mp hu).2] at hge
  exact (mem_intervalBlock _ _ _).mpr (Fin.ext (Nat.eq_zero_of_le_zero hge))
/-- Any ordered copy `S` of `example1Graph ℓ` in `example1ExtremalGraph ℓ n` meets `G₁ ∪ G₂` in
at most `ℓ + 1` vertices. -/
theorem card_inter_example1ExtremalBlock_zero_union_one_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n)
    {S : Finset (Fin n)}
    (hS : (example1Graph ℓ).SpansOrderedCopy (example1ExtremalGraph ℓ n) (S : Set (Fin n))) :
    #(S ∩ (example1ExtremalBlock ℓ n 0 ∪ example1ExtremalBlock ℓ n 1)) ≤ ℓ + 1 := by
  have hle := three_mul_example1PartSize_le hℓ hn; rcases hS with ⟨f, hf⟩
  rw [card_inter_eq_filter_orderedCopy f hf]
  refine (card_le_card (t := intervalBlock ![ℓ, 1, ℓ] 0 ∪ intervalBlock ![ℓ, 1, ℓ] 1)
    fun u hu ↦ ?_).trans_eq ?_
  · rw [mem_union, mem_intervalBlock, mem_intervalBlock]
    have hge := orderedCopy_extPart_ge hℓ hle f u
    rcases mem_union.mp (mem_filter.mp hu).2 with h | h <;>
      [rw [(mem_example1ExtremalBlock hle 0 (f u)).mp h] at hge;
       rw [(mem_example1ExtremalBlock hle 1 (f u)).mp h] at hge] <;>
      (generalize intervalPart ![ℓ, 1, ℓ] u = q at hge ⊢; fin_cases q <;> simp_all)
  · rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv0 hv1 ↦ absurd
      (((mem_intervalBlock _ _ _).mp hv0).symm.trans ((mem_intervalBlock _ _ _).mp hv1))
      (by decide)), card_intervalBlock, card_intervalBlock]; simp
/-- Any ordered copy `S` meeting `G₁` in fewer than `ℓ` vertices meets `G₁ ∪ G₂` in at most `ℓ`
vertices. -/
theorem card_inter_example1ExtremalBlock_zero_union_one_le_of_lt {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : 20 ≤ n) {S : Finset (Fin n)}
    (hS : (example1Graph ℓ).SpansOrderedCopy (example1ExtremalGraph ℓ n) (S : Set (Fin n)))
    (hlt : #(S ∩ example1ExtremalBlock ℓ n 0) < ℓ) :
    #(S ∩ (example1ExtremalBlock ℓ n 0 ∪ example1ExtremalBlock ℓ n 1)) ≤ ℓ := by
  have hle := three_mul_example1PartSize_le hℓ hn; rcases hS with ⟨f, hf⟩
  rw [card_inter_eq_filter_orderedCopy f hf] at hlt ⊢
  obtain ⟨x, hx0, hx_not⟩ := Finset.not_subset.mp (show ¬ intervalBlock (![ℓ, 1, ℓ] : Fin 3 → ℕ) 0 ⊆
      univ.filter (fun u ↦ f u ∈ example1ExtremalBlock ℓ n 0) from fun hsub ↦ by
    have := card_le_card hsub; rw [card_intervalBlock] at this; simp at this; omega)
  have hcx_ge : 1 ≤ (intervalPart (example1ExtremalSizes ℓ n)
      (Fin.cast (sum_example1ExtremalSizes_of_le hle).symm (f x))).1 :=
    Nat.one_le_iff_ne_zero.mpr <| Fin.val_ne_of_ne fun h0 ↦
      hx_not (mem_filter.mpr ⟨mem_univ x, (mem_example1ExtremalBlock hle 0 (f x)).mpr h0⟩)
  refine (card_le_card (t := intervalBlock ![ℓ, 1, ℓ] 0) fun u hu ↦ ?_).trans_eq
    (by rw [card_intervalBlock]; simp)
  rw [mem_intervalBlock]; by_contra hne
  have hlt_col := Fin.lt_def.mp (orderedCopy_color_lt hle f (u := x) (v := u)
    (by rw [(mem_intervalBlock _ _ _).mp hx0]; exact Fin.pos_iff_ne_zero.mpr hne))
  rcases mem_union.mp (mem_filter.mp hu).2 with h | h <;>
    [rw [(mem_example1ExtremalBlock hle 0 (f u)).mp h] at hlt_col;
     rw [(mem_example1ExtremalBlock hle 1 (f u)).mp h] at hlt_col] <;>
    (change _ < (_ : ℕ) at hlt_col; omega)

private lemma card_eq_sum_inter_of_perfectTiling {n : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hdisj : (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcov : ℳ.biUnion id = univ) (X : Finset (Fin n)) : #X = ∑ S ∈ ℳ, #(S ∩ X) := by
  refine (congrArg card (show X = ℳ.biUnion (· ∩ X) by
    ext v; simp only [mem_biUnion]
    exact ⟨fun hv ↦ let ⟨S, hS, hvS⟩ := mem_biUnion.mp (hcov.symm ▸ mem_univ v)
      ⟨S, hS, mem_inter.mpr ⟨hvS, hv⟩⟩, fun ⟨_, _, hv⟩ ↦ (mem_inter.mp hv).2⟩)).trans
    (card_biUnion fun _ hS _ hT hne ↦ (hdisj hS hT hne).mono inter_subset_left inter_subset_left)
/-- First space-barrier counting inequality `ℓ * #𝒜 ≤ #G₁` for a perfect ordered tiling `ℳ` of
`example1ExtremalGraph ℓ n`. -/
theorem example1_spaceBarrier_eqAB2 {ℓ n : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hℳ : (example1Graph ℓ).IsOrderedTiling (example1ExtremalGraph ℓ n) ℳ)
    (hcov : ℳ.biUnion id = univ) :
    let G₁ := example1ExtremalBlock ℓ n 0; let 𝒜 := ℳ.filter fun S ↦ #(S ∩ G₁) = ℓ
    ℓ * #𝒜 ≤ #G₁ := by
  intro G₁ 𝒜; rw [card_eq_sum_inter_of_perfectTiling hℳ.1 hcov G₁]
  exact (by rw [sum_const, smul_eq_mul, mul_comm] : ℓ * #𝒜 = ∑ _S ∈ 𝒜, ℓ).trans_le <|
    (sum_congr rfl fun S hS ↦ ((mem_filter.mp hS).2).symm).trans_le
      (sum_le_sum_of_subset (filter_subset _ ℳ))
/-- Second space-barrier counting inequality `#G₁ + #G₂ ≤ (ℓ + 1) * #𝒜 + ℓ * #ℬ` for a perfect
ordered tiling `ℳ` of `example1ExtremalGraph ℓ n`. -/
theorem example1_spaceBarrier_eqAB1 {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n)
    {ℳ : Finset (Finset (Fin n))}
    (hℳ : (example1Graph ℓ).IsOrderedTiling (example1ExtremalGraph ℓ n) ℳ)
    (hcov : ℳ.biUnion id = univ) :
    let G₁ := example1ExtremalBlock ℓ n 0; let G₂ := example1ExtremalBlock ℓ n 1
    let 𝒜 := ℳ.filter fun S ↦ #(S ∩ G₁) = ℓ; let ℬ := ℳ \ 𝒜
    #G₁ + #G₂ ≤ (ℓ + 1) * #𝒜 + ℓ * #ℬ := by
  intro G₁ G₂ 𝒜 ℬ; have hle := three_mul_example1PartSize_le hℓ hn
  rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ absurd
      (((mem_example1ExtremalBlock hle 0 v).mp hv1).symm.trans
        ((mem_example1ExtremalBlock hle 1 v).mp hv2)) (by decide)),
    card_eq_sum_inter_of_perfectTiling hℳ.1 hcov (G₁ ∪ G₂),
    ← union_sdiff_of_subset (filter_subset (fun S ↦ #(S ∩ G₁) = ℓ) ℳ),
    sum_union disjoint_sdiff_self_right]
  refine add_le_add
    ((sum_le_sum fun S hS ↦ card_inter_example1ExtremalBlock_zero_union_one_le hℓ hn
      (hℳ.2 S (mem_filter.mp hS).1)).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm]))
    ((sum_le_sum fun S hS ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm]))
  have hSℳ := (mem_sdiff.mp hS).1
  exact card_inter_example1ExtremalBlock_zero_union_one_le_of_lt hℓ hn (hℳ.2 S hSℳ)
    (lt_of_le_of_ne (card_inter_example1ExtremalBlock_zero_le hℓ hn (hℳ.2 S hSℳ))
      fun hEq ↦ (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨hSℳ, hEq⟩))

/-- Space-barrier non-tiling theorem: for `2 ≤ ℓ` and `20 ≤ n`, `example1ExtremalGraph ℓ n` has
no perfect ordered tiling by `example1Graph ℓ`. -/
theorem not_hasPerfectOrderedTiling_example1ExtremalGraph {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 20 ≤ n) :
    ¬ (example1Graph ℓ).HasPerfectOrderedTiling (example1ExtremalGraph ℓ n) := by
  rintro ⟨ℳ, hℳ, hcov⟩; have hle := three_mul_example1PartSize_le hℓ hn
  let G₁ := example1ExtremalBlock ℓ n 0; let 𝒜 := ℳ.filter fun S ↦ #(S ∩ G₁) = ℓ; let ℬ := ℳ \ 𝒜
  have hG₁ : #G₁ = example1PartSize ℓ n := by
    simp [G₁, example1ExtremalBlock_def, hle, card_intervalBlock, example1ExtremalSizes_def]
  have hG₂ : #(example1ExtremalBlock ℓ n 1) = example1PartSize ℓ n := by
    simp [example1ExtremalBlock_def, hle, card_intervalBlock, example1ExtremalSizes_def]
  have heqAB2 : ℓ * #𝒜 ≤ example1PartSize ℓ n := by
    simpa only [G₁, 𝒜, hG₁] using example1_spaceBarrier_eqAB2 hℳ hcov
  have heqAB1 : 2 * example1PartSize ℓ n ≤ (ℓ + 1) * #𝒜 + ℓ * #ℬ := by
    simpa only [G₁, 𝒜, ℬ, hG₁, hG₂, two_mul] using example1_spaceBarrier_eqAB1 hℓ hn hℳ hcov
  have hAB_sum : #𝒜 + #ℬ = #ℳ := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right,
      union_sdiff_of_subset (filter_subset _ ℳ)]
  have hbi := hℳ.isGraphTiling.card_biUnion
  rw [hcov, card_univ, Fintype.card_fin, Fintype.card_fin, sum_example1Sizes ℓ] at hbi
  have hlt_p := lt_mul_example1PartSize (n := n) hℓ
  zify [show 1 ≤ 4 * ℓ ^ 2 by nlinarith] at heqAB2 heqAB1 hAB_sum hbi hlt_p
  nlinarith [mul_le_mul_of_nonneg_left (show (2 * (ℓ : ℤ) - 1) * (example1PartSize ℓ n : ℤ) ≤
    (ℓ : ℤ) ^ 2 * (#ℳ : ℤ) by nlinarith) (by positivity : (0 : ℤ) ≤ 2 * (ℓ : ℤ) + 1)]
/-- Divisible extremal threshold bound for `example1Graph ℓ` on `n = k * (2 * ℓ + 1)` vertices
(`4 ≤ k`). -/
theorem example1ExtremalGraph_divisible_extremal {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 4 ≤ k) :
    let n := k * (2 * ℓ + 1)
    20 ≤ n ∧ (2 * ℓ + 1) ∣ n ∧
      (1 - (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1)) * (n : ℝ) - 1 ≤
        ((example1ExtremalGraph ℓ n).minDegree : ℝ) ∧
      ¬ ((example1Graph ℓ).map (example1VertexOrderIso ℓ).toEquiv).HasPerfectOrderedTiling
        (example1ExtremalGraph ℓ n) ∧
      (1 - (ℓ : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2 - 1)) * (n : ℝ) - 1 <
        (orderedTilingThreshold (example1Graph ℓ) n : ℝ) := by
  intro n; have hn : 20 ≤ n := by dsimp [n]; nlinarith
  have hdeg := minDegree_example1ExtremalGraph_ge hℓ hn
  have hno := not_hasPerfectOrderedTiling_example1ExtremalGraph hℓ hn
  have hlt : ((example1ExtremalGraph ℓ n).minDegree : ℝ) <
      (orderedTilingThreshold (example1Graph ℓ) n : ℝ) := by
    exact_mod_cast lt_orderedTilingThreshold_of_not_hasPerfectOrderedTiling le_rfl hno
  refine ⟨hn, dvd_mul_left _ k, hdeg, fun ⟨ℳ, hℳ, hcov⟩ ↦ hno ⟨ℳ, ⟨hℳ.1, fun S hS ↦ ?_⟩, hcov⟩,
    hdeg.trans_lt hlt⟩
  rcases hℳ.2 S hS with ⟨f, hf⟩; let e := example1VertexOrderIso ℓ
  exact ⟨OrderedCopy.ofStrictMono (f ∘ e) (f.strictMono.comp e.strictMono) fun huv ↦
    f.map_adj ((SimpleGraph.map_adj' e (example1Graph ℓ) _ _).mpr
      ⟨e.injective.ne huv.ne, _, _, huv, rfl, rfl⟩), (e.surjective.range_comp f).trans hf⟩

/-! ### 3. Subsection 3.2: Local-barrier bottlegraph family (`example2Graph`) and `Fin 11` case -/

/-- The ordered graph `H` on `Fin ((r - 1) * k + 2)` with `0`-indexed edges `{0, (r - 1) * k + 1}`
and `{s * k + 1, (s + 1) * k + 1}` for `s < r - 1`. -/
def example2Graph (r k : ℕ) : SimpleGraph (Fin ((r - 1) * k + 2)) where
  Adj u v := u ≠ v ∧ ((u.1 = 0 ∧ v.1 = (r - 1) * k + 1) ∨ (v.1 = 0 ∧ u.1 = (r - 1) * k + 1) ∨
    ∃ s : Fin (r - 1), (u.1 = s.1 * k + 1 ∧ v.1 = (s.1 + 1) * k + 1) ∨
      (v.1 = s.1 * k + 1 ∧ u.1 = (s.1 + 1) * k + 1))
  symm.symm _ _ h := ⟨h.1.symm, match h.2 with
    | Or.inl h0 => Or.inr (Or.inl h0)
    | Or.inr (Or.inl h1) => Or.inl h1
    | Or.inr (Or.inr ⟨s, hs⟩) => Or.inr (Or.inr ⟨s, hs.symm⟩)⟩
  loopless.irrefl _ h := h.1 rfl
@[simp, grind =]
theorem example2Graph_adj (r k : ℕ) (u v : Fin ((r - 1) * k + 2)) :
    (example2Graph r k).Adj u v ↔ u ≠ v ∧ ((u.1 = 0 ∧ v.1 = (r - 1) * k + 1) ∨
      (v.1 = 0 ∧ u.1 = (r - 1) * k + 1) ∨ ∃ s : Fin (r - 1),
        (u.1 = s.1 * k + 1 ∧ v.1 = (s.1 + 1) * k + 1) ∨
          (v.1 = s.1 * k + 1 ∧ u.1 = (s.1 + 1) * k + 1)) := by rfl
/-- Decidable adjacency for `example2Graph r k`. -/
instance instDecidableRelExample2GraphAdj (r k : ℕ) : DecidableRel (example2Graph r k).Adj :=
  fun u v ↦ decidable_of_iff' _ (example2Graph_adj r k u v)
/-- Explicit `11`-vertex instance (`r = 4, k = 3`): edges `{0, 10}`, `{1, 4}`, `{4, 7}`, `{7, 10}`.
-/
theorem edgeFinset_example2Graph_four_three : (example2Graph 4 3).edgeFinset =
    ({s(0, 10), s(1, 4), s(4, 7), s(7, 10)} : Finset (Sym2 (Fin 11))) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, example2Graph_adj]
  fin_cases u <;> fin_cases v <;> decide
/-- Part sizes of the simple bottlegraph `B` for `example2Graph r k`. -/
def example2BottleSizes (r k : ℕ) (i : Fin r) : ℕ := if i.1 < r - 1 then k else 2
theorem example2BottleSizes_def (r k : ℕ) :
    example2BottleSizes r k = fun i : Fin r ↦ if i.1 < r - 1 then k else 2 := by rfl
@[simp, grind =]
theorem example2BottleSizes_apply (r k : ℕ) (i : Fin r) :
    example2BottleSizes r k i = if i.1 < r - 1 then k else 2 := by rfl
/-- `example2BottleSizes r k` is a simple bottlegraph of `example2Graph r k` (`3 ≤ r`, `3 ≤ k`).
-/
theorem isSimpleBottlegraph_example2Graph {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (example2Graph r k).IsSimpleBottlegraph (example2BottleSizes r k) := by
  refine isSimpleBottlegraph_of_bottleSizes (d := 1) (by omega) (by omega)
    (example2BottleSizes_apply r k) fun s' hsum hpos hp_pt u v hadj ↦ ?_
  have hp0 : ∀ w : Fin ((r - 1) * k + 2), w.1 = 0 →
      intervalPart s' (Fin.cast hsum w) = ⟨0, by omega⟩ := fun w hw ↦ by
    rw [intervalPart_eq_iff]; simp [intervalPrefixSum_def,
      show (univ.filter (· < (⟨0, by omega⟩ : Fin r))) = ∅ by ext; simp [Fin.lt_def], hw,
      hpos ⟨0, by omega⟩]
  rcases (example2Graph_adj r k u v).mp hadj with ⟨_, h0 | h1 | ⟨s, hs | hs⟩⟩ <;>
    [rw [hp0 u h0.1, hp_pt ⟨r - 1, by omega⟩ v h0.2];
     rw [hp_pt ⟨r - 1, by omega⟩ u h1.2, hp0 v h1.1];
     rw [hp_pt ⟨s.1, by omega⟩ u hs.1, hp_pt ⟨s.1 + 1, by omega⟩ v hs.2];
     rw [hp_pt ⟨s.1 + 1, by omega⟩ u hs.2, hp_pt ⟨s.1, by omega⟩ v hs.1]] <;>
    exact fun hEq ↦ absurd (congrArg Fin.val hEq) (by dsimp; omega)
private def example2Chain (r k s : ℕ) (hs : s < r) : Fin ((r - 1) * k + 2) :=
  ⟨s * k + 1, lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega)) 1)
    (Nat.lt_succ_self _)⟩
private lemma example2Chain_step {r k : ℕ} (hk : 1 ≤ k) (s : ℕ) (hs : s + 1 < r) :
    example2Chain r k s (Nat.lt_of_succ_lt hs) < example2Chain r k (s + 1) hs ∧
      (example2Graph r k).Adj (example2Chain r k s (Nat.lt_of_succ_lt hs))
        (example2Chain r k (s + 1) hs) := by
  have hlt : example2Chain r k s (Nat.lt_of_succ_lt hs) < example2Chain r k (s + 1) hs :=
    Fin.lt_def.mpr (by dsimp [example2Chain]; rw [Nat.add_one_mul]; omega)
  exact ⟨hlt, (example2Graph_adj r k _ _).mpr
    ⟨Fin.ne_of_lt hlt, Or.inr (Or.inr ⟨⟨s, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)⟩⟩
/-- Interval chromatic number of `example2Graph r k` equals `r` (`3 ≤ r`, `3 ≤ k`). -/
theorem intervalChromaticNumber_example2Graph {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (example2Graph r k).intervalChromaticNumber = r :=
  le_antisymm (isSimpleBottlegraph_example2Graph hr hk).isBottlegraph.intervalChromaticNumber_le
    (le_intervalChromaticNumber_of_monotone_chain (by omega) (example2Chain r k)
      (example2Chain_step (by omega)))
/-- Critical chromatic number of the simple bottlegraph for `example2Graph r k` equals
`r - 1 + 2 / k`. -/
theorem criticalChromaticNumber_example2Bottlegraph {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (completeMultipartiteGraph (fun i : Fin r ↦
      Fin (example2BottleSizes r k i))).criticalChromaticNumber = (r - 1 : ℝ) + 2 / (k : ℝ) := by
  simpa using criticalChromaticNumber_bottleSizes_aux (c := 2) (by omega) (by decide)
    (by omega) (example2BottleSizes r k) (example2BottleSizes_apply r k)
/-- Upper bound `χ_cr^*(example2Graph r k) ≤ (r - 1) + 2 / k` (`3 ≤ r`, `3 ≤ k`). -/
theorem orderedCriticalChromaticNumber_example2Graph_le {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (example2Graph r k).orderedCriticalChromaticNumber ≤ (r - 1 : ℝ) + 2 / (k : ℝ) :=
  (orderedCriticalChromaticNumber_le_of_isBottlegraph
    (by rw [intervalChromaticNumber_example2Graph hr hk]; omega)
    (isSimpleBottlegraph_example2Graph hr hk).isBottlegraph).trans_eq
    (criticalChromaticNumber_example2Bottlegraph hr hk)
/-- For `3 ≤ r` and `3 ≤ k`, `example2Graph r k` satisfies `χ_cr^*(H) < χ_<(H)`. -/
theorem orderedCriticalChromaticNumber_lt_intervalChromaticNumber_example2Graph {r k : ℕ}
    (hr : 3 ≤ r) (hk : 3 ≤ k) : (example2Graph r k).orderedCriticalChromaticNumber <
      ((example2Graph r k).intervalChromaticNumber : ℝ) := by
  rw [intervalChromaticNumber_example2Graph hr hk]
  have : 2 / (k : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show (3 : ℝ) ≤ k from by exact_mod_cast hk]
  linarith [orderedCriticalChromaticNumber_example2Graph_le hr hk]
/-- For `3 ≤ r` and `3 ≤ k`, `example2Graph r k` has a local barrier witnessed by `0` and
`Fin.last r`. -/
theorem hasLocalBarrier_example2Graph {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    HasLocalBarrier (example2Graph r k) := by
  rw [hasLocalBarrier_iff, intervalChromaticNumber_example2Graph hr hk]
  refine ⟨0, Fin.last r, fun hEq ↦ absurd (congrArg Fin.val hEq) (by simp; omega),
    fun c v hc hv ↦ ?_⟩
  have hv_in : ∀ u, c u = 0 ↔ u = v := fun u ↦ by simpa using Finset.ext_iff.mp hv u
  let u₀ : Fin ((r - 1) * k + 2) := ⟨0, by omega⟩
  have hu₀_eq_v : u₀ = v := (hv_in u₀).mp <| Fin.ext <| Nat.eq_zero_of_le_zero <| by
    simpa [(hv_in v).mpr rfl] using
      (hc.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le v.1)) : (c u₀).1 ≤ (c v).1)
  let p₀ := example2Chain r k 0 (by omega); let w := example2Chain r k (r - 1) (by omega)
  have hp0_pos : 1 ≤ (c p₀).1 := by
    by_contra h0; have : p₀.1 = 0 := by
      rw [(hv_in p₀).mp (Fin.ext (by change (c p₀).1 = 0; omega)), ← hu₀_eq_v]
    simp [p₀, example2Chain] at this
  have hge : (c p₀).1 + (r - 1) ≤ (c w).1 := monotone_chain_color_ge hc (example2Chain r k)
    (example2Chain_step (by omega)) (r - 1) (by omega)
  have := (c w).isLt; refine ⟨w, Fin.ext (by change (c w).1 = r; omega), ?_⟩
  rw [← hu₀_eq_v, example2Graph_adj]
  exact ⟨fun hEq ↦ absurd (congrArg Fin.val hEq) (by dsimp [u₀, w, example2Chain]; omega),
    Or.inl ⟨rfl, rfl⟩⟩

/-! ### 4. Subsection 3.3: Barrier-free path-like family (`example3Graph`) and `Fin 7` case -/

/-- The ordered graph `H` on `Fin ((r - 1) * k + 1)` with `0`-indexed path edges
`{s * k, (s + 1) * k}` for `s < r - 1`. -/
def example3Graph (r k : ℕ) : SimpleGraph (Fin ((r - 1) * k + 1)) where
  Adj u v := u ≠ v ∧ ∃ s : Fin (r - 1),
    (u.1 = s.1 * k ∧ v.1 = (s.1 + 1) * k) ∨ (v.1 = s.1 * k ∧ u.1 = (s.1 + 1) * k)
  symm.symm _ _ h := ⟨h.1.symm, let ⟨s, hs⟩ := h.2; ⟨s, hs.symm⟩⟩
  loopless.irrefl _ h := h.1 rfl
@[simp, grind =]
theorem example3Graph_adj (r k : ℕ) (u v : Fin ((r - 1) * k + 1)) :
    (example3Graph r k).Adj u v ↔ u ≠ v ∧ ∃ s : Fin (r - 1),
      (u.1 = s.1 * k ∧ v.1 = (s.1 + 1) * k) ∨ (v.1 = s.1 * k ∧ u.1 = (s.1 + 1) * k) := by rfl
/-- Decidable adjacency for `example3Graph r k`. -/
instance instDecidableRelExample3GraphAdj (r k : ℕ) : DecidableRel (example3Graph r k).Adj :=
  fun u v ↦ decidable_of_iff' _ (example3Graph_adj r k u v)
/-- Explicit `7`-vertex instance (`r = 4, k = 2`): edges `{0, 2}`, `{2, 4}`, `{4, 6}`. -/
theorem edgeFinset_example3Graph_four_two :
    (example3Graph 4 2).edgeFinset = ({s(0, 2), s(2, 4), s(4, 6)} : Finset (Sym2 (Fin 7))) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, example3Graph_adj]
  fin_cases u <;> fin_cases v <;> decide
/-- Part sizes of the optimal simple bottlegraph `B` for `example3Graph r k`. -/
def example3BottleSizes (r k : ℕ) (i : Fin r) : ℕ := if i.1 < r - 1 then k else 1
theorem example3BottleSizes_def (r k : ℕ) :
    example3BottleSizes r k = fun i : Fin r ↦ if i.1 < r - 1 then k else 1 := by rfl
@[simp, grind =]
theorem example3BottleSizes_apply (r k : ℕ) (i : Fin r) :
    example3BottleSizes r k i = if i.1 < r - 1 then k else 1 := by rfl
/-- `example3BottleSizes r k` is a simple bottlegraph of `example3Graph r k` (`2 ≤ r`, `2 ≤ k`).
-/
theorem isSimpleBottlegraph_example3Graph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (example3Graph r k).IsSimpleBottlegraph (example3BottleSizes r k) := by
  refine isSimpleBottlegraph_of_bottleSizes (d := 0) hr (by omega)
    (example3BottleSizes_apply r k) fun s' hsum _ hp_pt u v hadj ↦ ?_
  rcases (example3Graph_adj r k u v).mp hadj with ⟨_, s, hs | hs⟩ <;>
    [rw [hp_pt ⟨s.1, by omega⟩ u (by simpa using hs.1),
       hp_pt ⟨s.1 + 1, by omega⟩ v (by simpa using hs.2)];
     rw [hp_pt ⟨s.1 + 1, by omega⟩ u (by simpa using hs.2),
       hp_pt ⟨s.1, by omega⟩ v (by simpa using hs.1)]] <;>
    exact fun hEq ↦ absurd (congrArg Fin.val hEq) (by simp)
/-- Interval chromatic number of `example3Graph r k` equals `r` (`2 ≤ r`, `2 ≤ k`). -/
theorem intervalChromaticNumber_example3Graph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (example3Graph r k).intervalChromaticNumber = r := by
  refine le_antisymm
    (isSimpleBottlegraph_example3Graph hr hk).isBottlegraph.intervalChromaticNumber_le
    (le_intervalChromaticNumber_of_monotone_chain (by omega : 1 ≤ r)
      (fun s hs ↦ ⟨s * k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (by omega))⟩) fun s hs ↦ ?_)
  have hlt : s * k < (s + 1) * k := by rw [Nat.add_one_mul]; omega
  exact ⟨Fin.lt_def.mpr hlt, (example3Graph_adj r k _ _).mpr
    ⟨Fin.ne_of_lt (Fin.lt_def.mpr hlt), ⟨⟨s, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
/-- Critical chromatic number of `example3BottleSizes r k` equals `(r - 1) + 1 / k`. -/
theorem criticalChromaticNumber_example3Bottlegraph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (completeMultipartiteGraph (fun i : Fin r ↦
      Fin (example3BottleSizes r k i))).criticalChromaticNumber = (r - 1 : ℝ) + 1 / (k : ℝ) := by
  simpa using criticalChromaticNumber_bottleSizes_aux (c := 1) hr (by decide)
    (by omega) (example3BottleSizes r k) (example3BottleSizes_apply r k)
/-- Exact ordered critical chromatic number `(r - 1) + 1 / k` of `example3Graph r k`. -/
theorem orderedCriticalChromaticNumber_example3Graph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (example3Graph r k).orderedCriticalChromaticNumber = (r - 1 : ℝ) + 1 / (k : ℝ) := by
  have hχ_eq := intervalChromaticNumber_example3Graph hr hk
  have hχ2 : 2 ≤ (example3Graph r k).intervalChromaticNumber := by rw [hχ_eq]; exact hr
  refine le_antisymm ((orderedCriticalChromaticNumber_le_of_isBottlegraph hχ2
      (isSimpleBottlegraph_example3Graph hr hk).isBottlegraph).trans_eq
      (criticalChromaticNumber_example3Bottlegraph hr hk)) ?_
  have hlb := orderedCriticalChromaticNumber_ge_add_div hχ2; rw [hχ_eq] at hlb
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ r from by exact_mod_cast hr]
  linarith [show ((r : ℝ) - 1) + ((r : ℝ) - 1) / ((((r - 1) * k + 1 : ℕ) : ℝ) - 1) =
      (r - 1 : ℝ) + 1 / (k : ℝ) by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hr1, show (k : ℝ) ≠ 0 by positivity]; ring]
/-- `example3BottleSizes r k` is an optimal bottlegraph of `example3Graph r k` (`2 ≤ r`, `2 ≤ k`).
-/
theorem isOptimalBottlegraph_example3Graph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    IsOptimalBottlegraph (example3Graph r k) (example3BottleSizes r k) :=
  isOptimalBottlegraph_iff.mpr ⟨(isSimpleBottlegraph_example3Graph hr hk).isBottlegraph,
    (criticalChromaticNumber_example3Bottlegraph hr hk).trans
      (orderedCriticalChromaticNumber_example3Graph hr hk).symm⟩
/-- For `2 ≤ r` and `2 ≤ k`, `example3Graph r k` satisfies `χ_cr^*(H) < χ_<(H)`. -/
theorem orderedCriticalChromaticNumber_lt_intervalChromaticNumber_example3Graph {r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) : (example3Graph r k).orderedCriticalChromaticNumber <
      ((example3Graph r k).intervalChromaticNumber : ℝ) := by
  rw [orderedCriticalChromaticNumber_example3Graph hr hk,
    intervalChromaticNumber_example3Graph hr hk]
  have : 1 / (k : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk]
  linarith
private lemma isIntervalColoring_example3_of_mul_inj {r k n_col : ℕ}
    {c : Fin ((r - 1) * k + 1) → Fin n_col} (hmono : Monotone c)
    (hinj : ∀ s : Fin (r - 1),
      c ⟨s.1 * k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (by omega))⟩ ≠
      c ⟨(s.1 + 1) * k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (by omega))⟩) :
    (example3Graph r k).IsMonotoneIntervalColoring c := by
  refine ⟨hmono, fun u v hadj ↦ ?_⟩
  rcases (example3Graph_adj r k u v).mp hadj with ⟨_, s, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
  · rw [show u = ⟨s.1 * k, _⟩ from Fin.ext hu, show v = ⟨(s.1 + 1) * k, _⟩ from Fin.ext hv]
    exact hinj s
  · rw [show u = ⟨(s.1 + 1) * k, _⟩ from Fin.ext hu, show v = ⟨s.1 * k, _⟩ from Fin.ext hv]
    exact (hinj s).symm
private lemma exists_succAbove_singleton_coloring {r k : ℕ} {i j : Fin (r + 1)}
    (c₀ : Fin ((r - 1) * k + 1) → Fin r) (hc₀ : (example3Graph r k).IsMonotoneIntervalColoring c₀)
    (a : Fin r) (v₀ : Fin ((r - 1) * k + 1)) (hsucc : j.succAbove a = i)
    (hfib : ∀ u, c₀ u = a ↔ u = v₀) :
    ∃ (c : Fin ((r - 1) * k + 1) → Fin (r + 1)) (v : Fin ((r - 1) * k + 1)),
      (example3Graph r k).IsMonotoneIntervalColoring c ∧ (univ.filter fun u ↦ c u = i) = {v} ∧
      ∀ w : Fin ((r - 1) * k + 1), c w = j → ¬ (example3Graph r k).Adj v w := by
  refine ⟨fun u ↦ j.succAbove (c₀ u), v₀,
    ⟨fun _ _ huv ↦ (Fin.succAboveOrderEmb j).monotone (hc₀.1 huv),
      fun _ _ hadj hEq ↦ hc₀.2 hadj ((Fin.succAboveOrderEmb j).injective hEq)⟩, ?_,
    fun w hw ↦ absurd hw (Fin.succAbove_ne j (c₀ w))⟩
  ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h ↦ (hfib u).mp ((Fin.succAboveOrderEmb j).injective (h.trans hsucc.symm)),
    fun h ↦ h ▸ hsucc ▸ congrArg j.succAbove ((hfib v₀).mpr rfl)⟩
/-- For `2 ≤ r` and `2 ≤ k`, `example3Graph r k` does not have a local barrier. -/
theorem not_hasLocalBarrier_example3Graph {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ¬ HasLocalBarrier (example3Graph r k) := by
  rw [not_hasLocalBarrier_iff, intervalChromaticNumber_example3Graph hr hk]
  intro i j hij; have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  by_cases hi0 : i.1 = 0
  · let c₀ : Fin ((r - 1) * k + 1) → Fin r := fun u ↦ ⟨((k - 1) + u.1) / k, by
      have : ((k - 1) + u.1) / k ≤ (k - 1) / k + (r - 1) :=
        (Nat.div_le_div_right (Nat.add_le_add_left (by have := u.isLt; omega) _)).trans_eq
          (Nat.add_mul_div_right _ _ (by omega : 0 < k))
      have : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega); omega⟩
    have hc₀ : (example3Graph r k).IsMonotoneIntervalColoring c₀ :=
      isIntervalColoring_example3_of_mul_inj
        (fun _ _ huv ↦ Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right (Nat.add_le_add_left huv _)))
        fun s hEq ↦ absurd (congrArg Fin.val hEq) (by dsimp [c₀]; rw [Nat.add_mul_div_right _ _
          (by omega : 0 < k), Nat.add_mul_div_right _ _ (by omega : 0 < k)]; omega)
    exact exists_succAbove_singleton_coloring c₀ hc₀ ⟨0, by omega⟩ ⟨0, by omega⟩
      (by rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr (by change 0 < j.1; omega))]
          exact Fin.ext hi0.symm)
      fun u ↦ ⟨fun h0 ↦ Fin.ext (by
        have hdiv : ((k - 1) + u.1) / k = 0 := congrArg Fin.val h0
        have := (Nat.div_eq_zero_iff.mp hdiv).resolve_left (by omega); change u.1 = 0; omega),
        fun hu ↦ by subst hu; exact Fin.ext (by dsimp [c₀]; exact Nat.div_eq_of_lt (by omega))⟩
  · by_cases hir : i.1 = r
    · let c₁ : Fin ((r - 1) * k + 1) → Fin r := fun u ↦ ⟨u.1 / k, by
        have : u.1 / k ≤ r - 1 := (Nat.div_le_div_right (by have := u.isLt; omega)).trans_eq
          (Nat.mul_div_cancel (r - 1) (by omega)); omega⟩
      have hc₁ : (example3Graph r k).IsMonotoneIntervalColoring c₁ :=
        isIntervalColoring_example3_of_mul_inj
          (fun _ _ huv ↦ Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right huv))
          fun s hEq ↦ absurd (congrArg Fin.val hEq) (by
            dsimp [c₁]
            rw [Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)]; omega)
      exact exists_succAbove_singleton_coloring c₁ hc₁ ⟨r - 1, by omega⟩
        ⟨(r - 1) * k, Nat.lt_succ_self _⟩
        (by rw [Fin.succAbove_of_le_castSucc j _
              (Fin.le_iff_val_le_val.mpr (by have := j.isLt; change j.1 ≤ r - 1; omega))]
            exact Fin.ext (by change (r - 1) + 1 = i.1; omega))
        fun u ↦ ⟨fun h1 ↦ Fin.ext (by
          have hdiv : u.1 / k = r - 1 := congrArg Fin.val h1
          have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdiv.ge
          have := u.isLt; change u.1 = (r - 1) * k; omega),
          fun hu ↦ by
            subst hu; exact Fin.ext (by dsimp [c₁]; exact Nat.mul_div_cancel _ (by omega))⟩
    · have hi_ge1 : 1 ≤ i.1 := by omega
      have hi_le : i.1 ≤ r - 1 := by have := i.isLt; omega
      let x : Fin ((r - 1) * k + 1) := ⟨(i.1 - 1) * k + (k - 1), by
        have : (i.1 - 1) * k + k ≤ (r - 1) * k := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hi_ge1]; exact Nat.mul_le_mul_right k hi_le
        omega⟩
      have hx_div : x.1 / k = i.1 - 1 := by
        dsimp [x]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k),
          Nat.div_eq_of_lt (by omega), zero_add]
      let c : Fin ((r - 1) * k + 1) → Fin (r + 1) := fun u ↦
        ⟨u.1 / k + (if x.1 ≤ u.1 then 1 else 0), by
          have : u.1 / k ≤ r - 1 := (Nat.div_le_div_right (by have := u.isLt; omega)).trans_eq
            (Nat.mul_div_cancel _ (by omega)); split_ifs <;> omega⟩
      have hc : (example3Graph r k).IsMonotoneIntervalColoring c :=
        isIntervalColoring_example3_of_mul_inj
          (fun u v huv ↦ Fin.le_iff_val_le_val.mpr (Nat.add_le_add (Nat.div_le_div_right huv)
            (by have : u.1 ≤ v.1 := huv; split_ifs <;> omega)))
        fun s hEq ↦ by
          have hval := congrArg Fin.val hEq; dsimp [c, x] at hval
          rw [Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)] at hval
          have := (Nat.add_one_mul s.1 k).symm; split_ifs at hval <;> omega
      refine ⟨c, x, hc, ?_, fun w _ hadj ↦ ?_⟩
      · ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hcu ↦ Fin.ext ?_, fun hu ↦ ?_⟩
        · have hval := congrArg Fin.val hcu; dsimp [c] at hval; split_ifs at hval with hge
          · have : u.1 < i.1 * k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (by omega)
            have : (i.1 - 1) * k + k = i.1 * k := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hi_ge1]
            dsimp [x] at hge ⊢; omega
          · have : u.1 / k ≤ x.1 / k := Nat.div_le_div_right (by omega); omega
        · subst hu; exact Fin.ext (by simp [c, hx_div]; omega)
      · have hmod : x.1 % k = k - 1 := by
          dsimp [x]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rcases (example3Graph_adj r k x w).mp hadj with ⟨_, s, ⟨hx, _⟩ | ⟨_, hx⟩⟩ <;>
          (rw [hx, Nat.mul_mod_left] at hmod; omega)

end Papers.arxiv_2112_02909
