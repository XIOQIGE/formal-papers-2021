module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingPermutation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Permutation

/-!
# Multiset Quasi-Stirling Permutations, Word Statistics, and Generating Functions

Foundational combinatorial objects, padded word statistics, block-decomposition identities,
extremal descent characterization, partial permutations, and generating functions for
quasi-Stirling permutations on multisets under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04348.multisetOfCounts`, `Papers.arxiv_2106_04348.multisetOfComp`,
  `Papers.arxiv_2106_04348.lowerMultiset`, `Papers.arxiv_2106_04348.upperMultiset`: canonical
  multisets $\{1^{k_1}, \dots, n^{k_n}\}$, $\mathcal{M}^\sigma$, $\{1^m, 2, \dots, n\}$, and
  $\{1, \dots, n-1, n^m\}$.
* `Papers.arxiv_2106_04348.multisetPerms`, `Papers.arxiv_2106_04348.IsStirlingPerm`,
  `Papers.arxiv_2106_04348.IsQuasiStirling`, `Papers.arxiv_2106_04348.quasiStirlingPerms`,
  `Papers.arxiv_2106_04348.assembleBlocks`, `Papers.arxiv_2106_04348.disassembleBlocks`:
  quasi-Stirling permutations $\overline{\mathcal{Q}}_{\mathcal{M}}$ and block decompositions.
* `Papers.arxiv_2106_04348.IsUnamendedQuasiStirling`,
  `Papers.arxiv_2106_04348.unamendedQuasiStirlingPerms`,
  `Papers.arxiv_2106_04348.unamendedQuasiStirlingPerms_counterexample`: unamended 4-index
  predicate and counterexample on $\{1^3, 2^2\}$ versus $\{1^4, 2\}$.
* `Papers.arxiv_2106_04348.padded`, `Papers.arxiv_2106_04348.asc`,
  `Papers.arxiv_2106_04348.des`, `Papers.arxiv_2106_04348.plat`,
  `Papers.arxiv_2106_04348.concatWithOnes`,
  `Papers.arxiv_2106_04348.des_eq_iff_existsUnique_concatWithOnes`,
  `Papers.arxiv_2106_04348.card_filter_des_eq_lowerMultiset`,
  `Papers.arxiv_2106_04348.partialPerms`, `Papers.arxiv_2106_04348.quasiStirlingPoly`,
  `Papers.arxiv_2106_04348.quasiStirlingMvPoly`, `Papers.arxiv_2106_04348.tildeA`: word
  statistics, extremal descent enumeration $m^{n-1}$, partial permutations, and generating series.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`): Sections 1–4,
  including Observation 2.5 (``).

## Formalization notes

* In `stirling-bi-arxiv.tex` (`arXiv:2106.04348v1`, lines 79–80 and 102–103), the prose
  definition of a quasi-Stirling permutation omits $\pi_i \ne \pi_j$ (cf. Archer et al.);
  omitting $\pi_i \ne \pi_j$ forces multiplicity $\le 3$ (`IsUnamendedQuasiStirling`), giving $5$
  vs $0$ words on $\{1^3, 2^2\}$ vs $\{1^4, 2\}$.
-/

public section

namespace Papers.arxiv_2106_04348
open scoped List

/-! ### Section 1: Multiset constructors -/

/-- The multiset $\{1^{k_1}, 2^{k_2}, \dots, n^{k_n}\}$ with multiplicity `k i` for `i.val + 1`. -/
def multisetOfCounts (n : ℕ) (k : Fin n → ℕ) : Multiset ℕ :=
  ∑ i : Fin n, Multiset.replicate (k i) (i.val + 1)
theorem multisetOfCounts_def (n : ℕ) (k : Fin n → ℕ) :
    multisetOfCounts n k = ∑ i : Fin n, Multiset.replicate (k i) (i.val + 1) := by rfl
@[simp] theorem multisetOfCounts_zero (k : Fin 0 → ℕ) : multisetOfCounts 0 k = 0 := by
  simp [multisetOfCounts]
/-- Multiplicity of `x` in `multisetOfCounts n k`. -/
theorem count_multisetOfCounts (n : ℕ) (k : Fin n → ℕ) (x : ℕ) :
    (multisetOfCounts n k).count x = if h : 1 ≤ x ∧ x ≤ n then k ⟨x - 1, by omega⟩ else 0 := by
  rw [multisetOfCounts, Multiset.count_sum']; simp only [Multiset.count_replicate]
  split_ifs with h
  · have hx : ∑ i : Fin n, (if i.val + 1 = x then k i else 0) =
        ∑ i : Fin n, if i = ⟨x - 1, by omega⟩ then k i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : (i.val + 1 = x) ↔ (i = ⟨x - 1, by omega⟩) := by rw [Fin.ext_iff]; dsimp; omega
        simp [hi]
    rw [hx, Finset.sum_ite_eq']; simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.val + 1 ≠ x := by omega
    simp [hne]
@[simp, grind =] theorem count_multisetOfCounts_val_add_one (n : ℕ) (k : Fin n → ℕ) (i : Fin n) :
    (multisetOfCounts n k).count (i.val + 1) = k i := by
  rw [count_multisetOfCounts]; split_ifs with h
  · congr 1
  · omega
@[simp] theorem count_multisetOfCounts_zero (n : ℕ) (k : Fin n → ℕ) :
    (multisetOfCounts n k).count 0 = 0 := by rw [count_multisetOfCounts]; simp
@[simp, grind =] theorem card_multisetOfCounts (n : ℕ) (k : Fin n → ℕ) :
    (multisetOfCounts n k).card = ∑ i, k i := by simp [multisetOfCounts]
theorem mem_multisetOfCounts_iff {n : ℕ} {k : Fin n → ℕ} {x : ℕ} :
    x ∈ multisetOfCounts n k ↔ ∃ i : Fin n, 0 < k i ∧ x = i.val + 1 := by
  rw [← Multiset.count_pos, count_multisetOfCounts]; split_ifs with h
  · refine ⟨fun hk ↦ ⟨⟨x - 1, by omega⟩, hk, by dsimp; omega⟩, fun ⟨i, hki, hx⟩ ↦ ?_⟩
    subst hx; have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by ext; simp
    rwa [hi]
  · exact ⟨fun hx ↦ by omega, fun ⟨i, _, hx⟩ ↦ by omega⟩
theorem mem_multisetOfCounts_iff_of_one_le {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) {x : ℕ} :
    x ∈ multisetOfCounts n k ↔ 1 ≤ x ∧ x ≤ n :=
  mem_multisetOfCounts_iff.trans
    ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨⟨x - 1, by omega⟩, hk _, by dsimp; omega⟩⟩
theorem pos_of_mem_multisetOfCounts {n : ℕ} {k : Fin n → ℕ} {x : ℕ}
    (hx : x ∈ multisetOfCounts n k) : 0 < x := by
  obtain ⟨i, _, rfl⟩ := mem_multisetOfCounts_iff.mp hx; omega
theorem le_of_mem_multisetOfCounts {n : ℕ} {k : Fin n → ℕ} {x : ℕ}
    (hx : x ∈ multisetOfCounts n k) : x ≤ n := by
  obtain ⟨i, _, rfl⟩ := mem_multisetOfCounts_iff.mp hx; omega
theorem multisetOfCounts_ne_zero {n : ℕ} {k : Fin n → ℕ} (hn : 1 ≤ n) (hk : ∀ i, 1 ≤ k i) :
    multisetOfCounts n k ≠ 0 := fun h ↦
  Multiset.notMem_zero 1 (h ▸ (mem_multisetOfCounts_iff_of_one_le hk).mpr ⟨le_rfl, hn⟩)

/-- The multiset $\mathcal{M}^\sigma = \{1^{\sigma_1}, \dots, n^{\sigma_n}\}$ of a composition. -/
def multisetOfComp {K : ℕ} (σ : Composition K) : Multiset ℕ :=
  multisetOfCounts σ.length σ.blocksFun
theorem multisetOfComp_def {K : ℕ} (σ : Composition K) :
    multisetOfComp σ = multisetOfCounts σ.length σ.blocksFun := by rfl
@[simp, grind =] theorem card_multisetOfComp {K : ℕ} (σ : Composition K) :
    (multisetOfComp σ).card = K := by simp [multisetOfComp]
theorem one_le_blocksFun {K : ℕ} (σ : Composition K) (i : Fin σ.length) : 1 ≤ σ.blocksFun i :=
  σ.one_le_blocksFun i
theorem pos_of_mem_multisetOfComp {K : ℕ} {σ : Composition K} {x : ℕ}
    (hx : x ∈ multisetOfComp σ) : 0 < x := pos_of_mem_multisetOfCounts hx
theorem le_length_of_mem_multisetOfComp {K : ℕ} {σ : Composition K} {x : ℕ}
    (hx : x ∈ multisetOfComp σ) : x ≤ σ.length := le_of_mem_multisetOfCounts hx
theorem mem_multisetOfComp_iff {K : ℕ} (σ : Composition K) (x : ℕ) :
    x ∈ multisetOfComp σ ↔ 1 ≤ x ∧ x ≤ σ.length :=
  mem_multisetOfCounts_iff_of_one_le (one_le_blocksFun σ)
theorem multisetOfComp_ne_zero {K : ℕ} (σ : Composition K) (hK : 1 ≤ K) : multisetOfComp σ ≠ 0 :=
  multisetOfCounts_ne_zero (σ.length_pos_of_pos hK) (one_le_blocksFun σ)

private theorem count_Icc_val (a b x : ℕ) :
    (Finset.Icc a b).val.count x = if a ≤ x ∧ x ≤ b then 1 else 0 := by
  by_cases hx : x ∈ Finset.Icc a b
  · rw [Multiset.count_eq_one_of_mem (Finset.Icc a b).nodup hx]; simp [Finset.mem_Icc.mp hx]
  · rw [Multiset.count_eq_zero.mpr hx]
    have hx' : ¬ (a ≤ x ∧ x ≤ b) := fun h ↦ hx (Finset.mem_Icc.mpr h)
    simp [hx']

/-- The lower canonical multiset $\{1^m, 2, 3, \dots, n\}$. -/
def lowerMultiset (n m : ℕ) : Multiset ℕ := Multiset.replicate m 1 + (Finset.Icc 2 n).val
theorem lowerMultiset_def (n m : ℕ) :
    lowerMultiset n m = Multiset.replicate m 1 + (Finset.Icc 2 n).val := by rfl
theorem count_lowerMultiset (n m x : ℕ) :
    (lowerMultiset n m).count x = if x = 1 then m else if 2 ≤ x ∧ x ≤ n then 1 else 0 := by
  rw [lowerMultiset, Multiset.count_add, Multiset.count_replicate, count_Icc_val]
  split_ifs <;> omega
@[simp] theorem count_lowerMultiset_one (n m : ℕ) : (lowerMultiset n m).count 1 = m := by
  simp [count_lowerMultiset]
theorem card_lowerMultiset {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (lowerMultiset n m).card = n + m - 1 := by
  rw [lowerMultiset, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def, Nat.card_Icc]
  omega
theorem mem_lowerMultiset_iff {n m x : ℕ} :
    x ∈ lowerMultiset n m ↔ (x = 1 ∧ 0 < m) ∨ (2 ≤ x ∧ x ≤ n) := by
  rw [← Multiset.count_pos, count_lowerMultiset]; split_ifs <;> omega
theorem pos_of_mem_lowerMultiset {n m x : ℕ} (hx : x ∈ lowerMultiset n m) : 0 < x := by
  rcases mem_lowerMultiset_iff.mp hx with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
theorem le_of_mem_lowerMultiset {n m x : ℕ} (hn : 1 ≤ n) (hx : x ∈ lowerMultiset n m) : x ≤ n := by
  rcases mem_lowerMultiset_iff.mp hx with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
theorem lowerMultiset_ne_zero {n m : ℕ} (hm : 1 ≤ m) : lowerMultiset n m ≠ 0 := fun h ↦
  Multiset.notMem_zero 1 (h ▸ mem_lowerMultiset_iff.mpr (Or.inl ⟨rfl, hm⟩))
theorem multisetOfCounts_eq_lowerMultiset {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    multisetOfCounts n (fun i : Fin n ↦ if (i : ℕ) = 0 then m else 1) = lowerMultiset n m := by
  ext x; rw [count_multisetOfCounts, count_lowerMultiset]; split_ifs <;> simp_all <;> omega

/-- The upper canonical multiset $\{1, 2, \dots, n - 1, n^m\}$. -/
def upperMultiset (n m : ℕ) : Multiset ℕ := (Finset.Icc 1 (n - 1)).val + Multiset.replicate m n
theorem upperMultiset_def (n m : ℕ) :
    upperMultiset n m = (Finset.Icc 1 (n - 1)).val + Multiset.replicate m n := by rfl
theorem count_upperMultiset (n m x : ℕ) :
    (upperMultiset n m).count x = if x = n then m else if 1 ≤ x ∧ x ≤ n - 1 then 1 else 0 := by
  rw [upperMultiset, Multiset.count_add, Multiset.count_replicate, count_Icc_val]
  split_ifs <;> omega
theorem card_upperMultiset {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (upperMultiset n m).card = n + m - 1 := by
  rw [upperMultiset, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def, Nat.card_Icc]
  omega
theorem mem_upperMultiset_iff {n m x : ℕ} :
    x ∈ upperMultiset n m ↔ (x = n ∧ 0 < m) ∨ (1 ≤ x ∧ x ≤ n - 1) := by
  rw [← Multiset.count_pos, count_upperMultiset]; split_ifs <;> omega
theorem pos_of_mem_upperMultiset {n : ℕ} (hn : 1 ≤ n) {m x : ℕ}
    (hx : x ∈ upperMultiset n m) : 0 < x := by
  rcases mem_upperMultiset_iff.mp hx with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
theorem le_of_mem_upperMultiset {n m x : ℕ} (hx : x ∈ upperMultiset n m) : x ≤ n := by
  rcases mem_upperMultiset_iff.mp hx with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
/-- Value complementation $x \mapsto n + 1 - x$ maps `lowerMultiset` to `upperMultiset`. -/
theorem map_sub_lowerMultiset_eq_upperMultiset {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (lowerMultiset n m).map (fun x ↦ n + 1 - x) = upperMultiset n m := by
  rw [lowerMultiset, upperMultiset, Multiset.map_add, Multiset.map_replicate, add_comm]
  have hn1 : n + 1 - 1 = n := by omega
  rw [hn1]; congr 1; ext y
  have hnodup : (((Finset.Icc 2 n).val).map fun x ↦ n + 1 - x).Nodup :=
    Multiset.Nodup.map_on (fun x₁ hx₁ x₂ hx₂ _ ↦ by
      rw [Finset.mem_val, Finset.mem_Icc] at hx₁ hx₂; omega) (Finset.Icc 2 n).nodup
  have hmem : y ∈ ((Finset.Icc 2 n).val).map (fun x ↦ n + 1 - x) ↔
      y ∈ (Finset.Icc 1 (n - 1)).val := by
    rw [Multiset.mem_map]; simp only [Finset.mem_val, Finset.mem_Icc]
    exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨n + 1 - y, ⟨by omega, by omega⟩, by omega⟩⟩
  by_cases hy : y ∈ (Finset.Icc 1 (n - 1)).val
  · rw [Multiset.count_eq_one_of_mem hnodup (hmem.mpr hy),
      Multiset.count_eq_one_of_mem (Finset.Icc 1 (n - 1)).nodup hy]
  · rw [Multiset.count_eq_zero.mpr (mt hmem.mp hy), Multiset.count_eq_zero.mpr hy]
/-- Value complementation $x \mapsto n + 1 - x$ maps `upperMultiset` to `lowerMultiset`. -/
theorem map_sub_upperMultiset_eq_lowerMultiset {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (upperMultiset n m).map (fun x ↦ n + 1 - x) = lowerMultiset n m := by
  rw [← map_sub_lowerMultiset_eq_upperMultiset hn m, Multiset.map_map]
  refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id' _)
  have := pos_of_mem_lowerMultiset hx; have := le_of_mem_lowerMultiset hn hx; dsimp; omega

/-! ### Section 2: Multiset permutations, Stirling & quasi-Stirling permutations -/

/-- Canonical alias for `M.permutations`: all distinct permutations of a multiset `M`. -/
abbrev multisetPerms (M : Multiset ℕ) : Finset (List ℕ) := M.permutations
theorem multisetPerms_coe (l : List ℕ) :
    multisetPerms (l : Multiset ℕ) = l.permutations.toFinset :=
  Multiset.permutations_coe l
@[grind =] theorem mem_multisetPerms_iff {M : Multiset ℕ} {π : List ℕ} :
    π ∈ multisetPerms M ↔ (π : Multiset ℕ) = M :=
  Multiset.mem_permutations
theorem length_of_mem_multisetPerms {M : Multiset ℕ} {π : List ℕ} (h : π ∈ multisetPerms M) :
    π.length = M.card :=
  Multiset.length_of_mem_permutations h
theorem count_of_mem_multisetPerms {M : Multiset ℕ} {π : List ℕ}
    (h : π ∈ multisetPerms M) (x : ℕ) : π.count x = M.count x := by
  rw [← Multiset.mem_permutations.mp h, Multiset.coe_count]
theorem mem_of_mem_multisetPerms {M : Multiset ℕ} {π : List ℕ}
    (h : π ∈ multisetPerms M) {x : ℕ} : x ∈ π ↔ x ∈ M := by
  rw [← Multiset.mem_permutations.mp h, Multiset.mem_coe]
theorem multisetPerms_zero : multisetPerms 0 = {[]} :=
  Multiset.permutations_zero

/-- A word $\pi$ is a *Stirling permutation* if $i < j < k$ and $\pi_i = \pi_k$ imply
$\pi_i < \pi_j$. -/
def IsStirlingPerm (π : List ℕ) : Prop :=
  ∀ (i j k : Fin π.length), i < j → j < k → π[i] = π[k] → π[i] < π[j]
theorem isStirlingPerm_def (π : List ℕ) : IsStirlingPerm π ↔
    ∀ (i j k : Fin π.length), i < j → j < k → π[i] = π[k] → π[i] < π[j] := by rfl

/-- A word $\pi$ is a *quasi-Stirling permutation* if there are no indices $i < j < k < \ell$ with
$\pi_i = \pi_k$, $\pi_j = \pi_\ell$, and $\pi_i \ne \pi_j$. -/
def IsQuasiStirling (π : List ℕ) : Prop :=
  ¬ ∃ (i j k l : Fin π.length),
    i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l] ∧ π[i] ≠ π[j]
theorem isQuasiStirling_def (π : List ℕ) : IsQuasiStirling π ↔ ¬ ∃ (i j k l : Fin π.length),
    i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l] ∧ π[i] ≠ π[j] := by rfl
instance : DecidablePred IsQuasiStirling := fun π ↦
  inferInstanceAs (Decidable (¬ ∃ (i j k l : Fin π.length),
    i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l] ∧ π[i] ≠ π[j]))

/-- The finite set $\overline{\mathcal{Q}}_{\mathcal{M}}$ of quasi-Stirling permutations on `M`. -/
def quasiStirlingPerms (M : Multiset ℕ) : Finset (List ℕ) :=
  (multisetPerms M).filter IsQuasiStirling
theorem quasiStirlingPerms_def (M : Multiset ℕ) :
    quasiStirlingPerms M = (multisetPerms M).filter IsQuasiStirling := by rfl
@[simp, grind =] theorem mem_quasiStirlingPerms_iff {M : Multiset ℕ} {π : List ℕ} :
    π ∈ quasiStirlingPerms M ↔ (π : Multiset ℕ) = M ∧ IsQuasiStirling π := by
  simp [quasiStirlingPerms]
theorem length_of_mem_quasiStirlingPerms {M : Multiset ℕ} {π : List ℕ}
    (h : π ∈ quasiStirlingPerms M) : π.length = M.card :=
  length_of_mem_multisetPerms (Finset.mem_of_mem_filter π h)
theorem count_of_mem_quasiStirlingPerms {M : Multiset ℕ} {π : List ℕ}
    (h : π ∈ quasiStirlingPerms M) (x : ℕ) : π.count x = M.count x :=
  count_of_mem_multisetPerms (Finset.mem_of_mem_filter π h) x
theorem mem_of_mem_quasiStirlingPerms {M : Multiset ℕ} {π : List ℕ}
    (h : π ∈ quasiStirlingPerms M) {x : ℕ} : x ∈ π ↔ x ∈ M :=
  mem_of_mem_multisetPerms (Finset.mem_of_mem_filter π h)
@[simp] theorem isQuasiStirling_nil : IsQuasiStirling [] := by rintro ⟨i, -⟩; exact Fin.elim0 i
@[simp] theorem isQuasiStirling_singleton (x : ℕ) : IsQuasiStirling [x] := by
  rintro ⟨i, j, _, _, hij, -⟩
  have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; rw [Fin.lt_def] at hij; omega
@[simp] theorem quasiStirlingPerms_zero : quasiStirlingPerms 0 = {[]} := by
  ext π; simp only [mem_quasiStirlingPerms_iff, Multiset.coe_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, isQuasiStirling_nil⟩⟩
/-- Every Stirling permutation is a quasi-Stirling permutation. -/
theorem IsStirlingPerm.isQuasiStirling {π : List ℕ} (h : IsStirlingPerm π) :
    IsQuasiStirling π := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl, -⟩
  have := h i j k hij hjk hik; have := h j k l hjk hkl hjl; omega

private theorem sublist_four_iff {π : List ℕ} {a b c d : ℕ} :
    [a, b, c, d] <+ π ↔ ∃ (i j k l : Fin π.length),
      i < j ∧ j < k ∧ k < l ∧ π[i] = a ∧ π[j] = b ∧ π[k] = c ∧ π[l] = d := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨fun ⟨f, hget⟩ ↦ ⟨f 0, f 1, f 2, f 3, f.lt_iff_lt.mpr (by rw [Fin.lt_def]; simp),
    f.lt_iff_lt.mpr (by rw [Fin.lt_def]; simp), f.lt_iff_lt.mpr (by rw [Fin.lt_def]; simp),
    (hget 0).symm, (hget 1).symm, (hget 2).symm, (hget 3).symm⟩, ?_⟩
  rintro ⟨i, j, k, l, hij, hjk, hkl, ha, hb, hc, hd⟩
  refine ⟨OrderEmbedding.ofStrictMono ![i, j, k, l]
    (fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp_all <;> omega), fun p ↦ ?_⟩
  fin_cases p <;> first | exact ha.symm | exact hb.symm | exact hc.symm | exact hd.symm

/-- Sublist characterization: $\pi$ avoids alternating subwords $[a, b, a, b]$ with $a \ne b$. -/
theorem isQuasiStirling_iff_sublist (π : List ℕ) :
    IsQuasiStirling π ↔ ∀ a b : ℕ, a ≠ b → ¬ ([a, b, a, b] <+ π) := by
  rw [isQuasiStirling_def]
  refine ⟨fun h a b hab hsub ↦ ?_, fun h ⟨i, j, k, l, hij, hjk, hkl, hik, hjl, hij_ne⟩ ↦
    h π[i] π[j] hij_ne
      (sublist_four_iff.mpr ⟨i, j, k, l, hij, hjk, hkl, rfl, rfl, hik.symm, hjl.symm⟩)⟩
  obtain ⟨i, j, k, l, hij, hjk, hkl, ha, hb, hc, hd⟩ := sublist_four_iff.mp hsub
  exact h ⟨i, j, k, l, hij, hjk, hkl, ha.trans hc.symm, hb.trans hd.symm, by omega⟩
/-- Any sublist of a quasi-Stirling permutation is quasi-Stirling. -/
theorem IsQuasiStirling.sublist {π₁ π₂ : List ℕ} (h : IsQuasiStirling π₂) (hsub : π₁ <+ π₂) :
    IsQuasiStirling π₁ := by
  rw [isQuasiStirling_iff_sublist] at h ⊢; exact fun a b hab h1 ↦ h a b hab (h1.trans hsub)
/-- Mapping a word by a function injective on its letters preserves `IsQuasiStirling`. -/
theorem isQuasiStirling_map_iff_of_injOn {π : List ℕ} {f : ℕ → ℕ}
    (hf : Set.InjOn f {x | x ∈ π}) : IsQuasiStirling (π.map f) ↔ IsQuasiStirling π := by
  simp only [isQuasiStirling_iff_sublist]
  refine ⟨fun h a b hab hsub ↦ h (f a) (f b)
    (fun heq ↦ hab (hf (hsub.subset (by simp)) (hsub.subset (by simp)) heq)) (hsub.map f), ?_⟩
  intro h x y hxy hsub; obtain ⟨u, hu_sub, hu_map⟩ := List.sublist_map_iff.mp hsub
  match u with
  | [a, b, c, d] =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu_map
    obtain ⟨hfa, hfb, hfc, hfd⟩ := hu_map
    have hc : c = a := hf (hu_sub.subset (by simp)) (hu_sub.subset (by simp)) (hfc.symm.trans hfa)
    have hd : d = b := hf (hu_sub.subset (by simp)) (hu_sub.subset (by simp)) (hfd.symm.trans hfb)
    rw [hc, hd] at hu_sub
    exact h a b (fun hab ↦ hxy (hfa.trans ((congrArg f hab).trans hfb.symm))) hu_sub
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    have hlen := congrArg List.length hu_map; simp at hlen
/-- Prepending a fresh letter `r ∉ π` preserves `IsQuasiStirling`. -/
theorem isQuasiStirling_cons_of_not_mem {r : ℕ} {π : List ℕ} (hr : r ∉ π) :
    IsQuasiStirling (r :: π) ↔ IsQuasiStirling π := by
  refine ⟨fun h ↦ h.sublist (List.sublist_cons_self r π), fun h ↦ ?_⟩
  rw [isQuasiStirling_iff_sublist] at h ⊢; intro a b hab hsub
  cases hsub with
  | cons _ hsub' => exact h a b hab hsub'
  | cons_cons _ hsub' => exact hr (hsub'.subset (by simp))

/-- Assembles `blocks = [α₁, ..., αₖ]` and `α₀` into $r \alpha_1 r \dots r \alpha_k r \alpha_0$. -/
def assembleBlocks (r : ℕ) (blocks : List (List ℕ)) (α₀ : List ℕ) : List ℕ :=
  r :: ((blocks.flatMap fun b ↦ b ++ [r]) ++ α₀)
theorem assembleBlocks_def (r : ℕ) (blocks : List (List ℕ)) (α₀ : List ℕ) :
    assembleBlocks r blocks α₀ = r :: ((blocks.flatMap fun b ↦ b ++ [r]) ++ α₀) := by rfl
@[simp] theorem assembleBlocks_nil (r : ℕ) (α₀ : List ℕ) :
    assembleBlocks r [] α₀ = r :: α₀ := by rfl
@[simp] theorem assembleBlocks_cons (r : ℕ) (b : List ℕ) (bs : List (List ℕ)) (α₀ : List ℕ) :
    assembleBlocks r (b :: bs) α₀ = r :: (b ++ assembleBlocks r bs α₀) := by
  simp [assembleBlocks, List.append_assoc]
@[simp] theorem assembleBlocks_ne_nil (r : ℕ) (blocks : List (List ℕ)) (α₀ : List ℕ) :
    assembleBlocks r blocks α₀ ≠ [] := List.cons_ne_nil _ _
theorem mem_assembleBlocks_iff {r x : ℕ} {blocks : List (List ℕ)} {α₀ : List ℕ} :
    x ∈ assembleBlocks r blocks α₀ ↔ x = r ∨ (∃ b' ∈ blocks, x ∈ b') ∨ x ∈ α₀ := by
  induction blocks with
  | nil => simp
  | cons b bs ih => rw [assembleBlocks_cons, List.mem_cons, List.mem_append, ih]; grind
theorem count_self_assembleBlocks {r : ℕ} {blocks : List (List ℕ)} {α₀ : List ℕ}
    (hb : ∀ b ∈ blocks, r ∉ b) (hα : r ∉ α₀) :
    (assembleBlocks r blocks α₀).count r = blocks.length + 1 := by
  induction blocks with
  | nil => simp [List.count_eq_zero.mpr hα]
  | cons b bs ih =>
    rw [assembleBlocks_cons, List.count_cons_self, List.count_append,
      List.count_eq_zero.mpr (hb b List.mem_cons_self),
      ih (fun b' hb' ↦ hb b' (List.mem_cons_of_mem b hb'))]; simp
theorem count_assembleBlocks_of_ne {r x : ℕ} (hx : x ≠ r)
    (blocks : List (List ℕ)) (α₀ : List ℕ) :
    (assembleBlocks r blocks α₀).count x = (blocks.map fun b ↦ b.count x).sum + α₀.count x := by
  induction blocks with
  | nil => simp [List.count_cons_of_ne hx.symm]
  | cons b bs ih =>
    rw [assembleBlocks_cons, List.count_cons_of_ne hx.symm, List.count_append, ih]
    simp [Nat.add_assoc]

private theorem sublist_cons_of_ne {x r : ℕ} {u l : List ℕ}
    (hx : x ≠ r) (h : x :: u <+ r :: l) : x :: u <+ l := by
  cases h with | cons _ h' => exact h' | cons_cons _ _ => exact absurd rfl hx
private theorem mem_of_pair_sublist_cons {a x r : ℕ} {u l : List ℕ}
    (h : a :: x :: u <+ r :: l) : x ∈ l := by
  cases h with
  | cons _ h' => exact h'.subset (by simp)
  | cons_cons _ h' => exact h'.subset (by simp)

private theorem isQuasiStirling_cons_append_cons_iff {r : ℕ} {b tail : List ℕ} (hrb : r ∉ b) :
    IsQuasiStirling (r :: (b ++ (r :: tail))) ↔
      IsQuasiStirling b ∧ IsQuasiStirling (r :: tail) ∧ List.Disjoint b tail := by
  refine ⟨fun h ↦ ⟨h.sublist ((List.sublist_append_left b _).trans (List.sublist_cons_self r _)),
    h.sublist ((List.sublist_append_right b _).trans (List.sublist_cons_self r _)),
    fun x hxb hxt ↦ ?_⟩, fun ⟨hb, hrt, hdisj⟩ ↦ ?_⟩
  · have hxr : x ≠ r := fun hxeq ↦ hrb (hxeq ▸ hxb)
    have hsub : [r, x, r, x] <+ r :: (b ++ (r :: tail)) := by
      refine List.Sublist.cons_cons r ?_
      simpa using (List.singleton_sublist.mpr hxb).append
        (List.Sublist.cons_cons r (List.singleton_sublist.mpr hxt))
    exact (isQuasiStirling_iff_sublist _).mp h r x hxr.symm hsub
  · rw [isQuasiStirling_iff_sublist] at hb hrt ⊢; intro x y hxy hsub
    obtain ⟨u, v, huv, hu, hv⟩ :=
      List.sublist_append_iff.mp (by simpa using hsub : [x, y, x, y] <+ (r :: b) ++ (r :: tail))
    match u with
    | [] => simp only [List.nil_append] at huv; rw [← huv] at hv; exact hrt x y hxy hv
    | [u₁] =>
      simp only [List.singleton_append, List.cons.injEq] at huv
      rw [← huv.1] at hu; rw [← huv.2] at hv
      have hxr : x = r := (List.mem_cons.mp (hu.subset (by simp))).resolve_right
        fun hxb ↦ hdisj hxb (mem_of_pair_sublist_cons hv)
      rw [hxr] at hxy hv
      exact hrt r y hxy (List.Sublist.cons_cons r (sublist_cons_of_ne hxy.symm hv))
    | [u₁, u₂] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
      rw [← huv.1, ← huv.2.1] at hu; rw [← huv.2.2] at hv
      exact hdisj (mem_of_pair_sublist_cons hu) (mem_of_pair_sublist_cons hv)
    | [u₁, u₂, u₃] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
      rw [← huv.1, ← huv.2.1, ← huv.2.2.1] at hu; rw [← huv.2.2.2] at hv
      have hy_b : y ∈ b := mem_of_pair_sublist_cons hu
      exact hdisj hy_b ((List.mem_cons.mp (hv.subset (by simp))).resolve_left
        fun hyr ↦ hrb (hyr ▸ hy_b))
    | [u₁, u₂, u₃, u₄] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
      rw [← huv.1, ← huv.2.1, ← huv.2.2.1, ← huv.2.2.2.1] at hu
      have hx_b : x ∈ b := by
        cases hu with
        | cons _ hu' => exact hu'.subset List.mem_cons_self
        | cons_cons _ hu' => exact hu'.subset (List.mem_cons_of_mem y List.mem_cons_self)
      exact hb x y hxy (sublist_cons_of_ne (fun (hxr : x = r) ↦ hrb (hxr ▸ hx_b)) hu)
    | _ :: _ :: _ :: _ :: _ :: _ => have hlen := congrArg List.length huv; simp at hlen

/-- Multi-block decomposition theorem for quasi-Stirling permutations. -/
theorem isQuasiStirling_assembleBlocks_iff {r : ℕ} {blocks : List (List ℕ)} {α₀ : List ℕ}
    (hb : ∀ b ∈ blocks, r ∉ b) (hα : r ∉ α₀) :
    IsQuasiStirling (assembleBlocks r blocks α₀) ↔ (∀ b ∈ blocks, IsQuasiStirling b) ∧
      IsQuasiStirling α₀ ∧ blocks.Pairwise List.Disjoint ∧ ∀ b ∈ blocks, List.Disjoint b α₀ := by
  induction blocks with
  | nil => simp [isQuasiStirling_cons_of_not_mem hα]
  | cons b bs ih =>
    have hb0 : r ∉ b := hb b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, r ∉ b' := fun b' hb' ↦ hb b' (List.mem_cons_of_mem b hb')
    rw [assembleBlocks_cons]
    have hrest : assembleBlocks r bs α₀ = r :: ((bs.flatMap fun b' ↦ b' ++ [r]) ++ α₀) := by rfl
    rw [hrest, isQuasiStirling_cons_append_cons_iff hb0, ← hrest, ih hbs]
    have hdisj_iff : List.Disjoint b ((bs.flatMap fun b' ↦ b' ++ [r]) ++ α₀) ↔
        (∀ b' ∈ bs, List.Disjoint b b') ∧ List.Disjoint b α₀ := by
      simp only [List.Disjoint, List.mem_append, List.mem_flatMap, List.mem_singleton]; grind
    rw [hdisj_iff]; simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]; tauto

/-- Splits a word `l` at every occurrence of `r` into `(blocks, α₀)`. -/
def disassembleBlocks (r : ℕ) : List ℕ → List (List ℕ) × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let p := disassembleBlocks r xs
    if x = r then ([] :: p.1, p.2)
    else match p.1 with | [] => ([], x :: p.2) | b :: bs => ((x :: b) :: bs, p.2)
theorem disassembleBlocks_flatMap_append (r : ℕ) (l : List ℕ) :
    ((disassembleBlocks r l).1.flatMap fun b ↦ b ++ [r]) ++ (disassembleBlocks r l).2 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [disassembleBlocks]; split_ifs with hxr
    · subst hxr; simpa using ih
    · cases h1 : (disassembleBlocks r xs).1 with
      | nil => rw [h1] at ih; simpa using ih
      | cons b bs => rw [h1] at ih; simpa [List.append_assoc] using ih
theorem disassembleBlocks_not_mem (r : ℕ) (l : List ℕ) :
    (∀ b ∈ (disassembleBlocks r l).1, r ∉ b) ∧ r ∉ (disassembleBlocks r l).2 := by
  induction l with
  | nil => simp [disassembleBlocks]
  | cons x xs ih =>
    simp only [disassembleBlocks]; split_ifs with hxr
    · grind
    · cases h1 : (disassembleBlocks r xs).1 <;> grind
theorem length_fst_disassembleBlocks (r : ℕ) (l : List ℕ) :
    (disassembleBlocks r l).1.length = l.count r := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [disassembleBlocks]; split_ifs with hxr
    · subst hxr; simp [ih]
    · rw [List.count_cons_of_ne hxr]
      cases h1 : (disassembleBlocks r xs).1 <;> · rw [h1] at ih; simpa using ih
theorem assembleBlocks_disassembleBlocks (r : ℕ) (tail : List ℕ) :
    assembleBlocks r (disassembleBlocks r tail).1 (disassembleBlocks r tail).2 = r :: tail :=
  congrArg (r :: ·) (disassembleBlocks_flatMap_append r tail)
private theorem disassembleBlocks_of_not_mem {r : ℕ} :
    ∀ {α : List ℕ}, r ∉ α → disassembleBlocks r α = ([], α)
  | [], _ => rfl
  | x :: xs, h => by
    have hxr : x ≠ r := fun heq ↦ h (heq ▸ List.mem_cons_self)
    simp [disassembleBlocks, hxr,
      disassembleBlocks_of_not_mem (fun hm ↦ h (List.mem_cons_of_mem x hm))]
private theorem disassembleBlocks_append_cons {r : ℕ} (rest : List ℕ) :
    ∀ {b : List ℕ}, r ∉ b → disassembleBlocks r (b ++ (r :: rest)) =
      (b :: (disassembleBlocks r rest).1, (disassembleBlocks r rest).2)
  | [], _ => by simp [disassembleBlocks]
  | x :: xs, h => by
    have hxr : x ≠ r := fun heq ↦ h (heq ▸ List.mem_cons_self)
    simp [List.cons_append, disassembleBlocks, hxr,
      disassembleBlocks_append_cons rest (fun hm ↦ h (List.mem_cons_of_mem x hm))]
theorem disassembleBlocks_flatMap_of_not_mem {r : ℕ} {bs : List (List ℕ)} {α : List ℕ}
    (hbs : ∀ b ∈ bs, r ∉ b) (hα : r ∉ α) :
    disassembleBlocks r ((bs.flatMap fun b ↦ b ++ [r]) ++ α) = (bs, α) := by
  induction bs with
  | nil => simpa using disassembleBlocks_of_not_mem hα
  | cons b bs' ih =>
    have heq : ((b :: bs').flatMap fun b' ↦ b' ++ [r]) ++ α =
        b ++ (r :: ((bs'.flatMap fun b' ↦ b' ++ [r]) ++ α)) := by simp [List.append_assoc]
    rw [heq, disassembleBlocks_append_cons _ (hbs b List.mem_cons_self),
      ih (fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb'))]
/-- Unique recovery of `(blocks, α₀)` from `assembleBlocks r blocks α₀`. -/
theorem assembleBlocks_inj {r : ℕ} {bs₁ bs₂ : List (List ℕ)} {α₁ α₂ : List ℕ}
    (hbs₁ : ∀ b ∈ bs₁, r ∉ b) (hα₁ : r ∉ α₁) (hbs₂ : ∀ b ∈ bs₂, r ∉ b) (hα₂ : r ∉ α₂)
    (h : assembleBlocks r bs₁ α₁ = assembleBlocks r bs₂ α₂) : bs₁ = bs₂ ∧ α₁ = α₂ := by
  have h' := congrArg (disassembleBlocks r) (List.cons.inj h).2
  rw [disassembleBlocks_flatMap_of_not_mem hbs₁ hα₁,
    disassembleBlocks_flatMap_of_not_mem hbs₂ hα₂] at h'
  exact Prod.ext_iff.mp h'
/-- Every word starting with `r` decomposes uniquely as `assembleBlocks r blocks α₀`. -/
theorem existsUnique_assembleBlocks (r : ℕ) (tail : List ℕ) :
    ∃! p : List (List ℕ) × List ℕ, p.1.length = tail.count r ∧ (∀ b ∈ p.1, r ∉ b) ∧ r ∉ p.2 ∧
      assembleBlocks r p.1 p.2 = r :: tail := by
  refine ⟨disassembleBlocks r tail,
    ⟨length_fst_disassembleBlocks r tail, (disassembleBlocks_not_mem r tail).1,
      (disassembleBlocks_not_mem r tail).2, assembleBlocks_disassembleBlocks r tail⟩, ?_⟩
  rintro ⟨bs, α₀⟩ ⟨_, hbs, hα, heq⟩
  have hinj := assembleBlocks_inj hbs hα (disassembleBlocks_not_mem r tail).1
    (disassembleBlocks_not_mem r tail).2 (heq.trans (assembleBlocks_disassembleBlocks r tail).symm)
  exact Prod.ext hinj.1 hinj.2

/-- If at most one value has multiplicity $\ge 2$ in `M`, then every permutation of `M` is
automatically quasi-Stirling. -/
theorem quasiStirlingPerms_eq_multisetPerms_of_atMostOne_repeated {M : Multiset ℕ}
    (hM : ∀ x y, 2 ≤ M.count x → 2 ≤ M.count y → x = y) :
    quasiStirlingPerms M = multisetPerms M := by
  ext π; simp only [mem_quasiStirlingPerms_iff, mem_multisetPerms_iff, and_iff_left_iff_imp,
    isQuasiStirling_iff_sublist]; intro hπ a b hab hsub
  have ha : 2 ≤ M.count a := by
    rw [← hπ, Multiset.coe_count, ← List.replicate_sublist_iff]
    exact (List.Sublist.cons_cons a (List.Sublist.cons b
      (List.Sublist.cons_cons a (List.nil_sublist [b])))).trans hsub
  have hb : 2 ≤ M.count b := by
    rw [← hπ, Multiset.coe_count, ← List.replicate_sublist_iff]
    exact (List.Sublist.cons a (List.Sublist.cons_cons b
      (List.Sublist.cons a (List.Sublist.refl [b])))).trans hsub
  exact hab (hM a b ha hb)
@[simp] theorem quasiStirlingPerms_lowerMultiset (n m : ℕ) :
    quasiStirlingPerms (lowerMultiset n m) = multisetPerms (lowerMultiset n m) := by
  refine quasiStirlingPerms_eq_multisetPerms_of_atMostOne_repeated fun x y hx hy ↦ ?_
  rw [count_lowerMultiset] at hx hy
  have : x = 1 := by split_ifs at hx <;> omega
  have : y = 1 := by split_ifs at hy <;> omega
  omega
@[simp] theorem quasiStirlingPerms_upperMultiset (n m : ℕ) :
    quasiStirlingPerms (upperMultiset n m) = multisetPerms (upperMultiset n m) := by
  refine quasiStirlingPerms_eq_multisetPerms_of_atMostOne_repeated fun x y hx hy ↦ ?_
  rw [count_upperMultiset] at hx hy
  have : x = n := by split_ifs at hx <;> omega
  have : y = n := by split_ifs at hy <;> omega
  omega

private theorem filter_multisetPerms_coe (l : List ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (multisetPerms (l : Multiset ℕ)).filter P =
      (l.permutations'.filter fun π ↦ decide (P π)).toFinset := by ext π; simp
/-- Benchmark enumeration on $\mathcal{M} = \{1^2, 2^2\}$. -/
theorem quasiStirlingPerms_pair_two :
    quasiStirlingPerms ({1, 1, 2, 2} : Multiset ℕ) =
      {[1, 2, 2, 1], [2, 1, 1, 2], [1, 1, 2, 2], [2, 2, 1, 1]} := by
  have hcoe : ({1, 1, 2, 2} : Multiset ℕ) = (([1, 1, 2, 2] : List ℕ) : Multiset ℕ) := by rfl
  rw [quasiStirlingPerms, hcoe, filter_multisetPerms_coe]
  let res := ([1, 1, 2, 2] : List ℕ).permutations'.filter fun π ↦ decide (IsQuasiStirling π)
  have h1 : ∀ x ∈ res, x ∈ [[1, 2, 2, 1], [2, 1, 1, 2], [1, 1, 2, 2], [2, 2, 1, 1]] := by decide
  have h2 : ∀ x ∈ [[1, 2, 2, 1], [2, 1, 1, 2], [1, 1, 2, 2], [2, 2, 1, 1]], x ∈ res := by decide
  change res.toFinset = _; ext π
  simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using Iff.intro (h1 π) (h2 π)

/-! ### Unamended 4-index definition & source-statement discrepancy counterexample -/

/-- The literal unamended 4-index condition omitting $\pi_i \ne \pi_j$. -/
def IsUnamendedQuasiStirling (π : List ℕ) : Prop :=
  ¬ ∃ (i j k l : Fin π.length), i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l]
theorem isUnamendedQuasiStirling_def (π : List ℕ) : IsUnamendedQuasiStirling π ↔
    ¬ ∃ (i j k l : Fin π.length), i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l] := by rfl
instance : DecidablePred IsUnamendedQuasiStirling := fun π ↦
  inferInstanceAs (Decidable (¬ ∃ (i j k l : Fin π.length),
    i < j ∧ j < k ∧ k < l ∧ π[i] = π[k] ∧ π[j] = π[l]))
/-- Permutations of `M` satisfying `IsUnamendedQuasiStirling`. -/
def unamendedQuasiStirlingPerms (M : Multiset ℕ) : Finset (List ℕ) :=
  (multisetPerms M).filter IsUnamendedQuasiStirling
theorem unamendedQuasiStirlingPerms_def (M : Multiset ℕ) :
    unamendedQuasiStirlingPerms M = (multisetPerms M).filter IsUnamendedQuasiStirling := by rfl
@[simp] theorem mem_unamendedQuasiStirlingPerms_iff {M : Multiset ℕ} {π : List ℕ} :
    π ∈ unamendedQuasiStirlingPerms M ↔ (π : Multiset ℕ) = M ∧ IsUnamendedQuasiStirling π := by
  simp [unamendedQuasiStirlingPerms]

/-- Omitting $\pi_i \ne \pi_j$ in `IsQuasiStirling` additionally forces multiplicity $\le 3$. -/
theorem isUnamendedQuasiStirling_iff_isQuasiStirling_and_forall_count_le_three (π : List ℕ) :
    IsUnamendedQuasiStirling π ↔ IsQuasiStirling π ∧ ∀ x, π.count x ≤ 3 := by
  have hsub : IsUnamendedQuasiStirling π ↔ ∀ a b : ℕ, ¬ ([a, b, a, b] <+ π) := by
    rw [isUnamendedQuasiStirling_def]
    refine ⟨fun h a b hs ↦ ?_, fun h ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩ ↦
      h π[i] π[j] (sublist_four_iff.mpr ⟨i, j, k, l, hij, hjk, hkl, rfl, rfl, hik.symm, hjl.symm⟩)⟩
    obtain ⟨i, j, k, l, hij, hjk, hkl, ha, hb, hc, hd⟩ := sublist_four_iff.mp hs
    exact h ⟨i, j, k, l, hij, hjk, hkl, ha.trans hc.symm, hb.trans hd.symm⟩
  rw [hsub, isQuasiStirling_iff_sublist]
  refine ⟨fun h ↦ ⟨fun a b _ ↦ h a b, fun x ↦ ?_⟩, fun ⟨hqs, hcnt⟩ a b hab_sub ↦ ?_⟩
  · by_contra hx
    have h4 : List.replicate 4 x <+ π := List.replicate_sublist_iff.mpr (by omega)
    exact h x x h4
  · by_cases hab : a = b
    · subst hab; have h4 : List.replicate 4 a <+ π := hab_sub
      have := List.replicate_sublist_iff.mp h4; have := hcnt a; omega
    · exact hqs a b hab hab_sub

private theorem coe_eq_rep_three_two {w : List ℕ}
    (h1 : w.count 1 = 3) (h2 : w.count 2 = 2) (hall : ∀ x ∈ w, x = 1 ∨ x = 2) :
    (w : Multiset ℕ) = Multiset.replicate 3 1 + Multiset.replicate 2 2 := by
  ext x; rw [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate]
  by_cases hx1 : x = 1
  · subst hx1; simp [h1]
  · by_cases hx2 : x = 2
    · subst hx2; simp [h2]
    · have hnot : x ∉ w := fun hm ↦ by rcases hall x hm with rfl | rfl <;> omega
      rw [List.count_eq_zero.mpr hnot]; split_ifs <;> omega

/-- Counterexample showing that under `IsUnamendedQuasiStirling`, $\{1^3, 2^2\}$ ($n = 2, K = 5$)
has $5$ valid permutations whereas $\{1^4, 2\} = \{1^{K-n+1}, 2\}$ has none. -/
theorem unamendedQuasiStirlingPerms_counterexample :
    (unamendedQuasiStirlingPerms (multisetOfCounts 2 ![3, 2])).card = 5 ∧
      unamendedQuasiStirlingPerms (lowerMultiset 2 4) = ∅ := by
  constructor
  · let valid5 : Finset (List ℕ) :=
      {[1, 1, 1, 2, 2], [1, 1, 2, 2, 1], [1, 2, 2, 1, 1], [2, 1, 1, 1, 2], [2, 2, 1, 1, 1]}
    have hm : multisetOfCounts 2 ![3, 2] = Multiset.replicate 3 1 + Multiset.replicate 2 2 := by
      rw [multisetOfCounts, Fin.sum_univ_two]; rfl
    have heq : unamendedQuasiStirlingPerms (multisetOfCounts 2 ![3, 2]) = valid5 := by
      ext π; rw [mem_unamendedQuasiStirlingPerms_iff, hm]
      constructor
      · rintro ⟨hcoe, hqs⟩
        have hlen : π.length = 5 := by have := congrArg Multiset.card hcoe; simpa using this
        have hc1 : π.count 1 = 3 := by have := congrArg (Multiset.count 1) hcoe; simpa using this
        have hall : ∀ x ∈ π, x = 1 ∨ x = 2 := fun x hx ↦ by
          have hx' : x ∈ Multiset.replicate 3 1 + Multiset.replicate 2 2 :=
            hcoe ▸ Multiset.mem_coe.mpr hx
          simp at hx'; omega
        rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;>
          try (simp at hlen; done)
        rcases hall a (by simp) with rfl | rfl <;> rcases hall b (by simp) with rfl | rfl <;>
          rcases hall c (by simp) with rfl | rfl <;> rcases hall d (by simp) with rfl | rfl <;>
          rcases hall e (by simp) with rfl | rfl <;>
          (first
            | (exfalso; revert hc1; decide)
            | (simp [valid5]; done)
            | exact absurd hqs (by decide))
      · simp only [valid5, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨coe_eq_rep_three_two (by decide) (by decide) (by simp), by decide⟩
    rw [heq]; simp [valid5]
  · rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
    rw [mem_unamendedQuasiStirlingPerms_iff,
      isUnamendedQuasiStirling_iff_isQuasiStirling_and_forall_count_le_three] at hπ
    have hc1 : π.count 1 = 4 := by rw [← Multiset.coe_count, hπ.1, count_lowerMultiset_one]
    have := hπ.2.2 1; omega

/-! ### Section 3: Word statistics `asc`, `des`, `plat`, `wordFirst`, `wordLast` -/

/-- Zero-padded word $0 \pi_1 \dots \pi_K 0$. -/
def padded (π : List ℕ) : List ℕ := 0 :: (π ++ [0])
theorem padded_def (π : List ℕ) : padded π = 0 :: (π ++ [0]) := by rfl
@[simp] theorem length_padded (π : List ℕ) : (padded π).length = π.length + 2 := by simp [padded]
/-- Number of ascents $\mathrm{asc}(\pi)$ with $\pi_0 = \pi_{|\pi|+1} = 0$. -/
def asc (π : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) < (padded π)[i.val + 1]'(by simp; omega)).card
/-- Number of descents $\mathrm{des}(\pi)$ with $\pi_0 = \pi_{|\pi|+1} = 0$. -/
def des (π : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) > (padded π)[i.val + 1]'(by simp; omega)).card
/-- Number of plateaux $\mathrm{plat}(\pi)$ with $\pi_0 = \pi_{|\pi|+1} = 0$. -/
def plat (π : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) = (padded π)[i.val + 1]'(by simp; omega)).card
/-- Leftmost entry of a word (defaulting to `0` on `[]`). -/
def wordFirst (π : List ℕ) : ℕ := π.headD 0
/-- Rightmost entry of a word (defaulting to `0` on `[]`). -/
def wordLast (π : List ℕ) : ℕ := π.getLastD 0

theorem asc_def (π : List ℕ) : asc π = (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) < (padded π)[i.val + 1]'(by simp; omega)).card := by rfl
theorem des_def (π : List ℕ) : des π = (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) > (padded π)[i.val + 1]'(by simp; omega)).card := by rfl
theorem plat_def (π : List ℕ) : plat π = (Finset.univ.filter fun i : Fin (π.length + 1) ↦
    (padded π)[i.val]'(by simp; omega) = (padded π)[i.val + 1]'(by simp; omega)).card := by rfl
theorem wordFirst_def (π : List ℕ) : wordFirst π = π.headD 0 := by rfl
theorem wordLast_def (π : List ℕ) : wordLast π = π.getLastD 0 := by rfl
@[simp] theorem wordFirst_nil : wordFirst [] = 0 := by rfl
@[simp] theorem wordLast_nil : wordLast [] = 0 := by rfl
@[simp] theorem wordFirst_cons (x : ℕ) (π : List ℕ) : wordFirst (x :: π) = x := by rfl
theorem wordFirst_singleton (x : ℕ) : wordFirst [x] = x := by rfl
@[simp] theorem wordLast_singleton (x : ℕ) : wordLast [x] = x := by rfl
theorem wordLast_cons_of_ne_nil (x : ℕ) {π : List ℕ} (hπ : π ≠ []) :
    wordLast (x :: π) = wordLast π := by cases π with | nil => exact absurd rfl hπ | cons _ _ => rfl
theorem wordFirst_append_of_ne_nil {π₁ : List ℕ} (h₁ : π₁ ≠ []) (π₂ : List ℕ) :
    wordFirst (π₁ ++ π₂) = wordFirst π₁ := by
  cases π₁ with | nil => exact absurd rfl h₁ | cons _ _ => rfl
theorem wordLast_append_of_ne_nil :
    ∀ (π₁ : List ℕ) {π₂ : List ℕ}, π₂ ≠ [] → wordLast (π₁ ++ π₂) = wordLast π₂
  | [], _, _ => rfl
  | x :: xs, _, h₂ => by
    rw [List.cons_append, wordLast_cons_of_ne_nil x (List.append_ne_nil_of_right_ne_nil xs h₂),
      wordLast_append_of_ne_nil xs h₂]
theorem wordFirst_mem_of_ne_nil {π : List ℕ} (hπ : π ≠ []) : wordFirst π ∈ π := by
  cases π with | nil => exact absurd rfl hπ | cons _ _ => exact List.mem_cons_self
theorem wordLast_mem_of_ne_nil {π : List ℕ} (hπ : π ≠ []) : wordLast π ∈ π := by
  induction π with
  | nil => exact absurd rfl hπ
  | cons x xs ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons y ys =>
      rw [wordLast_cons_of_ne_nil x (List.cons_ne_nil y ys)]
      exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys))

private def countAdj (cmp : ℕ → ℕ → Prop) [DecidableRel cmp] : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, b :: xs => (if cmp a b then 1 else 0) + countAdj cmp b xs
private theorem countAdj_append (cmp : ℕ → ℕ → Prop) [DecidableRel cmp] :
    ∀ (a : ℕ) (l₁ l₂ : List ℕ),
      countAdj cmp a (l₁ ++ l₂) = countAdj cmp a l₁ + countAdj cmp (l₁.getLastD a) l₂
  | _, [], _ => by simp [countAdj]
  | a, b :: xs, l₂ => by
    simp only [List.cons_append, countAdj, countAdj_append cmp b xs l₂, Nat.add_assoc]
    have hlast : (b :: xs).getLastD a = xs.getLastD b := by cases xs <;> rfl
    rw [hlast]
private theorem card_filter_adj_eq_countAdj (cmp : ℕ → ℕ → Prop) [DecidableRel cmp] :
    ∀ (a : ℕ) (l : List ℕ),
      (Finset.univ.filter fun i : Fin l.length ↦ cmp ((a :: l)[i.val]) ((a :: l)[i.val + 1])).card =
        countAdj cmp a l
  | _, [] => by simp [countAdj]
  | a, b :: xs => by
    have ih := card_filter_adj_eq_countAdj cmp b xs; rw [Finset.card_filter] at ih ⊢
    let g : Fin (xs.length + 1) → ℕ := fun i ↦
      if cmp ((a :: b :: xs)[i.val]) ((a :: b :: xs)[i.val + 1]'(by simp; omega)) then 1 else 0
    change (∑ i : Fin (xs.length + 1), g i) = _; rw [Fin.sum_univ_succ]
    have h0 : g 0 = if cmp a b then 1 else 0 := rfl
    have hs : ∑ i : Fin xs.length, g i.succ =
        ∑ i : Fin xs.length, if cmp ((b :: xs)[i.val]) ((b :: xs)[i.val + 1]) then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [h0, hs, ih]; rfl
private theorem padStat_eq_countAdj (cmp : ℕ → ℕ → Prop) [DecidableRel cmp] (π : List ℕ) :
    (Finset.univ.filter fun i : Fin (π.length + 1) ↦
      cmp ((padded π)[i.val]'(by simp; omega)) ((padded π)[i.val + 1]'(by simp; omega))).card =
      countAdj cmp 0 (π ++ [0]) := by
  have hlen : (π ++ [0]).length = π.length + 1 := by simp
  rw [← card_filter_adj_eq_countAdj cmp 0 (π ++ [0])]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hlen.symm i)
    (fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
    (fun _ _ _ _ heq ↦ (Fin.castOrderIso hlen.symm).injective heq) fun j hj ↦ ?_
  refine ⟨Fin.cast hlen j, ?_, by simp⟩
  rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
private theorem asc_eq_countAdj (π : List ℕ) : asc π = countAdj (· < ·) 0 (π ++ [0]) :=
  padStat_eq_countAdj (· < ·) π
private theorem des_eq_countAdj (π : List ℕ) : des π = countAdj (· > ·) 0 (π ++ [0]) :=
  padStat_eq_countAdj (· > ·) π
private theorem plat_eq_countAdj (π : List ℕ) : plat π = countAdj (· = ·) 0 (π ++ [0]) :=
  padStat_eq_countAdj (· = ·) π

@[simp] theorem asc_nil : asc [] = 0 := by simp [asc_eq_countAdj, countAdj]
@[simp] theorem des_nil : des [] = 0 := by simp [des_eq_countAdj, countAdj]
@[simp] theorem plat_nil : plat [] = 1 := by simp [plat_eq_countAdj, countAdj]
theorem asc_singleton {r : ℕ} (hr : 0 < r) : asc [r] = 1 := by simp [asc_eq_countAdj, countAdj, hr]
theorem des_singleton {r : ℕ} (hr : 0 < r) : des [r] = 1 := by simp [des_eq_countAdj, countAdj, hr]
theorem plat_singleton {r : ℕ} (hr : 0 < r) : plat [r] = 0 := by
  simp [plat_eq_countAdj, countAdj, hr.ne', hr.ne]
/-- Ascent, descent, and plateau counts partition all $|\pi| + 1$ padded transitions. -/
theorem asc_add_des_add_plat (π : List ℕ) : asc π + des π + plat π = π.length + 1 := by
  rw [asc_eq_countAdj, des_eq_countAdj, plat_eq_countAdj]
  have hsum : ∀ (a : ℕ) (l : List ℕ),
      countAdj (· < ·) a l + countAdj (· > ·) a l + countAdj (· = ·) a l = l.length := by
    intro a l; induction l generalizing a with
    | nil => rfl
    | cons b xs ih =>
      simp only [countAdj, List.length_cons]
      have : (if a < b then 1 else 0) + (if a > b then 1 else 0) + (if a = b then 1 else 0) = 1 :=
        by split_ifs <;> omega
      have := ih b; omega
  have h := hsum 0 (π ++ [0]); simp only [List.length_append, List.length_singleton] at h; exact h
theorem one_le_asc_of_ne_nil {π : List ℕ} (hπ : π ≠ []) (hpos : ∀ x ∈ π, 0 < x) : 1 ≤ asc π := by
  rcases List.exists_cons_of_ne_nil hπ with ⟨x, xs, rfl⟩
  rw [asc_eq_countAdj]
  simp only [List.cons_append, countAdj, hpos x List.mem_cons_self, ↓reduceIte]; omega
theorem one_le_des_of_ne_nil {π : List ℕ} (hπ : π ≠ []) (hpos : ∀ x ∈ π, 0 < x) : 1 ≤ des π := by
  rw [des_eq_countAdj, countAdj_append]
  have hlast : 0 < π.getLastD 0 := hpos (wordLast π) (wordLast_mem_of_ne_nil hπ)
  simp only [countAdj, gt_iff_lt, hlast, ↓reduceIte]; omega

/-- Concatenation law for `asc` when `π₂` is nonempty with positive entries. -/
theorem asc_append (π₁ : List ℕ) {π₂ : List ℕ} (h₂ : π₂ ≠ []) (hpos₂ : ∀ x ∈ π₂, 0 < x) :
    asc (π₁ ++ π₂) = asc π₁ + asc π₂ - 1 + if wordLast π₁ < wordFirst π₂ then 1 else 0 := by
  rcases List.exists_cons_of_ne_nil h₂ with ⟨y, ys, rfl⟩
  have hy : 0 < y := hpos₂ y List.mem_cons_self
  have ha1 : asc π₁ = countAdj (· < ·) 0 π₁ := by
    rw [asc_eq_countAdj, countAdj_append]; simp [countAdj]
  have ha2 : asc (y :: ys) = 1 + countAdj (· < ·) y (ys ++ [0]) := by
    rw [asc_eq_countAdj]; simp [countAdj, hy]
  rw [asc_eq_countAdj, List.append_assoc, countAdj_append, ha1, ha2]
  simp only [List.cons_append, countAdj, wordFirst_cons, wordLast]; omega
/-- Concatenation law for `des` when both factors are nonempty and `π₁` has positive entries. -/
theorem des_append {π₁ π₂ : List ℕ} (h₁ : π₁ ≠ []) (h₂ : π₂ ≠ []) (hpos₁ : ∀ x ∈ π₁, 0 < x) :
    des (π₁ ++ π₂) = des π₁ + des π₂ - 1 + if wordFirst π₂ < wordLast π₁ then 1 else 0 := by
  rcases List.exists_cons_of_ne_nil h₂ with ⟨y, ys, rfl⟩
  have hlast : 0 < π₁.getLastD 0 := hpos₁ (wordLast π₁) (wordLast_mem_of_ne_nil h₁)
  have hd1 : des π₁ = countAdj (· > ·) 0 π₁ + 1 := by
    rw [des_eq_countAdj, countAdj_append]; simp only [countAdj, gt_iff_lt, hlast, ↓reduceIte]
  have hd2 : des (y :: ys) = countAdj (· > ·) y (ys ++ [0]) := by
    rw [des_eq_countAdj]; simp [countAdj]
  rw [des_eq_countAdj, List.append_assoc, countAdj_append, hd1, hd2]
  simp only [List.cons_append, countAdj, gt_iff_lt, wordFirst_cons, wordLast]; omega
/-- Concatenation law for `plat` on nonempty words of positive naturals. -/
theorem plat_append {π₁ π₂ : List ℕ} (h₁ : π₁ ≠ []) (h₂ : π₂ ≠ [])
    (hpos₁ : ∀ x ∈ π₁, 0 < x) (hpos₂ : ∀ x ∈ π₂, 0 < x) :
    plat (π₁ ++ π₂) = plat π₁ + plat π₂ + if wordLast π₁ = wordFirst π₂ then 1 else 0 := by
  rcases List.exists_cons_of_ne_nil h₂ with ⟨y, ys, rfl⟩
  have hy : 0 < y := hpos₂ y List.mem_cons_self
  have hlast : 0 < π₁.getLastD 0 := hpos₁ (wordLast π₁) (wordLast_mem_of_ne_nil h₁)
  have hp1 : plat π₁ = countAdj (· = ·) 0 π₁ := by
    rw [plat_eq_countAdj, countAdj_append]; simp only [countAdj, hlast.ne', ↓reduceIte]; omega
  have hp2 : plat (y :: ys) = countAdj (· = ·) y (ys ++ [0]) := by
    rw [plat_eq_countAdj]; simp [countAdj, hy.ne]
  rw [plat_eq_countAdj, List.append_assoc, countAdj_append, hp1, hp2]
  simp only [List.cons_append, countAdj, wordFirst_cons, wordLast]; omega
theorem asc_cons_of_ne_nil {r : ℕ} (hr : 0 < r) {π : List ℕ}
    (hπ : π ≠ []) (hpos : ∀ x ∈ π, 0 < x) :
    asc (r :: π) = asc π + if r < wordFirst π then 1 else 0 := by
  have h1 := asc_append [r] hπ hpos; have h2 := one_le_asc_of_ne_nil hπ hpos
  rw [List.singleton_append, asc_singleton hr, wordLast_singleton] at h1; omega
theorem des_cons_of_ne_nil {r : ℕ} (hr : 0 < r) {π : List ℕ}
    (hπ : π ≠ []) (hpos : ∀ x ∈ π, 0 < x) :
    des (r :: π) = des π + if wordFirst π < r then 1 else 0 := by
  have h1 := des_append (π₁ := [r]) (by simp) hπ (by simpa using hr)
  have h2 := one_le_des_of_ne_nil hπ hpos
  rw [List.singleton_append, des_singleton hr, wordLast_singleton] at h1; omega
theorem plat_cons_of_ne_nil {r : ℕ} (hr : 0 < r) {π : List ℕ}
    (hπ : π ≠ []) (hpos : ∀ x ∈ π, 0 < x) :
    plat (r :: π) = plat π + if r = wordFirst π then 1 else 0 := by
  simpa [plat_singleton hr] using plat_append (π₁ := [r]) (by simp) hπ (by simpa using hr) hpos

/-! ### Multi-block statistic formulas for `assembleBlocks` -/

@[simp] theorem wordFirst_assembleBlocks (r : ℕ) (blocks : List (List ℕ)) (α₀ : List ℕ) :
    wordFirst (assembleBlocks r blocks α₀) = r := by rfl
@[simp] theorem wordLast_assembleBlocks_nil (r : ℕ) (blocks : List (List ℕ)) :
    wordLast (assembleBlocks r blocks []) = r := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [assembleBlocks_cons, wordLast_cons_of_ne_nil r (by simp),
      wordLast_append_of_ne_nil b (assembleBlocks_ne_nil r bs []), ih]
theorem wordLast_assembleBlocks_of_ne_nil (r : ℕ) (blocks : List (List ℕ))
    {α₀ : List ℕ} (hα : α₀ ≠ []) : wordLast (assembleBlocks r blocks α₀) = wordLast α₀ := by
  rw [assembleBlocks, wordLast_cons_of_ne_nil r (List.append_ne_nil_of_right_ne_nil _ hα),
    wordLast_append_of_ne_nil _ hα]
private theorem pos_of_mem_assembleBlocks {r : ℕ} (hr : 0 < r)
    {blocks : List (List ℕ)} (hb_pos : ∀ b ∈ blocks, ∀ x ∈ b, 0 < x)
    {α₀ : List ℕ} (hα_pos : ∀ x ∈ α₀, 0 < x) {x : ℕ} (hx : x ∈ assembleBlocks r blocks α₀) :
    0 < x := by
  rcases mem_assembleBlocks_iff.mp hx with rfl | ⟨b, hb, hxb⟩ | hxα
  · exact hr
  · exact hb_pos b hb x hxb
  · exact hα_pos x hxα
private theorem pos_tail_assembleBlocks {r : ℕ} (hr : 0 < r) {b : List ℕ} {bs : List (List ℕ)}
    (hb_pos : ∀ b' ∈ b :: bs, ∀ x ∈ b', 0 < x) {α₀ : List ℕ} (hα_pos : ∀ x ∈ α₀, 0 < x) :
    ∀ x ∈ assembleBlocks r bs α₀, 0 < x :=
  fun _ hx ↦ pos_of_mem_assembleBlocks hr (fun b' hb' ↦ hb_pos b' (List.mem_cons_of_mem b hb'))
    hα_pos hx
private theorem pos_append_assembleBlocks {r : ℕ} (hr : 0 < r) {b : List ℕ} {bs : List (List ℕ)}
    (hb_pos : ∀ b' ∈ b :: bs, ∀ x ∈ b', 0 < x) {α₀ : List ℕ} (hα_pos : ∀ x ∈ α₀, 0 < x) :
    ∀ x ∈ b ++ assembleBlocks r bs α₀, 0 < x :=
  fun x hx ↦ (List.mem_append.mp hx).elim (hb_pos b List.mem_cons_self x)
    (pos_tail_assembleBlocks hr hb_pos hα_pos x)
/-- Unified ascent formula for `assembleBlocks r blocks α₀`. -/
theorem asc_assembleBlocks {r : ℕ} (hr : 0 < r)
    {blocks : List (List ℕ)} (hb_pos : ∀ b ∈ blocks, ∀ x ∈ b, 0 < x)
    {α₀ : List ℕ} (hα_pos : ∀ x ∈ α₀, 0 < x) :
    asc (assembleBlocks r blocks α₀) =
      (if α₀ = [] then 1 else asc α₀ + if r < wordFirst α₀ then 1 else 0) +
        ((blocks.filter (· ≠ [])).map fun b ↦
          asc b - 1 + (if r < wordFirst b then 1 else 0) + (if wordLast b < r then 1 else 0)).sum :=
  by
  induction blocks with
  | nil =>
    rcases eq_or_ne α₀ [] with rfl | hα
    · simp [asc_singleton hr]
    · simp [hα, asc_cons_of_ne_nil hr hα hα_pos]
  | cons b bs ih =>
    rw [assembleBlocks_cons]; specialize ih fun b' hb' ↦ hb_pos b' (List.mem_cons_of_mem b hb')
    by_cases hb : b = []
    · subst hb
      simp [asc_cons_of_ne_nil hr (assembleBlocks_ne_nil r bs α₀)
        (pos_tail_assembleBlocks hr hb_pos hα_pos), ih]
    · rw [asc_cons_of_ne_nil hr (List.append_ne_nil_of_left_ne_nil hb _)
        (pos_append_assembleBlocks hr hb_pos hα_pos), wordFirst_append_of_ne_nil hb _,
        asc_append b (assembleBlocks_ne_nil r bs α₀) (pos_tail_assembleBlocks hr hb_pos hα_pos),
        wordFirst_assembleBlocks]
      have := one_le_asc_of_ne_nil hb (hb_pos b List.mem_cons_self)
      simp only [List.filter_cons, decide_eq_true hb, ↓reduceIte, List.map_cons, List.sum_cons,
        ih]; omega
/-- Unified descent formula for `assembleBlocks r blocks α₀`. -/
theorem des_assembleBlocks {r : ℕ} (hr : 0 < r)
    {blocks : List (List ℕ)} (hb_pos : ∀ b ∈ blocks, ∀ x ∈ b, 0 < x)
    {α₀ : List ℕ} (hα_pos : ∀ x ∈ α₀, 0 < x) :
    des (assembleBlocks r blocks α₀) =
      (if α₀ = [] then 1 else des α₀ + if wordFirst α₀ < r then 1 else 0) +
        ((blocks.filter (· ≠ [])).map fun b ↦
          des b - 1 + (if wordFirst b < r then 1 else 0) + (if r < wordLast b then 1 else 0)).sum :=
  by
  induction blocks with
  | nil =>
    rcases eq_or_ne α₀ [] with rfl | hα
    · simp [des_singleton hr]
    · simp [hα, des_cons_of_ne_nil hr hα hα_pos]
  | cons b bs ih =>
    rw [assembleBlocks_cons]; specialize ih fun b' hb' ↦ hb_pos b' (List.mem_cons_of_mem b hb')
    by_cases hb : b = []
    · subst hb
      simp [des_cons_of_ne_nil hr (assembleBlocks_ne_nil r bs α₀)
        (pos_tail_assembleBlocks hr hb_pos hα_pos), ih]
    · have hbc := hb_pos b List.mem_cons_self
      rw [des_cons_of_ne_nil hr (List.append_ne_nil_of_left_ne_nil hb _)
        (pos_append_assembleBlocks hr hb_pos hα_pos), wordFirst_append_of_ne_nil hb _,
        des_append hb (assembleBlocks_ne_nil r bs α₀) hbc, wordFirst_assembleBlocks]
      have := one_le_des_of_ne_nil hb hbc
      simp only [List.filter_cons, decide_eq_true hb, ↓reduceIte, List.map_cons, List.sum_cons,
        ih]; omega
/-- Unified plateau formula for `assembleBlocks r blocks α₀`. -/
theorem plat_assembleBlocks {r : ℕ} (hr : 0 < r)
    {blocks : List (List ℕ)} (hb_not_mem : ∀ b ∈ blocks, r ∉ b)
    (hb_pos : ∀ b ∈ blocks, ∀ x ∈ b, 0 < x)
    {α₀ : List ℕ} (hα_not_mem : r ∉ α₀) (hα_pos : ∀ x ∈ α₀, 0 < x) :
    plat (assembleBlocks r blocks α₀) =
      (if α₀ = [] then 0 else plat α₀) + (blocks.filter (· = [])).length +
        ((blocks.filter (· ≠ [])).map plat).sum := by
  induction blocks with
  | nil =>
    by_cases hα : α₀ = []
    · subst hα; simp [plat_singleton hr]
    · have hrf : r ≠ wordFirst α₀ := fun heq ↦ hα_not_mem (heq ▸ wordFirst_mem_of_ne_nil hα)
      simp [hα, plat_cons_of_ne_nil hr hα hα_pos, hrf]
  | cons b bs ih =>
    rw [assembleBlocks_cons]
    specialize ih (fun b' hb' ↦ hb_not_mem b' (List.mem_cons_of_mem b hb'))
      (fun b' hb' ↦ hb_pos b' (List.mem_cons_of_mem b hb'))
    by_cases hb : b = []
    · subst hb
      simp [plat_cons_of_ne_nil hr (assembleBlocks_ne_nil r bs α₀)
        (pos_tail_assembleBlocks hr hb_pos hα_pos), ih]; omega
    · have hbc := hb_pos b List.mem_cons_self; have hrb := hb_not_mem b List.mem_cons_self
      have hrf : r ≠ wordFirst b := fun heq ↦ hrb (heq ▸ wordFirst_mem_of_ne_nil hb)
      have hlr : wordLast b ≠ r := fun heq ↦ hrb (heq.symm ▸ wordLast_mem_of_ne_nil hb)
      rw [plat_cons_of_ne_nil hr (List.append_ne_nil_of_left_ne_nil hb _)
        (pos_append_assembleBlocks hr hb_pos hα_pos), wordFirst_append_of_ne_nil hb _,
        plat_append hb (assembleBlocks_ne_nil r bs α₀) hbc
          (pos_tail_assembleBlocks hr hb_pos hα_pos), wordFirst_assembleBlocks]
      simp [hb, hrf, hlr, ih]; omega

/-- Value complementation $x \mapsto n + 1 - x$ turns descents into ascents on $\{1, \dots, n\}$. -/
theorem des_map_sub_eq_asc {n : ℕ} {π : List ℕ} (hπ : ∀ x ∈ π, 1 ≤ x ∧ x ≤ n) :
    des π = asc (π.map fun x ↦ n + 1 - x) := by
  induction π with
  | nil => simp
  | cons x xs ih =>
    have hx := hπ x List.mem_cons_self
    have hxs : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ n := fun y hy ↦ hπ y (List.mem_cons_of_mem x hy)
    cases xs with
    | nil => simp [des_singleton (by omega : 0 < x), asc_singleton (by omega : 0 < n + 1 - x)]
    | cons y ys =>
      have hy := hxs y List.mem_cons_self
      rw [des_cons_of_ne_nil (by omega) (List.cons_ne_nil y ys)
        (fun z hz ↦ by have := hxs z hz; omega), List.map_cons,
        asc_cons_of_ne_nil (by omega : 0 < n + 1 - x) (by simp)
        (fun z hz ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; have := hxs t ht; omega), ih hxs]
      simp only [List.map_cons, wordFirst_cons]
      have hcmp : (y < x) ↔ (n + 1 - x < n + 1 - y) := by omega
      simp [hcmp]
/-- Value complementation $x \mapsto n + 1 - x$ turns ascents into descents on $\{1, \dots, n\}$. -/
theorem asc_map_sub_eq_des {n : ℕ} {π : List ℕ} (hπ : ∀ x ∈ π, 1 ≤ x ∧ x ≤ n) :
    asc π = des (π.map fun x ↦ n + 1 - x) := by
  have hmap : ∀ y ∈ π.map (fun x ↦ n + 1 - x), 1 ≤ y ∧ y ≤ n := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := hπ x hx; omega
  rw [des_map_sub_eq_asc hmap, List.map_map]
  rw [(List.map_congr_left fun x hx ↦ by have := hπ x hx; dsimp; omega).trans (List.map_id π)]
/-- Value complementation $x \mapsto n + 1 - x$ preserves plateaux on $\{1, \dots, n\}$. -/
theorem plat_map_sub_eq_plat {n : ℕ} {π : List ℕ} (hπ : ∀ x ∈ π, 1 ≤ x ∧ x ≤ n) :
    plat (π.map fun x ↦ n + 1 - x) = plat π := by
  have h1 := asc_add_des_add_plat (π.map fun x ↦ n + 1 - x); have h2 := asc_add_des_add_plat π
  rw [← des_map_sub_eq_asc hπ, ← asc_map_sub_eq_des hπ, List.length_map] at h1; omega

/-! ### Section 4: Extremal descent decomposition & enumeration on `lowerMultiset` -/

/-- Concatenates blocks `blocks = [π⁽¹⁾, ..., π⁽ᵐ⁾]` into $\pi^{(1)} 1 \dots \pi^{(m)} 1$. -/
def concatWithOnes (blocks : List (List ℕ)) : List ℕ := blocks.flatMap fun b ↦ b ++ [1]
theorem concatWithOnes_def (blocks : List (List ℕ)) :
    concatWithOnes blocks = blocks.flatMap fun b ↦ b ++ [1] := by rfl
@[simp] theorem concatWithOnes_nil : concatWithOnes [] = [] := by rfl
@[simp] theorem concatWithOnes_cons (b : List ℕ) (bs : List (List ℕ)) :
    concatWithOnes (b :: bs) = b ++ (1 :: concatWithOnes bs) := by
  simp [concatWithOnes, List.append_assoc]
theorem count_one_concatWithOnes (blocks : List (List ℕ)) :
    (concatWithOnes blocks).count 1 = (blocks.map fun b ↦ b.count 1).sum + blocks.length := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [concatWithOnes_cons, List.count_append, List.count_cons_self, ih]; simp; omega
theorem count_concatWithOnes_of_ne_one {x : ℕ} (hx : x ≠ 1) (blocks : List (List ℕ)) :
    (concatWithOnes blocks).count x = (blocks.map fun b ↦ b.count x).sum := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [concatWithOnes_cons, List.count_append, List.count_cons_of_ne hx.symm, ih]; simp
theorem concatWithOnes_inj {bs₁ bs₂ : List (List ℕ)}
    (hbs₁ : ∀ b ∈ bs₁, 1 ∉ b) (hbs₂ : ∀ b ∈ bs₂, 1 ∉ b)
    (h : concatWithOnes bs₁ = concatWithOnes bs₂) : bs₁ = bs₂ := by
  have heq : assembleBlocks 1 bs₁ [] = assembleBlocks 1 bs₂ [] := by
    simp [assembleBlocks, ← concatWithOnes_def, h]
  exact (assembleBlocks_inj hbs₁ List.not_mem_nil hbs₂ List.not_mem_nil heq).1

private def countGeTwo (π : List ℕ) : ℕ := (π.filter fun x ↦ decide (2 ≤ x)).length
@[simp] private theorem countGeTwo_nil : countGeTwo [] = 0 := rfl
private theorem countGeTwo_cons (x : ℕ) (xs : List ℕ) :
    countGeTwo (x :: xs) = (if 2 ≤ x then 1 else 0) + countGeTwo xs := by
  by_cases hx : 2 ≤ x <;> simp [countGeTwo, hx, Nat.add_comm]
private theorem des_le_countGeTwo_add_ite :
    ∀ {π : List ℕ}, π ≠ [] → (∀ x ∈ π, 1 ≤ x) →
      des π ≤ countGeTwo π + if wordLast π = 1 then 1 else 0
  | [], hne, _ => absurd rfl hne
  | [x], _, hpos => by
    have := hpos x List.mem_cons_self
    rw [des_singleton (by omega), wordLast_singleton, countGeTwo_cons, countGeTwo_nil]
    split_ifs <;> omega
  | x :: y :: ys, _, hpos => by
    have := hpos x List.mem_cons_self; have := hpos y (List.mem_cons_of_mem x List.mem_cons_self)
    have htl : ∀ z ∈ y :: ys, 1 ≤ z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    have ih := des_le_countGeTwo_add_ite (List.cons_ne_nil y ys) htl
    rw [des_cons_of_ne_nil (by omega) (List.cons_ne_nil y ys) (fun z h ↦ by have := htl z h; omega),
      wordLast_cons_of_ne_nil x (List.cons_ne_nil y ys), wordFirst_cons, countGeTwo_cons]
    split_ifs at ih ⊢ <;> omega
private theorem des_eq_countGeTwo_add_one_iff :
    ∀ {π : List ℕ}, π ≠ [] → (∀ x ∈ π, 1 ≤ x) →
      (des π = countGeTwo π + 1 ↔ wordLast π = 1 ∧ π.IsChain fun x y ↦ 2 ≤ x → y < x)
  | [], hne, _ => absurd rfl hne
  | [x], _, hpos => by
    have := hpos x List.mem_cons_self
    rw [des_singleton (by omega), wordLast_singleton, countGeTwo_cons, countGeTwo_nil]
    rcases eq_or_ne x 1 with rfl | hx1
    · simp
    · simp [hx1, show 2 ≤ x by omega]
  | x :: y :: ys, _, hpos => by
    have := hpos x List.mem_cons_self; have := hpos y (List.mem_cons_of_mem x List.mem_cons_self)
    have htl : ∀ z ∈ y :: ys, 1 ≤ z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    have hbound := des_le_countGeTwo_add_ite (List.cons_ne_nil y ys) htl
    have ih := des_eq_countGeTwo_add_one_iff (List.cons_ne_nil y ys) htl
    rw [des_cons_of_ne_nil (by omega) (List.cons_ne_nil y ys) (fun z h ↦ by have := htl z h; omega),
      wordLast_cons_of_ne_nil x (List.cons_ne_nil y ys), wordFirst_cons, countGeTwo_cons,
      List.isChain_cons_cons]
    by_cases hx2 : 2 ≤ x
    · simp only [hx2, ↓reduceIte, forall_true_left]
      refine ⟨fun heq ↦ ?_, fun ⟨hw, hyx, hc⟩ ↦ by simp [hyx, ih.mpr ⟨hw, hc⟩]; omega⟩
      have hyx : y < x := by split_ifs at heq hbound <;> omega
      obtain ⟨hw, hc⟩ := ih.mp (by split_ifs at heq hbound <;> omega); exact ⟨hw, hyx, hc⟩
    · obtain rfl : x = 1 := by omega
      simp [show ¬ (y < 1) by omega, show ¬ (2 ≤ 1) by decide, ih]
private theorem countGeTwo_of_coe_eq_lowerMultiset {n m : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : (π : Multiset ℕ) = lowerMultiset n m) : countGeTwo π = n - 1 := by
  have hcard : Multiset.card ((π : Multiset ℕ).filter fun x ↦ 2 ≤ x) =
      Multiset.card ((lowerMultiset n m).filter fun x ↦ 2 ≤ x) := by rw [hπ]
  rw [Multiset.filter_coe, Multiset.coe_card] at hcard; change countGeTwo π = _ at hcard
  rw [hcard, lowerMultiset, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [Multiset.mem_replicate] at hx; omega),
    Multiset.zero_add, Multiset.filter_eq_self.mpr (fun x hx ↦ (Finset.mem_Icc.mp hx).1),
    ← Finset.card_def, Nat.card_Icc]; omega
/-- Every permutation of `lowerMultiset n m` has at most `n` descents (for $1 \le n$, $1 \le m$). -/
theorem des_le_of_mem_lowerMultiset {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (lowerMultiset n m)) : des π ≤ n := by
  have hcoe : (π : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp hπ).1
  have hne : π ≠ [] := fun he ↦ lowerMultiset_ne_zero hm (he ▸ hcoe).symm
  have hbound := des_le_countGeTwo_add_ite hne
    (fun x hx ↦ pos_of_mem_lowerMultiset (hcoe ▸ Multiset.mem_coe.mpr hx))
  rw [countGeTwo_of_coe_eq_lowerMultiset hn hcoe] at hbound; split_ifs at hbound <;> omega
private theorem isChain_append_one_cons {b rest : List ℕ} (hb2 : ∀ x ∈ b, 2 ≤ x) :
    (b ++ (1 :: rest)).IsChain (fun x y ↦ 2 ≤ x → y < x) ↔
      b.SortedGT ∧ (1 :: rest).IsChain (fun x y ↦ 2 ≤ x → y < x) := by
  induction b with
  | nil => simp [List.sortedGT_nil]
  | cons x xs ih =>
    have hx2 : 2 ≤ x := hb2 x List.mem_cons_self
    have hxs2 : ∀ z ∈ xs, 2 ≤ z := fun z hz ↦ hb2 z (List.mem_cons_of_mem x hz)
    cases xs with
    | nil =>
      simp [List.isChain_cons_cons, hx2, List.sortedGT_cons, List.sortedGT_nil, show 1 < x by omega]
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons, hx2, forall_true_left,
        List.sortedGT_cons] at ih ⊢
      rw [ih hxs2, ← List.sortedGT_cons]
      refine ⟨fun ⟨hyx, hys, hrest⟩ ↦ ⟨⟨fun z hz ↦ ?_, hys⟩, hrest⟩,
        fun ⟨⟨hxz, hys⟩, hrest⟩ ↦ ⟨hxz y List.mem_cons_self, hys, hrest⟩⟩
      exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hyx)
        fun hz' ↦ ((List.sortedGT_cons.mp hys).1 z hz').trans hyx
private theorem wordLast_and_isChain_concatWithOnes_iff {blocks : List (List ℕ)}
    (hne : blocks ≠ []) (hb2 : ∀ b ∈ blocks, ∀ x ∈ b, 2 ≤ x) :
    (wordLast (concatWithOnes blocks) = 1 ∧
      (concatWithOnes blocks).IsChain fun x y ↦ 2 ≤ x → y < x) ↔ ∀ b ∈ blocks, b.SortedGT := by
  induction blocks with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    have hb_cur : ∀ x ∈ b, 2 ≤ x := hb2 b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, ∀ x ∈ b', 2 ≤ x := fun b' hb' ↦ hb2 b' (List.mem_cons_of_mem b hb')
    rw [concatWithOnes_cons, isChain_append_one_cons hb_cur]
    cases bs with
    | nil => simp [wordLast_append_of_ne_nil b (List.cons_ne_nil 1 [])]
    | cons b₂ bs' =>
      have hc_ne : concatWithOnes (b₂ :: bs') ≠ [] := by
        rw [concatWithOnes_cons]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      rw [wordLast_append_of_ne_nil b (List.cons_ne_nil _ _), wordLast_cons_of_ne_nil 1 hc_ne]
      have hchain1 : (1 :: concatWithOnes (b₂ :: bs')).IsChain (fun x y ↦ 2 ≤ x → y < x) ↔
          (concatWithOnes (b₂ :: bs')).IsChain (fun x y ↦ 2 ≤ x → y < x) := by
        rcases List.exists_cons_of_ne_nil hc_ne with ⟨z, zs, hcw⟩; rw [hcw]
        simp [List.isChain_cons_cons, show ¬ (2 ≤ 1) by decide]
      rw [hchain1]; have ih' := ih (List.cons_ne_nil b₂ bs') hbs
      exact ⟨fun ⟨w, s, c⟩ b' hb' ↦ (List.mem_cons.mp hb').elim (· ▸ s) (ih'.mp ⟨w, c⟩ b'),
        fun hall ↦ ⟨(ih'.mpr fun b' hb' ↦ hall b' (List.mem_cons_of_mem b hb')).1,
          hall b List.mem_cons_self, (ih'.mpr fun b' hb' ↦ hall b' (List.mem_cons_of_mem b hb')).2⟩⟩

private theorem forall_one_not_mem_of_concatWithOnes {m : ℕ} {π : List ℕ} (hc1 : π.count 1 = m)
    {bs : List (List ℕ)} (hlen : bs.length = m) (heq : π = concatWithOnes bs) :
    ∀ b ∈ bs, 1 ∉ b := by
  intro b hb h1b; have hc := count_one_concatWithOnes bs; rw [← heq, hc1, hlen] at hc
  have hle : b.count 1 ≤ (bs.map fun b' ↦ b'.count 1).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have := List.count_pos_iff.mpr h1b; omega
/-- Extremal descent decomposition on `lowerMultiset n m`: for $1 \le m$, $1 \le n$, and
$\pi \in \overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$, $\mathrm{des}(\pi) = n$ iff there exists a
unique list `blocks` of $m$ strictly decreasing sequences with `π = concatWithOnes blocks`. -/
theorem des_eq_iff_existsUnique_concatWithOnes {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (lowerMultiset n m)) :
    des π = n ↔ ∃! blocks : List (List ℕ),
      blocks.length = m ∧ (∀ b ∈ blocks, b.SortedGT) ∧ π = concatWithOnes blocks := by
  have hcoe : (π : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp hπ).1
  have hne : π ≠ [] := fun he ↦ lowerMultiset_ne_zero hm (he ▸ hcoe).symm
  have hpos : ∀ x ∈ π, 1 ≤ x :=
    fun x hx ↦ pos_of_mem_lowerMultiset (hcoe ▸ Multiset.mem_coe.mpr hx)
  have hc1 : π.count 1 = m := by rw [← Multiset.coe_count, hcoe, count_lowerMultiset_one]
  have hn_eq : countGeTwo π + 1 = n := by rw [countGeTwo_of_coe_eq_lowerMultiset hn hcoe]; omega
  rw [← hn_eq, des_eq_countGeTwo_add_one_iff hne hpos]
  have hb2_of_eq : ∀ {bs : List (List ℕ)}, bs.length = m → π = concatWithOnes bs →
      ∀ b ∈ bs, ∀ x ∈ b, 2 ≤ x := fun hlen heq b hb x hxb ↦ by
    have hx_ne1 : x ≠ 1 := fun hx1 ↦
      forall_one_not_mem_of_concatWithOnes hc1 hlen heq b hb (hx1 ▸ hxb)
    have hxm : x ∈ π := by
      rw [heq, concatWithOnes, List.mem_flatMap]; exact ⟨b, hb, List.mem_append_left _ hxb⟩
    have := hpos x hxm; omega
  constructor
  · rintro ⟨hlast, hchain⟩
    let p := disassembleBlocks 1 π
    have hp_eq : concatWithOnes p.1 ++ p.2 = π := disassembleBlocks_flatMap_append 1 π
    have hp_not1 : (∀ b ∈ p.1, 1 ∉ b) ∧ 1 ∉ p.2 := disassembleBlocks_not_mem 1 π
    have hp_len : p.1.length = m := (length_fst_disassembleBlocks 1 π).trans hc1
    have hp2_nil : p.2 = [] := by
      by_contra hp2_ne
      have hw := wordLast_append_of_ne_nil (concatWithOnes p.1) hp2_ne
      rw [hp_eq, hlast] at hw; exact hp_not1.2 (hw ▸ wordLast_mem_of_ne_nil hp2_ne)
    have hπ_cw : π = concatWithOnes p.1 := by rw [← hp_eq, hp2_nil, List.append_nil]
    have hp1_ne : p.1 ≠ [] := fun he ↦ by rw [he] at hp_len; simp at hp_len; omega
    refine ⟨p.1, ⟨hp_len, (wordLast_and_isChain_concatWithOnes_iff hp1_ne
      (hb2_of_eq hp_len hπ_cw)).mp ⟨hπ_cw ▸ hlast, hπ_cw ▸ hchain⟩, hπ_cw⟩,
      fun bs ⟨hlen, _, hbs_eq⟩ ↦ concatWithOnes_inj
        (forall_one_not_mem_of_concatWithOnes hc1 hlen hbs_eq) hp_not1.1 (hbs_eq.symm.trans hπ_cw)⟩
  · rintro ⟨bs, ⟨hlen, hsorted, hbs_eq⟩, _⟩
    have hbs_ne : bs ≠ [] := fun he ↦ by rw [he] at hlen; simp at hlen; omega
    have hwc := (wordLast_and_isChain_concatWithOnes_iff hbs_ne (hb2_of_eq hlen hbs_eq)).mpr hsorted
    exact ⟨hbs_eq.symm ▸ hwc.1, hbs_eq.symm ▸ hwc.2⟩
private def descBucket {n m : ℕ} (f : Fin (n - 1) → Fin m) (i : Fin m) : List ℕ :=
  (((List.finRange (n - 1)).reverse).filter fun j ↦ f j = i).map fun j ↦ j.val + 2
private theorem sortedGT_descBucket {n m : ℕ} (f : Fin (n - 1) → Fin m) (i : Fin m) :
    (descBucket f i).SortedGT := by
  have h2 : (List.finRange (n - 1)).reverse.SortedGT :=
    List.sortedGT_reverse.mpr (List.pairwise_lt_finRange (n - 1)).sortedLT
  have hmono : StrictMono fun j : Fin (n - 1) ↦ j.val + 2 := fun a b hab ↦ by
    rw [Fin.lt_def] at hab; dsimp; omega
  exact hmono.sortedGT_listMap.mpr ((h2.pairwise.filter _).sortedGT)
private theorem mem_descBucket_iff {n m : ℕ} (f : Fin (n - 1) → Fin m) (i : Fin m) (x : ℕ) :
    x ∈ descBucket f i ↔ ∃ j : Fin (n - 1), f j = i ∧ x = j.val + 2 := by
  simp only [descBucket, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, hfj, hxj⟩ ↦ ⟨j, hfj, hxj.symm⟩, fun ⟨j, hfj, hxj⟩ ↦ ⟨j, hfj, hxj.symm⟩⟩
private theorem sum_map_eq_sum_fin :
    ∀ (l : List (List ℕ)) (g : List ℕ → ℕ), (l.map g).sum = ∑ k : Fin l.length, g l[k.val]
  | [], _ => by simp
  | b :: bs, g => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_sum_fin bs g]; symm
    change (∑ k : Fin (bs.length + 1), g (b :: bs)[k.val]) = _; rw [Fin.sum_univ_succ]; rfl
private theorem eq_of_count_concatWithOnes_eq_one {x : ℕ} (hx1 : x ≠ 1) {bs : List (List ℕ)}
    (hc : (concatWithOnes bs).count x = 1) {a b : Fin bs.length}
    (ha : x ∈ bs[a.val]) (hb : x ∈ bs[b.val]) : a = b := by
  by_contra hne; classical
  rw [count_concatWithOnes_of_ne_one hx1, sum_map_eq_sum_fin] at hc
  let cntFn : Fin bs.length → ℕ := fun k ↦ bs[k.val].count x
  have hp : ({a, b} : Finset (Fin bs.length)).sum cntFn ≤ ∑ k, cntFn k :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [Finset.sum_pair hne] at hp; change ∑ k, cntFn k = 1 at hc
  have h1 := List.count_pos_iff.mpr ha; have h2 := List.count_pos_iff.mpr hb
  dsimp only [cntFn] at hp hc; omega
/-- Exact enumeration of quasi-Stirling permutations on $\{1^m, 2, \dots, n\}$ having maximal
descent count $n$: for $1 \le m$ and $1 \le n$, there are $m^{n-1}$ such permutations. -/
theorem card_filter_des_eq_lowerMultiset {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((quasiStirlingPerms (lowerMultiset n m)).filter fun π ↦ des π = n).card = m ^ (n - 1) := by
  classical
  let wordOfFun : (Fin (n - 1) → Fin m) → List ℕ :=
    fun f ↦ concatWithOnes (List.ofFn (descBucket f))
  have hnot1_fn : ∀ (f : Fin (n - 1) → Fin m), ∀ b ∈ List.ofFn (descBucket f), 1 ∉ b := by
    intro f b hb h1b; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨j, _, hj⟩ := (mem_descBucket_iff f i 1).mp h1b; omega
  have hcoe_word : ∀ f : Fin (n - 1) → Fin m, (wordOfFun f : Multiset ℕ) = lowerMultiset n m := by
    intro f; ext x; rw [Multiset.coe_count, count_lowerMultiset]
    by_cases hx1 : x = 1
    · subst hx1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, count_one_concatWithOnes, List.length_ofFn]
      have h0 : ((List.ofFn (descBucket f)).map fun b ↦ b.count 1).sum = 0 :=
        List.sum_eq_zero fun c hc ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact List.count_eq_zero.mpr (hnot1_fn f b hb)
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, count_concatWithOnes_of_ne_one hx1]
      rw [show ((List.ofFn (descBucket f)).map fun b ↦ b.count x).sum =
        ∑ i : Fin m, (descBucket f i).count x by rw [List.map_ofFn, List.sum_ofFn]; rfl]
      split_ifs with hx2
      · let j : Fin (n - 1) := ⟨x - 2, by omega⟩
        have hcnt : ∀ i : Fin m, (descBucket f i).count x = if i = f j then 1 else 0 := fun i ↦ by
          by_cases hij : i = f j
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
              List.count_eq_one_of_mem (sortedGT_descBucket f i).nodup]
            exact (mem_descBucket_iff f i x).mpr ⟨j, hij.symm, by dsimp [j]; omega⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, List.count_eq_zero, mem_descBucket_iff]
            rintro ⟨j', hfj', _⟩; exact hij ((Fin.ext (by dsimp [j]; omega) : j' = j) ▸ hfj'.symm)
        simp_rw [hcnt]; simp
      · exact Finset.sum_eq_zero fun i _ ↦ List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨j, _, rfl⟩ := (mem_descBucket_iff f i x).mp hm; have := j.isLt; omega
  have hmem_word : ∀ f : Fin (n - 1) → Fin m,
      wordOfFun f ∈ (quasiStirlingPerms (lowerMultiset n m)).filter fun π ↦ des π = n := fun f ↦ by
    have hqs : wordOfFun f ∈ quasiStirlingPerms (lowerMultiset n m) := by
      rw [quasiStirlingPerms_lowerMultiset, mem_multisetPerms_iff]; exact hcoe_word f
    have hc1 : (wordOfFun f).count 1 = m := by
      rw [← Multiset.coe_count, hcoe_word f, count_lowerMultiset_one]
    refine Finset.mem_filter.mpr ⟨hqs, (des_eq_iff_existsUnique_concatWithOnes hm hn hqs).mpr
      ⟨List.ofFn (descBucket f), ⟨List.length_ofFn, fun b hb ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; exact sortedGT_descBucket f i, rfl⟩,
        fun bs ⟨hlen, _, hbs_eq⟩ ↦ concatWithOnes_inj
          (forall_one_not_mem_of_concatWithOnes hc1 hlen hbs_eq) (hnot1_fn f) hbs_eq.symm⟩⟩
  have hinj_word : Function.Injective wordOfFun := fun f₁ f₂ heq ↦ by
    have hof := concatWithOnes_inj (hnot1_fn f₁) (hnot1_fn f₂) heq; funext j
    have hbi : descBucket f₁ (f₁ j) = descBucket f₂ (f₁ j) := by
      simpa [List.getD_eq_getElem?_getD] using
        congrArg (fun l : List (List ℕ) ↦ l.getD (f₁ j).val []) hof
    have hj_mem := (mem_descBucket_iff f₁ (f₁ j) (j.val + 2)).mpr ⟨j, rfl, rfl⟩
    rw [hbi, mem_descBucket_iff] at hj_mem; obtain ⟨j', hfj', _⟩ := hj_mem
    exact hfj'.symm.trans (congrArg f₂ (Fin.ext (by omega) : j' = j))
  have hsurj_word : ∀ π ∈ (quasiStirlingPerms (lowerMultiset n m)).filter fun π ↦ des π = n,
      ∃ f : Fin (n - 1) → Fin m, wordOfFun f = π := by
    intro π hπ_filt; rw [Finset.mem_filter] at hπ_filt; obtain ⟨hπ_qs, hπ_des⟩ := hπ_filt
    have hcoe : (π : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp hπ_qs).1
    have hc1 : π.count 1 = m := by rw [← Multiset.coe_count, hcoe, count_lowerMultiset_one]
    obtain ⟨bs, ⟨hlen, hsorted, hbs_eq⟩, _⟩ :=
      (des_eq_iff_existsUnique_concatWithOnes hm hn hπ_qs).mp hπ_des
    have hex_idx : ∀ j : Fin (n - 1), ∃ i : Fin m, j.val + 2 ∈ bs[i.val]'(by omega) := fun j ↦ by
      have hcnt1 : (concatWithOnes bs).count (j.val + 2) = 1 := by
        rw [← hbs_eq, ← Multiset.coe_count, hcoe, count_lowerMultiset]
        have := j.isLt; split_ifs <;> omega
      rw [count_concatWithOnes_of_ne_one (by omega)] at hcnt1
      have hmem_cw : ∃ b ∈ bs, j.val + 2 ∈ b := by
        by_contra hall; push Not at hall
        have h0 : (bs.map fun b ↦ b.count (j.val + 2)).sum = 0 :=
          List.sum_eq_zero fun c hc ↦ by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact List.count_eq_zero.mpr (hall b hb)
        omega
      obtain ⟨b, hb, hjb⟩ := hmem_cw; obtain ⟨idx, _, rfl⟩ := List.getElem_of_mem hb
      exact ⟨⟨idx, by omega⟩, hjb⟩
    let f : Fin (n - 1) → Fin m := fun j ↦ Classical.choose (hex_idx j)
    have hf_spec : ∀ j : Fin (n - 1), j.val + 2 ∈ bs[(f j).val]'(by omega) :=
      fun j ↦ Classical.choose_spec (hex_idx j)
    have hnot1_bs := forall_one_not_mem_of_concatWithOnes hc1 hlen hbs_eq
    have hbs_eq_fn : List.ofFn (descBucket f) = bs := by
      refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 ↦ ?_
      rw [List.getElem_ofFn]; let i : Fin m := ⟨idx, by simpa using h1⟩
      refine (sortedGT_descBucket f i).eq_of_mem_iff (hsorted bs[idx] (List.getElem_mem _)) ?_
      intro x; rw [mem_descBucket_iff]
      refine ⟨fun ⟨j, hfj, hxj⟩ ↦ ?_, fun hx_bi ↦ ?_⟩
      · simpa [hxj, congrArg Fin.val hfj] using hf_spec j
      · have hx_ne1 : x ≠ 1 := fun hx1 ↦ hnot1_bs bs[idx] (List.getElem_mem _) (hx1 ▸ hx_bi)
        have hx_π : x ∈ lowerMultiset n m := by
          rw [← hcoe, Multiset.mem_coe, hbs_eq, concatWithOnes, List.mem_flatMap]
          exact ⟨bs[idx], List.getElem_mem _, List.mem_append_left _ hx_bi⟩
        have hx_range : 2 ≤ x ∧ x ≤ n :=
          (mem_lowerMultiset_iff.mp hx_π).resolve_left fun h1' ↦ hx_ne1 h1'.1
        let j : Fin (n - 1) := ⟨x - 2, by omega⟩
        have hxj : x = j.val + 2 := by dsimp [j]; omega
        have hcnt_x : (concatWithOnes bs).count x = 1 := by
          rw [← hbs_eq, ← Multiset.coe_count, hcoe, count_lowerMultiset]; split_ifs <;> omega
        have heq_p := eq_of_count_concatWithOnes_eq_one hx_ne1 hcnt_x
          (a := ⟨(f j).val, by omega⟩) (b := ⟨idx, h2⟩) (hxj ▸ hf_spec j) hx_bi
        exact ⟨j, Fin.ext (by simpa using Fin.val_eq_of_eq heq_p), hxj⟩
    exact ⟨f, by dsimp [wordOfFun]; rw [hbs_eq_fn, hbs_eq.symm]⟩
  have hcard : ((quasiStirlingPerms (lowerMultiset n m)).filter fun π ↦ des π = n).card =
      (Finset.univ : Finset (Fin (n - 1) → Fin m)).card := by
    symm; refine Finset.card_bij (fun f _ ↦ wordOfFun f) (fun f _ ↦ hmem_word f)
      (fun _ _ _ _ h ↦ hinj_word h) fun π hπ ↦ ?_
    obtain ⟨f, hf⟩ := hsurj_word π hπ; exact ⟨f, Finset.mem_univ f, hf⟩
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### Section 5: Partial permutations, excedances, polynomials & generating series -/

/-- The finite set $\mathcal{J}_{N, r}$ of duplicate-free words of length $N - r$ over
$\{1, \dots, N\}$ (empty if $N < r$). -/
def partialPerms (N r : ℕ) : Finset (List ℕ) :=
  if r ≤ N then ((Finset.Icc 1 N).powersetCard (N - r)).biUnion fun s ↦ multisetPerms s.val else ∅
theorem partialPerms_def (N r : ℕ) : partialPerms N r = if r ≤ N then
    ((Finset.Icc 1 N).powersetCard (N - r)).biUnion fun s ↦ multisetPerms s.val else ∅ := by rfl
@[simp] theorem partialPerms_of_lt {N r : ℕ} (h : N < r) : partialPerms N r = ∅ := by
  rw [partialPerms, ite_eq_right_iff.mpr]; omega
theorem mem_partialPerms_iff {N r : ℕ} (hr : r ≤ N) {σ : List ℕ} :
    σ ∈ partialPerms N r ↔ σ.length = N - r ∧ σ.Nodup ∧ ∀ x ∈ σ, 1 ≤ x ∧ x ≤ N := by
  rw [partialPerms, ite_eq_left_iff.mpr fun h ↦ absurd hr h, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hσ⟩; rw [Finset.mem_powersetCard] at hs; rw [mem_multisetPerms_iff] at hσ
    refine ⟨by rw [← Multiset.coe_card, hσ, ← Finset.card_def, hs.2],
      by rw [← Multiset.coe_nodup, hσ]; exact s.nodup, fun x hx ↦ ?_⟩
    exact Finset.mem_Icc.mp (hs.1 (by rw [← Finset.mem_val, ← hσ]; exact hx))
  · rintro ⟨hlen, hnodup, hmem⟩
    refine ⟨σ.toFinset, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ Finset.mem_Icc.mpr (hmem x (List.mem_toFinset.mp hx)),
        by rw [List.toFinset_card_of_nodup hnodup, hlen]⟩, ?_⟩
    rw [mem_multisetPerms_iff, List.toFinset_val, hnodup.dedup]
@[simp] theorem partialPerms_self (N : ℕ) : partialPerms N N = {[]} := by
  ext σ; rw [mem_partialPerms_iff le_rfl]
  simp only [Nat.sub_self, List.length_eq_zero_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simp⟩

/-- Number of excedances $\mathrm{exc}(\sigma) = |\{1 \le i \le |\sigma| : \sigma_i > i\}|$. -/
def exc (σ : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 < σ[i]).card
theorem exc_def (σ : List ℕ) :
    exc σ = (Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 < σ[i]).card := by rfl
@[simp] theorem exc_nil : exc [] = 0 := by simp [exc]

/-- The set $\mathcal{S}_n$ of permutations of $\{1, \dots, n\}$ in one-line notation. -/
def symPerms (n : ℕ) : Finset (List ℕ) := partialPerms n 0
theorem symPerms_def (n : ℕ) : symPerms n = partialPerms n 0 := by rfl
@[simp, grind =] theorem mem_symPerms_iff {n : ℕ} {π : List ℕ} :
    π ∈ symPerms n ↔ π.length = n ∧ π.Nodup ∧ ∀ x ∈ π, 1 ≤ x ∧ x ≤ n := by
  simpa [symPerms] using mem_partialPerms_iff (Nat.zero_le n) (σ := π)
theorem symPerms_eq_multisetPerms (n : ℕ) :
    symPerms n = multisetPerms (Finset.Icc 1 n).val := by
  ext π; rw [mem_symPerms_iff, mem_multisetPerms_iff]
  constructor
  · rintro ⟨hlen, hnodup, hmem⟩
    have hsub : π.toFinset ⊆ Finset.Icc 1 n :=
      fun x hx ↦ Finset.mem_Icc.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : π.toFinset.card = (Finset.Icc 1 n).card := by
      rw [List.toFinset_card_of_nodup hnodup, Nat.card_Icc]; omega
    rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge, List.toFinset_val, hnodup.dedup]
  · intro hcoe
    refine ⟨by rw [← Multiset.coe_card, hcoe, ← Finset.card_def, Nat.card_Icc]; omega,
      by rw [← Multiset.coe_nodup, hcoe]; exact (Finset.Icc 1 n).nodup, fun x hx ↦ ?_⟩
    exact Finset.mem_Icc.mp (by rw [← Finset.mem_val, ← hcoe]; exact hx)
@[simp] theorem symPerms_zero : symPerms 0 = {[]} := partialPerms_self 0

/-- Trivariate quasi-Stirling enumerator $\overline{Q}_{\mathcal{M}}(t, u, v)$. -/
def quasiStirlingPoly {R : Type*} [CommSemiring R] (M : Multiset ℕ) (t u v : R) : R :=
  ∑ π ∈ quasiStirlingPerms M, t ^ des π * u ^ asc π * v ^ plat π
theorem quasiStirlingPoly_def {R : Type*} [CommSemiring R] (M : Multiset ℕ) (t u v : R) :
    quasiStirlingPoly M t u v =
      ∑ π ∈ quasiStirlingPerms M, t ^ des π * u ^ asc π * v ^ plat π := by rfl
/-- Univariate quasi-Stirling polynomial $\overline{Q}_{\mathcal{M}}(t, 1, 1)$. -/
def quasiStirlingUnaryPoly {R : Type*} [CommSemiring R] (M : Multiset ℕ) (t : R) : R :=
  quasiStirlingPoly M t 1 1
theorem quasiStirlingUnaryPoly_def {R : Type*} [CommSemiring R] (M : Multiset ℕ) (t : R) :
    quasiStirlingUnaryPoly M t = quasiStirlingPoly M t 1 1 := by rfl
theorem quasiStirlingUnaryPoly_eq_sum {R : Type*} [CommSemiring R] (M : Multiset ℕ) (t : R) :
    quasiStirlingUnaryPoly M t = ∑ π ∈ quasiStirlingPerms M, t ^ des π := by
  simp [quasiStirlingUnaryPoly, quasiStirlingPoly]
/-- Formal multivariate polynomial $\overline{Q}_{\mathcal{M}}(X_0, X_1, X_2)$. -/
noncomputable def quasiStirlingMvPoly {R : Type*} [CommSemiring R] (M : Multiset ℕ) :
    MvPolynomial (Fin 3) R :=
  quasiStirlingPoly M (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
theorem quasiStirlingMvPoly_def {R : Type*} [CommSemiring R] (M : Multiset ℕ) :
    quasiStirlingMvPoly (R := R) M =
      quasiStirlingPoly M (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := by rfl
@[simp] theorem eval_quasiStirlingMvPoly {R : Type*} [CommSemiring R]
    (M : Multiset ℕ) (t u v : R) :
    MvPolynomial.eval ![t, u, v] (quasiStirlingMvPoly M) = quasiStirlingPoly M t u v := by
  simp [quasiStirlingMvPoly, quasiStirlingPoly]
/-- `(asc, des, plat)`-preserving bijection invariance for `quasiStirlingPoly`. -/
theorem quasiStirlingPoly_eq_of_equiv {R : Type*} [CommSemiring R]
    {M₁ M₂ : Multiset ℕ} (e : quasiStirlingPerms M₁ ≃ quasiStirlingPerms M₂)
    (h : ∀ π : quasiStirlingPerms M₁,
      asc (e π).1 = asc π.1 ∧ des (e π).1 = des π.1 ∧ plat (e π).1 = plat π.1) (t u v : R) :
    quasiStirlingPoly M₁ t u v = quasiStirlingPoly M₂ t u v := by
  rw [quasiStirlingPoly, quasiStirlingPoly, ← Finset.sum_coe_sort (quasiStirlingPerms M₁),
    ← Finset.sum_coe_sort (quasiStirlingPerms M₂), ← e.sum_comp]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  obtain ⟨ha, hd, hp⟩ := h π; rw [ha, hd, hp]
/-- `(asc, des, plat)`-preserving bijection invariance for `quasiStirlingMvPoly`. -/
theorem quasiStirlingMvPoly_eq_of_equiv {R : Type*} [CommSemiring R]
    {M₁ M₂ : Multiset ℕ} (e : quasiStirlingPerms M₁ ≃ quasiStirlingPerms M₂)
    (h : ∀ π : quasiStirlingPerms M₁,
      asc (e π).1 = asc π.1 ∧ des (e π).1 = des π.1 ∧ plat (e π).1 = plat π.1) :
    quasiStirlingMvPoly (R := R) M₁ = quasiStirlingMvPoly (R := R) M₂ :=
  quasiStirlingPoly_eq_of_equiv e h _ _ _
/-- Bivariate Eulerian polynomial $A_n(t, u) = \sum_{\pi \in \mathcal{S}_n}
t^{\mathrm{des}(\pi)} u^{\mathrm{asc}(\pi)}$. -/
def bivariateEulerianPoly {R : Type*} [CommSemiring R] (n : ℕ) (t u : R) : R :=
  ∑ π ∈ symPerms n, t ^ des π * u ^ asc π
theorem bivariateEulerianPoly_def {R : Type*} [CommSemiring R] (n : ℕ) (t u : R) :
    bivariateEulerianPoly n t u = ∑ π ∈ symPerms n, t ^ des π * u ^ asc π := by rfl
@[simp] theorem bivariateEulerianPoly_zero {R : Type*} [CommSemiring R] (t u : R) :
    bivariateEulerianPoly 0 t u = 1 := by simp [bivariateEulerianPoly]
/-- Exponential generating series
$\widetilde{A}(t, u; z) = 1 + \sum_{n \ge 1} A_n(t, u) \frac{z^n}{n!}$. -/
noncomputable def tildeA {R : Type*} [CommRing R] [Algebra ℚ R] (t u : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1 else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * bivariateEulerianPoly n t u
theorem tildeA_def {R : Type*} [CommRing R] [Algebra ℚ R] (t u : R) :
    tildeA t u = PowerSeries.mk fun n ↦ if n = 0 then 1
      else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * bivariateEulerianPoly n t u := by rfl
@[simp] theorem coeff_zero_tildeA {R : Type*} [CommRing R] [Algebra ℚ R] (t u : R) :
    PowerSeries.coeff 0 (tildeA t u) = 1 := by simp [tildeA]
@[simp] theorem constantCoeff_tildeA {R : Type*} [CommRing R] [Algebra ℚ R] (t u : R) :
    PowerSeries.constantCoeff (tildeA t u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_zero_tildeA t u
theorem coeff_tildeA {R : Type*} [CommRing R] [Algebra ℚ R] (t u : R) (n : ℕ) :
    PowerSeries.coeff n (tildeA t u) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * bivariateEulerianPoly n t u := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [tildeA, *]

end Papers.arxiv_2106_04348
