module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Bitwise

/-!
# Dyadic Clopen Partitions of the Cantor Set and Finite-Rank Approximations

This module formalizes the dyadic tree index set $\mathcal{F}$, the canonical dyadic clopen
partition $(\Delta_{n,i})_{(n,i)\in\mathcal{F}}$ of the Cantor set $\Delta$, the indicator
functions $g_{n,i} = \mathds{1}_{\Delta_{n,i}} \in C(\Delta, \mathbb{R})$, the finite-rank
contractive conditional-expectation operators $E_n : C(\Delta, \mathbb{R}) \toL[\mathbb{R}]
C(\Delta, \mathbb{R})$ converging strongly to the identity, and the isometric identification of
$C(\Delta, \mathbb{R})$ inside $C(K, \mathbb{R})$ (and onto $C(K, \mathbb{R})$ when mesh
diameters shrink to zero) induced by an abstract dyadic clopen partition of a compact space `K`.

## Main declarations

- `Papers.arxiv_2108_03057.TreeIndex`, `Papers.arxiv_2108_03057.TreeIndex.le`: the dyadic tree
  index set $\mathcal{F} = \{(n, i) : n \in \mathbb{N},\, 0 \le i < 2^n\}$ and its partial order.
- `Papers.arxiv_2108_03057.wordOfIndex`: the length-`n` big-endian binary word of
  `i : Fin (2 ^ n)`.
- `Papers.arxiv_2108_03057.cantorClopen`: the dyadic clopen partition
  $(\Delta_{n,i})_{(n,i)\in\mathcal{F}}$ of `cantorSet`.
- `Papers.arxiv_2108_03057.cantorIndicator`, `Papers.arxiv_2108_03057.linftyToCantor`:
  continuous indicator functions $g_{n,i} = \mathds{1}_{\Delta_{n,i}}$ and the linear isometry
  $\ell_\infty^{2^n} \hookrightarrow C(\Delta, \mathbb{R})$.
- `Papers.arxiv_2108_03057.cantorApproxOp`,
  `Papers.arxiv_2108_03057.tendsto_cantorApproxOp_apply`,
  `Papers.arxiv_2108_03057.exists_cantorIndicator_approx`: finite-rank norm-one operators
  $E_n$ converging strongly to $I_{C(\Delta, \mathbb{R})}$.
- `Papers.arxiv_2108_03057.DyadicClopenPartition`,
  `Papers.arxiv_2108_03057.partitionSubspaceIso`,
  `Papers.arxiv_2108_03057.DyadicClopenPartition.homeomorphCantor`,
  `Papers.arxiv_2108_03057.DyadicClopenPartition.continuousMapEquivCantor`: abstract dyadic
  clopen partitions, induced linear isometric embeddings $C(\Delta, \mathbb{R}) \hookrightarrow
  C(K, \mathbb{R})$, and homeomorphisms $K \simeqₜ \Delta$ when diameters vanish.

## Source correspondence

- `main.tex` (Section 2, lines 217–224; Section 3, lines 245–253,
  289–294, 376–380, 428–435).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSet : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-! ### 1. Dyadic tree index set $\mathcal{F}$ and its partial order -/

/-- The dyadic tree index set $\mathcal{F} = \{(n, i) \mid n \in \mathbb{N},\; 0 \le i < 2^n\}$. -/
@[ext]
structure TreeIndex where
  /-- Tree level $n \in \mathbb{N}$. -/
  n : ℕ
  /-- Position $0 \le i < 2^n$ within level $n$. -/
  i : Fin (2 ^ n)

/-- The dyadic tree partial order on $\mathcal{F}$: $(n, i) \ge (m, j)$ iff $n \ge m$ and
$2^{n-m} j \le i \le 2^{n-m}(j + 1) - 1$. -/
def TreeIndex.le (a b : TreeIndex) : Prop :=
  b.n ≤ a.n ∧ 2 ^ (a.n - b.n) * b.i.1 ≤ a.i.1 ∧ a.i.1 ≤ 2 ^ (a.n - b.n) * (b.i.1 + 1) - 1

/-- Definitional expansion of `TreeIndex.le`. -/
theorem TreeIndex.le_def (a b : TreeIndex) :
    TreeIndex.le a b =
      (b.n ≤ a.n ∧ 2 ^ (a.n - b.n) * b.i.1 ≤ a.i.1 ∧
        a.i.1 ≤ 2 ^ (a.n - b.n) * (b.i.1 + 1) - 1) :=
  rfl

/-- `TreeIndex.le` is reflexive. -/
theorem TreeIndex.le_refl (a : TreeIndex) : TreeIndex.le a a := by
  refine ⟨Nat.le_refl a.n, ?_, ?_⟩ <;> simp

/-- `TreeIndex.le` is transitive. -/
theorem TreeIndex.le_trans {a b c : TreeIndex} (hab : TreeIndex.le a b) (hbc : TreeIndex.le b c) :
    TreeIndex.le a c := by
  rcases hab with ⟨hba, hba_lo, hba_hi⟩
  rcases hbc with ⟨hcb, hcb_lo, hcb_hi⟩
  have hca : c.n ≤ a.n := Nat.le_trans hcb hba
  have hdiff : a.n - c.n = (a.n - b.n) + (b.n - c.n) := by omega
  have hpow : 2 ^ (a.n - c.n) = 2 ^ (a.n - b.n) * 2 ^ (b.n - c.n) := by rw [hdiff, pow_add]
  have hp2 : 1 ≤ 2 ^ (b.n - c.n) := Nat.one_le_two_pow
  refine ⟨hca, ?_, ?_⟩
  · calc 2 ^ (a.n - c.n) * c.i.1
        = 2 ^ (a.n - b.n) * (2 ^ (b.n - c.n) * c.i.1) := by rw [hpow, Nat.mul_assoc]
      _ ≤ 2 ^ (a.n - b.n) * b.i.1 := Nat.mul_le_mul_left _ hcb_lo
      _ ≤ a.i.1 := hba_lo
  · have hb_succ : b.i.1 + 1 ≤ 2 ^ (b.n - c.n) * (c.i.1 + 1) := by
      have hpos : 1 ≤ 2 ^ (b.n - c.n) * (c.i.1 + 1) := Nat.mul_pos hp2 (Nat.succ_pos _)
      omega
    have hmul : 2 ^ (a.n - b.n) * (b.i.1 + 1) ≤ 2 ^ (a.n - c.n) * (c.i.1 + 1) := by
      rw [hpow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hb_succ
    omega

/-- At equal levels, `TreeIndex.le a b` holds iff `a = b`. -/
theorem TreeIndex.le_iff_eq_of_n_eq {a b : TreeIndex} (hn : a.n = b.n) :
    TreeIndex.le a b ↔ a = b := by
  constructor
  · rintro ⟨_, hlo, hhi⟩
    rcases a with ⟨n₁, i₁⟩
    rcases b with ⟨n₂, i₂⟩
    dsimp only at hn hlo hhi
    subst hn
    simp only [Nat.sub_self, pow_zero, one_mul] at hlo hhi
    congr 1
    exact Fin.ext (by omega)
  · rintro rfl
    exact TreeIndex.le_refl a

/-- `TreeIndex.le` is antisymmetric. -/
theorem TreeIndex.le_antisymm {a b : TreeIndex} (hab : TreeIndex.le a b)
    (hba : TreeIndex.le b a) : a = b :=
  (TreeIndex.le_iff_eq_of_n_eq (Nat.le_antisymm hba.1 hab.1)).mp hab

instance : PartialOrder TreeIndex where
  le := TreeIndex.le
  le_refl := TreeIndex.le_refl
  le_trans _ _ _ := TreeIndex.le_trans
  le_antisymm _ _ := TreeIndex.le_antisymm

/-- One-step characterization of `TreeIndex.le`: a level-`(n + 1)` node lies below `(n, i)` iff its
index is `2 * i` or `2 * i + 1`. -/
theorem TreeIndex.le_succ_left_iff (n : ℕ) (i : Fin (2 ^ n)) (j : Fin (2 ^ (n + 1))) :
    TreeIndex.le ⟨n + 1, j⟩ ⟨n, i⟩ ↔ j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 := by
  simp only [TreeIndex.le_def, Nat.add_sub_cancel_left, pow_one]
  omega

/-- Left child `(n + 1, 2 * i)` lies below `(n, i)`. -/
theorem TreeIndex.le_two_mul (n : ℕ) (i : Fin (2 ^ n)) :
    TreeIndex.le ⟨n + 1, ⟨2 * i.1, by rw [pow_succ']; omega⟩⟩ ⟨n, i⟩ :=
  (TreeIndex.le_succ_left_iff n i _).mpr (Or.inl rfl)

/-- Right child `(n + 1, 2 * i + 1)` lies below `(n, i)`. -/
theorem TreeIndex.le_two_mul_add_one (n : ℕ) (i : Fin (2 ^ n)) :
    TreeIndex.le ⟨n + 1, ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩⟩ ⟨n, i⟩ :=
  (TreeIndex.le_succ_left_iff n i _).mpr (Or.inr rfl)

/-! ### 2. Dyadic clopen partition $(\Delta_{n,i})$ of `cantorSet` and indicator functions -/

/-- The length-`n` big-endian binary word representing `i : Fin (2 ^ n)`. -/
def wordOfIndex (n : ℕ) (i : Fin (2 ^ n)) : List Bool :=
  List.ofFn fun k : Fin n ↦ i.1.testBit (n - 1 - k.1)

/-- `wordOfIndex n i` has length `n`. -/
@[simp, grind =]
theorem wordOfIndex_length (n : ℕ) (i : Fin (2 ^ n)) : (wordOfIndex n i).length = n := by
  simp [wordOfIndex]

/-- Appending `false` to `wordOfIndex n i` produces `wordOfIndex (n + 1) ⟨2 * i, _⟩`. -/
theorem wordOfIndex_two_mul (n : ℕ) (i : Fin (2 ^ n)) :
    wordOfIndex (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ = wordOfIndex n i ++ [false] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk_lt : k < n + 1 := by simpa using hk₁
  simp only [wordOfIndex, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
    List.getElem_singleton]
  split_ifs with hkn
  · have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [hsub, Nat.testBit_succ]
    simp
  · have hkeq : k = n := by omega
    subst k
    have hsub0 : n + 1 - 1 - n = 0 := by omega
    rw [hsub0, Nat.testBit_zero]
    simp

/-- Appending `true` to `wordOfIndex n i` produces `wordOfIndex (n + 1) ⟨2 * i + 1, _⟩`. -/
theorem wordOfIndex_two_mul_add_one (n : ℕ) (i : Fin (2 ^ n)) :
    wordOfIndex (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = wordOfIndex n i ++ [true] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk_lt : k < n + 1 := by simpa using hk₁
  simp only [wordOfIndex, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
    List.getElem_singleton]
  split_ifs with hkn
  · have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [hsub, Nat.testBit_succ, Nat.mul_comm 2 i.1]
    have hdiv : (i.1 * 2 + 1) / 2 = i.1 := by omega
    rw [hdiv]
  · have hkeq : k = n := by omega
    subst k
    have hsub0 : n + 1 - 1 - n = 0 := by omega
    rw [hsub0, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega

/-- `wordOfIndex n` is injective on `Fin (2 ^ n)`. -/
theorem wordOfIndex_injective (n : ℕ) : Function.Injective (wordOfIndex n) := by
  intro i j hij
  ext
  refine Nat.eq_of_testBit_eq fun m ↦ ?_
  by_cases hm : m < n
  · have hk : n - 1 - m < n := by omega
    have hget := congrArg (fun l : List Bool ↦ l[n - 1 - m]?) hij
    simp only [wordOfIndex, List.getElem?_ofFn, hk, ↓reduceDIte, Option.some.injEq] at hget
    have hsub : n - 1 - (n - 1 - m) = m := by omega
    rwa [hsub] at hget
  · have hmi : i.1 < 2 ^ m := lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hmj : j.1 < 2 ^ m := lt_of_lt_of_le j.2 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_eq_false_of_lt hmi, Nat.testBit_eq_false_of_lt hmj]

/-- The dyadic clopen piece $\Delta_{n,i} \subseteq \mathrm{cantorSet}$ corresponding to
$(n, i) \in \mathcal{F}$. -/
noncomputable def cantorClopen (n : ℕ) (i : Fin (2 ^ n)) : Set cantorSet :=
  cantorWordCylinder (wordOfIndex n i)

/-- Definitional expansion of `cantorClopen`. -/
theorem cantorClopen_def (n : ℕ) (i : Fin (2 ^ n)) :
    cantorClopen n i = cantorWordCylinder (wordOfIndex n i) :=
  rfl

/-- At level `0`, $\Delta_{0,0} = \mathrm{cantorSet}$. -/
@[simp]
theorem cantorClopen_zero : cantorClopen 0 0 = Set.univ := by
  have hw : wordOfIndex 0 0 = [] := rfl
  rw [cantorClopen_def, hw, cantorWordCylinder_def, PiNat.wordCylinder_nil, preimage_univ]

/-- Every dyadic clopen set $\Delta_{n,i}$ splits into $\Delta_{n+1,2i} \cup \Delta_{n+1,2i+1}$. -/
theorem cantorClopen_split (n : ℕ) (i : Fin (2 ^ n)) :
    cantorClopen (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
      cantorClopen (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = cantorClopen n i := by
  rw [cantorClopen_def, cantorClopen_def, cantorClopen_def,
    wordOfIndex_two_mul, wordOfIndex_two_mul_add_one,
    cantorWordCylinder_append_false_union_true]

/-- Inclusion of a child piece $\Delta_{m, j} \subseteq \Delta_{n, i}$ when $m = n + 1$ and
$j \in \{2i, 2i + 1\}$. -/
theorem cantorClopen_subset_of_eq_succ {m n : ℕ} (hmn : m = n + 1) (j : Fin (2 ^ m))
    (i : Fin (2 ^ n)) (hj : j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1) :
    cantorClopen m j ⊆ cantorClopen n i := by
  subst hmn
  rw [← cantorClopen_split n i]
  rcases hj with h0 | h1
  · have hjeq : j = ⟨2 * i.1, by rw [pow_succ']; omega⟩ := Fin.ext h0
    rw [hjeq]
    exact subset_union_left
  · have hjeq : j = ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ := Fin.ext h1
    rw [hjeq]
    exact subset_union_right

/-- Every level-`(n + 1)` piece $\Delta_{n+1, j}$ is contained in its parent
$\Delta_{n, \lfloor j/2 \rfloor}$. -/
theorem cantorClopen_subset_div_two (n : ℕ) (j : Fin (2 ^ (n + 1))) :
    cantorClopen (n + 1) j ⊆
      cantorClopen n
        ⟨j.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le j.2 (by rw [pow_succ']))⟩ :=
  cantorClopen_subset_of_eq_succ rfl j _ (by dsimp only; omega)

/-- Distinct dyadic clopen sets at the same level `n` are disjoint. -/
theorem cantorClopen_disjoint {n : ℕ} {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    Disjoint (cantorClopen n i) (cantorClopen n j) := by
  induction n with
  | zero =>
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    have hj : j.1 = 0 := Nat.lt_one_iff.mp j.2
    exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
  | succ n ih =>
    have hi_lt : i.1 / 2 < 2 ^ n :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le i.2 (by rw [pow_succ']))
    have hj_lt : j.1 / 2 < 2 ^ n :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le j.2 (by rw [pow_succ']))
    let i' : Fin (2 ^ n) := ⟨i.1 / 2, hi_lt⟩
    let j' : Fin (2 ^ n) := ⟨j.1 / 2, hj_lt⟩
    by_cases hdiv : i' = j'
    · have hdiv_val : i.1 / 2 = j.1 / 2 := congrArg Fin.val hdiv
      have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have hbound0 (m : Fin (2 ^ n)) : 2 * m.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
      have hbound1 (m : Fin (2 ^ n)) : 2 * m.1 + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
      have hdisj := disjoint_cantorWordCylinder_append_false_true (wordOfIndex n i')
      rw [← wordOfIndex_two_mul, ← cantorClopen_def, ← wordOfIndex_two_mul_add_one,
        ← cantorClopen_def] at hdisj
      have hcases : (i.1 = 2 * i'.1 ∧ j.1 = 2 * i'.1 + 1) ∨
          (i.1 = 2 * i'.1 + 1 ∧ j.1 = 2 * i'.1) := by dsimp [i']; omega
      rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hi_eq : i = ⟨2 * i'.1, hbound0 i'⟩ := Fin.ext hi0
        have hj_eq : j = ⟨2 * i'.1 + 1, hbound1 i'⟩ := Fin.ext hj1
        rw [hi_eq, hj_eq]; exact hdisj
      · have hi_eq : i = ⟨2 * i'.1 + 1, hbound1 i'⟩ := Fin.ext hi1
        have hj_eq : j = ⟨2 * i'.1, hbound0 i'⟩ := Fin.ext hj0
        rw [hi_eq, hj_eq]; exact hdisj.symm
    · exact (ih hdiv).mono (cantorClopen_subset_div_two n i) (cantorClopen_subset_div_two n j)

/-- Every dyadic clopen set $\Delta_{n,i}$ is nonempty. -/
theorem cantorClopen_nonempty (n : ℕ) (i : Fin (2 ^ n)) : (cantorClopen n i).Nonempty :=
  cantorWordCylinder_nonempty _

/-- Every dyadic clopen set $\Delta_{n,i}$ is clopen in `cantorSet`. -/
theorem isClopen_cantorClopen (n : ℕ) (i : Fin (2 ^ n)) : IsClopen (cantorClopen n i) :=
  isClopen_cantorWordCylinder _

/-- At every level `n`, the sets $\Delta_{n,i}$ ($0 \le i < 2^n$) cover `cantorSet`. -/
theorem cantorClopen_iUnion (n : ℕ) : (⋃ i : Fin (2 ^ n), cantorClopen n i) = Set.univ := by
  induction n with
  | zero =>
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨0, by norm_num⟩, cantorClopen_zero.symm ▸ mem_univ x⟩
  | succ n ih =>
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ih ▸ mem_univ x)
    rw [← cantorClopen_split n i, mem_union] at hi
    rcases hi with h0 | h1
    · exact ⟨⟨2 * i.1, by rw [pow_succ']; omega⟩, h0⟩
    · exact ⟨⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, h1⟩

/-- Every point of `cantorSet` lies in some level-`n` dyadic clopen set. -/
theorem exists_mem_cantorClopen (n : ℕ) (x : cantorSet) :
    ∃ i : Fin (2 ^ n), x ∈ cantorClopen n i :=
  mem_iUnion.mp (cantorClopen_iUnion n ▸ mem_univ x)

/-- Order monotonicity of the dyadic clopen sets: $(m, j) \ge (n, i) \implies \Delta_{m,j} \subseteq
\Delta_{n,i}$. -/
theorem cantorClopen_mono {a b : TreeIndex} (hab : TreeIndex.le a b) :
    cantorClopen a.n a.i ⊆ cantorClopen b.n b.i := by
  rcases a with ⟨m, j⟩
  rcases b with ⟨n, i⟩
  rcases hab with ⟨hnm, hlo, hhi⟩
  dsimp only at hnm hlo hhi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  simp only [Nat.add_sub_cancel_left] at hlo hhi
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul] at hlo hhi
    have hij : j = i := Fin.ext (by omega)
    subst hij; exact Subset.rfl
  | succ d ih =>
    have hj_lt : j.1 < 2 * 2 ^ (n + d) :=
      Nat.lt_of_lt_of_le j.2 (by rw [← Nat.add_assoc, pow_succ'])
    let j' : Fin (2 ^ (n + d)) := ⟨j.1 / 2, Nat.div_lt_of_lt_mul hj_lt⟩
    have hlo' : 2 ^ d * i.1 ≤ j'.1 := by
      rw [pow_succ', Nat.mul_assoc] at hlo
      dsimp only [j']
      omega
    have hhi' : j'.1 ≤ 2 ^ d * (i.1 + 1) - 1 := by
      rw [pow_succ', Nat.mul_assoc] at hhi
      have hpos : 1 ≤ 2 ^ d * (i.1 + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
      dsimp only [j']
      omega
    have hstep : cantorClopen (n + (d + 1)) j ⊆ cantorClopen (n + d) j' :=
      cantorClopen_subset_of_eq_succ (Nat.add_assoc n d 1).symm j j' (by dsimp only [j']; omega)
    exact hstep.trans (ih j' (Nat.le_add_right n d) hlo' hhi')

/-- Every level-`n` dyadic clopen set $\Delta_{n,i} \subseteq \mathrm{cantorSet}$ has metric
diameter at most $3^{-n}$. -/
theorem cantorClopen_diam_le (n : ℕ) (i : Fin (2 ^ n)) :
    ∀ x ∈ cantorClopen n i, ∀ y ∈ cantorClopen n i, dist x y ≤ ((3 : ℝ) ^ n)⁻¹ := by
  intro x hx y hy
  obtain ⟨hx_lo, hx_hi⟩ := coe_mem_Icc_endpoints_of_mem_cantorWordCylinder hx
  obtain ⟨hy_lo, hy_hi⟩ := coe_mem_Icc_endpoints_of_mem_cantorWordCylinder hy
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hspan := coe_cantorWordRightEndpoint_sub_leftEndpoint (wordOfIndex n i)
  rw [wordOfIndex_length] at hspan
  constructor <;> linarith

/-- The continuous indicator function $g_{n,i} = \mathds{1}_{\Delta_{n,i}} \in
C(\mathrm{cantorSet}, \mathbb{R})$. -/
noncomputable def cantorIndicator (n : ℕ) (i : Fin (2 ^ n)) : C(cantorSet, ℝ) where
  toFun := (cantorClopen n i).indicator 1
  continuous_toFun :=
    continuous_indicator (by simp [isClopen_cantorClopen n i]) continuous_const.continuousOn

/-- Definitional expansion of `cantorIndicator`. -/
theorem cantorIndicator_def (n : ℕ) (i : Fin (2 ^ n)) :
    (cantorIndicator n i : cantorSet → ℝ) = (cantorClopen n i).indicator 1 :=
  rfl

/-- `cantorIndicator n i` takes value `1` on `cantorClopen n i`. -/
@[simp]
theorem cantorIndicator_apply_of_mem {n : ℕ} {i : Fin (2 ^ n)} {x : cantorSet}
    (hx : x ∈ cantorClopen n i) : cantorIndicator n i x = 1 :=
  indicator_of_mem hx 1

/-- `cantorIndicator n i` takes value `0` outside `cantorClopen n i`. -/
@[simp]
theorem cantorIndicator_apply_of_notMem {n : ℕ} {i : Fin (2 ^ n)} {x : cantorSet}
    (hx : x ∉ cantorClopen n i) : cantorIndicator n i x = 0 :=
  indicator_of_notMem hx 1

/-- Two-child additive splitting $g_{n,i} = g_{n+1,2i} + g_{n+1,2i+1}$. -/
theorem cantorIndicator_split (n : ℕ) (i : Fin (2 ^ n)) :
    cantorIndicator (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ +
      cantorIndicator (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = cantorIndicator n i := by
  ext x
  simp only [ContinuousMap.add_apply]
  have hdisj := cantorClopen_disjoint (n := n + 1)
    (i := ⟨2 * i.1, by rw [pow_succ']; omega⟩)
    (j := ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩)
    (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
  by_cases hx : x ∈ cantorClopen n i
  · rw [cantorIndicator_apply_of_mem hx]
    have hx' := hx
    rw [← cantorClopen_split n i, mem_union] at hx'
    rcases hx' with h0 | h1
    · rw [cantorIndicator_apply_of_mem h0,
        cantorIndicator_apply_of_notMem (Set.disjoint_left.mp hdisj h0), add_zero]
    · rw [cantorIndicator_apply_of_notMem (Set.disjoint_right.mp hdisj h1),
        cantorIndicator_apply_of_mem h1, zero_add]
  · rw [cantorIndicator_apply_of_notMem hx]
    have hx' : x ∉ cantorClopen (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
        cantorClopen (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ := by
      rwa [cantorClopen_split]
    rw [mem_union, not_or] at hx'
    rw [cantorIndicator_apply_of_notMem hx'.1, cantorIndicator_apply_of_notMem hx'.2, add_zero]

/-- Pointwise evaluation of a linear combination $\sum_i t_i g_{n,i}$ at `x ∈ cantorClopen n i₀`. -/
theorem sum_cantorIndicator_apply_of_mem {n : ℕ} (t : Fin (2 ^ n) → ℝ) {i₀ : Fin (2 ^ n)}
    {x : cantorSet} (hx : x ∈ cantorClopen n i₀) :
    (∑ i : Fin (2 ^ n), t i • cantorIndicator n i) x = t i₀ := by
  rw [ContinuousMap.sum_apply, Finset.sum_eq_single i₀]
  · simp [cantorIndicator_apply_of_mem hx]
  · intro i _ hne
    have hnot : x ∉ cantorClopen n i := Set.disjoint_left.mp (cantorClopen_disjoint hne.symm) hx
    simp [cantorIndicator_apply_of_notMem hnot]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

/-- Norm identity $\|\sum_i t_i g_{n,i}\|_{C(\Delta)} = \|t\|_{\ell_\infty^{2^n}}$. -/
theorem norm_sum_cantorIndicator (n : ℕ) (t : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤) :
    ‖∑ i : Fin (2 ^ n), t i • cantorIndicator n i‖ = ‖t‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg t)]
    intro x
    obtain ⟨i₀, hi₀⟩ := exists_mem_cantorClopen n x
    rw [sum_cantorIndicator_apply_of_mem (fun i ↦ t i) hi₀]
    exact lp.norm_apply_le_norm (p := ⊤) (by simp) t i₀
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_
    obtain ⟨xᵢ, hxᵢ⟩ := cantorClopen_nonempty n i
    calc ‖t i‖ = ‖(∑ j : Fin (2 ^ n), t j • cantorIndicator n j) xᵢ‖ := by
          rw [sum_cantorIndicator_apply_of_mem (fun j ↦ t j) hxᵢ]
      _ ≤ ‖∑ j : Fin (2 ^ n), t j • cantorIndicator n j‖ :=
          ContinuousMap.norm_coe_le_norm _ xᵢ

/-- The canonical linear isometric embedding $\ell_\infty^{2^n} \hookrightarrow
C(\mathrm{cantorSet}, \mathbb{R})$ mapping the standard basis to $(g_{n,i})_{i=0}^{2^n-1}$. -/
noncomputable def linftyToCantor (n : ℕ) :
    lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ →ₗᵢ[ℝ] C(cantorSet, ℝ) where
  toFun t := ∑ i : Fin (2 ^ n), t i • cantorIndicator n i
  map_add' t s := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      Finset.smul_sum]
  norm_map' := norm_sum_cantorIndicator n

/-- Evaluation of `linftyToCantor n`. -/
@[simp]
theorem linftyToCantor_apply (n : ℕ) (t : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤) :
    linftyToCantor n t = ∑ i : Fin (2 ^ n), t i • cantorIndicator n i :=
  rfl

/-! ### 3. Finite-rank contractive approximation operators $E_n$ -/

/-- Chosen sample point in $\Delta_{n,i}$ for $(n, i) \in \mathcal{F}$. -/
noncomputable def cantorSample (n : ℕ) (i : Fin (2 ^ n)) : cantorSet :=
  (cantorClopen_nonempty n i).choose

/-- `cantorSample n i` belongs to `cantorClopen n i`. -/
theorem cantorSample_mem (n : ℕ) (i : Fin (2 ^ n)) : cantorSample n i ∈ cantorClopen n i :=
  (cantorClopen_nonempty n i).choose_spec

/-- The finite-rank conditional-expectation operator $E_n : C(\mathrm{cantorSet}, \mathbb{R})
\toL[\mathbb{R}] C(\mathrm{cantorSet}, \mathbb{R})$ given by
$E_n f = \sum_{i=0}^{2^n-1} f(x_{n,i}) g_{n,i}$. -/
noncomputable def cantorApproxOp (n : ℕ) : C(cantorSet, ℝ) →L[ℝ] C(cantorSet, ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ∑ i : Fin (2 ^ n), f (cantorSample n i) • cantorIndicator n i
       map_add' := fun f g ↦ by
         simp only [ContinuousMap.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun c f ↦ by
         simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
           Finset.smul_sum] } : C(cantorSet, ℝ) →ₗ[ℝ] C(cantorSet, ℝ))
    1
    fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      obtain ⟨i₀, hi₀⟩ := exists_mem_cantorClopen n x
      change ‖(∑ i : Fin (2 ^ n), f (cantorSample n i) • cantorIndicator n i) x‖ ≤ ‖f‖
      rw [sum_cantorIndicator_apply_of_mem _ hi₀]
      exact f.norm_coe_le_norm (cantorSample n i₀)

/-- Evaluation formula for `cantorApproxOp n`. -/
@[simp]
theorem cantorApproxOp_apply (n : ℕ) (f : C(cantorSet, ℝ)) :
    cantorApproxOp n f = ∑ i : Fin (2 ^ n), f (cantorSample n i) • cantorIndicator n i :=
  rfl

/-- Each operator `cantorApproxOp n` is a contraction ($\|E_n\| \le 1$). -/
theorem norm_cantorApproxOp_le (n : ℕ) : ‖cantorApproxOp n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The range of `cantorApproxOp n` coincides with the range of `linftyToCantor n`. -/
theorem range_cantorApproxOp_eq (n : ℕ) :
    LinearMap.range (cantorApproxOp n).toLinearMap =
      LinearMap.range (linftyToCantor n).toLinearMap := by
  ext g
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨fun i ↦ f (cantorSample n i), memℓp_infty_iff.mpr (Set.finite_range _).bddAbove⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨linftyToCantor n t, ?_⟩
    ext x
    obtain ⟨i₀, hi₀⟩ := exists_mem_cantorClopen n x
    simp only [cantorApproxOp_apply, linftyToCantor_apply]
    rw [sum_cantorIndicator_apply_of_mem _ hi₀, sum_cantorIndicator_apply_of_mem _ hi₀,
      sum_cantorIndicator_apply_of_mem _ (cantorSample_mem n i₀)]

private def linftyLinearEquivPi (n : ℕ) :
    lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ ≃ₗ[ℝ] (Fin (2 ^ n) → ℝ) where
  toFun t := t
  invFun v := ⟨v, memℓp_infty_iff.mpr (Set.finite_range _).bddAbove⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The range of `cantorApproxOp n` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_range_cantorApproxOp (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (cantorApproxOp n).toLinearMap) := by
  rw [range_cantorApproxOp_eq n]
  let e : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ ≃ₗ[ℝ]
      LinearMap.range (linftyToCantor n).toLinearMap :=
    LinearEquiv.ofInjective (linftyToCantor n).toLinearMap (linftyToCantor n).injective
  have hfin : FiniteDimensional ℝ (lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤) :=
    (linftyLinearEquivPi n).symm.finiteDimensional
  exact e.finiteDimensional

/-- The range of `cantorApproxOp n` has dimension $2^n$. -/
theorem finrank_range_cantorApproxOp (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (cantorApproxOp n).toLinearMap) = 2 ^ n := by
  rw [range_cantorApproxOp_eq n]
  let e : lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤ ≃ₗ[ℝ]
      LinearMap.range (linftyToCantor n).toLinearMap :=
    LinearEquiv.ofInjective (linftyToCantor n).toLinearMap (linftyToCantor n).injective
  rw [← e.finrank_eq, (linftyLinearEquivPi n).finrank_eq]
  simp

/-- Strong convergence $E_n f \to f$ in $C(\mathrm{cantorSet}, \mathbb{R})$ as $n \to \infty$. -/
theorem tendsto_cantorApproxOp_apply (f : C(cantorSet, ℝ)) :
    Filter.Tendsto (fun n ↦ cantorApproxOp n f) Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := f.uniform_continuity ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((3 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  obtain ⟨i₀, hi₀⟩ := exists_mem_cantorClopen n x
  rw [cantorApproxOp_apply, sum_cantorIndicator_apply_of_mem _ hi₀]
  have hdist_le : dist (cantorSample n i₀) x ≤ ((3 : ℝ) ^ n)⁻¹ :=
    cantorClopen_diam_le n i₀ _ (cantorSample_mem n i₀) x hi₀
  have hpow_lt : ((3 : ℝ) ^ n)⁻¹ < δ := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  exact huc (lt_of_le_of_lt hdist_le hpow_lt)

/-- Density of $\bigcup_{n=0}^\infty \mathrm{span}\{g_{n,i} : 0 \le i < 2^n\}$ in
$C(\mathrm{cantorSet}, \mathbb{R})$. -/
theorem exists_cantorIndicator_approx (f : C(cantorSet, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (t : Fin (2 ^ n) → ℝ), ‖f - ∑ i, t i • cantorIndicator n i‖ < δ := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_cantorApproxOp_apply f)) δ hδ
  refine ⟨N, fun i ↦ f (cantorSample N i), ?_⟩
  have h := hN N le_rfl
  rw [dist_comm, dist_eq_norm] at h
  exact h

/-! ### 4. Abstract dyadic clopen partitions and induced isometries -/

/-- A dyadic clopen partition $(K_{n,i})_{(n,i)\in\mathcal{F}}$ of a topological space `K`. -/
structure DyadicClopenPartition (K : Type*) [TopologicalSpace K] where
  /-- Clopen sets indexed by level `n` and position `i : Fin (2 ^ n)`. -/
  clopen : (n : ℕ) → Fin (2 ^ n) → Set K
  /-- Each piece `clopen n i` is clopen in `K`. -/
  isClopen : ∀ n i, IsClopen (clopen n i)
  /-- Each piece `clopen n i` is nonempty. -/
  nonempty : ∀ n i, (clopen n i).Nonempty
  /-- The level-`0` piece covers all of `K`. -/
  zero_eq_univ : clopen 0 ⟨0, by norm_num⟩ = Set.univ
  /-- Each piece splits into its two children at level `n + 1`. -/
  split : ∀ n i,
    clopen (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
      clopen (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = clopen n i
  /-- Distinct pieces at the same level `n` are disjoint. -/
  disjoint : ∀ {n} {i j : Fin (2 ^ n)}, i ≠ j → Disjoint (clopen n i) (clopen n j)

/-- The canonical dyadic clopen partition of `cantorSet`. -/
noncomputable def cantorDyadicPartition : DyadicClopenPartition cantorSet where
  clopen := cantorClopen
  isClopen := isClopen_cantorClopen
  nonempty := cantorClopen_nonempty
  zero_eq_univ := cantorClopen_zero
  split := cantorClopen_split
  disjoint := cantorClopen_disjoint

namespace DyadicClopenPartition

section General

variable {K : Type*} [TopologicalSpace K] (P : DyadicClopenPartition K)

/-- At every level `n`, the pieces `P.clopen n i` cover `K`. -/
theorem iUnion_eq_univ (n : ℕ) : (⋃ i : Fin (2 ^ n), P.clopen n i) = Set.univ := by
  induction n with
  | zero =>
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨0, by norm_num⟩, by rw [P.zero_eq_univ]; trivial⟩
  | succ n ih =>
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ih ▸ mem_univ x)
    rw [← P.split n i, mem_union] at hi
    rcases hi with h0 | h1
    · exact ⟨⟨2 * i.1, by rw [pow_succ']; omega⟩, h0⟩
    · exact ⟨⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩, h1⟩

/-- Every point `x : K` belongs to `P.clopen n i` for some `i : Fin (2 ^ n)`. -/
theorem exists_mem (n : ℕ) (x : K) : ∃ i : Fin (2 ^ n), x ∈ P.clopen n i :=
  mem_iUnion.mp (P.iUnion_eq_univ n ▸ mem_univ x)

/-- The unique index `i : Fin (2 ^ n)` such that `x ∈ P.clopen n i`. -/
noncomputable def indexOf (n : ℕ) (x : K) : Fin (2 ^ n) :=
  (P.exists_mem n x).choose

/-- `x` lies in `P.clopen n (P.indexOf n x)`. -/
theorem mem_clopen_indexOf (n : ℕ) (x : K) : x ∈ P.clopen n (P.indexOf n x) :=
  (P.exists_mem n x).choose_spec

/-- `P.indexOf n x = i` if and only if `x ∈ P.clopen n i`. -/
theorem indexOf_eq_iff {n : ℕ} {x : K} {i : Fin (2 ^ n)} :
    P.indexOf n x = i ↔ x ∈ P.clopen n i := by
  constructor
  · rintro rfl; exact P.mem_clopen_indexOf n x
  · intro hx; by_contra hne
    exact Set.disjoint_left.mp (P.disjoint hne) (P.mem_clopen_indexOf n x) hx

/-- At consecutive levels, `(P.indexOf n x).1 = (P.indexOf (n + 1) x).1 / 2`. -/
theorem indexOf_val_eq_div_two (n : ℕ) (x : K) :
    (P.indexOf n x).1 = (P.indexOf (n + 1) x).1 / 2 := by
  let j := P.indexOf (n + 1) x
  have hj_lt : j.1 < 2 * 2 ^ n := Nat.lt_of_lt_of_le j.2 (by rw [pow_succ'])
  let i : Fin (2 ^ n) := ⟨j.1 / 2, Nat.div_lt_of_lt_mul hj_lt⟩
  have hmem_j : x ∈ P.clopen (n + 1) j := P.mem_clopen_indexOf (n + 1) x
  have hmem_i : x ∈ P.clopen n i := by
    rw [← P.split n i, mem_union]
    by_cases hmod : j.1 % 2 = 0
    · have hjeq : j = ⟨2 * i.1, by rw [pow_succ']; dsimp [i]; omega⟩ := by ext; dsimp [i]; omega
      exact Or.inl (hjeq ▸ hmem_j)
    · have hjeq : j = ⟨2 * i.1 + 1, by rw [pow_succ']; dsimp [i]; omega⟩ := by ext; dsimp [i]; omega
      exact Or.inr (hjeq ▸ hmem_j)
  exact congrArg Fin.val ((P.indexOf_eq_iff).mpr hmem_i)

/-- The binary sequence in `ℕ → Bool` encoding the nested pieces containing `x : K`. -/
noncomputable def toNatToBool (x : K) : ℕ → Bool :=
  fun n ↦ (P.indexOf (n + 1) x).1.testBit 0

/-- The first `n` coordinates of `P.toNatToBool x` equal `wordOfIndex n (P.indexOf n x)`. -/
theorem wordOfIndex_indexOf (n : ℕ) (x : K) :
    wordOfIndex n (P.indexOf n x) = List.ofFn fun k : Fin n ↦ P.toNatToBool x k.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j := P.indexOf (n + 1) x
    let i := P.indexOf n x
    have hdiv : i.1 = j.1 / 2 := P.indexOf_val_eq_div_two n x
    have hstep : wordOfIndex (n + 1) j = wordOfIndex n i ++ [P.toNatToBool x n] := by
      by_cases hbit : j.1.testBit 0 = false
      · have hmod : j.1 % 2 = 0 := by simpa [Nat.testBit_zero] using hbit
        have hjeq : j = ⟨2 * i.1, by rw [pow_succ']; dsimp [i]; omega⟩ := by ext; dsimp [i]; omega
        have hto : P.toNatToBool x n = false := hbit
        rw [hjeq, wordOfIndex_two_mul, hto]
      · have hbit_true : j.1.testBit 0 = true := Bool.eq_true_of_not_eq_false hbit
        have hmod : j.1 % 2 = 1 := by
          have h := hbit_true
          rw [Nat.testBit_zero] at h
          simp only [decide_eq_true_eq] at h
          exact h
        have hjeq : j = ⟨2 * i.1 + 1, by rw [pow_succ']; dsimp [i]; omega⟩ := by
          ext; dsimp [i]; omega
        have hto : P.toNatToBool x n = true := hbit_true
        rw [hjeq, wordOfIndex_two_mul_add_one, hto]
    rw [hstep, ih, List.ofFn_succ', List.concat_eq_append]
    rfl

/-- The canonical coding map `P.toCantor : K → cantorSet` induced by `P`. -/
noncomputable def toCantor (x : K) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (P.toNatToBool x)

/-- `P.toCantor x` lies in `cantorClopen n i` if and only if `x ∈ P.clopen n i`. -/
theorem toCantor_mem_cantorClopen_iff (n : ℕ) (i : Fin (2 ^ n)) (x : K) :
    P.toCantor x ∈ cantorClopen n i ↔ x ∈ P.clopen n i := by
  rw [cantorClopen_def, mem_cantorWordCylinder_iff, toCantor,
    cantorSetHomeomorphNatToBool.apply_symm_apply, PiNat.mem_wordCylinder_iff]
  have hlist : (∀ k (hk : k < (wordOfIndex n i).length),
      P.toNatToBool x k = (wordOfIndex n i)[k]) ↔
      (List.ofFn fun k : Fin n ↦ P.toNatToBool x k.1) = wordOfIndex n i := by
    constructor
    · intro h
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      have hk_lt : k < n := by simpa using hk₁
      simpa using h k (by simpa using hk_lt)
    · intro h k hk
      have hk_lt : k < n := by simpa using hk
      have hget := congrArg (fun l : List Bool ↦ l[k]?) h
      simp only [List.getElem?_ofFn, hk_lt, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem (by simpa using hk_lt)] at hget
      exact Option.some.inj hget
  rw [hlist, ← P.wordOfIndex_indexOf n x, (wordOfIndex_injective n).eq_iff, P.indexOf_eq_iff]

/-- The canonical coding map `P.toCantor : K → cantorSet` is continuous. -/
theorem continuous_toCantor : Continuous P.toCantor := by
  refine cantorSetHomeomorphNatToBool.symm.continuous.comp (continuous_pi_iff.mpr fun n ↦ ?_)
  refine continuous_discrete_rng.mpr fun b ↦ ?_
  have hpre : (fun x : K ↦ P.toNatToBool x n) ⁻¹' {b} =
      ⋃ (j : Fin (2 ^ (n + 1))) (_ : j.1.testBit 0 = b), P.clopen (n + 1) j := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop, toNatToBool]
    constructor
    · intro hb
      exact ⟨P.indexOf (n + 1) x, hb, P.mem_clopen_indexOf (n + 1) x⟩
    · rintro ⟨j, hj_bit, hx⟩
      have hidx : P.indexOf (n + 1) x = j := (P.indexOf_eq_iff).mpr hx
      rw [hidx]; exact hj_bit
  rw [hpre]
  exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (P.isClopen (n + 1) j).isOpen

/-- The continuous indicator function $\mathds{1}_{K_{n,i}} \in C(K, \mathbb{R})$. -/
noncomputable def indicator (n : ℕ) (i : Fin (2 ^ n)) : C(K, ℝ) where
  toFun := (P.clopen n i).indicator 1
  continuous_toFun :=
    continuous_indicator (by simp [P.isClopen n i]) continuous_const.continuousOn

/-- `P.indicator n i` takes value `1` on `P.clopen n i`. -/
@[simp]
theorem indicator_apply_of_mem {n : ℕ} {i : Fin (2 ^ n)} {x : K} (hx : x ∈ P.clopen n i) :
    P.indicator n i x = 1 :=
  indicator_of_mem hx 1

/-- `P.indicator n i` takes value `0` outside `P.clopen n i`. -/
@[simp]
theorem indicator_apply_of_notMem {n : ℕ} {i : Fin (2 ^ n)} {x : K} (hx : x ∉ P.clopen n i) :
    P.indicator n i x = 0 :=
  indicator_of_notMem hx 1

end General

section Compact

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : DyadicClopenPartition K)

/-- When `K` is compact, the canonical coding map `P.toCantor : K → cantorSet` is surjective. -/
theorem toCantor_surjective : Function.Surjective P.toCantor := by
  have hclosed : IsClosed (Set.range P.toCantor) :=
    (isCompact_range P.continuous_toCantor).isClosed
  have hdense : DenseRange P.toCantor := by
    rw [denseRange_iff_closure_range]
    ext z
    simp only [mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((3 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    obtain ⟨i, hi⟩ := exists_mem_cantorClopen n z
    obtain ⟨x, hx⟩ := P.nonempty n i
    refine ⟨P.toCantor x, mem_range_self x, ?_⟩
    have hx_cantor : P.toCantor x ∈ cantorClopen n i :=
      (P.toCantor_mem_cantorClopen_iff n i x).mpr hx
    have hpow_lt : ((3 : ℝ) ^ n)⁻¹ < ε := by
      have h := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    exact lt_of_le_of_lt (cantorClopen_diam_le n i z hi _ hx_cantor) hpow_lt
  intro z
  have hz : z ∈ closure (Set.range P.toCantor) := hdense z
  rwa [hclosed.closure_eq] at hz

end Compact

end DyadicClopenPartition

section PartitionSubspaceIso

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : DyadicClopenPartition K)

/-- The canonical linear isometry $C(\mathrm{cantorSet}, \mathbb{R}) \hookrightarrow
C(K, \mathbb{R})$ induced by precomposition with `P.toCantor`, sending $g_{n,i}$ to
$\mathds{1}_{K_{n,i}}$. -/
noncomputable def partitionSubspaceIso :
    C(cantorSet, ℝ) →ₗᵢ[ℝ] C(K, ℝ) where
  toFun f := f.comp ⟨P.toCantor, P.continuous_toCantor⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl
  norm_map' f := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm (P.toCantor x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro z
      obtain ⟨x, rfl⟩ := P.toCantor_surjective z
      exact (f.comp ⟨P.toCantor, P.continuous_toCantor⟩).norm_coe_le_norm x

end PartitionSubspaceIso

namespace DyadicClopenPartition

section Compact

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : DyadicClopenPartition K)

/-- Evaluation of `partitionSubspaceIso P`. -/
@[simp]
theorem partitionSubspaceIso_apply (f : C(cantorSet, ℝ)) (x : K) :
    partitionSubspaceIso P f x = f (P.toCantor x) :=
  rfl

/-- `partitionSubspaceIso P` maps `cantorIndicator n i` to `P.indicator n i`. -/
@[simp]
theorem partitionSubspaceIso_cantorIndicator (n : ℕ) (i : Fin (2 ^ n)) :
    partitionSubspaceIso P (cantorIndicator n i) = P.indicator n i := by
  ext x
  by_cases hx : x ∈ P.clopen n i
  · have hx' : P.toCantor x ∈ cantorClopen n i :=
      (P.toCantor_mem_cantorClopen_iff n i x).mpr hx
    simp [hx, hx']
  · have hx' : P.toCantor x ∉ cantorClopen n i := by
      rwa [P.toCantor_mem_cantorClopen_iff]
    simp [hx, hx']

end Compact

section MetricCompact

variable {K : Type*} [MetricSpace K] [CompactSpace K] (P : DyadicClopenPartition K)

omit [CompactSpace K] in
/-- When mesh diameters satisfy $\mathrm{diam}(K_{n,i}) \le 2^{-n}$, the canonical coding
map `P.toCantor : K → cantorSet` is injective. -/
theorem toCantor_injective
    (hdiam : ∀ n i, ∀ x ∈ P.clopen n i, ∀ y ∈ P.clopen n i, dist x y ≤ (1 / 2 : ℝ) ^ n) :
    Function.Injective P.toCantor := by
  intro x y hxy
  have hseq : P.toNatToBool x = P.toNatToBool y :=
    cantorSetHomeomorphNatToBool.symm.injective hxy
  have hdist : ∀ n : ℕ, dist x y ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hw : wordOfIndex n (P.indexOf n x) = wordOfIndex n (P.indexOf n y) := by
      rw [P.wordOfIndex_indexOf, P.wordOfIndex_indexOf, hseq]
    have hidx : P.indexOf n x = P.indexOf n y := wordOfIndex_injective n hw
    have hx : x ∈ P.clopen n (P.indexOf n x) := P.mem_clopen_indexOf n x
    have hy : y ∈ P.clopen n (P.indexOf n x) := hidx ▸ P.mem_clopen_indexOf n y
    exact hdiam n (P.indexOf n x) x hx y hy
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle : dist x y ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hdist)
  exact dist_le_zero.mp hle

/-- Homeomorphism $K \simeqₜ \mathrm{cantorSet}$ induced by a dyadic clopen partition of a
compact metric space with $\mathrm{diam}(K_{n,i}) \le 2^{-n}$. -/
noncomputable def homeomorphCantor
    (hdiam : ∀ n i, ∀ x ∈ P.clopen n i, ∀ y ∈ P.clopen n i, dist x y ≤ (1 / 2 : ℝ) ^ n) :
    K ≃ₜ cantorSet :=
  P.continuous_toCantor.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective P.toCantor ⟨P.toCantor_injective hdiam, P.toCantor_surjective⟩)

/-- Evaluation of `P.homeomorphCantor hdiam`. -/
@[simp]
theorem homeomorphCantor_apply
    (hdiam : ∀ n i, ∀ x ∈ P.clopen n i, ∀ y ∈ P.clopen n i, dist x y ≤ (1 / 2 : ℝ) ^ n)
    (x : K) :
    P.homeomorphCantor hdiam x = P.toCantor x :=
  rfl

/-- Surjective linear isometry $C(K, \mathbb{R}) \simeqₗᵢ[\mathbb{R}] C(\mathrm{cantorSet},
\mathbb{R})$ induced by `P.homeomorphCantor hdiam`, mapping $\mathds{1}_{K_{n,i}}$ to
$g_{n,i}$. -/
noncomputable def continuousMapEquivCantor
    (hdiam : ∀ n i, ∀ x ∈ P.clopen n i, ∀ y ∈ P.clopen n i, dist x y ≤ (1 / 2 : ℝ) ^ n) :
    C(K, ℝ) ≃ₗᵢ[ℝ] C(cantorSet, ℝ) where
  toFun f := f.comp ⟨(P.homeomorphCantor hdiam).symm, (P.homeomorphCantor hdiam).symm.continuous⟩
  invFun g := g.comp ⟨P.homeomorphCantor hdiam, (P.homeomorphCantor hdiam).continuous⟩
  left_inv f := by
    ext x
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
  right_inv g := by
    ext z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
  map_add' f₁ f₂ := by ext z; rfl
  map_smul' c f := by ext z; rfl
  norm_map' f := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro z
      exact f.norm_coe_le_norm ((P.homeomorphCantor hdiam).symm z)
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      have hx : f x =
          (f.comp ⟨(P.homeomorphCantor hdiam).symm, (P.homeomorphCantor hdiam).symm.continuous⟩)
            (P.homeomorphCantor hdiam x) := by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
      rw [hx]
      exact (f.comp ⟨(P.homeomorphCantor hdiam).symm,
        (P.homeomorphCantor hdiam).symm.continuous⟩).norm_coe_le_norm _

/-- `P.continuousMapEquivCantor hdiam` sends `P.indicator n i` to `cantorIndicator n i`. -/
@[simp]
theorem continuousMapEquivCantor_indicator
    (hdiam : ∀ n i, ∀ x ∈ P.clopen n i, ∀ y ∈ P.clopen n i, dist x y ≤ (1 / 2 : ℝ) ^ n)
    (n : ℕ) (i : Fin (2 ^ n)) :
    P.continuousMapEquivCantor hdiam (P.indicator n i) = cantorIndicator n i := by
  apply (partitionSubspaceIso P).injective
  ext x
  change P.indicator n i ((P.homeomorphCantor hdiam).symm (P.homeomorphCantor hdiam x)) =
    partitionSubspaceIso P (cantorIndicator n i) x
  rw [Homeomorph.symm_apply_apply, partitionSubspaceIso_cantorIndicator]

end MetricCompact

end DyadicClopenPartition

end Papers.arxiv_2108_03057
