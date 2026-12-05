module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2112_02436.Defs

import Mathlib.Data.List.GetD
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Fixed-Sum High-Dimensional Partitions and High-Dimensional Asymptotics

Formalizes fixed-sum $d$-dimensional partitions $p_d(N)$ of $N \ge 0$, their zero-omitted
infinite-grid bijection, the line-partition identity $p_1(N) = p(N)$, exact small-$N$ counts, and
the fixed-$n$, $d \to \infty$ asymptotic $p_d(n) \sim \binom{d}{n - 1}$ from Section 1 of
Pohoata–Zakharov (`main.tex`, lines 92–95 and 105):

1. **Carrier and count (`HighDimSumPartition`, `highDimSumPartitionCount`)**: coordinatewise
   antitone tensors `(Fin d → Fin N) → ℕ` summing to `N`, with computable `Fintype` via
   `equivBoundedSubtype` and canonical injection `toHighDimPartition` into `HighDimPartition d N`.
2. **Zero-omitted infinite-grid bijection (`coord_lt_of_mem_support_of_antitone`, `equivFinsupp`)**:
   equivalence with `{f : (Fin d → ℕ) →₀ ℕ // Antitone f ∧ ∑ x ∈ f.support, f x = N}`.
3. **Line partitions (`highDimSumPartitionOneEquivPartition`, `highDimSumPartitionCount_one_dim`)**:
   explicit equivalence `HighDimSumPartition 1 N ≃ Nat.Partition N`, proving $p_1(N) = p(N)$.
4. **Exact counts and $d \to \infty$ asymptotic (`highDimSumPartitionCount_two_right`,
   `activeCoords`, `highDimSumPartitionCount_le_choose_add_sum`,
   `tendsto_highDimSumPartitionCount_div_choose`)**: proves $p_d(0) = p_0(N) = p_d(1) = 1$,
   $p_d(2) = d + 1$, $\binom{d}{n - 1} \le p_d(n) \le \binom{d}{n - 1} + \sum_{k < n - 1}
   \binom{d}{k} p_k(n)$, and $\lim_{d \to \infty} p_d(n) / \binom{d}{n - 1} = 1$ for $1 \le n$.

## Main declarations

- `Papers.arxiv_2112_02436.HighDimSumPartition`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.indiscrete`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.equivBoundedSubtype`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.toHighDimPartition`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.toFinsupp`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.equivFinsupp`
- `Papers.arxiv_2112_02436.coord_lt_of_mem_support_of_antitone`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount`,
  `Papers.arxiv_2112_02436.highDimSumPartitionOneEquivPartition`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount_one_dim`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount_two_right`,
  `Papers.arxiv_2112_02436.unitStarPartition`,
  `Papers.arxiv_2112_02436.choose_sub_one_le_highDimSumPartitionCount`,
  `Papers.arxiv_2112_02436.activeCoords`,
  `Papers.arxiv_2112_02436.card_activeCoords_le`,
  `Papers.arxiv_2112_02436.card_activeCoords_eq_sub_one_iff`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount_le_choose_add_sum`,
  `Papers.arxiv_2112_02436.tendsto_highDimSumPartitionCount_div_choose`,
  `Papers.arxiv_2112_02436.exists_highDimSumPartition_and_not_antitone_sum_two`

## Source correspondence

Source file: `main.tex`:

- `main.tex:92–95` (fixed-sum $d$-dimensional partitions $p_d(N)$, zero omission, line partitions,
  and $p_1(N) = p(N)$): `Papers.arxiv_2112_02436.HighDimSumPartition`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount`,
  `Papers.arxiv_2112_02436.coord_lt_of_mem_support_of_antitone`,
  `Papers.arxiv_2112_02436.HighDimSumPartition.equivFinsupp`,
  `Papers.arxiv_2112_02436.highDimSumPartitionOneEquivPartition`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount_one_dim`.
- `main.tex:105` (fixed-$n$ asymptotic $p_d(n) \sim \binom{d}{n - 1}$ as $d \to \infty$):
  `Papers.arxiv_2112_02436.choose_sub_one_le_highDimSumPartitionCount`,
  `Papers.arxiv_2112_02436.activeCoords`, `Papers.arxiv_2112_02436.card_activeCoords_le`,
  `Papers.arxiv_2112_02436.highDimSumPartitionCount_le_choose_add_sum`,
  `Papers.arxiv_2112_02436.tendsto_highDimSumPartitionCount_div_choose`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2112_02436

/-! ### 1. Carrier and core API for fixed-sum high-dimensional partitions -/

/-- A fixed-sum $d$-dimensional partition of `N`, represented on `Fin d → Fin N` as a
coordinatewise antitone natural-valued tensor whose entries sum to `N`. -/
structure HighDimSumPartition (d N : ℕ) where
  /-- Underlying tensor entry map `(Fin d → Fin N) → ℕ`. -/
  toFun : (Fin d → Fin N) → ℕ
  /-- Coordinatewise antitonicity: `x ≤ y → toFun y ≤ toFun x`. -/
  antitone' : Antitone toFun
  /-- Total sum of all entries equals `N`. -/
  sum_eq' : ∑ x : Fin d → Fin N, toFun x = N

namespace HighDimSumPartition

section Basic

variable {d N : ℕ}

/-- Function-like coercion from `HighDimSumPartition d N` to `(Fin d → Fin N) → ℕ`. -/
instance instFunLike : FunLike (HighDimSumPartition d N) (Fin d → Fin N) ℕ where
  coe := HighDimSumPartition.toFun
  coe_injective A B h := by cases A; cases B; congr

/-- Extensionality for fixed-sum high-dimensional partitions via pointwise entry equality. -/
@[ext] theorem ext {A B : HighDimSumPartition d N} (h : ∀ x, A x = B x) : A = B :=
  DFunLike.ext A B h

@[simp] theorem toFun_eq_coe (A : HighDimSumPartition d N) : A.toFun = ⇑A := rfl

@[simp] theorem coe_mk (f : (Fin d → Fin N) → ℕ) (hf : Antitone f) (hsum : ∑ x, f x = N) :
    ⇑(⟨f, hf, hsum⟩ : HighDimSumPartition d N) = f := rfl

/-- Every `HighDimSumPartition d N` is coordinatewise antitone. -/
protected theorem antitone (A : HighDimSumPartition d N) : Antitone A := A.antitone'

/-- The entries of any `A : HighDimSumPartition d N` sum to `N`. -/
@[simp, grind =] theorem sum_eq (A : HighDimSumPartition d N) : ∑ x : Fin d → Fin N, A x = N :=
  A.sum_eq'

/-- Every entry of `A : HighDimSumPartition d N` is bounded above by the total sum `N`. -/
theorem apply_le (A : HighDimSumPartition d N) (x : Fin d → Fin N) : A x ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq A.sum_eq

/-- Every entry of `A : HighDimSumPartition d N` is strictly less than `N + 1`. -/
theorem apply_lt_succ (A : HighDimSumPartition d N) (x : Fin d → Fin N) : A x < N + 1 :=
  Nat.lt_succ_of_le (A.apply_le x)

/-- Decidable equality on `HighDimSumPartition d N` induced by function extensionality. -/
instance instDecidableEq : DecidableEq (HighDimSumPartition d N) :=
  fun A B ↦ decidable_of_iff (⇑A = ⇑B) DFunLike.coe_fn_eq

/-- The indiscrete $d$-dimensional partition of `N`, concentrating mass `N` at the origin when
`1 ≤ N` (and `0` when `N = 0`). -/
def indiscrete (d N : ℕ) : HighDimSumPartition d N := match N with
  | 0 => ⟨fun _ ↦ 0, antitone_const, Finset.sum_const_zero⟩
  | m + 1 => ⟨fun x ↦ if x = 0 then m + 1 else 0, fun x y hxy ↦ by
      by_cases hy : y = 0
      · have hx : x = 0 := funext fun t ↦ Fin.ext <| Nat.eq_zero_of_le_zero <| by
          have hle := hxy t; rw [hy] at hle; exact hle
        simp only [hx, hy, ↓reduceIte, le_rfl]
      · simp only [hy, ↓reduceIte, Nat.zero_le], by simp⟩

theorem indiscrete_def (d N : ℕ) : indiscrete d N = match N with
    | 0 => ⟨fun _ ↦ 0, antitone_const, Finset.sum_const_zero⟩
    | m + 1 => ⟨fun x ↦ if x = 0 then m + 1 else 0, (indiscrete d (m + 1)).antitone',
        (indiscrete d (m + 1)).sum_eq'⟩ := by cases N <;> rfl

@[simp, grind =] theorem indiscrete_zero_apply (x : Fin d → Fin 0) : indiscrete d 0 x = 0 := rfl

@[simp, grind =] theorem indiscrete_succ_apply (m : ℕ) (x : Fin d → Fin (m + 1)) :
    indiscrete d (m + 1) x = if x = 0 then m + 1 else 0 := rfl

/-- Default `Inhabited` instance on `HighDimSumPartition d N` given by `indiscrete d N`. -/
instance instInhabited : Inhabited (HighDimSumPartition d N) := ⟨indiscrete d N⟩

/-- Explicit equivalence between `HighDimSumPartition d N` and the bounded subtype
`{f : (Fin d → Fin N) → Fin (N + 1) // Antitone f ∧ ∑ x, (f x : ℕ) = N}`. -/
def equivBoundedSubtype (d N : ℕ) :
    HighDimSumPartition d N ≃
      {f : (Fin d → Fin N) → Fin (N + 1) // Antitone f ∧ ∑ x, (f x : ℕ) = N} where
  toFun A := ⟨fun x ↦ ⟨A x, A.apply_lt_succ x⟩, fun _ _ hxy ↦ A.antitone hxy, A.sum_eq⟩
  invFun f := ⟨fun x ↦ (f.1 x : ℕ), fun _ _ hxy ↦ f.2.1 hxy, f.2.2⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)

theorem equivBoundedSubtype_def (d N : ℕ) : equivBoundedSubtype d N =
    ⟨(equivBoundedSubtype d N).toFun, (equivBoundedSubtype d N).invFun,
      (equivBoundedSubtype d N).left_inv, (equivBoundedSubtype d N).right_inv⟩ := rfl

@[simp, grind =] theorem equivBoundedSubtype_apply (A : HighDimSumPartition d N)
    (x : Fin d → Fin N) : (equivBoundedSubtype d N A).1 x = ⟨A x, A.apply_lt_succ x⟩ := rfl

@[simp, grind =] theorem equivBoundedSubtype_symm_apply
    (f : {f : (Fin d → Fin N) → Fin (N + 1) // Antitone f ∧ ∑ x, (f x : ℕ) = N})
    (x : Fin d → Fin N) : (equivBoundedSubtype d N).symm f x = (f.1 x : ℕ) := rfl

/-- Computable `Fintype` instance on `HighDimSumPartition d N` via `equivBoundedSubtype`. -/
instance instFintype (d N : ℕ) : Fintype (HighDimSumPartition d N) :=
  let dec : DecidablePred
      (fun f : (Fin d → Fin N) → Fin (N + 1) ↦ Antitone f ∧ ∑ x, (f x : ℕ) = N) :=
    fun f ↦ inferInstanceAs (Decidable ((∀ a b, a ≤ b → f b ≤ f a) ∧ ∑ x, (f x : ℕ) = N))
  @Fintype.ofEquiv _ _ (@Subtype.fintype _ _ dec inferInstance) (equivBoundedSubtype d N).symm

/-- Canonical embedding of `HighDimSumPartition d N` into `HighDimPartition d N`. -/
def toHighDimPartition (A : HighDimSumPartition d N) : HighDimPartition d N :=
  ⟨fun x ↦ ⟨A x, A.apply_lt_succ x⟩, fun _ _ hxy ↦ A.antitone hxy⟩

theorem toHighDimPartition_def (A : HighDimSumPartition d N) :
    A.toHighDimPartition = ⟨fun x ↦ ⟨A x, A.apply_lt_succ x⟩, fun _ _ hxy ↦ A.antitone hxy⟩ := rfl

@[simp, grind =] theorem toHighDimPartition_apply (A : HighDimSumPartition d N)
    (x : Fin d → Fin N) : A.toHighDimPartition x = ⟨A x, A.apply_lt_succ x⟩ := rfl

/-- `HighDimSumPartition.toHighDimPartition` is injective. -/
theorem toHighDimPartition_injective :
    Function.Injective (toHighDimPartition (d := d) (N := N)) := fun A B h ↦
  DFunLike.ext A B fun x ↦ congrArg Fin.val (congrArg (fun P : HighDimPartition d N ↦ P x) h)

/-- Unique fixed-sum $d$-dimensional partition of `0`. -/
instance instUniqueZeroRight (d : ℕ) : Unique (HighDimSumPartition d 0) where
  default := indiscrete d 0
  uniq A := ext fun x ↦ Nat.eq_zero_of_le_zero (A.apply_le x)

/-- Unique fixed-sum $0$-dimensional partition of `N` (taking value `N` at `Fin.elim0`). -/
instance instUniqueZeroDim (N : ℕ) : Unique (HighDimSumPartition 0 N) where
  default := ⟨fun _ ↦ N, antitone_const, by simp⟩
  uniq A := ext fun x ↦ by
    have hsum := A.sum_eq; rw [Fintype.sum_unique] at hsum
    simpa only [coe_mk, Subsingleton.elim x default] using hsum

/-- Unique fixed-sum $d$-dimensional partition of `1`. -/
instance instUniqueOneRight (d : ℕ) : Unique (HighDimSumPartition d 1) where
  default := indiscrete d 1
  uniq A := ext fun x ↦ by
    have hsum := A.sum_eq; rw [Fintype.sum_unique] at hsum
    rw [Subsingleton.elim (default : Fin d → Fin 1) 0] at hsum
    simp only [Subsingleton.elim x 0, hsum, indiscrete_succ_apply, ↓reduceIte, Nat.zero_add]
end Basic
end HighDimSumPartition

/-- The number $p_d(N)$ of fixed-sum $d$-dimensional partitions of `N`. -/
def highDimSumPartitionCount (d N : ℕ) : ℕ := Fintype.card (HighDimSumPartition d N)

theorem highDimSumPartitionCount_def (d N : ℕ) :
    highDimSumPartitionCount d N = Fintype.card (HighDimSumPartition d N) := rfl

/-- `highDimSumPartitionCount d N` coincides with `Nat.card (HighDimSumPartition d N)`. -/
theorem highDimSumPartitionCount_eq_natCard (d N : ℕ) :
    highDimSumPartitionCount d N = Nat.card (HighDimSumPartition d N) :=
  Nat.card_eq_fintype_card.symm

/-- Every fixed-sum $d$-dimensional partition of `N` has entries in `{0, …, N}`, so
$p_d(N) \le P_d(N)$. -/
theorem highDimSumPartitionCount_le_highDimPartitionCount (d N : ℕ) :
    highDimSumPartitionCount d N ≤ highDimPartitionCount d N := by
  rw [highDimSumPartitionCount_def, highDimPartitionCount_def]
  exact Fintype.card_le_of_injective HighDimSumPartition.toHighDimPartition
    HighDimSumPartition.toHighDimPartition_injective

/-! ### 2. Zero-omitted infinite-grid bijection -/

/-- Any antitone finitely supported map `f : (Fin d → ℕ) →₀ ℕ` whose entries sum to `N` has all
support coordinates strictly less than `N`: if `N ≤ y t` for `y ∈ f.support`, the `N + 1` points
updating `y` at `t` by `0, 1, …, N` all lie below `y` and hence lie in `f.support`. -/
theorem coord_lt_of_mem_support_of_antitone {d N : ℕ} {f : (Fin d → ℕ) →₀ ℕ}
    (hf : Antitone f) (hsum : ∑ z ∈ f.support, f z = N) {y : Fin d → ℕ} (hy : y ∈ f.support)
    (t : Fin d) : y t < N := by
  by_contra hge; push Not at hge
  let gFun : Fin (N + 1) → (Fin d → ℕ) := fun k ↦ Function.update y t (k : ℕ)
  have hg_inj : Function.Injective gFun := fun k₁ k₂ hk ↦ Fin.ext <| by
    simpa only [gFun, Function.update_self] using congrFun hk t
  let g : Fin (N + 1) ↪ (Fin d → ℕ) := ⟨gFun, hg_inj⟩
  have hfy_pos : 1 ≤ f y := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy))
  have hgk_ge : ∀ k : Fin (N + 1), 1 ≤ f (g k) := fun k ↦ le_trans hfy_pos <| hf fun s ↦ by
    dsimp only [g, gFun, Function.Embedding.coeFn_mk]
    by_cases hst : s = t
    · subst hst; rw [Function.update_self]; exact (Nat.le_of_lt_succ k.isLt).trans hge
    · rw [Function.update_of_ne hst]
  have hsub : Finset.univ.map g ⊆ f.support := fun z hz ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hz
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (hgk_ge k))
  have hcard : N + 1 ≤ ∑ z ∈ f.support, f z := calc
    N + 1 = ∑ _k : Fin (N + 1), 1 := by simp
    _ = ∑ z ∈ Finset.univ.map g, 1 := (Finset.sum_map Finset.univ g fun _ ↦ 1).symm
    _ ≤ ∑ z ∈ Finset.univ.map g, f z := Finset.sum_le_sum fun z hz ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hz; exact hgk_ge k
    _ ≤ ∑ z ∈ f.support, f z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  omega

namespace HighDimSumPartition

/-- Coordinatewise embedding `(Fin d → Fin N) ↪ (Fin d → ℕ)` sending `x` to `t ↦ (x t : ℕ)`. -/
abbrev boxNatEmb (d N : ℕ) : (Fin d → Fin N) ↪ (Fin d → ℕ) :=
  ⟨fun x t ↦ (x t : ℕ), fun _ _ h ↦ funext fun t ↦ Fin.ext (congrFun h t)⟩

/-- Zero-extended finitely supported tensor on `Fin d → ℕ` associated to `A : HighDimSumPartition d
N`, omitting zero entries outside `{x | A x ≠ 0}`. -/
def toFinsupp {d N : ℕ} (A : HighDimSumPartition d N) : (Fin d → ℕ) →₀ ℕ where
  support := (Finset.univ.filter fun x : Fin d → Fin N ↦ A x ≠ 0).map (boxNatEmb d N)
  toFun y := if h : ∀ t : Fin d, y t < N then A (fun t ↦ ⟨y t, h t⟩) else 0
  mem_support_toFun y := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro ⟨x, hAx, rfl⟩
      have hx : ∀ t : Fin d, (boxNatEmb d N x) t < N := fun t ↦ (x t).isLt
      split_ifs; exact hAx
    · split_ifs at hne with hy
      · exact ⟨fun t ↦ ⟨y t, hy t⟩, hne, rfl⟩
      · exact (hne rfl).elim

theorem toFinsupp_def {d N : ℕ} (A : HighDimSumPartition d N) : A.toFinsupp =
    ⟨(Finset.univ.filter fun x : Fin d → Fin N ↦ A x ≠ 0).map (boxNatEmb d N),
      fun y ↦ if h : ∀ t : Fin d, y t < N then A (fun t ↦ ⟨y t, h t⟩) else 0,
      A.toFinsupp.mem_support_toFun⟩ := rfl

theorem toFinsupp_apply {d N : ℕ} (A : HighDimSumPartition d N) (y : Fin d → ℕ) :
    A.toFinsupp y = if h : ∀ t : Fin d, y t < N then A (fun t ↦ ⟨y t, h t⟩) else 0 := rfl

@[simp] theorem toFinsupp_apply_coe {d N : ℕ} (A : HighDimSumPartition d N) (x : Fin d → Fin N) :
    A.toFinsupp (fun t ↦ (x t : ℕ)) = A x := by
  rw [toFinsupp_apply]; split_ifs with hx
  · rfl
  · exact absurd (fun t ↦ (x t).isLt) hx

theorem toFinsupp_apply_of_lt {d N : ℕ} (A : HighDimSumPartition d N) {y : Fin d → ℕ}
    (hy : ∀ t : Fin d, y t < N) : A.toFinsupp y = A (fun t ↦ ⟨y t, hy t⟩) := by
  rw [toFinsupp_apply]; split_ifs; rfl

theorem toFinsupp_apply_of_le {d N : ℕ} (A : HighDimSumPartition d N) {y : Fin d → ℕ} {t : Fin d}
    (ht : N ≤ y t) : A.toFinsupp y = 0 := by
  rw [toFinsupp_apply]; split_ifs with h
  · exact absurd (h t) (Nat.not_lt.mpr ht)
  · rfl

/-- Zero-extension of `A : HighDimSumPartition d N` to `Fin d → ℕ` remains antitone. -/
theorem antitone_toFinsupp {d N : ℕ} (A : HighDimSumPartition d N) : Antitone A.toFinsupp := by
  intro y₁ y₂ hy
  by_cases hy₂ : ∀ t : Fin d, y₂ t < N
  · rw [toFinsupp_apply_of_lt A hy₂,
      toFinsupp_apply_of_lt A (fun t ↦ lt_of_le_of_lt (hy t) (hy₂ t))]
    exact A.antitone fun t ↦ hy t
  · push Not at hy₂; obtain ⟨t, ht⟩ := hy₂
    rw [toFinsupp_apply_of_le A ht]; exact Nat.zero_le _

@[simp, grind =] theorem sum_toFinsupp_support {d N : ℕ} (A : HighDimSumPartition d N) :
    ∑ y ∈ A.toFinsupp.support, A.toFinsupp y = N := by
  have hsupp : A.toFinsupp.support =
      (Finset.univ.filter fun x : Fin d → Fin N ↦ A x ≠ 0).map (boxNatEmb d N) := rfl
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin N ↦ A x ≠ 0),
      A.toFinsupp (boxNatEmb d N x) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin N ↦ A x ≠ 0), A x :=
    Finset.sum_congr rfl fun x _ ↦ toFinsupp_apply_coe A x
  rw [hsupp, Finset.sum_map, hcongr, Finset.sum_filter_ne_zero, A.sum_eq]

/-- Explicit equivalence between `HighDimSumPartition d N` and zero-omitted infinite-grid antitone
tensors `{f : (Fin d → ℕ) →₀ ℕ // Antitone f ∧ ∑ x ∈ f.support, f x = N}`. -/
def equivFinsupp (d N : ℕ) :
    HighDimSumPartition d N ≃
      {f : (Fin d → ℕ) →₀ ℕ // Antitone f ∧ ∑ x ∈ f.support, f x = N} where
  toFun A := ⟨A.toFinsupp, A.antitone_toFinsupp, A.sum_toFinsupp_support⟩
  invFun f :=
    { toFun := fun x ↦ f.1 (fun t ↦ (x t : ℕ))
      antitone' := fun _ _ hx ↦ f.2.1 fun t ↦ hx t
      sum_eq' := by
        rw [show (∑ x : Fin d → Fin N, f.1 (fun t ↦ (x t : ℕ))) =
            ∑ y ∈ Finset.univ.map (boxNatEmb d N), f.1 y from
          (Finset.sum_map Finset.univ (boxNatEmb d N) f.1).symm]
        have hsub : f.1.support ⊆ Finset.univ.map (boxNatEmb d N) := fun y hy ↦
          let hlt := coord_lt_of_mem_support_of_antitone f.2.1 f.2.2 hy
          Finset.mem_map.mpr ⟨fun t ↦ ⟨y t, hlt t⟩, Finset.mem_univ _, rfl⟩
        rw [← Finset.sum_subset hsub (fun _ _ hy ↦ Finsupp.notMem_support_iff.mp hy), f.2.2] }
  left_inv A := ext fun x ↦ toFinsupp_apply_coe A x
  right_inv f := Subtype.ext <| Finsupp.ext fun y ↦ by
    rw [toFinsupp_apply]; split_ifs with hy
    · rfl
    · symm; by_contra hne
      exact hy (coord_lt_of_mem_support_of_antitone f.2.1 f.2.2 (Finsupp.mem_support_iff.mpr hne))

theorem equivFinsupp_def (d N : ℕ) : equivFinsupp d N =
    ⟨(equivFinsupp d N).toFun, (equivFinsupp d N).invFun,
      (equivFinsupp d N).left_inv, (equivFinsupp d N).right_inv⟩ := rfl

@[simp, grind =] theorem coe_equivFinsupp_apply {d N : ℕ} (A : HighDimSumPartition d N) :
    (equivFinsupp d N A).1 = A.toFinsupp := rfl

@[simp, grind =] theorem equivFinsupp_symm_apply {d N : ℕ}
    (f : {f : (Fin d → ℕ) →₀ ℕ // Antitone f ∧ ∑ x ∈ f.support, f x = N}) (x : Fin d → Fin N) :
    (equivFinsupp d N).symm f x = f.1 (fun t ↦ (x t : ℕ)) := rfl

end HighDimSumPartition

/-! ### 3. Line partitions and $p_1(N) = p(N)$ -/

private lemma getD_zero_of_forall_eq_zero {l : List ℕ} (hl : ∀ b ∈ l, b = 0) (k : ℕ) :
    l.getD k 0 = 0 := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hl l[k] (List.getElem_mem hk)
  · exact List.getD_eq_default _ _ (Nat.not_lt.mp hk)

private lemma getD_filter_ne_zero_eq_getD_of_pairwise :
    ∀ {l : List ℕ}, List.Pairwise (· ≥ ·) l → ∀ k : ℕ,
      (l.filter (· ≠ 0)).getD k 0 = l.getD k 0
  | [], _, _ => rfl
  | a :: tl, hpw, k => by
    obtain ⟨ha_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
    by_cases ha : a = 0
    · subst ha
      have h0 : ∀ b ∈ 0 :: tl, b = 0 := fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hbtl
        · rfl
        · exact Nat.eq_zero_of_le_zero (ha_tl b hbtl)
      rw [List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [h0 b hb], List.getD_nil,
        getD_zero_of_forall_eq_zero h0 k]
    · rw [show (a :: tl).filter (· ≠ 0) = a :: tl.filter (· ≠ 0) by simp [ha]]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getD_cons_succ]; exact getD_filter_ne_zero_eq_getD_of_pairwise hpw_tl k'

private lemma antitone_getD_zero_of_pairwise :
    ∀ {l : List ℕ}, List.Pairwise (· ≥ ·) l → Antitone (fun k : ℕ ↦ l.getD k 0)
  | [], _, _, _, _ => le_rfl
  | _ :: _, _, 0, 0, _ => le_rfl
  | a :: tl, hpw, 0, m + 1, _ => by
    obtain ⟨ha_tl, _⟩ := List.pairwise_cons.mp hpw
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases hm : m < tl.length
    · rw [List.getD_eq_getElem _ _ hm]; exact ha_tl tl[m] (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hm)]; exact Nat.zero_le a
  | _ :: _, _, _ + 1, 0, hk => by omega
  | _ :: tl, hpw, _ + 1, _ + 1, hk => by
    simp only [List.getD_cons_succ]
    exact antitone_getD_zero_of_pairwise (List.pairwise_cons.mp hpw).2 (Nat.le_of_succ_le_succ hk)

private lemma ofFn_getD_eq_append_replicate {N : ℕ} (s : List ℕ) (hs : s.length ≤ N) :
    List.ofFn (fun i : Fin N ↦ s.getD (i : ℕ) 0) = s ++ List.replicate (N - s.length) 0 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega
  · intro k _ _; rw [List.getElem_ofFn]
    by_cases hks : k < s.length
    · rw [List.getElem_append_left hks, List.getD_eq_getElem _ _ hks]
    · rw [List.getElem_append_right (Nat.not_lt.mp hks),
        List.getD_eq_default _ _ (Nat.not_lt.mp hks), List.getElem_replicate]

private lemma univ_val_map_one_dim_eq_ofFn {N : ℕ} (g : (Fin 1 → Fin N) → ℕ) :
    (Finset.univ : Finset (Fin 1 → Fin N)).val.map g =
      ↑(List.ofFn fun i : Fin N ↦ g (fun _ ↦ i)) := by
  let emb : Fin N ↪ (Fin 1 → Fin N) := ⟨fun i _ ↦ i, fun _ _ h ↦ congrFun h 0⟩
  have huniv : (Finset.univ : Finset (Fin 1 → Fin N)) = Finset.univ.map emb := by
    ext x; simp only [Finset.mem_univ, Finset.mem_map, true_iff]
    exact ⟨x 0, trivial, funext fun t ↦ by rw [Subsingleton.elim t 0]; rfl⟩
  rw [huniv, Finset.map_val, Multiset.map_map, Fin.univ_val_map]; rfl

/-- Explicit equivalence between one-dimensional fixed-sum partitions `HighDimSumPartition 1 N`
(line partitions) and `Nat.Partition N`, valid for all `N : ℕ`. -/
def highDimSumPartitionOneEquivPartition (N : ℕ) :
    HighDimSumPartition 1 N ≃ Nat.Partition N where
  toFun A := Nat.Partition.ofSums N ((Finset.univ : Finset (Fin 1 → Fin N)).val.map A)
    (show ((Finset.univ : Finset (Fin 1 → Fin N)).val.map A).sum = N from A.sum_eq)
  invFun p :=
    { toFun := fun x ↦ (p.parts.sort (· ≥ ·)).getD (x 0 : ℕ) 0
      antitone' := by
        intro x y hxy
        exact antitone_getD_zero_of_pairwise (Multiset.pairwise_sort p.parts (· ≥ ·)) (hxy 0)
      sum_eq' := by
        change ((Finset.univ : Finset (Fin 1 → Fin N)).val.map
          fun x : Fin 1 → Fin N ↦ (p.parts.sort (· ≥ ·)).getD (x 0 : ℕ) 0).sum = N
        rw [univ_val_map_one_dim_eq_ofFn, Multiset.sum_coe,
          ofFn_getD_eq_append_replicate _ ((Multiset.length_sort _).trans_le p.card_parts_le),
          List.sum_append, List.sum_replicate, smul_zero, add_zero, p.sum_sort_parts] }
  left_inv A := HighDimSumPartition.ext fun x ↦ by
    change (((Nat.Partition.ofSums N ((Finset.univ : Finset (Fin 1 → Fin N)).val.map A)
      _).parts.sort (· ≥ ·)).getD (x 0 : ℕ) 0) = A x
    rw [Nat.Partition.ofSums_parts]
    let seq : List ℕ := List.ofFn fun i : Fin N ↦ A (fun _ ↦ i)
    have hpw_seq : List.Pairwise (· ≥ ·) seq :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ A.antitone fun _ ↦ hij.le
    have hsort_eq : (((Finset.univ : Finset (Fin 1 → Fin N)).val.map A).filter (· ≠ 0)).sort
        (· ≥ ·) = seq.filter (· ≠ 0) := by
      rw [univ_val_map_one_dim_eq_ofFn A, Multiset.filter_coe]
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
        (Multiset.pairwise_sort _ (· ≥ ·)) (hpw_seq.filter _)
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rw [hsort_eq, getD_filter_ne_zero_eq_getD_of_pairwise hpw_seq (x 0 : ℕ),
      List.getD_eq_getElem _ _ (by simp [seq])]
    simp only [seq, List.getElem_ofFn, Fin.eta]
    exact congrArg A (funext fun t ↦ congrArg x (Subsingleton.elim 0 t))
  right_inv p := Nat.Partition.ext <| by
    let g : (Fin 1 → Fin N) → ℕ := fun x ↦ (p.parts.sort (· ≥ ·)).getD (x 0 : ℕ) 0
    change (Nat.Partition.ofSums N ((Finset.univ : Finset (Fin 1 → Fin N)).val.map g) _).parts =
      p.parts
    rw [Nat.Partition.ofSums_parts, univ_val_map_one_dim_eq_ofFn]; dsimp only [g]
    rw [ofFn_getD_eq_append_replicate _ ((Multiset.length_sort _).trans_le p.card_parts_le),
      Multiset.filter_coe, List.filter_append]
    have hfs : (p.parts.sort (· ≥ ·)).filter (· ≠ 0) = p.parts.sort (· ≥ ·) :=
      List.filter_eq_self.mpr fun m hm ↦
        decide_eq_true ((p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hm)).ne')
    have hfr : (List.replicate (N - (p.parts.sort (· ≥ ·)).length) 0).filter (· ≠ 0) = [] :=
      List.filter_eq_nil_iff.mpr fun m hm ↦ by simp [List.eq_of_mem_replicate hm]
    rw [hfs, hfr, List.append_nil, Multiset.sort_eq]

theorem highDimSumPartitionOneEquivPartition_def (N : ℕ) : highDimSumPartitionOneEquivPartition N =
    ⟨(highDimSumPartitionOneEquivPartition N).toFun,
      (highDimSumPartitionOneEquivPartition N).invFun,
      (highDimSumPartitionOneEquivPartition N).left_inv,
      (highDimSumPartitionOneEquivPartition N).right_inv⟩ := rfl

@[simp, grind =] theorem parts_highDimSumPartitionOneEquivPartition {N : ℕ}
    (A : HighDimSumPartition 1 N) : (highDimSumPartitionOneEquivPartition N A).parts =
      ((Finset.univ : Finset (Fin 1 → Fin N)).val.map A).filter (· ≠ 0) :=
  Nat.Partition.ofSums_parts N _ (show ((Finset.univ : Finset _).val.map A).sum = N from A.sum_eq)

@[simp, grind =] theorem highDimSumPartitionOneEquivPartition_symm_apply {N : ℕ}
    (p : Nat.Partition N) (x : Fin 1 → Fin N) :
    (highDimSumPartitionOneEquivPartition N).symm p x =
      (p.parts.sort (· ≥ ·)).getD (x 0 : ℕ) 0 := rfl

/-- One-dimensional fixed-sum partitions (line partitions) of `N` are equinumerous with ordinary
integer partitions `Nat.Partition N`: $p_1(N) = p(N)$. -/
@[simp] theorem highDimSumPartitionCount_one_dim (N : ℕ) :
    highDimSumPartitionCount 1 N = Fintype.card (Nat.Partition N) := by
  rw [highDimSumPartitionCount_def, Fintype.card_congr (highDimSumPartitionOneEquivPartition N)]

/-! ### 4. Exact evaluations, active coordinates, and high-dimensional asymptotics -/

/-- There is a unique fixed-sum $d$-dimensional partition of `0`: $p_d(0) = 1$. -/
@[simp] theorem highDimSumPartitionCount_zero_right (d : ℕ) : highDimSumPartitionCount d 0 = 1 := by
  rw [highDimSumPartitionCount_def, Fintype.card_unique]

/-- Zero-dimensional fixed-sum partitions have a single forced entry `N`: $p_0(N) = 1$. -/
@[simp] theorem highDimSumPartitionCount_zero_dim (N : ℕ) : highDimSumPartitionCount 0 N = 1 := by
  rw [highDimSumPartitionCount_def, Fintype.card_unique]

/-- There is a unique fixed-sum $d$-dimensional partition of `1`: $p_d(1) = 1$. -/
@[simp] theorem highDimSumPartitionCount_one_right (d : ℕ) : highDimSumPartitionCount d 1 = 1 := by
  rw [highDimSumPartitionCount_def, Fintype.card_unique]

/-- Origin vector `(0, …, 0)` in `Fin d → Fin n` when `1 ≤ n`. -/
abbrev zeroBoxVec {d n : ℕ} (hn : 1 ≤ n) : Fin d → Fin n := fun _ ↦ ⟨0, hn⟩

/-- Standard unit vector $e_t$ in `Fin d → Fin n` (`2 ≤ n`), equal to `1` at `t` and `0`
elsewhere. -/
def unitBoxVec {d n : ℕ} (hn : 2 ≤ n) (t : Fin d) : Fin d → Fin n :=
  fun s ↦ if s = t then ⟨1, hn⟩ else ⟨0, by omega⟩

theorem unitBoxVec_def {d n : ℕ} (hn : 2 ≤ n) (t : Fin d) :
    unitBoxVec hn t = fun s ↦ if s = t then ⟨1, hn⟩ else ⟨0, by omega⟩ := rfl

@[simp, grind =] theorem unitBoxVec_self {d n : ℕ} (hn : 2 ≤ n) (t : Fin d) :
    unitBoxVec hn t t = ⟨1, hn⟩ := by simp [unitBoxVec]

theorem unitBoxVec_of_ne {d n : ℕ} (hn : 2 ≤ n) {t s : Fin d} (hst : s ≠ t) :
    unitBoxVec hn t s = ⟨0, by omega⟩ := by simp [unitBoxVec, hst]

theorem unitBoxVec_ne_zeroBoxVec {d n : ℕ} (hn : 2 ≤ n) (hn1 : 1 ≤ n) (t : Fin d) :
    unitBoxVec hn t ≠ zeroBoxVec hn1 := fun h ↦ by
  have hval := congrArg (fun x : Fin d → Fin n ↦ (x t : ℕ)) h
  simp only [unitBoxVec_self, one_ne_zero] at hval

theorem unitBoxVec_injective {d n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (unitBoxVec (d := d) hn) := fun t₁ t₂ h ↦ by
  by_contra hne
  have hval := congrArg (fun x : Fin d → Fin n ↦ (x t₁ : ℕ)) h
  rw [unitBoxVec_self, unitBoxVec_of_ne hn hne] at hval; exact one_ne_zero hval

theorem le_unitBoxVec_iff {d n : ℕ} (hn : 2 ≤ n) {x : Fin d → Fin n} {t : Fin d} :
    x ≤ unitBoxVec hn t ↔ x = zeroBoxVec (by omega) ∨ x = unitBoxVec hn t := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx ▸ fun _ ↦ Nat.zero_le _) (fun hx ↦ hx ▸ le_rfl)⟩
  have hother : ∀ s : Fin d, s ≠ t → (x s : ℕ) = 0 := fun s hst ↦ by
    have hs : (x s : ℕ) ≤ (unitBoxVec hn t s : ℕ) := hle s
    rw [unitBoxVec_of_ne hn hst] at hs; exact Nat.eq_zero_of_le_zero hs
  have ht_le : (x t : ℕ) ≤ 1 := by
    have ht : (x t : ℕ) ≤ (unitBoxVec hn t t : ℕ) := hle t; rwa [unitBoxVec_self] at ht
  rcases Nat.eq_zero_or_eq_succ_pred (x t : ℕ) with hxt0 | hxt1
  · left; ext s; by_cases hst : s = t; · subst hst; exact hxt0
    · exact hother s hst
  · right; have hxt1' : (x t : ℕ) = 1 := by omega
    ext s; by_cases hst : s = t; · subst hst; simp [hxt1']
    · rw [unitBoxVec_of_ne hn hst]; exact hother s hst

/-- Support set `{0} ∪ {e_t | t ∈ S}` of the unit-star partition on `S ⊆ Fin d` (`2 ≤ n`). -/
abbrev unitStarSupport {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d)) : Finset (Fin d → Fin n) :=
  insert (zeroBoxVec (by omega)) (S.map ⟨unitBoxVec hn, unitBoxVec_injective hn⟩)

private lemma card_unitStarSupport {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d)) :
    #(unitStarSupport hn S) = #S + 1 := by
  have h0 : zeroBoxVec (by omega) ∉ S.map ⟨unitBoxVec hn, unitBoxVec_injective hn⟩ := fun hmem ↦ by
    obtain ⟨t, -, ht0⟩ := Finset.mem_map.mp hmem
    exact unitBoxVec_ne_zeroBoxVec hn (by omega) t ht0
  rw [unitStarSupport, Finset.card_insert_of_notMem h0, Finset.card_map]

/-- For `2 ≤ n` and `#S = n - 1`, the unit-star partition places `1` on `unitStarSupport hn S` and
`0` elsewhere. -/
def unitStarPartition {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d)) (hS : #S = n - 1) :
    HighDimSumPartition d n where
  toFun x := if x ∈ unitStarSupport hn S then 1 else 0
  antitone' x y hxy := by
    by_cases hy : y ∈ unitStarSupport hn S
    · have hx : x ∈ unitStarSupport hn S := by
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · have hx0 : x = zeroBoxVec (by omega) :=
            funext fun s ↦ Fin.ext (Nat.eq_zero_of_le_zero (hxy s))
          exact hx0 ▸ Finset.mem_insert_self _ _
        · obtain ⟨t, htS, rfl⟩ := Finset.mem_map.mp hyS
          rcases (le_unitBoxVec_iff hn).mp hxy with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨t, htS, rfl⟩)
      simp only [hx, hy, ↓reduceIte, le_rfl]
    · simp only [hy, ↓reduceIte, Nat.zero_le]
  sum_eq' := by
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [card_unitStarSupport hn S, hS]; omega

theorem unitStarPartition_def {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d)) (hS : #S = n - 1) :
    unitStarPartition hn S hS = ⟨fun x ↦ if x ∈ unitStarSupport hn S then 1 else 0,
      (unitStarPartition hn S hS).antitone', (unitStarPartition hn S hS).sum_eq'⟩ := rfl

@[simp, grind =] theorem unitStarPartition_zeroBoxVec {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d))
    (hS : #S = n - 1) : unitStarPartition hn S hS (zeroBoxVec (by omega)) = 1 := by
  change (if zeroBoxVec (by omega) ∈ insert (zeroBoxVec (by omega)) _ then 1 else 0) = 1; simp

theorem unitStarPartition_unitBoxVec {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d)) (hS : #S = n - 1)
    (t : Fin d) : unitStarPartition hn S hS (unitBoxVec hn t) = if t ∈ S then 1 else 0 := by
  change (if unitBoxVec hn t ∈ unitStarSupport hn S then 1 else 0) = if t ∈ S then 1 else 0
  have hmem : unitBoxVec hn t ∈ unitStarSupport hn S ↔ t ∈ S := by
    rw [unitStarSupport, Finset.mem_insert, Finset.mem_map]
    refine ⟨?_, fun ht ↦ Or.inr ⟨t, ht, rfl⟩⟩
    rintro (h0 | ⟨s, hs, hst⟩)
    · exact (unitBoxVec_ne_zeroBoxVec hn (by omega) t h0).elim
    · exact unitBoxVec_injective hn hst ▸ hs
  by_cases ht : t ∈ S <;> simp [hmem, ht]

/-- Active coordinates of `A : HighDimSumPartition d n`: coordinates `t` where some `x` with
`A x ≠ 0` has `(x t : ℕ) ≠ 0`. -/
def activeCoords {d n : ℕ} (A : HighDimSumPartition d n) : Finset (Fin d) :=
  Finset.univ.filter fun t : Fin d ↦ ∃ x : Fin d → Fin n, A x ≠ 0 ∧ (x t : ℕ) ≠ 0

theorem activeCoords_def {d n : ℕ} (A : HighDimSumPartition d n) : activeCoords A =
    Finset.univ.filter fun t : Fin d ↦ ∃ x : Fin d → Fin n, A x ≠ 0 ∧ (x t : ℕ) ≠ 0 := rfl

@[simp, grind =] theorem mem_activeCoords {d n : ℕ} {A : HighDimSumPartition d n} {t : Fin d} :
    t ∈ activeCoords A ↔ ∃ x : Fin d → Fin n, A x ≠ 0 ∧ (x t : ℕ) ≠ 0 := by simp [activeCoords]

@[simp] theorem activeCoords_one_right {d : ℕ} (A : HighDimSumPartition d 1) :
    activeCoords A = ∅ := by
  ext t; simp only [mem_activeCoords, Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun x _ hx ↦ hx (Nat.lt_one_iff.mp (x t).isLt)

@[simp] theorem activeCoords_indiscrete (d N : ℕ) :
    activeCoords (HighDimSumPartition.indiscrete d N) = ∅ := by
  ext t; simp only [mem_activeCoords, Finset.notMem_empty, iff_false, not_exists, not_and]
  rcases N with _ | m
  · exact fun x ↦ Fin.elim0 (x t)
  · intro x hx hxt; rw [HighDimSumPartition.indiscrete_succ_apply] at hx
    by_cases hx0 : x = 0; · subst hx0; exact hxt rfl
    · simp [hx0] at hx

private lemma one_le_on_unitStarSupport_activeCoords {d n : ℕ} (hn : 2 ≤ n)
    (A : HighDimSumPartition d n) : ∀ y ∈ unitStarSupport hn (activeCoords A), 1 ≤ A y := by
  intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyS
  · by_contra h0
    have hall : ∀ x : Fin d → Fin n, A x = 0 := fun x ↦ by
      have hle : A x ≤ A (zeroBoxVec (by omega)) := A.antitone fun _ ↦ Nat.zero_le _; omega
    have hsum : ∑ x : Fin d → Fin n, A x = 0 := Finset.sum_eq_zero fun x _ ↦ hall x
    have hAn := A.sum_eq; omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hyS
    obtain ⟨x, hAx, hxt⟩ := mem_activeCoords.mp ht
    refine le_trans (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hAx)) (A.antitone fun s ↦ ?_)
    dsimp only [Function.Embedding.coeFn_mk]
    by_cases hst : s = t
    · subst hst; rw [unitBoxVec_self]; exact Nat.pos_of_ne_zero hxt
    · rw [unitBoxVec_of_ne hn hst]; exact Nat.zero_le _

/-- Every `A : HighDimSumPartition d n` has at most `n - 1` active coordinates (`#activeCoords A ≤
n - 1`), valid for all `d n : ℕ`. -/
theorem card_activeCoords_le {d n : ℕ} (A : HighDimSumPartition d n) :
    #(activeCoords A) ≤ n - 1 := by
  rcases n with _ | _ | m
  · rw [Subsingleton.elim A (.indiscrete d 0)]; simp
  · simp
  · have hn2 : 2 ≤ m + 2 := by omega
    let U := unitStarSupport hn2 (activeCoords A)
    have hsum_le : #U ≤ m + 2 := calc #U = ∑ _y ∈ U, 1 := by simp
      _ ≤ ∑ y ∈ U, A y := Finset.sum_le_sum (one_le_on_unitStarSupport_activeCoords hn2 A)
      _ ≤ ∑ y : Fin d → Fin (m + 2), A y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = m + 2 := A.sum_eq
    dsimp only [U] at hsum_le; rw [card_unitStarSupport hn2] at hsum_le; omega

@[simp] theorem activeCoords_unitStarPartition {d n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin d))
    (hS : #S = n - 1) : activeCoords (unitStarPartition hn S hS) = S := by
  ext t; rw [mem_activeCoords]; refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨x, hAx, hxt⟩
    have hxU : x ∈ unitStarSupport hn S := by
      by_contra hnot
      change (if x ∈ unitStarSupport hn S then 1 else 0) ≠ 0 at hAx; simp [hnot] at hAx
    rcases Finset.mem_insert.mp hxU with rfl | hxS
    · exact (hxt rfl).elim
    · obtain ⟨s, hsS, rfl⟩ := Finset.mem_map.mp hxS
      by_cases hts : t = s
      · exact hts ▸ hsS
      · exfalso; change (unitBoxVec hn s t : ℕ) ≠ 0 at hxt
        rw [unitBoxVec_of_ne hn hts] at hxt; exact hxt rfl
  · refine ⟨unitBoxVec hn t, ?_, by rw [unitBoxVec_self]; exact one_ne_zero⟩
    rw [unitStarPartition_unitBoxVec]; simp [ht]

/-- Characterization of maximal active-coordinate count for `2 ≤ n`: `#(activeCoords A) = n - 1` if
and only if `A` is the unit-star partition on `activeCoords A`. -/
theorem card_activeCoords_eq_sub_one_iff {d n : ℕ} (hn : 2 ≤ n) (A : HighDimSumPartition d n) :
    #(activeCoords A) = n - 1 ↔
      ∃ hcard : #(activeCoords A) = n - 1, A = unitStarPartition hn (activeCoords A) hcard := by
  refine ⟨fun hcard ↦ ⟨hcard, ?_⟩, fun ⟨hcard, _⟩ ↦ hcard⟩
  let U := unitStarSupport hn (activeCoords A)
  have hcardU : #U = n := by dsimp only [U]; rw [card_unitStarSupport hn, hcard]; omega
  have hge1 := one_le_on_unitStarSupport_activeCoords hn A
  have hsumU_ge : n ≤ ∑ y ∈ U, A y := by
    calc n = ∑ _y ∈ U, 1 := by simp [hcardU]
      _ ≤ ∑ y ∈ U, A y := Finset.sum_le_sum hge1
  have hsum_split : ∑ y ∈ Finset.univ \ U, A y + ∑ y ∈ U, A y = n := by
    rw [Finset.sum_sdiff (Finset.subset_univ U), A.sum_eq]
  have hsum_out : ∑ y ∈ Finset.univ \ U, A y = 0 := by omega
  have hU_one : ∀ y ∈ U, A y = 1 := fun y hy ↦ by
    by_contra hne
    have hstrict : ∑ _z ∈ U, 1 < ∑ z ∈ U, A z :=
      Finset.sum_lt_sum hge1 ⟨y, hy, by have := hge1 y hy; omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcardU] at hstrict; omega
  have hout_zero : ∀ y ∉ U, A y = 0 := fun y hy ↦
    Finset.sum_eq_zero_iff.mp hsum_out y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
  ext x; change A x = if x ∈ U then 1 else 0; by_cases hx : x ∈ U <;> simp [hx, hU_one, hout_zero]

/-- Exact count of fixed-sum $d$-dimensional partitions of `n` (`1 ≤ n`) with `n - 1` active
coordinates: `# {A | #(activeCoords A) = n - 1} = d.choose (n - 1)`. -/
theorem card_filter_card_activeCoords_eq_sub_one {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ #(activeCoords A) = n - 1) =
      d.choose (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Finset.filter_true_of_mem fun A _ ↦ by simp, Finset.card_univ, Fintype.card_unique,
      Nat.sub_self, Nat.choose_zero_right]
  · have hcardP : Fintype.card ↥((Finset.univ : Finset (Fin d)).powersetCard (n - 1)) =
        d.choose (n - 1) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← Fintype.card_coe, ← hcardP]
    exact Fintype.card_congr
      { toFun := fun A ↦ ⟨activeCoords A.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp A.2).2⟩⟩
        invFun := fun S ↦ ⟨unitStarPartition hn2 S.1 (Finset.mem_powersetCard.mp S.2).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [activeCoords_unitStarPartition]; exact (Finset.mem_powersetCard.mp S.2).2⟩⟩
        left_inv := fun A ↦ Subtype.ext <|
          ((card_activeCoords_eq_sub_one_iff hn2 A.1).mp (Finset.mem_filter.mp A.2).2).2.symm
        right_inv := fun S ↦ Subtype.ext <|
          activeCoords_unitStarPartition hn2 S.1 (Finset.mem_powersetCard.mp S.2).2 }

/-- Lower bound $\binom{d}{n - 1} \le p_d(n)$ valid for all `1 ≤ n` and `d : ℕ`, attained on
unit-star partitions with `n - 1` active coordinates. -/
theorem choose_sub_one_le_highDimSumPartitionCount {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    d.choose (n - 1) ≤ highDimSumPartitionCount d n := by
  rw [← card_filter_card_activeCoords_eq_sub_one hn d, highDimSumPartitionCount_def]
  exact Finset.card_le_univ _

/-- For `1 ≤ n` and `#S = k`, at most `p_k(n)` fixed-sum partitions of `n` have
`activeCoords A = S`, obtained by restricting coordinates along `S.orderIsoOfFin hS`. -/
theorem card_filter_activeCoords_eq_le {d n k : ℕ} (hn : 1 ≤ n) {S : Finset (Fin d)}
    (hS : #S = k) : #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ activeCoords A = S) ≤
      highDimSumPartitionCount k n := by
  let iso : Fin k ≃o S := S.orderIsoOfFin hS
  let extFun : (Fin k → Fin n) → (Fin d → Fin n) :=
    fun y t ↦ if ht : t ∈ S then y (iso.symm ⟨t, ht⟩) else ⟨0, hn⟩
  have hext_inj : Function.Injective extFun := fun y₁ y₂ h ↦ funext fun i ↦ by
    have hi := congrFun h (iso i : Fin d)
    have hmem : (iso i : Fin d) ∈ S := (iso i).2
    dsimp only [extFun] at hi; split_ifs at hi; rwa [iso.symm_apply_apply] at hi
  have hext_mono : Monotone extFun := fun y₁ y₂ hy t ↦ by
    dsimp only [extFun]; split_ifs with ht; exacts [hy _, le_rfl]
  have hext_recover : ∀ x : Fin d → Fin n, (∀ t ∉ S, (x t : ℕ) = 0) →
      extFun (fun i ↦ x (iso i : Fin d)) = x := fun x hx0 ↦ funext fun t ↦ by
    dsimp only [extFun]; split_ifs with ht
    · exact congrArg x (congrArg Subtype.val (iso.apply_symm_apply ⟨t, ht⟩))
    · exact Fin.ext (hx0 t ht).symm
  let extVec : (Fin k → Fin n) ↪ (Fin d → Fin n) := ⟨extFun, hext_inj⟩
  let restrict : {A : HighDimSumPartition d n //
      A ∈ Finset.univ.filter fun A : HighDimSumPartition d n ↦ activeCoords A = S} →
      HighDimSumPartition k n := fun A ↦
    { toFun := fun y ↦ A.1 (extFun y)
      antitone' := fun _ _ hy ↦ A.1.antitone (hext_mono hy)
      sum_eq' := by
        have hAS : activeCoords A.1 = S := (Finset.mem_filter.mp A.2).2
        rw [show (∑ y : Fin k → Fin n, A.1 (extFun y)) = ∑ x ∈ Finset.univ.map extVec, A.1 x from
          (Finset.sum_map Finset.univ extVec A.1).symm]
        have hout : ∀ x : Fin d → Fin n, x ∉ Finset.univ.map extVec → A.1 x = 0 := fun x hxnot ↦ by
          by_contra hAx
          have hx0 : ∀ t ∉ S, (x t : ℕ) = 0 := fun t htS ↦ by
            by_contra hxt; exact htS (hAS ▸ mem_activeCoords.mpr ⟨x, hAx, hxt⟩)
          exact hxnot (Finset.mem_map.mpr
            ⟨fun i ↦ x (iso i : Fin d), Finset.mem_univ _, hext_recover x hx0⟩)
        rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hout x hx), A.1.sum_eq] }
  have hrestrict_inj : Function.Injective restrict := fun A₁ A₂ h ↦ Subtype.ext <| by
    ext x
    have hAS₁ : activeCoords A₁.1 = S := (Finset.mem_filter.mp A₁.2).2
    have hAS₂ : activeCoords A₂.1 = S := (Finset.mem_filter.mp A₂.2).2
    by_cases hx0 : ∀ t ∉ S, (x t : ℕ) = 0
    · have hval : A₁.1 (extFun fun i ↦ x (iso i : Fin d)) =
          A₂.1 (extFun fun i ↦ x (iso i : Fin d)) :=
        congrArg (fun B : HighDimSumPartition k n ↦ B (fun i ↦ x (iso i : Fin d))) h
      rwa [hext_recover x hx0] at hval
    · push Not at hx0; obtain ⟨t, htS, hxt⟩ := hx0
      have h₁ : A₁.1 x = 0 := by
        by_contra hne; exact htS (hAS₁ ▸ mem_activeCoords.mpr ⟨x, hne, hxt⟩)
      have h₂ : A₂.1 x = 0 := by
        by_contra hne; exact htS (hAS₂ ▸ mem_activeCoords.mpr ⟨x, hne, hxt⟩)
      rw [h₁, h₂]
  rw [← Fintype.card_coe, highDimSumPartitionCount_def]
  exact Fintype.card_le_of_injective restrict hrestrict_inj

/-- Upper bound decomposing fixed-sum $d$-dimensional partitions of `n` (`1 ≤ n`) by active
coordinate count: $p_d(n) \le \binom{d}{n - 1} + \sum_{k = 0}^{n - 2} \binom{d}{k} p_k(n)$. -/
theorem highDimSumPartitionCount_le_choose_add_sum {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    highDimSumPartitionCount d n ≤
      d.choose (n - 1) + ∑ k ∈ Finset.range (n - 1), d.choose k * highDimSumPartitionCount k n := by
  have hpart : highDimSumPartitionCount d n = ∑ k ∈ Finset.range n,
      #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ #(activeCoords A) = k) := by
    rw [highDimSumPartitionCount_def, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun A : HighDimSumPartition d n ↦ #(activeCoords A))
        (t := Finset.range n)]
    intro A _; dsimp only; have hle := card_activeCoords_le A
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [hpart, hn_eq, Finset.sum_range_succ, add_comm, ← hn_eq,
    card_filter_card_activeCoords_eq_sub_one hn d]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ ?_) _
  have hfiber : #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ #(activeCoords A) = k) =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ activeCoords A = S) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun A : HighDimSumPartition d n ↦ #(activeCoords A) = k)
      (f := activeCoords) (t := (Finset.univ : Finset (Fin d)).powersetCard k)
      (fun A hA ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2⟩))]
    refine Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card ?_
    have hSk : #S = k := (Finset.mem_powersetCard.mp hS).2
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hSk, h⟩⟩
  rw [hfiber]
  calc (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          #(Finset.univ.filter fun A : HighDimSumPartition d n ↦ activeCoords A = S))
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, highDimSumPartitionCount k n :=
        Finset.sum_le_sum fun S hS ↦
          card_filter_activeCoords_eq_le hn (Finset.mem_powersetCard.mp hS).2
    _ = d.choose k * highDimSumPartitionCount k n := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- Exact evaluation $p_d(2) = d + 1$ for all `d : ℕ`, decomposing into `indiscrete d 2` (`0`
active coordinates) and the `d` unit-star partitions (`1` active coordinate). -/
theorem highDimSumPartitionCount_two_right (d : ℕ) :
    highDimSumPartitionCount d 2 = d + 1 := by
  have h21 : 2 - 1 = 1 := rfl
  apply le_antisymm
  · have hle := highDimSumPartitionCount_le_choose_add_sum (by omega : 1 ≤ 2) d
    rwa [h21, Nat.choose_one_right, Finset.sum_range_one, Nat.choose_zero_right,
      highDimSumPartitionCount_zero_dim, mul_one] at hle
  · let F₁ := Finset.univ.filter fun A : HighDimSumPartition d 2 ↦ #(activeCoords A) = 1
    have hcard₁ : #F₁ = d := by
      have hc := card_filter_card_activeCoords_eq_sub_one (by omega : 1 ≤ 2) d
      rwa [h21, Nat.choose_one_right] at hc
    have hnot : HighDimSumPartition.indiscrete d 2 ∉ F₁ := by simp [F₁, activeCoords_indiscrete]
    have hle := Finset.card_le_card (Finset.subset_univ (insert (.indiscrete d 2) F₁))
    rw [Finset.card_insert_of_notMem hnot, hcard₁, Finset.card_univ,
      ← highDimSumPartitionCount_def] at hle
    omega

private lemma pow_le_two_pow_mul_descFactorial (d : ℕ) :
    ∀ {m : ℕ}, 2 * m ≤ d → d ^ m ≤ 2 ^ m * d.descFactorial m
  | 0, _ => le_rfl
  | m + 1, hd => by
    have hd_sub : d ≤ 2 * (d - m) := by omega
    calc d ^ (m + 1) = d ^ m * d := pow_succ d m
      _ ≤ (2 ^ m * d.descFactorial m) * (2 * (d - m)) :=
        Nat.mul_le_mul (pow_le_two_pow_mul_descFactorial d (by omega)) hd_sub
      _ = 2 ^ (m + 1) * d.descFactorial (m + 1) := by rw [pow_succ, Nat.descFactorial_succ]; ring

private lemma choose_mul_le_two_pow_factorial_choose {m d k : ℕ} (hk : k < m) (hd : 2 * m ≤ d) :
    d.choose k * d ≤ 2 ^ m * m.factorial * d.choose m := by
  have hck : d.choose k ≤ d ^ k := by
    calc d.choose k ≤ d.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
      _ = d.descFactorial k := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ d ^ k := Nat.descFactorial_le_pow d k
  calc d.choose k * d ≤ d ^ k * d := Nat.mul_le_mul_right d hck
    _ = d ^ (k + 1) := (pow_succ d k).symm
    _ ≤ d ^ m := Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hk)
    _ ≤ 2 ^ m * d.descFactorial m := pow_le_two_pow_mul_descFactorial d hd
    _ = 2 ^ m * m.factorial * d.choose m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-- High-dimensional asymptotic for fixed-sum partitions (`1 ≤ n` fixed, `d → ∞`):
$\lim_{d \to \infty} p_d(n) / \binom{d}{n - 1} = 1$. -/
theorem tendsto_highDimSumPartitionCount_div_choose {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun d : ℕ ↦ (highDimSumPartitionCount d n : ℝ) / (d.choose (n - 1) : ℝ))
      Filter.atTop (nhds 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, highDimSumPartitionCount_one_right, Nat.cast_one,
      Nat.choose_zero_right, div_one]; exact tendsto_const_nhds
  · let m : ℕ := n - 1
    let C : ℕ := (∑ k ∈ Finset.range m, highDimSumPartitionCount k n) * (2 ^ m * m.factorial)
    have hdiv0 : Filter.Tendsto (fun d : ℕ ↦ (C : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hup : Filter.Tendsto (fun d : ℕ ↦ (1 : ℝ) + (C : ℝ) / (d : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.eventually_atTop.mpr ⟨2 * m, fun d hd ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨2 * m, fun d hd ↦ ?_⟩)
    · rw [one_le_div (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
      exact Nat.cast_le.mpr (choose_sub_one_le_highDimSumPartitionCount hn d)
    · have hpos : (0 : ℝ) < (d.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      let R : ℕ := ∑ k ∈ Finset.range m, d.choose k * highDimSumPartitionCount k n
      have hsum_nat : R * d ≤ C * d.choose m := by
        dsimp only [R]; rw [Finset.sum_mul]
        calc ∑ k ∈ Finset.range m, d.choose k * highDimSumPartitionCount k n * d
            = ∑ k ∈ Finset.range m, highDimSumPartitionCount k n * (d.choose k * d) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ k ∈ Finset.range m,
                highDimSumPartitionCount k n * (2 ^ m * m.factorial * d.choose m) :=
              Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_left _
                (choose_mul_le_two_pow_factorial_choose (Finset.mem_range.mp hk) hd)
          _ = C * d.choose m := by rw [← Finset.sum_mul]; dsimp only [C]; ring
      have hle_c : (highDimSumPartitionCount d n : ℝ) ≤ (d.choose m : ℝ) + (R : ℝ) := by
        exact_mod_cast highDimSumPartitionCount_le_choose_add_sum hn d
      have hdiv_le : (R : ℝ) / (d.choose m : ℝ) ≤ (C : ℝ) / (d : ℝ) := by
        rw [div_le_div_iff₀ hpos hd_pos]; exact_mod_cast hsum_nat
      have hsplit : ((d.choose m : ℝ) + (R : ℝ)) / (d.choose m : ℝ) =
          1 + (R : ℝ) / (d.choose m : ℝ) := by rw [add_div, div_self hpos.ne']
      exact (div_le_div_of_nonneg_right hle_c hpos.le).trans
        (hsplit.le.trans (add_le_add_right hdiv_le 1))

/-! ### 5. Non-vacuity and separation witnesses on `HighDimSumPartition 2 2` -/

/-- Exact evaluation $p_2(2) = 3$: the three $2$-dimensional partitions of `2` are the indiscrete
corner mass `2` at `![0, 0]` and the two unit-star partitions along coordinates `0` and `1`. -/
theorem highDimSumPartitionCount_two_two : highDimSumPartitionCount 2 2 = 3 :=
  highDimSumPartitionCount_two_right 2

/-- Whenever `1 ≤ d` (`[NeZero d]`), `HighDimSumPartition d 2` is nontrivial (`p_d(2) = d + 1 ≥
2`). -/
instance instNontrivialHighDimSumPartitionTwoRight {d : ℕ} [NeZero d] :
    Nontrivial (HighDimSumPartition d 2) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← highDimSumPartitionCount_def, highDimSumPartitionCount_two_right]
  have hd := NeZero.pos d; omega

/-- Explicit non-vacuity witness theorem for `Nontrivial (HighDimSumPartition 2 2)`. -/
theorem nontrivial_highDimSumPartition_two_two : Nontrivial (HighDimSumPartition 2 2) :=
  inferInstance

/-- Positive and negative separation witnesses on `(Fin 2 → Fin 2) → ℕ`: exhibits two distinct
partitions in `HighDimSumPartition 2 2`, a non-antitone tensor summing to `2`, and an antitone
tensor not summing to `2`. -/
theorem exists_highDimSumPartition_and_not_antitone_sum_two :
    (∃ A B : HighDimSumPartition 2 2, A ≠ B) ∧
      (∃ f : (Fin 2 → Fin 2) → ℕ, Antitone f ∧ ∑ x, f x = 2) ∧
      (∃ g : (Fin 2 → Fin 2) → ℕ, ¬ Antitone g ∧ ∑ x, g x = 2) ∧
      (∃ h : (Fin 2 → Fin 2) → ℕ, Antitone h ∧ ∑ x, h x ≠ 2) := by
  obtain ⟨A, B, hAB⟩ := exists_pair_ne (HighDimSumPartition 2 2)
  let g : (Fin 2 → Fin 2) → ℕ := fun x ↦ if x = ![1, 1] then 2 else 0
  have hg_sum : ∑ x : Fin 2 → Fin 2, g x = 2 := by simp [g]
  have hg_not_anti : ¬ Antitone g := fun hanti ↦ by
    have hle : (![0, 0] : Fin 2 → Fin 2) ≤ ![1, 1] := by decide
    have hval : g ![1, 1] ≤ g ![0, 0] := hanti hle
    have h01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
    simp only [g, ↓reduceIte, h01] at hval; omega
  exact ⟨⟨A, B, hAB⟩, ⟨⇑A, A.antitone, A.sum_eq⟩, ⟨g, hg_not_anti, hg_sum⟩,
    ⟨fun _ ↦ 1, antitone_const, by simp⟩⟩

end Papers.arxiv_2112_02436
