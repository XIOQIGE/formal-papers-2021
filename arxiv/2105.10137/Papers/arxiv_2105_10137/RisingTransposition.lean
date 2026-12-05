module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Rising-Minimum Transposition Factorizations and Cycle-Count Bijections

This module formalizes the transposition factorization theorem (Section 3, Lemma 1) of
Caraceni, Fuchs, and Yu (*Bijections for Ranked Tree-Child Networks*, arXiv:2105.10137v2) under
standard Lean axioms.

Under the right-action composition convention $(\tau_1 \cdot \tau_2)(z) = \tau_2(\tau_1(z))$, a
product $(x_1, y_1) \cdot \ldots \cdot (x_k, y_k)$ of transpositions on $\{1, \ldots, n\}$ is a
*rising-minimum transposition sequence* when $0 < x_1 < \ldots < x_k < n$ and $x_i < y_i \le n$
for every $1 \le i \le k$. Every such product has exactly $n - k$ disjoint cycles (including fixed
points), and conversely every permutation $\sigma \in \mathfrak{S}_n$ with $n - k$ cycles admits a
unique factorization of this form, obtained recursively by peeling the transposition
$(x_1, \sigma^{-1}(x_1))$ at the smallest element $x_1$ moved by $\sigma$. Setting $x_i = a_i$ and
$y_i = a_i + b_i$ identifies these sequences bijectively with the reticulation offset-pair
sequences $(a_1, b_1), \ldots, (a_k, b_k)$ ($1 \le a_1 < \ldots < a_k$, $1 \le b_i \le n - a_i$)
encoding reticulation events in ranked tree-child networks.

## Main declarations

- `rightSwapProd`: left-to-right transposition product
  `l.foldl (fun σ p ↦ Equiv.swap p.1 p.2 * σ) 1` implementing right-action permutation
  composition, with `@[simp]` fold/cons/append APIs and `rightSwapProd_eq_reverse_prod`.
- `not_sameCycle_of_cycleMax`, `cycleMax_insert_swap_mul`,
  `orbitCount_swap_mul_add_one_of_cycleMax`: general cycle-maximum invariant preservation
  and orbit merging under right-action multiplication by a transposition.
- `RisingTranspositionSeq`: sequences of `k` transposition pairs `(xᵢ, yᵢ)` on `Finset.Icc 1 n`
  with `StrictMono fst` and `fst i < snd i`, equipped with `toPerm`, structural `init`/`tail`/`cons`
  operations, `orbitCount_toPerm`, least-moved-point characterization `isLeast_moved_fst_zero`, and
  peeling inverse `ofPermOrbitCount`.
- `orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq`,
  `orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq_of_le`: existence and
  uniqueness of rising-minimum transposition factorizations for permutations with `n - k` cycles.
- `RisingTranspositionSeq.equivPermOrbitCount`, `RisingTranspositionSeq.equivPermFinOrbitCount`,
  `RisingTranspositionSeq.card_eq_stirlingFirst`: bundled bijections onto permutations with
  `n - k` orbits and unsigned Stirling first-kind enumeration `n.stirlingFirst (n - k)`.
- `ReticOffsetSeq`, `ReticOffsetSeq.equivRisingTranspositionSeq`,
  `ReticOffsetSeq.equivPermOrbitCount`, `ReticOffsetSeq.card_eq_stirlingFirst`: reticulation
  index-offset sequences `(aᵢ, bᵢ)` and their equivalences with rising transposition sequences and
  cycle-stratified permutations.
- `RisingTranspositionSeq.fig9RisingSeq`, `ReticOffsetSeq.fig9ReticOffsetSeq`,
  `RisingTranspositionSeq.fig9RisingSeq_toPerm_spec`: concrete evaluation of the $n = 5, k = 3$
  example $(1, 4)(3, 5)(4, 5) = (1, 5, 3, 4)(2)$ from Section 3, Figure 9.

## Source correspondence

Source file: `bijection-RTCN-rev.tex` (arXiv:2105.10137v2,
Section 3 ``, lines 252–286):

- Right-composition product convention (line 263): `rightSwapProd`,
  `rightSwapProd_eq_reverse_prod`.
- Reticulation offset pairs $(a_i, b_i)$ and shift $(a_i, a_i + b_i)$ (lines 261–263, 284):
  `ReticOffsetSeq`, `RisingTranspositionSeq`, `ReticOffsetSeq.equivRisingTranspositionSeq`.
- Lemma 1 (``, lines 264–278):
  `RisingTranspositionSeq.le_of_notMem_range_fst_of_sameCycle`,
  `RisingTranspositionSeq.orbitCount_toPerm`,
  `RisingTranspositionSeq.isLeast_moved_fst_zero`,
  `orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq`,
  `orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq_of_le`,
  `RisingTranspositionSeq.equivPermOrbitCount`,
  `ReticOffsetSeq.equivPermOrbitCount`,
  `RisingTranspositionSeq.card_eq_stirlingFirst`.
- Worked 3-step example (``, Figure 9, line 254):
  `RisingTranspositionSeq.fig9RisingSeq`, `ReticOffsetSeq.fig9ReticOffsetSeq`,
  `RisingTranspositionSeq.fig9RisingSeq_toPerm_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

/-! ### Right-action transposition products and the cycle-maximum invariant -/

section RightSwapProd
variable {α : Type*} [DecidableEq α]

/-- Left-to-right product of transpositions matching right-action composition of permutations:
given `l = [(x₁, y₁), …, (xₖ, yₖ)]`, `rightSwapProd l` applies `Equiv.swap x₁ y₁` first, then
`Equiv.swap x₂ y₂`, and finally `Equiv.swap xₖ yₖ`. -/
def rightSwapProd (l : List (α × α)) : Equiv.Perm α :=
  l.foldl (fun σ p ↦ Equiv.swap p.1 p.2 * σ) 1

/-- Defining fold formula for `rightSwapProd`. -/
theorem rightSwapProd_def (l : List (α × α)) :
    rightSwapProd l = l.foldl (fun σ p ↦ Equiv.swap p.1 p.2 * σ) 1 := rfl

private lemma foldl_swap_mul (l : List (α × α)) (τ : Equiv.Perm α) :
    l.foldl (fun σ p ↦ Equiv.swap p.1 p.2 * σ) τ = rightSwapProd l * τ := by
  induction l generalizing τ with
  | nil => simp [rightSwapProd_def]
  | cons p tl ih =>
    simp only [rightSwapProd_def, List.foldl_cons, mul_one] at ih ⊢
    rw [ih (Equiv.swap p.1 p.2 * τ), ih (Equiv.swap p.1 p.2), mul_assoc]

@[simp, grind =]
theorem rightSwapProd_nil : rightSwapProd ([] : List (α × α)) = 1 := rfl

@[simp, grind =]
theorem rightSwapProd_cons (p : α × α) (l : List (α × α)) :
    rightSwapProd (p :: l) = rightSwapProd l * Equiv.swap p.1 p.2 := by
  rw [rightSwapProd_def, List.foldl_cons, mul_one, foldl_swap_mul]

/-- Right-action transposition product of a singleton list `[(x, y)]`. -/
theorem rightSwapProd_singleton (p : α × α) :
    rightSwapProd [p] = Equiv.swap p.1 p.2 := by
  simp

@[simp, grind =]
theorem rightSwapProd_append (l₁ l₂ : List (α × α)) :
    rightSwapProd (l₁ ++ l₂) = rightSwapProd l₂ * rightSwapProd l₁ := by
  induction l₁ with
  | nil => simp
  | cons p tl ih => rw [List.cons_append, rightSwapProd_cons, ih, rightSwapProd_cons, mul_assoc]

/-- Appending a transposition pair `(x, y)` at the end of `l` left-multiplies `rightSwapProd l`
by `Equiv.swap x y`. -/
theorem rightSwapProd_concat (l : List (α × α)) (p : α × α) :
    rightSwapProd (l ++ [p]) = Equiv.swap p.1 p.2 * rightSwapProd l := by
  simp

/-- Equivalence between `rightSwapProd` and the product of the reversed transposition list. -/
theorem rightSwapProd_eq_reverse_prod (l : List (α × α)) :
    rightSwapProd l = ((l.map fun p ↦ Equiv.swap p.1 p.2).reverse).prod := by
  induction l with
  | nil => simp
  | cons p tl ih => simp [ih]

/-- Any point distinct from both coordinates of every pair in `l` is fixed by `rightSwapProd l`. -/
theorem rightSwapProd_apply_of_forall_ne {l : List (α × α)} {z : α}
    (hz : ∀ p ∈ l, z ≠ p.1 ∧ z ≠ p.2) : rightSwapProd l z = z := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    obtain ⟨h1, h2⟩ := hz p List.mem_cons_self
    rw [rightSwapProd_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      ih fun q hq ↦ hz q (List.mem_cons_of_mem p hq)]

end RightSwapProd

section CycleMaxInvariant

/-- If every element `z ∉ S` is maximal in its `τ`-cycle, then any `x ∉ S` and `y > x` lie in
distinct `τ`-cycles. -/
theorem not_sameCycle_of_cycleMax {α : Type*} [LinearOrder α] {τ : Equiv.Perm α} {S : Set α}
    (hmax : ∀ z ∉ S, ∀ w, τ.SameCycle z w → w ≤ z) {x y : α} (hxy : x < y) (hx : x ∉ S) :
    ¬ τ.SameCycle x y :=
  fun hsc ↦ not_le_of_gt hxy (hmax x hx y hsc)

/-- Preserving the cycle-maximum invariant under right-action multiplication by `(x, y)`: if every
`z ∉ S` is the maximum element of its `τ`-cycle and `x < y` both lie outside `S`, then every
`z ∉ insert x S` is the maximum element of its `(Equiv.swap x y * τ)`-cycle. -/
theorem cycleMax_insert_swap_mul {α : Type*} [LinearOrder α] [DecidableEq α]
    {τ : Equiv.Perm α} {S : Set α} (hmax : ∀ z ∉ S, ∀ w, τ.SameCycle z w → w ≤ z)
    {x y : α} (hxy : x < y) (hx : x ∉ S) (hy : y ∉ S) :
    ∀ z ∉ insert x S, ∀ w, (Equiv.swap x y * τ).SameCycle z w → w ≤ z := by
  intro z hz w hzw
  rw [Set.mem_insert_iff, not_or] at hz
  obtain ⟨hzx, hzS⟩ := hz
  rcases hzw.sameCycle_or_of_swap_mul with hτ | ⟨hz_xy, hw_xy⟩
  · exact hmax z hzS w hτ
  · rcases hz_xy with hzx_sc | hzy_sc
    · exact absurd (le_antisymm (hmax x hx z hzx_sc.symm) (hmax z hzS x hzx_sc)) hzx
    · have hyz : y ≤ z := hmax z hzS y hzy_sc
      rcases hw_xy with hwx_sc | hwy_sc
      · exact (hmax x hx w hwx_sc.symm).trans (hxy.le.trans hyz)
      · exact (hmax y hy w hwy_sc.symm).trans hyz

/-- On a finite linearly ordered type, if every `z ∉ S` is maximal in its `τ`-cycle and `x < y`
with `x ∉ S`, then left-multiplying `τ` by `Equiv.swap x y` decreases `TauCeti.orbitCount` by `1`.
-/
theorem orbitCount_swap_mul_add_one_of_cycleMax {α : Type*} [LinearOrder α] [Finite α]
    [DecidableEq α] {τ : Equiv.Perm α} {S : Set α}
    (hmax : ∀ z ∉ S, ∀ w, τ.SameCycle z w → w ≤ z) {x y : α} (hxy : x < y) (hx : x ∉ S) :
    TauCeti.orbitCount (Equiv.swap x y * τ) + 1 = TauCeti.orbitCount τ :=
  TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle (not_sameCycle_of_cycleMax hmax hxy hx)

end CycleMaxInvariant

/-! ### Order isomorphism `Fin n ≃o Finset.Icc 1 n` and interval cardinality -/

private def finOrderIsoIccOne (n : ℕ) : Fin n ≃o Finset.Icc 1 n where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.val - 1, by have := Finset.mem_Icc.1 x.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (by have := (Finset.mem_Icc.1 x.2).1; dsimp only; omega)
  map_rel_iff' := by simp [Subtype.mk_le_mk]

@[simp, grind =]
private theorem coe_finOrderIsoIccOne_apply (n : ℕ) (i : Fin n) :
    ((finOrderIsoIccOne n i : Finset.Icc 1 n) : ℕ) = i.val + 1 := rfl

@[simp, grind =]
private theorem val_finOrderIsoIccOne_symm_apply (n : ℕ) (x : Finset.Icc 1 n) :
    ((finOrderIsoIccOne n).symm x).val = (x : ℕ) - 1 := rfl

private lemma fintypeCard_icc_one (n : ℕ) : Fintype.card (Finset.Icc 1 n) = n := by
  rw [← Fintype.card_congr (finOrderIsoIccOne n).toEquiv, Fintype.card_fin]

private lemma natCard_icc_one (n : ℕ) : Nat.card (Finset.Icc 1 n) = n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_icc_one]

/-! ### Rising-minimum transposition sequences on `{1, …, n}` -/

/-- A rising-minimum transposition sequence of length `k` on `{1, …, n}` (`Finset.Icc 1 n`),
representing a formal product `(x₁, y₁) · … · (xₖ, yₖ)` of transpositions with strictly increasing
smaller endpoints `0 < x₁ < … < xₖ < n` and larger partners `xᵢ < yᵢ ≤ n`. -/
@[ext]
structure RisingTranspositionSeq (n k : ℕ) : Type where
  /-- The strictly increasing sequence `x₁ < … < xₖ` of smaller transposition endpoints in
  `{1, …, n}`. -/
  fst : Fin k → Finset.Icc 1 n
  /-- The sequence `y₁, …, yₖ` of larger transposition endpoints in `{1, …, n}`. -/
  snd : Fin k → Finset.Icc 1 n
  /-- Strict monotonicity `i < j → fst i < fst j` of the first endpoints. -/
  strictMono_fst : StrictMono fst
  /-- Strict inequality `fst i < snd i` at each transposition index `i`. -/
  fst_lt_snd : ∀ i : Fin k, fst i < snd i

namespace RisingTranspositionSeq

section Basic
variable {n k : ℕ}

/-- Every first coordinate `s.fst i` is at least `1`. -/
theorem one_le_fst_val (s : RisingTranspositionSeq n k) (i : Fin k) : 1 ≤ (s.fst i).val :=
  (Finset.mem_Icc.1 (s.fst i).2).1

/-- Every first coordinate `s.fst i` is at most `n`. -/
theorem fst_val_le (s : RisingTranspositionSeq n k) (i : Fin k) : (s.fst i).val ≤ n :=
  (Finset.mem_Icc.1 (s.fst i).2).2

/-- Every second coordinate `s.snd i` is at least `1`. -/
theorem one_le_snd_val (s : RisingTranspositionSeq n k) (i : Fin k) : 1 ≤ (s.snd i).val :=
  (Finset.mem_Icc.1 (s.snd i).2).1

/-- Every second coordinate `s.snd i` is at most `n`. -/
theorem snd_val_le (s : RisingTranspositionSeq n k) (i : Fin k) : (s.snd i).val ≤ n :=
  (Finset.mem_Icc.1 (s.snd i).2).2

/-- Coerced strict inequality `(s.fst i).val < (s.snd i).val` in `ℕ`. -/
theorem fst_val_lt_snd_val (s : RisingTranspositionSeq n k) (i : Fin k) :
    (s.fst i).val < (s.snd i).val :=
  s.fst_lt_snd i

/-- Every first coordinate `s.fst i` is strictly less than `n` because `s.fst i < s.snd i ≤ n`. -/
@[simp]
theorem fst_val_lt (s : RisingTranspositionSeq n k) (i : Fin k) : (s.fst i).val < n :=
  lt_of_lt_of_le (s.fst_lt_snd i) (s.snd_val_le i)

/-- The two endpoints of each transposition in `s` are distinct. -/
theorem fst_ne_snd (s : RisingTranspositionSeq n k) (i : Fin k) : s.fst i ≠ s.snd i :=
  (s.fst_lt_snd i).ne

/-- Strict monotonicity of `s.fst` forces `i.val + 1 ≤ (s.fst i).val` for every `i : Fin k`. -/
theorem add_one_le_fst_val (s : RisingTranspositionSeq n k) (i : Fin k) :
    i.val + 1 ≤ (s.fst i).val := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact s.one_le_fst_val ⟨0, hm⟩
  | succ m ih =>
    have hlt : (s.fst ⟨m, Nat.lt_of_succ_lt hm⟩).val < (s.fst ⟨m + 1, hm⟩).val :=
      s.strictMono_fst (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
    have hle : m + 1 ≤ (s.fst ⟨m, Nat.lt_of_succ_lt hm⟩).val := ih (Nat.lt_of_succ_lt hm)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)

/-- Any nonempty rising transposition sequence of length `k ≥ 1` on `{1, …, n}` forces `k < n`. -/
theorem lt_of_pos (s : RisingTranspositionSeq n k) (hk : 0 < k) : k < n := by
  have h1 := s.add_one_le_fst_val ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have h2 := s.fst_val_lt ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  dsimp only at h1
  omega

/-- Any rising transposition sequence on `{1, …, n}` has length `k ≤ n`. -/
theorem le_of_seq (s : RisingTranspositionSeq n k) : k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le n
  · exact (s.lt_of_pos hk).le

end Basic

section Instances

/-- Equivalence of `RisingTranspositionSeq n k` with its defining subtype of pairs of `Fin k`-tuples
in `Finset.Icc 1 n`. -/
def equivTupleSubtype (n k : ℕ) :
    RisingTranspositionSeq n k ≃
      {p : (Fin k → Finset.Icc 1 n) × (Fin k → Finset.Icc 1 n) //
        StrictMono p.1 ∧ ∀ i : Fin k, p.1 i < p.2 i} where
  toFun s := ⟨(s.fst, s.snd), s.strictMono_fst, s.fst_lt_snd⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `RisingTranspositionSeq n k`. -/
instance instDecidableEq (n k : ℕ) : DecidableEq (RisingTranspositionSeq n k) :=
  (equivTupleSubtype n k).decidableEq

/-- Finiteness of `RisingTranspositionSeq n k`. -/
instance instFintype (n k : ℕ) : Fintype (RisingTranspositionSeq n k) :=
  Fintype.ofEquiv _ (equivTupleSubtype n k).symm

/-- There is a unique empty rising transposition sequence of length `0` on `{1, …, n}`. -/
instance instUniqueZero (n : ℕ) : Unique (RisingTranspositionSeq n 0) where
  default := ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  uniq _ := by ext i <;> exact i.elim0

/-- When `1 ≤ k` and `n ≤ k`, no rising transposition sequence of length `k` exists on
`{1, …, n}`. -/
theorem isEmpty_of_le {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    IsEmpty (RisingTranspositionSeq n k) :=
  ⟨fun s ↦ Nat.not_lt.2 hnk (s.lt_of_pos hk)⟩

/-- No positive-length rising transposition sequence exists on the empty interval `{1, …, 0}`. -/
instance instIsEmptyZeroSucc (k : ℕ) : IsEmpty (RisingTranspositionSeq 0 (k + 1)) :=
  isEmpty_of_le (Nat.succ_pos k) (Nat.zero_le (k + 1))

/-- No rising transposition sequence of length `n` exists on `{1, …, n}` when `n ≥ 1`. -/
instance instIsEmptySelfSucc (n : ℕ) : IsEmpty (RisingTranspositionSeq (n + 1) (n + 1)) :=
  isEmpty_of_le (Nat.succ_pos n) le_rfl

end Instances

section StructuralOps

/-- Drop the last transposition pair `(x_{k+1}, y_{k+1})` from a rising transposition sequence of
length `k + 1`. -/
def init {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) : RisingTranspositionSeq n k where
  fst i := s.fst i.castSucc
  snd i := s.snd i.castSucc
  strictMono_fst _ _ hij := s.strictMono_fst (Fin.castSucc_lt_castSucc_iff.2 hij)
  fst_lt_snd i := s.fst_lt_snd i.castSucc

@[simp, grind =]
theorem init_fst {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) (i : Fin k) :
    s.init.fst i = s.fst i.castSucc := rfl

@[simp, grind =]
theorem init_snd {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) (i : Fin k) :
    s.init.snd i = s.snd i.castSucc := rfl

/-- Drop the first transposition pair `(x₁, y₁)` from a rising transposition sequence of length
`k + 1`. -/
def tail {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) : RisingTranspositionSeq n k where
  fst i := s.fst i.succ
  snd i := s.snd i.succ
  strictMono_fst _ _ hij := s.strictMono_fst (Fin.succ_lt_succ_iff.2 hij)
  fst_lt_snd i := s.fst_lt_snd i.succ

@[simp, grind =]
theorem tail_fst {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) (i : Fin k) :
    s.tail.fst i = s.fst i.succ := rfl

@[simp, grind =]
theorem tail_snd {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) (i : Fin k) :
    s.tail.snd i = s.snd i.succ := rfl

/-- Prepend a transposition pair `(x, y)` with `x < y` and `x < s.fst i` (for all `i`) to the front
of `s : RisingTranspositionSeq n k`. -/
def cons {n k : ℕ} (x y : Finset.Icc 1 n) (hxy : x < y) (s : RisingTranspositionSeq n k)
    (hx : ∀ i : Fin k, x < s.fst i) : RisingTranspositionSeq n (k + 1) where
  fst := Fin.cons x s.fst
  snd := Fin.cons y s.snd
  strictMono_fst i j hij := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl 0)
    · simpa using hx j'
    · exact absurd hij (Fin.not_lt_zero i'.succ)
    · simpa using s.strictMono_fst (Fin.succ_lt_succ_iff.1 hij)
  fst_lt_snd := Fin.cases hxy s.fst_lt_snd

@[simp, grind =]
theorem cons_fst_zero {n k : ℕ} (x y : Finset.Icc 1 n) (hxy : x < y)
    (s : RisingTranspositionSeq n k) (hx : ∀ i : Fin k, x < s.fst i) :
    (s.cons x y hxy hx).fst 0 = x := rfl

@[simp, grind =]
theorem cons_snd_zero {n k : ℕ} (x y : Finset.Icc 1 n) (hxy : x < y)
    (s : RisingTranspositionSeq n k) (hx : ∀ i : Fin k, x < s.fst i) :
    (s.cons x y hxy hx).snd 0 = y := rfl

@[simp, grind =]
theorem cons_tail {n k : ℕ} (x y : Finset.Icc 1 n) (hxy : x < y)
    (s : RisingTranspositionSeq n k) (hx : ∀ i : Fin k, x < s.fst i) :
    (s.cons x y hxy hx).tail = s := by
  ext i <;> rfl

end StructuralOps

/-! ### Encoding permutations via `toPerm` and Lemma 1 (forward & reverse directions) -/

section ToPerm

/-- The permutation `(x₁, y₁) · … · (xₖ, yₖ) ∈ Equiv.Perm (Finset.Icc 1 n)` encoded by a rising
transposition sequence under right-action composition. -/
def toPerm {n k : ℕ} (s : RisingTranspositionSeq n k) : Equiv.Perm (Finset.Icc 1 n) :=
  rightSwapProd (List.ofFn fun i : Fin k ↦ (s.fst i, s.snd i))

/-- Defining formula for `RisingTranspositionSeq.toPerm`. -/
theorem toPerm_def {n k : ℕ} (s : RisingTranspositionSeq n k) :
    s.toPerm = rightSwapProd (List.ofFn fun i : Fin k ↦ (s.fst i, s.snd i)) := rfl

@[simp, grind =]
theorem toPerm_zero {n : ℕ} (s : RisingTranspositionSeq n 0) : s.toPerm = 1 := by
  simp [toPerm_def]

/-- Right-step recurrence for `toPerm`: separating the final transposition pair at `Fin.last k`. -/
theorem toPerm_succ_eq_swap_mul_init {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.toPerm =
      Equiv.swap (s.fst (Fin.last k)) (s.snd (Fin.last k)) * s.init.toPerm := by
  rw [toPerm_def, List.ofFn_succ', List.concat_eq_append, rightSwapProd_concat]
  rfl

/-- Left-step recurrence for `toPerm`: separating the initial transposition pair at `0 : Fin (k+1)`.
-/
theorem toPerm_succ_eq_tail_mul_swap {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.toPerm = s.tail.toPerm * Equiv.swap (s.fst 0) (s.snd 0) := by
  rw [toPerm_def, List.ofFn_succ, rightSwapProd_cons]
  rfl

@[simp, grind =]
theorem toPerm_cons {n k : ℕ} (x y : Finset.Icc 1 n) (hxy : x < y)
    (s : RisingTranspositionSeq n k) (hx : ∀ i : Fin k, x < s.fst i) :
    (s.cons x y hxy hx).toPerm = s.toPerm * Equiv.swap x y := by
  rw [toPerm_succ_eq_tail_mul_swap, cons_tail, cons_fst_zero, cons_snd_zero]

/-! #### Forward direction: cycle-maximum invariant and orbit count `n - k` -/

/-- **Cycle-maximum invariant**: for any `s : RisingTranspositionSeq n k`, every element
`z ∈ Finset.Icc 1 n` not appearing among `{s.fst 0, …, s.fst (k - 1)}` is the maximum element of
its `s.toPerm`-cycle. -/
theorem le_of_notMem_range_fst_of_sameCycle {n k : ℕ} (s : RisingTranspositionSeq n k)
    {z w : Finset.Icc 1 n} (hz : z ∉ Set.range s.fst) (hzw : s.toPerm.SameCycle z w) :
    w ≤ z := by
  induction k generalizing z w with
  | zero =>
    rw [toPerm_zero] at hzw
    exact (Equiv.Perm.sameCycle_one.1 hzw).ge
  | succ k ih =>
    have hrange : Set.range s.fst = insert (s.fst (Fin.last k)) (Set.range s.init.fst) := by
      ext u
      simp only [Set.mem_range, Set.mem_insert_iff, init_fst]
      constructor
      · rintro ⟨i, rfl⟩
        rcases eq_or_lt_of_le (Fin.le_last i) with hlast | hlt
        · exact Or.inl (congrArg s.fst hlast)
        · exact Or.inr ⟨⟨i.val, hlt⟩, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last k, rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    have hx_notMem : s.fst (Fin.last k) ∉ Set.range s.init.fst := by
      rintro ⟨j, hj⟩
      have hlt : s.init.fst j < s.fst (Fin.last k) := s.strictMono_fst (Fin.castSucc_lt_last j)
      rw [hj] at hlt
      exact lt_irrefl _ hlt
    have hy_notMem : s.snd (Fin.last k) ∉ Set.range s.init.fst := by
      rintro ⟨j, hj⟩
      have hlt : s.init.fst j < s.snd (Fin.last k) :=
        (s.strictMono_fst (Fin.castSucc_lt_last j)).trans (s.fst_lt_snd (Fin.last k))
      rw [hj] at hlt
      exact lt_irrefl _ hlt
    rw [hrange] at hz
    rw [toPerm_succ_eq_swap_mul_init] at hzw
    exact cycleMax_insert_swap_mul
      (fun u hu v huv ↦ ih s.init hu huv)
      (s.fst_lt_snd (Fin.last k)) hx_notMem hy_notMem z hz w hzw

/-- At step `k + 1`, the final endpoints `s.fst (Fin.last k)` and `s.snd (Fin.last k)` lie in
distinct cycles of `s.init.toPerm`. -/
theorem not_sameCycle_init_last {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    ¬ s.init.toPerm.SameCycle (s.fst (Fin.last k)) (s.snd (Fin.last k)) := by
  have hx_notMem : s.fst (Fin.last k) ∉ Set.range s.init.fst := by
    rintro ⟨j, hj⟩
    have hlt : s.init.fst j < s.fst (Fin.last k) := s.strictMono_fst (Fin.castSucc_lt_last j)
    rw [hj] at hlt
    exact lt_irrefl _ hlt
  exact not_sameCycle_of_cycleMax
    (fun u hu v huv ↦ s.init.le_of_notMem_range_fst_of_sameCycle hu huv)
    (s.fst_lt_snd (Fin.last k)) hx_notMem

/-- Every rising transposition sequence of length `k` on `{1, …, n}` encodes a permutation with
exactly `n - k` disjoint cycles (`TauCeti.orbitCount`). -/
@[simp, grind =]
theorem orbitCount_toPerm {n k : ℕ} (s : RisingTranspositionSeq n k) :
    TauCeti.orbitCount s.toPerm = n - k := by
  induction k with
  | zero =>
    rw [toPerm_zero, TauCeti.orbitCount_one, natCard_icc_one, Nat.sub_zero]
  | succ k ih =>
    have hkn : k + 1 < n := s.lt_of_pos (Nat.succ_pos k)
    have hmerge : TauCeti.orbitCount s.toPerm + 1 = TauCeti.orbitCount s.init.toPerm := by
      rw [toPerm_succ_eq_swap_mul_init]
      exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle s.not_sameCycle_init_last
    have hinit := ih s.init
    omega

/-! #### Reverse direction: least moved point and recursive peeling -/

/-- All transpositions after index `0` fix every element `z ≤ s.fst 0`. -/
theorem tail_toPerm_apply_of_le_fst_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1))
    {z : Finset.Icc 1 n} (hz : z ≤ s.fst 0) : s.tail.toPerm z = z := by
  rw [toPerm_def]
  refine rightSwapProd_apply_of_forall_ne fun p hp ↦ ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
  have h1 : s.fst 0 < s.fst j.succ := s.strictMono_fst (Fin.succ_pos j)
  have h2 : s.fst 0 < s.snd j.succ := h1.trans (s.fst_lt_snd j.succ)
  exact ⟨(hz.trans_lt h1).ne, (hz.trans_lt h2).ne⟩

/-- The permutation `s.toPerm` fixes every element strictly smaller than `s.fst 0`. -/
theorem toPerm_apply_of_lt_fst_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1))
    {z : Finset.Icc 1 n} (hz : z < s.fst 0) : s.toPerm z = z := by
  rw [toPerm_succ_eq_tail_mul_swap, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hz.ne (hz.trans (s.fst_lt_snd 0)).ne,
    s.tail_toPerm_apply_of_le_fst_zero hz.le]

@[simp, grind =]
theorem toPerm_snd_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.toPerm (s.snd 0) = s.fst 0 := by
  rw [toPerm_succ_eq_tail_mul_swap, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    s.tail_toPerm_apply_of_le_fst_zero le_rfl]

@[simp, grind =]
theorem toPerm_symm_fst_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.toPerm.symm (s.fst 0) = s.snd 0 :=
  s.toPerm.injective (by simp)

/-- Inverse-permutation form `(s.toPerm)⁻¹ (s.fst 0) = s.snd 0` matching `y₁ = σ⁻¹(x₁)`. -/
theorem toPerm_inv_fst_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    (s.toPerm)⁻¹ (s.fst 0) = s.snd 0 :=
  s.toPerm_symm_fst_zero

/-- The initial endpoint `s.fst 0` is moved by `s.toPerm`. -/
theorem toPerm_fst_zero_ne {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.toPerm (s.fst 0) ≠ s.fst 0 :=
  fun h ↦ (s.fst_ne_snd 0) (s.toPerm.injective (h.trans s.toPerm_snd_zero.symm))

/-- In any nonempty rising transposition sequence `s`, `s.fst 0` is the minimum element of
`{1, …, n}` moved by `s.toPerm`. -/
theorem isLeast_moved_fst_zero {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    IsLeast {z : Finset.Icc 1 n | s.toPerm z ≠ z} (s.fst 0) :=
  ⟨s.toPerm_fst_zero_ne,
    fun z hz ↦ le_of_not_gt fun hlt : z < s.fst 0 ↦ hz (s.toPerm_apply_of_lt_fst_zero hlt)⟩

/-- Right-multiplying `s.toPerm` by `Equiv.swap (s.fst 0) (s.snd 0)` (left-multiplying by `(x₁, y₁)`
in right-action convention) recovers `s.tail.toPerm`. -/
theorem tail_toPerm_eq_mul_swap {n k : ℕ} (s : RisingTranspositionSeq n (k + 1)) :
    s.tail.toPerm = s.toPerm * Equiv.swap (s.fst 0) (s.snd 0) := by
  rw [toPerm_succ_eq_tail_mul_swap, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Uniqueness of rising transposition factorizations: `RisingTranspositionSeq.toPerm` is injective
for every `n` and `k`. -/
theorem toPerm_injective (n k : ℕ) : Function.Injective (@toPerm n k) := by
  induction k with
  | zero => exact fun s₁ s₂ _ ↦ Subsingleton.elim s₁ s₂
  | succ k ih =>
    intro s₁ s₂ hperm
    have hfst0 : s₁.fst 0 = s₂.fst 0 :=
      IsLeast.unique s₁.isLeast_moved_fst_zero (hperm ▸ s₂.isLeast_moved_fst_zero)
    have hsnd0 : s₁.snd 0 = s₂.snd 0 := by
      rw [← s₁.toPerm_symm_fst_zero, ← s₂.toPerm_symm_fst_zero, hperm, hfst0]
    have htail : s₁.tail = s₂.tail := ih (by
      rw [s₁.tail_toPerm_eq_mul_swap, s₂.tail_toPerm_eq_mul_swap, hperm, hfst0, hsnd0])
    ext i : 2
    · refine Fin.cases hfst0 (fun j ↦ ?_) i
      exact congrFun (congrArg fst htail) j
    · refine Fin.cases hsnd0 (fun j ↦ ?_) i
      exact congrFun (congrArg snd htail) j

/-- Recursive least-moved-point peeling: every permutation `σ ∈ Equiv.Perm (Finset.Icc 1 n)` with
`TauCeti.orbitCount σ = n - k` (`k ≤ n`) is the `toPerm` of a rising transposition sequence of
length `k`. -/
theorem exists_toPerm_eq_of_orbitCount {n : ℕ} :
    ∀ {k : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)),
      TauCeti.orbitCount σ = n - k → k ≤ n → ∃ s : RisingTranspositionSeq n k, s.toPerm = σ
  | 0, σ, hσ, _ =>
    ⟨default, by
      rw [toPerm_zero]
      by_contra hne
      have hlt : TauCeti.orbitCount σ < Nat.card (Finset.Icc 1 n) :=
        TauCeti.orbitCount_lt_card_of_ne_one (Ne.symm hne)
      rw [natCard_icc_one] at hlt
      omega⟩
  | k + 1, σ, hσ, hkn => by
    have hne_icc : Nonempty (Finset.Icc 1 n) :=
      ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩⟩
    have horb_pos : 0 < TauCeti.orbitCount σ := σ.orbitCount_pos
    have hk_lt_n : k + 1 < n := by omega
    have hσ_ne_one : σ ≠ 1 := fun h1 ↦ by
      rw [h1, TauCeti.orbitCount_one, natCard_icc_one] at hσ
      omega
    let moved : Finset (Finset.Icc 1 n) := Finset.univ.filter fun z ↦ σ z ≠ z
    have hmoved_ne : moved.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hσ_ne_one (Equiv.ext fun z ↦ not_not.1 fun hz ↦ ?_)
      have hmem : z ∈ moved := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty z hmem
    let x₁ : Finset.Icc 1 n := moved.min' hmoved_ne
    have hx₁_moved : σ x₁ ≠ x₁ := (Finset.mem_filter.1 (moved.min'_mem hmoved_ne)).2
    have hx₁_min : ∀ z < x₁, σ z = z := fun z hz ↦
      not_not.1 fun hzm ↦
        not_le_of_gt hz (moved.min'_le z (Finset.mem_filter.2 ⟨Finset.mem_univ z, hzm⟩))
    let y₁ : Finset.Icc 1 n := σ.symm x₁
    have hx₁_lt_y₁ : x₁ < y₁ := by
      rcases lt_trichotomy x₁ y₁ with hlt | heq | hgt
      · exact hlt
      · have hfix : σ x₁ = x₁ := (congrArg σ heq).trans (σ.apply_symm_apply x₁)
        exact absurd hfix hx₁_moved
      · have hfix := hx₁_min y₁ hgt
        rw [σ.apply_symm_apply x₁] at hfix
        exact absurd hfix.symm hgt.ne
    let σ' : Equiv.Perm (Finset.Icc 1 n) := σ * Equiv.swap x₁ y₁
    have hσ'_fix : ∀ z ≤ x₁, σ' z = z := fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hlt
      · simp [σ', y₁]
      · rw [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hlt.ne (hlt.trans hx₁_lt_y₁).ne, hx₁_min z hlt]
    have hsc : σ.SameCycle x₁ y₁ := ⟨-1, by simp [y₁]⟩
    have horb' : TauCeti.orbitCount σ' = n - k := by
      have hstep := TauCeti.orbitCount_mul_swap_of_sameCycle hx₁_lt_y₁.ne hsc
      dsimp only [σ']
      omega
    obtain ⟨s', hs'⟩ := exists_toPerm_eq_of_orbitCount σ' horb' (Nat.le_of_succ_le hkn)
    have hx₁_lt_fst : ∀ i : Fin k, x₁ < s'.fst i := fun i ↦ by
      cases k with
      | zero => exact i.elim0
      | succ k' =>
        have hmov0 : σ' (s'.fst 0) ≠ s'.fst 0 := by
          rw [← hs']
          exact s'.toPerm_fst_zero_ne
        have hlt0 : x₁ < s'.fst 0 :=
          not_le.1 fun hle ↦ hmov0 (hσ'_fix (s'.fst 0) hle)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact hlt0
        · exact hlt0.trans (s'.strictMono_fst (Fin.succ_pos j))
    refine ⟨s'.cons x₁ y₁ hx₁_lt_y₁ hx₁_lt_fst, ?_⟩
    rw [toPerm_cons, hs']
    simp [σ', mul_assoc]

/-- Reconstruct the unique rising transposition sequence of length `k` encoding a permutation
`σ ∈ Equiv.Perm (Finset.Icc 1 n)` with `TauCeti.orbitCount σ = n - k` (`k ≤ n`). -/
noncomputable def ofPermOrbitCount {n k : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    (hσ : TauCeti.orbitCount σ = n - k) (hkn : k ≤ n) : RisingTranspositionSeq n k :=
  (exists_toPerm_eq_of_orbitCount σ hσ hkn).choose

@[simp, grind =]
theorem toPerm_ofPermOrbitCount {n k : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    (hσ : TauCeti.orbitCount σ = n - k) (hkn : k ≤ n) :
    (ofPermOrbitCount σ hσ hkn).toPerm = σ :=
  (exists_toPerm_eq_of_orbitCount σ hσ hkn).choose_spec

@[simp, grind =]
theorem ofPermOrbitCount_toPerm {n k : ℕ} (s : RisingTranspositionSeq n k) :
    ofPermOrbitCount s.toPerm s.orbitCount_toPerm s.le_of_seq = s :=
  toPerm_injective n k (toPerm_ofPermOrbitCount _ _ _)

/-- Uniqueness characterization of `ofPermOrbitCount`: `ofPermOrbitCount σ hσ hkn = s` if and only
if `s.toPerm = σ`. -/
theorem ofPermOrbitCount_eq_iff {n k : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    (hσ : TauCeti.orbitCount σ = n - k) (hkn : k ≤ n) (s : RisingTranspositionSeq n k) :
    ofPermOrbitCount σ hσ hkn = s ↔ s.toPerm = σ :=
  ⟨fun h ↦ h ▸ toPerm_ofPermOrbitCount σ hσ hkn,
    fun h ↦ toPerm_injective n k ((toPerm_ofPermOrbitCount σ hσ hkn).trans h.symm)⟩

end ToPerm

end RisingTranspositionSeq

/-! ### Main factorization theorem (Lemma 1) and bundled equivalences -/

/-- For all `0 ≤ k ≤ n`, a permutation `σ` of `{1, …, n}` has `n - k` disjoint cycles if and only
if it admits a rising-minimum transposition factorization of length `k`, and any such factorization
is unique. -/
theorem orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq_of_le {n k : ℕ} (hkn : k ≤ n)
    (σ : Equiv.Perm (Finset.Icc 1 n)) :
    (TauCeti.orbitCount σ = n - k ↔ ∃ s : RisingTranspositionSeq n k, s.toPerm = σ) ∧
      ((∃ s : RisingTranspositionSeq n k, s.toPerm = σ) →
        ∃! s : RisingTranspositionSeq n k, s.toPerm = σ) := by
  refine ⟨⟨fun hσ ↦ ⟨RisingTranspositionSeq.ofPermOrbitCount σ hσ hkn,
      RisingTranspositionSeq.toPerm_ofPermOrbitCount σ hσ hkn⟩, ?_⟩, ?_⟩
  · rintro ⟨s, rfl⟩
    exact s.orbitCount_toPerm
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl, fun s' hs' ↦ RisingTranspositionSeq.toPerm_injective n k hs'⟩

/-- For all integers `0 < k < n`, a permutation `σ ∈ Perm (Finset.Icc 1 n)` is the product of
`n - k` disjoint cycles if and only if it can be expressed as a rising-minimum transposition
product `(x₁, y₁) · … · (xₖ, yₖ)` with `0 < x₁ < … < xₖ < n` and `xᵢ < yᵢ ≤ n`; moreover, such an
expression is unique whenever it exists. -/
theorem orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq {n k : ℕ} (hk0 : 0 < k)
    (hkn : k < n) (σ : Equiv.Perm (Finset.Icc 1 n)) :
    (TauCeti.orbitCount σ = n - k ↔ ∃ s : RisingTranspositionSeq n k, s.toPerm = σ) ∧
      ((∃ s : RisingTranspositionSeq n k, s.toPerm = σ) →
        ∃! s : RisingTranspositionSeq n k, s.toPerm = σ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  exact orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq_of_le hkn.le σ

namespace RisingTranspositionSeq

/-- Explicit bijection between rising transposition sequences of length `k` on `{1, …, n}` and
permutations of `{1, …, n}` with `n - k` disjoint cycles (`k < n` or `n = k = 0`). -/
noncomputable def equivPermOrbitCount {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    RisingTranspositionSeq n k ≃
      {σ : Equiv.Perm (Finset.Icc 1 n) // TauCeti.orbitCount σ = n - k} where
  toFun s := ⟨s.toPerm, s.orbitCount_toPerm⟩
  invFun σ := ofPermOrbitCount σ.1 σ.2 (by omega)
  left_inv s := toPerm_injective n k (toPerm_ofPermOrbitCount s.toPerm s.orbitCount_toPerm _)
  right_inv σ := Subtype.ext (toPerm_ofPermOrbitCount σ.1 σ.2 _)

@[simp, grind =]
theorem coe_equivPermOrbitCount_apply {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0))
    (s : RisingTranspositionSeq n k) :
    ((equivPermOrbitCount h s :
      {σ : Equiv.Perm (Finset.Icc 1 n) // TauCeti.orbitCount σ = n - k}) :
        Equiv.Perm (Finset.Icc 1 n)) = s.toPerm := rfl

@[simp, grind =]
theorem equivPermOrbitCount_symm_apply {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0))
    (σ : {σ : Equiv.Perm (Finset.Icc 1 n) // TauCeti.orbitCount σ = n - k}) :
    (equivPermOrbitCount h).symm σ = ofPermOrbitCount σ.1 σ.2 (by omega) := rfl

end RisingTranspositionSeq

end Papers.arxiv_2105_10137

end

public section

namespace Papers.arxiv_2105_10137

namespace RisingTranspositionSeq

/-- Explicit `Fin n` counterpart of `equivPermOrbitCount`, transporting permutations along the
order isomorphism `Fin n ≃o Finset.Icc 1 n`. -/
noncomputable def equivPermFinOrbitCount {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    RisingTranspositionSeq n k ≃ {σ : Equiv.Perm (Fin n) // TauCeti.orbitCount σ = n - k} :=
  (equivPermOrbitCount h).trans
    { toFun := fun σ ↦ ⟨(finOrderIsoIccOne n).toEquiv.symm.permCongr σ.1, by simp [σ.2]⟩
      invFun := fun τ ↦ ⟨(finOrderIsoIccOne n).toEquiv.permCongr τ.1, by simp [τ.2]⟩
      left_inv := fun σ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun τ ↦ Subtype.ext (by ext i; simp) }

end RisingTranspositionSeq

end Papers.arxiv_2105_10137

end

@[expose] public section

namespace Papers.arxiv_2105_10137

namespace RisingTranspositionSeq

/-- Enumeration of rising-minimum transposition sequences of length `k` on `{1, …, n}` by the
unsigned Stirling number of the first kind `n.stirlingFirst (n - k)`. -/
theorem card_eq_stirlingFirst {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    Fintype.card (RisingTranspositionSeq n k) = n.stirlingFirst (n - k) := by
  rw [Fintype.card_congr (equivPermOrbitCount h), Fintype.card_subtype,
    Equiv.Perm.card_filter_orbitCount_eq, fintypeCard_icc_one]

end RisingTranspositionSeq

/-! ### Reticulation offset-pair sequences `(a₁, b₁), …, (aₖ, bₖ)` -/

/-- A sequence of `k` reticulation index-offset pairs `(a₁, b₁), …, (aₖ, bₖ)` on `{1, …, n}`
(corresponding to `n = ℓ - 1` for ranked tree-child networks with `ℓ` leaves), with strictly
increasing indices `1 ≤ a₁ < … < aₖ` and positive offsets `1 ≤ bᵢ ≤ n - aᵢ` (`aᵢ + bᵢ ≤ n`). -/
@[ext]
structure ReticOffsetSeq (n k : ℕ) : Type where
  /-- Strictly increasing reticulation event indices `a₁ < … < aₖ`. -/
  a : Fin k → ℕ
  /-- Lineage offset parameters `b₁, …, bₖ` satisfying `1 ≤ bᵢ` and `aᵢ + bᵢ ≤ n`. -/
  b : Fin k → ℕ
  /-- Strict monotonicity `i < j → a i < a j` of event positions. -/
  strictMono_a : StrictMono a
  /-- Interval bounds `1 ≤ a i`, `1 ≤ b i`, and `a i + b i ≤ n` at each index `i`. -/
  bounds : ∀ i : Fin k, 1 ≤ a i ∧ 1 ≤ b i ∧ a i + b i ≤ n

namespace ReticOffsetSeq

/-- Every event index `r.a i` is at least `1`. -/
theorem one_le_a {n k : ℕ} (r : ReticOffsetSeq n k) (i : Fin k) : 1 ≤ r.a i :=
  (r.bounds i).1

/-- Every offset `r.b i` is at least `1`. -/
theorem one_le_b {n k : ℕ} (r : ReticOffsetSeq n k) (i : Fin k) : 1 ≤ r.b i :=
  (r.bounds i).2.1

/-- Upper bound `r.a i + r.b i ≤ n` for every `i : Fin k`. -/
theorem a_add_b_le {n k : ℕ} (r : ReticOffsetSeq n k) (i : Fin k) : r.a i + r.b i ≤ n :=
  (r.bounds i).2.2

/-- Upper bound `r.b i ≤ n - r.a i` matching `1 ≤ bᵢ ≤ ℓ - 1 - aᵢ` for `n = ℓ - 1`. -/
theorem b_le_sub_a {n k : ℕ} (r : ReticOffsetSeq n k) (i : Fin k) : r.b i ≤ n - r.a i := by
  have h := r.a_add_b_le i
  omega

/-- Every event index `r.a i` is strictly less than `n`. -/
@[simp]
theorem a_lt {n k : ℕ} (r : ReticOffsetSeq n k) (i : Fin k) : r.a i < n := by
  have h1 := r.one_le_b i
  have h2 := r.a_add_b_le i
  omega

/-- Equivalence `(aᵢ, bᵢ) ↦ (aᵢ, aᵢ + bᵢ)` between reticulation offset sequences
`ReticOffsetSeq n k` and rising transposition sequences `RisingTranspositionSeq n k`. -/
def equivRisingTranspositionSeq (n k : ℕ) :
    ReticOffsetSeq n k ≃ RisingTranspositionSeq n k where
  toFun r :=
    { fst := fun i ↦ ⟨r.a i, Finset.mem_Icc.2 ⟨r.one_le_a i, (r.a_lt i).le⟩⟩
      snd := fun i ↦ ⟨r.a i + r.b i, Finset.mem_Icc.2
        ⟨by have := r.one_le_a i; omega, r.a_add_b_le i⟩⟩
      strictMono_fst := fun _ _ hij ↦ r.strictMono_a hij
      fst_lt_snd := fun i ↦ by
        change r.a i < r.a i + r.b i
        have := r.one_le_b i
        omega }
  invFun s :=
    { a := fun i ↦ (s.fst i).val
      b := fun i ↦ (s.snd i).val - (s.fst i).val
      strictMono_a := fun _ _ hij ↦ s.strictMono_fst hij
      bounds := fun i ↦ by
        have h1 := s.one_le_fst_val i
        have hlt := s.fst_val_lt_snd_val i
        have h2 := s.snd_val_le i
        exact ⟨h1, by omega, by omega⟩ }
  left_inv r := by
    ext i
    · rfl
    · exact Nat.add_sub_cancel_left (r.a i) (r.b i)
  right_inv s := by
    ext i : 2
    · rfl
    · exact Subtype.ext (Nat.add_sub_of_le (s.fst_val_lt_snd_val i).le)

@[simp, grind =]
theorem coe_equivRisingTranspositionSeq_fst (n k : ℕ) (r : ReticOffsetSeq n k) (i : Fin k) :
    (((equivRisingTranspositionSeq n k r).fst i : Finset.Icc 1 n) : ℕ) = r.a i := rfl

@[simp, grind =]
theorem coe_equivRisingTranspositionSeq_snd (n k : ℕ) (r : ReticOffsetSeq n k) (i : Fin k) :
    (((equivRisingTranspositionSeq n k r).snd i : Finset.Icc 1 n) : ℕ) = r.a i + r.b i := rfl

@[simp, grind =]
theorem equivRisingTranspositionSeq_symm_a (n k : ℕ) (s : RisingTranspositionSeq n k) (i : Fin k) :
    ((equivRisingTranspositionSeq n k).symm s).a i = (s.fst i).val := rfl

@[simp, grind =]
theorem equivRisingTranspositionSeq_symm_b (n k : ℕ) (s : RisingTranspositionSeq n k) (i : Fin k) :
    ((equivRisingTranspositionSeq n k).symm s).b i = (s.snd i).val - (s.fst i).val := rfl

/-- Decidable equality on `ReticOffsetSeq n k`. -/
instance instDecidableEq (n k : ℕ) : DecidableEq (ReticOffsetSeq n k) :=
  (equivRisingTranspositionSeq n k).decidableEq

/-- Finiteness of `ReticOffsetSeq n k`. -/
instance instFintype (n k : ℕ) : Fintype (ReticOffsetSeq n k) :=
  Fintype.ofEquiv _ (equivRisingTranspositionSeq n k).symm

/-- Unique empty reticulation offset sequence of length `0`. -/
instance instUniqueZero (n : ℕ) : Unique (ReticOffsetSeq n 0) :=
  (equivRisingTranspositionSeq n 0).unique

/-- The permutation `(a₁, a₁ + b₁) · … · (aₖ, aₖ + bₖ) ∈ Equiv.Perm (Finset.Icc 1 n)` encoded by a
reticulation offset sequence `r`. -/
def toPerm {n k : ℕ} (r : ReticOffsetSeq n k) : Equiv.Perm (Finset.Icc 1 n) :=
  (equivRisingTranspositionSeq n k r).toPerm

/-- Defining formula for `ReticOffsetSeq.toPerm`. -/
theorem toPerm_def {n k : ℕ} (r : ReticOffsetSeq n k) :
    r.toPerm = (equivRisingTranspositionSeq n k r).toPerm := rfl

@[simp, grind =]
theorem orbitCount_toPerm {n k : ℕ} (r : ReticOffsetSeq n k) :
    TauCeti.orbitCount r.toPerm = n - k :=
  (equivRisingTranspositionSeq n k r).orbitCount_toPerm

/-- Explicit bijection between reticulation offset sequences `ReticOffsetSeq n k` and permutations
of `{1, …, n}` with `n - k` disjoint cycles (`k < n` or `n = k = 0`). -/
noncomputable def equivPermOrbitCount {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    ReticOffsetSeq n k ≃
      {σ : Equiv.Perm (Finset.Icc 1 n) // TauCeti.orbitCount σ = n - k} :=
  (equivRisingTranspositionSeq n k).trans (RisingTranspositionSeq.equivPermOrbitCount h)

@[simp, grind =]
theorem coe_equivPermOrbitCount_apply {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0))
    (r : ReticOffsetSeq n k) :
    ((equivPermOrbitCount h r :
      {σ : Equiv.Perm (Finset.Icc 1 n) // TauCeti.orbitCount σ = n - k}) :
        Equiv.Perm (Finset.Icc 1 n)) = r.toPerm := rfl

/-- Explicit `Fin n` counterpart of `ReticOffsetSeq.equivPermOrbitCount`. -/
noncomputable def equivPermFinOrbitCount {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    ReticOffsetSeq n k ≃ {σ : Equiv.Perm (Fin n) // TauCeti.orbitCount σ = n - k} :=
  (equivRisingTranspositionSeq n k).trans (RisingTranspositionSeq.equivPermFinOrbitCount h)

/-- Enumeration of reticulation offset sequences of length `k` on `{1, …, n}` by the unsigned
Stirling number of the first kind `n.stirlingFirst (n - k)`. -/
theorem card_eq_stirlingFirst {n k : ℕ} (h : k < n ∨ (n = 0 ∧ k = 0)) :
    Fintype.card (ReticOffsetSeq n k) = n.stirlingFirst (n - k) := by
  rw [Fintype.card_congr (equivRisingTranspositionSeq n k),
    RisingTranspositionSeq.card_eq_stirlingFirst h]

end ReticOffsetSeq

/-! ### Worked benchmark for `n = 5, k = 3` -/

/-- The 3-step reticulation offset sequence `(1, 3), (3, 2), (4, 1)` on `{1, …, 5}`
(`a = (1, 3, 4)`, `b = (3, 2, 1)`). -/
def ReticOffsetSeq.fig9ReticOffsetSeq : ReticOffsetSeq 5 3 where
  a := ![1, 3, 4]
  b := ![3, 2, 1]
  strictMono_a := by decide
  bounds := by decide

namespace RisingTranspositionSeq

/-- The rising transposition sequence `(1, 4), (3, 5), (4, 5)` on `{1, …, 5}` (`n = 5, k = 3`). -/
def fig9RisingSeq : RisingTranspositionSeq 5 3 where
  fst := ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  snd := ![⟨4, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩]
  strictMono_fst := by decide
  fst_lt_snd := by decide

/-- `ReticOffsetSeq.fig9ReticOffsetSeq` maps to `fig9RisingSeq` under `(aᵢ, bᵢ) ↦ (aᵢ, aᵢ + bᵢ)`.
-/
theorem equivRisingTranspositionSeq_fig9 :
    ReticOffsetSeq.equivRisingTranspositionSeq 5 3 ReticOffsetSeq.fig9ReticOffsetSeq =
      fig9RisingSeq := by
  decide

/-- Concrete evaluation for `n = 5, k = 3`: the rising transposition product
`(1, 4) · (3, 5) · (4, 5)` evaluates to `(1, 5, 3, 4)(2)` (`1 ↦ 5, 5 ↦ 3, 3 ↦ 4, 4 ↦ 1, 2 ↦ 2`),
has `2` disjoint cycles (`5 - 3 = 2`), maps `4 = σ⁻¹(1)` to the least moved point `1`, and belongs
to the `50`-element family `RisingTranspositionSeq 5 3` (`5.stirlingFirst 2 = 50`). -/
theorem fig9RisingSeq_toPerm_spec :
    fig9RisingSeq.toPerm ⟨1, by decide⟩ = ⟨5, by decide⟩ ∧
      fig9RisingSeq.toPerm ⟨5, by decide⟩ = ⟨3, by decide⟩ ∧
      fig9RisingSeq.toPerm ⟨3, by decide⟩ = ⟨4, by decide⟩ ∧
      fig9RisingSeq.toPerm ⟨4, by decide⟩ = ⟨1, by decide⟩ ∧
      fig9RisingSeq.toPerm ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧
      (fig9RisingSeq.toPerm)⁻¹ ⟨1, by decide⟩ = ⟨4, by decide⟩ ∧
      TauCeti.orbitCount fig9RisingSeq.toPerm = 2 ∧
      Fintype.card (RisingTranspositionSeq 5 3) = 50 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact fig9RisingSeq.orbitCount_toPerm
  · rw [card_eq_stirlingFirst (Or.inl (by decide))]
    decide

end RisingTranspositionSeq

end Papers.arxiv_2105_10137
