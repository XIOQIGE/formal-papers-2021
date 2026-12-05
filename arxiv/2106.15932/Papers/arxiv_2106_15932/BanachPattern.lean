module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Mardare, Prakash Panangaden, Gordon
   Plotkin, "Fixed-Points for Quantitative Equational Logics", arXiv:2106.15932,
   https://arxiv.org/abs/2106.15932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banach Patterns and Sub-Probabilistic Tuples

Formalization of Section 2 (`Notation` and `Banach patterns`, `main.tex:644-765`) of
Radu Mardare, Prakash Panangaden, and Gordon Plotkin,
*"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.SubProbTuple`: tuples `α ∈ [0, 1]^n` with `∑ i, α i ≤ 1` (`𝕌_n`).
* `Papers.arxiv_2106_15932.BanachPattern`: finite nonempty sets `θ ⊆ 𝕌_n` encoding weighted
  contraction bounds for `n`-ary operations on metric spaces.
* `Papers.arxiv_2106_15932.BanachPattern.eval`: the pattern bound
  `max_{α ∈ θ} ∑ i, α_i ε_i`.
* `Papers.arxiv_2106_15932.AdmitsBanachPattern` and
  `Papers.arxiv_2106_15932.IsNonexpansive`: metric nonexpansiveness and Banach pattern
  satisfaction for functions `A^n → B`.

## Main results

* `Papers.arxiv_2106_15932.isNonexpansive_iff_exists_banachPattern`: a function between
  metric spaces is nonexpansive iff it admits a Banach pattern (`main.tex:730-731`).
* `Papers.arxiv_2106_15932.BanachPattern.eval_comp`, `eval_contract`, `eval_operadicSubst`:
  evaluation identities for pattern composition, contraction, and operadic substitution.
* `Papers.arxiv_2106_15932.unscaled_splice_not_mem_subProbTuple`: counterexample showing
  that literal unscaled tuple splicing `α[β/i]` (`main.tex:656, 763`) does not preserve `𝕌`,
  whereas scaled operadic substitution `α[α_i β/i]` does.
-/

public section

namespace Papers.arxiv_2106_15932

/-! ### Index splicing and contraction helpers -/

/-- Index of `i` in `Fin n` after deleting a strictly larger coordinate `j : Fin (n + 1)`. -/
@[expose]
public def predOfLt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩

/-- `j.succAbove` maps `predOfLt hij` back to `i`. -/
@[simp]
public theorem succAbove_predOfLt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    j.succAbove (predOfLt hij) = i := by
  ext
  simp [Fin.succAbove, predOfLt, hij]

/-- Equivalence `Fin n ⊕ Fin m ≃ Fin (n + m)` inserting a block of size `m` at position `i`. -/
@[expose]
public def spliceEquiv {n : ℕ} (i : Fin (n + 1)) (m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) where
  toFun
    | Sum.inl r => if r.val < i.val then ⟨r.val, by omega⟩ else ⟨r.val + m, by omega⟩
    | Sum.inr l => ⟨i.val + l.val, by omega⟩
  invFun k :=
    if h1 : k.val < i.val then Sum.inl ⟨k.val, by omega⟩
    else if h2 : k.val < i.val + m then Sum.inr ⟨k.val - i.val, by omega⟩
    else Sum.inl ⟨k.val - m, by omega⟩
  left_inv x := by
    cases x with
    | inl r =>
      by_cases h : r.val < i.val
      · simp [h]
      · have h1 : ¬ r.val + m < i.val := by omega
        have h2 : ¬ r.val + m < i.val + m := by omega
        simp [h, h1, h2]
    | inr l =>
      have h1 : ¬ i.val + l.val < i.val := by omega
      have h2 : i.val + l.val < i.val + m := by omega
      simp [h1, h2]
  right_inv k := by
    by_cases h1 : k.val < i.val
    · simp [h1]
    · by_cases h2 : k.val < i.val + m
      · simp only [h1, ↓reduceDIte, h2]
        ext
        simp only
        omega
      · simp only [h1, ↓reduceDIte, h2]
        have h3 : ¬ k.val - m < i.val := by omega
        simp only [h3, ↓reduceIte]
        ext
        simp only
        omega

/-- Position of the `j`-th inserted argument inside `Fin (n + m)` after splicing at slot `i`. -/
@[expose]
public def spliceIdx {n m : ℕ} (i : Fin (n + 1)) (j : Fin m) : Fin (n + m) :=
  spliceEquiv i m (Sum.inr j)

@[simp]
public theorem spliceIdx_val {n m : ℕ} (i : Fin (n + 1)) (j : Fin m) :
    (spliceIdx i j).val = i.val + j.val := rfl

/-- Splice a vector `v : Fin m → α` into slot `i` of `u : Fin (n + 1) → α`, producing
`⟨u_0, …, u_{i-1}, v_0, …, v_{m-1}, u_{i+1}, …, u_n⟩`. -/
@[expose]
public def spliceVec {n m : ℕ} {α : Type*} (i : Fin (n + 1)) (u : Fin (n + 1) → α)
    (v : Fin m → α) : Fin (n + m) → α :=
  fun k ↦ Sum.elim (fun r ↦ u (i.succAbove r)) v ((spliceEquiv i m).symm k)

@[simp]
public theorem spliceVec_inl {n m : ℕ} {α : Type*} (i : Fin (n + 1)) (u : Fin (n + 1) → α)
    (v : Fin m → α) (r : Fin n) :
    spliceVec i u v (spliceEquiv i m (Sum.inl r)) = u (i.succAbove r) := by
  simp [spliceVec]

@[simp]
public theorem spliceVec_inr {n m : ℕ} {α : Type*} (i : Fin (n + 1)) (u : Fin (n + 1) → α)
    (v : Fin m → α) (l : Fin m) :
    spliceVec i u v (spliceEquiv i m (Sum.inr l)) = v l := by
  simp [spliceVec]

@[simp]
public theorem spliceVec_spliceIdx {n m : ℕ} {α : Type*} (i : Fin (n + 1)) (u : Fin (n + 1) → α)
    (v : Fin m → α) (l : Fin m) :
    spliceVec i u v (spliceIdx i l) = v l :=
  spliceVec_inr i u v l

/-- Sum of a spliced vector equals the sum of the remaining entries of `u` plus the sum of `v`. -/
public theorem sum_spliceVec {n m : ℕ} (i : Fin (n + 1)) (u : Fin (n + 1) → ℝ)
    (v : Fin m → ℝ) :
    ∑ k : Fin (n + m), spliceVec i u v k = (∑ r : Fin n, u (i.succAbove r)) + ∑ l : Fin m, v l := by
  rw [← (spliceEquiv i m).sum_comp]
  simp [Fintype.sum_sum_type]

/-- Contraction argument map: identifies coordinate `j` with coordinate `i` (`i < j`). -/
@[expose]
public def contractArg {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (hij : i < j)
    (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.insertNth j (v (predOfLt hij)) v

@[simp]
public theorem contractArg_self {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (hij : i < j)
    (v : Fin n → α) : contractArg hij v j = v (predOfLt hij) := by
  simp [contractArg]

@[simp]
public theorem contractArg_succAbove {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (hij : i < j)
    (v : Fin n → α) (k : Fin n) : contractArg hij v (j.succAbove k) = v k := by
  simp [contractArg]

@[simp]
public theorem contractArg_left {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (hij : i < j)
    (v : Fin n → α) : contractArg hij v i = v (predOfLt hij) := by
  have h := contractArg_succAbove hij v (predOfLt hij)
  rwa [succAbove_predOfLt hij] at h

/-! ### Sub-probabilistic tuples `𝕌_n` -/

/-- A sub-probabilistic `n`-tuple `α ∈ 𝕌_n`: nonnegative real entries summing to at most `1`
(`main.tex:659-662`). -/
@[ext]
public structure SubProbTuple (n : ℕ) where
  /-- The underlying `n`-tuple of nonnegative weights. -/
  val : Fin n → ℝ
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ val i
  /-- The sum of all weights is at most `1`. -/
  sum_le_one : ∑ i, val i ≤ 1

namespace SubProbTuple

/-- Each coordinate of a sub-probabilistic tuple is at most `1`. -/
public theorem le_one {n : ℕ} (α : SubProbTuple n) (i : Fin n) : α.val i ≤ 1 := by
  calc
    α.val i ≤ ∑ k, α.val k :=
      Finset.single_le_sum (fun k _ ↦ α.nonneg k) (Finset.mem_univ i)
    _ ≤ 1 := α.sum_le_one

/-- The all-zeros tuple in `𝕌_n`. -/
public def zero (n : ℕ) : SubProbTuple n where
  val := fun _ ↦ 0
  nonneg := fun _ ↦ le_rfl
  sum_le_one := by simp

@[simp]
public theorem zero_val (n : ℕ) (i : Fin n) : (zero n).val i = 0 := by rfl

/-- The `k`-th standard basis vector `e_k ∈ 𝕌_n`. -/
public def singleUnit {n : ℕ} (k : Fin n) : SubProbTuple n where
  val := fun i ↦ if i = k then 1 else 0
  nonneg := fun i ↦ by split_ifs <;> norm_num
  sum_le_one := by simp

@[simp]
public theorem singleUnit_val {n : ℕ} (k i : Fin n) :
    (singleUnit k).val i = if i = k then 1 else 0 := by rfl

/-- Scalar multiplication `r • α ∈ 𝕌_n` for `0 ≤ r ≤ 1` (`main.tex:666`). -/
public def smul {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (α : SubProbTuple n) :
    SubProbTuple n where
  val := fun i ↦ r * α.val i
  nonneg := fun i ↦ mul_nonneg hr0 (α.nonneg i)
  sum_le_one := by
    rw [← Finset.mul_sum]
    calc
      r * ∑ i, α.val i ≤ r * 1 := mul_le_mul_of_nonneg_left α.sum_le_one hr0
      _ = r := mul_one r
      _ ≤ 1 := hr1

@[simp]
public theorem smul_val {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (α : SubProbTuple n)
    (i : Fin n) : (smul r hr0 hr1 α).val i = r * α.val i := by rfl

/-- Subconvex combination `∑ j, λ_j α^j ∈ 𝕌_n` (`main.tex:667-668`). -/
public def subconvexSum {m n : ℕ} (lam : SubProbTuple m) (α : Fin m → SubProbTuple n) :
    SubProbTuple n where
  val := fun i ↦ ∑ j : Fin m, lam.val j * (α j).val i
  nonneg := fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (lam.nonneg j) ((α j).nonneg i)
  sum_le_one := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin m, ∑ i : Fin n, lam.val j * (α j).val i
          = ∑ j : Fin m, lam.val j * ∑ i : Fin n, (α j).val i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
      _ ≤ ∑ j : Fin m, lam.val j * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (α j).sum_le_one (lam.nonneg j)
      _ = ∑ j : Fin m, lam.val j := by simp
      _ ≤ 1 := lam.sum_le_one

@[simp]
public theorem subconvexSum_val {m n : ℕ} (lam : SubProbTuple m) (α : Fin m → SubProbTuple n)
    (i : Fin n) : (subconvexSum lam α).val i = ∑ j : Fin m, lam.val j * (α j).val i := by rfl

/-- Coordinate deletion `α \ i ∈ 𝕌_n` (`main.tex:652-653`). -/
public def remove {n : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1)) : SubProbTuple n where
  val := fun k ↦ α.val (i.succAbove k)
  nonneg := fun k ↦ α.nonneg (i.succAbove k)
  sum_le_one := by
    have h := Fin.sum_univ_succAbove α.val i
    linarith [α.sum_le_one, α.nonneg i]

@[simp]
public theorem remove_val {n : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1)) (k : Fin n) :
    (α.remove i).val k = α.val (i.succAbove k) := by rfl

/-- Coordinate contraction `α[i < j] = (α \ j)[α_i + α_j / i] ∈ 𝕌_n` (`main.tex:669`). -/
public def contract {n : ℕ} (α : SubProbTuple (n + 1)) {i j : Fin (n + 1)} (hij : i < j) :
    SubProbTuple n where
  val := fun k ↦ if k = predOfLt hij then α.val i + α.val j else α.val (j.succAbove k)
  nonneg := fun k ↦ by
    split_ifs
    · exact add_nonneg (α.nonneg i) (α.nonneg j)
    · exact α.nonneg _
  sum_le_one := by
    classical
    have hsum :
        (∑ k : Fin n,
          if k = predOfLt hij then α.val i + α.val j else α.val (j.succAbove k)) =
        ∑ m : Fin (n + 1), α.val m := by
      have h1 :
          (∑ k : Fin n,
            if k = predOfLt hij then α.val i + α.val j else α.val (j.succAbove k)) =
          (α.val i + α.val j) +
            ∑ k ∈ Finset.univ.erase (predOfLt hij), α.val (j.succAbove k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (predOfLt hij))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Finset.ne_of_mem_erase hk]
      have h2 :
          (∑ k : Fin n, α.val (j.succAbove k)) =
          α.val i + ∑ k ∈ Finset.univ.erase (predOfLt hij), α.val (j.succAbove k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (predOfLt hij)), succAbove_predOfLt hij]
      have h3 := Fin.sum_univ_succAbove α.val j
      linarith
    rw [hsum]
    exact α.sum_le_one

@[simp]
public theorem contract_val {n : ℕ} (α : SubProbTuple (n + 1)) {i j : Fin (n + 1)} (hij : i < j)
    (k : Fin n) :
    (α.contract hij).val k =
      if k = predOfLt hij then α.val i + α.val j else α.val (j.succAbove k) := by rfl

/-- Weighted inner product identity for coordinate contraction. -/
public theorem sum_contract_mul {n : ℕ} (α : SubProbTuple (n + 1)) {i j : Fin (n + 1)}
    (hij : i < j) (ε : Fin n → ℝ) :
    ∑ k : Fin n, (α.contract hij).val k * ε k =
      ∑ m : Fin (n + 1), α.val m * contractArg hij ε m := by
  classical
  have h1 :
      ∑ k : Fin n, (α.contract hij).val k * ε k =
      (α.val i + α.val j) * ε (predOfLt hij) +
        ∑ k ∈ Finset.univ.erase (predOfLt hij), α.val (j.succAbove k) * ε k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (predOfLt hij))]
    simp only [contract_val, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk]
  have h2 :
      ∑ k : Fin n, α.val (j.succAbove k) * ε k =
      α.val i * ε (predOfLt hij) +
        ∑ k ∈ Finset.univ.erase (predOfLt hij), α.val (j.succAbove k) * ε k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (predOfLt hij)), succAbove_predOfLt hij]
  have h3 := Fin.sum_univ_succAbove (fun m ↦ α.val m * contractArg hij ε m) j
  simp only [contractArg_self, contractArg_succAbove] at h3
  linarith

/-- Iteration operation `μ i. α = (1 / (1 - α_i)) (α \ i) ∈ 𝕌_n` when `α_i < 1`
(`main.tex:670`). -/
public noncomputable def iter {n : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (hi : α.val i < 1) : SubProbTuple n where
  val := fun k ↦ α.val (i.succAbove k) / (1 - α.val i)
  nonneg := fun k ↦ div_nonneg (α.nonneg _) (by linarith)
  sum_le_one := by
    rw [← Finset.sum_div, div_le_one (by linarith)]
    have h := Fin.sum_univ_succAbove α.val i
    linarith [α.sum_le_one]

@[simp]
public theorem iter_val {n : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1)) (hi : α.val i < 1)
    (k : Fin n) : (α.iter i hi).val k = α.val (i.succAbove k) / (1 - α.val i) := by rfl

/-- Scaled operadic substitution `α[α_i β / i] ∈ 𝕌_{n+m}`, the specialization of pattern
composition (`main.tex:748, 1012`) to substituting `β` into slot `i` of `α`. -/
public def operadicSubst {n m : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (β : SubProbTuple m) : SubProbTuple (n + m) where
  val := spliceVec i α.val (fun l ↦ α.val i * β.val l)
  nonneg := fun k ↦ by
    unfold spliceVec
    cases (spliceEquiv i m).symm k with
    | inl r => exact α.nonneg _
    | inr l => exact mul_nonneg (α.nonneg i) (β.nonneg l)
  sum_le_one := by
    rw [sum_spliceVec, ← Finset.mul_sum]
    have h := Fin.sum_univ_succAbove α.val i
    have hmul : α.val i * ∑ l : Fin m, β.val l ≤ α.val i * 1 :=
      mul_le_mul_of_nonneg_left β.sum_le_one (α.nonneg i)
    linarith [α.sum_le_one]

@[simp]
public theorem operadicSubst_inl {n m : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (β : SubProbTuple m) (r : Fin n) :
    (α.operadicSubst i β).val (spliceEquiv i m (Sum.inl r)) = α.val (i.succAbove r) := by
  simp [operadicSubst]

@[simp]
public theorem operadicSubst_inr {n m : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (β : SubProbTuple m) (l : Fin m) :
    (α.operadicSubst i β).val (spliceEquiv i m (Sum.inr l)) = α.val i * β.val l := by
  simp [operadicSubst]

@[simp]
public theorem operadicSubst_spliceIdx {n m : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (β : SubProbTuple m) (l : Fin m) :
    (α.operadicSubst i β).val (spliceIdx i l) = α.val i * β.val l :=
  operadicSubst_inr α i β l

/-- Weighted inner product identity for operadic substitution. -/
public theorem sum_operadicSubst_mul {n m : ℕ} (α : SubProbTuple (n + 1)) (i : Fin (n + 1))
    (β : SubProbTuple m) (ε : Fin (n + m) → ℝ) :
    ∑ k : Fin (n + m), (α.operadicSubst i β).val k * ε k =
      (∑ r : Fin n, α.val (i.succAbove r) * ε (spliceEquiv i m (Sum.inl r))) +
        α.val i * ∑ l : Fin m, β.val l * ε (spliceEquiv i m (Sum.inr l)) := by
  rw [← (spliceEquiv i m).sum_comp]
  simp only [Fintype.sum_sum_type, operadicSubst_inl, operadicSubst_inr, mul_assoc,
    ← Finset.mul_sum]

end SubProbTuple

/-- Counterexample showing that literal unscaled tuple splicing `α[β/i]` (`main.tex:656, 763`)
need not remain in `𝕌_{n+m-1}`: splicing `⟨1/2, 1/2⟩ ∈ 𝕌_2` into slot `0` of `⟨1/2, 1/2⟩ ∈ 𝕌_2`
yields `⟨1/2, 1/2, 1/2⟩` whose sum is `3/2 > 1`. -/
public theorem unscaled_splice_not_mem_subProbTuple :
    ∃ (α β : SubProbTuple 2) (i : Fin 2),
      1 < ∑ k : Fin 3, spliceVec i α.val β.val k := by
  let half : SubProbTuple 2 :=
    ⟨fun _ ↦ (1 : ℝ) / 2, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨half, half, 0, ?_⟩
  change 1 < ∑ k : Fin (1 + 2), spliceVec (0 : Fin 2) half.val half.val k
  rw [sum_spliceVec]
  norm_num [half, Fin.sum_univ_two]

/-! ### Banach patterns -/

/-- A Banach pattern of arity `n`: a finite nonempty subset `θ ⊆ 𝕌_n` (`main.tex:685-692`). -/
@[ext]
public structure BanachPattern (n : ℕ) where
  /-- The finite nonempty set of sub-probabilistic weight tuples. -/
  tuples : Set (SubProbTuple n)
  /-- Finiteness of the pattern. -/
  finite : tuples.Finite
  /-- Nonemptiness of the pattern (needed so the maximum is well-defined). -/
  nonempty : tuples.Nonempty

namespace BanachPattern

/-- The quantitative contraction bound `max_{α ∈ θ} ∑ i, α_i ε_i` evaluated on `ε : Fin n → ℝ`. -/
public noncomputable def eval {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) : ℝ :=
  sSup ((fun α : SubProbTuple n ↦ ∑ i, α.val i * ε i) '' θ.tuples)

private theorem bddAbove_evalImage {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) :
    BddAbove ((fun α : SubProbTuple n ↦ ∑ i, α.val i * ε i) '' θ.tuples) :=
  (θ.finite.image _).bddAbove

private theorem nonempty_evalImage {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) :
    ((fun α : SubProbTuple n ↦ ∑ i, α.val i * ε i) '' θ.tuples).Nonempty :=
  θ.nonempty.image _

/-- Every tuple `α ∈ θ` provides a lower bound on `θ.eval ε`. -/
public theorem le_eval {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) {α : SubProbTuple n}
    (hα : α ∈ θ.tuples) : ∑ i, α.val i * ε i ≤ θ.eval ε :=
  le_csSup (bddAbove_evalImage θ ε) ⟨α, hα, rfl⟩

/-- `θ.eval ε ≤ c` iff every tuple `α ∈ θ` satisfies `∑ i, α_i ε_i ≤ c`. -/
public theorem eval_le_iff {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) (c : ℝ) :
    θ.eval ε ≤ c ↔ ∀ α ∈ θ.tuples, ∑ i, α.val i * ε i ≤ c := by
  constructor
  · intro h α hα
    exact le_trans (le_eval θ ε hα) h
  · intro h
    exact csSup_le (nonempty_evalImage θ ε) (by rintro _ ⟨α, hα, rfl⟩; exact h α hα)

/-- The maximum in `θ.eval ε` is attained by some tuple `α ∈ θ`. -/
public theorem exists_eval_eq {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ) :
    ∃ α ∈ θ.tuples, θ.eval ε = ∑ i, α.val i * ε i := by
  classical
  have hne : θ.finite.toFinset.Nonempty := by
    rcases θ.nonempty with ⟨α, hα⟩
    exact ⟨α, (θ.finite.mem_toFinset).2 hα⟩
  rcases θ.finite.toFinset.exists_max_image (fun α : SubProbTuple n ↦ ∑ i, α.val i * ε i) hne
    with ⟨α, hαf, hmax⟩
  have hα : α ∈ θ.tuples := (θ.finite.mem_toFinset).1 hαf
  refine ⟨α, hα, le_antisymm ?_ (le_eval θ ε hα)⟩
  rw [eval_le_iff]
  intro β hβ
  exact hmax β ((θ.finite.mem_toFinset).2 hβ)

/-- `θ.eval ε` is nonnegative whenever all `ε_i ≥ 0`. -/
public theorem eval_nonneg {n : ℕ} (θ : BanachPattern n) {ε : Fin n → ℝ}
    (hε : ∀ i, 0 ≤ ε i) : 0 ≤ θ.eval ε := by
  rcases θ.nonempty with ⟨α, hα⟩
  calc
    0 ≤ ∑ i, α.val i * ε i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (α.nonneg i) (hε i)
    _ ≤ θ.eval ε := le_eval θ ε hα

/-- Monotonicity of `θ.eval` in `ε`. -/
@[gcongr]
public theorem eval_mono {n : ℕ} (θ : BanachPattern n) {ε₁ ε₂ : Fin n → ℝ}
    (h : ∀ i, ε₁ i ≤ ε₂ i) : θ.eval ε₁ ≤ θ.eval ε₂ := by
  rw [eval_le_iff]
  intro α hα
  calc
    ∑ i, α.val i * ε₁ i ≤ ∑ i, α.val i * ε₂ i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (α.nonneg i)
    _ ≤ θ.eval ε₂ := le_eval θ ε₂ hα

/-- `θ.eval` is bounded above by any uniform upper bound `M ≥ 0` on `ε`. -/
public theorem eval_le_of_forall_le {n : ℕ} (θ : BanachPattern n) {ε : Fin n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hε : ∀ i, ε i ≤ M) : θ.eval ε ≤ M := by
  rw [eval_le_iff]
  intro α _
  calc
    ∑ i, α.val i * ε i ≤ ∑ i, α.val i * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hε i) (α.nonneg i)
    _ = (∑ i, α.val i) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right α.sum_le_one hM
    _ = M := one_mul M

/-- `θ.eval` at `0` is `0`. -/
@[simp]
public theorem eval_zero {n : ℕ} (θ : BanachPattern n) : θ.eval (fun _ ↦ 0) = 0 := by
  rcases exists_eval_eq θ (fun _ ↦ 0) with ⟨α, _, h⟩
  simp [h]

/-- `θ.eval` on a constant nonnegative vector `c` is bounded by `c`. -/
public theorem eval_const_le {n : ℕ} (θ : BanachPattern n) {c : ℝ} (hc : 0 ≤ c) :
    θ.eval (fun _ ↦ c) ≤ c :=
  eval_le_of_forall_le θ hc (fun _ ↦ le_rfl)

/-- Maximum coefficient `a = max { α_i | α ∈ θ }` in coordinate `i`. -/
public noncomputable def coeffMax {n : ℕ} (θ : BanachPattern n) (i : Fin n) : ℝ :=
  sSup ((fun α : SubProbTuple n ↦ α.val i) '' θ.tuples)

/-- `coeffMax θ i` equals `θ.eval` on the `i`-th basis vector. -/
public theorem coeffMax_eq_eval_single {n : ℕ} (θ : BanachPattern n) (i : Fin n) :
    θ.coeffMax i = θ.eval (fun k ↦ if k = i then 1 else 0) := by
  unfold coeffMax eval
  congr 1
  ext x
  simp

/-- Every tuple `α ∈ θ` satisfies `α_i ≤ θ.coeffMax i`. -/
public theorem le_coeffMax {n : ℕ} (θ : BanachPattern n) (i : Fin n) {α : SubProbTuple n}
    (hα : α ∈ θ.tuples) : α.val i ≤ θ.coeffMax i :=
  le_csSup (θ.finite.image _).bddAbove ⟨α, hα, rfl⟩

/-- `θ.coeffMax i ≤ c` iff every `α ∈ θ` has `α_i ≤ c`. -/
public theorem coeffMax_le_iff {n : ℕ} (θ : BanachPattern n) (i : Fin n) (c : ℝ) :
    θ.coeffMax i ≤ c ↔ ∀ α ∈ θ.tuples, α.val i ≤ c := by
  constructor
  · intro h α hα
    exact le_trans (le_coeffMax θ i hα) h
  · intro h
    exact csSup_le (θ.nonempty.image _) (by rintro _ ⟨α, hα, rfl⟩; exact h α hα)

/-- The maximum coefficient `θ.coeffMax i` is attained by some `α ∈ θ`. -/
public theorem exists_coeffMax_eq {n : ℕ} (θ : BanachPattern n) (i : Fin n) :
    ∃ α ∈ θ.tuples, θ.coeffMax i = α.val i := by
  classical
  have hne : θ.finite.toFinset.Nonempty := by
    rcases θ.nonempty with ⟨α, hα⟩
    exact ⟨α, (θ.finite.mem_toFinset).2 hα⟩
  rcases θ.finite.toFinset.exists_max_image (fun α : SubProbTuple n ↦ α.val i) hne
    with ⟨α, hαf, hmax⟩
  have hα : α ∈ θ.tuples := (θ.finite.mem_toFinset).1 hαf
  refine ⟨α, hα, le_antisymm ?_ (le_coeffMax θ i hα)⟩
  rw [coeffMax_le_iff]
  intro β hβ
  exact hmax β ((θ.finite.mem_toFinset).2 hβ)

/-- `0 ≤ θ.coeffMax i`. -/
public theorem coeffMax_nonneg {n : ℕ} (θ : BanachPattern n) (i : Fin n) :
    0 ≤ θ.coeffMax i := by
  rcases θ.nonempty with ⟨α, hα⟩
  exact le_trans (α.nonneg i) (le_coeffMax θ i hα)

/-- `θ.coeffMax i ≤ 1`. -/
public theorem coeffMax_le_one {n : ℕ} (θ : BanachPattern n) (i : Fin n) :
    θ.coeffMax i ≤ 1 :=
  (coeffMax_le_iff θ i 1).2 fun α _ ↦ α.le_one i

/-- `θ.eval` on a single nonzero entry `ε` at coordinate `i` equals `θ.coeffMax i * ε`. -/
public theorem eval_update_zero {n : ℕ} (θ : BanachPattern n) (i : Fin n) {ε : ℝ}
    (hε : 0 ≤ ε) :
    θ.eval (fun k ↦ if k = i then ε else 0) = θ.coeffMax i * ε := by
  apply le_antisymm
  · rw [eval_le_iff]
    intro α hα
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (le_coeffMax θ i hα) hε
  · rcases exists_coeffMax_eq θ i with ⟨α, hα, hEq⟩
    rw [hEq]
    have hle := le_eval θ (fun k ↦ if k = i then ε else 0) hα
    simpa [mul_ite] using hle

/-- A Banach pattern `θ` is `i`-contractive (`θ ▷ i`) iff `α_i < 1` for all `α ∈ θ`
(`main.tex:754-756`). -/
@[expose]
public def IsContractive {n : ℕ} (θ : BanachPattern n) (i : Fin n) : Prop :=
  ∀ α ∈ θ.tuples, α.val i < 1

/-- `θ` is `i`-contractive iff `θ.coeffMax i < 1`. -/
public theorem isContractive_iff_coeffMax_lt_one {n : ℕ} (θ : BanachPattern n) (i : Fin n) :
    θ.IsContractive i ↔ θ.coeffMax i < 1 := by
  constructor
  · intro h
    rcases exists_coeffMax_eq θ i with ⟨α, hα, hEq⟩
    rw [hEq]
    exact h α hα
  · intro h α hα
    exact lt_of_le_of_lt (le_coeffMax θ i hα) h

/-- Singleton Banach pattern `{α}`. -/
public def singleton {n : ℕ} (α : SubProbTuple n) : BanachPattern n where
  tuples := {α}
  finite := Set.finite_singleton α
  nonempty := Set.singleton_nonempty α

@[simp]
public theorem eval_singleton {n : ℕ} (α : SubProbTuple n) (ε : Fin n → ℝ) :
    (singleton α).eval ε = ∑ i, α.val i * ε i := by
  simp [eval, singleton]

@[simp]
public theorem coeffMax_singleton {n : ℕ} (α : SubProbTuple n) (i : Fin n) :
    (singleton α).coeffMax i = α.val i := by
  simp [coeffMax, singleton]

/-- Standard projection pattern `{e_k}` for the `k`-th variable in arity `n`. -/
public def singleUnit {n : ℕ} (k : Fin n) : BanachPattern n :=
  singleton (SubProbTuple.singleUnit k)

@[simp]
public theorem eval_singleUnit {n : ℕ} (k : Fin n) (ε : Fin n → ℝ) :
    (singleUnit k).eval ε = ε k := by
  simp [singleUnit]

/-- Canonical pattern for a `0`-ary constant symbol (`main.tex:1003`). -/
public def constPattern : BanachPattern 0 :=
  singleton (SubProbTuple.zero 0)

@[simp]
public theorem eval_constPattern (ε : Fin 0 → ℝ) : constPattern.eval ε = 0 := by
  simp [constPattern]

/-- Canonical nonexpansiveness pattern `{e_0, …, e_{n-1}}` (or `constPattern` for `n = 0`)
(`main.tex:730`). -/
public def nonexpPattern : (n : ℕ) → BanachPattern n
  | 0 => constPattern
  | n + 1 =>
    { tuples := Set.range (SubProbTuple.singleUnit (n := n + 1))
      finite := Set.finite_range _
      nonempty := ⟨SubProbTuple.singleUnit 0, 0, rfl⟩ }

/-- `nonexpPattern n` evaluates to `max_i ε_i` for `n > 0` (and `0` for `n = 0`). -/
public theorem eval_nonexpPattern_le_iff {n : ℕ} (ε : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (nonexpPattern n).eval ε ≤ c ↔ ∀ i : Fin n, ε i ≤ c := by
  cases n with
  | zero =>
    simp [nonexpPattern, hc]
  | succ n =>
    rw [eval_le_iff]
    constructor
    · intro h i
      have hi := h (SubProbTuple.singleUnit i) ⟨i, rfl⟩
      simpa using hi
    · rintro h _ ⟨i, rfl⟩
      simpa using h i

/-- Scalar multiplication `λ θ` for `0 ≤ λ ≤ 1` (`main.tex:741-742`). -/
public def smul {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : BanachPattern n) :
    BanachPattern n where
  tuples := SubProbTuple.smul r hr0 hr1 '' θ.tuples
  finite := θ.finite.image _
  nonempty := θ.nonempty.image _

/-- Subconvex sum `∑ j, λ_j θ^j` of patterns (`main.tex:743-745`). -/
public def subconvexSum {m n : ℕ} (lam : SubProbTuple m) (θ : Fin m → BanachPattern n) :
    BanachPattern n where
  tuples := SubProbTuple.subconvexSum lam '' Set.univ.pi (fun j ↦ (θ j).tuples)
  finite := (Set.Finite.pi fun j ↦ (θ j).finite).image _
  nonempty := by
    choose f hf using fun j ↦ (θ j).nonempty
    exact ⟨SubProbTuple.subconvexSum lam f, f, fun j _ ↦ hf j, rfl⟩

/-- Coordinate deletion `θ \ i` (`main.tex:761-762`). -/
public def remove {n : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1)) : BanachPattern n where
  tuples := (fun α ↦ α.remove i) '' θ.tuples
  finite := θ.finite.image _
  nonempty := θ.nonempty.image _

/-- Coordinate contraction `θ[i < j]` (`main.tex:746`). -/
public def contract {n : ℕ} (θ : BanachPattern (n + 1)) {i j : Fin (n + 1)} (hij : i < j) :
    BanachPattern n where
  tuples := (fun α ↦ α.contract hij) '' θ.tuples
  finite := θ.finite.image _
  nonempty := θ.nonempty.image _

/-- Evaluation law for contraction: `θ[i < j].eval ε = θ.eval (contractArg hij ε)`. -/
public theorem eval_contract {n : ℕ} (θ : BanachPattern (n + 1)) {i j : Fin (n + 1)} (hij : i < j)
    (ε : Fin n → ℝ) :
    (θ.contract hij).eval ε = θ.eval (contractArg hij ε) := by
  apply le_antisymm
  · rw [eval_le_iff]
    rintro _ ⟨α, hα, rfl⟩
    rw [SubProbTuple.sum_contract_mul]
    exact le_eval θ (contractArg hij ε) hα
  · rw [eval_le_iff]
    intro α hα
    rw [← SubProbTuple.sum_contract_mul α hij ε]
    exact le_eval (θ.contract hij) ε ⟨α, hα, rfl⟩

/-- Pattern composition `θ ∘ ⟨ζ_1, …, ζ_n⟩` (`main.tex:747-750`). -/
public def comp {m n : ℕ} (θ : BanachPattern m) (ζ : Fin m → BanachPattern n) :
    BanachPattern n where
  tuples :=
    (fun p : SubProbTuple m × (Fin m → SubProbTuple n) ↦ SubProbTuple.subconvexSum p.1 p.2) ''
      (θ.tuples ×ˢ Set.univ.pi (fun j ↦ (ζ j).tuples))
  finite := (θ.finite.prod (Set.Finite.pi fun j ↦ (ζ j).finite)).image _
  nonempty := by
    rcases θ.nonempty with ⟨α, hα⟩
    choose β hβ using fun j ↦ (ζ j).nonempty
    exact ⟨SubProbTuple.subconvexSum α β, ⟨α, β⟩, ⟨hα, fun j _ ↦ hβ j⟩, rfl⟩

/-- Evaluation law for pattern composition:
`(θ ∘ ζ).eval ε = θ.eval (fun j ↦ (ζ j).eval ε)` (`main.tex:1012, 1051`). -/
public theorem eval_comp {m n : ℕ} (θ : BanachPattern m) (ζ : Fin m → BanachPattern n)
    (ε : Fin n → ℝ) :
    (θ.comp ζ).eval ε = θ.eval (fun j ↦ (ζ j).eval ε) := by
  apply le_antisymm
  · rw [eval_le_iff]
    rintro _ ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    have hsum :
        ∑ i : Fin n, (SubProbTuple.subconvexSum α β).val i * ε i =
        ∑ j : Fin m, α.val j * ∑ i : Fin n, (β j).val i * ε i := by
      simp only [SubProbTuple.subconvexSum_val, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    calc
      ∑ j : Fin m, α.val j * ∑ i : Fin n, (β j).val i * ε i
          ≤ ∑ j : Fin m, α.val j * (ζ j).eval ε := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (le_eval (ζ j) ε (hβ j (Set.mem_univ j))) (α.nonneg j)
      _ ≤ θ.eval (fun j ↦ (ζ j).eval ε) := le_eval θ _ hα
  · rw [eval_le_iff]
    intro α hα
    choose β hβ hEq using fun j ↦ exists_eval_eq (ζ j) ε
    have hmem : SubProbTuple.subconvexSum α β ∈ (θ.comp ζ).tuples :=
      ⟨⟨α, β⟩, ⟨hα, fun j _ ↦ hβ j⟩, rfl⟩
    have hsum :
        ∑ j : Fin m, α.val j * (ζ j).eval ε =
        ∑ i : Fin n, (SubProbTuple.subconvexSum α β).val i * ε i := by
      simp only [SubProbTuple.subconvexSum_val, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hEq j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    exact le_eval (θ.comp ζ) ε hmem

/-- Fixed-point pattern `μ i. θ` for an `i`-contractive pattern `θ ▷ i` (`main.tex:751-753`). -/
public noncomputable def mu {n : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1))
    (hc : θ.IsContractive i) : BanachPattern n where
  tuples := { β | ∃ (α : SubProbTuple (n + 1)) (hα : α ∈ θ.tuples), β = α.iter i (hc α hα) }
  finite := by
    classical
    refine (θ.finite.image
      (fun α ↦ if h : α.val i < 1 then α.iter i h else SubProbTuple.zero n)).subset ?_
    rintro β ⟨α, hα, rfl⟩
    exact ⟨α, hα, by simp [hc α hα]⟩
  nonempty := by
    rcases θ.nonempty with ⟨α, hα⟩
    exact ⟨α.iter i (hc α hα), α, hα, rfl⟩

/-- Membership characterization for `θ.mu i hc`. -/
public theorem mem_mu_iff {n : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1))
    (hc : θ.IsContractive i) (β : SubProbTuple n) :
    β ∈ (θ.mu i hc).tuples ↔
      ∃ (α : SubProbTuple (n + 1)) (hα : α ∈ θ.tuples), β = α.iter i (hc α hα) := by
  rfl

/-- If `α_i + α_j < 1` for all `α ∈ θ` (`i < j`), then `θ` is `i`-contractive. -/
public theorem isContractive_left_of_add_lt_one {n : ℕ} (θ : BanachPattern (n + 1))
    {i j : Fin (n + 1)} (h : ∀ α ∈ θ.tuples, α.val i + α.val j < 1) :
    θ.IsContractive i :=
  fun α hα ↦ lt_of_le_of_lt (le_add_of_nonneg_right (α.nonneg j)) (h α hα)

/-- If `α_i + α_j < 1` for all `α ∈ θ` (`i < j`), then `θ[i < j]` is `predOfLt hij`-contractive. -/
public theorem isContractive_contract_of_add_lt_one {n : ℕ} (θ : BanachPattern (n + 1))
    {i j : Fin (n + 1)} (hij : i < j)
    (h : ∀ α ∈ θ.tuples, α.val i + α.val j < 1) :
    (θ.contract hij).IsContractive (predOfLt hij) := by
  rintro _ ⟨α, hα, rfl⟩
  simpa using h α hα

/-- Index of `j` in `Fin n` after deleting a strictly smaller coordinate `i < j`. -/
@[expose]
public def predOfGt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) : Fin n :=
  ⟨j.val - 1, by omega⟩

@[simp]
public theorem succAbove_predOfGt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    i.succAbove (predOfGt hij) = j := by
  ext
  have hlt : ¬ j.val - 1 < i.val := by omega
  simp only [Fin.succAbove, predOfGt, Fin.lt_def, Fin.castSucc_mk, hlt, ↓reduceIte, Fin.succ_mk]
  omega

/-- If `α_i + α_j < 1` for all `α ∈ θ` (`i < j`), then `μ i. θ` is contractive in the surviving
slot `predOfGt hij` corresponding to `j` (`main.tex:1389-1392`). -/
public theorem isContractive_mu_of_add_lt_one {n : ℕ} (θ : BanachPattern (n + 1))
    {i j : Fin (n + 1)} (hij : i < j)
    (h : ∀ α ∈ θ.tuples, α.val i + α.val j < 1) :
    (θ.mu i (isContractive_left_of_add_lt_one θ h)).IsContractive (predOfGt hij) := by
  rintro _ ⟨α, hα, rfl⟩
  simp only [SubProbTuple.iter_val, succAbove_predOfGt hij]
  have h1 : 0 < 1 - α.val i := by linarith [isContractive_left_of_add_lt_one θ h α hα]
  rw [div_lt_one h1]
  linarith [h α hα]

/-- Scaled operadic pattern substitution `θ[ζ / i]_op = { α[α_i β / i] | α ∈ θ, β ∈ ζ }`. -/
public def operadicSubst {n m : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1))
    (ζ : BanachPattern m) : BanachPattern (n + m) where
  tuples := (fun p : SubProbTuple (n + 1) × SubProbTuple m ↦ p.1.operadicSubst i p.2) ''
    (θ.tuples ×ˢ ζ.tuples)
  finite := (θ.finite.prod ζ.finite).image _
  nonempty := (θ.nonempty.prod ζ.nonempty).image _

/-- The `(i + j)`-th maximum coefficient of `θ[ζ / i]_op` equals `θ.coeffMax i * ζ.coeffMax j`. -/
public theorem coeffMax_operadicSubst {n m : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1))
    (ζ : BanachPattern m) (j : Fin m) :
    (θ.operadicSubst i ζ).coeffMax (spliceIdx i j) = θ.coeffMax i * ζ.coeffMax j := by
  apply le_antisymm
  · rw [coeffMax_le_iff]
    rintro _ ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    simp only [SubProbTuple.operadicSubst_spliceIdx]
    exact mul_le_mul (le_coeffMax θ i hα) (le_coeffMax ζ j hβ) (β.nonneg j) (coeffMax_nonneg θ i)
  · rcases exists_coeffMax_eq θ i with ⟨α, hα, hαEq⟩
    rcases exists_coeffMax_eq ζ j with ⟨β, hβ, hβEq⟩
    rw [hαEq, hβEq]
    have hmem : α.operadicSubst i β ∈ (θ.operadicSubst i ζ).tuples := ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    simpa using le_coeffMax (θ.operadicSubst i ζ) (spliceIdx i j) hmem

/-- `θ[ζ / i]_op` is `(i + j)`-contractive iff `θ.coeffMax i * ζ.coeffMax j < 1`. -/
public theorem isContractive_operadicSubst_iff {n m : ℕ} (θ : BanachPattern (n + 1))
    (i : Fin (n + 1)) (ζ : BanachPattern m) (j : Fin m) :
    (θ.operadicSubst i ζ).IsContractive (spliceIdx i j) ↔
      θ.coeffMax i * ζ.coeffMax j < 1 := by
  rw [isContractive_iff_coeffMax_lt_one, coeffMax_operadicSubst]

/-- Evaluation of operadic substitution agrees with pattern composition on projections and `ζ`. -/
public theorem eval_operadicSubst {n m : ℕ} (θ : BanachPattern (n + 1)) (i : Fin (n + 1))
    (ζ : BanachPattern m) (ε : Fin (n + m) → ℝ) :
    (θ.operadicSubst i ζ).eval ε =
      θ.eval (Fin.insertNth (α := fun _ ↦ ℝ) i (ζ.eval (fun l ↦ ε (spliceIdx i l)))
        (fun r ↦ ε (spliceEquiv i m (Sum.inl r)))) := by
  let w : Fin (n + 1) → ℝ :=
    Fin.insertNth (α := fun _ ↦ ℝ) i (ζ.eval (fun l ↦ ε (spliceIdx i l)))
      (fun r ↦ ε (spliceEquiv i m (Sum.inl r)))
  change (θ.operadicSubst i ζ).eval ε = θ.eval w
  apply le_antisymm
  · rw [eval_le_iff]
    rintro _ ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    rw [SubProbTuple.sum_operadicSubst_mul]
    have hle :
        (∑ r : Fin n, α.val (i.succAbove r) * ε (spliceEquiv i m (Sum.inl r))) +
          α.val i * ∑ l : Fin m, β.val l * ε (spliceEquiv i m (Sum.inr l)) ≤
        (∑ r : Fin n, α.val (i.succAbove r) * ε (spliceEquiv i m (Sum.inl r))) +
          α.val i * ζ.eval (fun l ↦ ε (spliceIdx i l)) := by
      gcongr
      · exact α.nonneg i
      · exact le_eval ζ (fun l ↦ ε (spliceIdx i l)) hβ
    have hsum := Fin.sum_univ_succAbove (fun k ↦ α.val k * w k) i
    simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum
    have hmain := le_eval θ w hα
    linarith
  · rw [eval_le_iff]
    intro α hα
    rcases exists_eval_eq ζ (fun l ↦ ε (spliceIdx i l)) with ⟨β, hβ, hβEq⟩
    have hmem : α.operadicSubst i β ∈ (θ.operadicSubst i ζ).tuples := ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    have hle := le_eval (θ.operadicSubst i ζ) ε hmem
    rw [SubProbTuple.sum_operadicSubst_mul] at hle
    have hsum : ∑ k : Fin (n + 1), α.val k * w k =
        α.val i * ∑ l : Fin m, β.val l * ε (spliceEquiv i m (Sum.inr l)) +
          ∑ r : Fin n, α.val (i.succAbove r) * ε (spliceEquiv i m (Sum.inl r)) := by
      rw [Fin.sum_univ_succAbove (fun k ↦ α.val k * w k) i]
      simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hβEq]
      simp only [spliceIdx]
    linarith

end BanachPattern

/-! ### Nonexpansive functions and Banach pattern satisfaction -/

/-- A function `f : (Fin n → A) → B` between pseudometric spaces is nonexpansive if
`dist (f a) (f b) ≤ max_i dist (a i) (b i)` (equivalently `dist (f a) (f b) ≤ ε` whenever
`∀ i, dist (a i) (b i) ≤ ε` for `ε ≥ 0`, `main.tex:682-684`). -/
@[expose]
public def IsNonexpansive {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] {n : ℕ}
    (f : (Fin n → A) → B) : Prop :=
  ∀ (a b : Fin n → A) (ε : ℝ), 0 ≤ ε → (∀ i, dist (a i) (b i) ≤ ε) → dist (f a) (f b) ≤ ε

/-- A function `f : (Fin n → A) → B` admits Banach pattern `θ` (`f : n : θ`) if for all
`a, b ∈ A^n`, `dist (f a) (f b) ≤ max_{α ∈ θ} ∑ i, α_i dist (a_i, b_i)` (`main.tex:685-692`). -/
@[expose]
public def AdmitsBanachPattern {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] {n : ℕ}
    (f : (Fin n → A) → B) (θ : BanachPattern n) : Prop :=
  ∀ a b : Fin n → A, dist (f a) (f b) ≤ θ.eval (fun i ↦ dist (a i) (b i))

/-- Every function admitting a Banach pattern is nonexpansive (`main.tex:730-731`). -/
public theorem AdmitsBanachPattern.isNonexpansive {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {n : ℕ} {f : (Fin n → A) → B} {θ : BanachPattern n}
    (h : AdmitsBanachPattern f θ) : IsNonexpansive f := by
  intro a b ε hε hab
  exact le_trans (h a b) (θ.eval_le_of_forall_le hε hab)

/-- A function between pseudometric spaces is nonexpansive iff it admits a Banach pattern
(`main.tex:730-731`). -/
public theorem isNonexpansive_iff_exists_banachPattern {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {n : ℕ} (f : (Fin n → A) → B) :
    IsNonexpansive f ↔ ∃ θ : BanachPattern n, AdmitsBanachPattern f θ := by
  constructor
  · intro hf
    refine ⟨BanachPattern.nonexpPattern n, fun a b ↦ ?_⟩
    have hnonneg : 0 ≤ (BanachPattern.nonexpPattern n).eval (fun i ↦ dist (a i) (b i)) :=
      (BanachPattern.nonexpPattern n).eval_nonneg (fun _ ↦ dist_nonneg)
    have hle : ∀ i : Fin n, dist (a i) (b i) ≤
        (BanachPattern.nonexpPattern n).eval (fun j ↦ dist (a j) (b j)) :=
      (BanachPattern.eval_nonexpPattern_le_iff _ hnonneg).1 le_rfl
    exact hf a b _ hnonneg hle
  · rintro ⟨_, hθ⟩
    exact hθ.isNonexpansive

/-- Composition of functions admitting Banach patterns admits the composed pattern. -/
public theorem AdmitsBanachPattern.comp {A B C : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace C] {m n : ℕ}
    {f : (Fin m → B) → C} {g : Fin m → (Fin n → A) → B}
    {θ : BanachPattern m} {ζ : Fin m → BanachPattern n}
    (hf : AdmitsBanachPattern f θ) (hg : ∀ j, AdmitsBanachPattern (g j) (ζ j)) :
    AdmitsBanachPattern (fun a ↦ f (fun j ↦ g j a)) (θ.comp ζ) := by
  intro a b
  rw [BanachPattern.eval_comp]
  exact le_trans (hf _ _) (θ.eval_mono fun j ↦ hg j a b)

/-- Contraction of a function admitting Banach pattern `θ` admits `θ[i < j]`. -/
public theorem AdmitsBanachPattern.contract {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {n : ℕ} {f : (Fin (n + 1) → A) → B} {θ : BanachPattern (n + 1)}
    (hf : AdmitsBanachPattern f θ) {i j : Fin (n + 1)} (hij : i < j) :
    AdmitsBanachPattern (fun a ↦ f (contractArg hij a)) (θ.contract hij) := by
  intro a b
  rw [BanachPattern.eval_contract]
  have hEq : (fun k ↦ dist (contractArg hij a k) (contractArg hij b k)) =
      contractArg hij (fun r ↦ dist (a r) (b r)) := by
    ext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro r
      simp
  rw [← hEq]
  exact hf (contractArg hij a) (contractArg hij b)

/-- Example 2 (generalized to any nonexpansive binary operation, `main.tex:707-718`):
any nonexpansive binary map `⊕ : A^2 → B` admits the Banach pattern `{⟨1, 0⟩, ⟨0, 1⟩}`. -/
public theorem nonexpansive_binary_admitsBanachPattern {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {op : (Fin 2 → A) → B} (hop : IsNonexpansive op) :
    AdmitsBanachPattern op (BanachPattern.nonexpPattern 2) := by
  intro a b
  have hnonneg : 0 ≤ (BanachPattern.nonexpPattern 2).eval (fun i ↦ dist (a i) (b i)) :=
    (BanachPattern.nonexpPattern 2).eval_nonneg (fun _ ↦ dist_nonneg)
  exact hop a b _ hnonneg ((BanachPattern.eval_nonexpPattern_le_iff _ hnonneg).1 le_rfl)

/-- Example 3 (`main.tex:719-728`): composing a barycentric operation with pattern `{⟨ε, 1 - ε⟩}`
and a nonexpansive binary operation `⊕` gives `f(μ, ν, η) = (μ +_ε ν) ⊕ η` with Banach pattern
`{⟨ε, 1 - ε, 0⟩, ⟨0, 0, 1⟩}`. -/
public theorem barycentric_comp_nonexpansive_admitsBanachPattern {A : Type*}
    [PseudoMetricSpace A] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {bary : (Fin 2 → A) → A} {ndet : (Fin 2 → A) → A}
    (hbary : AdmitsBanachPattern bary (BanachPattern.singleton
      ⟨![ε, 1 - ε], fun i ↦ by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩))
    (hndet : IsNonexpansive ndet) :
    AdmitsBanachPattern (fun x : Fin 3 → A ↦ ndet ![bary ![x 0, x 1], x 2])
      { tuples :=
          { ⟨![ε, 1 - ε, 0], fun i ↦ by fin_cases i <;> simp <;> linarith,
              by simp [Fin.sum_univ_three]⟩,
            ⟨![0, 0, 1], fun i ↦ by fin_cases i <;> norm_num,
              by simp [Fin.sum_univ_three]⟩ }
        finite := (Set.finite_singleton _).insert _
        nonempty := Set.insert_nonempty _ _ } := by
  intro a b
  let t1 : SubProbTuple 3 :=
    ⟨![ε, 1 - ε, 0], fun i ↦ by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩
  let t2 : SubProbTuple 3 :=
    ⟨![0, 0, 1], fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩
  let θ : BanachPattern 3 :=
    { tuples := {t1, t2}
      finite := (Set.finite_singleton t2).insert t1
      nonempty := Set.insert_nonempty t1 {t2} }
  have hbound : 0 ≤ θ.eval (fun i ↦ dist (a i) (b i)) :=
    θ.eval_nonneg (fun _ ↦ dist_nonneg)
  refine hndet _ _ _ hbound ?_
  intro k
  fin_cases k
  · calc
      dist (bary ![a 0, a 1]) (bary ![b 0, b 1])
          ≤ ε * dist (a 0) (b 0) + (1 - ε) * dist (a 1) (b 1) := by
            have h := hbary ![a 0, a 1] ![b 0, b 1]
            simpa [BanachPattern.eval_singleton, Fin.sum_univ_two] using h
      _ = ∑ i : Fin 3, t1.val i * dist (a i) (b i) := by
            simp [t1, Fin.sum_univ_three]
      _ ≤ θ.eval (fun i ↦ dist (a i) (b i)) := θ.le_eval _ (Set.mem_insert t1 {t2})
  · calc
      dist (a 2) (b 2) = ∑ i : Fin 3, t2.val i * dist (a i) (b i) := by
            simp [t2, Fin.sum_univ_three]
      _ ≤ θ.eval (fun i ↦ dist (a i) (b i)) :=
            θ.le_eval _ (Set.mem_insert_of_mem t1 (Set.mem_singleton t2))

end Papers.arxiv_2106_15932
