module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Dylan Tailor, Siamak F. Shahandashti, "On the efficiency of a general attack against the MOBS
   cryptosystem", arXiv:2111.05806, https://arxiv.org/abs/2111.05806. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2111_05806.MOBS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bit-Slice Decomposition, Solution-Count Product Formulas, Stabilization, and Complexity

This module formalizes the single-bit decomposition and reassembly theorems for MOBS telescoping
equations and left principal ideals, the row-factorization formulas for single-bit Boolean
matrices, the per-bit stabilization and permutation theorems explaining Section 5.1 and 5.3,
the complexity reduction from `2^(k * n^2)` to `k * 2^(n^2)` in Section 6.1, and concrete
non-degenerate `3 × 3` MOBS witnesses for non-uniqueness, early-exponent growth, equal ideal
size with unequal solution counts, and regularity/non-regularity (`arXiv:2111.05806`,
Sections 3–6.1).

## Main definitions

- `singleBitTelescopingSolutions`: the `i`-th single-bit telescoping solution set
  `{y ∈ BoolMatrix n | y * pull i A = pull i (h_σ(A) * M)}` (`main.tex:88, 130-146`).
- `boolVecMul`, `boolRowSolutions`, `boolRowSpan`: row-vector multiplication `v * a`, row-vector
  solutions `{v | v * a = row}`, and the row-span `{v * a | v}` of a single-bit Boolean matrix.

## Main results

- `leftEqSolutionsEquiv`, `card_leftEqSolutions_mobs`, `card_mobs_telescopingSolutions`:
  bijection and product formula for decomposing and reassembling MOBS matrix equations across
  the `k` bit positions (`main.tex:88, 138-146`).
- `leftPrincipalIdealEquiv`, `card_leftPrincipalIdeal_mobs`: bijection and product formula for
  left principal ideal sizes across the `k` bit positions (`main.tex:170-191`).
- `card_leftEqSolutions_bool`, `card_leftPrincipalIdeal_bool`: row-level factorizations for
  single-bit Boolean matrices.
- `singleBitTelescopingSolutions_subset_succ`,
  `exists_singleBitTelescoping_eventually_permuted`,
  `exists_singleBit_leftPrincipalIdeal_eventually_permuted`: proof that once stabilized,
  incrementing the exponent permutes both the per-bit telescoping solution-count vector and the
  per-bit left-ideal-size vector by `σ` (`main.tex:212-230, 262`).
- `decomp_work_le_bruteforce`, `decomp_work_lt_bruteforce`,
  `mobs_suggested_decomp_work_lt_bruteforce`: complexity reduction from `2^(k * n^2)` to
  `k * 2^(n^2)` (`main.tex:294`).
- `exists_mobs_nonunique_telescoping_solutions`,
  `exists_mobs_strict_growth_telescoping_solutions`,
  `exists_mobs_same_ideal_diff_solutions`, `exists_mobs_regular`, `exists_mobs_not_regular`:
  concrete `3 × 3` MOBS witnesses (`main.tex:85, 215, 262, 265`).
-/

public section

namespace Papers.arxiv_2111_05806

/-! ### Decomposition and reassembly of MOBS matrix equations (Section 4, `main.tex:88, 138-146`) -/

/-- Decomposition and reassembly bijection for a left-multiplication equation `Y * A = B` in
`MOBSMatrix n k`: solutions correspond bijectively to `k`-tuples of single-bit Boolean matrix
solutions `y_i * pull i A = pull i B` (`main.tex:88, 138`). -/
def leftEqSolutionsEquiv {n k : ℕ} (A B : MOBSMatrix n k) :
    leftEqSolutions A B ≃ ∀ i : Fin k, leftEqSolutions (pull i A) (pull i B) where
  toFun Y i := ⟨pull i Y.1, by
    rw [mem_leftEqSolutions, ← pull_mul]
    exact congrArg (pull i) (mem_leftEqSolutions.mp Y.2)⟩
  invFun f := ⟨reassemble (fun i ↦ (f i).1), by
    rw [mem_leftEqSolutions]
    apply mobsMatrix_ext_pull
    intro i
    rw [pull_mul, pull_reassemble]
    exact mem_leftEqSolutions.mp (f i).2⟩
  left_inv Y := by
    apply Subtype.ext
    exact reassemble_pull Y.1
  right_inv f := by
    funext i
    apply Subtype.ext
    exact pull_reassemble (fun j ↦ (f j).1) i

/-- Product formula for the number of solutions to `Y * A = B` in `MOBSMatrix n k`
(`main.tex:138-146`). -/
theorem card_leftEqSolutions_mobs {n k : ℕ} (A B : MOBSMatrix n k) :
    Nat.card (leftEqSolutions A B) =
      ∏ i : Fin k, Nat.card (leftEqSolutions (pull i A) (pull i B)) := by
  rw [Nat.card_congr (leftEqSolutionsEquiv A B), Nat.card_pi]

/-- The `i`-th single-bit telescoping solution set for MOBS parameters `(M, σ)` and exponent `x`
(`main.tex:88, 130-146`). -/
def singleBitTelescopingSolutions {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k))
    (x : ℕ) (i : Fin k) : Set (BoolMatrix n) :=
  leftEqSolutions
    (pull i (revProd M (mobsPermMulAut n σ) x))
    (pull i (mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) x) * M))

/-- Membership characterization for `singleBitTelescopingSolutions`. -/
@[simp]
theorem mem_singleBitTelescopingSolutions {n k : ℕ} {M : MOBSMatrix n k}
    {σ : Equiv.Perm (Fin k)} {x : ℕ} {i : Fin k} {y : BoolMatrix n} :
    y ∈ singleBitTelescopingSolutions M σ x i ↔
      y * pull i (revProd M (mobsPermMulAut n σ) x) =
        pull i (mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) x) * M) := by
  unfold singleBitTelescopingSolutions
  exact mem_leftEqSolutions

/-- Every single-bit telescoping solution set is nonempty (witnessed by `pull i (h_σ^x(M))`). -/
theorem singleBitTelescopingSolutions_nonempty {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) (x : ℕ) (i : Fin k) :
    (singleBitTelescopingSolutions M σ x i).Nonempty := by
  refine ⟨pull i ((mobsPermMulAut n σ ^ x) M), ?_⟩
  rw [mem_singleBitTelescopingSolutions, ← pull_mul]
  exact congrArg (pull i) (mobs_telescoping_equality M σ x).symm

/-- Every single-bit telescoping solution set has positive cardinality. -/
theorem card_singleBitTelescopingSolutions_pos {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) (x : ℕ) (i : Fin k) :
    0 < Nat.card (singleBitTelescopingSolutions M σ x i) := by
  have hne : Nonempty (singleBitTelescopingSolutions M σ x i) :=
    (singleBitTelescopingSolutions_nonempty M σ x i).to_subtype
  exact Nat.card_pos

/-- Product formula for the number of MOBS telescoping solutions (`main.tex:138-146`):
the full count equals the product of the `k` single-bit solution counts. -/
theorem card_mobs_telescopingSolutions {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k))
    (x : ℕ) :
    Nat.card (telescopingSolutions M (mobsPermMulAut n σ) x) =
      ∏ i : Fin k, Nat.card (singleBitTelescopingSolutions M σ x i) := by
  have htel : telescopingSolutions M (mobsPermMulAut n σ) x =
      leftEqSolutions (revProd M (mobsPermMulAut n σ) x)
        (mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) x) * M) := by
    ext Y
    simp only [mem_telescopingSolutions, mem_leftEqSolutions]
  rw [htel, card_leftEqSolutions_mobs]
  rfl

/-! ### Decomposition of left principal semigroup ideals (Section 4, `main.tex:170-191`) -/

/-- Decomposition bijection for the left principal ideal `S * A` in `MOBSMatrix n k`:
`S * A` corresponds bijectively to the product of the `k` single-bit left principal ideals
`{y * pull i A | y ∈ BoolMatrix n}` (`main.tex:170-191`). -/
noncomputable def leftPrincipalIdealEquiv {n k : ℕ} (A : MOBSMatrix n k) :
    leftPrincipalIdeal A ≃ ∀ i : Fin k, leftPrincipalIdeal (pull i A) where
  toFun B i := ⟨pull i B.1, by
    rw [mem_leftPrincipalIdeal_iff]
    obtain ⟨Y, hY⟩ := mem_leftPrincipalIdeal_iff.mp B.2
    exact ⟨pull i Y, by rw [← pull_mul, hY]⟩⟩
  invFun f := ⟨reassemble (fun i ↦ (f i).1), by
    classical
    rw [mem_leftPrincipalIdeal_iff]
    refine ⟨reassemble (fun i ↦ Classical.choose (mem_leftPrincipalIdeal_iff.mp (f i).2)), ?_⟩
    apply mobsMatrix_ext_pull
    intro i
    rw [pull_mul, pull_reassemble, pull_reassemble]
    exact Classical.choose_spec (mem_leftPrincipalIdeal_iff.mp (f i).2)⟩
  left_inv B := by
    apply Subtype.ext
    exact reassemble_pull B.1
  right_inv f := by
    funext i
    apply Subtype.ext
    exact pull_reassemble (fun j ↦ (f j).1) i

/-- Product formula for the size of the left principal semigroup ideal generated by `A`
(`main.tex:170-191`). -/
theorem card_leftPrincipalIdeal_mobs {n k : ℕ} (A : MOBSMatrix n k) :
    Nat.card (leftPrincipalIdeal A) =
      ∏ i : Fin k, Nat.card (leftPrincipalIdeal (pull i A)) := by
  rw [Nat.card_congr (leftPrincipalIdealEquiv A), Nat.card_pi]

/-! ### Row-level factorizations for single-bit Boolean matrices -/

/-- Row-vector multiplication `v ↦ v * a` on `Fin n → BoolSemiring`. -/
def boolVecMul {n : ℕ} (v : Fin n → BoolSemiring) (a : BoolMatrix n) : Fin n → BoolSemiring :=
  fun j ↦ ∑ s : Fin n, v s * a s j

/-- The set of row vectors `v ∈ BoolSemiring^n` satisfying `v * a = row`. -/
def boolRowSolutions {n : ℕ} (a : BoolMatrix n) (row : Fin n → BoolSemiring) :
    Set (Fin n → BoolSemiring) :=
  {v | boolVecMul v a = row}

/-- The row-span `{v * a | v ∈ BoolSemiring^n}` of a single-bit Boolean matrix `a`. -/
def boolRowSpan {n : ℕ} (a : BoolMatrix n) : Set (Fin n → BoolSemiring) :=
  Set.range (fun v : Fin n → BoolSemiring ↦ boolVecMul v a)

/-- Rows decouple in a single-bit Boolean matrix equation `y * a = b`. -/
def leftEqSolutionsBoolEquiv {n : ℕ} (a b : BoolMatrix n) :
    leftEqSolutions a b ≃ ∀ r : Fin n, boolRowSolutions a (b r) where
  toFun y r := ⟨fun s ↦ y.1 r s, by
    funext j
    have hy : y.1 * a = b := mem_leftEqSolutions.mp y.2
    exact congrFun (congrFun hy r) j⟩
  invFun f := ⟨Matrix.of fun r s ↦ (f r).1 s, by
    rw [mem_leftEqSolutions]
    ext r j
    exact congrArg BoolSemiring.val (congrFun (f r).2 j)⟩
  left_inv y := by
    apply Subtype.ext
    ext r s
    rfl
  right_inv f := by
    funext r
    apply Subtype.ext
    funext s
    rfl

/-- Product formula for the number of single-bit solutions to `y * a = b` across rows. -/
theorem card_leftEqSolutions_bool {n : ℕ} (a b : BoolMatrix n) :
    Nat.card (leftEqSolutions a b) = ∏ r : Fin n, Nat.card (boolRowSolutions a (b r)) := by
  rw [Nat.card_congr (leftEqSolutionsBoolEquiv a b), Nat.card_pi]

/-- A single-bit Boolean matrix `b` lies in `leftPrincipalIdeal a` iff every row of `b` lies
in `boolRowSpan a`. -/
noncomputable def leftPrincipalIdealBoolEquiv {n : ℕ} (a : BoolMatrix n) :
    leftPrincipalIdeal a ≃ (Fin n → boolRowSpan a) where
  toFun b r := ⟨b.1 r, by
    obtain ⟨y, hy⟩ := mem_leftPrincipalIdeal_iff.mp b.2
    refine ⟨fun s ↦ y r s, ?_⟩
    funext j
    exact congrFun (congrFun hy r) j⟩
  invFun f := ⟨Matrix.of fun r j ↦ (f r).1 j, by
    classical
    rw [mem_leftPrincipalIdeal_iff]
    refine ⟨Matrix.of fun r s ↦ Classical.choose (f r).2 s, ?_⟩
    ext r j
    exact congrArg BoolSemiring.val (congrFun (Classical.choose_spec (f r).2) j)⟩
  left_inv b := by
    apply Subtype.ext
    ext r j
    rfl
  right_inv f := by
    funext r
    apply Subtype.ext
    funext j
    rfl

/-- The left principal ideal of a single-bit `n × n` Boolean matrix `a` has cardinality
`|boolRowSpan a|^n`. -/
theorem card_leftPrincipalIdeal_bool {n : ℕ} (a : BoolMatrix n) :
    Nat.card (leftPrincipalIdeal a) = Nat.card (boolRowSpan a) ^ n := by
  rw [Nat.card_congr (leftPrincipalIdealBoolEquiv a), Nat.card_fun, Nat.card_fin]

/-! ### Per-bit monotonicity and permutation on exponent stabilization (Section 5.1 & 5.3) -/

/-- Helper: if `0 < f i ≤ g i` for all `i ∈ s` and `∏ f = ∏ g`, then `f i = g i` for all
`i ∈ s`. -/
private theorem eq_of_le_of_prod_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  classical
  intro i hi
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
  have hrest_pos : 0 < ∏ j ∈ s.erase i, f j :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (hpos j (Finset.mem_of_mem_erase hj)).ne')
  have hrest_le : ∏ j ∈ s.erase i, f j ≤ ∏ j ∈ s.erase i, g j :=
    Finset.prod_le_prod fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have hprod_lt : ∏ j ∈ s, f j < ∏ j ∈ s, g j := by
    rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase s g hi]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hrest_pos)
      (Nat.mul_le_mul_left (g i) hrest_le)
  exact (ne_of_lt hprod_lt) heq

/-- Per-bit inclusion of telescoping solution sets under exponent increment (`main.tex:215-230`):
every solution to the `i`-th single-bit equation at exponent `x` is a solution to the `σ(i)`-th
single-bit equation at exponent `x + 1`. -/
theorem singleBitTelescopingSolutions_subset_succ {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) (x : ℕ) (i : Fin k) :
    singleBitTelescopingSolutions M σ x i ⊆
      singleBitTelescopingSolutions M σ (x + 1) (σ i) := by
  intro y hy
  rw [mem_singleBitTelescopingSolutions] at hy ⊢
  have hσinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  have hpull1 : pull (σ i) (revProd M (mobsPermMulAut n σ) (x + 1)) =
      pull i (revProd M (mobsPermMulAut n σ) x) * pull (σ i) M := by
    rw [revProd_succ, pull_mul, pull_mobsPermMulAut, hσinv]
  have hpull2 :
      pull (σ i) (mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) (x + 1)) * M) =
        pull i (mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) x) * M) * pull (σ i) M := by
    rw [pull_mul, pull_mobsPermMulAut, hσinv, revProd_succ]
  rw [hpull1, hpull2, ← mul_assoc, hy]

/-- Per-bit telescoping solution counts satisfy `c_{x, i} ≤ c_{x+1, σ(i)}`. -/
theorem card_singleBitTelescopingSolutions_le_succ {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) (x : ℕ) (i : Fin k) :
    Nat.card (singleBitTelescopingSolutions M σ x i) ≤
      Nat.card (singleBitTelescopingSolutions M σ (x + 1) (σ i)) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (singleBitTelescopingSolutions_subset_succ M σ x i) (Set.toFinite _)

/-- When the total MOBS telescoping solution count stabilizes from `x` to `x + 1`, the single-bit
solution counts are exact permutations by `σ`: `c_{x+1, σ(i)} = c_{x, i}` for all `i : Fin k`
(`main.tex:215-230`). -/
theorem card_singleBitTelescopingSolutions_succ_eq_of_total_eq {n k : ℕ} {M : MOBSMatrix n k}
    {σ : Equiv.Perm (Fin k)} {x : ℕ}
    (htot : Nat.card (telescopingSolutions M (mobsPermMulAut n σ) (x + 1)) =
      Nat.card (telescopingSolutions M (mobsPermMulAut n σ) x)) (i : Fin k) :
    Nat.card (singleBitTelescopingSolutions M σ (x + 1) (σ i)) =
      Nat.card (singleBitTelescopingSolutions M σ x i) := by
  have hprod :
      ∏ j : Fin k, Nat.card (singleBitTelescopingSolutions M σ x j) =
        ∏ j : Fin k, Nat.card (singleBitTelescopingSolutions M σ (x + 1) (σ j)) := by
    rw [← card_mobs_telescopingSolutions, ← htot, card_mobs_telescopingSolutions]
    exact (Equiv.prod_comp σ fun j ↦
      Nat.card (singleBitTelescopingSolutions M σ (x + 1) j)).symm
  exact (eq_of_le_of_prod_eq Finset.univ
    (fun j ↦ Nat.card (singleBitTelescopingSolutions M σ x j))
    (fun j ↦ Nat.card (singleBitTelescopingSolutions M σ (x + 1) (σ j)))
    (fun j _ ↦ card_singleBitTelescopingSolutions_pos M σ x j)
    (fun j _ ↦ card_singleBitTelescopingSolutions_le_succ M σ x j)
    hprod i (Finset.mem_univ i)).symm

/-- Eventual per-bit permutation theorem for MOBS telescoping solution counts (`main.tex:212-230`):
there exists a threshold `x₀` such that for all `x ≥ x₀` and `d : ℕ`, increasing the exponent
from `x` to `x + d` permutes the `k`-tuple of single-bit solution counts by `σ^d`. -/
theorem exists_singleBitTelescoping_eventually_permuted {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ (d : ℕ) (i : Fin k),
      Nat.card (singleBitTelescopingSolutions M σ (x + d) ((σ ^ d) i)) =
        Nat.card (singleBitTelescopingSolutions M σ x i) := by
  obtain ⟨x₀, hx₀⟩ :=
    exists_card_telescopingSolutions_eventually_const M (mobsPermMulAut n σ)
  refine ⟨x₀, fun x hx d ↦ ?_⟩
  induction d with
  | zero =>
    intro i
    simp only [add_zero, pow_zero, Equiv.Perm.one_apply]
  | succ d ih =>
    intro i
    have hstep :
        Nat.card (telescopingSolutions M (mobsPermMulAut n σ) (x + d + 1)) =
          Nat.card (telescopingSolutions M (mobsPermMulAut n σ) (x + d)) := by
      rw [hx₀ (x + d + 1) (by omega), hx₀ (x + d) (by omega)]
    rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply,
      card_singleBitTelescopingSolutions_succ_eq_of_total_eq hstep, ih]

/-- Per-bit left principal ideals shrink along `σ` when the exponent increments (`main.tex:262`). -/
theorem card_singleBit_leftPrincipalIdeal_succ_le {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) (x : ℕ) (i : Fin k) :
    Nat.card (leftPrincipalIdeal (pull (σ i) (revProd M (mobsPermMulAut n σ) (x + 1)))) ≤
      Nat.card (leftPrincipalIdeal (pull i (revProd M (mobsPermMulAut n σ) x))) := by
  have hσinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  have hpull : pull (σ i) (revProd M (mobsPermMulAut n σ) (x + 1)) =
      pull i (revProd M (mobsPermMulAut n σ) x) * pull (σ i) M := by
    rw [revProd_succ, pull_mul, pull_mobsPermMulAut, hσinv]
  rw [hpull]
  have himg : leftPrincipalIdeal (pull i (revProd M (mobsPermMulAut n σ) x) * pull (σ i) M) =
      (fun Z ↦ Z * pull (σ i) M) ''
        leftPrincipalIdeal (pull i (revProd M (mobsPermMulAut n σ) x)) := by
    ext B
    constructor
    · intro hB
      obtain ⟨Y, rfl⟩ := mem_leftPrincipalIdeal_iff.mp hB
      exact ⟨Y * pull i (revProd M (mobsPermMulAut n σ) x),
        mem_leftPrincipalIdeal_iff.mpr ⟨Y, rfl⟩, mul_assoc _ _ _⟩
    · rintro ⟨_, hZ, rfl⟩
      obtain ⟨Y, rfl⟩ := mem_leftPrincipalIdeal_iff.mp hZ
      exact mem_leftPrincipalIdeal_iff.mpr ⟨Y, (mul_assoc _ _ _).symm⟩
  rw [himg]
  exact Nat.card_image_le (Set.toFinite _)

/-- Eventual per-bit permutation theorem for left principal ideal sizes (`main.tex:262`):
there exists a threshold `x₀` such that for all `x ≥ x₀` and `d : ℕ`, increasing the exponent
from `x` to `x + d` permutes the `k`-tuple of single-bit ideal sizes by `σ^d`. -/
theorem exists_singleBit_leftPrincipalIdeal_eventually_permuted {n k : ℕ} (M : MOBSMatrix n k)
    (σ : Equiv.Perm (Fin k)) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∀ (d : ℕ) (i : Fin k),
      Nat.card (leftPrincipalIdeal (pull ((σ ^ d) i) (revProd M (mobsPermMulAut n σ) (x + d)))) =
        Nat.card (leftPrincipalIdeal (pull i (revProd M (mobsPermMulAut n σ) x))) := by
  obtain ⟨x₀, hx₀⟩ :=
    exists_card_leftPrincipalIdeal_eventually_const M (mobsPermMulAut n σ)
  refine ⟨x₀, fun x hx d ↦ ?_⟩
  induction d with
  | zero =>
    intro i
    simp only [add_zero, pow_zero, Equiv.Perm.one_apply]
  | succ d ih =>
    intro i
    have htot :
        Nat.card (leftPrincipalIdeal (revProd M (mobsPermMulAut n σ) (x + d + 1))) =
          Nat.card (leftPrincipalIdeal (revProd M (mobsPermMulAut n σ) (x + d))) := by
      rw [hx₀ (x + d + 1) (by omega), hx₀ (x + d) (by omega)]
    have hprod :
        ∏ j : Fin k,
            Nat.card (leftPrincipalIdeal
              (pull (σ j) (revProd M (mobsPermMulAut n σ) (x + d + 1)))) =
          ∏ j : Fin k,
            Nat.card (leftPrincipalIdeal (pull j (revProd M (mobsPermMulAut n σ) (x + d)))) := by
      rw [Equiv.prod_comp σ fun j ↦
          Nat.card (leftPrincipalIdeal (pull j (revProd M (mobsPermMulAut n σ) (x + d + 1)))),
        ← card_leftPrincipalIdeal_mobs, ← card_leftPrincipalIdeal_mobs, htot]
    have hpos : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        0 < Nat.card (leftPrincipalIdeal
          (pull (σ j) (revProd M (mobsPermMulAut n σ) (x + d + 1)))) := by
      intro j _
      have hne : Nonempty (leftPrincipalIdeal
          (pull (σ j) (revProd M (mobsPermMulAut n σ) (x + d + 1)))) :=
        ⟨⟨1 * pull (σ j) (revProd M (mobsPermMulAut n σ) (x + d + 1)),
          mem_leftPrincipalIdeal_iff.mpr ⟨1, rfl⟩⟩⟩
      exact Nat.card_pos
    have hstep := eq_of_le_of_prod_eq Finset.univ
      (fun j ↦ Nat.card (leftPrincipalIdeal
        (pull (σ j) (revProd M (mobsPermMulAut n σ) (x + d + 1)))))
      (fun j ↦ Nat.card (leftPrincipalIdeal
        (pull j (revProd M (mobsPermMulAut n σ) (x + d)))))
      hpos
      (fun j _ ↦ card_singleBit_leftPrincipalIdeal_succ_le M σ (x + d) j)
      hprod ((σ ^ d) i) (Finset.mem_univ _)
    rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply, hstep, ih]

/-! ### Complexity reduction of decomposition and reassembly (Section 6.1, `main.tex:294`) -/

/-- Decomposed single-bit search uses `k * 2^(n^2)` matrix multiplications, which never exceeds
brute-force search `2^(k * n^2)` for `n ≥ 1, k ≥ 1` (`main.tex:294`). -/
theorem decomp_work_le_bruteforce {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * 2 ^ (n ^ 2) ≤ 2 ^ (k * n ^ 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, one_mul, le_refl]
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hm
      have hpow_ge : 2 ≤ 2 ^ (n ^ 2) := by
        have hsq : 1 ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hn hn
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) hsq
      have hle1 : (m + 1 + 1) * 2 ^ (n ^ 2) ≤ 2 * ((m + 1) * 2 ^ (n ^ 2)) := by
        have : m + 1 + 1 ≤ 2 * (m + 1) := by omega
        calc
          (m + 1 + 1) * 2 ^ (n ^ 2) ≤ (2 * (m + 1)) * 2 ^ (n ^ 2) :=
            Nat.mul_le_mul_right _ this
          _ = 2 * ((m + 1) * 2 ^ (n ^ 2)) := mul_assoc _ _ _
      calc
        (m + 1 + 1) * 2 ^ (n ^ 2) ≤ 2 * ((m + 1) * 2 ^ (n ^ 2)) := hle1
        _ ≤ 2 ^ (n ^ 2) * 2 ^ ((m + 1) * n ^ 2) :=
          Nat.mul_le_mul hpow_ge hih
        _ = 2 ^ (n ^ 2 + (m + 1) * n ^ 2) := (pow_add 2 _ _).symm
        _ = 2 ^ ((m + 1 + 1) * n ^ 2) := by
          congr 1
          rw [add_comm (n ^ 2), ← Nat.succ_mul]

/-- For `n ≥ 2` and `k ≥ 2`, decomposition strictly reduces matrix multiplications:
`k * 2^(n^2) < 2^(k * n^2)` (`main.tex:294`). -/
theorem decomp_work_lt_bruteforce {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    k * 2 ^ (n ^ 2) < 2 ^ (k * n ^ 2) := by
  have hsq : 4 ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hn hn
  have hpow_gt : 4 ≤ 2 ^ (n ^ 2) := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)
  cases k with
  | zero => omega
  | succ m =>
    have hm1 : 1 ≤ m := by omega
    have hprev := decomp_work_le_bruteforce (by omega : 1 ≤ n) hm1
    have hlt1 : (m + 1) * 2 ^ (n ^ 2) < 4 * (m * 2 ^ (n ^ 2)) := by
      have hcoef : m + 1 < 4 * m := by omega
      calc
        (m + 1) * 2 ^ (n ^ 2) < (4 * m) * 2 ^ (n ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hcoef (Nat.pow_pos (by omega))
        _ = 4 * (m * 2 ^ (n ^ 2)) := mul_assoc _ _ _
    calc
      (m + 1) * 2 ^ (n ^ 2) < 4 * (m * 2 ^ (n ^ 2)) := hlt1
      _ ≤ 2 ^ (n ^ 2) * 2 ^ (m * n ^ 2) := Nat.mul_le_mul hpow_gt hprev
      _ = 2 ^ (n ^ 2 + m * n ^ 2) := (pow_add 2 _ _).symm
      _ = 2 ^ ((m + 1) * n ^ 2) := by
        congr 1
        rw [add_mul, one_mul, add_comm]

/-- For the suggested MOBS parameters `n = 3, k = 381`, decomposition uses strictly fewer matrix
multiplications than brute-force enumeration (`main.tex:70, 294`). -/
theorem mobs_suggested_decomp_work_lt_bruteforce :
    381 * 2 ^ (3 ^ 2) < 2 ^ (381 * 3 ^ 2) :=
  decomp_work_lt_bruteforce (by omega) (by omega)

/-! ### Concrete non-degenerate `3 × 3` MOBS witnesses (Sections 3 & 5) -/

/-- Pure-`Bool` row-vector multiplication for `3 × 3` Boolean matrices. -/
private def boolVecMul3 (v : Fin 3 → Bool) (f : Fin 3 → Fin 3 → Bool) : Fin 3 → Bool :=
  fun j ↦ (v 0 && f 0 j) || (v 1 && f 1 j) || (v 2 && f 2 j)

/-- Pure-`Bool` matrix multiplication for `3 × 3` Boolean matrices. -/
private def boolMatMul3 (f g : Fin 3 → Fin 3 → Bool) : Fin 3 → Fin 3 → Bool :=
  fun r c ↦ boolVecMul3 (f r) g c

/-- Build a single-bit `3 × 3` Boolean matrix from a `Bool`-valued function. -/
private def mkBoolMat3 (f : Fin 3 → Fin 3 → Bool) : BoolMatrix 3 :=
  Matrix.of fun r c ↦ ⟨f r c⟩

/-- Lift a single-bit `3 × 3` Boolean matrix uniformly to `MOBSMatrix 3 k`. -/
private def constSliceMOBS (k : ℕ) (a : BoolMatrix 3) : MOBSMatrix 3 k :=
  reassemble fun _ ↦ a

/-- `boolVecMul` on `mkBoolMat3 f` reduces entrywise to `boolVecMul3`. -/
private theorem boolVecMul_mkBoolMat3_val (v : Fin 3 → BoolSemiring) (f : Fin 3 → Fin 3 → Bool)
    (j : Fin 3) :
    (boolVecMul v (mkBoolMat3 f) j).val = boolVecMul3 (fun s ↦ (v s).val) f j := by
  unfold boolVecMul boolVecMul3 mkBoolMat3
  rw [Fin.sum_univ_three]
  simp only [Matrix.of_apply, BoolSemiring.add_val, BoolSemiring.mul_val]

/-- Matrix multiplication of `mkBoolMat3` matrices reduces to `boolMatMul3`. -/
private theorem mkBoolMat3_mul (f g : Fin 3 → Fin 3 → Bool) :
    mkBoolMat3 f * mkBoolMat3 g = mkBoolMat3 (boolMatMul3 f g) := by
  ext r c
  simp only [Matrix.mul_apply, Fin.sum_univ_three, mkBoolMat3, Matrix.of_apply,
    BoolSemiring.add_val, BoolSemiring.mul_val, boolMatMul3, boolVecMul3]

/-- Transfer `Nat.card (boolRowSolutions (mkBoolMat3 f) (fun j ↦ ⟨row j⟩))` to a pure `Bool`
`Finset.filter` count on the 8-element type `Fin 3 → Bool`. -/
private theorem card_boolRowSolutions_mkBoolMat3 (f : Fin 3 → Fin 3 → Bool) (row : Fin 3 → Bool) :
    Nat.card (boolRowSolutions (mkBoolMat3 f) (fun j ↦ ⟨row j⟩)) =
      (Finset.univ.filter fun v : Fin 3 → Bool ↦ boolVecMul3 v f = row).card := by
  classical
  let e : (Fin 3 → BoolSemiring) ≃ (Fin 3 → Bool) :=
    Equiv.piCongrRight fun _ ↦ BoolSemiring.equivBool
  have hiff : ∀ v : Fin 3 → BoolSemiring,
      v ∈ boolRowSolutions (mkBoolMat3 f) (fun j ↦ ⟨row j⟩) ↔ boolVecMul3 (e v) f = row := by
    intro v
    have hev : e v = fun s ↦ (v s).val := funext fun s ↦ BoolSemiring.equivBool_apply (v s)
    constructor
    · intro hv
      funext j
      have hj := congrArg BoolSemiring.val (congrFun hv j)
      rw [hev]
      simpa only [boolVecMul_mkBoolMat3_val] using hj
    · intro hv
      funext j
      apply BoolSemiring.ext
      rw [boolVecMul_mkBoolMat3_val, ← hev]
      exact congrFun hv j
  have heq : boolRowSolutions (mkBoolMat3 f) (fun j ↦ ⟨row j⟩) ≃
      {v : Fin 3 → Bool // boolVecMul3 v f = row} :=
    Equiv.subtypeEquiv e hiff
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Transfer `Nat.card (leftEqSolutions (mkBoolMat3 f) (mkBoolMat3 g))` to a product of 3
pure-`Bool` row counts. -/
private theorem card_leftEqSolutions_mkBoolMat3 (f g : Fin 3 → Fin 3 → Bool) :
    Nat.card (leftEqSolutions (mkBoolMat3 f) (mkBoolMat3 g)) =
      ∏ r : Fin 3, (Finset.univ.filter fun v : Fin 3 → Bool ↦ boolVecMul3 v f = g r).card := by
  rw [card_leftEqSolutions_bool]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact card_boolRowSolutions_mkBoolMat3 f (g r)

/-- Transfer `Nat.card (boolRowSpan (mkBoolMat3 f))` to a pure-`Bool` `Finset.image` count on
`Fin 3 → Bool`. -/
private theorem card_boolRowSpan_mkBoolMat3 (f : Fin 3 → Fin 3 → Bool) :
    Nat.card (boolRowSpan (mkBoolMat3 f)) =
      (Finset.univ.image fun v : Fin 3 → Bool ↦ boolVecMul3 v f).card := by
  classical
  let e : (Fin 3 → BoolSemiring) ≃ (Fin 3 → Bool) :=
    Equiv.piCongrRight fun _ ↦ BoolSemiring.equivBool
  have hiff : ∀ w : Fin 3 → BoolSemiring,
      w ∈ boolRowSpan (mkBoolMat3 f) ↔
        e w ∈ (Finset.univ.image fun v : Fin 3 → Bool ↦ boolVecMul3 v f) := by
    intro w
    simp only [boolRowSpan, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨e v, ?_⟩
      funext j
      have hev : e v = fun s ↦ (v s).val := funext fun s ↦ BoolSemiring.equivBool_apply (v s)
      rw [hev, show e (boolVecMul v (mkBoolMat3 f)) j = (boolVecMul v (mkBoolMat3 f) j).val from
        BoolSemiring.equivBool_apply _]
      exact (boolVecMul_mkBoolMat3_val v f j).symm
    · rintro ⟨v, hv⟩
      refine ⟨e.symm v, ?_⟩
      funext j
      apply BoolSemiring.ext
      rw [boolVecMul_mkBoolMat3_val]
      have hv' : (fun s ↦ (e.symm v s).val) = v := funext fun s ↦ by
        change (BoolSemiring.equivBool.symm (v s)).val = v s
        rw [BoolSemiring.equivBool_symm_apply]
      rw [hv']
      have hw : e w j = (w j).val := BoolSemiring.equivBool_apply (w j)
      rw [← hw]
      exact congrFun hv j
  have heq : boolRowSpan (mkBoolMat3 f) ≃
      {u : Fin 3 → Bool // u ∈ Finset.univ.image fun v : Fin 3 → Bool ↦ boolVecMul3 v f} :=
    Equiv.subtypeEquiv e hiff
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `revProd` on a constant-slice MOBS matrix equals the constant slice of powers of `a`. -/
private theorem revProd_constSliceMOBS {k : ℕ} (a : BoolMatrix 3) (σ : Equiv.Perm (Fin k))
    (x : ℕ) :
    revProd (constSliceMOBS k a) (mobsPermMulAut 3 σ) x = constSliceMOBS k (a ^ x) := by
  induction x with
  | zero =>
    apply mobsMatrix_ext_pull
    intro i
    simp only [revProd_zero, pull_one, constSliceMOBS, pull_reassemble, pow_zero]
  | succ x ih =>
    apply mobsMatrix_ext_pull
    intro i
    rw [revProd_succ, ih, pull_mul, pull_mobsPermMulAut]
    simp only [constSliceMOBS, pull_reassemble, pow_succ]

/-- Nilpotent `3 × 3` Boolean shift matrix entry function. -/
private def nilpFn : Fin 3 → Fin 3 → Bool :=
  fun r c ↦ (r.val == 0 && c.val == 1) || (r.val == 1 && c.val == 2)

/-- Idempotent rank-2 `3 × 3` Boolean matrix `diag(1, 1, 0)` entry function. -/
private def diag2Fn : Fin 3 → Fin 3 → Bool :=
  fun r c ↦ (r.val == 0 && c.val == 0) || (r.val == 1 && c.val == 1)

/-- Non-diagonal idempotent `3 × 3` Boolean matrix entry function with same row-span size as
`diag2Fn` but fewer telescoping solutions (`5` vs `8`). -/
private def nonDiagIdemFn : Fin 3 → Fin 3 → Bool :=
  fun r c ↦
    (r.val == 0 && c.val == 0) || (r.val == 1 && c.val == 1) ||
      (r.val == 2 && (c.val == 0 || c.val == 1))

private theorem mkBoolMat3_sq (f : Fin 3 → Fin 3 → Bool) :
    mkBoolMat3 f ^ 2 = mkBoolMat3 (boolMatMul3 f f) := by
  rw [sq, mkBoolMat3_mul]

private theorem mkBoolMat3_cube (f : Fin 3 → Fin 3 → Bool) :
    mkBoolMat3 f ^ 3 = mkBoolMat3 (boolMatMul3 (boolMatMul3 f f) f) := by
  rw [pow_succ, mkBoolMat3_sq, mkBoolMat3_mul]

private theorem diag2Fn_sq : boolMatMul3 diag2Fn diag2Fn = diag2Fn := by
  decide

private theorem nonDiagIdemFn_sq : boolMatMul3 nonDiagIdemFn nonDiagIdemFn = nonDiagIdemFn := by
  decide

private theorem card_leftEq_nilp_1 :
    Nat.card (leftEqSolutions (mkBoolMat3 nilpFn) (mkBoolMat3 nilpFn ^ 2)) = 8 := by
  rw [mkBoolMat3_sq, card_leftEqSolutions_mkBoolMat3]
  decide

private theorem card_leftEq_nilp_2 :
    Nat.card (leftEqSolutions (mkBoolMat3 nilpFn ^ 2) (mkBoolMat3 nilpFn ^ 3)) = 64 := by
  rw [mkBoolMat3_sq, mkBoolMat3_cube, card_leftEqSolutions_mkBoolMat3]
  decide

private theorem card_leftEq_nilp_rev :
    Nat.card (leftEqSolutions (mkBoolMat3 nilpFn ^ 2) (mkBoolMat3 nilpFn)) = 0 := by
  rw [mkBoolMat3_sq, card_leftEqSolutions_mkBoolMat3]
  decide

private theorem card_leftEq_diag2 :
    Nat.card (leftEqSolutions (mkBoolMat3 diag2Fn) (mkBoolMat3 diag2Fn)) = 8 := by
  rw [card_leftEqSolutions_mkBoolMat3]
  decide

private theorem card_leftEq_nonDiagIdem :
    Nat.card (leftEqSolutions (mkBoolMat3 nonDiagIdemFn) (mkBoolMat3 nonDiagIdemFn)) = 5 := by
  rw [card_leftEqSolutions_mkBoolMat3]
  decide

private theorem card_ideal_diag2 :
    Nat.card (leftPrincipalIdeal (mkBoolMat3 diag2Fn)) = 64 := by
  rw [card_leftPrincipalIdeal_bool, card_boolRowSpan_mkBoolMat3]
  decide

private theorem card_ideal_nonDiagIdem :
    Nat.card (leftPrincipalIdeal (mkBoolMat3 nonDiagIdemFn)) = 64 := by
  rw [card_leftPrincipalIdeal_bool, card_boolRowSpan_mkBoolMat3]
  decide

/-- Helper: telescoping solution count for `constSliceMOBS k a` at exponent `x`. -/
private theorem card_telescoping_constSlice {k : ℕ} (a : BoolMatrix 3) (σ : Equiv.Perm (Fin k))
    (x : ℕ) :
    Nat.card (telescopingSolutions (constSliceMOBS k a) (mobsPermMulAut 3 σ) x) =
      (Nat.card (leftEqSolutions (a ^ x) (a ^ (x + 1)))) ^ k := by
  rw [card_mobs_telescopingSolutions]
  have hterm : ∀ i : Fin k,
      Nat.card (singleBitTelescopingSolutions (constSliceMOBS k a) σ x i) =
        Nat.card (leftEqSolutions (a ^ x) (a ^ (x + 1))) := by
    intro i
    unfold singleBitTelescopingSolutions
    rw [revProd_constSliceMOBS, pull_mul, pull_mobsPermMulAut]
    simp only [constSliceMOBS, pull_reassemble, pow_succ]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Non-uniqueness of telescoping solutions in MOBS (`main.tex:85`):
for `n = 3, k = 2` and a nontrivial bit permutation `σ ≠ 1`, there exists a public matrix `M`
whose telescoping equality at `x = 1` has strictly more than one solution (`64 > 1`). -/
theorem exists_mobs_nonunique_telescoping_solutions :
    ∃ (M : MOBSMatrix 3 2) (σ : Equiv.Perm (Fin 2)), σ ≠ 1 ∧
      1 < Nat.card (telescopingSolutions M (mobsPermMulAut 3 σ) 1) := by
  refine ⟨constSliceMOBS 2 (mkBoolMat3 nilpFn), Equiv.swap 0 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    exact absurd h0 (by decide)
  · rw [card_telescoping_constSlice, pow_one, card_leftEq_nilp_1]
    omega

/-- Early-exponent dependence of telescoping solution counts (`main.tex:215`, footnote):
for `n = 3, k = 2` and a nontrivial bit permutation `σ ≠ 1`, there exists a public matrix `M`
whose telescoping solution count strictly increases between `x = 1` and `x = 2` (`64 < 4096`). -/
theorem exists_mobs_strict_growth_telescoping_solutions :
    ∃ (M : MOBSMatrix 3 2) (σ : Equiv.Perm (Fin 2)), σ ≠ 1 ∧
      Nat.card (telescopingSolutions M (mobsPermMulAut 3 σ) 1) <
        Nat.card (telescopingSolutions M (mobsPermMulAut 3 σ) 2) := by
  refine ⟨constSliceMOBS 2 (mkBoolMat3 nilpFn), Equiv.swap 0 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    exact absurd h0 (by decide)
  · rw [card_telescoping_constSlice, card_telescoping_constSlice, pow_one,
      card_leftEq_nilp_1, card_leftEq_nilp_2]
    omega

/-- Equal ideal size does not determine telescoping solution count (`main.tex:262`):
for `n = 3, k = 2` and a nontrivial permutation `σ ≠ 1`, there exist two MOBS matrices `M₁, M₂`
whose exchange values `A₁, A₂` at `x = 1` generate left principal ideals of the exact same size
(`4096`) while their telescoping equations have different numbers of solutions (`64 ≠ 25`). -/
theorem exists_mobs_same_ideal_diff_solutions :
    ∃ (M₁ M₂ : MOBSMatrix 3 2) (σ : Equiv.Perm (Fin 2)), σ ≠ 1 ∧
      Nat.card (leftPrincipalIdeal (revProd M₁ (mobsPermMulAut 3 σ) 1)) =
        Nat.card (leftPrincipalIdeal (revProd M₂ (mobsPermMulAut 3 σ) 1)) ∧
      Nat.card (telescopingSolutions M₁ (mobsPermMulAut 3 σ) 1) ≠
        Nat.card (telescopingSolutions M₂ (mobsPermMulAut 3 σ) 1) := by
  refine ⟨constSliceMOBS 2 (mkBoolMat3 diag2Fn), constSliceMOBS 2 (mkBoolMat3 nonDiagIdemFn),
    Equiv.swap 0 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    exact absurd h0 (by decide)
  · rw [revProd_one, revProd_one, card_leftPrincipalIdeal_mobs, card_leftPrincipalIdeal_mobs]
    simp only [constSliceMOBS, pull_reassemble, card_ideal_diag2, card_ideal_nonDiagIdem]
  · rw [card_telescoping_constSlice, card_telescoping_constSlice, pow_one, pow_one,
      mkBoolMat3_sq, mkBoolMat3_sq, diag2Fn_sq, nonDiagIdemFn_sq, card_leftEq_diag2,
      card_leftEq_nonDiagIdem]
    omega

/-- Existence of a non-degenerate regular `3 × 3` MOBS matrix (`main.tex:265`). -/
theorem exists_mobs_regular :
    ∃ (M : MOBSMatrix 3 2) (σ : Equiv.Perm (Fin 2)), σ ≠ 1 ∧
      IsRegular M (mobsPermMulAut 3 σ) 1 := by
  refine ⟨constSliceMOBS 2 (mkBoolMat3 diag2Fn), Equiv.swap 0 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    exact absurd h0 (by decide)
  · rw [isRegular_iff]
    have htel :
        telescopingSolutions (constSliceMOBS 2 (mkBoolMat3 diag2Fn))
            (mobsPermMulAut 3 (Equiv.swap 0 1)) 1 =
          leftEqSolutions
            (revProd (constSliceMOBS 2 (mkBoolMat3 diag2Fn))
              (mobsPermMulAut 3 (Equiv.swap 0 1)) 1)
            (mobsPermMulAut 3 (Equiv.swap 0 1)
              (revProd (constSliceMOBS 2 (mkBoolMat3 diag2Fn))
                (mobsPermMulAut 3 (Equiv.swap 0 1)) 1) *
              constSliceMOBS 2 (mkBoolMat3 diag2Fn)) := by
      ext Y
      simp only [mem_telescopingSolutions, mem_leftEqSolutions]
    have hfix :
        mobsPermMulAut 3 (Equiv.swap 0 1)
            (revProd (constSliceMOBS 2 (mkBoolMat3 diag2Fn))
              (mobsPermMulAut 3 (Equiv.swap 0 1)) 1) *
          constSliceMOBS 2 (mkBoolMat3 diag2Fn) =
        revProd (constSliceMOBS 2 (mkBoolMat3 diag2Fn))
          (mobsPermMulAut 3 (Equiv.swap 0 1)) 1 := by
      apply mobsMatrix_ext_pull
      intro i
      rw [revProd_one, pull_mul, pull_mobsPermMulAut]
      simp only [constSliceMOBS, pull_reassemble]
      rw [mkBoolMat3_mul, diag2Fn_sq]
    rw [htel, hfix]

/-- Existence of a non-degenerate non-regular `3 × 3` MOBS matrix (`main.tex:265`). -/
theorem exists_mobs_not_regular :
    ∃ (M : MOBSMatrix 3 2) (σ : Equiv.Perm (Fin 2)), σ ≠ 1 ∧
      ¬ IsRegular M (mobsPermMulAut 3 σ) 1 := by
  refine ⟨constSliceMOBS 2 (mkBoolMat3 nilpFn), Equiv.swap 0 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    exact absurd h0 (by decide)
  · rw [isRegular_iff, card_telescoping_constSlice, pow_one, card_leftEq_nilp_1]
    rw [card_leftEqSolutions_mobs]
    have hrev : ∀ i : Fin 2,
        Nat.card (leftEqSolutions
          (pull i (mobsPermMulAut 3 (Equiv.swap 0 1)
            (revProd (constSliceMOBS 2 (mkBoolMat3 nilpFn))
              (mobsPermMulAut 3 (Equiv.swap 0 1)) 1) *
            constSliceMOBS 2 (mkBoolMat3 nilpFn)))
          (pull i (revProd (constSliceMOBS 2 (mkBoolMat3 nilpFn))
            (mobsPermMulAut 3 (Equiv.swap 0 1)) 1))) = 0 := by
      intro i
      rw [revProd_one, pull_mul, pull_mobsPermMulAut]
      simp only [constSliceMOBS, pull_reassemble, ← sq]
      exact card_leftEq_nilp_rev
    simp only [hrev, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega

end Papers.arxiv_2111_05806

end
