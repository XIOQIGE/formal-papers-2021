module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Variable Reduction
   For Quadratic Unconstrained Binary Optimization", arXiv:2105.07032,
   https://arxiv.org/abs/2105.07032. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07032.Defs

/-!
# Bridging Lemmas for QUBO Slack-Variable Reduction (`arXiv:2105.07032v1`)

Connects the integer linear forms `intLinForm` and `linFormInt`, binary feasibility sets
`baseFeasibleSet` and `multiBaseFeasibleSet`, objective spread `quboSpread`, binary ancilla
integer values `exists_nat_binaryAncillaVal`, and constrained optimality/maximality
`IsConstrainedOptimal` / `IsConstrainedMaximal` (`ReducedSlacksv8.tex`, Sections 1–3) to the
canonical mixed-integer quadratic programming and QUBO APIs in `PaperLib`.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

section BinaryLinearForms

variable {m n : Type*} [Fintype n]

/-- On a binary vector `x ∈ {0, 1}^n`, the real inner product `intLinForm a x` agrees with the
real cast of the exact integer linear form `linFormInt a x`. -/
theorem intLinForm_eq_linFormInt (a : n → ℤ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    intLinForm a x = (linFormInt a x : ℝ) := by
  simp only [intLinForm_apply, linFormInt_apply, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For non-negative integer weights `a ≥ 0`, the integer linear form `linFormInt a x` is
non-negative for every `x : n → ℝ`. -/
theorem linFormInt_nonneg {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (x : n → ℝ) :
    0 ≤ linFormInt a x := by
  rw [linFormInt_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) ?_
  split_ifs <;> norm_num

/-- For non-negative integer weights `a ≥ 0` and a binary vector `x ∈ {0, 1}^n`, the real linear
form `intLinForm a x` is non-negative. -/
theorem intLinForm_nonneg_of_isBinaryVec {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) {x : n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    0 ≤ intLinForm a x := by
  rw [intLinForm_eq_linFormInt a hx]
  exact_mod_cast linFormInt_nonneg ha x

/-- For non-negative integer weights `a ≥ 0` and a binary vector `x ∈ {0, 1}^n`, `intLinForm a x`
is bounded above by the sum of the coefficients `∑ i, (a i : ℝ)`. -/
theorem intLinForm_le_sum_of_isBinaryVec {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) {x : n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    intLinForm a x ≤ ∑ i : n, (a i : ℝ) := by
  rw [intLinForm_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hai : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha i
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [h0, hai]
  · simp [h1]

/-- Characterization of membership in `baseFeasibleSet a b` via the integer linear form
`linFormInt a x`. -/
theorem mem_baseFeasibleSet_iff_linFormInt {a : n → ℤ} {b : ℤ} {x : n → ℝ} :
    x ∈ baseFeasibleSet a b ↔ UnitCommitment.IsBinaryVec x ∧ linFormInt a x ≤ b := by
  rw [mem_baseFeasibleSet_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [intLinForm_eq_linFormInt a hx] at hle
    exact Int.cast_le.mp hle
  · rw [intLinForm_eq_linFormInt a hx]
    exact Int.cast_le.mpr hle

/-- Characterization of membership in `multiBaseFeasibleSet A b` via `linFormInt`. -/
theorem mem_multiBaseFeasibleSet_iff_linFormInt {A : Matrix m n ℤ} {b : m → ℤ} {x : n → ℝ} :
    x ∈ multiBaseFeasibleSet A b ↔
      UnitCommitment.IsBinaryVec x ∧ ∀ i : m, linFormInt (A i) x ≤ b i := by
  rw [mem_multiBaseFeasibleSet_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, fun i ↦ ?_⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, fun i ↦ ?_⟩⟩
  · have hi := hle i
    rw [multiIntLinForm_apply, intLinForm_eq_linFormInt (A i) hx] at hi
    exact Int.cast_le.mp hi
  · rw [multiIntLinForm_apply, intLinForm_eq_linFormInt (A i) hx]
    exact Int.cast_le.mpr (hle i)

/-- For non-negative integer weights `a ≥ 0` and `b : ℕ`, membership `x ∈ baseFeasibleSet a b`
is equivalent to `x` being binary with `aᵀ x = k` for some natural number `k ≤ b`. -/
theorem mem_baseFeasibleSet_iff_exists_nat_le {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ)
    {x : n → ℝ} :
    x ∈ baseFeasibleSet a (b : ℤ) ↔
      UnitCommitment.IsBinaryVec x ∧ ∃ k : ℕ, k ≤ b ∧ intLinForm a x = (k : ℝ) := by
  rw [mem_baseFeasibleSet_iff_linFormInt]
  constructor
  · rintro ⟨hx, hle⟩
    have hnonneg : 0 ≤ linFormInt a x := linFormInt_nonneg ha x
    have htoNat : ((linFormInt a x).toNat : ℤ) = linFormInt a x := Int.toNat_of_nonneg hnonneg
    refine ⟨hx, (linFormInt a x).toNat, ?_, ?_⟩
    · exact Int.ofNat_le.mp (htoNat.symm ▸ hle)
    · rw [intLinForm_eq_linFormInt a hx, ← Int.cast_natCast, htoNat]
  · rintro ⟨hx, k, hk, hlin⟩
    refine ⟨hx, ?_⟩
    have hk_cast : (linFormInt a x : ℝ) = (k : ℝ) := by
      rw [← intLinForm_eq_linFormInt a hx, hlin]
    have hle_real : (linFormInt a x : ℝ) ≤ ((b : ℤ) : ℝ) := by
      rw [hk_cast]
      exact_mod_cast hk
    exact Int.cast_le.mp hle_real

end BinaryLinearForms

section BoxAugmentation

variable {m n : Type*}

/-- Linear constraint matrix augmenting `A : Matrix m n ℤ` with the lower-bound rows `-x_j ≤ 0`
and upper-bound rows `x_j ≤ 1` encoding the hypercube `[0, 1]^n`. -/
noncomputable def boxAugmentedMatrix (A : Matrix m n ℤ) : Matrix (m ⊕ n ⊕ n) n ℤ
  | Sum.inl r, j => A r j
  | Sum.inr (Sum.inl k), j => @ite ℤ (k = j) (Classical.propDecidable (k = j)) (-1) 0
  | Sum.inr (Sum.inr k), j => @ite ℤ (k = j) (Classical.propDecidable (k = j)) 1 0

/-- Definitional unfolding lemma for `boxAugmentedMatrix`. -/
lemma boxAugmentedMatrix_def (A : Matrix m n ℤ) :
    boxAugmentedMatrix A = fun i j ↦ match i with
      | Sum.inl r => A r j
      | Sum.inr (Sum.inl k) => @ite ℤ (k = j) (Classical.propDecidable (k = j)) (-1) 0
      | Sum.inr (Sum.inr k) => @ite ℤ (k = j) (Classical.propDecidable (k = j)) 1 0 := by
  ext i j
  rcases i with r | k | k <;> rfl

/-- Right-hand side vector matching `boxAugmentedMatrix A`: `b` on original rows, `0` on lower
bounds `-x_j ≤ 0`, and `1` on upper bounds `x_j ≤ 1`. -/
def boxAugmentedRhs (b : m → ℤ) : m ⊕ n ⊕ n → ℤ
  | Sum.inl r => b r
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Definitional unfolding lemma for `boxAugmentedRhs`. -/
lemma boxAugmentedRhs_def (b : m → ℤ) :
    boxAugmentedRhs (n := n) b = fun i ↦ match i with
      | Sum.inl r => b r
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _) => 1 := by
  ext i
  rcases i with r | _ | _ <;> rfl

@[simp]
lemma boxAugmentedMatrix_inl (A : Matrix m n ℤ) (r : m) (j : n) :
    boxAugmentedMatrix A (Sum.inl r) j = A r j := by
  unfold boxAugmentedMatrix; rfl

@[simp]
lemma boxAugmentedMatrix_inr_inl (A : Matrix m n ℤ) (k j : n) :
    boxAugmentedMatrix A (Sum.inr (Sum.inl k)) j =
      @ite ℤ (k = j) (Classical.propDecidable (k = j)) (-1) 0 := by
  unfold boxAugmentedMatrix; rfl

@[simp]
lemma boxAugmentedMatrix_inr_inr (A : Matrix m n ℤ) (k j : n) :
    boxAugmentedMatrix A (Sum.inr (Sum.inr k)) j =
      @ite ℤ (k = j) (Classical.propDecidable (k = j)) 1 0 := by
  unfold boxAugmentedMatrix; rfl

@[simp]
lemma boxAugmentedRhs_inl (b : m → ℤ) (r : m) :
    boxAugmentedRhs (n := n) b (Sum.inl r) = b r := by
  unfold boxAugmentedRhs; rfl

@[simp]
lemma boxAugmentedRhs_inr_inl (b : m → ℤ) (k : n) :
    boxAugmentedRhs (n := n) b (Sum.inr (Sum.inl k)) = 0 := by
  unfold boxAugmentedRhs; rfl

@[simp]
lemma boxAugmentedRhs_inr_inr (b : m → ℤ) (k : n) :
    boxAugmentedRhs (n := n) b (Sum.inr (Sum.inr k)) = 1 := by
  unfold boxAugmentedRhs; rfl

end BoxAugmentation

section MixedIntAndQuboBridges

variable {m n : Type*} [Fintype n]

/-- `Optimization.mixedIntQuadObj Q 0 x` agrees with `Optimization.Qubo.quboObj Q 0 0 x`. -/
theorem mixedIntQuadObj_zero_eq_quboObj (Q : Matrix n n ℝ) (x : n → ℝ) :
    Optimization.mixedIntQuadObj Q 0 x = Optimization.Qubo.quboObj Q 0 0 x := by
  rw [PaperLib.Optimization.mixedIntQuadObj_zero_lin]
  simp [Optimization.Qubo.quboObj_apply]

/-- Bridge between `multiBaseFeasibleSet A b` and `Optimization.mixedIntFeasibleSet` with all
variables constrained to be integers (`S = Set.univ`) and bounded in `[0, 1]^n`. -/
theorem mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ)
    (x : n → ℝ) :
    x ∈ multiBaseFeasibleSet A b ↔
      x ∈ Optimization.mixedIntFeasibleSet (A.map Int.cast) Set.univ (fun i ↦ (b i : ℝ)) ∧
        ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_multiBaseFeasibleSet_iff, Optimization.mem_mixedIntFeasibleSet_iff]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨⟨fun i ↦ hle i, fun i _ ↦ ?_⟩, fun i ↦ ?_⟩
    · rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    · rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
      · simp [h0]
      · simp [h1]
  · rintro ⟨⟨hle, hint⟩, hbox⟩
    refine ⟨(UnitCommitment.isBinaryVec_iff x).mpr fun i ↦ ?_, fun i ↦ hle i⟩
    rcases hint i (Set.mem_univ i) with ⟨z, hz⟩
    rcases hbox i with ⟨h0, h1⟩
    rw [← hz] at h0 h1
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hz_cases : z = 0 ∨ z = 1 := by omega
    rcases hz_cases with rfl | rfl
    · left; simpa using hz.symm
    · right; simpa using hz.symm

private lemma boxAugmented_mulVec_inl (A : Matrix m n ℤ) (x : n → ℝ) (r : m) :
    ((boxAugmentedMatrix A).map Int.cast *ᵥ x) (Sum.inl r) = (A.map Int.cast *ᵥ x) r := by
  simp [Matrix.mulVec, dotProduct]

private lemma sum_ite_eq_single_univ {α : Type*} [Fintype α] (k : α) (f : α → ℝ) :
    (∑ j : α, @ite ℝ (k = j) (Classical.propDecidable (k = j)) (f j) 0) = f k := by
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · split_ifs with h
    · exact absurd h hj.symm
    · rfl
  · split_ifs with h
    · rfl
    · exact absurd rfl h

private lemma boxAugmented_mulVec_inr_inl (A : Matrix m n ℤ) (x : n → ℝ) (k : n) :
    ((boxAugmentedMatrix A).map Int.cast *ᵥ x) (Sum.inr (Sum.inl k)) = -x k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, boxAugmentedMatrix_inr_inl,
    Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul]
  exact sum_ite_eq_single_univ k (fun j ↦ -x j)

private lemma boxAugmented_mulVec_inr_inr (A : Matrix m n ℤ) (x : n → ℝ) (k : n) :
    ((boxAugmentedMatrix A).map Int.cast *ᵥ x) (Sum.inr (Sum.inr k)) = x k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, boxAugmentedMatrix_inr_inr,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
  exact sum_ite_eq_single_univ k x

/-- Exact set equality between `multiBaseFeasibleSet A b` and the mixed-integer feasible set of
the box-augmented linear system `(boxAugmentedMatrix A, boxAugmentedRhs b)` with `S = Set.univ`. -/
theorem multiBaseFeasibleSet_eq_mixedIntFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ) :
    multiBaseFeasibleSet A b =
      Optimization.mixedIntFeasibleSet
        ((boxAugmentedMatrix A).map Int.cast) Set.univ (fun i ↦ (boxAugmentedRhs b i : ℝ)) := by
  ext x
  rw [mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet,
    Optimization.mem_mixedIntFeasibleSet_iff, Optimization.mem_mixedIntFeasibleSet_iff]
  constructor
  · rintro ⟨⟨hle, hint⟩, hbox⟩
    refine ⟨fun i ↦ ?_, hint⟩
    dsimp only
    rcases i with r | k | k
    · rw [boxAugmented_mulVec_inl, boxAugmentedRhs_inl]; exact hle r
    · rw [boxAugmented_mulVec_inr_inl, boxAugmentedRhs_inr_inl, Int.cast_zero, neg_nonpos]
      exact (hbox k).1
    · rw [boxAugmented_mulVec_inr_inr, boxAugmentedRhs_inr_inr, Int.cast_one]
      exact (hbox k).2
  · rintro ⟨hle, hint⟩
    refine ⟨⟨fun r ↦ ?_, hint⟩, fun k ↦ ⟨?_, ?_⟩⟩
    · have hr := hle (Sum.inl r); dsimp only at hr
      rwa [boxAugmented_mulVec_inl, boxAugmentedRhs_inl] at hr
    · have hk := hle (Sum.inr (Sum.inl k)); dsimp only at hk
      rwa [boxAugmented_mulVec_inr_inl, boxAugmentedRhs_inr_inl, Int.cast_zero, neg_nonpos] at hk
    · have hk := hle (Sum.inr (Sum.inr k)); dsimp only at hk
      rwa [boxAugmented_mulVec_inr_inr, boxAugmentedRhs_inr_inr, Int.cast_one] at hk

/-- Exact equivalence between `IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar` and
membership in `Optimization.mixedIntQuadOptSet` for the box-augmented linear system. -/
theorem isConstrainedOptimal_iff_mem_mixedIntQuadOptSet (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℤ) (xStar : n → ℝ) :
    IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar ↔
      xStar ∈ Optimization.mixedIntQuadOptSet Q
        ((boxAugmentedMatrix A).map Int.cast) Set.univ 0
        (fun i ↦ (boxAugmentedRhs b i : ℝ)) := by
  rw [isConstrainedOptimal_iff, Optimization.mem_mixedIntQuadOptSet_iff_isLeast,
    ← multiBaseFeasibleSet_eq_mixedIntFeasibleSet]
  refine ⟨fun ⟨hxStar, hmin⟩ ↦ ⟨hxStar, ⟨xStar, hxStar, rfl⟩, ?_⟩,
    fun ⟨hxStar, _, hlow⟩ ↦ ⟨hxStar, fun x hx ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mixedIntQuadObj_zero_eq_quboObj, mixedIntQuadObj_zero_eq_quboObj]
    exact hmin x hx
  · rw [← mixedIntQuadObj_zero_eq_quboObj, ← mixedIntQuadObj_zero_eq_quboObj]
    exact hlow ⟨x, hx, rfl⟩

/-- Any optimizer in `Optimization.mixedIntQuadOptSet Q (A.map Int.cast) Set.univ 0`
that lies in `[0, 1]^n` is constrained-optimal on `multiBaseFeasibleSet A b`. -/
theorem isConstrainedOptimal_of_mem_mixedIntQuadOptSet (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℤ) (xStar : n → ℝ)
    (hopt : xStar ∈ Optimization.mixedIntQuadOptSet Q
      (A.map Int.cast) Set.univ 0 (fun i ↦ (b i : ℝ)))
    (hbox : ∀ i, 0 ≤ xStar i ∧ xStar i ≤ 1) :
    IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar := by
  rw [Optimization.mem_mixedIntQuadOptSet_iff_isLeast] at hopt
  rw [isConstrainedOptimal_iff]
  refine ⟨(mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet A b xStar).mpr ⟨hopt.1, hbox⟩, ?_⟩
  intro x hx
  have hx' : x ∈ Optimization.mixedIntFeasibleSet (A.map Int.cast) Set.univ (fun i ↦ (b i : ℝ)) :=
    ((mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet A b x).mp hx).1
  rw [← mixedIntQuadObj_zero_eq_quboObj, ← mixedIntQuadObj_zero_eq_quboObj]
  exact hopt.2.2 ⟨x, hx', rfl⟩

/-- When the integer feasible set `Optimization.mixedIntFeasibleSet (A.map Int.cast) Set.univ`
is already contained in `[0, 1]^n`, constrained QUBO optimality on `multiBaseFeasibleSet A b`
coincides directly with membership in `Optimization.mixedIntQuadOptSet` for `(A, b)`. -/
theorem isConstrainedOptimal_iff_mem_mixedIntQuadOptSet_of_box (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℤ) (xStar : n → ℝ)
    (hbox : ∀ y ∈ Optimization.mixedIntFeasibleSet
      (A.map Int.cast) Set.univ (fun i ↦ (b i : ℝ)), ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar ↔
      xStar ∈ Optimization.mixedIntQuadOptSet Q
        (A.map Int.cast) Set.univ 0 (fun i ↦ (b i : ℝ)) ∧
        ∀ i, 0 ≤ xStar i ∧ xStar i ≤ 1 := by
  refine ⟨fun hopt ↦ ?_, fun ⟨hopt, hstar⟩ ↦
    isConstrainedOptimal_of_mem_mixedIntQuadOptSet Q A b xStar hopt hstar⟩
  rw [isConstrainedOptimal_iff] at hopt
  rcases (mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet A b xStar).mp hopt.1 with
    ⟨hxStar_feas, hxStar_box⟩
  refine ⟨Optimization.mem_mixedIntQuadOptSet_iff_isLeast.mpr
    ⟨hxStar_feas, ⟨xStar, hxStar_feas, rfl⟩, ?_⟩, hxStar_box⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy_mem : y ∈ multiBaseFeasibleSet A b :=
    (mem_multiBaseFeasibleSet_iff_mem_mixedIntFeasibleSet A b y).mpr ⟨hy, hbox y hy⟩
  rw [mixedIntQuadObj_zero_eq_quboObj, mixedIntQuadObj_zero_eq_quboObj]
  exact hopt.2 y hy_mem

/-- Unconstrained QUBO optimality `Optimization.Qubo.IsQUBOMinSol Q 0 0 xStar` is equivalent to
constrained optimality on the full binary hypercube `{x | UnitCommitment.IsBinaryVec x}`. -/
theorem isQUBOMinSol_iff_isConstrainedOptimal_univ (Q : Matrix n n ℝ) (xStar : n → ℝ) :
    Optimization.Qubo.IsQUBOMinSol Q 0 0 xStar ↔
      IsConstrainedOptimal Q {x | UnitCommitment.IsBinaryVec x} xStar := by
  rw [Optimization.Qubo.isQUBOMinSol_iff, isConstrainedOptimal_iff]
  simp only [Set.mem_ofPred_eq]

/-- Constrained QUBO maximization optimality: `xStar ∈ S` maximizes
`Optimization.Qubo.quboObj Q 0 0` over `S`. -/
def IsConstrainedMaximal (Q : Matrix n n ℝ) (S : Set (n → ℝ)) (xStar : n → ℝ) : Prop :=
  xStar ∈ S ∧ IsMaxOn (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) S xStar

/-- Definitional unfolding lemma for `IsConstrainedMaximal`. -/
lemma isConstrainedMaximal_def (Q : Matrix n n ℝ) (S : Set (n → ℝ)) (xStar : n → ℝ) :
    IsConstrainedMaximal Q S xStar =
      (xStar ∈ S ∧ IsMaxOn (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) S xStar) := by
  unfold IsConstrainedMaximal; rfl

/-- Pointwise inequality characterization of `IsConstrainedMaximal`. -/
@[simp, grind =]
lemma isConstrainedMaximal_iff {Q : Matrix n n ℝ} {S : Set (n → ℝ)} {xStar : n → ℝ} :
    IsConstrainedMaximal Q S xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, Optimization.Qubo.quboObj Q 0 0 x ≤
        Optimization.Qubo.quboObj Q 0 0 xStar := by
  unfold IsConstrainedMaximal
  rw [isMaxOn_iff]

/-- Maximizing `xᵀ Q x` over `S` is equivalent to minimizing `xᵀ (-Q) x` over `S`
(`ReducedSlacksv8.tex`, line 186). -/
theorem isConstrainedMaximal_iff_isConstrainedOptimal_neg
    (Q : Matrix n n ℝ) (S : Set (n → ℝ)) (xStar : n → ℝ) :
    IsConstrainedMaximal Q S xStar ↔ IsConstrainedOptimal (-Q) S xStar := by
  rw [isConstrainedMaximal_iff, isConstrainedOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [Optimization.Qubo.quboObj_apply, Matrix.neg_mulVec, dotProduct_neg,
    zero_dotProduct, add_zero, neg_le_neg_iff]

end MixedIntAndQuboBridges

section SpreadAndExistence

/-- Any `m`-bit binary ancilla vector `s` decodes via `Optimization.Qubo.binaryAncillaVal` to the
real cast of a natural number `N : ℕ`. -/
theorem exists_nat_binaryAncillaVal {m : ℕ} {s : Fin m → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) :
    ∃ N : ℕ, Optimization.Qubo.binaryAncillaVal s = (N : ℝ) := by
  classical
  refine ⟨∑ k : Fin m, 2 ^ (k : ℕ) * if s k = 1 then 1 else 0, ?_⟩
  rw [Optimization.Qubo.binaryAncillaVal_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (UnitCommitment.isBinaryVec_iff s).mp hs k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The set of binary vectors `{x : n → ℝ | UnitCommitment.IsBinaryVec x}` is finite when
`Finite n`. -/
theorem finite_isBinaryVec {n : Type*} [Finite n] :
    ({x : n → ℝ | UnitCommitment.IsBinaryVec x}).Finite := by
  exact UnitCommitment.finite_isBinaryVec

/-- The set of binary vectors `{x : n → ℝ | UnitCommitment.IsBinaryVec x}` is always nonempty
(inhabited by `0`). -/
theorem nonempty_isBinaryVec {n : Type*} : ({x : n → ℝ | UnitCommitment.IsBinaryVec x}).Nonempty :=
  ⟨0, UnitCommitment.isBinaryVec_zero⟩

variable {m n : Type*} [Fintype n]

/-- The QUBO objective spread `quboSpread Q` is non-negative. -/
theorem quboSpread_nonneg (Q : Matrix n n ℝ) : 0 ≤ quboSpread Q := by
  rw [quboSpread_def]
  have hfin := finite_isBinaryVec (n := n).image (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x)
  have hne := nonempty_isBinaryVec (n := n).image (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x)
  exact sub_nonneg.mpr (csInf_le_csSup hne hfin.bddBelow hfin.bddAbove)

/-- For any two binary vectors `x₁, x₂ ∈ {0, 1}^n`, the objective difference
`x₁ᵀ Q x₁ - x₂ᵀ Q x₂` is bounded above by `quboSpread Q`. -/
theorem quboObj_sub_le_quboSpread (Q : Matrix n n ℝ) {x₁ x₂ : n → ℝ}
    (hx₁ : UnitCommitment.IsBinaryVec x₁) (hx₂ : UnitCommitment.IsBinaryVec x₂) :
    Optimization.Qubo.quboObj Q 0 0 x₁ - Optimization.Qubo.quboObj Q 0 0 x₂ ≤ quboSpread Q := by
  rw [quboSpread_def]
  set S := (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) '' {x | UnitCommitment.IsBinaryVec x}
  have hfin : S.Finite := finite_isBinaryVec.image _
  have hsup : Optimization.Qubo.quboObj Q 0 0 x₁ ≤ sSup S :=
    le_csSup hfin.bddAbove ⟨x₁, hx₁, rfl⟩
  have hinf : sInf S ≤ Optimization.Qubo.quboObj Q 0 0 x₂ :=
    csInf_le hfin.bddBelow ⟨x₂, hx₂, rfl⟩
  linarith

/-- The zero vector `0 : n → ℝ` belongs to `baseFeasibleSet a b` whenever `0 ≤ b`. -/
theorem zero_mem_baseFeasibleSet_of_nonneg (a : n → ℤ) {b : ℤ} (hb : 0 ≤ b) :
    (0 : n → ℝ) ∈ baseFeasibleSet a b := by
  rw [mem_baseFeasibleSet_iff]
  refine ⟨UnitCommitment.isBinaryVec_zero, ?_⟩
  simp only [intLinForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact_mod_cast hb

/-- Every nonempty subset `S ⊆ {x : n → ℝ | UnitCommitment.IsBinaryVec x}` attains a constrained
QUBO minimum. -/
theorem exists_isConstrainedOptimal_of_subset_binary (Q : Matrix n n ℝ) {S : Set (n → ℝ)}
    (hsub : S ⊆ {x | UnitCommitment.IsBinaryVec x}) (hne : S.Nonempty) :
    ∃ xStar, IsConstrainedOptimal Q S xStar := by
  have hfin : S.Finite := finite_isBinaryVec.subset hsub
  obtain ⟨x₀, hx₀⟩ := hne
  have hF_ne : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
  obtain ⟨xStar, hxStarF, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) hF_ne
  refine ⟨xStar, isConstrainedOptimal_iff.mpr ⟨hfin.mem_toFinset.mp hxStarF, fun x hx ↦ ?_⟩⟩
  exact hmin x (hfin.mem_toFinset.mpr hx)

/-- If `baseFeasibleSet a b` is nonempty, there exists a constrained optimal binary solution
`xStar` minimizing `xᵀ Q x` over `baseFeasibleSet a b`. -/
theorem exists_isConstrainedOptimal_of_nonempty (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ)
    (hne : (baseFeasibleSet a b).Nonempty) :
    ∃ xStar, IsConstrainedOptimal Q (baseFeasibleSet a b) xStar :=
  exists_isConstrainedOptimal_of_subset_binary Q (fun _ hx ↦ hx.1) hne

/-- If `multiBaseFeasibleSet A b` is nonempty, there exists a constrained optimal binary solution
`xStar` minimizing `xᵀ Q x` over `multiBaseFeasibleSet A b`. -/
theorem exists_isConstrainedOptimal_multi_of_nonempty (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℤ) (hne : (multiBaseFeasibleSet A b).Nonempty) :
    ∃ xStar, IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar :=
  exists_isConstrainedOptimal_of_subset_binary Q (fun _ hx ↦ hx.1) hne

end SpreadAndExistence

end Papers.arxiv_2105_07032
