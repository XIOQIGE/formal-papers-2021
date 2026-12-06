module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2106_00293.Factorization
public import Papers.arxiv_2106_00293.MMUAlgorithm

/-!
# KKT Optimality Conditions and Fixed Points of the MMU Algorithm

This module formalizes the Karush-Kuhn-Tucker (KKT) optimality theory for the convex quadratic SDP
subproblem and the full PSD factorization problem, together with the fixed-point characterization of
the Matrix Multiplicative Update (MMU) algorithm from Section 4 and Appendix B of Soh and
Varvitsiotis (`arXiv:2106.00293v1`) under standard Lean axioms:

1. **Convex Quadratic SDP Subproblem KKT Optimality & Positive-Definite Complementary Slackness**:
   primal-dual KKT predicate `IsSubproblemKKT`, stationary-point predicate `IsSubproblemStationary`,
   global optimality equivalence `exists_isSubproblemKKT_iff_isMinOn_psdCone` on
   `ProperCone.psdCone κ`, complementary slackness vanishing
   `eq_zero_of_posDef_of_trace_mul_eq_zero`, and reduction to stationarity
   `isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef` for positive definite variables, together
   with gradient and unconstrained symmetric minimization characterizations
   `isSubproblemStationary_iff_subproblemGrad_eq_zero` and
   `isSubproblemStationary_iff_isMinOn_symm`.
2. **Full PSD Factorization Primal-Dual and Positive-Definite KKT Conditions**: primal-dual KKT
   predicate `IsPSDFactorizationDualKKT` and reduced positive-definite KKT predicate
   `IsPSDFactorizationKKT`, transpose symmetry, positive-definite dual-multiplier vanishing
   `isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef`, blockwise global optimality
   characterization `exists_dual_kkt_iff_blockwise_isMinOn_psdCone`, partial-gradient zero
   equivalence `isPSDFactorizationKKT_iff_partial_subproblemGrad_eq_zero`, and exact-factorization
   KKT sufficiency `isPSDFactorizationKKT_of_trace_mul_eq`.
3. **MMU Fixed-Point Characterization**: single-column Riccati fixed-point optimality
   `kkt_actualresult` and sharp two-way equivalence
   `mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix` for nonempty measurement families, together
   with the alternating MMU fixed-point theorem `fixedpointsthm` and sharp two-way equivalence
   `mmuAltStep_eq_self_iff_isPSDFactorizationKKT`.
4. **Concrete Non-Commutative `Fin 2` Positive-Definite Fixed-Point Witness**: explicit
   non-commuting `2 × 2` positive definite factors `kktWitnessA`, `kktWitnessB` and entrywise
   strictly positive data matrix `kktWitnessX` witnessing
   `exists_noncomm_posDef_fixedPoint_and_kkt_fin_two`.

## Main declarations

- **Subproblem KKT and stationarity**:
  `Papers.arxiv_2106_00293.IsSubproblemKKT`,
  `Papers.arxiv_2106_00293.IsSubproblemStationary`,
  `Papers.arxiv_2106_00293.exists_isSubproblemKKT_iff_isMinOn_psdCone`,
  `Papers.arxiv_2106_00293.eq_zero_of_posDef_of_trace_mul_eq_zero`,
  `Papers.arxiv_2106_00293.isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef`,
  `Papers.arxiv_2106_00293.isSubproblemStationary_iff_subproblemGrad_eq_zero`,
  `Papers.arxiv_2106_00293.isSubproblemStationary_iff_isMinOn_symm`.
- **Full PSD factorization KKT**:
  `Papers.arxiv_2106_00293.IsPSDFactorizationDualKKT`,
  `Papers.arxiv_2106_00293.IsPSDFactorizationKKT`,
  `Papers.arxiv_2106_00293.isPSDFactorizationKKT_transpose`,
  `Papers.arxiv_2106_00293.isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef`,
  `Papers.arxiv_2106_00293.exists_dual_kkt_iff_blockwise_isMinOn_psdCone`,
  `Papers.arxiv_2106_00293.isPSDFactorizationKKT_iff_partial_subproblemGrad_eq_zero`.
- **Fixed-point theorems**:
  `Papers.arxiv_2106_00293.ne_zero_of_posDef_eq_mmuStep`,
  `Papers.arxiv_2106_00293.kkt_actualresult`,
  `Papers.arxiv_2106_00293.mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix`,
  `Papers.arxiv_2106_00293.fixedpointsthm`,
  `Papers.arxiv_2106_00293.mmuAltStep_eq_self_iff_isPSDFactorizationKKT`,
  `Papers.arxiv_2106_00293.mmuAltStep_eq_self_iff_blockwise_isMinOn_psdCone`.
- **Concrete non-commutative witness**:
  `Papers.arxiv_2106_00293.kktWitnessA`, `Papers.arxiv_2106_00293.kktWitnessB`,
  `Papers.arxiv_2106_00293.kktWitnessX`,
  `Papers.arxiv_2106_00293.exists_noncomm_posDef_fixedPoint_and_kkt_fin_two`.

## Source correspondence

- Section 4 (`sec_kkt_CURRENT.tex`, ``, ``): primal-dual KKT conditions
  `IsPSDFactorizationDualKKT`, positive-definite complementary slackness reduction
  `isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef`, and reduced KKT system
  `IsPSDFactorizationKKT` (using the $i$-th row slice `rowVec X i` matching Algorithm 1 in
  `sec_framework_CURRENT.tex` line 152, written $X_{:i}$ on lines 8 and 27 of
  `sec_kkt_CURRENT.tex`).
- Section 4 (`sec_kkt_CURRENT.tex`, ``): Theorem 2 (`fixedpointsthm`) and
  sharp equivalence `mmuAltStep_eq_self_iff_isPSDFactorizationKKT`.
- Appendix B (`sec_domination.tex`, ``): Lemma 4 (`kkt_actualresult`)
  and sharp single-column fixed-point characterization
  `mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators Gradient

namespace Papers.arxiv_2106_00293

private lemma subproblemLoss_add_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B D : Matrix κ κ ℝ) (t : ℝ) :
    subproblemLoss A x (B + t • D) =
      subproblemLoss A x B + t * (2 * ((normalMatrix A B - adjointMatrix A x) * D).trace) +
        t ^ 2 * ∑ i, (A i * D).trace ^ 2 := by
  rw [subproblemLoss_taylor A x B (B + t • D), add_sub_cancel_left, subproblemGrad_def,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  have hq : ∑ i, (A i * (t • D)).trace ^ 2 = t ^ 2 * ∑ i, (A i * D).trace ^ 2 := by
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hq]
  change subproblemLoss A x B + 2 * (t * ((normalMatrix A B - adjointMatrix A x) * D).trace) +
    t ^ 2 * ∑ i, (A i * D).trace ^ 2 = _
  ring

private lemma nonneg_of_forall_pos_add_sq_nonneg {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ t * b + t ^ 2 * c) : 0 ≤ b := by
  by_contra! hb
  let t : ℝ := (-b) / (2 * (c + 1))
  have ht : 0 < t := div_pos (neg_pos.mpr hb) (by linarith)
  have hle : 0 ≤ b + t * c := nonneg_of_mul_nonneg_right (by linarith [h t ht]) ht
  have htc : t * c ≤ (-b) / 2 := by
    have h1 : t * c ≤ t * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h2 : t * (c + 1) = (-b) / 2 := by dsimp only [t]; field_simp
    linarith
  linarith

private lemma nonpos_of_forall_pos_le_half_neg_add_sq_nonneg {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → 0 ≤ -t * b + t ^ 2 * c) : b ≤ 0 := by
  by_contra! hb
  let t : ℝ := min (1 / 2) (b / (2 * (c + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hb (by linarith))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bd : t ≤ b / (2 * (c + 1)) := min_le_right _ _
  have hle : 0 ≤ -b + t * c := nonneg_of_mul_nonneg_right (by linarith [h t ht ht_half]) ht
  have htc : t * c ≤ b / 2 := by
    have h1 : t * c ≤ (b / (2 * (c + 1))) * (c + 1) :=
      mul_le_mul ht_bd (by linarith) hc (by positivity)
    have h2 : (b / (2 * (c + 1))) * (c + 1) = b / 2 := by field_simp
    linarith
  linarith

private lemma forall_le_iff_sum_le {ι α : Type*} [Fintype ι]
    (s : ι → Set α) (f : ι → α → ℝ) (x : ι → α) (hx : ∀ i, x i ∈ s i) :
    (∀ i, ∀ z ∈ s i, f i (x i) ≤ f i z) ↔
      ∀ x' : ι → α, (∀ i, x' i ∈ s i) → ∑ i, f i (x i) ≤ ∑ i, f i (x' i) := by
  classical
  refine ⟨fun h x' hx' ↦ Finset.sum_le_sum fun i _ ↦ h i (x' i) (hx' i), fun h i z hz ↦ ?_⟩
  let x' : ι → α := Function.update x i z
  have hx' : ∀ k, x' k ∈ s k := fun k ↦ by
    rcases eq_or_ne k i with rfl | hne
    · simpa [x'] using hz
    · simpa [x', hne] using hx k
  have hle := h x' hx'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
  have hsum : ∑ k ∈ Finset.univ.erase i, f k (x' k) = ∑ k ∈ Finset.univ.erase i, f k (x k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [x', Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hxi : x' i = z := Function.update_self i z x
  rw [hsum, hxi] at hle
  exact le_of_add_le_add_right hle

/-! ### 1. Convex Quadratic SDP Subproblem KKT Optimality and Complementary Slackness -/

/-- Primal-dual Karush-Kuhn-Tucker (KKT) conditions for minimizing the quadratic SDP subproblem
`Z ↦ subproblemLoss A x Z` over the positive semidefinite cone at primal matrix `B` and dual
multiplier `-Λ ∈ 𝕊₊^κ`: `B ⪰ 0`, `-Λ ⪰ 0`, `tr(B Λ) = 0`, and
`adjointMatrix A x - normalMatrix A B = Λ`. -/
def IsSubproblemKKT {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B Λ : Matrix κ κ ℝ) : Prop :=
  B.PosSemidef ∧ (-Λ).PosSemidef ∧ (B * Λ).trace = 0 ∧
    adjointMatrix A x - normalMatrix A B = Λ

/-- Definitional equality for `IsSubproblemKKT`. -/
lemma isSubproblemKKT_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B Λ : Matrix κ κ ℝ) :
    IsSubproblemKKT A x B Λ =
      (B.PosSemidef ∧ (-Λ).PosSemidef ∧ (B * Λ).trace = 0 ∧
        adjointMatrix A x - normalMatrix A B = Λ) := rfl

/-- Characterization of `IsSubproblemKKT`. -/
@[simp, grind =] lemma isSubproblemKKT_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ} :
    IsSubproblemKKT A x B Λ ↔
      B.PosSemidef ∧ (-Λ).PosSemidef ∧ (B * Λ).trace = 0 ∧
        adjointMatrix A x - normalMatrix A B = Λ := .rfl

/-- Primal positive semidefiniteness from `IsSubproblemKKT`. -/
theorem IsSubproblemKKT.posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : B.PosSemidef := h.1

/-- Dual positive semidefiniteness `(-Λ).PosSemidef` from `IsSubproblemKKT`. -/
theorem IsSubproblemKKT.neg_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : (-Λ).PosSemidef := h.2.1

/-- Complementary slackness `(B * Λ).trace = 0` from `IsSubproblemKKT`. -/
theorem IsSubproblemKKT.trace_mul_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : (B * Λ).trace = 0 := h.2.2.1

/-- Stationarity multiplier equation `adjointMatrix A x - normalMatrix A B = Λ` from
`IsSubproblemKKT`. -/
theorem IsSubproblemKKT.eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : adjointMatrix A x - normalMatrix A B = Λ := h.2.2.2

/-- Symmetry of the primal matrix `B` in `IsSubproblemKKT`. -/
theorem IsSubproblemKKT.isSymm {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : B.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.posSemidef.isHermitian

/-- Symmetry of the dual matrix `Λ` in `IsSubproblemKKT`. -/
theorem IsSubproblemKKT.isSymm_dual {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ}
    (h : IsSubproblemKKT A x B Λ) : Λ.IsSymm := by
  have hneg : (-Λ).IsSymm := Matrix.isHermitian_iff_isSymm.mp h.neg_posSemidef.isHermitian
  simpa using hneg.neg

/-- Reduced first-order stationarity condition `adjointMatrix A x = normalMatrix A B` for the
single-column quadratic SDP subproblem. -/
def IsSubproblemStationary {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) : Prop :=
  adjointMatrix A x = normalMatrix A B

/-- Definitional equality for `IsSubproblemStationary`. -/
lemma isSubproblemStationary_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) :
    IsSubproblemStationary A x B = (adjointMatrix A x = normalMatrix A B) := rfl

/-- Characterization of `IsSubproblemStationary`. -/
@[simp, grind =] lemma isSubproblemStationary_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} :
    IsSubproblemStationary A x B ↔ adjointMatrix A x = normalMatrix A B := .rfl

/-- Unpacks `IsSubproblemStationary` as `adjointMatrix A x = normalMatrix A B`. -/
theorem IsSubproblemStationary.eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ}
    (h : IsSubproblemStationary A x B) : adjointMatrix A x = normalMatrix A B := h

/-- Subproblem stationarity holds if and only if the matrix gradient `subproblemGrad A x B`
vanishes. -/
theorem isSubproblemStationary_iff_subproblemGrad_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} :
    IsSubproblemStationary A x B ↔ subproblemGrad A x B = 0 := by
  rw [isSubproblemStationary_iff, subproblemGrad_def]
  constructor
  · intro h
    rw [← h, sub_self, smul_zero]
  · intro h
    have hsub : normalMatrix A B - adjointMatrix A x = 0 := by
      ext p q
      have hpq : (2 • (normalMatrix A B - adjointMatrix A x)) p q = (0 : Matrix κ κ ℝ) p q :=
        congrFun (congrFun h p) q
      simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.zero_apply] at hpq ⊢
      linarith
    exact (sub_eq_zero.mp hsub).symm

/-- For symmetric `A i`, subproblem stationarity at `B : Matrix.SymmFrobenius κ` is equivalent to
vanishing of the Hilbert-space gradient of `Z ↦ subproblemLoss A x Z.toMatrix` at `B`. -/
theorem isSubproblemStationary_iff_gradient_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    {x : EuclideanSpace ℝ ι} {B : Matrix.SymmFrobenius κ} :
    IsSubproblemStationary A x B.toMatrix ↔
      ∇ (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix) B = 0 := by
  rw [isSubproblemStationary_iff_subproblemGrad_eq_zero, ← gradient_subproblemLoss hA x B,
    Matrix.SymmFrobenius.toMatrix_eq_zero_iff]

/-- For symmetric `A i` and `B`, `IsSubproblemStationary A x B` holds if and only if `B` minimizes
`subproblemLoss A x` over all symmetric matrices. -/
theorem isSubproblemStationary_iff_isMinOn_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.IsSymm) :
    IsSubproblemStationary A x B ↔
      ∀ Z, Z.IsSymm → subproblemLoss A x B ≤ subproblemLoss A x Z := by
  refine ⟨fun hstat Z _ ↦ ?_, fun hmin ↦ ?_⟩
  · have hgrad0 : subproblemGrad A x B = 0 :=
      isSubproblemStationary_iff_subproblemGrad_eq_zero.mp hstat
    rw [subproblemLoss_taylor A x B Z, hgrad0, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (A i * (Z - B)).trace]
  · let S : Matrix κ κ ℝ := normalMatrix A B - adjointMatrix A x
    have hS_symm : S.IsSymm := (isSymm_normalMatrix hA B).sub (isSymm_adjointMatrix hA x)
    let Ss : Matrix.SymmFrobenius κ := Matrix.SymmFrobenius.ofIsSymm S hS_symm
    have hSS_tr : (S * S).trace = 0 := by
      have hnn : 0 ≤ (S * S).trace := by
        rw [← Matrix.SymmFrobenius.toMatrix_ofIsSymm S hS_symm,
          ← Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
        exact sq_nonneg _
      refine le_antisymm ?_ hnn
      have hle0 : 2 * (S * S).trace ≤ 0 := by
        refine nonpos_of_forall_pos_le_half_neg_add_sq_nonneg
          (c := ∑ i, (A i * S).trace ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t _ _ ↦ ?_
        have hle := hmin (B + (-t) • S) (hB.add (hS_symm.smul (-t)))
        rw [subproblemLoss_add_smul] at hle
        change subproblemLoss A x B ≤
          subproblemLoss A x B + (-t) * (2 * (S * S).trace) +
            (-t) ^ 2 * ∑ i, (A i * S).trace ^ 2 at hle
        linarith
      linarith
    have hnorm0 : ‖Ss‖ ^ 2 = 0 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hSS_tr]
    have hSs0 : Ss = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hS0 : S = 0 := by
      simpa only [Ss, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_zero] using
        congrArg Matrix.SymmFrobenius.toMatrix hSs0
    exact (sub_eq_zero.mp hS0).symm

/-- On `Matrix.SymmFrobenius κ`, subproblem stationarity is equivalent to unconstrained global
minimization of `Z ↦ subproblemLoss A x Z.toMatrix`. -/
theorem isSubproblemStationary_iff_isMinOn_symmFrobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    {x : EuclideanSpace ℝ ι} {B : Matrix.SymmFrobenius κ} :
    IsSubproblemStationary A x B.toMatrix ↔
      IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix) Set.univ B := by
  rw [isSubproblemStationary_iff_isMinOn_symm hA B.isSymm_toMatrix]
  refine ⟨fun h Z _ ↦ h Z.toMatrix Z.isSymm_toMatrix, fun h Z hZ ↦ ?_⟩
  have hmem := h (Set.mem_univ (Matrix.SymmFrobenius.ofIsSymm Z hZ))
  change subproblemLoss A x B.toMatrix ≤
    subproblemLoss A x (Matrix.SymmFrobenius.ofIsSymm Z hZ).toMatrix at hmem
  rwa [Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hmem

/-- **Subproblem KKT global optimality equivalence**: for symmetric `A i` and symmetric matrix
`B : Matrix.SymmFrobenius κ`, there exists a dual multiplier `Λ` satisfying `IsSubproblemKKT A x
B.toMatrix Λ` if and only if `B` belongs to `ProperCone.psdCone κ` and globally minimizes
`Z ↦ subproblemLoss A x Z.toMatrix` over `ProperCone.psdCone κ`. -/
theorem exists_isSubproblemKKT_iff_isMinOn_psdCone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ ι)
    (B : Matrix.SymmFrobenius κ) :
    (∃ Λ, IsSubproblemKKT A x B.toMatrix Λ) ↔
      B ∈ ProperCone.psdCone κ ∧
        IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
          (ProperCone.psdCone κ) B := by
  let S : Matrix κ κ ℝ := normalMatrix A B.toMatrix - adjointMatrix A x
  have hS_symm : S.IsSymm := (isSymm_normalMatrix hA B.toMatrix).sub (isSymm_adjointMatrix hA x)
  refine ⟨fun ⟨Λ, hB_psd, hnegΛ, htr, hΛ_eq⟩ ↦ ?_, fun ⟨hB_mem, hmin⟩ ↦ ?_⟩
  · have hS_eq : S = -Λ := by rw [← hΛ_eq, neg_sub]
    have hS_psd : S.PosSemidef := hS_eq ▸ hnegΛ
    have hSB_tr : (S * B.toMatrix).trace = 0 := by
      rw [Matrix.trace_mul_comm, hS_eq, Matrix.mul_neg, Matrix.trace_neg, htr, neg_zero]
    refine ⟨ProperCone.mem_psdCone_iff.mpr hB_psd, fun Z hZ_mem ↦ ?_⟩
    have hZ_psd : Z.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hZ_mem
    change subproblemLoss A x B.toMatrix ≤ subproblemLoss A x Z.toMatrix
    rw [subproblemLoss_taylor A x B.toMatrix Z.toMatrix]
    have hlin : (subproblemGrad A x B.toMatrix * (Z.toMatrix - B.toMatrix)).trace =
        2 * (S * Z.toMatrix).trace := by
      rw [subproblemGrad_def, Matrix.smul_mul, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]
      change 2 * (S * (Z.toMatrix - B.toMatrix)).trace = 2 * (S * Z.toMatrix).trace
      rw [Matrix.mul_sub, Matrix.trace_sub, hSB_tr, sub_zero]
    have hSZ_nn : 0 ≤ (S * Z.toMatrix).trace := hS_psd.trace_mul_nonneg hZ_psd
    have hquad_nn : 0 ≤ ∑ i, (A i * (Z.toMatrix - B.toMatrix)).trace ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  · have hB_psd : B.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hB_mem
    have hS_psd : S.PosSemidef := by
      rw [hS_symm.posSemidef_iff_forall_trace_mul_nonneg]
      intro D hD
      have h2 : 0 ≤ 2 * (S * D).trace := by
        refine nonneg_of_forall_pos_add_sq_nonneg (c := ∑ i, (A i * D).trace ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t ht ↦ ?_
        let Ds : Matrix.SymmFrobenius κ :=
          Matrix.SymmFrobenius.ofIsSymm D (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian)
        let Z : Matrix.SymmFrobenius κ := B + t • Ds
        have hZ_mem : Z ∈ ProperCone.psdCone κ := by
          rw [ProperCone.mem_psdCone_iff]
          simpa only [Z, Ds, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using
            hB_psd.add (hD.smul ht.le)
        have hle := hmin hZ_mem
        change subproblemLoss A x B.toMatrix ≤ subproblemLoss A x Z.toMatrix at hle
        have hZ_eq : Z.toMatrix = B.toMatrix + t • D := by simp [Z, Ds]
        rw [hZ_eq, subproblemLoss_add_smul] at hle
        change subproblemLoss A x B.toMatrix ≤
          subproblemLoss A x B.toMatrix + t * (2 * (S * D).trace) +
            t ^ 2 * ∑ i, (A i * D).trace ^ 2 at hle
        linarith
      linarith
    have hBS_tr : (B.toMatrix * S).trace = 0 := by
      refine le_antisymm ?_ (hB_psd.trace_mul_nonneg hS_psd)
      have h2 : 2 * (S * B.toMatrix).trace ≤ 0 := by
        refine nonpos_of_forall_pos_le_half_neg_add_sq_nonneg
          (c := ∑ i, (A i * B.toMatrix).trace ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t _ ht_half ↦ ?_
        let Z : Matrix.SymmFrobenius κ := (1 - t) • B
        have hZ_mem : Z ∈ ProperCone.psdCone κ :=
          (ProperCone.psdCone κ).smul_mem hB_mem (by linarith)
        have hle := hmin hZ_mem
        change subproblemLoss A x B.toMatrix ≤ subproblemLoss A x Z.toMatrix at hle
        have hZ_eq : Z.toMatrix = B.toMatrix + (-t) • B.toMatrix := by
          ext p q
          simp only [Z, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hZ_eq, subproblemLoss_add_smul] at hle
        change subproblemLoss A x B.toMatrix ≤
          subproblemLoss A x B.toMatrix + (-t) * (2 * (S * B.toMatrix).trace) +
            (-t) ^ 2 * ∑ i, (A i * B.toMatrix).trace ^ 2 at hle
        linarith
      rw [Matrix.trace_mul_comm]
      linarith
    refine ⟨-S, hB_psd, ?_, ?_, ?_⟩
    · rwa [neg_neg]
    · rw [Matrix.mul_neg, Matrix.trace_neg, hBS_tr, neg_zero]
    · rw [neg_sub]

/-- Any global minimizer `B ∈ ProperCone.psdCone κ` of `Z ↦ subproblemLoss A x Z.toMatrix` satisfies
`IsSubproblemKKT` with canonical dual multiplier `adjointMatrix A x - normalMatrix A B.toMatrix`. -/
theorem isSubproblemKKT_of_isMinOn_psdCone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ ι)
    {B : Matrix.SymmFrobenius κ} (hB : B ∈ ProperCone.psdCone κ)
    (hmin : IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
      (ProperCone.psdCone κ) B) :
    IsSubproblemKKT A x B.toMatrix (adjointMatrix A x - normalMatrix A B.toMatrix) := by
  obtain ⟨Λ, hKKT⟩ := (exists_isSubproblemKKT_iff_isMinOn_psdCone hA x B).mpr ⟨hB, hmin⟩
  have hΛ : Λ = adjointMatrix A x - normalMatrix A B.toMatrix := hKKT.eq.symm
  rwa [hΛ] at hKKT

/-- Any primal-dual KKT pair for the convex quadratic SDP subproblem yields a global minimizer over
`ProperCone.psdCone κ`. -/
theorem isMinOn_psdCone_of_isSubproblemKKT {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) {x : EuclideanSpace ℝ ι}
    {B : Matrix.SymmFrobenius κ} {Λ : Matrix κ κ ℝ} (h : IsSubproblemKKT A x B.toMatrix Λ) :
    IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
      (ProperCone.psdCone κ) B :=
  ((exists_isSubproblemKKT_iff_isMinOn_psdCone hA x B).mp ⟨Λ, h⟩).2

/-- **Complementary slackness vanishing**: if `B` is positive definite, `M` is positive
semidefinite, and `tr(B M) = 0`, then `M = 0`. -/
theorem eq_zero_of_posDef_of_trace_mul_eq_zero {κ : Type*} [Fintype κ]
    {B M : Matrix κ κ ℝ} (hB : B.PosDef) (hM : M.PosSemidef) (htr : (B * M).trace = 0) :
    M = 0 := by
  classical
  have hBM : B * M = 0 := (hB.posSemidef.trace_mul_eq_zero_iff hM).mp htr
  let _ : Invertible B := hB.isUnit.invertible
  calc M
      = (B⁻¹ * B) * M := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = B⁻¹ * (B * M) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hBM, Matrix.mul_zero]

private lemma eq_zero_of_posDef_of_neg_posSemidef_of_trace_mul_eq_zero {κ : Type*} [Fintype κ]
    {B M : Matrix κ κ ℝ} (hB : B.PosDef) (hM : (-M).PosSemidef) (htr : (B * M).trace = 0) :
    M = 0 := by
  have htr' : (B * (-M)).trace = 0 := by rw [Matrix.mul_neg, Matrix.trace_neg, htr, neg_zero]
  exact neg_eq_zero.mp (eq_zero_of_posDef_of_trace_mul_eq_zero hB hM htr')

/-- For positive definite `B`, `IsSubproblemKKT A x B Λ` reduces to `Λ = 0` and the first-order
stationarity equation `IsSubproblemStationary A x B`. -/
theorem isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B Λ : Matrix κ κ ℝ} (hB : B.PosDef) :
    IsSubproblemKKT A x B Λ ↔ Λ = 0 ∧ IsSubproblemStationary A x B := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hΛ0 : Λ = 0 :=
      eq_zero_of_posDef_of_neg_posSemidef_of_trace_mul_eq_zero hB h.neg_posSemidef
        h.trace_mul_eq_zero
    have heq := h.eq
    rw [hΛ0, sub_eq_zero] at heq
    exact ⟨hΛ0, heq⟩
  · rintro ⟨rfl, hstat⟩
    refine ⟨hB.posSemidef, ?_, by simp, ?_⟩
    · simpa only [neg_zero] using (Matrix.PosSemidef.zero : (0 : Matrix κ κ ℝ).PosSemidef)
    · exact sub_eq_zero.mpr hstat

/-- When `B` is positive definite, `IsSubproblemKKT A x B 0` is equivalent to
`IsSubproblemStationary A x B`. -/
theorem isSubproblemKKT_zero_iff_stationary_of_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.PosDef) :
    IsSubproblemKKT A x B 0 ↔ IsSubproblemStationary A x B := by
  rw [isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef hB]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-! ### 2. Full PSD Factorization Primal-Dual and Positive-Definite KKT Conditions -/

/-- Primal-dual Karush-Kuhn-Tucker (KKT) optimality conditions for the full PSD factorization
optimization problem `min ∑_{i,j} (X i j - tr(A i * B j))^2` over `A i, B j ∈ 𝕊₊^κ`, with dual
multipliers `-M i, -Λ j ∈ 𝕊₊^κ`. -/
def IsPSDFactorizationDualKKT {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A M : m → Matrix κ κ ℝ) (B Λ : n → Matrix κ κ ℝ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
    (∀ i, (-M i).PosSemidef) ∧ (∀ j, (-Λ j).PosSemidef) ∧
    (∀ i, (A i * M i).trace = 0) ∧ (∀ j, (B j * Λ j).trace = 0) ∧
    (∀ i, adjointMatrix B (rowVec X i) - normalMatrix B (A i) = M i) ∧
    (∀ j, adjointMatrix A (colVec X j) - normalMatrix A (B j) = Λ j)

/-- Definitional equality for `IsPSDFactorizationDualKKT`. -/
lemma isPSDFactorizationDualKKT_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A M : m → Matrix κ κ ℝ) (B Λ : n → Matrix κ κ ℝ) :
    IsPSDFactorizationDualKKT X A M B Λ =
      ((∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
        (∀ i, (-M i).PosSemidef) ∧ (∀ j, (-Λ j).PosSemidef) ∧
        (∀ i, (A i * M i).trace = 0) ∧ (∀ j, (B j * Λ j).trace = 0) ∧
        (∀ i, adjointMatrix B (rowVec X i) - normalMatrix B (A i) = M i) ∧
        (∀ j, adjointMatrix A (colVec X j) - normalMatrix A (B j) = Λ j)) := rfl

/-- Characterization of `IsPSDFactorizationDualKKT`. -/
@[simp, grind =] lemma isPSDFactorizationDualKKT_iff
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A M : m → Matrix κ κ ℝ} {B Λ : n → Matrix κ κ ℝ} :
    IsPSDFactorizationDualKKT X A M B Λ ↔
      (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
        (∀ i, (-M i).PosSemidef) ∧ (∀ j, (-Λ j).PosSemidef) ∧
        (∀ i, (A i * M i).trace = 0) ∧ (∀ j, (B j * Λ j).trace = 0) ∧
        (∀ i, adjointMatrix B (rowVec X i) - normalMatrix B (A i) = M i) ∧
        (∀ j, adjointMatrix A (colVec X j) - normalMatrix A (B j) = Λ j) := .rfl

/-- Decomposition of `IsPSDFactorizationDualKKT` into row-wise and column-wise subproblem KKT
conditions. -/
theorem isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A M : m → Matrix κ κ ℝ} {B Λ : n → Matrix κ κ ℝ} :
    IsPSDFactorizationDualKKT X A M B Λ ↔
      (∀ i, IsSubproblemKKT B (rowVec X i) (A i) (M i)) ∧
        (∀ j, IsSubproblemKKT A (colVec X j) (B j) (Λ j)) := by
  simp only [isPSDFactorizationDualKKT_iff, isSubproblemKKT_iff, forall_and]
  tauto

/-- Transpose symmetry of `IsPSDFactorizationDualKKT`. -/
theorem isPSDFactorizationDualKKT_transpose {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A M : m → Matrix κ κ ℝ} {B Λ : n → Matrix κ κ ℝ} :
    IsPSDFactorizationDualKKT Xᵀ B Λ A M ↔ IsPSDFactorizationDualKKT X A M B Λ := by
  simp only [isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT, rowVec_transpose,
    colVec_transpose]
  exact and_comm

/-- Reduced KKT optimality system for positive definite factors `(A, B)`:
`adjointMatrix B (rowVec X i) = normalMatrix B (A i)` for all `i` and
`adjointMatrix A (colVec X j) = normalMatrix A (B j)` for all `j`. -/
def IsPSDFactorizationKKT {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) : Prop :=
  (∀ i, adjointMatrix B (rowVec X i) = normalMatrix B (A i)) ∧
    (∀ j, adjointMatrix A (colVec X j) = normalMatrix A (B j))

/-- Definitional equality for `IsPSDFactorizationKKT`. -/
lemma isPSDFactorizationKKT_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    IsPSDFactorizationKKT X A B =
      ((∀ i, adjointMatrix B (rowVec X i) = normalMatrix B (A i)) ∧
        (∀ j, adjointMatrix A (colVec X j) = normalMatrix A (B j))) := rfl

/-- Characterization of `IsPSDFactorizationKKT`. -/
@[simp, grind =] lemma isPSDFactorizationKKT_iff
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ} :
    IsPSDFactorizationKKT X A B ↔
      (∀ i, adjointMatrix B (rowVec X i) = normalMatrix B (A i)) ∧
        (∀ j, adjointMatrix A (colVec X j) = normalMatrix A (B j)) := .rfl

/-- Decomposition of `IsPSDFactorizationKKT` into row-wise and column-wise subproblem stationarity
conditions. -/
theorem isPSDFactorizationKKT_iff_forall_isSubproblemStationary
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ} :
    IsPSDFactorizationKKT X A B ↔
      (∀ i, IsSubproblemStationary B (rowVec X i) (A i)) ∧
        (∀ j, IsSubproblemStationary A (colVec X j) (B j)) := Iff.rfl

/-- Transpose symmetry of `IsPSDFactorizationKKT`. -/
theorem isPSDFactorizationKKT_transpose {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ} :
    IsPSDFactorizationKKT Xᵀ B A ↔ IsPSDFactorizationKKT X A B := by
  simp only [isPSDFactorizationKKT_iff, rowVec_transpose, colVec_transpose]
  exact and_comm

/-- For positive definite factor families `A i` and `B j`, the primal-dual KKT conditions
`IsPSDFactorizationDualKKT X A M B Λ` hold if and only if all dual multipliers vanish and
`IsPSDFactorizationKKT X A B` holds. -/
theorem isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A M : m → Matrix κ κ ℝ} {B Λ : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef) :
    IsPSDFactorizationDualKKT X A M B Λ ↔
      (∀ i, M i = 0) ∧ (∀ j, Λ j = 0) ∧ IsPSDFactorizationKKT X A B := by
  rw [isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT,
    isPSDFactorizationKKT_iff_forall_isSubproblemStationary]
  simp only [fun i ↦ isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef
    (A := B) (x := rowVec X i) (Λ := M i) (hA i),
    fun j ↦ isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef
    (A := A) (x := colVec X j) (Λ := Λ j) (hB j),
    forall_and]
  tauto

/-- For positive definite `A i` and `B j`, `IsPSDFactorizationDualKKT X A 0 B 0` is equivalent to
`IsPSDFactorizationKKT X A B`. -/
theorem isPSDFactorizationDualKKT_zero_iff_kkt_of_posDef
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef) :
    IsPSDFactorizationDualKKT X A 0 B 0 ↔ IsPSDFactorizationKKT X A B := by
  rw [isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef hA hB]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, h⟩⟩

/-- Separable subproblem-optimality characterization of primal-dual KKT points for symmetric factor
families `A : m → Matrix.SymmFrobenius κ` and `B : n → Matrix.SymmFrobenius κ`. -/
theorem exists_dual_kkt_iff_forall_isMinOn_psdCone
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix.SymmFrobenius κ) (B : n → Matrix.SymmFrobenius κ) :
    (∃ M Λ, IsPSDFactorizationDualKKT X (fun i ↦ (A i).toMatrix) M (fun j ↦ (B j).toMatrix) Λ) ↔
      (∀ i, A i ∈ ProperCone.psdCone κ ∧
        IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦
            subproblemLoss (fun j ↦ (B j).toMatrix) (rowVec X i) Z.toMatrix)
          (ProperCone.psdCone κ) (A i)) ∧
      (∀ j, B j ∈ ProperCone.psdCone κ ∧
        IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦
            subproblemLoss (fun i ↦ (A i).toMatrix) (colVec X j) Z.toMatrix)
          (ProperCone.psdCone κ) (B j)) := by
  have hB_symm : ∀ j, (B j).toMatrix.IsSymm := fun j ↦ (B j).isSymm_toMatrix
  have hA_symm : ∀ i, (A i).toMatrix.IsSymm := fun i ↦ (A i).isSymm_toMatrix
  have hsplit :
      (∃ M Λ, IsPSDFactorizationDualKKT X (fun i ↦ (A i).toMatrix) M
          (fun j ↦ (B j).toMatrix) Λ) ↔
        (∃ M : m → Matrix κ κ ℝ,
          ∀ i, IsSubproblemKKT (fun j ↦ (B j).toMatrix) (rowVec X i) (A i).toMatrix (M i)) ∧
        (∃ Λ : n → Matrix κ κ ℝ,
          ∀ j, IsSubproblemKKT (fun i ↦ (A i).toMatrix) (colVec X j) (B j).toMatrix (Λ j)) :=
    ⟨fun ⟨M, Λ, h⟩ ↦
        ⟨⟨M, (isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT.mp h).1⟩,
          ⟨Λ, (isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT.mp h).2⟩⟩,
      fun ⟨⟨M, hM⟩, ⟨Λ, hΛ⟩⟩ ↦
        ⟨M, Λ, isPSDFactorizationDualKKT_iff_forall_isSubproblemKKT.mpr ⟨hM, hΛ⟩⟩⟩
  have hskA : (∃ M : m → Matrix κ κ ℝ,
      ∀ i, IsSubproblemKKT (fun j ↦ (B j).toMatrix) (rowVec X i) (A i).toMatrix (M i)) ↔
      ∀ i, ∃ Mᵢ, IsSubproblemKKT (fun j ↦ (B j).toMatrix) (rowVec X i) (A i).toMatrix Mᵢ :=
    Classical.skolem.symm
  have hskB : (∃ Λ : n → Matrix κ κ ℝ,
      ∀ j, IsSubproblemKKT (fun i ↦ (A i).toMatrix) (colVec X j) (B j).toMatrix (Λ j)) ↔
      ∀ j, ∃ Λⱼ, IsSubproblemKKT (fun i ↦ (A i).toMatrix) (colVec X j) (B j).toMatrix Λⱼ :=
    Classical.skolem.symm
  rw [hsplit, hskA, hskB]
  simp only [fun i ↦ exists_isSubproblemKKT_iff_isMinOn_psdCone hB_symm (rowVec X i) (A i),
    fun j ↦ exists_isSubproblemKKT_iff_isMinOn_psdCone hA_symm (colVec X j) (B j)]

/-- **Blockwise PSD optimality equivalence for full primal-dual KKT points**: symmetric factor
families `A` and `B` admit dual multipliers `(M, Λ)` satisfying `IsPSDFactorizationDualKKT` if and
only if `A` and `B` lie in `ProperCone.psdCone κ` and each block globally minimizes
`psdFactorizationLoss` over the PSD cone with the other block held fixed. -/
theorem exists_dual_kkt_iff_blockwise_isMinOn_psdCone
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix.SymmFrobenius κ) (B : n → Matrix.SymmFrobenius κ) :
    (∃ M Λ, IsPSDFactorizationDualKKT X (fun i ↦ (A i).toMatrix) M (fun j ↦ (B j).toMatrix) Λ) ↔
      (∀ i, A i ∈ ProperCone.psdCone κ) ∧ (∀ j, B j ∈ ProperCone.psdCone κ) ∧
        IsMinOn (fun A' : m → Matrix.SymmFrobenius κ ↦
            psdFactorizationLoss X (fun i ↦ (A' i).toMatrix) (fun j ↦ (B j).toMatrix))
          {A' | ∀ i, A' i ∈ ProperCone.psdCone κ} A ∧
        IsMinOn (fun B' : n → Matrix.SymmFrobenius κ ↦
            psdFactorizationLoss X (fun i ↦ (A i).toMatrix) (fun j ↦ (B' j).toMatrix))
          {B' | ∀ j, B' j ∈ ProperCone.psdCone κ} B := by
  rw [exists_dual_kkt_iff_forall_isMinOn_psdCone]
  simp only [forall_and]
  have hrow_sum :
      (fun A' : m → Matrix.SymmFrobenius κ ↦
          psdFactorizationLoss X (fun i ↦ (A' i).toMatrix) (fun j ↦ (B j).toMatrix)) =
        fun A' ↦ ∑ i, subproblemLoss (fun j ↦ (B j).toMatrix) (rowVec X i) (A' i).toMatrix :=
    funext fun A' ↦ psdFactorizationLoss_eq_sum_subproblemLoss_row X _ _
  have hcol_sum :
      (fun B' : n → Matrix.SymmFrobenius κ ↦
          psdFactorizationLoss X (fun i ↦ (A i).toMatrix) (fun j ↦ (B' j).toMatrix)) =
        fun B' ↦ ∑ j, subproblemLoss (fun i ↦ (A i).toMatrix) (colVec X j) (B' j).toMatrix :=
    funext fun B' ↦ psdFactorizationLoss_eq_sum_subproblemLoss_col X _ _
  have hrow_iff :
      ((∀ i, A i ∈ ProperCone.psdCone κ) ∧
        ∀ i, IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦
            subproblemLoss (fun j ↦ (B j).toMatrix) (rowVec X i) Z.toMatrix)
          (ProperCone.psdCone κ) (A i)) ↔
      (∀ i, A i ∈ ProperCone.psdCone κ) ∧
        IsMinOn (fun A' : m → Matrix.SymmFrobenius κ ↦
            psdFactorizationLoss X (fun i ↦ (A' i).toMatrix) (fun j ↦ (B j).toMatrix))
          {A' | ∀ i, A' i ∈ ProperCone.psdCone κ} A := by
    refine and_congr_right fun hA_mem ↦ ?_
    rw [hrow_sum]
    exact forall_le_iff_sum_le (fun _ ↦ (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)))
      (fun i Z ↦ subproblemLoss (fun j ↦ (B j).toMatrix) (rowVec X i) Z.toMatrix) A hA_mem
  have hcol_iff :
      ((∀ j, B j ∈ ProperCone.psdCone κ) ∧
        ∀ j, IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦
            subproblemLoss (fun i ↦ (A i).toMatrix) (colVec X j) Z.toMatrix)
          (ProperCone.psdCone κ) (B j)) ↔
      (∀ j, B j ∈ ProperCone.psdCone κ) ∧
        IsMinOn (fun B' : n → Matrix.SymmFrobenius κ ↦
            psdFactorizationLoss X (fun i ↦ (A i).toMatrix) (fun j ↦ (B' j).toMatrix))
          {B' | ∀ j, B' j ∈ ProperCone.psdCone κ} B := by
    refine and_congr_right fun hB_mem ↦ ?_
    rw [hcol_sum]
    exact forall_le_iff_sum_le (fun _ ↦ (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)))
      (fun j Z ↦ subproblemLoss (fun i ↦ (A i).toMatrix) (colVec X j) Z.toMatrix) B hB_mem
  rw [hrow_iff, hcol_iff]
  tauto

/-- Reduced KKT stationarity `IsPSDFactorizationKKT X A B` holds if and only if all row and
column partial subproblem gradients vanish. -/
theorem isPSDFactorizationKKT_iff_partial_subproblemGrad_eq_zero
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    IsPSDFactorizationKKT X A B ↔
      (∀ i, subproblemGrad B (rowVec X i) (A i) = 0) ∧
        (∀ j, subproblemGrad A (colVec X j) (B j) = 0) := by
  rw [isPSDFactorizationKKT_iff_forall_isSubproblemStationary]
  simp only [isSubproblemStationary_iff_subproblemGrad_eq_zero]

/-- For symmetric factor families `A i` and `B j`, `IsPSDFactorizationKKT X A B` holds if and only
if each block globally minimizes `psdFactorizationLoss` over all symmetric matrix families with the
other block held fixed. -/
theorem isPSDFactorizationKKT_iff_blockwise_isMinOn_symm
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ j, (B j).IsSymm) :
    IsPSDFactorizationKKT X A B ↔
      (∀ A' : m → Matrix κ κ ℝ, (∀ i, (A' i).IsSymm) →
        psdFactorizationLoss X A B ≤ psdFactorizationLoss X A' B) ∧
      (∀ B' : n → Matrix κ κ ℝ, (∀ j, (B' j).IsSymm) →
        psdFactorizationLoss X A B ≤ psdFactorizationLoss X A B') := by
  rw [isPSDFactorizationKKT_iff_forall_isSubproblemStationary]
  simp only [fun i ↦ isSubproblemStationary_iff_isMinOn_symm hB (hA i),
    fun j ↦ isSubproblemStationary_iff_isMinOn_symm hA (hB j)]
  have hrow := forall_le_iff_sum_le (fun _ ↦ {M : Matrix κ κ ℝ | M.IsSymm})
    (fun i Z ↦ subproblemLoss B (rowVec X i) Z) A hA
  have hcol := forall_le_iff_sum_le (fun _ ↦ {M : Matrix κ κ ℝ | M.IsSymm})
    (fun j Z ↦ subproblemLoss A (colVec X j) Z) B hB
  simp only [Set.mem_ofPred_eq, ← psdFactorizationLoss_eq_sum_subproblemLoss_row,
    ← psdFactorizationLoss_eq_sum_subproblemLoss_col] at hrow hcol
  exact and_congr hrow hcol

/-- Any exact trace factorization `(A i * B j).trace = X i j` satisfies the reduced KKT
conditions `IsPSDFactorizationKKT X A B`. -/
theorem isPSDFactorizationKKT_of_trace_mul_eq
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (htr : ∀ i j, (A i * B j).trace = X i j) :
    IsPSDFactorizationKKT X A B := by
  rw [isPSDFactorizationKKT_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [adjointMatrix_def, normalMatrix_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rowVec_apply, Matrix.trace_mul_comm (B j) (A i), htr i j]
  · rw [adjointMatrix_def, normalMatrix_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [colVec_apply, htr i j]

/-- Vanishing full squared loss `psdFactorizationLoss X A B = 0` implies
`IsPSDFactorizationKKT X A B`. -/
theorem isPSDFactorizationKKT_of_psdFactorizationLoss_eq_zero
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hloss : psdFactorizationLoss X A B = 0) :
    IsPSDFactorizationKKT X A B :=
  isPSDFactorizationKKT_of_trace_mul_eq (psdFactorizationLoss_eq_zero_iff.mp hloss)

/-! ### 3. Fixed-Point Characterization of the MMU Algorithm -/

/-- When the matrix dimension `κ` is nonempty, any positive definite fixed point `B = mmuStep A x B`
forces `x ≠ 0` (covering, in particular, nonnegative vectors `x ∈ ℝ₊^ι` and positive definite
matrices `A i`). -/
theorem ne_zero_of_posDef_eq_mmuStep {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {A : ι → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ}
    (hB : B.PosDef) (hfp : B = mmuStep A x B) : x ≠ 0 := by
  intro hx0
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [hx0, mmuStep_zero] at hfp
  have hpos := hB.diag_pos (i := k₀)
  rw [hfp] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- **Single-column MMU fixed-point optimality**: for positive definite matrices `A i` and `B`, any
fixed point `B = mmuStep A x B` satisfies the normal-equation stationarity condition
`adjointMatrix A x = normalMatrix A B` (holding for arbitrary `x : EuclideanSpace ℝ ι` and
arbitrary finite index types `ι` and `κ`). -/
theorem kkt_actualresult {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.PosDef)
    (hfp : B = mmuStep A x B) :
    adjointMatrix A x = normalMatrix A B := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · ext p; exact isEmptyElim p
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    obtain ⟨k₀⟩ := hκ
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, mmuStep_zero] at hfp
    have hpos := hB.diag_pos (i := k₀)
    rw [hfp] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · have : Nonempty ι := hι
    rw [← mmuQuadOp_mmuStep hA hB x, ← hfp, mmuQuadOp_self hA hB]

/-- **Sharp single-column MMU fixed-point equivalence**: for nonempty measurement index `ι` and
positive definite `A i` and `B`, `mmuStep A x B = B` holds if and only if
`adjointMatrix A x = normalMatrix A B` (the assumption `[Nonempty ι]` is essential when `ι` is
empty and `κ` is nonempty, where `adjointMatrix A x = 0 = normalMatrix A B` holds while
`mmuStep A x B = 0 ≠ B`). -/
theorem mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.PosDef) :
    mmuStep A x B = B ↔ adjointMatrix A x = normalMatrix A B := by
  refine ⟨fun hfp ↦ kkt_actualresult hA hB hfp.symm, fun heq ↦ ?_⟩
  rw [mmuStep_def, heq, mmuWeight_mul_normalMatrix_mul_mmuWeight hA hB]

/-- Single-column fixed-point equivalence stated in terms of `IsSubproblemStationary`. -/
theorem mmuStep_eq_self_iff_isSubproblemStationary
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.PosDef) :
    mmuStep A x B = B ↔ IsSubproblemStationary A x B :=
  mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix hA hB

/-- For nonempty `ι` and positive definite `A i` and `B`, `B` is a fixed point of `mmuStep A x` if
and only if `B` globally minimizes `subproblemLoss A x` over all symmetric matrices. -/
theorem mmuStep_eq_self_iff_isMinOn_symm
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {x : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ} (hB : B.PosDef) :
    mmuStep A x B = B ↔ ∀ Z, Z.IsSymm → subproblemLoss A x B ≤ subproblemLoss A x Z := by
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  rw [mmuStep_eq_self_iff_isSubproblemStationary hA hB,
    isSubproblemStationary_iff_isMinOn_symm hA_symm hB_symm]

/-- For nonempty `ι`, positive definite `A i`, and `B : Matrix.SymmFrobenius κ` with
`B.toMatrix.PosDef`, `B.toMatrix` is a fixed point of `mmuStep A x` if and only if `B` globally
minimizes `Z ↦ subproblemLoss A x Z.toMatrix` over `ProperCone.psdCone κ`. -/
theorem mmuStep_eq_self_iff_isMinOn_psdCone
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef)
    {x : EuclideanSpace ℝ ι} {B : Matrix.SymmFrobenius κ} (hB : B.toMatrix.PosDef) :
    mmuStep A x B.toMatrix = B.toMatrix ↔
      IsMinOn (fun Z : Matrix.SymmFrobenius κ ↦ subproblemLoss A x Z.toMatrix)
        (ProperCone.psdCone κ) B := by
  have hA_symm : ∀ i, (A i).IsSymm := fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian
  rw [mmuStep_eq_self_iff_isSubproblemStationary hA hB,
    ← isSubproblemKKT_zero_iff_stationary_of_posDef hB]
  refine ⟨fun h0 ↦ isMinOn_psdCone_of_isSubproblemKKT hA_symm h0, fun hmin ↦ ?_⟩
  obtain ⟨Λ, hKKT⟩ := (exists_isSubproblemKKT_iff_isMinOn_psdCone hA_symm x B).mpr
    ⟨ProperCone.mem_psdCone_iff.mpr hB.posSemidef, hmin⟩
  have hΛ0 := (isSubproblemKKT_iff_eq_zero_and_stationary_of_posDef hB).mp hKKT
  rwa [hΛ0.1] at hKKT

/-- **Alternating MMU fixed-point KKT theorem**: any pair of positive definite factor families
`(A, B)` that is a fixed point of `mmuAltStep X` satisfies the reduced KKT conditions
`IsPSDFactorizationKKT X A B`. -/
theorem fixedpointsthm {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef)
    (hfp : mmuAltStep X (A, B) = (A, B)) :
    IsPSDFactorizationKKT X A B := by
  obtain ⟨hfpA, hfpB⟩ := mmuAltStep_eq_self_iff.mp hfp
  rw [isPSDFactorizationKKT_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : A i = mmuStep B (rowVec X i) (A i) := by
      simpa only [mmuUpdateA_apply] using congrFun hfpA.symm i
    exact kkt_actualresult hB (hA i) hi
  · have hj : B j = mmuStep A (colVec X j) (B j) := by
      simpa only [mmuUpdateB_apply] using congrFun hfpB.symm j
    exact kkt_actualresult hA (hB j) hj

/-- **Sharp alternating MMU fixed-point equivalence**: when `m` and `n` are nonempty and every
`A i` and `B j` is positive definite, `(A, B)` is a fixed point of `mmuAltStep X` if and only if
`(A, B)` satisfies the reduced KKT conditions `IsPSDFactorizationKKT X A B`. -/
theorem mmuAltStep_eq_self_iff_isPSDFactorizationKKT
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef) :
    mmuAltStep X (A, B) = (A, B) ↔ IsPSDFactorizationKKT X A B := by
  rw [mmuAltStep_eq_self_iff, isPSDFactorizationKKT_iff]
  refine and_congr ?_ ?_
  · rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [mmuUpdateA_apply]
    exact mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix hB (hA i)
  · rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [mmuUpdateB_apply]
    exact mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix hA (hB j)

/-- Primal-dual zero-multiplier form of the alternating MMU fixed-point equivalence for nonempty
`m`, `n` and positive definite factors `A i`, `B j`. -/
theorem mmuAltStep_eq_self_iff_isPSDFactorizationDualKKT_zero
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef) :
    mmuAltStep X (A, B) = (A, B) ↔ IsPSDFactorizationDualKKT X A 0 B 0 :=
  (mmuAltStep_eq_self_iff_isPSDFactorizationKKT hA hB).trans
    (isPSDFactorizationDualKKT_zero_iff_kkt_of_posDef hA hB).symm

/-- Blockwise global optimality equivalence for positive definite fixed points of `mmuAltStep X`:
when `m` and `n` are nonempty and every `(A i).toMatrix` and `(B j).toMatrix` is positive definite,
`(A, B)` is a fixed point of `mmuAltStep X` if and only if `A` and `B` are blockwise global
minimizers of `psdFactorizationLoss X` over `ProperCone.psdCone κ`. -/
theorem mmuAltStep_eq_self_iff_blockwise_isMinOn_psdCone
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} (A : m → Matrix.SymmFrobenius κ) (B : n → Matrix.SymmFrobenius κ)
    (hA : ∀ i, (A i).toMatrix.PosDef) (hB : ∀ j, (B j).toMatrix.PosDef) :
    mmuAltStep X (fun i ↦ (A i).toMatrix, fun j ↦ (B j).toMatrix) =
        (fun i ↦ (A i).toMatrix, fun j ↦ (B j).toMatrix) ↔
      IsMinOn (fun A' : m → Matrix.SymmFrobenius κ ↦
          psdFactorizationLoss X (fun i ↦ (A' i).toMatrix) (fun j ↦ (B j).toMatrix))
        {A' | ∀ i, A' i ∈ ProperCone.psdCone κ} A ∧
      IsMinOn (fun B' : n → Matrix.SymmFrobenius κ ↦
          psdFactorizationLoss X (fun i ↦ (A i).toMatrix) (fun j ↦ (B' j).toMatrix))
        {B' | ∀ j, B' j ∈ ProperCone.psdCone κ} B := by
  rw [mmuAltStep_eq_self_iff_isPSDFactorizationKKT hA hB]
  have hmemA : ∀ i, A i ∈ ProperCone.psdCone κ :=
    fun i ↦ ProperCone.mem_psdCone_iff.mpr (hA i).posSemidef
  have hmemB : ∀ j, B j ∈ ProperCone.psdCone κ :=
    fun j ↦ ProperCone.mem_psdCone_iff.mpr (hB j).posSemidef
  refine ⟨fun hkkt ↦ ?_, fun ⟨hminA, hminB⟩ ↦ ?_⟩
  · have hdual : ∃ M Λ, IsPSDFactorizationDualKKT X (fun i ↦ (A i).toMatrix) M
        (fun j ↦ (B j).toMatrix) Λ :=
      ⟨0, 0, (isPSDFactorizationDualKKT_zero_iff_kkt_of_posDef hA hB).mpr hkkt⟩
    exact ((exists_dual_kkt_iff_blockwise_isMinOn_psdCone X A B).mp hdual).2.2
  · obtain ⟨M, Λ, hdual⟩ :=
      (exists_dual_kkt_iff_blockwise_isMinOn_psdCone X A B).mpr ⟨hmemA, hmemB, hminA, hminB⟩
    exact ((isPSDFactorizationDualKKT_iff_eq_zero_and_kkt_of_posDef hA hB).mp hdual).2.2

/-- Every exact positive definite PSD factorization `(A, B)` of `X` with nonempty `m` and `n` is a
fixed point of `mmuAltStep X`. -/
theorem mmuAltStep_eq_self_of_trace_mul_eq
    {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ] [Nonempty m] [Nonempty n]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ j, (B j).PosDef)
    (htr : ∀ i j, (A i * B j).trace = X i j) :
    mmuAltStep X (A, B) = (A, B) :=
  (mmuAltStep_eq_self_iff_isPSDFactorizationKKT hA hB).mpr
    (isPSDFactorizationKKT_of_trace_mul_eq htr)

/-! ### 4. Concrete Non-Commutative `Fin 2` Positive-Definite Fixed-Point Witness -/

private lemma trace_mul_pos_of_posDef {κ : Type*} [Fintype κ] [Nonempty κ]
    {M N : Matrix κ κ ℝ} (hM : M.PosDef) (hN : N.PosDef) : 0 < (M * N).trace := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let Ms : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm M (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
  let Ns : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm N (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian)
  have hMs : Ms ∈ interior (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) :=
    ProperCone.mem_interior_psdCone_iff.mpr hM
  have hNs_dual :
      Ns ∈ ProperCone.innerDual (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) := by
    rw [ProperCone.innerDual_psdCone]
    exact hN.posSemidef
  have hNs_ne : Ns ≠ 0 := fun h0 ↦ (hN.diag_pos (i := k₀)).ne' <| by
    simpa [Ns] using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) k₀) k₀
  have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hMs hNs_dual hNs_ne
  simpa only [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Ms, Ns] using hpos

private lemma sum_sq_pos_of_ne_zero_fin_two {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hor : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall
    exact hv (funext fun k ↦ by fin_cases k; exacts [hall.1, hall.2])
  rcases hor with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

/-- Concrete family of two non-commuting `2 × 2` positive definite row factors
$A_0 = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ and
$A_1 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def kktWitnessA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := errataA

/-- Definitional formula for `kktWitnessA`. -/
lemma kktWitnessA_def : kktWitnessA = errataA := rfl

/-- Concrete family of two non-commuting `2 × 2` positive definite column factors
$B_0 = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$ and
$B_1 = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$. -/
def kktWitnessB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => errataB
  | 1 => Matrix.of fun p q ↦ if p = q then 2 else -1

/-- Definitional formula for `kktWitnessB 0`. -/
lemma kktWitnessB_zero_def : kktWitnessB 0 = errataB := rfl

/-- Definitional formula for `kktWitnessB 1`. -/
lemma kktWitnessB_one_def :
    kktWitnessB 1 = Matrix.of fun p q : Fin 2 ↦ if p = q then 2 else -1 := rfl

/-- Data matrix $X_{ij} = \mathrm{tr}(A_i B_j)$ generated by `kktWitnessA` and `kktWitnessB`. -/
def kktWitnessX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (kktWitnessA i * kktWitnessB j).trace

/-- Definitional formula for `kktWitnessX`. -/
lemma kktWitnessX_def :
    kktWitnessX = Matrix.of fun i j ↦ (kktWitnessA i * kktWitnessB j).trace := rfl

/-- Entry `(i, j)` of `kktWitnessX` equals `(kktWitnessA i * kktWitnessB j).trace`. -/
@[simp, grind =] lemma kktWitnessX_apply (i j : Fin 2) :
    kktWitnessX i j = (kktWitnessA i * kktWitnessB j).trace := rfl

/-- Both matrices `kktWitnessA 0` and `kktWitnessA 1` are positive definite. -/
theorem posDef_kktWitnessA : ∀ i : Fin 2, (kktWitnessA i).PosDef := posDef_errataA

/-- Both matrices `kktWitnessB 0` and `kktWitnessB 1` are positive definite. -/
theorem posDef_kktWitnessB : ∀ j : Fin 2, (kktWitnessB j).PosDef := by
  intro j
  fin_cases j
  · exact posDef_errataB
  · change (kktWitnessB 1).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext p q
      fin_cases p <;> fin_cases q <;> simp [kktWitnessB_one_def]
    · have hpos := sum_sq_pos_of_ne_zero_fin_two hv
      have hq : star v ⬝ᵥ (kktWitnessB 1 *ᵥ v) =
          v 0 ^ 2 + v 1 ^ 2 + (v 0 - v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, kktWitnessB_one_def,
          Matrix.of_apply]
        norm_num
        ring
      rw [hq]
      nlinarith [sq_nonneg (v 0 - v 1)]

/-- `kktWitnessA 0` and `kktWitnessA 1` do not commute. -/
theorem not_commute_kktWitnessA : ¬ Commute (kktWitnessA 0) (kktWitnessA 1) :=
  not_commute_errataA

/-- `kktWitnessB 0` and `kktWitnessB 1` do not commute. -/
theorem not_commute_kktWitnessB : ¬ Commute (kktWitnessB 0) (kktWitnessB 1) := by
  intro hcomm
  have h01 : (kktWitnessB 0 * kktWitnessB 1) 0 1 = (kktWitnessB 1 * kktWitnessB 0) 0 1 :=
    congrFun (congrFun hcomm.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, kktWitnessB_zero_def, errataB_def,
    kktWitnessB_one_def, Matrix.of_apply] at h01
  norm_num at h01

/-- Every entry of `kktWitnessX` is strictly positive. -/
theorem isEntrywisePos_kktWitnessX : IsEntrywisePos kktWitnessX := fun i j ↦ by
  rw [kktWitnessX_apply]
  exact trace_mul_pos_of_posDef (posDef_kktWitnessA i) (posDef_kktWitnessB j)

/-- The pair `(kktWitnessA, kktWitnessB)` achieves zero squared loss on `kktWitnessX`. -/
theorem psdFactorizationLoss_kktWitness :
    psdFactorizationLoss kktWitnessX kktWitnessA kktWitnessB = 0 :=
  psdFactorizationLoss_eq_zero_iff.mpr fun i j ↦ (kktWitnessX_apply i j).symm

/-- The pair `(kktWitnessA, kktWitnessB)` satisfies `IsPSDFactorizationKKT` for `kktWitnessX`. -/
theorem isPSDFactorizationKKT_kktWitness :
    IsPSDFactorizationKKT kktWitnessX kktWitnessA kktWitnessB :=
  isPSDFactorizationKKT_of_psdFactorizationLoss_eq_zero psdFactorizationLoss_kktWitness

/-- The pair `(kktWitnessA, kktWitnessB)` is a fixed point of `mmuAltStep kktWitnessX`. -/
theorem mmuAltStep_kktWitness :
    mmuAltStep kktWitnessX (kktWitnessA, kktWitnessB) = (kktWitnessA, kktWitnessB) :=
  (mmuAltStep_eq_self_iff_isPSDFactorizationKKT posDef_kktWitnessA posDef_kktWitnessB).mpr
    isPSDFactorizationKKT_kktWitness

/-- **Concrete non-commutative `Fin 2` positive-definite fixed-point witness**: `kktWitnessX` is
entrywise strictly positive, `kktWitnessA` and `kktWitnessB` consist of positive definite `2 × 2`
matrices with `¬ Commute (kktWitnessA 0) (kktWitnessA 1)`, `(kktWitnessA, kktWitnessB)` is fixed by
`mmuAltStep kktWitnessX`, satisfies `IsPSDFactorizationKKT`, and attains zero squared loss. -/
theorem exists_noncomm_posDef_fixedPoint_and_kkt_fin_two :
    IsEntrywisePos kktWitnessX ∧ (∀ i, (kktWitnessA i).PosDef) ∧
      (∀ j, (kktWitnessB j).PosDef) ∧ ¬ Commute (kktWitnessA 0) (kktWitnessA 1) ∧
      mmuAltStep kktWitnessX (kktWitnessA, kktWitnessB) = (kktWitnessA, kktWitnessB) ∧
      IsPSDFactorizationKKT kktWitnessX kktWitnessA kktWitnessB ∧
      psdFactorizationLoss kktWitnessX kktWitnessA kktWitnessB = 0 :=
  ⟨isEntrywisePos_kktWitnessX, posDef_kktWitnessA, posDef_kktWitnessB, not_commute_kktWitnessA,
    mmuAltStep_kktWitness, isPSDFactorizationKKT_kktWitness, psdFactorizationLoss_kktWitness⟩

end Papers.arxiv_2106_00293
