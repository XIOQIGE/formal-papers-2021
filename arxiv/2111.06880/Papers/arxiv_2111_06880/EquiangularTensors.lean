module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2111_06880.MainTheorem
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Equiangular Sets, Equiangular Tight Frames, Equiangular Tensors, and Stability Conjecture

Formalizes Sections 4.1, 4.2, Example 4.5, and Section 5 (Conjecture 5.2) of Muller, Robeva, and
Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3`, under standard Lean
axioms.

## Main declarations
* `IsUnitEquiangularSet`, `IsUnitETF`, `equiangularSign`, `maxCoherence`, `welch_bound`,
  `maxCoherence_eq_welch_iff_isUnitETF`, `norm_frameCol_eq_one_of_isEquiangular`,
  `abs_inner_frameCol_of_isEquiangular`, `IsUnitETF.rank_eq`, `IsUnitETF.rank_transpose_mul_self`.
* `etfAllOnesTensor`, `l2_opNorm_sum_smul_vecMulVec_le`,
  `isEuclidEigenpair_of_mulVec_update_eq_zero`,
  `isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound`,
  `isEuclidEigenpair_etfAllOnesTensor_of_even`, `isRobustEigenvector_etfAllOnesTensor_of_bound`,
  `IsOdecoDecomp.isRobustEigenvector_of_pos`, `ETFPerturbationStabilityConjecture`.

## Source correspondence
* `main_revision1.tex`:
  - Section 4.1 (Definition 4.1, Eqs. (4.1)–(4.2), Theorem 4.2, Eqs. (4.3)–(4.4)):
    `IsUnitEquiangularSet`, `equiangularSign`, `transpose_mul_self_apply_of_isEquiangular`,
    `isEuclidEigenpair_of_mulVec_update_eq_zero`,
    `isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound`,
    `isRobustEigenvectorUpToSign_of_odd_of_mulVec_eq_zero_of_bound`,
    `exists_odd_order_isRobustEigenvector_of_mulVec_eq_zero`.
  - Section 4.2 (Definition 4.3, Eqs. (4.5)–(4.6), Theorem 4.4, Eqs. (4.7)–(4.8), Example 4.5) and
    Section 5 (Conjecture 5.2): `IsUnitETF`, `maxCoherence`, `welch_bound`,
    `maxCoherence_eq_welch_iff_isUnitETF`, `etfAllOnesTensor`,
    `isRobustEigenvector_etfAllOnesTensor_of_bound`, `IsOdecoDecomp.isRobustEigenvector_of_pos`,
    `ETFPerturbationStabilityConjecture`.

## Formalization notes
* Theorem 4.2, Theorem 4.4, and Example 4.5: `errata_thm4_2_neg_kernel_not_strict_robust`,
  `errata_thm4_3_square_etf_not_collinear`, `errata_thm4_3_dim1_bound_ge_one`,
  `errata_example4_4_odeco_d2_not_robust` (see also `errata_thm4_2_indefinite_bound_not_robust` in
  `OtherEquiangular.lean` for Eq. (4.4) with indefinite `Λ`).
-/

public section
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology
namespace Papers.arxiv_2111_06880
open CubicTensor Matrix EuclideanSpace Filter

section EquiangularAndWelch
variable {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ} {α : ℝ}
/-- Real `n × r` unit-norm equiangular set (`n ≤ r` and `Φ.IsEquiangular 1 α`). -/
@[expose] def IsUnitEquiangularSet (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) : Prop :=
  n ≤ r ∧ Φ.IsEquiangular 1 α
theorem isUnitEquiangularSet_def (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) :
    IsUnitEquiangularSet Φ α = (n ≤ r ∧ Φ.IsEquiangular 1 α) := rfl
@[simp, grind =] theorem isUnitEquiangularSet_iff (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) :
    IsUnitEquiangularSet Φ α ↔ n ≤ r ∧ Φ.IsEquiangular 1 α := Iff.rfl
/-- Real `n × r` unit-norm equiangular tight frame (`1 ≤ n`, `n ≤ r`, `Φ.IsETF (r / n) 1 α`). -/
@[expose] def IsUnitETF (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) : Prop :=
  1 ≤ n ∧ n ≤ r ∧ Φ.IsETF ((r : ℝ) / (n : ℝ)) 1 α
theorem isUnitETF_def (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) :
    IsUnitETF Φ α = (1 ≤ n ∧ n ≤ r ∧ Φ.IsETF ((r : ℝ) / (n : ℝ)) 1 α) := rfl
@[simp, grind =] theorem isUnitETF_iff (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ) :
    IsUnitETF Φ α ↔ 1 ≤ n ∧ n ≤ r ∧ Φ.IsETF ((r : ℝ) / (n : ℝ)) 1 α := Iff.rfl
/-- Pairwise inner-product sign `σ_{i,j} ∈ {1, -1}`. -/
@[expose] noncomputable def equiangularSign (Φ : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) : ℝ :=
  if 0 ≤ ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ then 1 else -1
theorem equiangularSign_def (Φ : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    equiangularSign Φ i j = if 0 ≤ ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ then 1 else -1 := rfl
theorem equiangularSign_eq_one_or_neg_one (Φ : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    equiangularSign Φ i j = 1 ∨ equiangularSign Φ i j = -1 := by
  rw [equiangularSign_def]; split_ifs <;> simp
@[simp] theorem equiangularSign_sq (Φ : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    equiangularSign Φ i j ^ 2 = 1 := by
  rcases equiangularSign_eq_one_or_neg_one Φ i j with h | h <;> simp [h]
theorem equiangularSign_symm (Φ : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    equiangularSign Φ i j = equiangularSign Φ j i := by simp [equiangularSign_def, real_inner_comm]
@[simp] theorem equiangularSign_self (Φ : Matrix (Fin n) (Fin r) ℝ) (i : Fin r) :
    equiangularSign Φ i i = 1 := by simp [equiangularSign_def]
/-- Maximum off-diagonal inner-product modulus `max_{i ≠ j} |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ|`. -/
@[expose] noncomputable def maxCoherence (Φ : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin r)).offDiag.Nonempty then
    Finset.univ.offDiag.sup' h (fun p ↦ |⟪Φ.frameCol p.1, Φ.frameCol p.2⟫_ℝ|) else 0
theorem maxCoherence_def (Φ : Matrix (Fin n) (Fin r) ℝ) :
    maxCoherence Φ = if h : (Finset.univ : Finset (Fin r)).offDiag.Nonempty then
      Finset.univ.offDiag.sup' h (fun p ↦ |⟪Φ.frameCol p.1, Φ.frameCol p.2⟫_ℝ|) else 0 := rfl
theorem le_maxCoherence_of_ne (Φ : Matrix (Fin n) (Fin r) ℝ) {i j : Fin r} (hij : i ≠ j) :
    |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ| ≤ maxCoherence Φ := by
  have hp : (i, j) ∈ (Finset.univ : Finset (Fin r)).offDiag := by simp [Finset.mem_offDiag, hij]
  have hne : (Finset.univ : Finset (Fin r)).offDiag.Nonempty := ⟨(i, j), hp⟩
  rw [maxCoherence_def]; split_ifs
  exact Finset.le_sup' (fun q : Fin r × Fin r ↦ |⟪Φ.frameCol q.1, Φ.frameCol q.2⟫_ℝ|) hp
theorem norm_frameCol_eq_one_of_isEquiangular (h : Φ.IsEquiangular 1 α) (j : Fin r) :
    ‖Φ.frameCol j‖ = 1 := by nlinarith [h.norm_frameCol_sq j, norm_nonneg (Φ.frameCol j)]
theorem abs_inner_frameCol_of_isEquiangular (h : Φ.IsEquiangular 1 α) {i j : Fin r} (hij : i ≠ j) :
    |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ| = α := by
  simpa [Real.norm_eq_abs] using h.norm_inner_frameCol_of_ne hij
theorem IsUnitEquiangularSet.norm_frameCol_eq_one (h : IsUnitEquiangularSet Φ α) (j : Fin r) :
    ‖Φ.frameCol j‖ = 1 := norm_frameCol_eq_one_of_isEquiangular h.2 j
theorem IsUnitEquiangularSet.abs_inner_frameCol_of_ne (h : IsUnitEquiangularSet Φ α) {i j : Fin r}
    (hij : i ≠ j) : |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ| = α :=
  abs_inner_frameCol_of_isEquiangular h.2 hij
theorem IsUnitETF.isUnitEquiangularSet (h : IsUnitETF Φ α) : IsUnitEquiangularSet Φ α :=
  ⟨h.2.1, h.2.2.2⟩
theorem IsUnitETF.mul_transpose_eq_smul_one (h : IsUnitETF Φ α) :
    Φ * Φᵀ = ((r : ℝ) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa [conjTranspose_eq_transpose_of_trivial] using h.2.2.1.2
theorem IsUnitETF.l2_opNorm_mul_transpose (h : IsUnitETF Φ α) : ‖Φ * Φᵀ‖ = (r : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h.1
  have h1 := (isSymm_one (n := Fin n) (α := ℝ)).realSpectralRadius_eq_l2_opNorm.symm.trans
    realSpectralRadius_one
  rw [h.mul_transpose_eq_smul_one, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos h.2.2.1.1]
theorem IsUnitETF.coherence_eq (h : IsUnitETF Φ α) (hr : 2 ≤ r) :
    α = √(((r : ℝ) - n) / (n * (r - 1))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h.1
  rw [← Real.sqrt_sq h.2.2.2.coherence_nonneg, show α ^ 2 = ((r : ℝ) - n) / (n * (r - 1)) by
    simpa [Fintype.card_fin] using h.2.2.coherence_sq_eq (by simp; omega)]
theorem IsUnitETF.coherence_lt_one_of_two_le (h : IsUnitETF Φ α) (hn : 2 ≤ n) : α < 1 := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hnr : (n : ℝ) ≤ r := Nat.cast_le.mpr h.2.1
  rw [h.coherence_eq (hn.trans h.2.1)]; conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by nlinarith))
    ((div_lt_one (by nlinarith)).mpr (by nlinarith))
theorem IsUnitETF.rank_eq (h : IsUnitETF Φ α) : Φ.rank = n := by
  rw [← rank_self_mul_transpose, h.mul_transpose_eq_smul_one, rank_of_det_ne_zero
    (by rw [det_smul, det_one, mul_one]; exact pow_ne_zero _ h.2.2.1.1.ne'), Fintype.card_fin]
theorem IsUnitETF.rank_transpose_mul_self (h : IsUnitETF Φ α) : (Φᵀ * Φ).rank = n := by
  rw [Matrix.rank_transpose_mul_self, h.rank_eq]
theorem inner_frameCol_eq_equiangularSign_mul (h : Φ.IsEquiangular 1 α) {i j : Fin r}
    (hij : i ≠ j) : ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ = equiangularSign Φ i j * α := by
  rw [← abs_inner_frameCol_of_isEquiangular h hij, equiangularSign_def]
  split_ifs with hnn <;> [rw [abs_of_nonneg hnn, one_mul]; (rw [abs_of_neg (not_le.mp hnn)]; ring)]
/-- Gram matrix entry formula (Eq. (4.2)) for a `(1, α)`-equiangular real matrix. -/
theorem transpose_mul_self_apply_of_isEquiangular (h : Φ.IsEquiangular 1 α) (i j : Fin r) :
    (Φᵀ * Φ) i j = if i = j then 1 else equiangularSign Φ i j * α := by
  rw [show (Φᵀ * Φ) i j = ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ by simpa
    [conjTranspose_eq_transpose_of_trivial] using (inner_frameCol_eq_conjTranspose_mul Φ i j).symm]
  split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, norm_frameCol_eq_one_of_isEquiangular h i, one_pow]
  · exact inner_frameCol_eq_equiangularSign_mul h hij
private lemma trace_transpose_mul_self_nonneg_and_eq_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (Mᵀ * M).trace ∧ ((Mᵀ * M).trace = 0 ↔ M = 0) := by
  have hsq : (Mᵀ * M).trace = ∑ i : Fin n, ∑ k : Fin n, M k i ^ 2 := by
    simp [trace, diag_apply, Matrix.mul_apply, sq]
  rw [hsq]; refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    ⟨fun h0 ↦ ?_, fun hM ↦ by simp [hM]⟩⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at h0
  ext k i; exact sq_eq_zero_iff.mp (((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h0 i (Finset.mem_univ i))) k (Finset.mem_univ k))
private lemma sum_univ_offDiag (f : Fin r × Fin r → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin r)).offDiag, f p =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, f (i, j) := by
  have h1 : ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, f (i, j) =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then f (i, j) else 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  rw [h1, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_congr (by ext p; simp [Finset.mem_offDiag]) fun _ _ ↦ rfl
private lemma welch_gap_identity (hn : 1 ≤ n) (hnr : n ≤ r) (hr : 2 ≤ r)
    (hunit : ∀ j : Fin r, ‖Φ.frameCol j‖ = 1) :
    (((Φ * Φᵀ - ((r : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ) *
      (Φ * Φᵀ - ((r : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ))).trace +
      ∑ p ∈ (Finset.univ : Finset (Fin r)).offDiag,
        (√(((r : ℝ) - n) / (n * (r - 1))) ^ 2 - |⟪Φ.frameCol p.1, Φ.frameCol p.2⟫_ℝ| ^ 2) = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := Φ * Φᵀ - ((r : ℝ) / n) • 1; let G := Φᵀ * Φ
  have hG (i j : Fin r) : G i j = ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ := by simpa [G,
    conjTranspose_eq_transpose_of_trivial] using (inner_frameCol_eq_conjTranspose_mul Φ i j).symm
  have htr1 : (Φ * Φᵀ).trace = (r : ℝ) := by
    rw [trace_mul_comm]; change G.trace = (r : ℝ); simp [trace, diag_apply, hG, hunit]
  have htr2 : ((Φ * Φᵀ) * (Φ * Φᵀ)).trace = (r : ℝ) +
      ∑ p ∈ (Finset.univ : Finset (Fin r)).offDiag, |⟪Φ.frameCol p.1, Φ.frameCol p.2⟫_ℝ| ^ 2 := by
    have hcomm : ((Φ * Φᵀ) * (Φ * Φᵀ)).trace = (G * G).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp [G, Matrix.mul_assoc]
    have hrow (i : Fin r) : (∑ j : Fin r, G i j * G j i) =
        1 + ∑ j ∈ Finset.univ.erase i, |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ| ^ 2 := by
      simp_rw [show ∀ j, G i j * G j i = |⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ| ^ 2 from fun j ↦ by
        rw [hG i j, hG j i, real_inner_comm (Φ.frameCol j), sq_abs, sq]]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq_abs,
        real_inner_self_eq_norm_sq, hunit i, one_pow, one_pow]
    rw [hcomm, sum_univ_offDiag]; simp only [trace, diag_apply, Matrix.mul_apply, hrow,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr)
  have hw_sq : √(((r : ℝ) - n) / (n * (r - 1))) ^ 2 = ((r : ℝ) - n) / (n * (r - 1)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnr)) (mul_pos hn_pos hr1_pos).le)
  have hcard : (((Finset.univ : Finset (Fin r)).offDiag.card : ℕ) : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) := by rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by nlinarith : r ≤ r * r), Nat.cast_mul]; ring
  change (Dᵀ * D).trace + _ = 0
  have hexp : Dᵀ * D = (Φ * Φᵀ) * (Φ * Φᵀ) - ((r : ℝ) / n) • (Φ * Φᵀ) -
      (((r : ℝ) / n) • (Φ * Φᵀ) - (((r : ℝ) / n) ^ 2) • 1) := by
    rw [show Dᵀ = D by simp [D, transpose_sub, transpose_smul]]; dsimp only [D]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, sq]
  rw [hexp, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_one, htr1, htr2,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, hcard, hw_sq]; field_simp [hn_pos.ne', hr1_pos.ne']; ring
/-- **Welch bound (Eq. (4.6))**: `√(((r : ℝ) - n) / (n * (r - 1))) ≤ maxCoherence Φ`. -/
theorem welch_bound (hn : 1 ≤ n) (hnr : n ≤ r) (hr : 2 ≤ r)
    (hunit : ∀ j : Fin r, ‖Φ.frameCol j‖ = 1) :
    √(((r : ℝ) - n) / (n * (r - 1))) ≤ maxCoherence Φ := by
  by_contra! hlt
  have hpos := Finset.sum_pos (s := (Finset.univ : Finset (Fin r)).offDiag) (fun p hp ↦
    sub_pos.mpr (pow_lt_pow_left₀ ((le_maxCoherence_of_ne Φ
      (Finset.mem_offDiag.mp hp).2.2).trans_lt hlt) (abs_nonneg _) two_ne_zero))
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Finset.mem_offDiag]⟩
  linarith [welch_gap_identity hn hnr hr hunit, (trace_transpose_mul_self_nonneg_and_eq_zero
    (Φ * Φᵀ - ((r : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ))).1]
/-- **Equality in the Welch bound (Eq. (4.6))**: `maxCoherence Φ = w ↔ IsUnitETF Φ w`. -/
theorem maxCoherence_eq_welch_iff_isUnitETF (hn : 1 ≤ n) (hnr : n ≤ r) (hr : 2 ≤ r)
    (hunit : ∀ j : Fin r, ‖Φ.frameCol j‖ = 1) : maxCoherence Φ = √(((r : ℝ) - n) / (n * (r - 1))) ↔
      IsUnitETF Φ √(((r : ℝ) - n) / (n * (r - 1))) := by
  let w : ℝ := √(((r : ℝ) - n) / (n * (r - 1)))
  refine ⟨fun hmax ↦ ?_, fun hetf ↦ le_antisymm ?_ (welch_bound hn hnr hr hunit)⟩
  · let D : Matrix (Fin n) (Fin n) ℝ := Φ * Φᵀ - ((r : ℝ) / n) • 1
    obtain ⟨htr_nn, htr_iff⟩ := trace_transpose_mul_self_nonneg_and_eq_zero D
    have hgap := welch_gap_identity hn hnr hr hunit; change (Dᵀ * D).trace + _ = 0 at hgap
    have hterm_nn : ∀ p ∈ (Finset.univ : Finset (Fin r)).offDiag,
        0 ≤ w ^ 2 - |⟪Φ.frameCol p.1, Φ.frameCol p.2⟫_ℝ| ^ 2 := fun p hp ↦
      sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _)
        ((le_maxCoherence_of_ne Φ (Finset.mem_offDiag.mp hp).2.2).trans_eq hmax) 2)
    have hgap_nn := Finset.sum_nonneg hterm_nn
    have hD0 : D = 0 := htr_iff.mp (le_antisymm (by linarith) htr_nn)
    have hgap0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm (by linarith) hgap_nn)
    refine ⟨hn, hnr, ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hn), by
      rw [conjTranspose_eq_transpose_of_trivial]; exact sub_eq_zero.mp hD0⟩,
      zero_lt_one, Real.sqrt_nonneg _, fun j ↦ by rw [hunit j, one_pow], fun i j hij ↦ ?_⟩
    have hp := hgap0 (i, j) (by simp [Finset.mem_offDiag, hij])
    exact Real.norm_eq_abs _ ▸
      (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (sub_eq_zero.mp hp).symm
  · have hne : (Finset.univ : Finset (Fin r)).offDiag.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Finset.mem_offDiag]⟩
    rw [maxCoherence_def]; split_ifs; exact Finset.sup'_le _ _ fun p hp ↦
      (hetf.isUnitEquiangularSet.abs_inner_frameCol_of_ne (Finset.mem_offDiag.mp hp).2.2).le
end EquiangularAndWelch
section Theorem42
variable {d n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ} {α : ℝ}
/-- All-ones tensor (Eq. (4.7)) `∑ i : Fin r, (Φ.frameCol i)^{\otimes d}` generated by `Φ`. -/
@[expose] noncomputable def etfAllOnesTensor (d : ℕ) {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ) :
    CubicTensor d n ℝ := symmDecompTensor d (fun _ ↦ 1) Φ.frameCol
theorem etfAllOnesTensor_def (d : ℕ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    etfAllOnesTensor d Φ = symmDecompTensor d (fun _ ↦ 1) Φ.frameCol := rfl
private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma toLp_mulVec_eq_sum_frameCol (Φ : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → ℝ) :
    WithLp.toLp 2 (Φ *ᵥ c) = ∑ i : Fin r, c i • Φ.frameCol i := by
  ext k; simp [mulVec, dotProduct, mul_comm]
private lemma eventually_mul_pow_mul_add_one_lt (C : ℝ) {α B : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hB : 0 < B) : ∀ᶠ m : ℕ in atTop, C * α ^ m * ((m : ℝ) + 1) < B := by
  have ht : Tendsto (fun m : ℕ ↦ C * (α ^ m * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [mul_comm, left_distrib] using ((tendsto_self_mul_const_pow_of_lt_one hα0 hα1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1)).const_mul C
  simpa [mul_assoc] using (tendsto_order.mp ht).2 B hB
private lemma of_neg_tensor_odd (hodd : Odd d) {T : CubicTensor d n ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsRobustEigenvector (-T) v) :
    IsRobustEigenvectorUpToSign T v := by
  have hnorm : ‖v‖ = 1 := h.norm_eq_one; obtain ⟨⟨mu', hmu'_ne, heig'⟩, ε, hε, hconv⟩ := h
  have hiter (x₀ : EuclideanSpace ℝ (Fin n)) : ∀ k : ℕ, 1 ≤ k →
      (-1 : ℝ) • (tensorPowerMap T)^[k] x₀ = (tensorPowerMap (-T))^[k] x₀ := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction m with
    | zero => simp [tensorPowerMap_neg_tensor]
    | succ m ih =>
      have heq_m : (tensorPowerMap T)^[m + 1] x₀ = -(tensorPowerMap (-T))^[m + 1] x₀ := by
        simpa [neg_one_smul] using congrArg Neg.neg (ih (by omega))
      rw [Function.iterate_succ_apply' (tensorPowerMap T) (m + 1) x₀,
        Function.iterate_succ_apply' (tensorPowerMap (-T)) (m + 1) x₀, heq_m,
        tensorPowerMap_neg_of_odd hodd, tensorPowerMap_neg_tensor, neg_one_smul]
  exact ⟨⟨-mu', neg_ne_zero.mpr hmu'_ne, by simpa using heig'.neg_tensor⟩, hnorm, ε, hε,
    fun x₀ hx₀ ↦ ⟨fun _ ↦ -1, fun _ ↦ by norm_num,
      (hconv x₀ hx₀).congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ (hiter x₀ k hk).symm⟩)⟩⟩
/-- Operator-norm Gram domination: `‖∑ i ∈ s, c i • v_i v_iᵀ‖ ≤ M * ‖Φ * Φᵀ‖` when `|c i| ≤ M`. -/
theorem l2_opNorm_sum_smul_vecMulVec_le (Φ : Matrix (Fin n) (Fin r) ℝ) (s : Finset (Fin r))
    (c : Fin r → ℝ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i ∈ s, |c i| ≤ M) :
    ‖∑ i ∈ s, c i • vecMulVec (Φ.frameCol i).ofLp (Φ.frameCol i).ofLp‖ ≤ M * ‖Φ * Φᵀ‖ := by
  let A := ∑ i ∈ s, c i • vecMulVec (Φ.frameCol i).ofLp (Φ.frameCol i).ofLp
  have hAsymm : A.IsSymm := by simp [A, IsSymm, transpose_sum, transpose_smul, transpose_vecMulVec]
  rw [← hAsymm.realSpectralRadius_eq_l2_opNorm]; rcases isEmpty_or_nonempty (Fin n) with hE | hNe
  · rw [realSpectralRadius_isEmpty]; positivity
  · rw [hAsymm.realSpectralRadius_eq_max_abs_eigenvalues]
    let hH := isHermitian_iff_isSymm.mpr hAsymm; refine Finset.sup'_le _ _ fun k _ ↦ ?_
    let x : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis k
    have hx_norm : ‖x‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one k
    have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq, hx_norm, one_pow]
    have heig_quad : hH.eigenvalues k = ∑ i ∈ s, c i * ⟪Φ.frameCol i, x⟫_ℝ ^ 2 := by
      have hdot := congrArg (x.ofLp ⬝ᵥ ·) (hH.mulVec_eigenvectorBasis k)
      change x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (hH.eigenvalues k • x.ofLp) at hdot
      rw [dotProduct_smul, hxx, smul_eq_mul, mul_one] at hdot; rw [← hdot]; dsimp [A]
      rw [sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_comm x.ofLp,
        dotProduct_ofLp_eq_inner]; simp [smul_eq_mul, sq]
    have hgram_x : ∑ i : Fin r, ⟪Φ.frameCol i, x⟫_ℝ ^ 2 ≤ ‖Φ * Φᵀ‖ := by
      have hcs := (real_inner_le_norm x (toEuclideanCLM (𝕜 := ℝ) (Φ * Φᵀ) x)).trans
        (by simpa [l2_opNorm_toEuclideanCLM, hx_norm] using
          ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) (Φ * Φᵀ)) x)
      rw [← dotProduct_ofLp_eq_inner] at hcs; refine (le_of_eq ?_).trans hcs
      change _ = x.ofLp ⬝ᵥ ((Φ * Φᵀ) *ᵥ x.ofLp); rw [← mulVec_mulVec, dotProduct_mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [vecMul, mulVec, dotProduct, PiLp.inner_apply, mul_comm, sq]
    have hle1 : |∑ i ∈ s, c i * ⟪Φ.frameCol i, x⟫_ℝ ^ 2| ≤ ∑ i ∈ s, M * ⟪Φ.frameCol i, x⟫_ℝ ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪Φ.frameCol i, x⟫_ℝ)]
        exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
    rw [heig_quad]; refine hle1.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      mul_nonneg hM (sq_nonneg _)).trans ?_)
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgram_x hM
/-- Kernel condition (Eq. (4.3)) for `Φ.frameCol j` to be an eigenvector (`1 ≤ d`). -/
theorem isEuclidEigenpair_of_mulVec_update_eq_zero (hd : 1 ≤ d) (hΦ : Φ.IsEquiangular 1 α)
    (lam : Fin r → ℝ) (j : Fin r) {mu : ℝ}
    (hker : Φ *ᵥ Function.update (fun i ↦ lam i * equiangularSign Φ i j ^ (d - 1)) j mu = 0) :
    IsEuclidEigenpair (symmDecompTensor d lam Φ.frameCol)
      (lam j - α ^ (d - 1) * mu) (Φ.frameCol j) := by
  have hj_norm : ‖Φ.frameCol j‖ = 1 := norm_frameCol_eq_one_of_isEquiangular hΦ j
  refine ⟨norm_ne_zero_iff.mp (by rw [hj_norm]; exact one_ne_zero), ?_⟩
  have hsum0 : (∑ i : Fin r, Function.update (fun i ↦ lam i * equiangularSign Φ i j ^ (d - 1)) j
      mu i • Φ.frameCol i) = 0 := by rw [← toLp_mulVec_eq_sum_frameCol, hker]; rfl
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    at hsum0; rw [euclidVecContract_symmDecompTensor hd, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ j), real_inner_self_eq_norm_sq, hj_norm, one_pow, one_pow, mul_one]
  have herase_ec : (∑ i ∈ Finset.univ.erase j, (lam i * ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ ^ (d - 1)) •
      Φ.frameCol i) = α ^ (d - 1) • ∑ i ∈ Finset.univ.erase j,
        (lam i * equiangularSign Φ i j ^ (d - 1)) • Φ.frameCol i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_frameCol_eq_equiangularSign_mul hΦ (Finset.ne_of_mem_erase hi), mul_pow, smul_smul]
    congr 1; ring
  rw [herase_ec, eq_neg_of_add_eq_zero_right hsum0, smul_neg, smul_smul, sub_smul]; abel
theorem isEuclidEigenpair_of_odd_of_mulVec_eq_zero (hodd : Odd d) (hΦ : Φ.IsEquiangular 1 α)
    {lam : Fin r → ℝ} (hker : Φ *ᵥ lam = 0) (j : Fin r) :
    IsEuclidEigenpair (symmDecompTensor d lam Φ.frameCol)
      (lam j * (1 - α ^ (d - 1))) (Φ.frameCol j) := by
  obtain ⟨k, hk⟩ := hodd; have hpow (i : Fin r) : equiangularSign Φ i j ^ (d - 1) = 1 := by
    rw [show d - 1 = 2 * k by omega, pow_mul, equiangularSign_sq, one_pow]
  have heig := isEuclidEigenpair_of_mulVec_update_eq_zero (by omega : 1 ≤ d) hΦ lam j (mu := lam j)
    (by rwa [show Function.update (fun i ↦ lam i * equiangularSign Φ i j ^ (d - 1)) j (lam j) = lam
      by ext i; by_cases hij : i = j <;> simp [hij, hpow]])
  rwa [show lam j - α ^ (d - 1) * lam j = lam j * (1 - α ^ (d - 1)) by ring] at heig
/-- Repaired scale-invariant bound for Theorem 4.2 Eq. (4.4) (strict attraction for `0 < lam j`). -/
theorem isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound (hodd : Odd d) (hd : 3 ≤ d)
    (hΦ : Φ.IsEquiangular 1 α) (hα : α < 1) {lam : Fin r → ℝ} (hker : Φ *ᵥ lam = 0)
    [Nonempty (Fin r)] (hlam : ∀ i, lam i ≠ 0)
    (hbound : ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖Φ * Φᵀ‖ * α ^ (d - 2) *
      ((d : ℝ) - 1)) / ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|) *
      (1 - α ^ (d - 1))) < 1) {j : Fin r} (hlam_pos : 0 < lam j) :
    IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j) := by
  have heig := isEuclidEigenpair_of_odd_of_mulVec_eq_zero hodd hΦ hker j
  have h1mα : 0 < 1 - α ^ (d - 1) :=
    sub_pos.mpr (pow_lt_one₀ hΦ.coherence_nonneg hα (by omega : d - 1 ≠ 0))
  have hmu_pos : 0 < lam j * (1 - α ^ (d - 1)) := mul_pos hlam_pos h1mα
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|
  have hjac := realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm (by omega : 2 ≤ d)
    lam (norm_frameCol_eq_one_of_isEquiangular hΦ) j heig hmu_pos.ne'
  have hop_le : ‖∑ i ∈ Finset.univ.erase j, (lam i * ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ ^ (d - 2)) •
      vecMulVec (Φ.frameCol i).ofLp (Φ.frameCol i).ofLp‖ ≤ (Lmax * α ^ (d - 2)) * ‖Φ * Φᵀ‖ := by
    refine l2_opNorm_sum_smul_vecMulVec_le Φ _ _ (mul_nonneg ((abs_nonneg (lam j)).trans
      (Finset.le_sup' (fun i ↦ |lam i|) (Finset.mem_univ j))) (pow_nonneg hΦ.coherence_nonneg _))
      fun i hi ↦ ?_
    rw [abs_mul, abs_pow, abs_inner_frameCol_of_isEquiangular hΦ (Finset.ne_of_mem_erase hi)]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k ↦ |lam k|) (Finset.mem_univ i))
      (pow_nonneg hΦ.coherence_nonneg _)
  have hden_pos : 0 < Lmin * (1 - α ^ (d - 1)) :=
    mul_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hlam i)) h1mα
  have hmu_ge : Lmin * (1 - α ^ (d - 1)) ≤ lam j * (1 - α ^ (d - 1)) :=
    mul_le_mul_of_nonneg_right ((Finset.inf'_le (fun k ↦ |lam k|) (Finset.mem_univ j)).trans_eq
      (abs_of_pos hlam_pos)) h1mα.le
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / |lam j * (1 - α ^ (d - 1))| :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))) (abs_nonneg _)
  refine isRobustEigenvector_of_realSpectralRadius_lt_one
    (norm_frameCol_eq_one_of_isEquiangular hΦ j) heig hmu_pos
    ((hjac.trans (mul_le_mul_of_nonneg_left hop_le hd_nn)).trans_lt ?_)
  rw [abs_of_pos hmu_pos, show (((d : ℝ) - 1) / (lam j * (1 - α ^ (d - 1)))) *
    ((Lmax * α ^ (d - 2)) * ‖Φ * Φᵀ‖) =
    (Lmax * ‖Φ * Φᵀ‖ * α ^ (d - 2) * ((d : ℝ) - 1)) / (lam j * (1 - α ^ (d - 1))) by ring]
  exact (div_lt_one hmu_pos).mpr (((div_lt_one hden_pos).mp hbound).trans_le hmu_ge)
theorem isRobustEigenvectorUpToSign_of_odd_of_mulVec_eq_zero_of_bound (hodd : Odd d) (hd : 3 ≤ d)
    (hΦ : Φ.IsEquiangular 1 α) (hα : α < 1) {lam : Fin r → ℝ} (hker : Φ *ᵥ lam = 0)
    [Nonempty (Fin r)] (hlam : ∀ i, lam i ≠ 0)
    (hbound : ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖Φ * Φᵀ‖ * α ^ (d - 2) *
      ((d : ℝ) - 1)) / ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|) *
      (1 - α ^ (d - 1))) < 1) (j : Fin r) :
    IsRobustEigenvectorUpToSign (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j) := by
  rcases lt_or_gt_of_ne (hlam j) with hneg | hpos
  · have hker' : Φ *ᵥ (-lam) = 0 := by rw [mulVec_neg, hker, neg_zero]
    have habs_eq : (fun i : Fin r ↦ |(-lam) i|) = fun i ↦ |lam i| := funext fun i ↦ abs_neg (lam i)
    have hrob_neg := isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound hodd hd hΦ hα hker'
      (fun i ↦ neg_ne_zero.mpr (hlam i)) (by simpa only [habs_eq] using hbound) (neg_pos.mpr hneg)
    rw [symmDecompTensor_neg_lam] at hrob_neg; exact of_neg_tensor_odd hodd hrob_neg
  · exact (isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound hodd hd hΦ hα hker hlam hbound
      hpos).isRobustEigenvectorUpToSign
/-- Asymptotic odd-order kernel robustness when `Φ.IsEquiangular 1 α`, `α < 1`, `Φ *ᵥ lam = 0`. -/
theorem exists_odd_order_isRobustEigenvector_of_mulVec_eq_zero (hΦ : Φ.IsEquiangular 1 α)
    (hα : α < 1) {lam : Fin r → ℝ} (hker : Φ *ᵥ lam = 0) [Nonempty (Fin r)]
    (hlam : ∀ i, lam i ≠ 0) : ∃ D : ℕ, 3 ≤ D ∧ ∀ d : ℕ, D ≤ d → Odd d →
      ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖Φ * Φᵀ‖ * α ^ (d - 2) *
        ((d : ℝ) - 1)) / ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|) *
        (1 - α ^ (d - 1))) < 1 ∧
      (∀ j, IsRobustEigenvectorUpToSign (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j)) ∧
      (∀ j, 0 < lam j →
        IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j)) := by
  let C : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖Φ * Φᵀ‖
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hlam i)
  have ht2 : Tendsto (fun m : ℕ ↦ Lmin * (1 - α ^ (m + 1))) atTop (𝓝 Lmin) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hΦ.coherence_nonneg hα).comp
        (tendsto_add_atTop_nat 1))).const_mul Lmin
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (eventually_mul_pow_mul_add_one_lt C hΦ.coherence_nonneg
    hα (half_pos hLmin_pos))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp ht2).1 (Lmin / 2)
    (half_lt_self hLmin_pos)); refine ⟨max (max M₁ M₂ + 2) 3, le_max_right _ _, fun d hd hodd ↦ ?_⟩
  let m : ℕ := d - 2; have hd3 : 3 ≤ d := (le_max_right _ _).trans hd
  have hden_gt : Lmin / 2 < Lmin * (1 - α ^ (d - 1)) := by
    simpa [show d - 1 = m + 1 by omega] using hM₂ m (by omega)
  have hnum_lt : C * α ^ (d - 2) * ((d : ℝ) - 1) < Lmin / 2 := by
    simpa [show (d : ℝ) - 1 = (m : ℝ) + 1 by rw [show d = m + 2 by omega]; push_cast; ring,
      show d - 2 = m from rfl] using hM₁ m (by omega)
  have hbd := (div_lt_one ((half_pos hLmin_pos).trans hden_gt)).mpr (hnum_lt.trans hden_gt)
  exact ⟨hbd,
    isRobustEigenvectorUpToSign_of_odd_of_mulVec_eq_zero_of_bound hodd hd3 hΦ hα hker hlam hbd,
    fun _ ↦ isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound hodd hd3 hΦ hα hker hlam hbd⟩
theorem isRobustEigenvector_etfAllOnesTensor_of_odd_of_mulVec_eq_zero (hodd : Odd d) (hd : 3 ≤ d)
    (hΦ : Φ.IsEquiangular 1 α) (hα : α < 1) [Nonempty (Fin r)] (hker : Φ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hbound : (‖Φ * Φᵀ‖ * α ^ (d - 2) * ((d : ℝ) - 1)) / (1 - α ^ (d - 1)) < 1) (j : Fin r) :
    IsRobustEigenvector (etfAllOnesTensor d Φ) (Φ.frameCol j) :=
  etfAllOnesTensor_def d Φ ▸ isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound hodd hd hΦ hα
    hker (fun _ ↦ one_ne_zero) (by simpa using hbound) zero_lt_one
private noncomputable def mbMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, √(3 : ℝ) / 2, -√(3 : ℝ) / 2], ![1, -1 / 2, -1 / 2]]
private lemma mbMat_entries : mbMat 0 0 = 0 ∧ mbMat 0 1 = √(3 : ℝ) / 2 ∧ mbMat 0 2 = -√(3 : ℝ) / 2 ∧
    mbMat 1 0 = 1 ∧ mbMat 1 1 = -1 / 2 ∧ mbMat 1 2 = -1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mbMat]
private lemma mbMat_mulVec_const (c : ℝ) : mbMat *ᵥ (fun _ ↦ c) = 0 := by
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := mbMat_entries
  ext a; rw [mulVec, dotProduct, Fin.sum_univ_three]; fin_cases a <;> dsimp <;>
    (repeat' first | rw [h00] | rw [h01] | rw [h02] | rw [h10] | rw [h11] | rw [h12]) <;> ring
private lemma isUnitETF_mbMat : IsUnitETF mbMat (1 / 2) := by
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := mbMat_entries
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by decide, by decide, ⟨by norm_num, ?_⟩, zero_lt_one, by norm_num, fun j ↦ ?_,
    fun j k hjk ↦ ?_⟩
  · rw [conjTranspose_eq_transpose_of_trivial]; ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> dsimp [transpose_apply, Matrix.one_apply] <;>
      (repeat' first | rw [h00] | rw [h01] | rw [h02] | rw [h10] | rw [h11] | rw [h12]) <;>
      ring_nf; rw [hsq3]; norm_num
  · rw [norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> dsimp [frameCol_apply] <;>
      (repeat' first | rw [h00] | rw [h01] | rw [h02] | rw [h10] | rw [h11] | rw [h12]) <;>
      simp only [sq_abs] <;> ring_nf <;> rw [hsq3] <;> norm_num
  · rw [Real.norm_eq_abs, show ⟪mbMat.frameCol j, mbMat.frameCol k⟫_ℝ = -1 / 2 by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, frameCol_apply]
      fin_cases j <;> fin_cases k <;> (try exact absurd rfl hjk) <;> dsimp <;>
        (repeat' first | rw [h00] | rw [h01] | rw [h02] | rw [h10] | rw [h11] | rw [h12]) <;>
        ring_nf <;> rw [hsq3] <;> norm_num]; norm_num
/-- Counterexample at `d = 5` on the Mercedes-Benz ETF with negative kernel weights `lam = -1`. -/
theorem errata_thm4_2_neg_kernel_not_strict_robust :
    ∃ (Φ : Matrix (Fin 2) (Fin 3) ℝ), let lam : Fin 3 → ℝ := fun _ ↦ -1
      IsUnitETF Φ (1 / 2) ∧ Φ *ᵥ lam = 0 ∧ (∀ i, lam i ≠ 0) ∧
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖Φ * Φᵀ‖ *
          (1 / 2 : ℝ) ^ (5 - 2) * ((5 : ℝ) - 1)) /
          ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|) *
            (1 - (1 / 2 : ℝ) ^ (5 - 1))) < 1 ∧
        (∀ j, IsRobustEigenvectorUpToSign (symmDecompTensor 5 lam Φ.frameCol) (Φ.frameCol j) ∧
          ¬ IsRobustEigenvector (symmDecompTensor 5 lam Φ.frameCol) (Φ.frameCol j)) := by
  refine ⟨mbMat, ?_⟩; intro lam; have hetf := isUnitETF_mbMat; have hker := mbMat_mulVec_const (-1)
  have hbd : ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |lam i|) * ‖mbMat * mbMatᵀ‖ *
      (1 / 2 : ℝ) ^ (5 - 2) * ((5 : ℝ) - 1)) / ((Finset.univ.inf' Finset.univ_nonempty
      fun i ↦ |lam i|) * (1 - (1 / 2 : ℝ) ^ (5 - 1))) < 1 := by
    rw [show (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ |lam i|) = 1 by simp [lam],
      show (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 3 ↦ |lam i|) = 1 by simp [lam],
      hetf.l2_opNorm_mul_transpose]; norm_num
  refine ⟨hetf, hker, fun _ ↦ by norm_num [lam], hbd, fun j ↦
    ⟨isRobustEigenvectorUpToSign_of_odd_of_mulVec_eq_zero_of_bound ⟨2, rfl⟩ (by decide) hetf.2.2.2
      (by norm_num) hker (fun _ ↦ by norm_num [lam]) hbd j, fun hrob ↦ ?_⟩⟩
  have hpos := hrob.eigenvalue_pos
    (isEuclidEigenpair_of_odd_of_mulVec_eq_zero (d := 5) ⟨2, rfl⟩ hetf.2.2.2 hker j)
  norm_num [lam] at hpos
end Theorem42

section Theorem44
variable {d n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ} {α : ℝ}
/-- Undivided Gram-identity form of Theorem 4.4 (valid for `IsUnitETF Φ α`). -/
theorem coherence_smul_sum_equiangularSign_frameCol (h : IsUnitETF Φ α) (j : Fin r) :
    α • ∑ i ∈ Finset.univ.erase j, equiangularSign Φ i j • Φ.frameCol i =
      (((r : ℝ) / n) - 1) • Φ.frameCol j := by
  have hway1 : ∑ i : Fin r, ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ • Φ.frameCol i =
      Φ.frameCol j + α • ∑ i ∈ Finset.univ.erase j, equiangularSign Φ i j • Φ.frameCol i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
      h.isUnitEquiangularSet.norm_frameCol_eq_one j, one_pow, one_smul, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_frameCol_eq_equiangularSign_mul h.2.2.2 (Finset.ne_of_mem_erase hi), smul_smul,
      mul_comm]
  have hc : (fun i : Fin r ↦ ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ) = Φᵀ *ᵥ (Φ.frameCol j).ofLp := by
    ext i; simp [mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hway2 : ∑ i : Fin r, ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ • Φ.frameCol i =
      ((r : ℝ) / n) • Φ.frameCol j := by
    rw [← toLp_mulVec_eq_sum_frameCol, hc, mulVec_mulVec, h.mul_transpose_eq_smul_one,
      smul_mulVec, one_mulVec]; rfl
  ext k; have hk := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w k) (hway1.symm.trans hway2)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢; linarith
theorem sum_equiangularSign_frameCol_of_lt (h : IsUnitETF Φ α) (hnr : n < r) (j : Fin r) :
    0 < α ∧ ∑ i ∈ Finset.univ.erase j, equiangularSign Φ i j • Φ.frameCol i =
      ((1 / α) * (((r : ℝ) / n) - 1)) • Φ.frameCol j := by
  have hn1 := h.1; have hα_pos : 0 < α := h.coherence_eq (by omega) ▸ Real.sqrt_pos.mpr
    (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hnr))
      (mul_pos (Nat.cast_pos.mpr hn1) (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega)))))
  have hsmul := congrArg ((1 / α) • ·) (coherence_smul_sum_equiangularSign_frameCol h j)
  exact ⟨hα_pos, by rwa [smul_smul, one_div_mul_cancel hα_pos.ne', one_smul, smul_smul] at hsmul⟩
/-- Counterexample for square ETFs (`r = n = 2`) where off-diagonal signed sums are orthogonal. -/
theorem errata_thm4_3_square_etf_not_collinear : let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsUnitETF Φ 0 ∧ (∀ s : Fin 2 → Fin 2 → ℝ, (∀ i j, s i j = 1 ∨ s i j = -1) →
      ¬ ∃ C : ℝ, ∑ i ∈ Finset.univ.erase (0 : Fin 2), s i 0 • Φ.frameCol i = C • Φ.frameCol 0) := by
  intro Φ; refine ⟨⟨by decide, le_rfl, ⟨by norm_num, by simp [Φ]⟩, zero_lt_one, le_rfl,
    fun j ↦ by fin_cases j <;> simp [Φ, norm_sq_eq, Fin.sum_univ_two],
    fun j k hjk ↦ by fin_cases j <;> fin_cases k <;> simp_all [Φ, PiLp.inner_apply,
      Fin.sum_univ_two]⟩, fun s hs ⟨C, hC⟩ ↦ ?_⟩
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton] at hC
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hC
  simp only [Φ, PiLp.smul_apply, frameCol_apply, Matrix.one_apply, smul_eq_mul, mul_one,
    show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, mul_zero] at h1
  rcases hs 1 0 with hpos | hneg <;> linarith
/-- Even-order eigenpair formula for `etfAllOnesTensor d Φ` (`2 ≤ d`, valid for all `r ≥ n`). -/
theorem isEuclidEigenpair_etfAllOnesTensor_of_even (heven : Even d) (hd : 2 ≤ d) (h : IsUnitETF Φ α)
    (j : Fin r) : 0 < 1 + α ^ (d - 2) * (((r : ℝ) / n) - 1) ∧
      IsEuclidEigenpair (etfAllOnesTensor d Φ)
        (1 + α ^ (d - 2) * (((r : ℝ) / n) - 1)) (Φ.frameCol j) := by
  have hmu_pos : 0 < 1 + α ^ (d - 2) * (((r : ℝ) / n) - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (pow_nonneg h.2.2.2.coherence_nonneg _)
      (sub_nonneg.mpr ((one_le_div (Nat.cast_pos.mpr h.1)).mpr (Nat.cast_le.mpr h.2.1))))
  obtain ⟨m, rfl⟩ := heven; have hj_norm := h.isUnitEquiangularSet.norm_frameCol_eq_one j
  have hodd_pow (i : Fin r) : equiangularSign Φ i j ^ (m + m - 1) = equiangularSign Φ i j := by
    rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, equiangularSign_sq, one_pow,
      one_mul]
  refine ⟨hmu_pos, norm_ne_zero_iff.mp (by rw [hj_norm]; exact one_ne_zero), ?_⟩
  rw [etfAllOnesTensor_def, euclidVecContract_symmDecompTensor (by omega : 1 ≤ m + m),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
    hj_norm, one_pow, one_pow, one_mul, one_smul]
  have herase : (∑ i ∈ Finset.univ.erase j,
      (1 * ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ ^ (m + m - 1)) • Φ.frameCol i) =
      α ^ (m + m - 2) • (α • ∑ i ∈ Finset.univ.erase j, equiangularSign Φ i j • Φ.frameCol i) := by
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [one_mul, inner_frameCol_eq_equiangularSign_mul h.2.2.2 (Finset.ne_of_mem_erase hi),
      mul_pow, hodd_pow i, smul_smul, smul_smul]
    congr 1; rw [show m + m - 1 = (m + m - 2) + 1 by omega, pow_succ]; ring
  rw [herase, coherence_smul_sum_equiangularSign_frameCol h j, smul_smul, add_smul, one_smul]
/-- Robustness criterion (Eq. (4.8)) for `etfAllOnesTensor d Φ` at even `2 ≤ d`. -/
theorem isRobustEigenvector_etfAllOnesTensor_of_bound (heven : Even d) (hd : 2 ≤ d)
    (h : IsUnitETF Φ α) (hbound : (((r : ℝ) / n) * α ^ (d - 2) * ((d : ℝ) - 1)) /
      (1 + α ^ (d - 2) * (((r : ℝ) / n) - 1)) < 1) (j : Fin r) :
    IsRobustEigenvector (etfAllOnesTensor d Φ) (Φ.frameCol j) := by
  obtain ⟨hmu_pos, heig⟩ := isEuclidEigenpair_etfAllOnesTensor_of_even heven hd h j
  rw [etfAllOnesTensor_def] at heig ⊢; have hjac :=
    realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm hd (fun _ ↦ 1)
      h.isUnitEquiangularSet.norm_frameCol_eq_one j heig hmu_pos.ne'
  have hop_le : ‖∑ i ∈ Finset.univ.erase j, ((1 : ℝ) * ⟪Φ.frameCol i, Φ.frameCol j⟫_ℝ ^ (d - 2)) •
      vecMulVec (Φ.frameCol i).ofLp (Φ.frameCol i).ofLp‖ ≤ α ^ (d - 2) * ((r : ℝ) / n) := by
    rw [← h.l2_opNorm_mul_transpose]; refine l2_opNorm_sum_smul_vecMulVec_le Φ _ _
      (pow_nonneg h.2.2.2.coherence_nonneg _) fun i hi ↦ ?_
    rw [one_mul, abs_pow, h.isUnitEquiangularSet.abs_inner_frameCol_of_ne
      (Finset.ne_of_mem_erase hi)]
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / |1 + α ^ (d - 2) * (((r : ℝ) / n) - 1)| :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))) (abs_nonneg _)
  refine isRobustEigenvector_of_realSpectralRadius_lt_one
    (h.isUnitEquiangularSet.norm_frameCol_eq_one j) heig hmu_pos
    ((hjac.trans (mul_le_mul_of_nonneg_left hop_le hd_nn)).trans_lt ?_)
  rwa [abs_of_pos hmu_pos, show (((d : ℝ) - 1) / (1 + α ^ (d - 2) * (((r : ℝ) / n) - 1))) *
    (α ^ (d - 2) * ((r : ℝ) / n)) = (((r : ℝ) / n) * α ^ (d - 2) * ((d : ℝ) - 1)) /
      (1 + α ^ (d - 2) * (((r : ℝ) / n) - 1)) by ring]
/-- Asymptotic even-order robustness for `etfAllOnesTensor d Φ` when `2 ≤ n`. -/
theorem exists_even_order_isRobustEigenvector_etfAllOnesTensor (h : IsUnitETF Φ α) (hn : 2 ≤ n) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d → Even d →
      (((r : ℝ) / n) * α ^ (d - 2) * ((d : ℝ) - 1)) / (1 + α ^ (d - 2) * (((r : ℝ) / n) - 1)) < 1 ∧
      ∀ j : Fin r, IsRobustEigenvector (etfAllOnesTensor d Φ) (Φ.frameCol j) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_mul_pow_mul_add_one_lt ((r : ℝ) / n)
    h.2.2.2.coherence_nonneg (h.coherence_lt_one_of_two_le hn) zero_lt_one)
  refine ⟨M + 2, by omega, fun d hd heven ↦ ?_⟩
  let m : ℕ := d - 2; have hden_ge : 1 ≤ 1 + α ^ (d - 2) * (((r : ℝ) / n) - 1) :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg h.2.2.2.coherence_nonneg _)
      (sub_nonneg.mpr ((one_le_div (Nat.cast_pos.mpr h.1)).mpr (Nat.cast_le.mpr h.2.1))))
  have hnum_lt : ((r : ℝ) / n) * α ^ (d - 2) * ((d : ℝ) - 1) < 1 := by
    simpa [show (d : ℝ) - 1 = (m : ℝ) + 1 by rw [show d = m + 2 by omega]; push_cast; ring,
      show d - 2 = m from rfl] using hM m (by omega)
  have hbd := (div_lt_one (zero_lt_one.trans_le hden_ge)).mpr (hnum_lt.trans_le hden_ge)
  exact ⟨hbd, isRobustEigenvector_etfAllOnesTensor_of_bound heven (by omega) h hbd⟩
/-- Counterexample in dimension `n = 1` (`r = 2`) where Eq. (4.8) is `d - 1 ≥ 1`. -/
theorem errata_thm4_3_dim1_bound_ge_one : let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    IsUnitETF Φ 1 ∧ ∀ d : ℕ, 2 ≤ d →
      1 ≤ (((2 : ℝ) / (1 : ℝ)) * (1 : ℝ) ^ (d - 2) * ((d : ℝ) - 1)) /
        (1 + (1 : ℝ) ^ (d - 2) * (((2 : ℝ) / (1 : ℝ)) - 1)) := by
  intro Φ; refine ⟨⟨le_rfl, by decide, ⟨by norm_num, by ext a b; fin_cases a; fin_cases b; simp [Φ,
    Matrix.mul_apply]⟩, zero_lt_one, zero_le_one, fun _ ↦ by simp [Φ, norm_sq_eq],
    fun _ _ _ ↦ by simp [Φ, PiLp.inner_apply]⟩, fun d hd ↦ ?_⟩
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; norm_num; linarith
end Theorem44

section Example45AndConjecture52
variable {d n : ℕ}
/-- Square `n × n` (`1 ≤ n`) matrices satisfy `IsUnitETF Φ 0 ↔ Orthonormal ℝ Φ.frameCol`. -/
theorem isUnitETF_card_eq_iff_orthonormal (hn : 1 ≤ n) (Φ : Matrix (Fin n) (Fin n) ℝ) :
    IsUnitETF Φ 0 ↔ Orthonormal ℝ Φ.frameCol := by
  rw [isUnitETF_iff, div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0),
    isETF_iff_orthogonal_of_card_eq zero_lt_one rfl, orthonormal_iff_ite]
  refine ⟨fun ⟨_, _, hdiag, hoff⟩ i j ↦ ?_, fun horth ↦ ⟨hn, le_rfl,
    fun j ↦ by simpa [real_inner_self_eq_norm_sq] using horth j j,
    fun j k hjk ↦ by simpa [hjk] using horth j k⟩⟩
  split_ifs with hij <;> [exact hij ▸ (real_inner_self_eq_norm_sq _).trans (hdiag i);
    exact hoff i j hij]
/-- For `3 ≤ d` and `0 < lam j`, `v j` is a robust eigenvector of an `odeco` tensor `T`. -/
theorem IsOdecoDecomp.isRobustEigenvector_of_pos (hd : 3 ≤ d) {T : CubicTensor d n ℝ}
    {lam : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v)
    (j : Fin n) (hpos : 0 < lam j) : IsRobustEigenvector T (v j) := by
  have heig := h.isEuclidEigenpair (by omega : 2 ≤ d) j; rw [h.2] at heig ⊢
  have hjac := realSpectralRadius_jacobianMatrix_symmDecompTensor_le_sum (by omega : 2 ≤ d)
    lam h.1.norm_eq_one j heig hpos.ne'
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [h.1.inner_eq_zero (Finset.ne_of_mem_erase hi), abs_zero,
    zero_pow (by omega : d - 2 ≠ 0), mul_zero], mul_zero] at hjac
  exact isRobustEigenvector_of_realSpectralRadius_lt_one (h.1.norm_eq_one j) heig hpos
    (hjac.trans_lt zero_lt_one)
theorem IsOdecoDecomp.isRobustEigenvectorUpToSign_of_ne_zero (hd : 3 ≤ d) {T : CubicTensor d n ℝ}
    {lam : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : IsOdecoDecomp T lam v)
    (j : Fin n) (hne : lam j ≠ 0) : IsRobustEigenvectorUpToSign T (v j) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnegT : IsOdecoDecomp (-T) (-lam) v := ⟨h.1, by rw [h.2, symmDecompTensor_neg_lam]⟩
    have hrob := hnegT.isRobustEigenvector_of_pos hd j (neg_pos.mpr hneg)
    exact (Nat.even_or_odd d).elim (fun he ↦ .of_neg_tensor_even he hrob)
      (fun ho ↦ of_neg_tensor_odd ho hrob)
  · exact (h.isRobustEigenvector_of_pos hd j hpos).isRobustEigenvectorUpToSign
/-- Counterexample at `d = 2` for `odeco` robustness (`lam = ![1, 2]`, `v i = e_i`). -/
theorem errata_example4_4_odeco_d2_not_robust :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let lam : Fin 2 → ℝ := ![1, 2]
    IsOdecoDecomp (symmDecompTensor 2 lam v) lam v ∧ (∀ i, 0 < lam i) ∧
      ¬ IsRobustEigenvector (symmDecompTensor 2 lam v) (v 0) ∧
      ¬ IsRobustEigenvectorUpToSign (symmDecompTensor 2 lam v) (v 0) := by
  intro v lam; have hon : Orthonormal ℝ v := orthonormal_single; let T := symmDecompTensor 2 lam v
  have hTeval (y : EuclideanSpace ℝ (Fin 2)) :
      euclidVecContract T y = WithLp.toLp 2 ![y 0, 2 * y 1] := by
    ext a; rw [show T = symmDecompTensor 2 lam v from rfl,
      euclidVecContract_symmDecompTensor (by decide : 1 ≤ 2), Fin.sum_univ_two]
    fin_cases a <;> simp [lam, v, PiLp.inner_apply, EuclideanSpace.single]
  have hnot_up : ¬ IsRobustEigenvectorUpToSign T (v 0) := by
    rintro ⟨_, _, ε, hε, hconv⟩; let t : ℝ := min (ε / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one; let x₀ := v 0 + t • v 1
    have hx₀_mem : x₀ ∈ Metric.ball (v 0) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, hon.norm_eq_one 1, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have horbit (k : ℕ) : 0 < ((tensorPowerMap T)^[k] x₀) 0 ∧
        ((2 : ℝ) ^ k * t) * ((tensorPowerMap T)^[k] x₀) 0 = ((tensorPowerMap T)^[k] x₀) 1 := by
      induction k with
      | zero => simp [x₀, v, EuclideanSpace.single]
      | succ k ih =>
        rw [Function.iterate_succ_apply']; let y := (tensorPowerMap T)^[k] x₀
        have hcy0 : (euclidVecContract T y) 0 = y 0 := by simp [hTeval y]
        have hcy_pos : 0 < ‖euclidVecContract T y‖ :=
          norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hcy0; linarith [ih.1]
        refine ⟨?_, ?_⟩
        · rw [tensorPowerMap_def, PiLp.smul_apply, smul_eq_mul, hcy0]
          exact mul_pos (inv_pos.mpr hcy_pos) ih.1
        · rw [tensorPowerMap_def, hTeval y]; simp only [PiLp.smul_apply, smul_eq_mul,
            cons_val_zero, cons_val_one]; rw [← ih.2, pow_succ']; ring
    obtain ⟨s, hs_abs, hs_tend⟩ := hconv x₀ hx₀_mem
    have hev : ∀ᶠ k : ℕ in atTop,
        |(s k • (tensorPowerMap T)^[k] x₀) 0| - |(s k • (tensorPowerMap T)^[k] x₀) 1| ≤ 0 := by
      filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
        ht_pos).eventually_ge_atTop 1] with k hkt
      obtain ⟨hy0, hy_rel⟩ := horbit k; rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, abs_mul, abs_mul, hs_abs k, one_mul, one_mul, ← hy_rel, abs_of_pos hy0,
        abs_of_pos (mul_pos (by linarith) hy0)]; nlinarith
    have hdiff : Tendsto (fun k : ℕ ↦ |(s k • (tensorPowerMap T)^[k] x₀) 0| -
        |(s k • (tensorPowerMap T)^[k] x₀) 1|) atTop (𝓝 1) := by
      rw [show (1 : ℝ) = |(v 0) 0| - |(v 0) 1| by simp [v, EuclideanSpace.single]]
      exact (((continuous_abs.comp (proj 0).continuous).sub
        (continuous_abs.comp (proj 1).continuous)).tendsto (v 0)).comp hs_tend
    linarith [le_of_tendsto hdiff hev]
  exact ⟨⟨hon, rfl⟩, fun i ↦ by fin_cases i <;> norm_num [lam],
    fun hrob ↦ hnot_up hrob.isRobustEigenvectorUpToSign, hnot_up⟩
/-- **Conjecture 5.2 (Muller–Robeva–Usevich, `arXiv:2111.06880v3`,
`main_revision1.tex:844–846`)**: perturbation stability of robust ETF eigenvectors. -/
@[expose] def ETFPerturbationStabilityConjecture : Prop :=
  ∀ ⦃d n r : ℕ⦄, 2 ≤ d → ∀ (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ), IsUnitETF Φ α → ∀ lam j,
    IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j) → ∀ ε > 0, ∃ δ > 0,
      ∀ E : CubicTensor d n ℝ, E.IsSymmetric → frobeniusNorm E < δ → ∃ w,
        ‖w - Φ.frameCol j‖ < ε ∧ IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol + E) w
theorem etfPerturbationStabilityConjecture_def : ETFPerturbationStabilityConjecture =
    (∀ ⦃d n r : ℕ⦄, 2 ≤ d → ∀ (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ), IsUnitETF Φ α → ∀ lam j,
      IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j) → ∀ ε > 0, ∃ δ > 0,
        ∀ E : CubicTensor d n ℝ, E.IsSymmetric → frobeniusNorm E < δ → ∃ w,
          ‖w - Φ.frameCol j‖ < ε ∧
            IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol + E) w) := rfl
@[simp, grind =] theorem etfPerturbationStabilityConjecture_iff :
    ETFPerturbationStabilityConjecture ↔
      ∀ ⦃d n r : ℕ⦄, 2 ≤ d → ∀ (Φ : Matrix (Fin n) (Fin r) ℝ) (α : ℝ), IsUnitETF Φ α → ∀ lam j,
        IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j) → ∀ ε > 0, ∃ δ > 0,
          ∀ E : CubicTensor d n ℝ, E.IsSymmetric → frobeniusNorm E < δ → ∃ w,
            ‖w - Φ.frameCol j‖ < ε ∧
              IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol + E) w := Iff.rfl
/-- Unconditional zero-perturbation check (`E = 0`) for `ETFPerturbationStabilityConjecture`. -/
theorem exists_close_isRobustEigenvector_zero_perturbation {r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ)
    (lam : Fin r → ℝ) (j : Fin r)
    (hrob : IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol) (Φ.frameCol j)) {ε : ℝ}
    (hε : 0 < ε) : (0 : CubicTensor d n ℝ).IsSymmetric ∧
      frobeniusNorm (0 : CubicTensor d n ℝ) = 0 ∧ ∃ w : EuclideanSpace ℝ (Fin n),
        ‖w - Φ.frameCol j‖ < ε ∧ IsRobustEigenvector (symmDecompTensor d lam Φ.frameCol + 0) w :=
  ⟨fun _ _ ↦ rfl, frobeniusNorm_zero, Φ.frameCol j, by simpa using hε, by simpa using hrob⟩
end Example45AndConjecture52
end Papers.arxiv_2111_06880
