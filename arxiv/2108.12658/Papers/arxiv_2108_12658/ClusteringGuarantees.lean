module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2108_12658.Defs

import PaperLib.Analysis.Matrix.SubspaceSingularValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Clustering Guarantees from Laplacian Left Singular Vectors

Formalizes the left singular vector clustering guarantees and principal-submatrix Perron-root
bounds from Sections 2.2 and 2.4 of Sam Cole and Steve Kirkland, *"Clusters in Markov chains via
singular vectors of Laplacian matrices"* (`arXiv:2108.12658v1`):

1. **Zero-Tolerance Left Singular Vectors on Completely Decoupled Chains (Section 2.2)**:
   characterization of left `0`-singular vectors of `1 - T`, vanishing of the second smallest
   Laplacian singular value on completely decoupled chains, blockwise proportionality of `|u|` to
   each block's unique stationary distribution on irreducibly completely decoupled chains, and
   existence of mixed-sign unit left `0`-singular vectors recovering positive stationary multiples
   on all blocks with identity coupling matrix.
2. **Minimum of Maximum Scaled `ℓ¹` Norms (Section 2.4)**: the sharp two-block `ℓ¹`/`ℓ²` lower
   bound `1 / √(l + r) ≤ max ((∑ xᵢ)/√l) ((∑ yⱼ)/√r)` on nonnegative unit vectors, the
   two-coordinate norm-preserving compression step, and attainment at single-coordinate multiples.
3. **Small Singular Value Implies Large Coupling Diagonal and Perron Radius Bounds (Section 2.4)**:
   the `(n - m + 2) × (n - m + 2)` coupling matrix on `Fin 2 ⊕ {i : ι // i ∉ S₁ ∪ S₂}` with
   explicit block formulas, mixed-sign existence on unit left singular vectors orthogonal to
   `1 - T`, the `1 - σ √m ≥ 1 - σ √n` lower bound on the maximum of the first two coupling
   diagonal entries, and the lower bounds `1 - σ (v₁ ⬝ᵥ x₁) ≤ ρ₁` on principal-submatrix Perron
   roots.

See `Papers/arxiv_2108_12658/SmallDiagExample.lean` for the small-second-diagonal coupling
counterexample (Section 2.4 & Appendix A) and `Papers/arxiv_2108_12658/CouplingPerturbation.lean`
for the converse perturbation bounds from diagonally dominant coupling matrices (Section 2.5).
Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `leftZeroSingularVec_iff_vecMul_eq`, `zero_secondSmallestSV_of_isCompletelyDecoupled`,
  `leftZeroSingularVec_block_smul_stationary`,
  `exists_mixedSign_leftZeroSingularVec_stationary`
- `two_coord_shift_norm_and_sum_lt`, `min_max_scaled_l1_ge`, `min_max_scaled_l1_attained`,
  `isLeast_max_scaled_l1`
- `singularSignPartition`, `singularSignWeight`, `card_singularSignIndex`,
  `surjective_singularSignPartition`, `small_sing_couplingMatrix_blocks`,
  `exists_pos_and_neg_of_leftSingularVec`, `small_sing_implies_coupling_diag`,
  `perron_radius_lower_bound`, `perronRoot_submatrix_lower_bound_of_isIrreducible`,
  `perronRoot_secondBlock_lower_bound_of_isIrreducible`,
  `not_secondBlock_perron_bound_unnegated_fin_two`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`):
  - Section 2.2 (L301, L328–330): `zero_secondSmallestSV_of_isCompletelyDecoupled`,
    `leftZeroSingularVec_block_smul_stationary`,
    `exists_mixedSign_leftZeroSingularVec_stationary`.
  - Section 2.4 (L512–572, L604–613): `min_max_scaled_l1_ge`, `min_max_scaled_l1_attained`,
    `small_sing_implies_coupling_diag`,
    `small_sing_couplingMatrix_blocks` (Remark L559–572), `perron_radius_lower_bound`,
    `perronRoot_submatrix_lower_bound_of_isIrreducible`,
    `perronRoot_secondBlock_lower_bound_of_isIrreducible`, and
    `not_secondBlock_perron_bound_unnegated_fin_two` (Remark L604–613).

## Formalization Notes

- **Section 2.4 (`arXiv:2108.12658v1`, L551 and Remark L606–609)**: With
  `uᵀ = [u₁ᵀ | -u₂ᵀ | 0ᵀ]` (L514) and `v = [v₁, v₂, v₃]ᵀ` (L548), the second block of
  `uᵀ (I - T) = σ vᵀ` gives `u₂ᵀ (I - T₂₂) ≤ -σ v₂ᵀ` (with `-v₂` rather than `+v₂`);
  Cauchy–Schwarz `|-v₂ᵀ 1| ≤ √(m - l)` immediately restores L554, while on the second block of
  Remark L606–609 the unnegated inequality `ρ₂ ≥ 1 - σ v₂ᵀ x₂` fails on a symmetric `2 × 2`
  irreducible stochastic matrix (`not_secondBlock_perron_bound_unnegated_fin_two`) and holds with
  `+ σ v₂ᵀ x₂` (`perronRoot_secondBlock_lower_bound_of_isIrreducible`).
-/

public section

namespace Papers.arxiv_2108_12658

open scoped Matrix InnerProductSpace

/-! ### 1. Zero-Tolerance Left Singular Vectors on Completely Decoupled Chains -/

section ZeroToleranceDecoupled

/-- A vector `u` lies in the kernel of `(1 - M) * (1 - M)ᵀ` (left `0`-singular subspace of `1 - M`)
if and only if `u ᵥ* M = u`. -/
theorem leftZeroSingularVec_iff_vecMul_eq {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (u : S → ℝ) :
    ((1 - M) * (1 - M)ᵀ) *ᵥ u = 0 ↔ u ᵥ* M = u := by
  constructor
  · intro h
    have hdot : (((1 - M)ᵀ *ᵥ u) ⬝ᵥ ((1 - M)ᵀ *ᵥ u)) = 0 := by
      calc
        ((1 - M)ᵀ *ᵥ u) ⬝ᵥ ((1 - M)ᵀ *ᵥ u)
            = u ⬝ᵥ ((1 - M) *ᵥ ((1 - M)ᵀ *ᵥ u)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = u ⬝ᵥ (((1 - M) * (1 - M)ᵀ) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h, dotProduct_zero]
    have hzero : ∀ j : S, ((1 - M)ᵀ *ᵥ u) j = 0 := by
      intro j
      have hsq : ∑ k : S, ((1 - M)ᵀ *ᵥ u) k ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsq j
        (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj0
    ext j
    have hj := hzero j
    rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply,
      sub_eq_zero] at hj
    exact hj.symm
  · intro hu
    have h1 : (1 - M)ᵀ *ᵥ u = 0 := by
      rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_one, hu, sub_self]
    rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-- On any completely decoupled transition matrix `T` (`k ≥ 2` nonempty blocks), the second
smallest singular value `σ_{n - 2}(1 - T)` vanishes. -/
theorem zero_secondSmallestSV_of_isCompletelyDecoupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsCompletelyDecoupled T) :
    ((1 - T).toEuclideanLin).singularValues (Fintype.card ι - 2) = 0 := by
  have hsto : T ∈ Matrix.rowStochastic ℝ ι := hT.mem_rowStochastic
  obtain ⟨k, π, hk, hsurj, hoff, _⟩ := isCompletelyDecoupled_def T |>.mp hT
  let c₀ : Fin k := ⟨0, by omega⟩
  let c₁ : Fin k := ⟨1, by omega⟩
  have hc_ne : c₀ ≠ c₁ := by simp [c₀, c₁]
  let F : Fin 2 → Finset ι := fun b ↦
    Finset.univ.filter fun i ↦ π i = if b = 0 then c₀ else c₁
  have hF_pos : ∀ b : Fin 2, 0 < (F b).card := fun b ↦ by
    obtain ⟨i₀, hi₀⟩ := hsurj (if b = 0 then c₀ else c₁)
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let e : Fin 2 → EuclideanSpace ℝ ι := fun b ↦
    WithLp.toLp 2 fun i ↦ if i ∈ F b then ((F b).card : ℝ)⁻¹.sqrt else 0
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, e]
    by_cases hab : a = b
    · subst hab
      have hpos : (0 : ℝ) < (F a).card := Nat.cast_pos.mpr (hF_pos a)
      have hflt : Finset.univ.filter (fun i : ι ↦ i ∈ F a) = F a := by ext i; simp
      have hsum :
          (∑ i : ι, (if i ∈ F a then √((F a).card : ℝ)⁻¹ else 0) *
              (if i ∈ F a then √((F a).card : ℝ)⁻¹ else 0)) =
            ∑ _i ∈ F a, ((F a).card : ℝ)⁻¹ := by
        calc
          (∑ i : ι, (if i ∈ F a then √((F a).card : ℝ)⁻¹ else 0) *
              (if i ∈ F a then √((F a).card : ℝ)⁻¹ else 0))
              = ∑ i : ι, if i ∈ F a then ((F a).card : ℝ)⁻¹ else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  by_cases hi : i ∈ F a
                  · simp only [hi, ↓reduceIte]
                    exact Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)
                  · simp [hi]
          _ = ∑ _i ∈ F a, ((F a).card : ℝ)⁻¹ := by
                rw [← Finset.sum_filter, hflt]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
      simp
    · have hdisj : ∀ i : ι, ¬ (i ∈ F a ∧ i ∈ F b) := by
        rintro i ⟨ha, hb⟩
        rw [Finset.mem_filter] at ha hb
        have heq : (if a = 0 then c₀ else c₁) = (if b = 0 then c₀ else c₁) := ha.2.symm.trans hb.2
        fin_cases a <;> fin_cases b <;> simp_all
      simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i ∈ F a
      · have hib : i ∉ F b := fun hib ↦ hdisj i ⟨hia, hib⟩
        simp [hia, hib]
      · simp [hia]
  have hker : ∀ b : Fin 2, ‖(1 - T).toEuclideanLin (e b)‖ ≤ 0 := fun b ↦ by
    suffices h0 : (1 - T).toEuclideanLin (e b) = 0 by rw [h0, norm_zero]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply, e]
    have hsum :
        (T *ᵥ fun j ↦ if j ∈ F b then √((F b).card : ℝ)⁻¹ else 0) i =
          if i ∈ F b then √((F b).card : ℝ)⁻¹ else 0 := by
      simp only [Matrix.mulVec, dotProduct]
      by_cases hi : i ∈ F b
      · have hπi : π i = if b = 0 then c₀ else c₁ := (Finset.mem_filter.mp hi).2
        have h1 :
            (∑ j : ι, T i j * if j ∈ F b then √((F b).card : ℝ)⁻¹ else 0) =
              ∑ j : ι, T i j * √((F b).card : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ F b
          · simp [hj]
          · have hπj : π j ≠ π i := by
              intro hEq
              exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.trans hπi⟩)
            rw [hoff i j hπj.symm]; simp
        rw [h1, ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hsto i, one_mul,
          ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j ∈ F b
        · have hπj : π j = if b = 0 then c₀ else c₁ := (Finset.mem_filter.mp hj).2
          have hπi : π i ≠ π j := fun hEq ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.trans hπj⟩)
          rw [hoff i j hπi, zero_mul]
        · simp [hj]
    change (if i ∈ F b then √((F b).card : ℝ)⁻¹ else 0) -
        (T *ᵥ fun j ↦ if j ∈ F b then √((F b).card : ℝ)⁻¹ else 0) i = 0
    rw [hsum, sub_self]
  have hle := Matrix.singularValues_toEuclideanLin_sub_le_sqrt_card_mul_of_orthonormal
    (1 - T) horth (k := 2) (by decide) (by simp) hker
  rw [mul_zero] at hle
  exact le_antisymm hle (LinearMap.singularValues_nonneg _ _)

/-- On an irreducibly completely decoupled chain `T` along `π : ι → Fin k`, every vector `u` in the
left `0`-singular subspace of `1 - T` restricts on each block `c` to a scalar multiple of that
block's unique stationary distribution (and `|u|` restricts to a nonnegative scalar multiple). -/
theorem leftZeroSingularVec_block_smul_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k}
    (hsurj : Function.Surjective π)
    (hoff : ∀ i j, π i ≠ π j → T i j = 0)
    (hblock : ∀ c : Fin k,
      let B := T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
      B ∈ Matrix.rowStochastic ℝ {i : ι // π i = c} ∧ B.IsIrreducible)
    {u : ι → ℝ} (hu : ((1 - T) * (1 - T)ᵀ) *ᵥ u = 0) (c : Fin k) :
    let B := T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
    ∃! μ : {i : ι // π i = c} → ℝ, (∀ x, 0 < μ x) ∧ (∑ x, μ x = 1) ∧ μ ᵥ* B = μ ∧
      ∃ α : ℝ, (∀ x : {i : ι // π i = c}, u x.1 = α * μ x) ∧
        (∀ x : {i : ι // π i = c}, |u x.1| = |α| * μ x) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hsurj c
  have _ : Nonempty {i : ι // π i = c} := ⟨⟨i₀, hi₀⟩⟩
  let B : Matrix {i : ι // π i = c} {i : ι // π i = c} ℝ :=
    T.submatrix (fun x ↦ x.1) (fun x ↦ x.1)
  obtain ⟨hB_sto, hB_irr⟩ := hblock c
  obtain ⟨μ, ⟨hμ_pos, hμ_sum, hμB⟩, hμ_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hB_sto hB_irr
  have huT : u ᵥ* T = u := (leftZeroSingularVec_iff_vecMul_eq T u).mp hu
  let uc : {i : ι // π i = c} → ℝ := fun x ↦ u x.1
  have hucB : uc ᵥ* B = uc := by
    ext y
    have hy := congrFun huT y.1
    simp only [Matrix.vecMul, dotProduct] at hy ⊢
    change ∑ x : {i : ι // π i = c}, u x.1 * T x.1 y.1 = u y.1
    rw [← hy]
    have hpart :
        (∑ i : ι, u i * T i y.1) = ∑ i ∈ Finset.univ.filter (fun i ↦ π i = c), u i * T i y.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hic
      · rfl
      · rw [hoff i y.1 (by rw [y.2]; exact hic), mul_zero]
    rw [hpart, ← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ π i = c)]
    let e : {i : ι // i ∈ Finset.univ.filter (fun i ↦ π i = c)} ≃ {i : ι // π i = c} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have hTμ : Bᵀ *ᵥ μ = (1 : ℝ) • μ := by rwa [Matrix.mulVec_transpose, one_smul]
  have hTuc : Bᵀ *ᵥ uc = (1 : ℝ) • uc := by rwa [Matrix.mulVec_transpose, one_smul]
  obtain ⟨α, hα⟩ := hB_irr.transpose.exists_eq_smul_of_mulVec_eq_smul hμ_pos hTμ hTuc
  refine ⟨μ, ⟨hμ_pos, hμ_sum, hμB, α, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun μ' ⟨hμ'_pos, hμ'_sum, hμ'B, _⟩ ↦ hμ_uniq μ' ⟨hμ'_pos, hμ'_sum, hμ'B⟩⟩
  · exact congrFun hα x
  · have hx : u x.1 = α * μ x := congrFun hα x
    rw [hx, abs_mul, abs_of_pos (hμ_pos x)]

/-- On any irreducibly completely decoupled chain `T` (`k ≥ 2` blocks), there exists a unit left
`0`-singular vector `u` of `1 - T` with mixed signs such that on every direct summand `c`, `|u|` is
a strictly positive scalar multiple of that summand's stationary distribution and the resulting
coupling matrix `couplingMatrix π |u| T` is the `k × k` identity. -/
theorem exists_mixedSign_leftZeroSingularVec_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {k : ℕ} {π : ι → Fin k}
    (hk : 2 ≤ k) (hsurj : Function.Surjective π)
    (hoff : ∀ i j, π i ≠ π j → T i j = 0)
    (hblock : ∀ c : Fin k,
      let B := T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
      B ∈ Matrix.rowStochastic ℝ {i : ι // π i = c} ∧ B.IsIrreducible) :
    ∃ u : ι → ℝ,
      ∑ i, u i ^ 2 = 1 ∧
      ((1 - T) * (1 - T)ᵀ) *ᵥ u = 0 ∧
      (∃ i, 0 < u i) ∧
      (∃ j, u j < 0) ∧
      couplingMatrix π (fun i ↦ |u i|) T = 1 ∧
      ∀ c : Fin k,
        let B := T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
        ∃ μ : {i : ι // π i = c} → ℝ, (∀ x, 0 < μ x) ∧ (∑ x, μ x = 1) ∧ μ ᵥ* B = μ ∧
          ∃ α > 0, ∀ x : {i : ι // π i = c}, |u x.1| = α * μ x := by
  classical
  have hne : ∀ c : Fin k, Nonempty {i : ι // π i = c} := fun c ↦
    let ⟨i₀, hi₀⟩ := hsurj c; ⟨⟨i₀, hi₀⟩⟩
  have hex : ∀ c : Fin k, ∃ μ : {i : ι // π i = c} → ℝ,
      (∀ x, 0 < μ x) ∧ (∑ x, μ x = 1) ∧
      μ ᵥ* T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) = μ :=
    fun c ↦ by
      have _ := hne c
      obtain ⟨μ, hμ, _⟩ := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
        (hblock c).1 (hblock c).2
      exact ⟨μ, hμ⟩
  choose μ hμ_pos hμ_sum hμ_stat using hex
  let normSq : Fin k → ℝ := fun c ↦ ∑ x : {i : ι // π i = c}, μ c x ^ 2
  have hnormSq_pos : ∀ c : Fin k, 0 < normSq c := fun c ↦ by
    obtain ⟨x₀⟩ := hne c
    exact Finset.sum_pos (fun x _ ↦ sq_pos_of_pos (hμ_pos c x)) ⟨x₀, Finset.mem_univ x₀⟩
  let c₀ : Fin k := ⟨0, by omega⟩
  let sgn : Fin k → ℝ := fun c ↦
    if c = c₀ then (2 : ℝ)⁻¹.sqrt else -((2 * ((k - 1 : ℕ) : ℝ))⁻¹.sqrt)
  let scale : Fin k → ℝ := fun c ↦ sgn c / (normSq c).sqrt
  let u : ι → ℝ := fun i ↦ scale (π i) * μ (π i) ⟨i, rfl⟩
  have hu_eq : ∀ (c : Fin k) (i : ι) (hi : π i = c), u i = scale c * μ c ⟨i, hi⟩ := by
    intro c i hi
    subst hi
    rfl
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpart :
        ∑ i : ι, u i ^ 2 =
          ∑ c : Fin k, ∑ i ∈ Finset.univ.filter (fun i ↦ π i = c), u i ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (π i)) _).symm
    rw [hpart]
    have hblock_sq : ∀ c : Fin k,
        (∑ i ∈ Finset.univ.filter (fun i ↦ π i = c), u i ^ 2) = sgn c ^ 2 := fun c ↦ by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ π i = c)]
      let e : {i : ι // i ∈ Finset.univ.filter (fun i ↦ π i = c)} ≃ {i : ι // π i = c} :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e _ (fun x : {i : ι // π i = c} ↦ (scale c * μ c x) ^ 2)]
      · simp only [mul_pow, ← Finset.mul_sum]
        change scale c ^ 2 * normSq c = sgn c ^ 2
        simp only [scale, div_pow, Real.sq_sqrt (hnormSq_pos c).le]
        exact div_mul_cancel₀ _ (hnormSq_pos c).ne'
      · intro x
        rw [hu_eq c x.1 (Finset.mem_filter.mp x.2).2]
        rfl
    simp_rw [hblock_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    have herase :
        (∑ c ∈ Finset.univ.erase c₀, sgn c ^ 2) =
          ∑ _c ∈ Finset.univ.erase c₀, (2 * ((k - 1 : ℕ) : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc0 : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      have hpos : (0 : ℝ) ≤ (2 * ((k - 1 : ℕ) : ℝ))⁻¹ := by positivity
      dsimp only [sgn]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc0, neg_sq, Real.sq_sqrt hpos]
    have hk1 : (k - 1 : ℕ) ≠ 0 := by omega
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [sgn, ↓reduceIte, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have hcast : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1
    field_simp [hcast]
    ring
  · rw [leftZeroSingularVec_iff_vecMul_eq]
    ext j
    simp only [Matrix.vecMul, dotProduct]
    have hpart :
        (∑ i : ι, u i * T i j) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ π i = π j), u i * T i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hij
      · rfl
      · rw [hoff i j hij, mul_zero]
    rw [hpart, ← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ π i = π j)]
    let c := π j
    let e : {i : ι // i ∈ Finset.univ.filter (fun i ↦ π i = c)} ≃ {i : ι // π i = c} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun x : {i : ι // π i = c} ↦ scale c * μ c x * T x.1 j)]
    · have hstat_j := congrFun (hμ_stat c) ⟨j, rfl⟩
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at hstat_j
      calc
        (∑ x : {i : ι // π i = c}, scale c * μ c x * T x.1 j)
            = scale c * ∑ x : {i : ι // π i = c}, μ c x * T x.1 j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = scale c * μ c ⟨j, rfl⟩ := by rw [hstat_j]
        _ = u j := rfl
    · intro x
      rw [hu_eq c x.1 (Finset.mem_filter.mp x.2).2]
      rfl
  · obtain ⟨i₀, hi₀⟩ := hsurj c₀
    refine ⟨i₀, ?_⟩
    have h1 : 0 < sgn c₀ := by simp [sgn]
    have h2 : 0 < scale c₀ := div_pos h1 (Real.sqrt_pos.mpr (hnormSq_pos c₀))
    rw [hu_eq c₀ i₀ hi₀]
    exact mul_pos h2 (hμ_pos c₀ ⟨i₀, hi₀⟩)
  · let c₁ : Fin k := ⟨1, by omega⟩
    have hc10 : c₁ ≠ c₀ := by simp [c₀, c₁]
    obtain ⟨i₁, hi₁⟩ := hsurj c₁
    refine ⟨i₁, ?_⟩
    have hk1 : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : sgn c₁ < 0 := by
      simp only [sgn, hc10, ↓reduceIte, Left.neg_neg_iff]
      exact Real.sqrt_pos.mpr (by positivity)
    have h2 : scale c₁ < 0 := div_neg_of_neg_of_pos h1 (Real.sqrt_pos.mpr (hnormSq_pos c₁))
    rw [hu_eq c₁ i₁ hi₁]
    exact mul_neg_of_neg_of_pos h2 (hμ_pos c₁ ⟨i₁, hi₁⟩)
  · have hsto : T ∈ Matrix.rowStochastic ℝ ι :=
      IsCompletelyDecoupled.mem_rowStochastic
        (isCompletelyDecoupled_def T |>.mpr ⟨k, π, hk, hsurj, hoff, fun c ↦ (hblock c).1⟩)
    have hw_pos : ∀ i : ι, 0 < |u i| := fun i ↦ by
      have hsgn_ne : sgn (π i) ≠ 0 := by
        by_cases h0 : π i = c₀
        · simp [sgn, h0]
        · have hk1 : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          simp only [sgn, h0, ↓reduceIte, neg_ne_zero]
          exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsc_ne : scale (π i) ≠ 0 :=
        div_ne_zero hsgn_ne (Real.sqrt_pos.mpr (hnormSq_pos (π i))).ne'
      exact abs_pos.mpr (mul_ne_zero hsc_ne (hμ_pos (π i) ⟨i, rfl⟩).ne')
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, couplingMatrix_apply, couplingEntry_apply]
      obtain ⟨r₀, hr₀⟩ := hsurj a
      have hden : 0 < ∑ r ∈ Finset.univ.filter (fun r ↦ π r = a), |u r| :=
        Finset.sum_pos (fun r _ ↦ hw_pos r) ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
      rw [div_eq_one_iff_eq hden.ne']
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Finset.mul_sum]
      have hra : π r = a := (Finset.mem_filter.mp hr).2
      have hrow : ∑ s ∈ Finset.univ.filter (fun s ↦ π s = a), T r s = ∑ s : ι, T r s := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hsa
        · rfl
        · exact (hoff r s (by rw [hra]; exact Ne.symm hsa)).symm
      rw [hrow, Matrix.sum_row_of_mem_rowStochastic hsto r, mul_one]
    · rw [Matrix.one_apply_ne hab, couplingMatrix_apply, couplingEntry_apply]
      have hnum :
          (∑ r ∈ Finset.univ.filter (fun r ↦ π r = a),
            ∑ s ∈ Finset.univ.filter (fun s ↦ π s = b), |u r| * T r s) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
        have hra : π r = a := (Finset.mem_filter.mp hr).2
        have hsb : π s = b := (Finset.mem_filter.mp hs).2
        rw [hoff r s (by rw [hra, hsb]; exact hab), mul_zero]
      rw [hnum, zero_div]
  · intro c
    have hsgn_ne : sgn c ≠ 0 := by
      by_cases h0 : c = c₀
      · simp [sgn, h0]
      · have hk1 : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        simp only [sgn, h0, ↓reduceIte, neg_ne_zero]
        exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hα_pos : 0 < |scale c| :=
      abs_pos.mpr (div_ne_zero hsgn_ne (Real.sqrt_pos.mpr (hnormSq_pos c)).ne')
    refine ⟨μ c, hμ_pos c, hμ_sum c, hμ_stat c, |scale c|, hα_pos, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [hu_eq c i hi, abs_mul, abs_of_pos (hμ_pos c ⟨i, hi⟩)]

end ZeroToleranceDecoupled

/-! ### 2. Minimum of Maximum Scaled `ℓ¹` Norms -/

section MaxScaledL1

/-- Norm-preserving two-coordinate compression step: if a nonnegative vector `x` has two strictly
positive coordinates `x i₁ > 0` and `x i₂ > 0` (`i₁ ≠ i₂`), shifting `x i₂` onto `i₁` and rescaling
preserves `∑ i, x i ^ 2` while strictly decreasing `∑ i, x i`. -/
theorem two_coord_shift_norm_and_sum_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (hx₁ : 0 < x i₁) (hx₂ : 0 < x i₂) :
    let S := ∑ i : ι, x i ^ 2
    let x' : ι → ℝ := fun i ↦
      Real.sqrt (S / (S + 2 * x i₁ * x i₂)) *
        (x i + x i₂ * ((if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0)))
    (∀ i, 0 ≤ x' i) ∧ ∑ i, x' i ^ 2 = S ∧ ∑ i, x' i < ∑ i, x i := by
  intro S x'
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₁, Finset.mem_univ i₁, sq_pos_of_pos hx₁⟩
  have hden_pos : 0 < S + 2 * x i₁ * x i₂ := by positivity
  let y : ι → ℝ := fun i ↦
    x i + x i₂ * ((if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0))
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ by
    dsimp only [y]
    by_cases h1 : i = i₁
    · rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      linarith [hx i₁, hx i₂]
    · by_cases h2 : i = i₂
      · rw [h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        linarith
      · simp [h1, h2, hx i]
  have hy_sq : ∑ i : ι, y i ^ 2 = S + 2 * x i₁ * x i₂ := by
    have split_sum (f : ι → ℝ) :
        ∑ i : ι, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
      have hi₁ : i₁ ∈ (Finset.univ : Finset ι) := Finset.mem_univ i₁
      have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
      rw [← Finset.add_sum_erase _ _ hi₁, ← Finset.add_sum_erase _ _ hi₂, add_assoc]
    rw [split_sum (fun i ↦ y i ^ 2), show S = ∑ i : ι, x i ^ 2 from rfl,
      split_sum (fun i ↦ x i ^ 2)]
    have hrest :
        (∑ i ∈ (Finset.univ.erase i₁).erase i₂, y i ^ 2) =
          ∑ i ∈ (Finset.univ.erase i₁).erase i₂, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [y, h1, h2]
    rw [hrest]
    simp only [y, ↓reduceIte, hne, hne.symm]
    ring
  have hy_sum : ∑ i : ι, y i = ∑ i : ι, x i := by
    simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  refine ⟨fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (hy_nonneg i), ?_, ?_⟩
  · simp only [x', mul_pow, ← Finset.mul_sum]
    change (Real.sqrt (S / (S + 2 * x i₁ * x i₂))) ^ 2 * ∑ i, y i ^ 2 = S
    rw [Real.sq_sqrt (div_nonneg hS_pos.le hden_pos.le), hy_sq, div_mul_cancel₀ _ hden_pos.ne']
  · simp only [x', ← Finset.mul_sum]
    change Real.sqrt (S / (S + 2 * x i₁ * x i₂)) * ∑ i, y i < ∑ i, x i
    rw [hy_sum]
    have hx_sum_pos : 0 < ∑ i : ι, x i :=
      Finset.sum_pos' (fun i _ ↦ hx i) ⟨i₁, Finset.mem_univ i₁, hx₁⟩
    have hlt1 : Real.sqrt (S / (S + 2 * x i₁ * x i₂)) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hden_pos]
      linarith [mul_pos hx₁ hx₂]
    exact mul_lt_of_lt_one_left hx_sum_pos hlt1

/-- For `1 ≤ l`, `1 ≤ r`, and nonnegative vectors `x : Fin l → ℝ`, `y : Fin r → ℝ` with
`∑ i, x i ^ 2 + ∑ j, y j ^ 2 = 1`,
`1 / √(l + r) ≤ max ((∑ i, x i) / √l) ((∑ j, y j) / √r)`. -/
theorem min_max_scaled_l1_ge {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r)
    {x : Fin l → ℝ} {y : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hnorm : ∑ i, x i ^ 2 + ∑ j, y j ^ 2 = 1) :
    1 / Real.sqrt (l + r) ≤
      max ((∑ i, x i) / Real.sqrt l) ((∑ j, y j) / Real.sqrt r) := by
  set M := max ((∑ i, x i) / Real.sqrt l) ((∑ j, y j) / Real.sqrt r)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlr_pos : (0 : ℝ) < (l : ℝ) + (r : ℝ) := add_pos hl_pos hr_pos
  have hM_nonneg : 0 ≤ M :=
    le_trans (div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) (Real.sqrt_nonneg _)) (le_max_left _ _)
  have hx_le : ∑ i, x i ≤ M * Real.sqrt l :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hl_pos)).mp (le_max_left _ _)
  have hy_le : ∑ j, y j ≤ M * Real.sqrt r :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hr_pos)).mp (le_max_right _ _)
  have hx_sq : ∑ i, x i ^ 2 ≤ M ^ 2 * l := calc
    ∑ i, x i ^ 2 ≤ (∑ i, x i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hx i
    _ ≤ (M * Real.sqrt l) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hx i) hx_le 2
    _ = M ^ 2 * l := by rw [mul_pow, Real.sq_sqrt hl_pos.le]
  have hy_sq : ∑ j, y j ^ 2 ≤ M ^ 2 * r := calc
    ∑ j, y j ^ 2 ≤ (∑ j, y j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hy j
    _ ≤ (M * Real.sqrt r) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hy j) hy_le 2
    _ = M ^ 2 * r := by rw [mul_pow, Real.sq_sqrt hr_pos.le]
  have h1 : 1 ≤ M ^ 2 * ((l : ℝ) + (r : ℝ)) := by linarith
  have hsq : (1 / Real.sqrt ((l : ℝ) + (r : ℝ))) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hlr_pos.le, div_le_iff₀ hlr_pos]
    exact h1
  exact (sq_le_sq₀ (by positivity) hM_nonneg).mp hsq

/-- Attainment of the lower bound `1 / √(l + r)` at the single-coordinate vectors
`x = √(l / (l + r)) • Pi.single 0 1` and `y = √(r / (l + r)) • Pi.single 0 1`. -/
theorem min_max_scaled_l1_attained (l r : ℕ) [NeZero l] [NeZero r] :
    let x : Fin l → ℝ := Real.sqrt ((l : ℝ) / ((l : ℝ) + (r : ℝ))) • Pi.single 0 1
    let y : Fin r → ℝ := Real.sqrt ((r : ℝ) / ((l : ℝ) + (r : ℝ))) • Pi.single 0 1
    (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
      ∑ i, x i ^ 2 + ∑ j, y j ^ 2 = 1 ∧
      max ((∑ i, x i) / Real.sqrt l) ((∑ j, y j) / Real.sqrt r) =
        1 / Real.sqrt (l + r) := by
  intro x y
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hlr_pos : (0 : ℝ) < (l : ℝ) + (r : ℝ) := add_pos hl_pos hr_pos
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    dsimp only [x, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) (by by_cases h : i = 0 <;> simp [h])
  have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ by
    dsimp only [y, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) (by by_cases h : j = 0 <;> simp [h])
  have hx_sq : ∑ i : Fin l, x i ^ 2 = (l : ℝ) / ((l : ℝ) + (r : ℝ)) := by
    rw [Finset.sum_eq_single (0 : Fin l)]
    · dsimp only [x, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_same, mul_one, Real.sq_sqrt (div_nonneg hl_pos.le hlr_pos.le)]
    · intro i _ hi; simp [x, hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hy_sq : ∑ j : Fin r, y j ^ 2 = (r : ℝ) / ((l : ℝ) + (r : ℝ)) := by
    rw [Finset.sum_eq_single (0 : Fin r)]
    · dsimp only [y, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_same, mul_one, Real.sq_sqrt (div_nonneg hr_pos.le hlr_pos.le)]
    · intro j _ hj; simp [y, hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hx_sum : (∑ i : Fin l, x i) / Real.sqrt l = 1 / Real.sqrt ((l : ℝ) + (r : ℝ)) := by
    have hs : ∑ i : Fin l, x i = Real.sqrt ((l : ℝ) / ((l : ℝ) + (r : ℝ))) := by
      rw [Finset.sum_eq_single (0 : Fin l)]
      · simp [x]
      · intro i _ hi; simp [x, hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hs, Real.sqrt_div hl_pos.le, div_right_comm, div_self (Real.sqrt_pos.mpr hl_pos).ne']
  have hy_sum : (∑ j : Fin r, y j) / Real.sqrt r = 1 / Real.sqrt ((l : ℝ) + (r : ℝ)) := by
    have hs : ∑ j : Fin r, y j = Real.sqrt ((r : ℝ) / ((l : ℝ) + (r : ℝ))) := by
      rw [Finset.sum_eq_single (0 : Fin r)]
      · simp [y]
      · intro j _ hj; simp [y, hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hs, Real.sqrt_div hr_pos.le, div_right_comm, div_self (Real.sqrt_pos.mpr hr_pos).ne']
  refine ⟨hx_nn, hy_nn, ?_, ?_⟩
  · rw [hx_sq, hy_sq, ← add_div, div_self hlr_pos.ne']
  · rw [hx_sum, hy_sum, max_self]

/-- Least-element formulation of the two-block scaled `ℓ¹` minimization on the nonnegative unit
sphere: for `1 ≤ l` and `1 ≤ r`, `1 / √(l + r)` is the minimum of
`max ((∑ i, x i) / √l) ((∑ j, y j) / √r)`. -/
theorem isLeast_max_scaled_l1 {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) :
    IsLeast
      {z : ℝ | ∃ (x : Fin l → ℝ) (y : Fin r → ℝ),
        (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ i, x i ^ 2 + ∑ j, y j ^ 2 = 1 ∧
        z = max ((∑ i, x i) / Real.sqrt l) ((∑ j, y j) / Real.sqrt r)}
      (1 / Real.sqrt (l + r)) := by
  have _ : NeZero l := ⟨by omega⟩
  have _ : NeZero r := ⟨by omega⟩
  obtain ⟨hx, hy, hnorm, heq⟩ := min_max_scaled_l1_attained l r
  refine ⟨⟨_, _, hx, hy, hnorm, heq.symm⟩, ?_⟩
  rintro z ⟨x, y, hx', hy', hnorm', rfl⟩
  exact min_max_scaled_l1_ge hl hr hx' hy' hnorm'

end MaxScaledL1

/-! ### 3. Small Singular Value Implies Large Coupling Diagonal & Perron Radius Bounds -/

section SmallSingImpliesClustering

/-- Partition map associated with disjoint positive-sign and negative-sign subsets `S₁, S₂`:
maps `i ∈ S₁` to `Sum.inl 0`, `i ∈ S₂` to `Sum.inl 1`, and `i ∉ S₁ ∪ S₂` to its singleton index
`Sum.inr ⟨i, _⟩`. -/
def singularSignPartition {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) (i : ι) :
    Fin 2 ⊕ {k : ι // k ∉ S₁ ∪ S₂} :=
  if h : i ∈ S₁ ∪ S₂ then
    if i ∈ S₁ then Sum.inl 0 else Sum.inl 1
  else
    Sum.inr ⟨i, h⟩

/-- Definitional unfolding of `singularSignPartition`. -/
theorem singularSignPartition_def {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) (i : ι) :
    singularSignPartition S₁ S₂ i =
      if h : i ∈ S₁ ∪ S₂ then
        if i ∈ S₁ then Sum.inl 0 else Sum.inl 1
      else
        Sum.inr ⟨i, h⟩ := by
  rfl

@[simp]
theorem singularSignPartition_of_mem_left {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    {i : ι} (hi : i ∈ S₁) :
    singularSignPartition S₁ S₂ i = Sum.inl 0 := by
  have h12 : i ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ hi
  simp [singularSignPartition, h12, hi]

@[simp]
theorem singularSignPartition_of_mem_right {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) {i : ι} (hi : i ∈ S₂) :
    singularSignPartition S₁ S₂ i = Sum.inl 1 := by
  have h12 : i ∈ S₁ ∪ S₂ := Finset.mem_union_right S₁ hi
  have hnot1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
  simp [singularSignPartition, h12, hnot1]

@[simp]
theorem singularSignPartition_of_notMem {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    {i : ι} (hi : i ∉ S₁ ∪ S₂) :
    singularSignPartition S₁ S₂ i = Sum.inr ⟨i, hi⟩ := by
  simp [singularSignPartition, hi]

/-- The target type `Fin 2 ⊕ {k : ι // k ∉ S₁ ∪ S₂}` of `singularSignPartition` has exact
cardinality `Fintype.card ι - (S₁.card + S₂.card) + 2`. -/
theorem card_singularSignIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) :
    Fintype.card (Fin 2 ⊕ {k : ι // k ∉ S₁ ∪ S₂}) =
      Fintype.card ι - (S₁.card + S₂.card) + 2 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hcompl : Fintype.card {k : ι // k ∉ S₁ ∪ S₂} = Fintype.card ι - (S₁ ∪ S₂).card := by
    have hfilter :
        Fintype.card {k : ι // k ∉ S₁ ∪ S₂} = ((S₁ ∪ S₂)ᶜ : Finset ι).card :=
      Fintype.card_of_subtype ((S₁ ∪ S₂)ᶜ) fun k ↦ Finset.mem_compl
    rw [hfilter, Finset.card_compl]
  rw [hcompl, Finset.card_union_of_disjoint hdisj, add_comm]

/-- For nonempty disjoint subsets `S₁, S₂`, `singularSignPartition S₁ S₂` is surjective. -/
theorem surjective_singularSignPartition {ι : Type*} [DecidableEq ι]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    Function.Surjective (singularSignPartition S₁ S₂) := by
  rintro (a | ⟨k, hk⟩)
  · fin_cases a
    · obtain ⟨i₁, hi₁⟩ := hS₁
      exact ⟨i₁, singularSignPartition_of_mem_left hi₁⟩
    · obtain ⟨i₂, hi₂⟩ := hS₂
      exact ⟨i₂, singularSignPartition_of_mem_right hdisj hi₂⟩
  · exact ⟨k, singularSignPartition_of_notMem hk⟩

/-- Weight vector `w` associated with `S₁, S₂` and singular vector `u`: `|u i|` on `S₁ ∪ S₂` and
`1` on singleton indices outside `S₁ ∪ S₂`. -/
def singularSignWeight {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) (u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S₁ ∪ S₂ then |u i| else 1

/-- Definitional unfolding of `singularSignWeight`. -/
theorem singularSignWeight_def {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) (u : ι → ℝ)
    (i : ι) :
    singularSignWeight S₁ S₂ u i = if i ∈ S₁ ∪ S₂ then |u i| else 1 := by
  rfl

@[simp]
theorem singularSignWeight_apply {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) (u : ι → ℝ)
    (i : ι) :
    singularSignWeight S₁ S₂ u i = if i ∈ S₁ ∪ S₂ then |u i| else 1 := by
  rfl

private lemma filter_singularSignPartition_inl_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₁ S₂ : Finset ι) :
    Finset.univ.filter (fun r : ι ↦ singularSignPartition S₁ S₂ r = Sum.inl 0) = S₁ := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    by_cases h12 : r ∈ S₁ ∪ S₂
    · by_cases h1 : r ∈ S₁
      · exact h1
      · simp [singularSignPartition, h12, h1] at hr
    · simp [singularSignPartition, h12] at hr
  · exact singularSignPartition_of_mem_left

private lemma filter_singularSignPartition_inl_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) :
    Finset.univ.filter (fun r : ι ↦ singularSignPartition S₁ S₂ r = Sum.inl 1) = S₂ := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    by_cases h12 : r ∈ S₁ ∪ S₂
    · by_cases h1 : r ∈ S₁
      · simp [singularSignPartition, h12, h1] at hr
      · exact (Finset.mem_union.mp h12).resolve_left h1
    · simp [singularSignPartition, h12] at hr
  · exact singularSignPartition_of_mem_right hdisj

private lemma filter_singularSignPartition_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Finset ι} (z : {k : ι // k ∉ S₁ ∪ S₂}) :
    Finset.univ.filter (fun r : ι ↦ singularSignPartition S₁ S₂ r = Sum.inr z) = {z.1} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hr
    by_cases h12 : r ∈ S₁ ∪ S₂
    · by_cases h1 : r ∈ S₁ <;> simp [singularSignPartition, h12, h1] at hr
    · simp only [singularSignPartition, h12, ↓reduceDIte, Sum.inr.injEq] at hr
      exact congrArg Subtype.val hr
  · rintro rfl
    exact singularSignPartition_of_notMem z.2

/-- Explicit `(n - m + 2) × (n - m + 2)` block formulas and row-stochasticity for
`couplingMatrix (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u) T`. -/
theorem small_sing_couplingMatrix_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {u : ι → ℝ} {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hu₁ : ∀ i ∈ S₁, 0 < u i) (hu₂ : ∀ i ∈ S₂, u i < 0) :
    let π := singularSignPartition S₁ S₂
    let w := singularSignWeight S₁ S₂ u
    couplingMatrix π w T ∈ Matrix.rowStochastic ℝ (Fin 2 ⊕ {k : ι // k ∉ S₁ ∪ S₂}) ∧
      couplingEntry π w T (Sum.inl 0) (Sum.inl 0) =
        (∑ i ∈ S₁, ∑ j ∈ S₁, u i * T i j) / (∑ i ∈ S₁, u i) ∧
      couplingEntry π w T (Sum.inl 0) (Sum.inl 1) =
        (∑ i ∈ S₁, ∑ j ∈ S₂, u i * T i j) / (∑ i ∈ S₁, u i) ∧
      (∀ z : {k : ι // k ∉ S₁ ∪ S₂},
        couplingEntry π w T (Sum.inl 0) (Sum.inr z) =
          (∑ i ∈ S₁, u i * T i z.1) / (∑ i ∈ S₁, u i)) ∧
      couplingEntry π w T (Sum.inl 1) (Sum.inl 0) =
        (∑ i ∈ S₂, ∑ j ∈ S₁, (-u i) * T i j) / (∑ i ∈ S₂, (-u i)) ∧
      couplingEntry π w T (Sum.inl 1) (Sum.inl 1) =
        (∑ i ∈ S₂, ∑ j ∈ S₂, (-u i) * T i j) / (∑ i ∈ S₂, (-u i)) ∧
      (∀ z : {k : ι // k ∉ S₁ ∪ S₂},
        couplingEntry π w T (Sum.inl 1) (Sum.inr z) =
          (∑ i ∈ S₂, (-u i) * T i z.1) / (∑ i ∈ S₂, (-u i))) ∧
      (∀ z : {k : ι // k ∉ S₁ ∪ S₂},
        couplingEntry π w T (Sum.inr z) (Sum.inl 0) = ∑ j ∈ S₁, T z.1 j) ∧
      (∀ z : {k : ι // k ∉ S₁ ∪ S₂},
        couplingEntry π w T (Sum.inr z) (Sum.inl 1) = ∑ j ∈ S₂, T z.1 j) ∧
      (∀ z₁ z₂ : {k : ι // k ∉ S₁ ∪ S₂},
        couplingEntry π w T (Sum.inr z₁) (Sum.inr z₂) = T z₁.1 z₂.1) := by
  intro π w
  have hw_pos : ∀ i : ι, 0 < w i := fun i ↦ by
    dsimp only [w, singularSignWeight]
    split_ifs with h12
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact abs_pos_of_pos (hu₁ i h1)
      · exact abs_pos_of_neg (hu₂ i h2)
    · exact one_pos
  have hw_S₁ : ∀ i ∈ S₁, w i = u i := fun i hi ↦ by
    simp [w, Finset.mem_union_left S₂ hi, abs_of_pos (hu₁ i hi)]
  have hw_S₂ : ∀ i ∈ S₂, w i = -u i := fun i hi ↦ by
    simp [w, Finset.mem_union_right S₁ hi, abs_of_neg (hu₂ i hi)]
  have hw_out : ∀ z : {k : ι // k ∉ S₁ ∪ S₂}, w z.1 = 1 := fun z ↦ by
    dsimp only [w, singularSignWeight]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h z.2
  have hf0 := filter_singularSignPartition_inl_zero S₁ S₂
  have hf1 := filter_singularSignPartition_inl_one hdisj
  refine ⟨couplingMatrix_mem_rowStochastic
    (surjective_singularSignPartition hdisj hS₁ hS₂) hw_pos hT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [couplingEntry_apply, π, hf0]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw_S₁ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₁ i hi
  · simp only [couplingEntry_apply, π, hf0, hf1]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw_S₁ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₁ i hi
  · intro z
    simp only [couplingEntry_apply, π, hf0, filter_singularSignPartition_inr z,
      Finset.sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_S₁ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₁ i hi
  · simp only [couplingEntry_apply, π, hf0, hf1]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw_S₂ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₂ i hi
  · simp only [couplingEntry_apply, π, hf1]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw_S₂ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₂ i hi
  · intro z
    simp only [couplingEntry_apply, π, hf1, filter_singularSignPartition_inr z,
      Finset.sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_S₂ i hi]
    · exact Finset.sum_congr rfl fun i hi ↦ hw_S₂ i hi
  · intro z
    simp only [couplingEntry_apply, π, hf0, filter_singularSignPartition_inr z,
      Finset.sum_singleton, hw_out z, one_mul, div_one]
  · intro z
    simp only [couplingEntry_apply, π, hf1, filter_singularSignPartition_inr z,
      Finset.sum_singleton, hw_out z, one_mul, div_one]
  · intro z₁ z₂
    simp only [couplingEntry_apply, π, filter_singularSignPartition_inr z₁,
      filter_singularSignPartition_inr z₂, Finset.sum_singleton, hw_out z₁, one_mul, div_one]

/-- If `T` has a strictly positive left `1`-eigenvector `π` (in particular whenever `T` is an
irreducible stochastic matrix), then any unit vector `u` satisfying `(1 - T) *ᵥ v = σ • u` for
`0 < σ` has both strictly positive and strictly negative entries. -/
theorem exists_pos_and_neg_of_leftSingularVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {π u v : ι → ℝ} {σ : ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπT : π ᵥ* T = π)
    (hσ : 0 < σ) (hu_norm : ∑ i, u i ^ 2 = 1)
    (huv : (1 - T) *ᵥ v = σ • u) :
    (∃ i, 0 < u i) ∧ (∃ j, u j < 0) := by
  have horth : π ⬝ᵥ u = 0 := by
    have h0 : π ⬝ᵥ ((1 - T) *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_one, hπT, sub_self,
        zero_dotProduct]
    rw [huv, dotProduct_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hσ.ne'
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i, u i ≠ 0 := by
    by_contra hno
    push Not at hno
    simp [hno] at hu_norm
  rcases lt_or_gt_of_ne hi₀_ne with hi₀_neg | hi₀_pos
  · refine ⟨?_, ⟨i₀, hi₀_neg⟩⟩
    by_contra hnopos
    push Not at hnopos
    have hsum_neg : π ⬝ᵥ u < 0 := by
      have hneg_pos : 0 < ∑ i : ι, π i * (-u i) :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (hπ_pos i).le (neg_nonneg.mpr (hnopos i)))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hπ_pos i₀) (neg_pos.mpr hi₀_neg)⟩
      have heq : ∑ i : ι, π i * (-u i) = -(π ⬝ᵥ u) := by
        simp [dotProduct, mul_neg, Finset.sum_neg_distrib]
      linarith
    exact hsum_neg.ne horth
  · refine ⟨⟨i₀, hi₀_pos⟩, ?_⟩
    by_contra hnoneg
    push Not at hnoneg
    have hsum_pos : 0 < π ⬝ᵥ u :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hπ_pos i).le (hnoneg i))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hπ_pos i₀) hi₀_pos⟩
    exact hsum_pos.ne' horth

private lemma vecMul_one_sub_submatrix_le_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {u v : ι → ℝ} {σ : ℝ} (huv : u ᵥ* (1 - T) = σ • v)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (hu₂ : ∀ i ∈ S₂, u i < 0) (hu₀ : ∀ i, i ∉ S₁ ∪ S₂ → u i = 0)
    (j : ι) :
    u j - ∑ i ∈ S₁, u i * T i j ≤ σ * v j := by
  have hj_eq : u j - ∑ i : ι, u i * T i j = σ * v j := by
    have h1 := congrFun huv j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    simpa [Matrix.vecMul, dotProduct] using h1
  have hsplit : ∑ i : ι, u i * T i j = ∑ i ∈ S₁, u i * T i j + ∑ i ∈ S₂, u i * T i j := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [hu₀ i hi, zero_mul]
  have hneg : ∑ i ∈ S₂, u i * T i j ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦
      mul_nonpos_of_nonpos_of_nonneg (hu₂ i hi).le (Matrix.nonneg_of_mem_rowStochastic hT)
  linarith

private lemma vecMul_one_sub_submatrix_le_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {u v : ι → ℝ} {σ : ℝ} (huv : u ᵥ* (1 - T) = σ • v)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (hu₁ : ∀ i ∈ S₁, 0 < u i) (hu₀ : ∀ i, i ∉ S₁ ∪ S₂ → u i = 0)
    (j : ι) :
    (-u j) - ∑ i ∈ S₂, (-u i) * T i j ≤ σ * (-v j) := by
  have hj_eq : u j - ∑ i : ι, u i * T i j = σ * v j := by
    have h1 := congrFun huv j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    simpa [Matrix.vecMul, dotProduct] using h1
  have hsplit : ∑ i : ι, u i * T i j = ∑ i ∈ S₁, u i * T i j + ∑ i ∈ S₂, u i * T i j := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [hu₀ i hi, zero_mul]
  have hpos : 0 ≤ ∑ i ∈ S₁, u i * T i j :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hu₁ i hi).le (Matrix.nonneg_of_mem_rowStochastic hT)
  have hneg_sum : ∑ i ∈ S₂, (-u i) * T i j = -∑ i ∈ S₂, u i * T i j := by
    simp [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- If `T` is row-stochastic, `u, v` are unit vectors satisfying `u ᵥ* (1 - T) = σ • v` with
`0 < σ`, and `u` is strictly positive on `S₁`, strictly negative on `S₂`, and zero outside
`S₁ ∪ S₂` (`m = S₁.card + S₂.card`), then the maximum of the first two diagonal entries of the
coupling matrix `W_{|u|}(T)` is at least `1 - σ √m ≥ 1 - σ √n`. -/
theorem small_sing_implies_coupling_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {σ : ℝ} (hσ : 0 < σ)
    {u v : ι → ℝ} (hu_norm : ∑ i, u i ^ 2 = 1) (hv_norm : ∑ j, v j ^ 2 = 1)
    (huv : u ᵥ* (1 - T) = σ • v)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hu₁ : ∀ i ∈ S₁, 0 < u i) (hu₂ : ∀ i ∈ S₂, u i < 0)
    (hu₀ : ∀ i, i ∉ S₁ ∪ S₂ → u i = 0) :
    let m : ℕ := S₁.card + S₂.card
    let π := singularSignPartition S₁ S₂
    let w := singularSignWeight S₁ S₂ u
    1 - σ * Real.sqrt (Fintype.card ι) ≤ 1 - σ * Real.sqrt m ∧
      1 - σ * Real.sqrt m ≤
        max (couplingEntry π w T (Sum.inl 0) (Sum.inl 0))
          (couplingEntry π w T (Sum.inl 1) (Sum.inl 1)) := by
  intro m π w
  have hm_le_n : m ≤ Fintype.card ι := by
    rw [show m = (S₁ ∪ S₂).card from (Finset.card_union_of_disjoint hdisj).symm]
    exact Finset.card_le_univ _
  have h1 : 1 - σ * Real.sqrt (Fintype.card ι) ≤ 1 - σ * Real.sqrt m := by
    have hsqrt : Real.sqrt m ≤ Real.sqrt (Fintype.card ι) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_le_n)
    linarith [mul_le_mul_of_nonneg_left hsqrt hσ.le]
  refine ⟨h1, ?_⟩
  obtain ⟨_, hC00, _, _, _, hC11, _, _, _, _⟩ :=
    small_sing_couplingMatrix_blocks hT hdisj hS₁ hS₂ hu₁ hu₂
  have hu₁_sum_pos : 0 < ∑ i ∈ S₁, u i := Finset.sum_pos hu₁ hS₁
  have hu₂_sum_pos : 0 < ∑ i ∈ S₂, (-u i) :=
    Finset.sum_pos (fun i hi ↦ neg_pos.mpr (hu₂ i hi)) hS₂
  have hv₁_cs : ∑ j ∈ S₁, v j ≤ Real.sqrt S₁.card := by
    have hsq : (∑ j ∈ S₁, v j) ^ 2 ≤ S₁.card := calc
      (∑ j ∈ S₁, v j) ^ 2 ≤ S₁.card * ∑ j ∈ S₁, v j ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ S₁.card * ∑ j : ι, v j ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
      _ = S₁.card := by rw [hv_norm, mul_one]
    by_cases hnn : 0 ≤ ∑ j ∈ S₁, v j
    · exact (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt (Nat.cast_nonneg _)])
    · exact le_trans (le_of_lt (lt_of_not_ge hnn)) (Real.sqrt_nonneg _)
  have hv₂_cs : ∑ j ∈ S₂, (-v j) ≤ Real.sqrt S₂.card := by
    have hsq : (∑ j ∈ S₂, (-v j)) ^ 2 ≤ S₂.card := calc
      (∑ j ∈ S₂, (-v j)) ^ 2 ≤ S₂.card * ∑ j ∈ S₂, (-v j) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = S₂.card * ∑ j ∈ S₂, v j ^ 2 := by simp
      _ ≤ S₂.card * ∑ j : ι, v j ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
      _ = S₂.card := by rw [hv_norm, mul_one]
    by_cases hnn : 0 ≤ ∑ j ∈ S₂, (-v j)
    · exact (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt (Nat.cast_nonneg _)])
    · exact le_trans (le_of_lt (lt_of_not_ge hnn)) (Real.sqrt_nonneg _)
  have hdiag0 :
      1 - σ * (Real.sqrt S₁.card / ∑ i ∈ S₁, u i) ≤
        couplingEntry π w T (Sum.inl 0) (Sum.inl 0) := by
    rw [hC00]
    have hsum_le :
        ∑ j ∈ S₁, u j - ∑ i ∈ S₁, ∑ j ∈ S₁, u i * T i j ≤ σ * Real.sqrt S₁.card := by
      have hstep :
          ∑ j ∈ S₁, (u j - ∑ i ∈ S₁, u i * T i j) ≤ ∑ j ∈ S₁, σ * v j :=
        Finset.sum_le_sum fun j _ ↦
          vecMul_one_sub_submatrix_le_left hT huv hdisj hu₂ hu₀ j
      rw [Finset.sum_sub_distrib, Finset.sum_comm (s := S₁) (t := S₁), ← Finset.mul_sum] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hv₁_cs hσ.le)
    have hnum :
        ∑ i ∈ S₁, u i - σ * Real.sqrt S₁.card ≤ ∑ i ∈ S₁, ∑ j ∈ S₁, u i * T i j := by
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hu₁_sum_pos).mpr hnum
    rwa [sub_div, div_self hu₁_sum_pos.ne', mul_div_assoc] at hdiv
  have hdiag1 :
      1 - σ * (Real.sqrt S₂.card / ∑ i ∈ S₂, (-u i)) ≤
        couplingEntry π w T (Sum.inl 1) (Sum.inl 1) := by
    rw [hC11]
    have hsum_le :
        ∑ j ∈ S₂, (-u j) - ∑ i ∈ S₂, ∑ j ∈ S₂, (-u i) * T i j ≤ σ * Real.sqrt S₂.card := by
      have hstep :
          ∑ j ∈ S₂, ((-u j) - ∑ i ∈ S₂, (-u i) * T i j) ≤ ∑ j ∈ S₂, σ * (-v j) :=
        Finset.sum_le_sum fun j _ ↦
          vecMul_one_sub_submatrix_le_right hT huv hdisj hu₁ hu₀ j
      rw [Finset.sum_sub_distrib, Finset.sum_comm (s := S₂) (t := S₂), ← Finset.mul_sum] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hv₂_cs hσ.le)
    have hnum :
        ∑ i ∈ S₂, (-u i) - σ * Real.sqrt S₂.card ≤ ∑ i ∈ S₂, ∑ j ∈ S₂, (-u i) * T i j := by
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hu₂_sum_pos).mpr hnum
    rwa [sub_div, div_self hu₂_sum_pos.ne', mul_div_assoc] at hdiv
  let e₁ : S₁ ≃ Fin S₁.card := S₁.equivFin
  let e₂ : S₂ ≃ Fin S₂.card := S₂.equivFin
  let x : Fin S₁.card → ℝ := fun a ↦ u (e₁.symm a).1
  let y : Fin S₂.card → ℝ := fun b ↦ -u (e₂.symm b).1
  have hx_nn : ∀ a, 0 ≤ x a := fun a ↦ (hu₁ _ (e₁.symm a).2).le
  have hy_nn : ∀ b, 0 ≤ y b := fun b ↦ neg_nonneg.mpr (hu₂ _ (e₂.symm b).2).le
  have hx_sum : ∑ a : Fin S₁.card, x a = ∑ i ∈ S₁, u i := by
    rw [← Finset.sum_coe_sort S₁]
    exact (Fintype.sum_equiv e₁.symm _ _ fun _ ↦ rfl)
  have hy_sum : ∑ b : Fin S₂.card, y b = ∑ i ∈ S₂, (-u i) := by
    rw [← Finset.sum_coe_sort S₂]
    exact (Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl)
  have hxy_norm : ∑ a, x a ^ 2 + ∑ b, y b ^ 2 = 1 := by
    have hx2 : ∑ a : Fin S₁.card, x a ^ 2 = ∑ i ∈ S₁, u i ^ 2 := by
      rw [← Finset.sum_coe_sort S₁]
      exact Fintype.sum_equiv e₁.symm _ _ fun _ ↦ rfl
    have hy2 : ∑ b : Fin S₂.card, y b ^ 2 = ∑ i ∈ S₂, u i ^ 2 := by
      rw [← Finset.sum_coe_sort S₂]
      exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ by simp [y]
    rw [hx2, hy2, ← Finset.sum_union hdisj]
    have hall : ∑ i ∈ S₁ ∪ S₂, u i ^ 2 = ∑ i : ι, u i ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hu₀ i hi]
    rw [hall, hu_norm]
  have hmax := min_max_scaled_l1_ge (Finset.card_pos.mpr hS₁) (Finset.card_pos.mpr hS₂)
    hx_nn hy_nn hxy_norm
  rw [hx_sum, hy_sum, show (S₁.card : ℝ) + (S₂.card : ℝ) = (m : ℝ) by exact_mod_cast rfl] at hmax
  have hm_pos : (0 : ℝ) < Real.sqrt m :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.add_pos_left (Finset.card_pos.mpr hS₁) _))
  rcases le_max_iff.mp hmax with hleft | hright
  · have hrac : Real.sqrt S₁.card / ∑ i ∈ S₁, u i ≤ Real.sqrt m := by
      have h1_pos : (0 : ℝ) < Real.sqrt S₁.card :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hS₁))
      rw [div_le_div_iff₀ hm_pos h1_pos, one_mul] at hleft
      rwa [div_le_iff₀ hu₁_sum_pos, mul_comm]
    refine le_trans ?_ (hdiag0.trans (le_max_left _ _))
    linarith [mul_le_mul_of_nonneg_left hrac hσ.le]
  · have hrac : Real.sqrt S₂.card / ∑ i ∈ S₂, (-u i) ≤ Real.sqrt m := by
      have h2_pos : (0 : ℝ) < Real.sqrt S₂.card :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hS₂))
      rw [div_le_div_iff₀ hm_pos h2_pos, one_mul] at hright
      rwa [div_le_iff₀ hu₂_sum_pos, mul_comm]
    refine le_trans ?_ (hdiag1.trans (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left hrac hσ.le]

/-- For any square matrix `T₁₁ : Matrix S S ℝ` with nonnegative right eigenvector `x₁`
(`T₁₁ *ᵥ x₁ = ρ₁ • x₁`) normalized by `u₁ ⬝ᵥ x₁ = 1` and entrywise bound
`u₁ ᵥ* (1 - T₁₁) ≤ σ • v₁`, one has `1 - σ * (v₁ ⬝ᵥ x₁) ≤ ρ₁`. -/
theorem perron_radius_lower_bound {S : Type*} [Fintype S] [DecidableEq S]
    {T₁₁ : Matrix S S ℝ} {u₁ v₁ x₁ : S → ℝ} {σ ρ₁ : ℝ}
    (hx₁ : ∀ i, 0 ≤ x₁ i) (hnorm : u₁ ⬝ᵥ x₁ = 1)
    (heig : T₁₁ *ᵥ x₁ = ρ₁ • x₁)
    (hle : ∀ j, (u₁ ᵥ* (1 - T₁₁)) j ≤ σ * v₁ j) :
    1 - σ * (v₁ ⬝ᵥ x₁) ≤ ρ₁ := by
  have hdot_le : (u₁ ᵥ* (1 - T₁₁)) ⬝ᵥ x₁ ≤ σ * (v₁ ⬝ᵥ x₁) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := mul_le_mul_of_nonneg_right (hle j) (hx₁ j)
    linarith
  have hlhs : (u₁ ᵥ* (1 - T₁₁)) ⬝ᵥ x₁ = 1 - ρ₁ := by
    rw [← Matrix.dotProduct_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  linarith

/-- If `T₁₁` is irreducible on a nonempty index type `S` and `0 < u₁ i` with
`u₁ ᵥ* (1 - T₁₁) ≤ σ • v₁` entrywise, then `T₁₁` admits a strictly positive Perron eigenvector `x₁`
normalized so that `u₁ ⬝ᵥ x₁ = 1`, and `1 - σ * (v₁ ⬝ᵥ x₁) ≤ Matrix.perronRoot T₁₁`. -/
theorem perronRoot_submatrix_lower_bound_of_isIrreducible {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {T₁₁ : Matrix S S ℝ} (hT₁₁ : T₁₁.IsIrreducible)
    {u₁ v₁ : S → ℝ} (hu₁ : ∀ i, 0 < u₁ i) {σ : ℝ}
    (hle : ∀ j, (u₁ ᵥ* (1 - T₁₁)) j ≤ σ * v₁ j) :
    ∃ x₁ : S → ℝ,
      (∀ i, 0 < x₁ i) ∧
      u₁ ⬝ᵥ x₁ = 1 ∧
      T₁₁ *ᵥ x₁ = Matrix.perronRoot T₁₁ • x₁ ∧
      1 - σ * (v₁ ⬝ᵥ x₁) ≤ Matrix.perronRoot T₁₁ := by
  obtain ⟨r, hr, x₀, hx₀, hTx₀⟩ := hT₁₁.exists_mulVec_eq_smul
  have hρ : Matrix.perronRoot T₁₁ = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hT₁₁ hr.le hx₀ hTx₀
  have hux₀ : 0 < u₁ ⬝ᵥ x₀ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu₁ i) (hx₀ i)) Finset.univ_nonempty
  let x₁ : S → ℝ := (u₁ ⬝ᵥ x₀)⁻¹ • x₀
  have hx₁_pos : ∀ i, 0 < x₁ i := fun i ↦ mul_pos (inv_pos.mpr hux₀) (hx₀ i)
  have hnorm : u₁ ⬝ᵥ x₁ = 1 := by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hux₀.ne']
  have heig : T₁₁ *ᵥ x₁ = Matrix.perronRoot T₁₁ • x₁ := by
    change T₁₁ *ᵥ ((u₁ ⬝ᵥ x₀)⁻¹ • x₀) = _
    rw [Matrix.mulVec_smul, hTx₀, hρ, smul_comm]
  exact ⟨x₁, hx₁_pos, hnorm, heig,
    perron_radius_lower_bound (fun i ↦ (hx₁_pos i).le) hnorm heig hle⟩

/-- Second-block Perron-root lower bound: when `T` is row-stochastic, `u ᵥ* (1 - T) = σ • v`,
`u` is strictly positive on `S₁`, strictly negative on `S₂` (`u₂ = -u|_{S₂} > 0`), and zero
outside `S₁ ∪ S₂`, if the principal submatrix `T₂₂ = T[S₂]` is irreducible then `T₂₂` admits a
strictly positive Perron eigenvector `x₂` normalized by `u₂ ⬝ᵥ x₂ = 1` satisfying
`1 + σ * ((v|_{S₂}) ⬝ᵥ x₂) ≤ Matrix.perronRoot T₂₂`. -/
theorem perronRoot_secondBlock_lower_bound_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι)
    {u v : ι → ℝ} {σ : ℝ} (huv : u ᵥ* (1 - T) = σ • v)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂) (hS₂ : S₂.Nonempty)
    (hu₁ : ∀ i ∈ S₁, 0 < u i) (hu₂ : ∀ i ∈ S₂, u i < 0)
    (hu₀ : ∀ i, i ∉ S₁ ∪ S₂ → u i = 0)
    (hT₂₂ : (T.submatrix (fun x : S₂ ↦ x.1) (fun x : S₂ ↦ x.1)).IsIrreducible) :
    let T₂₂ := T.submatrix (fun x : S₂ ↦ x.1) (fun x : S₂ ↦ x.1)
    let u₂ : S₂ → ℝ := fun x ↦ -u x.1
    let v₂ : S₂ → ℝ := fun x ↦ v x.1
    ∃ x₂ : S₂ → ℝ,
      (∀ x, 0 < x₂ x) ∧
      u₂ ⬝ᵥ x₂ = 1 ∧
      T₂₂ *ᵥ x₂ = Matrix.perronRoot T₂₂ • x₂ ∧
      1 + σ * (v₂ ⬝ᵥ x₂) ≤ Matrix.perronRoot T₂₂ := by
  intro T₂₂ u₂ v₂
  have _ : Nonempty S₂ := hS₂.to_subtype
  have hu₂_pos : ∀ x : S₂, 0 < u₂ x := fun x ↦ neg_pos.mpr (hu₂ x.1 x.2)
  have hle : ∀ y : S₂, (u₂ ᵥ* (1 - T₂₂)) y ≤ σ * (-v₂ y) := fun y ↦ by
    have hstep := vecMul_one_sub_submatrix_le_right hT huv hdisj hu₁ hu₀ y.1
    have hsum :
        ∑ x : S₂, u₂ x * T₂₂ x y = ∑ i ∈ S₂, (-u i) * T i y.1 := by
      rw [← Finset.sum_coe_sort S₂]; rfl
    have hlhs : (u₂ ᵥ* (1 - T₂₂)) y = u₂ y - ∑ x : S₂, u₂ x * T₂₂ x y := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply]
      rfl
    rw [hlhs, hsum]
    exact hstep
  obtain ⟨x₂, hx₂_pos, hnorm, heig, hbound⟩ :=
    perronRoot_submatrix_lower_bound_of_isIrreducible hT₂₂ hu₂_pos hle
  refine ⟨x₂, hx₂_pos, hnorm, heig, ?_⟩
  have hneg_dot : (fun y : S₂ ↦ -v₂ y) ⬝ᵥ x₂ = -(v₂ ⬝ᵥ x₂) := by
    simp [dotProduct, neg_mul, Finset.sum_neg_distrib]
  rw [hneg_dot] at hbound
  linarith

/-- Symmetric `2 × 2` irreducible stochastic counterexample showing that the unnegated second-block
formula `1 - σ * (v₂ ⬝ᵥ x₂) ≤ ρ₂` fails when `uᵀ = [u₁ᵀ | -u₂ᵀ]` (`u₂ > 0`) and
`u ᵥ* (1 - T) = σ • v`: for `T = !![3/4, 1/4; 1/4, 3/4]`, `σ = 1/2`, and
`u = v = ![1/√2, -1/√2]`, the `1 × 1` second block `T₂₂ = !![3/4]` has Perron root `ρ₂ = 3/4` and
normalized Perron vector `x₂ = ![√2]`, giving `1 - σ * (v₂ ⬝ᵥ x₂) = 3/2 > 3/4 = ρ₂` while
`1 + σ * (v₂ ⬝ᵥ x₂) = 1/2 ≤ 3/4 = ρ₂`. -/
theorem not_secondBlock_perron_bound_unnegated_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let σ : ℝ := 1 / 2
    let invSqrt2 : ℝ := (Real.sqrt 2)⁻¹
    let u : Fin 2 → ℝ := ![invSqrt2, -invSqrt2]
    let v : Fin 2 → ℝ := ![invSqrt2, -invSqrt2]
    let S₂ : Finset (Fin 2) := {1}
    let T₂₂ : Matrix S₂ S₂ ℝ := T.submatrix (fun x : S₂ ↦ x.1) (fun x : S₂ ↦ x.1)
    let u₂ : S₂ → ℝ := fun x ↦ -u x.1
    let v₂ : S₂ → ℝ := fun x ↦ v x.1
    let x₂ : S₂ → ℝ := fun _ ↦ Real.sqrt 2
    T ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      T.IsIrreducible ∧
      ∑ i, u i ^ 2 = 1 ∧
      ∑ j, v j ^ 2 = 1 ∧
      u ᵥ* (1 - T) = σ • v ∧
      (1 - T) *ᵥ v = σ • u ∧
      (∀ x, 0 < u₂ x) ∧
      (∀ x, 0 < x₂ x) ∧
      u₂ ⬝ᵥ x₂ = 1 ∧
      T₂₂ *ᵥ x₂ = (3 / 4 : ℝ) • x₂ ∧
      ¬ (1 - σ * (v₂ ⬝ᵥ x₂) ≤ (3 / 4 : ℝ)) := by
  intro T σ invSqrt2 u v S₂ T₂₂ u₂ v₂ x₂
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : invSqrt2 ^ 2 = 1 / 2 := by
    dsimp [invSqrt2]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hstoch : T ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T] <;> norm_num
    · fin_cases i <;> simp [T, Fin.sum_univ_two] <;> norm_num
  have hirr : T.IsIrreducible := by
    have hnn : ∀ i j, 0 ≤ T i j := fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hstoch
    rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact Relation.ReflTransGen.single (show (0 : ℝ) < T 0 1 by simp [T])
    · exact Relation.ReflTransGen.single (show (0 : ℝ) < T 1 0 by simp [T])
    · exact .refl
  have hu_norm : ∑ i : Fin 2, u i ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, hinv_sq]
    norm_num
  have huv : u ᵥ* (1 - T) = σ • v := by
    ext j
    fin_cases j <;>
      simp [u, v, T, σ, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hvu : (1 - T) *ᵥ v = σ • u := by
    ext i
    fin_cases i <;>
      simp [u, v, T, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hS₂_uniq : ∀ x : S₂, x = ⟨1, Finset.mem_singleton_self 1⟩ := fun ⟨x, hx⟩ ↦
    Subtype.ext (Finset.mem_singleton.mp hx)
  have hu₂_pos : ∀ x : S₂, 0 < u₂ x := fun x ↦ by
    rw [hS₂_uniq x]
    simp [u₂, u, invSqrt2, hsqrt2_pos]
  have hx₂_pos : ∀ x : S₂, 0 < x₂ x := fun _ ↦ hsqrt2_pos
  have hux₂ : u₂ ⬝ᵥ x₂ = 1 := by
    rw [dotProduct, Fintype.sum_unique]
    have hdefault : (default : S₂) = ⟨1, Finset.mem_singleton_self 1⟩ := hS₂_uniq default
    rw [hdefault]
    simp [u₂, x₂, u, invSqrt2]
  have heig₂ : T₂₂ *ᵥ x₂ = (3 / 4 : ℝ) • x₂ := by
    ext x
    rw [hS₂_uniq x, Matrix.mulVec, dotProduct, Fintype.sum_unique]
    have hdefault : (default : S₂) = ⟨1, Finset.mem_singleton_self 1⟩ := hS₂_uniq default
    rw [hdefault]
    simp [T₂₂, T, x₂]
  have hfail : ¬ (1 - σ * (v₂ ⬝ᵥ x₂) ≤ (3 / 4 : ℝ)) := by
    rw [dotProduct, Fintype.sum_unique]
    have hdefault : (default : S₂) = ⟨1, Finset.mem_singleton_self 1⟩ := hS₂_uniq default
    rw [hdefault]
    simp only [v₂, x₂, v, σ, Matrix.cons_val_one, Matrix.cons_val_zero, invSqrt2, neg_mul,
      inv_mul_cancel₀ hsqrt2_pos.ne']
    norm_num
  exact ⟨hstoch, hirr, hu_norm, hu_norm, huv, hvu, hu₂_pos, hx₂_pos, hux₂, heig₂, hfail⟩

end SmallSingImpliesClustering

end Papers.arxiv_2108_12658
