module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan M. Nguyen, Vai Suliafu, Stanley J.
   Osher, Long Chen, Bao Wang, "FMMformer: Efficient and Flexible Transformer via Decomposed
   Near-field and Far-field Attention", arXiv:2108.02347 (v1), https://arxiv.org/abs/2108.02347.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02347.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Multipole Low-Rank Approximation and Semiseparable Structure (`arXiv:2108.02347v1`)

Section 2.1 and Appendix A of Tan M. Nguyen, Vai Suliafu, Stanley J. Osher, Long Chen, and Bao
Wang, *FMMformer: Efficient and Flexible Transformer via Decomposed Near-field and Far-field
Attention* (`arXiv:2108.02347v1`), formalized under standard Lean axioms.

## Main declarations

- `isSmoothOffZero_inverseSquareKernel`, `isMultiplicativeKernel_inverseSquareKernel`,
  `eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel`: flagship kernel and
  power-law classification of smooth multiplicative kernels.
- `isWellSeparatedWith_dichotomy`, `exists_partition_wellSeparated_fin4_dim3`: well-separation
  dichotomy and three-dimensional partition witness.
- `scalarMultipoleU`, `scalarMultipoleV`, `scalar_wellSeparated_factorization`,
  `scalarMultipole_geometric_error`, `exists_lowRank_approx_scalar_relative`,
  `exists_lowRank_approx_scalar_entrywise_rel`, `exists_lowRank_approx_scalar_abs_of_bound`:
  repaired Appendix A Taylor generators and `O(|log_δ ε| + 1)` bounds in `ℝ¹`.
- `exists_lowRank_approx_center_rel`, `exists_lowRank_approx_entrywise_rel`,
  `exists_lowRank_approx_abs_of_bound`, `AreWellSeparated.exists_lowRank_approx_abs`,
  `numericalRank_indexBlockSubmatrix_le_of_bound`: `d`-dimensional multipole and `numericalRank`.
- `not_exists_exact_rank_eq_of_small_eps`, `not_exists_scale_uniform_abs_rank_one`,
  `literalAppendixAU`, `literalAppendixAV`, `literalAppendixA_sign_and_abs_counterexample`:
  genuine-carrier counterexamples (`README.md#formalization-notes`).
- `isDiagPlusSemiseparable_bandedPlusFeatureOuterSum_of_isBanded_zero`,
  `rank_submatrix_bandedPlusFeatureOuterSum_le`: semiseparable and off-band rank bounds.

## Source correspondence

`main.tex` (`arXiv:2108.02347v1`), lines `309-369` and `1175-1193`
(``, ``, and Appendix A).
-/

public section
namespace Papers.arxiv_2108_02347
open Matrix
open scoped ContDiff ComplexConjugate

/-! ### Section 1: Flagship Kernel and Classification of Smooth Multiplicative Kernels -/

/-- Away from zero, the flagship inverse-square kernel is strictly positive. -/
theorem inverseSquareKernel_pos {s : ℝ} (hs : s ≠ 0) : 0 < inverseSquareKernel s := by
  rw [inverseSquareKernel_apply]; positivity

/-- The flagship inverse-square kernel `g(s) = 1 / s²` is smooth away from zero. -/
theorem isSmoothOffZero_inverseSquareKernel : IsSmoothOffZero inverseSquareKernel := by
  rw [isSmoothOffZero_iff, funext inverseSquareKernel_def]
  exact ContDiffOn.div contDiffOn_const (contDiffOn_id.pow 2) fun _ hs ↦ pow_ne_zero 2 hs

/-- The flagship inverse-square kernel `g(s) = 1 / s²` is multiplicative on all of `ℝ`. -/
theorem isMultiplicativeKernel_inverseSquareKernel :
    IsMultiplicativeKernel inverseSquareKernel := by
  rw [isMultiplicativeKernel_iff]; intro s t; simp only [inverseSquareKernel_apply, mul_pow]; ring

/-- The flagship inverse-square kernel is multiplicative on the positive ray `(0, ∞)`. -/
theorem isPosMultiplicativeKernel_inverseSquareKernel :
    IsPosMultiplicativeKernel inverseSquareKernel :=
  isMultiplicativeKernel_inverseSquareKernel.isPosMultiplicativeKernel

/-- Every kernel `g : ℝ → ℝ` smooth off `0` and multiplicative on `(0, ∞)` is either `0` on
`(0, ∞)` or satisfies `g 1 = 1` and `g s = s ^ (deriv g 1)` for all `s > 0`. -/
theorem eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel {g : ℝ → ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g) :
    (∀ s > 0, g s = 0) ∨ (g 1 = 1 ∧ ∀ s > 0, g s = s ^ (deriv g 1)) := by
  have hmul := isPosMultiplicativeKernel_iff.mp hg_mul
  have hg1_sq : g 1 * (g 1 - 1) = 0 := by
    have h1 := hmul 1 1 zero_lt_one zero_lt_one; linarith [show g (1 * 1) = g 1 by ring_nf]
  rcases mul_eq_zero.mp hg1_sq with hg1 | hg1_sub
  · exact Or.inl fun s hs ↦ by simpa [hg1] using hmul s 1 hs zero_lt_one
  · have hg1 : g 1 = 1 := sub_eq_zero.mp hg1_sub
    refine Or.inr ⟨hg1, fun s hs ↦ ?_⟩
    have hdiff : ∀ x > 0, DifferentiableAt ℝ g x := fun x hx ↦
      ((isSmoothOffZero_iff.mp hg_smooth).contDiffAt
        (isOpen_ne.mem_nhds hx.ne')).differentiableAt (by simp)
    have hode : ∀ x > 0, deriv g x * x = g x * deriv g 1 := fun x hx ↦ by
      have hd_l : HasDerivAt (fun t : ℝ ↦ g (x * t)) (deriv g x * x) 1 :=
        (by simpa [mul_one] using (hdiff x hx).hasDerivAt :
          HasDerivAt g (deriv g x) (x * 1)).comp 1 (by simpa using (hasDerivAt_id 1).const_mul x)
      have heq : (fun t : ℝ ↦ g (x * t)) =ᶠ[nhds (1 : ℝ)] (fun t : ℝ ↦ g x * g t) := by
        filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht using hmul x t hx ht
      exact hd_l.unique
        (((hdiff 1 zero_lt_one).hasDerivAt.const_mul (g x)).congr_of_eventuallyEq heq)
    let α : ℝ := deriv g 1; let f : ℝ → ℝ := fun x ↦ g x * x ^ (-α)
    have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f 0 (Set.Ioi 0) x := fun x hx ↦ by
      have hd_f : HasDerivAt f (deriv g x * x ^ (-α) + g x * ((-α) * x ^ (-α - 1))) x :=
        (hdiff x hx).hasDerivAt.mul (Real.hasDerivAt_rpow_const (Or.inl (LT.lt.ne' hx)))
      have hpow : x ^ (-α) = x * x ^ (-α - 1) := by
        rw [mul_comm, ← Real.rpow_add_one (LT.lt.ne' hx)]; congr 1; ring
      exact ((by rw [hpow]; linear_combination hode x hx * x ^ (-α - 1) :
        deriv g x * x ^ (-α) + g x * ((-α) * x ^ (-α - 1)) = 0) ▸ hd_f).hasDerivWithinAt
    have hconst : ‖f s - f 1‖ ≤ 0 * ‖s - 1‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv (fun _ _ ↦ by simp)
        (convex_Ioi 0) (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0) hs
    have hprod : g s * s ^ (-α) = 1 :=
      (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hconst))).trans (by simp [f, hg1])
    rw [← one_mul (s ^ α), ← hprod, mul_assoc, ← Real.rpow_add hs, neg_add_cancel,
      Real.rpow_zero, mul_one]

/-- Power-law classification specialized to kernels multiplicative on all of `ℝ`. -/
theorem eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isMultiplicativeKernel {g : ℝ → ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsMultiplicativeKernel g) :
    (∀ s > 0, g s = 0) ∨ (g 1 = 1 ∧ ∀ s > 0, g s = s ^ (deriv g 1)) :=
  eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel
    hg_smooth hg_mul.isPosMultiplicativeKernel

/-! ### Section 2: Well-Separation Geometry and Non-Vacuous Witnesses -/

/-- If `q i₀ = kStar` (`i₀ ∈ T₁`), well-separation forces `k j = kStar` for all `j ∈ T₂`. -/
theorem eq_center_of_mem_of_isWellSeparatedWith {N d : ℕ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hws : IsWellSeparatedWith q k T₁ T₂ kStar δ)
    {i₀ : Fin N} (hi₀ : i₀ ∈ T₁) (hqi₀ : q i₀ = kStar) : ∀ j ∈ T₂, k j = kStar := by
  rcases isWellSeparatedWith_iff.mp hws with ⟨_, _, hbound⟩
  exact fun j hj ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [hqi₀] using hbound i₀ hi₀ j hj))

/-- Degenerate well-separated case (`∃ i₀ ∈ T₁, q i₀ = kStar`): exact `1`-column factorization. -/
theorem exists_rank_le_one_exact_of_exists_eq_center {N d : ℕ} (g : ℝ → ℝ)
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hws : IsWellSeparatedWith q k T₁ T₂ kStar δ)
    (hdeg : ∃ i₀ ∈ T₁, q i₀ = kStar) :
    ∃ (U : Matrix T₁ (Fin 1) ℝ) (V : Matrix T₂ (Fin 1) ℝ),
      indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ = U * Vᵀ ∧ (U * Vᵀ).rank ≤ 1 := by
  rcases hdeg with ⟨i₀, hi₀, hqi₀⟩
  have hk_eq := eq_center_of_mem_of_isWellSeparatedWith hws hi₀ hqi₀
  let U : Matrix T₁ (Fin 1) ℝ := Matrix.of fun i _ ↦ g ‖q i.1 - kStar‖
  let V : Matrix T₂ (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  exact ⟨U, V, by ext i j; simp [U, V, Matrix.mul_apply, hk_eq j.1 j.2],
    (Matrix.rank_mul_le_left U Vᵀ).trans (by simpa using U.rank_le_card_width)⟩

/-- Two-sided distance bounds and positive separation when `q i ≠ kStar` (`i ∈ T₁`, `j ∈ T₂`). -/
theorem wellSeparated_dist_bounds_of_ne_center {N d : ℕ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hws : IsWellSeparatedWith q k T₁ T₂ kStar δ)
    {i j : Fin N} (hi : i ∈ T₁) (hj : j ∈ T₂) (hqi : q i ≠ kStar) :
    (1 - δ) * ‖q i - kStar‖ ≤ ‖q i - k j‖ ∧
      ‖q i - k j‖ ≤ (1 + δ) * ‖q i - kStar‖ ∧ 0 < ‖q i - k j‖ := by
  rcases isWellSeparatedWith_iff.mp hws with ⟨_, hδ_lt, hbound⟩
  have hkj := hbound i hi j hj; have hsplit : q i - k j = (q i - kStar) - (k j - kStar) := by abel
  have hlow : (1 - δ) * ‖q i - kStar‖ ≤ ‖q i - k j‖ := by
    have hrev := hsplit ▸ norm_sub_norm_le (q i - kStar) (k j - kStar); linarith
  have hhigh : ‖q i - k j‖ ≤ (1 + δ) * ‖q i - kStar‖ := by
    have htri := hsplit ▸ norm_sub_le (q i - kStar) (k j - kStar); linarith
  exact ⟨hlow, hhigh,
    lt_of_lt_of_le (mul_pos (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hqi))) hlow⟩

/-- Full well-separation dichotomy between center collapse and strict separation. -/
theorem isWellSeparatedWith_dichotomy {N d : ℕ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hws : IsWellSeparatedWith q k T₁ T₂ kStar δ) :
    ((∃ i₀ ∈ T₁, q i₀ = kStar) ∧ ∀ j ∈ T₂, k j = kStar) ∨
      ((∀ i ∈ T₁, q i ≠ kStar) ∧ ∀ i ∈ T₁, ∀ j ∈ T₂,
        (1 - δ) * ‖q i - kStar‖ ≤ ‖q i - k j‖ ∧
          ‖q i - k j‖ ≤ (1 + δ) * ‖q i - kStar‖ ∧ 0 < ‖q i - k j‖) := by
  by_cases hdeg : ∃ i₀ ∈ T₁, q i₀ = kStar
  · rcases hdeg with ⟨i₀, hi₀, hqi₀⟩
    exact Or.inl ⟨⟨i₀, hi₀, hqi₀⟩, eq_center_of_mem_of_isWellSeparatedWith hws hi₀ hqi₀⟩
  · push Not at hdeg
    exact Or.inr ⟨hdeg,
      fun i hi j hj ↦ wellSeparated_dist_bounds_of_ne_center hws hi hj (hdeg i hi)⟩

/-- Non-vacuous intended-domain witness in `ℝ³` (`d = 3`, `N = 4`, `|T₁| = 2`, `|T₂| = 2`). -/
theorem exists_partition_wellSeparated_fin4_dim3 :
    ∃ (q k : Fin 4 → EuclideanSpace ℝ (Fin 3)) (T₁ T₂ : Finset (Fin 4))
      (kStar : EuclideanSpace ℝ (Fin 3)),
      T₁.card = 2 ∧ T₂.card = 2 ∧ Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ ∧
      (∀ i ∈ T₁, q i ≠ kStar) ∧ IsWellSeparatedWith q k T₁ T₂ kStar (1 / 2) ∧
      AreWellSeparated q k T₁ T₂ := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![!₂[(4 : ℝ), 0, 0], !₂[(0 : ℝ), 4, 0], 0, 0]
  let k : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, 0, !₂[(1 : ℝ), 0, 0], !₂[(0 : ℝ), 1, 0]]
  let T₁ : Finset (Fin 4) := {0, 1}; let T₂ : Finset (Fin 4) := {2, 3}
  have hqi : ∀ i ∈ T₁, ‖q i - (0 : EuclideanSpace ℝ (Fin 3))‖ = 4 := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | h1
    · rw [sub_zero, EuclideanSpace.norm_eq]; norm_num [q, Fin.sum_univ_three]
    · rw [Finset.mem_singleton.mp h1, sub_zero, EuclideanSpace.norm_eq]
      norm_num [q, Fin.sum_univ_three]
  have hkj : ∀ j ∈ T₂, ‖k j - (0 : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | h3
    · rw [sub_zero, EuclideanSpace.norm_eq]; simp [k, Fin.sum_univ_three]
    · rw [Finset.mem_singleton.mp h3, sub_zero, EuclideanSpace.norm_eq]
      simp [k, Fin.sum_univ_three]
  have hws : IsWellSeparatedWith q k T₁ T₂ 0 (1 / 2) := isWellSeparatedWith_iff.mpr
    ⟨by norm_num, by norm_num, fun i hi j hj ↦ by rw [hkj j hj, hqi i hi]; norm_num⟩
  refine ⟨q, k, T₁, T₂, 0, by decide, by decide, by decide, by decide, fun i hi h0 ↦ ?_, hws,
    areWellSeparated_iff.mpr ⟨0, 1 / 2, hws⟩⟩
  have hn := hqi i hi; simp [h0] at hn

/-! ### Section 3: Repaired Scalar Taylor Generators and One-Dimensional Low-Rank Bounds -/

private theorem norm_euclidean_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- Repaired scalar left multipole generator `U ∈ ℝ^{|T₁| × p}` for `d = 1` with zero guard. -/
noncomputable def scalarMultipoleU {N : ℕ} (g : ℝ → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₁ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) : Matrix T₁ (Fin p) ℝ :=
  Matrix.of fun (i : T₁) (m : Fin p) ↦
    if q i.1 = kStar then if (m : ℕ) = 0 then g 0 else 0
    else g ‖q i.1 - kStar‖ / (q i.1 0 - kStar 0) ^ (m : ℕ)

theorem scalarMultipoleU_def {N : ℕ} (g : ℝ → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₁ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) :
    scalarMultipoleU g q T₁ kStar p = Matrix.of fun (i : T₁) (m : Fin p) ↦
      if q i.1 = kStar then if (m : ℕ) = 0 then g 0 else 0
      else g ‖q i.1 - kStar‖ / (q i.1 0 - kStar 0) ^ (m : ℕ) := by rfl

@[simp] theorem scalarMultipoleU_apply_of_ne {N : ℕ} (g : ℝ → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin 1)) (T₁ : Finset (Fin N))
    (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) (i : T₁) (m : Fin p) (hq : q i.1 ≠ kStar) :
    scalarMultipoleU g q T₁ kStar p i m =
      g ‖q i.1 - kStar‖ / (q i.1 0 - kStar 0) ^ (m : ℕ) := by simp [scalarMultipoleU, hq]

/-- Repaired scalar right multipole generator `V ∈ ℝ^{|T₂| × p}` with `(-1)^m (k_j - k^*)^m`. -/
noncomputable def scalarMultipoleV {N : ℕ} (g : ℝ → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) : Matrix T₂ (Fin p) ℝ :=
  Matrix.of fun (j : T₂) (m : Fin p) ↦
    if k j.1 = kStar ∧ (m : ℕ) = 0 then 1
    else ((-1 : ℝ) ^ (m : ℕ) * iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) *
      (k j.1 0 - kStar 0) ^ (m : ℕ)

theorem scalarMultipoleV_def {N : ℕ} (g : ℝ → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) :
    scalarMultipoleV g k T₂ kStar p = Matrix.of fun (j : T₂) (m : Fin p) ↦
      if k j.1 = kStar ∧ (m : ℕ) = 0 then 1
      else ((-1 : ℝ) ^ (m : ℕ) * iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) *
        (k j.1 0 - kStar 0) ^ (m : ℕ) := by rfl

@[simp] theorem scalarMultipoleV_apply_of_ne {N : ℕ} (g : ℝ → ℝ)
    (k : Fin N → EuclideanSpace ℝ (Fin 1)) (T₂ : Finset (Fin N))
    (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) (j : T₂) (m : Fin p) (hk : k j.1 ≠ kStar) :
    scalarMultipoleV g k T₂ kStar p j m =
      ((-1 : ℝ) ^ (m : ℕ) * iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) *
        (k j.1 0 - kStar 0) ^ (m : ℕ) := by simp [scalarMultipoleV, hk]

@[simp] theorem scalarMultipoleV_apply_of_map_one {N : ℕ} {g : ℝ → ℝ} (hg1 : g 1 = 1)
    (k : Fin N → EuclideanSpace ℝ (Fin 1)) (T₂ : Finset (Fin N))
    (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) (j : T₂) (m : Fin p) :
    scalarMultipoleV g k T₂ kStar p j m =
      ((-1 : ℝ) ^ (m : ℕ) * iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) *
        (k j.1 0 - kStar 0) ^ (m : ℕ) := by
  simp only [scalarMultipoleV, Matrix.of_apply]
  split_ifs with h
  · simp [h.2, hg1]
  · rfl

/-- Repaired scalar distance factorization `‖q i - k j‖ = ‖q i - kStar‖ * (1 - r)` (`r < 1`). -/
theorem scalar_wellSeparated_factorization {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)}
    {kStar : EuclideanSpace ℝ (Fin 1)} {δ : ℝ} {i j : Fin N} (hx : q i 0 - kStar 0 ≠ 0)
    (hy : |k j 0 - kStar 0| ≤ δ * ‖q i - kStar‖) (hδ : δ < 1) :
    ‖q i - k j‖ = ‖q i - kStar‖ * (1 - (k j 0 - kStar 0) / (q i 0 - kStar 0)) ∧
      0 < 1 - (k j 0 - kStar 0) / (q i 0 - kStar 0) := by
  have hnx : ‖q i - kStar‖ = |q i 0 - kStar 0| := by simpa using norm_euclidean_fin1 (q i - kStar)
  have hnxy : ‖q i - k j‖ = |q i 0 - k j 0| := by simpa using norm_euclidean_fin1 (q i - k j)
  have hquot_le : |(k j 0 - kStar 0) / (q i 0 - kStar 0)| ≤ δ := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]; simpa [hnx] using hy
  have hpos : 0 < 1 - (k j 0 - kStar 0) / (q i 0 - kStar 0) :=
    sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hquot_le hδ))
  have halg : q i 0 - k j 0 = (q i 0 - kStar 0) *
      (1 - (k j 0 - kStar 0) / (q i 0 - kStar 0)) := by field_simp [hx]; ring
  exact ⟨by rw [hnxy, hnx, halg, abs_mul, abs_of_pos hpos], hpos⟩

private noncomputable def realBinom (α : ℝ) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, ((α - (r : ℝ)) / ((r : ℝ) + 1))

private theorem realBinom_zero (α : ℝ) : realBinom α 0 = 1 := by simp [realBinom]

private theorem realBinom_succ (α : ℝ) (m : ℕ) :
    realBinom α (m + 1) = realBinom α m * ((α - (m : ℝ)) / ((m : ℝ) + 1)) := by
  rw [realBinom, Finset.prod_range_succ, ← realBinom]

private theorem ring_choose_eq_realBinom (α : ℝ) (m : ℕ) : Ring.choose α m = realBinom α m := by
  induction m with
  | zero => simp [realBinom_zero]
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * Ring.choose α (m + 1) = Ring.choose α m * (α - m) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose α (m + 1)
      rw [descPochhammer_succ_right, Polynomial.smeval_mul,
        Ring.descPochhammer_eq_factorial_smul_choose α m] at h1
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one,
        pow_zero, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (by linear_combination -h1)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [realBinom_succ, ← ih]; apply mul_left_cancel₀ hm1
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, hstep]; field_simp [hm1]

private theorem iteratedDeriv_eq_realBinom {g : ℝ → ℝ} {α : ℝ} (hg : ∀ s > 0, g s = s ^ α)
    (m : ℕ) : iteratedDeriv m g 1 / (m.factorial : ℝ) = realBinom α m := by
  have heq : g =ᶠ[nhds (1 : ℝ)] (fun s : ℝ ↦ s ^ α) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with s hs using hg s hs
  rw [heq.iteratedDeriv_eq]
  have hon : ∀ k : ℕ, Set.EqOn (iteratedDerivWithin k (fun s : ℝ ↦ s ^ α) (Set.Ioi 0))
      (fun s : ℝ ↦ ((k.factorial : ℝ) * realBinom α k) * s ^ (α - k)) (Set.Ioi 0) := by
    intro k; induction k with
    | zero => intro s _; simp [realBinom_zero]
    | succ k ih =>
      intro s hs; rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hs),
        derivWithin_of_isOpen isOpen_Ioi hs,
        ((Real.hasDerivAt_rpow_const (Or.inl (LT.lt.ne' hs))).const_mul _).deriv,
        realBinom_succ, Nat.factorial_succ, ← mul_assoc,
        show α - ((k + 1 : ℕ) : ℝ) = α - (k : ℝ) - 1 by push_cast; ring]
      congr 1; have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hk1]
  have h1 := hon m (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)] at h1
  rw [h1]; dsimp only
  rw [Real.one_rpow, mul_one, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]

private theorem abs_realBinom_le (α : ℝ) (m : ℕ) :
    |realBinom α m| ≤ (Nat.choose (Nat.ceil |α| + m) m : ℝ) := by
  set K : ℕ := Nat.ceil |α|; induction m with
  | zero => simp [realBinom_zero]
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnat : (m + 1) * Nat.choose (K + (m + 1)) (m + 1) =
        Nat.choose (K + m) m * (K + m + 1) := by
      simpa [Nat.add_assoc, mul_comm] using (Nat.add_one_mul_choose_eq (K + m) m).symm
    have hstep_nat : ((m : ℝ) + 1) * (Nat.choose (K + (m + 1)) (m + 1) : ℝ) =
        (Nat.choose (K + m) m : ℝ) * ((K + m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_add, add_comm] using congrArg (Nat.cast (R := ℝ)) hnat
    have habs_sub : |α - (m : ℝ)| ≤ ((K + m + 1 : ℕ) : ℝ) := by
      have h1 : |α - (m : ℝ)| ≤ |α| + (m : ℝ) := by simpa using abs_sub α (m : ℝ)
      push_cast; linarith [Nat.le_ceil |α|]
    rw [realBinom_succ, abs_mul, abs_div, abs_of_pos hm1_pos, mul_div_assoc', div_le_iff₀ hm1_pos]
    exact (mul_le_mul ih habs_sub (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (by linarith [hstep_nat])

private theorem sum_choose_mul_pow_pascal (K : ℕ) (ρ : ℝ) (p : ℕ) :
    (∑ m ∈ Finset.range (p + 1), (Nat.choose (K + m) m : ℝ) * ρ ^ m) -
        (1 - ρ) * (∑ m ∈ Finset.range (p + 1), (Nat.choose (K + 1 + m) m : ℝ) * ρ ^ m) =
      (Nat.choose (K + 1 + p) p : ℝ) * ρ ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ _ (p + 1), Finset.sum_range_succ _ (p + 1)]
    have hpas : (Nat.choose (K + 1 + (p + 1)) (p + 1) : ℝ) =
        (Nat.choose (K + 1 + p) p : ℝ) + (Nat.choose (K + (p + 1)) (p + 1) : ℝ) := by
      rw [show K + 1 + (p + 1) = K + 1 + p + 1 by omega, show K + (p + 1) = K + 1 + p by omega]
      exact_mod_cast Nat.choose_succ_succ (K + 1 + p) p
    rw [hpas]; linear_combination ih

private theorem sum_range_choose_mul_pow_le (K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p : ℕ) :
    ∑ m ∈ Finset.range p, (Nat.choose (K + m) m : ℝ) * ρ ^ m ≤ (1 - ρ)⁻¹ ^ (K + 1) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; induction K generalizing p with
  | zero =>
    induction p with
    | zero => simp [inv_nonneg.mpr h1mρ.le]
    | succ p ihp =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      have hmul : ∑ k ∈ Finset.range p, ρ ^ (k + 1) = ρ * ∑ k ∈ Finset.range p, ρ ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hid : ρ * (1 - ρ)⁻¹ + 1 = (1 - ρ)⁻¹ ^ 1 := by field_simp [h1mρ.ne']; ring
      rw [hmul, ← hid]; linarith [mul_le_mul_of_nonneg_left
        (by simpa using ihp : ∑ k ∈ Finset.range p, ρ ^ k ≤ (1 - ρ)⁻¹) hρ0]
  | succ K ihK =>
    rcases p with _ | p
    · rw [Finset.sum_range_zero]; positivity
    · have hpas := sum_choose_mul_pow_pascal K ρ p
      have hrem : 0 ≤ (Nat.choose (K + 1 + p) p : ℝ) * ρ ^ (p + 1) := by positivity
      have hle2 := le_trans (by linarith : (1 - ρ) *
        (∑ m ∈ Finset.range (p + 1), (Nat.choose (K + 1 + m) m : ℝ) * ρ ^ m) ≤
        ∑ m ∈ Finset.range (p + 1), (Nat.choose (K + m) m : ℝ) * ρ ^ m) (ihK (p + 1))
      have hle3 := mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr h1mρ.le)
      rwa [inv_mul_cancel_left₀ h1mρ.ne', ← pow_succ'] at hle3

private noncomputable def binomialMajorant (α δ : ℝ) : ℝ :=
  (1 - Real.sqrt δ)⁻¹ ^ (Nat.ceil |α| + 1)

private theorem sqrt_lt_one_of_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : Real.sqrt δ < 1 :=
  (Real.sqrt_lt_sqrt hδ0 hδ1).trans_eq Real.sqrt_one

private theorem one_le_binomialMajorant (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ binomialMajorant α δ :=
  one_le_pow₀ ((one_le_inv₀ (sub_pos.mpr (sqrt_lt_one_of_lt_one hδ0.le hδ1))).mpr
    (sub_le_self 1 (Real.sqrt_nonneg δ)))

private theorem hasSum_realBinom_cpow (α : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (realBinom α n : ℂ) * w ^ n) ((1 + w) ^ (α : ℂ)) := by
  have hw_eball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]; exact hw
  have hs := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ)).hasSum hw_eball
  rw [zero_add] at hs; refine hs.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, show (List.ofFn fun _ : Fin n ↦ w).prod = w ^ n by simp,
    smul_eq_mul, ← Complex.ofReal_choose, ring_choose_eq_realBinom]

private theorem cpow_binomial_truncation_bound (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : ℂ} (hw : ‖w‖ ≤ δ) (p : ℕ) :
    ‖(1 + w) ^ (α : ℂ) - ∑ m ∈ Finset.range p, (realBinom α m : ℂ) * w ^ m‖ ≤
        binomialMajorant α δ * (Real.sqrt δ) ^ p ∧
      ‖∑ m ∈ Finset.range p, (realBinom α m : ℂ) * w ^ m‖ ≤ binomialMajorant α δ ∧
      ‖(1 + w) ^ (α : ℂ)‖ ≤ binomialMajorant α δ := by
  set K : ℕ := Nat.ceil |α|; set ρ : ℝ := Real.sqrt δ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg δ; have hρ1 : ρ < 1 := sqrt_lt_one_of_lt_one hδ0.le hδ1
  have hρ_sq : ρ ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hhas := hasSum_realBinom_cpow α (lt_of_le_of_lt hw hδ1)
  have hterm_le : ∀ n : ℕ, ‖(realBinom α n : ℂ) * w ^ n‖ ≤
      (Nat.choose (K + n) n : ℝ) * δ ^ n := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (abs_realBinom_le α n) (pow_le_pow_left₀ (norm_nonneg w) hw n)
      (pow_nonneg (norm_nonneg w) n) (Nat.cast_nonneg _)
  have hpart_all : ∀ q : ℕ, ‖∑ m ∈ Finset.range q, (realBinom α m : ℂ) * w ^ m‖ ≤
      binomialMajorant α δ := fun q ↦
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦ (hterm_le m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le (by nlinarith [hρ_sq, hρ1]) m)
        (Nat.cast_nonneg _))).trans (sum_range_choose_mul_pow_le K hρ0 hρ1 q)
  have htend_rem : Filter.Tendsto
      (fun N : ℕ ↦ ‖(∑ m ∈ Finset.range (N + p), (realBinom α m : ℂ) * w ^ m) -
        ∑ m ∈ Finset.range p, (realBinom α m : ℂ) * w ^ m‖) Filter.atTop
      (nhds ‖(1 + w) ^ (α : ℂ) - ∑ m ∈ Finset.range p, (realBinom α m : ℂ) * w ^ m‖) :=
    ((hhas.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat p)).sub_const _).norm
  refine ⟨le_of_tendsto htend_rem (Filter.Eventually.of_forall fun N ↦ ?_), hpart_all p,
    le_of_tendsto hhas.tendsto_sum_nat.norm (Filter.Eventually.of_forall hpart_all)⟩
  rw [show (∑ m ∈ Finset.range (N + p), (realBinom α m : ℂ) * w ^ m) -
      ∑ m ∈ Finset.range p, (realBinom α m : ℂ) * w ^ m =
      ∑ k ∈ Finset.range N, (realBinom α (p + k) : ℂ) * w ^ (p + k) by
    rw [Nat.add_comm N p, Finset.sum_range_add]; abel]
  have hfin_tail : ∑ k ∈ Finset.range N, ‖(realBinom α (p + k) : ℂ) * w ^ (p + k)‖ ≤
      ρ ^ p * ∑ k ∈ Finset.range N, (Nat.choose (K + (p + k)) (p + k) : ℝ) * ρ ^ (p + k) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : δ ^ (p + k) = ρ ^ (p + k) * ρ ^ (p + k) := by rw [← hρ_sq, sq, mul_pow]
    exact ((hterm_le (p + k)).trans (mul_le_mul_of_nonneg_left (h1 ▸ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right p k)) (pow_nonneg hρ0 _))
      (Nat.cast_nonneg _))).trans_eq (by ring)
  have htail_le_full : ∑ k ∈ Finset.range N,
      (Nat.choose (K + (p + k)) (p + k) : ℝ) * ρ ^ (p + k) ≤ binomialMajorant α δ := by
    have hall := sum_range_choose_mul_pow_le K hρ0 hρ1 (p + N); rw [Finset.sum_range_add] at hall
    have hhead : 0 ≤ ∑ m ∈ Finset.range p, (Nat.choose (K + m) m : ℝ) * ρ ^ m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 m)
    dsimp [binomialMajorant]; linarith
  exact ((norm_sum_le _ _).trans hfin_tail).trans
    ((mul_le_mul_of_nonneg_left htail_le_full (pow_nonneg hρ0 p)).trans_eq (mul_comm _ _))

private theorem rpow_binomial_truncation_bound (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : ℝ} (hu : |u| ≤ δ) (p : ℕ) :
    |(1 + u) ^ α - ∑ m ∈ Finset.range p, realBinom α m * u ^ m| ≤
      binomialMajorant α δ * (Real.sqrt δ) ^ p := by
  have hu_pos : 0 < 1 + u := by linarith [neg_abs_le u]
  have hcast : (((1 + u) ^ α - ∑ m ∈ Finset.range p, realBinom α m * u ^ m : ℝ) : ℂ) =
      (1 + (u : ℂ)) ^ (α : ℂ) - ∑ m ∈ Finset.range p, (realBinom α m : ℂ) * (u : ℂ) ^ m := by
    push_cast; rw [show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hu_pos.le]
  have h := (cpow_binomial_truncation_bound α hδ0 hδ1
    (w := (u : ℂ)) (by simpa [Complex.norm_real] using hu) p).1
  rwa [← hcast, Complex.norm_real, Real.norm_eq_abs] at h

/-- Uniform geometric decay of the repaired Appendix A scalar multipole expansion. -/
theorem scalarMultipole_geometric_error {g : ℝ → ℝ} {δ : ℝ} (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsPosMultiplicativeKernel g) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)}
      {T₁ T₂ : Finset (Fin N)} {kStar : EuclideanSpace ℝ (Fin 1)},
      IsWellSeparatedWith q k T₁ T₂ kStar δ → ∀ {p : ℕ}, 1 ≤ p → ∀ (i : T₁) (j : T₂),
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j -
            (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ) i j| ≤
          C * (Real.sqrt δ) ^ p * |g ‖q i.1 - kStar‖| := by
  let α : ℝ := deriv g 1
  have hmaj_pos : 0 < binomialMajorant α δ :=
    lt_of_lt_of_le zero_lt_one (one_le_binomialMajorant α hδ0 hδ1)
  refine ⟨binomialMajorant α δ, hmaj_pos, fun {N q k T₁ T₂ kStar} hws {p} hp i j ↦ ?_⟩
  have hnonneg_rhs : 0 ≤ binomialMajorant α δ * (Real.sqrt δ) ^ p * |g ‖q i.1 - kStar‖| := by
    positivity
  by_cases hkj_eq : k j.1 = kStar
  · have hexact : (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ) i j =
        g ‖q i.1 - kStar‖ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hp⟩]
      · simp only [Matrix.transpose_apply, scalarMultipoleU, scalarMultipoleV, Matrix.of_apply,
          hkj_eq, and_self, ite_true, mul_one]; split_ifs with hqi <;> simp [hqi]
      · intro m _ hm; have hm0 : (m : ℕ) ≠ 0 := fun h0 ↦ hm (Fin.ext h0)
        simp [scalarMultipoleV, hkj_eq, hm0]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simpa [hkj_eq, hexact] using hnonneg_rhs
  · have hqi_ne : q i.1 ≠ kStar := fun hqi_eq ↦
      hkj_eq (eq_center_of_mem_of_isWellSeparatedWith hws i.2 hqi_eq j.1 j.2)
    rcases eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel hg_smooth hg_mul
      with hg_zero | ⟨hg1, hg_pow⟩
    · have hdist_pos := (wellSeparated_dist_bounds_of_ne_center hws i.2 j.2 hqi_ne).2.2
      have hiter_zero : ∀ m : ℕ, iteratedDeriv m g 1 = 0 := fun m ↦ by
        have heq : g =ᶠ[nhds (1 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with s hs using hg_zero s hs
        rw [heq.iteratedDeriv_eq]; cases m <;> simp
      have hprod_zero :
          (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun m _ ↦ by simp [hkj_eq, hqi_ne, hiter_zero]
      simpa [hg_zero _ hdist_pos, hprod_zero] using hnonneg_rhs
    · rcases isWellSeparatedWith_iff.mp hws with ⟨_, _, hbound⟩
      have hx_ne : q i.1 0 - kStar 0 ≠ 0 := fun hx0 ↦ hqi_ne <| by
        ext c; fin_cases c; exact sub_eq_zero.mp hx0
      have hy_le : |k j.1 0 - kStar 0| ≤ δ * ‖q i.1 - kStar‖ := by
        simpa [norm_euclidean_fin1 (k j.1 - kStar)] using hbound i.1 i.2 j.1 j.2
      obtain ⟨hfac, hfac_pos⟩ := scalar_wellSeparated_factorization hx_ne hy_le hδ1
      let u : ℝ := -((k j.1 0 - kStar 0) / (q i.1 0 - kStar 0))
      have hu_abs : |u| ≤ δ := by
        rw [abs_neg, abs_div, div_le_iff₀ (abs_pos.mpr hx_ne)]
        simpa [norm_euclidean_fin1 (q i.1 - kStar)] using hy_le
      have hq_pos : 0 < ‖q i.1 - kStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqi_ne)
      have h1u : 1 + u = 1 - (k j.1 0 - kStar 0) / (q i.1 0 - kStar 0) := by ring
      have hA_eq : indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j =
          g ‖q i.1 - kStar‖ * (1 + u) ^ α := by
        rw [indexBlockSubmatrix_apply, distanceKernelMatrix_apply, hfac, ← h1u,
          isPosMultiplicativeKernel_iff.mp hg_mul _ _ hq_pos (h1u.symm ▸ hfac_pos),
          hg_pow (1 + u) (h1u.symm ▸ hfac_pos)]
      have hUV_eq : (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ) i j =
          g ‖q i.1 - kStar‖ * ∑ m ∈ Finset.range p, realBinom α m * u ^ m := by
        rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hu_m : u ^ (m : ℕ) = (-1 : ℝ) ^ (m : ℕ) * (k j.1 0 - kStar 0) ^ (m : ℕ) /
            (q i.1 0 - kStar 0) ^ (m : ℕ) := by
          rw [show u = ((-1 : ℝ) * (k j.1 0 - kStar 0)) / (q i.1 0 - kStar 0) by dsimp [u]; ring,
            div_pow, mul_pow]
        rw [Matrix.transpose_apply, scalarMultipoleU_apply_of_ne _ _ _ _ _ _ _ hqi_ne,
          scalarMultipoleV_apply_of_map_one hg1, ← iteratedDeriv_eq_realBinom hg_pow (m : ℕ),
          hu_m]; ring
      rw [hA_eq, hUV_eq, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (rpow_binomial_truncation_bound α hδ0 hδ1 hu_abs p)
        (abs_nonneg _)).trans_eq (by ring)

private theorem exists_degree_for_geometric_tol {C_err δ : ℝ} (hC : 1 ≤ C_err) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : ∃ B ≥ 2, ∀ {ε : ℝ}, 0 < ε → ∃ M : ℕ, C_err * (Real.sqrt δ) ^ (M + 1) ≤ ε ∧
      ((M + 1 : ℕ) : ℝ) ≤ B * (|Real.log ε / Real.log δ| + 1) := by
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have habs_logδ_pos : 0 < |Real.log δ| := abs_pos.mpr hlogδ_neg.ne
  have hlogC_nonneg : 0 ≤ Real.log C_err := Real.log_nonneg hC
  let B : ℝ := max 2 (2 * (Real.log C_err / |Real.log δ|) + 2)
  refine ⟨B, le_max_left _ _, fun {ε} hε ↦ ?_⟩
  let target : ℝ := 2 * (Real.log C_err / |Real.log δ|) + 2 * |Real.log ε / Real.log δ|
  have htarget_nonneg : 0 ≤ target := by positivity
  let M : ℕ := Nat.ceil target; refine ⟨M, ?_, ?_⟩
  · have hM_ge : target ≤ ((M + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil target).trans (by exact_mod_cast Nat.le_succ M)
    have hneg_log_le : (-Real.log ε) / |Real.log δ| ≤ |Real.log ε / Real.log δ| := by
      rw [abs_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) habs_logδ_pos.le
    have hineq : Real.log C_err - Real.log ε ≤ ((M + 1 : ℕ) : ℝ) * (-Real.log (Real.sqrt δ)) := by
      rw [Real.log_sqrt hδ0.le,
        show -(Real.log δ / 2) = |Real.log δ| / 2 by rw [abs_of_neg hlogδ_neg]; ring,
        show Real.log C_err - Real.log ε =
          (2 * (Real.log C_err / |Real.log δ|) + 2 * ((-Real.log ε) / |Real.log δ|)) *
            (|Real.log δ| / 2) by field_simp [habs_logδ_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg habs_logδ_pos.le zero_le_two)
    have hexp : (Real.sqrt δ) ^ (M + 1) ≤ ε / C_err := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.sqrt_pos.mpr hδ0), mul_comm]
      exact (Real.exp_le_exp.mpr (by rw [Real.log_div hε.ne' (by linarith)]; linarith)).trans_eq
        (Real.exp_log (div_pos hε (by linarith)))
    exact (mul_le_mul_of_nonneg_left hexp (by linarith)).trans_eq
      (mul_div_cancel₀ ε (by linarith))
  · have hM_lt : (M : ℝ) ≤ target + 1 := (Nat.ceil_lt_add_one htarget_nonneg).le
    have hB1 : 2 ≤ B := le_max_left _ _
    have hB2 := le_max_right 2 (2 * (Real.log C_err / |Real.log δ|) + 2)
    push_cast; nlinarith [abs_nonneg (Real.log ε / Real.log δ)]

private theorem abs_kernel_center_le_mul_entry {N d : ℕ} {g : ℝ → ℝ} {α δ : ℝ}
    (hg_pow : ∀ s > 0, g s = s ^ α) {q k : Fin N → EuclideanSpace ℝ (Fin d)}
    {T₁ T₂ : Finset (Fin N)} {kStar : EuclideanSpace ℝ (Fin d)}
    (hws : IsWellSeparatedWith q k T₁ T₂ kStar δ) {i j : Fin N} (hi : i ∈ T₁) (hj : j ∈ T₂)
    (hqi : q i ≠ kStar) : |g ‖q i - kStar‖| ≤ (1 - δ) ^ (-|α|) * |g ‖q i - k j‖| := by
  rcases isWellSeparatedWith_iff.mp hws with ⟨_, hδ1, _⟩
  obtain ⟨hlow, hhigh, hxy_pos⟩ := wellSeparated_dist_bounds_of_ne_center hws hi hj hqi
  have hx_pos : 0 < ‖q i - kStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqi)
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [hg_pow _ hx_pos, hg_pow _ hxy_pos, abs_of_pos (Real.rpow_pos_of_pos hx_pos α),
    abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)]
  have hratio : (‖q i - kStar‖ / ‖q i - k j‖) ^ α ≤ (1 - δ) ^ (-|α|) := by
    by_cases hα : 0 ≤ α
    · have hdiv : ‖q i - kStar‖ / ‖q i - k j‖ ≤ (1 - δ)⁻¹ := by
        rw [div_le_iff₀ hxy_pos, inv_mul_eq_div, le_div_iff₀ h1mδ_pos]; linarith
      exact (Real.rpow_le_rpow (div_nonneg hx_pos.le hxy_pos.le) hdiv hα).trans_eq
        (by rw [Real.inv_rpow h1mδ_pos.le, ← Real.rpow_neg h1mδ_pos.le, abs_of_nonneg hα])
    · push Not at hα
      have hrev : ‖q i - k j‖ / ‖q i - kStar‖ ≤ (1 - δ)⁻¹ := by
        rw [div_le_iff₀ hx_pos, inv_mul_eq_div, le_div_iff₀ h1mδ_pos]
        nlinarith [mul_le_mul_of_nonneg_right hhigh h1mδ_pos.le]
      rw [← inv_div, Real.inv_rpow (div_nonneg hxy_pos.le hx_pos.le),
        ← Real.rpow_neg (div_nonneg hxy_pos.le hx_pos.le)]
      exact (Real.rpow_le_rpow (div_nonneg hxy_pos.le hx_pos.le) hrev (by linarith)).trans_eq
        (by rw [Real.inv_rpow h1mδ_pos.le, ← Real.rpow_neg h1mδ_pos.le, abs_of_neg hα, neg_neg])
  have hfac : ‖q i - kStar‖ ^ α = (‖q i - kStar‖ / ‖q i - k j‖) ^ α * ‖q i - k j‖ ^ α := by
    rw [Real.div_rpow hx_pos.le hxy_pos.le, div_mul_cancel₀ _ (by positivity)]
  rw [hfac]; exact mul_le_mul_of_nonneg_right hratio (Real.rpow_pos_of_pos hxy_pos α).le

private theorem log_div_scale_le {ε M_bound δ : ℝ} (hε : 0 < ε) (hM : 0 < M_bound) :
    |Real.log (ε / M_bound) / Real.log δ| + 1 ≤
      (|Real.log M_bound / Real.log δ| + 1) * (|Real.log ε / Real.log δ| + 1) := by
  have h1 : |Real.log (ε / M_bound) / Real.log δ| ≤
      |Real.log ε / Real.log δ| + |Real.log M_bound / Real.log δ| := by
    rw [Real.log_div hε.ne' hM.ne', sub_div]; exact abs_sub _ _
  nlinarith [abs_nonneg (Real.log M_bound / Real.log δ), abs_nonneg (Real.log ε / Real.log δ)]

private abbrev HasCenterRelApprox (d e : ℕ) (g : ℝ → ℝ) (δ C₀ : ℝ) : Prop :=
  ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ → ∀ {ε : ℝ}, 0 < ε →
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
      (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C₀ * (|Real.log ε / Real.log δ| + 1) ^ e ∧ ∀ i j,
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
          ε * |g ‖q i.1 - kStar‖|

private abbrev HasEntrywiseRelApprox (d e : ℕ) (g : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ → ∀ {ε : ℝ}, 0 < ε →
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
      (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ^ e ∧ ∀ i j,
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
          ε * |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j|

private abbrev HasAbsBoundApprox (d e : ℕ) (g : ℝ → ℝ) (δ M_bound C : ℝ) : Prop :=
  ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
    (∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound) → ∀ {ε : ℝ}, 0 < ε →
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
      (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ^ e ∧ ∀ i j,
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤ ε

private theorem entrywise_rel_of_center_rel {d e : ℕ} {g : ℝ → ℝ} {δ C₀ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ1 : δ < 1) (hC₀_pos : 0 < C₀) (hcenter : HasCenterRelApprox d e g δ C₀) :
    ∃ C > 0, HasEntrywiseRelApprox d e g δ C := by
  let κ : ℝ := (1 - δ) ^ (-|deriv g 1|)
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _
  let C : ℝ := max 1 (C₀ * (|Real.log κ / Real.log δ| + 1) ^ e)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ ?_⟩
  have hbase : 1 ≤ (|Real.log ε / Real.log δ| + 1) ^ e :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log ε / Real.log δ)])
  by_cases hdeg : ∃ i₀ ∈ T₁, q i₀ = kStar
  · obtain ⟨U, V, hexact, hrank⟩ := exists_rank_le_one_exact_of_exists_eq_center g hws hdeg
    exact ⟨1, U, V, hrank, by have hC1 : 1 ≤ C := le_max_left _ _; push_cast; nlinarith,
      fun i j ↦ by rw [← hexact, sub_self, abs_zero]; positivity⟩
  · push Not at hdeg
    rcases eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel hg_smooth hg_mul
      with hg_zero | ⟨_, hg_pow⟩
    · refine ⟨0, 0, 0, by simp, by push_cast; positivity, fun i j ↦ ?_⟩
      simp [hg_zero _ (wellSeparated_dist_bounds_of_ne_center hws i.2 j.2 (hdeg i.1 i.2)).2.2]
    · obtain ⟨p, U, V, hrank, hp_le, herr⟩ := hcenter hws (div_pos hε hκ_pos)
      have hls := pow_le_pow_left₀ (by positivity) (log_div_scale_le (δ := δ) hε hκ_pos) e
      rw [mul_pow] at hls
      exact ⟨p, U, V, hrank, hp_le.trans <| ((mul_le_mul_of_nonneg_left hls hC₀_pos.le).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        fun i j ↦ (herr i j).trans <| (mul_le_mul_of_nonneg_left
          (abs_kernel_center_le_mul_entry hg_pow hws i.2 j.2 (hdeg i.1 i.2))
          (div_nonneg hε.le hκ_pos.le)).trans_eq (by
            rw [indexBlockSubmatrix_apply, distanceKernelMatrix_apply, ← mul_assoc,
              div_mul_cancel₀ ε hκ_pos.ne'])⟩

private theorem abs_of_bound_of_center_rel {d e : ℕ} {g : ℝ → ℝ} {δ C₀ : ℝ} (M_bound : ℝ)
    (hC₀_pos : 0 < C₀) (hcenter : HasCenterRelApprox d e g δ C₀) :
    ∃ C > 0, HasAbsBoundApprox d e g δ M_bound C := by
  let scale : ℝ := if 0 < M_bound then (|Real.log M_bound / Real.log δ| + 1) ^ e else 1
  have hscale_ge : 1 ≤ scale := by
    dsimp [scale]; split_ifs
    · exact one_le_pow₀ (by linarith [abs_nonneg (Real.log M_bound / Real.log δ)])
    · linarith
  refine ⟨C₀ * scale, mul_pos hC₀_pos (by linarith), fun {N q k T₁ T₂ kStar} hws hM {ε} hε ↦ ?_⟩
  by_cases hM_pos : 0 < M_bound
  · obtain ⟨p, U, V, hrank, hp_le, herr⟩ := hcenter hws (div_pos hε hM_pos)
    have hsc : scale = (|Real.log M_bound / Real.log δ| + 1) ^ e := by simp [scale, hM_pos]
    have hls := pow_le_pow_left₀ (by positivity) (log_div_scale_le (δ := δ) hε hM_pos) e
    rw [mul_pow, ← hsc] at hls
    exact ⟨p, U, V, hrank, hp_le.trans ((mul_le_mul_of_nonneg_left hls hC₀_pos.le).trans_eq
      (by ring)), fun i j ↦ (herr i j).trans ((mul_le_mul_of_nonneg_left (hM i.1 i.2)
        (div_nonneg hε.le hM_pos.le)).trans_eq (div_mul_cancel₀ ε hM_pos.ne'))⟩
  · obtain ⟨p, U, V, hrank, hp_le, herr⟩ := hcenter hws zero_lt_one
    have hp1 : (p : ℝ) ≤ C₀ * 1 := by simpa using hp_le
    have hbase : 1 ≤ (|Real.log ε / Real.log δ| + 1) ^ e :=
      one_le_pow₀ (by linarith [abs_nonneg (Real.log ε / Real.log δ)])
    have hge1 : 1 ≤ scale * (|Real.log ε / Real.log δ| + 1) ^ e := by nlinarith
    refine ⟨p, U, V, hrank, hp1.trans ((mul_le_mul_of_nonneg_left hge1 hC₀_pos.le).trans_eq
      (by ring)), fun i j ↦ ?_⟩
    have h0 : |g ‖q i.1 - kStar‖| = 0 :=
      le_antisymm ((hM i.1 i.2).trans (not_lt.mp hM_pos)) (abs_nonneg _)
    exact (herr i j).trans (by simp [h0, hε.le])

/-- Repaired one-dimensional multipole approximation with center-relative error
`ε * |g ‖q_i - k^*‖|` and rank `p ≤ C * (|log_δ ε| + 1)`. -/
theorem exists_lowRank_approx_scalar_relative {g : ℝ → ℝ} {δ : ℝ} (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsPosMultiplicativeKernel g) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)}
      {T₁ T₂ : Finset (Fin N)} {kStar : EuclideanSpace ℝ (Fin 1)},
      IsWellSeparatedWith q k T₁ T₂ kStar δ → ∀ {ε : ℝ}, 0 < ε → ∃ (p : ℕ),
        (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ).rank ≤ p ∧
        (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ∧ ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j -
              (scalarMultipoleU g q T₁ kStar p * (scalarMultipoleV g k T₂ kStar p)ᵀ) i j| ≤
            ε * |g ‖q i.1 - kStar‖| := by
  obtain ⟨C₀, _, herr⟩ := scalarMultipole_geometric_error hg_smooth hg_mul hδ0 hδ1
  obtain ⟨B, hB, hdeg⟩ := exists_degree_for_geometric_tol (le_max_left 1 C₀) hδ0 hδ1
  refine ⟨B, by linarith, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ ?_⟩
  obtain ⟨M, hM_err, hM_le⟩ := hdeg hε
  exact ⟨M + 1, (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (scalarMultipoleU g q T₁ kStar (M + 1)).rank_le_card_width), hM_le,
    fun i j ↦ (herr hws (Nat.succ_pos M) i j).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 1 C₀)
        (pow_nonneg (Real.sqrt_nonneg δ) _)).trans hM_err) (abs_nonneg _))⟩

/-- Repaired one-dimensional multipole approximation with entrywise relative tolerance
`ε * |A(i, j)|` and `O(|log_δ ε| + 1)` rank. -/
theorem exists_lowRank_approx_scalar_entrywise_rel {g : ℝ → ℝ} {δ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin 1)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      ∀ {ε : ℝ}, 0 < ε → ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
        (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ∧ ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
            ε * |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j| := by
  obtain ⟨C₀, hC₀_pos, hrel⟩ := exists_lowRank_approx_scalar_relative hg_smooth hg_mul hδ0 hδ1
  obtain ⟨C, hC_pos, hres⟩ := entrywise_rel_of_center_rel (d := 1) (e := 1) hg_smooth hg_mul hδ1
    hC₀_pos fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ by
      obtain ⟨p, hr, hp, he⟩ := hrel hws hε
      exact ⟨p, scalarMultipoleU g q T₁ kStar p, scalarMultipoleV g k T₂ kStar p, hr,
        by simpa using hp, he⟩
  exact ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ by simpa [pow_one] using hres hws hε⟩

/-- Repaired one-dimensional multipole approximation with absolute tolerance `ε` under a uniform
bound `|g ‖q_i - k^*‖| ≤ M_bound`. -/
theorem exists_lowRank_approx_scalar_abs_of_bound {g : ℝ → ℝ} {δ : ℝ} (M_bound : ℝ)
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin 1)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      (∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
        (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ∧ ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤ ε := by
  obtain ⟨C₀, hC₀_pos, hrel⟩ := exists_lowRank_approx_scalar_relative hg_smooth hg_mul hδ0 hδ1
  obtain ⟨C, hC_pos, hres⟩ := abs_of_bound_of_center_rel (d := 1) (e := 1) M_bound hC₀_pos
    fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ by
      obtain ⟨p, hr, hp, he⟩ := hrel hws hε
      exact ⟨p, scalarMultipoleU g q T₁ kStar p, scalarMultipoleV g k T₂ kStar p, hr,
        by simpa using hp, he⟩
  exact ⟨C, hC_pos,
    fun {N q k T₁ T₂ kStar} hws hM {ε} hε ↦ by simpa [pow_one] using hres hws hM hε⟩

/-- One-dimensional entrywise relative multipole approximation under `AreWellSeparated`. -/
theorem AreWellSeparated.exists_lowRank_approx_scalar_entrywise_rel {N : ℕ} {g : ℝ → ℝ}
    {q k : Fin N → EuclideanSpace ℝ (Fin 1)} {T₁ T₂ : Finset (Fin N)}
    (hws : AreWellSeparated q k T₁ T₂) (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsMultiplicativeKernel g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
      (U * Vᵀ).rank ≤ p ∧ ∀ (i : T₁) (j : T₂),
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
          ε * |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j| := by
  rcases areWellSeparated_iff.mp hws with ⟨kStar, δ, hws_δ⟩
  rcases isWellSeparatedWith_iff.mp hws_δ with ⟨hδ0, hδ1, _⟩
  obtain ⟨_, _, hexists⟩ := Papers.arxiv_2108_02347.exists_lowRank_approx_scalar_entrywise_rel
    hg_smooth hg_mul.isPosMultiplicativeKernel hδ0 hδ1
  obtain ⟨p, U, V, hrank, _, herr⟩ := hexists hws_δ hε; exact ⟨p, U, V, hrank, herr⟩

/-! ### Section 4: General `d`-Dimensional Multipole Low-Rank Approximation -/

private def shift1 (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => F n

private theorem sum_shift1_mul_pow (F : ℕ → ℝ) (M : ℕ) (hFM : F M = 0) (u : ℝ) :
    ∑ l ∈ Finset.range (M + 1), shift1 F l * u ^ l =
      u * ∑ l ∈ Finset.range (M + 1), F l * u ^ l := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ _ M, hFM, zero_mul, add_zero, shift1,
    zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by dsimp [shift1]; ring

private theorem iterate_shift1_eq_zero {F : ℕ → ℝ} {b : ℕ} (hF : ∀ q, b < q → F q = 0) :
    ∀ (m q : ℕ), m + b < q → (shift1^[m] F) q = 0
  | 0, q, hq => hF q (by simpa using hq)
  | m + 1, 0, _ => by rw [Function.iterate_succ_apply']; rfl
  | m + 1, q + 1, hq => by
      rw [Function.iterate_succ_apply', shift1]; exact iterate_shift1_eq_zero hF m q (by omega)

private theorem sum_iterate_shift1_mul_pow {F : ℕ → ℝ} {b M : ℕ} (hF : ∀ q, b < q → F q = 0)
    (u : ℝ) : ∀ m : ℕ, m + b ≤ M →
      ∑ q ∈ Finset.range (M + 1), (shift1^[m] F) q * u ^ q =
        u ^ m * ∑ q ∈ Finset.range (M + 1), F q * u ^ q
  | 0, _ => by simp
  | m + 1, hm => by
      rw [Function.iterate_succ_apply',
        sum_shift1_mul_pow _ M (iterate_shift1_eq_zero hF m M (by omega)),
        sum_iterate_shift1_mul_pow hF u m (by omega), pow_succ']; ring

private def chebCoeff : ℕ → ℕ → ℕ → ℝ
  | 0, q, l => if q = 0 then (if l = 0 then 1 else 0) else 0
  | 1, q, l => if q = 0 then (if l = 1 then 1 else 0) else 0
  | k + 2, q, l => 2 * shift1 (chebCoeff (k + 1) q) l - shift1 (fun q' ↦ chebCoeff k q' l) q

private theorem chebCoeff_vanish : ∀ (k q l : ℕ), k < 2 * q + l → chebCoeff k q l = 0
  | 0, q, l, h => by simp [chebCoeff]; omega
  | 1, q, l, h => by simp [chebCoeff]; omega
  | k + 2, q, l, h => by
    dsimp [chebCoeff]
    have h1 : shift1 (chebCoeff (k + 1) q) l = 0 := by
      cases l with | zero => rfl | succ l' => exact chebCoeff_vanish (k + 1) q l' (by omega)
    have h2 : shift1 (fun q' ↦ chebCoeff k q' l) q = 0 := by
      cases q with | zero => rfl | succ q' => exact chebCoeff_vanish k q' l (by omega)
    rw [h1, h2]; ring

private theorem sum_shift1_inner (M : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ q, F q M = 0) (R_sq u : ℝ) :
    (∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), shift1 (F q) l * R_sq ^ q * u ^ l) =
      u * ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), F q l * R_sq ^ q * u ^ l := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  calc ∑ l ∈ Finset.range (M + 1), shift1 (F q) l * R_sq ^ q * u ^ l
        = R_sq ^ q * ∑ l ∈ Finset.range (M + 1), shift1 (F q) l * u ^ l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = R_sq ^ q * (u * ∑ l ∈ Finset.range (M + 1), F q l * u ^ l) := by
          rw [sum_shift1_mul_pow _ M (hF q) u]
    _ = u * ∑ l ∈ Finset.range (M + 1), F q l * R_sq ^ q * u ^ l := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem chebCoeff_eval (M : ℕ) {R_sq u v : ℝ} (hv : v ^ 2 = R_sq - u ^ 2) :
    ∀ k : ℕ, k ≤ M → (((u : ℂ) + (v : ℂ) * Complex.I) ^ k).re =
      ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), chebCoeff k q l * R_sq ^ q * u ^ l
  | 0, _ => by simp [chebCoeff]
  | 1, hk => by
    rw [Finset.sum_eq_single 0 (fun q _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [chebCoeff, hq])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
      Finset.sum_eq_single 1 (fun l _ hl ↦ by simp [chebCoeff, hl])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))]
    simp [chebCoeff]
  | k + 2, hk => by
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hvC : (v : ℂ) ^ 2 = (R_sq : ℂ) - (u : ℂ) ^ 2 := by exact_mod_cast hv
    have hz_sq : z ^ 2 = ((2 * u : ℝ) : ℂ) * z - (R_sq : ℂ) := by
      dsimp [z]; push_cast; linear_combination (v : ℂ) ^ 2 * Complex.I_sq - hvC
    have hz_rec : (z ^ (k + 2)).re = 2 * u * (z ^ (k + 1)).re - R_sq * (z ^ k).re := by
      rw [show z ^ (k + 2) = ((2 * u : ℝ) : ℂ) * z ^ (k + 1) - (R_sq : ℂ) * z ^ k by
        rw [pow_add z k 2, hz_sq, pow_succ]; ring,
        Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero]
    rw [hz_rec, chebCoeff_eval M hv (k + 1) (by omega), chebCoeff_eval M hv k (by omega)]
    have ht1 := sum_shift1_inner M (chebCoeff (k + 1))
      (fun q ↦ chebCoeff_vanish (k + 1) q M (by omega)) R_sq u
    have ht2_raw := sum_shift1_inner M (fun l q ↦ chebCoeff k q l)
      (fun l ↦ chebCoeff_vanish k M l (by omega)) u R_sq
    have ht2 : (∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        shift1 (fun q' ↦ chebCoeff k q' l) q * R_sq ^ q * u ^ l) =
        R_sq * ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          chebCoeff k q l * R_sq ^ q * u ^ l := by
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans <|
        ht2_raw.trans <| by
          rw [Finset.sum_comm]; exact congrArg (R_sq * ·)
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have ht1' : 2 * (u * ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        chebCoeff (k + 1) q l * R_sq ^ q * u ^ l) =
        ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          2 * shift1 (chebCoeff (k + 1) q) l * R_sq ^ q * u ^ l := by
      rw [← ht1, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [mul_assoc 2 u, ht1', ← ht2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [chebCoeff]; ring

private noncomputable def radialPolyCoeff (γ : ℝ) (M q l : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
    realBinom γ a * realBinom γ b * (-1 : ℝ) ^ (a + b) *
      (shift1^[min a b] (fun q' ↦ chebCoeff (max a b - min a b) q' l)) q

private theorem sum_four_comm (M : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), F a b q l) =
    ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), F a b q l := by
  have h1 : ∀ a, (∑ b ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
      ∑ l ∈ Finset.range (M + 1), F a b q l) =
    ∑ q ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      ∑ l ∈ Finset.range (M + 1), F a b q l := fun _ ↦ Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h2 : ∀ a, (∑ b ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), F a b q l) =
    ∑ l ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), F a b q l := fun _ ↦ Finset.sum_comm
  simp_rw [h2]; exact Finset.sum_comm

private theorem re_pow_mul_conj_pow {z : ℂ} {R_sq : ℝ} (hz : z * conj z = (R_sq : ℂ)) (a b : ℕ) :
    (z ^ a * conj (z ^ b)).re = R_sq ^ min a b * (z ^ (max a b - min a b)).re := by
  have hle : ∀ {m n : ℕ}, n ≤ m → (z ^ m * conj (z ^ n)).re = R_sq ^ n * (z ^ (m - n)).re := by
    intro m n hnm
    have hprod : z ^ m * conj (z ^ n) = ((R_sq ^ n : ℝ) : ℂ) * z ^ (m - n) := by
      conv_lhs => rw [← Nat.add_sub_of_le hnm]
      rw [pow_add, map_pow, show z ^ n * z ^ (m - n) * (conj z) ^ n =
        (z * conj z) ^ n * z ^ (m - n) by rw [mul_pow]; ring, hz]; norm_cast
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hba : b ≤ a
  · rw [min_eq_right hba, max_eq_left hba]; exact hle hba
  · have hab : a ≤ b := le_of_not_ge hba
    rw [show z ^ a * conj (z ^ b) = conj (z ^ b * conj (z ^ a)) by simp [mul_comm],
      Complex.conj_re, min_eq_left hab, max_eq_right hab]; exact hle hab

private theorem normSq_partialSum_eq_radialPoly (γ : ℝ) (M : ℕ) {r t : ℝ} (ht : t ^ 2 ≤ 1) :
    let ζ : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩; let w : ℂ := -(r : ℂ) * ζ
    Complex.normSq (∑ a ∈ Finset.range (M + 1), (realBinom γ a : ℂ) * w ^ a) =
      ∑ q : Fin (M + 1), ∑ l : Fin (M + 1),
        radialPolyCoeff γ M q l * (r ^ 2) ^ (q : ℕ) * (r * t) ^ (l : ℕ) := by
  intro ζ w; have ht_sub : 0 ≤ 1 - t ^ 2 := by linarith
  have hζ_conj : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, show Complex.normSq ζ = 1 by
      rw [Complex.normSq_mk]; nlinarith [Real.sq_sqrt ht_sub], Complex.ofReal_one]
  set u : ℝ := r * t; set v : ℝ := r * Real.sqrt (1 - t ^ 2); set R_sq : ℝ := r ^ 2
  have hv : v ^ 2 = R_sq - u ^ 2 := by dsimp [v, R_sq, u]; rw [mul_pow, Real.sq_sqrt ht_sub]; ring
  have hrζ : (r : ℂ) * ζ = (u : ℂ) + (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ζ, u, v]
  have hrζ_conj : ((r : ℂ) * ζ) * conj ((r : ℂ) * ζ) = (R_sq : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    calc (r : ℂ) * ζ * ((r : ℂ) * conj ζ) = ((r : ℂ) * (r : ℂ)) * (ζ * conj ζ) := by ring
      _ = (R_sq : ℂ) := by rw [hζ_conj, mul_one]; push_cast [R_sq]; ring
  have hpair : ∀ a ∈ Finset.range (M + 1), ∀ b ∈ Finset.range (M + 1),
      (w ^ a * conj (w ^ b)).re = (-1 : ℝ) ^ (a + b) *
        ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          (shift1^[min a b] (fun q' ↦ chebCoeff (max a b - min a b) q' l)) q *
            R_sq ^ q * u ^ l := by
    intro a ha b hb
    have haM := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hbM := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    set m₀ : ℕ := min a b; set k : ℕ := max a b - min a b
    have hw_prod : (w ^ a * conj (w ^ b)).re =
        (-1 : ℝ) ^ (a + b) * (((r : ℂ) * ζ) ^ a * conj (((r : ℂ) * ζ) ^ b)).re := by
      have hneg : (-1 : ℂ) ^ a * conj ((-1 : ℂ) ^ b) = (((-1 : ℝ) ^ (a + b) : ℝ) : ℂ) := by
        rw [map_pow, map_neg, map_one, ← pow_add]; push_cast; rfl
      rw [show w ^ a * conj (w ^ b) = (((-1 : ℝ) ^ (a + b) : ℝ) : ℂ) *
          (((r : ℂ) * ζ) ^ a * conj (((r : ℂ) * ζ) ^ b)) by
        rw [← hneg]; simp only [show w = (-1 : ℂ) * ((r : ℂ) * ζ) by simp [w], mul_pow, map_mul]
        ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hw_prod, re_pow_mul_conj_pow hrζ_conj a b, hrζ, chebCoeff_eval M hv k (by omega)]
    congr 1; rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := Finset.range (M + 1))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hvan : ∀ q', k < q' → chebCoeff k q' l = 0 :=
      fun q' _ ↦ chebCoeff_vanish k q' l (by omega)
    calc R_sq ^ m₀ * ∑ q ∈ Finset.range (M + 1), chebCoeff k q l * R_sq ^ q * u ^ l
          = u ^ l * (R_sq ^ m₀ * ∑ q ∈ Finset.range (M + 1), chebCoeff k q l * R_sq ^ q) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = u ^ l * ∑ q ∈ Finset.range (M + 1),
            (shift1^[m₀] (fun q' ↦ chebCoeff k q' l)) q * R_sq ^ q := by
            rw [← sum_iterate_shift1_mul_pow hvan R_sq m₀ (by omega)]
      _ = ∑ q ∈ Finset.range (M + 1),
            (shift1^[m₀] (fun q' ↦ chebCoeff k q' l)) q * R_sq ^ q * u ^ l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnormSq_sum : Complex.normSq (∑ a ∈ Finset.range (M + 1), (realBinom γ a : ℂ) * w ^ a) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        realBinom γ a * realBinom γ b * (w ^ a * conj (w ^ b)).re := by
    rw [show Complex.normSq (∑ a ∈ Finset.range (M + 1), (realBinom γ a : ℂ) * w ^ a) =
        ((∑ a ∈ Finset.range (M + 1), (realBinom γ a : ℂ) * w ^ a) *
          conj (∑ b ∈ Finset.range (M + 1), (realBinom γ b : ℂ) * w ^ b)).re by
      rw [Complex.mul_conj, Complex.ofReal_re], map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal,
      show ((realBinom γ a : ℂ) * w ^ a) * ((realBinom γ b : ℂ) * conj (w ^ b)) =
        ((realBinom γ a * realBinom γ b : ℝ) : ℂ) * (w ^ a * conj (w ^ b)) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hstep1 : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      realBinom γ a * realBinom γ b * (w ^ a * conj (w ^ b)).re) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        ∑ q ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          realBinom γ a * realBinom γ b * (-1 : ℝ) ^ (a + b) *
            (shift1^[min a b] (fun q' ↦ chebCoeff (max a b - min a b) q' l)) q *
            R_sq ^ q * u ^ l := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hpair a ha b hb, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnormSq_sum, hstep1, sum_four_comm M, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [radialPolyCoeff, Finset.sum_mul]

private theorem normSq_cpow_truncation_error (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {r t : ℝ} (hr0 : 0 ≤ r) (hrδ : r ≤ δ) (ht : t ^ 2 ≤ 1) (M : ℕ) :
    let ζ : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩; let w : ℂ := -(r : ℂ) * ζ
    |(Real.sqrt (1 - 2 * t * r + r ^ 2)) ^ α -
        Complex.normSq (∑ a ∈ Finset.range (M + 1), (realBinom (α / 2) a : ℂ) * w ^ a)| ≤
      (2 * binomialMajorant (α / 2) δ ^ 2) * (Real.sqrt δ) ^ (M + 1) := by
  intro ζ w; have ht_sub : 0 ≤ 1 - t ^ 2 := by linarith
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show t * t + Real.sqrt (1 - t ^ 2) *
      Real.sqrt (1 - t ^ 2) = 1 by nlinarith [Real.sq_sqrt ht_sub], Real.sqrt_one]
  have hw_norm : ‖w‖ ≤ δ := by
    have h1 : ‖w‖ = r := by simp [w, Complex.norm_real, Real.norm_of_nonneg hr0, hζ_norm]
    linarith
  have h1w_normSq : Complex.normSq (1 + w) = 1 - 2 * t * r + r ^ 2 := by
    have hre : (1 + w).re = 1 - r * t := by simp [w, ζ]; ring
    have him : (1 + w).im = -(r * Real.sqrt (1 - t ^ 2)) := by simp [w, ζ]
    rw [Complex.normSq_apply, hre, him]; nlinarith [Real.sq_sqrt ht_sub]
  have h1w_ne : 1 + w ≠ 0 := Complex.normSq_pos.mp <| by
    have ht1 : t ≤ 1 := by nlinarith
    rw [h1w_normSq]; nlinarith [sq_nonneg (1 - r)]
  have hnormSq_cpow : Complex.normSq ((1 + w) ^ ((α / 2 : ℝ) : ℂ)) =
      (Real.sqrt (1 - 2 * t * r + r ^ 2)) ^ α := by
    rw [Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero h1w_ne, Complex.norm_exp,
      show (Complex.log (1 + w) * ((α / 2 : ℝ) : ℂ)).re = Real.log ‖1 + w‖ * (α / 2) by
        simp [Complex.mul_re, Complex.log_re],
      sq, ← Real.exp_add, show Real.log ‖1 + w‖ * (α / 2) + Real.log ‖1 + w‖ * (α / 2) =
        Real.log ‖1 + w‖ * α by ring, ← Real.rpow_def_of_pos (norm_pos_iff.mpr h1w_ne),
      Complex.norm_def, h1w_normSq]
  rw [← hnormSq_cpow]; set Z : ℂ := (1 + w) ^ ((α / 2 : ℝ) : ℂ)
  set S : ℂ := ∑ a ∈ Finset.range (M + 1), (realBinom (α / 2) a : ℂ) * w ^ a
  obtain ⟨hrem, hS_le, hZ_le⟩ := cpow_binomial_truncation_bound (α / 2) hδ0 hδ1 hw_norm (M + 1)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    show ‖Z‖ ^ 2 - ‖S‖ ^ 2 = (‖Z‖ - ‖S‖) * (‖Z‖ + ‖S‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg Z) (norm_nonneg S))]
  have hM1 := one_le_binomialMajorant (α / 2) hδ0 hδ1
  exact ((mul_le_mul (abs_norm_sub_norm_le Z S) (add_le_add hZ_le hS_le)
    (add_nonneg (norm_nonneg Z) (norm_nonneg S)) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hrem (by linarith))).trans_eq (by ring)

private abbrev MultipoleIdx (d M : ℕ) : Type :=
  Σ (_q : Fin (M + 1)) (l : Fin (M + 1)),
    {κ : Fin d → ℕ // κ ∈ (Finset.univ : Finset (Fin d)).piAntidiag (l : ℕ)}

private theorem card_multipoleIdx_le (d M : ℕ) :
    Fintype.card (MultipoleIdx d M) ≤ (M + 1) ^ (d + 2) := by
  let emb : MultipoleIdx d M → Fin (M + 1) × Fin (M + 1) × (Fin d → Fin (M + 1)) :=
    fun ⟨q, l, κ⟩ ↦ (q, l, fun c ↦ ⟨κ.1 c, lt_of_le_of_lt
      ((Finset.single_le_sum (f := κ.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans_eq
        (Finset.mem_piAntidiag.mp κ.2).1) l.2⟩)
  have hinj : Function.Injective emb := by
    rintro ⟨q₁, l₁, κ₁⟩ ⟨q₂, l₂, κ₂⟩ h
    simp only [emb, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, hfn⟩
    congr 1; congr 1; apply Subtype.ext; ext c; exact congrArg Fin.val (congrFun hfn c)
  exact (Fintype.card_le_of_injective emb hinj).trans_eq
    (by simp [Fintype.card_prod, Fintype.card_pi, pow_add, sq]; ring)

/-- General `d`-dimensional multipole low-rank approximation with center-relative tolerance
`ε * |g ‖q_i - k^*‖|` and polynomial rank `p ≤ C * (|log_δ ε| + 1) ^ (d + 2)`. -/
theorem exists_lowRank_approx_center_rel {d : ℕ} {g : ℝ → ℝ} {δ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      ∀ {ε : ℝ}, 0 < ε → ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
        (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ^ (d + 2) ∧
        ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
            ε * |g ‖q i.1 - kStar‖| := by
  let α : ℝ := deriv g 1
  have hC_err : 1 ≤ 2 * binomialMajorant (α / 2) δ ^ 2 := by
    have h1 := one_le_binomialMajorant (α / 2) hδ0 hδ1; nlinarith
  obtain ⟨B, hB, hdeg⟩ := exists_degree_for_geometric_tol hC_err hδ0 hδ1
  let C : ℝ := B ^ (d + 2); have hC_ge_one : 1 ≤ C := one_le_pow₀ (by linarith : 1 ≤ B)
  refine ⟨C, by linarith, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ ?_⟩
  have hbase_ge_one : 1 ≤ (|Real.log ε / Real.log δ| + 1) ^ (d + 2) :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log ε / Real.log δ)])
  by_cases hdeg_center : ∃ i₀ ∈ T₁, q i₀ = kStar
  · obtain ⟨U, V, hexact, hrank⟩ := exists_rank_le_one_exact_of_exists_eq_center g hws hdeg_center
    exact ⟨1, U, V, hrank, by push_cast; nlinarith,
      fun i j ↦ by rw [← hexact, sub_self, abs_zero]; positivity⟩
  · push Not at hdeg_center
    rcases eq_zero_or_eq_rpow_of_isSmoothOffZero_of_isPosMultiplicativeKernel hg_smooth hg_mul
      with hg_zero | ⟨_, hg_pow⟩
    · refine ⟨0, 0, 0, by simp, by push_cast; positivity, fun i j ↦ ?_⟩
      have hd := (wellSeparated_dist_bounds_of_ne_center hws i.2 j.2 (hdeg_center i.1 i.2)).2.2
      simp only [indexBlockSubmatrix_apply, distanceKernelMatrix_apply, hg_zero _ hd,
        transpose_zero, Matrix.mul_zero, Matrix.zero_apply, sub_zero, abs_zero]; positivity
    · obtain ⟨M, hM_err, hM_le⟩ := hdeg hε
      let p : ℕ := Fintype.card (MultipoleIdx d M); let e := Fintype.equivFin (MultipoleIdx d M)
      let uTerm : T₁ → MultipoleIdx d M → ℝ := fun i idx ↦
        let x := q i.1 - kStar
        g ‖x‖ * radialPolyCoeff (α / 2) M idx.1 idx.2.1 *
          (Nat.multinomial Finset.univ idx.2.2.1 : ℝ) * (∏ c : Fin d, x c ^ (idx.2.2.1 c)) /
          ‖x‖ ^ (2 * (idx.1 : ℕ) + 2 * (idx.2.1 : ℕ))
      let vTerm : T₂ → MultipoleIdx d M → ℝ := fun j idx ↦
        let y := k j.1 - kStar; ‖y‖ ^ (2 * (idx.1 : ℕ)) * (∏ c : Fin d, y c ^ (idx.2.2.1 c))
      let U : Matrix T₁ (Fin p) ℝ := Matrix.of fun i m ↦ uTerm i (e.symm m)
      let V : Matrix T₂ (Fin p) ℝ := Matrix.of fun j m ↦ vTerm j (e.symm m)
      refine ⟨p, U, V, (Matrix.rank_mul_le_left _ _).trans
        (by simpa using U.rank_le_card_width), ?_, ?_⟩
      · have hp_card : (p : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (d + 2) := by
          exact_mod_cast card_multipoleIdx_le d M
        exact hp_card.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le (d + 2)).trans_eq
          (mul_pow _ _ _))
      · rcases isWellSeparatedWith_iff.mp hws with ⟨_, _, hws_bound⟩; intro i j
        set x : EuclideanSpace ℝ (Fin d) := q i.1 - kStar
        set y : EuclideanSpace ℝ (Fin d) := k j.1 - kStar
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdeg_center i.1 i.2))
        have hxy_eq : q i.1 - k j.1 = x - y := by dsimp [x, y]; abel
        have hxy_pos : 0 < ‖x - y‖ := hxy_eq ▸
          (wellSeparated_dist_bounds_of_ne_center hws i.2 j.2 (hdeg_center i.1 i.2)).2.2
        set r : ℝ := ‖y‖ / ‖x‖; set t : ℝ := if y = 0 then 0 else @inner ℝ _ _ x y / (‖x‖ * ‖y‖)
        have hr0 : 0 ≤ r := div_nonneg (norm_nonneg y) hx_pos.le
        have hrδ : r ≤ δ := (div_le_iff₀ hx_pos).mpr (hws_bound i.1 i.2 j.1 j.2)
        have ht_sq : t ^ 2 ≤ 1 := by
          dsimp [t]; split_ifs with hy0
          · norm_num
          · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
            have hcs : |@inner ℝ _ _ x y / (‖x‖ * ‖y‖)| ≤ 1 := by
              rw [abs_div, abs_of_pos (mul_pos hx_pos hy_pos),
                div_le_iff₀ (mul_pos hx_pos hy_pos), one_mul]
              exact abs_real_inner_le_norm x y
            nlinarith [sq_abs (@inner ℝ _ _ x y / (‖x‖ * ‖y‖)),
              abs_nonneg (@inner ℝ _ _ x y / (‖x‖ * ‖y‖))]
        have hrt : r * t = @inner ℝ _ _ x y / ‖x‖ ^ 2 := by
          dsimp [r, t]; split_ifs with hy0
          · simp [hy0]
          · field_simp [hx_pos.ne', norm_ne_zero_iff.mpr hy0]
        have hlaw_cos : 1 - 2 * t * r + r ^ 2 = (‖x - y‖ / ‖x‖) ^ 2 := by
          have h1 : 2 * t * r = 2 * (@inner ℝ _ _ x y / ‖x‖ ^ 2) := by linarith [hrt]
          dsimp [r]; rw [h1, div_pow, div_pow, norm_sub_sq_real x y]; field_simp [hx_pos.ne']
        have hA_eq : indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j =
            g ‖x‖ * (Real.sqrt (1 - 2 * t * r + r ^ 2)) ^ α := by
          rw [indexBlockSubmatrix_apply, distanceKernelMatrix_apply, hxy_eq, hlaw_cos,
            Real.sqrt_sq (div_nonneg hxy_pos.le hx_pos.le), hg_pow _ hxy_pos, hg_pow _ hx_pos,
            Real.div_rpow hxy_pos.le hx_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx_pos α).ne']
        have hinner_sum : @inner ℝ _ _ x y = ∑ c : Fin d, x c * y c := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        have hUV_eq : (U * Vᵀ) i j = g ‖x‖ *
            Complex.normSq (∑ a ∈ Finset.range (M + 1),
              (realBinom (α / 2) a : ℂ) * (-(r : ℂ) * ⟨t, Real.sqrt (1 - t ^ 2)⟩) ^ a) := by
          rw [normSq_partialSum_eq_radialPoly (α / 2) M ht_sq, Matrix.mul_apply, ← e.sum_comp]
          simp only [Matrix.transpose_apply, U, V, Matrix.of_apply, Equiv.symm_apply_apply]
          rw [Fintype.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun q_idx _ ↦ ?_
          rw [Fintype.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun l_idx _ ↦ ?_
          rw [show (r ^ 2) ^ (q_idx : ℕ) = ‖y‖ ^ (2 * (q_idx : ℕ)) / ‖x‖ ^ (2 * (q_idx : ℕ)) by
              dsimp [r]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul],
            show (r * t) ^ (l_idx : ℕ) =
              (∑ c : Fin d, x c * y c) ^ (l_idx : ℕ) / ‖x‖ ^ (2 * (l_idx : ℕ)) by
              rw [hrt, hinner_sum, div_pow, ← pow_mul], Finset.sum_pow_eq_sum_piAntidiag,
            ← Finset.sum_coe_sort (s := (Finset.univ : Finset (Fin d)).piAntidiag (l_idx : ℕ))
              (f := fun κ : Fin d → ℕ ↦
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ c : Fin d, (x c * y c) ^ (κ c)),
            Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          dsimp only [uTerm, vTerm]
          rw [pow_add, show (∏ c : Fin d, (x c * y c) ^ (κ.1 c)) =
            (∏ c : Fin d, x c ^ (κ.1 c)) * (∏ c : Fin d, y c ^ (κ.1 c)) by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _]
          ring
        rw [hA_eq, hUV_eq, ← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_left
          (normSq_cpow_truncation_error α hδ0 hδ1 hr0 hrδ ht_sq M) (abs_nonneg _)).trans <|
          (mul_le_mul_of_nonneg_left hM_err (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- General `d`-dimensional multipole low-rank approximation with entrywise relative tolerance
`ε * |A(i, j)|` and polynomial rank `p ≤ C * (|log_δ ε| + 1) ^ (d + 2)`. -/
theorem exists_lowRank_approx_entrywise_rel {d : ℕ} {g : ℝ → ℝ} {δ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      ∀ {ε : ℝ}, 0 < ε → ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
        (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ^ (d + 2) ∧
        ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤
            ε * |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j| := by
  obtain ⟨C₀, hC₀_pos, hcenter⟩ :=
    exists_lowRank_approx_center_rel (d := d) hg_smooth hg_mul hδ0 hδ1
  exact entrywise_rel_of_center_rel hg_smooth hg_mul hδ1 hC₀_pos hcenter

/-- General `d`-dimensional multipole low-rank approximation with entrywise absolute tolerance `ε`
under `|g ‖q_i - k^*‖| ≤ M_bound`. -/
theorem exists_lowRank_approx_abs_of_bound {d : ℕ} {g : ℝ → ℝ} {δ : ℝ} (M_bound : ℝ)
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      (∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
        (U * Vᵀ).rank ≤ p ∧ (p : ℝ) ≤ C * (|Real.log ε / Real.log δ| + 1) ^ (d + 2) ∧
        ∀ (i : T₁) (j : T₂),
          |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤ ε := by
  obtain ⟨C₀, hC₀_pos, hcenter⟩ :=
    exists_lowRank_approx_center_rel (d := d) hg_smooth hg_mul hδ0 hδ1
  exact abs_of_bound_of_center_rel M_bound hC₀_pos hcenter

/-- General `d`-dimensional multipole approximation for `AreWellSeparated` sets. -/
theorem AreWellSeparated.exists_lowRank_approx_abs {N d : ℕ} {g : ℝ → ℝ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    (hws : AreWellSeparated q k T₁ T₂) (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsMultiplicativeKernel g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
      (U * Vᵀ).rank ≤ p ∧ ∀ (i : T₁) (j : T₂),
        |indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂ i j - (U * Vᵀ) i j| ≤ ε := by
  rcases areWellSeparated_iff.mp hws with ⟨kStar, δ, hws_δ⟩
  rcases isWellSeparatedWith_iff.mp hws_δ with ⟨hδ0, hδ1, _⟩
  let M_bound : ℝ := ∑ i ∈ T₁, |g ‖q i - kStar‖|
  have hM : ∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound := fun i hi ↦
    Finset.single_le_sum (f := fun i ↦ |g ‖q i - kStar‖|) (fun _ _ ↦ abs_nonneg _) hi
  obtain ⟨_, _, hexists⟩ := exists_lowRank_approx_abs_of_bound (d := d) M_bound hg_smooth
    hg_mul.isPosMultiplicativeKernel hδ0 hδ1
  obtain ⟨p, U, V, hrank, _, herr⟩ := hexists hws_δ hM hε; exact ⟨p, U, V, hrank, herr⟩

open scoped Matrix.Norms.L2Operator in
private theorem l2_opNorm_le_of_entrywise {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) :
    ‖E‖ ≤ Real.sqrt (Fintype.card m * Fintype.card n) * ε := by
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap E
  rw [Matrix.l2_opNorm_def]; refine T.opNorm_le_bound (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hTx : ‖T x‖ ^ 2 = ∑ i : m, (∑ j : n, E i j * x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hx_sq : ∑ j : n, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  rw [hTx]; calc ∑ i : m, (∑ j : n, E i j * x j) ^ 2
        ≤ ∑ i : m, (∑ j : n, (E i j) ^ 2) * (∑ j : n, (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x
    _ ≤ ∑ _i : m, ((Fintype.card n : ℝ) * ε ^ 2) * ‖x‖ ^ 2 := by
          rw [hx_sq]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum fun j _ ↦ (sq_abs (E i j)) ▸
              pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2).trans_eq (by simp)) (sq_nonneg _)
    _ = (Real.sqrt (Fintype.card m * Fintype.card n) * ε * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private theorem numericalRank_le_of_entrywise_sub {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {T₁ T₂ : Finset (Fin N)} {p : ℕ} {U : Matrix T₁ (Fin p) ℝ} {V : Matrix T₂ (Fin p) ℝ}
    (hrank : (U * Vᵀ).rank ≤ p) {τ : ℝ} (hτ : 0 < τ)
    (herr : ∀ (i : T₁) (j : T₂), |indexBlockSubmatrix A T₁ T₂ i j - (U * Vᵀ) i j| ≤
      τ / (Real.sqrt (T₁.card * T₂.card) + 1)) :
    (indexBlockSubmatrix A T₁ T₂).numericalRank τ ≤ p := by
  open scoped Matrix.Norms.L2Operator in
  let denom : ℝ := Real.sqrt (T₁.card * T₂.card) + 1; have hdenom_pos : 0 < denom := by positivity
  refine Matrix.numericalRank_le_of_rank_le (Q := U * Vᵀ) hrank ?_
  have hop := l2_opNorm_le_of_entrywise (indexBlockSubmatrix A T₁ T₂ - U * Vᵀ)
    (div_pos hτ hdenom_pos).le herr
  have hcard : Real.sqrt (Fintype.card T₁ * Fintype.card T₂) ≤ denom := by
    simp only [Fintype.card_coe, denom]; linarith
  exact hop.trans <| (mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le hdenom_pos.le)).trans_eq
    (by field_simp [hdenom_pos.ne'])

/-- Numerical `τ`-rank bound on `indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂`. -/
theorem numericalRank_indexBlockSubmatrix_le_of_bound {d : ℕ} {g : ℝ → ℝ} {δ : ℝ} (M_bound : ℝ)
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      (∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound) → ∀ {τ : ℝ}, 0 < τ →
      (((indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂).numericalRank τ : ℕ) : ℝ) ≤
        C * (|Real.log (τ / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) ^
          (d + 2) := by
  obtain ⟨C, hC_pos, habs⟩ :=
    exists_lowRank_approx_abs_of_bound (d := d) M_bound hg_smooth hg_mul hδ0 hδ1
  refine ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws hM {τ} hτ ↦ ?_⟩
  obtain ⟨p, U, V, hrank, hp_le, herr⟩ := habs hws hM
    (div_pos hτ (by positivity : 0 < Real.sqrt (T₁.card * T₂.card) + 1))
  exact (Nat.cast_le.mpr (numericalRank_le_of_entrywise_sub hrank hτ herr)).trans hp_le

/-- Existence of a multipole rank bound for `(indexBlockSubmatrix ...).numericalRank τ`. -/
theorem AreWellSeparated.exists_numericalRank_indexBlockSubmatrix_le {N d : ℕ} {g : ℝ → ℝ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    (hws : AreWellSeparated q k T₁ T₂) (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsMultiplicativeKernel g) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ), (U * Vᵀ).rank ≤ p ∧
      (indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂).numericalRank τ ≤ p := by
  obtain ⟨p, U, V, hrank, herr⟩ := hws.exists_lowRank_approx_abs hg_smooth hg_mul
    (div_pos hτ (by positivity : 0 < Real.sqrt (T₁.card * T₂.card) + 1))
  exact ⟨p, U, V, hrank, numericalRank_le_of_entrywise_sub hrank hτ herr⟩

/-! ### Section 5: Genuine-Carrier Errata Counterexamples -/

/-- Counterexample refuting literal exact rank `U.rank = p` when `p ≥ C |log_δ ε|` and `ε → 0`. -/
theorem not_exists_exact_rank_eq_of_small_eps :
    ∃ (q k : Fin 2 → EuclideanSpace ℝ (Fin 1)) (T₁ T₂ : Finset (Fin 2))
      (kStar : EuclideanSpace ℝ (Fin 1)), Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ ∧
      IsWellSeparatedWith q k T₁ T₂ kStar (1 / 2) ∧ ∀ {C : ℝ}, 0 < C → ∃ ε > 0,
        ¬ ∃ (p : ℕ) (U : Matrix T₁ (Fin p) ℝ),
            C * |Real.log ε / Real.log (1 / 2)| ≤ (p : ℝ) ∧ U.rank = p := by
  let q : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(2 : ℝ)], !₂[(0 : ℝ)]]
  let k : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(0 : ℝ)], !₂[(1 / 2 : ℝ)]]
  let T₁ : Finset (Fin 2) := {0}; let T₂ : Finset (Fin 2) := {1}
  have hws : IsWellSeparatedWith q k T₁ T₂ 0 (1 / 2) := isWellSeparatedWith_iff.mpr
    ⟨by norm_num, by norm_num, fun i hi j hj ↦ by
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, sub_zero, sub_zero,
        norm_euclidean_fin1, norm_euclidean_fin1]; norm_num [q, k]⟩
  refine ⟨q, k, T₁, T₂, 0, by decide, by decide, hws, fun {C} hC ↦ ?_⟩
  let m : ℕ := Nat.ceil (2 / C) + 2
  refine ⟨(1 / 2 : ℝ) ^ m, by positivity, fun ⟨p, U, hp_ge, hrank_eq⟩ ↦ ?_⟩
  have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  rw [Real.log_pow, mul_div_cancel_right₀ _ hlog_ne, abs_of_nonneg (Nat.cast_nonneg m)] at hp_ge
  have hm_gt : 2 / C < (m : ℝ) := by
    have h1 := Nat.le_ceil (2 / C); dsimp [m]; push_cast; linarith
  have hp_gt : 2 < p := by exact_mod_cast (by linarith [(div_lt_iff₀' hC).mp hm_gt] : (2 : ℝ) < p)
  have hr := U.rank_le_card_height; have hcard : Fintype.card T₁ = 1 := by simp [T₁]
  omega

/-- Counterexample on `inverseSquareKernel` showing unbounded rank-`≤ 1` entrywise absolute error
across `1/2`-well-separated points without relative normalization or distance lower bounds. -/
theorem not_exists_scale_uniform_abs_rank_one :
    let T₁ : Finset (Fin 4) := {0, 1}; let T₂ : Finset (Fin 4) := {2, 3}
    Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ ∧
      ∀ B : ℝ, ∃ (q k : Fin 4 → EuclideanSpace ℝ (Fin 1)) (kStar : EuclideanSpace ℝ (Fin 1)),
        IsWellSeparatedWith q k T₁ T₂ kStar (1 / 2) ∧
        ∀ {p : ℕ}, p ≤ 1 → ∀ (U : Matrix T₁ (Fin p) ℝ) (V : Matrix T₂ (Fin p) ℝ),
          ∃ (i : T₁) (j : T₂),
            B < |indexBlockSubmatrix (distanceKernelMatrix inverseSquareKernel q k) T₁ T₂ i j -
              (U * Vᵀ) i j| := by
  intro T₁ T₂; refine ⟨by decide, by decide, fun B ↦ ?_⟩
  let B' : ℝ := max B 0 + 1; have hB'_pos : 0 < B' := by positivity
  let S : ℝ := 200 * (B' + 1); have hS_pos : 0 < S := by positivity
  let lam : ℝ := 1 / Real.sqrt S; have hlam_pos : 0 < lam := by positivity
  have hlam_inv_sq : lam ^ 2 = S⁻¹ := by
    dsimp [lam]; rw [div_pow, one_pow, Real.sq_sqrt hS_pos.le, one_div]
  let q : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![!₂[2 * lam], !₂[4 * lam], !₂[0], !₂[0]]
  let k : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[0], !₂[0], !₂[lam]]
  have hws : IsWellSeparatedWith q k T₁ T₂ 0 (1 / 2) := isWellSeparatedWith_iff.mpr
    ⟨by norm_num, by norm_num, fun i hi j hj ↦ by
      have hkj : ‖k j - 0‖ ≤ lam := by
        rcases Finset.mem_insert.mp hj with rfl | h3
        · rw [sub_zero, norm_euclidean_fin1]; simp [k, hlam_pos.le]
        · rw [Finset.mem_singleton.mp h3, sub_zero, norm_euclidean_fin1]
          simp [k, abs_of_pos hlam_pos]
      have hqi : 2 * lam ≤ ‖q i - 0‖ := by
        rcases Finset.mem_insert.mp hi with rfl | h1
        · rw [sub_zero, norm_euclidean_fin1]; simp [q, abs_of_pos (by positivity : 0 < 2 * lam)]
        · rw [Finset.mem_singleton.mp h1, sub_zero, norm_euclidean_fin1]
          have h4 : |(4 * lam : ℝ)| = 4 * lam := abs_of_pos (by positivity)
          simpa [q, h4] using (by linarith : 2 * lam ≤ 4 * lam)
      linarith⟩
  refine ⟨q, k, 0, hws, fun {p} hp U V ↦ ?_⟩; by_contra! hle
  let i₀ : T₁ := ⟨0, by simp [T₁]⟩; let i₁ : T₁ := ⟨1, by simp [T₁]⟩
  let j₀ : T₂ := ⟨2, by simp [T₂]⟩; let j₁ : T₂ := ⟨3, by simp [T₂]⟩; let R := U * Vᵀ
  let A := indexBlockSubmatrix (distanceKernelMatrix inverseSquareKernel q k) T₁ T₂
  have hA_eq : ∀ (i : T₁) (j : T₂), A i j = ((q i.1 0 - k j.1 0) ^ 2)⁻¹ := fun i j ↦ by
    simp [A, norm_euclidean_fin1, sq_abs]
  have hA00 : A i₀ j₀ = S / 4 := by
    rw [hA_eq]; dsimp [i₀, j₀, q, k]; rw [sub_zero, mul_pow, hlam_inv_sq]
    field_simp [hS_pos.ne']; ring
  have hA01 : A i₀ j₁ = S := by
    rw [hA_eq]; dsimp [i₀, j₁, q, k]; rw [show 2 * lam - lam = lam by ring, hlam_inv_sq, inv_inv]
  have hA10 : A i₁ j₀ = S / 16 := by
    rw [hA_eq]; dsimp [i₁, j₀, q, k]; rw [sub_zero, mul_pow, hlam_inv_sq]
    field_simp [hS_pos.ne']; ring
  have hA11 : A i₁ j₁ = S / 9 := by
    rw [hA_eq]; dsimp [i₁, j₁, q, k]; rw [show 4 * lam - lam = 3 * lam by ring, mul_pow,
      hlam_inv_sq]; field_simp [hS_pos.ne']; ring
  have hdetR : R i₀ j₀ * R i₁ j₁ - R i₀ j₁ * R i₁ j₀ = 0 := by
    interval_cases p <;> simp [R, Matrix.mul_apply]; ring
  set e00 : ℝ := R i₀ j₀ - A i₀ j₀; set e01 : ℝ := R i₀ j₁ - A i₀ j₁
  set e10 : ℝ := R i₁ j₀ - A i₁ j₀; set e11 : ℝ := R i₁ j₁ - A i₁ j₁
  have hB_le : B ≤ B' := by dsimp [B']; linarith [le_max_left B 0]
  have he00 : |e00| ≤ B' := by rw [abs_sub_comm]; exact (hle i₀ j₀).trans hB_le
  have he01 : |e01| ≤ B' := by rw [abs_sub_comm]; exact (hle i₀ j₁).trans hB_le
  have he10 : |e10| ≤ B' := by rw [abs_sub_comm]; exact (hle i₁ j₀).trans hB_le
  have he11 : |e11| ≤ B' := by rw [abs_sub_comm]; exact (hle i₁ j₁).trans hB_le
  have hpoly : (5 / 144 : ℝ) * S ^ 2 =
      (S / 4) * e11 + (S / 9) * e00 + e00 * e11 - S * e10 - (S / 16) * e01 - e01 * e10 := by
    rw [show R i₀ j₀ = S / 4 + e00 by dsimp [e00]; linarith [hA00],
      show R i₀ j₁ = S + e01 by dsimp [e01]; linarith [hA01],
      show R i₁ j₀ = S / 16 + e10 by dsimp [e10]; linarith [hA10],
      show R i₁ j₁ = S / 9 + e11 by dsimp [e11]; linarith [hA11]] at hdetR; linarith
  have hq1 : |e00 * e11| ≤ B' ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul he00 he11 (abs_nonneg _) hB'_pos.le
  have hq2 : |e01 * e10| ≤ B' ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul he01 he10 (abs_nonneg _) hB'_pos.le
  nlinarith [abs_le.mp he00, abs_le.mp he01, abs_le.mp he10, abs_le.mp he11,
    abs_le.mp hq1, abs_le.mp hq2, show S = 200 * (B' + 1) from rfl]

/-- Literal unsigned left generator `a_{i, m} = g(‖q_i - k^*‖) / ‖q_i - k^*‖^m`. -/
noncomputable def literalAppendixAU {N : ℕ} (g : ℝ → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₁ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) : Matrix T₁ (Fin p) ℝ :=
  Matrix.of fun (i : T₁) (m : Fin p) ↦ g ‖q i.1 - kStar‖ / ‖q i.1 - kStar‖ ^ (m : ℕ)

theorem literalAppendixAU_def {N : ℕ} (g : ℝ → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₁ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) :
    literalAppendixAU g q T₁ kStar p =
      Matrix.of fun (i : T₁) (m : Fin p) ↦ g ‖q i.1 - kStar‖ / ‖q i.1 - kStar‖ ^ (m : ℕ) := by rfl

@[simp] theorem literalAppendixAU_apply {N : ℕ} (g : ℝ → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₁ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) (i : T₁) (m : Fin p) :
    literalAppendixAU g q T₁ kStar p i m = g ‖q i.1 - kStar‖ / ‖q i.1 - kStar‖ ^ (m : ℕ) := by rfl

/-- Literal unsigned right generator `b_{j, m} = (g^{(m)}(1) / m!) * ‖k_j - k^*‖^m`. -/
noncomputable def literalAppendixAV {N : ℕ} (g : ℝ → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) : Matrix T₂ (Fin p) ℝ :=
  Matrix.of fun (j : T₂) (m : Fin p) ↦
    (iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) * ‖k j.1 - kStar‖ ^ (m : ℕ)

theorem literalAppendixAV_def {N : ℕ} (g : ℝ → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) :
    literalAppendixAV g k T₂ kStar p = Matrix.of fun (j : T₂) (m : Fin p) ↦
      (iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) * ‖k j.1 - kStar‖ ^ (m : ℕ) := by rfl

@[simp] theorem literalAppendixAV_apply {N : ℕ} (g : ℝ → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin 1)) (p : ℕ) (j : T₂) (m : Fin p) :
    literalAppendixAV g k T₂ kStar p j m =
      (iteratedDeriv m g 1 / ((m : ℕ).factorial : ℝ)) * ‖k j.1 - kStar‖ ^ (m : ℕ) := by rfl

/-- Genuine-carrier counterexample on `inverseSquareKernel` refuting both the `+r` factorization
sign and the unsigned `|k_j - k^*|^m` formula in Appendix A for **every** truncation order `p`. -/
theorem literalAppendixA_sign_and_abs_counterexample :
    ∃ (q k : Fin 3 → EuclideanSpace ℝ (Fin 1)) (T₁ T₂ : Finset (Fin 3))
      (kStar : EuclideanSpace ℝ (Fin 1)), Disjoint T₁ T₂ ∧
      IsWellSeparatedWith q k T₁ T₂ kStar (1 / 2) ∧
      ‖q 0 - k 1‖ ≠ ‖q 0 - kStar‖ * (1 + (k 1 0 - kStar 0) / ‖q 0 - kStar‖) ∧
      ∀ p : ℕ, ∃ (i : T₁) (j : T₂), (32 / 225 : ℝ) ≤
        |indexBlockSubmatrix (distanceKernelMatrix inverseSquareKernel q k) T₁ T₂ i j -
          (literalAppendixAU inverseSquareKernel q T₁ kStar p *
            (literalAppendixAV inverseSquareKernel k T₂ kStar p)ᵀ) i j| := by
  let q : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![!₂[(2 : ℝ)], !₂[0], !₂[0]]
  let k : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[(1 / 2 : ℝ)], !₂[(-1 / 2 : ℝ)]]
  let T₁ : Finset (Fin 3) := {0}; let T₂ : Finset (Fin 3) := {1, 2}
  have hqi : ∀ i ∈ T₁, ‖q i - 0‖ = 2 := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi, sub_zero, norm_euclidean_fin1]; norm_num [q]
  have hkj : ∀ j ∈ T₂, ‖k j - 0‖ = 1 / 2 := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | h2
    · rw [sub_zero, norm_euclidean_fin1]; norm_num [k]
    · rw [Finset.mem_singleton.mp h2, sub_zero, norm_euclidean_fin1]; norm_num [k]
  have hws : IsWellSeparatedWith q k T₁ T₂ 0 (1 / 2) := isWellSeparatedWith_iff.mpr
    ⟨by norm_num, by norm_num, fun i hi j hj ↦ by rw [hkj j hj, hqi i hi]; norm_num⟩
  refine ⟨q, k, T₁, T₂, 0, by decide, hws,
    by rw [norm_euclidean_fin1, norm_euclidean_fin1]; norm_num [q, k], fun p ↦ ?_⟩
  let i₀ : T₁ := ⟨0, by simp [T₁]⟩
  let j₁ : T₂ := ⟨1, by simp [T₂]⟩; let j₂ : T₂ := ⟨2, by simp [T₂]⟩
  set L := literalAppendixAU inverseSquareKernel q T₁ 0 p *
    (literalAppendixAV inverseSquareKernel k T₂ 0 p)ᵀ
  have hL_eq : L i₀ j₁ = L i₀ j₂ := by
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, literalAppendixAV_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hkj j₁.1 j₁.2, hkj j₂.1 j₂.2]
  have hA1 : indexBlockSubmatrix (distanceKernelMatrix inverseSquareKernel q k) T₁ T₂ i₀ j₁ =
      4 / 9 := by simp [norm_euclidean_fin1, i₀, j₁, q, k]; norm_num
  have hA2 : indexBlockSubmatrix (distanceKernelMatrix inverseSquareKernel q k) T₁ T₂ i₀ j₂ =
      4 / 25 := by simp [norm_euclidean_fin1, i₀, j₂, q, k]; norm_num
  by_contra! hlt; have h1 := hlt i₀ j₁; have h2 := hlt i₀ j₂
  rw [hA1] at h1; rw [hA2, ← hL_eq] at h2
  linarith [le_abs_self (4 / 9 - L i₀ j₁), neg_le_abs (4 / 25 - L i₀ j₁)]

/-! ### Section 6: Semiseparable and Banded-Plus-Low-Rank Structure -/

private theorem sum_vecMulVec_eq_mul_transpose {N r : ℕ} (φQ φK : Fin r → Fin N → ℝ) :
    (∑ l : Fin r, Matrix.vecMulVec (φQ l) (φK l)) =
      (Matrix.of fun i l ↦ φQ l i) * (Matrix.of fun j l ↦ φK l j)ᵀ := by
  ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- When `D_mat` has bandwidth `0`, `bandedPlusFeatureOuterSum D_mat φQ φK` is
`(r, r)`-diagonal-plus-semiseparable. -/
theorem isDiagPlusSemiseparable_bandedPlusFeatureOuterSum_of_isBanded_zero {N r : ℕ}
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded 0) (φQ φK : Fin r → Fin N → ℝ) :
    (bandedPlusFeatureOuterSum D_mat φQ φK).IsDiagPlusSemiseparable r r := by
  have hdiag : D_mat = Matrix.diagonal D_mat.diag := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 + 0 < j.1 ∨ j.1 + 0 < i.1 := by
        have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
      rw [Matrix.isBanded_iff.mp hD i j hne, Matrix.diagonal_apply_ne _ hij]
  rw [bandedPlusFeatureOuterSum_def, hdiag, sum_vecMulVec_eq_mul_transpose]
  simpa using (Matrix.isDiagPlusSemiseparable_diagonal D_mat.diag 0 0).add
    (Matrix.isSemiseparable_mul_transpose
      (Matrix.of fun i l ↦ φQ l i) (Matrix.of fun j l ↦ φK l j)).isDiagPlusSemiseparable

/-- Any submatrix of `bandedPlusFeatureOuterSum D_mat φQ φK` strictly outside the half-bandwidth
`k` of `D_mat` has rank at most `r`. -/
theorem rank_submatrix_bandedPlusFeatureOuterSum_le {N r k : ℕ} {ι κ : Type*} [Fintype κ]
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded k)
    (φQ φK : Fin r → Fin N → ℝ) (rowMap : ι → Fin N) (colMap : κ → Fin N)
    (hout : ∀ a b, (k : ℤ) < |(rowMap a : ℤ) - (colMap b : ℤ)|) :
    ((bandedPlusFeatureOuterSum D_mat φQ φK).submatrix rowMap colMap).rank ≤ r := by
  let U : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i l ↦ φQ l i
  let V : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun j l ↦ φK l j
  have hsplit : (bandedPlusFeatureOuterSum D_mat φQ φK).submatrix rowMap colMap =
      D_mat.submatrix rowMap colMap + (U * Vᵀ).submatrix rowMap colMap := by
    rw [bandedPlusFeatureOuterSum_def, sum_vecMulVec_eq_mul_transpose]; ext a b; simp [U, V]
  have hD_sub : D_mat.submatrix rowMap colMap = 0 := by
    ext a b; have hdist : (rowMap a).1 + k < (colMap b).1 ∨ (colMap b).1 + k < (rowMap a).1 := by
      rcases lt_abs.mp (hout a b) with h1 | h2 <;> omega
    exact Matrix.isBanded_iff.mp hD (rowMap a) (colMap b) hdist
  have hUV_sub : (U * Vᵀ).submatrix rowMap colMap =
      (U.submatrix rowMap id) * (V.submatrix colMap id)ᵀ := by ext a b; simp [Matrix.mul_apply]
  rw [hsplit, hD_sub, zero_add, hUV_sub]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (U.submatrix rowMap id).rank_le_card_width)

/-- Specialization of off-band rank bound to `indexBlockSubmatrix`. -/
theorem rank_indexBlockSubmatrix_bandedPlusFeatureOuterSum_le {N r k : ℕ}
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded k)
    (φQ φK : Fin r → Fin N → ℝ) (I J : Finset (Fin N))
    (hout : ∀ i ∈ I, ∀ j ∈ J, (k : ℤ) < |(i : ℤ) - (j : ℤ)|) :
    (indexBlockSubmatrix (bandedPlusFeatureOuterSum D_mat φQ φK) I J).rank ≤ r := by
  rw [indexBlockSubmatrix_def]
  exact rank_submatrix_bandedPlusFeatureOuterSum_le hD φQ φK Subtype.val Subtype.val
    fun a b ↦ hout a.1 a.2 b.1 b.2

end Papers.arxiv_2108_02347
