module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03810.FourthMomentPolynomials
public import Papers.arxiv_2106_03810.SphereRayleigh
public import Papers.arxiv_2106_03810.SymmetricPolynomials

import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
import Mathlib.Analysis.Normed.Lp.PiLp
import Papers.arxiv_2106_03810.WeaklyUnitarilyInvariant

/-!
# Modified Fourth-Moment W.U.I. Norms and Probabilistic Identities

Unitarily invariant sphere-function norms built from the centering map `T(f) = f - ∫ f dσ`,
explicit Schatten-trace formulas for the modified fourth-moment weakly unitarily invariant norms
`N_Ψ`, `N_{Ψ_0}`, and `N_{Ψ,α}`, probabilistic fourth-central-moment and variance identities,
and a non-commuting non-normal matrix witness under standard Lean axioms for
`arXiv:2106.03810v1`.

## Main declarations

- General centered sphere-function norm and induced norm axioms:
  `combinedCenterFunNorm`, `psiFunNorm_add_le`, `psiZeroFunNorm_add_le`, `psiNorm_add_le`,
  `psiZeroNorm_add_le`, `psiAlphaNorm_add_le`.
- Centered fourth Rayleigh moment and `N_Ψ`:
  `norm_add_pow_four_eq`, `integral_centerOp_rayleighFn_pow_four_step_one`,
  `integral_centerOp_rayleighFn_pow_four_step_two`,
  `mul_dnConst_integral_centerOp_rayleighFn_pow_four`, `psiNorm_pow_four_eq`, `psiNorm_eq`.
- Spherical variance, `N_{Ψ_0}`, and probabilistic interpolation:
  `four_mul_sq_sphereVariance_eq`, `psiZeroNorm_pow_four_eq`,
  `psiZeroNorm_eq`, `psiAlphaNorm_pow_four_eq`, `probabilistic_moment_combination_eq`.
- Intended-domain non-commuting witness: `noncommuting_fin2_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`, and the probabilistic moment corollary).

## Formalization Notes

None in these results; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal

namespace Papers.arxiv_2106_03810

/-! ### Private `ℓ^4` Subadditivity and Quadratic Sphere Moment Helpers -/

private lemma rpow_four_add_fourth_root_le {a₁₂ a₁ a₂ b₁₂ b₁ b₂ : ℝ}
    (ha₁₂ : 0 ≤ a₁₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha : a₁₂ ≤ a₁ + a₂)
    (hb₁₂ : 0 ≤ b₁₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb : b₁₂ ≤ b₁ + b₂) :
    (a₁₂ ^ 4 + b₁₂ ^ 4) ^ (1 / 4 : ℝ) ≤
      (a₁ ^ 4 + b₁ ^ 4) ^ (1 / 4 : ℝ) + (a₂ ^ 4 + b₂ ^ 4) ^ (1 / 4 : ℝ) := by
  have _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let u : PiLp 4 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 4 ![a₁, b₁]
  let v : PiLp 4 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 4 ![a₂, b₂]
  have hu : ‖u‖ = (a₁ ^ 4 + b₁ ^ 4) ^ (1 / 4 : ℝ) := by
    rw [PiLp.norm_eq_of_nat 4 (by norm_num) u, Fin.sum_univ_two]
    simp [u, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg hb₁]
  have hv : ‖v‖ = (a₂ ^ 4 + b₂ ^ 4) ^ (1 / 4 : ℝ) := by
    rw [PiLp.norm_eq_of_nat 4 (by norm_num) v, Fin.sum_univ_two]
    simp [v, Real.norm_of_nonneg ha₂, Real.norm_of_nonneg hb₂]
  have huv : ‖u + v‖ = ((a₁ + a₂) ^ 4 + (b₁ + b₂) ^ 4) ^ (1 / 4 : ℝ) := by
    rw [PiLp.norm_eq_of_nat 4 (by norm_num) (u + v), Fin.sum_univ_two]
    have ha12 : ‖u 0 + v 0‖ = a₁ + a₂ := by
      simp [u, v, Real.norm_of_nonneg (add_nonneg ha₁ ha₂)]
    have hb12 : ‖u 1 + v 1‖ = b₁ + b₂ := by
      simp [u, v, Real.norm_of_nonneg (add_nonneg hb₁ hb₂)]
    simp only [PiLp.add_apply, ha12, hb12, Nat.cast_ofNat]
  have hmono : (a₁₂ ^ 4 + b₁₂ ^ 4) ^ (1 / 4 : ℝ) ≤
      ((a₁ + a₂) ^ 4 + (b₁ + b₂) ^ 4) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (add_le_add (pow_le_pow_left₀ ha₁₂ ha 4) (pow_le_pow_left₀ hb₁₂ hb 4)) (by norm_num)
  exact hmono.trans (by rw [← huv, ← hu, ← hv]; exact norm_add_le u v)

private lemma rpow_one_fourth_pow_four {c : ℝ} (hc : 0 ≤ c) :
    (c ^ (1 / 4 : ℝ)) ^ 4 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma trace_mul_conjTranspose_eq_ofReal_schattenNorm_sq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * Aᴴ).trace = ((Matrix.schattenNorm 2 A ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm A Aᴴ, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have hH : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hconj : star (Aᴴ * A).trace = (Aᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj)

private lemma integral_rayleighFn_mul_two_nn1 {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ ∂(complexSphereMeasure n) =
      ((n : ℂ) * ((n : ℂ) + 1))⁻¹ * ((A * B).trace + A.trace * B.trace) := by
  have h3 := integral_rayleighFn_mul_three hn A B 1
  simp only [rayleighFn_one, ContinuousMap.one_apply, mul_one,
    Matrix.trace_one, Fintype.card_fin] at h3
  have hdn : (dnConst n : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) * ((n : ℂ) + 1)) := by
    rw [dnConst_def]; push_cast; ring
  rw [hdn, mul_assoc] at h3
  have hrhs : (A * B + A * B).trace + A.trace * B.trace + B.trace * A.trace +
      (n : ℂ) * (A * B).trace + A.trace * B.trace * (n : ℂ) =
      ((n : ℂ) + 2) * ((A * B).trace + A.trace * B.trace) := by
    rw [Matrix.trace_add]; ring
  rw [hrhs] at h3
  have hne2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 2 ≠ 0 by positivity)
  have h2 := mul_left_cancel₀ hne2 h3
  have hne_nn1 : (n : ℂ) * ((n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (n : ℝ) * ((n : ℝ) + 1) ≠ 0 by positivity)
  rw [← h2, ← mul_assoc, inv_mul_cancel₀ hne_nn1, one_mul]

private lemma phiPrime_two_sq_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n 2 A ^ 2 =
      (Matrix.schattenNorm 2 A ^ 2 + ‖A.trace‖ ^ 2) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hp : phiPrime n 2 A ^ 2 =
      ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) := by
    simpa only [Nat.cast_ofNat] using phiPrime_pow_nat_eq n (k := 2) (by decide) A
  rw [hp]
  have h2 := congrArg RCLike.re (integral_rayleighFn_mul_two_nn1 hn A Aᴴ)
  have hlhs :
      RCLike.re (∫ ξ, rayleighFn n A ξ * rayleighFn n Aᴴ ξ ∂(complexSphereMeasure n)) =
        ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) := by
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        rayleighFn n A ξ * rayleighFn n Aᴴ ξ) =
        fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      rw [rayleighFn_conjTranspose, mul_star_self_eq_ofReal_norm_sq]
    rw [hfun, integral_complex_ofReal]
    simp [RCLike.re_to_complex]
  have htr : A.trace * Aᴴ.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_conjTranspose, mul_star_self_eq_ofReal_norm_sq]
  have hinv : ((n : ℂ) * ((n : ℂ) + 1))⁻¹ =
      ((((n : ℝ) * ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hlhs, trace_mul_conjTranspose_eq_ofReal_schattenNorm_sq, htr, hinv,
    ← Complex.ofReal_add, ← Complex.ofReal_mul] at h2
  simpa only [RCLike.re_to_complex, Complex.ofReal_re, div_eq_inv_mul] using h2

/-! ### General Centered Function Norm `Ψ(f) = (Ψ₁(f)^4 + Ψ₂(Tf)^4)^{1/4}` and Norm Axioms -/

/-- General fourth-power combination `(Ψ₁(f)^4 + Ψ₂(T f)^4)^{1/4}` of two sphere functionals
with the sphere-centering map `T = centerOp n`. -/
def combinedCenterFunNorm (n : ℕ)
    (Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) : ℝ :=
  (Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4) ^ (1 / 4 : ℝ)

/-- Unapplied definitional expansion of `combinedCenterFunNorm`. -/
theorem combinedCenterFunNorm_def (n : ℕ)
    (Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ =
      fun f ↦ (Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4) ^ (1 / 4 : ℝ) := by
  rfl

/-- Pointwise evaluation of `combinedCenterFunNorm`. -/
@[simp, grind =]
theorem combinedCenterFunNorm_apply (n : ℕ)
    (Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ f =
      (Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4) ^ (1 / 4 : ℝ) := by
  rfl

/-- Nonnegativity of `combinedCenterFunNorm`. -/
theorem combinedCenterFunNorm_nonneg (n : ℕ)
    (Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    0 ≤ combinedCenterFunNorm n Ψ₁ Ψ₂ f := by
  have h1 : 0 ≤ Ψ₁ f ^ 4 := by
    have hev : Even 4 := by decide
    exact hev.pow_nonneg (Ψ₁ f)
  have h2 : 0 ≤ Ψ₂ (centerOp n f) ^ 4 := by
    have hev : Even 4 := by decide
    exact hev.pow_nonneg (Ψ₂ (centerOp n f))
  exact Real.rpow_nonneg (add_nonneg h1 h2) (1 / 4 : ℝ)

/-- Fourth-power identity for `combinedCenterFunNorm`. -/
theorem combinedCenterFunNorm_pow_four (n : ℕ)
    (Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ f ^ 4 = Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4 := by
  rw [combinedCenterFunNorm_apply]
  have h1 : 0 ≤ Ψ₁ f ^ 4 := (by decide : Even 4).pow_nonneg _
  have h2 : 0 ≤ Ψ₂ (centerOp n f) ^ 4 := (by decide : Even 4).pow_nonneg _
  exact rpow_one_fourth_pow_four (add_nonneg h1 h2)

/-- Zero-preservation of `combinedCenterFunNorm`. -/
theorem combinedCenterFunNorm_zero (n : ℕ)
    {Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ}
    (h₁ : Ψ₁ 0 = 0) (h₂ : Ψ₂ 0 = 0) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ 0 = 0 := by
  rw [combinedCenterFunNorm_apply, centerOp_zero, h₁, h₂]
  norm_num

/-- Definiteness of `combinedCenterFunNorm` when `Ψ₁` is definite and `Ψ₂ 0 = 0`. -/
theorem combinedCenterFunNorm_eq_zero_iff (n : ℕ)
    {Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ}
    (h₁ : ∀ f, Ψ₁ f = 0 ↔ f = 0) (h₂ : Ψ₂ 0 = 0)
    {f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    combinedCenterFunNorm n Ψ₁ Ψ₂ f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf ▸ combinedCenterFunNorm_zero n ((h₁ 0).mpr rfl) h₂⟩
  have hp4 : Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4 = 0 := by
    rw [← combinedCenterFunNorm_pow_four, h]
    norm_num
  have h1nn : 0 ≤ Ψ₁ f ^ 4 := (by decide : Even 4).pow_nonneg _
  have h2nn : 0 ≤ Ψ₂ (centerOp n f) ^ 4 := (by decide : Even 4).pow_nonneg _
  have h1z : Ψ₁ f ^ 4 = 0 := le_antisymm (by linarith) h1nn
  exact (h₁ f).mp (eq_zero_of_pow_eq_zero h1z)

/-- Scalar homogeneity of `combinedCenterFunNorm` under complex scalar multiplication. -/
theorem combinedCenterFunNorm_smul (n : ℕ)
    {Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ}
    (h₁ : ∀ (c : ℂ) f, Ψ₁ (c • f) = ‖c‖ * Ψ₁ f)
    (h₂ : ∀ (c : ℂ) f, Ψ₂ (c • f) = ‖c‖ * Ψ₂ f)
    (c : ℂ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ (c • f) = ‖c‖ * combinedCenterFunNorm n Ψ₁ Ψ₂ f := by
  rw [combinedCenterFunNorm_apply, combinedCenterFunNorm_apply, centerOp_smul, h₁, h₂]
  have hfac : (‖c‖ * Ψ₁ f) ^ 4 + (‖c‖ * Ψ₂ (centerOp n f)) ^ 4 =
      ‖c‖ ^ 4 * (Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4) := by ring
  have hbase : 0 ≤ Ψ₁ f ^ 4 + Ψ₂ (centerOp n f) ^ 4 :=
    add_nonneg ((by decide : Even 4).pow_nonneg _) ((by decide : Even 4).pow_nonneg _)
  rw [hfac, Real.mul_rpow (pow_nonneg (norm_nonneg c) 4) hbase,
    ← Real.rpow_natCast ‖c‖ 4, ← Real.rpow_mul (norm_nonneg c),
    show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Triangle inequality for `combinedCenterFunNorm` when `Ψ₁` and `Ψ₂` are nonnegative and
subadditive. -/
theorem combinedCenterFunNorm_add_le (n : ℕ)
    {Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ}
    (h₁_nn : ∀ f, 0 ≤ Ψ₁ f) (h₁_add : ∀ f g, Ψ₁ (f + g) ≤ Ψ₁ f + Ψ₁ g)
    (h₂_nn : ∀ f, 0 ≤ Ψ₂ f) (h₂_add : ∀ f g, Ψ₂ (f + g) ≤ Ψ₂ f + Ψ₂ g)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    combinedCenterFunNorm n Ψ₁ Ψ₂ (f + g) ≤
      combinedCenterFunNorm n Ψ₁ Ψ₂ f + combinedCenterFunNorm n Ψ₁ Ψ₂ g := by
  rw [combinedCenterFunNorm_apply, combinedCenterFunNorm_apply, combinedCenterFunNorm_apply,
    centerOp_add]
  exact rpow_four_add_fourth_root_le
    (h₁_nn (f + g)) (h₁_nn f) (h₁_nn g) (h₁_add f g)
    (h₂_nn (centerOp n f + centerOp n g)) (h₂_nn (centerOp n f)) (h₂_nn (centerOp n g))
    (h₂_add (centerOp n f) (centerOp n g))

/-- Unitary invariance of `combinedCenterFunNorm` when `Ψ₁` and `Ψ₂` are unitarily invariant. -/
theorem combinedCenterFunNorm_comp_unitarySphere {n : ℕ}
    {Ψ₁ Ψ₂ : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) → ℝ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (h₁ : ∀ f, Ψ₁ (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) = Ψ₁ f)
    (h₂ : ∀ f, Ψ₂ (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) = Ψ₂ f)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    combinedCenterFunNorm n Ψ₁ Ψ₂
        (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) =
      combinedCenterFunNorm n Ψ₁ Ψ₂ f := by
  rw [combinedCenterFunNorm_apply, combinedCenterFunNorm_apply, centerOp_comp_unitarySphere,
    h₁, h₂]

/-- Representation of `psiFunNorm` as `combinedCenterFunNorm` with `Ψ₁ = (3 d_n)^{1/4} ‖·‖_{L^4}`
and `Ψ₂ = (n d_n)^{1/4} ‖·‖_{L^4}`. -/
theorem psiFunNorm_eq_combinedCenterFunNorm (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n f =
      combinedCenterFunNorm n
        (fun g ↦ (3 * (dnConst n : ℝ)) ^ (1 / 4 : ℝ) * lpSphereNorm n 4 g)
        (fun g ↦ ((n : ℝ) * (dnConst n : ℝ)) ^ (1 / 4 : ℝ) * lpSphereNorm n 4 g) f := by
  rw [psiFunNorm_def, combinedCenterFunNorm_apply, mul_pow, mul_pow,
    rpow_one_fourth_pow_four (by positivity), rpow_one_fourth_pow_four (by positivity)]

/-- Representation of `psiZeroFunNorm` as `combinedCenterFunNorm` with `Ψ₁ = psiFunNorm n` and
`Ψ₂ = √(2 n (n + 1)) ‖·‖_{L^2}`. -/
theorem psiZeroFunNorm_eq_combinedCenterFunNorm (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n f =
      combinedCenterFunNorm n (psiFunNorm n)
        (fun g ↦ Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) * lpSphereNorm n 2 g) f := by
  rw [psiZeroFunNorm_def, combinedCenterFunNorm_apply, mul_pow]
  have hsq : Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) ^ 4 =
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    have h4 : (4 : ℕ) = 2 * 2 := rfl
    rw [h4, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq]

/-- Value of `psiFunNorm` at the zero function. -/
@[simp]
theorem psiFunNorm_zero (n : ℕ) : psiFunNorm n 0 = 0 := by
  rw [psiFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_zero n
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 4)])
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 4)])

/-- Definiteness of `psiFunNorm` on `C(S^{2n-1}, ℂ)` when `0 < n`. -/
theorem psiFunNorm_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    psiFunNorm n f = 0 ↔ f = 0 := by
  rw [psiFunNorm_eq_combinedCenterFunNorm]
  have hpos : (0 : ℝ) < (3 * (dnConst n : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos (by decide) (dnConst_pos hn)) _
  refine combinedCenterFunNorm_eq_zero_iff n (fun g ↦ ?_)
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 4)])
  rw [mul_eq_zero, or_iff_right hpos.ne']
  exact lpSphereNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 4)

/-- Complex scalar homogeneity of `psiFunNorm`. -/
theorem psiFunNorm_smul (n : ℕ) (c : ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n (c • f) = ‖c‖ * psiFunNorm n f := by
  rw [psiFunNorm_eq_combinedCenterFunNorm, psiFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_smul n
    (fun a g ↦ by rw [lpSphereNorm_smul n (by norm_num : (0 : ℝ) < 4)]; ring)
    (fun a g ↦ by rw [lpSphereNorm_smul n (by norm_num : (0 : ℝ) < 4)]; ring) c f

/-- Triangle inequality for `psiFunNorm` on `C(S^{2n-1}, ℂ)`. -/
theorem psiFunNorm_add_le (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n (f + g) ≤ psiFunNorm n f + psiFunNorm n g := by
  rw [psiFunNorm_eq_combinedCenterFunNorm, psiFunNorm_eq_combinedCenterFunNorm,
    psiFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_add_le n
    (fun h ↦ mul_nonneg (by positivity) (lpSphereNorm_nonneg n 4 h))
    (fun h₁ h₂ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lpSphereNorm_add_le n (by norm_num) h₁ h₂) (by positivity))
    (fun h ↦ mul_nonneg (by positivity) (lpSphereNorm_nonneg n 4 h))
    (fun h₁ h₂ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lpSphereNorm_add_le n (by norm_num) h₁ h₂) (by positivity))
    f g

/-- Unitary invariance of `psiFunNorm` on `C(S^{2n-1}, ℂ)`. -/
theorem psiFunNorm_comp_unitarySphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) =
      psiFunNorm n f := by
  rw [psiFunNorm_eq_combinedCenterFunNorm, psiFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_comp_unitarySphere U
    (fun g ↦ by rw [lpSphereNorm_comp_unitarySphere])
    (fun g ↦ by rw [lpSphereNorm_comp_unitarySphere]) f

/-- Value of `psiZeroFunNorm` at the zero function. -/
@[simp]
theorem psiZeroFunNorm_zero (n : ℕ) : psiZeroFunNorm n 0 = 0 := by
  rw [psiZeroFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_zero n (psiFunNorm_zero n)
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 2)])

/-- Definiteness of `psiZeroFunNorm` on `C(S^{2n-1}, ℂ)` when `0 < n`. -/
theorem psiZeroFunNorm_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)} :
    psiZeroFunNorm n f = 0 ↔ f = 0 := by
  rw [psiZeroFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_eq_zero_iff n (fun _ ↦ psiFunNorm_eq_zero_iff hn)
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 2)])

/-- Complex scalar homogeneity of `psiZeroFunNorm`. -/
theorem psiZeroFunNorm_smul (n : ℕ) (c : ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n (c • f) = ‖c‖ * psiZeroFunNorm n f := by
  rw [psiZeroFunNorm_eq_combinedCenterFunNorm, psiZeroFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_smul n (psiFunNorm_smul n)
    (fun a g ↦ by rw [lpSphereNorm_smul n (by norm_num : (0 : ℝ) < 2)]; ring) c f

/-- Triangle inequality for `psiZeroFunNorm` on `C(S^{2n-1}, ℂ)`. -/
theorem psiZeroFunNorm_add_le (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n (f + g) ≤ psiZeroFunNorm n f + psiZeroFunNorm n g := by
  rw [psiZeroFunNorm_eq_combinedCenterFunNorm, psiZeroFunNorm_eq_combinedCenterFunNorm,
    psiZeroFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_add_le n
    (psiFunNorm_nonneg n) (psiFunNorm_add_le n)
    (fun h ↦ mul_nonneg (Real.sqrt_nonneg _) (lpSphereNorm_nonneg n 2 h))
    (fun h₁ h₂ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lpSphereNorm_add_le n (by norm_num) h₁ h₂)
        (Real.sqrt_nonneg _))
    f g

/-- Unitary invariance of `psiZeroFunNorm` on `C(S^{2n-1}, ℂ)`. -/
theorem psiZeroFunNorm_comp_unitarySphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n (f.comp ⟨unitarySphere U, unitarySphere_continuous U⟩) =
      psiZeroFunNorm n f := by
  rw [psiZeroFunNorm_eq_combinedCenterFunNorm, psiZeroFunNorm_eq_combinedCenterFunNorm]
  exact combinedCenterFunNorm_comp_unitarySphere U
    (psiFunNorm_comp_unitarySphere U)
    (fun g ↦ by rw [lpSphereNorm_comp_unitarySphere]) f

/-! ### Weakly Unitarily Invariant Matrix Norms `N_Ψ`, `N_{Ψ_0}`, and `N_{Ψ,α}` -/

/-- Nonnegativity of `psiNorm`. -/
theorem psiNorm_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ psiNorm n A := by
  rw [psiNorm_def]
  exact psiFunNorm_nonneg n (rayleighFn n A)

/-- Value of `psiNorm` at `0`. -/
@[simp]
theorem psiNorm_zero (n : ℕ) : psiNorm n 0 = 0 := by
  rw [psiNorm_def, rayleighFn_zero, psiFunNorm_zero]

/-- Definiteness of `psiNorm` when `0 < n`. -/
theorem psiNorm_eq_zero_iff {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} :
    psiNorm n A = 0 ↔ A = 0 := by
  rw [psiNorm_def, psiFunNorm_eq_zero_iff hn, rayleighFn_eq_zero_iff]

/-- Complex scalar homogeneity of `psiNorm`. -/
theorem psiNorm_smul (n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n (c • A) = ‖c‖ * psiNorm n A := by
  rw [psiNorm_def, psiNorm_def, rayleighFn_smul, psiFunNorm_smul]

/-- Triangle inequality for `psiNorm`. -/
theorem psiNorm_add_le (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n (A + B) ≤ psiNorm n A + psiNorm n B := by
  rw [psiNorm_def, psiNorm_def, psiNorm_def, rayleighFn_add]
  exact psiFunNorm_add_le n (rayleighFn n A) (rayleighFn n B)

private lemma rayleighFn_conj_unitary_eq_comp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    rayleighFn n ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (rayleighFn n A).comp
        ⟨unitarySphere (star U), unitarySphere_continuous (star U)⟩ := by
  ext ξ; exact rayleighFn_unitary_conj U A ξ

/-- Weak unitary invariance `N_Ψ(U A Uᴴ) = N_Ψ(A)`. -/
theorem psiNorm_conj_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      psiNorm n A := by
  rw [psiNorm_def, psiNorm_def, rayleighFn_conj_unitary_eq_comp U A,
    psiFunNorm_comp_unitarySphere (star U)]

/-- Nonnegativity of `psiZeroNorm`. -/
theorem psiZeroNorm_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ psiZeroNorm n A := by
  rw [psiZeroNorm_def]
  exact psiZeroFunNorm_nonneg n (rayleighFn n A)

/-- Value of `psiZeroNorm` at `0`. -/
@[simp]
theorem psiZeroNorm_zero (n : ℕ) : psiZeroNorm n 0 = 0 := by
  rw [psiZeroNorm_def, rayleighFn_zero, psiZeroFunNorm_zero]

/-- Definiteness of `psiZeroNorm` when `0 < n`. -/
theorem psiZeroNorm_eq_zero_iff {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} :
    psiZeroNorm n A = 0 ↔ A = 0 := by
  rw [psiZeroNorm_def, psiZeroFunNorm_eq_zero_iff hn, rayleighFn_eq_zero_iff]

/-- Complex scalar homogeneity of `psiZeroNorm`. -/
theorem psiZeroNorm_smul (n : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n (c • A) = ‖c‖ * psiZeroNorm n A := by
  rw [psiZeroNorm_def, psiZeroNorm_def, rayleighFn_smul, psiZeroFunNorm_smul]

/-- Triangle inequality for `psiZeroNorm`. -/
theorem psiZeroNorm_add_le (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n (A + B) ≤ psiZeroNorm n A + psiZeroNorm n B := by
  rw [psiZeroNorm_def, psiZeroNorm_def, psiZeroNorm_def, rayleighFn_add]
  exact psiZeroFunNorm_add_le n (rayleighFn n A) (rayleighFn n B)

/-- Weak unitary invariance `N_{Ψ_0}(U A Uᴴ) = N_{Ψ_0}(A)`. -/
theorem psiZeroNorm_conj_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      psiZeroNorm n A := by
  rw [psiZeroNorm_def, psiZeroNorm_def, rayleighFn_conj_unitary_eq_comp U A,
    psiZeroFunNorm_comp_unitarySphere (star U)]

/-- Representation of `psiAlphaNorm` via `combinedCenterFunNorm` applied to `rayleighFn` when
`0 ≤ α`. -/
private lemma psiAlphaNorm_eq_combinedCenterFunNorm (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α A =
      combinedCenterFunNorm n (psiFunNorm n)
        (fun g ↦ α ^ (1 / 4 : ℝ) * Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) * lpSphereNorm n 2 g)
        (rayleighFn n A) := by
  rw [psiAlphaNorm_def, combinedCenterFunNorm_apply, psiNorm_def]
  congr 1
  have hsq : (α ^ (1 / 4 : ℝ) * Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) *
      lpSphereNorm n 2 (centerOp n (rayleighFn n A))) ^ 4 =
      α * (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
        lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4) := by
    rw [mul_pow, mul_pow, rpow_one_fourth_pow_four hα]
    have h4 : Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) ^ 4 =
        4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      have hm : (4 : ℕ) = 2 * 2 := rfl
      rw [hm, pow_mul, Real.sq_sqrt (by positivity)]
      ring
    rw [h4]; ring
  rw [hsq]

/-- Nonnegativity of `psiAlphaNorm` for `0 ≤ α`. -/
theorem psiAlphaNorm_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ psiAlphaNorm n α A := by
  rw [psiAlphaNorm_eq_combinedCenterFunNorm n hα]
  exact combinedCenterFunNorm_nonneg n _ _ _

/-- Value of `psiAlphaNorm` at `0`. -/
@[simp]
theorem psiAlphaNorm_zero (n : ℕ) (α : ℝ) : psiAlphaNorm n α 0 = 0 := by
  rw [psiAlphaNorm_def, psiNorm_zero, rayleighFn_zero, centerOp_zero,
    lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Definiteness of `psiAlphaNorm` when `0 < n` and `0 ≤ α`. -/
theorem psiAlphaNorm_eq_zero_iff {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    psiAlphaNorm n α A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun hA ↦ hA ▸ psiAlphaNorm_zero n α⟩
  rw [psiAlphaNorm_eq_combinedCenterFunNorm n hα] at h
  have hf := (combinedCenterFunNorm_eq_zero_iff n
    (fun _ ↦ psiFunNorm_eq_zero_iff hn)
    (by simp [lpSphereNorm_zero n (by norm_num : (0 : ℝ) < 2)])).mp h
  exact rayleighFn_eq_zero_iff.mp hf

/-- Complex scalar homogeneity of `psiAlphaNorm` when `0 ≤ α`. -/
theorem psiAlphaNorm_smul (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α (c • A) = ‖c‖ * psiAlphaNorm n α A := by
  rw [psiAlphaNorm_eq_combinedCenterFunNorm n hα, psiAlphaNorm_eq_combinedCenterFunNorm n hα,
    rayleighFn_smul]
  exact combinedCenterFunNorm_smul n (psiFunNorm_smul n)
    (fun a g ↦ by rw [lpSphereNorm_smul n (by norm_num : (0 : ℝ) < 2)]; ring) c (rayleighFn n A)

/-- Triangle inequality for `psiAlphaNorm` when `0 ≤ α`. -/
theorem psiAlphaNorm_add_le (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α (A + B) ≤ psiAlphaNorm n α A + psiAlphaNorm n α B := by
  rw [psiAlphaNorm_eq_combinedCenterFunNorm n hα, psiAlphaNorm_eq_combinedCenterFunNorm n hα,
    psiAlphaNorm_eq_combinedCenterFunNorm n hα, rayleighFn_add]
  have hcoef : 0 ≤ α ^ (1 / 4 : ℝ) * Real.sqrt (2 * (n : ℝ) * ((n : ℝ) + 1)) :=
    mul_nonneg (Real.rpow_nonneg hα _) (Real.sqrt_nonneg _)
  exact combinedCenterFunNorm_add_le n
    (psiFunNorm_nonneg n) (psiFunNorm_add_le n)
    (fun g ↦ mul_nonneg hcoef (lpSphereNorm_nonneg n 2 g))
    (fun g₁ g₂ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (lpSphereNorm_add_le n (by norm_num) g₁ g₂) hcoef)
    (rayleighFn n A) (rayleighFn n B)

/-- Weak unitary invariance `N_{Ψ,α}(U A Uᴴ) = N_{Ψ,α}(A)`. -/
theorem psiAlphaNorm_conj_unitary {n : ℕ} (α : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      psiAlphaNorm n α A := by
  rw [psiAlphaNorm_def, psiAlphaNorm_def, psiNorm_conj_unitary U A,
    rayleighFn_conj_unitary_eq_comp U A, centerOp_comp_unitarySphere (star U),
    lpSphereNorm_comp_unitarySphere 2 (star U)]

/-! ### Centered Fourth Rayleigh Moment and Closed-Form `N_Ψ^4` Formula -/

/-- Exact quartic modulus expansion for `z + γ` in `ℂ`:
`‖z + γ‖^4 = ‖z‖^4 + ‖γ‖^4 + 4 ‖γ‖^2 ‖z‖^2 + 2 Re(star(γ)^2 * z^2) +
4 (‖z‖^2 + ‖γ‖^2) Re(star(γ) * z)`. -/
theorem norm_add_pow_four_eq (z γ : ℂ) :
    ‖z + γ‖ ^ 4 =
      ‖z‖ ^ 4 + ‖γ‖ ^ 4 + 4 * ‖γ‖ ^ 2 * ‖z‖ ^ 2 +
        2 * RCLike.re (star γ ^ 2 * z ^ 2) +
        4 * (‖z‖ ^ 2 + ‖γ‖ ^ 2) * RCLike.re (star γ * z) := by
  have h4 : ∀ w : ℂ, ‖w‖ ^ 4 = (w.re * w.re + w.im * w.im) ^ 2 := fun w ↦ by
    have h2 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = (w.re * w.re + w.im * w.im) ^ 2 := by rw [h2]
  have h2 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [h4 (z + γ), h4 z, h4 γ, h2 γ, h2 z]
  simp only [sq, RCLike.re_to_complex, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- First centered fourth-moment decomposition on `S^{2n-1}` with `γ = -tr(A) / n`:
integrating `|f_A + γ|^4` yields the combination of `Φ'_4(A)^4`, `Φ'_2(A)^2`, the quadratic
trace term, and the cubic moment `∫ |f_A|^2 f_A dσ`. -/
theorem integral_centerOp_rayleighFn_pow_four_step_one {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let γ : ℂ := -A.trace / (n : ℂ)
    ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) =
      phiPrime n 4 A ^ 4 + ‖γ‖ ^ 4 + 4 * ‖γ‖ ^ 2 * phiPrime n 2 A ^ 2 +
        (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
          RCLike.re (star γ ^ 2 * ((A ^ 2).trace + (n : ℂ) ^ 2 * γ ^ 2)) +
        4 * RCLike.re (star γ *
          ((∫ ξ, ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ
              ∂(complexSphereMeasure n)) +
            ((‖γ‖ ^ 2 : ℝ) : ℂ) * ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n))) := by
  have _ : IsProbabilityMeasure (complexSphereMeasure n) :=
    isProbabilityMeasure_complexSphereMeasure hn
  intro γ
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcenter : ∀ ξ, centerOp n (rayleighFn n A) ξ = rayleighFn n A ξ + γ := fun ξ ↦ by
    rw [centerOp_apply, integral_rayleighFn_eq_trace_div hn A]
    dsimp [γ]
    ring
  have hpt : (fun ξ ↦ ‖centerOp n (rayleighFn n A) ξ‖ ^ 4) =
      fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ 4 + ‖γ‖ ^ 4) + 4 * ‖γ‖ ^ 2 * ‖rayleighFn n A ξ‖ ^ 2) +
        (2 * RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2) +
          4 * ((‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2) * RCLike.re (star γ * rayleighFn n A ξ))) := by
    ext ξ
    rw [hcenter ξ, norm_add_pow_four_eq]
    ring
  have hf_cont : Continuous (rayleighFn n A) := (rayleighFn n A).continuous
  have hint_c : ∀ {g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ},
      Continuous g → Integrable g (complexSphereMeasure n) := fun hg ↦
    integrable_complexSphereMeasure_of_continuous hg
  have hi1 : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ 4) (complexSphereMeasure n) :=
    hint_c ((continuous_norm.comp hf_cont).pow 4)
  have hi2 : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ ‖γ‖ ^ 4)
      (complexSphereMeasure n) := integrable_const _
  have hi12 : Integrable (fun ξ ↦ ‖rayleighFn n A ξ‖ ^ 4 + ‖γ‖ ^ 4)
      (complexSphereMeasure n) := hi1.add hi2
  have hi3 : Integrable (fun ξ ↦ 4 * ‖γ‖ ^ 2 * ‖rayleighFn n A ξ‖ ^ 2)
      (complexSphereMeasure n) :=
    hint_c (continuous_const.mul ((continuous_norm.comp hf_cont).pow 2))
  have hi123 : Integrable
      (fun ξ ↦ (‖rayleighFn n A ξ‖ ^ 4 + ‖γ‖ ^ 4) + 4 * ‖γ‖ ^ 2 * ‖rayleighFn n A ξ‖ ^ 2)
      (complexSphereMeasure n) := hi12.add hi3
  have hi4 : Integrable (fun ξ ↦ 2 * RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2))
      (complexSphereMeasure n) :=
    hint_c (continuous_const.mul
      (RCLike.continuous_re.comp (continuous_const.mul (hf_cont.pow 2))))
  have hi5 : Integrable
      (fun ξ ↦ 4 * ((‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2) * RCLike.re (star γ * rayleighFn n A ξ)))
      (complexSphereMeasure n) :=
    hint_c (continuous_const.mul
      ((((continuous_norm.comp hf_cont).pow 2).add continuous_const).mul
        (RCLike.continuous_re.comp (continuous_const.mul hf_cont))))
  have hi45 : Integrable
      (fun ξ ↦ 2 * RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2) +
        4 * ((‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2) * RCLike.re (star γ * rayleighFn n A ξ)))
      (complexSphereMeasure n) := hi4.add hi5
  rw [hpt, integral_add hi123 hi45, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_add hi4 hi5]
  have hp4 : ∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n) = phiPrime n 4 A ^ 4 := by
    simpa only [Nat.cast_ofNat] using (phiPrime_pow_nat_eq n (k := 4) (by decide) A).symm
  have hp2 : ∫ ξ, 4 * ‖γ‖ ^ 2 * ‖rayleighFn n A ξ‖ ^ 2 ∂(complexSphereMeasure n) =
      4 * ‖γ‖ ^ 2 * phiPrime n 2 A ^ 2 := by
    rw [integral_const_mul]
    congr 1
    simpa only [Nat.cast_ofNat] using (phiPrime_pow_nat_eq n (k := 2) (by decide) A).symm
  have hconst : ∫ _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖γ‖ ^ 4
      ∂(complexSphereMeasure n) = ‖γ‖ ^ 4 := by simp
  have hquad : ∫ ξ, 2 * RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2)
      ∂(complexSphereMeasure n) =
      (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
        RCLike.re (star γ ^ 2 * ((A ^ 2).trace + (n : ℂ) ^ 2 * γ ^ 2)) := by
    have hsq_int : ∫ ξ, rayleighFn n A ξ ^ 2 ∂(complexSphereMeasure n) =
        ((n : ℂ) * ((n : ℂ) + 1))⁻¹ * ((A ^ 2).trace + (n : ℂ) ^ 2 * γ ^ 2) := by
      have hm2 := integral_rayleighFn_mul_two_nn1 hn A A
      have htr2 : A.trace * A.trace = (n : ℂ) ^ 2 * γ ^ 2 := by
        dsimp [γ]; field_simp [hne]
      simpa only [sq, htr2] using hm2
    have hre_int : (∫ ξ, RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2)
        ∂(complexSphereMeasure n)) =
        RCLike.re (star γ ^ 2 * ∫ ξ, rayleighFn n A ξ ^ 2 ∂(complexSphereMeasure n)) := by
      have hc : Integrable (fun ξ ↦ star γ ^ 2 * rayleighFn n A ξ ^ 2)
          (complexSphereMeasure n) :=
        integrable_complexSphereMeasure_of_continuous (continuous_const.mul (hf_cont.pow 2))
      have hr : (∫ ξ, RCLike.re (star γ ^ 2 * rayleighFn n A ξ ^ 2)
          ∂(complexSphereMeasure n)) =
          RCLike.re (∫ ξ, star γ ^ 2 * rayleighFn n A ξ ^ 2 ∂(complexSphereMeasure n)) :=
        RCLike.reCLM.integral_comp_comm hc
      rw [hr, integral_const_mul]
    rw [integral_const_mul, hre_int, hsq_int]
    have hinv : ((n : ℂ) * ((n : ℂ) + 1))⁻¹ =
        ((((n : ℝ) * ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [← mul_assoc, mul_comm (star γ ^ 2), mul_assoc, hinv]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hcub : ∫ ξ, 4 * ((‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2) *
      RCLike.re (star γ * rayleighFn n A ξ)) ∂(complexSphereMeasure n) =
      4 * RCLike.re (star γ *
        ((∫ ξ, ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ
            ∂(complexSphereMeasure n)) +
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n))) := by
    rw [integral_const_mul]
    congr 1
    have hfun_eq :
        (fun ξ ↦ (‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2) * RCLike.re (star γ * rayleighFn n A ξ)) =
          fun ξ ↦ RCLike.re (star γ *
            (((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ +
              ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ)) := by
      ext ξ
      have heq_c : star γ * (((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ +
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ) =
          ((‖rayleighFn n A ξ‖ ^ 2 + ‖γ‖ ^ 2 : ℝ) : ℂ) * (star γ * rayleighFn n A ξ) := by
        push_cast; ring
      rw [heq_c]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hc1 : Integrable (fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ)
        (complexSphereMeasure n) :=
      integrable_complexSphereMeasure_of_continuous
        ((Complex.continuous_ofReal.comp ((continuous_norm.comp hf_cont).pow 2)).mul hf_cont)
    have hc2 : Integrable (fun ξ ↦ ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ)
        (complexSphereMeasure n) :=
      integrable_complexSphereMeasure_of_continuous (continuous_const.mul hf_cont)
    have hcsum : Integrable (fun ξ ↦ star γ *
        (((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ +
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ)) (complexSphereMeasure n) :=
      (hc1.add hc2).const_mul (star γ)
    rw [hfun_eq]
    have hr : (∫ ξ, RCLike.re (star γ *
        (((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ +
          ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ)) ∂(complexSphereMeasure n)) =
        RCLike.re (∫ ξ, star γ *
          (((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ +
            ((‖γ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ) ∂(complexSphereMeasure n)) :=
      RCLike.reCLM.integral_comp_comm hcsum
    rw [hr, integral_const_mul, integral_add hc1 hc2, integral_const_mul]
  rw [hp4, hconst, hp2, hquad, hcub]
  ring

/-- Second centered fourth-moment identity on `S^{2n-1}` substituting the three-matrix Rayleigh
moment into the cubic term. -/
theorem integral_centerOp_rayleighFn_pow_four_step_two {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let γ : ℂ := -A.trace / (n : ℂ)
    ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) =
      phiPrime n 4 A ^ 4 + ‖γ‖ ^ 4 + 4 * ‖γ‖ ^ 2 * phiPrime n 2 A ^ 2 +
        (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((n : ℝ) ^ 2 * ‖γ‖ ^ 4 + RCLike.re (star γ ^ 2 * (A ^ 2).trace)) -
        4 * ‖γ‖ ^ 4 +
        (4 / (dnConst n : ℝ)) * RCLike.re (star γ *
          (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
            Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace)) := by
  intro γ
  have h1 := integral_centerOp_rayleighFn_pow_four_step_one hn A
  dsimp only at h1
  rw [h1]
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdn_ne : (dnConst n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (dnConst_pos hn).ne'
  have hg4 : star γ ^ 2 * ((n : ℂ) ^ 2 * γ ^ 2) = (((n : ℝ) ^ 2 * ‖γ‖ ^ 4 : ℝ) : ℂ) := by
    have hgg : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]
    calc star γ ^ 2 * ((n : ℂ) ^ 2 * γ ^ 2)
        = (n : ℂ) ^ 2 * (star γ * γ) ^ 2 := by ring
      _ = (((n : ℝ) ^ 2 * ‖γ‖ ^ 4 : ℝ) : ℂ) := by rw [hgg]; push_cast; ring
  have hq : RCLike.re (star γ ^ 2 * ((A ^ 2).trace + (n : ℂ) ^ 2 * γ ^ 2)) =
      (n : ℝ) ^ 2 * ‖γ‖ ^ 4 + RCLike.re (star γ ^ 2 * (A ^ 2).trace) := by
    rw [mul_add, hg4]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]
    ring
  have h3 := integral_rayleighFn_mul_three hn A A Aᴴ
  have h3_lhs : (∫ ξ, ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ
      ∂(complexSphereMeasure n)) =
      (dnConst n : ℂ)⁻¹ *
        (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
          Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace) := by
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((‖rayleighFn n A ξ‖ ^ 2 : ℝ) : ℂ) * rayleighFn n A ξ) =
        fun ξ ↦ rayleighFn n A ξ * rayleighFn n A ξ * rayleighFn n Aᴴ ξ := by
      ext ξ
      rw [rayleighFn_conjTranspose, ← mul_star_self_eq_ofReal_norm_sq]
      ring
    have htr_eq : (A * A * Aᴴ + A * Aᴴ * A).trace + A.trace * (A * Aᴴ).trace +
        A.trace * (A * Aᴴ).trace + Aᴴ.trace * (A * A).trace + A.trace * A.trace * Aᴴ.trace =
        2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
          Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace := by
      have hc1 : (A * Aᴴ * A).trace = (A ^ 2 * Aᴴ).trace := by
        simpa [sq, Matrix.mul_assoc] using Matrix.trace_mul_comm (A * Aᴴ) A
      have hc2 : (A * A * Aᴴ).trace = (A ^ 2 * Aᴴ).trace := by rw [sq]
      have hc3 : (A * Aᴴ).trace = (Aᴴ * A).trace := Matrix.trace_mul_comm A Aᴴ
      have hc4 : A.trace * A.trace * Aᴴ.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace := by
        rw [Matrix.trace_conjTranspose]
        calc A.trace * A.trace * star A.trace
            = (A.trace * star A.trace) * A.trace := by ring
          _ = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace := by rw [mul_star_self_eq_ofReal_norm_sq]
      rw [Matrix.trace_add, hc1, hc2, hc3, hc4, sq A]
      ring
    rw [hfun]
    rw [htr_eq] at h3
    rw [← h3, ← mul_assoc, inv_mul_cancel₀ hdn_ne, one_mul]
  have hmean : star γ * (((‖γ‖ ^ 2 : ℝ) : ℂ) *
      ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n)) = -((‖γ‖ ^ 4 : ℝ) : ℂ) := by
    rw [integral_rayleighFn_eq_trace_div hn A]
    have hmg : A.trace / (n : ℂ) = -γ := by dsimp [γ]; ring
    have hgg : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]
    rw [hmg]
    calc star γ * (((‖γ‖ ^ 2 : ℝ) : ℂ) * -γ)
        = -(((‖γ‖ ^ 2 : ℝ) : ℂ) * (star γ * γ)) := by ring
      _ = -((‖γ‖ ^ 4 : ℝ) : ℂ) := by rw [hgg]; push_cast; ring
  rw [hq, h3_lhs]
  have hsplit : star γ * ((dnConst n : ℂ)⁻¹ *
      (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
        Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace) +
      ((‖γ‖ ^ 2 : ℝ) : ℂ) * ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n)) =
      (((dnConst n : ℝ)⁻¹ : ℝ) : ℂ) * (star γ *
        (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
          Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace)) -
      ((‖γ‖ ^ 4 : ℝ) : ℂ) := by
    rw [mul_add, hmean]
    have hinv : (dnConst n : ℂ)⁻¹ = (((dnConst n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv]; ring
  rw [hsplit]
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Scaled centered fourth Rayleigh moment `n * d_n * ∫ |centerOp n (rayleighFn n A)|^4 dσ`
for `0 < n`. -/
theorem mul_dnConst_integral_centerOp_rayleighFn_pow_four {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let γ : ℂ := -A.trace / (n : ℂ)
    (n : ℝ) * (dnConst n : ℝ) *
        ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) =
      (n : ℝ) * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
        (8 * (n : ℝ) - 4 * (n : ℝ) ^ 2) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
        (4 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * RCLike.re (star γ ^ 2 * (A ^ 2).trace) +
        8 * (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) +
        (-(n : ℝ) ^ 4 + 3 * (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2) * ‖γ‖ ^ 4 := by
  intro γ
  have h2 : ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) =
      phiPrime n 4 A ^ 4 + ‖γ‖ ^ 4 + 4 * ‖γ‖ ^ 2 * phiPrime n 2 A ^ 2 +
        (2 / ((n : ℝ) * ((n : ℝ) + 1))) *
          ((n : ℝ) ^ 2 * ‖γ‖ ^ 4 + RCLike.re (star γ ^ 2 * (A ^ 2).trace)) -
        4 * ‖γ‖ ^ 4 +
        (4 / (dnConst n : ℝ)) * RCLike.re (star γ *
          (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
            Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace)) :=
    integral_centerOp_rayleighFn_pow_four_step_two hn A
  rw [h2, phiPrime_two_sq_eq hn A]
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn1_ne : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hdn_ne : (dnConst n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dnConst_pos hn).ne'
  have hdn_eq : (dnConst n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    rw [dnConst_def]; push_cast; ring
  have hnorm_g : ‖A.trace‖ ^ 2 = (n : ℝ) ^ 2 * ‖γ‖ ^ 2 := by
    have hg_norm : ‖γ‖ = ‖A.trace‖ / (n : ℝ) := by
      dsimp [γ]
      rw [norm_div, norm_neg, Complex.norm_natCast]
    rw [hg_norm]
    field_simp [hnr_ne]
  have hcub_simp : star γ *
      (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
        Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace) =
      2 * (star γ * (A ^ 2 * Aᴴ).trace) - ((n : ℝ) : ℂ) * (star γ ^ 2 * (A ^ 2).trace) -
        ((2 * (n : ℝ) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
          (n : ℝ) ^ 3 * ‖γ‖ ^ 4 : ℝ) : ℂ) := by
    have htrA : A.trace = -(n : ℂ) * γ := by
      dsimp [γ]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
    have htrAh : Aᴴ.trace = -(n : ℂ) * star γ := by
      rw [Matrix.trace_conjTranspose, htrA, star_mul', star_neg, star_natCast, mul_comm]
    have hAhA : (Aᴴ * A).trace = ((Matrix.schattenNorm 2 A ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm Aᴴ A, trace_mul_conjTranspose_eq_ofReal_schattenNorm_sq]
    have hgg : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]
    rw [hAhA, hnorm_g, htrA, htrAh]
    calc star γ * (2 * (A ^ 2 * Aᴴ).trace +
            2 * (-(n : ℂ) * γ) * ((Matrix.schattenNorm 2 A ^ 2 : ℝ) : ℂ) +
            (-(n : ℂ) * star γ) * (A ^ 2).trace +
            (((n : ℝ) ^ 2 * ‖γ‖ ^ 2 : ℝ) : ℂ) * (-(n : ℂ) * γ))
        = 2 * (star γ * (A ^ 2 * Aᴴ).trace) - (n : ℂ) * (star γ ^ 2 * (A ^ 2).trace) -
            2 * (n : ℂ) * (star γ * γ) * ((Matrix.schattenNorm 2 A ^ 2 : ℝ) : ℂ) -
            (n : ℂ) * (((n : ℝ) ^ 2 * ‖γ‖ ^ 2 : ℝ) : ℂ) * (star γ * γ) := by ring
      _ = 2 * (star γ * (A ^ 2 * Aᴴ).trace) - ((n : ℝ) : ℂ) * (star γ ^ 2 * (A ^ 2).trace) -
            ((2 * (n : ℝ) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
              (n : ℝ) ^ 3 * ‖γ‖ ^ 4 : ℝ) : ℂ) := by
          rw [hgg]; push_cast; ring
  have hre_cub : RCLike.re (star γ *
      (2 * (A ^ 2 * Aᴴ).trace + 2 * A.trace * (Aᴴ * A).trace +
        Aᴴ.trace * (A ^ 2).trace + ((‖A.trace‖ ^ 2 : ℝ) : ℂ) * A.trace)) =
      2 * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) -
        (n : ℝ) * RCLike.re (star γ ^ 2 * (A ^ 2).trace) -
        (2 * (n : ℝ) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 + (n : ℝ) ^ 3 * ‖γ‖ ^ 4) := by
    rw [hcub_simp]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_cub, hnorm_g]
  rw [hdn_eq] at hdn_ne ⊢
  field_simp [hnr_ne, hnn1_ne, hdn_ne]
  ring

/-- **Closed-form fourth power of `N_Ψ(A)`.** For `0 < n` and any `A : Matrix (Fin n) (Fin n) ℂ`,
`N_Ψ(A)^4` simplifies to seven Schatten-norm and trace invariants with the mixed cubic trace
term `tr(A) tr(A (Aᴴ)^2)` eliminated. -/
theorem psiNorm_pow_four_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n A ^ 4 =
      4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        2 * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        (8 / (n : ℝ)) * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 6) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4 := by
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp4 : lpSphereNorm n 4 (centerOp n (rayleighFn n A)) ^ 4 =
      ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) := by
    simpa only [Nat.cast_ofNat] using
      lpSphereNorm_pow_nat_eq n (k := 4) (by decide) (centerOp n (rayleighFn n A))
  rw [psiNorm_pow_four, hp4]
  set γ : ℂ := -A.trace / (n : ℂ)
  have hcenter : (n : ℝ) * (dnConst n : ℝ) *
      ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) =
      (n : ℝ) * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
        (8 * (n : ℝ) - 4 * (n : ℝ) ^ 2) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
        (4 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * RCLike.re (star γ ^ 2 * (A ^ 2).trace) +
        8 * (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) +
        (-(n : ℝ) ^ 4 + 3 * (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2) * ‖γ‖ ^ 4 :=
    mul_dnConst_integral_centerOp_rayleighFn_pow_four hn A
  rw [hcenter]
  have hcn : 3 * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
      (n : ℝ) * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 =
      (cnConst n : ℝ) * phiPrime n 4 A ^ 4 := by
    have hc : 3 * (dnConst n : ℝ) + (n : ℝ) * (dnConst n : ℝ) = (cnConst n : ℝ) := by
      rw [cnConst_def, dnConst_def]; push_cast; ring
    rw [← hc]; ring
  have hg_norm : ‖γ‖ = ‖A.trace‖ / (n : ℝ) := by
    dsimp [γ]; rw [norm_div, norm_neg, Complex.norm_natCast]
  have hg_star : star γ = -Aᴴ.trace / (n : ℂ) := by
    rw [show γ = -A.trace / (n : ℂ) from rfl, star_div₀, star_neg, star_natCast,
      Matrix.trace_conjTranspose]
  have hre_sq : RCLike.re (star γ ^ 2 * (A ^ 2).trace) =
      (1 / (n : ℝ) ^ 2) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) := by
    have hprod : star γ ^ 2 * (A ^ 2).trace =
        (((1 / (n : ℝ) ^ 2 : ℝ) : ℂ)) * ((A ^ 2).trace * (Aᴴ.trace) ^ 2) := by
      rw [hg_star]; push_cast; field_simp [hnc_ne]
    rw [hprod]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hre_cancel : 8 * (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) =
      -8 * RCLike.re (A.trace * (A * (Aᴴ) ^ 2).trace) := by
    have hprod : (((n : ℝ) : ℂ)) * (star γ * (A ^ 2 * Aᴴ).trace) =
        -star (A.trace * (A * (Aᴴ) ^ 2).trace) := by
      rw [Complex.ofReal_natCast, hg_star, star_mul', Matrix.trace_conjTranspose,
        ← Matrix.trace_conjTranspose (A * (Aᴴ) ^ 2)]
      simp only [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      field_simp [hnc_ne]
    have hre_n : (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) =
        RCLike.re ((((n : ℝ) : ℂ)) * (star γ * (A ^ 2 * Aᴴ).trace)) := by
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [mul_assoc, hre_n, hprod]
    simp only [RCLike.re_to_complex, Complex.neg_re, Complex.star_def, Complex.conj_re]
    ring
  have hsum_cn :
      3 * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
        ((n : ℝ) * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
          (8 * (n : ℝ) - 4 * (n : ℝ) ^ 2) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
          (4 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * RCLike.re (star γ ^ 2 * (A ^ 2).trace) +
          8 * (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) +
          (-(n : ℝ) ^ 4 + 3 * (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2) * ‖γ‖ ^ 4) =
      (cnConst n : ℝ) * phiPrime n 4 A ^ 4 +
        (8 * (n : ℝ) - 4 * (n : ℝ) ^ 2) * ‖γ‖ ^ 2 * Matrix.schattenNorm 2 A ^ 2 +
        (4 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * RCLike.re (star γ ^ 2 * (A ^ 2).trace) +
        8 * (n : ℝ) * RCLike.re (star γ * (A ^ 2 * Aᴴ).trace) +
        (-(n : ℝ) ^ 4 + 3 * (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2) * ‖γ‖ ^ 4 := by
    rw [← hcn]; ring
  rw [hsum_cn, phiPrime_four_pow_four hn A, hre_sq, hre_cancel, hg_norm]
  field_simp [hnr_ne]
  ring

/-- Explicit closed-form formula for `N_Ψ(A)` when `0 < n`. -/
theorem psiNorm_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n A =
      (4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        2 * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        (8 / (n : ℝ)) * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 6) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4) ^ (1 / 4 : ℝ) := by
  have h := congrArg (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (psiNorm_pow_four_eq hn A)
  rwa [← Real.rpow_natCast (psiNorm n A) 4, ← Real.rpow_mul (psiNorm_nonneg n A),
    show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h

/-! ### Spherical Variance, `N_{Ψ_0}^4`, and Probabilistic Interpolation -/

/-- Scaled squared variance identity
`4 n^2 (n + 1)^2 V(f_A)^2 = 4 ‖A‖_F^4 - (8/n) ‖A‖_F^2 |tr A|^2 + (4/n^2) |tr A|^4` for `0 < n`. -/
theorem four_mul_sq_sphereVariance_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * sphereVariance n A ^ 2 =
      4 * Matrix.schattenNorm 2 A ^ 4 -
        (8 / (n : ℝ)) * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        (4 / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4 := by
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [sphereVariance_eq hn A]
  field_simp [hnr_ne, hnn1_ne]
  ring

/-- **Closed-form fourth power of `N_{Ψ_0}(A)`.** For `0 < n` and any
`A : Matrix (Fin n) (Fin n) ℂ`, adding `4 n^2 (n + 1)^2 V(f_A)^2` to `N_Ψ(A)^4` eliminates the
mixed `‖A‖_F^2 |tr(A)|^2` term. -/
theorem psiZeroNorm_pow_four_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n A ^ 4 =
      4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        6 * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 2) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4 := by
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hvar : 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
      lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4 =
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * sphereVariance n A ^ 2 := by
    rw [sphereVariance_eq_lpSphereNorm_sq]
    ring
  rw [psiZeroNorm_pow_four, hvar, psiNorm_pow_four_eq hn A, four_mul_sq_sphereVariance_eq hn A]
  field_simp [hnr_ne]
  ring

/-- Explicit closed-form formula for `N_{Ψ_0}(A)` when `0 < n`. -/
theorem psiZeroNorm_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n A =
      (4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        6 * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 2) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4) ^ (1 / 4 : ℝ) := by
  have h := congrArg (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (psiZeroNorm_pow_four_eq hn A)
  rwa [← Real.rpow_natCast (psiZeroNorm n A) 4, ← Real.rpow_mul (psiZeroNorm_nonneg n A),
    show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h

/-- **Closed-form fourth power of `N_{Ψ,α}(A)`.** For `0 < n`, `0 ≤ α`, and any
`A : Matrix (Fin n) (Fin n) ℂ`, `psiAlphaNorm n α A ^ 4` interpolates the Schatten-norm and
trace formulas of `N_Ψ` and `N_{Ψ_0}`. -/
theorem psiAlphaNorm_pow_four_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α A ^ 4 =
      4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        (2 + 4 * α) * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        (8 / (n : ℝ)) * (1 - α) * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 6 + 4 * α) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4 := by
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [psiAlphaNorm_pow_four n hα A, psiNorm_pow_four_eq hn A, four_mul_sq_sphereVariance_eq hn A]
  field_simp [hnr_ne]
  ring

/-- **Probabilistic fourth-moment, fourth-central-moment, and variance identity.** For `0 < n`,
`0 ≤ α`, and any `A : Matrix (Fin n) (Fin n) ℂ`, the combination
`3 d_n E(|f_A|^4) + n d_n μ_4(f_A)^4 + 4 α n^2 (n + 1)^2 V(f_A)^2` equals the Schatten-norm and
trace expression `psiAlphaNorm n α A ^ 4`. -/
theorem probabilistic_moment_combination_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    3 * (dnConst n : ℝ) * (∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n)) +
        (n : ℝ) * (dnConst n : ℝ) * sphereFourthCentralMoment n A ^ 4 +
        4 * α * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * sphereVariance n A ^ 2 =
      4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        (2 + 4 * α) * Matrix.schattenNorm 2 A ^ 4 +
        (4 / (n : ℝ)) * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        (8 / (n : ℝ)) * (1 - α) * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        ‖(A ^ 2).trace‖ ^ 2 +
        ((3 * (n : ℝ) - 6 + 4 * α) / (n : ℝ) ^ 2) * ‖A.trace‖ ^ 4 := by
  have hp4 : ∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n) = phiPrime n 4 A ^ 4 := by
    simpa only [Nat.cast_ofNat] using (phiPrime_pow_nat_eq n (k := 4) (by decide) A).symm
  have hlhs :
      3 * (dnConst n : ℝ) * (∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n)) +
          (n : ℝ) * (dnConst n : ℝ) * sphereFourthCentralMoment n A ^ 4 +
          4 * α * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * sphereVariance n A ^ 2 =
        psiAlphaNorm n α A ^ 4 := by
    rw [hp4, sphereFourthCentralMoment_def, psiAlphaNorm_pow_four n hα A, psiNorm_pow_four]
    ring
  rw [hlhs, psiAlphaNorm_pow_four_eq hn hα A]

/-! ### Non-Vacuity Witness on Non-Normal, Non-Commuting `2 × 2` Matrices -/

/-- Intended-domain witness on `Matrix (Fin 2) (Fin 2) ℂ`: the nilpotent shift
`A = Matrix.single 0 1 1` and its adjoint `B = Aᴴ` are non-zero, non-Hermitian, and non-commuting
(`A * B ≠ B * A`), with exact fourth-moment norm values `Φ'_4(A)^4 = 1 / 30`, `N_Ψ(A)^4 = 4`, and
`N_{Ψ_0}(A)^4 = 8`. -/
theorem noncommuting_fin2_intended_domain_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Aᴴ
    A ≠ 0 ∧ ¬ A.IsHermitian ∧ A * B ≠ B * A ∧
      phiPrime 2 4 A ^ 4 = 1 / 30 ∧
      psiNorm 2 A ^ 4 = 4 ∧
      psiZeroNorm 2 A ^ 4 = 8 := by
  intro A B
  have hA_ne : A ≠ 0 := by
    intro h0
    have h01 : A 0 1 = 0 := by rw [h0]; rfl
    simp [A] at h01
  have hA_nherm : ¬ A.IsHermitian := by
    intro hH
    have h01 := congr_fun (congr_fun hH.eq 0) 1
    simp [A] at h01
  have hAB_ne : A * B ≠ B * A := by
    intro hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hA_sq : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have htrA : A.trace = 0 := by
    simp [A, Matrix.trace]
  have htrAh : Aᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, htrA, star_zero]
  have htrA2 : (A ^ 2).trace = 0 := by
    rw [hA_sq, Matrix.trace_zero]
  have hsch2 : Matrix.schattenNorm 2 A = 1 :=
    Matrix.schattenNorm_single_zero_one_fin_two (by norm_num : (0 : ℝ) < 2)
  have hsch4 : Matrix.schattenNorm 4 A = 1 :=
    Matrix.schattenNorm_single_zero_one_fin_two (by norm_num : (0 : ℝ) < 4)
  have hschA2 : Matrix.schattenNorm 2 (A ^ 2) = 0 := by
    rw [hA_sq, Matrix.schattenNorm_zero (by norm_num : (0 : ℝ) < 2)]
  have hphi4 : phiPrime 2 4 A ^ 4 = 1 / 30 := by
    have hp := phiPrime_four_pow_four (by decide : 0 < 2) A
    have hcn2 : (cnConst 2 : ℝ) = 120 := by
      rw [cnConst_def]; norm_num
    rw [hcn2, hschA2, hsch4, hsch2, htrA, htrAh, htrA2] at hp
    simp only [zero_mul, map_zero, norm_zero] at hp
    linarith
  have hpsi : psiNorm 2 A ^ 4 = 4 := by
    rw [psiNorm_pow_four_eq (by decide : 0 < 2) A, hschA2, hsch4, hsch2, htrA, htrAh, htrA2,
      norm_zero]
    norm_num
  have hpsi0 : psiZeroNorm 2 A ^ 4 = 8 := by
    rw [psiZeroNorm_pow_four_eq (by decide : 0 < 2) A, hschA2, hsch4, hsch2, htrA, htrAh, htrA2,
      norm_zero]
    norm_num
  exact ⟨hA_ne, hA_nherm, hAB_ne, hphi4, hpsi, hpsi0⟩

end Papers.arxiv_2106_03810

end
