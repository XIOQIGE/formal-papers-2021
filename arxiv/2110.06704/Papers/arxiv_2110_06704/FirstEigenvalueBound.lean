module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.KohnSpectrum
public import Papers.arxiv_2110_06704.ZeroModeBound

/-!
# Sharp Upper Bound for the First Positive Eigenvalue of the Kohn Laplacian

Formalizes Theorem 1.2 (`thm:1`, `e:13`), the Section 4 circular model spectrum (`λ₁(□_b) = c/2`),
and the Webster scalar curvature average formulation (`main.tex:145–180, 336, 404–509`) of
Dall'Ara and Son (*An upper bound for the first positive eigenvalue of the Kohn Laplacian on
Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`), proved under standard Lean axioms.

## Main declarations

* `firstPosEigenvalue_circle_eq`: on a circular generating curve of constant curvature `κ ≡ c > 0`,
  `λ₁(B_{m,l}) ≥ c / 2` for every `(m, l) ∈ ℤ²` and `firstPosEigenvalue γ = c / 2`.
* `firstPosEigenvalue_le`: Theorem 1.2 inequality (`e:13`),
  `λ₁(□_b) ≤ (1 / (4π)) ∫₀^ℓ κ(s)² ds`.
* `firstPosEigenvalue_eq_iff_isCircle`, `firstPosEigenvalue_eq_iff_kappa_const`,
  `firstPosEigenvalue_eq_iff_circle_radius`, `firstPosEigenvalue_eq_iff_log_equation`:
  equality characterization (`thm:1`, `main.tex:151–153, 336`): equality holds iff `γ` is a
  circle, iff `κ(s) = 2 λ₁(□_b)` for all `s`, iff `γ` traces a circle of radius `1 / (2 λ₁(□_b))`,
  iff `reinhardtHypersurface γ` satisfies the repaired logarithmic circle equation
  `(log(a ‖p.1‖))² + (log(b ‖p.2‖))² = ℓ² / (4π²)` for some `a, b > 0`.
* `firstPosEigenvalue_le_webster_average`: equivalence (`main.tex:163–174`) showing
  `λ₁(□_b) ≤ Vol(M)⁻¹ ∫_M R θ ∧ dθ`.
* `circle_firstPosEigenvalue_witness`: non-vacuity and non-degeneracy benchmark on intended-domain
  circular Reinhardt hypersurfaces attaining equality in Theorem 1.2.

## Source correspondence

`main.tex`, Sections 1, 3, and 4 (`main.tex:145–179, 327–336,
406–509`).

## Formalization Notes

The circle hypersurface display in `main.tex:152` repeats `|z|` in `(log b|z|)²`
in place of `(log b|w|)²`; `firstPosEigenvalue_eq_iff_log_equation` formalizes the repaired
equation on `reinhardtHypersurface γ` (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Manifold Real

namespace Papers.arxiv_2110_06704

/-! ### Part 1: Spectrum of `□_b` on circular Reinhardt hypersurfaces (Section 4) -/

/-- On a generating curve of constant curvature `κ ≡ c > 0`, every Fourier mode satisfies
`c / 2 ≤ λ₁(B_{m,l})`. -/
theorem circle_modeSchrodingerEigval_one_ge {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) (m l : ℤ) :
    c / 2 ≤ modeSchrodingerEigval γ m l 1 :=
  circle_modeSchrodinger_eigenvalue_ge_smooth hκ m l
    (modeSchrodingerEigfun_ne_zero γ m l 1) (modeSchrodingerEigval_pos γ m l 0)
    (modeSchrodingerEigfun_modeSchrodinger_smul γ m l 1)

/-- On a circular generating curve of constant curvature `κ ≡ c > 0`, the first positive
eigenvalue of `□_b` is exactly `c / 2`, and equality holds in the curvature upper bound. -/
theorem firstPosEigenvalue_circle_eq {γ : GeneratingCurve} {c : ℝ} (hκ : ∀ s, γ.kappa s = c) :
    firstPosEigenvalue γ = c / 2 ∧
      firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
  have hge : c / 2 ≤ firstPosEigenvalue γ :=
    (le_firstPosEigenvalue_iff_forall_mode_le γ (c / 2)).mpr
      (circle_modeSchrodingerEigval_one_ge hκ)
  have h00 := modeSchrodingerEigval_zero_zero_one_of_kappa_eq hκ
  have hle : firstPosEigenvalue γ ≤ c / 2 :=
    (firstPosEigenvalue_le_mode γ 0 0).trans_eq h00.1
  have heq : firstPosEigenvalue γ = c / 2 := le_antisymm hle hge
  exact ⟨heq, heq.trans (h00.1.symm.trans h00.2)⟩

/-! ### Part 2: Main theorem (`thm:1`, `e:13`) and Webster scalar curvature average -/

/-- Theorem 1.2 (`e:13`): on every closed strictly pseudoconvex Reinhardt real hypersurface `M`,
`λ₁(□_b) ≤ (1 / (4π)) ∫₀^ℓ κ(s)² ds`. -/
theorem firstPosEigenvalue_le (γ : GeneratingCurve) :
    firstPosEigenvalue γ ≤ (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 :=
  (firstPosEigenvalue_le_mode γ 0 0).trans (modeSchrodingerEigval_zero_zero_one_le γ)

private lemma firstPosEigenvalue_eq_implies_zero_mode_eq (γ : GeneratingCurve)
    (heq : firstPosEigenvalue γ =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) :
    modeSchrodingerEigval γ 0 0 1 =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 :=
  le_antisymm (modeSchrodingerEigval_zero_zero_one_le γ)
    (heq.symm.le.trans (firstPosEigenvalue_le_mode γ 0 0))

/-- Equality characterization of Theorem 1.2 (`thm:1`): equality holds in `firstPosEigenvalue_le`
if and only if `γ.IsCircle`. -/
theorem firstPosEigenvalue_eq_iff_isCircle (γ : GeneratingCurve) :
    firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      γ.IsCircle := by
  constructor
  · intro heq
    exact (modeSchrodingerEigval_zero_zero_one_eq_iff_isCircle γ).mp
      (firstPosEigenvalue_eq_implies_zero_mode_eq γ heq)
  · rintro ⟨c, hκ⟩
    exact (firstPosEigenvalue_circle_eq hκ).2

/-- Equality holds in Theorem 1.2 if and only if `κ(s) = 2 λ₁(□_b)` identically. -/
theorem firstPosEigenvalue_eq_iff_kappa_const (γ : GeneratingCurve) :
    firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      ∀ s : ℝ, γ.kappa s = 2 * firstPosEigenvalue γ := by
  constructor
  · intro heq s
    obtain ⟨c, hκ⟩ := (firstPosEigenvalue_eq_iff_isCircle γ).mp heq
    rw [hκ s, (firstPosEigenvalue_circle_eq hκ).1]; ring
  · intro hκ
    exact (firstPosEigenvalue_circle_eq hκ).2

/-- Equality holds in Theorem 1.2 if and only if `γ` traces a circle in `ℝ²` of radius
`1 / (2 λ₁(□_b))` (`main.tex:336`). -/
theorem firstPosEigenvalue_eq_iff_circle_radius (γ : GeneratingCurve) :
    firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      ∃ x₀ y₀ : ℝ, ∀ s : ℝ, (γ.xi s - x₀) ^ 2 + (γ.eta s - y₀) ^ 2 =
        (1 / (2 * firstPosEigenvalue γ)) ^ 2 := by
  constructor
  · intro heq
    have h00 := firstPosEigenvalue_eq_implies_zero_mode_eq γ heq
    have hlam_eq : firstPosEigenvalue γ = modeSchrodingerEigval γ 0 0 1 := by
      rw [heq, ← h00]
    rw [hlam_eq]
    exact (modeSchrodingerEigval_zero_zero_one_eq_iff_circle_radius γ).mp h00
  · rintro ⟨x₀, y₀, hrad⟩
    refine (firstPosEigenvalue_eq_iff_isCircle γ).mpr
      ((GeneratingCurve.isCircle_iff_exists_circle_params γ).mpr ?_)
    exact ⟨x₀, y₀, 1 / (2 * firstPosEigenvalue γ),
      div_pos one_pos (mul_pos two_pos (firstPosEigenvalue_pos γ)), hrad⟩

/-- Equality holds in Theorem 1.2 if and only if `reinhardtHypersurface γ` is defined by the
repaired logarithmic circle equation `(log(a ‖p.1‖))² + (log(b ‖p.2‖))² = ℓ² / (4π²)`
(`thm:1`, `main.tex:151–153`). -/
theorem firstPosEigenvalue_eq_iff_log_equation (γ : GeneratingCurve) :
    firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        reinhardtHypersurface γ = {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
          (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.2‖)) ^ 2 =
            γ.ell ^ 2 / (4 * Real.pi ^ 2)} :=
  (firstPosEigenvalue_eq_iff_isCircle γ).trans (reinhardtHypersurface_circle_iff γ)

/-- Equivalence with the average Webster scalar curvature (`main.tex:163–174`):
`Vol(M)⁻¹ ∫_M R θ ∧ dθ = (1 / (4π)) ∫₀^ℓ κ(s)² ds`, hence `λ₁(□_b)` is at most the average
value of `R` on `M`. -/
theorem firstPosEigenvalue_le_webster_average (γ : GeneratingCurve) :
    (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, websterScalarCurvature γ s * γ.kappa s) /
        (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, γ.kappa s) =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ∧
      firstPosEigenvalue γ ≤
        (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, websterScalarCurvature γ s * γ.kappa s) /
          (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, γ.kappa s) := by
  have heq : (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, websterScalarCurvature γ s * γ.kappa s) /
      (4 * Real.pi ^ 2 * ∫ s in (0 : ℝ)..γ.ell, γ.kappa s) =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
    rw [integral_websterScalarCurvature, volume_reinhardtHypersurface]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨heq, heq ▸ firstPosEigenvalue_le γ⟩

/-! ### Part 3: Non-vacuity and intended-domain benchmarks -/

/-- Concrete intended-domain witness: for every `c > 0`, `circleGeneratingCurve c hc` yields a
compact, connected, smooth embedded Reinhardt hypersurface `M ⊂ ℂ²` with closed generating curve,
free `𝕋²`-action, `0` isolated in `spectrum ℂ (□_b)`, and equality `λ₁(□_b) = c / 2` attaining
Theorem 1.2. -/
theorem circle_firstPosEigenvalue_witness (c : ℝ) (hc : 0 < c) :
    let γ := GeneratingCurve.circleGeneratingCurve c hc
    HasClosedGeneratingCurve (reinhardtHypersurface γ) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℂ × ℂ) (↑(⊤ : ℕ∞)) 3 (reinhardtHypersurface γ) ∧
      0 < firstPosEigenvalue γ ∧
      firstPosEigenvalue γ = c / 2 ∧
      firstPosEigenvalue γ = (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
  let γ := GeneratingCurve.circleGeneratingCurve c hc
  have hκ : ∀ s, γ.kappa s = c := fun _ ↦ rfl
  exact ⟨hasClosedGeneratingCurve_reinhardtHypersurface γ,
    isEmbeddedSubmanifold_reinhardtHypersurface γ,
    firstPosEigenvalue_pos γ,
    (firstPosEigenvalue_circle_eq hκ).1,
    (firstPosEigenvalue_circle_eq hκ).2⟩

end Papers.arxiv_2110_06704

end
