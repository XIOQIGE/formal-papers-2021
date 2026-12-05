module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.AreaPullback
public import Papers.arxiv_2102_13126.EnergySymmetry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Skyrmion Charge Quantization, Regional Conservation, and Nested $n\pi$ Anatomy

Formalization of Section 3 (*"Skyrmion Charge"*, `main.tex:245-263`, ``,
``, ``) of Yichen Hu and Thomas Machon, *"Stability of
highly-twisted Skyrmions from contact topology"* (`arXiv:2102.13126v1`), under standard Lean
axioms (smooth compactly supported $n\pi$-Skyrmion and $2\pi$-Skyrmionium witness constructions
continue in `Papers.arxiv_2102_13126.SkyrmionWitnesses`):

1. **Skyrmion charge density, functional, and `\eqref{eq:dens}` factor-of-2 analysis**:
   `skyrmionChargeDensity`, `skyrmionCharge`, `skyrmionChargeDensity_eq_smoothForm_mpullback`,
   `leviCivitaDoubleSumChargeDensity`, `leviCivitaDoubleSumChargeDensity_eq_two_mul`, and the
   counterexample on `isolatedPiSkyrmion`.
2. **Regional Skyrmion charge conservation under chirality-preserving deformations**:
   `skyrmionCharge_image_of_det_pos`,
   `skyrmionCharge_transported_closedBall_eq_of_equatorial_or_polar`, and
   `skyrmionCharge_transported_annulus_eq_of_equatorial_or_polar`.
3. **Nested $n\pi$-twisted Skyrmion regional & total charge formulas and helicity-sign
   independence**: `skyrmionCharge_outerBand`, `skyrmionCharge_innerBand`,
   `skyrmionCharge_centralDisc`, `skyrmionCharge_nested_closedBall` (`_of_odd`, `_of_even`),
   `skyrmionCharge_neg_xy`, `equatorialWindingNumber_radial_circle`,
   `exists_root_radii_of_alternating`, `nested_charges_of_radial_eq_winding`,
   `stereographicBlochField_nested_charges`, and
   `exists_isolatedPiSkyrmion_opposite_helicity_same_charge`.

## Main declarations

- `Papers.arxiv_2102_13126.skyrmionChargeDensity`,
  `Papers.arxiv_2102_13126.skyrmionCharge`,
  `Papers.arxiv_2102_13126.skyrmionChargeDensity_eq_smoothForm_mpullback`,
  `Papers.arxiv_2102_13126.leviCivitaDoubleSumChargeDensity`,
  `Papers.arxiv_2102_13126.leviCivitaDoubleSumChargeDensity_eq_two_mul`,
  `Papers.arxiv_2102_13126.leviCivitaDoubleSumCharge_isolatedPiSkyrmion_closedBall_one`.
- `Papers.arxiv_2102_13126.skyrmionCharge_image_of_det_pos`,
  `Papers.arxiv_2102_13126.skyrmionCharge_transported_closedBall_eq_of_equatorial_or_polar`,
  `Papers.arxiv_2102_13126.skyrmionCharge_transported_annulus_eq_of_equatorial_or_polar`.
- `Papers.arxiv_2102_13126.equatorialWindingNumber`,
  `Papers.arxiv_2102_13126.skyrmionCharge_outerBand`,
  `Papers.arxiv_2102_13126.skyrmionCharge_innerBand`,
  `Papers.arxiv_2102_13126.skyrmionCharge_centralDisc`,
  `Papers.arxiv_2102_13126.skyrmionCharge_nested_closedBall`,
  `Papers.arxiv_2102_13126.skyrmionCharge_nested_closedBall_of_odd`,
  `Papers.arxiv_2102_13126.skyrmionCharge_nested_closedBall_of_even`,
  `Papers.arxiv_2102_13126.skyrmionCharge_neg_xy`,
  `Papers.arxiv_2102_13126.equatorialWindingNumber_radial_circle`,
  `Papers.arxiv_2102_13126.exists_root_radii_of_alternating`,
  `Papers.arxiv_2102_13126.nested_charges_of_radial_eq_winding`,
  `Papers.arxiv_2102_13126.stereographicBlochField_nested_charges`,
  `Papers.arxiv_2102_13126.exists_isolatedPiSkyrmion_opposite_helicity_same_charge`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:247-250`, ``: `skyrmionChargeDensity`, `skyrmionCharge`,
  `skyrmionChargeDensity_eq_smoothForm_mpullback`, `leviCivitaDoubleSumChargeDensity`,
  `leviCivitaDoubleSumChargeDensity_eq_two_mul`.
- `main.tex:247-251`, ``: `skyrmionCharge_image_of_det_pos`,
  `skyrmionCharge_transported_closedBall_eq_of_equatorial_or_polar`,
  `skyrmionCharge_transported_annulus_eq_of_equatorial_or_polar`.
- `main.tex:245, 253`, ``: `skyrmionCharge_outerBand`,
  `skyrmionCharge_innerBand`, `skyrmionCharge_centralDisc`, `skyrmionCharge_nested_closedBall`,
  `skyrmionCharge_neg_xy`, `exists_isolatedPiSkyrmion_opposite_helicity_same_charge`.

## Formalization notes

1. In `main.tex:249` (`\eqref{eq:dens}`), writing the pullback of the normalized spherical area
   2-form $\omega$ as $\frac{1}{4\pi}\epsilon_{abc} v^a \epsilon^{ij}\partial_i v^b \partial_j v^c$
   without the $\frac{1}{2!}$ antisymmetrization factor over $(i, j)$ equals
   `2 * skyrmionChargeDensity v p` (`leviCivitaDoubleSumChargeDensity_eq_two_mul`), yielding
   charge `-2` instead of `-1` on `isolatedPiSkyrmion`.
2. In `main.tex:253`, the regional charges of an $n\pi$-twisted Skyrmion are stated as
   $\sigma\tau/2$, $0$, and $\sigma\tau(-1)^{n-1}/2$, where $\tau \in \{-1, 1\}$ is the sign of
   the Bloch twisting energy density. Under the standard orientation of $\mathbb{R}^2$ and $S^2$,
   the exact regional charges are `-(σ * w) / 2`, `0`, and `-(σ * w * (-1)^(n - 1)) / 2`, where
   $w \in \mathbb{Z}$ is the equatorial azimuthal winding number (`w = 1` for standard radial
   vortices), independent of the Bloch helicity sign $\tau \in \{-1, 1\}$
   (`skyrmionCharge_neg_xy`, `exists_isolatedPiSkyrmion_opposite_helicity_same_charge`). See
   `Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open MeasureTheory Metric Set TopologicalSpace WithLp PaperLib
open scoped ContDiff Manifold RealInnerProductSpace Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Skyrmion charge density, functional, and `\eqref{eq:dens}` factor-of-2 analysis -/

/-- The pointwise Skyrmion topological charge density
$\frac{1}{4\pi}\,\mathbf{v}(p) \cdot (\partial_0 \mathbf{v}(p) \times \partial_1 \mathbf{v}(p))$
of a planar spin field `v`. -/
def skyrmionChargeDensity (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * Real.pi)) * EuclideanSpace.sphereAreaPullback v p

/-- Definitional unfolding of `skyrmionChargeDensity`. -/
theorem skyrmionChargeDensity_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    skyrmionChargeDensity v = fun p ↦
      (1 / (4 * Real.pi)) * EuclideanSpace.sphereAreaPullback v p := by rfl

@[simp]
theorem skyrmionChargeDensity_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    skyrmionChargeDensity v p =
      (1 / (4 * Real.pi)) * EuclideanSpace.sphereAreaPullback v p := by rfl

/-- The integrated Skyrmion topological charge
$Q_R = \frac{1}{4\pi}\int_R \mathbf{v}^\ast \omega$ over a planar region `R`. -/
def skyrmionCharge (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in R, skyrmionChargeDensity v p

/-- Definitional unfolding of `skyrmionCharge`. -/
theorem skyrmionCharge_def (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    skyrmionCharge R v = ∫ p in R, skyrmionChargeDensity v p := by rfl

/-- `skyrmionCharge R v` equals the spherical area pullback integral divided by $4\pi$. -/
theorem skyrmionCharge_eq_div_four_pi (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    skyrmionCharge R v = (∫ p in R, EuclideanSpace.sphereAreaPullback v p) / (4 * Real.pi) := by
  rw [skyrmionCharge_def]; simp only [skyrmionChargeDensity_apply, integral_const_mul]; ring

/-- Bridge identifying `skyrmionChargeDensity` for a smooth $S^2$-valued map with the pullback of
the canonical spherical area form `Orientation.sphereVolumeForm`. -/
theorem skyrmionChargeDensity_eq_smoothForm_mpullback
    {v : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ v)
    (p : EuclideanSpace ℝ (Fin 2)) :
    skyrmionChargeDensity (fun q ↦ (v q : EuclideanSpace ℝ (Fin 3))) p =
      (1 / (4 * Real.pi)) *
        (TauCeti.SmoothForm.mpullback v hv
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm).1 p
          ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  rw [skyrmionChargeDensity_apply, Orientation.smoothForm_mpullback_sphereVolumeForm_apply hv p]

/-- The 3D Levi-Civita alternating symbol $\epsilon_{abc} \in \{-1, 0, 1\}$ for
`a, b, c : Fin 3`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  ((b.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ)) / 2

/-- Definitional unfolding of `leviCivita3`. -/
theorem leviCivita3_def (a b c : Fin 3) :
    leviCivita3 a b c =
      ((b.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ)) /
        2 := by rfl

/-- The 2D Levi-Civita alternating symbol $\epsilon^{ij} \in \{-1, 0, 1\}$ for `i, j : Fin 2`. -/
def leviCivita2 (i j : Fin 2) : ℝ :=
  (j.val : ℝ) - (i.val : ℝ)

/-- Definitional unfolding of `leviCivita2`. -/
theorem leviCivita2_def (i j : Fin 2) :
    leviCivita2 i j = (j.val : ℝ) - (i.val : ℝ) := by rfl

/-- The unnormalized Levi-Civita contracted double-sum density
$\frac{1}{4\pi}\sum_{a,b,c}\sum_{i,j}\epsilon_{abc} v^a \epsilon^{ij}\partial_i v^b \partial_j v^c$
written in `main.tex:249` (`\eqref{eq:dens}`). -/
def leviCivitaDoubleSumChargeDensity
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2,
      leviCivita3 a b c * v p a * leviCivita2 i j *
        EuclideanSpace.partialDeriv2 v i p b * EuclideanSpace.partialDeriv2 v j p c

/-- Definitional unfolding of `leviCivitaDoubleSumChargeDensity`. -/
theorem leviCivitaDoubleSumChargeDensity_def
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDoubleSumChargeDensity v p =
      (1 / (4 * Real.pi)) *
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2,
          leviCivita3 a b c * v p a * leviCivita2 i j *
            EuclideanSpace.partialDeriv2 v i p b * EuclideanSpace.partialDeriv2 v j p c := by rfl

/-- Integrated unnormalized Levi-Civita double-sum charge over a planar region `R`. -/
def leviCivitaDoubleSumCharge (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in R, leviCivitaDoubleSumChargeDensity v p

/-- Definitional unfolding of `leviCivitaDoubleSumCharge`. -/
theorem leviCivitaDoubleSumCharge_def (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    leviCivitaDoubleSumCharge R v = ∫ p in R, leviCivitaDoubleSumChargeDensity v p := by rfl

/-- **Exact factor-of-2 discrepancy in `\eqref{eq:dens}` (`main.tex:249`)**: contracting both
$\epsilon_{abc}$ and $\epsilon^{ij}$ without the $\frac{1}{2!}$ antisymmetrization factor yields
`2 * skyrmionChargeDensity v p` everywhere. -/
theorem leviCivitaDoubleSumChargeDensity_eq_two_mul
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDoubleSumChargeDensity v p = 2 * skyrmionChargeDensity v p := by
  rw [leviCivitaDoubleSumChargeDensity_def, skyrmionChargeDensity_apply,
    EuclideanSpace.sphereAreaPullback_eq_det, Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, leviCivita3_def, leviCivita2_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    EuclideanSpace.partialDeriv2_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Integrated factor-of-2 discrepancy between `leviCivitaDoubleSumCharge` and
`skyrmionCharge`. -/
theorem leviCivitaDoubleSumCharge_eq_two_mul (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    leviCivitaDoubleSumCharge R v = 2 * skyrmionCharge R v := by
  rw [leviCivitaDoubleSumCharge_def, skyrmionCharge_def, ← integral_const_mul]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun p ↦ leviCivitaDoubleSumChargeDensity_eq_two_mul v p)

/-! ### 2. Regional Skyrmion charge conservation under chirality-preserving deformations -/

/-- **Orientation-preserving diffeomorphism invariance of `skyrmionCharge`**: if `φ` is injective
and differentiable with nonnegative Jacobian determinant on a measurable planar region `s`, then
`skyrmionCharge (φ '' s) v = skyrmionCharge s (v ∘ φ)`. -/
theorem skyrmionCharge_image_of_det_pos
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ q ∈ s, DifferentiableAt ℝ φ q)
    (hv : ∀ q ∈ s, DifferentiableAt ℝ v (φ q))
    (hdet : ∀ q ∈ s, 0 ≤ LinearMap.det (fderiv ℝ φ q).toLinearMap) :
    skyrmionCharge (φ '' s) v = skyrmionCharge s (v ∘ φ) := by
  rw [skyrmionCharge_eq_div_four_pi, skyrmionCharge_eq_div_four_pi,
    EuclideanSpace.integral_sphereAreaPullback_image_of_det_pos hs hinj hφ hv hdet]

private def isotopyPullback
    (Φ : ℝ → Euc2 ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ Euc2)
    (v : ℝ → Euc2 → Euc3) (t : ℝ) (q : ℝ × Euc2) : Euc3 :=
  v (q.1 * t) (Φ (q.1 * t) q.2)

private lemma isotopyPullback_contDiff
    {Φ : ℝ → Euc2 ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ Euc2}
    (hΦ_smooth : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ Φ q.1 q.2))
    {v : ℝ → Euc2 → Euc3} (hv_smooth : ContDiff ℝ ∞ (Function.uncurry v)) (t : ℝ) :
    ContDiff ℝ ∞ (isotopyPullback Φ v t) := by
  have hmul : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ q.1 * t) := contDiff_fst.mul contDiff_const
  exact hv_smooth.comp (hmul.prodMk (hΦ_smooth.comp (hmul.prodMk contDiff_snd)))

private lemma isotopyPullback_bdry
    {Φ : ℝ → Euc2 ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ Euc2}
    {v : ℝ → Euc2 → Euc3} {p₀ : Euc2} {r t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hb : (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ τ '' Metric.sphere p₀ r, v τ q 2 = 0) ∨
      (∃ u₀ : Euc3, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ τ '' Metric.sphere p₀ r, v τ q = u₀)) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r,
      isotopyPullback Φ v t (s, p) = isotopyPullback Φ v t (0, p)) ∨
    (∃ c : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Metric.sphere p₀ r,
      isotopyPullback Φ v t (s, p) 2 = c) := by
  have hst {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  rcases hb with heq | ⟨u₀, hpol⟩
  · exact Or.inr ⟨0, fun s hs p hp ↦ heq (s * t) (hst hs) (Φ (s * t) p) ⟨p, hp, rfl⟩⟩
  · refine Or.inl fun s hs p hp ↦ ?_
    have h1 := hpol (s * t) (hst hs) (Φ (s * t) p) ⟨p, hp, rfl⟩
    have h0 := hpol 0 ⟨le_rfl, zero_le_one⟩ (Φ 0 p) ⟨p, hp, rfl⟩
    simpa [isotopyPullback] using h1.trans h0.symm

private lemma det_fderiv_isotopy_pos
    (Φ : ℝ → Euc2 ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ Euc2)
    (hΦ_smooth : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ Φ q.1 q.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl 𝓘(ℝ, Euc2) Euc2 ∞)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : Euc2) :
    0 < LinearMap.det (fderiv ℝ (Φ t) q).toLinearMap := by
  let g : ℝ → ℝ := fun s ↦ LinearMap.det (fderiv ℝ (Φ s) q).toLinearMap
  have hΦ_diff (s : ℝ) : Differentiable ℝ (Φ s) :=
    (hΦ_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hΦ_symm_diff (s : ℝ) : Differentiable ℝ (Φ s).symm :=
    (contMDiff_iff_contDiff.mp (Φ s).symm.contMDiff).differentiable (by simp)
  have hg_cont : Continuous g := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × Euc2 ↦ Φ p.1 p.2) := hΦ_smooth.of_le (by simp)
    have h2 : Continuous (fun s : ℝ ↦ fderiv ℝ (fun p : ℝ × Euc2 ↦ Φ p.1 p.2) (s, q)) :=
      (h1.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const)
    have hfd : Continuous (fun s : ℝ ↦ fderiv ℝ (Φ s) q) := by
      have heq : (fun s : ℝ ↦ fderiv ℝ (Φ s) q) = fun s : ℝ ↦
          (fderiv ℝ (fun p : ℝ × Euc2 ↦ Φ p.1 p.2) (s, q)).comp
            (ContinuousLinearMap.inr ℝ ℝ Euc2) := funext fun s ↦
        ((h1.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp q
          (hasFDerivAt_prodMk_right s q)).fderiv
      rw [heq]
      exact ((ContinuousLinearMap.compL ℝ Euc2 (ℝ × Euc2) Euc2).flip
        (ContinuousLinearMap.inr ℝ ℝ Euc2)).continuous.comp h2
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hdet_eq : g = fun s ↦
        (fderiv ℝ (Φ s) q (b 0)) 0 * (fderiv ℝ (Φ s) q (b 1)) 1 -
          (fderiv ℝ (Φ s) q (b 0)) 1 * (fderiv ℝ (Φ s) q (b 1)) 0 := funext fun s ↦ by
      change LinearMap.det (fderiv ℝ (Φ s) q).toLinearMap = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]; simp [LinearMap.toMatrix_apply, b]; ring
    rw [hdet_eq]
    have hc (i j : Fin 2) : Continuous (fun s : ℝ ↦ (fderiv ℝ (Φ s) q (b i)) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp
        ((ContinuousLinearMap.apply ℝ Euc2 (b i)).continuous.comp hfd)
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hg0 : g 0 = 1 := by
    have hid : (Φ 0 : Euc2 → Euc2) = id := funext fun x ↦ by rw [hΦ0]; rfl
    simp [g, hid]
  have hg_ne (s : ℝ) : g s ≠ 0 := by
    have hid : ((Φ s).symm ∘ Φ s : Euc2 → Euc2) = id := funext fun x ↦ (Φ s).symm_apply_apply x
    have hcomp := (((hΦ_symm_diff s) (Φ s q)).hasFDerivAt.comp q
      ((hΦ_diff s) q).hasFDerivAt).fderiv
    rw [hid, fderiv_id] at hcomp
    have hcomp' : (fderiv ℝ (Φ s).symm (Φ s q)).toLinearMap ∘ₗ
        (fderiv ℝ (Φ s) q).toLinearMap = LinearMap.id := by
      ext x i; exact congrArg (·.ofLp i) (DFunLike.congr_fun hcomp x).symm
    have hmul : LinearMap.det (fderiv ℝ (Φ s).symm (Φ s q)).toLinearMap *
        LinearMap.det (fderiv ℝ (Φ s) q).toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp', LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  by_contra hle; push Not at hle
  obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' ht.1 hg_cont.continuousOn ⟨hle, hg0 ▸ zero_le_one⟩
  exact hg_ne s hs0

private lemma skyrmionCharge_isotopy_step
    (Φ : ℝ → Euc2 ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ Euc2)
    (hΦ_smooth : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ Φ q.1 q.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl 𝓘(ℝ, Euc2) Euc2 ∞)
    (v : ℝ → Euc2 → Euc3) (hv_smooth : ContDiff ℝ ∞ (Function.uncurry v))
    {R₀ : Set Euc2} (hR : MeasurableSet R₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hhom :
      (∫ q in R₀, EuclideanSpace.sphereAreaPullback (fun p ↦ isotopyPullback Φ v t (1, p)) q) =
      ∫ q in R₀, EuclideanSpace.sphereAreaPullback (fun p ↦ isotopyPullback Φ v t (0, p)) q) :
    skyrmionCharge (Φ t '' R₀) (v t) = skyrmionCharge R₀ (v 0) := by
  have hΦ_diff : Differentiable ℝ (Φ t) :=
    (hΦ_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hv_diff : Differentiable ℝ (v t) :=
    (hv_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have himg : skyrmionCharge (Φ t '' R₀) (v t) = skyrmionCharge R₀ (v t ∘ Φ t) :=
    skyrmionCharge_image_of_det_pos hR (Φ t).injective.injOn
      (fun q _ ↦ hΦ_diff q) (fun q _ ↦ hv_diff (Φ t q))
      (fun q _ ↦ (det_fderiv_isotopy_pos Φ hΦ_smooth hΦ0 ht q).le)
  have hV1 : (fun q ↦ isotopyPullback Φ v t (1, q)) = v t ∘ Φ t :=
    funext fun q ↦ by simp [isotopyPullback]
  have hV0 : (fun q ↦ isotopyPullback Φ v t (0, q)) = v 0 := funext fun q ↦ by
    have hid : Φ 0 q = q := by rw [hΦ0]; rfl
    simp [isotopyPullback, hid]
  rw [hV1, hV0] at hhom
  rw [himg, skyrmionCharge_eq_div_four_pi, skyrmionCharge_eq_div_four_pi, hhom]

/-- **Regional Skyrmion charge conservation on a transported closed disc (`main.tex:251`)**: if a
smooth isotopy of planar diffeomorphisms `Φ` (`Φ 0 = refl`) transports a closed disc
`Metric.closedBall p₀ r` and a smooth family of unit spin fields `v` keeps the transported boundary
circle `Φ t '' Metric.sphere p₀ r` either on the equatorial great circle (`v t q 2 = 0`) or at a
constant background pole (`v t q = u₀`), then `skyrmionCharge (Φ t '' Metric.closedBall p₀ r) (v t)`
is constant in `t ∈ [0, 1]`. -/
theorem skyrmionCharge_transported_closedBall_eq_of_equatorial_or_polar
    (Φ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hΦ_smooth : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Φ q.1 q.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hv_smooth : ContDiff ℝ ∞ (Function.uncurry v))
    (hnorm : ∀ t q, ‖v t q‖ = 1)
    (p₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (hbdry : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r, v t q 2 = 0) ∨
      (∃ u₀ : EuclideanSpace ℝ (Fin 3),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r, v t q = u₀))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    skyrmionCharge (Φ t '' Metric.closedBall p₀ r) (v t) =
      skyrmionCharge (Metric.closedBall p₀ r) (v 0) :=
  skyrmionCharge_isotopy_step Φ hΦ_smooth hΦ0 v hv_smooth measurableSet_closedBall ht <|
    EuclideanSpace.integral_sphereAreaPullback_closedBall_eq_of_homotopy hr
      (fun _ _ _ _ ↦ ((isotopyPullback_contDiff hΦ_smooth hv_smooth t).of_le (by simp)).contDiffAt)
      (fun _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ hnorm _ _)
      (isotopyPullback_bdry ht hbdry)

/-- **Regional Skyrmion charge conservation on a transported closed annulus (`main.tex:251`)**:
under a smooth planar diffeomorphism isotopy `Φ` (`Φ 0 = refl`) transporting a closed annulus
`{q | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂}` and a smooth family of unit spin fields `v` keeping each
transported boundary circle on either the equator (`v t q 2 = 0`) or a constant pole
(`v t q = uᵢ`), the annular Skyrmion charge is constant in `t ∈ [0, 1]`. -/
theorem skyrmionCharge_transported_annulus_eq_of_equatorial_or_polar
    (Φ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hΦ_smooth : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Φ q.1 q.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hv_smooth : ContDiff ℝ ∞ (Function.uncurry v))
    (hnorm : ∀ t q, ‖v t q‖ = 1)
    (p₀ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hbdry₁ : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r₁, v t q 2 = 0) ∨
      (∃ u₁ : EuclideanSpace ℝ (Fin 3),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r₁, v t q = u₁))
    (hbdry₂ : (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r₂, v t q 2 = 0) ∨
      (∃ u₂ : EuclideanSpace ℝ (Fin 3),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Φ t '' Metric.sphere p₀ r₂, v t q = u₂))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    skyrmionCharge (Φ t '' {q | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂}) (v t) =
      skyrmionCharge {q | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂} (v 0) := by
  have hn : Continuous (fun q : Euc2 ↦ ‖q - p₀‖) := by fun_prop
  have hA : MeasurableSet {q : Euc2 | r₁ ≤ ‖q - p₀‖ ∧ ‖q - p₀‖ ≤ r₂} :=
    (isClosed_le continuous_const hn).measurableSet.inter
      (isClosed_le hn continuous_const).measurableSet
  exact skyrmionCharge_isotopy_step Φ hΦ_smooth hΦ0 v hv_smooth hA ht <|
    EuclideanSpace.integral_sphereAreaPullback_annulus_eq_of_homotopy hr₁ hr
      (fun _ _ _ _ ↦ ((isotopyPullback_contDiff hΦ_smooth hv_smooth t).of_le (by simp)).contDiffAt)
      (fun _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ hnorm _ _)
      (isotopyPullback_bdry ht hbdry₁) (isotopyPullback_bdry ht hbdry₂)

/-! ### 3. Nested $n\pi$-twisted Skyrmion regional & total charge formulas -/

/-- The azimuthal winding number of the horizontal spin projection $(v_0, v_1)$ around the
counterclockwise circle `Metric.sphere p₀ r`. -/
def equatorialWindingNumber (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (TauCeti.Contour.windingNumber
    (fun θ ↦ EuclideanSpace.equivComplex
      (toLp 2 ![v (EuclideanSpace.circlePt p₀ r θ) 0,
        v (EuclideanSpace.circlePt p₀ r θ) 1]))
    (-Real.pi) Real.pi 0).re

/-- Definitional unfolding of `equatorialWindingNumber`. -/
theorem equatorialWindingNumber_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    equatorialWindingNumber v p₀ r =
      (TauCeti.Contour.windingNumber
        (fun θ ↦ EuclideanSpace.equivComplex
          (toLp 2 ![v (EuclideanSpace.circlePt p₀ r θ) 0,
            v (EuclideanSpace.circlePt p₀ r θ) 1]))
        (-Real.pi) Real.pi 0).re := by rfl

/-- **Outer-band Skyrmion charge (`main.tex:253`)**: on the outer annulus
$\{r_n \le \|p - p_0\| \le R\}$ bounded by the outermost equatorial circle ($v_z = 0$, winding
number $w \in \mathbb{Z}$) and the outer boundary circle ($v = u_0$ constant) in background sector
$\sigma \in \{-1, 1\}$, `skyrmionCharge = -(σ * w) / 2`. -/
theorem skyrmionCharge_outerBand
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {rₙ R σ : ℝ} {w : ℤ} (hrₙ : 0 ≤ rₙ) (hr : rₙ ≤ R) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | rₙ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | rₙ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | rₙ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R},
      1 + σ * v p 2 ≠ 0)
    (heq : ∀ p ∈ Metric.sphere p₀ rₙ, v p 2 = 0)
    (houter : ∀ p ∈ Metric.sphere p₀ R, v p = u₀)
    (hw : equatorialWindingNumber v p₀ rₙ = (w : ℝ)) :
    skyrmionCharge {p | rₙ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R} v = -(σ * (w : ℝ)) / 2 := by
  rw [skyrmionCharge_eq_div_four_pi,
    EuclideanSpace.integral_sphereAreaPullback_outerAnnulus hrₙ hr hσ hv hnorm hp heq houter,
    ← equatorialWindingNumber_def, hw]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- **Inner-band Skyrmion charge (`main.tex:253`)**: on any inner annulus
$\{r_k \le \|p - p_0\| \le r_{k+1}\}$ bounded by two equatorial circles ($v_z = 0$) of equal
azimuthal winding $w \in \mathbb{Z}$, `skyrmionCharge = 0`. -/
theorem skyrmionCharge_innerBand
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ σ_band : ℝ} {w : ℤ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hσ : σ_band ^ 2 = 1)
    (hv : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, ‖v p‖ = 1)
    (hp : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂},
      1 + σ_band * v p 2 ≠ 0)
    (heq₁ : ∀ p ∈ Metric.sphere p₀ r₁, v p 2 = 0)
    (heq₂ : ∀ p ∈ Metric.sphere p₀ r₂, v p 2 = 0)
    (hw₁ : equatorialWindingNumber v p₀ r₁ = (w : ℝ))
    (hw₂ : equatorialWindingNumber v p₀ r₂ = (w : ℝ)) :
    skyrmionCharge {p | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂} v = 0 := by
  rw [skyrmionCharge_eq_div_four_pi,
    EuclideanSpace.integral_sphereAreaPullback_annulus hr₁ hr hσ hv hnorm hp heq₁ heq₂,
    ← equatorialWindingNumber_def, ← equatorialWindingNumber_def, hw₁, hw₂, sub_self, mul_zero,
    zero_div]

/-- **Central-disc Skyrmion charge (`main.tex:253`)**: on the central disc $\overline{B}(p_0, r_1)$
inside the innermost equatorial circle ($v_z = 0$, winding $w \in \mathbb{Z}$) of an $n\pi$-twisted
Skyrmion ($n \ge 1$, background pole $\sigma \in \{-1, 1\}$, central omitted pole
$(-1)^n \sigma = -(-1)^{n-1}\sigma$), `skyrmionCharge = -(σ * w * (-1)^(n - 1)) / 2`. -/
theorem skyrmionCharge_centralDisc
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {r₁ σ : ℝ} {n : ℕ} {w : ℤ}
    (hn : 1 ≤ n) (hr₁ : 0 ≤ r₁) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ r₁, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ r₁, ‖v p‖ = 1)
    (hp : ∀ p ∈ Metric.closedBall p₀ r₁, 1 + ((-1 : ℝ) ^ n * σ) * v p 2 ≠ 0)
    (heq : ∀ p ∈ Metric.sphere p₀ r₁, v p 2 = 0)
    (hw : equatorialWindingNumber v p₀ r₁ = (w : ℝ)) :
    skyrmionCharge (Metric.closedBall p₀ r₁) v =
      -(σ * (w : ℝ) * (-1 : ℝ) ^ (n - 1)) / 2 := by
  have hσ_disc : ((-1 : ℝ) ^ n * σ) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, hσ]
  rw [skyrmionCharge_eq_div_four_pi,
    EuclideanSpace.integral_sphereAreaPullback_closedBall_equator hr₁ hσ_disc hv hnorm hp heq,
    ← equatorialWindingNumber_def, hw]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, pow_succ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma norm_sq_eucl2 (p : Euc2) : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul, one_mul]

private lemma le_of_mono_nat {f : ℕ → ℝ} {n : ℕ} (hf : ∀ j < n, f j ≤ f (j + 1))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) : f a ≤ f b := by
  have hdiff : ∀ d, a + d ≤ n → f a ≤ f (a + d) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih => intro had; exact (ih (by omega)).trans (hf (a + d) (by omega))
  have h := hdiff (b - a) (by omega); rwa [Nat.add_sub_of_le hab] at h

private lemma pos_of_strictMono_nat {f : ℕ → ℝ} {n : ℕ} (hf0 : 0 ≤ f 0)
    (hf : ∀ j < n, f j < f (j + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < f j := by
  induction j, hj1 using Nat.le_induction with
  | base => exact hf0.trans_lt (hf 0 (by omega))
  | succ m hm ih => exact (ih (by omega)).trans (hf m (by omega))

private lemma circlePt_zero_coords (r θ : ℝ) :
    EuclideanSpace.circlePt (0 : Euc2) r θ 0 = r * Real.cos θ ∧
    EuclideanSpace.circlePt (0 : Euc2) r θ 1 = r * Real.sin θ ∧
    EuclideanSpace.circlePt (0 : Euc2) r θ 0 ^ 2 +
      EuclideanSpace.circlePt (0 : Euc2) r θ 1 ^ 2 = r ^ 2 := by
  have h0 : EuclideanSpace.circlePt (0 : Euc2) r θ 0 = r * Real.cos θ := by
    simp [EuclideanSpace.circlePt_eq]
  have h1 : EuclideanSpace.circlePt (0 : Euc2) r θ 1 = r * Real.sin θ := by
    simp [EuclideanSpace.circlePt_eq]
  refine ⟨h0, h1, ?_⟩; rw [h0, h1]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma setIntegral_closedBall_split
    (f : Euc2 → ℝ) {p₀ : Euc2} {r₁ r₂ : ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall p₀ r₂)) (hr : r₁ ≤ r₂) :
    (∫ p in Metric.closedBall p₀ r₂, f p) =
      (∫ p in Metric.closedBall p₀ r₁, f p) +
        ∫ p in {p : Euc2 | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}, f p := by
  let A : Set Euc2 := {p | r₁ ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r₂}
  have hn : Continuous (fun p : Euc2 ↦ ‖p - p₀‖) := by fun_prop
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hint_tot : IntegrableOn f (Metric.closedBall p₀ r₂) :=
    hf_cont.integrableOn_compact (isCompact_closedBall p₀ r₂)
  have hae : AEDisjoint volume (Metric.closedBall p₀ r₁) A :=
    measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hp1
      rw [Metric.mem_sphere, dist_eq_norm]
      exact le_antisymm hp1 hp2.1) (Measure.addHaar_sphere volume p₀ r₁)
  have hsplit : Metric.closedBall p₀ r₂ = Metric.closedBall p₀ r₁ ∪ A := by
    ext p; simp only [A, Metric.mem_closedBall, dist_eq_norm, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ if h : ‖p - p₀‖ ≤ r₁ then Or.inl h else Or.inr ⟨le_of_not_ge h, hp⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans hr) And.right⟩
  rw [hsplit]
  exact setIntegral_union₀ hae hA_closed.nullMeasurableSet
    (hint_tot.mono_set (Metric.closedBall_subset_closedBall hr))
    (hint_tot.mono_set fun p hp ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2)

private lemma continuousOn_skyrmionChargeDensity_closedBall
    {v : Euc2 → Euc3} {p₀ : Euc2} {R : ℝ}
    (hv : ∀ p ∈ Metric.closedBall p₀ R, ContDiffAt ℝ 2 v p) :
    ContinuousOn (skyrmionChargeDensity v) (Metric.closedBall p₀ R) := by
  intro p hp
  have hv_cont : ContinuousAt v p := (hv p hp).continuousAt
  have hfd_cont : ContinuousAt (fderiv ℝ v) p :=
    ((hv p hp).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hcoord (k : Fin 3) : ContinuousAt (fun q ↦ v q k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous.continuousAt.comp hv_cont
  have hpd (i : Fin 2) (k : Fin 3) :
      ContinuousAt (fun q ↦ fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ Euc3
        (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.continuousAt.comp hfd_cont)
  have heq_f : skyrmionChargeDensity v = fun q ↦ (1 / (4 * Real.pi)) *
      (v q 0 * (fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2 -
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1) +
      v q 1 * (fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 -
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2) +
      v q 2 * (fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 -
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 *
        fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0)) := by
    funext q; simp [skyrmionChargeDensity_apply, EuclideanSpace.sphereAreaPullback_def,
      EuclideanSpace.tripleProd_def, EuclideanSpace.cross_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  rw [heq_f]
  refine (continuousAt_const.mul ((((hcoord 0).mul
    (((hpd 0 1).mul (hpd 1 2)).sub ((hpd 0 2).mul (hpd 1 1)))).add
    ((hcoord 1).mul (((hpd 0 2).mul (hpd 1 0)).sub ((hpd 0 0).mul (hpd 1 2))))).add
    ((hcoord 2).mul (((hpd 0 0).mul (hpd 1 1)).sub
      ((hpd 0 1).mul (hpd 1 0)))))).continuousWithinAt

/-- **Total Skyrmion charge of an $n\pi$-twisted Skyrmion (`main.tex:245, 253`)**: summing the
central disc, $n - 1$ inner bands, and outer band along concentric equatorial circles
$0 \le r_1 \le \dots \le r_n \le R$ yields
`skyrmionCharge (Metric.closedBall p₀ R) v = -(σ * w * (1 + (-1)^(n - 1))) / 2`. -/
theorem skyrmionCharge_nested_closedBall
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {r : ℕ → ℝ} {R σ : ℝ} {n : ℕ} {w : ℤ}
    (hn : 1 ≤ n) (hr₁ : 0 ≤ r 1)
    (hr_mono : ∀ k, 1 ≤ k → k < n → r k ≤ r (k + 1))
    (hrn : r n ≤ R) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ R, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ R, ‖v p‖ = 1)
    (heq : ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ Metric.sphere p₀ (r k), v p 2 = 0)
    (hw : ∀ k, 1 ≤ k → k ≤ n → equatorialWindingNumber v p₀ (r k) = (w : ℝ))
    (houter : ∀ p ∈ Metric.sphere p₀ R, v p = u₀)
    (hp_disc : ∀ p ∈ Metric.closedBall p₀ (r 1), 1 + ((-1 : ℝ) ^ n * σ) * v p 2 ≠ 0)
    (hp_inner : ∀ k, 1 ≤ k → k < n →
      ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r k ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r (k + 1)},
        1 + ((-1 : ℝ) ^ (n - k) * σ) * v p 2 ≠ 0)
    (hp_outer : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r n ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R},
      1 + σ * v p 2 ≠ 0) :
    skyrmionCharge (Metric.closedBall p₀ R) v =
      -(σ * (w : ℝ) * (1 + (-1 : ℝ) ^ (n - 1))) / 2 := by
  have hcont_dens := continuousOn_skyrmionChargeDensity_closedBall hv
  have hr_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) : r a ≤ r b := by
    have h := le_of_mono_nat (f := fun j ↦ if 1 ≤ j then r j else r 1) (fun j hj ↦ by
      by_cases hj1 : 1 ≤ j
      · simp only [hj1, ↓reduceIte, show 1 ≤ j + 1 by omega]; exact hr_mono j hj1 hj
      · have hj0 : j = 0 := by omega
        subst hj0; simp) hab hbn
    simpa [ha, ha.trans hab] using h
  have hinner_sum : ∀ m, 1 ≤ m → m ≤ n →
      skyrmionCharge (Metric.closedBall p₀ (r m)) v = -(σ * (w : ℝ) * (-1 : ℝ) ^ (n - 1)) / 2 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hsub1 : Metric.closedBall p₀ (r 1) ⊆ Metric.closedBall p₀ R :=
        Metric.closedBall_subset_closedBall ((hr_bounds le_rfl hn le_rfl).trans hrn)
      exact skyrmionCharge_centralDisc hn hr₁ hσ (fun p hp ↦ hv p (hsub1 hp))
        (fun p hp ↦ hnorm p (hsub1 hp)) hp_disc (heq 1 le_rfl hn) (hw 1 le_rfl hn)
    | succ k hk ih =>
      have hsub_k1 : Metric.closedBall p₀ (r (k + 1)) ⊆ Metric.closedBall p₀ R :=
        Metric.closedBall_subset_closedBall ((hr_bounds (by omega) hmn le_rfl).trans hrn)
      have hband_sub : {p : Euc2 | r k ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r (k + 1)} ⊆
          Metric.closedBall p₀ R := fun p hp ↦
        hsub_k1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2)
      have hσ_k : ((-1 : ℝ) ^ (n - k) * σ) ^ 2 = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm (n - k) 2, neg_one_pow_two_mul, one_mul, hσ]
      have hband := skyrmionCharge_innerBand (hr₁.trans (hr_bounds le_rfl hk (by omega)))
        (hr_mono k hk (by omega)) hσ_k (fun p hp ↦ hv p (hband_sub hp))
        (fun p hp ↦ hnorm p (hband_sub hp)) (hp_inner k hk (by omega))
        (heq k hk (by omega)) (heq (k + 1) (by omega) hmn)
        (hw k hk (by omega)) (hw (k + 1) (by omega) hmn)
      rw [skyrmionCharge_def, setIntegral_closedBall_split _ (hcont_dens.mono hsub_k1)
        (hr_mono k hk (by omega)), ← skyrmionCharge_def, ← skyrmionCharge_def,
        ih (by omega), hband, add_zero]
  have houter_sub : {p : Euc2 | r n ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R} ⊆ Metric.closedBall p₀ R :=
    fun p hp ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
  have houter_ch := skyrmionCharge_outerBand (hr₁.trans (hr_bounds le_rfl hn le_rfl)) hrn hσ
    (fun p hp ↦ hv p (houter_sub hp)) (fun p hp ↦ hnorm p (houter_sub hp)) hp_outer
    (heq n hn le_rfl) houter (hw n hn le_rfl)
  rw [skyrmionCharge_def, setIntegral_closedBall_split _ hcont_dens hrn,
    ← skyrmionCharge_def, ← skyrmionCharge_def, hinner_sum n hn le_rfl, houter_ch]; ring

/-- For odd $n \ge 1$, the total Skyrmion charge of an $n\pi$-twisted Skyrmion equals
`-(σ * w)`. -/
theorem skyrmionCharge_nested_closedBall_of_odd
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {r : ℕ → ℝ} {R σ : ℝ} {n : ℕ} {w : ℤ}
    (hn : 1 ≤ n) (hodd : Odd n) (hr₁ : 0 ≤ r 1)
    (hr_mono : ∀ k, 1 ≤ k → k < n → r k ≤ r (k + 1))
    (hrn : r n ≤ R) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ R, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ R, ‖v p‖ = 1)
    (heq : ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ Metric.sphere p₀ (r k), v p 2 = 0)
    (hw : ∀ k, 1 ≤ k → k ≤ n → equatorialWindingNumber v p₀ (r k) = (w : ℝ))
    (houter : ∀ p ∈ Metric.sphere p₀ R, v p = u₀)
    (hp_disc : ∀ p ∈ Metric.closedBall p₀ (r 1), 1 + ((-1 : ℝ) ^ n * σ) * v p 2 ≠ 0)
    (hp_inner : ∀ k, 1 ≤ k → k < n →
      ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r k ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r (k + 1)},
        1 + ((-1 : ℝ) ^ (n - k) * σ) * v p 2 ≠ 0)
    (hp_outer : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r n ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R},
      1 + σ * v p 2 ≠ 0) :
    skyrmionCharge (Metric.closedBall p₀ R) v = -(σ * (w : ℝ)) := by
  rw [skyrmionCharge_nested_closedBall hn hr₁ hr_mono hrn hσ hv hnorm heq hw houter
    hp_disc hp_inner hp_outer]
  obtain ⟨k, rfl⟩ := hodd; rw [Nat.add_sub_cancel, neg_one_pow_two_mul]; ring

/-- For even $n \ge 1$, the total Skyrmion charge of an $n\pi$-twisted Skyrmion vanishes. -/
theorem skyrmionCharge_nested_closedBall_of_even
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {r : ℕ → ℝ} {R σ : ℝ} {n : ℕ} {w : ℤ}
    (hn : 1 ≤ n) (heven : Even n) (hr₁ : 0 ≤ r 1)
    (hr_mono : ∀ k, 1 ≤ k → k < n → r k ≤ r (k + 1))
    (hrn : r n ≤ R) (hσ : σ ^ 2 = 1)
    (hv : ∀ p ∈ Metric.closedBall p₀ R, ContDiffAt ℝ 2 v p)
    (hnorm : ∀ p ∈ Metric.closedBall p₀ R, ‖v p‖ = 1)
    (heq : ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ Metric.sphere p₀ (r k), v p 2 = 0)
    (hw : ∀ k, 1 ≤ k → k ≤ n → equatorialWindingNumber v p₀ (r k) = (w : ℝ))
    (houter : ∀ p ∈ Metric.sphere p₀ R, v p = u₀)
    (hp_disc : ∀ p ∈ Metric.closedBall p₀ (r 1), 1 + ((-1 : ℝ) ^ n * σ) * v p 2 ≠ 0)
    (hp_inner : ∀ k, 1 ≤ k → k < n →
      ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r k ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ r (k + 1)},
        1 + ((-1 : ℝ) ^ (n - k) * σ) * v p 2 ≠ 0)
    (hp_outer : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r n ≤ ‖p - p₀‖ ∧ ‖p - p₀‖ ≤ R},
      1 + σ * v p 2 ≠ 0) :
    skyrmionCharge (Metric.closedBall p₀ R) v = 0 := by
  rw [skyrmionCharge_nested_closedBall hn hr₁ hr_mono hrn hσ hv hnorm heq hw houter
    hp_disc hp_inner hp_outer]
  obtain ⟨k, rfl⟩ := heven; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [(show (m + 1) + (m + 1) - 1 = 2 * m + 1 by omega), neg_one_pow_two_mul_add_one]; ring

/-- Pointwise invariance of `skyrmionChargeDensity` under reversing the horizontal spin components
$(v_x, v_y, v_z) \mapsto (-v_x, -v_y, v_z)$. -/
theorem skyrmionChargeDensity_neg_xy
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    skyrmionChargeDensity (fun q ↦ toLp 2 ![-(v q 0), -(v q 1), v q 2]) p =
      skyrmionChargeDensity v p := by
  rw [skyrmionChargeDensity_apply, skyrmionChargeDensity_apply,
    EuclideanSpace.sphereAreaPullback_neg_xy]

/-- Regional invariance of `skyrmionCharge` under reversing the horizontal spin components
$(v_x, v_y, v_z) \mapsto (-v_x, -v_y, v_z)$. -/
theorem skyrmionCharge_neg_xy
    (R : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    skyrmionCharge R (fun q ↦ toLp 2 ![-(v q 0), -(v q 1), v q 2]) =
      skyrmionCharge R v := by
  rw [skyrmionCharge_def, skyrmionCharge_def]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun p ↦ skyrmionChargeDensity_neg_xy v p)

private def negXYSpinCLM : Euc3 →L[ℝ] Euc3 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
      | 0 => -(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)
      | 1 => -(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)
      | 2 => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)

private lemma negXYSpinCLM_apply (u : Euc3) :
    negXYSpinCLM u = toLp 2 ![-(u 0), -(u 1), u 2] := by
  ext i; fin_cases i <;> simp [negXYSpinCLM]

/-- Reversing the horizontal spin components $(v_x, v_y, v_z) \mapsto (-v_x, -v_y, v_z)$ negates
`EuclideanSpace.blochHelicity` everywhere. -/
theorem blochHelicity_neg_xy
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.blochHelicity (fun q ↦ toLp 2 ![-(v q 0), -(v q 1), v q 2]) p =
      -EuclideanSpace.blochHelicity v p := by
  have hcomp : (fun q ↦ toLp 2 ![-(v q 0), -(v q 1), v q 2]) = fun q ↦ negXYSpinCLM (v q) :=
    funext fun q ↦ (negXYSpinCLM_apply (v q)).symm
  have hpd (i : Fin 2) :
      EuclideanSpace.partialDeriv2 (fun q ↦ negXYSpinCLM (v q)) i p =
        negXYSpinCLM (EuclideanSpace.partialDeriv2 v i p) := by
    rw [EuclideanSpace.partialDeriv2_def, EuclideanSpace.partialDeriv2_def]
    by_cases hv : DifferentiableAt ℝ v p
    · exact DFunLike.congr_fun (negXYSpinCLM.hasFDerivAt.comp p hv.hasFDerivAt).fderiv
        (EuclideanSpace.basisFun (Fin 2) ℝ i)
    · have hnot : ¬ DifferentiableAt ℝ (fun q ↦ negXYSpinCLM (v q)) p := fun hd ↦ hv <| by
        have hb : v = negXYSpinCLM ∘ fun q ↦ negXYSpinCLM (v q) := funext fun q ↦ by
          ext k; fin_cases k <;> simp [negXYSpinCLM_apply]
        rw [hb]; exact negXYSpinCLM.differentiableAt.comp p hd
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hv]; simp
  rw [hcomp, EuclideanSpace.blochHelicity_apply, EuclideanSpace.blochHelicity_apply, hpd 0, hpd 1]
  simp only [negXYSpinCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Counterclockwise radial-azimuthal spin fields `(A sin θ, -A cos θ)` with `A ≠ 0` have
equatorial winding number `1` around `Metric.sphere 0 r`. -/
theorem equatorialWindingNumber_radial_circle
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {r A : ℝ} (hA : A ≠ 0)
    (hv : ∀ θ : ℝ,
      v (EuclideanSpace.circlePt 0 r θ) 0 = A * Real.sin θ ∧
      v (EuclideanSpace.circlePt 0 r θ) 1 = -(A * Real.cos θ)) :
    equatorialWindingNumber v 0 r = 1 := by
  rw [equatorialWindingNumber_def]
  let γ : ℝ → ℂ := fun θ ↦ (-(A : ℂ) * Complex.I) * circleMap 0 1 θ
  have hloop : (fun θ ↦ EuclideanSpace.equivComplex (toLp 2
      ![v (EuclideanSpace.circlePt 0 r θ) 0, v (EuclideanSpace.circlePt 0 r θ) 1])) = γ := by
    funext θ; obtain ⟨h0, h1⟩ := hv θ
    apply Complex.ext <;>
      simp [γ, EuclideanSpace.equivComplex_apply, h0, h1, circleMap, Complex.exp_mul_I]
  rw [hloop]
  have hc : -(A : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hA)) Complex.I_ne_zero
  have hγ_ne (θ : ℝ) : γ θ ≠ 0 := mul_ne_zero hc (circleMap_ne_center one_ne_zero)
  have hγ_hasDeriv (θ : ℝ) : HasDerivAt γ (γ θ * Complex.I) θ := by
    have hcm : HasDerivAt (circleMap 0 1) (circleMap 0 1 θ * Complex.I) θ := by
      have heq : circleMap (0 : ℂ) 1 = fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) :=
        funext fun t ↦ by simp [circleMap]
      rw [heq]
      simpa [circleMap] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    simpa [γ, mul_assoc] using hcm.const_mul (-(A : ℂ) * Complex.I)
  have hintegrand : ∀ θ : ℝ, (γ θ - 0)⁻¹ * deriv γ θ = Complex.I := fun θ ↦ by
    rw [sub_zero, (hγ_hasDeriv θ).deriv, ← mul_assoc, inv_mul_cancel₀ (hγ_ne θ), one_mul]
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    (continuous_iff_continuousAt.mpr fun θ ↦ (hγ_hasDeriv θ).continuousAt).continuousOn
    (fun θ _ ↦ hγ_ne θ) (by simp_rw [hintegrand]; exact intervalIntegrable_const)]
  simp_rw [hintegrand]; rw [intervalIntegral.integral_const, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp; norm_num

/-- Intermediate-value existence of strictly increasing nodal radii `0 < r 1 < ... < r n < 1`
from an alternating-sign knot sequence `0 = t 0 < ... < t n = 1` for a continuous function `g`. -/
theorem exists_root_radii_of_alternating
    {n : ℕ} (hn : 1 ≤ n) {t : ℕ → ℝ} {g : ℝ → ℝ}
    (ht0 : t 0 = 0) (htn : t n = 1) (ht_mono : ∀ j, j < n → t j < t (j + 1))
    (hg_cont : Continuous g)
    (hg_alt : ∀ j, 1 ≤ j → j ≤ n →
      (g (t (j - 1)) < 0 ∧ 0 < g (t j)) ∨ (0 < g (t (j - 1)) ∧ g (t j) < 0)) :
    ∃ r : ℕ → ℝ, 0 < r 1 ∧ (∀ j, 1 ≤ j → j < n → r j < r (j + 1)) ∧ r n < 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → r j ^ 2 ∈ Set.Ioo (t (j - 1)) (t j) ∧ g (r j ^ 2) = 0 := by
  have ht_nonneg : ∀ m ≤ n, 0 ≤ t m := fun m hm ↦ by
    induction m with
    | zero => simp [ht0]
    | succ a ih => exact (ih (by omega)).trans (ht_mono a (by omega)).le
  have ht_le1 : ∀ m ≤ n, t m ≤ 1 := fun m hm ↦
    htn ▸ le_of_mono_nat (fun j hj ↦ (ht_mono j hj).le) hm le_rfl
  have hex : ∀ j, 1 ≤ j → j ≤ n → ∃ s ∈ Set.Ioo (t (j - 1)) (t j), g s = 0 := by
    intro j hj1 hjn
    have hlt : t (j - 1) < t j := by convert ht_mono (j - 1) (by omega) using 2; omega
    rcases hg_alt j hj1 hjn with ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩
    · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hlt.le hg_cont.continuousOn ⟨hlo.le, hhi.le⟩
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h ↦ by linarith [h ▸ hgs],
        lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ hgs]⟩, hgs⟩
    · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hlt.le hg_cont.continuousOn ⟨hlo.le, hhi.le⟩
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h ↦ by linarith [h ▸ hgs],
        lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ hgs]⟩, hgs⟩
  let s_seq : ℕ → ℝ := fun j ↦
    if h : 1 ≤ j ∧ j ≤ n then Classical.choose (hex j h.1 h.2) else 0
  have hs_mem : ∀ j, 1 ≤ j → j ≤ n → s_seq j ∈ Set.Ioo (t (j - 1)) (t j) ∧ g (s_seq j) = 0 :=
    fun j hj1 hjn ↦ by
      simp only [s_seq, hj1, hjn, and_self, ↓reduceDIte]
      exact Classical.choose_spec (hex j hj1 hjn)
  have hs_pos : ∀ j, 1 ≤ j → j ≤ n → 0 < s_seq j := fun j hj1 hjn ↦
    (ht_nonneg (j - 1) (by omega)).trans_lt (hs_mem j hj1 hjn).1.1
  refine ⟨fun j ↦ Real.sqrt (s_seq j), Real.sqrt_pos.mpr (hs_pos 1 le_rfl hn), ?_, ?_, ?_⟩
  · intro j hj1 hjn
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (hs_pos j hj1 (by omega)).le, Real.sq_sqrt (hs_pos (j + 1) (by omega) hjn).le]
    have h2 := (hs_mem (j + 1) (by omega) hjn).1.1; rw [Nat.add_sub_cancel] at h2
    exact (hs_mem j hj1 (by omega)).1.2.trans h2
  · rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one, Real.sq_sqrt (hs_pos n hn le_rfl).le, one_pow]
    exact (hs_mem n hn le_rfl).1.2.trans_le (ht_le1 n le_rfl)
  · intro j hj1 hjn; rw [Real.sq_sqrt (hs_pos j hj1 hjn).le]; exact hs_mem j hj1 hjn

/-- Regional and total `skyrmionCharge` formulas on the central disc, inner annuli, outer
annulus, and unit closed ball for any smooth unit spin field with `n` equatorial nodal circles of
winding `1`. -/
theorem nested_charges_of_radial_eq_winding
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {n : ℕ} {r : ℕ → ℝ} (hn : 1 ≤ n)
    (hr1 : 0 < r 1) (hr_mono : ∀ j, 1 ≤ j → j < n → r j < r (j + 1)) (hrn : r n < 1)
    (hsmooth : ContDiff ℝ ∞ v) (hnorm : ∀ p, ‖v p‖ = 1)
    (heq : ∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r j),
      v p 2 = 0)
    (hw : ∀ j, 1 ≤ j → j ≤ n → equatorialWindingNumber v 0 (r j) = (1 : ℤ))
    (houter : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, v p = unitVertical)
    (hp_disc : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r 1),
      1 + ((-1 : ℝ) ^ n * 1) * v p 2 ≠ 0)
    (hp_inner : ∀ j, 1 ≤ j → j < n →
      ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)},
        1 + ((-1 : ℝ) ^ (n - j) * 1) * v p 2 ≠ 0)
    (hp_outer : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 2) | r n ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1},
      1 + (1 : ℝ) * v p 2 ≠ 0) :
    skyrmionCharge (Metric.closedBall 0 (r 1)) v = -((-1 : ℝ) ^ (n - 1)) / 2 ∧
    (∀ j, 1 ≤ j → j < n → skyrmionCharge {p | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)} v = 0) ∧
    skyrmionCharge {p | r n ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1} v = -1 / 2 ∧
    skyrmionCharge (Metric.closedBall 0 1) v = -(1 + (-1 : ℝ) ^ (n - 1)) / 2 := by
  have hr_pos : ∀ j, 1 ≤ j → j ≤ n → 0 < r j := by
    intro j hj1 hjn; induction j, hj1 using Nat.le_induction with
    | base => exact hr1 | succ m hm ih => exact (ih (by omega)).trans (hr_mono m hm hjn)
  have hv2 : ∀ p, ContDiffAt ℝ 2 v p := fun _ ↦ (hsmooth.of_le (by simp)).contDiffAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using skyrmionCharge_centralDisc (n := n) (w := 1) (σ := 1) hn hr1.le (by norm_num)
      (fun p _ ↦ hv2 p) (fun p _ ↦ hnorm p) hp_disc (heq 1 le_rfl hn) (hw 1 le_rfl hn)
  · intro j hj1 hjn
    have hσ_j : ((-1 : ℝ) ^ (n - j) * 1) ^ 2 = 1 := by
      rw [mul_one, ← pow_mul, mul_comm (n - j) 2, neg_one_pow_two_mul]
    exact skyrmionCharge_innerBand (w := 1) (hr_pos j hj1 (by omega)).le (hr_mono j hj1 hjn).le hσ_j
      (fun p _ ↦ hv2 p) (fun p _ ↦ hnorm p) (hp_inner j hj1 hjn)
      (heq j hj1 (by omega)) (heq (j + 1) (by omega) hjn)
      (hw j hj1 (by omega)) (hw (j + 1) (by omega) hjn)
  · simpa using skyrmionCharge_outerBand (w := 1) (σ := 1) (hr_pos n hn le_rfl).le hrn.le
      (by norm_num) (fun p _ ↦ hv2 p) (fun p _ ↦ hnorm p) hp_outer
      (heq n hn le_rfl) houter (hw n hn le_rfl)
  · simpa using skyrmionCharge_nested_closedBall (n := n) (w := 1) (σ := 1) hn hr1.le
      (fun j hj1 hjn ↦ (hr_mono j hj1 hjn).le) hrn.le (by norm_num)
      (fun p _ ↦ hv2 p) (fun p _ ↦ hnorm p) heq hw houter hp_disc hp_inner hp_outer

/-- Existence of concentric equatorial nodal radii and exact regional and total `skyrmionCharge`
values for `stereographicBlochField b` given an alternating-sign radial knot sequence for
$s - b(s)^2$ when $n$ is odd. -/
theorem stereographicBlochField_nested_charges
    {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) {b : ℝ → ℝ} {t : ℕ → ℝ}
    (hb_smooth : ContDiff ℝ ∞ b) (hb0 : b 0 ≠ 0) (hb_one : ∀ s ≥ 1, b s = 0)
    (ht0 : t 0 = 0) (htn : t n = 1) (ht_mono : ∀ j, j < n → t j < t (j + 1))
    (hb_alt : ∀ j, 1 ≤ j → j ≤ n →
      (t (j - 1) < b (t (j - 1)) ^ 2 ∧ b (t j) ^ 2 < t j) ∨
      (b (t (j - 1)) ^ 2 < t (j - 1) ∧ t j < b (t j) ^ 2))
    (hb_disc : ∀ s ∈ Set.Ioo 0 (t 1), b s ≠ 0)
    (hb_band : ∀ j, 1 ≤ j → j < n → Odd (n - j) →
      ∀ s ∈ Set.Ioo (t (j - 1)) (t (j + 1)), b s ≠ 0) :
    ∃ r : ℕ → ℝ, 0 < r 1 ∧ (∀ j, 1 ≤ j → j < n → r j < r (j + 1)) ∧ r n < 1 ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r j),
        stereographicBlochField b p 2 = 0) ∧
      skyrmionCharge (Metric.closedBall 0 (r 1)) (stereographicBlochField b) =
        -((-1 : ℝ) ^ (n - 1)) / 2 ∧
      (∀ j, 1 ≤ j → j < n →
        skyrmionCharge {p | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)}
          (stereographicBlochField b) = 0) ∧
      skyrmionCharge {p | r n ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1} (stereographicBlochField b) = -1 / 2 ∧
      skyrmionCharge (Metric.closedBall 0 1) (stereographicBlochField b) =
        -(1 + (-1 : ℝ) ^ (n - 1)) / 2 := by
  obtain ⟨r, hr1, hr_mono, hrn, hr_root⟩ := exists_root_radii_of_alternating hn ht0 htn ht_mono
    (continuous_id.sub (hb_smooth.continuous.pow 2)) fun j hj1 hjn ↦ by
      rcases hb_alt j hj1 hjn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by dsimp; linarith, by dsimp; linarith⟩
      · exact Or.inr ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hr_pos : ∀ j, 1 ≤ j → j ≤ n → 0 < r j := by
    intro j hj1 hjn; induction j, hj1 using Nat.le_induction with
    | base => exact hr1 | succ m hm ih => exact (ih (by omega)).trans (hr_mono m hm hjn)
  have heq : ∀ j, 1 ≤ j → j ≤ n →
      ∀ p ∈ Metric.sphere (0 : Euc2) (r j), stereographicBlochField b p 2 = 0 := by
    intro j hj1 hjn p hp; rw [Metric.mem_sphere, dist_zero_right] at hp
    have hs : p 0 ^ 2 + p 1 ^ 2 = r j ^ 2 := by rw [norm_sq_eucl2, hp]
    have hgj := (hr_root j hj1 hjn).2; dsimp at hgj
    rw [stereographicBlochField_apply_two, hs, hgj, zero_div]
  have hw : ∀ j, 1 ≤ j → j ≤ n →
      equatorialWindingNumber (stereographicBlochField b) 0 (r j) = (1 : ℤ) := by
    intro j hj1 hjn; have hrj := hr_pos j hj1 hjn
    have hgj : b (r j ^ 2) ^ 2 = r j ^ 2 := (sub_eq_zero.mp (hr_root j hj1 hjn).2).symm
    have hbj_ne : b (r j ^ 2) ≠ 0 := fun h0 ↦ by
      rw [h0, sq, mul_zero] at hgj; linarith [sq_pos_of_pos hrj]
    have hden : 0 < r j ^ 2 + b (r j ^ 2) ^ 2 :=
      add_pos (sq_pos_of_pos hrj) (sq_pos_of_ne_zero hbj_ne)
    rw [Int.cast_one]; refine equatorialWindingNumber_radial_circle
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hbj_ne) hrj.ne') hden.ne') fun θ ↦ ?_
    obtain ⟨hc0, hc1, hcs⟩ := circlePt_zero_coords (r j) θ
    rw [stereographicBlochField_apply_zero, stereographicBlochField_apply_one, hcs, hc0, hc1]
    exact ⟨by ring, by ring⟩
  have h1_minus {s : ℝ} (hs : 0 ≤ s) (hb_ne : b s ≠ 0) :
      1 + (-1 : ℝ) * ((s - b s ^ 2) / (s + b s ^ 2)) ≠ 0 := by
    have hden : 0 < s + b s ^ 2 := add_pos_of_nonneg_of_pos hs (sq_pos_of_ne_zero hb_ne)
    have hden_ne := hden.ne'
    have h : 1 + (-1 : ℝ) * ((s - b s ^ 2) / (s + b s ^ 2)) = 2 * b s ^ 2 / (s + b s ^ 2) := by
      field_simp; ring
    rw [h]; exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hb_ne)) hden_ne
  have h1_plus {s : ℝ} (hs : 0 < s) : 1 + (1 : ℝ) * ((s - b s ^ 2) / (s + b s ^ 2)) ≠ 0 := by
    have hden : 0 < s + b s ^ 2 := add_pos_of_pos_of_nonneg hs (sq_nonneg _)
    have hden_ne := hden.ne'
    have h : 1 + (1 : ℝ) * ((s - b s ^ 2) / (s + b s ^ 2)) = 2 * s / (s + b s ^ 2) := by
      field_simp; ring
    rw [h]; exact div_ne_zero (mul_ne_zero two_ne_zero hs.ne') hden_ne
  have hp_disc : ∀ p ∈ Metric.closedBall (0 : Euc2) (r 1),
      1 + ((-1 : ℝ) ^ n * 1) * stereographicBlochField b p 2 ≠ 0 := by
    intro p hp; rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r 1 ^ 2 := by
      rw [norm_sq_eucl2]; exact pow_le_pow_left₀ (norm_nonneg p) hp 2
    obtain ⟨k, rfl⟩ := hodd
    rw [stereographicBlochField_apply_two, mul_one, neg_one_pow_two_mul_add_one]
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2) with hs0 | hs_pos
    · rw [← hs0]; exact h1_minus le_rfl hb0
    · exact h1_minus hs_pos.le (hb_disc _ ⟨hs_pos, hs_le.trans_lt (hr_root 1 le_rfl hn).1.2⟩)
  have hp_inner : ∀ j, 1 ≤ j → j < n →
      ∀ p ∈ {p : Euc2 | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)},
        1 + ((-1 : ℝ) ^ (n - j) * 1) * stereographicBlochField b p 2 ≠ 0 := by
    intro j hj1 hjn p hp; simp only [Set.mem_ofPred_eq, sub_zero] at hp
    have hs_ge : r j ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      rw [norm_sq_eucl2]; exact pow_le_pow_left₀ (hr_pos j hj1 (by omega)).le hp.1 2
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r (j + 1) ^ 2 := by
      rw [norm_sq_eucl2]; exact pow_le_pow_left₀ (norm_nonneg p) hp.2 2
    rw [stereographicBlochField_apply_two]
    rcases Nat.even_or_odd (n - j) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, mul_one, ← two_mul, neg_one_pow_two_mul]
      exact h1_plus ((sq_pos_of_pos (hr_pos j hj1 (by omega))).trans_le hs_ge)
    · rw [hm, mul_one, neg_one_pow_two_mul_add_one]
      exact h1_minus ((sq_pos_of_pos (hr_pos j hj1 (by omega))).trans_le hs_ge).le
        (hb_band j hj1 hjn ⟨m, hm⟩ _ ⟨(hr_root j hj1 (by omega)).1.1.trans_le hs_ge,
          hs_le.trans_lt (hr_root (j + 1) (by omega) hjn).1.2⟩)
  have hp_outer : ∀ p ∈ {p : Euc2 | r n ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1},
      1 + (1 : ℝ) * stereographicBlochField b p 2 ≠ 0 := by
    intro p hp; simp only [Set.mem_ofPred_eq, sub_zero] at hp
    rw [stereographicBlochField_apply_two]
    exact h1_plus ((sq_pos_of_pos (hr_pos n hn le_rfl)).trans_le
      (by rw [norm_sq_eucl2]; exact pow_le_pow_left₀ (hr_pos n hn le_rfl).le hp.1 2))
  exact ⟨r, hr1, hr_mono, hrn, heq, nested_charges_of_radial_eq_winding hn hr1 hr_mono hrn
    (contDiff_stereographicBlochField hb_smooth hb0) (norm_stereographicBlochField_eq_one hb0)
    heq hw (fun p hp ↦ stereographicBlochField_eq_unitVertical_of_not_mem_ball hb_one
      (by rw [Metric.mem_ball, not_lt]; exact (Metric.mem_sphere.mp hp).ge))
    hp_disc hp_inner hp_outer⟩

/-- **Exact Skyrmion charge of `isolatedPiSkyrmion` on `Metric.closedBall 0 1`**: the canonical
compactly supported $1\pi$-twisted Skyrmion has central-disc charge `-1/2`, outer-band charge
`-1/2`, and total Skyrmion charge `-1` on `Metric.closedBall 0 1`. -/
theorem skyrmionCharge_isolatedPiSkyrmion_closedBall_one :
    skyrmionCharge (Metric.closedBall 0 1) isolatedPiSkyrmion = -1 := by
  obtain ⟨_, _, _, _, _, _, _, _, htot⟩ := stereographicBlochField_nested_charges
    (n := 1) (b := fun s ↦ expNegInvGlue (1 - s)) (t := fun j ↦ (j : ℝ)) le_rfl ⟨0, rfl⟩
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
    (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    (fun s hs ↦ expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs))
    Nat.cast_zero Nat.cast_one (fun j _ ↦ by exact_mod_cast Nat.lt_succ_self j)
    (fun j hj1 hjn ↦ by
      have hj : j = 1 := by omega
      subst hj
      exact Or.inl ⟨by simpa using sq_pos_of_pos (expNegInvGlue.pos_of_pos zero_lt_one),
        by rw [Nat.cast_one, sub_self, expNegInvGlue.zero_of_nonpos le_rfl]; norm_num⟩)
    (fun s hs ↦ (expNegInvGlue.pos_of_pos (sub_pos.mpr (by simpa using hs.2))).ne')
    (fun j hj1 hjn ↦ by omega)
  rw [isolatedPiSkyrmion_def, htot]; norm_num

/-- **Counterexample to unnormalized `\eqref{eq:dens}` (`main.tex:249`)**: on `isolatedPiSkyrmion`
over `Metric.closedBall 0 1`, the unnormalized Levi-Civita double sum evaluates to `-2`,
twice the true Skyrmion charge `-1`. -/
theorem leviCivitaDoubleSumCharge_isolatedPiSkyrmion_closedBall_one :
    leviCivitaDoubleSumCharge (Metric.closedBall 0 1) isolatedPiSkyrmion = -2 ∧
      leviCivitaDoubleSumCharge (Metric.closedBall 0 1) isolatedPiSkyrmion ≠
        skyrmionCharge (Metric.closedBall 0 1) isolatedPiSkyrmion := by
  rw [leviCivitaDoubleSumCharge_eq_two_mul, skyrmionCharge_isolatedPiSkyrmion_closedBall_one]
  norm_num

/-- **Counterexample to the $\tau$ helicity-sign factor in `main.tex:253`**: reversing the
horizontal spin components of `isolatedPiSkyrmion` produces an isolated chiral Skyrmion `vOpp` with
opposite Bloch helicity sign (`blochHelicity vOpp p < 0 < blochHelicity isolatedPiSkyrmion p`
throughout `Metric.ball 0 1`) while preserving every regional and total Skyrmion charge. -/
theorem exists_isolatedPiSkyrmion_opposite_helicity_same_charge :
    ∃ vOpp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsIsolatedChiralSkyrmion
        (TopologicalSpace.Opens.mk (Metric.ball 0 2) Metric.isOpen_ball)
        (TopologicalSpace.Opens.mk (Metric.ball 0 1) Metric.isOpen_ball) vOpp ∧
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.blochHelicity vOpp p < 0 ∧
          0 < EuclideanSpace.blochHelicity isolatedPiSkyrmion p) ∧
      (∀ R : Set (EuclideanSpace ℝ (Fin 2)),
        skyrmionCharge R vOpp = skyrmionCharge R isolatedPiSkyrmion) ∧
      skyrmionCharge (Metric.closedBall 0 1) vOpp = -1 := by
  let vOpp : Euc2 → Euc3 :=
    fun q ↦ toLp 2 ![-(isolatedPiSkyrmion q 0), -(isolatedPiSkyrmion q 1), isolatedPiSkyrmion q 2]
  obtain ⟨hcl, hcomp, hcd, hnorm, _, hout⟩ :=
    (isIsolatedChiralSkyrmion_iff _ _ _).mp isIsolatedChiralSkyrmion_isolatedPiSkyrmion
  have hhel_pos : ∀ p ∈ Metric.ball (0 : Euc2) 1,
      0 < EuclideanSpace.blochHelicity isolatedPiSkyrmion p := by
    intro p hp; rw [isolatedPiSkyrmion_def]
    have hs1 : p 0 ^ 2 + p 1 ^ 2 < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hp; rw [norm_sq_eucl2]; nlinarith [norm_nonneg p]
    refine blochHelicity_stereographicBlochField_pos
      (((expNegInvGlue.contDiff.differentiable (n := 1) one_ne_zero).comp
        ((differentiable_const (1 : ℝ)).sub differentiable_id)) _)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hs1)) ?_
    have hd : HasDerivAt (fun t : ℝ ↦ expNegInvGlue (1 - t))
        ((1 - (p 0 ^ 2 + p 1 ^ 2))⁻¹ ^ 2 * expNegInvGlue (1 - (p 0 ^ 2 + p 1 ^ 2)) * (0 - 1))
        (p 0 ^ 2 + p 1 ^ 2) :=
      (expNegInvGlue.hasDerivAt (1 - (p 0 ^ 2 + p 1 ^ 2))).comp _
        ((hasDerivAt_const _ (1 : ℝ)).sub (hasDerivAt_id _))
    rw [hd.deriv]
    linarith [mul_nonneg (sq_nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))⁻¹)
      (expNegInvGlue.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2)))]
  have hvOpp_eq : vOpp = negXYSpinCLM ∘ isolatedPiSkyrmion :=
    funext fun q ↦ (negXYSpinCLM_apply (isolatedPiSkyrmion q)).symm
  refine ⟨vOpp, ?_, ?_, fun R ↦ skyrmionCharge_neg_xy R isolatedPiSkyrmion, ?_⟩
  · rw [isIsolatedChiralSkyrmion_iff]
    refine ⟨hcl, hcomp, hvOpp_eq ▸ negXYSpinCLM.contDiff.comp_contDiffOn hcd, ?_, ?_, ?_⟩
    · intro p hp; have h1 := hnorm p hp
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three] at h1 ⊢; simpa [vOpp] using h1
    · intro p hp; rw [blochHelicity_neg_xy]; exact (neg_lt_zero.mpr (hhel_pos p hp)).ne
    · intro p hpM hpS; have h0 := hout p hpM hpS; ext i; fin_cases i <;> simp [vOpp, h0]
  · intro p hp; rw [blochHelicity_neg_xy]; exact ⟨neg_lt_zero.mpr (hhel_pos p hp), hhel_pos p hp⟩
  · rw [skyrmionCharge_neg_xy, skyrmionCharge_isolatedPiSkyrmion_closedBall_one]

end Papers.arxiv_2102_13126

end
