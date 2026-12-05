module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.LowMidFrequency
public import «Papers».arxiv_2104_08468.HighFrequency

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Whole-Space Asymptotic Profiles (Diffusive, Wave-Like, and Critical Regimes)

Combined Fourier-space asymptotic profile `profilePhi` ($\varphi = \varphi_1 + \varphi_2$), spatial
inverse-Fourier profiles `spatialProfilePhi1`, `spatialProfilePhi2`, and `spatialProfilePhi`,
critical regularity `criticalRegularity` ($l^*(n) = \frac{n}{2} - 1$), whole-space profile
approximation and norm decay estimates (including uniform-in-`l` versions on `Set.Icc 0 L`), and
repaired asymptotic profile theorems in the diffusive, wave-like, and critical regimes
(`arXiv:2104.08468`, Sections 4.3--4.4, proving repaired Theorems 1.1--1.3 under standard Lean
axioms).

## Main declarations

- **Combined and spatial asymptotic profiles**: `profilePhi`, `profilePhi_def`, `profilePhi_apply`,
  `memLp_profilePhi`, `profilePhiLp`, `profilePhiLp_def`, `profilePhiLp_eq_add`,
  `coeFn_profilePhiLp`, `spatialProfilePhi1`, `spatialProfilePhi2`, `spatialProfilePhi`,
  `spatialProfilePhi_eq_add`, `norm_plateSolution_sub_spatialProfilePhi1`,
  `norm_plateSolution_sub_spatialProfilePhi2`, `norm_plateSolution_sub_spatialProfilePhi`,
  `criticalRegularity`, `criticalRegularity_def`, `criticalRegularity_apply`.
- **Whole-space profile estimates**: `lemma_profile_phi_approx_uniform`,
  `lemma_profile_phi_approx`, `lemma_profilePhi1_decay`, `lemma_profilePhi2_decay_yNorm`,
  `lemma_profilePhi2_decay`, `profilePhi_decay_uniform`, `profilePhi_decay`.
- **Asymptotic profile approximation theorems**: `fourierSol_sub_profilePhi1_decay`,
  `fourierSol_sub_profilePhi2_decay`, `theorem_diffusive_profile_high_reg`,
  `theorem_diffusive_profile_low_reg`, `theorem_diffusive_profile`,
  `theorem_wavelike_profile_high_reg`, `theorem_wavelike_profile_low_reg`,
  `theorem_wavelike_profile`, `theorem_critical_profile`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Combined profile $\varphi = \varphi_1 + \varphi_2$ (`main.tex:234, 1386`), spatial inverse
    Fourier profiles (`main.tex:204, 220, 231`), and critical regularity $l^*(n) := \frac{n}{2}-1$
    (`main.tex:240, 1635`): `profilePhi`, `profilePhiLp`, `spatialProfilePhi1`,
    `spatialProfilePhi2`, `spatialProfilePhi`, `criticalRegularity`.
  - Lemma 4.3 (``, lines 1397--1511) and `\eqref{28}` (line 1605):
    `lemma_profile_phi_approx_uniform`, `lemma_profile_phi_approx`.
  - Lemma 4.4 (``, lines 1516--1553): `lemma_profilePhi1_decay`.
  - Lemma 4.5 (``, lines 1556--1595) and combined bound (line 1623):
    `lemma_profilePhi2_decay_yNorm`, `lemma_profilePhi2_decay`, `profilePhi_decay_uniform`,
    `profilePhi_decay`.
  - Intermediate difference bounds `\eqref{29}` and `\eqref{30}` (lines 1610--1621):
    `fourierSol_sub_profilePhi1_decay`, `fourierSol_sub_profilePhi2_decay`.
  - Theorems 1.1 (``, lines 203--211, 1638--1651), 1.2 (``, lines 219--227,
    1653--1661), and 1.3 (``, lines 229--235, 1663--1665):
    `theorem_diffusive_profile_high_reg`, `theorem_diffusive_profile_low_reg`,
    `theorem_diffusive_profile`, `theorem_wavelike_profile_high_reg`,
    `theorem_wavelike_profile_low_reg`, `theorem_wavelike_profile`, `theorem_critical_profile`.

## Formalization Notes

- Theorems 1.1, 1.2, and 1.3 (`main.tex:206-207, 222-223, 231`) write $C I_{0,l}^2$ on the
  right-hand side of the $L^2$ norm bounds instead of $C I_{0,l}$, omitting the square root on
  $I_{0,l}^2$ when passing from the squared Fourier $L^2$ bounds `\eqref{28}`--`\eqref{30}` via
  Plancherel's theorem (whereas Theorems 1.4--1.6 in `main.tex:245, 253, 262` correctly write
  $C I_{0,l}$). By homogeneity in $(u_0, u_1)$, the $I_{0,l}^2$ form fails as
  $(u_0, u_1) = (\lambda v_0, \lambda v_1)$ with $\lambda \to 0^+$; all three theorems are stated
  and proved here in their sharp linear-in-$I_{0,l}$ form.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_08468

/-! ### Combined asymptotic profile, spatial inverse-Fourier profiles, and Plancherel bridges -/

/-- Combined Fourier-space asymptotic profile $\varphi(t, \xi) = \varphi_1(t, \xi) +
\varphi_2(t, \xi)$ of the logarithmic-Laplacian plate equation. -/
def profilePhi {n : ℕ} (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ +
    profilePhi2 u₀ u₁ t ξ

/-- Function-level unfolding of `profilePhi`. -/
theorem profilePhi_def {n : ℕ} (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    profilePhi u₀ u₁ = fun t ξ ↦
      profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ +
        profilePhi2 u₀ u₁ t ξ := by rfl

/-- Pointwise evaluation of `profilePhi` as `profilePhi1 + profilePhi2`. -/
@[simp, grind =]
theorem profilePhi_apply {n : ℕ} (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    profilePhi u₀ u₁ t ξ =
      profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ +
        profilePhi2 u₀ u₁ t ξ := by rfl

/-- For `1 ≤ n` and `n / 4 < t`, the combined profile `profilePhi u₀ u₁ t` belongs to `L²(ℝⁿ)`. -/
theorem memLp_profilePhi {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) : MemLp (profilePhi u₀ u₁ t) 2 volume := by
  have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le
  exact (memLp_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht).add (memLp_profilePhi2 u₀ u₁ ht0)

/-- The combined Fourier-space profile packaged in `Lp ℂ 2 volume` for `1 ≤ n` and `n / 4 < t`. -/
def profilePhiLp {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht +
    profilePhi2Lp u₀ u₁ ((div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le)

/-- Function-level unfolding of `profilePhiLp`. -/
theorem profilePhiLp_def {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : (n : ℝ) / 4 < t) :
    (fun u₀ u₁ ↦ profilePhiLp hn u₀ u₁ ht) =
      fun (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ↦
        profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
          (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht +
          profilePhi2Lp u₀ u₁ ((div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le) := by rfl

/-- Decomposition of `profilePhiLp` into `profilePhi1Lp + profilePhi2Lp`. -/
@[simp, grind =]
theorem profilePhiLp_eq_add {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    profilePhiLp hn u₀ u₁ ht =
      profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht +
        profilePhi2Lp u₀ u₁ ((div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le) := by rfl

/-- Almost-everywhere evaluation of `profilePhiLp`. -/
theorem coeFn_profilePhiLp {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    (⇑(profilePhiLp hn u₀ u₁ ht) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      profilePhi u₀ u₁ t := by
  let ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le
  let p1 := profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht
  let p2 := profilePhi2Lp u₀ u₁ ht0
  rw [profilePhiLp_eq_add]
  filter_upwards [Lp.coeFn_add p1 p2, coeFn_profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht, coeFn_profilePhi2Lp u₀ u₁ ht0] with ξ hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, profilePhi_apply]

/-- Spatial diffusive asymptotic profile $\mathcal{F}^{-1}_{\xi \to x}(\varphi_1(t, \xi))$ in
`Lp ℂ 2 volume` for `1 ≤ n` and `n / 4 < t`. -/
def spatialProfilePhi1 {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (paperFourierLp n).symm
    (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht)

/-- Spatial wave-like asymptotic profile $\mathcal{F}^{-1}_{\xi \to x}(\varphi_2(t, \xi))$ in
`Lp ℂ 2 volume` for `0 ≤ t`. -/
def spatialProfilePhi2 {n : ℕ} (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ ht)

/-- Spatial combined asymptotic profile $\mathcal{F}^{-1}_{\xi \to x}(\varphi(t, \xi))$ in
`Lp ℂ 2 volume` for `1 ≤ n` and `n / 4 < t`. -/
def spatialProfilePhi {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (paperFourierLp n).symm (profilePhiLp hn u₀ u₁ ht)

/-- Unfolding of `spatialProfilePhi1` via the inverse `L²` Fourier equivalence. -/
theorem spatialProfilePhi1_def {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    spatialProfilePhi1 hn u₀ u₁ ht = (paperFourierLp n).symm
      (profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht) := by rfl

/-- Unfolding of `spatialProfilePhi2` via the inverse `L²` Fourier equivalence. -/
theorem spatialProfilePhi2_def {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    spatialProfilePhi2 u₀ u₁ ht = (paperFourierLp n).symm (profilePhi2Lp u₀ u₁ ht) := by rfl

/-- Unfolding of `spatialProfilePhi` via the inverse `L²` Fourier equivalence. -/
theorem spatialProfilePhi_def {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    spatialProfilePhi hn u₀ u₁ ht = (paperFourierLp n).symm (profilePhiLp hn u₀ u₁ ht) := by rfl

/-- Fourier transform of `spatialProfilePhi1`. -/
@[simp, grind =]
theorem paperFourierLp_spatialProfilePhi1 {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    paperFourierLp n (spatialProfilePhi1 hn u₀ u₁ ht) =
      profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht := by
  rw [spatialProfilePhi1_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Fourier transform of `spatialProfilePhi2`. -/
@[simp, grind =]
theorem paperFourierLp_spatialProfilePhi2 {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    paperFourierLp n (spatialProfilePhi2 u₀ u₁ ht) = profilePhi2Lp u₀ u₁ ht := by
  rw [spatialProfilePhi2_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Fourier transform of `spatialProfilePhi`. -/
@[simp, grind =]
theorem paperFourierLp_spatialProfilePhi {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    paperFourierLp n (spatialProfilePhi hn u₀ u₁ ht) = profilePhiLp hn u₀ u₁ ht := by
  rw [spatialProfilePhi_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The combined spatial profile equals the sum of the diffusive and wave-like spatial profiles. -/
@[grind =]
theorem spatialProfilePhi_eq_add {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    spatialProfilePhi hn u₀ u₁ ht = spatialProfilePhi1 hn u₀ u₁ ht +
      spatialProfilePhi2 u₀ u₁ ((div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans ht.le) := by
  rw [spatialProfilePhi_def, profilePhiLp_eq_add, map_add, ← spatialProfilePhi1_def,
    ← spatialProfilePhi2_def]

private lemma norm_sub_symm_paperFourierLp {n : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : (⇑g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] φ) :
    ‖f - (paperFourierLp n).symm g‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n f ξ - φ ξ‖ ^ 2) := by
  have hsub : f - (paperFourierLp n).symm g =
      (paperFourierLp n).symm (paperFourierLp n f - g) := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have hint : ‖paperFourierLp n f - g‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n f ξ - φ ξ‖ ^ 2 := by
    rw [← integral_norm_sq_eq_norm_sq (paperFourierLp n f - g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (paperFourierLp n f) g, hg] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [hsub, norm_paperFourierLp_symm, ← Real.sqrt_sq (norm_nonneg (paperFourierLp n f - g)), hint]

/-- Plancherel identity expressing `‖plateSolution u₀ u₁ t - spatialProfilePhi1 ...‖` in terms of
the Fourier-space `L²` error integral. -/
theorem norm_plateSolution_sub_spatialProfilePhi1 {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    ‖plateSolution u₀ u₁ t - spatialProfilePhi1 hn u₀ u₁ ht‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
        profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
          (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) := by
  rw [spatialProfilePhi1_def]
  exact norm_sub_symm_paperFourierLp (plateSolution u₀ u₁ t) _
    (coeFn_profilePhi1Lp hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
      (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht)

/-- Plancherel identity expressing `‖plateSolution u₀ u₁ t - spatialProfilePhi2 ...‖` in terms of
the Fourier-space `L²` error integral. -/
theorem norm_plateSolution_sub_spatialProfilePhi2 {n : ℕ}
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    ‖plateSolution u₀ u₁ t - spatialProfilePhi2 u₀ u₁ ht‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2) := by
  rw [spatialProfilePhi2_def]
  exact norm_sub_symm_paperFourierLp (plateSolution u₀ u₁ t) _ (coeFn_profilePhi2Lp u₀ u₁ ht)

/-- Plancherel identity expressing `‖plateSolution u₀ u₁ t - spatialProfilePhi ...‖` in terms of
the Fourier-space `L²` error integral. -/
theorem norm_plateSolution_sub_spatialProfilePhi {n : ℕ} (hn : 1 ≤ n)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ}
    (ht : (n : ℝ) / 4 < t) :
    ‖plateSolution u₀ u₁ t - spatialProfilePhi hn u₀ u₁ ht‖ = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) := by
  rw [spatialProfilePhi_def]
  exact norm_sub_symm_paperFourierLp (plateSolution u₀ u₁ t) _ (coeFn_profilePhiLp hn u₀ u₁ ht)

/-- Critical regularity exponent $l^*(n) = \frac{n}{2} - 1$ separating the diffusive-like,
critical, and wave-like asymptotic profile regimes. -/
def criticalRegularity (n : ℕ) : ℝ := (n : ℝ) / 2 - 1

/-- Function-level unfolding of `criticalRegularity`. -/
theorem criticalRegularity_def : criticalRegularity = fun n : ℕ ↦ (n : ℝ) / 2 - 1 := by rfl

/-- Evaluation of `criticalRegularity n`. -/
@[simp, grind =]
theorem criticalRegularity_apply (n : ℕ) : criticalRegularity n = (n : ℝ) / 2 - 1 := by rfl

/-! ### Private scalar, norm, and integral helpers -/

private lemma norm_add_two_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])

private lemma norm_sub_two_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_two_sq_le a (-b)

private lemma exp_neg_mul_le_rpow_neg {c ν t : ℝ} (hc : 0 < c) (hν : 0 < ν) (ht : 0 < t) :
    Real.exp (-c * t) ≤ (ν / (c * Real.exp 1)) ^ ν * t ^ (-ν) := by
  have h1 := rpow_mul_exp_neg_le hν (mul_nonneg hc.le ht.le)
  rw [Real.mul_rpow hc.le ht.le, show -(c * t) = -c * t by ring] at h1
  have hdiv : (ν / (c * Real.exp 1)) ^ ν = c ^ (-ν) * (ν / Real.exp 1) ^ ν := by
    rw [show ν / (c * Real.exp 1) = c⁻¹ * (ν / Real.exp 1) by ring,
      Real.mul_rpow (inv_nonneg.2 hc.le) (by positivity), Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  rw [hdiv]
  refine le_of_mul_le_mul_left (h1.trans_eq ?_)
    (mul_pos (Real.rpow_pos_of_pos hc ν) (Real.rpow_pos_of_pos ht ν))
  have hc_inv : c ^ (-ν) * c ^ ν = 1 := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  have ht_inv : t ^ (-ν) * t ^ ν = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  linear_combination (-(ν / Real.exp 1) ^ ν * (t ^ (-ν) * t ^ ν)) * hc_inv -
    (ν / Real.exp 1) ^ ν * ht_inv

private lemma sq_mul_exp_neg_mul_le_rpow_neg {c ν t : ℝ} (hc : 0 < c) (hν : 0 < ν) (ht : 0 < t) :
    t ^ 2 * Real.exp (-c * t) ≤ ((ν + 2) / (c * Real.exp 1)) ^ (ν + 2) * t ^ (-ν) := by
  have h1 := exp_neg_mul_le_rpow_neg hc (show 0 < ν + 2 by linarith) ht
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg t)).trans_eq ?_
  have ht_pow : t ^ 2 * t ^ (-(ν + 2)) = t ^ (-ν) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
  linear_combination ((ν + 2) / (c * Real.exp 1)) ^ (ν + 2) * ht_pow

private lemma profilePhi2_lowFreq_rpow_le {n : ℕ} {ν B : ℝ} (hν : 0 < ν)
    (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hF : ‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2 ≤ B) {t : ℝ} (ht : 0 < t) :
    (∫ ξ in {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      2 * ((ν / (1 * Real.exp 1)) ^ ν + ((ν + 2) / (1 * Real.exp 1)) ^ (ν + 2)) * B *
        t ^ (-ν) := by
  let K0 : ℝ := (ν / (1 * Real.exp 1)) ^ ν
  let K2 : ℝ := ((ν + 2) / (1 * Real.exp 1)) ^ (ν + 2)
  have he0 : Real.exp (-t) ≤ K0 * t ^ (-ν) := by
    simpa only [neg_one_mul] using exp_neg_mul_le_rpow_neg one_pos hν ht
  have he2 : t ^ 2 * Real.exp (-t) ≤ K2 * t ^ (-ν) := by
    simpa only [neg_one_mul] using sq_mul_exp_neg_mul_le_rpow_neg one_pos hν ht
  have hstep : 2 * t ^ 2 * Real.exp (-t) * ‖paperFourierLp n u₁‖ ^ 2 +
      2 * Real.exp (-t) * ‖paperFourierLp n u₀‖ ^ 2 ≤
      2 * (Real.exp (-t) + t ^ 2 * Real.exp (-t)) *
        (‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2) := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos (-t)).le)
      (sq_nonneg ‖paperFourierLp n u₀‖),
      mul_nonneg (Real.exp_pos (-t)).le (sq_nonneg ‖paperFourierLp n u₁‖)]
  have hK : 0 ≤ (K0 + K2) * t ^ (-ν) :=
    mul_nonneg (add_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg ht.le _)
  have hprod : 2 * (Real.exp (-t) + t ^ 2 * Real.exp (-t)) *
      (‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2) ≤ 2 * ((K0 + K2) * t ^ (-ν)) * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) zero_le_two) hF
      (by positivity) (mul_nonneg zero_le_two hK)
  exact ((profilePhi2_lowFreq_decay_fourier u₀ u₁ ht.le).trans hstep).trans
    (hprod.trans_eq (by dsimp only [K0, K2]; ring))

private lemma sqrt_mul_sq_rpow_le {J K I t β : ℝ} (hK : 0 ≤ K) (hI : 0 ≤ I) (ht : 0 < t)
    (hJ : J ≤ K * I ^ 2 * t ^ (2 * β)) : Real.sqrt J ≤ Real.sqrt K * I * t ^ β := by
  have hpow : t ^ (2 * β) = (t ^ β) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ β) 2, ← Real.rpow_mul ht.le]; congr 1; ring
  calc Real.sqrt J
    _ ≤ Real.sqrt (K * (I * t ^ β) ^ 2) := Real.sqrt_le_sqrt (hJ.trans_eq (by rw [hpow]; ring))
    _ = Real.sqrt K * Real.sqrt ((I * t ^ β) ^ 2) := Real.sqrt_mul hK _
    _ = Real.sqrt K * I * t ^ β := by
      rw [Real.sqrt_sq (mul_nonneg hI (Real.rpow_nonneg ht.le _)), mul_assoc]

private lemma sqrt_sum_rpow_le {J C₀ I t β p q : ℝ} (hC₀ : 0 < C₀) (hI : 0 ≤ I) (ht1 : 1 ≤ t)
    (hp : p ≤ 2 * β) (hq : q ≤ 2 * β) (hJ : J ≤ C₀ * I ^ 2 * (t ^ p + t ^ q)) :
    Real.sqrt J ≤ Real.sqrt (2 * C₀) * I * t ^ β := by
  have hsum : t ^ p + t ^ q ≤ 2 * t ^ (2 * β) := by
    linarith [Real.rpow_le_rpow_of_exponent_le ht1 hp, Real.rpow_le_rpow_of_exponent_le ht1 hq]
  exact sqrt_mul_sq_rpow_le (by positivity) hI (lt_of_lt_of_le zero_lt_one ht1)
    (hJ.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₀.le (sq_nonneg I))).trans_eq
      (by ring)))

private lemma fourier_sqrt_sum_rpow_le (n : ℕ) {J C₀ I t β p q : ℝ} (hC₀ : 0 < C₀) (hI : 0 ≤ I)
    (ht1 : 1 ≤ t) (hp : p ≤ 2 * β) (hq : q ≤ 2 * β) (hJ : J ≤ C₀ * I ^ 2 * (t ^ p + t ^ q)) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt J ≤
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀)) * I * t ^ β :=
  (mul_le_mul_of_nonneg_left (sqrt_sum_rpow_le hC₀ hI ht1 hp hq hJ) (by positivity)).trans_eq
    (by ring)

private lemma paperFourierLp_norm_sq_le_yNormSq {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hf : MemY δ f) :
    ‖paperFourierLp n f‖ ^ 2 ≤ yNormSq δ f := by
  rw [norm_paperFourierLp_sq]; exact two_pi_pow_mul_norm_sq_le_yNormSq hδ hf

private lemma l1Norm_sq_add_le_initialDataNorm_sq {n : ℕ} (l : ℝ)
    {u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ))
    (hu₁ : MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)) :
    l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
      l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 ≤ initialDataNorm l u₀ u₁ ^ 2 := by
  have h0 := pow_le_pow_left₀ (l1Norm_nonneg _) (l1Norm_le_l1WeightedNorm hu₀) 2
  have h1 := pow_le_pow_left₀ (l1Norm_nonneg _) (l1Norm_le_l1WeightedNorm hu₁) 2
  linarith [initialDataNorm_sq l u₀ u₁, yNormSq_nonneg (l + 1) u₀, yNormSq_nonneg l u₁]

private lemma integrable_norm_sq_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun ξ ↦ ‖f ξ - g ξ‖ ^ 2) := (hf.sub hg).norm.integrable_sq

private lemma integral_le_const_mul_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ} (hf : Integrable f μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (hpw : ∀ ξ, f ξ ≤ c₁ * g₁ ξ + c₂ * g₂ ξ) :
    (∫ ξ, f ξ ∂μ) ≤ c₁ * (∫ ξ, g₁ ξ ∂μ) + c₂ * (∫ ξ, g₂ ξ ∂μ) := by
  have hi : Integrable (fun ξ ↦ c₁ * g₁ ξ + c₂ * g₂ ξ) μ :=
    (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  exact (integral_mono hf hi hpw).trans_eq ((integral_add (hg₁.const_mul c₁)
    (hg₂.const_mul c₂)).trans (congrArg₂ (· + ·) (integral_const_mul c₁ g₁)
      (integral_const_mul c₂ g₂)))

private lemma integral_le_const_mul_add3 {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ c₃ : ℝ} (hf : Integrable f μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (hg₃ : Integrable g₃ μ)
    (hpw : ∀ ξ, f ξ ≤ c₁ * g₁ ξ + c₂ * g₂ ξ + c₃ * g₃ ξ) :
    (∫ ξ, f ξ ∂μ) ≤ c₁ * (∫ ξ, g₁ ξ ∂μ) + c₂ * (∫ ξ, g₂ ξ ∂μ) + c₃ * (∫ ξ, g₃ ξ ∂μ) := by
  have hi12 : Integrable (fun ξ ↦ c₁ * g₁ ξ + c₂ * g₂ ξ) μ :=
    (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  exact (integral_mono hf (hi12.add (hg₃.const_mul c₃)) hpw).trans_eq
    (((integral_add hi12 (hg₃.const_mul c₃)).trans
      (congrArg₂ (· + ·) (integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂))
        (integral_const_mul c₃ g₃))).trans
      (congrArg (· + c₃ * ∫ ξ, g₃ ξ ∂μ) (congrArg₂ (· + ·) (integral_const_mul c₁ g₁)
        (integral_const_mul c₂ g₂))))

private lemma measurableSet_norm_le {n : ℕ} (R : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R} :=
  measurableSet_le (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable measurable_const

private lemma measurableSet_norm_ge {n : ℕ} (R : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖} :=
  measurableSet_le measurable_const (continuous_norm (E := EuclideanSpace ℝ (Fin n))).measurable

private lemma measurableSet_norm_Icc {n : ℕ} (r₁ r₂ : ℝ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} :=
  (measurableSet_norm_ge r₁).inter (measurableSet_norm_le r₂)

private lemma integral_le_two_zones {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ ξ, 0 ≤ f ξ) (R : ℝ) :
    (∫ ξ, f ξ) ≤ (∫ ξ in {ξ | ‖ξ‖ ≤ R}, f ξ) + (∫ ξ in {ξ | R ≤ ‖ξ‖}, f ξ) := by
  have hi1 := hf.indicator (measurableSet_norm_le R)
  have hi2 := hf.indicator (measurableSet_norm_ge R)
  refine (integral_mono hf (hi1.add hi2) fun ξ ↦ ?_).trans_eq ((integral_add hi1 hi2).trans
    (congrArg₂ (· + ·) (integral_indicator (measurableSet_norm_le R))
      (integral_indicator (measurableSet_norm_ge R))))
  change f ξ ≤ {ξ | ‖ξ‖ ≤ R}.indicator f ξ + {ξ | R ≤ ‖ξ‖}.indicator f ξ
  rcases le_total ‖ξ‖ R with hle | hge
  · rw [indicator_of_mem (s := {ξ | ‖ξ‖ ≤ R}) hle]
    linarith [indicator_nonneg (s := {ξ | R ≤ ‖ξ‖}) (fun x _ ↦ hf_nn x) ξ]
  · rw [indicator_of_mem (s := {ξ | R ≤ ‖ξ‖}) hge]
    linarith [indicator_nonneg (s := {ξ | ‖ξ‖ ≤ R}) (fun x _ ↦ hf_nn x) ξ]

private lemma integral_le_three_zones {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ ξ, 0 ≤ f ξ) (r₁ r₂ : ℝ) :
    (∫ ξ, f ξ) ≤ (∫ ξ in {ξ | ‖ξ‖ ≤ r₁}, f ξ) +
      (∫ ξ in {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, f ξ) + (∫ ξ in {ξ | r₂ ≤ ‖ξ‖}, f ξ) := by
  have hi1 := hf.indicator (measurableSet_norm_le r₁)
  have hi2 := hf.indicator (measurableSet_norm_Icc r₁ r₂)
  have hi3 := hf.indicator (measurableSet_norm_ge r₂)
  refine (integral_mono hf ((hi1.add hi2).add hi3) fun ξ ↦ ?_).trans_eq
    (((integral_add (hi1.add hi2) hi3).trans
      (congrArg₂ (· + ·) (integral_add hi1 hi2)
        (integral_indicator (measurableSet_norm_ge r₂)))).trans
      (congrArg (· + ∫ ξ in {ξ | r₂ ≤ ‖ξ‖}, f ξ) (congrArg₂ (· + ·)
        (integral_indicator (measurableSet_norm_le r₁))
        (integral_indicator (measurableSet_norm_Icc r₁ r₂)))))
  change f ξ ≤ {ξ | ‖ξ‖ ≤ r₁}.indicator f ξ +
    {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}.indicator f ξ + {ξ | r₂ ≤ ‖ξ‖}.indicator f ξ
  have hnn1 := indicator_nonneg (s := {ξ | ‖ξ‖ ≤ r₁}) (fun x _ ↦ hf_nn x) ξ
  have hnn2 := indicator_nonneg (s := {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}) (fun x _ ↦ hf_nn x) ξ
  have hnn3 := indicator_nonneg (s := {ξ | r₂ ≤ ‖ξ‖}) (fun x _ ↦ hf_nn x) ξ
  rcases le_or_gt ‖ξ‖ r₁ with h1 | h1
  · rw [indicator_of_mem (s := {ξ | ‖ξ‖ ≤ r₁}) h1]; linarith
  · rcases le_total ‖ξ‖ r₂ with h2 | h2
    · rw [indicator_of_mem (s := {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}) ⟨h1.le, h2⟩]; linarith
    · rw [indicator_of_mem (s := {ξ | r₂ ≤ ‖ξ‖}) h2]; linarith

/-! ### Whole-space profile approximation and norm decay estimates -/

/-- Uniform-in-`l` whole-space approximation of $\hat{u}(t, \xi)$ by $\varphi = \varphi_1 +
\varphi_2$ over `l ∈ Set.Icc 0 L`: the constant `C` and threshold `T₀` depend only on `n` and `L`.
-/
theorem lemma_profile_phi_approx_uniform {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
            C * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 := by
  obtain ⟨C_low, hC_low, T_low, _, hlow⟩ := proposition_lowFrequency_le hn
  obtain ⟨C_hi, hC_hi, hhi⟩ := proposition_highFrequency_uniform n hL
  obtain ⟨C_tail, hC_tail, T_tail, _, htail⟩ := profilePhi1_tail_decay_rpow hn
  let ν : ℝ := ((n : ℝ) + 2) / 2
  have hν : 0 < ν := by positivity
  let K_e0 : ℝ := (ν / (1 * Real.exp 1)) ^ ν
  let K_e2 : ℝ := ((ν + 2) / (1 * Real.exp 1)) ^ (ν + 2)
  let K_m0 : ℝ := (ν / (cDelta * Real.exp 1)) ^ ν
  let K_m2 : ℝ := ((ν + 2) / (cDelta * Real.exp 1)) ^ (ν + 2)
  have hcD : 0 < cDelta := cDelta_pos
  let C_tot : ℝ := 2 * C_low + 6 * C_tail + 12 * (K_e0 + K_e2) + 6 * (K_m0 + K_m2) + 2 * C_hi
  let T₀ : ℝ := max (max T_low T_tail) ((n : ℝ) / 4 + 1)
  have hT₀ : (n : ℝ) / 4 < T₀ := by linarith [le_max_right (max T_low T_tail) ((n : ℝ) / 4 + 1)]
  refine ⟨C_tot, by positivity, T₀, hT₀, fun l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have hl0 : 0 ≤ l := hl.1
  have ht_low : T_low ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_tail : T_tail ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₀ ht
  have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) (by norm_num)) ht_n4
  have ht0 : 0 ≤ t := ht_pos.le
  have hη_lt : freqEta < Real.sqrt (Real.exp 1 - 1) :=
    freqEta_lt_freqDelta.trans freqDelta_lt_sqrt_exp_sub_one
  have hm_u : MemLp (fun ξ ↦ paperFourierLp n (plateSolution u₀ u₁ t) ξ) 2 volume :=
    Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))
  have hm_1 := memLp_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
    (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht_n4
  have hm_2 := memLp_profilePhi2 u₀ u₁ ht0
  have hi_lhs := integrable_norm_sq_sub hm_u (memLp_profilePhi hn u₀ u₁ ht_n4)
  have hi_u := hm_u.norm.integrable_sq
  have hi_1 := hm_1.norm.integrable_sq
  have hi_2 := hm_2.norm.integrable_sq
  have hz := integral_le_three_zones hi_lhs (fun _ ↦ sq_nonneg _)
    freqEta (Real.sqrt (Real.exp 1 - 1))
  have hz1 : (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
      2 * (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
        profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
          (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) +
      2 * (∫ ξ in {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) := by
    have hstep := integral_le_const_mul_add (μ := volume.restrict {ξ | ‖ξ‖ ≤ freqEta})
      (c₁ := 2) (c₂ := 2) hi_lhs.integrableOn (integrable_norm_sq_sub hm_u hm_1).integrableOn
      hi_2.integrableOn fun ξ ↦ by rw [profilePhi_apply, ← sub_sub]; exact norm_sub_two_sq_le _ _
    have hsub := setIntegral_mono_set (s := {ξ | ‖ξ‖ ≤ freqEta})
      (t := {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}) hi_2.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hξ ↦ hξ.trans hη_lt.le)
    linarith
  have hz2 : (∫ ξ in {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
      2 * (∫ ξ in {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) +
      4 * (∫ ξ in {ξ | freqEta ≤ ‖ξ‖}, ‖profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) +
      4 * (∫ ξ in {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) := by
    have hstep := integral_le_const_mul_add3
      (μ := volume.restrict {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)})
      (c₁ := 2) (c₂ := 4) (c₃ := 4) hi_lhs.integrableOn hi_u.integrableOn hi_1.integrableOn
      hi_2.integrableOn fun ξ ↦ by
        rw [profilePhi_apply]
        linarith [norm_sub_two_sq_le (paperFourierLp n (plateSolution u₀ u₁ t) ξ)
            (profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
              (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ + profilePhi2 u₀ u₁ t ξ),
          norm_add_two_sq_le (profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
            (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ) (profilePhi2 u₀ u₁ t ξ)]
    have hs1 := setIntegral_mono_set (s := {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)})
      (t := {ξ | freqEta ≤ ‖ξ‖}) hi_1.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hξ ↦ hξ.1)
    have hs2 := setIntegral_mono_set (s := {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)})
      (t := {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}) hi_2.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hξ ↦ hξ.2)
    linarith
  have hz3 : (∫ ξ in {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
      2 * (∫ ξ in {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2) +
      2 * (∫ ξ in {ξ | freqEta ≤ ‖ξ‖}, ‖profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) := by
    have hstep := integral_le_const_mul_add
      (μ := volume.restrict {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖})
      (c₁ := 2) (c₂ := 2) hi_lhs.integrableOn (integrable_norm_sq_sub hm_u hm_2).integrableOn
      hi_1.integrableOn fun ξ ↦ by
        rw [profilePhi_apply, add_comm, ← sub_sub]; exact norm_sub_two_sq_le _ _
    have hsub := setIntegral_mono_set (s := {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖})
      (t := {ξ | freqEta ≤ ‖ξ‖}) hi_1.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hξ ↦ hη_lt.le.trans hξ)
    linarith
  have hI_sq := initialDataNorm_sq l u₀ u₁
  have hI_L1 : l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
      l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 ≤
      initialDataNorm l u₀ u₁ ^ 2 := by
    linarith [yNormSq_nonneg (l + 1) u₀, yNormSq_nonneg l u₁]
  have hI_Y : yNormSq (l + 1) u₀ + yNormSq l u₁ ≤ initialDataNorm l u₀ u₁ ^ 2 := by
    linarith [sq_nonneg (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)),
      sq_nonneg (l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ))]
  have hI_F : ‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2 ≤
      initialDataNorm l u₀ u₁ ^ 2 :=
    (add_le_add (paperFourierLp_norm_sq_le_yNormSq (by linarith) hu₀Y)
      (paperFourierLp_norm_sq_le_yNormSq hl0 hu₁Y)).trans hI_Y
  have hb1 : (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
        profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
          (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
      C_low * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν) := by
    have h := hlow u₀ u₁ hu₀L hu₁L t ht_low
    rw [show -((n : ℝ) + 2) / 2 = -ν by dsimp only [ν]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI_L1 hC_low.le) (Real.rpow_nonneg ht0 _))
  have hb2 : (∫ ξ in {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      C_hi * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3)) :=
    (hhi l hl u₀ u₁ hu₀Y hu₁Y t ht_pos).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI_Y hC_hi.le) (Real.rpow_nonneg ht0 _))
  have hb3 : (∫ ξ in {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      2 * (K_e0 + K_e2) * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν) :=
    profilePhi2_lowFreq_rpow_le hν u₀ u₁ hI_F ht_pos
  have hb4 : (∫ ξ in {ξ | freqEta ≤ ‖ξ‖}, ‖profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
      C_tail * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν) := by
    have h := htail _ _ (memL1Weighted_iff.1 hu₀L).1 (memL1Weighted_iff.1 hu₁L).1 t ht_tail
    rw [show -((n : ℝ) + 2) / 2 = -ν by dsimp only [ν]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l1Norm_sq_add_le_initialDataNorm_sq l hu₀L hu₁L) hC_tail.le)
      (Real.rpow_nonneg ht0 _))
  have hb5 : (∫ ξ in {ξ | freqEta ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)},
        ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
      3 * (K_m0 + K_m2) * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν) := by
    have hm0 := exp_neg_mul_le_rpow_neg hcD hν ht_pos
    have hm2 := sq_mul_exp_neg_mul_le_rpow_neg hcD hν ht_pos
    have h1 : (1 + t ^ 2) * Real.exp (-cDelta * t) ≤ (K_m0 + K_m2) * t ^ (-ν) := by
      linarith [show (1 + t ^ 2) * Real.exp (-cDelta * t) =
        Real.exp (-cDelta * t) + t ^ 2 * Real.exp (-cDelta * t) by ring]
    have hK_nn : 0 ≤ (K_m0 + K_m2) * t ^ (-ν) :=
      mul_nonneg (add_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg ht0 _)
    have hprod : 3 * (1 + t ^ 2) * Real.exp (-cDelta * t) *
        (‖paperFourierLp n u₀‖ ^ 2 + ‖paperFourierLp n u₁‖ ^ 2) ≤
        3 * ((K_m0 + K_m2) * t ^ (-ν)) * initialDataNorm l u₀ u₁ ^ 2 := by
      rw [mul_assoc 3]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hI_F
        (by positivity) (mul_nonneg (by norm_num) hK_nn)
    exact (midFrequency_decay u₀ u₁ ht0).trans (hprod.trans_eq (by ring))
  have hC_lo : 0 ≤ 2 * C_low + 6 * C_tail + 12 * (K_e0 + K_e2) + 6 * (K_m0 + K_m2) := by positivity
  have hnn1 := mul_nonneg (by positivity : 0 ≤ 2 * C_hi)
    (mul_nonneg (sq_nonneg (initialDataNorm l u₀ u₁)) (Real.rpow_nonneg ht0 (-ν)))
  have hnn2 := mul_nonneg hC_lo
    (mul_nonneg (sq_nonneg (initialDataNorm l u₀ u₁)) (Real.rpow_nonneg ht0 (-(l + 3))))
  rw [show t ^ (-((n : ℝ) + 2) / 2) = t ^ (-ν) by congr 1; dsimp only [ν]; ring]
  linarith [show C_tot * (t ^ (-ν) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 =
    (2 * C_low + 6 * C_tail + 12 * (K_e0 + K_e2) + 6 * (K_m0 + K_m2)) *
      (initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν)) +
    (2 * C_hi) * (initialDataNorm l u₀ u₁ ^ 2 * t ^ (-ν)) +
    (2 * C_low + 6 * C_tail + 12 * (K_e0 + K_e2) + 6 * (K_m0 + K_m2)) *
      (initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3))) +
    (2 * C_hi) * (initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3))) by dsimp only [C_tot]; ring]

/-- Whole-space approximation of the Fourier-transformed solution by the combined profile
$\varphi = \varphi_1 + \varphi_2$: for `1 ≤ n` and `0 ≤ l`, the $L^2(\mathbb{R}^n)$ squared error
between $\hat{u}(t, \xi)$ and $\varphi(t, \xi)$ decays at rate
$O((t^{-(n+2)/2} + t^{-(l+3)}) I_{0,l}^2)$ for large $t$. -/
theorem lemma_profile_phi_approx {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
            C * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 := by
  obtain ⟨C, hC, T₀, hT₀, h⟩ := lemma_profile_phi_approx_uniform hn hl
  exact ⟨C, hC, T₀, hT₀, h l ⟨hl, le_rfl⟩⟩

/-- Optimal two-sided $L^2(\mathbb{R}^n)$ norm bounds for the diffusive profile $\varphi_1(t, \xi)$:
for `1 ≤ n`, $\int_{\mathbb{R}^n} |\varphi_1(t, \xi)|^2\,d\xi$ is bounded below by
$C_1 |P_0 + P_1|^2 t^{-n/2}$ and above by $C_2 (\|u_0\|_1^2 + \|u_1\|_1^2) t^{-n/2}$ for all
sufficiently large $t$. -/
theorem lemma_profilePhi1_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℂ), Integrable u₀ → Integrable u₁ → ∀ t ≥ T₀,
        C₁ * ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * t ^ (-(n : ℝ) / 2) ≤
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ∧
        (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
          C₂ * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) * t ^ (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnp : -1 < (n : ℝ) - 1 := by linarith
  obtain ⟨C_low, hC_low, hlow⟩ := exists_lowFreqIntegral_le hnp
  obtain ⟨C_tail, hC_tail, T_tail, hT_tail, htail⟩ := profilePhi1_tail_decay_rpow hn
  have hω : 0 < MvPolynomial.sphereSurfaceArea n := MvPolynomial.sphereSurfaceArea_pos hn
  have hη_pos : 0 < freqEta := freqEta_pos
  let C₁ : ℝ := MvPolynomial.sphereSurfaceArea n * Real.exp (-2 * kEta) / (n : ℝ)
  let C₂ : ℝ := 2 * MvPolynomial.sphereSurfaceArea n * C_low * (2 : ℝ) ^ (-(n : ℝ) / 2) + C_tail
  let T₀ : ℝ := max (max T_tail (1 / freqEta ^ 2)) ((n : ℝ) / 4 + 1)
  have hT₀ : (n : ℝ) / 4 < T₀ := by
    linarith [le_max_right (max T_tail (1 / freqEta ^ 2)) ((n : ℝ) / 4 + 1)]
  refine ⟨C₁, by positivity, C₂, by positivity, T₀, hT₀, fun u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have ht_tail : T_tail ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_η : 1 / freqEta ^ 2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₀ ht
  have ht1 : 1 ≤ t := by linarith [hT_tail, ht_tail]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht0 : 0 ≤ t := ht_pos.le
  have hint_phi1 := integrable_norm_sq_profilePhi1 hn u₀ u₁ ht_n4
  constructor
  · let R : ℝ := t ^ (-(1 / 2 : ℝ))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
    have hR_sq : R ^ 2 = 1 / t := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul ht0,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one, one_div]
    have hR_le_η : R ≤ freqEta := by
      have hsq_le : R ^ 2 ≤ freqEta ^ 2 := by
        rw [hR_sq, div_le_iff₀ ht_pos]
        have h1 : freqEta ^ 2 * (1 / freqEta ^ 2) = 1 := by field_simp [hη_pos.ne']
        linarith [mul_le_mul_of_nonneg_left ht_η (sq_nonneg freqEta)]
      nlinarith [hR_pos, hη_pos]
    have hlow_pw : ∀ ξ ∈ {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R},
        ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * Real.exp (-2 * kEta) ≤
          ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2 := fun ξ hξ ↦ by
      rw [profilePhi1_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), sq (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
      have hprod : logWeight ξ * shiftedLogWeight ξ ≤ (1 / t) * kEta :=
        mul_le_mul ((logWeight_le_norm_sq ξ).trans ((pow_le_pow_left₀ (norm_nonneg ξ) hξ 2).trans_eq
          hR_sq)) (shiftedLogWeight_le_kEta (hξ.trans hR_le_η))
          (shiftedLogWeight_pos ξ).le (by positivity)
      linarith [(mul_le_mul_of_nonneg_left hprod ht0).trans_eq
        (show t * (1 / t * kEta) = kEta by field_simp [ht_pos.ne'])]
    have hvol : (∫ _ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R}, (1 : ℝ)) =
        MvPolynomial.sphereSurfaceArea n * (t ^ (-(n : ℝ) / 2) / (n : ℝ)) := by
      rw [setIntegral_radial_norm_le_rpow hn (R := R) (fun _ ↦ (1 : ℝ))]
      simp only [mul_one]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_pos.le,
        integral_rpow (Or.inl hnp), show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
        Real.zero_rpow hn_pos.ne', sub_zero, ← Real.rpow_mul ht0,
        show -(1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring]
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦
        ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * Real.exp (-2 * kEta)) {ξ | ‖ξ‖ ≤ R} := by
      rw [show {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R} = Metric.closedBall 0 R by
        ext ξ; simp [Metric.mem_closedBall, dist_zero_right]]
      exact continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R)
    have hstep := (setIntegral_mono_on hconst_int hint_phi1.integrableOn
      (measurableSet_norm_le R) hlow_pw).trans
      (setIntegral_le_integral hint_phi1 (Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hlhs_eq : (∫ _ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R},
          ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * Real.exp (-2 * kEta)) =
        C₁ * ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * t ^ (-(n : ℝ) / 2) := by
      rw [show (fun _ : EuclideanSpace ℝ (Fin n) ↦
          ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * Real.exp (-2 * kEta)) =
          fun _ ↦ (‖fourierMass u₀ + fourierMass u₁‖ ^ 2 * Real.exp (-2 * kEta)) * (1 : ℝ) by
            ext; ring, integral_const_mul, hvol]
      dsimp only [C₁]; ring
    exact hlhs_eq ▸ hstep
  · have hsplit := integral_le_two_zones hint_phi1 (fun _ ↦ sq_nonneg _) freqEta
    have hmass_sq : ‖fourierMass u₀ + fourierMass u₁‖ ^ 2 ≤
        2 * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMass_le_l1Norm u₀) 2,
        pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMass_le_l1Norm u₁) 2,
        norm_add_two_sq_le (fourierMass u₀) (fourierMass u₁)]
    have hball_int : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-2 * t)) {ξ | ‖ξ‖ ≤ freqEta} := by
      rw [show {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta} = Metric.closedBall 0 freqEta by
        ext ξ; simp [Metric.mem_closedBall, dist_zero_right]]
      exact (Continuous.rpow_const (f := fun ξ : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖ξ‖ ^ 2)
        (by fun_prop) fun _ ↦ Or.inl (by positivity)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 freqEta)
    have hlow_bd : (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
        (2 * MvPolynomial.sphereSurfaceArea n * C_low * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
          (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) * t ^ (-(n : ℝ) / 2) := by
      have h1 : (∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
          (2 * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2)) *
            ∫ ξ in {ξ | ‖ξ‖ ≤ freqEta}, (1 + ‖ξ‖ ^ 2) ^ (-2 * t) :=
        (setIntegral_mono_on hint_phi1.integrableOn (hball_int.const_mul _)
          (measurableSet_norm_le freqEta) fun ξ _ ↦
            (norm_sq_profilePhi1_le u₀ u₁ ht0 ξ).trans
              (mul_le_mul_of_nonneg_right hmass_sq (by positivity))).trans_eq
          (integral_const_mul _ _)
      have hrad : (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ freqEta},
            (1 + ‖ξ‖ ^ 2) ^ (-2 * t)) ≤
          MvPolynomial.sphereSurfaceArea n *
            (C_low * ((2 : ℝ) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2))) := by
        rw [setIntegral_radial_norm_le_rpow hn (R := freqEta) (fun r : ℝ ↦ (1 + r ^ 2) ^ (-2 * t))]
        refine mul_le_mul_of_nonneg_left ?_ hω.le
        have hcongr : (∫ r in Set.Icc (0 : ℝ) freqEta, r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-2 * t)) =
            ∫ r in Set.Icc (0 : ℝ) freqEta, (1 + r ^ 2) ^ (-(2 * t)) * r ^ ((n : ℝ) - 1) :=
          setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [neg_mul, mul_comm]
        rw [hcongr]
        have hle2 := hlow (2 * t) (by linarith)
        rw [show -((n : ℝ) - 1 + 1) / 2 = -(n : ℝ) / 2 by ring,
          Real.mul_rpow zero_le_two ht0] at hle2
        exact (setIntegral_Icc_le_lowFreqIntegral hnp freqEta_lt_one.le (2 * t)).trans hle2
      exact h1.trans ((mul_le_mul_of_nonneg_left hrad (by positivity)).trans_eq (by ring))
    have htail_bd : (∫ ξ in {ξ | freqEta ≤ ‖ξ‖}, ‖profilePhi1 u₀ u₁ t ξ‖ ^ 2) ≤
        C_tail * (l1Norm u₀ ^ 2 + l1Norm u₁ ^ 2) * t ^ (-(n : ℝ) / 2) :=
      (htail u₀ u₁ hu₀ hu₁ t ht_tail).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity))
    exact hsplit.trans ((add_le_add hlow_bd htail_bd).trans_eq (by dsimp only [C₂]; ring))

private lemma rpow_div_exp_le_of_le {ν L : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ L + 3) :
    (ν / Real.exp 1) ^ ν ≤ (max 1 ((L + 3) / Real.exp 1)) ^ (L + 3) :=
  (Real.rpow_le_rpow (by positivity)
    ((div_le_div_of_nonneg_right hν₁ (Real.exp_pos 1).le).trans (le_max_right _ _))
    hν₀.le).trans (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hν₁)

private lemma profilePhi2_decay_yNorm_uniform (n : ℕ) (L : ℝ) :
    ∃ C > 0, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
            C * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 1)) := by
  let K₀ : ℝ := (max 1 ((L + 3) / Real.exp 1)) ^ (L + 3)
  have hK₀ : 0 < K₀ :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (L + 3)
  refine ⟨8 * K₀, by positivity, fun l hl u₀ u₁ hu₀ hu₁ t ht ↦ ?_⟩
  have hl0 : 0 ≤ l := hl.1
  have hl1 : 0 < l + 1 := by linarith
  have hK_e0 : ((l + 1) / (1 * Real.exp 1)) ^ (l + 1) ≤ K₀ := by
    simpa only [one_mul] using rpow_div_exp_le_of_le hl1 (by linarith [hl.2])
  have hK_e2 : ((l + 1 + 2) / (1 * Real.exp 1)) ^ (l + 1 + 2) ≤ K₀ := by
    simpa only [one_mul] using rpow_div_exp_le_of_le (by linarith) (by linarith [hl.2])
  have hint_phi2 := (memLp_profilePhi2 u₀ u₁ ht.le).norm.integrable_sq
  have hsplit := integral_le_two_zones hint_phi2 (fun _ ↦ sq_nonneg _) (Real.sqrt (Real.exp 1 - 1))
  have hF := add_le_add (paperFourierLp_norm_sq_le_yNormSq hl1.le hu₀)
    (paperFourierLp_norm_sq_le_yNormSq hl0 hu₁)
  have hlow_bd : (∫ ξ in {ξ | ‖ξ‖ ≤ Real.sqrt (Real.exp 1 - 1)}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      4 * K₀ * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 1)) := by
    refine (profilePhi2_lowFreq_rpow_le hl1 u₀ u₁ hF ht).trans ?_
    have hsum : 2 * (((l + 1) / (1 * Real.exp 1)) ^ (l + 1) +
        ((l + 1 + 2) / (1 * Real.exp 1)) ^ (l + 1 + 2)) ≤ 4 * K₀ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum
      (add_nonneg (yNormSq_nonneg (l + 1) u₀) (yNormSq_nonneg l u₁))) (Real.rpow_nonneg ht.le _)
  have hhi_bd : (∫ ξ in {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      4 * K₀ * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 1)) := by
    have hrhs_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (4 * K₀ * t ^ (-(l + 1))) * (shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) +
        (2 * K₀ * t ^ (-(l + 1))) *
          (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2)) :=
      (hu₁.const_mul _).add (hu₀.const_mul _)
    have hpw_hi : ∀ ξ ∈ {ξ : EuclideanSpace ℝ (Fin n) | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖},
        ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2 ≤
          (4 * K₀ * t ^ (-(l + 1))) * (shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) +
          (2 * K₀ * t ^ (-(l + 1))) *
            (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2) := fun ξ hξ ↦ by
      have hξ0 : ξ ≠ 0 := fun h0 ↦ by
        have hξ' : Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖ := hξ
        rw [h0, norm_zero] at hξ'
        linarith [Real.sqrt_pos.2 (show 0 < Real.exp 1 - 1 by
          linarith [Real.one_lt_exp_iff.2 zero_lt_one])]
      rw [profilePhi2_of_ne_zero u₀ u₁ hξ0]
      have hw_pos : 0 < logWeight ξ := logWeight_pos hξ0
      have hs_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
      have hexp_le : Real.exp (-t / (2 * logWeight ξ)) ^ 2 ≤
          Real.exp (-t / shiftedLogWeight ξ) := by
        rw [sq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [show -t / (2 * logWeight ξ) + -t / (2 * logWeight ξ) = -t / logWeight ξ by ring,
          div_le_div_iff₀ hw_pos hs_pos]
        nlinarith [logWeight_le_shiftedLogWeight ξ]
      have hsin_sq :
          (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) ^ 2 ≤
            2 / shiftedLogWeight ξ := by
        have hinv : 1 / logWeight ξ ≤ 2 / shiftedLogWeight ξ := by
          rw [div_le_div_iff₀ hw_pos hs_pos]; linarith [shiftedLogWeight_le_two_mul_logWeight hξ]
        rw [div_pow, Real.sq_sqrt hw_pos.le]
        exact (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hw_pos.le).trans hinv
      have hdec : Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ (l + 1) ≤
          K₀ * t ^ (-(l + 1)) :=
        (exp_neg_div_shiftedLogWeight_rpow_le hl1 ξ ht).trans
          (mul_le_mul_of_nonneg_right (rpow_div_exp_le_of_le hl1 (by linarith [hl.2]))
            (Real.rpow_nonneg ht.le _))
      have hw_split1 : Real.exp (-t / shiftedLogWeight ξ) * (2 / shiftedLogWeight ξ) =
          2 * (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ (l + 1)) *
            shiftedLogWeight ξ ^ l := by
        rw [Real.rpow_add_one hs_pos.ne']
        field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hs_pos l).ne']
      have hw_split0 : Real.exp (-t / shiftedLogWeight ξ) =
          (Real.exp (-t / shiftedLogWeight ξ) / shiftedLogWeight ξ ^ (l + 1)) *
            shiftedLogWeight ξ ^ (l + 1) := by
        field_simp [(Real.rpow_pos_of_pos hs_pos (l + 1)).ne']
      let a : ℂ := ((Real.exp (-t / (2 * logWeight ξ)) *
        (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
        paperFourierLp n u₁ ξ
      let b : ℂ := ((Real.exp (-t / (2 * logWeight ξ)) *
        Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₀ ξ
      have htri : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := norm_add_two_sq_le a b
      have ha : ‖a‖ ^ 2 ≤ (2 * K₀ * t ^ (-(l + 1))) *
          (shiftedLogWeight ξ ^ l * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
        change ‖((Real.exp (-t / (2 * logWeight ξ)) *
          (Real.sin (Real.sqrt (logWeight ξ) * t) / Real.sqrt (logWeight ξ)) : ℝ) : ℂ) *
          paperFourierLp n u₁ ξ‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        have hm1 := (mul_le_mul hexp_le hsin_sq (sq_nonneg _) (Real.exp_pos _).le).trans
          (hw_split1.trans_le (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdec zero_le_two) (Real.rpow_nonneg hs_pos.le _)))
        exact (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)).trans_eq (by ring)
      have hb : ‖b‖ ^ 2 ≤ (K₀ * t ^ (-(l + 1))) *
          (shiftedLogWeight ξ ^ (l + 1) * ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
        change ‖((Real.exp (-t / (2 * logWeight ξ)) *
          Real.cos (Real.sqrt (logWeight ξ) * t) : ℝ) : ℂ) * paperFourierLp n u₀ ξ‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        have hm0 := (mul_le_mul hexp_le (Real.cos_sq_le_one (Real.sqrt (logWeight ξ) * t))
          (sq_nonneg _) (Real.exp_pos _).le).trans (((mul_one _).trans hw_split0).trans_le
            (mul_le_mul_of_nonneg_right hdec (Real.rpow_nonneg hs_pos.le _)))
        exact (mul_le_mul_of_nonneg_right hm0 (sq_nonneg _)).trans_eq (by ring)
      linarith
    have hint_le : (∫ ξ in {ξ | Real.sqrt (Real.exp 1 - 1) ≤ ‖ξ‖}, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
        (4 * K₀ * t ^ (-(l + 1))) * yNormSq l u₁ +
          (2 * K₀ * t ^ (-(l + 1))) * yNormSq (l + 1) u₀ := by
      refine ((setIntegral_mono_on hint_phi2.integrableOn hrhs_int.integrableOn
        (measurableSet_norm_ge _) hpw_hi).trans
        (setIntegral_le_integral hrhs_int (Eventually.of_forall fun ξ ↦ by
          have hs_pos := shiftedLogWeight_pos ξ; positivity))).trans_eq ?_
      rw [integral_add (hu₁.const_mul _) (hu₀.const_mul _),
        integral_const_mul, integral_const_mul, ← yNormSq_def, ← yNormSq_def]
    have hextra : 0 ≤ (2 * K₀ * t ^ (-(l + 1))) * yNormSq (l + 1) u₀ :=
      mul_nonneg (by positivity) (yNormSq_nonneg (l + 1) u₀)
    linarith [show 4 * K₀ * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 1)) =
      (4 * K₀ * t ^ (-(l + 1))) * yNormSq l u₁ +
        (4 * K₀ * t ^ (-(l + 1))) * yNormSq (l + 1) u₀ by ring]
  exact hsplit.trans ((add_le_add hlow_bd hhi_bd).trans_eq (by ring))

/-- Whole-space $L^2(\mathbb{R}^n)$ decay of the wave-like profile $\varphi_2(t, \xi)$ in terms of
$Y^{l+1} \times Y^l$ norms for all $t > 0$. -/
theorem lemma_profilePhi2_decay_yNorm (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
        (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
          C * (yNormSq (l + 1) u₀ + yNormSq l u₁) * t ^ (-(l + 1)) := by
  obtain ⟨C, hC, h⟩ := profilePhi2_decay_yNorm_uniform n l
  exact ⟨C, hC, h l ⟨hl, le_rfl⟩⟩

private lemma profilePhi2_decay_uniform (n : ℕ) (L : ℝ) :
    ∃ C > 0, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1)) := by
  obtain ⟨C, hC, h⟩ := profilePhi2_decay_yNorm_uniform n L
  refine ⟨C, hC, fun l hl u₀ u₁ hu₀ hu₁ t ht ↦ (h l hl u₀ u₁ hu₀ hu₁ t ht).trans ?_⟩
  have hY : yNormSq (l + 1) u₀ + yNormSq l u₁ ≤ initialDataNorm l u₀ u₁ ^ 2 := by
    linarith [initialDataNorm_sq l u₀ u₁,
      sq_nonneg (l1WeightedNorm 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)),
      sq_nonneg (l1WeightedNorm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hC.le) (Real.rpow_nonneg ht.le _)

/-- Whole-space $L^2(\mathbb{R}^n)$ decay of $\varphi_2(t, \xi)$ in terms of the combined initial
data norm $I_{0,l}^2$ for all $t > 0$. -/
theorem lemma_profilePhi2_decay (n : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemY (l + 1) u₀ → MemY l u₁ → ∀ t > 0,
        (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
          C * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1)) := by
  obtain ⟨C, hC, h⟩ := profilePhi2_decay_uniform n l
  exact ⟨C, hC, h l ⟨hl, le_rfl⟩⟩

/-- Uniform-in-`l` combined whole-space $L^2(\mathbb{R}^n)$ decay bound for $\varphi = \varphi_1
+ \varphi_2$ over `l ∈ Set.Icc 0 L`: the constant `C` and threshold `T₀` depend only on `n` and
`L`. -/
theorem profilePhi_decay_uniform {n : ℕ} (hn : 1 ≤ n) (L : ℝ) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨_, _, C₁, hC₁, T₁, hT₁, h1⟩ := lemma_profilePhi1_decay hn
  obtain ⟨C₂, hC₂, h2⟩ := profilePhi2_decay_uniform n L
  refine ⟨2 * max C₁ C₂, by positivity, T₁, hT₁, fun l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₁ ht
  have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) (by norm_num)) ht_n4
  have hstep := integral_le_const_mul_add
    (memLp_profilePhi hn u₀ u₁ ht_n4).norm.integrable_sq
    (integrable_norm_sq_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
      (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht_n4)
    (memLp_profilePhi2 u₀ u₁ ht_pos.le).norm.integrable_sq
    fun ξ ↦ by rw [profilePhi_apply]; exact norm_add_two_sq_le _ _
  have hb1 : (∫ ξ, ‖profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
      max C₁ C₂ * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(n : ℝ) / 2) :=
    ((h1 _ _ (memL1Weighted_iff.1 hu₀L).1 (memL1Weighted_iff.1 hu₁L).1 t ht).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C₁ C₂)
        (l1Norm_sq_add_le_initialDataNorm_sq l hu₀L hu₁L) (by positivity) (by positivity))
        (Real.rpow_nonneg ht_pos.le _))
  have hb2 : (∫ ξ, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
      max C₁ C₂ * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1)) :=
    (h2 l hl u₀ u₁ hu₀Y hu₁Y t ht_pos).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg _))
      (Real.rpow_nonneg ht_pos.le _))
  linarith [show 2 * max C₁ C₂ * initialDataNorm l u₀ u₁ ^ 2 *
      (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) =
    2 * (max C₁ C₂ * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(n : ℝ) / 2)) +
      2 * (max C₁ C₂ * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1))) by ring]

/-- Combined whole-space $L^2(\mathbb{R}^n)$ decay bound for $\varphi = \varphi_1 + \varphi_2$:
for `1 ≤ n` and `0 ≤ l`, $\int_{\mathbb{R}^n} |\varphi(t, \xi)|^2\,d\xi \le C I_{0,l}^2
(t^{-n/2} + t^{-(l+1)})$ for all sufficiently large $t$. -/
theorem profilePhi_decay {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨C, hC, T₀, hT₀, h⟩ := profilePhi_decay_uniform hn l
  exact ⟨C, hC, T₀, hT₀, h l ⟨hl, le_rfl⟩⟩

/-! ### Proofs of the repaired diffusive, wave-like, and critical profile theorems -/

/-- Whole-space Fourier-side $L^2$ error bound for the diffusive profile $\varphi_1$:
$\int_{\mathbb{R}^n} |\hat{u}(t, \xi) - \varphi_1(t, \xi)|^2\,d\xi \le
C I_{0,l}^2 (t^{-(n+2)/2} + t^{-(l+1)})$ for large $t$. -/
theorem fourierSol_sub_profilePhi1_decay {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
            profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
              (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨C_a, hC_a, T_a, hT_a, ha⟩ := lemma_profile_phi_approx hn hl
  obtain ⟨C_2, hC_2, h2⟩ := lemma_profilePhi2_decay n hl
  let T₀ : ℝ := max T_a 1
  have hT₀ : (n : ℝ) / 4 < T₀ := lt_of_lt_of_le hT_a (le_max_left _ _)
  refine ⟨2 * C_a + 2 * C_2, by positivity, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have ht_a : T_a ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₀ ht
  have hm_u : MemLp (fun ξ ↦ paperFourierLp n (plateSolution u₀ u₁ t) ξ) 2 volume :=
    Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))
  have hstep := integral_le_const_mul_add
    (integrable_norm_sq_sub hm_u (memLp_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
      (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht_n4))
    (integrable_norm_sq_sub hm_u (memLp_profilePhi hn u₀ u₁ ht_n4))
    (memLp_profilePhi2 u₀ u₁ ht_pos.le).norm.integrable_sq
    fun ξ ↦ (show ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ -
          profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
            (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2 =
        ‖(paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ) +
          profilePhi2 u₀ u₁ t ξ‖ ^ 2 by congr 2; rw [profilePhi_apply]; ring).trans_le
      (norm_add_two_sq_le _ _)
  have hba := ha u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_a
  have hb2 := h2 u₀ u₁ hu₀Y hu₁Y t ht_pos
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_left (Real.rpow_le_rpow_of_exponent_le ht1 (show -(l + 3) ≤ -(l + 1) by linarith))
      (t ^ (-((n : ℝ) + 2) / 2))) (mul_nonneg hC_a.le (sq_nonneg (initialDataNorm l u₀ u₁)))
  have hextra : 0 ≤ 2 * C_2 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)
  linarith [show C_a * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 =
    C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) by ring,
    show (2 * C_a + 2 * C_2) * initialDataNorm l u₀ u₁ ^ 2 *
      (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 1))) =
    2 * (C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 1)))) +
      2 * (C_2 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 1))) +
      2 * C_2 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-((n : ℝ) + 2) / 2) by ring]

/-- Whole-space Fourier-side $L^2$ error bound for the wave-like profile $\varphi_2$:
$\int_{\mathbb{R}^n} |\hat{u}(t, \xi) - \varphi_2(t, \xi)|^2\,d\xi \le
C I_{0,l}^2 (t^{-(l+3)} + t^{-n/2})$ for large $t$. -/
theorem fourierSol_sub_profilePhi2_decay {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2) ≤
            C * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(l + 3)) + t ^ (-(n : ℝ) / 2)) := by
  obtain ⟨C_a, hC_a, T_a, hT_a, ha⟩ := lemma_profile_phi_approx hn hl
  obtain ⟨_, _, C_1, hC_1, T_1, _, h1⟩ := lemma_profilePhi1_decay hn
  let T₀ : ℝ := max (max T_a T_1) 1
  have hT₀ : (n : ℝ) / 4 < T₀ := lt_of_lt_of_le hT_a (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨2 * C_a + 2 * C_1, by positivity, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have ht_a : T_a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_1 : T_1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₀ ht
  have hm_u : MemLp (fun ξ ↦ paperFourierLp n (plateSolution u₀ u₁ t) ξ) 2 volume :=
    Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))
  have hstep := integral_le_const_mul_add
    (integrable_norm_sq_sub hm_u (memLp_profilePhi2 u₀ u₁ ht_pos.le))
    (integrable_norm_sq_sub hm_u (memLp_profilePhi hn u₀ u₁ ht_n4))
    (integrable_norm_sq_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
      (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht_n4)
    fun ξ ↦ (show ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi2 u₀ u₁ t ξ‖ ^ 2 =
        ‖(paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ) +
          profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
            (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2 by
        congr 2; rw [profilePhi_apply]; ring).trans_le (norm_add_two_sq_le _ _)
  have hba := ha u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_a
  have hb1 : (∫ ξ, ‖profilePhi1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) t ξ‖ ^ 2) ≤
      C_1 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(n : ℝ) / 2) :=
    ((h1 _ _ (memL1Weighted_iff.1 hu₀L).1 (memL1Weighted_iff.1 hu₁L).1 t ht_1).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (l1Norm_sq_add_le_initialDataNorm_sq l hu₀L hu₁L) hC_1.le) (Real.rpow_nonneg ht_pos.le _))
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_right (Real.rpow_le_rpow_of_exponent_le ht1
      (show -((n : ℝ) + 2) / 2 ≤ -(n : ℝ) / 2 by linarith)) (t ^ (-(l + 3))))
    (mul_nonneg hC_a.le (sq_nonneg (initialDataNorm l u₀ u₁)))
  have hextra : 0 ≤ 2 * C_1 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3)) :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg ht_pos.le _)
  linarith [show C_a * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 =
    C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) by ring,
    show (2 * C_a + 2 * C_1) * initialDataNorm l u₀ u₁ ^ 2 *
      (t ^ (-(l + 3)) + t ^ (-(n : ℝ) / 2)) =
    2 * (C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 3)))) +
      2 * (C_1 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(n : ℝ) / 2)) +
      2 * C_1 * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-(l + 3)) by ring]

/-- High-regularity diffusive asymptotic profile approximation: when `1 ≤ n` and `n / 2 ≤ l`,
the $L^2(\mathbb{R}^n)$ distance between $u(t)$ and $\mathcal{F}^{-1}(\varphi_1(t))$ is bounded by
$C I_{0,l} t^{-(n+2)/4}$ for large $t$. -/
theorem theorem_diffusive_profile_high_reg {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : (n : ℝ) / 2 ≤ l) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t - spatialProfilePhi1 hn u₀ u₁ (lt_of_lt_of_le hT₀ ht)‖ ≤
            C * initialDataNorm l u₀ u₁ * t ^ (-((n : ℝ) + 2) / 4) := by
  obtain ⟨C₀, hC₀, T₁, hT₁, h0⟩ :=
    fourierSol_sub_profilePhi1_decay hn ((div_nonneg (Nat.cast_nonneg n) zero_le_two).trans hl)
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀), by positivity, max T₁ 1,
    lt_of_lt_of_le hT₁ (le_max_left _ _), fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  rw [norm_plateSolution_sub_spatialProfilePhi1]
  exact fourier_sqrt_sum_rpow_le n hC₀ (initialDataNorm_nonneg l u₀ u₁)
    (le_trans (le_max_right _ _) ht) (by linarith) (by linarith)
    (h0 u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht))

/-- Intermediate-regularity diffusive asymptotic profile approximation: when `1 ≤ n` and
`0 ≤ l ≤ n / 2`, the $L^2(\mathbb{R}^n)$ distance between $u(t)$ and
$\mathcal{F}^{-1}(\varphi_1(t))$ is bounded by $C I_{0,l} t^{-(l+1)/2}$ for large $t$. -/
theorem theorem_diffusive_profile_low_reg {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ (n : ℝ) / 2) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t - spatialProfilePhi1 hn u₀ u₁ (lt_of_lt_of_le hT₀ ht)‖ ≤
            C * initialDataNorm l u₀ u₁ * t ^ (-(l + 1) / 2) := by
  obtain ⟨C₀, hC₀, T₁, hT₁, h0⟩ := fourierSol_sub_profilePhi1_decay hn hl0
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀), by positivity, max T₁ 1,
    lt_of_lt_of_le hT₁ (le_max_left _ _), fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  rw [norm_plateSolution_sub_spatialProfilePhi1]
  exact fourier_sqrt_sum_rpow_le n hC₀ (initialDataNorm_nonneg l u₀ u₁)
    (le_trans (le_max_right _ _) ht) (by linarith) (by linarith)
    (h0 u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht))

/-- Unified diffusive asymptotic profile theorem combining both regularity regimes `n / 2 ≤ l` and
`l < n / 2` with the repaired linear factor `initialDataNorm l u₀ u₁`. -/
theorem theorem_diffusive_profile {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : 0 ≤ l) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t - spatialProfilePhi1 hn u₀ u₁ (lt_of_lt_of_le hT₀ ht)‖ ≤
            C * initialDataNorm l u₀ u₁ *
              (if (n : ℝ) / 2 ≤ l then t ^ (-((n : ℝ) + 2) / 4) else t ^ (-(l + 1) / 2)) := by
  by_cases hcond : (n : ℝ) / 2 ≤ l
  · obtain ⟨C, hC, T₀, hT₀, h⟩ := theorem_diffusive_profile_high_reg hn hcond
    refine ⟨C, hC, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
    simp only [hcond, ↓reduceIte]; exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht
  · obtain ⟨C, hC, T₀, hT₀, h⟩ := theorem_diffusive_profile_low_reg hn hl0 (le_of_not_ge hcond)
    refine ⟨C, hC, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
    simp only [hcond, ↓reduceIte]; exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht

/-- Upper subregime of the wave-like asymptotic profile theorem: when `1 ≤ n`, `0 ≤ l`, and
`n / 2 - 3 ≤ l`, the $L^2(\mathbb{R}^n)$ distance between $u(t)$ and
$\mathcal{F}^{-1}(\varphi_2(t))$ is bounded by $C I_{0,l} t^{-n/4}$ for large $t$. -/
theorem theorem_wavelike_profile_high_reg {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : (n : ℝ) / 2 - 3 ≤ l) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : 0 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              spatialProfilePhi2 u₀ u₁ (le_of_lt (lt_of_lt_of_le hT₀ ht))‖ ≤
            C * initialDataNorm l u₀ u₁ * t ^ (-(n : ℝ) / 4) := by
  obtain ⟨C₀, hC₀, T₁, _, h0⟩ := fourierSol_sub_profilePhi2_decay hn hl0
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀), by positivity, max T₁ 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  rw [norm_plateSolution_sub_spatialProfilePhi2]
  exact fourier_sqrt_sum_rpow_le n hC₀ (initialDataNorm_nonneg l u₀ u₁)
    (le_trans (le_max_right _ _) ht) (by linarith) (by linarith)
    (h0 u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht))

/-- Lower subregime of the wave-like asymptotic profile theorem: when `0 ≤ l` and
`l ≤ n / 2 - 3`, the $L^2(\mathbb{R}^n)$ distance between $u(t)$ and
$\mathcal{F}^{-1}(\varphi_2(t))$ is bounded by $C I_{0,l} t^{-(l+3)/2}$ for large $t$. -/
theorem theorem_wavelike_profile_low_reg {n : ℕ} {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ (n : ℝ) / 2 - 3) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : 0 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              spatialProfilePhi2 u₀ u₁ (le_of_lt (lt_of_lt_of_le hT₀ ht))‖ ≤
            C * initialDataNorm l u₀ u₁ * t ^ (-(l + 3) / 2) := by
  have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith)
  obtain ⟨C₀, hC₀, T₁, _, h0⟩ := fourierSol_sub_profilePhi2_decay hn hl0
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀), by positivity, max T₁ 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  rw [norm_plateSolution_sub_spatialProfilePhi2]
  exact fourier_sqrt_sum_rpow_le n hC₀ (initialDataNorm_nonneg l u₀ u₁)
    (le_trans (le_max_right _ _) ht) (by linarith) (by linarith)
    (h0 u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht))

/-- Unified wave-like asymptotic profile theorem combining both regularity subregimes
`n / 2 - 3 ≤ l` and `l < n / 2 - 3` with the repaired linear factor `initialDataNorm l u₀ u₁`. -/
theorem theorem_wavelike_profile {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : 0 ≤ l) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : 0 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              spatialProfilePhi2 u₀ u₁ (le_of_lt (lt_of_lt_of_le hT₀ ht))‖ ≤
            C * initialDataNorm l u₀ u₁ *
              (if (n : ℝ) / 2 - 3 ≤ l then t ^ (-(n : ℝ) / 4) else t ^ (-(l + 3) / 2)) := by
  by_cases hcond : (n : ℝ) / 2 - 3 ≤ l
  · obtain ⟨C, hC, T₀, hT₀, h⟩ := theorem_wavelike_profile_high_reg hn hl0 hcond
    refine ⟨C, hC, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
    simp only [hcond, ↓reduceIte]; exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht
  · obtain ⟨C, hC, T₀, hT₀, h⟩ := theorem_wavelike_profile_low_reg hl0 (le_of_not_ge hcond)
    refine ⟨C, hC, T₀, hT₀, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
    simp only [hcond, ↓reduceIte]; exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht

/-- Critical asymptotic profile theorem: when `4 ≤ n` and `l = n / 2 - 1` (`l = criticalRegularity
n`), the $L^2(\mathbb{R}^n)$ distance between $u(t)$ and the combined profile
$\mathcal{F}^{-1}(\varphi_1(t) + \varphi_2(t))$ is bounded by $C I_{0,l} t^{-(n+2)/4}$ for large
$t$. -/
theorem theorem_critical_profile {n : ℕ} (hn : 4 ≤ n) {l : ℝ} (hl : l = (n : ℝ) / 2 - 1) :
    ∃ C > 0, ∃ (T₀ : ℝ) (hT₀ : (n : ℝ) / 4 < T₀),
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ (t : ℝ) (ht : T₀ ≤ t),
          ‖plateSolution u₀ u₁ t -
              spatialProfilePhi (by omega) u₀ u₁ (lt_of_lt_of_le hT₀ ht)‖ ≤
            C * initialDataNorm l u₀ u₁ * t ^ (-((n : ℝ) + 2) / 4) := by
  have hl0 : 0 ≤ l := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨C₀, hC₀, T₁, hT₁, h0⟩ := lemma_profile_phi_approx (by omega : 1 ≤ n) hl0
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt (2 * C₀), by positivity, max T₁ 1,
    lt_of_lt_of_le hT₁ (le_max_left _ _), fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  rw [norm_plateSolution_sub_spatialProfilePhi]
  exact fourier_sqrt_sum_rpow_le n (β := -((n : ℝ) + 2) / 4) (p := -((n : ℝ) + 2) / 2)
    (q := -(l + 3)) hC₀ (initialDataNorm_nonneg l u₀ u₁) (le_trans (le_max_right _ _) ht)
    (by linarith) (by linarith)
    ((h0 u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht)).trans_eq (by ring))

end Papers.arxiv_2104_08468
