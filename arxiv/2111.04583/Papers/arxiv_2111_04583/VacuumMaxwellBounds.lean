module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.MomentsAndLinearStep
public import Papers.arxiv_2111_04583.ReflectedFieldBounds

/-!
# Uniform Vacuum Maxwell $C^0$ and $C^1$ Bounds

This module proves uniform $C^0$ and $C^1$ bounds (`vacuum_maxwell_bounds_from_data`) for
short-time solutions of the axisymmetric vacuum Maxwell initial-boundary value problem
(`ρ = j_r = j_θ = 0`, `λ = 0`), together with the Gauss-law radial derivative bound
`abs_derivWithin_radialElectric_le`, for Jang, Strain, and Wong (`arXiv:2111.04583`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».abs_derivWithin_radialElectric_le`:
  radial derivative bound $|\partial_r E_r| \le M_J + M_{E_r} / r_1$ from Gauss's law.
- `Papers.«arxiv-2111.04583».vacuum_maxwell_bounds_from_data`:
  uniform $C^0$ and $C^1$ bounds $(M_{\mathrm{vac}}, L_{\mathrm{vac}})$ for the vacuum Maxwell
  system across all $T' \in (0, T_{\max}]$ and bounded $C^1$ initial-boundary data.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

private lemma isVlasovSolutionOn_zero_vac (r₁ r₂ T : ℝ) {Bext Er Eθ B : ℝ → ℝ → ℝ} :
    IsVlasovSolutionOn r₁ r₂ T Bext (fun _ _ _ ↦ 0) Er Eθ B := by
  rw [isVlasovSolutionOn_def]
  exact ⟨contDiffOn_const, fun _ _ _ _ _ ↦ by
    simp [derivWithin_fun_const, fderiv_fun_const]⟩

/-- Radial derivative bound $|\partial_r E_r| \le M_J + M_{E_r} / r_1$ deduced from Gauss's law
$\frac{1}{r}\partial_r(r E_r) = \rho$. -/
theorem abs_derivWithin_radialElectric_le {r₁ r₂ T M_J M_Er : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ}
    (hlin : IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B)
    (hρ_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |ρ t r| ≤ M_J)
    (hEr_bd : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, |Er t r| ≤ M_Er) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Er t) (Icc r₁ r₂) r| ≤ M_J + M_Er / r₁ := by
  obtain ⟨hEr_c1, _, _, hGauss, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hlin
  intro t ht r hr_m
  have hr_pos : 0 < r := hr₁.trans_le hr_m.1
  have hdr := hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hEr_c1 ht hr_m
  have hprod := ((hasDerivWithinAt_id r (Icc r₁ r₂)).fun_mul hdr).derivWithin
    (uniqueDiffOn_Icc hr r hr_m)
  simp only [id_eq] at hprod
  have hG := hGauss t ht r hr_m
  have heq : derivWithin (Er t) (Icc r₁ r₂) r = ρ t r - Er t r / r := by
    field_simp [hr_pos.ne'] at hG hprod ⊢
    linarith
  rw [heq]
  have hEr_div : |Er t r / r| ≤ M_Er / r₁ := by
    rw [abs_div, abs_of_pos hr_pos]
    exact div_le_div₀ ((abs_nonneg _).trans (hEr_bd t ht r hr_m)) (hEr_bd t ht r hr_m) hr₁ hr_m.1
  linarith [abs_sub (ρ t r) (Er t r / r), hρ_bd t ht r hr_m]

/-- Uniform vacuum Maxwell bounds $(M_{\mathrm{vac}}, L_{\mathrm{vac}})$ depending only on
$(r_1, r_2, T_{\max}, M_{\mathrm{init}}, L_{\mathrm{init}}, M_{E^b}, L_{E^b})$, valid for every
$T' \in (0, T_{\max}]$ and every compatible $C^1$ initial-boundary data satisfying the bounds. -/
theorem vacuum_maxwell_bounds_from_data {r₁ r₂ T_max M_init L_init M_Eb L_Eb : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T_max)
    (hT_step : T_max ≤ min ((r₂ - r₁) / 2) (r₁ / 4))
    (hMi : 0 ≤ M_init) (hLi : 0 ≤ L_init) (hMEb : 0 ≤ M_Eb) (hLEb : 0 ≤ L_Eb) :
    ∃ M_vac L_vac : ℝ, 0 ≤ M_vac ∧ 0 ≤ L_vac ∧
      ∀ {T' : ℝ}, 0 < T' → T' ≤ T_max →
        ∀ {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ},
          ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂) → ContDiffOn ℝ 1 B₀ (Icc r₁ r₂) →
          ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Icc 0 T') →
          ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Icc 0 T') →
          (∀ r ∈ Icc r₁ r₂, |Eθ₀ r| ≤ M_init ∧ |B₀ r| ≤ M_init) →
          (∀ r ∈ Icc r₁ r₂,
            |derivWithin Eθ₀ (Icc r₁ r₂) r| ≤ L_init ∧
            |derivWithin B₀ (Icc r₁ r₂) r| ≤ L_init) →
          (∀ τ ∈ Icc 0 T', |Eb τ r₁| ≤ M_Eb ∧ |Eb τ r₂| ≤ M_Eb) →
          (∀ τ ∈ Icc 0 T',
            |derivWithin (fun s ↦ Eb s r₁) (Icc 0 T') τ| ≤ L_Eb ∧
            |derivWithin (fun s ↦ Eb s r₂) (Icc 0 T') τ| ≤ L_Eb) →
          HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb →
          ∃ Eθ_vac B_vac : ℝ → ℝ → ℝ,
            IsLinearMaxwellSolutionOn r₁ r₂ T' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun _ _ ↦ 0) Eθ_vac B_vac ∧
            (∀ r ∈ Icc r₁ r₂, Eθ_vac 0 r = Eθ₀ r) ∧
            (∀ r ∈ Icc r₁ r₂, B_vac 0 r = B₀ r) ∧
            (∀ t ∈ Icc 0 T', Eθ_vac t r₁ = Eb t r₁ ∧ Eθ_vac t r₂ = Eb t r₂) ∧
            (∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
              |Eθ_vac t r| ≤ M_vac ∧ |B_vac t r| ≤ M_vac ∧
              |derivWithin (Eθ_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
              |derivWithin (B_vac t) (Icc r₁ r₂) r| ≤ L_vac ∧
              |derivWithin (fun τ ↦ Eθ_vac τ r) (Icc 0 T') t| ≤ L_vac ∧
              |derivWithin (fun τ ↦ B_vac τ r) (Icc 0 T') t| ≤ L_vac) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  let C_vac : ℝ := (1 / r₁) * (1 + 4 * r₂ * M_Eb)
  let A_vac : ℝ :=
    (r₂ / r₁) * (3 * M_init + 6 * M_Eb) + (1 / (2 * r₁)) * (4 * r₂ ^ 2 * M_init ^ 2)
  let M_vac : ℝ := A_vac * Real.exp (C_vac * T_max)
  have hCvac_nn : 0 ≤ C_vac := by dsimp only [C_vac]; positivity
  have hMvac_nn : 0 ≤ M_vac := by dsimp only [M_vac, A_vac]; positivity
  obtain ⟨C_GS0, hCGS0_nn, hGS0⟩ :=
    glassey_schaeffer_deriv_char_bound_uniform hr₁ hr hT le_rfl le_rfl le_rfl le_rfl
  let M_char : ℝ := 2 * M_init + 2 * r₂ * L_init
  let L_vac : ℝ := C_GS0 * (M_char + L_Eb + M_vac)
  have hMchar_nn : 0 ≤ M_char := by dsimp only [M_char]; positivity
  have hLvac_nn : 0 ≤ L_vac := by dsimp only [L_vac]; positivity
  refine ⟨M_vac, L_vac, hMvac_nn, hLvac_nn, ?_⟩
  intro T' hT' hT'_le Eθ₀ B₀ Eb hEθ₀ hB₀ hEb₁ hEb₂ hE₀_bd hE₀_d1 hEb_bd hEb_d1 hcompat
  have h0_c1 : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Icc 0 T' ×ˢ Icc r₁ r₂) :=
    contDiffOn_const
  have hcont0 : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T') t +
        (1 / r) * derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := fun t ht r hr_m ↦ by
    have hd1 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T') t = 0 :=
      (hasDerivWithinAt_const t (Icc 0 T') (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT' t ht)
    have hd2 : derivWithin (fun s ↦ s * (0 : ℝ)) (Icc r₁ r₂) r = 0 := by
      simp_rw [mul_zero]
      exact (hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hr r hr_m)
    rw [hd1, hd2, mul_zero, add_zero]
  obtain ⟨Eθ_vac, B_vac, hlin_raw, _, hEθ₀_eq, hB₀_eq, hEb_eq⟩ :=
    exists_linear_maxwell_ibvp_solution (lam := 0) (ρ := fun _ _ ↦ (0 : ℝ))
      (Jr := fun _ _ ↦ (0 : ℝ)) (Jθ := fun _ _ ↦ (0 : ℝ))
      hr₁ hr hT' (hT'_le.trans hT_step) hEθ₀ hB₀ hEb₁ hEb₂ hcompat h0_c1 h0_c1 h0_c1 hcont0
      (fun _ _ ↦ rfl) ⟨rfl, rfl⟩
  have hEr_zero : linearRadialElectric r₁ 0 (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
    ext t R; simp [linearRadialElectric_apply]
  have hlin : IsLinearMaxwellSolutionOn r₁ r₂ T' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) Eθ_vac B_vac := by
    rw [hEr_zero] at hlin_raw
    exact hlin_raw
  have hmax : IsMaxwellSolutionOn r₁ r₂ T' (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) Eθ_vac B_vac := by
    have hρ0 : chargeDensity (fun _ _ _ ↦ 0) = fun _ _ ↦ 0 := by
      ext t r; simp [chargeDensity_apply]
    have hjr0 : radialCurrent (fun _ _ _ ↦ 0) = fun _ _ ↦ 0 := by
      ext t r; simp [radialCurrent_apply]
    have hjθ0 : angularCurrent (fun _ _ _ ↦ 0) = fun _ _ ↦ 0 := by
      ext t r; simp [angularCurrent_apply]
    rw [isMaxwellSolutionOn_def, hρ0, hjr0, hjθ0]
    exact isLinearMaxwellSolutionOn_iff.mp hlin
  have hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T' 0 (fun _ _ ↦ 0) Eθ₀ B₀ Eb (fun _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) Eθ_vac B_vac :=
    isVlasovMaxwellIBVPOn_iff.mpr ⟨isVlasovSolutionOn_zero_vac r₁ r₂ T', hmax,
      fun _ _ _ ↦ rfl, hEθ₀_eq, hB₀_eq, rfl, hEb_eq, fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  have hEB_ap := abs_Eθ_and_B_le hr₁ hr hT' hibvp (fun _ _ _ _ _ ↦ le_rfl)
    ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ rfl⟩ (fun _ _ _ ↦ ⟨rfl, rfl⟩)
  have hceil_le : (⌈T' / (r₂ - r₁)⌉₊ : ℝ) ≤ 1 := by
    have hle1 : T' / (r₂ - r₁) ≤ 1 := by
      have hhalf : T' ≤ (r₂ - r₁) / 2 := hT'_le.trans (hT_step.trans (min_le_left _ _))
      exact (div_le_one (sub_pos.mpr hr)).mpr (by linarith)
    exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast hle1)
  have hsupE : supNormIcc Eθ₀ r₁ r₂ ≤ M_init :=
    csSup_le ((nonempty_Icc.mpr hr.le).image _)
      (by rintro _ ⟨r, hr_m, rfl⟩; exact (hE₀_bd r hr_m).1)
  have hsupB : supNormIcc B₀ r₁ r₂ ≤ M_init :=
    csSup_le ((nonempty_Icc.mpr hr.le).image _)
      (by rintro _ ⟨r, hr_m, rfl⟩; exact (hE₀_bd r hr_m).2)
  have hbn : boundarySupNorm r₁ r₂ Eb T' ≤ M_Eb := max_le
    (csSup_le ((nonempty_Icc.mpr hT'.le).image _)
      (by rintro _ ⟨τ, hτ, rfl⟩; exact (hEb_bd τ hτ).1))
    (csSup_le ((nonempty_Icc.mpr hT'.le).image _)
      (by rintro _ ⟨τ, hτ, rfl⟩; exact (hEb_bd τ hτ).2))
  have hmass0 : radialMassL1 r₁ r₂ (fun _ _ ↦ 0) = 0 := by simp [radialMassL1_apply]
  have henerg0 : radialEnergyL1 r₁ r₂ (fun _ _ ↦ 0) = 0 := by simp [radialEnergyL1_apply]
  have hrf0 : radialFieldBound r₁ r₂ 0 (fun _ _ ↦ 0) = 0 := by
    simp [radialFieldBound_apply, hmass0]
  have hrate_le : fieldGrowthRate r₁ r₂ Eb T' ≤ C_vac := by
    rw [fieldGrowthRate_apply]
    dsimp only [C_vac]
    have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hT'.le
    have hprod : 4 * r₂ * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb T' ≤
        4 * r₂ * M_Eb := by
      calc 4 * r₂ * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb T'
          ≤ (4 * r₂ * 1) * M_Eb :=
            mul_le_mul (mul_le_mul_of_nonneg_left hceil_le (by positivity)) hbn hbn_nn
              (by positivity)
        _ = 4 * r₂ * M_Eb := by ring
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod) (by positivity)
  have hamp_le : fieldGrowthAmp r₁ r₂ 0 (fun _ _ ↦ 0) Eθ₀ B₀ Eb T' ≤ A_vac := by
    rw [fieldGrowthAmp_apply, hrf0, henerg0]
    have hE_nn : 0 ≤ supNormIcc Eθ₀ r₁ r₂ := supNormIcc_nonneg hr.le
    have hB_nn : 0 ≤ supNormIcc B₀ r₁ r₂ := supNormIcc_nonneg hr.le
    have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hT'.le
    have hN_nn : (0 : ℝ) ≤ (⌈T' / (r₂ - r₁)⌉₊ : ℝ) := Nat.cast_nonneg _
    have h1 : (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
          (4 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb T') ≤
        (r₂ / r₁) * (3 * M_init + 6 * M_Eb) := by
      have hpa : 2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ ≤ 3 * M_init := by linarith
      have hpb : (4 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb T' ≤
          6 * M_Eb := by
        calc (4 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb T'
            ≤ (4 * 1 + 2) * M_Eb := mul_le_mul (by linarith) hbn hbn_nn (by positivity)
          _ = 6 * M_Eb := by ring
      exact mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (by positivity)
    have h2 : (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) *
            (0 ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) * 0) ≤
        (1 / (2 * r₁)) * (4 * r₂ ^ 2 * M_init ^ 2) := by
      have hsq : supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2 ≤ 2 * M_init ^ 2 := by
        nlinarith [sq_le_sq' (by linarith) hsupE, sq_le_sq' (by linarith) hsupB]
      have hmul : 2 * r₂ ^ 2 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) *
          (0 ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2) ≤
          4 * r₂ ^ 2 * M_init ^ 2 := by
        calc 2 * r₂ ^ 2 * (⌈T' / (r₂ - r₁)⌉₊ : ℝ) *
              (0 ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2)
            ≤ (2 * r₂ ^ 2 * 1) * (2 * M_init ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hceil_le (by positivity))
                (by linarith) (by positivity) (by positivity)
          _ = 4 * r₂ ^ 2 * M_init ^ 2 := by ring
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    dsimp only [A_vac]
    linarith
  have hEB_bd : ∀ t ∈ Icc 0 T', ∀ r ∈ Icc r₁ r₂, |Eθ_vac t r| ≤ M_vac ∧ |B_vac t r| ≤ M_vac :=
    fun t ht r hr_m ↦ by
      have h1 := hEB_ap T' (right_mem_Icc.mpr hT'.le) t ht r hr_m
      have hexp : Real.exp (fieldGrowthRate r₁ r₂ Eb T' * T') ≤ Real.exp (C_vac * T_max) :=
        Real.exp_le_exp.mpr (mul_le_mul hrate_le hT'_le hT'.le hCvac_nn)
      have hamp_nn : 0 ≤ fieldGrowthAmp r₁ r₂ 0 (fun _ _ ↦ 0) Eθ₀ B₀ Eb T' := by
        by_contra hlt
        push Not at hlt
        have hneg := mul_neg_of_neg_of_pos hlt (Real.exp_pos (fieldGrowthRate r₁ r₂ Eb T' * T'))
        linarith [abs_nonneg (B_vac t r), h1.1]
      have hprod : fieldGrowthAmp r₁ r₂ 0 (fun _ _ ↦ 0) Eθ₀ B₀ Eb T' *
          Real.exp (fieldGrowthRate r₁ r₂ Eb T' * T') ≤ M_vac :=
        mul_le_mul hamp_le hexp (Real.exp_pos _).le (by dsimp only [A_vac]; positivity)
      exact ⟨h1.2.trans hprod, h1.1.trans hprod⟩
  have hinit_bd : ∀ s ∈ Icc r₁ r₂,
      |derivWithin (charPlus Eθ_vac B_vac 0) (Icc r₁ r₂) s| ≤ M_char ∧
      |derivWithin (charMinus Eθ_vac B_vac 0) (Icc r₁ r₂) s| ≤ M_char := fun s hs ↦ by
    have hqp : EqOn (charPlus Eθ_vac B_vac 0) (fun y ↦ y * (Eθ₀ y + B₀ y)) (Icc r₁ r₂) :=
      fun y hy ↦ by rw [charPlus_apply, hEθ₀_eq y hy, hB₀_eq y hy]; ring
    have hqm : EqOn (charMinus Eθ_vac B_vac 0) (fun y ↦ y * (Eθ₀ y - B₀ y)) (Icc r₁ r₂) :=
      fun y hy ↦ by rw [charMinus_apply, hEθ₀_eq y hy, hB₀_eq y hy]; ring
    have hdE := (hEθ₀.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hdB := (hB₀.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hdp : derivWithin (charPlus Eθ_vac B_vac 0) (Icc r₁ r₂) s =
        (Eθ₀ s + B₀ s) + s * (derivWithin Eθ₀ (Icc r₁ r₂) s + derivWithin B₀ (Icc r₁ r₂) s) := by
      rw [derivWithin_congr hqp (hqp hs)]
      have hpr := ((hasDerivWithinAt_id s (Icc r₁ r₂)).fun_mul (hdE.add hdB)).derivWithin
        (uniqueDiffOn_Icc hr s hs)
      simp only [id_eq, one_mul, Pi.add_apply] at hpr
      linarith
    have hdm : derivWithin (charMinus Eθ_vac B_vac 0) (Icc r₁ r₂) s =
        (Eθ₀ s - B₀ s) + s * (derivWithin Eθ₀ (Icc r₁ r₂) s - derivWithin B₀ (Icc r₁ r₂) s) := by
      rw [derivWithin_congr hqm (hqm hs)]
      have hpr := ((hasDerivWithinAt_id s (Icc r₁ r₂)).fun_mul (hdE.sub hdB)).derivWithin
        (uniqueDiffOn_Icc hr s hs)
      simp only [id_eq, one_mul, Pi.sub_apply] at hpr
      linarith
    have h0b := hE₀_bd s hs; have h1b := hE₀_d1 s hs
    have hs_pos : 0 < s := hr₁.trans_le hs.1
    constructor
    · rw [hdp]
      have htri := abs_add_le (Eθ₀ s + B₀ s)
        (s * (derivWithin Eθ₀ (Icc r₁ r₂) s + derivWithin B₀ (Icc r₁ r₂) s))
      rw [abs_mul, abs_of_pos hs_pos] at htri
      have h1 : |Eθ₀ s + B₀ s| ≤ 2 * M_init := by
        linarith [abs_add_le (Eθ₀ s) (B₀ s)]
      have h2 : s * |derivWithin Eθ₀ (Icc r₁ r₂) s + derivWithin B₀ (Icc r₁ r₂) s| ≤
          r₂ * (2 * L_init) := by
        have hsum :
            |derivWithin Eθ₀ (Icc r₁ r₂) s + derivWithin B₀ (Icc r₁ r₂) s| ≤ 2 * L_init := by
          linarith [abs_add_le (derivWithin Eθ₀ (Icc r₁ r₂) s) (derivWithin B₀ (Icc r₁ r₂) s)]
        exact mul_le_mul hs.2 hsum (abs_nonneg _) hr₂.le
      dsimp only [M_char]; linarith
    · rw [hdm]
      have htri := abs_add_le (Eθ₀ s - B₀ s)
        (s * (derivWithin Eθ₀ (Icc r₁ r₂) s - derivWithin B₀ (Icc r₁ r₂) s))
      rw [abs_mul, abs_of_pos hs_pos] at htri
      have h1 : |Eθ₀ s - B₀ s| ≤ 2 * M_init := by
        linarith [abs_sub (Eθ₀ s) (B₀ s)]
      have h2 : s * |derivWithin Eθ₀ (Icc r₁ r₂) s - derivWithin B₀ (Icc r₁ r₂) s| ≤
          r₂ * (2 * L_init) := by
        have hsum :
            |derivWithin Eθ₀ (Icc r₁ r₂) s - derivWithin B₀ (Icc r₁ r₂) s| ≤ 2 * L_init := by
          linarith [abs_sub (derivWithin Eθ₀ (Icc r₁ r₂) s) (derivWithin B₀ (Icc r₁ r₂) s)]
        exact mul_le_mul hs.2 hsum (abs_nonneg _) hr₂.le
      dsimp only [M_char]; linarith
  have hbdy_dt_bd : ∀ s ∈ Icc 0 T',
      |derivWithin (fun τ ↦ Eθ_vac τ r₁) (Icc 0 T') s| ≤ L_Eb ∧
      |derivWithin (fun τ ↦ Eθ_vac τ r₂) (Icc 0 T') s| ≤ L_Eb := fun s hs ↦ by
    have he1 : EqOn (fun τ ↦ Eθ_vac τ r₁) (fun τ ↦ Eb τ r₁) (Icc 0 T') :=
      fun τ hτ ↦ (hEb_eq τ hτ).1
    have he2 : EqOn (fun τ ↦ Eθ_vac τ r₂) (fun τ ↦ Eb τ r₂) (Icc 0 T') :=
      fun τ hτ ↦ (hEb_eq τ hτ).2
    rw [derivWithin_congr he1 (he1 hs), derivWithin_congr he2 (he2 hs)]
    exact hEb_d1 s hs
  have hGS_res := hGS0 (Bext := fun _ _ ↦ 0)
    (f₁_Er := fun _ _ ↦ 0) (f₁_Eθ := fun _ _ ↦ 0) (f₁_B := fun _ _ ↦ 0)
    (f₂_Er := fun _ _ ↦ 0) (f₂_Eθ := fun _ _ ↦ 0) (f₂_B := fun _ _ ↦ 0)
    hT' hT'_le le_rfl le_rfl le_rfl hMvac_nn hMchar_nn hLEb
    (isVlasovSolutionOn_zero_vac r₁ r₂ T') (isVlasovSolutionOn_zero_vac r₁ r₂ T')
    (by
      have hm := isAzimuthalMaxwellOn_of_linear_maxwell
        (f := fun _ _ _ ↦ (0 : ℝ)) (ρ := fun _ _ ↦ 0) (Jr := fun _ _ ↦ 0)
        (by
          have hjθ0 : angularCurrent (fun _ _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
            ext t r; simp [angularCurrent_apply]
          rw [hjθ0]; exact hlin)
      simpa only [sub_zero] using hm)
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    hEB_bd hinit_bd hbdy_dt_bd
  refine ⟨Eθ_vac, B_vac, hlin, hEθ₀_eq, hB₀_eq, hEb_eq, fun t ht r hr_m ↦ ?_⟩
  have hpt := hGS_res t ht r hr_m
  dsimp only at hpt
  have hA_eq : M_char + L_Eb + M_vac + 0 + 0 + 0 = M_char + L_Eb + M_vac := by ring
  rw [hA_eq] at hpt
  exact ⟨(hEB_bd t ht r hr_m).1, (hEB_bd t ht r hr_m).2,
    hpt.2.2.2.2.1, hpt.2.2.2.2.2.1, hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2⟩

end Papers.arxiv_2111_04583
