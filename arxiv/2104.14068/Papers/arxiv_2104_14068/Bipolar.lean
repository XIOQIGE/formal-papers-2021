module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.BoundaryJumps

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Bipolar Electric Janus Particles: Transmission BVP, Second-Kind BIE, and Nondimensionalization

Formalizes Section 5 (`Bipolar.tex`) and Appendix D.2 (`Appendix.tex:174-185`) of
`arXiv:2104.14068v1` under standard Lean axioms.

## Main declarations

* `IsBipolarTransmissionBVP`, `IsNormalizedBipolarTransmissionBVP`: coupled Poisson / screened
  Laplace transmission BVP across particle surfaces `Γ` (`eq:Bipolar_Lap`).
* `confiningShellField`, `IsConfiningShellBIE`, `isConfiningShellBIE_solves_interior`:
  confining-shell representation `ℰ = (SL_λ + DL_λ)[μ_∞]` solving `(Δ - λ²) ℰ = 0` inside
  `B(0, R_∞)` with interior boundary trace `⟪E₀, x⟫`.
* `bipolarPotential`, `IsBipolarBIE`, `isBipolarBIE_solves_transmissionBVP`: two-domain potential
  ansatz (`eqn:potential_rep`) and repaired 2×2 second-kind BIE (`eq:BIEbimetallic`).
* `dielectricSpherePotential`, `dielectricSpherePotential_isBipolarTransmissionBVP`: explicit
  analytical solution for a centered dielectric sphere (`M = 1`, `λ = 0`, `ρ = 0`) in a uniform
  applied field.
* `bipolarNondimTime`, `bipolarMaxwellStress_nondim`, `bipolarStress_pressure_ratio_iff`,
  `bipolarNondimTime_section52`: Appendix D.2 Maxwell stress nondimensionalization and Section 5.2
  simulation parameter checks.

## Source correspondence & errata

* `Bipolar.tex:24-100` (``, ``,
  ``), `Appendix.tex:174-185`.
* `Bipolar.tex:73-74, 90-91`: row 1 writes `-(ℰ - Q)` instead of `+(ℰ - Q)` (and `ℰ - Q` on the
  RHS instead of `Q - ℰ`); row 2 of `(74)` omits `ε` on `SL'_0, DL'_0` and flips the sign of
  `∂_ν ℰ - ε ∂_ν Q`, while row 2 of `(91)` writes `ε (∂_ν ℰ - ∂_ν Q)` instead of
  `ε ∂_ν Q - ∂_ν ℰ`. `IsBipolarBIE` encodes the repaired system matching `[[\phi]]_Γ = 0` and
  `[[ε ∂_ν \phi]]_Γ = 0`.
* `Appendix.tex:178`: writes `∇φ' × ∇φ' - ‖∇φ'‖² / 2` instead of the outer-product tensor
  `∇φ' ⊗ ∇φ' - (1 / 2) ‖∇φ'‖² I` from `eq:Mstress` (`background.tex:54`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Coupled Bipolar Transmission BVP (`eq:Bipolar_Lap`) -/

section TransmissionBVP

/-- Coupled electrostatic Poisson / screened-Laplace transmission BVP (`eq:Bipolar_Lap`,
`Bipolar.tex:24-42`) with interior permittivity `ε` and normalized exterior permittivity `1`. -/
def IsBipolarTransmissionBVP {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (RInf lam ε : ℝ) (ρ : ℝ³ → ℝ) (φ : ℝ³ → ℝ) : Prop :=
  (ContDiffOn ℝ 2 φ (unionInteriors c r) ∧ ∀ x ∈ unionInteriors c r, Δ φ x = ρ x / ε) ∧
    (ContDiffOn ℝ 2 φ (exteriorDomain c r (some RInf)) ∧
      ∀ x ∈ exteriorDomain c r (some RInf), Δ φ x = lam ^ 2 * φ x) ∧
    (∀ k (u : S²), ∃ v : ℝ,
      Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1) (𝓝 v) ∧
      Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[<] 1) (𝓝 v)) ∧
    (∀ k (u : S²), ∃ q : ℝ,
      Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[>] 1) (𝓝 (ε * q)) ∧
      Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
        (𝓝[<] 1) (𝓝 q))

theorem isBipolarTransmissionBVP_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (RInf lam ε : ℝ) (ρ : ℝ³ → ℝ) (φ : ℝ³ → ℝ) :
    IsBipolarTransmissionBVP c r RInf lam ε ρ φ =
      ((ContDiffOn ℝ 2 φ (unionInteriors c r) ∧ ∀ x ∈ unionInteriors c r, Δ φ x = ρ x / ε) ∧
        (ContDiffOn ℝ 2 φ (exteriorDomain c r (some RInf)) ∧
          ∀ x ∈ exteriorDomain c r (some RInf), Δ φ x = lam ^ 2 * φ x) ∧
        (∀ k (u : S²), ∃ v : ℝ,
          Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1) (𝓝 v) ∧
          Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[<] 1) (𝓝 v)) ∧
        (∀ k (u : S²), ∃ q : ℝ,
          Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
            (𝓝[>] 1) (𝓝 (ε * q)) ∧
          Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
            (𝓝[<] 1) (𝓝 q))) := by
  rw [IsBipolarTransmissionBVP]

@[simp]
theorem isBipolarTransmissionBVP_iff {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf lam ε : ℝ} {ρ φ : ℝ³ → ℝ} :
    IsBipolarTransmissionBVP c r RInf lam ε ρ φ ↔
      (ContDiffOn ℝ 2 φ (unionInteriors c r) ∧ ∀ x ∈ unionInteriors c r, Δ φ x = ρ x / ε) ∧
        (ContDiffOn ℝ 2 φ (exteriorDomain c r (some RInf)) ∧
          ∀ x ∈ exteriorDomain c r (some RInf), Δ φ x = lam ^ 2 * φ x) ∧
        (∀ k (u : S²), ∃ v : ℝ,
          Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[>] 1) (𝓝 v) ∧
          Tendsto (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) (𝓝[<] 1) (𝓝 v)) ∧
        (∀ k (u : S²), ∃ q : ℝ,
          Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
            (𝓝[>] 1) (𝓝 (ε * q)) ∧
          Tendsto (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³))
            (𝓝[<] 1) (𝓝 q)) := by
  rw [isBipolarTransmissionBVP_def]

/-- Nondimensionalized bipolar transmission BVP at `λ = 1` (`eq:Bipolar_Lap`, `Bipolar.tex:37-40`,
`Appendix.tex:175`). -/
def IsNormalizedBipolarTransmissionBVP {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (RInf ε : ℝ) (ρ : ℝ³ → ℝ) (φ : ℝ³ → ℝ) : Prop :=
  IsBipolarTransmissionBVP c r RInf 1 ε ρ φ

theorem isNormalizedBipolarTransmissionBVP_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (RInf ε : ℝ) (ρ : ℝ³ → ℝ) (φ : ℝ³ → ℝ) :
    IsNormalizedBipolarTransmissionBVP c r RInf ε ρ φ =
      IsBipolarTransmissionBVP c r RInf 1 ε ρ φ := by
  rw [IsNormalizedBipolarTransmissionBVP]

@[simp]
theorem isNormalizedBipolarTransmissionBVP_iff {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf ε : ℝ} {ρ φ : ℝ³ → ℝ} :
    IsNormalizedBipolarTransmissionBVP c r RInf ε ρ φ ↔
      IsBipolarTransmissionBVP c r RInf 1 ε ρ φ := by
  rw [isNormalizedBipolarTransmissionBVP_def]

theorem isNormalizedBipolarTransmissionBVP_exterior_pde {M : ℕ} {c : Fin M → ℝ³}
    {r : Fin M → ℝ} {RInf ε : ℝ} {ρ φ : ℝ³ → ℝ}
    (hbvp : IsNormalizedBipolarTransmissionBVP c r RInf ε ρ φ)
    {x : ℝ³} (hx : x ∈ exteriorDomain c r (some RInf)) : Δ φ x - φ x = 0 := by
  have hp := (isBipolarTransmissionBVP_iff.mp (isNormalizedBipolarTransmissionBVP_iff.mp hbvp)).2.1
  rw [hp.2 x hx, one_pow, one_mul, sub_self]

end TransmissionBVP

/-! ### Confining Shell Field `ℰ` (`Bipolar.tex:54-57`) -/

section ConfiningShell

/-- Confining-shell background electric potential `ℰ = (SL_λ + DL_λ)[μ_∞]` on `B(0, R_∞)`
(`Bipolar.tex:55`). -/
def confiningShellField (lam RInf : ℝ) (μInf : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  sphereSL lam 0 RInf μInf x + sphereDL lam 0 RInf μInf x

theorem confiningShellField_def (lam RInf : ℝ) (μInf : ℝ³ → ℝ) (x : ℝ³) :
    confiningShellField lam RInf μInf x =
      sphereSL lam 0 RInf μInf x + sphereDL lam 0 RInf μInf x := by
  rw [confiningShellField]

/-- Interior Dirichlet BIE on `Γ_∞ = S(0, R_∞)` for the confining-shell density `μ_∞`
(`Bipolar.tex:54-57`): `-(1/2) μ_∞ + (SL_λ + DL_λ)[μ_∞] = ⟪E₀, x⟫`. -/
def IsConfiningShellBIE (lam RInf : ℝ) (E₀ : ℝ³) (μInf : ℝ³ → ℝ) : Prop :=
  ∀ x ∈ confiningShell (some RInf),
    -(1 / 2 : ℝ) * μInf x + (sphereSL lam 0 RInf μInf x + sphereDL lam 0 RInf μInf x) = ⟪E₀, x⟫_ℝ

theorem isConfiningShellBIE_def (lam RInf : ℝ) (E₀ : ℝ³) (μInf : ℝ³ → ℝ) :
    IsConfiningShellBIE lam RInf E₀ μInf =
      (∀ x ∈ confiningShell (some RInf),
        -(1 / 2 : ℝ) * μInf x + (sphereSL lam 0 RInf μInf x + sphereDL lam 0 RInf μInf x) =
          ⟪E₀, x⟫_ℝ) := by
  rw [IsConfiningShellBIE]

@[simp]
theorem isConfiningShellBIE_iff {lam RInf : ℝ} {E₀ : ℝ³} {μInf : ℝ³ → ℝ} :
    IsConfiningShellBIE lam RInf E₀ μInf ↔
      ∀ x ∈ confiningShell (some RInf),
        -(1 / 2 : ℝ) * μInf x + (sphereSL lam 0 RInf μInf x + sphereDL lam 0 RInf μInf x) =
          ⟪E₀, x⟫_ℝ := by
  rw [isConfiningShellBIE_def]

private lemma confiningShellField_contDiff_and_pde {lam RInf : ℝ} (hRInf : 0 < RInf)
    {μInf : ℝ³ → ℝ} (hμ : ContinuousOn μInf (Metric.sphere 0 RInf)) :
    let ℰ : ℝ³ → ℝ := confiningShellField lam RInf μInf
    ContDiffOn ℝ ∞ ℰ (Metric.ball 0 RInf) ∧
      ∀ x ∈ Metric.ball 0 RInf, Δ ℰ x = lam ^ 2 * ℰ x := by
  intro ℰ
  have hsub : Metric.ball (0 : ℝ³) RInf ⊆ (Metric.sphere (0 : ℝ³) RInf)ᶜ := fun x hx hmem ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_sphere, dist_zero_right] at hmem
    linarith
  have hsl_cd := (contDiffOn_sphereSL lam 0 hRInf.le hμ).mono hsub
  have hdl_cd := (contDiffOn_sphereDL lam 0 hRInf.le hμ).mono hsub
  refine ⟨hsl_cd.add hdl_cd, fun x hx ↦ ?_⟩
  have hsl_at : ContDiffAt ℝ 2 (sphereSL lam 0 RInf μInf) x :=
    (hsl_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  have hdl_at : ContDiffAt ℝ 2 (sphereDL lam 0 RInf μInf) x :=
    (hdl_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  have hnot : x ∉ Metric.sphere (0 : ℝ³) RInf := hsub hx
  rw [show ℰ = sphereSL lam 0 RInf μInf + sphereDL lam 0 RInf μInf from
      funext (confiningShellField_def lam RInf μInf),
    hsl_at.laplacian_add hdl_at, laplacian_sphereSL lam 0 hRInf.le hμ hnot,
    laplacian_sphereDL lam 0 hRInf.le hμ hnot]
  simp only [Pi.add_apply]; ring

/-- **Confining Shell BIE Solvability Theorem (`Bipolar.tex:54-57`)**:
any continuous density `μ_∞` solving `IsConfiningShellBIE` induces `ℰ = (SL_λ + DL_λ)[μ_∞]` that
is `C^∞` on `B(0, R_∞)`, solves `(Δ - λ²) ℰ = 0`, and attains interior radial limit
`⟪E₀, R_∞ u⟫` on `Γ_∞`. -/
theorem isConfiningShellBIE_solves_interior {lam RInf : ℝ} (hlam : 0 ≤ lam) (hRInf : 0 < RInf)
    {E₀ : ℝ³} {μInf : ℝ³ → ℝ} (hμ : ContinuousOn μInf (Metric.sphere 0 RInf))
    (hbie : IsConfiningShellBIE lam RInf E₀ μInf) :
    let ℰ : ℝ³ → ℝ := confiningShellField lam RInf μInf
    ContDiffOn ℝ ∞ ℰ (Metric.ball 0 RInf) ∧
      (∀ x ∈ Metric.ball 0 RInf, Δ ℰ x = lam ^ 2 * ℰ x) ∧
      ∀ u : S², Tendsto (fun t : ℝ ↦ ℰ ((t * RInf) • (u : ℝ³))) (𝓝[<] 1)
        (𝓝 ⟪E₀, RInf • (u : ℝ³)⟫_ℝ) := by
  intro ℰ
  obtain ⟨hcd, hpde⟩ := confiningShellField_contDiff_and_pde hRInf hμ
  refine ⟨hcd, hpde, fun u ↦ ?_⟩
  have hsl_lim := (tendsto_sphereSL_nhds hlam 0 hRInf hμ u).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hdl_lim := tendsto_sphereDL_nhdsLT hlam 0 hRInf hμ u
  have hadd := hsl_lim.add hdl_lim
  simp only [zero_add] at hadd
  have hmem : RInf • (u : ℝ³) ∈ confiningShell (some RInf) := by
    rw [confiningShell_some, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hRInf.le, norm_eq_of_mem_sphere u, mul_one]
  have heq : sphereSL lam 0 RInf μInf (RInf • (u : ℝ³)) +
      (sphereDL lam 0 RInf μInf (RInf • (u : ℝ³)) - μInf (RInf • (u : ℝ³)) / 2) =
      ⟪E₀, RInf • (u : ℝ³)⟫_ℝ := by
    have hb := isConfiningShellBIE_iff.mp hbie _ hmem
    linarith
  dsimp only [ℰ]
  simpa only [confiningShellField_def, heq] using hadd

/-- For any confined suspension `IsParticleSuspension c r (some RInf)` and continuous `μInf`,
`confiningShellField lam RInf μInf` automatically satisfies the `C²` exterior PDE and `C¹` surface
hypotheses required for `EField` in `isBipolarBIE_solves_transmissionBVP`. -/
theorem confiningShellField_admissible_EField {M : ℕ} (lam : ℝ) {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf)) {μInf : ℝ³ → ℝ}
    (hμ : ContinuousOn μInf (Metric.sphere 0 RInf)) :
    let ℰ : ℝ³ → ℝ := confiningShellField lam RInf μInf
    ContDiffOn ℝ 2 ℰ (exteriorDomain c r (some RInf)) ∧
      (∀ x ∈ exteriorDomain c r (some RInf), Δ ℰ x = lam ^ 2 * ℰ x) ∧
      ∀ k, ∀ x ∈ particleSurface (c k) (r k), ContDiffAt ℝ 1 ℰ x := by
  intro ℰ
  obtain ⟨hRInf, hconf⟩ := (isConfinedParticles_some c r RInf).mp (isParticleSuspension_iff.mp hS).2
  have hext_ball : exteriorDomain c r (some RInf) ⊆ Metric.ball (0 : ℝ³) RInf := fun x hx ↦ by
    rw [exteriorDomain_def, shellInterior_some] at hx; exact hx.1
  have hsurf_ball : ∀ k, particleSurface (c k) (r k) ⊆ Metric.ball (0 : ℝ³) RInf :=
    fun k x hx ↦ by
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hx
      rw [Metric.mem_ball, dist_zero_right]
      linarith [norm_le_norm_sub_add x (c k), hconf k]
  obtain ⟨hball_cd, hball_pde⟩ := confiningShellField_contDiff_and_pde hRInf hμ
  exact ⟨(hball_cd.mono hext_ball).of_le (by simp), fun x hx ↦ hball_pde x (hext_ball hx),
    fun k x hx ↦ (hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsurf_ball k hx))).of_le
      (by simp)⟩

end ConfiningShell

/-! ### Coupled Bipolar Potential Ansatz & Repaired Second-Kind BIE -/

section BipolarBIE

/-- Two-domain electrostatic potential ansatz (`eqn:potential_rep`, `Bipolar.tex:62-66`):
`(SL_0[ψ] + DL_0[μ] + Q)` in particle interiors `Ω` and `(SL_λ[ψ] + DL_λ[μ] + EField)` outside. -/
def bipolarPotential {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) (x : ℝ³) : ℝ := by
  classical
  exact if x ∈ unionInteriors c r then
    particlesSL 0 c r ψ x + particlesDL 0 c r μ x + Q x
  else
    particlesSL lam c r ψ x + particlesDL lam c r μ x + EField x

theorem bipolarPotential_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) (x : ℝ³) [Decidable (x ∈ unionInteriors c r)] :
    bipolarPotential lam c r Q EField ψ μ x =
      if x ∈ unionInteriors c r then
        particlesSL 0 c r ψ x + particlesDL 0 c r μ x + Q x
      else
        particlesSL lam c r ψ x + particlesDL lam c r μ x + EField x := by
  by_cases hx : x ∈ unionInteriors c r <;> simp only [bipolarPotential, hx, ↓reduceIte]

theorem bipolarPotential_eq_interior {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) {x : ℝ³} (hx : x ∈ unionInteriors c r) :
    bipolarPotential lam c r Q EField ψ μ x =
      particlesSL 0 c r ψ x + particlesDL 0 c r μ x + Q x := by
  classical
  rw [bipolarPotential_def]; simp only [hx, ↓reduceIte]

theorem bipolarPotential_eq_exterior {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) {x : ℝ³} (hx : x ∉ unionInteriors c r) :
    bipolarPotential lam c r Q EField ψ μ x =
      particlesSL lam c r ψ x + particlesDL lam c r μ x + EField x := by
  classical
  rw [bipolarPotential_def]; simp only [hx, ↓reduceIte]

/-- Repaired 2×2 coupled second-kind BIE (`Bipolar.tex:73-74, 80-94`, `eq:BIEbimetallic`) across
every particle surface `Γ_k`. Corrects the sign flips and missing `ε` factors in `Bipolar.tex`
lines 73–74 and 90–91 so that `bipolarPotential` satisfies `[[\phi]]_Γ = 0` and
`[[ε ∂_ν \phi]]_Γ = 0`. -/
def IsBipolarBIE {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) : Prop :=
  ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
    let ν := particleNormal (c k) (r k) x
    (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
        (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = Q x - EField x) ∧
      ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
          (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν - ε * particlesSL' 0 c r ψ x ν) =
        ε * fderiv ℝ Q x ν - fderiv ℝ EField x ν)

theorem isBipolarBIE_def {M : ℕ} (lam ε : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (Q EField ψ μ : ℝ³ → ℝ) :
    IsBipolarBIE lam ε c r Q EField ψ μ =
      (∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
            (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = Q x - EField x) ∧
          ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
              (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν -
                ε * particlesSL' 0 c r ψ x ν) =
            ε * fderiv ℝ Q x ν - fderiv ℝ EField x ν)) := by
  rw [IsBipolarBIE]

@[simp]
theorem isBipolarBIE_iff {M : ℕ} {lam ε : ℝ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {Q EField ψ μ : ℝ³ → ℝ} :
    IsBipolarBIE lam ε c r Q EField ψ μ ↔
      ∀ k : Fin M, ∀ x ∈ particleSurface (c k) (r k),
        let ν := particleNormal (c k) (r k) x
        (μ x + (particlesDL lam c r μ x - particlesDL 0 c r μ x) +
            (particlesSL lam c r ψ x - particlesSL 0 c r ψ x) = Q x - EField x) ∧
          ((particlesHadDL' lam c r μ k x - ε * particlesHadDL' 0 c r μ k x) +
              (-((1 + ε) / 2) * ψ x + particlesSL' lam c r ψ x ν -
                ε * particlesSL' 0 c r ψ x ν) =
            ε * fderiv ℝ Q x ν - fderiv ℝ EField x ν) := by
  rw [isBipolarBIE_def]

private lemma unionInteriors_subset_compl_unionSurfaces {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) : unionInteriors c r ⊆ (unionSurfaces c r)ᶜ := by
  intro x hx hmem
  rw [unionInteriors_def, Set.mem_iUnion] at hx
  rw [unionSurfaces_def, Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hmem
  rw [particleInterior_def, Metric.mem_ball, dist_eq_norm] at hi
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hj
  by_cases hij : i = j
  · subst hij; linarith
  · have hpair := (isDisjointParticles_iff.mp hdisj).2 hij
    have htri : ‖c i - c j‖ ≤ ‖x - c i‖ + ‖x - c j‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (c i) x (c j)
      rwa [norm_sub_rev (c i) x] at h
    linarith

private lemma unionInteriors_disjoint_exteriorDomain {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} {x : ℝ³} (hx : x ∈ exteriorDomain c r (some RInf)) :
    x ∉ unionInteriors c r := by
  intro hmem
  rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
  rw [unionInteriors_def, Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [particleInterior_def] at hi
  exact hx.2 ⟨i, Metric.ball_subset_closedBall hi⟩

private lemma mem_particleSurface_of_sphere (c₀ : ℝ³) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (u : S²) :
    c₀ + r₀ • (u : ℝ³) ∈ particleSurface c₀ r₀ := by
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr₀, norm_eq_of_mem_sphere u, mul_one]

private lemma ray_mem_unionInteriors_nhdsLT {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hdisj : IsDisjointParticles c r) (k : Fin M) (u : S²) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, c k + (t * r k) • (u : ℝ³) ∈ unionInteriors c r := by
  have hrk : 0 < r k := (isDisjointParticles_iff.mp hdisj).1 k
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [unionInteriors_def, Set.mem_iUnion]
  refine ⟨k, ?_⟩
  rw [particleInterior_def, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht.1.le hrk.le), norm_eq_of_mem_sphere u, mul_one]
  nlinarith [ht.2]

private lemma ray_mem_exteriorDomain_nhdsGT {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf)) (k : Fin M) (u : S²) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, c k + (t * r k) • (u : ℝ³) ∈ exteriorDomain c r (some RInf) := by
  have hS_unp := isParticleSuspension_iff.mp hS
  have hr := (isDisjointParticles_iff.mp hS_unp.1).1
  have hpair := (isDisjointParticles_iff.mp hS_unp.1).2
  have hconf := ((isConfinedParticles_some c r RInf).mp hS_unp.2).2
  have hcont : ContinuousAt (fun t : ℝ ↦ c k + (t * r k) • (u : ℝ³)) 1 :=
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousAt
  have hball0 : c k + r k • (u : ℝ³) ∈ Metric.ball (0 : ℝ³) RInf := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖c k + r k • (u : ℝ³)‖ ≤ ‖c k‖ + ‖r k • (u : ℝ³)‖ := norm_add_le _ _
      _ = ‖c k‖ + r k := by
          rw [norm_smul, Real.norm_of_nonneg (hr k).le, norm_eq_of_mem_sphere u, mul_one]
      _ < RInf := hconf k
  have hball : ∀ᶠ t : ℝ in 𝓝 1, c k + (t * r k) • (u : ℝ³) ∈ Metric.ball (0 : ℝ³) RInf :=
    hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa only [one_mul] using hball0))
  have hother : ∀ᶠ t : ℝ in 𝓝 1, ∀ i : Fin M, i ≠ k →
      c k + (t * r k) • (u : ℝ³) ∉ Metric.closedBall (c i) (r i) := by
    rw [eventually_all]
    intro i
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h ↦ absurd hik h
    · have hnot0 : c k + r k • (u : ℝ³) ∉ Metric.closedBall (c i) (r i) := fun hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have htri : ‖c k - c i‖ ≤ ‖c k + r k • (u : ℝ³) - c i‖ + ‖-(r k • (u : ℝ³))‖ := by
          simpa [sub_eq_add_neg, add_assoc] using
            norm_add_le (c k + r k • (u : ℝ³) - c i) (-(r k • (u : ℝ³)))
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (hr k).le, norm_eq_of_mem_sphere u,
          mul_one, norm_sub_rev] at htri
        linarith [hpair hik]
      have ho := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot0
      filter_upwards [hcont.preimage_mem_nhds (by simpa only [one_mul] using ho)] with t ht _
      exact ht
  filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
    hother.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
      t ht_ball ht_other (ht1 : 1 < t)
  rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Set.mem_iUnion]
  refine ⟨ht_ball, fun ⟨i, hi⟩ ↦ ?_⟩
  by_cases hik : i = k
  · subst hik
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (zero_lt_one.trans ht1).le (hr i).le),
      norm_eq_of_mem_sphere u, mul_one] at hi
    nlinarith [hr i]
  · exact ht_other i hik hi

private lemma tendsto_val_and_fderiv_of_contDiffAt {F : ℝ³ → ℝ} {c₀ : ℝ³} {r₀ : ℝ} {u : S²}
    (hcd : ContDiffAt ℝ 1 F (c₀ + r₀ • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦ F (c₀ + (t * r₀) • (u : ℝ³))) (𝓝 1)
        (𝓝 (F (c₀ + r₀ • (u : ℝ³)))) ∧
      Tendsto (fun t : ℝ ↦ fderiv ℝ F (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³)) (𝓝 1)
        (𝓝 (fderiv ℝ F (c₀ + r₀ • (u : ℝ³)) (u : ℝ³))) := by
  have hray : ContinuousAt (fun t : ℝ ↦ c₀ + (t * r₀) • (u : ℝ³)) 1 :=
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).continuousAt
  have h1 : Tendsto (fun t : ℝ ↦ F (c₀ + (t * r₀) • (u : ℝ³))) (𝓝 1)
      (𝓝 (F (c₀ + r₀ • (u : ℝ³)))) :=
    hcd.continuousAt.tendsto.comp (by simpa only [one_mul] using hray.tendsto)
  have hfd_at : ContinuousAt (fun y : ℝ³ ↦ fderiv ℝ F y (u : ℝ³)) (c₀ + r₀ • (u : ℝ³)) :=
    (ContinuousLinearMap.apply ℝ ℝ (u : ℝ³)).continuous.continuousAt.comp
      (hcd.fderiv_right (m := 0) le_rfl).continuousAt
  exact ⟨h1, hfd_at.tendsto.comp (by simpa only [one_mul] using hray.tendsto)⟩

private lemma fderiv_ray_add_of_eventuallyMem {U : Set ℝ³} (hU : IsOpen U) {f g h : ℝ³ → ℝ}
    (heq : ∀ x ∈ U, f x = g x + h x) {l : Filter ℝ} {c₀ : ℝ³} {r₀ : ℝ} {u : S²}
    (hmem : ∀ᶠ t : ℝ in l, c₀ + (t * r₀) • (u : ℝ³) ∈ U)
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) (hh : ∀ x ∈ U, DifferentiableAt ℝ h x) :
    (fun t : ℝ ↦ fderiv ℝ f (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³)) =ᶠ[l]
      fun t : ℝ ↦ fderiv ℝ g (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³) +
        fderiv ℝ h (c₀ + (t * r₀) • (u : ℝ³)) (u : ℝ³) := by
  filter_upwards [hmem] with t ht
  have hev : f =ᶠ[𝓝 (c₀ + (t * r₀) • (u : ℝ³))] fun z ↦ g z + h z := by
    filter_upwards [hU.mem_nhds ht] with z hz; exact heq z hz
  rw [hev.fderiv_eq, show (fun z ↦ g z + h z) = g + h from rfl, fderiv_add (hg _ ht) (hh _ ht),
    add_apply]

private lemma contDiffOn_and_laplacian_bipolar {M : ℕ} {U : Set ℝ³} (hU : IsOpen U) {lam : ℝ}
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hr : ∀ i, 0 ≤ r i) (hsub : U ⊆ (unionSurfaces c r)ᶜ)
    {φ G ψ μ : ℝ³ → ℝ}
    (heq : ∀ x ∈ U, φ x = particlesSL lam c r ψ x + particlesDL lam c r μ x + G x)
    (hψ : ∀ i, ContinuousOn ψ (particleSurface (c i) (r i)))
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    (hG : ContDiffOn ℝ 2 G U) {rhs : ℝ³ → ℝ}
    (hGpde : ∀ x ∈ U, Δ G x = lam ^ 2 * G x + rhs x) :
    ContDiffOn ℝ 2 φ U ∧ ∀ x ∈ U, Δ φ x = lam ^ 2 * φ x + rhs x := by
  have hsl_cd : ContDiffOn ℝ 2 (particlesSL lam c r ψ) U :=
    ((contDiffOn_particlesSL lam c hr hψ).mono hsub).of_le (by simp)
  have hdl_cd : ContDiffOn ℝ 2 (particlesDL lam c r μ) U :=
    ((contDiffOn_particlesDL lam c hr hμ).mono hsub).of_le (by simp)
  refine ⟨((hsl_cd.add hdl_cd).add hG).congr heq, fun x hx ↦ ?_⟩
  have hev : φ =ᶠ[𝓝 x] fun z ↦ particlesSL lam c r ψ z + particlesDL lam c r μ z + G z := by
    filter_upwards [hU.mem_nhds hx] with z hz; exact heq z hz
  have hsl_at := hsl_cd.contDiffAt (hU.mem_nhds hx)
  have hdl_at := hdl_cd.contDiffAt (hU.mem_nhds hx)
  have hsl_dl_at : ContDiffAt ℝ 2 (particlesSL lam c r ψ + particlesDL lam c r μ) x :=
    hsl_at.add hdl_at
  have hG_at := hG.contDiffAt (hU.mem_nhds hx)
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    show (fun z ↦ particlesSL lam c r ψ z + particlesDL lam c r μ z + G z) =
        (particlesSL lam c r ψ + particlesDL lam c r μ) + G from rfl,
    hsl_dl_at.laplacian_add hG_at, hsl_at.laplacian_add hdl_at,
    laplacian_particlesSL lam c hr hψ (hsub hx), laplacian_particlesDL lam c hr hμ (hsub hx),
    hGpde x hx, heq x hx]
  ring

/-- **Coupled Bipolar BIE Solvability Theorem (`Bipolar.tex:60-95`)**:
for any continuous `ψ` and `C²` `μ` solving the repaired 2×2 BIE `IsBipolarBIE` with interior
source potential `Q` (`Δ Q = ρ / ε`) and exterior field `EField` (`(Δ - λ²) EField = 0`),
`bipolarPotential lam c r Q EField ψ μ` is `C²` on both `Ω` and `Ω_∞`, solves the coupled
Poisson / screened-Laplace PDEs, is continuous across `Γ`, and satisfies `[[ε ∂_ν φ]]_Γ = 0`. -/
theorem isBipolarBIE_solves_transmissionBVP {M : ℕ} {lam ε RInf : ℝ} (hlam : 0 ≤ lam)
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hS : IsParticleSuspension c r (some RInf))
    {ρ Q EField ψ μ : ℝ³ → ℝ}
    (hQ_cd : ContDiffOn ℝ 2 Q (unionInteriors c r))
    (hQ_pde : ∀ x ∈ unionInteriors c r, Δ Q x = ρ x / ε)
    (hQ_bdry : ∀ k, ∀ x ∈ particleSurface (c k) (r k), ContDiffAt ℝ 1 Q x)
    (hE_cd : ContDiffOn ℝ 2 EField (exteriorDomain c r (some RInf)))
    (hE_pde : ∀ x ∈ exteriorDomain c r (some RInf), Δ EField x = lam ^ 2 * EField x)
    (hE_bdry : ∀ k, ∀ x ∈ particleSurface (c k) (r k), ContDiffAt ℝ 1 EField x)
    (hψ : ∀ i, ContinuousOn ψ (particleSurface (c i) (r i)))
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    (hμ_cd : ∀ k, ∀ x ∈ particleSurface (c k) (r k), ContDiffAt ℝ 2 μ x)
    (hbie : IsBipolarBIE lam ε c r Q EField ψ μ) :
    IsBipolarTransmissionBVP c r RInf lam ε ρ (bipolarPotential lam c r Q EField ψ μ) := by
  let φ := bipolarPotential lam c r Q EField ψ μ
  have hdisj : IsDisjointParticles c r := (isParticleSuspension_iff.mp hS).1
  have hr : ∀ i, 0 ≤ r i := fun i ↦ ((isDisjointParticles_iff.mp hdisj).1 i).le
  have hr_pos : ∀ i, 0 < r i := (isDisjointParticles_iff.mp hdisj).1
  have hint := contDiffOn_and_laplacian_bipolar (isOpen_unionInteriors c r) hr
    (unionInteriors_subset_compl_unionSurfaces hdisj)
    (fun x hx ↦ bipolarPotential_eq_interior lam c r Q EField ψ μ hx)
    hψ hμ hQ_cd (rhs := fun x ↦ ρ x / ε) fun x hx ↦ by
      rw [zero_pow two_ne_zero, zero_mul, zero_add]; exact hQ_pde x hx
  have hext := contDiffOn_and_laplacian_bipolar (isOpen_exteriorDomain c r (some RInf)) hr
    (exteriorDomain_subset_compl_unionSurfaces c r (some RInf))
    (fun x hx ↦ bipolarPotential_eq_exterior lam c r Q EField ψ μ
      (unionInteriors_disjoint_exteriorDomain hx))
    hψ hμ hE_cd (rhs := 0) fun x hx ↦ by simp [hE_pde x hx]
  refine isBipolarTransmissionBVP_iff.mpr
    ⟨⟨hint.1, fun x hx ↦ by
        simpa only [zero_pow two_ne_zero, zero_mul, zero_add] using hint.2 x hx⟩,
      ⟨hext.1, fun x hx ↦ by simpa only [Pi.zero_apply, add_zero] using hext.2 x hx⟩,
      fun k u ↦ ?_, fun k u ↦ ?_⟩
  · set x₀ := c k + r k • (u : ℝ³)
    have hx₀ : x₀ ∈ particleSurface (c k) (r k) := mem_particleSurface_of_sphere (c k) (hr k) u
    have hrow1 := (isBipolarBIE_iff.mp hbie k x₀ hx₀).1
    have hQ_lim := (tendsto_val_and_fderiv_of_contDiffAt (hQ_bdry k x₀ hx₀)).1.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hE_lim := (tendsto_val_and_fderiv_of_contDiffAt (hE_bdry k x₀ hx₀)).1.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have hgt_pot := ((tendsto_particlesSL_nhds hlam hdisj hψ k u).mono_left
      nhdsWithin_le_nhds).add (tendsto_particlesDL_nhdsGT hlam hdisj hμ k u) |>.add hE_lim
    have hlt_pot := ((tendsto_particlesSL_nhds le_rfl hdisj hψ k u).mono_left
      nhdsWithin_le_nhds).add (tendsto_particlesDL_nhdsLT le_rfl hdisj hμ k u) |>.add hQ_lim
    have hev_gt : (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) =ᶠ[𝓝[>] 1] fun t ↦
        particlesSL lam c r ψ (c k + (t * r k) • (u : ℝ³)) +
          particlesDL lam c r μ (c k + (t * r k) • (u : ℝ³)) +
          EField (c k + (t * r k) • (u : ℝ³)) := by
      filter_upwards [ray_mem_exteriorDomain_nhdsGT hS k u] with t ht
      exact bipolarPotential_eq_exterior lam c r Q EField ψ μ
        (unionInteriors_disjoint_exteriorDomain ht)
    have hev_lt : (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) =ᶠ[𝓝[<] 1] fun t ↦
        particlesSL 0 c r ψ (c k + (t * r k) • (u : ℝ³)) +
          particlesDL 0 c r μ (c k + (t * r k) • (u : ℝ³)) +
          Q (c k + (t * r k) • (u : ℝ³)) := by
      filter_upwards [ray_mem_unionInteriors_nhdsLT hdisj k u] with t ht
      exact bipolarPotential_eq_interior lam c r Q EField ψ μ ht
    refine ⟨particlesSL 0 c r ψ x₀ + (particlesDL 0 c r μ x₀ - μ x₀ / 2) + Q x₀, ?_, ?_⟩
    · have hveq : particlesSL lam c r ψ x₀ + (particlesDL lam c r μ x₀ + μ x₀ / 2) + EField x₀ =
          particlesSL 0 c r ψ x₀ + (particlesDL 0 c r μ x₀ - μ x₀ / 2) + Q x₀ := by
        linarith
      exact (hveq ▸ hgt_pot).congr' hev_gt.symm
    · exact hlt_pot.congr' hev_lt.symm
  · set x₀ := c k + r k • (u : ℝ³)
    have hx₀ : x₀ ∈ particleSurface (c k) (r k) := mem_particleSurface_of_sphere (c k) (hr k) u
    have hν : particleNormal (c k) (r k) x₀ = (u : ℝ³) := by
      rw [particleNormal_def, show x₀ - c k = r k • (u : ℝ³) from add_sub_cancel_left _ _,
        smul_smul, inv_mul_cancel₀ (hr_pos k).ne', one_smul]
    have hrow2 := (isBipolarBIE_iff.mp hbie k x₀ hx₀).2
    simp only [hν] at hrow2
    have hQ_lim := (tendsto_val_and_fderiv_of_contDiffAt (hQ_bdry k x₀ hx₀)).2.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hE_lim := (tendsto_val_and_fderiv_of_contDiffAt (hE_bdry k x₀ hx₀)).2.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have hgt_lay := tendsto_fderiv_particlesSL_add_DL_nhdsGT hlam hdisj hψ hμ k u (hμ_cd k x₀ hx₀)
    have hlt_lay := tendsto_fderiv_particlesSL_add_DL_nhdsLT le_rfl hdisj hψ hμ k u (hμ_cd k x₀ hx₀)
    have hev_gt := fderiv_ray_add_of_eventuallyMem (isOpen_exteriorDomain c r (some RInf))
      (fun x hx ↦ bipolarPotential_eq_exterior lam c r Q EField ψ μ
        (unionInteriors_disjoint_exteriorDomain hx))
      (ray_mem_exteriorDomain_nhdsGT hS k u)
      (fun x hx ↦ ((contDiffOn_particlesSL lam c hr hψ).mono
        (exteriorDomain_subset_compl_unionSurfaces c r (some RInf)) |>.add
        ((contDiffOn_particlesDL lam c hr hμ).mono
          (exteriorDomain_subset_compl_unionSurfaces c r (some RInf)))).differentiableOn
        (by simp) x hx |>.differentiableAt ((isOpen_exteriorDomain c r (some RInf)).mem_nhds hx))
      (fun x hx ↦ (hE_cd.differentiableOn (by simp) x hx).differentiableAt
        ((isOpen_exteriorDomain c r (some RInf)).mem_nhds hx))
    have hev_lt := fderiv_ray_add_of_eventuallyMem (isOpen_unionInteriors c r)
      (fun x hx ↦ bipolarPotential_eq_interior lam c r Q EField ψ μ hx)
      (ray_mem_unionInteriors_nhdsLT hdisj k u)
      (fun x hx ↦ ((contDiffOn_particlesSL 0 c hr hψ).mono
        (unionInteriors_subset_compl_unionSurfaces hdisj) |>.add
        ((contDiffOn_particlesDL 0 c hr hμ).mono
          (unionInteriors_subset_compl_unionSurfaces hdisj))).differentiableOn
        (by simp) x hx |>.differentiableAt ((isOpen_unionInteriors c r).mem_nhds hx))
      (fun x hx ↦ (hQ_cd.differentiableOn (by simp) x hx).differentiableAt
        ((isOpen_unionInteriors c r).mem_nhds hx))
    refine ⟨particlesSL' 0 c r ψ x₀ (u : ℝ³) + particlesHadDL' 0 c r μ k x₀ + ψ x₀ / 2 +
        fderiv ℝ Q x₀ (u : ℝ³), ?_, ?_⟩
    · have hqeq : particlesSL' lam c r ψ x₀ (u : ℝ³) + particlesHadDL' lam c r μ k x₀ -
          ψ x₀ / 2 + fderiv ℝ EField x₀ (u : ℝ³) =
          ε * (particlesSL' 0 c r ψ x₀ (u : ℝ³) + particlesHadDL' 0 c r μ k x₀ + ψ x₀ / 2 +
            fderiv ℝ Q x₀ (u : ℝ³)) := by
        linarith
      exact (hqeq ▸ (hgt_lay.add hE_lim)).congr' hev_gt.symm
    · exact (hlt_lay.add hQ_lim).congr' hev_lt.symm

end BipolarBIE

/-! ### Explicit Analytical Dielectric Sphere Solution (`M = 1`, `λ = 0`, `ρ = 0`) -/

section DielectricSphere

/-- Explicit electrostatic potential of a centered dielectric sphere of radius `R` and relative
permittivity `ε` in a unit uniform field `E₀ = e₀` (`M = 1`, `λ = 0`, `ρ = 0`):
`φ(x) = (3 / (2 + ε)) x₀` for `‖x‖ < R`, and
`φ(x) = x₀ + ((1 - ε) / (2 + ε)) R³ ‖x‖⁻³ x₀` for `‖x‖ ≥ R`. -/
def dielectricSpherePotential (R ε : ℝ) (x : ℝ³) : ℝ :=
  if ‖x‖ < R then (3 / (2 + ε)) * x 0
  else x 0 + ((1 - ε) / (2 + ε)) * R ^ 3 * ‖x‖ ^ (-3 : ℝ) * x 0

theorem dielectricSpherePotential_def (R ε : ℝ) (x : ℝ³) :
    dielectricSpherePotential R ε x =
      if ‖x‖ < R then (3 / (2 + ε)) * x 0
      else x 0 + ((1 - ε) / (2 + ε)) * R ^ 3 * ‖x‖ ^ (-3 : ℝ) * x 0 := by
  rw [dielectricSpherePotential]

theorem dielectricSpherePotential_eq_interior {R : ℝ} (ε : ℝ) {x : ℝ³} (hx : ‖x‖ < R) :
    dielectricSpherePotential R ε x = (3 / (2 + ε)) * x 0 := by
  rw [dielectricSpherePotential_def]; simp only [hx, ↓reduceIte]

theorem dielectricSpherePotential_eq_exterior {R : ℝ} (ε : ℝ) {x : ℝ³} (hx : R ≤ ‖x‖) :
    dielectricSpherePotential R ε x =
      x 0 + ((1 - ε) / (2 + ε)) * R ^ 3 * ‖x‖ ^ (-3 : ℝ) * x 0 := by
  rw [dielectricSpherePotential_def]; simp only [not_lt.mpr hx, ↓reduceIte]

private lemma contDiffOn_norm_rpow_bipolar (p : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ p) ({0}ᶜ : Set ℝ³) := by
  have hns : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ 2) ({0}ᶜ : Set ℝ³) :=
    (contDiff_id.norm_sq ℝ).contDiffOn
  exact (ContDiffOn.rpow_const_of_ne (p := p / 2) hns
    fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).congr fun x _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]

private lemma laplacian_coord0 (a : ℝ) (x : ℝ³) : Δ (fun y : ℝ³ ↦ a * y 0) x = 0 := by
  let L : ℝ³ →L[ℝ] ℝ := a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ)
  have hL : (fun y : ℝ³ ↦ a * y 0) = L := by ext y; simp [L]
  have hfd : fderiv ℝ (L : ℝ³ → ℝ) = fun _ ↦ L := funext fun y ↦ L.hasFDerivAt.fderiv
  rw [hL, TauCeti.laplacian_eq_traceL, hfd, (hasFDerivAt_const L x).fderiv, map_zero]

private lemma fderiv_dielectricOuter (C : ℝ) {s : ℝ} (hs : 0 < s) (u : S²) :
    fderiv ℝ (fun z : ℝ³ ↦ z 0 + C * ‖z‖ ^ (-3 : ℝ) * z 0) (s • (u : ℝ³)) (u : ℝ³) =
      (1 - 2 * C * s ^ (-3 : ℝ)) * (u : ℝ³) 0 := by
  set y : ℝ³ := s • (u : ℝ³)
  have hy_norm : ‖y‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_eq_of_mem_sphere u, mul_one]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy_norm ▸ hs)
  have h0 : HasFDerivAt (fun z : ℝ³ ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt
  have hrp : HasFDerivAt (fun z : ℝ³ ↦ ‖z‖ ^ (-3 : ℝ))
      ((-3 * ‖y‖ ^ ((-3 : ℝ) - 2)) • innerSL ℝ y) y :=
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-3) hy0
  have hmul := (hrp.const_mul C).mul h0
  have htot : HasFDerivAt (fun z : ℝ³ ↦ z 0 + C * ‖z‖ ^ (-3 : ℝ) * z 0) _ y := h0.add hmul
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    show (-3 : ℝ) - 2 = -5 by norm_num]
  have hin : ⟪y, (u : ℝ³)⟫_ℝ = s := by
    simp only [y, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      one_pow, mul_one]
  have hy_coord : y 0 = s * (u : ℝ³) 0 := by simp [y]
  have hpow : s ^ (-5 : ℝ) * s * s = s ^ (-3 : ℝ) := by
    calc s ^ (-5 : ℝ) * s * s
        = s ^ (-5 : ℝ) * s ^ (1 : ℝ) * s ^ (1 : ℝ) := by simp only [Real.rpow_one]
      _ = s ^ ((-5 : ℝ) + 1 + 1) := by rw [Real.rpow_add hs, Real.rpow_add hs]
      _ = s ^ (-3 : ℝ) := by norm_num
  rw [hy_norm, hin, hy_coord]
  change (u : ℝ³) 0 + (C * s ^ (-3 : ℝ) * (u : ℝ³) 0 +
      s * (u : ℝ³) 0 * (C * (-3 * s ^ (-5 : ℝ) * s))) = _
  calc (u : ℝ³) 0 + (C * s ^ (-3 : ℝ) * (u : ℝ³) 0 +
        s * (u : ℝ³) 0 * (C * (-3 * s ^ (-5 : ℝ) * s)))
      = (u : ℝ³) 0 + (-3 * C * (s ^ (-5 : ℝ) * s * s) + C * s ^ (-3 : ℝ)) * (u : ℝ³) 0 := by ring
    _ = (1 - 2 * C * s ^ (-3 : ℝ)) * (u : ℝ³) 0 := by rw [hpow]; ring

/-- Geometric admissibility (`IsParticleSuspension`) of a centered sphere of radius `R` inside a
confining shell of radius `RInf` (`0 < R < RInf`). -/
theorem dielectricSphere_isParticleSuspension {R RInf : ℝ} (hR : 0 < R) (hRInf : R < RInf) :
    IsParticleSuspension (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) (some RInf) := by
  rw [isParticleSuspension_iff, isDisjointParticles_iff, isConfinedParticles_some]
  exact ⟨⟨fun _ ↦ hR, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩,
    hR.trans hRInf, fun _ ↦ by simpa using hRInf⟩

/-- The confined exterior domain of the centered dielectric sphere (`0 < R < RInf`) is nonempty. -/
theorem dielectricSphere_exteriorDomain_nonempty {R RInf : ℝ} (hR : 0 < R) (hRInf : R < RInf) :
    (exteriorDomain (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) (some RInf)).Nonempty := by
  let u₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  refine ⟨((R + RInf) / 2) • u₀, ?_⟩
  rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Set.mem_iUnion,
    Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), hu₀, mul_one]
  refine ⟨by linarith, fun ⟨_, hi⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
    hu₀, mul_one] at hi
  linarith

/-- Unconditional dielectric-sphere transmission BVP theorem (`M = 1`, `λ = 0`, `ρ = 0`) for any
shell radius `RInf : ℝ` given `0 < R` and `0 < ε`. -/
theorem dielectricSpherePotential_isBipolarTransmissionBVP_of_pos {R : ℝ} (RInf : ℝ) {ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    IsBipolarTransmissionBVP (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) RInf 0 ε 0
      (dielectricSpherePotential R ε) := by
  let c : Fin 1 → ℝ³ := fun _ ↦ 0
  let r : Fin 1 → ℝ := fun _ ↦ R
  let φ := dielectricSpherePotential R ε
  let C : ℝ := ((1 - ε) / (2 + ε)) * R ^ 3
  have h2ε : (2 + ε) ≠ 0 := by linarith
  let φ_in : ℝ³ → ℝ := fun x ↦ (3 / (2 + ε)) * x 0
  let φ_out : ℝ³ → ℝ := fun x ↦ x 0 + C * ‖x‖ ^ (-3 : ℝ) * x 0
  have hφ_in_cd : ContDiff ℝ ∞ φ_in :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff
  have hφ_out_cd : ContDiffOn ℝ ∞ φ_out ({0}ᶜ : Set ℝ³) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.contDiffOn).add
      ((contDiffOn_const.mul (contDiffOn_norm_rpow_bipolar (-3))).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.contDiffOn)
  have hint_eq : ∀ x ∈ unionInteriors c r, φ x = φ_in x := fun x hx ↦ by
    rw [unionInteriors_def, Set.mem_iUnion] at hx
    obtain ⟨_, hi⟩ := hx
    rw [particleInterior_def, Metric.mem_ball, dist_zero_right] at hi
    exact dielectricSpherePotential_eq_interior ε hi
  have hext_sub : exteriorDomain c r (some RInf) ⊆ ({0}ᶜ : Set ℝ³) := fun x hx h0 ↦ by
    rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
    apply hx.2
    refine ⟨0, ?_⟩
    dsimp only [c, r]
    rw [h0, Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact hR.le
  have hext_eq : ∀ x ∈ exteriorDomain c r (some RInf), φ x = φ_out x := fun x hx ↦ by
    rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
    have hlt : R < ‖x‖ := by
      by_contra hle
      exact hx.2 ⟨0, by dsimp only [c, r]; simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
    exact dielectricSpherePotential_eq_exterior ε hlt.le
  rw [isBipolarTransmissionBVP_iff]
  refine ⟨⟨(hφ_in_cd.contDiffOn.of_le (by simp)).congr hint_eq, fun x hx ↦ ?_⟩,
    ⟨((hφ_out_cd.mono hext_sub).of_le (by simp)).congr hext_eq, fun x hx ↦ ?_⟩,
    fun k u ↦ ?_, fun k u ↦ ?_⟩
  · have hev : φ =ᶠ[𝓝 x] φ_in := by
      filter_upwards [(isOpen_unionInteriors c r).mem_nhds hx] with y hy; exact hint_eq y hy
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      laplacian_coord0 (3 / (2 + ε)) x, Pi.zero_apply, zero_div]
  · have hx0 : x ≠ 0 := hext_sub hx
    have hev : φ =ᶠ[𝓝 x] φ_out := by
      filter_upwards [(isOpen_exteriorDomain c r (some RInf)).mem_nhds hx] with y hy
      exact hext_eq y hy
    have h1_cd : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ y 0) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff (n := 2)).contDiffAt
    have h20_cd : ContDiffAt ℝ 2 (fun y : ℝ³ ↦
        ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), y⟫_ℝ * ‖y‖ ^ (-3 : ℝ)) x :=
      (((innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiff (n := 2)).contDiffAt).mul
        (((contDiffOn_norm_rpow_bipolar (-3)).contDiffAt
          (isOpen_ne.mem_nhds hx0)).of_le (by simp))
    have h2_cd : ContDiffAt ℝ 2 (C • fun y : ℝ³ ↦
        ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), y⟫_ℝ * ‖y‖ ^ (-3 : ℝ)) x :=
      h20_cd.const_smul C
    have hrew : φ_out = (fun y : ℝ³ ↦ y 0) +
        (C • fun y : ℝ³ ↦
          ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), y⟫_ℝ * ‖y‖ ^ (-3 : ℝ)) := by
      ext y; simp only [φ_out, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; ring
    have hl1 : Δ (fun y : ℝ³ ↦ y 0) x = 0 := by simpa using laplacian_coord0 1 x
    have hl2 : Δ (fun y : ℝ³ ↦ ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), y⟫_ℝ *
        ‖y‖ ^ (-3 : ℝ)) x = 0 := by
      rw [TauCeti.laplacian_inner_mul_norm_rpow_of_ne _ (-3 : ℝ) hx0,
        finrank_euclideanSpace_fin]
      norm_num
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hrew,
      h1_cd.laplacian_add h2_cd, hl1, InnerProductSpace.laplacian_smul C h20_cd, smul_eq_mul, hl2,
      mul_zero, add_zero, zero_pow two_ne_zero, zero_mul]
  · have hck : c k = 0 := rfl
    have hrk : r k = R := rfl
    refine ⟨(3 / (2 + ε)) * R * (u : ℝ³) 0, ?_, ?_⟩
    · have hev : (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) =ᶠ[𝓝[>] 1]
          fun t ↦ (t * R) * (u : ℝ³) 0 + C * (t * R) ^ (-3 : ℝ) * ((t * R) * (u : ℝ³) 0) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
        have hnorm : ‖(t * R) • (u : ℝ³)‖ = t * R := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (zero_lt_one.trans ht).le hR.le),
            norm_eq_of_mem_sphere u, mul_one]
        dsimp only [φ]
        rw [hck, hrk, zero_add, dielectricSpherePotential_eq_exterior ε (by rw [hnorm]; nlinarith),
          hnorm]
        simp [C]
      have hpow_cont : ContinuousAt (fun t : ℝ ↦ (t * R) ^ (-3 : ℝ)) 1 :=
        (continuousAt_id.mul continuousAt_const).rpow continuousAt_const
          (Or.inl (by simpa using hR.ne'))
      have hlin : ContinuousAt (fun t : ℝ ↦ (t * R) * (u : ℝ³) 0) 1 := by fun_prop
      have hcont : ContinuousAt (fun t : ℝ ↦
          (t * R) * (u : ℝ³) 0 + C * (t * R) ^ (-3 : ℝ) * ((t * R) * (u : ℝ³) 0)) 1 :=
        hlin.add ((continuousAt_const.mul hpow_cont).mul hlin)
      have hval : (1 * R) * (u : ℝ³) 0 + C * (1 * R) ^ (-3 : ℝ) * ((1 * R) * (u : ℝ³) 0) =
          (3 / (2 + ε)) * R * (u : ℝ³) 0 := by
        rw [one_mul, show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hR.le,
          Real.rpow_natCast]
        dsimp [C]; field_simp [hR.ne', h2ε]; ring
      exact (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    · have hev : (fun t : ℝ ↦ φ (c k + (t * r k) • (u : ℝ³))) =ᶠ[𝓝[<] 1]
          fun t ↦ (3 / (2 + ε)) * ((t * R) * (u : ℝ³) 0) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hnorm : ‖(t * R) • (u : ℝ³)‖ < R := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1.le hR.le),
            norm_eq_of_mem_sphere u, mul_one]
          nlinarith [ht.2]
        dsimp only [φ]
        rw [hck, hrk, zero_add, dielectricSpherePotential_eq_interior ε hnorm]
        simp
      have hcont : ContinuousAt (fun t : ℝ ↦ (3 / (2 + ε)) * ((t * R) * (u : ℝ³) 0)) 1 := by
        fun_prop
      have hval : (3 / (2 + ε)) * ((1 * R) * (u : ℝ³) 0) = (3 / (2 + ε)) * R * (u : ℝ³) 0 := by
        ring
      exact (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hck : c k = 0 := rfl
    have hrk : r k = R := rfl
    refine ⟨(3 / (2 + ε)) * (u : ℝ³) 0, ?_, ?_⟩
    · have hev : (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[>] 1]
          fun t ↦ (1 - 2 * C * (t * R) ^ (-3 : ℝ)) * (u : ℝ³) 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
        have htR : 0 < t * R := mul_pos (zero_lt_one.trans ht) hR
        have hopen : IsOpen {z : ℝ³ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hmem : (t * R) • (u : ℝ³) ∈ {z : ℝ³ | R < ‖z‖} := by
          rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg htR.le,
            norm_eq_of_mem_sphere u, mul_one]
          nlinarith
        have hloc : φ =ᶠ[𝓝 ((t * R) • (u : ℝ³))] φ_out := by
          filter_upwards [hopen.mem_nhds hmem] with z hz
          exact dielectricSpherePotential_eq_exterior ε (le_of_lt hz)
        rw [hck, hrk, zero_add, hloc.fderiv_eq]
        exact fderiv_dielectricOuter C htR u
      have hpow_cont : ContinuousAt (fun t : ℝ ↦ (t * R) ^ (-3 : ℝ)) 1 :=
        (continuousAt_id.mul continuousAt_const).rpow continuousAt_const
          (Or.inl (by simpa using hR.ne'))
      have hcont : ContinuousAt (fun t : ℝ ↦
          (1 - 2 * C * (t * R) ^ (-3 : ℝ)) * (u : ℝ³) 0) 1 :=
        (continuousAt_const.sub (continuousAt_const.mul hpow_cont)).mul continuousAt_const
      have hval : (1 - 2 * C * (1 * R) ^ (-3 : ℝ)) * (u : ℝ³) 0 =
          ε * ((3 / (2 + ε)) * (u : ℝ³) 0) := by
        rw [one_mul, show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hR.le,
          Real.rpow_natCast]
        dsimp [C]; field_simp [hR.ne', h2ε]; ring
      exact (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    · have hev : (fun t : ℝ ↦ fderiv ℝ φ (c k + (t * r k) • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[<] 1]
          fun _ ↦ (3 / (2 + ε)) * (u : ℝ³) 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hmem : (t * R) • (u : ℝ³) ∈ Metric.ball (0 : ℝ³) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (mul_nonneg ht.1.le hR.le), norm_eq_of_mem_sphere u, mul_one]
          nlinarith [ht.2]
        have hloc : φ =ᶠ[𝓝 ((t * R) • (u : ℝ³))] φ_in := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
          rw [Metric.mem_ball, dist_zero_right] at hz
          exact dielectricSpherePotential_eq_interior ε hz
        let L : ℝ³ →L[ℝ] ℝ :=
          (3 / (2 + ε)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : ℝ³ →L[ℝ] ℝ)
        have hlin : φ_in = L := by ext z; simp [φ_in, L]
        rw [hck, hrk, zero_add, hloc.fderiv_eq, hlin, L.hasFDerivAt.fderiv]
        simp [L]
      exact tendsto_const_nhds.congr' hev.symm

/-- **Dielectric Sphere Analytical Solution Theorem**: for `0 < R < RInf` and `0 < ε`, the
centered sphere suspension `(0, R)` inside `B(0, RInf)` is admissible and
`dielectricSpherePotential R ε` satisfies `IsBipolarTransmissionBVP` (`M = 1`, `λ = 0`, `ρ = 0`)
unconditionally. -/
theorem dielectricSpherePotential_isBipolarTransmissionBVP {R RInf ε : ℝ}
    (hR : 0 < R) (hRInf : R < RInf) (hε : 0 < ε) :
    IsParticleSuspension (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) (some RInf) ∧
      IsBipolarTransmissionBVP (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) RInf 0 ε 0
        (dielectricSpherePotential R ε) :=
  ⟨dielectricSphere_isParticleSuspension hR hRInf,
    dielectricSpherePotential_isBipolarTransmissionBVP_of_pos RInf hR hε⟩

end DielectricSphere

/-! ### Appendix D.2 Nondimensionalization & Section 5.2 Parameters -/

section Nondimensionalization

/-- Characteristic bipolar timescale `t = q_c² μ / (ε₀ ‖E₀‖²)` (`Bipolar.tex:100`). -/
def bipolarNondimTime (q_c mu ε₀ E0Norm : ℝ) : ℝ :=
  q_c ^ 2 * mu / (ε₀ * E0Norm ^ 2)

theorem bipolarNondimTime_def (q_c mu ε₀ E0Norm : ℝ) :
    bipolarNondimTime q_c mu ε₀ E0Norm = q_c ^ 2 * mu / (ε₀ * E0Norm ^ 2) := by
  rw [bipolarNondimTime]

private lemma gradient_comp_inv_smul_bipolar {φ_c L : ℝ} (hL : L ≠ 0) {φ' : ℝ³ → ℝ} {x' : ℝ³}
    (hφ' : DifferentiableAt ℝ φ' x') :
    ∇ (fun y ↦ φ_c * φ' (L⁻¹ • y)) (L • x') = (φ_c * L⁻¹) • ∇ φ' x' := by
  have hinv : L⁻¹ • (L • x') = x' := inv_smul_smul₀ hL x'
  have hφ'_at : HasFDerivAt φ' (fderiv ℝ φ' x') (L⁻¹ • (L • x')) := by
    rw [hinv]; exact hφ'.hasFDerivAt
  have hcomp := hφ'_at.comp (L • x') ((hasFDerivAt_id (L • x')).const_smul L⁻¹)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hcomp.const_mul φ_c).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_))).gradient
  have hfd : fderiv ℝ φ' x' w = ⟪∇ φ' x', w⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact congrArg (fun M : ℝ³ →L[ℝ] ℝ ↦ M w)
      (hasGradientAt_iff_hasFDerivAt.mp hφ'.hasGradientAt).fderiv
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    map_smul, smul_eq_mul, hfd]; ring

/-- **Appendix D.2 Maxwell Stress Nondimensionalization** (`Appendix.tex:174-180`):
under `φ(y) = ‖E₀‖ L φ'(L⁻¹ y)` (`L ≠ 0`),
`maxwellStress ε₀ φ (L • x') = (ε₀ ‖E₀‖²) • maxwellStress 1 φ' x'`.
Uses the corrected outer-product Maxwell stress `eq:Mstress` (`background.tex:54`), repairing
`Appendix.tex:178`'s cross-product typo `∇φ' × ∇φ'` and missing identity `I`. -/
theorem bipolarMaxwellStress_nondim (ε₀ E0Norm : ℝ) {L : ℝ} (hL : L ≠ 0) {φ' : ℝ³ → ℝ}
    {x' : ℝ³} (hφ' : DifferentiableAt ℝ φ' x') :
    maxwellStress ε₀ (fun y ↦ E0Norm * L * φ' (L⁻¹ • y)) (L • x') =
      (ε₀ * E0Norm ^ 2) • maxwellStress 1 φ' x' := by
  have hgrad := gradient_comp_inv_smul_bipolar (φ_c := E0Norm * L) hL hφ'
  have hsc : E0Norm * L * L⁻¹ = E0Norm := by field_simp [hL]
  rw [hsc] at hgrad
  ext v i
  simp only [maxwellStress_apply, smul_apply, hgrad, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, one_mul]
  ring

/-- Normalized (`L = 1`) specialization of `bipolarMaxwellStress_nondim` (`Appendix.tex:175`). -/
theorem bipolarMaxwellStress_nondim_unit (ε₀ E0Norm : ℝ) {φ' : ℝ³ → ℝ} {x' : ℝ³}
    (hφ' : DifferentiableAt ℝ φ' x') :
    maxwellStress ε₀ (fun y ↦ E0Norm * φ' y) x' =
      (ε₀ * E0Norm ^ 2) • maxwellStress 1 φ' x' := by
  have h := bipolarMaxwellStress_nondim ε₀ E0Norm one_ne_zero hφ'
  simpa using h

/-- Viscous vs. electrostatic stress balance (`Appendix.tex:180-185`):
`π_v T'_S = π_e T'_E ↔ T'_S = η T'_E` with `π_v = μ_v u_c / L`, `π_e = ε₀ ‖E₀‖²`, and
`η = π_e / π_v`. -/
theorem bipolarStress_pressure_ratio_iff {ε₀ E0Norm L μ_v u_c : ℝ}
    (hpi_v : μ_v * u_c / L ≠ 0) (T'_S T'_E : ℝ³ →L[ℝ] ℝ³) :
    (μ_v * u_c / L) • T'_S = (ε₀ * E0Norm ^ 2) • T'_E ↔
      T'_S = ((ε₀ * E0Norm ^ 2) / (μ_v * u_c / L)) • T'_E := by
  constructor
  · intro h
    calc T'_S = (μ_v * u_c / L)⁻¹ • ((μ_v * u_c / L) • T'_S) := by
          rw [smul_smul, inv_mul_cancel₀ hpi_v, one_smul]
      _ = (μ_v * u_c / L)⁻¹ • ((ε₀ * E0Norm ^ 2) • T'_E) := by rw [h]
      _ = ((ε₀ * E0Norm ^ 2) / (μ_v * u_c / L)) • T'_E := by rw [smul_smul]; congr 1; field_simp
  · intro h; rw [h, smul_smul, mul_div_cancel₀ _ hpi_v]

/-- Section 5.2 nondimensional time scaling (`Bipolar.tex:100`): at `q_c = 50` and `‖E₀‖ = 10`,
`bipolarNondimTime 50 mu ε₀ 10 = 25 * mu / ε₀`. -/
theorem bipolarNondimTime_section52 (mu ε₀ : ℝ) :
    bipolarNondimTime 50 mu ε₀ 10 = 25 * mu / ε₀ := by
  rw [bipolarNondimTime_def]
  have hmul : (50 : ℝ) ^ 2 * mu / (ε₀ * (10 : ℝ) ^ 2) = (25 * mu * 100) / (ε₀ * 100) := by ring
  rw [hmul, mul_div_mul_right _ _ (by norm_num : (100 : ℝ) ≠ 0)]

/-- Unit-viscosity/permittivity Section 5.2 check: `bipolarNondimTime 50 1 1 10 = 25`. -/
theorem bipolarNondimTime_section52_unit : bipolarNondimTime 50 1 1 10 = 25 := by
  rw [bipolarNondimTime_section52]; norm_num

/-- Section 5.2 geometric setup check (`Bipolar.tex:100`): unit-radius particle inside confining
shell `r_sh = 25`. -/
theorem bipolarSection52_shell_admissible :
    IsParticleSuspension (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (some 25) :=
  dielectricSphere_isParticleSuspension one_pos (by norm_num)

end Nondimensionalization

end Papers.arxiv_2104_14068

end
