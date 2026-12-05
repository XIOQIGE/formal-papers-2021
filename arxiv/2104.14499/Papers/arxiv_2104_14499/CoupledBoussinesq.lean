module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Erdoğan Mehmet Özkan, "On exact solutions of some important nonlinear conformable
time-fractional differential equations", arXiv:2104.14499 (v1),
https://arxiv.org/abs/2104.14499.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Papers.arxiv_2104_14499.ExpansionMethod

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Coupled Conformable Time-Fractional Boussinesq Equations and Exact Solutions

Formalization of Section 4.2 of Özkan (`arXiv:2104.14499v1`), establishing the coupled
conformable time-fractional Boussinesq PDE system, the traveling-wave reduction chain through
the integrated first-integral system and scalar second-order ODE, the 9-equation Laurent
algebraic system and complete classification of Sets 1–6, dispersion-sign real-wave-speed
obstructions, all 16 explicit solution pairs `(u₁, v₁)`–`(u₁₆, v₁₆)`, and Figure 2 witnesses.

## Main declarations

* `Papers.arxiv_2104_14499.IsCoupledConformableBoussinesqSolOn`,
  `Papers.arxiv_2104_14499.not_isCoupledConformableBoussinesqSolOn_id_zero`,
  `Papers.arxiv_2104_14499.not_isCoupledConformableBoussinesqSolOn_step`: coupled conformable
  Boussinesq PDE predicate and anti-vacuity counterexamples.
* `Papers.arxiv_2104_14499.IsCoupledWaveODESystemOn`,
  `Papers.arxiv_2104_14499.IsCoupledIntegratedSystemOn`,
  `Papers.arxiv_2104_14499.IsCoupledScalarODEOn`,
  `Papers.arxiv_2104_14499.isCoupledIntegratedSystemOn_iff_scalarODE`,
  `Papers.arxiv_2104_14499.isCoupledWaveODESystemOn_of_integrated`,
  `Papers.arxiv_2104_14499.exists_consts_of_coupledWaveODESystemOn`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_of_waveODE`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_of_scalarODE`: traveling-wave
  reduction chain and first-integral theorem on preconnected open intervals.
* `Papers.arxiv_2104_14499.IsCoupledAlgSystem`,
  `Papers.arxiv_2104_14499.isCoupledScalarODEOn_laurentDegTwo`,
  `Papers.arxiv_2104_14499.IsCoupledSet1`–`Papers.arxiv_2104_14499.IsCoupledSet6`,
  `Papers.arxiv_2104_14499.isCoupledAlgSystem_iff_sets`,
  `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_neg_gamma`,
  `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_pos_gamma`: 9-equation algebraic system,
  master Laurent substitution, complete classification of Sets 1–6, and dispersion obstructions.
* `Papers.arxiv_2104_14499.coupledSolU1`–`Papers.arxiv_2104_14499.coupledSolU16`,
  `Papers.arxiv_2104_14499.coupledSolV1`–`Papers.arxiv_2104_14499.coupledSolV16`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol1`–
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol16`,
  `Papers.arxiv_2104_14499.coupled_fig2a_witness`,
  `Papers.arxiv_2104_14499.coupled_fig2b_witness`,
  `Papers.arxiv_2104_14499.coupled_fig2c_witness`,
  `Papers.arxiv_2104_14499.coupled_sol5_witness`:
  all 16 explicit exact solution pairs, PDE verification theorems, regular domains, and Figure 2.

## Source correspondence

- Paper: Erdoğan Mehmet Özkan, *On exact solutions of some important nonlinear conformable
  time-fractional differential equations*, `arXiv:2104.14499v1`, Section 4.2.
- ``: `Papers.arxiv_2104_14499.IsCoupledConformableBoussinesqSolOn`,
  `Papers.arxiv_2104_14499.not_isCoupledConformableBoussinesqSolOn_id_zero`,
  `Papers.arxiv_2104_14499.not_isCoupledConformableBoussinesqSolOn_step`.
- ``: `Papers.arxiv_2104_14499.IsCoupledWaveODESystemOn`,
  `Papers.arxiv_2104_14499.isCoupledWaveODESystemOn_of_integrated`,
  `Papers.arxiv_2104_14499.exists_consts_of_coupledWaveODESystemOn`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_of_waveODE`.
- ``, ``, ``, ``:
  `Papers.arxiv_2104_14499.IsCoupledIntegratedSystemOn`,
  `Papers.arxiv_2104_14499.IsCoupledScalarODEOn`,
  `Papers.arxiv_2104_14499.isCoupledIntegratedSystemOn_iff_scalarODE`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_of_scalarODE`.
- `` and 9-equation system: `Papers.arxiv_2104_14499.IsCoupledAlgSystem`,
  `Papers.arxiv_2104_14499.isCoupledScalarODEOn_laurentDegTwo`,
  `Papers.arxiv_2104_14499.IsCoupledSet1`–`Papers.arxiv_2104_14499.IsCoupledSet6`,
  `Papers.arxiv_2104_14499.isCoupledAlgSystem_iff_sets`,
  `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_neg_gamma`,
  `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_pos_gamma`.
- Solutions 1–6 `(u₁, v₁)`–`(u₁₆, v₁₆)` and Figure 2:
  `Papers.arxiv_2104_14499.coupledSolU1`–`Papers.arxiv_2104_14499.coupledSolU16`,
  `Papers.arxiv_2104_14499.coupledSolV1`–`Papers.arxiv_2104_14499.coupledSolV16`,
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol1`–
  `Papers.arxiv_2104_14499.isCoupledConformableBoussinesqSolOn_coupledSol16`,
  `Papers.arxiv_2104_14499.coupled_fig2a_witness`,
  `Papers.arxiv_2104_14499.coupled_fig2b_witness`,
  `Papers.arxiv_2104_14499.coupled_fig2c_witness`,
  `Papers.arxiv_2104_14499.coupled_sol5_witness`.

## Formalization Notes

- For `(u₁₂, v₁₂)` (Solution 5, Case (ii)) and `(u₁₅, v₁₅)` (Solution 6, Case (ii)), the source
  prints an extra inner minus sign inside the `(-2)`-power term; because `(·) ^ (-2 : ℤ)` is even,
  the printed formulas coincide pointwise with the Laurent ansatz expressions.
- Real wave speeds `k` in Sets 1, 2, 5 require `0 ≤ λ * γ * μ`, whereas Sets 3, 4, 6 require
  `0 ≤ -λ * γ * μ` (`Papers.arxiv_2104_14499.coupled_no_real_speed_pos_neg_gamma`,
  `Papers.arxiv_2104_14499.coupled_no_real_speed_pos_pos_gamma`); in Case (iii) (`μ = 0`), real
  wave speeds collapse to `k = 0` (`vᵢ = 0`, stationary rational profile).
- `Papers.arxiv_2104_14499.riccatiTrigRatio` solves `(G'/G^2)' = μ + λ (G'/G^2)^2` for
  `λ > 0, μ > 0` and its negated counterpart for `λ < 0, μ < 0`, while its square agrees with
  `(Papers.arxiv_2104_14499.riccatiTrigRatioSigned)^2` whenever `λ * μ > 0`.
-/

public section

namespace Papers.arxiv_2104_14499

open Filter Set ODE
open scoped Topology

/-! ### 1. Coupled Conformable Time-Fractional Boussinesq PDE System -/

/-- A pair `(u, v)` of space-time functions solves the coupled conformable time-fractional
Boussinesq system of order `α` with parameters `β, γ` on `Ω ⊆ ℝ × ℝ` if at every `(x, t) ∈ Ω`,
`0 < t`, `u x` and `v x` are `α`-conformably differentiable at `t`, `y ↦ u y t` is `C^3` at `x`,
`y ↦ v y t` is differentiable at `x`, and both PDE equations hold pointwise. -/
def IsCoupledConformableBoussinesqSolOn (α β γ : ℝ) (u v : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, 0 < p.2 ∧ ConformableDifferentiableAt α (u p.1) p.2 ∧
    ConformableDifferentiableAt α (v p.1) p.2 ∧ ContDiffAt ℝ 3 (fun y ↦ u y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ v y p.2) p.1 ∧
    conformableDeriv α (u p.1) p.2 + deriv (fun y ↦ v y p.2) p.1 = 0 ∧
    conformableDeriv α (v p.1) p.2 + β * deriv (fun y ↦ (u y p.2) ^ 2) p.1 -
      γ * iteratedDeriv 3 (fun y ↦ u y p.2) p.1 = 0

/-- Explicit defining formula for
`Papers.arxiv_2104_14499.IsCoupledConformableBoussinesqSolOn`. -/
theorem isCoupledConformableBoussinesqSolOn_def (α β γ : ℝ) (u v : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : IsCoupledConformableBoussinesqSolOn α β γ u v Ω =
      (∀ p ∈ Ω, 0 < p.2 ∧ ConformableDifferentiableAt α (u p.1) p.2 ∧
        ConformableDifferentiableAt α (v p.1) p.2 ∧ ContDiffAt ℝ 3 (fun y ↦ u y p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ v y p.2) p.1 ∧
        conformableDeriv α (u p.1) p.2 + deriv (fun y ↦ v y p.2) p.1 = 0 ∧
        conformableDeriv α (v p.1) p.2 + β * deriv (fun y ↦ (u y p.2) ^ 2) p.1 -
          γ * iteratedDeriv 3 (fun y ↦ u y p.2) p.1 = 0) := by rfl

@[grind =] theorem isCoupledConformableBoussinesqSolOn_iff {α β γ : ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} : IsCoupledConformableBoussinesqSolOn α β γ u v Ω ↔
      ∀ p ∈ Ω, 0 < p.2 ∧ ConformableDifferentiableAt α (u p.1) p.2 ∧
        ConformableDifferentiableAt α (v p.1) p.2 ∧ ContDiffAt ℝ 3 (fun y ↦ u y p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ v y p.2) p.1 ∧
        conformableDeriv α (u p.1) p.2 + deriv (fun y ↦ v y p.2) p.1 = 0 ∧
        conformableDeriv α (v p.1) p.2 + β * deriv (fun y ↦ (u y p.2) ^ 2) p.1 -
          γ * iteratedDeriv 3 (fun y ↦ u y p.2) p.1 = 0 := by exact Iff.rfl

/-- Domain monotonicity for `Papers.arxiv_2104_14499.IsCoupledConformableBoussinesqSolOn`. -/
theorem IsCoupledConformableBoussinesqSolOn.mono {α β γ : ℝ} {u v : ℝ → ℝ → ℝ}
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (h : IsCoupledConformableBoussinesqSolOn α β γ u v Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsCoupledConformableBoussinesqSolOn α β γ u v Ω₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Anti-vacuity check: for `β = 1`, `(u(x, t), v(x, t)) = (x, 0)` does not solve the coupled
conformable Boussinesq system on `{p | 0 < p.2}`. -/
theorem not_isCoupledConformableBoussinesqSolOn_id_zero (α γ : ℝ) :
    ¬ IsCoupledConformableBoussinesqSolOn α 1 γ (fun x _ ↦ x) (fun _ _ ↦ 0)
        {p : ℝ × ℝ | 0 < p.2} := by
  intro h
  have h1 := (isCoupledConformableBoussinesqSolOn_iff.mp h (1, 1) (by simp)).2.2.2.2.2.2
  have hderiv_sq : deriv (fun y : ℝ ↦ y ^ 2) 1 = 2 := by simp
  have hid3 : iteratedDeriv 3 (fun y : ℝ ↦ y) 1 = 0 := by simp [iteratedDeriv_fun_id]
  simp only [conformableDeriv_const, zero_add, one_mul, hderiv_sq, hid3, mul_zero, sub_zero] at h1
  norm_num at h1

/-- Anti-vacuity check: the spatially discontinuous step profile `u(x, t) = if 0 < x then 1 else 0`
with `v = 0` fails `IsCoupledConformableBoussinesqSolOn` on `{p | 0 < p.2}`. -/
theorem not_isCoupledConformableBoussinesqSolOn_step (α β γ : ℝ) :
    ¬ IsCoupledConformableBoussinesqSolOn α β γ (fun x _ ↦ if 0 < x then 1 else 0)
        (fun _ _ ↦ 0) {p : ℝ × ℝ | 0 < p.2} := by
  intro h
  have hcd := (isCoupledConformableBoussinesqSolOn_iff.mp h (0, 1) (by simp)).2.2.2.1
  have hcont : ContinuousAt (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) 0 := hcd.continuousAt
  have ht0 : Tendsto (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (if (0 : ℝ) < 0 then (1 : ℝ) else 0) = 0 := by simp
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp [hy]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-! ### 2. Traveling-Wave ODE Reduction Chain -/

/-- Traveling-wave ODE system on `S ⊆ ℝ`: `U` is `C^3`, `V` is differentiable, `k U' + V' = 0`,
and `k V' + β (U^2)' - γ U''' = 0` on `S`. -/
def IsCoupledWaveODESystemOn (k β γ : ℝ) (U V : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε ∈ S, ContDiffAt ℝ 3 U ε ∧ DifferentiableAt ℝ V ε ∧
    k * deriv U ε + deriv V ε = 0 ∧
    k * deriv V ε + β * deriv (fun z ↦ (U z) ^ 2) ε - γ * iteratedDeriv 3 U ε = 0

/-- Explicit defining formula for `Papers.arxiv_2104_14499.IsCoupledWaveODESystemOn`. -/
theorem isCoupledWaveODESystemOn_def (k β γ : ℝ) (U V : ℝ → ℝ) (S : Set ℝ) :
    IsCoupledWaveODESystemOn k β γ U V S = (∀ ε ∈ S, ContDiffAt ℝ 3 U ε ∧ DifferentiableAt ℝ V ε ∧
      k * deriv U ε + deriv V ε = 0 ∧
      k * deriv V ε + β * deriv (fun z ↦ (U z) ^ 2) ε - γ * iteratedDeriv 3 U ε = 0) := by rfl

@[grind =] theorem isCoupledWaveODESystemOn_iff {k β γ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ} :
    IsCoupledWaveODESystemOn k β γ U V S ↔ ∀ ε ∈ S, ContDiffAt ℝ 3 U ε ∧ DifferentiableAt ℝ V ε ∧
      k * deriv U ε + deriv V ε = 0 ∧
      k * deriv V ε + β * deriv (fun z ↦ (U z) ^ 2) ε - γ * iteratedDeriv 3 U ε = 0 := by
        exact Iff.rfl

/-- Integrated traveling-wave system on `S ⊆ ℝ`: `U` is `C^2`, `k U + V = 0`, and
`k V + β U^2 - γ U'' = 0` on `S`. -/
def IsCoupledIntegratedSystemOn (k β γ : ℝ) (U V : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ k * U ε + V ε = 0 ∧
    k * V ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0

/-- Explicit defining formula for `Papers.arxiv_2104_14499.IsCoupledIntegratedSystemOn`. -/
theorem isCoupledIntegratedSystemOn_def (k β γ : ℝ) (U V : ℝ → ℝ) (S : Set ℝ) :
    IsCoupledIntegratedSystemOn k β γ U V S =
      (∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ k * U ε + V ε = 0 ∧
        k * V ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0) := by rfl

@[grind =] theorem isCoupledIntegratedSystemOn_iff {k β γ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ} :
    IsCoupledIntegratedSystemOn k β γ U V S ↔
      ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ k * U ε + V ε = 0 ∧
        k * V ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0 := by exact Iff.rfl

/-- Scalar reduced second-order ODE on `S ⊆ ℝ`: `U` is `C^2` and
`-k^2 U + β U^2 - γ U'' = 0` on `S`. -/
def IsCoupledScalarODEOn (k β γ : ℝ) (U : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ -k ^ 2 * U ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0

/-- Explicit defining formula for `Papers.arxiv_2104_14499.IsCoupledScalarODEOn`. -/
theorem isCoupledScalarODEOn_def (k β γ : ℝ) (U : ℝ → ℝ) (S : Set ℝ) :
    IsCoupledScalarODEOn k β γ U S = (∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧
      -k ^ 2 * U ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0) := by rfl

@[grind =] theorem isCoupledScalarODEOn_iff {k β γ : ℝ} {U : ℝ → ℝ} {S : Set ℝ} :
    IsCoupledScalarODEOn k β γ U S ↔ ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧
      -k ^ 2 * U ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = 0 := by exact Iff.rfl

/-- Equivalence between the integrated system and the substitution `V = -k U` together with the
scalar second-order ODE on `S`. -/
theorem isCoupledIntegratedSystemOn_iff_scalarODE {k β γ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ} :
    IsCoupledIntegratedSystemOn k β γ U V S ↔
      (∀ ε ∈ S, V ε = -k * U ε) ∧ IsCoupledScalarODEOn k β γ U S := by
  constructor
  · intro h
    refine ⟨fun ε hε ↦ by linarith [(h ε hε).2.1], fun ε hε ↦ ?_⟩
    obtain ⟨hcd, h1, h2⟩ := h ε hε
    refine ⟨hcd, ?_⟩
    rw [show V ε = -k * U ε by linarith] at h2; linarith
  · rintro ⟨hV, hode⟩ ε hε
    obtain ⟨hcd, heq⟩ := hode ε hε
    refine ⟨hcd, by rw [hV ε hε]; ring, by rw [hV ε hε]; linarith⟩

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {n m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hmn : m < n) :
    DifferentiableAt ℝ (iteratedDeriv m f) x := by
  have hm : (m : WithTop ℕ∞) < (n : WithTop ℕ∞) := by exact_mod_cast hmn
  have hdf := hf.differentiableAt_iteratedFDeriv hm
  have hcomp : iteratedDeriv m f =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm ∘ iteratedFDeriv ℝ m f :=
    iteratedDeriv_eq_equiv_comp
  rw [hcomp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.differentiableAt).comp x hdf

/-- Differentiating the integrated system on an open set `S` when `U` is `C^3` on `S` yields
the traveling-wave ODE system. -/
theorem isCoupledWaveODESystemOn_of_integrated {k β γ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hU3 : ContDiffOn ℝ 3 U S)
    (hint : IsCoupledIntegratedSystemOn k β γ U V S) :
    IsCoupledWaveODESystemOn k β γ U V S := by
  intro ε hε
  have hcd3 : ContDiffAt ℝ 3 U ε := hU3.contDiffAt (hS.mem_nhds hε)
  have hUdiff : DifferentiableAt ℝ U ε := hcd3.differentiableAt (by norm_num)
  have hdV : HasDerivAt V (-k * deriv U ε) ε :=
    (hUdiff.hasDerivAt.const_mul (-k)).congr_of_eventuallyEq <| by
      filter_upwards [hS.mem_nhds hε] with z hz; linarith [(hint z hz).2.1]
  have hev_kV : (fun z ↦ k * V z + β * (U z) ^ 2 - γ * iteratedDeriv 2 U z) =ᶠ[𝓝 ε]
      fun _ ↦ (0 : ℝ) := by filter_upwards [hS.mem_nhds hε] with z hz; exact (hint z hz).2.2
  have hU2diff := differentiableAt_iteratedDeriv_of_contDiffAt hcd3 (m := 2) (by norm_num)
  have hU2_deriv : deriv (iteratedDeriv 2 U) ε = iteratedDeriv 3 U ε := by
    rw [← iteratedDeriv_succ (n := 2) (f := U)]
  have hd_combo : HasDerivAt (fun z ↦ k * V z + β * (U z) ^ 2 - γ * iteratedDeriv 2 U z)
      (k * deriv V ε + β * deriv (fun z ↦ (U z) ^ 2) ε - γ * iteratedDeriv 3 U ε) ε :=
    ((hdV.differentiableAt.hasDerivAt.const_mul k).add
      ((hUdiff.pow 2).hasDerivAt.const_mul β)).sub ((hU2_deriv ▸ hU2diff.hasDerivAt).const_mul γ)
  refine ⟨hcd3, hdV.differentiableAt, by rw [hdV.deriv]; ring,
    hd_combo.unique ((hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq hev_kV)⟩

/-- **First-Integral Theorem**: on a preconnected open set `S`, every solution `(U, V)` of the
traveling-wave ODE system admits integration constants `c₁, c₂ : ℝ` such that
`k U + V = c₁` and `k V + β U^2 - γ U'' = c₂` everywhere on `S`. -/
theorem exists_consts_of_coupledWaveODESystemOn {k β γ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : IsPreconnected S)
    (hode : IsCoupledWaveODESystemOn k β γ U V S) :
    ∃ c₁ c₂ : ℝ, ∀ ε ∈ S,
      k * U ε + V ε = c₁ ∧ k * V ε + β * (U ε) ^ 2 - γ * iteratedDeriv 2 U ε = c₂ := by
  have hdiff1 : DifferentiableOn ℝ (fun z ↦ k * U z + V z) S := fun ε hε ↦ by
    obtain ⟨hU3, hV, _⟩ := hode ε hε
    exact (((hU3.differentiableAt (by norm_num)).const_mul k).add hV).differentiableWithinAt
  have hderiv1 : S.EqOn (deriv (fun z ↦ k * U z + V z)) 0 := fun ε hε ↦ by
    obtain ⟨hU3, hV, heq1, _⟩ := hode ε hε
    have hd : HasDerivAt (fun z ↦ k * U z + V z) (k * deriv U ε + deriv V ε) ε :=
      ((hU3.differentiableAt (by norm_num)).hasDerivAt.const_mul k).add hV.hasDerivAt
    rw [hd.deriv]; exact heq1
  obtain ⟨c₁, hc₁⟩ := hS.exists_is_const_of_deriv_eq_zero hconn hdiff1 hderiv1
  have hdiff2 : DifferentiableOn ℝ
      (fun z ↦ k * V z + β * (U z) ^ 2 - γ * iteratedDeriv 2 U z) S := fun ε hε ↦ by
    obtain ⟨hU3, hV, _⟩ := hode ε hε
    exact (((hV.const_mul k).add (((hU3.differentiableAt (by norm_num)).pow 2).const_mul β)).sub
      ((differentiableAt_iteratedDeriv_of_contDiffAt hU3 (m := 2) (by norm_num)).const_mul
        γ)).differentiableWithinAt
  have hderiv2 : S.EqOn
      (deriv (fun z ↦ k * V z + β * (U z) ^ 2 - γ * iteratedDeriv 2 U z)) 0 := fun ε hε ↦ by
    obtain ⟨hU3, hV, _, heq2⟩ := hode ε hε
    have hU2_deriv : deriv (iteratedDeriv 2 U) ε = iteratedDeriv 3 U ε := by
      rw [← iteratedDeriv_succ (n := 2) (f := U)]
    have hU2diff := differentiableAt_iteratedDeriv_of_contDiffAt hU3 (m := 2) (by norm_num)
    have hd : HasDerivAt (fun z ↦ k * V z + β * (U z) ^ 2 - γ * iteratedDeriv 2 U z)
        (k * deriv V ε + β * deriv (fun z ↦ (U z) ^ 2) ε - γ * iteratedDeriv 3 U ε) ε :=
      ((hV.hasDerivAt.const_mul k).add
        (((hU3.differentiableAt (by norm_num)).pow 2).hasDerivAt.const_mul β)).sub
        ((hU2_deriv ▸ hU2diff.hasDerivAt).const_mul γ)
    rw [hd.deriv]; exact heq2
  obtain ⟨c₂, hc₂⟩ := hS.exists_is_const_of_deriv_eq_zero hconn hdiff2 hderiv2
  exact ⟨c₁, c₂, fun ε hε ↦ ⟨hc₁ ε hε, hc₂ ε hε⟩⟩

/-- Lifting a traveling-wave ODE solution `(U, V)` on `S` to a solution of the coupled conformable
time-fractional Boussinesq PDE system on `{p | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S}`.
-/
theorem isCoupledConformableBoussinesqSolOn_of_waveODE {α k β γ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {U V : ℝ → ℝ} {S : Set ℝ} (hode : IsCoupledWaveODESystemOn k β γ U V S) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t))
      (fun x t ↦ V (conformableWaveCoord k α x t))
      {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} := by
  intro p ⟨ht, hpS⟩
  have hα0 : α ≠ 0 := hα.1.ne'
  obtain ⟨hU3, hV, heq1, heq2⟩ := hode (conformableWaveCoord k α p.1 p.2) hpS
  have hUdiff : DifferentiableAt ℝ U (conformableWaveCoord k α p.1 p.2) :=
    hU3.differentiableAt (by norm_num)
  have hVdiff_space : DifferentiableAt ℝ (fun y ↦ V (conformableWaveCoord k α y p.2)) p.1 :=
    (hV.hasDerivAt.comp p.1 (by simpa [conformableWaveCoord_apply] using
      (hasDerivAt_id p.1).add_const (k * (p.2 ^ α / α)))).differentiableAt
  have hcd_sq : deriv (fun y ↦ (U (conformableWaveCoord k α y p.2)) ^ 2) p.1 =
      deriv (fun z ↦ (U z) ^ 2) (conformableWaveCoord k α p.1 p.2) := by
    simpa [Function.comp_def] using
      deriv_comp_conformableWaveCoord_space k α p.2 (fun z ↦ (U z) ^ 2) p.1
  refine ⟨ht, conformableDifferentiableAt_comp_conformableWaveCoord hα0 ht hUdiff,
    conformableDifferentiableAt_comp_conformableWaveCoord hα0 ht hV,
    contDiffAt_comp_conformableWaveCoord_space hU3, hVdiff_space, ?_, ?_⟩
  · rw [conformableDeriv_comp_conformableWaveCoord hα0 ht hUdiff,
      deriv_comp_conformableWaveCoord_space k α p.2 V p.1]; exact heq1
  · rw [conformableDeriv_comp_conformableWaveCoord hα0 ht hV, hcd_sq,
      iteratedDeriv_comp_conformableWaveCoord_space 3 k α p.2 U p.1]; exact heq2

/-- Direct corollary lifting a `C^3` solution `U` of the scalar second-order ODE on an open set `S`
(with `V = -k U`) to a solution of the coupled conformable time-fractional Boussinesq PDE system,
valid for all wave speeds `k : ℝ` (including `k = 0`). -/
theorem isCoupledConformableBoussinesqSolOn_of_scalarODE {α k β γ : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {U : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hU3 : ContDiffOn ℝ 3 U S)
    (hode : IsCoupledScalarODEOn k β γ U S) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t))
      (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} :=
  isCoupledConformableBoussinesqSolOn_of_waveODE hα
    (isCoupledWaveODESystemOn_of_integrated hS hU3
      (isCoupledIntegratedSystemOn_iff_scalarODE.mpr ⟨fun _ _ ↦ rfl, hode⟩))

/-! ### 3. Algebraic System, Master Substitution, and Classification of Sets 1–6 -/

/-- The 9-equation polynomial algebraic system obtained by substituting the degree-two Laurent
ansatz into `-k^2 U + β U^2 - γ U'' = 0` along `w' = μ + λ w^2`. -/
def IsCoupledAlgSystem (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  β * b₂ ^ 2 - 6 * γ * mu ^ 2 * b₂ = 0 ∧ 2 * β * b₁ * b₂ - 2 * γ * mu ^ 2 * b₁ = 0 ∧
  -k ^ 2 * b₂ + β * b₁ ^ 2 + 2 * β * b₂ * a₀ - 8 * γ * mu * lam * b₂ = 0 ∧
  -k ^ 2 * b₁ + 2 * β * b₂ * a₁ + 2 * β * b₁ * a₀ - 2 * γ * mu * lam * b₁ = 0 ∧
  -k ^ 2 * a₀ + β * a₀ ^ 2 + 2 * β * b₂ * a₂ + 2 * β * b₁ * a₁ -
    2 * γ * lam ^ 2 * b₂ - 2 * γ * mu ^ 2 * a₂ = 0 ∧
  -k ^ 2 * a₁ + 2 * β * b₁ * a₂ + 2 * β * a₁ * a₀ - 2 * γ * mu * lam * a₁ = 0 ∧
  -k ^ 2 * a₂ + β * a₁ ^ 2 + 2 * β * a₂ * a₀ - 8 * γ * mu * lam * a₂ = 0 ∧
  2 * β * a₁ * a₂ - 2 * γ * lam ^ 2 * a₁ = 0 ∧ β * a₂ ^ 2 - 6 * γ * lam ^ 2 * a₂ = 0

theorem isCoupledAlgSystem_def (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) :
    IsCoupledAlgSystem β γ lam mu k a₀ a₁ a₂ b₁ b₂ =
      (β * b₂ ^ 2 - 6 * γ * mu ^ 2 * b₂ = 0 ∧ 2 * β * b₁ * b₂ - 2 * γ * mu ^ 2 * b₁ = 0 ∧
      -k ^ 2 * b₂ + β * b₁ ^ 2 + 2 * β * b₂ * a₀ - 8 * γ * mu * lam * b₂ = 0 ∧
      -k ^ 2 * b₁ + 2 * β * b₂ * a₁ + 2 * β * b₁ * a₀ - 2 * γ * mu * lam * b₁ = 0 ∧
      -k ^ 2 * a₀ + β * a₀ ^ 2 + 2 * β * b₂ * a₂ + 2 * β * b₁ * a₁ -
        2 * γ * lam ^ 2 * b₂ - 2 * γ * mu ^ 2 * a₂ = 0 ∧
      -k ^ 2 * a₁ + 2 * β * b₁ * a₂ + 2 * β * a₁ * a₀ - 2 * γ * mu * lam * a₁ = 0 ∧
      -k ^ 2 * a₂ + β * a₁ ^ 2 + 2 * β * a₂ * a₀ - 8 * γ * mu * lam * a₂ = 0 ∧
      2 * β * a₁ * a₂ - 2 * γ * lam ^ 2 * a₁ = 0 ∧ β * a₂ ^ 2 - 6 * γ * lam ^ 2 * a₂ = 0) := by rfl

@[grind =] theorem isCoupledAlgSystem_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledAlgSystem β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      β * b₂ ^ 2 - 6 * γ * mu ^ 2 * b₂ = 0 ∧ 2 * β * b₁ * b₂ - 2 * γ * mu ^ 2 * b₁ = 0 ∧
      -k ^ 2 * b₂ + β * b₁ ^ 2 + 2 * β * b₂ * a₀ - 8 * γ * mu * lam * b₂ = 0 ∧
      -k ^ 2 * b₁ + 2 * β * b₂ * a₁ + 2 * β * b₁ * a₀ - 2 * γ * mu * lam * b₁ = 0 ∧
      -k ^ 2 * a₀ + β * a₀ ^ 2 + 2 * β * b₂ * a₂ + 2 * β * b₁ * a₁ -
        2 * γ * lam ^ 2 * b₂ - 2 * γ * mu ^ 2 * a₂ = 0 ∧
      -k ^ 2 * a₁ + 2 * β * b₁ * a₂ + 2 * β * a₁ * a₀ - 2 * γ * mu * lam * a₁ = 0 ∧
      -k ^ 2 * a₂ + β * a₁ ^ 2 + 2 * β * a₂ * a₀ - 8 * γ * mu * lam * a₂ = 0 ∧
      2 * β * a₁ * a₂ - 2 * γ * lam ^ 2 * a₁ = 0 ∧ β * a₂ ^ 2 - 6 * γ * lam ^ 2 * a₂ = 0 := by
        exact Iff.rfl

/-- **Master Substitution Theorem**: if `w` solves `w' = μ + λ w ^ 2` on an open set `S`, either
`b₁ = b₂ = 0` or `w` never vanishes on `S`, and the coefficients solve `IsCoupledAlgSystem`, then
`Papers.arxiv_2104_14499.laurentDegTwo a₀ a₁ a₂ b₁ b₂ w` is `C^3` on `S` and satisfies
`IsCoupledScalarODEOn` on `S`. -/
theorem isCoupledScalarODEOn_laurentDegTwo {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} {w : ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    (hb : (b₁ = 0 ∧ b₂ = 0) ∨ ∀ ε ∈ S, w ε ≠ 0)
    (halg : IsCoupledAlgSystem β γ lam mu k a₀ a₁ a₂ b₁ b₂) :
    ContDiffOn ℝ 3 (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) S ∧
      IsCoupledScalarODEOn k β γ (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) S := by
  have hb_pt : ∀ ε ∈ S, (b₁ = 0 ∧ b₂ = 0) ∨ w ε ≠ 0 := fun ε hε ↦ hb.elim Or.inl (Or.inr <| · ε hε)
  refine ⟨fun ε hε ↦ ((contDiffAt_laurentDegTwo (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    hS hw hε (hb_pt ε hε)).of_le (by simp)).contDiffWithinAt, fun ε hε ↦ ⟨(contDiffAt_laurentDegTwo
      (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) hS hw hε (hb_pt ε hε)).of_le (by simp), ?_⟩⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := halg
  have hdd := iteratedDeriv_two_laurentDegTwo (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁)
    (b₂ := b₂) hS hw hε (hb_pt ε hε)
  rcases hb_pt ε hε with ⟨rfl, rfl⟩ | hw0
  · rw [sq_laurentDegTwo_of_b_zero a₀ a₁ a₂ w ε, hdd]
    simp only [laurentDegTwo_apply, zero_mul, add_zero]
    linear_combination e5 + w ε * e6 + (w ε) ^ 2 * e7 + (w ε) ^ 3 * e8 + (w ε) ^ 4 * e9
  · rw [sq_laurentDegTwo hw0, hdd, laurentDegTwo_apply]
    have hpow2 : (w ε ^ 2)⁻¹ = (w ε)⁻¹ ^ 2 := by ring
    linear_combination
      ((w ε) ^ 4)⁻¹ * e1 + ((w ε) ^ 3)⁻¹ * e2 + ((w ε) ^ 2)⁻¹ * e3 + (w ε)⁻¹ * e4 +
      e5 + w ε * e6 + (w ε) ^ 2 * e7 + (w ε) ^ 3 * e8 + (w ε) ^ 4 * e9 + (-k ^ 2 * b₂) * hpow2

/-- Parameter Set 1 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet1 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = 4 * lam * γ * mu ∧
  a₀ = 6 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 0

/-- Parameter Set 2 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet2 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = 4 * lam * γ * mu ∧
  a₀ = 6 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β

/-- Parameter Set 3 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet3 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = -4 * lam * γ * mu ∧
  a₀ = 2 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 0

/-- Parameter Set 4 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet4 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = -4 * lam * γ * mu ∧
  a₀ = 2 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β

/-- Parameter Set 5 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet5 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = 16 * lam * γ * mu ∧
  a₀ = 12 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β

/-- Parameter Set 6 for the coupled Boussinesq algebraic system. -/
def IsCoupledSet6 (β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop := k ^ 2 = -16 * lam * γ * mu ∧
  a₀ = -4 * lam * γ * mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β

@[grind =] theorem isCoupledSet1_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet1 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = 4 * lam * γ * mu ∧ a₀ = 6 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 0 := by exact Iff.rfl
@[grind =] theorem isCoupledSet2_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet2 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = 4 * lam * γ * mu ∧ a₀ = 6 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β := by exact Iff.rfl
@[grind =] theorem isCoupledSet3_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet3 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = -4 * lam * γ * mu ∧ a₀ = 2 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 0 := by exact Iff.rfl
@[grind =] theorem isCoupledSet4_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet4 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = -4 * lam * γ * mu ∧ a₀ = 2 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β := by exact Iff.rfl
@[grind =] theorem isCoupledSet5_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet5 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = 16 * lam * γ * mu ∧ a₀ = 12 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β := by
  exact Iff.rfl
@[grind =] theorem isCoupledSet6_iff {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsCoupledSet6 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔ k ^ 2 = -16 * lam * γ * mu ∧ a₀ = -4 * lam * γ *
      mu / β ∧ a₁ = 0 ∧ a₂ = 6 * lam ^ 2 * γ / β ∧ b₁ = 0 ∧ b₂ = 6 * mu ^ 2 * γ / β := by
  exact Iff.rfl

/-- Every parameter tuple satisfying any of Sets 1–6 satisfies `IsCoupledAlgSystem` when `β ≠ 0`.
-/
theorem isCoupledAlgSystem_of_sets {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hβ : β ≠ 0)
    (hsets : IsCoupledSet1 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsCoupledSet2 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsCoupledSet3 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsCoupledSet4 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsCoupledSet5 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsCoupledSet6 β γ lam mu k a₀ a₁ a₂ b₁ b₂) :
    IsCoupledAlgSystem β γ lam mu k a₀ a₁ a₂ b₁ b₂ := by
  rcases hsets with ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ | ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ |
      ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ | ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ |
      ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ | ⟨hk, ha0, ha1, ha2, hb1, hb2⟩ <;>
  · subst a₀ a₁ a₂ b₁ b₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · field_simp [hβ]; (try rw [hk]); ring

private lemma alg_coeff_dichotomy {β γ p c : ℝ} (hβ : β ≠ 0)
    (heq : β * c ^ 2 - 6 * γ * p ^ 2 * c = 0) : c = 0 ∨ c = 6 * p ^ 2 * γ / β := by
  have hfac : c * (β * c - 6 * γ * p ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with rfl | hnz
  · exact Or.inl rfl
  · right; have h1 : β * c = 6 * γ * p ^ 2 := sub_eq_zero.mp hnz; field_simp [hβ]; linarith

private lemma alg_lin_zero {β γ p c₁ c₂ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hp : p ≠ 0)
    (hc : c₂ = 0 ∨ c₂ = 6 * p ^ 2 * γ / β) (heq : 2 * β * c₁ * c₂ - 2 * γ * p ^ 2 * c₁ = 0) :
    c₁ = 0 := by
  rcases hc with rfl | hc2
  · have hmul : -2 * γ * p ^ 2 * c₁ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hp))
  · have hmul : β * c₂ = 6 * γ * p ^ 2 := by rw [hc2]; field_simp [hβ]
    have h10 : 10 * γ * p ^ 2 * c₁ = 0 := by linear_combination heq - 2 * c₁ * hmul
    exact (mul_eq_zero.mp h10).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hγ) (pow_ne_zero 2 hp))

private lemma alg_speed_of_mul_coeff {β γ lam mu k a₀ c : ℝ} (hc0 : c ≠ 0)
    (heq : -k ^ 2 * c + 2 * β * c * a₀ - 8 * γ * mu * lam * c = 0) :
    k ^ 2 = 2 * β * a₀ - 8 * γ * mu * lam := by
  have hfac : c * (-k ^ 2 + 2 * β * a₀ - 8 * γ * mu * lam) = 0 := by linarith
  linarith [(mul_eq_zero.mp hfac).resolve_left hc0]

private lemma alg_branch_2_6 {β γ lam mu k a₀ : ℝ} (hβ : β ≠ 0)
    (hk2 : k ^ 2 = 2 * β * a₀ - 8 * γ * mu * lam)
    (hdisc : (β * a₀ - 2 * lam * γ * mu) * (β * a₀ - 6 * lam * γ * mu) = 0) :
    (k ^ 2 = -4 * lam * γ * mu ∧ a₀ = 2 * lam * γ * mu / β) ∨
      (k ^ 2 = 4 * lam * γ * mu ∧ a₀ = 6 * lam * γ * mu / β) := by
  rcases mul_eq_zero.mp hdisc with ha0_1 | ha0_2
  · have ha0_val : a₀ = 2 * lam * γ * mu / β := by field_simp [hβ]; linarith
    exact Or.inl ⟨by linarith, ha0_val⟩
  · have ha0_val : a₀ = 6 * lam * γ * mu / β := by field_simp [hβ]; linarith
    exact Or.inr ⟨by linarith, ha0_val⟩

/-- **Complete algebraic classification**: assuming `β, γ, λ, μ ≠ 0`, a non-constant tuple
`(a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0)` solves `IsCoupledAlgSystem` if and only if it belongs to
one of Sets 1–6. -/
theorem isCoupledAlgSystem_iff_sets {β γ lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hnonconst : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0) :
    IsCoupledAlgSystem β γ lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      IsCoupledSet1 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsCoupledSet2 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsCoupledSet3 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsCoupledSet4 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsCoupledSet5 β γ lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsCoupledSet6 β γ lam mu k a₀ a₁ a₂ b₁ b₂ := by
  constructor
  · intro ⟨e1, e2, e3, _, e5, _, e7, e8, e9⟩
    have hb2_cases := alg_coeff_dichotomy hβ e1
    have ha2_cases := alg_coeff_dichotomy hβ e9
    have hb1_zero : b₁ = 0 := alg_lin_zero hβ hγ hmu hb2_cases e2
    have ha1_zero : a₁ = 0 := alg_lin_zero hβ hγ hlam ha2_cases e8
    have ha2_ne : a₂ = 6 * lam ^ 2 * γ / β → a₂ ≠ 0 := fun h ↦ by
      rw [h]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) hγ) hβ
    have hb2_ne : b₂ = 6 * mu ^ 2 * γ / β → b₂ ≠ 0 := fun h ↦ by
      rw [h]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hmu)) hγ) hβ
    rcases ha2_cases with ha2 | ha2 <;> rcases hb2_cases with hb2 | hb2
    · exfalso; rcases hnonconst with h | h | h | h <;> simp_all
    · have hk2 : k ^ 2 = 2 * β * a₀ - 8 * γ * mu * lam :=
        alg_speed_of_mul_coeff (hb2_ne hb2) (by rw [hb1_zero] at e3; linear_combination e3)
      have hbmul : β * b₂ = 6 * γ * mu ^ 2 := by rw [hb2]; field_simp [hβ]
      have hdisc : (β * a₀ - 2 * lam * γ * mu) * (β * a₀ - 6 * lam * γ * mu) = 0 := by
        rw [ha1_zero, hb1_zero, ha2, hk2] at e5
        linear_combination -β * e5 - 2 * γ * lam ^ 2 * hbmul
      rcases alg_branch_2_6 hβ hk2 hdisc with ⟨hk2', ha0_val⟩ | ⟨hk2', ha0_val⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hk2', ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
      · exact Or.inr <| Or.inl ⟨hk2', ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
    · have hk2 : k ^ 2 = 2 * β * a₀ - 8 * γ * mu * lam :=
        alg_speed_of_mul_coeff (ha2_ne ha2) (by rw [ha1_zero] at e7; linear_combination e7)
      have hamul : β * a₂ = 6 * γ * lam ^ 2 := by rw [ha2]; field_simp [hβ]
      have hdisc : (β * a₀ - 2 * lam * γ * mu) * (β * a₀ - 6 * lam * γ * mu) = 0 := by
        rw [ha1_zero, hb1_zero, hb2, hk2] at e5
        linear_combination -β * e5 - 2 * γ * mu ^ 2 * hamul
      rcases alg_branch_2_6 hβ hk2 hdisc with ⟨hk2', ha0_val⟩ | ⟨hk2', ha0_val⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨hk2', ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
      · exact Or.inl ⟨hk2', ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
    · have hk2 : k ^ 2 = 2 * β * a₀ - 8 * γ * mu * lam :=
        alg_speed_of_mul_coeff (ha2_ne ha2) (by rw [ha1_zero] at e7; linear_combination e7)
      have hamul : β * a₂ = 6 * γ * lam ^ 2 := by rw [ha2]; field_simp [hβ]
      have hbmul : β * b₂ = 6 * γ * mu ^ 2 := by rw [hb2]; field_simp [hβ]
      have hdisc : (β * a₀ - 12 * lam * γ * mu) * (β * a₀ + 4 * lam * γ * mu) = 0 := by
        rw [ha1_zero, hb1_zero, hk2] at e5
        linear_combination -β * e5 + (2 * β * a₂ - 2 * γ * lam ^ 2) * hbmul +
          10 * γ * mu ^ 2 * hamul
      rcases mul_eq_zero.mp hdisc with ha0_1 | ha0_2
      · have ha0_val : a₀ = 12 * lam * γ * mu / β := by field_simp [hβ]; linarith
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨by linarith, ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
      · have ha0_val : a₀ = -4 * lam * γ * mu / β := by field_simp [hβ]; linarith
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨by linarith, ha0_val, ha1_zero, ha2, hb1_zero, hb2⟩
  · exact isCoupledAlgSystem_of_sets hβ

/-- Real wave-speed obstruction for Sets 1, 2, and 5: when `0 < λ * μ` and `γ < 0`, neither
`k^2 = 4 λ γ μ` nor `k^2 = 16 λ γ μ` has a real solution `k : ℝ`. -/
theorem coupled_no_real_speed_pos_neg_gamma {lam mu γ : ℝ} (hlm : 0 < lam * mu) (hγ : γ < 0) :
    (¬ ∃ k : ℝ, k ^ 2 = 4 * lam * γ * mu) ∧ (¬ ∃ k : ℝ, k ^ 2 = 16 * lam * γ * mu) := by
  have hneg : lam * γ * mu < 0 := by
    rw [show lam * γ * mu = (lam * mu) * γ by ring]; exact mul_neg_of_pos_of_neg hlm hγ
  exact ⟨fun ⟨k, hk⟩ ↦ by nlinarith [sq_nonneg k], fun ⟨k, hk⟩ ↦ by nlinarith [sq_nonneg k]⟩

/-- Real wave-speed obstruction for Sets 3, 4, and 6: when `0 < λ * μ` and `0 < γ`, neither
`k^2 = -4 λ γ μ` nor `k^2 = -16 λ γ μ` has a real solution `k : ℝ`. -/
theorem coupled_no_real_speed_pos_pos_gamma {lam mu γ : ℝ} (hlm : 0 < lam * mu) (hγ : 0 < γ) :
    (¬ ∃ k : ℝ, k ^ 2 = -4 * lam * γ * mu) ∧ (¬ ∃ k : ℝ, k ^ 2 = -16 * lam * γ * mu) := by
  have hpos : 0 < lam * γ * mu := by
    rw [show lam * γ * mu = (lam * mu) * γ by ring]; exact mul_pos hlm hγ
  exact ⟨fun ⟨k, hk⟩ ↦ by nlinarith [sq_nonneg k], fun ⟨k, hk⟩ ↦ by nlinarith [sq_nonneg k]⟩

/-! ### 4. All 16 Explicit Exact Solution Pairs `(u₁, v₁)`–`(u₁₆, v₁₆)` -/

/-- Exact traveling-wave profile `u₁` (Solution 1, Case (i), trigonometric). -/
noncomputable def coupledSolU1 (β γ lam mu C D ε : ℝ) : ℝ :=
  6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2
theorem coupledSolU1_def (β γ lam mu C D ε : ℝ) : coupledSolU1 β γ lam mu C D ε =
    6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU1_apply (β γ lam mu C D ε : ℝ) : coupledSolU1 β γ lam mu C D ε =
    6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 := by rfl
/-- Companion component `v₁ = -k * u₁` (Solution 1, Case (i), trigonometric). -/
noncomputable def coupledSolV1 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU1 β γ lam mu C D ε
theorem coupledSolV1_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV1 k β γ lam mu C D ε = -k * coupledSolU1 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV1_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV1 k β γ lam mu C D ε = -k * coupledSolU1 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₂` (Solution 1, Case (ii), hyperbolic). -/
noncomputable def coupledSolU2 (β γ lam mu C D ε : ℝ) : ℝ :=
  6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2
theorem coupledSolU2_def (β γ lam mu C D ε : ℝ) : coupledSolU2 β γ lam mu C D ε =
    6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU2_apply (β γ lam mu C D ε : ℝ) : coupledSolU2 β γ lam mu C D ε =
    6 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 := by rfl
/-- Companion component `v₂ = -k * u₂` (Solution 1, Case (ii), hyperbolic). -/
noncomputable def coupledSolV2 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU2 β γ lam mu C D ε
theorem coupledSolV2_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV2 k β γ lam mu C D ε = -k * coupledSolU2 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV2_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV2 k β γ lam mu C D ε = -k * coupledSolU2 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₃` (Solution 1, Case (iii), rational). -/
noncomputable def coupledSolU3 (β γ C D ε : ℝ) : ℝ := (6 * γ / β) * (C / (C * ε + D)) ^ 2
theorem coupledSolU3_def (β γ C D ε : ℝ) :
    coupledSolU3 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU3_apply (β γ C D ε : ℝ) :
    coupledSolU3 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
/-- Companion component `v₃ = -k * u₃` (Solution 1, Case (iii), rational). -/
noncomputable def coupledSolV3 (k β γ C D ε : ℝ) : ℝ := -k * coupledSolU3 β γ C D ε
theorem coupledSolV3_def (k β γ C D ε : ℝ) :
    coupledSolV3 k β γ C D ε = -k * coupledSolU3 β γ C D ε := by rfl
@[simp, grind =] theorem coupledSolV3_apply (k β γ C D ε : ℝ) :
    coupledSolV3 k β γ C D ε = -k * coupledSolU3 β γ C D ε := by rfl

/-- Exact traveling-wave profile `u₄` (Solution 2, Case (i), trigonometric). -/
noncomputable def coupledSolU4 (β γ lam mu C D ε : ℝ) : ℝ :=
  6 * lam * γ * mu / β + (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU4_def (β γ lam mu C D ε : ℝ) : coupledSolU4 β γ lam mu C D ε =
    6 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU4_apply (β γ lam mu C D ε : ℝ) : coupledSolU4 β γ lam mu C D ε =
    6 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₄ = -k * u₄` (Solution 2, Case (i), trigonometric). -/
noncomputable def coupledSolV4 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU4 β γ lam mu C D ε
theorem coupledSolV4_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV4 k β γ lam mu C D ε = -k * coupledSolU4 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV4_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV4 k β γ lam mu C D ε = -k * coupledSolU4 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₅` (Solution 2, Case (ii), hyperbolic). -/
noncomputable def coupledSolU5 (β γ lam mu C D ε : ℝ) : ℝ :=
  6 * lam * γ * mu / β + (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU5_def (β γ lam mu C D ε : ℝ) : coupledSolU5 β γ lam mu C D ε =
    6 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU5_apply (β γ lam mu C D ε : ℝ) : coupledSolU5 β γ lam mu C D ε =
    6 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₅ = -k * u₅` (Solution 2, Case (ii), hyperbolic). -/
noncomputable def coupledSolV5 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU5 β γ lam mu C D ε
theorem coupledSolV5_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV5 k β γ lam mu C D ε = -k * coupledSolU5 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV5_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV5 k β γ lam mu C D ε = -k * coupledSolU5 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₆` (Solution 3, Case (i), trigonometric). -/
noncomputable def coupledSolU6 (β γ lam mu C D ε : ℝ) : ℝ :=
  2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2
theorem coupledSolU6_def (β γ lam mu C D ε : ℝ) : coupledSolU6 β γ lam mu C D ε =
    2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU6_apply (β γ lam mu C D ε : ℝ) : coupledSolU6 β γ lam mu C D ε =
    2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 := by rfl
/-- Companion component `v₆ = -k * u₆` (Solution 3, Case (i), trigonometric). -/
noncomputable def coupledSolV6 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU6 β γ lam mu C D ε
theorem coupledSolV6_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV6 k β γ lam mu C D ε = -k * coupledSolU6 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV6_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV6 k β γ lam mu C D ε = -k * coupledSolU6 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₇` (Solution 3, Case (ii), hyperbolic). -/
noncomputable def coupledSolU7 (β γ lam mu C D ε : ℝ) : ℝ :=
  2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2
theorem coupledSolU7_def (β γ lam mu C D ε : ℝ) : coupledSolU7 β γ lam mu C D ε =
    2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU7_apply (β γ lam mu C D ε : ℝ) : coupledSolU7 β γ lam mu C D ε =
    2 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 := by rfl
/-- Companion component `v₇ = -k * u₇` (Solution 3, Case (ii), hyperbolic). -/
noncomputable def coupledSolV7 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU7 β γ lam mu C D ε
theorem coupledSolV7_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV7 k β γ lam mu C D ε = -k * coupledSolU7 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV7_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV7 k β γ lam mu C D ε = -k * coupledSolU7 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₈` (Solution 3, Case (iii), rational). -/
noncomputable def coupledSolU8 (β γ C D ε : ℝ) : ℝ := (6 * γ / β) * (C / (C * ε + D)) ^ 2
theorem coupledSolU8_def (β γ C D ε : ℝ) :
    coupledSolU8 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU8_apply (β γ C D ε : ℝ) :
    coupledSolU8 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
/-- Companion component `v₈ = -k * u₈` (Solution 3, Case (iii), rational). -/
noncomputable def coupledSolV8 (k β γ C D ε : ℝ) : ℝ := -k * coupledSolU8 β γ C D ε
theorem coupledSolV8_def (k β γ C D ε : ℝ) :
    coupledSolV8 k β γ C D ε = -k * coupledSolU8 β γ C D ε := by rfl
@[simp, grind =] theorem coupledSolV8_apply (k β γ C D ε : ℝ) :
    coupledSolV8 k β γ C D ε = -k * coupledSolU8 β γ C D ε := by rfl

/-- Exact traveling-wave profile `u₉` (Solution 4, Case (i), trigonometric). -/
noncomputable def coupledSolU9 (β γ lam mu C D ε : ℝ) : ℝ :=
  2 * lam * γ * mu / β + (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU9_def (β γ lam mu C D ε : ℝ) : coupledSolU9 β γ lam mu C D ε =
    2 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU9_apply (β γ lam mu C D ε : ℝ) : coupledSolU9 β γ lam mu C D ε =
    2 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₉ = -k * u₉` (Solution 4, Case (i), trigonometric). -/
noncomputable def coupledSolV9 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU9 β γ lam mu C D ε
theorem coupledSolV9_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV9 k β γ lam mu C D ε = -k * coupledSolU9 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV9_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV9 k β γ lam mu C D ε = -k * coupledSolU9 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₀` (Solution 4, Case (ii), hyperbolic). -/
noncomputable def coupledSolU10 (β γ lam mu C D ε : ℝ) : ℝ :=
  2 * lam * γ * mu / β + (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU10_def (β γ lam mu C D ε : ℝ) : coupledSolU10 β γ lam mu C D ε =
    2 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU10_apply (β γ lam mu C D ε : ℝ) :
    coupledSolU10 β γ lam mu C D ε = 2 * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₁₀ = -k * u₁₀` (Solution 4, Case (ii), hyperbolic). -/
noncomputable def coupledSolV10 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU10 β γ lam mu C D ε
theorem coupledSolV10_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV10 k β γ lam mu C D ε = -k * coupledSolU10 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV10_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV10 k β γ lam mu C D ε = -k * coupledSolU10 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₁` (Solution 5, Case (i), trigonometric). -/
noncomputable def coupledSolU11 (β γ lam mu C D ε : ℝ) : ℝ :=
  12 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
    (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU11_def (β γ lam mu C D ε : ℝ) : coupledSolU11 β γ lam mu C D ε =
    12 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU11_apply (β γ lam mu C D ε : ℝ) :
    coupledSolU11 β γ lam mu C D ε = 12 * lam * γ * mu / β +
      (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₁₁ = -k * u₁₁` (Solution 5, Case (i), trigonometric). -/
noncomputable def coupledSolV11 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU11 β γ lam mu C D ε
theorem coupledSolV11_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV11 k β γ lam mu C D ε = -k * coupledSolU11 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV11_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV11 k β γ lam mu C D ε = -k * coupledSolU11 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₂` (Solution 5, Case (ii), hyperbolic, preserving the inner
minus sign inside the `(-2)`-power as printed in the source). -/
noncomputable def coupledSolU12 (β γ lam mu C D ε : ℝ) : ℝ :=
  12 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
    (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ)
theorem coupledSolU12_def (β γ lam mu C D ε : ℝ) : coupledSolU12 β γ lam mu C D ε =
    12 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
        (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU12_apply (β γ lam mu C D ε : ℝ) :
    coupledSolU12 β γ lam mu C D ε =
      12 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
        (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
          (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₁₂ = -k * u₁₂` (Solution 5, Case (ii), hyperbolic). -/
noncomputable def coupledSolV12 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU12 β γ lam mu C D ε
theorem coupledSolV12_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV12 k β γ lam mu C D ε = -k * coupledSolU12 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV12_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV12 k β γ lam mu C D ε = -k * coupledSolU12 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₃` (Solution 5, Case (iii), rational). -/
noncomputable def coupledSolU13 (β γ C D ε : ℝ) : ℝ := (6 * γ / β) * (C / (C * ε + D)) ^ 2
theorem coupledSolU13_def (β γ C D ε : ℝ) :
    coupledSolU13 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU13_apply (β γ C D ε : ℝ) :
    coupledSolU13 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
/-- Companion component `v₁₃ = -k * u₁₃` (Solution 5, Case (iii), rational). -/
noncomputable def coupledSolV13 (k β γ C D ε : ℝ) : ℝ := -k * coupledSolU13 β γ C D ε
theorem coupledSolV13_def (k β γ C D ε : ℝ) :
    coupledSolV13 k β γ C D ε = -k * coupledSolU13 β γ C D ε := by rfl
@[simp, grind =] theorem coupledSolV13_apply (k β γ C D ε : ℝ) :
    coupledSolV13 k β γ C D ε = -k * coupledSolU13 β γ C D ε := by rfl

/-- Exact traveling-wave profile `u₁₄` (Solution 6, Case (i), trigonometric). -/
noncomputable def coupledSolU14 (β γ lam mu C D ε : ℝ) : ℝ :=
  -4 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
    (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)
theorem coupledSolU14_def (β γ lam mu C D ε : ℝ) : coupledSolU14 β γ lam mu C D ε =
    -4 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU14_apply (β γ lam mu C D ε : ℝ) :
    coupledSolU14 β γ lam mu C D ε = -4 * lam * γ * mu / β +
      (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₁₄ = -k * u₁₄` (Solution 6, Case (i), trigonometric). -/
noncomputable def coupledSolV14 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU14 β γ lam mu C D ε
theorem coupledSolV14_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV14 k β γ lam mu C D ε = -k * coupledSolU14 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV14_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV14 k β γ lam mu C D ε = -k * coupledSolU14 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₅` (Solution 6, Case (ii), hyperbolic, preserving the inner
minus sign inside the `(-2)`-power as printed in the source). -/
noncomputable def coupledSolU15 (β γ lam mu C D ε : ℝ) : ℝ :=
  -4 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
    (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ)
theorem coupledSolU15_def (β γ lam mu C D ε : ℝ) : coupledSolU15 β γ lam mu C D ε =
    -4 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
        (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem coupledSolU15_apply (β γ lam mu C D ε : ℝ) :
    coupledSolU15 β γ lam mu C D ε =
      -4 * lam * γ * mu / β + (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2 +
        (6 * mu ^ 2 * γ / β) * (-(Real.sqrt |mu * lam| / lam) *
          (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ (-2 : ℤ) := by rfl
/-- Companion component `v₁₅ = -k * u₁₅` (Solution 6, Case (ii), hyperbolic). -/
noncomputable def coupledSolV15 (k β γ lam mu C D ε : ℝ) : ℝ := -k * coupledSolU15 β γ lam mu C D ε
theorem coupledSolV15_def (k β γ lam mu C D ε : ℝ) :
    coupledSolV15 k β γ lam mu C D ε = -k * coupledSolU15 β γ lam mu C D ε := by rfl
@[simp, grind =] theorem coupledSolV15_apply (k β γ lam mu C D ε : ℝ) :
    coupledSolV15 k β γ lam mu C D ε = -k * coupledSolU15 β γ lam mu C D ε := by rfl

/-- Exact traveling-wave profile `u₁₆` (Solution 6, Case (iii), rational). -/
noncomputable def coupledSolU16 (β γ C D ε : ℝ) : ℝ := (6 * γ / β) * (C / (C * ε + D)) ^ 2
theorem coupledSolU16_def (β γ C D ε : ℝ) :
    coupledSolU16 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
@[simp, grind =] theorem coupledSolU16_apply (β γ C D ε : ℝ) :
    coupledSolU16 β γ C D ε = (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by rfl
/-- Companion component `v₁₆ = -k * u₁₆` (Solution 6, Case (iii), rational). -/
noncomputable def coupledSolV16 (k β γ C D ε : ℝ) : ℝ := -k * coupledSolU16 β γ C D ε
theorem coupledSolV16_def (k β γ C D ε : ℝ) :
    coupledSolV16 k β γ C D ε = -k * coupledSolU16 β γ C D ε := by rfl
@[simp, grind =] theorem coupledSolV16_apply (k β γ C D ε : ℝ) :
    coupledSolV16 k β γ C D ε = -k * coupledSolU16 β γ C D ε := by rfl

/-! ### 5. Laurent Reductions and PDE Solution Theorems for All 16 Pairs -/

private lemma zpow_neg_two_eq_inv_sq (r : ℝ) : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by simp [zpow_neg]

private lemma coupled_trig_sq_laurent {lam mu : ℝ} (hpos : 0 < lam * mu) (a₀ a₂ C D ε : ℝ) :
    a₀ + a₂ * (riccatiTrigRatio lam mu C D ε) ^ 2 =
      laurentDegTwo a₀ 0 a₂ 0 0 (riccatiTrigRatioSigned lam mu C D) ε := by
  rw [riccatiTrigRatio_sq_eq_signed hpos]; simp [laurentDegTwo_apply]

private lemma coupled_trig_inv_sq_laurent {lam mu : ℝ} (hpos : 0 < lam * mu) (a₀ b₂ C D ε : ℝ) :
    a₀ + b₂ * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) =
      laurentDegTwo a₀ 0 0 0 b₂ (riccatiTrigRatioSigned lam mu C D) ε := by
  rw [zpow_neg_two_eq_inv_sq, riccatiTrigRatio_inv_sq_eq_signed hpos]; simp [laurentDegTwo_apply]

private lemma coupled_trig_both_laurent {lam mu : ℝ} (hpos : 0 < lam * mu)
    (a₀ a₂ b₂ C D ε : ℝ) :
    a₀ + a₂ * (riccatiTrigRatio lam mu C D ε) ^ 2 +
        b₂ * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ) =
      laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatioSigned lam mu C D) ε := by
  rw [zpow_neg_two_eq_inv_sq, riccatiTrigRatio_inv_sq_eq_signed hpos,
    riccatiTrigRatio_sq_eq_signed hpos]
  simp [laurentDegTwo_apply]

/-- Equivalence of `coupledSolU12` with the standard `laurentDegTwo` hyperbolic form (eliminating
the source's redundant inner minus sign inside `(-2 : ℤ)`). -/
theorem coupledSolU12_eq_laurent (β γ lam mu C D ε : ℝ) :
    coupledSolU12 β γ lam mu C D ε =
      laurentDegTwo (12 * lam * γ * mu / β) 0 (6 * lam ^ 2 * γ / β) 0 (6 * mu ^ 2 * γ / β)
        (riccatiHypRatio lam mu C D) ε := by
  rw [coupledSolU12_apply, zpow_neg_two_eq_inv_sq]
  have hsq : (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ 2 =
      (riccatiHypRatio lam mu C D ε) ^ 2 := by rw [riccatiHypRatio_apply]; ring
  rw [hsq]; simp [laurentDegTwo_apply]

/-- Equivalence of `coupledSolU15` with the standard `laurentDegTwo` hyperbolic form (eliminating
the source's redundant inner minus sign inside `(-2 : ℤ)`). -/
theorem coupledSolU15_eq_laurent (β γ lam mu C D ε : ℝ) :
    coupledSolU15 β γ lam mu C D ε =
      laurentDegTwo (-4 * lam * γ * mu / β) 0 (6 * lam ^ 2 * γ / β) 0 (6 * mu ^ 2 * γ / β)
        (riccatiHypRatio lam mu C D) ε := by
  rw [coupledSolU15_apply, zpow_neg_two_eq_inv_sq]
  have hsq : (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D ε / riccatiHypDenom lam mu C D ε))) ^ 2 =
      (riccatiHypRatio lam mu C D ε) ^ 2 := by rw [riccatiHypRatio_apply]; ring
  rw [hsq]; simp [laurentDegTwo_apply]

/-- `Papers.arxiv_2104_14499.laurentDegTwo` specialization for the rational profile (`μ = 0`). -/
theorem coupled_laurentDegTwo_riccatiRatRatio_eq {lam : ℝ} (hlam : lam ≠ 0) (β γ C D ε : ℝ) :
    laurentDegTwo 0 0 (6 * lam ^ 2 * γ / β) 0 0 (riccatiRatRatio lam C D) ε =
      (6 * γ / β) * (C / (C * ε + D)) ^ 2 := by
  simp only [laurentDegTwo_apply, zero_mul, add_zero, zero_add, riccatiRatRatio_apply]
  field_simp [hlam]

private lemma coupled_pde_of_trig_bzero {α k β γ lam mu C D a₀ a₂ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hpos : 0 < lam * mu)
    (halg : IsCoupledAlgSystem β γ lam mu k a₀ 0 a₂ 0 0) {U : ℝ → ℝ}
    (hU : ∀ ε, U ε = laurentDegTwo a₀ 0 a₂ 0 0 (riccatiTrigRatioSigned lam mu C D) ε) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  rw [show U = laurentDegTwo a₀ 0 a₂ 0 0 (riccatiTrigRatioSigned lam mu C D) from funext hU]
  obtain ⟨hS, hw⟩ := isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned hpos C D
  obtain ⟨hcd3, hode⟩ := isCoupledScalarODEOn_laurentDegTwo hS hw (Or.inl ⟨rfl, rfl⟩) halg
  exact isCoupledConformableBoussinesqSolOn_of_scalarODE hα hS hcd3 hode

private lemma coupled_pde_of_trig_bipole {α k β γ lam mu C D a₀ a₂ b₂ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hpos : 0 < lam * mu)
    (halg : IsCoupledAlgSystem β γ lam mu k a₀ 0 a₂ 0 b₂) {U : ℝ → ℝ}
    (hU : ∀ ε, U ε = laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatioSigned lam mu C D) ε) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  rw [show U = laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatioSigned lam mu C D) from funext hU]
  obtain ⟨hS, hw⟩ := isOpen_and_isRiccatiSolOn_riccatiTrigBipole hpos C D
  obtain ⟨hcd3, hode⟩ := isCoupledScalarODEOn_laurentDegTwo hS hw
    (Or.inr fun _ ⟨hd, hn⟩ ↦ riccatiTrigRatioSigned_ne_zero hpos hd hn) halg
  exact isCoupledConformableBoussinesqSolOn_of_scalarODE hα hS hcd3 hode

private lemma coupled_pde_of_hyp_bzero {α k β γ lam mu C D a₀ a₂ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hneg : lam * mu < 0)
    (halg : IsCoupledAlgSystem β γ lam mu k a₀ 0 a₂ 0 0)
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = laurentDegTwo a₀ 0 a₂ 0 0 (riccatiHypRatio lam mu C D) ε) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  rw [show U = laurentDegTwo a₀ 0 a₂ 0 0 (riccatiHypRatio lam mu C D) from funext hU]
  obtain ⟨hcd3, hode⟩ := isCoupledScalarODEOn_laurentDegTwo (isOpen_riccatiHypDom lam mu C D)
    (isRiccatiSolOn_riccatiHypRatio hneg C D) (Or.inl ⟨rfl, rfl⟩) halg
  exact isCoupledConformableBoussinesqSolOn_of_scalarODE hα
    (isOpen_riccatiHypDom lam mu C D) hcd3 hode

private lemma coupled_pde_of_hyp_bipole {α k β γ lam mu C D a₀ a₂ b₂ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hneg : lam * mu < 0)
    (halg : IsCoupledAlgSystem β γ lam mu k a₀ 0 a₂ 0 b₂)
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiHypRatio lam mu C D) ε) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  rw [show U = laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiHypRatio lam mu C D) from funext hU]
  have hS := isOpen_riccatiHypBipoleDom lam mu C D
  obtain ⟨hcd3, hode⟩ := isCoupledScalarODEOn_laurentDegTwo hS
    ((isRiccatiSolOn_riccatiHypRatio hneg C D).mono (fun _ h ↦ h.1))
    (Or.inr fun _ ⟨hd, hn⟩ ↦ riccatiHypRatio_ne_zero hneg hd hn) halg
  exact isCoupledConformableBoussinesqSolOn_of_scalarODE hα hS hcd3 hode

private lemma coupled_pde_of_rat_stationary {α β γ C D : ℝ} (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ (6 * γ / β) * (C / (C * conformableWaveCoord 0 α x t + D)) ^ 2)
      (fun x t ↦ -0 * ((6 * γ / β) * (C / (C * conformableWaveCoord 0 α x t + D)) ^ 2))
      {p | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} := by
  have halg : IsCoupledAlgSystem β γ 1 0 0 0 0 (6 * 1 ^ 2 * γ / β) 0 0 :=
    isCoupledAlgSystem_of_sets hβ (Or.inl ⟨by ring, by ring, rfl, rfl, rfl, rfl⟩)
  obtain ⟨hcd3, hode⟩ := isCoupledScalarODEOn_laurentDegTwo (isOpen_riccatiRatDom C D)
    (isRiccatiSolOn_riccatiRatRatio one_ne_zero C D) (Or.inl ⟨rfl, rfl⟩) halg
  have hres := isCoupledConformableBoussinesqSolOn_of_scalarODE hα
    (isOpen_riccatiRatDom C D) hcd3 hode
  rwa [funext (coupled_laurentDegTwo_riccatiRatRatio_eq one_ne_zero β γ C D)] at hres

private lemma sq_eq_four_mul_of_branch {k sgn lam γ mu : ℝ} (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -2 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 2 * Real.sqrt (sgn * lam * γ * mu)) :
    k ^ 2 = sgn * 4 * lam * γ * mu := by
  rcases hk with rfl | rfl <;> (rw [mul_pow, Real.sq_sqrt hnonneg]; ring)

private lemma sq_eq_sixteen_mul_of_branch {k sgn lam γ mu : ℝ} (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -4 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 4 * Real.sqrt (sgn * lam * γ * mu)) :
    k ^ 2 = sgn * 16 * lam * γ * mu := by
  rcases hk with rfl | rfl <;> (rw [mul_pow, Real.sq_sqrt hnonneg]; ring)

private lemma coupled_trig_bzero_set {α k β γ lam mu C D c₀ sgn : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu) (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -2 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 2 * Real.sqrt (sgn * lam * γ * mu))
    (hsgn : k ^ 2 = sgn * 4 * lam * γ * mu →
      IsCoupledAlgSystem β γ lam mu k (c₀ * lam * γ * mu / β) 0 (6 * lam ^ 2 * γ / β) 0 0)
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = c₀ * lam * γ * mu / β +
      (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} :=
  coupled_pde_of_trig_bzero hα hpos (hsgn (sq_eq_four_mul_of_branch hnonneg hk))
    (fun ε ↦ by rw [hU ε]; exact coupled_trig_sq_laurent hpos _ _ C D ε)

private lemma coupled_hyp_bzero_set {α k β γ lam mu C D c₀ sgn : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0) (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -2 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 2 * Real.sqrt (sgn * lam * γ * mu))
    (hsgn : k ^ 2 = sgn * 4 * lam * γ * mu →
      IsCoupledAlgSystem β γ lam mu k (c₀ * lam * γ * mu / β) 0 (6 * lam ^ 2 * γ / β) 0 0)
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = c₀ * lam * γ * mu / β +
      (6 * lam ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ 2) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} :=
  coupled_pde_of_hyp_bzero hα hneg (hsgn (sq_eq_four_mul_of_branch hnonneg hk))
    (fun ε ↦ by simp [hU ε, laurentDegTwo_apply])

private lemma coupled_trig_inv_bipole_set {α k β γ lam mu C D c₀ sgn : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu) (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -2 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 2 * Real.sqrt (sgn * lam * γ * mu))
    (hsgn : k ^ 2 = sgn * 4 * lam * γ * mu →
      IsCoupledAlgSystem β γ lam mu k (c₀ * lam * γ * mu / β) 0 0 0 (6 * mu ^ 2 * γ / β))
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = c₀ * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} :=
  coupled_pde_of_trig_bipole hα hpos (hsgn (sq_eq_four_mul_of_branch hnonneg hk))
    (fun ε ↦ by rw [hU ε]; exact coupled_trig_inv_sq_laurent hpos _ _ C D ε)

private lemma coupled_hyp_inv_bipole_set {α k β γ lam mu C D c₀ sgn : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0) (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -2 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 2 * Real.sqrt (sgn * lam * γ * mu))
    (hsgn : k ^ 2 = sgn * 4 * lam * γ * mu →
      IsCoupledAlgSystem β γ lam mu k (c₀ * lam * γ * mu / β) 0 0 0 (6 * mu ^ 2 * γ / β))
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = c₀ * lam * γ * mu / β +
      (6 * mu ^ 2 * γ / β) * (riccatiHypRatio lam mu C D ε) ^ (-2 : ℤ)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} :=
  coupled_pde_of_hyp_bipole hα hneg (hsgn (sq_eq_four_mul_of_branch hnonneg hk))
    (fun ε ↦ by simp [hU ε, laurentDegTwo_apply])

private lemma coupled_trig_both_bipole_set {α k β γ lam mu C D c₀ sgn : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ sgn * lam * γ * mu)
    (hk : k = -4 * Real.sqrt (sgn * lam * γ * mu) ∨ k = 4 * Real.sqrt (sgn * lam * γ * mu))
    (hsgn : k ^ 2 = sgn * 16 * lam * γ * mu → IsCoupledAlgSystem β γ lam mu k
      (c₀ * lam * γ * mu / β) 0 (6 * lam ^ 2 * γ / β) 0 (6 * mu ^ 2 * γ / β))
    {U : ℝ → ℝ} (hU : ∀ ε, U ε = c₀ * lam * γ * mu / β +
      (6 * lam ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ 2 +
      (6 * mu ^ 2 * γ / β) * (riccatiTrigRatio lam mu C D ε) ^ (-2 : ℤ)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ U (conformableWaveCoord k α x t)) (fun x t ↦ -k * U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} :=
  coupled_pde_of_trig_bipole hα hpos (hsgn (sq_eq_sixteen_mul_of_branch hnonneg hk))
    (fun ε ↦ by rw [hU ε]; exact coupled_trig_both_laurent hpos _ _ _ C D ε)

/-- PDE verification for Solution 1, Case (i) (`(u₁, v₁)`): trigonometric solution for Set 1. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol1 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -2 * Real.sqrt (lam * γ * mu) ∨ k = 2 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU1 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV1 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV1_def] using coupled_trig_bzero_set (c₀ := 6) (sgn := 1) hα hpos
    (by simpa using hnonneg) (by simpa using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ (Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU1_apply β γ lam mu C D)

/-- PDE verification for Solution 1, Case (ii) (`(u₂, v₂)`): hyperbolic solution for Set 1. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol2 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -2 * Real.sqrt (lam * γ * mu) ∨ k = 2 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU2 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV2 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV2_def] using coupled_hyp_bzero_set (c₀ := 6) (sgn := 1) hα hneg
    (by simpa using hnonneg) (by simpa using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ (Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU2_apply β γ lam mu C D)

/-- PDE verification for Solution 1, Case (iii) (`(u₃, v₃)`): stationary rational (`k = 0`). -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol3 {α β γ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) : IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU3 β γ C D (conformableWaveCoord 0 α x t))
      (fun x t ↦ coupledSolV3 0 β γ C D (conformableWaveCoord 0 α x t))
      {p | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} := by
  simpa only [coupledSolV3_def, coupledSolU3_def] using coupled_pde_of_rat_stationary hα hβ

/-- PDE verification for Solution 2, Case (i) (`(u₄, v₄)`): trigonometric solution for Set 2. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol4 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -2 * Real.sqrt (lam * γ * mu) ∨ k = 2 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU4 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV4 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV4_def] using coupled_trig_inv_bipole_set (c₀ := 6) (sgn := 1) hα hpos
    (by simpa using hnonneg) (by simpa using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU4_apply β γ lam mu C D)

/-- PDE verification for Solution 2, Case (ii) (`(u₅, v₅)`): hyperbolic solution for Set 2. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol5 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -2 * Real.sqrt (lam * γ * mu) ∨ k = 2 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU5 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV5 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV5_def] using coupled_hyp_inv_bipole_set (c₀ := 6) (sgn := 1) hα hneg
    (by simpa using hnonneg) (by simpa using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU5_apply β γ lam mu C D)

/-- PDE verification for Solution 3, Case (i) (`(u₆, v₆)`): trigonometric solution for Set 3. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol6 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -2 * Real.sqrt (-lam * γ * mu) ∨ k = 2 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU6 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV6 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV6_def] using coupled_trig_bzero_set (c₀ := 2) (sgn := -1) hα hpos
    (by linarith) (by simpa [neg_mul] using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU6_apply β γ lam mu C D)

/-- PDE verification for Solution 3, Case (ii) (`(u₇, v₇)`): hyperbolic solution for Set 3. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol7 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -2 * Real.sqrt (-lam * γ * mu) ∨ k = 2 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU7 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV7 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV7_def] using coupled_hyp_bzero_set (c₀ := 2) (sgn := -1) hα hneg
    (by linarith) (by simpa [neg_mul] using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU7_apply β γ lam mu C D)

/-- PDE verification for Solution 3, Case (iii) (`(u₈, v₈)`): stationary rational (`k = 0`). -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol8 {α β γ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) : IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU8 β γ C D (conformableWaveCoord 0 α x t))
      (fun x t ↦ coupledSolV8 0 β γ C D (conformableWaveCoord 0 α x t))
      {p | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} := by
  simpa only [coupledSolV8_def, coupledSolU8_def] using coupled_pde_of_rat_stationary hα hβ

/-- PDE verification for Solution 4, Case (i) (`(u₉, v₉)`): trigonometric solution for Set 4. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol9 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -2 * Real.sqrt (-lam * γ * mu) ∨ k = 2 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU9 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV9 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV9_def] using coupled_trig_inv_bipole_set (c₀ := 2) (sgn := -1) hα hpos
    (by linarith) (by simpa [neg_mul] using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU9_apply β γ lam mu C D)

/-- PDE verification for Solution 4, Case (ii) (`(u₁₀, v₁₀)`): hyperbolic solution for Set 4. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol10 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -2 * Real.sqrt (-lam * γ * mu) ∨ k = 2 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU10 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV10 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV10_def] using coupled_hyp_inv_bipole_set (c₀ := 2) (sgn := -1) hα hneg
    (by linarith) (by simpa [neg_mul] using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU10_apply β γ lam mu C D)

/-- PDE verification for Solution 5, Case (i) (`(u₁₁, v₁₁)`): trigonometric solution for Set 5. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol11 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -4 * Real.sqrt (lam * γ * mu) ∨ k = 4 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU11 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV11 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV11_def] using coupled_trig_both_bipole_set (c₀ := 12) (sgn := 1) hα hpos
    (by simpa using hnonneg) (by simpa using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU11_apply β γ lam mu C D)

/-- PDE verification for Solution 5, Case (ii) (`(u₁₂, v₁₂)`): hyperbolic solution for Set 5. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol12 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ lam * γ * mu)
    (hk : k = -4 * Real.sqrt (lam * γ * mu) ∨ k = 4 * Real.sqrt (lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU12 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV12 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hk2 : k ^ 2 = 16 * lam * γ * mu := by
    have h := sq_eq_sixteen_mul_of_branch (sgn := 1) (by simpa using hnonneg) (by simpa using hk)
    linarith
  simpa only [coupledSolV12_def] using coupled_pde_of_hyp_bipole hα hneg
    (isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hk2, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU12_eq_laurent β γ lam mu C D)

/-- PDE verification for Solution 5, Case (iii) (`(u₁₃, v₁₃)`): stationary rational (`k = 0`). -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol13 {α β γ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) : IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU13 β γ C D (conformableWaveCoord 0 α x t))
      (fun x t ↦ coupledSolV13 0 β γ C D (conformableWaveCoord 0 α x t))
      {p | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} := by
  simpa only [coupledSolV13_def, coupledSolU13_def] using coupled_pde_of_rat_stationary hα hβ

/-- PDE verification for Solution 6, Case (i) (`(u₁₄, v₁₄)`): trigonometric solution for Set 6. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol14 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hpos : 0 < lam * mu) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -4 * Real.sqrt (-lam * γ * mu) ∨ k = 4 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU14 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV14 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  simpa only [coupledSolV14_def] using coupled_trig_both_bipole_set (c₀ := -4) (sgn := -1) hα hpos
    (by linarith) (by simpa [neg_mul] using hk)
    (fun hk2 ↦ isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by linarith, rfl, rfl, rfl, rfl, rfl⟩))
    (fun ε ↦ by simp [coupledSolU14_apply])

/-- PDE verification for Solution 6, Case (ii) (`(u₁₅, v₁₅)`): hyperbolic solution for Set 6. -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol15 {α k β γ lam mu C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) (hneg : lam * mu < 0) (hnonneg : 0 ≤ -lam * γ * mu)
    (hk : k = -4 * Real.sqrt (-lam * γ * mu) ∨ k = 4 * Real.sqrt (-lam * γ * mu)) :
    IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU15 β γ lam mu C D (conformableWaveCoord k α x t))
      (fun x t ↦ coupledSolV15 k β γ lam mu C D (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hk2 : k ^ 2 = -16 * lam * γ * mu := by
    have h := sq_eq_sixteen_mul_of_branch (sgn := -1)
      (by linarith : 0 ≤ -1 * lam * γ * mu) (by simpa [neg_mul] using hk)
    linarith
  simpa only [coupledSolV15_def] using coupled_pde_of_hyp_bipole hα hneg
    (isCoupledAlgSystem_of_sets hβ
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hk2, rfl, rfl, rfl, rfl, rfl⟩))
    (coupledSolU15_eq_laurent β γ lam mu C D)

/-- PDE verification for Solution 6, Case (iii) (`(u₁₆, v₁₆)`): stationary rational (`k = 0`). -/
theorem isCoupledConformableBoussinesqSolOn_coupledSol16 {α β γ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ≠ 0) : IsCoupledConformableBoussinesqSolOn α β γ
      (fun x t ↦ coupledSolU16 β γ C D (conformableWaveCoord 0 α x t))
      (fun x t ↦ coupledSolV16 0 β γ C D (conformableWaveCoord 0 α x t))
      {p | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} := by
  simpa only [coupledSolV16_def, coupledSolU16_def] using coupled_pde_of_rat_stationary hα hβ

/-! ### 6. Open Regular Domain Lemmas and Figure 2 Non-Vacuity Witnesses -/

private lemma continuousOn_conformableWaveCoord {k α : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ ↦ conformableWaveCoord k α p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  change ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + k * (p.2 ^ α / α)) {p : ℝ × ℝ | 0 < p.2}
  refine continuousOn_fst.add (continuousOn_const.mul ?_)
  exact (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (LT.lt.ne' hp)).div_const α

/-- For any open set `S ⊆ ℝ`, `{p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S}` is
open in `ℝ × ℝ`. -/
theorem isOpen_coupledWavePreimage {k α : ℝ} {S : Set ℝ} (hS : IsOpen S) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} :=
  continuousOn_conformableWaveCoord.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) hS

private lemma wavePreimage_open_nonempty {k α : ℝ} {S : Set ℝ} (hS : IsOpen S) {ε : ℝ}
    (hε : ε ∈ S) : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} ∧
      {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S}.Nonempty :=
  ⟨isOpen_coupledWavePreimage hS,
    ⟨(ε - k * ((1 : ℝ) ^ α / α), 1), ⟨one_pos, by simpa [conformableWaveCoord_apply] using hε⟩⟩⟩

/-- Non-emptiness and openness of the trigonometric regular domain (`0 < λ * μ`,
`C ≠ 0 ∨ D ≠ 0`). -/
theorem coupledTrigDom_open_nonempty {k α lam mu C D : ℝ} (hpos : 0 < lam * mu)
    (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ |
      0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
    {p : ℝ × ℝ |
      0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0}.Nonempty := by
  obtain ⟨ε, hε⟩ := exists_riccatiTrigDom hpos hCD
  exact wavePreimage_open_nonempty
    (isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned hpos C D).1 hε

/-- Non-emptiness and openness of the trigonometric bipole regular domain (`0 < λ * μ`,
`C ≠ 0 ∨ D ≠ 0`). -/
theorem coupledTrigBipoleDom_open_nonempty {k α lam mu C D : ℝ} (hpos : 0 < lam * mu)
    (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0
      ∧ riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
    {p : ℝ × ℝ | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
      riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0}.Nonempty := by
  obtain ⟨ε, hden, hnum⟩ := exists_riccatiTrigBipoleDom hpos hCD
  exact wavePreimage_open_nonempty
    (isOpen_and_isRiccatiSolOn_riccatiTrigBipole hpos C D).1 ⟨hden, hnum⟩

/-- Non-emptiness and openness of the hyperbolic bipole regular domain (`λ * μ < 0`, `C ≠ 0`). -/
theorem coupledHypBipoleDom_open_nonempty {k α lam mu C D : ℝ} (hneg : lam * mu < 0) (hC : C ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0
      ∧ riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
    {p : ℝ × ℝ | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
      riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0}.Nonempty := by
  obtain ⟨ε, hden, hnum⟩ := exists_riccatiHypBipoleDom (D := D) hneg hC
  exact wavePreimage_open_nonempty (isOpen_riccatiHypBipoleDom lam mu C D) ⟨hden, hnum⟩

/-- Non-emptiness and openness of the stationary rational domain (`C ≠ 0 ∨ D ≠ 0`). -/
theorem coupledRatDom_open_nonempty {α C D : ℝ} (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0} ∧
    {p : ℝ × ℝ | 0 < p.2 ∧ C * conformableWaveCoord 0 α p.1 p.2 + D ≠ 0}.Nonempty := by
  obtain ⟨ε, hε⟩ := exists_riccatiRatDom hCD
  exact wavePreimage_open_nonempty (isOpen_riccatiRatDom C D) hε

private lemma trig_pi_div_six_facts :
    riccatiTrigDenom 1 1 1 1 (Real.pi / 6) = (Real.sqrt 3 - 1) / 2 ∧
    riccatiTrigNum 1 1 1 1 (Real.pi / 6) = (Real.sqrt 3 + 1) / 2 ∧
    riccatiTrigDenom 1 1 1 1 (Real.pi / 6) ≠ 0 ∧ riccatiTrigNum 1 1 1 1 (Real.pi / 6) ≠ 0 ∧
    Real.sqrt 3 - 1 ≠ 0 ∧ Real.sqrt 3 + 1 ≠ 0 ∧ 2 < (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1) := by
  have hden6 : riccatiTrigDenom 1 1 1 1 (Real.pi / 6) = (Real.sqrt 3 - 1) / 2 := by
    simp only [riccatiTrigDenom_apply, one_mul, Real.sqrt_one]
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hnum6 : riccatiTrigNum 1 1 1 1 (Real.pi / 6) = (Real.sqrt 3 + 1) / 2 := by
    simp only [riccatiTrigNum_apply, one_mul, Real.sqrt_one]
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hlt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hden6, hnum6, by rw [hden6]; linarith, by rw [hnum6]; positivity, by linarith,
    by positivity, by rw [lt_div_iff₀ (sub_pos.mpr hlt1)]; linarith⟩

/-- Concrete non-vacuity and non-constancy witness for Figure 2(a) (Solution 3 trigonometric
case at `α = 1 / 2`, `λ = μ = β = C = D = 1`, `γ = -1`, `k = 2`). -/
theorem coupled_fig2a_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiTrigDenom 1 1 1 1 (conformableWaveCoord 2 (1 / 2) p.1 p.2) ≠ 0}
    let u := fun x t ↦ coupledSolU6 1 (-1) 1 1 1 1 (conformableWaveCoord 2 (1 / 2) x t)
    let v := fun x t ↦ coupledSolV6 2 1 (-1) 1 1 1 1 (conformableWaveCoord 2 (1 / 2) x t)
    IsOpen Ω ∧ Ω.Nonempty ∧ IsCoupledConformableBoussinesqSolOn (1 / 2) 1 (-1) u v Ω ∧
    (∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2) := by
  dsimp only
  obtain ⟨hopen, hne⟩ := coupledTrigDom_open_nonempty (k := 2) (α := 1 / 2)
    (C := 1) (D := 1) (by norm_num : (0 : ℝ) < 1 * 1) (Or.inl one_ne_zero)
  have hsol := isCoupledConformableBoussinesqSolOn_coupledSol6 (α := 1 / 2) (k := 2) (β := 1)
    (γ := -1) (lam := 1) (mu := 1) (C := 1) (D := 1) ⟨by norm_num, by norm_num⟩ one_ne_zero
    (by norm_num) (by norm_num) (Or.inr (by norm_num))
  have hc1 : conformableWaveCoord 2 (1 / 2) (-4) 1 = 0 := by
    simp [conformableWaveCoord_apply]; norm_num
  have hc2 : conformableWaveCoord 2 (1 / 2) (-4 + Real.pi / 6) 1 = Real.pi / 6 := by
    simp [conformableWaveCoord_apply]; norm_num
  obtain ⟨hden6, hnum6, hden6_ne, _, hden0, _, hgt⟩ := trig_pi_div_six_facts
  refine ⟨hopen, hne, hsol, ⟨(-4, 1), ⟨one_pos, by rw [hc1]; simp [riccatiTrigDenom_apply]⟩,
    (-4 + Real.pi / 6, 1), ⟨one_pos, by rw [hc2]; exact hden6_ne⟩, ?_⟩⟩
  have h1 : coupledSolU6 1 (-1) 1 1 1 1 0 = -8 := by
    simp [coupledSolU6_apply, riccatiTrigRatio_apply, riccatiTrigNum_apply,
      riccatiTrigDenom_apply]; norm_num
  have h2 : coupledSolU6 1 (-1) 1 1 1 1 (Real.pi / 6) =
      -2 - 6 * ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) ^ 2 := by
    simp only [coupledSolU6_apply, riccatiTrigRatio_apply, hnum6, hden6]
    rw [div_self one_ne_zero, Real.sqrt_one, one_mul]; field_simp [hden0]; ring
  have hsq : 4 < ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) ^ 2 := by nlinarith
  rw [hc1, hc2, h1, h2]; linarith

/-- Concrete non-vacuity and non-constancy witness for Figure 2(b) (Solution 3 hyperbolic
case at `α = 1 / 2`, `λ = 1 / 2`, `μ = -3 / 10`, `β = γ = C = D = 1`, `k = 2 √(3 / 20)`). -/
theorem coupled_fig2b_witness :
    let k : ℝ := 2 * Real.sqrt (3 / 20)
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiHypDenom (1 / 2) (-3 / 10) 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0}
    let u := fun x t ↦ coupledSolU7 1 1 (1 / 2) (-3 / 10) 1 1 (conformableWaveCoord k (1 / 2) x t)
    let v := fun x t ↦ coupledSolV7 k 1 1 (1 / 2) (-3 / 10) 1 1 (conformableWaveCoord k (1 / 2) x t)
    IsOpen Ω ∧ Ω.Nonempty ∧ IsCoupledConformableBoussinesqSolOn (1 / 2) 1 1 u v Ω ∧
    (∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2) := by
  dsimp only
  set k : ℝ := 2 * Real.sqrt (3 / 20)
  have hk : k = -2 * Real.sqrt (-(1 / 2) * 1 * (-3 / 10)) ∨
      k = 2 * Real.sqrt (-(1 / 2) * 1 * (-3 / 10)) := by right; norm_num [k]
  have hsol := isCoupledConformableBoussinesqSolOn_coupledSol7 (α := 1 / 2) (C := 1) (D := 1)
    ⟨by norm_num, by norm_num⟩ one_ne_zero (by norm_num) (by norm_num) hk
  have hopen := isOpen_coupledWavePreimage (k := k) (α := 1 / 2)
    (isOpen_riccatiHypDom (1 / 2) (-3 / 10) 1 1)
  let r : ℝ := Real.sqrt (3 / 20)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have harg : (2 * Real.sqrt |(-3 / 10 : ℝ) * (1 / 2)|) = 2 * r := by norm_num [r]
  let ε₁ : ℝ := 1 / (2 * r); let ε₂ : ℝ := 2 / (2 * r)
  have he₁ : Real.exp (2 * r * ε₁) = Real.exp 1 := by
    congr 1; dsimp [ε₁]; field_simp [hr_pos.ne']
  have he₂ : Real.exp (2 * r * ε₂) = Real.exp 2 := by
    congr 1; dsimp [ε₂]; field_simp [hr_pos.ne']
  have hexp1_gt : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2_gt : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  have hden1 : riccatiHypDenom (1 / 2) (-3 / 10) 1 1 ε₁ ≠ 0 := by
    rw [riccatiHypDenom_eq_exp, harg, he₁]; linarith
  have hden2 : riccatiHypDenom (1 / 2) (-3 / 10) 1 1 ε₂ ≠ 0 := by
    rw [riccatiHypDenom_eq_exp, harg, he₂]; linarith
  let p₁ : ℝ × ℝ := (ε₁ - 2 * k, 1); let p₂ : ℝ × ℝ := (ε₂ - 2 * k, 1)
  have hp1_c : conformableWaveCoord k (1 / 2) p₁.1 p₁.2 = ε₁ := by
    simp [p₁, conformableWaveCoord_apply]; ring
  have hp2_c : conformableWaveCoord k (1 / 2) p₂.1 p₂.2 = ε₂ := by
    simp [p₂, conformableWaveCoord_apply]; ring
  have hp1_mem : p₁ ∈ {p : ℝ × ℝ | 0 < p.2 ∧
      riccatiHypDenom (1 / 2) (-3 / 10) 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0} :=
    ⟨one_pos, hp1_c.symm ▸ hden1⟩
  have hp2_mem : p₂ ∈ {p : ℝ × ℝ | 0 < p.2 ∧
      riccatiHypDenom (1 / 2) (-3 / 10) 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0} :=
    ⟨one_pos, hp2_c.symm ▸ hden2⟩
  refine ⟨hopen, ⟨p₁, hp1_mem⟩, hsol, ⟨p₁, hp1_mem, p₂, hp2_mem, ?_⟩⟩
  rw [hp1_c, hp2_c]
  simp only [coupledSolU7_apply, riccatiHypRatio_apply, riccatiHypNum_eq_exp,
    riccatiHypDenom_eq_exp, harg, he₁, he₂]
  have hne_exp : (Real.exp 1 + 1) / (Real.exp 1 - 1) ≠ (Real.exp 2 + 1) / (Real.exp 2 - 1) := by
    intro heq
    field_simp [show Real.exp 1 - 1 ≠ 0 by linarith, show Real.exp 2 - 1 ≠ 0 by linarith] at heq
    linarith
  have hsq_ne : ((Real.exp 1 + 1) / (Real.exp 1 - 1)) ^ 2 ≠
      ((Real.exp 2 + 1) / (Real.exp 2 - 1)) ^ 2 :=
    fun hsq ↦ hne_exp ((sq_eq_sq₀ (div_pos (by linarith) (by linarith)).le
      (div_pos (by linarith) (by linarith)).le).mp hsq)
  have hc : (-(Real.sqrt |(-3 / 10 : ℝ) * (1 / 2)| / (1 / 2))) ^ 2 = 3 / 5 := by
    rw [neg_sq, div_pow, Real.sq_sqrt (abs_nonneg _)]; norm_num
  intro hu
  simp only [mul_pow, one_mul, hc] at hu
  exact hsq_ne (by linarith)

/-- Concrete non-vacuity and non-constancy witness for Figure 2(c) (Solution 3 stationary
rational case at `α = 1 / 2`, `β = C = D = 1`, `γ = -1`, `k = 0`). -/
theorem coupled_fig2c_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 * conformableWaveCoord 0 (1 / 2) p.1 p.2 + 1 ≠ 0}
    let u := fun x t ↦ coupledSolU8 1 (-1) 1 1 (conformableWaveCoord 0 (1 / 2) x t)
    let v := fun x t ↦ coupledSolV8 0 1 (-1) 1 1 (conformableWaveCoord 0 (1 / 2) x t)
    IsOpen Ω ∧ Ω.Nonempty ∧ IsCoupledConformableBoussinesqSolOn (1 / 2) 1 (-1) u v Ω ∧
    (∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2) := by
  dsimp only
  obtain ⟨hopen, hne⟩ := coupledRatDom_open_nonempty (α := 1 / 2) (C := 1) (D := 1)
    (Or.inl one_ne_zero)
  refine ⟨hopen, hne, isCoupledConformableBoussinesqSolOn_coupledSol8 (α := 1 / 2) (β := 1)
    (γ := -1) (C := 1) (D := 1) ⟨by norm_num, by norm_num⟩ one_ne_zero,
    ⟨(0, 1), ⟨one_pos, by simp⟩, (1, 1), ⟨one_pos, by norm_num⟩, ?_⟩⟩
  simp [coupledSolU8_apply, conformableWaveCoord_apply]; norm_num

/-- Concrete non-vacuity and non-constancy witness for Solution 5 (`(u₁₁, v₁₁)`) at
`α = 1 / 2`, `λ = μ = β = γ = C = D = 1`, `k = 4`. -/
theorem coupled_sol5_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiTrigDenom 1 1 1 1 (conformableWaveCoord 4 (1 / 2) p.1 p.2) ≠ 0 ∧
      riccatiTrigNum 1 1 1 1 (conformableWaveCoord 4 (1 / 2) p.1 p.2) ≠ 0}
    let u := fun x t ↦ coupledSolU11 1 1 1 1 1 1 (conformableWaveCoord 4 (1 / 2) x t)
    let v := fun x t ↦ coupledSolV11 4 1 1 1 1 1 1 (conformableWaveCoord 4 (1 / 2) x t)
    IsOpen Ω ∧ Ω.Nonempty ∧ IsCoupledConformableBoussinesqSolOn (1 / 2) 1 1 u v Ω ∧
    (∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2) := by
  dsimp only
  obtain ⟨hopen, hne⟩ := coupledTrigBipoleDom_open_nonempty (k := 4) (α := 1 / 2)
    (C := 1) (D := 1) (by norm_num : (0 : ℝ) < 1 * 1) (Or.inl one_ne_zero)
  have hsol := isCoupledConformableBoussinesqSolOn_coupledSol11 (α := 1 / 2) (k := 4) (β := 1)
    (γ := 1) (lam := 1) (mu := 1) (C := 1) (D := 1) ⟨by norm_num, by norm_num⟩ one_ne_zero
    (by norm_num) (by norm_num) (Or.inr (by norm_num))
  have hc1 : conformableWaveCoord 4 (1 / 2) (-8) 1 = 0 := by
    simp [conformableWaveCoord_apply]; norm_num
  have hc2 : conformableWaveCoord 4 (1 / 2) (-8 + Real.pi / 6) 1 = Real.pi / 6 := by
    simp [conformableWaveCoord_apply]; norm_num
  obtain ⟨hden6, hnum6, hden6_ne, hnum6_ne, hden0, hnum0, hgt⟩ := trig_pi_div_six_facts
  refine ⟨hopen, hne, hsol, ⟨(-8, 1), ⟨one_pos, by rw [hc1]; simp [riccatiTrigDenom_apply],
    by rw [hc1]; simp [riccatiTrigNum_apply]⟩,
    (-8 + Real.pi / 6, 1), ⟨one_pos, by rw [hc2]; exact hden6_ne, by rw [hc2]; exact hnum6_ne⟩, ?_⟩⟩
  have hu1 : coupledSolU11 1 1 1 1 1 1 0 = 24 := by
    simp [coupledSolU11_apply, riccatiTrigRatio_apply, riccatiTrigNum_apply,
      riccatiTrigDenom_apply]; norm_num
  have hu2 : coupledSolU11 1 1 1 1 1 1 (Real.pi / 6) =
      12 + 6 * ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) ^ 2 +
        6 * ((Real.sqrt 3 - 1) / (Real.sqrt 3 + 1)) ^ 2 := by
    simp only [coupledSolU11_apply, riccatiTrigRatio_apply, zpow_neg_two_eq_inv_sq, hnum6, hden6]
    rw [div_self one_ne_zero, Real.sqrt_one, one_mul]; field_simp [hden0, hnum0]
  rw [hc1, hc2, hu1, hu2]
  linarith [show 2 < ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) ^ 2 by nlinarith,
    sq_nonneg ((Real.sqrt 3 - 1) / (Real.sqrt 3 + 1))]

end Papers.arxiv_2104_14499

end
