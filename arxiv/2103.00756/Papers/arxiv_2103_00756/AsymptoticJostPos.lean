module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.AsymptoticJostNeg
public import Papers.arxiv_2103_00756.AsymptoticSpectra

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Positive-Half-Line Levinson–Jost Eigenmodes and Holomorphic Evans Shooting

This module develops under standard Lean axioms:
1. Complex-analyticity (holomorphicity) on an open parameter set $U \subseteq \mathbb{C}$ of the
   finite-horizon shooting map `jostApprox`, terminal value `jostTerminalVal`, and
   negative-half-line Levinson–Jost eigenmode `jostModeNeg`.
2. Positive-half-line Levinson–Jost eigenmode `jostModePos` on $[0, +\infty)$ via the spatial
   reflection `reflectedGenerator` ($A_{\mathrm{refl}}(u) = -A(-u)$), including ODE satisfaction,
   shooting convergence, asymptotic eigenvector limit, uniqueness under exponential asymptotics,
   boundedness, and $L^2(0, \infty)$ integrability, and holomorphicity on $U$.
3. Exact specialization to the asymptotic Evans matrix `asymptoticMatrixMinus` of Nizhum Rahman,
   Robert Marangell, and Dietmar Oelz, *Classification and stability analysis of polarising and
   depolarising travelling wave solutions for a model of collective cell migration*
   (`arXiv:2103.00756v1`).

## Main declarations

- **Holomorphicity on $U$**:
  - `differentiableOn_jostApprox`,
    `differentiableOn_jostTerminalVal`,
    `differentiableOn_jostModeNeg`.
- **Positive-half-line Jost eigenmode (`jostModePos`)**:
  - `reflectedGenerator`, `jostApproxPos`,
    `jostInitialValPos`, `jostModePos`,
    `jostApproxPos_eq_linearPropagator`,
    `jostModePos_eq_linearPropagator`, `jostModePos_zero`.
  - `hasDerivAt_jostModePos`, `tendsto_jostApproxPos_atTop`,
    `tendsto_exp_neg_smul_jostModePos_atTop`,
    `eq_smul_jostModePos_of_tendsto`,
    `exists_eq_smul_jostModePos_of_bdd`,
    `exists_eq_smul_jostModePos_of_memLp`,
    `differentiableOn_jostModePos`.
- **Specialization to `asymptoticMatrixMinus`**:
  - `asymptoticEigenvectorMinus`,
    `asymptoticEigenvectorMinus_denoms_ne_zero`,
    `cubic_asymptoticMatrixMinus_eq_zero`,
    `asymptoticMatrixMinus_mulVec_eigenvector`,
    `rieszProjTwo_asymptoticMatrixMinus_range`,
    `differentiableOn_asymptoticEigenvectorMinus`.

## Source correspondence

Supports Section 5.3 (``, `lines 475–610`, ``,
``, ``) and Appendix B (``,
`lines 749–863`, ``, ``) of
`main.tex` (`arXiv:2103.00756v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2103_00756

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem isBoundedBilinearMap_mulVec_complex :
    IsBoundedBilinearMap ℂ
      (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 *ᵥ p.2) where
  add_left M₁ M₂ v := Matrix.add_mulVec M₁ M₂ v
  smul_left c M v := Matrix.smul_mulVec c M v
  add_right M v₁ v₂ := Matrix.mulVec_add M v₁ v₂
  smul_right c M v := Matrix.mulVec_smul M c v
  bound := ⟨1, one_pos, fun M v ↦ by simpa only [one_mul] using Matrix.linfty_opNorm_mulVec M v⟩


private theorem matrix_sub_smul_comm (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    (M₀ - a • 1) * (M₀ - b • 1) = (M₀ - b • 1) * (M₀ - a • 1) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-! ### 4. Complex-Analyticity (Holomorphicity) of `jostTerminalVal` and `jostModeNeg` -/

private theorem linearPropagator_differentiableAt_param {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ A p.1 p.2) (U ×ˢ univ))
    (hA_diff : ∀ ζ ∈ U, ∀ z : ℝ, DifferentiableAt ℂ (fun w ↦ A w z) ζ)
    (hDA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ A w p.2) p.1) (U ×ˢ univ))
    {ζ : ℂ} (hζ : ζ ∈ U) (z s : ℝ) :
    DifferentiableAt ℂ (fun w ↦ TauCeti.linearPropagator (A w) z s) ζ := by
  let DA : ℂ → ℝ → ℂ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ := fun w t ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (fun q ↦ A q t) w)).restrictScalars ℝ
  have hDA_joint : ContinuousOn (fun p : ℂ × ℝ ↦ DA p.1 p.2) (U ×ˢ univ) := by
    let Φlin : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (ℂ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ) :=
      { toFun := fun M ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight M).restrictScalars ℝ
        map_add' := fun M₁ M₂ ↦ by ext a i j; simp [mul_add]
        map_smul' := fun r M ↦ by ext a i j; simp [mul_left_comm] }
    have hΦ_cont : Continuous Φlin := by
      refine AddMonoidHomClass.continuous_of_bound Φlin 1 fun M ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun a ↦ ?_
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq, norm_smul,
        mul_comm ‖M‖ ‖a‖]
      exact le_rfl
    exact hΦ_cont.comp_continuousOn hDA_cont
  have hderiv : ∀ w ∈ U, ∀ t : ℝ, HasFDerivAt (fun q ↦ A q t) (DA w t) w := fun w hw t ↦ by
    have hd := (hA_diff w hw t).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    convert hd using 1
    ext a
    simp [DA]
  have hf := TauCeti.hasFDerivAt_linearPropagator hU hA_cont hDA_joint hderiv hζ z s
  let Lℂ : ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (TauCeti.linearPropagatorFDeriv A DA ζ z s 1)
  have hC : ∀ a : ℂ, TauCeti.linearPropagatorFDeriv A DA ζ z s a =
      a • TauCeti.linearPropagatorFDeriv A DA ζ z s 1 := by
    intro a
    have hAw : Continuous (A ζ) :=
      hA_cont.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hζ, trivial⟩
    have hDAw : Continuous (DA ζ) :=
      hDA_joint.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hζ, trivial⟩
    rw [TauCeti.linearPropagatorFDeriv_apply hAw hDAw z s a,
      TauCeti.linearPropagatorFDeriv_apply hAw hDAw z s 1]
    have hint : IntervalIntegrable
        (fun u ↦ TauCeti.linearPropagator (A ζ) z u * DA ζ u 1 * TauCeti.linearPropagator (A ζ) u s)
        volume s z := by
      have hc : Continuous fun u : ℝ ↦
          TauCeti.linearPropagator (A ζ) z u * DA ζ u 1 * TauCeti.linearPropagator (A ζ) u s :=
        (((TauCeti.continuous_linearPropagator hAw).comp
          (continuous_const.prodMk continuous_id)).mul (hDAw.clm_apply continuous_const)).mul
          ((TauCeti.continuous_linearPropagator hAw).comp (continuous_id.prodMk continuous_const))
      exact hc.intervalIntegrable s z
    let S : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M ↦ a • M
        map_add' := fun M₁ M₂ ↦ smul_add a M₁ M₂
        map_smul' := fun r M ↦ by simp [smul_comm a r]
        cont := continuous_const_smul a }
    have hcomm := S.intervalIntegral_comp_comm hint
    have hcongr : (∫ u in s..z, TauCeti.linearPropagator (A ζ) z u * DA ζ u a *
          TauCeti.linearPropagator (A ζ) u s) =
        ∫ u in s..z, S (TauCeti.linearPropagator (A ζ) z u * DA ζ u 1 *
          TauCeti.linearPropagator (A ζ) u s) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hDA_smul : DA ζ u a = a • DA ζ u 1 := by simp [DA]
      change TauCeti.linearPropagator (A ζ) z u * DA ζ u a * TauCeti.linearPropagator (A ζ) u s =
        a • (TauCeti.linearPropagator (A ζ) z u * DA ζ u 1 * TauCeti.linearPropagator (A ζ) u s)
      rw [hDA_smul, mul_smul_comm, smul_mul_assoc]
    exact hcongr.trans hcomm
  refine ⟨Lℂ, ?_⟩
  have hres : ∀ a : ℂ, Lℂ a = TauCeti.linearPropagatorFDeriv A DA ζ z s a :=
    fun a ↦ by simpa [Lℂ] using (hC a).symm
  rw [hasFDerivAt_iff_isLittleO] at hf ⊢
  simpa only [hres] using hf

/-- Holomorphicity of the finite-horizon shooting map $\zeta \mapsto \mathrm{jostApprox}(A(\zeta),
\mu(\zeta), v(\zeta), s, z)$ on $U$. -/
theorem differentiableOn_jostApprox {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ → ℂ} {v : ℂ → Fin 3 → ℂ}
    (hA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ A p.1 p.2) (U ×ˢ univ))
    (hA_diff : ∀ ζ ∈ U, ∀ z : ℝ, DifferentiableAt ℂ (fun w ↦ A w z) ζ)
    (hDA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ A w p.2) p.1) (U ×ˢ univ))
    (hμ_diff : DifferentiableOn ℂ μ U) (hv_diff : DifferentiableOn ℂ v U)
    (s z : ℝ) :
    DifferentiableOn ℂ (fun ζ ↦ jostApprox (A ζ) (μ ζ) (v ζ) s z) U := by
  intro ζ hζ
  have hΦ : DifferentiableAt ℂ (fun w ↦ TauCeti.linearPropagator (A w) z s) ζ :=
    linearPropagator_differentiableAt_param hU hA_cont hA_diff hDA_cont hζ z s
  have hμζ : DifferentiableAt ℂ μ ζ := (hμ_diff ζ hζ).differentiableAt (hU.mem_nhds hζ)
  have hvζ : DifferentiableAt ℂ v ζ := (hv_diff ζ hζ).differentiableAt (hU.mem_nhds hζ)
  have hvec : DifferentiableAt ℂ (fun w ↦ Complex.exp (μ w * (s : ℂ)) • v w) ζ :=
    ((hμζ.mul_const (s : ℂ)).cexp).smul hvζ
  have hb := isBoundedBilinearMap_mulVec_complex.hasFDerivAt
    (TauCeti.linearPropagator (A ζ) z s, Complex.exp (μ ζ * (s : ℂ)) • v ζ)
  have hcomp := (hb.comp ζ (hΦ.hasFDerivAt.prodMk hvec.hasFDerivAt)).differentiableAt
  exact hcomp.differentiableWithinAt.congr
    (fun w _ ↦ jostApprox_def (A w) (μ w) (v w) s z) (jostApprox_def (A ζ) (μ ζ) (v ζ) s z)

/-- **(f) Holomorphicity of `jostTerminalVal` on $U$**: under joint continuity of $(A,
\partial_\zeta A)$, complex differentiability of $(M_0, \mu_1, \mu_2, \mu_3, v, A(\cdot, z))$, and
locally uniform spectral gap and exponential tail bounds on $U$,
`ζ ↦ jostTerminalVal (A ζ) (μ₂ ζ) (v ζ)` is holomorphic on $U$. -/
theorem differentiableOn_jostTerminalVal {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ → ℂ} {v : ℂ → Fin 3 → ℂ}
    (hA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ A p.1 p.2) (U ×ˢ univ))
    (hA_diff : ∀ ζ ∈ U, ∀ z : ℝ, DifferentiableAt ℂ (fun w ↦ A w z) ζ)
    (hDA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ A w p.2) p.1) (U ×ˢ univ))
    (hM₀_cont : ContinuousOn M₀ U)
    (hμ₁_diff : DifferentiableOn ℂ μ₁ U) (hμ₂_diff : DifferentiableOn ℂ μ₂ U)
    (hμ₃_diff : DifferentiableOn ℂ μ₃ U) (hv_diff : DifferentiableOn ℂ v U)
    (hcubic : ∀ ζ ∈ U, (M₀ ζ - μ₂ ζ • 1) * (M₀ ζ - μ₁ ζ • 1) * (M₀ ζ - μ₃ ζ • 1) = 0)
    (hgap : ∀ ζ ∈ U, max (μ₁ ζ).re (μ₃ ζ).re < (μ₂ ζ).re)
    (hv : ∀ ζ ∈ U, M₀ ζ *ᵥ v ζ = μ₂ ζ • v ζ)
    (hloc : ∀ ζ₀ ∈ U, ∃ V ∈ 𝓝 ζ₀, V ⊆ U ∧ ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧
      ∀ ζ ∈ V, ∀ z ≤ 0, ‖A ζ z - M₀ ζ‖ ≤ C_R * Real.exp (β * z)) :
    DifferentiableOn ℂ (fun ζ ↦ jostTerminalVal (A ζ) (μ₂ ζ) (v ζ)) U := by
  intro ζ₀ hζ₀
  obtain ⟨V, hV_nhds, hVU, C_R, β, hCR, hβ, hR⟩ := hloc ζ₀ hζ₀
  obtain ⟨V₀, hV₀_sub, hV₀_open, hζ₀_V₀⟩ := mem_nhds_iff.mp hV_nhds
  have hV₀U : V₀ ⊆ U := hV₀_sub.trans hVU
  suffices hdiff : DifferentiableOn ℂ (fun ζ ↦ jostTerminalVal (A ζ) (μ₂ ζ) (v ζ)) V₀ from
    ((hdiff ζ₀ hζ₀_V₀).differentiableAt (hV₀_open.mem_nhds hζ₀_V₀)).differentiableWithinAt
  let F : ℕ → ℂ → Fin 3 → ℂ := fun n ζ ↦ jostApprox (A ζ) (μ₂ ζ) (v ζ) (-(n : ℝ)) 0
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) V₀ := fun n ↦
    (differentiableOn_jostApprox hU hA_cont hA_diff hDA_cont hμ₂_diff hv_diff
      (-(n : ℝ)) 0).mono hV₀U
  have hM_cont : ContinuousOn (fun ζ ↦ cubicDeflatedBound (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ)) V₀ := by
    have hμ₁_c := hμ₁_diff.continuousOn.mono hV₀U
    have hμ₂_c := hμ₂_diff.continuousOn.mono hV₀U
    have hμ₃_c := hμ₃_diff.continuousOn.mono hV₀U
    have hM₀_c := hM₀_cont.mono hV₀U
    have hP_c : ContinuousOn (fun ζ ↦ rieszProjTwo (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ)) V₀ := by
      have hP_eq : ContinuousOn
          (fun ζ ↦ ((μ₂ ζ - μ₁ ζ) * (μ₂ ζ - μ₃ ζ))⁻¹ •
            ((M₀ ζ - μ₁ ζ • 1) * (M₀ ζ - μ₃ ζ • 1))) V₀ :=
        (ContinuousOn.inv₀
          ((hμ₂_c.sub hμ₁_c).mul (hμ₂_c.sub hμ₃_c)) fun ζ hζ ↦ by
            have hg := hgap ζ (hV₀U hζ)
            exact mul_ne_zero
              (sub_ne_zero.mpr fun h ↦ by
                rw [h] at hg; exact lt_irrefl _ ((le_max_left _ _).trans_lt hg))
              (sub_ne_zero.mpr fun h ↦ by
                rw [h] at hg; exact lt_irrefl _ ((le_max_right _ _).trans_lt hg))).smul
          ((hM₀_c.sub (hμ₁_c.smul continuousOn_const)).mul
            (hM₀_c.sub (hμ₃_c.smul continuousOn_const)))
      exact hP_eq.congr fun ζ _ ↦ rieszProjTwo_def _ _ _ _
    have hden_c : ContinuousOn (fun ζ ↦ (μ₂ ζ).re - max (μ₁ ζ).re (μ₃ ζ).re) V₀ :=
      (Complex.continuous_re.comp_continuousOn hμ₂_c).sub
        (ContinuousOn.sup (Complex.continuous_re.comp_continuousOn hμ₁_c)
          (Complex.continuous_re.comp_continuousOn hμ₃_c))
    have hM_eq : ContinuousOn
        (fun ζ ↦ ‖rieszProjTwo (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ)‖ +
          (1 + ‖M₀ ζ - μ₁ ζ • 1‖ / ((μ₂ ζ).re - max (μ₁ ζ).re (μ₃ ζ).re)) *
            ‖1 - rieszProjTwo (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ)‖ + 1) V₀ :=
      ((hP_c.norm).add ((continuousOn_const.add
        ((hM₀_c.sub (hμ₁_c.smul continuousOn_const)).norm.div hden_c fun ζ hζ ↦
          (sub_pos.mpr (hgap ζ (hV₀U hζ))).ne')).mul
        ((continuousOn_const.sub hP_c).norm))).add continuousOn_const
    exact hM_eq.congr fun ζ _ ↦ cubicDeflatedBound_def _ _ _ _
  have hF_unif : TendstoLocallyUniformlyOn F
      (fun ζ ↦ jostTerminalVal (A ζ) (μ₂ ζ) (v ζ)) atTop V₀ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV₀_open]
    intro K hKV₀ hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨M_max, hM_max⟩ := hK_comp.exists_bound_of_continuousOn
        (hM_cont.mono hKV₀)
      obtain ⟨v_max, hv_max⟩ := hK_comp.exists_bound_of_continuousOn
        ((hv_diff.continuousOn.mono (hKV₀.trans hV₀U)).norm)
      set C_K : ℝ :=
        (max M_max 0) * Real.exp ((max M_max 0) * C_R / β) * C_R * (max v_max 0) / β
      have hC_K : 0 ≤ C_K := by positivity
      have hbound_K : ∀ n : ℕ, ∀ ζ ∈ K,
          ‖F n ζ - jostTerminalVal (A ζ) (μ₂ ζ) (v ζ)‖ ≤ C_K * Real.exp (-β * (n : ℝ)) := by
        intro n ζ hζK
        have hζV : ζ ∈ V := hV₀_sub (hKV₀ hζK)
        have hζU : ζ ∈ U := hVU hζV
        have hAζ : Continuous (A ζ) :=
          hA_cont.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hζU, trivial⟩
        have htend := (tendsto_jostApprox_zero_atBot hAζ (hcubic ζ hζU) (hgap ζ hζU)
          (hv ζ hζU) hCR hβ (hR ζ hζV)).2 (-(n : ℝ)) (by simp)
        have hMζ_pos : 0 < cubicDeflatedBound (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ) :=
          cubicDeflatedBound_pos (M₀ ζ) (hgap ζ hζU)
        have hMζ_le : cubicDeflatedBound (M₀ ζ) (μ₁ ζ) (μ₂ ζ) (μ₃ ζ) ≤ max M_max 0 := by
          have := hM_max ζ hζK
          rw [Real.norm_of_nonneg hMζ_pos.le] at this
          exact this.trans (le_max_left _ _)
        have hvζ_le : ‖v ζ‖ ≤ max v_max 0 := by
          have := hv_max ζ hζK
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        refine htend.trans ?_
        rw [show β * -(n : ℝ) = -β * (n : ℝ) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp [C_K]
        gcongr
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ ↦ C_K * Real.exp (-β * (n : ℝ))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * -β) atTop atBot :=
          tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith)
        simpa [mul_comm] using (Real.tendsto_exp_atBot.comp hlin).const_mul C_K
      filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn ζ hζK
      rw [dist_comm, dist_eq_norm]
      exact (hbound_K n ζ hζK).trans_lt hn
    · rw [not_nonempty_iff_eq_empty] at hKne
      subst hKne
      simp [TendstoUniformlyOn]
  exact hF_unif.differentiableOn (Eventually.of_forall hF_diff) hV₀_open

/-- Holomorphicity of the full Jost eigenmode `ζ ↦ jostModeNeg (A ζ) (μ₂ ζ) (v ζ) z` at any $z
\in \mathbb{R}$. -/
theorem differentiableOn_jostModeNeg {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ → ℂ} {v : ℂ → Fin 3 → ℂ}
    (hA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ A p.1 p.2) (U ×ˢ univ))
    (hA_diff : ∀ ζ ∈ U, ∀ z : ℝ, DifferentiableAt ℂ (fun w ↦ A w z) ζ)
    (hDA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ A w p.2) p.1) (U ×ˢ univ))
    (hM₀_cont : ContinuousOn M₀ U)
    (hμ₁_diff : DifferentiableOn ℂ μ₁ U) (hμ₂_diff : DifferentiableOn ℂ μ₂ U)
    (hμ₃_diff : DifferentiableOn ℂ μ₃ U) (hv_diff : DifferentiableOn ℂ v U)
    (hcubic : ∀ ζ ∈ U, (M₀ ζ - μ₂ ζ • 1) * (M₀ ζ - μ₁ ζ • 1) * (M₀ ζ - μ₃ ζ • 1) = 0)
    (hgap : ∀ ζ ∈ U, max (μ₁ ζ).re (μ₃ ζ).re < (μ₂ ζ).re)
    (hv : ∀ ζ ∈ U, M₀ ζ *ᵥ v ζ = μ₂ ζ • v ζ)
    (hloc : ∀ ζ₀ ∈ U, ∃ V ∈ 𝓝 ζ₀, V ⊆ U ∧ ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧
      ∀ ζ ∈ V, ∀ z ≤ 0, ‖A ζ z - M₀ ζ‖ ≤ C_R * Real.exp (β * z))
    (z : ℝ) :
    DifferentiableOn ℂ (fun ζ ↦ jostModeNeg (A ζ) (μ₂ ζ) (v ζ) z) U := by
  have hT := differentiableOn_jostTerminalVal hU hA_cont hA_diff hDA_cont hM₀_cont
    hμ₁_diff hμ₂_diff hμ₃_diff hv_diff hcubic hgap hv hloc
  intro ζ hζ
  have hΦ : DifferentiableAt ℂ (fun w ↦ TauCeti.linearPropagator (A w) z 0) ζ :=
    linearPropagator_differentiableAt_param hU hA_cont hA_diff hDA_cont hζ z 0
  have hTζ : DifferentiableAt ℂ (fun w ↦ jostTerminalVal (A w) (μ₂ w) (v w)) ζ :=
    (hT ζ hζ).differentiableAt (hU.mem_nhds hζ)
  have hb := isBoundedBilinearMap_mulVec_complex.hasFDerivAt
    (TauCeti.linearPropagator (A ζ) z 0, jostTerminalVal (A ζ) (μ₂ ζ) (v ζ))
  have hcomp := (hb.comp ζ (hΦ.hasFDerivAt.prodMk hTζ.hasFDerivAt)).differentiableAt
  exact hcomp.differentiableWithinAt.congr
    (fun w _ ↦ jostModeNeg_def (A w) (μ₂ w) (v w) z) (jostModeNeg_def (A ζ) (μ₂ ζ) (v ζ) z)

/-! ### 5. Positive-Half-Line Jost Eigenmode (`jostModePos`) via Spatial Reflection -/

/-- Reflected generator $A_{\mathrm{refl}}(u) = -A(-u)$ converting $[0, +\infty)$ to $(-\infty,
0]$. -/
def reflectedGenerator (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -A (-u)

/-- Definitional unfolding of `reflectedGenerator`. -/
theorem reflectedGenerator_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ) :
    reflectedGenerator A u = -A (-u) := by rfl

private theorem linearPropagator_reflectedGenerator {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : Continuous A) (z s : ℝ) :
    TauCeti.linearPropagator (reflectedGenerator A) (-z) (-s) =
      TauCeti.linearPropagator A z s := by
  set L : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun u ↦ TauCeti.linearPropagator A (-u) s
  have hL : ∀ u : ℝ, HasDerivAt L (reflectedGenerator A u * L u) u := fun u ↦ by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id' u).neg
    have hcomp : HasDerivAt L ((-1 : ℝ) • (A (-u) * TauCeti.linearPropagator A (-u) s)) u :=
      (TauCeti.hasDerivAt_linearPropagator_left hA (-u) s).scomp u hneg
    convert hcomp using 1
    simp [L, reflectedGenerator_def]
  have heq := TauCeti.eq_linearPropagator_mul (p := reflectedGenerator A)
    (hA.comp continuous_neg).neg hL (-z) (-s)
  simpa [L, TauCeti.linearPropagator_self hA s] using heq.symm

/-- Finite-horizon positive-half-line Jost shooting approximation $\Phi(z, s) *ᵥ (e^{\mu s} v)$. -/
noncomputable def jostApproxPos (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ)
    (s z : ℝ) : Fin 3 → ℂ :=
  jostApprox (reflectedGenerator A) (-μ) v (-s) (-z)

/-- Definitional unfolding of `jostApproxPos`. -/
theorem jostApproxPos_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) (s z : ℝ) :
    jostApproxPos A μ v s z = jostApprox (reflectedGenerator A) (-μ) v (-s) (-z) := by rfl

/-- Evaluation of `jostApproxPos` in terms of the unreflected propagator $\Phi(z, s)$. -/
theorem jostApproxPos_eq_linearPropagator {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    (μ : ℂ) (v : Fin 3 → ℂ) (s z : ℝ) :
    jostApproxPos A μ v s z =
      TauCeti.linearPropagator A z s *ᵥ (Complex.exp (μ * (s : ℂ)) • v) := by
  rw [jostApproxPos_def, jostApprox_def, linearPropagator_reflectedGenerator hA]
  simp

/-- Initial value $X^+(0) = \lim_{s \to +\infty} \mathrm{jostApproxPos}(s, 0)$ at $z = 0$. -/
noncomputable def jostInitialValPos (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ)
    (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  jostTerminalVal (reflectedGenerator A) (-μ) v

/-- Definitional unfolding of `jostInitialValPos`. -/
theorem jostInitialValPos_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) :
    jostInitialValPos A μ v = jostTerminalVal (reflectedGenerator A) (-μ) v := by rfl

/-- Exact asymptotic Levinson–Jost mode on $[0, +\infty)$:
$Y_+(z) = \Phi(z, 0) *ᵥ \mathrm{jostInitialValPos}$. -/
noncomputable def jostModePos (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ)
    (z : ℝ) : Fin 3 → ℂ :=
  jostModeNeg (reflectedGenerator A) (-μ) v (-z)

/-- Definitional unfolding of `jostModePos`. -/
theorem jostModePos_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) (z : ℝ) :
    jostModePos A μ v z = jostModeNeg (reflectedGenerator A) (-μ) v (-z) := by rfl

/-- Propagator representation `jostModePos A μ v z = Φ(z, 0) *ᵥ jostInitialValPos A μ v`. -/
theorem jostModePos_eq_linearPropagator {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    (μ : ℂ) (v : Fin 3 → ℂ) (z : ℝ) :
    jostModePos A μ v z = TauCeti.linearPropagator A z 0 *ᵥ jostInitialValPos A μ v := by
  rw [jostModePos_def, jostModeNeg_def, jostInitialValPos_def]
  have h0 : TauCeti.linearPropagator (reflectedGenerator A) (-z) (-0 : ℝ) =
      TauCeti.linearPropagator A z 0 := linearPropagator_reflectedGenerator hA z 0
  simpa only [neg_zero] using
    congrArg (fun M ↦ M *ᵥ jostTerminalVal (reflectedGenerator A) (-μ) v) h0

/-- At $z = 0$, `jostModePos A μ v 0 = jostInitialValPos A μ v` whenever $A$ is continuous. -/
theorem jostModePos_zero {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A) (μ : ℂ)
    (v : Fin 3 → ℂ) :
    jostModePos A μ v 0 = jostInitialValPos A μ v := by
  rw [jostModePos_eq_linearPropagator hA, TauCeti.linearPropagator_self hA 0, Matrix.one_mulVec]

/-- **(a+) ODE satisfaction**: `jostModePos A μ v` solves $Y'(z) = A(z) *ᵥ Y(z)$ on
$\mathbb{R}$. -/
theorem hasDerivAt_jostModePos {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A) (μ : ℂ)
    (v : Fin 3 → ℂ) (z : ℝ) :
    HasDerivAt (jostModePos A μ v) (A z *ᵥ jostModePos A μ v z) z := by
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) z := (hasDerivAt_id' z).neg
  have hcont : Continuous (reflectedGenerator A) := (hA.comp continuous_neg).neg
  have hcomp : HasDerivAt (jostModePos A μ v)
      ((-1 : ℝ) •
        (reflectedGenerator A (-z) *ᵥ jostModeNeg (reflectedGenerator A) (-μ) v (-z))) z :=
    (hasDerivAt_jostModeNeg hcont (-μ) v (-z)).scomp z hneg
  convert hcomp using 1
  rw [reflectedGenerator_def, neg_neg, Matrix.neg_mulVec, ← jostModePos_def]
  simp

private theorem cubic_neg_eq_zero {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0) :
    (-M₀ - (-μ₃) • 1) * (-M₀ - (-μ₁) • 1) * (-M₀ - (-μ₂) • 1) = 0 := by
  have h1 : -M₀ - (-μ₃) • 1 = -(M₀ - μ₃ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  have h2 : -M₀ - (-μ₁) • 1 = -(M₀ - μ₁ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  have h3 : -M₀ - (-μ₂) • 1 = -(M₀ - μ₂ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  rw [h1, h2, h3]
  calc (-(M₀ - μ₃ • 1) * -(M₀ - μ₁ • 1)) * -(M₀ - μ₂ • 1)
      = -((M₀ - μ₃ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₂ • 1)) := by
          rw [neg_mul_neg, mul_neg]
    _ = -((M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1)) := by
          congr 1
          rw [mul_assoc, matrix_sub_smul_comm M₀ μ₁ μ₂, ← mul_assoc, matrix_sub_smul_comm M₀ μ₃ μ₂,
            mul_assoc, matrix_sub_smul_comm M₀ μ₃ μ₁, ← mul_assoc]
    _ = 0 := by rw [hcubic, neg_zero]

private theorem reflected_data_of_pos {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A) (hv : M₀ *ᵥ v = μ₃ • v) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z))
    {Y : ℝ → Fin 3 → ℂ} (hY : ∀ z ≥ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Ici 0) z) :
    Continuous (reflectedGenerator A) ∧
    (-M₀) *ᵥ v = (-μ₃) • v ∧
    (∀ u ≤ 0, ‖reflectedGenerator A u - (-M₀)‖ ≤ C_R * Real.exp (β * u)) ∧
    (∀ u ≤ 0, HasDerivWithinAt (fun t ↦ Y (-t)) (reflectedGenerator A u *ᵥ Y (-u)) (Iic 0) u) := by
  refine ⟨(hA.comp continuous_neg).neg, by rw [Matrix.neg_mulVec, neg_smul, hv], fun u hu ↦ ?_,
    fun u hu ↦ ?_⟩
  · rw [reflectedGenerator_def, show -A (-u) - (-M₀) = -(A (-u) - M₀) by abel, norm_neg]
    simpa [mul_neg] using hR (-u) (neg_nonneg.mpr hu)
  · have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Iic 0) u :=
      (hasDerivAt_id' u).neg.hasDerivWithinAt
    have hc : HasDerivWithinAt (fun t ↦ Y (-t)) ((-1 : ℝ) • (A (-u) *ᵥ Y (-u))) (Iic 0) u :=
      (hY (-u) (neg_nonneg.mpr hu)).scomp u hneg
        (fun t ht ↦ show -t ∈ Ici (0 : ℝ) from neg_nonneg.mpr ht)
    convert hc using 1
    rw [reflectedGenerator_def, Matrix.neg_mulVec]; simp

/-- **(b+) Shooting convergence on $[0, +\infty)$**: under
$\mathrm{Re}\,\mu_3 < \min(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_2)$ and
$\|A(z) - M_0\| \le C_R e^{-\beta z}$ on $z \ge 0$, `s ↦ jostApproxPos A μ₃ v s z` converges as
$s \to +\infty$ to `jostModePos A μ₃ v z`. -/
theorem tendsto_jostApproxPos_atTop {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : μ₃.re < min μ₁.re μ₂.re) (hv : M₀ *ᵥ v = μ₃ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z))
    (z : ℝ) :
    Tendsto (fun s : ℝ ↦ jostApproxPos A μ₃ v s z) atTop (𝓝 (jostModePos A μ₃ v z)) := by
  obtain ⟨hcont, hv', hR', _⟩ := reflected_data_of_pos hA hv hR (Y := fun _ ↦ 0)
    (fun _ _ ↦ by simpa using hasDerivWithinAt_const _ _ _)
  have hgap' : max (-μ₁).re (-μ₂).re < (-μ₃).re := by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left μ₁.re μ₂.re], by linarith [min_le_right μ₁.re μ₂.re]⟩
  exact (tendsto_jostApprox_atBot hcont (cubic_neg_eq_zero hcubic) hgap' hv' hCR hβ hR' (-z)).comp
    tendsto_neg_atTop_atBot

/-- **(c+) Exact asymptotic eigenvector behavior at $+\infty$**:
$e^{-\mu_3 z} Y_+(z) \to v$ as $z \to +\infty$. -/
theorem tendsto_exp_neg_smul_jostModePos_atTop {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : μ₃.re < min μ₁.re μ₂.re) (hv : M₀ *ᵥ v = μ₃ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z)) :
    Tendsto (fun z : ℝ ↦ Complex.exp (-μ₃ * (z : ℂ)) • jostModePos A μ₃ v z) atTop (𝓝 v) := by
  obtain ⟨hcont, hv', hR', _⟩ := reflected_data_of_pos hA hv hR (Y := fun _ ↦ 0)
    (fun _ _ ↦ by simpa using hasDerivWithinAt_const _ _ _)
  have hgap' : max (-μ₁).re (-μ₂).re < (-μ₃).re := by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left μ₁.re μ₂.re], by linarith [min_le_right μ₁.re μ₂.re]⟩
  have ht := (tendsto_exp_neg_smul_jostModeNeg_atBot hcont (cubic_neg_eq_zero hcubic)
    hgap' hv' hCR hβ hR').comp tendsto_neg_atTop_atBot
  refine ht.congr fun z ↦ ?_
  simp [jostModePos_def]

/-- **(d+) Uniqueness of the $\mu_3$-asymptotic solution on $[0, +\infty)$**:
if $Y$ solves $Y' = A(z) *ᵥ Y$ on $[0, +\infty)$ and $e^{-\mu_3 z} Y(z) \to c \cdot v$ as
$z \to +\infty$, then $Y(z) = c \cdot Y_+(z)$ for all $z \ge 0$. -/
theorem eq_smul_jostModePos_of_tendsto {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : μ₃.re < min μ₁.re μ₂.re) (hv : M₀ *ᵥ v = μ₃ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z))
    {Y : ℝ → Fin 3 → ℂ} {c : ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Ici 0) z)
    (htend : Tendsto (fun z : ℝ ↦ Complex.exp (-μ₃ * (z : ℂ)) • Y z) atTop (𝓝 (c • v))) :
    ∀ z ≥ 0, Y z = c • jostModePos A μ₃ v z := by
  obtain ⟨hcont, hv', hR', hY'⟩ := reflected_data_of_pos hA hv hR hY
  have hgap' : max (-μ₁).re (-μ₂).re < (-μ₃).re := by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left μ₁.re μ₂.re], by linarith [min_le_right μ₁.re μ₂.re]⟩
  have htend' : Tendsto (fun u : ℝ ↦ Complex.exp (-(-μ₃) * (u : ℂ)) • Y (-u)) atBot
      (𝓝 (c • v)) := by
    refine (htend.comp tendsto_neg_atBot_atTop).congr fun u ↦ ?_
    simp [mul_neg]
  have heq := eq_smul_jostModeNeg_of_tendsto hcont (cubic_neg_eq_zero hcubic)
    hgap' hv' hCR hβ hR' hY' htend'
  intro z hz
  simpa [jostModePos_def] using heq (-z) (neg_nonpos.mpr hz)

/-- **(e+) Boundedness uniqueness on $[0, +\infty)$**: when
$\mathrm{Re}\,\mu_3 < 0 < \min(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_2)$, every solution bounded
on $[0, +\infty)$ is a scalar multiple of `jostModePos A μ₃ v`. -/
theorem exists_eq_smul_jostModePos_of_bdd {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hneg : μ₃.re < 0) (hpos : 0 < min μ₁.re μ₂.re)
    (hv : M₀ *ᵥ v = μ₃ • v) (hv_ne : v ≠ 0)
    (hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ, rieszProjTwo (-M₀) (-μ₁) (-μ₃) (-μ₂) *ᵥ w = c • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z))
    {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Ici 0) z)
    (hbdd : ∃ B_Y : ℝ, ∀ z ≥ 0, ‖Y z‖ ≤ B_Y) :
    ∃ c : ℂ, ∀ z ≥ 0, Y z = c • jostModePos A μ₃ v z := by
  obtain ⟨hcont, hv', hR', hY'⟩ := reflected_data_of_pos hA hv hR hY
  have hneg' : max (-μ₁).re (-μ₂).re < 0 := by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left μ₁.re μ₂.re], by linarith [min_le_right μ₁.re μ₂.re]⟩
  have hpos' : 0 < (-μ₃).re := by simpa using hneg
  obtain ⟨B_Y, hB_Y⟩ := hbdd
  obtain ⟨c, hc⟩ := exists_eq_smul_jostModeNeg_of_bdd hcont (cubic_neg_eq_zero hcubic)
    hneg' hpos' hv' hv_ne hP_span hCR hβ hR' hY' ⟨B_Y, fun u hu ↦ hB_Y (-u) (neg_nonneg.mpr hu)⟩
  refine ⟨c, fun z hz ↦ ?_⟩
  simpa [jostModePos_def] using hc (-z) (neg_nonpos.mpr hz)

/-- **$L^2(0, \infty)$ uniqueness**: under the same spectral-gap and 1D eigenspace hypotheses,
every solution $Y \in L^2((0, \infty))$ on $[0, +\infty)$ is a scalar multiple of
`jostModePos A μ₃ v`. -/
theorem exists_eq_smul_jostModePos_of_memLp {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hneg : μ₃.re < 0) (hpos : 0 < min μ₁.re μ₂.re)
    (hv : M₀ *ᵥ v = μ₃ • v) (hv_ne : v ≠ 0)
    (hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ, rieszProjTwo (-M₀) (-μ₁) (-μ₃) (-μ₂) *ᵥ w = c • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≥ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (-β * z))
    {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Ici 0) z)
    (hLp : MemLp Y 2 (volume.restrict (Ioi 0))) :
    ∃ c : ℂ, ∀ z ≥ 0, Y z = c • jostModePos A μ₃ v z := by
  obtain ⟨hcont, hv', hR', hY'⟩ := reflected_data_of_pos hA hv hR hY
  have hneg' : max (-μ₁).re (-μ₂).re < 0 := by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left μ₁.re μ₂.re], by linarith [min_le_right μ₁.re μ₂.re]⟩
  have hpos' : 0 < (-μ₃).re := by simpa using hneg
  have hLp' : MemLp (fun t : ℝ ↦ Y (-t)) 2 (volume.restrict (Iio 0)) := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Iio 0))
        (volume.restrict (Ioi 0)) := by
      refine ⟨measurable_neg, ?_⟩
      have hmap : Measure.map (fun t : ℝ ↦ -t) volume = volume :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq
      rw [← hmap, Measure.restrict_map (f := fun t : ℝ ↦ -t) measurable_neg measurableSet_Ioi]
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi 0 = Iio 0 := by
        ext t; simp
      rw [hpre, hmap]
    exact hLp.comp_measurePreserving hmp
  obtain ⟨c, hc⟩ := exists_eq_smul_jostModeNeg_of_memLp hcont (cubic_neg_eq_zero hcubic)
    hneg' hpos' hv' hv_ne hP_span hCR hβ hR' hY' hLp'
  refine ⟨c, fun z hz ↦ ?_⟩
  simpa [jostModePos_def] using hc (-z) (neg_nonpos.mpr hz)

/-- **(f+) Holomorphicity of `jostModePos` on $U$**. -/
theorem differentiableOn_jostModePos {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ → ℂ} {v : ℂ → Fin 3 → ℂ}
    (hA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ A p.1 p.2) (U ×ˢ univ))
    (hA_diff : ∀ ζ ∈ U, ∀ z : ℝ, DifferentiableAt ℂ (fun w ↦ A w z) ζ)
    (hDA_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ A w p.2) p.1) (U ×ˢ univ))
    (hM₀_cont : ContinuousOn M₀ U)
    (hμ₁_diff : DifferentiableOn ℂ μ₁ U) (hμ₂_diff : DifferentiableOn ℂ μ₂ U)
    (hμ₃_diff : DifferentiableOn ℂ μ₃ U) (hv_diff : DifferentiableOn ℂ v U)
    (hcubic : ∀ ζ ∈ U, (M₀ ζ - μ₂ ζ • 1) * (M₀ ζ - μ₁ ζ • 1) * (M₀ ζ - μ₃ ζ • 1) = 0)
    (hgap : ∀ ζ ∈ U, (μ₃ ζ).re < min (μ₁ ζ).re (μ₂ ζ).re)
    (hv : ∀ ζ ∈ U, M₀ ζ *ᵥ v ζ = μ₃ ζ • v ζ)
    (hloc : ∀ ζ₀ ∈ U, ∃ V ∈ 𝓝 ζ₀, V ⊆ U ∧ ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧
      ∀ ζ ∈ V, ∀ z ≥ 0, ‖A ζ z - M₀ ζ‖ ≤ C_R * Real.exp (-β * z))
    (z : ℝ) :
    DifferentiableOn ℂ (fun ζ ↦ jostModePos (A ζ) (μ₃ ζ) (v ζ) z) U := by
  have hA'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ reflectedGenerator (A p.1) p.2) (U ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ (p.1, -p.2)) (U ×ˢ univ) :=
      (continuous_fst.prodMk continuous_snd.neg).continuousOn
    exact (hA_cont.comp hmap fun p hp ↦ ⟨hp.1, trivial⟩).neg
  have hA'_diff : ∀ ζ ∈ U, ∀ u : ℝ,
      DifferentiableAt ℂ (fun w ↦ reflectedGenerator (A w) u) ζ := fun ζ hζ u ↦
    (hA_diff ζ hζ (-u)).neg
  have hDA'_eq : ∀ ζ u, deriv (fun w ↦ reflectedGenerator (A w) u) ζ =
      -deriv (fun w ↦ A w (-u)) ζ := fun ζ u ↦ by
    have hneg : (fun w ↦ reflectedGenerator (A w) u) = -fun w ↦ A w (-u) := rfl
    rw [hneg]; exact deriv.neg
  have hDA'_cont : ContinuousOn
      (fun p : ℂ × ℝ ↦ deriv (fun w ↦ reflectedGenerator (A w) p.2) p.1) (U ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ (p.1, -p.2)) (U ×ˢ univ) :=
      (continuous_fst.prodMk continuous_snd.neg).continuousOn
    refine ((hDA_cont.comp hmap fun p hp ↦ ⟨hp.1, trivial⟩).neg).congr fun p _ ↦ ?_
    exact hDA'_eq p.1 p.2
  have hloc' : ∀ ζ₀ ∈ U, ∃ V ∈ 𝓝 ζ₀, V ⊆ U ∧ ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧
      ∀ ζ ∈ V, ∀ u ≤ 0, ‖reflectedGenerator (A ζ) u - (-M₀ ζ)‖ ≤ C_R * Real.exp (β * u) := by
    intro ζ₀ hζ₀
    obtain ⟨V, hV, hVU, C_R, β, hCR, hβ, hR⟩ := hloc ζ₀ hζ₀
    refine ⟨V, hV, hVU, C_R, β, hCR, hβ, fun ζ hζ u hu ↦ ?_⟩
    rw [reflectedGenerator_def, show -A ζ (-u) - (-M₀ ζ) = -(A ζ (-u) - M₀ ζ) by abel, norm_neg]
    simpa [mul_neg] using hR ζ hζ (-u) (neg_nonneg.mpr hu)
  have hgap' : ∀ ζ ∈ U, max (-μ₁ ζ).re (-μ₂ ζ).re < (-μ₃ ζ).re := fun ζ hζ ↦ by
    simp only [Complex.neg_re, max_lt_iff]
    exact ⟨by linarith [min_le_left (μ₁ ζ).re (μ₂ ζ).re, hgap ζ hζ],
      by linarith [min_le_right (μ₁ ζ).re (μ₂ ζ).re, hgap ζ hζ]⟩
  have hdiff := differentiableOn_jostModeNeg hU hA'_cont hA'_diff hDA'_cont hM₀_cont.neg
    hμ₁_diff.neg hμ₃_diff.neg hμ₂_diff.neg hv_diff
    (fun ζ hζ ↦ cubic_neg_eq_zero (hcubic ζ hζ)) hgap'
    (fun ζ hζ ↦ by
      change (-M₀ ζ) *ᵥ v ζ = (-μ₃ ζ) • v ζ
      rw [Matrix.neg_mulVec, neg_smul, hv ζ hζ]) hloc' (-z)
  refine hdiff.congr fun ζ _ ↦ ?_
  rfl

/-! ### 6. Specialization to the Asymptotic Matrix `asymptoticMatrixMinus` -/

/-- Exact asymptotic unstable eigenvector $v_2(\zeta)$ of $A^-(s, \kappa, \zeta)$ associated with
$\mu_2^-(\zeta)$, normalized so its second component is $1$. -/
noncomputable def asymptoticEigenvectorMinus (s κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  ![-1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ), 1,
    -1 / ((s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1))]

/-- Definitional unfolding of `asymptoticEigenvectorMinus`. -/
theorem asymptoticEigenvectorMinus_def (s κ : ℝ) (ζ : ℂ) :
    asymptoticEigenvectorMinus s κ ζ =
      ![-1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ), 1,
        -1 / ((s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1))] := by rfl

/-- On `evansDomain s κ` ($s < 0, \kappa > 0$), `spatialEigMinus2 s κ ζ ≠ 0` and
`s * spatialEigMinus2 s κ ζ - (ζ + 1) ≠ 0`. -/
theorem asymptoticEigenvectorMinus_denoms_ne_zero {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain s κ) :
    spatialEigMinus2 s κ ζ ≠ 0 ∧ (s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1) ≠ 0 := by
  have h2_pos : 0 < (spatialEigMinus2 s κ ζ).re := re_spatialEigMinus2_pos_of_s1 hs hκ ζ
  have h1_lt : (spatialEigMinus1 s ζ).re < (spatialEigMinus2 s κ ζ).re :=
    (le_max_left _ _).trans_lt (mem_evansDomain_iff.mp hζ)
  refine ⟨fun h0 ↦ by rw [h0, Complex.zero_re] at h2_pos; exact lt_irrefl _ h2_pos, fun h0 ↦ ?_⟩
  have heq : spatialEigMinus2 s κ ζ = spatialEigMinus1 s ζ := by
    rw [spatialEigMinus1_def]
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hs.ne)
      (by rw [mul_comm]; exact sub_eq_zero.mp h0)
  rw [heq] at h1_lt
  exact lt_irrefl _ h1_lt

/-- Exact Cayley–Hamilton cubic factorization for $A^-(s, \kappa, \zeta)$ when $\kappa \ne 0$:
$(A^- - \mu_2^- I)(A^- - \mu_1^- I)(A^- - \mu_3^- I) = 0$. -/
theorem cubic_asymptoticMatrixMinus_eq_zero {κ : ℝ} (hκ : κ ≠ 0) {s : ℝ} (hs : s ≠ 0) (ζ : ℂ) :
    (asymptoticMatrixMinus s κ ζ - spatialEigMinus2 s κ ζ • 1) *
      (asymptoticMatrixMinus s κ ζ - spatialEigMinus1 s ζ • 1) *
      (asymptoticMatrixMinus s κ ζ - spatialEigMinus3 s κ ζ • 1) = 0 := by
  set M := asymptoticMatrixMinus s κ ζ
  set μ₁ := spatialEigMinus1 s ζ
  set μ₂ := spatialEigMinus2 s κ ζ
  set μ₃ := spatialEigMinus3 s κ ζ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsum : μ₂ + μ₃ = -(s : ℂ) / (κ : ℂ) := by
    rw [show μ₂ = spatialEigMinus2 s κ ζ from rfl, show μ₃ = spatialEigMinus3 s κ ζ from rfl,
      spatialEigMinus2_def, spatialEigMinus3_def]
    field_simp; ring
  have hprod : μ₂ * μ₃ = -ζ / (κ : ℂ) := by
    rw [show μ₂ = spatialEigMinus2 s κ ζ from rfl, show μ₃ = spatialEigMinus3 s κ ζ from rfl,
      spatialEigMinus2_def, spatialEigMinus3_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp; linear_combination -hsq
  have hchar : M * M * M - (μ₁ + μ₂ + μ₃) • (M * M) +
      (μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃) • M - (μ₁ * μ₂ * μ₃) • 1 =
      (M - μ₂ • 1) * (M - μ₁ • 1) * (M - μ₃ • 1) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [← hchar,
    show μ₁ + μ₂ + μ₃ = (ζ + 1) / (s : ℂ) - (s : ℂ) / (κ : ℂ) by
      rw [show μ₁ = (ζ + 1) / (s : ℂ) from spatialEigMinus1_def s ζ]; linear_combination hsum,
    show μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃ = -((ζ + 1) / (s : ℂ)) * ((s : ℂ) / (κ : ℂ)) - ζ / (κ : ℂ) by
      rw [show μ₁ = (ζ + 1) / (s : ℂ) from spatialEigMinus1_def s ζ]
      linear_combination ((ζ + 1) / (s : ℂ)) * hsum + hprod,
    show μ₁ * μ₂ * μ₃ = -((ζ + 1) / (s : ℂ)) * (ζ / (κ : ℂ)) by
      rw [show μ₁ = (ζ + 1) / (s : ℂ) from spatialEigMinus1_def s ζ]
      linear_combination ((ζ + 1) / (s : ℂ)) * hprod]
  ext i j
  rw [show M = asymptoticMatrixMinus s κ ζ from rfl, asymptoticMatrixMinus_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Fin.isValue] <;> field_simp [hκc, hsc] <;> ring

/-- Exact eigenvector identity $A^-(s, \kappa, \zeta) *ᵥ v_2(\zeta) = \mu_2^-(\zeta) •
v_2(\zeta)$ for $s < 0, \kappa > 0$, and $\zeta \in \mathrm{evansDomain}\ s\ \kappa$. -/
theorem asymptoticMatrixMinus_mulVec_eigenvector {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain s κ) :
    asymptoticMatrixMinus s κ ζ *ᵥ asymptoticEigenvectorMinus s κ ζ =
      spatialEigMinus2 s κ ζ • asymptoticEigenvectorMinus s κ ζ := by
  obtain ⟨hμ2_ne, hden_ne⟩ := asymptoticEigenvectorMinus_denoms_ne_zero hs hκ hζ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hquad : spatialEigMinus2 s κ ζ * ((s : ℂ) + (κ : ℂ) * spatialEigMinus2 s κ ζ) = ζ := by
    rw [spatialEigMinus2_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp; linear_combination hsq
  ext i
  rw [asymptoticMatrixMinus_def, asymptoticEigenvectorMinus_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  fin_cases i
  · simp [Matrix.of_apply, Fin.isValue]; field_simp [hκc, hμ2_ne]
  · simp [Matrix.of_apply, Fin.isValue]; field_simp [hκc, hμ2_ne]; linear_combination -hquad
  · simp [Matrix.of_apply, Fin.isValue]; field_simp [hsc, hden_ne]; ring

/-- On `evansDomain s κ` ($s < 0, \kappa > 0$), the range of `rieszProjTwo` for
$A^-(s, \kappa, \zeta)$ is spanned by `asymptoticEigenvectorMinus s κ ζ`. -/
theorem rieszProjTwo_asymptoticMatrixMinus_range {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain s κ) (w : Fin 3 → ℂ) :
    ∃ c : ℂ, rieszProjTwo (asymptoticMatrixMinus s κ ζ) (spatialEigMinus1 s ζ)
      (spatialEigMinus2 s κ ζ) (spatialEigMinus3 s κ ζ) *ᵥ w =
      c • asymptoticEigenvectorMinus s κ ζ := by
  have hcubic := cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ
  set P := rieszProjTwo (asymptoticMatrixMinus s κ ζ) (spatialEigMinus1 s ζ)
    (spatialEigMinus2 s κ ζ) (spatialEigMinus3 s κ ζ)
  set y : Fin 3 → ℂ := P *ᵥ w
  have hy : asymptoticMatrixMinus s κ ζ *ᵥ y = spatialEigMinus2 s κ ζ • y := by
    have hL := (mul_rieszProjTwo_eq_smul hcubic).1
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hL, Matrix.smul_mulVec]
  obtain ⟨hμ2_ne, hden_ne⟩ := asymptoticEigenvectorMinus_denoms_ne_zero hs hκ hζ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hy0 := congrFun hy 0
  have hy2 := congrFun hy 2
  rw [asymptoticMatrixMinus_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hy0 hy2
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
    Pi.smul_apply, smul_eq_mul] at hy0 hy2
  refine ⟨y 1, ?_⟩
  ext i
  fin_cases i
  · simp only [asymptoticEigenvectorMinus_def, Pi.smul_apply, smul_eq_mul, Fin.isValue]
    have h0' : -1 / (κ : ℂ) * y 1 = spatialEigMinus2 s κ ζ * y 0 := hy0
    have hy0'' : y 0 = -(y 1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ)) := by
      field_simp [hκc, hμ2_ne] at h0' ⊢
      linear_combination -h0'
    change y 0 = y 1 * (-1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ))
    rw [hy0'']; ring
  · simp [asymptoticEigenvectorMinus_def]
  · simp only [asymptoticEigenvectorMinus_def, Pi.smul_apply, smul_eq_mul, Fin.isValue]
    have h2' : -1 / (s : ℂ) * y 1 + (ζ + 1) / (s : ℂ) * y 2 =
        spatialEigMinus2 s κ ζ * y 2 := hy2
    change y 2 = y 1 * (-1 / ((s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1)))
    field_simp [hsc, hden_ne] at h2' ⊢
    linear_combination -h2'

/-- Holomorphicity of `ζ ↦ asymptoticEigenvectorMinus s κ ζ` on `evansDomain s κ` for $s < 0,
\kappa > 0$. -/
theorem differentiableOn_asymptoticEigenvectorMinus {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    DifferentiableOn ℂ (asymptoticEigenvectorMinus s κ) (evansDomain s κ) := by
  have hμ2 := differentiableOn_spatialEigMinus2_evansDomain (s := s) hκ
  intro ζ hζ
  obtain ⟨hμ2_ne, hden_ne⟩ := asymptoticEigenvectorMinus_denoms_ne_zero hs hκ hζ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hU : IsOpen (evansDomain s κ) := isOpen_evansDomain s κ
  have hμ2_at : DifferentiableAt ℂ (spatialEigMinus2 s κ) ζ :=
    (hμ2 ζ hζ).differentiableAt (hU.mem_nhds hζ)
  rw [differentiableWithinAt_pi]
  intro i
  fin_cases i
  · simp only [asymptoticEigenvectorMinus_def]
    exact (((differentiableAt_const _).div (hμ2_at.const_mul (κ : ℂ))
      (mul_ne_zero hκc hμ2_ne))).differentiableWithinAt
  · simp only [asymptoticEigenvectorMinus_def]
    exact differentiableWithinAt_const _
  · simp only [asymptoticEigenvectorMinus_def]
    exact (((differentiableAt_const _).div
      ((hμ2_at.const_mul (s : ℂ)).sub (differentiableAt_id.add (differentiableAt_const 1)))
      hden_ne)).differentiableWithinAt

end Papers.arxiv_2103_00756

end
