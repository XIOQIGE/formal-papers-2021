module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00715.Model
public import Papers.arxiv_2110_00715.SmoothGrad
public import Papers.arxiv_2110_00715.ClarkeSubdiff
public import Papers.arxiv_2110_00715.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Sharp Hypothesis Boundaries

This module constructs explicit, compiling counterexamples on $\mathbb{R}$ satisfying all
standing regularity and coercivity assumptions (a1)–(a4) with sigmoid weight
$\kappa = \sigma(\omega) \in (0, 1)$, proving sharpness of the repaired bounds formalized in
`Model.lean`, `Algorithm.lean`, and `Convergence.lean`, entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_00715.counterexample_smoothing_bound_without_kappa_m`: shows that
  $R(x) \le R_\varepsilon(x) + \varepsilon$ fails when $\kappa m > 1$.
- `Papers.arxiv_2110_00715.counterexample_lem_phi_decay_without_kappa_m`: shows that
  $\phi_{\varepsilon_{t+1}}(x_{t+1}) + \varepsilon_{t+1} \le \phi_{\varepsilon_t}(x_t) +
  \varepsilon_t$ fails along `alg1Seq` when $\kappa m > 1$.
- `Papers.arxiv_2110_00715.counterexample_lem_inner_part2_missing_inv_eta_sq`: shows that
  omitting the $1/\eta^2$ factor in the fixed-$\varepsilon$ iteration bound fails on a 1D
  quadratic along `alg1FixedEpsSeq`.
- `Papers.arxiv_2110_00715.counterexample_lem_inner_part2_max_fails_nonconvex`: shows that
  even with $1/\eta^2$ and $\kappa m \varepsilon$ restored, bounding $\max \{ t \mid \|\nabla
  \phi_\varepsilon(x_{t+1})\| \ge \eta \}$ fails on a smooth coercive nonconvex objective along
  `alg1FixedEpsSeq` because $\|\nabla \phi_\varepsilon(x_t)\|$ is not monotone.
- `Papers.arxiv_2110_00715.counterexample_theorem_a6_I0_term_nonzero`: shows that the
  active-index ($I_0$) contribution to $\nabla \phi_{\varepsilon_p}(u_p)$ need not converge to
  $0$ along $u_p \to \hat{x}$, $\varepsilon_p \to 0$.

## Source correspondence

Counterexamples correspond to discrepancies in `arXiv:2110.00715v1`
(`template.tex`):
1. Section 3.1 (line 378): missing $\kappa m$ factor in $R(x) \le R_\varepsilon(x) + \varepsilon$.
2. Appendix A, Lemma `lem:phi_decay` (lines 1152–1179): missing $\kappa m$ factor in Lyapunov
   potential decay.
3. Appendix A, Lemma `lem:inner`(2) (line 1065): missing $1/\eta^2$ factor.
4. Appendix A, Lemma `lem:inner`(2) (lines 1065, 1144–1148): `max` versus cardinality /
   first-hitting-time bound on nonconvex objectives.
5. Appendix A, Theorem `theorem a6` proof step `eq:d_phi_epsj` (lines 1264–1275): nonvanishing
   $I_0$ limit contribution.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_00715

/-! ### Private one-dimensional calculus and coercivity helpers -/

section Helpers

private lemma hasGradientAt_of_hasDerivAt_real {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivAt f f' x) : HasGradientAt f f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.hasFDerivAt.congr_fderiv ?_
  ext
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private lemma gradient_eq_of_hasDerivAt_real {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivAt f f' x) : gradient f x = f' :=
  (hasGradientAt_of_hasDerivAt_real h).gradient

private lemma fderiv_id_real (x : ℝ) :
    fderiv ℝ (fun z : ℝ ↦ z) x = ContinuousLinearMap.id ℝ ℝ :=
  fderiv_fun_id

private lemma fderiv_const_zero_real (x : ℝ) :
    fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x = 0 :=
  fderiv_const_apply (0 : ℝ)

private lemma adjoint_id_real (u : ℝ) :
    (ContinuousLinearMap.id ℝ ℝ).adjoint u = u := by
  rw [ContinuousLinearMap.adjoint_id]
  rfl

private lemma isCoercive_of_quad_lower {φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ x : ℝ, a * x ^ 2 + b ≤ φ x) :
    VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (φ x : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨max ((M - b) / a) 1, fun x hx ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  have h1 : 1 ≤ |x| := (le_max_right _ _).trans (by simpa [Real.norm_eq_abs] using hx)
  have h2 : (M - b) / a ≤ |x| := (le_max_left _ _).trans (by simpa [Real.norm_eq_abs] using hx)
  have hsq : |x| ≤ x ^ 2 := by
    calc
      |x| ≤ |x| * |x| := le_mul_of_one_le_right (abs_nonneg x) h1
      _ = x ^ 2 := by rw [abs_mul_abs_self, sq]
  have hmul : M - b ≤ a * x ^ 2 := (div_le_iff₀ ha).1 (h2.trans hsq) |> fun h' ↦ by linarith
  linarith [h x]

private lemma smoothedFeatureReg_zero_feat {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    smoothedFeatureReg (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) ε x = 0 := by
  rw [smoothedFeatureReg_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [smoothedFeatureRegComp_eq_sqrt]
  simp [Real.sqrt_sq hε]

private lemma featureReg_zero_feat {m : ℕ} (x : ℝ) :
    featureReg (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) x = 0 := by
  simp [featureReg_apply]

private lemma backtrackExp_eq_zero_of_armijo {φ : ℝ → ℝ} {a ρ α_init x : ℝ}
    (h : ArmijoQuadCond φ a x (x - α_init • gradient φ x)) :
    backtrackExp φ a ρ α_init x = 0 := by
  by_contra hne
  have hfail := backtrackExp_min (φ := φ) (a := a) (ρ := ρ) (α_init := α_init) (x := x)
    (k := 0) (Nat.pos_of_ne_zero hne)
  rw [pow_zero, one_mul] at hfail
  exact hfail h

private lemma alg1InnerNext_zero_feat_eq {m : ℕ} {f : ℝ → ℝ} {κ a ρ ε α_init τ x : ℝ}
    (hε : 0 ≤ ε) (harm : ArmijoQuadCond f a x (x - α_init • gradient f x)) :
    alg1InnerNext f (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) κ a ρ ε α_init τ x =
      x - α_init * gradient f x := by
  have hreg : smoothedFeatureReg (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) ε = fun _ ↦ 0 :=
    funext fun z ↦ smoothedFeatureReg_zero_feat hε z
  have hobj : smoothedObj f (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) κ ε = f := by
    funext z
    rw [smoothedObj_apply, smoothedFeatureReg_zero_feat hε, mul_zero, add_zero]
  by_cases hacc :
      AcceptProxCand f (fun (_ : Fin m) (_ : ℝ) ↦ (0 : ℝ)) κ a ε α_init τ x
  · rw [alg1InnerNext_of_accept hacc, proxApproxCand_apply, hreg]
    dsimp only
    have hg0 : gradient (fun _ : ℝ ↦ (0 : ℝ)) (x - α_init • gradient f x) = 0 :=
      gradient_eq_of_hasDerivAt_real (hasDerivAt_const _ (0 : ℝ))
    rw [hg0, smul_zero, sub_zero, smul_eq_mul]
  · rw [alg1InnerNext_of_not_accept hacc, hobj, backtrackStepSize_apply,
      backtrackExp_eq_zero_of_armijo harm, pow_zero, one_mul, smul_eq_mul]

end Helpers

/-! ### 1. Smoothing inequality without the $\kappa m$ factor -/

/-- Counterexample showing that $R(x) \le R_\varepsilon(x) + \varepsilon$ fails when
$\kappa m > 1$, even for linear unit-slope feature maps and $\kappa = \sigma(0) = 1/2$. -/
theorem counterexample_smoothing_bound_without_kappa_m :
    ∃ (m : ℕ) (g : Fin m → ℝ → ℝ) (ω x ε : ℝ),
      0 < ε ∧
      (∀ j, Differentiable ℝ (g j)) ∧
      (∀ j x₁ x₂, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
      (∀ j z, ‖fderiv ℝ (g j) z‖ ≤ 1) ∧
      Real.sigmoid ω * smoothedFeatureReg g ε x + ε < Real.sigmoid ω * featureReg g x := by
  refine ⟨4, fun _ x ↦ x, 0, 1, 1, by norm_num, fun _ ↦ differentiable_id, ?_, ?_, ?_⟩
  · intro _ x₁ x₂
    rw [fderiv_id_real, fderiv_id_real, sub_self, norm_zero, zero_mul]
  · intro _ z
    rw [fderiv_id_real]
    exact ContinuousLinearMap.norm_id_le
  · have hfeat : featureReg (fun (_ : Fin 4) (x : ℝ) ↦ x) 1 = 4 := by
      simp [featureReg_apply]
    have hsm : smoothedFeatureReg (fun (_ : Fin 4) (x : ℝ) ↦ x) 1 1 = 4 * (Real.sqrt 2 - 1) := by
      rw [smoothedFeatureReg_apply]
      have hcomp : smoothedFeatureRegComp (fun x : ℝ ↦ x) 1 1 = Real.sqrt 2 - 1 := by
        rw [smoothedFeatureRegComp_eq_sqrt]
        norm_num
      simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
    rw [Real.sigmoid_zero, hfeat, hsm]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-! ### 2. Monotone Lyapunov decay without the $\kappa m$ factor -/

/-- Counterexample showing that $\phi_{\varepsilon_{t+1}}(x_{t+1}) + \varepsilon_{t+1} \le
\phi_{\varepsilon_t}(x_t) + \varepsilon_t$ can fail along `alg1Seq` when $\kappa m > 1$, while
all standing smoothness, step-size positivity, and coercivity hypotheses hold. -/
theorem counterexample_lem_phi_decay_without_kappa_m :
    ∃ (m : ℕ) (f : ℝ → ℝ) (g : Fin m → ℝ → ℝ) (ω a ρ γ σ ε₀ : ℝ)
      (α_init τ : ℕ → ℝ) (x₀ : ℝ),
      0 < m ∧ 0 < a ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < γ ∧ γ < 1 ∧ 0 < σ ∧ 0 < ε₀ ∧
      (∀ t, 0 < α_init t) ∧ (∀ t, 0 < τ t) ∧
      Differentiable ℝ f ∧
      (∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      (∀ j, Differentiable ℝ (g j)) ∧
      (∀ j x₁ x₂, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
      (∀ j z, ‖fderiv ℝ (g j) z‖ ≤ 1) ∧
      VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (totalObj f g (Real.sigmoid ω) x : EReal)) ∧
      let s := alg1Seq f g (Real.sigmoid ω) a ρ γ σ α_init τ x₀ ε₀
      smoothedObj f g (Real.sigmoid ω) (s 0).2 (s 0).1 + (s 0).2 <
        smoothedObj f g (Real.sigmoid ω) (s 1).2 (s 1).1 + (s 1).2 := by
  let c : ℝ := 10 + 20 / Real.sqrt 101
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - c) ^ 2
  let g : Fin 4 → ℝ → ℝ := fun _ x ↦ x
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (x - c) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - c) ^ 2) (2 * (x - c)) x := by
      simpa [pow_one] using ((hasDerivAt_id x).sub_const c).fun_pow 2
    convert h1.const_mul (1 / 2 : ℝ) using 1
    ring
  have hdiff_f : Differentiable ℝ f := fun x ↦ (hderiv_f x).differentiableAt
  have hgrad_f : ∀ x : ℝ, gradient f x = x - c :=
    fun x ↦ gradient_eq_of_hasDerivAt_real (hderiv_f x)
  have hdiff_g : ∀ j : Fin 4, Differentiable ℝ (g j) := fun _ ↦ differentiable_id
  refine ⟨4, f, g, 0, 1, 1 / 2, 1 / 2, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hdiff_f, ?_, hdiff_g, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂
    rw [hgrad_f x₁, hgrad_f x₂, sub_sub_sub_cancel_right, one_mul]
  · intro _ x₁ x₂
    rw [fderiv_id_real, fderiv_id_real, sub_self, norm_zero, zero_mul]
  · intro _ z
    rw [fderiv_id_real]
    exact ContinuousLinearMap.norm_id_le
  · refine isCoercive_of_quad_lower (a := 1 / 4) (b := -(1 / 2) * c ^ 2) (by norm_num) fun x ↦ ?_
    have hreg : 0 ≤ Real.sigmoid 0 * featureReg g x :=
      mul_nonneg (Real.sigmoid_nonneg 0) (featureReg_nonneg g x)
    rw [totalObj_apply]
    dsimp only [f]
    nlinarith [sq_nonneg (x - 2 * c)]
  · intro s
    have hsqrt101_pos : (0 : ℝ) < Real.sqrt 101 := Real.sqrt_pos.2 (by norm_num)
    have hgrad_obj10 : gradient (smoothedObj f g (Real.sigmoid 0) 1) 10 = 0 := by
      rw [gradient_smoothedObj_eq_sum (hdiff_f 10) (fun j ↦ hdiff_g j 10) _ zero_lt_one,
        hgrad_f 10, Real.sigmoid_zero]
      have hterm : ∀ j : Fin 4,
          (fderiv ℝ (g j) 10).adjoint (smoothedFeatureDir (g j) 1 10) =
            10 / Real.sqrt 101 := by
        intro _
        rw [fderiv_id_real, adjoint_id_real, smoothedFeatureDir_apply, smul_eq_mul]
        have hnorm : ‖(10 : ℝ)‖ ^ 2 + (1 : ℝ) ^ 2 = 101 := by norm_num
        rw [hnorm]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, smul_eq_mul]
      dsimp only [c]
      ring
    have hmin10 : ∀ u : ℝ,
        smoothedObj f g (Real.sigmoid 0) 1 10 ≤ smoothedObj f g (Real.sigmoid 0) 1 u := by
      intro u
      have hreg_eval : ∀ z : ℝ,
          Real.sigmoid 0 * smoothedFeatureReg g 1 z = 2 * (Real.sqrt (z ^ 2 + 1) - 1) := by
        intro z
        rw [Real.sigmoid_zero, smoothedFeatureReg_apply]
        have hc : ∀ j : Fin 4, smoothedFeatureRegComp (g j) 1 z = Real.sqrt (z ^ 2 + 1) - 1 := by
          intro _
          rw [smoothedFeatureRegComp_eq_sqrt, Real.norm_eq_abs, sq_abs, one_pow]
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
      rw [smoothedObj_apply, smoothedObj_apply, hreg_eval 10, hreg_eval u]
      have hcs : 10 * u + 1 ≤ Real.sqrt 101 * Real.sqrt (u ^ 2 + 1) := by
        have hprod_nn : 0 ≤ Real.sqrt 101 * Real.sqrt (u ^ 2 + 1) := by positivity
        by_cases hsign : 0 ≤ 10 * u + 1
        · have hsq_le : (10 * u + 1) ^ 2 ≤ (Real.sqrt 101 * Real.sqrt (u ^ 2 + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
            nlinarith [sq_nonneg (u - 10)]
          nlinarith
        · linarith
      have hsqrt_ineq :
          (10 / Real.sqrt 101) * (u - 10) ≤ Real.sqrt (u ^ 2 + 1) - Real.sqrt 101 := by
        have h1 : 101 + 10 * (u - 10) ≤ Real.sqrt 101 * Real.sqrt (u ^ 2 + 1) := by linarith
        have h2 :
            (Real.sqrt 101) ^ 2 + 10 * (u - 10) ≤ Real.sqrt 101 * Real.sqrt (u ^ 2 + 1) := by
          rwa [Real.sq_sqrt (by norm_num)]
        have h3 :
            10 * (u - 10) ≤ Real.sqrt 101 * (Real.sqrt (u ^ 2 + 1) - Real.sqrt 101) := by
          nlinarith
        have h4 := (div_le_iff₀ hsqrt101_pos).2 (by linarith :
          10 * (u - 10) ≤ (Real.sqrt (u ^ 2 + 1) - Real.sqrt 101) * Real.sqrt 101)
        have heq : 10 * (u - 10) / Real.sqrt 101 = (10 / Real.sqrt 101) * (u - 10) := by ring
        linarith
      have h10sq : (10 : ℝ) ^ 2 + 1 = 101 := by norm_num
      rw [h10sq]
      have hf_diff :
          f u - f 10 = -(20 / Real.sqrt 101) * (u - 10) + (1 / 2) * (u - 10) ^ 2 := by
        dsimp only [f, c]
        ring
      have h20 : 2 * ((10 / Real.sqrt 101) * (u - 10)) = (20 / Real.sqrt 101) * (u - 10) := by
        ring
      nlinarith [sq_nonneg (u - 10)]
    have hs1_fst : (s 1).1 = 10 := by
      change alg1InnerNext f g (Real.sigmoid 0) 1 (1 / 2) 1 1 1 10 = 10
      by_cases hacc : AcceptProxCand f g (Real.sigmoid 0) 1 1 1 1 10
      · rw [alg1InnerNext_of_accept hacc]
        have harm := ((acceptProxCand_iff f g (Real.sigmoid 0) 1 1 1 1 10).1 hacc).2
        rw [armijoQuadCond_iff] at harm
        have hle := hmin10 (proxApproxCand f g (Real.sigmoid 0) 1 1 1 10)
        have hsq0 : ‖proxApproxCand f g (Real.sigmoid 0) 1 1 1 10 - 10‖ ^ 2 ≤ 0 := by linarith
        have hnorm0 : ‖proxApproxCand f g (Real.sigmoid 0) 1 1 1 10 - 10‖ = 0 := by
          nlinarith [norm_nonneg (proxApproxCand f g (Real.sigmoid 0) 1 1 1 10 - 10)]
        exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
      · rw [alg1InnerNext_of_not_accept hacc, hgrad_obj10, smul_zero, sub_zero]
    have hs1_snd : (s 1).2 = 1 / 2 := by
      have hstep_snd := alg1Step_snd f g (Real.sigmoid 0) 1 (1 / 2) (1 / 2) 1 1 1 (10, 1)
      have hfst_eq : alg1InnerNext f g (Real.sigmoid 0) 1 (1 / 2) 1 1 1 10 = 10 := hs1_fst
      change (alg1Step f g (Real.sigmoid 0) 1 (1 / 2) (1 / 2) 1 1 1 (10, 1)).2 = 1 / 2
      rw [hstep_snd, hfst_eq, hgrad_obj10, norm_zero]
      split_ifs with hlt
      · norm_num
      · exfalso; apply hlt; norm_num
    have hs0 : s 0 = (10, 1) := rfl
    rw [hs0, hs1_fst, hs1_snd]
    simp only [smoothedObj_apply, Real.sigmoid_zero, smoothedFeatureReg_apply]
    have hc1 : ∀ j : Fin 4, smoothedFeatureRegComp (g j) 1 10 = Real.sqrt 101 - 1 := by
      intro _
      rw [smoothedFeatureRegComp_eq_sqrt]
      norm_num
    have hc2 : ∀ j : Fin 4,
        smoothedFeatureRegComp (g j) (1 / 2) 10 = Real.sqrt 401 / 2 - 1 / 2 := by
      intro _
      rw [smoothedFeatureRegComp_eq_sqrt]
      have hval : ‖(10 : ℝ)‖ ^ 2 + (1 / 2 : ℝ) ^ 2 = 401 / 4 := by norm_num
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hval, Real.sqrt_div (by norm_num), hsqrt4]
    simp only [hc1, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h101_lt : Real.sqrt 101 < 101 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h401_gt : (20 : ℝ) < Real.sqrt 401 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-! ### 3. Fixed-$\varepsilon$ iteration bound missing $1 / \eta^2$ -/

/-- Counterexample showing that omitting the $1 / \eta^2$ factor in the fixed-$\varepsilon$
iteration bound fails on the convex quadratic $f(x) = \frac{1}{2} x^2$ along
`alg1FixedEpsSeq` under all standing regularity, step-size, and $L_\varepsilon$ hypotheses. -/
theorem counterexample_lem_inner_part2_missing_inv_eta_sq :
    ∃ (m : ℕ) (f : ℝ → ℝ) (g : Fin m → ℝ → ℝ) (ω a ρ ε η L_f L_g M δ φStar : ℝ)
      (α_init τ : ℕ → ℝ) (x₀ : ℝ),
      let L_ε := L_f + (m : ℝ) * (L_g + 2 * M ^ 2 / ε)
      let x := alg1FixedEpsSeq f g (Real.sigmoid ω) a ρ ε α_init τ x₀
      0 < m ∧ 0 < a ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧ 0 < η ∧
      0 ≤ L_f ∧ 0 ≤ L_g ∧ 0 < M ∧
      0 < δ ∧ δ < L_ε / (2 / a + L_ε) ∧
      (∀ t, 0 < α_init t) ∧ (∀ t, 0 < τ t) ∧
      (∀ t, δ / L_ε ≤ backtrackStepSize (smoothedObj f g (Real.sigmoid ω) ε) a ρ
        (α_init t) (x t)) ∧
      Differentiable ℝ f ∧
      (∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖) ∧
      (∀ j, Differentiable ℝ (g j)) ∧
      (∀ j x₁ x₂, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖) ∧
      (∀ j z, ‖fderiv ℝ (g j) z‖ ≤ M) ∧
      VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (totalObj f g (Real.sigmoid ω) x : EReal)) ∧
      IsMinOn (totalObj f g (Real.sigmoid ω)) Set.univ 0 ∧
      φStar = totalObj f g (Real.sigmoid ω) 0 ∧
      ∃ t : ℕ, η ≤ ‖gradient (smoothedObj f g (Real.sigmoid ω) ε) (x (t + 1))‖ ∧
        innerDescentConst a L_ε δ * (smoothedObj f g (Real.sigmoid ω) ε x₀ - φStar + ε) <
          (t : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let g : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  have hderiv_f : ∀ x : ℝ, HasDerivAt f x x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    convert h1.const_mul (1 / 2 : ℝ) using 1
    ring
  have hdiff_f : Differentiable ℝ f := fun x ↦ (hderiv_f x).differentiableAt
  have hgrad_f : ∀ x : ℝ, gradient f x = x :=
    fun x ↦ gradient_eq_of_hasDerivAt_real (hderiv_f x)
  have hlip_f : ∀ x₁ x₂ : ℝ, ‖gradient f x₁ - gradient f x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    rw [hgrad_f x₁, hgrad_f x₂, one_mul]
  have hobj_eq : smoothedObj f g (Real.sigmoid 0) 1 = f := by
    funext z
    rw [smoothedObj_apply, smoothedFeatureReg_zero_feat zero_le_one, mul_zero, add_zero]
  have htot_eq : totalObj f g (Real.sigmoid 0) = f := by
    funext z
    rw [totalObj_apply, featureReg_zero_feat, mul_zero, add_zero]
  refine ⟨1, f, g, 0, 1, 1 / 2, 1, (3 / 4 : ℝ) ^ 56, 1, 0, 1, 1 / 2, 0,
    fun _ ↦ 1 / 4, fun _ ↦ 1, 1, ?_⟩
  dsimp only
  have harm_pt : ∀ z : ℝ, ArmijoQuadCond f 1 z (z - (1 / 4 : ℝ) • gradient f z) := fun z ↦
    armijoQuadCond_of_le_threshold hdiff_f hlip_f (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by positivity,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, hdiff_f, hlip_f,
    fun _ ↦ differentiable_const 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hobj_eq, backtrackStepSize_apply, backtrackExp_eq_zero_of_armijo (harm_pt _)]
    norm_num
  · intro _ x₁ x₂
    rw [fderiv_const_zero_real, fderiv_const_zero_real, sub_self, norm_zero, zero_mul]
  · intro _ z
    rw [fderiv_const_zero_real, norm_zero]
    norm_num
  · rw [htot_eq]
    exact isCoercive_of_quad_lower (a := 1 / 2) (b := 0) (by norm_num) fun x ↦ by
      dsimp only [f]; linarith
  · rw [htot_eq]
    intro z _
    change (1 / 2 : ℝ) * (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * z ^ 2
    nlinarith [sq_nonneg z]
  · rw [htot_eq]
    dsimp only [f]
    norm_num
  · let x := alg1FixedEpsSeq f g (Real.sigmoid 0) 1 (1 / 2) 1 (fun _ ↦ 1 / 4) (fun _ ↦ 1) 1
    have hx_eq : ∀ n : ℕ, x n = (3 / 4 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep : x (n + 1) =
            alg1InnerNext f g (Real.sigmoid 0) 1 (1 / 2) 1 (1 / 4) 1 (x n) := rfl
        rw [hstep, alg1InnerNext_zero_feat_eq zero_le_one (harm_pt (x n)), hgrad_f, ih, pow_succ]
        ring
    refine ⟨55, ?_, ?_⟩
    · change (3 / 4 : ℝ) ^ 56 ≤ ‖gradient (smoothedObj f g (Real.sigmoid 0) 1) (x 56)‖
      rw [hobj_eq, hgrad_f, hx_eq 56, Real.norm_of_nonneg (by positivity)]
    · rw [hobj_eq, innerDescentConst_apply]
      dsimp only [f]
      norm_num

/-! ### 4. Failure of the `max` bound on smooth coercive nonconvex objectives -/

/-- Counterexample showing that even with $1 / \eta^2$ restored, bounding
$\max \{ t \mid \|\nabla \phi_\varepsilon(x_{t+1})\| \ge \eta \}$ fails on the smooth coercive
nonconvex objective $f(x) = \frac{1}{2} x^2 + 2 \cos x$ along `alg1FixedEpsSeq` (for both the
$+\kappa m \varepsilon$ and $+\varepsilon$ offsets) under all standing hypotheses. -/
theorem counterexample_lem_inner_part2_max_fails_nonconvex :
    ∃ (m : ℕ) (f : ℝ → ℝ) (g : Fin m → ℝ → ℝ) (ω a ρ ε η L_f L_g M δ φStar : ℝ)
      (α_init τ : ℕ → ℝ) (x₀ : ℝ),
      let L_ε := L_f + (m : ℝ) * (L_g + 2 * M ^ 2 / ε)
      let x := alg1FixedEpsSeq f g (Real.sigmoid ω) a ρ ε α_init τ x₀
      0 < m ∧ 0 < a ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < ε ∧ 0 < η ∧
      0 ≤ L_f ∧ 0 ≤ L_g ∧ 0 < M ∧
      0 < δ ∧ δ < L_ε / (2 / a + L_ε) ∧
      (∀ t, 0 < α_init t) ∧ (∀ t, 0 < τ t) ∧
      (∀ t, δ / L_ε ≤ backtrackStepSize (smoothedObj f g (Real.sigmoid ω) ε) a ρ
        (α_init t) (x t)) ∧
      Differentiable ℝ f ∧
      (∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖) ∧
      (∀ j, Differentiable ℝ (g j)) ∧
      (∀ j x₁ x₂, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖) ∧
      (∀ j z, ‖fderiv ℝ (g j) z‖ ≤ M) ∧
      VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (totalObj f g (Real.sigmoid ω) x : EReal)) ∧
      (∃ xMin : ℝ, IsMinOn (totalObj f g (Real.sigmoid ω)) Set.univ xMin ∧
        φStar = totalObj f g (Real.sigmoid ω) xMin) ∧
      ∃ t : ℕ, η ≤ ‖gradient (smoothedObj f g (Real.sigmoid ω) ε) (x (t + 1))‖ ∧
        (innerDescentConst a L_ε δ / η ^ 2) *
          (smoothedObj f g (Real.sigmoid ω) ε x₀ - φStar +
            max (Real.sigmoid ω * (m : ℝ) * ε) ε) < (t : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 + 2 * Real.cos x
  let g : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let x₀ : ℝ := (10 / 11 : ℝ) ^ 5000 * (1 / 2)
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (x - 2 * Real.sin x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      convert hp.const_mul (1 / 2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ ↦ 2 * Real.cos z) (-(2 * Real.sin x)) x := by
      convert (Real.hasDerivAt_cos x).const_mul (2 : ℝ) using 1
      ring
    simpa only [sub_eq_add_neg] using h1.fun_add h2
  have hdiff_f : Differentiable ℝ f := fun x ↦ (hderiv_f x).differentiableAt
  have hgrad_f : ∀ x : ℝ, gradient f x = x - 2 * Real.sin x :=
    fun x ↦ gradient_eq_of_hasDerivAt_real (hderiv_f x)
  have hlip_f : ∀ x₁ x₂ : ℝ, ‖gradient f x₁ - gradient f x₂‖ ≤ 4 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    rw [hgrad_f x₁, hgrad_f x₂, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsplit : (x₁ - 2 * Real.sin x₁) - (x₂ - 2 * Real.sin x₂) =
        (x₁ - x₂) + -(2 * (Real.sin x₁ - Real.sin x₂)) := by ring
    rw [hsplit]
    have hsin : |Real.sin x₁ - Real.sin x₂| ≤ |x₁ - x₂| := Real.abs_sin_sub_sin_le x₁ x₂
    have htri := abs_add_le (x₁ - x₂) (-(2 * (Real.sin x₁ - Real.sin x₂)))
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith [abs_nonneg (x₁ - x₂)]
  have hobj_eq : smoothedObj f g (Real.sigmoid 0) 1 = f := by
    funext z
    rw [smoothedObj_apply, smoothedFeatureReg_zero_feat zero_le_one, mul_zero, add_zero]
  have htot_eq : totalObj f g (Real.sigmoid 0) = f := by
    funext z
    rw [totalObj_apply, featureReg_zero_feat, mul_zero, add_zero]
  have hcoer : VariationalAnalysis.IsCoercive
      (fun x : ℝ ↦ (totalObj f g (Real.sigmoid 0) x : EReal)) := by
    rw [htot_eq]
    refine isCoercive_of_quad_lower (a := 1 / 2) (b := -2) (by norm_num) fun x ↦ ?_
    dsimp only [f]
    linarith [Real.neg_one_le_cos x]
  have hcont_tot : Continuous (totalObj f g (Real.sigmoid 0)) := by
    rw [htot_eq]
    exact hdiff_f.continuous
  obtain ⟨xMin, hxMin⟩ := exists_isMinOn_of_continuous_isCoercive hcont_tot hcoer
  let φStar : ℝ := totalObj f g (Real.sigmoid 0) xMin
  have harm_pt : ∀ z : ℝ, ArmijoQuadCond f 1 z (z - (1 / 10 : ℝ) • gradient f z) := fun z ↦
    armijoQuadCond_of_le_threshold hdiff_f hlip_f (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z
  refine ⟨1, f, g, 0, 1, 1 / 2, 1, 1 / 3, 4, 0, 1, 3 / 5, φStar,
    fun _ ↦ 1 / 10, fun _ ↦ 1, x₀, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, hdiff_f, hlip_f,
    fun _ ↦ differentiable_const 0, ?_, ?_, hcoer, ⟨xMin, hxMin, rfl⟩, ?_⟩
  · intro t
    rw [hobj_eq, backtrackStepSize_apply, backtrackExp_eq_zero_of_armijo (harm_pt _)]
    norm_num
  · intro _ x₁ x₂
    rw [fderiv_const_zero_real, fderiv_const_zero_real, sub_self, norm_zero, zero_mul]
  · intro _ z
    rw [fderiv_const_zero_real, norm_zero]
    norm_num
  · let x := alg1FixedEpsSeq f g (Real.sigmoid 0) 1 (1 / 2) 1 (fun _ ↦ 1 / 10) (fun _ ↦ 1) x₀
    have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
    have hx_succ : ∀ n : ℕ, x (n + 1) = x n - (1 / 10 : ℝ) * (x n - 2 * Real.sin (x n)) := by
      intro n
      have hstep : x (n + 1) =
          alg1InnerNext f g (Real.sigmoid 0) 1 (1 / 2) 1 (1 / 10) 1 (x n) := rfl
      rw [hstep, alg1InnerNext_zero_feat_eq zero_le_one (harm_pt (x n)), hgrad_f]
    have hsin_bounds : ∀ z : ℝ, 0 < z → z ≤ 1 →
        (2 / 3 : ℝ) * z < 2 * Real.sin z - z ∧ 2 * Real.sin z - z ≤ z := by
      intro z hz0 hz1
      have hlo : z - z ^ 3 / 6 < Real.sin z := Real.sin_gt_sub_cube hz0
      have hsq : z ^ 2 ≤ 1 := by nlinarith
      have hcube : z ^ 3 ≤ z := by nlinarith
      have hhi : Real.sin z ≤ z := by
        have hab := Real.abs_sin_sub_sin_le z 0
        rw [Real.sin_zero, sub_zero, sub_zero, abs_of_pos hz0] at hab
        exact (le_abs_self _).trans hab
      constructor <;> linarith
    have hstep_bounds : ∀ z : ℝ, 0 < z → z ≤ 1 →
        (16 / 15 : ℝ) * z ≤ z - (1 / 10 : ℝ) * (z - 2 * Real.sin z) ∧
          z - (1 / 10 : ℝ) * (z - 2 * Real.sin z) ≤ (11 / 10 : ℝ) * z := by
      intro z hz0 hz1
      obtain ⟨hlo, hhi⟩ := hsin_bounds z hz0 hz1
      constructor <;> linarith
    have hind : ∀ n : ℕ, (∀ k < n, x k ≤ 1) →
        0 < x n ∧ (16 / 15 : ℝ) ^ n * x₀ ≤ x n ∧ x n ≤ (11 / 10 : ℝ) ^ n * x₀ := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨hx₀_pos, by simp [x], by simp [x]⟩
      | succ n ih =>
        intro hle
        obtain ⟨hpos_n, hlo_n, hhi_n⟩ := ih fun k hk ↦ hle k (Nat.lt_succ_of_lt hk)
        have hn1 : x n ≤ 1 := hle n (Nat.lt_succ_self n)
        obtain ⟨hs_lo, hs_hi⟩ := hstep_bounds (x n) hpos_n hn1
        rw [hx_succ n]
        refine ⟨by linarith, ?_, ?_⟩
        · calc
            (16 / 15 : ℝ) ^ (n + 1) * x₀ = (16 / 15 : ℝ) * ((16 / 15 : ℝ) ^ n * x₀) := by
              rw [pow_succ', mul_assoc]
            _ ≤ (16 / 15 : ℝ) * x n := mul_le_mul_of_nonneg_left hlo_n (by norm_num)
            _ ≤ x n - (1 / 10 : ℝ) * (x n - 2 * Real.sin (x n)) := hs_lo
        · calc
            x n - (1 / 10 : ℝ) * (x n - 2 * Real.sin (x n)) ≤ (11 / 10 : ℝ) * x n := hs_hi
            _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) ^ n * x₀) :=
              mul_le_mul_of_nonneg_left hhi_n (by norm_num)
            _ = (11 / 10 : ℝ) ^ (n + 1) * x₀ := by rw [pow_succ', mul_assoc]
    have hle_half_5000 : ∀ n : ℕ, n ≤ 5000 → x n ≤ 1 / 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have hprev : ∀ k < n, x k ≤ 1 := fun k hk ↦
          (ih k hk (le_trans (Nat.le_of_lt hk) hn)).trans (by norm_num)
        have hhi := (hind n hprev).2.2
        have hpow : (11 / 10 : ℝ) ^ n ≤ (11 / 10 : ℝ) ^ 5000 :=
          pow_le_pow_right₀ (by norm_num) hn
        have hprod : (11 / 10 : ℝ) ^ 5000 * x₀ = 1 / 2 := by
          dsimp only [x₀]
          calc
            (11 / 10 : ℝ) ^ 5000 * ((10 / 11 : ℝ) ^ 5000 * (1 / 2))
              = ((11 / 10 : ℝ) * (10 / 11 : ℝ)) ^ 5000 * (1 / 2) := by rw [← mul_assoc, ← mul_pow]
            _ = 1 / 2 := by
                rw [show (11 / 10 : ℝ) * (10 / 11 : ℝ) = 1 by norm_num, one_pow, one_mul]
        calc
          x n ≤ (11 / 10 : ℝ) ^ n * x₀ := hhi
          _ ≤ (11 / 10 : ℝ) ^ 5000 * x₀ := mul_le_mul_of_nonneg_right hpow hx₀_pos.le
          _ = 1 / 2 := hprod
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) < x n := by
      by_contra hall
      push Not at hall
      have hlo : ∀ n : ℕ, (16 / 15 : ℝ) ^ n * x₀ ≤ 1 / 2 := fun n ↦
        (hind n fun k _ ↦ (hall k).trans (by norm_num)).2.1.trans (hall n)
      have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16 / 15)
      obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop ((1 / 2 : ℝ) / x₀)).exists
      have hgt : (1 / 2 : ℝ) < (16 / 15 : ℝ) ^ n * x₀ := (div_lt_iff₀ hx₀_pos).1 hn
      exact not_lt_of_ge (hlo n) hgt
    classical
    let tStar : ℕ := Nat.find hex
    have htStar_gt : (1 / 2 : ℝ) < x tStar := Nat.find_spec hex
    have htStar_min : ∀ k < tStar, x k ≤ 1 / 2 := fun k hk ↦ not_lt.1 (Nat.find_min hex hk)
    have h5000_lt : 5000 < tStar := by
      by_contra hle
      exact not_lt_of_ge (hle_half_5000 tStar (not_lt.1 hle)) htStar_gt
    let t : ℕ := tStar - 1
    have ht_succ : t + 1 = tStar := by omega
    have ht_ge : 5000 ≤ t := by omega
    have hxt_pos : 0 < x t :=
      (hind t fun k hk ↦ (htStar_min k (by omega)).trans (by norm_num)).1
    have hxt_le : x t ≤ 1 / 2 := htStar_min t (by omega)
    have hxt1_le : x (t + 1) ≤ 1 := by
      rw [hx_succ t]
      have hs := (hstep_bounds (x t) hxt_pos (hxt_le.trans (by norm_num))).2
      linarith
    have hxt1_gt : (1 / 2 : ℝ) < x (t + 1) := by rwa [ht_succ]
    refine ⟨t, ?_, ?_⟩
    · change (1 / 3 : ℝ) ≤ ‖gradient (smoothedObj f g (Real.sigmoid 0) 1) (x (t + 1))‖
      rw [hobj_eq, hgrad_f, Real.norm_eq_abs]
      have hlo := (hsin_bounds (x (t + 1)) (by linarith) hxt1_le).1
      have hneg : (1 / 3 : ℝ) ≤ -(x (t + 1) - 2 * Real.sin (x (t + 1))) := by linarith
      exact hneg.trans (neg_le_abs _)
    · rw [hobj_eq, innerDescentConst_apply, Real.sigmoid_zero]
      have hconst :
          max ((1 : ℝ) * (4 + ((1 : ℕ) : ℝ) * (0 + 2 * 1 ^ 2 / 1)) ^ 2 / (3 / 5) ^ 2) (1 ^ 3) /
            (1 / 3 : ℝ) ^ 2 = 900 := by
        norm_num
      rw [hconst]
      have hmax_eps : max (2⁻¹ * ((1 : ℕ) : ℝ) * 1) (1 : ℝ) = 1 := by norm_num
      rw [hmax_eps]
      have hx₀_le : x₀ ≤ 1 / 2 := by
        dsimp only [x₀]
        have hp : (10 / 11 : ℝ) ^ 5000 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hfx₀ : f x₀ ≤ 5 / 2 := by
        dsimp only [f]
        have hsq : x₀ ^ 2 ≤ 1 := pow_le_one₀ hx₀_pos.le (hx₀_le.trans (by norm_num))
        have hcos : Real.cos x₀ ≤ 1 := Real.cos_le_one x₀
        exact (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (mul_le_mul_of_nonneg_left hcos (by norm_num))).trans_eq (by norm_num)
      have hφStar : -2 ≤ φStar := by
        dsimp only [φStar]
        rw [htot_eq]
        dsimp only [f]
        nlinarith [sq_nonneg xMin, Real.neg_one_le_cos xMin]
      have ht_real : (5000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
      calc
        900 * (f x₀ - φStar + 1)
          ≤ 900 * (5 / 2 - (-2) + 1) := by gcongr
        _ < 5000 := by norm_num
        _ ≤ (t : ℝ) := ht_real

/-! ### 5. Nonvanishing active-index contribution in the smoothing limit -/

/-- Counterexample showing that along $u_p \to \hat{x}$ and $\varepsilon_p \to 0$ with
$\nabla \phi_{\varepsilon_p}(u_p) \to 0$ and $I_1(\hat{x}) = \emptyset$, the active-index
($I_0$) contribution to $\nabla \phi_{\varepsilon_p}(u_p)$ need not vanish or converge to $0$. -/
theorem counterexample_theorem_a6_I0_term_nonzero :
    ∃ (m : ℕ) (f : ℝ → ℝ) (g : Fin m → ℝ → ℝ) (ω : ℝ) (u ε : ℕ → ℝ) (xHat : ℝ),
      0 < m ∧
      Differentiable ℝ f ∧
      (∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      (∀ j, Differentiable ℝ (g j)) ∧
      (∀ j x₁ x₂, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
      (∀ j z, ‖fderiv ℝ (g j) z‖ ≤ 1) ∧
      VariationalAnalysis.IsCoercive (fun x : ℝ ↦ (totalObj f g (Real.sigmoid ω) x : EReal)) ∧
      (∀ p, 0 < ε p) ∧
      Tendsto u atTop (𝓝 xHat) ∧
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun p ↦ gradient (smoothedObj f g (Real.sigmoid ω) (ε p)) (u p)) atTop (𝓝 0) ∧
      nonzeroFeatureIdx g xHat = ∅ ∧
      ∀ p : ℕ,
        gradient (smoothedObj f g (Real.sigmoid ω) (ε p)) (u p) -
          (gradient f (u p) +
            Real.sigmoid ω •
              ∑ j ∈ nonzeroFeatureIdx g xHat,
                (fderiv ℝ (g j) (u p)).adjoint (smoothedFeatureDir (g j) (ε p) (u p))) =
          (2 * Real.sqrt 2)⁻¹ ∧
        (2 * Real.sqrt 2)⁻¹ ≠ (0 : ℝ) := by
  let c : ℝ := (2 * Real.sqrt 2)⁻¹
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - c) ^ 2
  let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  have hderiv_f : ∀ x : ℝ, HasDerivAt f (x - c) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - c) ^ 2) (2 * (x - c)) x := by
      simpa [pow_one] using ((hasDerivAt_id x).sub_const c).fun_pow 2
    convert h1.const_mul (1 / 2 : ℝ) using 1
    ring
  have hdiff_f : Differentiable ℝ f := fun x ↦ (hderiv_f x).differentiableAt
  have hgrad_f : ∀ x : ℝ, gradient f x = x - c :=
    fun x ↦ gradient_eq_of_hasDerivAt_real (hderiv_f x)
  have hdiff_g : ∀ j : Fin 1, Differentiable ℝ (g j) := fun _ ↦ differentiable_id
  have htend_half : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hI1 : nonzeroFeatureIdx g 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact (mem_nonzeroFeatureIdx_iff.1 hj) rfl
  have hterm : ∀ p : ℕ,
      (fderiv ℝ (g 0) ((1 / 2 : ℝ) ^ p)).adjoint
          (smoothedFeatureDir (g 0) ((1 / 2 : ℝ) ^ p) ((1 / 2 : ℝ) ^ p)) =
        (Real.sqrt 2)⁻¹ := by
    intro p
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
    rw [fderiv_id_real, adjoint_id_real, smoothedFeatureDir_apply, smul_eq_mul]
    dsimp only [g]
    have hsq : ‖(1 / 2 : ℝ) ^ p‖ ^ 2 + ((1 / 2 : ℝ) ^ p) ^ 2 = 2 * ((1 / 2 : ℝ) ^ p) ^ 2 := by
      rw [Real.norm_of_nonneg hpos.le]
      ring
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpos.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hpos.ne', hs2]
  have hgrad_eq : ∀ p : ℕ,
      gradient (smoothedObj f g (Real.sigmoid 0) ((1 / 2 : ℝ) ^ p)) ((1 / 2 : ℝ) ^ p) =
        (1 / 2 : ℝ) ^ p := by
    intro p
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
    rw [gradient_smoothedObj_eq_sum (hdiff_f _) (fun j ↦ hdiff_g j _) _ hpos,
      hgrad_f, Real.sigmoid_zero]
    simp only [Fin.sum_univ_one, hterm p, smul_eq_mul, c]
    rw [mul_inv]
    ring
  refine ⟨1, f, g, 0, fun p ↦ (1 / 2 : ℝ) ^ p, fun p ↦ (1 / 2 : ℝ) ^ p, 0,
    by norm_num, hdiff_f, ?_, hdiff_g, ?_, ?_, ?_, fun _ ↦ by positivity,
    htend_half, htend_half, ?_, hI1, ?_⟩
  · intro x₁ x₂
    rw [hgrad_f x₁, hgrad_f x₂, sub_sub_sub_cancel_right, one_mul]
  · intro _ x₁ x₂
    rw [fderiv_id_real, fderiv_id_real, sub_self, norm_zero, zero_mul]
  · intro _ z
    rw [fderiv_id_real]
    exact ContinuousLinearMap.norm_id_le
  · refine isCoercive_of_quad_lower (a := 1 / 4) (b := -(1 / 2) * c ^ 2) (by norm_num) fun x ↦ ?_
    have hreg : 0 ≤ Real.sigmoid 0 * featureReg g x :=
      mul_nonneg (Real.sigmoid_nonneg 0) (featureReg_nonneg g x)
    rw [totalObj_apply]
    dsimp only [f]
    nlinarith [sq_nonneg (x - 2 * c)]
  · simpa only [hgrad_eq] using htend_half
  · intro p
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
    rw [hI1, Finset.sum_empty, smul_zero, add_zero,
      gradient_smoothedObj_eq_sum (hdiff_f _) (fun j ↦ hdiff_g j _) _ hpos,
      add_sub_cancel_left, Real.sigmoid_zero]
    refine ⟨?_, ?_⟩
    · simp only [Fin.sum_univ_one, hterm p, smul_eq_mul]
      rw [mul_inv]
    · exact inv_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne')

end Papers.arxiv_2110_00715
