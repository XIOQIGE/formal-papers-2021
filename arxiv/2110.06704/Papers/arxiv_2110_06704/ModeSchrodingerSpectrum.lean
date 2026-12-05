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

public import Papers.arxiv_2110_06704.ModeSchrodingerSobolev
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Order.Northcott.Enumeration

/-!
# Smooth Eigenfunction Regularity, Kernel, and Discrete Spectrum of $B_{m,l}$

Establishes $C^\infty$ regularity of eigenfunctions of the 1D Schrödinger operators
$B_{m,l} = (2\kappa)^{-1}(-d^2/ds^2 + V_{m,l})$, characterizes $\ker B_{m,l}$ as the
one-dimensional span of $\exp(l\eta + m\xi)$, and constructs the monotone orthonormal spectral
sequence $0 = \lambda_0(B_{m,l}) < \lambda_1(B_{m,l}) \le \lambda_2(B_{m,l}) \le \cdots \to +\infty$
together with the Rayleigh--Ritz inequality and equality characterization on $(\ker B_{m,l})^\perp$,
from Section 2 (`main.tex:306–314`), Proposition 2.1 (`prop:21`, `main.tex:217–220`), and Section 3
(`main.tex:350–385`) of Dall'Ara and Son (*An upper bound for the first positive eigenvalue of the
Kohn Laplacian on Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`), proved under standard Lean
axioms.

## Main declarations

* `intervalIntegral_modeSchrodinger_mul_star_c2`: integration by parts for `modeSchrodinger γ m l`
  on $C^2$ vs $C^1$ $\ell$-periodic functions.
* `eq_toLp_smoothPeriodic1D_of_modeSchrodingerOp_apply_eq_smul`: bootstrap Sobolev regularity
  showing every eigenvector of `modeSchrodingerOp γ m l` is represented by a `SmoothPeriodic1D γ`
  classical solution of $B_{m,l} w = \lambda w$.
* `expW`, `modeSchrodingerOp_expW`, `eq_smul_expW_of_modeSchrodingerOp_eq_zero`: explicit
  ground state $\exp(l\eta + m\xi)$ spanning $\ker B_{m,l}$.
* `modeSchrodingerEigval`, `modeSchrodingerHilbertBasis`, `modeSchrodingerEigfun`: monotone
  orthonormal smooth eigenbasis of `modeSchrodingerOp γ m l` with
  $0 = \lambda_0 < \lambda_1 \le \lambda_2 \le \cdots \to +\infty$.
* `modeSchrodingerEigval_one_le_inner`, `eq_smul_of_modeSchrodingerEigval_one_eq_inner`,
  `modeSchrodingerEigval_one_le_of_smooth_eig`: Rayleigh--Ritz lower bound and equality
  characterization on `(expW γ m l).toLpᗮ`, and minimality of $\lambda_1(B_{m,l})$.

## Source correspondence

`main.tex`:
* Proposition 2.1 (`prop:21`, `main.tex:217–220`, `308`): `modeSchrodingerOp_expW`,
  `eq_smul_expW_of_modeSchrodingerOp_eq_zero`.
* Section 2 (`main.tex:306–314`): `modeSchrodingerEigval`, `modeSchrodingerHilbertBasis`,
  `modeSchrodingerEigfun`, `modeSchrodingerEigval_zero`, `modeSchrodingerEigval_pos`,
  `modeSchrodingerEigval_tendsto`.
* Section 3 (`main.tex:350–385`): `modeSchrodingerEigval_one_le_inner`,
  `eq_smul_of_modeSchrodingerEigval_one_eq_inner`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2110_06704

/-! ### Part 1: Smooth regularity of eigenfunctions and 1D kernel of `B_{m,l}` -/

private lemma contDiff_toContinuousMap_of_sobolev (γ : GeneratingCurve) :
    ∀ (k : ℕ) (s : ℝ) (hs : (k : ℝ) + 1 < s) (a : CircleSobolev s ℂ),
      ContDiff ℝ k fun x : ℝ ↦ CircleSobolev.toContinuousMap γ.ell
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))] : (1 / 2 : ℝ) < s) a x := by
  intro k
  induction k with
  | zero =>
    intro s hs a
    norm_cast
    rw [contDiff_zero]
    exact (CircleSobolev.toContinuousMap γ.ell (by linarith : (1 / 2 : ℝ) < s) a).continuous.comp
      QuotientAddGroup.continuous_mk
  | succ k ih =>
    intro s hs a
    push_cast
    rw [contDiff_succ_iff_deriv]
    have hs' : (1 : ℝ) / 2 < s - 1 := by
      push_cast at hs; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
    have h' : (s - 1) + 1 ≤ s := by linarith
    refine ⟨fun x ↦ ((CircleSobolev.hasDerivAt_toContinuousMap γ.ell hs' h' a x).differentiableAt),
      fun hk ↦ by simp at hk, ?_⟩
    have hder : deriv (fun x : ℝ ↦ CircleSobolev.toContinuousMap γ.ell
        (by linarith [(Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] :
          (1 / 2 : ℝ) < s) a x) =
        fun x : ℝ ↦ CircleSobolev.toContinuousMap γ.ell hs'
          (CircleSobolev.derivative γ.ell h' a) x := funext fun x ↦
      (CircleSobolev.hasDerivAt_toContinuousMap γ.ell hs' h' a x).deriv
    rw [hder]
    exact ih (s - 1) (by push_cast at hs ⊢; linarith) _

private lemma periodic_deriv_sub_alpha {γ : GeneratingCurve} (m l : ℤ)
    {v : ℝ → ℂ} (hv1 : Differentiable ℝ v) (hvper : Function.Periodic v γ.ell) :
    Function.Periodic (fun s ↦ deriv v s -
      (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v s) γ.ell := fun s ↦ by
  dsimp only
  have hd : deriv v (s + γ.ell) = deriv v s := periodic_deriv_complex hv1 hvper s
  rw [hd, γ.p_periodic s, γ.q_periodic s, hvper s]

/-- Integration by parts for `modeSchrodinger γ m l` on `C²` vs `C¹` `γ.ell`-periodic functions. -/
theorem intervalIntegral_modeSchrodinger_mul_star_c2 (γ : GeneratingCurve) (m l : ℤ)
    {v w : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hvper : Function.Periodic v γ.ell)
    (hw : ContDiff ℝ 1 w) (hwper : Function.Periodic w γ.ell) :
    ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s : ℂ) * modeSchrodinger γ m l v s *
      starRingEnd ℂ (w s) =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..γ.ell,
        (deriv v s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v s) *
        starRingEnd ℂ (deriv w s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * w s) := by
  let α : ℝ → ℝ := fun s ↦ (l : ℝ) * γ.p s + (m : ℝ) * γ.q s
  let Dv : ℝ → ℂ := fun s ↦ deriv v s - (α s : ℂ) * v s
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hv2_cd : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1)
  have hv2 : Differentiable ℝ (deriv v) := hv2_cd.differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hα_d : ∀ s, HasDerivAt α ((l : ℝ) * (γ.kappa s * γ.q s) +
      (m : ℝ) * (-γ.kappa s * γ.p s)) s := fun s ↦ by
    have hp := (γ.p_differentiable s).hasDerivAt
    have hq := (γ.q_differentiable s).hasDerivAt
    rw [γ.frenet_p_eq s] at hp; rw [γ.frenet_q_eq s] at hq
    exact (hp.const_mul (l : ℝ)).add (hq.const_mul (m : ℝ))
  have hDv_d : ∀ s, HasDerivAt Dv (deriv (deriv v) s -
      ((((l : ℝ) * (γ.kappa s * γ.q s) + (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ) * v s -
      (α s : ℂ) * deriv v s) s := fun s ↦
    ((hv2 s).hasDerivAt.sub ((hα_d s).ofReal_comp.mul (hv1 s).hasDerivAt)).congr_deriv (by
      dsimp only [α]; push_cast; ring)
  have hstar_w : ∀ s, HasDerivAt (fun t ↦ starRingEnd ℂ (w t))
      (starRingEnd ℂ (deriv w s)) s := fun s ↦
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hw1 s).hasDerivAt).congr_deriv (by simp)
  have hprod_d : ∀ s, HasDerivAt (fun t ↦ Dv t * starRingEnd ℂ (w t))
      ((deriv (deriv v) s - ((((l : ℝ) * (γ.kappa s * γ.q s) +
        (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) *
        starRingEnd ℂ (w s) + Dv s * starRingEnd ℂ (deriv w s)) s := fun s ↦
    (hDv_d s).mul (hstar_w s)
  have hcont_int : Continuous (fun s ↦
      (deriv (deriv v) s - ((((l : ℝ) * (γ.kappa s * γ.q s) +
        (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) *
        starRingEnd ℂ (w s) + Dv s * starRingEnd ℂ (deriv w s)) := by
    have hcv2 : Continuous (deriv (deriv v)) := hv2_cd.continuous_deriv (by norm_num)
    have hcv1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
    have hcw1 : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
    have hcα : Continuous α := (continuous_const.mul γ.p_continuous).add
      (continuous_const.mul γ.q_continuous)
    have hcdv : Continuous Dv := hcv1.sub ((Complex.continuous_ofReal.comp hcα).mul hv.continuous)
    have hcdα : Continuous (fun s ↦ ((((l : ℝ) * (γ.kappa s * γ.q s) +
        (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ)) := Complex.continuous_ofReal.comp
      ((continuous_const.mul (γ.kappa_continuous.mul γ.q_continuous)).add
        (continuous_const.mul (γ.kappa_continuous.neg.mul γ.p_continuous)))
    exact ((hcv2.sub (hcdα.mul hv.continuous)).sub
      ((Complex.continuous_ofReal.comp hcα).mul hcv1)).mul
      (Complex.continuous_conj.comp hw.continuous) |>.add
      (hcdv.mul (Complex.continuous_conj.comp hcw1))
  have hibp : ∫ s in (0 : ℝ)..γ.ell,
      ((deriv (deriv v) s - ((((l : ℝ) * (γ.kappa s * γ.q s) +
        (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) *
        starRingEnd ℂ (w s) + Dv s * starRingEnd ℂ (deriv w s)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod_d s)
      (hcont_int.intervalIntegrable 0 γ.ell)]
    have hper_prod : Function.Periodic (fun t ↦ Dv t * starRingEnd ℂ (w t)) γ.ell := fun s ↦ by
      have hdv_p := periodic_deriv_sub_alpha m l hv1 hvper s
      dsimp only at hdv_p; dsimp only [Dv, α]; rw [hdv_p, hwper s]
    have hp0 := hper_prod 0; dsimp only at hp0; rw [← zero_add γ.ell, hp0, sub_self]
  have hpoint : ∀ s, (γ.kappa s : ℂ) * modeSchrodinger γ m l v s * starRingEnd ℂ (w s) =
      (1 / 2 : ℂ) * (Dv s * starRingEnd ℂ (deriv w s - (α s : ℂ) * w s) -
      ((deriv (deriv v) s - ((((l : ℝ) * (γ.kappa s * γ.q s) +
        (m : ℝ) * (-γ.kappa s * γ.p s)) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) *
        starRingEnd ℂ (w s) + Dv s * starRingEnd ℂ (deriv w s))) := fun s ↦ by
    have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)
    change (γ.kappa s : ℂ) * ((2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv v) s +
      (((((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        γ.kappa s * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s)) : ℝ) : ℂ) * v s)) *
      starRingEnd ℂ (w s) = _
    dsimp only [Dv, α]; simp only [map_sub, map_mul, Complex.conj_ofReal]
    field_simp [hk_ne]; push_cast; ring
  simp_rw [hpoint]
  have h1 : IntervalIntegrable (fun s ↦ Dv s * starRingEnd ℂ (deriv w s - (α s : ℂ) * w s))
      volume 0 γ.ell := by
    have hcv1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
    have hcw1 : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
    have hcα : Continuous α := (continuous_const.mul γ.p_continuous).add
      (continuous_const.mul γ.q_continuous)
    exact ((hcv1.sub ((Complex.continuous_ofReal.comp hcα).mul hv.continuous)).mul
      (Complex.continuous_conj.comp (hcw1.sub ((Complex.continuous_ofReal.comp hcα).mul
        hw.continuous)))).intervalIntegrable 0 γ.ell
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1
    (hcont_int.intervalIntegrable 0 γ.ell), hibp, sub_zero]

/-- Elliptic bootstrap: every eigenfunction of `modeSchrodingerOp γ m l` is represented by a
`C^∞` `γ.ell`-periodic function `w : SmoothPeriodic1D γ` satisfying `B_{m,l} w = λ w`. -/
theorem eq_toLp_smoothPeriodic1D_of_modeSchrodingerOp_apply_eq_smul
    (γ : GeneratingCurve) (m l : ℤ) (lam : ℝ) {f : L2CircleKappa γ}
    (hf : f ∈ (modeSchrodingerOp γ m l).domain)
    (heig : modeSchrodingerOp γ m l ⟨f, hf⟩ = (lam : ℂ) • f) :
    ∃ w : SmoothPeriodic1D γ, w.toLp = f ∧ w.modeSchrodinger γ m l = (lam : ℂ) • w := by
  have hf_adj : f ∈ (modeSchrodingerMinOp γ m l)†.domain := by
    change f ∈ (modeSchrodingerMinOp γ m l).closure.domain at hf
    rw [modeSchrodingerMinOp_closure_eq_adjoint] at hf; exact hf
  have hadj_val : (modeSchrodingerMinOp γ m l)† ⟨f, hf_adj⟩ = (lam : ℂ) • f := by
    have hle : (modeSchrodingerMinOp γ m l).closure ≤ (modeSchrodingerMinOp γ m l)† := by
      rw [modeSchrodingerMinOp_closure_eq_adjoint]
    change (modeSchrodingerMinOp γ m l).closure ⟨f, hf⟩ = (lam : ℂ) • f at heig
    rw [← hle.2 (x := ⟨f, hf⟩) (y := ⟨f, hf_adj⟩) rfl, heig]
  have heq_f : ∀ k : ℕ, ∃ u : CircleSobolev ((2 * k : ℕ) : ℝ) ℂ,
      CircleSobolev.inclusion (Nat.cast_nonneg (2 * k)) u = toSobolev0 γ f := by
    intro k
    induction k with
    | zero =>
      refine ⟨sobolevCast (by norm_num) (toSobolev0 γ f), CircleSobolev.ext (funext fun n ↦ ?_)⟩
      rw [CircleSobolev.coeff_inclusion, coeff_sobolevCast]
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      let h : CircleSobolev ((2 * k : ℕ) : ℝ) ℂ :=
        2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) ((lam : ℂ) • u) -
          CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l)) u
      have hinc_eq : CircleSobolev.inclusion (Nat.cast_nonneg (2 * k)) h =
          2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
              (toSobolev0 γ ((lam : ℂ) • f)) -
            CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
              (toSobolev0 γ f) := by
        have hk_sum := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
          (T := γ.ell) (kappaLiftC_contDiff γ)
        have hv_sum := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
          (T := γ.ell) (potentialMLLiftC_contDiff γ m l)
        simp only [h, map_sub, map_nsmul, map_smul,
          CircleSobolev.inclusion_mulFourierSeries (Nat.cast_nonneg _) (hk_sum _) (hk_sum _),
          CircleSobolev.inclusion_mulFourierSeries (Nat.cast_nonneg _) (hv_sum _) (hv_sum _), hu]
      obtain ⟨c, hc_inc, _⟩ := sobolev_elliptic_step (γ := γ) u h fun n ↦ by
        have h1 := adjoint_modeSchrodingerMinOp_coeff_eq γ m l ⟨f, hf_adj⟩ n
        rw [hadj_val] at h1
        have huc : u.coeff n = (toSobolev0 γ f).coeff n := by
          rw [← CircleSobolev.coeff_inclusion (Nat.cast_nonneg _) u, hu]
        have hhc : h.coeff n = (2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
              (toSobolev0 γ ((lam : ℂ) • f)) -
            CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
              (toSobolev0 γ f)).coeff n := by
          rw [← CircleSobolev.coeff_inclusion (Nat.cast_nonneg _) h, hinc_eq]
        rw [huc, hhc]
        exact h1
      have h2 : ((2 * k : ℕ) : ℝ) + 2 = ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; ring
      refine ⟨sobolevCast h2 c, (CircleSobolev.ext (funext fun n ↦ ?_)).trans hu⟩
      have hci := congrArg (fun x : CircleSobolev ((2 * k : ℕ) : ℝ) ℂ ↦ x.coeff n) hc_inc
      rw [CircleSobolev.coeff_inclusion] at hci
      rw [CircleSobolev.coeff_inclusion, coeff_sobolevCast, hci, CircleSobolev.coeff_inclusion]
  obtain ⟨u₁, hu₁⟩ := heq_f 1
  let wFun : ℝ → ℂ := fun x ↦
    CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < ((2 * 1 : ℕ) : ℝ)) u₁ x
  have hw_contDiff : ContDiff ℝ ∞ wFun := by
    rw [contDiff_infty]
    intro k
    obtain ⟨uk, huk⟩ := heq_f (k + 1)
    have hueq : u₁ = CircleSobolev.inclusion (by push_cast; linarith) uk := by
      refine CircleSobolev.inclusion_injective (Nat.cast_nonneg (2 * 1)) ?_
      simpa only [CircleSobolev.inclusion_inclusion] using hu₁.trans huk.symm
    have hfun_eq : wFun = fun x : ℝ ↦ CircleSobolev.toContinuousMap γ.ell
        (by push_cast; linarith) uk x := by
      ext x; dsimp only [wFun]; rw [hueq, CircleSobolev.toContinuousMap_inclusion]
    rw [hfun_eq]
    exact contDiff_toContinuousMap_of_sobolev γ k ((2 * (k + 1) : ℕ) : ℝ) (by
      push_cast; linarith) uk
  have hw_per : Function.Periodic wFun γ.ell := fun x ↦ by
    dsimp only [wFun]; rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let w : SmoothPeriodic1D γ := ⟨wFun, hw_contDiff, hw_per⟩
  have hw_toLp : w.toLp = f := by
    have h0 : toSobolev0 γ w.toLp = toSobolev0 γ f := by
      apply (CircleSobolev.toLpₗᵢ γ.ell).injective
      have h1 : CircleSobolev.toLpₗᵢ γ.ell (toSobolev0 γ w.toLp) =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
            (CircleSobolev.toContinuousMap γ.ell (by norm_num) u₁) := by
        refine Lp.ext ?_
        have ha1 := coe_toLp_toSobolev0 γ w.toLp
        have ha2 := w.coeFn_toLp
        rw [ae_kappaMeasure_eq_circleLen, ae_circleLenMeasure_eq_haar] at ha2
        have ha3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
          (CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < ((2 * 1 : ℕ) : ℝ)) u₁)
        filter_upwards [ha1, ha2, ha3] with s hs1 hs2 hs3
        rw [hs1, hs2, hs3]
        induction s using QuotientAddGroup.induction_on with | H x => rfl
      rw [h1, ← CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap, hu₁]
    exact (toSobolev0 γ).injective h0
  refine ⟨w, hw_toLp, ?_⟩
  let Bw := w.modeSchrodinger γ m l
  have hinner_eq : ∀ v : SmoothPeriodic1D γ, ⟪v.toLp, Bw.toLp - (lam : ℂ) • w.toLp⟫_ℂ = 0 := by
    intro v
    have hdom : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
    have hadj := LinearPMap.adjoint_isFormalAdjoint (dense_smoothPeriodic1DSubmodule γ)
      ⟨f, hf_adj⟩ ⟨v.toLp, hdom⟩
    rw [modeSchrodingerMinOp_apply_toLp, hadj_val] at hadj
    have hadj' : ⟪(lam : ℂ) • w.toLp, v.toLp⟫_ℂ =
        ⟪w.toLp, (v.modeSchrodinger γ m l).toLp⟫_ℂ := by simpa only [hw_toLp] using hadj
    have hL : ⟪v.toLp, Bw.toLp⟫_ℂ = ⟪(v.modeSchrodinger γ m l).toLp, w.toLp⟫_ℂ :=
      (inner_modeSchrodinger_symm γ m l v w).symm
    have hadj'' : ⟪v.toLp, (lam : ℂ) • w.toLp⟫_ℂ = ⟪(v.modeSchrodinger γ m l).toLp, w.toLp⟫_ℂ := by
      rw [← inner_conj_symm, hadj', inner_conj_symm]
    rw [inner_sub_right, hL, hadj'', sub_self]
  have hBw_Lp : Bw.toLp = ((lam : ℂ) • w).toLp := by
    rw [SmoothPeriodic1D.toLp_smul]
    let y : L2CircleKappa γ := Bw.toLp - (lam : ℂ) • w.toLp
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp
      (dense_smoothPeriodic1DSubmodule γ y)
    have hlim : Tendsto (fun n ↦ ⟪seq n, y⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
      (continuous_id.inner continuous_const).tendsto y |>.comp hseq_tend
    have hzero_seq : (fun n ↦ ⟪seq n, y⟫_ℂ) = fun _ ↦ 0 := funext fun n ↦ by
      rcases hseq_mem n with ⟨v, hveq⟩
      rw [← hveq]
      exact hinner_eq v
    rw [hzero_seq] at hlim
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds))
  exact SmoothPeriodic1D.toLp_injective hBw_Lp

/-- Explicit ground-state function `s ↦ exp(l η(s) + m ξ(s))` in the kernel of `B_{m,l}`. -/
@[expose]
def expW (γ : GeneratingCurve) (m l : ℤ) : SmoothPeriodic1D γ where
  toFun s := (Real.exp ((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s) : ℂ)
  contDiff := Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul γ.eta_contDiff).add
    (contDiff_const.mul γ.xi_contDiff)).exp)
  periodic s := by simp only [γ.eta_periodic s, γ.xi_periodic s]

@[simp] theorem expW_apply (γ : GeneratingCurve) (m l : ℤ) (s : ℝ) :
    (expW γ m l).toFun s = (Real.exp ((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s) : ℂ) := rfl

lemma expW_toLp_ne_zero (γ : GeneratingCurve) (m l : ℤ) : (expW γ m l).toLp ≠ 0 := by
  intro h0
  have h0' : (expW γ m l).toLp = (0 : SmoothPeriodic1D γ).toLp := by
    rw [h0]; exact (SmoothPeriodic1D.toLpLinearMap γ).map_zero.symm
  have hweq := SmoothPeriodic1D.toLp_injective h0'
  have hpt := congrFun (congrArg SmoothPeriodic1D.toFun hweq) 0
  change (Real.exp ((l : ℝ) * γ.eta 0 + (m : ℝ) * γ.xi 0) : ℂ) = 0 at hpt
  exact (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hpt

theorem modeSchrodingerOp_expW (γ : GeneratingCurve) (m l : ℤ) :
    ∃ hmem : (expW γ m l).toLp ∈ (modeSchrodingerOp γ m l).domain,
      modeSchrodingerOp γ m l ⟨(expW γ m l).toLp, hmem⟩ = 0 := by
  have hw_dom : (expW γ m l).toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨expW γ m l, rfl⟩
  have hmem : (expW γ m l).toLp ∈ (modeSchrodingerOp γ m l).domain :=
    (modeSchrodingerMinOp γ m l).le_closure.1 hw_dom
  refine ⟨hmem, ?_⟩
  change (modeSchrodingerMinOp γ m l).closure ⟨(expW γ m l).toLp, hmem⟩ = 0
  rw [← (modeSchrodingerMinOp γ m l).le_closure.2 (x := ⟨(expW γ m l).toLp, hw_dom⟩)
    (y := ⟨(expW γ m l).toLp, hmem⟩) rfl, modeSchrodingerMinOp_apply_toLp]
  have hzero : (expW γ m l).modeSchrodinger γ m l = 0 := by
    have hkl : ∀ s x y, kohnLaplacian γ (fourierModeFun m l (expW γ m l).toFun) s x y = 0 :=
      (kohnLaplacian_fourierMode_eq_zero_iff γ m l (expW γ m l)).mpr ⟨1, fun s ↦ by
        simp [expW_apply]⟩
    ext s
    have hpt := hkl s 0 0
    rw [kohnLaplacian_fourierMode γ m l _ ((expW γ m l).contDiff.of_le (by simp)) s 0 0] at hpt
    exact (mul_eq_zero.mp hpt).resolve_right (Complex.exp_ne_zero _)
  rw [hzero]
  exact (SmoothPeriodic1D.toLpLinearMap γ).map_zero

theorem eq_smul_expW_of_modeSchrodingerOp_eq_zero (γ : GeneratingCurve) (m l : ℤ)
    {f : L2CircleKappa γ} (hf : f ∈ (modeSchrodingerOp γ m l).domain)
    (h0 : modeSchrodingerOp γ m l ⟨f, hf⟩ = 0) :
    ∃ C : ℂ, f = C • (expW γ m l).toLp := by
  obtain ⟨w, rfl, hw⟩ := eq_toLp_smoothPeriodic1D_of_modeSchrodingerOp_apply_eq_smul γ m l 0 hf
    (by simpa using h0)
  rw [Complex.ofReal_zero, zero_smul] at hw
  have hkl : ∀ s x y, kohnLaplacian γ (fourierModeFun m l w.toFun) s x y = 0 := fun s x y ↦ by
    rw [kohnLaplacian_fourierMode γ m l w.toFun (w.contDiff.of_le (by simp)) s x y]
    have hws : modeSchrodinger γ m l w.toFun s = 0 :=
      congrFun (congrArg SmoothPeriodic1D.toFun hw) s
    rw [hws, zero_mul]
  obtain ⟨C, hC⟩ := (kohnLaplacian_fourierMode_eq_zero_iff γ m l w).mp hkl
  have hweq : w = C • expW γ m l := by
    ext s; rw [SmoothPeriodic1D.toFun_smul]; dsimp only; rw [expW_apply]; exact hC s
  exact ⟨C, by rw [hweq, SmoothPeriodic1D.toLp_smul]⟩

/-! ### Part 2: Orthonormal eigenbasis and discrete monotone spectrum of `B_{m,l}` -/

private structure ModeSchrodingerSpecRaw (γ : GeneratingCurve) (m l : ℤ) where
  idx : Type
  b : HilbertBasis idx ℂ (L2CircleKappa γ)
  lam : idx → ℝ
  eig : ∀ k, ∃ hk : b k ∈ (modeSchrodingerOp γ m l).domain,
    modeSchrodingerOp γ m l ⟨b k, hk⟩ = (lam k : ℂ) • b k
  infIdx : Infinite idx
  nonneg : ∀ k, 0 ≤ lam k
  finiteSublevel : ∀ a : ℝ, {k : idx | lam k ≤ a}.Finite

private lemma linearIndependent_fourierMode1D_toLp (γ : GeneratingCurve) :
    LinearIndependent ℂ (fun n : ℤ ↦ (fourierMode1D γ n).toLp) := by
  rw [linearIndependent_iff']
  intro s g hg n hn
  have hsob := congrArg (toSobolev0 γ) hg
  rw [map_sum, map_zero] at hsob
  have hcoeff := congrArg (fun x : CircleSobolev 0 ℂ ↦ x.coeff n) hsob
  simp only [CircleSobolev.coeff_sum, Finset.sum_apply, map_smul, CircleSobolev.coeff_smul,
    toSobolev0_toLp_fourierMode1D, CircleSobolev.coeff_single, CircleSobolev.coeff_zero,
    Pi.zero_apply] at hcoeff
  rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [Pi.single_eq_of_ne (Ne.symm hbn)])
    (fun hns ↦ absurd hn hns), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hcoeff
  exact hcoeff

private lemma finite_sublevel_of_hilbertBasis {γ : GeneratingCurve} {m l : ℤ} {idx : Type}
    (b : HilbertBasis idx ℂ (L2CircleKappa γ)) (lam : idx → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ (modeSchrodingerOp γ m l).domain,
      modeSchrodingerOp γ m l ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hnonneg : ∀ k, 0 ≤ lam k) (a : ℝ) : {k : idx | lam k ≤ a}.Finite := by
  by_contra hinf
  have : Infinite {k : idx | lam k ≤ a} := Set.infinite_coe_iff.mpr hinf
  let f : ℕ ↪ {k : idx | lam k ≤ a} := Infinite.natEmbedding _
  have hcomp := (hasCompactResolvent_modeSchrodingerOp γ m l).isCompactOperator_resolvent
    (isSelfAdjoint_modeSchrodingerOp γ m l).I_mem_resolventSet
  let R := (modeSchrodingerOp γ m l).resolvent Complex.I
  have hseqC : IsSeqCompact (closure (R '' Metric.closedBall (0 : L2CircleKappa γ) 1)) :=
    (hcomp.isCompact_closure_image_closedBall 1).isSeqCompact
  have hmem : ∀ n : ℕ, R (b (f n)) ∈ closure (R '' Metric.closedBall (0 : L2CircleKappa γ) 1) :=
    fun n ↦ subset_closure ⟨b (f n), by simp [b.orthonormal.1 (f n)], rfl⟩
  obtain ⟨y, -, φ, hφ_strict, hφ_lim⟩ := hseqC hmem
  have hR_eig : ∀ k : idx, R (b k) = (Complex.I - (lam k : ℂ))⁻¹ • b k := fun k ↦ by
    obtain ⟨hk, heq⟩ := heig k
    have hinv := (LinearPMap.isResolventAt_resolvent
      (isSelfAdjoint_modeSchrodingerOp γ m l).I_mem_resolventSet).apply_smul_sub ⟨b k, hk⟩
    change R (Complex.I • b k - modeSchrodingerOp γ m l ⟨b k, hk⟩) = b k at hinv
    rw [heq, ← sub_smul, ContinuousLinearMap.map_smul] at hinv
    have hne : (Complex.I - (lam k : ℂ)) ≠ 0 := by
      intro hz; have him := congrArg Complex.im hz; simp at him
    calc R (b k) = ((Complex.I - (lam k : ℂ))⁻¹ * (Complex.I - (lam k : ℂ))) • R (b k) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (Complex.I - (lam k : ℂ))⁻¹ • b k := by rw [← smul_smul, hinv]
  have hbound : ∀ k ∈ {k : idx | lam k ≤ a},
      (1 + (max a 0) ^ 2)⁻¹ ≤ ‖(Complex.I - (lam k : ℂ))⁻¹‖ ^ 2 := fun k hk ↦ by
    have hsq : ‖Complex.I - (lam k : ℂ)‖ ^ 2 = 1 + (lam k) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring
    rw [norm_inv, inv_pow, hsq]
    refine inv_anti₀ (by positivity) ?_
    have hle : (lam k) ^ 2 ≤ (max a 0) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (hnonneg k), abs_of_nonneg (le_max_right a 0)]
        exact le_max_of_le_left hk)
    linarith
  have hcauchy : CauchySeq ((fun n ↦ R (b (f n))) ∘ φ) := hφ_lim.cauchySeq
  have hpos : (0 : ℝ) < Real.sqrt (2 / (1 + (max a 0) ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy _ hpos
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne_idx : (f (φ N) : idx) ≠ (f (φ (N + 1)) : idx) := by
    intro heq
    exact (Nat.lt_succ_self N).ne (hφ_strict.injective (f.injective (Subtype.ext heq)))
  have horth : ⟪R (b (f (φ N))), R (b (f (φ (N + 1))))⟫_ℂ = 0 := by
    rw [hR_eig, hR_eig, inner_smul_left, inner_smul_right,
      b.orthonormal.2 hne_idx, mul_zero, mul_zero]
  have hnorm_sq : ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 =
      ‖R (b (f (φ N)))‖ ^ 2 + ‖R (b (f (φ (N + 1))))‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth]
    simp [sq]
  have hge : 2 / (1 + (max a 0) ^ 2) ≤ ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 := by
    rw [hnorm_sq, hR_eig, hR_eig, norm_smul, norm_smul, b.orthonormal.1 _, b.orthonormal.1 _,
      mul_one, mul_one]
    calc 2 / (1 + (max a 0) ^ 2)
      _ = (1 + (max a 0) ^ 2)⁻¹ + (1 + (max a 0) ^ 2)⁻¹ := by ring
      _ ≤ _ := add_le_add (hbound _ (f (φ N)).2) (hbound _ (f (φ (N + 1))).2)
  have hlt : ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 < 2 / (1 + (max a 0) ^ 2) := by
    rw [dist_eq_norm] at hdist
    have hsq : ‖R (b (f (φ N))) - R (b (f (φ (N + 1))))‖ ^ 2 <
        (Real.sqrt (2 / (1 + (max a 0) ^ 2))) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hpos]; exact hdist)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  linarith

private def buildRawSpec (γ : GeneratingCurve) (m l : ℤ) :
    ModeSchrodingerSpecRaw γ m l :=
  let h := (isSelfAdjoint_modeSchrodingerOp
    γ m l).exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    (hasCompactResolvent_modeSchrodingerOp γ m l)
  let idx := h.choose
  let b := h.choose_spec.choose
  let lam := h.choose_spec.choose_spec.choose
  let heig : ∀ k, ∃ hk : b k ∈ (modeSchrodingerOp γ m l).domain,
      modeSchrodingerOp γ m l ⟨b k, hk⟩ = (lam k : ℂ) • b k :=
    h.choose_spec.choose_spec.choose_spec
  have hinf : Infinite idx := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite idx := hfin
    have : Fintype idx := Fintype.ofFinite idx
    let ob : OrthonormalBasis idx ℂ (L2CircleKappa γ) := b.toOrthonormalBasis
    have : FiniteDimensional ℂ (L2CircleKappa γ) :=
      ob.repr.symm.toLinearEquiv.finiteDimensional
    let N := Module.finrank ℂ (L2CircleKappa γ) + 1
    have hlin : LinearIndependent ℂ (fun i : Fin N ↦ (fourierMode1D γ (i : ℤ)).toLp) :=
      (linearIndependent_fourierMode1D_toLp γ).comp _ (fun _ _ h ↦ Fin.ext (by omega))
    have hle := hlin.fintype_card_le_finrank
    simp [N] at hle
  have hnonneg : ∀ k, 0 ≤ lam k := fun k ↦ by
    obtain ⟨hk, heq⟩ := heig k
    have h0 := (modeSchrodingerOp_isNonnegative γ m l) ⟨b k, hk⟩
    change 0 * ‖b k‖ ^ 2 ≤ RCLike.re ⟪b k, modeSchrodingerOp γ m l ⟨b k, hk⟩⟫_ℂ at h0
    rw [zero_mul, heq, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h0
    simpa using h0
  ⟨idx, b, lam, heig, hinf, hnonneg, finite_sublevel_of_hilbertBasis b lam heig hnonneg⟩

private def modeSchrodingerEnum (γ : GeneratingCurve) (m l : ℤ) :
    ℕ ≃ (buildRawSpec γ m l).idx :=
  let raw := buildRawSpec γ m l
  have : Infinite raw.idx := raw.infIdx
  (TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le raw.lam raw.finiteSublevel).choose

private lemma modeSchrodingerEnum_monotone (γ : GeneratingCurve) (m l : ℤ) :
    Monotone ((buildRawSpec γ m l).lam ∘ modeSchrodingerEnum γ m l) :=
  let raw := buildRawSpec γ m l
  have : Infinite raw.idx := raw.infIdx
  (TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le raw.lam raw.finiteSublevel).choose_spec

/-- Monotone eigenvalue sequence `0 = λ_0(B_{m,l}) < λ_1(B_{m,l}) ≤ ⋯ → +∞` of `B_{m,l}`. -/
def modeSchrodingerEigval (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) : ℝ :=
  (buildRawSpec γ m l).lam (modeSchrodingerEnum γ m l n)

/-- Orthonormal Hilbert basis of `L2CircleKappa γ` consisting of eigenfunctions of `B_{m,l}`. -/
def modeSchrodingerHilbertBasis (γ : GeneratingCurve) (m l : ℤ) :
    HilbertBasis ℕ ℂ (L2CircleKappa γ) :=
  HilbertBasis.mk
    ((buildRawSpec γ m l).b.orthonormal.comp (modeSchrodingerEnum γ m l)
      (modeSchrodingerEnum γ m l).injective)
    (by
      rw [show Set.range ((buildRawSpec γ m l).b ∘ modeSchrodingerEnum γ m l) =
          Set.range (buildRawSpec γ m l).b from
        (modeSchrodingerEnum γ m l).surjective.range_comp _]
      exact (buildRawSpec γ m l).b.dense_span.ge)

private lemma modeSchrodingerHilbertBasis_eq_raw (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodingerHilbertBasis γ m l n =
      (buildRawSpec γ m l).b (modeSchrodingerEnum γ m l n) := by
  dsimp only [modeSchrodingerHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk _ _) n

theorem modeSchrodingerHilbertBasis_mem_domain (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodingerHilbertBasis γ m l n ∈ (modeSchrodingerOp γ m l).domain := by
  rw [modeSchrodingerHilbertBasis_eq_raw]
  exact ((buildRawSpec γ m l).eig (modeSchrodingerEnum γ m l n)).choose

theorem modeSchrodingerOp_hilbertBasis (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodingerOp γ m l
      ⟨modeSchrodingerHilbertBasis γ m l n, modeSchrodingerHilbertBasis_mem_domain γ m l n⟩ =
      (modeSchrodingerEigval γ m l n : ℂ) • modeSchrodingerHilbertBasis γ m l n := by
  have heq : (⟨modeSchrodingerHilbertBasis γ m l n,
      modeSchrodingerHilbertBasis_mem_domain γ m l n⟩ : (modeSchrodingerOp γ m l).domain) =
      ⟨(buildRawSpec γ m l).b (modeSchrodingerEnum γ m l n),
        ((buildRawSpec γ m l).eig (modeSchrodingerEnum γ m l n)).choose⟩ :=
    Subtype.ext (modeSchrodingerHilbertBasis_eq_raw γ m l n)
  rw [heq, ((buildRawSpec γ m l).eig (modeSchrodingerEnum γ m l n)).choose_spec,
    modeSchrodingerHilbertBasis_eq_raw]
  rfl

private lemma modeSchrodingerEigfun_exists (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    ∃ w : SmoothPeriodic1D γ, w.toLp = modeSchrodingerHilbertBasis γ m l n ∧
      w.modeSchrodinger γ m l = (modeSchrodingerEigval γ m l n : ℂ) • w :=
  eq_toLp_smoothPeriodic1D_of_modeSchrodingerOp_apply_eq_smul γ m l (modeSchrodingerEigval γ m l n)
    (modeSchrodingerHilbertBasis_mem_domain γ m l n) (modeSchrodingerOp_hilbertBasis γ m l n)

/-- Smooth `C^∞` `γ.ell`-periodic eigenfunction representing the `n`-th basis eigenvector of
`B_{m,l}`. -/
def modeSchrodingerEigfun (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) : SmoothPeriodic1D γ :=
  (modeSchrodingerEigfun_exists γ m l n).choose

theorem modeSchrodingerEigfun_toLp (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    (modeSchrodingerEigfun γ m l n).toLp = modeSchrodingerHilbertBasis γ m l n :=
  (modeSchrodingerEigfun_exists γ m l n).choose_spec.1

theorem modeSchrodingerEigfun_modeSchrodinger_smul (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    (modeSchrodingerEigfun γ m l n).modeSchrodinger γ m l =
      (modeSchrodingerEigval γ m l n : ℂ) • modeSchrodingerEigfun γ m l n :=
  (modeSchrodingerEigfun_exists γ m l n).choose_spec.2

theorem modeSchrodingerEigfun_modeSchrodinger (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodinger γ m l (modeSchrodingerEigfun γ m l n).toFun =
      fun s ↦ (modeSchrodingerEigval γ m l n : ℂ) * (modeSchrodingerEigfun γ m l n).toFun s :=
  congrArg SmoothPeriodic1D.toFun (modeSchrodingerEigfun_modeSchrodinger_smul γ m l n)

theorem modeSchrodingerEigfun_mem_domain (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    (modeSchrodingerEigfun γ m l n).toLp ∈ (modeSchrodingerOp γ m l).domain := by
  rw [modeSchrodingerEigfun_toLp]; exact modeSchrodingerHilbertBasis_mem_domain γ m l n

theorem modeSchrodingerOp_eigfun (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodingerOp γ m l
      ⟨(modeSchrodingerEigfun γ m l n).toLp, modeSchrodingerEigfun_mem_domain γ m l n⟩ =
      (modeSchrodingerEigval γ m l n : ℂ) • (modeSchrodingerEigfun γ m l n).toLp := by
  have heq := modeSchrodingerOp_hilbertBasis γ m l n
  have h1 : (⟨(modeSchrodingerEigfun γ m l n).toLp,
      modeSchrodingerEigfun_mem_domain γ m l n⟩ : (modeSchrodingerOp γ m l).domain) =
      ⟨modeSchrodingerHilbertBasis γ m l n, modeSchrodingerHilbertBasis_mem_domain γ m l n⟩ :=
    Subtype.ext (modeSchrodingerEigfun_toLp γ m l n)
  rw [h1, heq, modeSchrodingerEigfun_toLp]

theorem modeSchrodingerEigfun_ne_zero (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    modeSchrodingerEigfun γ m l n ≠ 0 := by
  intro hz
  have h0 := congrArg (SmoothPeriodic1D.toLpLinearMap γ) hz
  rw [map_zero] at h0
  change (modeSchrodingerEigfun γ m l n).toLp = 0 at h0
  rw [modeSchrodingerEigfun_toLp] at h0
  have hnorm := (modeSchrodingerHilbertBasis γ m l).orthonormal.1 n
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

theorem modeSchrodingerEigfun_exists_ne_zero (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    ∃ s : ℝ, (modeSchrodingerEigfun γ m l n).toFun s ≠ 0 := by
  by_contra hall; push Not at hall
  exact modeSchrodingerEigfun_ne_zero γ m l n (SmoothPeriodic1D.ext (funext hall))

theorem modeSchrodingerEigval_nonneg (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    0 ≤ modeSchrodingerEigval γ m l n :=
  (buildRawSpec γ m l).nonneg (modeSchrodingerEnum γ m l n)

theorem modeSchrodingerEigval_monotone (γ : GeneratingCurve) (m l : ℤ) :
    Monotone (modeSchrodingerEigval γ m l) :=
  modeSchrodingerEnum_monotone γ m l

theorem modeSchrodingerEigval_tendsto (γ : GeneratingCurve) (m l : ℤ) :
    Tendsto (modeSchrodingerEigval γ m l) atTop atTop :=
  TauCeti.tendsto_comp_atTop_of_finite_setOf_le (buildRawSpec γ m l).finiteSublevel
    (modeSchrodingerEnum γ m l).injective

theorem modeSchrodingerEigval_zero (γ : GeneratingCurve) (m l : ℤ) :
    modeSchrodingerEigval γ m l 0 = 0 := by
  let b := modeSchrodingerHilbertBasis γ m l
  let f := (expW γ m l).toLp
  have hf_ne : f ≠ 0 := expW_toLp_ne_zero γ m l
  obtain ⟨hf_dom, hf_ker⟩ := modeSchrodingerOp_expW γ m l
  have hne : ∃ n₀ : ℕ, ⟪b n₀, f⟫_ℂ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := b.hasSum_repr f
    have hzero : (fun n : ℕ ↦ b.repr f n • b n) = fun _ ↦ 0 := funext fun n ↦ by
      rw [b.repr_apply_apply, hall n, zero_smul]
    rw [hzero] at hsum
    exact hf_ne (hasSum_zero.unique hsum).symm
  obtain ⟨n₀, hn₀⟩ := hne
  have hker_inner : (modeSchrodingerEigval γ m l n₀ : ℂ) * ⟪b n₀, f⟫_ℂ = 0 := by
    have hsa := isSelfAdjoint_modeSchrodingerOp γ m l
    have hsym := hsa.isFormalAdjoint ⟨b n₀, modeSchrodingerHilbertBasis_mem_domain γ m l n₀⟩
      ⟨f, hf_dom⟩
    rw [modeSchrodingerOp_hilbertBasis, hf_ker, inner_zero_right, inner_smul_left,
      Complex.conj_ofReal] at hsym
    exact hsym
  have hval : modeSchrodingerEigval γ m l n₀ = 0 := by
    rcases mul_eq_zero.mp hker_inner with h0 | h0
    · exact Complex.ofReal_eq_zero.mp h0
    · exact (hn₀ h0).elim
  exact le_antisymm ((modeSchrodingerEigval_monotone γ m l (Nat.zero_le n₀)).trans_eq hval)
    (modeSchrodingerEigval_nonneg γ m l 0)

theorem modeSchrodingerEigfun_zero_eq_smul_expW (γ : GeneratingCurve) (m l : ℤ) :
    ∃ C : ℂ, C ≠ 0 ∧ (modeSchrodingerEigfun γ m l 0).toLp = C • (expW γ m l).toLp := by
  have heig := modeSchrodingerOp_hilbertBasis γ m l 0
  rw [modeSchrodingerEigval_zero, Complex.ofReal_zero, zero_smul] at heig
  obtain ⟨C, hC⟩ := eq_smul_expW_of_modeSchrodingerOp_eq_zero γ m l
    (modeSchrodingerHilbertBasis_mem_domain γ m l 0) heig
  refine ⟨C, ?_, ?_⟩
  · intro hC0
    rw [hC0, zero_smul] at hC
    have hnorm := (modeSchrodingerHilbertBasis γ m l).orthonormal.1 0
    rw [hC, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · rw [modeSchrodingerEigfun_toLp]; exact hC

theorem modeSchrodingerEigval_pos (γ : GeneratingCurve) (m l : ℤ) (n : ℕ) :
    0 < modeSchrodingerEigval γ m l (n + 1) := by
  refine lt_of_lt_of_le ?_ (modeSchrodingerEigval_monotone γ m l (Nat.succ_le_succ (Nat.zero_le n)))
  refine lt_of_le_of_ne (modeSchrodingerEigval_nonneg γ m l 1) (Ne.symm ?_)
  intro h1
  have heig1 := modeSchrodingerOp_hilbertBasis γ m l 1
  rw [h1, Complex.ofReal_zero, zero_smul] at heig1
  obtain ⟨C₁, hC₁⟩ := eq_smul_expW_of_modeSchrodingerOp_eq_zero γ m l
    (modeSchrodingerHilbertBasis_mem_domain γ m l 1) heig1
  obtain ⟨C₀, hC₀_ne, hC₀⟩ := modeSchrodingerEigfun_zero_eq_smul_expW γ m l
  rw [modeSchrodingerEigfun_toLp] at hC₀
  have horth := (modeSchrodingerHilbertBasis γ m l).orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
  dsimp only at horth
  rw [hC₀, hC₁, inner_smul_left, inner_smul_right] at horth
  have hexp_ne : ⟪(expW γ m l).toLp, (expW γ m l).toLp⟫_ℂ ≠ 0 :=
    inner_self_ne_zero.mpr (expW_toLp_ne_zero γ m l)
  rcases mul_eq_zero.mp horth with hC0 | hrest
  · exact hC₀_ne ((map_eq_zero (starRingEnd ℂ)).mp hC0)
  · rcases mul_eq_zero.mp hrest with hC1 | hexp0
    · rw [hC1, zero_smul] at hC₁
      have hnorm1 := (modeSchrodingerHilbertBasis γ m l).orthonormal.1 1
      rw [hC₁, norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    · exact hexp_ne hexp0

private lemma modeSchrodinger_hasSum_norm_and_op (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain)
    (horth : ⟪(expW γ m l).toLp, v⟫_ℂ = 0) :
    ⟪modeSchrodingerHilbertBasis γ m l 0, v⟫_ℂ = 0 ∧
      (∀ n : ℕ, ⟪modeSchrodingerHilbertBasis γ m l n, modeSchrodingerOp γ m l ⟨v, hv⟩⟫_ℂ =
        (modeSchrodingerEigval γ m l n : ℂ) * ⟪modeSchrodingerHilbertBasis γ m l n, v⟫_ℂ) ∧
      HasSum (fun n : ℕ ↦ modeSchrodingerEigval γ m l 1 *
        ‖⟪modeSchrodingerHilbertBasis γ m l n, v⟫_ℂ‖ ^ 2)
        (modeSchrodingerEigval γ m l 1 * ‖v‖ ^ 2) ∧
      HasSum (fun n : ℕ ↦ modeSchrodingerEigval γ m l n *
        ‖⟪modeSchrodingerHilbertBasis γ m l n, v⟫_ℂ‖ ^ 2)
        (⟪modeSchrodingerOp γ m l ⟨v, hv⟩, v⟫_ℂ).re := by
  let b := modeSchrodingerHilbertBasis γ m l
  let B := modeSchrodingerOp γ m l
  have hsa := isSelfAdjoint_modeSchrodingerOp γ m l
  have hb0 : ⟪b 0, v⟫_ℂ = 0 := by
    obtain ⟨C, -, hC⟩ := modeSchrodingerEigfun_zero_eq_smul_expW γ m l
    rw [modeSchrodingerEigfun_toLp] at hC
    dsimp only [b]; rw [hC, inner_smul_left, horth, mul_zero]
  have hBv : ∀ n : ℕ, ⟪b n, B ⟨v, hv⟩⟫_ℂ =
      (modeSchrodingerEigval γ m l n : ℂ) * ⟪b n, v⟫_ℂ := fun n ↦ by
    have hsym := hsa.isFormalAdjoint ⟨b n, modeSchrodingerHilbertBasis_mem_domain γ m l n⟩ ⟨v, hv⟩
    dsimp only [b, B] at hsym ⊢
    rw [modeSchrodingerOp_hilbertBasis, inner_smul_left, Complex.conj_ofReal] at hsym
    exact hsym.symm
  have hsum1 : HasSum (fun n : ℕ ↦ modeSchrodingerEigval γ m l 1 * ‖⟪b n, v⟫_ℂ‖ ^ 2)
      (modeSchrodingerEigval γ m l 1 * ‖v‖ ^ 2) := by
    have hvv := (b.hasSum_inner_mul_inner v v).mapL Complex.reCLM
    have hnorm : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hnorm] at hvv
    have heq : (fun n : ℕ ↦ ‖⟪b n, v⟫_ℂ‖ ^ 2) =
        fun n : ℕ ↦ Complex.reCLM (⟪v, b n⟫_ℂ * ⟪b n, v⟫_ℂ) := funext fun n ↦ by
      rw [← inner_conj_symm v (b n), Complex.reCLM_apply, Complex.conj_mul']
      norm_cast
    rw [← heq] at hvv
    exact hvv.mul_left (modeSchrodingerEigval γ m l 1)
  have hsum2 : HasSum (fun n : ℕ ↦ modeSchrodingerEigval γ m l n * ‖⟪b n, v⟫_ℂ‖ ^ 2)
      (⟪B ⟨v, hv⟩, v⟫_ℂ).re := by
    have hvB := (b.hasSum_inner_mul_inner v (B ⟨v, hv⟩)).mapL Complex.reCLM
    have hconj : Complex.reCLM ⟪v, B ⟨v, hv⟩⟫_ℂ = (⟪B ⟨v, hv⟩, v⟫_ℂ).re := by
      rw [Complex.reCLM_apply, ← inner_conj_symm (B ⟨v, hv⟩) v, Complex.conj_re]
    rw [hconj] at hvB
    have heq : (fun n : ℕ ↦ modeSchrodingerEigval γ m l n * ‖⟪b n, v⟫_ℂ‖ ^ 2) =
        fun n : ℕ ↦ Complex.reCLM (⟪v, b n⟫_ℂ * ⟪b n, B ⟨v, hv⟩⟫_ℂ) := funext fun n ↦ by
      rw [hBv n, ← inner_conj_symm v (b n), mul_left_comm, Complex.reCLM_apply,
        Complex.conj_mul']
      norm_cast
    rwa [heq]
  exact ⟨hb0, hBv, hsum1, hsum2⟩

theorem modeSchrodingerEigval_one_le_inner (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain)
    (horth : ⟪(expW γ m l).toLp, v⟫_ℂ = 0) :
    modeSchrodingerEigval γ m l 1 * ‖v‖ ^ 2 ≤
      (⟪modeSchrodingerOp γ m l ⟨v, hv⟩, v⟫_ℂ).re := by
  obtain ⟨hb0, -, hsum1, hsum2⟩ := modeSchrodinger_hasSum_norm_and_op γ m l hv horth
  refine hasSum_le (fun n ↦ ?_) hsum1 hsum2
  rcases n with _ | n
  · simp [hb0]
  · exact mul_le_mul_of_nonneg_right
      (modeSchrodingerEigval_monotone γ m l (Nat.succ_le_succ (Nat.zero_le n))) (sq_nonneg _)

/-- Rayleigh--Ritz equality characterization on `(expW γ m l).toLpᗮ`: if `v` is orthogonal to the
ground state `expW γ m l` and attains `(⟪B_{m,l} v, v⟫).re ≤ λ_1(B_{m,l}) ‖v‖²`, then
`B_{m,l} v = λ_1(B_{m,l}) • v`. -/
theorem eq_smul_of_modeSchrodingerEigval_one_eq_inner (γ : GeneratingCurve) (m l : ℤ)
    {v : L2CircleKappa γ} (hv : v ∈ (modeSchrodingerOp γ m l).domain)
    (horth : ⟪(expW γ m l).toLp, v⟫_ℂ = 0)
    (heq : (⟪modeSchrodingerOp γ m l ⟨v, hv⟩, v⟫_ℂ).re ≤
      modeSchrodingerEigval γ m l 1 * ‖v‖ ^ 2) :
    modeSchrodingerOp γ m l ⟨v, hv⟩ = (modeSchrodingerEigval γ m l 1 : ℂ) • v := by
  obtain ⟨hb0, hBv, hsum1, hsum2⟩ := modeSchrodinger_hasSum_norm_and_op γ m l hv horth
  have hval : (⟪modeSchrodingerOp γ m l ⟨v, hv⟩, v⟫_ℂ).re =
      modeSchrodingerEigval γ m l 1 * ‖v‖ ^ 2 :=
    le_antisymm heq (modeSchrodingerEigval_one_le_inner γ m l hv horth)
  let a : ℕ → ℝ := fun n ↦
    (modeSchrodingerEigval γ m l n - modeSchrodingerEigval γ m l 1) *
      ‖⟪modeSchrodingerHilbertBasis γ m l n, v⟫_ℂ‖ ^ 2
  have hsum_a : HasSum a 0 := by
    simpa only [a, sub_mul, hval, sub_self] using hsum2.sub hsum1
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    rcases n with _ | n
    · simp [a, hb0]
    · exact mul_nonneg (sub_nonneg.mpr
        (modeSchrodingerEigval_monotone γ m l (Nat.succ_le_succ (Nat.zero_le n)))) (sq_nonneg _)
  have ha_zero : ∀ n : ℕ, a n = 0 := fun n ↦ by
    refine le_antisymm ?_ (ha_nonneg n)
    refine hasSum_le (fun k ↦ ?_) (hasSum_pi_single n (a n)) hsum_a
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk, ha_nonneg k]
  let b := modeSchrodingerHilbertBasis γ m l
  let y : L2CircleKappa γ :=
    modeSchrodingerOp γ m l ⟨v, hv⟩ - (modeSchrodingerEigval γ m l 1 : ℂ) • v
  have hy_orth : ∀ n : ℕ, ⟪b n, y⟫_ℂ = 0 := fun n ↦ by
    dsimp only [b, y]
    rw [inner_sub_right, hBv n, inner_smul_right, ← sub_mul]
    rcases n with _ | n
    · rw [hb0, mul_zero]
    · rcases mul_eq_zero.mp (ha_zero (n + 1)) with hlam | hnorm
      · have hlamC : (modeSchrodingerEigval γ m l (n + 1) : ℂ) -
            (modeSchrodingerEigval γ m l 1 : ℂ) = 0 := by
          rw [← Complex.ofReal_sub, hlam, Complex.ofReal_zero]
        rw [hlamC, zero_mul]
      · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), mul_zero]
  have hsum_y := b.hasSum_repr y
  have hzero : (fun n : ℕ ↦ b.repr y n • b n) = fun _ ↦ 0 := funext fun n ↦ by
    rw [b.repr_apply_apply, hy_orth n, zero_smul]
  rw [hzero] at hsum_y
  exact sub_eq_zero.mp (hasSum_zero.unique hsum_y).symm

theorem modeSchrodingerEigval_one_le_smooth (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) (horth : ⟪(expW γ m l).toLp, v.toLp⟫_ℂ = 0) :
    modeSchrodingerEigval γ m l 1 * ‖v.toLp‖ ^ 2 ≤
      (⟪(v.modeSchrodinger γ m l).toLp, v.toLp⟫_ℂ).re := by
  have hv_min : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
  have hv_dom : v.toLp ∈ (modeSchrodingerOp γ m l).domain :=
    (modeSchrodingerMinOp γ m l).le_closure.1 hv_min
  have hval : modeSchrodingerOp γ m l ⟨v.toLp, hv_dom⟩ = (v.modeSchrodinger γ m l).toLp := by
    change (modeSchrodingerMinOp γ m l).closure ⟨v.toLp, hv_dom⟩ = _
    rw [← (modeSchrodingerMinOp γ m l).le_closure.2 (x := ⟨v.toLp, hv_min⟩)
      (y := ⟨v.toLp, hv_dom⟩) rfl, modeSchrodingerMinOp_apply_toLp]
  simpa only [hval] using modeSchrodingerEigval_one_le_inner γ m l hv_dom horth

theorem eq_smul_of_modeSchrodingerEigval_one_eq_smooth (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) (horth : ⟪(expW γ m l).toLp, v.toLp⟫_ℂ = 0)
    (heq : (⟪(v.modeSchrodinger γ m l).toLp, v.toLp⟫_ℂ).re ≤
      modeSchrodingerEigval γ m l 1 * ‖v.toLp‖ ^ 2) :
    v.modeSchrodinger γ m l = (modeSchrodingerEigval γ m l 1 : ℂ) • v := by
  have hv_min : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
  have hv_dom : v.toLp ∈ (modeSchrodingerOp γ m l).domain :=
    (modeSchrodingerMinOp γ m l).le_closure.1 hv_min
  have hval : modeSchrodingerOp γ m l ⟨v.toLp, hv_dom⟩ = (v.modeSchrodinger γ m l).toLp := by
    change (modeSchrodingerMinOp γ m l).closure ⟨v.toLp, hv_dom⟩ = _
    rw [← (modeSchrodingerMinOp γ m l).le_closure.2 (x := ⟨v.toLp, hv_min⟩)
      (y := ⟨v.toLp, hv_dom⟩) rfl, modeSchrodingerMinOp_apply_toLp]
  have hop := eq_smul_of_modeSchrodingerEigval_one_eq_inner γ m l hv_dom horth
    (by simpa only [hval] using heq)
  rw [hval, ← SmoothPeriodic1D.toLp_smul] at hop
  exact SmoothPeriodic1D.toLp_injective hop

theorem modeSchrodingerEigval_one_le_of_eig (γ : GeneratingCurve) (m l : ℤ) {lam : ℝ}
    (hpos : 0 < lam) {f : L2CircleKappa γ} (hf_ne : f ≠ 0)
    (hf : f ∈ (modeSchrodingerOp γ m l).domain)
    (heig : modeSchrodingerOp γ m l ⟨f, hf⟩ = (lam : ℂ) • f) :
    modeSchrodingerEigval γ m l 1 ≤ lam := by
  have horth : ⟪(expW γ m l).toLp, f⟫_ℂ = 0 := by
    obtain ⟨h0, h0_eq⟩ := modeSchrodingerOp_expW γ m l
    have hsym := (isSelfAdjoint_modeSchrodingerOp γ m l).isFormalAdjoint ⟨(expW γ m l).toLp, h0⟩
      ⟨f, hf⟩
    rw [h0_eq, inner_zero_left, heig, inner_smul_right] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hle := modeSchrodingerEigval_one_le_inner γ m l hf horth
  have hff : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [heig, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hff] at hle
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  exact le_of_mul_le_mul_right hle hnorm_pos

theorem modeSchrodingerEigval_one_le_of_smooth_eig (γ : GeneratingCurve) (m l : ℤ) {lam : ℝ}
    (hpos : 0 < lam) {v : SmoothPeriodic1D γ} (hv_ne : v ≠ 0)
    (heig : v.modeSchrodinger γ m l = (lam : ℂ) • v) :
    modeSchrodingerEigval γ m l 1 ≤ lam := by
  have hv_min : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
  have hv_dom : v.toLp ∈ (modeSchrodingerOp γ m l).domain :=
    (modeSchrodingerMinOp γ m l).le_closure.1 hv_min
  have hv_toLp_ne : v.toLp ≠ 0 := by
    intro h0
    have h0' : v.toLp = (0 : SmoothPeriodic1D γ).toLp := by
      rw [h0]; exact (SmoothPeriodic1D.toLpLinearMap γ).map_zero.symm
    exact hv_ne (SmoothPeriodic1D.toLp_injective h0')
  have heig_op : modeSchrodingerOp γ m l ⟨v.toLp, hv_dom⟩ = (lam : ℂ) • v.toLp := by
    change (modeSchrodingerMinOp γ m l).closure ⟨v.toLp, hv_dom⟩ = _
    rw [← (modeSchrodingerMinOp γ m l).le_closure.2 (x := ⟨v.toLp, hv_min⟩)
      (y := ⟨v.toLp, hv_dom⟩) rfl, modeSchrodingerMinOp_apply_toLp, heig,
      SmoothPeriodic1D.toLp_smul]
  exact modeSchrodingerEigval_one_le_of_eig γ m l hpos hv_toLp_ne hv_dom heig_op

end Papers.arxiv_2110_06704

end
