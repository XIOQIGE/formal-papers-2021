module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.OrliczTrudinger
public import Papers.arxiv_2108_07681.MildOperators

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exponential Source Operators and Duhamel Integral in $L^\Xi(\Omega)$

Formalizes the 2D $D^1(\Omega) \hookrightarrow L^\Xi(\Omega)$ embedding, the $L^2(\Omega)$ and
$D^0(\Omega)$ liftings of $H(u) = u^3 e^{u^2}$, the repaired Orlicz–Lipschitz estimates, and the
Orlicz-valued Duhamel operator `expDuhamel` for Section 4.2 (`main.tex:942-1005`) of
Nguyen–Tuan–Yang (`arXiv:2108.07681v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2108_07681.dOneToOrliczExpCLM`: continuous linear embedding
  $D^1(\Omega) \simeq W_0^{1,2}(\Omega) \hookrightarrow L^\Xi(\Omega)$ on bounded
  $\Omega \subset \mathbb{R}^2$ with norm bound `trudingerConstant Ω * ‖z‖`.
* `Papers.arxiv_2108_07681.expSourceLp`, `Papers.arxiv_2108_07681.expSourceDNeg`,
  `Papers.arxiv_2108_07681.expLipFactor`: lifting of $H(u)$ into $L^2(\Omega)$ and $D^0(\Omega)$
  and its explicit Lipschitz prefactor.
* `Papers.arxiv_2108_07681.expDuhamel`, `Papers.arxiv_2108_07681.continuousOn_expDuhamel`:
  Orlicz-valued Duhamel operator and continuity on $[0, T]$.
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2108_07681

/-! ### Section 1: Continuous Embedding `D¹(Ω) ↪ L^Ξ(Ω)` in `ℝ²` -/

section OrliczEmbedding

/-- Continuous linear embedding $D^1(\Omega) \hookrightarrow L^\Xi(\Omega)$ on any bounded open
subset $\Omega \subset \mathbb{R}^2$, obtained by composing `dOneEquivW1p0` with the
Moser–Trudinger embedding `w1p0ToOrliczExpCLM`. -/
def dOneToOrliczExpCLM {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    DScale S 1 →L[ℝ] OrliczExpSpace Ω :=
  (w1p0ToOrliczExpCLM hΩ_bdd).comp (dOneEquivW1p0 S).toContinuousLinearMap

/-- Definitional unfolding of `dOneToOrliczExpCLM`. -/
theorem dOneToOrliczExpCLM_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (z : DScale S 1) :
    dOneToOrliczExpCLM S hΩ_bdd z = w1p0ToOrliczExpCLM hΩ_bdd (dOneEquivW1p0 S z) :=
  (rfl)

/-- The image of `z : DScale S 1` under `dOneToOrliczExpCLM` agrees almost everywhere on `Ω`
with `z.val`. -/
@[simp]
theorem dOneToOrliczExpCLM_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (z : DScale S 1) :
    (dOneToOrliczExpCLM S hΩ_bdd z : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] z.val :=
  (w1p0ToOrliczExpCLM_ae hΩ_bdd (dOneEquivW1p0 S z)).trans
    (by rw [value_dOneEquivW1p0])

/-- Injectivity of the embedding `dOneToOrliczExpCLM`. -/
theorem dOneToOrliczExpCLM_injective {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Function.Injective (dOneToOrliczExpCLM S hΩ_bdd) := by
  intro u v huv
  apply HilbertBasis.HilbertScale.ext
  apply Lp.ext
  have hu := dOneToOrliczExpCLM_ae S hΩ_bdd u
  rw [huv] at hu
  exact hu.symm.trans (dOneToOrliczExpCLM_ae S hΩ_bdd v)

/-- Sharp Orlicz-norm embedding bound `‖dOneToOrliczExpCLM S hΩ_bdd z‖ ≤ trudingerConstant Ω *
‖z‖`, combining `norm_w1p0ToOrliczExpCLM_le_gradient` with `norm_gradient_dOneEquivW1p0`. -/
theorem norm_dOneToOrliczExpCLM_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (z : DScale S 1) :
    ‖dOneToOrliczExpCLM S hΩ_bdd z‖ ≤ trudingerConstant Ω * ‖z‖ := by
  rw [dOneToOrliczExpCLM_def]
  exact (norm_w1p0ToOrliczExpCLM_le_gradient hΩ_bdd (dOneEquivW1p0 S z)).trans_eq
    (by rw [norm_gradient_dOneEquivW1p0])

/-- Operator-norm bound `‖dOneToOrliczExpCLM S hΩ_bdd‖ ≤ trudingerConstant Ω`. -/
theorem opNorm_dOneToOrliczExpCLM_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖dOneToOrliczExpCLM S hΩ_bdd‖ ≤ trudingerConstant Ω :=
  ContinuousLinearMap.opNorm_le_bound _ (trudingerConstant_pos Ω).le
    (norm_dOneToOrliczExpCLM_le S hΩ_bdd)

end OrliczEmbedding

/-! ### Section 2: Exponential Source Lifting and `expDuhamel` -/

section ExpSourceAndDuhamel

/-- Membership in $L^2(\Omega)$ for `expSource ∘ u` when `‖u‖_{L^Ξ} ≤ (1 / 12) ^ (1 / 2)`. -/
theorem expSource_memLp_two {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    MemLp (fun x ↦ expSource (u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h0 : ‖(0 : OrliczExpSpace Ω)‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := by rw [norm_zero]; positivity
  refine (expSource_sub_memLp_two hu h0).ae_eq ?_
  filter_upwards [(OrliczSpace.coeFn_zero :
    ⇑(0 : OrliczExpSpace Ω) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)]
    with x hx
  simp only [hx, Pi.zero_apply, expSource_apply]; ring

/-- Lift of `expSource ∘ u` to $L^2(\Omega)$, defined via `MemLp.toLp` when integrable and `0`
otherwise. -/
def expSourceLp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : OrliczExpSpace Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  exact if h : MemLp (fun x ↦ expSource (u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) then
    h.toLp (fun x ↦ expSource (u x))
  else 0

/-- Almost-everywhere evaluation of `expSourceLp u` under explicit $L^2(\Omega)$ membership. -/
theorem expSourceLp_ae_of_memLp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : OrliczExpSpace Ω}
    (h : MemLp (fun x ↦ expSource (u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (expSourceLp u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ expSource (u x) := by
  dsimp only [expSourceLp]; split_ifs with hmem
  · exact MemLp.coeFn_toLp hmem
  · exact absurd h hmem

/-- Almost-everywhere evaluation of `expSourceLp u` inside the `‖u‖ ≤ (1 / 12) ^ (1 / 2)` ball.
-/
theorem expSourceLp_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    (expSourceLp u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ expSource (u x) :=
  expSourceLp_ae_of_memLp (expSource_memLp_two hu)

/-- At `u = 0`, `expSourceLp 0 = 0`. -/
@[simp]
theorem expSourceLp_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    expSourceLp (0 : OrliczExpSpace Ω) = 0 := by
  have h0 : ‖(0 : OrliczExpSpace Ω)‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ) := by rw [norm_zero]; positivity
  apply Lp.ext
  refine (expSourceLp_ae h0).trans (EventuallyEq.trans ?_
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm)
  filter_upwards [(OrliczSpace.coeFn_zero :
    ⇑(0 : OrliczExpSpace Ω) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0)]
    with x hx
  simp only [hx, Pi.zero_apply, expSource_apply]; ring

private lemma expSourceLp_sub_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : OrliczExpSpace Ω} (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    (hv : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    ((expSourceLp u - expSourceLp v :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ expSource (u x) - expSource (v x) := by
  filter_upwards [Lp.coeFn_sub (expSourceLp u) (expSourceLp v),
    expSourceLp_ae hu, expSourceLp_ae hv] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

/-- Exponential source $H(u) = u^3 e^{u^2}$ lifted via $L^2(\Omega) \hookrightarrow D^0(\Omega)$.
-/
def expSourceDNeg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) (u : OrliczExpSpace Ω) : DNegScale S 0 :=
  lpTwoToDNegScale S le_rfl (expSourceLp u)

/-- Definitional unfolding of `expSourceDNeg`. -/
theorem expSourceDNeg_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) (u : OrliczExpSpace Ω) :
    expSourceDNeg S u = lpTwoToDNegScale S le_rfl (expSourceLp u) :=
  (rfl)

/-- At `u = 0`, `expSourceDNeg S 0 = 0`. -/
@[simp]
theorem expSourceDNeg_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) : expSourceDNeg S (0 : OrliczExpSpace Ω) = 0 := by
  rw [expSourceDNeg_def, expSourceLp_zero, map_zero]

/-- Explicit Orlicz-to-$L^2$ Lipschitz prefactor
$K(M) = 6\bigl(\sqrt{\Gamma(4)} + (\Gamma(4)\Gamma(7))^{1/6} (12 M^2)^{1/6}\bigr)$
arising from `expSource_sub_norm_L2_le_of_bound`. -/
def expLipFactor (M : ℝ) : ℝ :=
  6 * (Real.sqrt (Real.Gamma 4) +
    (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) * (12 * M ^ 2) ^ (1 / 6 : ℝ))

/-- Definitional unfolding of `expLipFactor`. -/
theorem expLipFactor_def (M : ℝ) :
    expLipFactor M = 6 * (Real.sqrt (Real.Gamma 4) +
      (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) * (12 * M ^ 2) ^ (1 / 6 : ℝ)) :=
  (rfl)

/-- Strict positivity of `expLipFactor M` for all `M : ℝ`. -/
theorem expLipFactor_pos (M : ℝ) : 0 < expLipFactor M := by
  rw [expLipFactor_def]
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4)
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7); positivity

/-- Monotonicity of `expLipFactor` on `[0, ∞)`. -/
theorem expLipFactor_mono {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (h : M₁ ≤ M₂) :
    expLipFactor M₁ ≤ expLipFactor M₂ := by
  rw [expLipFactor_def, expLipFactor_def]
  have hG4 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4)).le
  have hG7 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7)).le
  have hrpow : (12 * M₁ ^ 2) ^ (1 / 6 : ℝ) ≤ (12 * M₂ ^ 2) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₁ h 2) (by norm_num)) (by norm_num)
  gcongr

/-- Sharp `D^0` Lipschitz bound for `expSourceDNeg` in terms of `‖u‖` and `‖v‖`. -/
theorem norm_expSourceDNeg_sub_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) {u v : OrliczExpSpace Ω}
    (hu : ‖u‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) (hv : ‖v‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    ‖expSourceDNeg S u - expSourceDNeg S v‖ ≤
      3 * ‖u - v‖ *
        (Real.sqrt (Real.Gamma 4) * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
          (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
            (‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
              ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ))) := by
  rw [expSourceDNeg_def, expSourceDNeg_def, ← map_sub]
  have hlp := norm_lpTwoToDNegScale_le S le_rfl (expSourceLp u - expSourceLp v)
  simp only [neg_zero, zero_div, Real.rpow_zero, one_mul] at hlp
  refine hlp.trans ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (expSourceLp_sub_ae hu hv)]
  exact expSource_sub_norm_L2_le hu hv

/-- Uniform-ball `D^0` Lipschitz bound for `expSourceDNeg` on `{u | ‖u‖ ≤ M}`. -/
theorem norm_expSourceDNeg_sub_le_of_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) {M : ℝ} (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {u v : OrliczExpSpace Ω} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖expSourceDNeg S u - expSourceDNeg S v‖ ≤ expLipFactor M * M ^ 2 * ‖u - v‖ := by
  rw [expSourceDNeg_def, expSourceDNeg_def, ← map_sub]
  have hlp := norm_lpTwoToDNegScale_le S le_rfl (expSourceLp u - expSourceLp v)
  simp only [neg_zero, zero_div, Real.rpow_zero, one_mul] at hlp
  refine hlp.trans ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (expSourceLp_sub_ae (hu.trans hM) (hv.trans hM))]
  exact (expSource_sub_norm_L2_le_of_bound hM hu hv).trans_eq (by rw [expLipFactor_def]; ring)

/-- Uniform-ball `D^0` norm bound for `expSourceDNeg` when `‖u‖ ≤ M ≤ (1 / 12) ^ (1 / 2)`. -/
theorem norm_expSourceDNeg_le_of_bound {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (S : DirichletSpectrum Ω) {M : ℝ} (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ))
    {u : OrliczExpSpace Ω} (hu : ‖u‖ ≤ M) :
    ‖expSourceDNeg S u‖ ≤ expLipFactor M * M ^ 3 := by
  have h0 : ‖(0 : OrliczExpSpace Ω)‖ ≤ M := by simpa only [norm_zero] using (norm_nonneg u).trans hu
  have hsub := norm_expSourceDNeg_sub_le_of_bound S hM hu h0
  rw [expSourceDNeg_zero, sub_zero, sub_zero] at hsub
  exact (hsub.trans (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (expLipFactor_pos M).le (sq_nonneg M)))).trans_eq (by ring)

/-- Time-weighted `D^0` Lipschitz bound for `expSourceDNeg` in terms of
`τ ^ (α / 2) * ‖u - v‖`. -/
theorem norm_expSourceDNeg_sub_le_weighted {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (S : DirichletSpectrum Ω)
    {α M τ : ℝ} (hM : M ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) (hτ : 0 < τ)
    {u v : OrliczExpSpace Ω} (huM : ‖u‖ ≤ M) (hvM : ‖v‖ ≤ M)
    (huw : τ ^ (α / 2) * ‖u‖ ≤ M) (hvw : τ ^ (α / 2) * ‖v‖ ≤ M) :
    ‖expSourceDNeg S u - expSourceDNeg S v‖ ≤
      expLipFactor M * M ^ 2 * τ ^ (-3 * α / 2) * (τ ^ (α / 2) * ‖u - v‖) := by
  have hG4 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4)).le
  have hG7 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7)).le
  have hpow_pos : 0 < τ ^ (α / 2) := Real.rpow_pos_of_pos hτ _
  have hsq_bd : ∀ w : OrliczExpSpace Ω, τ ^ (α / 2) * ‖w‖ ≤ M →
      ‖w‖ ^ 2 ≤ M ^ 2 * τ ^ (-α) := fun w hw ↦ by
    have h1 : ‖w‖ ≤ M * τ ^ (-α / 2) := ((le_div_iff₀' hpow_pos).mpr hw).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le, neg_div])
    refine (pow_le_pow_left₀ (norm_nonneg w) h1 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (τ ^ (-α / 2)) 2, ← Real.rpow_mul hτ.le]
    congr 2; push_cast; ring
  have hr6 : ∀ w : OrliczExpSpace Ω, ‖w‖ ≤ M →
      (12 * ‖w‖ ^ 2) ^ (1 / 6 : ℝ) ≤ (12 * M ^ 2) ^ (1 / 6 : ℝ) := fun w hw ↦
    Real.rpow_le_rpow (by positivity)
      (by nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2]) (by norm_num)
  have hterm1 := mul_le_mul (hsq_bd u huw) (hr6 u huM) (by positivity) (by positivity)
  have hterm2 := mul_le_mul (hsq_bd v hvw) (hr6 v hvM) (by positivity) (by positivity)
  have huv_eq : ‖u - v‖ = τ ^ (-α / 2) * (τ ^ (α / 2) * ‖u - v‖) := by
    rw [← mul_assoc, neg_div, Real.rpow_neg hτ.le, inv_mul_cancel₀ hpow_pos.ne', one_mul]
  have hpow_comb : τ ^ (-α / 2) * τ ^ (-α) = τ ^ (-3 * α / 2) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have hq1 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 * M ^ 2 * τ ^ (-α) := by linarith [hsq_bd u huw, hsq_bd v hvw]
  have hq2 : ‖u‖ ^ 2 * (12 * ‖u‖ ^ 2) ^ (1 / 6 : ℝ) +
      ‖v‖ ^ 2 * (12 * ‖v‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      2 * M ^ 2 * τ ^ (-α) * (12 * M ^ 2) ^ (1 / 6 : ℝ) := by linarith
  refine (norm_expSourceDNeg_sub_le S (huM.trans hM) (hvM.trans hM)).trans ?_
  calc 3 * ‖u - v‖ * _
      ≤ 3 * (τ ^ (-α / 2) * (τ ^ (α / 2) * ‖u - v‖)) *
          (Real.sqrt (Real.Gamma 4) * (2 * M ^ 2 * τ ^ (-α)) +
            (Real.Gamma 4 * Real.Gamma 7) ^ (1 / 6 : ℝ) *
              (2 * M ^ 2 * τ ^ (-α) * (12 * M ^ 2) ^ (1 / 6 : ℝ))) := by
        rw [← huv_eq]; gcongr
    _ = expLipFactor M * M ^ 2 * (τ ^ (-α / 2) * τ ^ (-α)) * (τ ^ (α / 2) * ‖u - v‖) := by
        rw [expLipFactor_def]; ring
    _ = expLipFactor M * M ^ 2 * τ ^ (-3 * α / 2) * (τ ^ (α / 2) * ‖u - v‖) := by rw [hpow_comb]

/-- Continuity on `[0, T]` of `τ ↦ expSourceDNeg S (w τ)` when `w ∈ C([0, T]; L^Ξ(Ω))` remains
inside the ball `‖w τ‖ ≤ (1 / 12) ^ (1 / 2)`. -/
theorem continuousOn_expSourceDNeg_of_continuousOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (S : DirichletSpectrum Ω) {T : ℝ}
    {w : ℝ → OrliczExpSpace Ω} (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖w t‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    ContinuousOn (fun τ ↦ expSourceDNeg S (w τ)) (Set.Icc 0 T) := by
  let L : ℝ := expLipFactor ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2
  intro t₀ ht₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun t ↦ L * ‖w t - w t₀‖) (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hw_cont t₀ ht₀)).const_mul L
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_expSourceDNeg_sub_le_of_bound S le_rfl (hw_bd t ht) (hw_bd t₀ ht₀)

/-- Strong measurability on `[0, T]` of `τ ↦ expSourceDNeg S (w τ)`. -/
theorem aestronglyMeasurable_expSourceDNeg_of_continuousOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (S : DirichletSpectrum Ω) {T : ℝ}
    {w : ℝ → OrliczExpSpace Ω} (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖w t‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    AEStronglyMeasurable (fun τ ↦ expSourceDNeg S (w τ)) (volume.restrict (Set.Icc 0 T)) :=
  (continuousOn_expSourceDNeg_of_continuousOn S hw_cont hw_bd).aestronglyMeasurable
    measurableSet_Icc

/-- The Orlicz-valued Duhamel operator
`t ↦ dOneToOrliczExpCLM S hΩ_bdd (duhamelOpR ... (fun τ ↦ expSourceDNeg S (w τ)) t)`. -/
def expDuhamel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w : ℝ → OrliczExpSpace Ω) (t : ℝ) : OrliczExpSpace Ω :=
  dOneToOrliczExpCLM S hΩ_bdd
    (duhamelOpR hα0 hα1 S zero_le_one le_rfl (by norm_num)
      (fun τ ↦ expSourceDNeg S (w τ)) t)

/-- Definitional unfolding of `expDuhamel`. -/
theorem expDuhamel_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w : ℝ → OrliczExpSpace Ω) (t : ℝ) :
    expDuhamel hα0 hα1 S hΩ_bdd w t =
      dOneToOrliczExpCLM S hΩ_bdd
        (duhamelOpR hα0 hα1 S zero_le_one le_rfl (by norm_num)
          (fun τ ↦ expSourceDNeg S (w τ)) t) :=
  (rfl)

/-- For `t ≤ 0`, `expDuhamel` vanishes. -/
theorem expDuhamel_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w : ℝ → OrliczExpSpace Ω) {t : ℝ} (ht : t ≤ 0) :
    expDuhamel hα0 hα1 S hΩ_bdd w t = 0 := by
  rw [expDuhamel_def, duhamelOpR_of_nonpos hα0 hα1 S zero_le_one le_rfl (by norm_num) _ ht,
    map_zero]

/-- At `t = 0`, `expDuhamel` vanishes. -/
@[simp]
theorem expDuhamel_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (w : ℝ → OrliczExpSpace Ω) :
    expDuhamel hα0 hα1 S hΩ_bdd w 0 = 0 :=
  expDuhamel_of_nonpos hα0 hα1 S hΩ_bdd w le_rfl

/-- At `w = 0`, `expDuhamel` vanishes identically. -/
@[simp]
theorem expDuhamel_const_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (t : ℝ) :
    expDuhamel hα0 hα1 S hΩ_bdd (fun _ ↦ 0) t = 0 := by
  rw [expDuhamel_def, duhamelOpR_def]
  have h0 : (fun τ ↦ opRNeg hα0 hα1 S zero_le_one le_rfl (by norm_num) (t - τ)
      (expSourceDNeg S 0)) = fun _ ↦ 0 := by
    ext τ; rw [expSourceDNeg_zero, map_zero]
  rw [h0, intervalIntegral.integral_zero, map_zero]

/-- Continuity on `[0, T]` of `t ↦ expDuhamel ... w t` for any `w ∈ C([0, T]; L^Ξ(Ω))` bounded
by `(1 / 12) ^ (1 / 2)`. -/
theorem continuousOn_expDuhamel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} {w : ℝ → OrliczExpSpace Ω} (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖w t‖ ≤ (1 / 12 : ℝ) ^ (1 / 2 : ℝ)) :
    ContinuousOn (expDuhamel hα0 hα1 S hΩ_bdd w) (Set.Icc 0 T) := by
  have hg_cont := continuousOn_expSourceDNeg_of_continuousOn S hw_cont hw_bd
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  exact (dOneToOrliczExpCLM S hΩ_bdd).continuous.comp_continuousOn
    (continuousOn_duhamelOpR hα0 hα1 S zero_le_one le_rfl (by norm_num)
      (hg_cont.aestronglyMeasurable measurableSet_Icc) hB)

end ExpSourceAndDuhamel

end Papers.arxiv_2108_07681
