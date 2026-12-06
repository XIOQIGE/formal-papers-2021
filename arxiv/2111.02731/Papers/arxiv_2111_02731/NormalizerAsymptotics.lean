module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02731.PositiveRegimeAsymptotics

import PaperLib.Probability.Distributions.Scheffe
import Papers.arxiv_2111_02731.AsymptoticHelpers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Normalizer Ratio $d_n(t) / d_n^*(t)$ and $L^1$ Scheffé Convergence (`arXiv:2111.02731v1`)

This module supplies the asymptotic normalizer approximation in Dolera and Favaro
(`arXiv:2111.02731v1`, Section 2, proof of Theorem 4 (i), `main.tex` line 475):

1. **Definition (`dStar`, `dStar_pos`)**:
   $$d_n(t) = B_n(\alpha, t n^\alpha), \qquad
     d_n^*(t) = e^{t n^\alpha} (n - 1)!\, t^{-1/\alpha} f_\alpha(t^{-1/\alpha}).$$
2. **Pointwise ratio convergence (`tendsto_nbNormalizer_div_dStar`)**:
   $d_n(t) / d_n^*(t) \to 1$ as $n \to \infty$ for every $\alpha \in (0, 1)$ and $t > 0$.
3. **$L^1$ Scheffé convergence (`tendsto_integral_abs_sub_dStar`)**:
   $$\int_0^\infty \left|\frac{d_n(t)}{d_n^*(t)} - 1\right| f_{S_{\alpha, \theta}}(t)\, dt
     \longrightarrow 0 \qquad (n \to \infty)$$
   for every $\alpha \in (0, 1)$ and $\theta > -\alpha$.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat Real

namespace Papers.arxiv_2111_02731

public section

/-! ### 1. Normalizer Ratio $d_n(t) / d_n^*(t)$ and Scheffé Convergence -/

/-- Asymptotic normalizer approximation
$d_n^*(t) := e^{t n^\alpha} (n - 1)!\, t^{-1/\alpha} f_\alpha(t^{-1/\alpha})$
(`main.tex`, line 475). -/
@[expose, nolint defsWithUnderscore] noncomputable def dStar (α t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (t * (n : ℝ) ^ α) * ((Nat.factorial (n - 1) : ℝ)) * t ^ (-(1 / α)) *
    posStableDensity α (t ^ (-(1 / α)))

lemma dStar_def (α t : ℝ) (n : ℕ) :
    dStar α t n =
      Real.exp (t * (n : ℝ) ^ α) * ((Nat.factorial (n - 1) : ℝ)) * t ^ (-(1 / α)) *
        posStableDensity α (t ^ (-(1 / α))) := rfl

lemma dStar_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (n : ℕ) :
    0 < dStar α t n := by
  unfold dStar
  have h1 : 0 < posStableDensity α (t ^ (-(1 / α))) :=
    (posStableDensity_pos_iff hα0 hα1).mpr (Real.rpow_pos_of_pos ht _)
  positivity

private noncomputable def gammaWeight (n : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) * u ^ n * Real.exp (-((n : ℝ) * u))

private lemma gammaWeight_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gammaWeight n u := by
  unfold gammaWeight
  positivity

private lemma integrableOn_pow_mul_exp_neg_mul {n m : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-((n : ℝ) * u))) (Set.Ioi 0) volume := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgam : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ ((m + 1 : ℝ) - 1))
      (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (m + 1 : ℝ))
  have hcomp :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-((n : ℝ) * u)) * ((n : ℝ) * u) ^ ((m + 1 : ℝ) - 1))
        (Set.Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun v : ℝ ↦ Real.exp (-v) * v ^ ((m + 1 : ℝ) - 1)) 0 hn_pos, mul_zero]
    exact hgam
  refine MeasureTheory.IntegrableOn.congr_fun
    (hcomp.const_mul (((n : ℝ) ^ m)⁻¹)) ?_ measurableSet_Ioi
  intro u (hu : 0 < u)
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
  field_simp [hn_pos.ne']

private lemma setIntegral_pow_mul_exp_neg_mul {n m : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-((n : ℝ) * u)) =
      (m ! : ℝ) / (n : ℝ) ^ (m + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 :
      (∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-((n : ℝ) * u))) =
        (n : ℝ)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), (v / (n : ℝ)) ^ m * Real.exp (-v) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun v : ℝ ↦ (v / (n : ℝ)) ^ m * Real.exp (-v)) 0 hn_pos
    simp only [mul_zero] at hcomp
    have hfun : (fun x : ℝ ↦ ((n : ℝ) * x / (n : ℝ)) ^ m * Real.exp (-((n : ℝ) * x))) =
        fun x : ℝ ↦ x ^ m * Real.exp (-((n : ℝ) * x)) := by
      ext x
      rw [mul_div_cancel_left₀ _ hn_pos.ne']
    rw [hfun] at hcomp
    simpa [smul_eq_mul] using hcomp
  rw [h1]
  have h2 :
      (∫ v in Set.Ioi (0 : ℝ), (v / (n : ℝ)) ^ m * Real.exp (-v)) =
        ((n : ℝ) ^ m)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), v ^ m * Real.exp (-v) := by
    have hfun : (fun v : ℝ ↦ (v / (n : ℝ)) ^ m * Real.exp (-v)) =
        fun v : ℝ ↦ ((n : ℝ) ^ m)⁻¹ * (v ^ m * Real.exp (-v)) := by
      ext v; rw [div_pow]; ring
    rw [hfun, integral_const_mul]
  rw [h2]
  have hgam : ∫ v in Set.Ioi (0 : ℝ), v ^ m * Real.exp (-v) = (m ! : ℝ) := by
    have hg := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (m + 1 : ℝ))
    rw [Real.Gamma_nat_eq_factorial] at hg
    rw [hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, Real.exp_neg]
    ring
  rw [hgam, pow_succ']
  field_simp [hn_pos.ne']

private lemma setIntegral_gammaWeight {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioi (0 : ℝ), gammaWeight n u = 1 := by
  have hfun : (fun u : ℝ ↦ gammaWeight n u) =
      fun u : ℝ ↦ ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) * (u ^ n * Real.exp (-((n : ℝ) * u))) := by
    ext u; unfold gammaWeight; ring
  rw [hfun, integral_const_mul, setIntegral_pow_mul_exp_neg_mul hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn_pos.ne', hfac]

private lemma setIntegral_sub_one_sq_mul_gammaWeight {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in Set.Ioi (0 : ℝ), (u - 1) ^ 2 * gammaWeight n u =
      ((n : ℝ) + 2) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-((n : ℝ) * u))) (Set.Ioi 0) volume :=
    integrableOn_pow_mul_exp_neg_mul hn
  have hi1 : IntegrableOn (fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-((n : ℝ) * u)))
      (Set.Ioi 0) volume := integrableOn_pow_mul_exp_neg_mul hn
  have hi2 : IntegrableOn (fun u : ℝ ↦ u ^ (n + 2) * Real.exp (-((n : ℝ) * u)))
      (Set.Ioi 0) volume := integrableOn_pow_mul_exp_neg_mul hn
  have hfun : (fun u : ℝ ↦ (u - 1) ^ 2 * gammaWeight n u) =
      fun u : ℝ ↦ ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
        ((u ^ (n + 2) * Real.exp (-((n : ℝ) * u))) -
          2 * (u ^ (n + 1) * Real.exp (-((n : ℝ) * u))) +
          (u ^ n * Real.exp (-((n : ℝ) * u)))) := by
    ext u; unfold gammaWeight; rw [pow_add, pow_add]; ring
  rw [hfun, integral_const_mul]
  have hlin :
      (∫ u in Set.Ioi (0 : ℝ),
        (u ^ (n + 2) * Real.exp (-((n : ℝ) * u)) -
          2 * (u ^ (n + 1) * Real.exp (-((n : ℝ) * u))) +
          u ^ n * Real.exp (-((n : ℝ) * u)))) =
        (∫ u in Set.Ioi (0 : ℝ), u ^ (n + 2) * Real.exp (-((n : ℝ) * u))) -
          2 * (∫ u in Set.Ioi (0 : ℝ), u ^ (n + 1) * Real.exp (-((n : ℝ) * u))) +
          (∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-((n : ℝ) * u))) := by
    rw [integral_add (f := fun u ↦ u ^ (n + 2) * Real.exp (-((n : ℝ) * u)) -
          2 * (u ^ (n + 1) * Real.exp (-((n : ℝ) * u))))
        (g := fun u ↦ u ^ n * Real.exp (-((n : ℝ) * u))) (hi2.sub (hi1.const_mul 2)) hi0,
      integral_sub hi2 (hi1.const_mul 2), integral_const_mul]
  rw [hlin, setIntegral_pow_mul_exp_neg_mul hn, setIntegral_pow_mul_exp_neg_mul hn,
    setIntegral_pow_mul_exp_neg_mul hn]
  have hfac1 : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac2 : ((n + 2)! : ℝ) = ((n : ℝ) + 2) * (((n + 1)! : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [hfac2, hfac1]
  have hp1 : (n : ℝ) ^ (n + 2 + 1) = (n : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by
    rw [← pow_add]
  have hp2 : (n : ℝ) ^ (n + 1 + 1) = (n : ℝ) ^ (n + 1) * (n : ℝ) := by
    rw [pow_succ]
  rw [hp1, hp2]
  field_simp [hn_pos.ne', hfac]
  ring

private lemma nbNormalizer_div_dStar_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n =
      (posStableDensity α (t ^ (-(1 / α))))⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have htna_pos : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
  have hc_pos : 0 < t ^ (-(1 / α)) := Real.rpow_pos_of_pos ht _
  rw [nbNormalizer_eq_integral_posStableDensity hα0 hα1 htna_pos n]
  have hbase_inv : (t * (n : ℝ) ^ α) ^ (1 / α) = t ^ (1 / α) * (n : ℝ) := by
    rw [Real.mul_rpow ht.le hna_pos.le, ← Real.rpow_mul hn_pos.le, mul_one_div_cancel hα0.ne',
      Real.rpow_one]
  have hbase_n : (t * (n : ℝ) ^ α) ^ ((n : ℝ) / α) = t ^ ((n : ℝ) / α) * (n : ℝ) ^ n := by
    rw [Real.mul_rpow ht.le hna_pos.le, ← Real.rpow_mul hn_pos.le]
    have hmul : α * ((n : ℝ) / α) = (n : ℝ) := by field_simp [hα0.ne']
    rw [hmul, Real.rpow_natCast]
  have hint_subst :
      (∫ y in Set.Ioi (0 : ℝ),
          y ^ n * Real.exp (-(y * (t * (n : ℝ) ^ α) ^ (1 / α))) * posStableDensity α y) =
        t ^ (-(1 / α)) * ∫ u in Set.Ioi (0 : ℝ),
          (u * t ^ (-(1 / α))) ^ n * Real.exp (-((n : ℝ) * u)) *
            posStableDensity α (u * t ^ (-(1 / α))) := by
    have hcomp := (MeasureTheory.integral_comp_mul_right_Ioi'
      (fun y : ℝ ↦ y ^ n * Real.exp (-(y * (t * (n : ℝ) ^ α) ^ (1 / α))) * posStableDensity α y)
      0 hc_pos).symm
    simp only [zero_mul, smul_eq_mul] at hcomp
    have hcongr :
        (∫ u in Set.Ioi (0 : ℝ),
            (u * t ^ (-(1 / α))) ^ n *
              Real.exp (-(u * t ^ (-(1 / α)) * (t * (n : ℝ) ^ α) ^ (1 / α))) *
              posStableDensity α (u * t ^ (-(1 / α)))) =
          ∫ u in Set.Ioi (0 : ℝ),
            (u * t ^ (-(1 / α))) ^ n * Real.exp (-((n : ℝ) * u)) *
              posStableDensity α (u * t ^ (-(1 / α))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [hbase_inv]
      have hexp_eq : u * t ^ (-(1 / α)) * (t ^ (1 / α) * (n : ℝ)) = (n : ℝ) * u := by
        rw [mul_assoc, ← mul_assoc (t ^ (-(1 / α))), ← Real.rpow_add ht, neg_add_cancel,
          Real.rpow_zero, one_mul, mul_comm]
      rw [hexp_eq]
    rw [hcomp, hcongr]
  rw [hbase_n, hint_subst]
  have hfac_rel :
      ((n : ℝ) ^ n / ((Nat.factorial (n - 1) : ℝ))) = (n : ℝ) ^ (n + 1) / (n ! : ℝ) := by
    have hmul_fac : (n : ℝ) * (Nat.factorial (n - 1) : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
    have hfac_n1_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_n_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [pow_succ', ← hmul_fac]
    field_simp [hn_pos.ne', hfac_n1_ne]
  have hint_pull :
      (∫ u in Set.Ioi (0 : ℝ),
          (u * t ^ (-(1 / α))) ^ n * Real.exp (-((n : ℝ) * u)) *
            posStableDensity α (u * t ^ (-(1 / α)))) =
        (t ^ (-(1 / α))) ^ n *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α))) := by
    have hfun :
        (fun u : ℝ ↦ (u * t ^ (-(1 / α))) ^ n * Real.exp (-((n : ℝ) * u)) *
            posStableDensity α (u * t ^ (-(1 / α)))) =
          fun u : ℝ ↦ (t ^ (-(1 / α))) ^ n *
            (u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α)))) := by
      ext u; rw [mul_pow]; ring
    rw [hfun, integral_const_mul]
  rw [hint_pull]
  have ht_cancel : t ^ ((n : ℝ) / α) * (t ^ (-(1 / α))) ^ n = 1 := by
    rw [← Real.rpow_natCast (t ^ (-(1 / α))) n, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have hexp0 : (n : ℝ) / α + -(1 / α) * (n : ℝ) = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  have hgam_pull :
      (∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α)))) =
        ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α))) := by
    have hfun :
        (fun u : ℝ ↦ gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α)))) =
          fun u : ℝ ↦ ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
            (u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α)))) := by
      ext u; unfold gammaWeight; ring
    rw [hfun, integral_const_mul]
  rw [hgam_pull, dStar]
  have hf_pos : 0 < posStableDensity α (t ^ (-(1 / α))) :=
    (posStableDensity_pos_iff hα0 hα1).mpr hc_pos
  have hexp_ne : Real.exp (t * (n : ℝ) ^ α) ≠ 0 := Real.exp_ne_zero _
  have hfac_n1_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_n_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    Real.exp (t * (n : ℝ) ^ α) * (t ^ ((n : ℝ) / α) * (n : ℝ) ^ n) *
          (t ^ (-(1 / α)) * ((t ^ (-(1 / α))) ^ n *
            ∫ u in Set.Ioi (0 : ℝ),
              u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α))))) /
        (Real.exp (t * (n : ℝ) ^ α) * (Nat.factorial (n - 1) : ℝ) * t ^ (-(1 / α)) *
          posStableDensity α (t ^ (-(1 / α))))
      = (posStableDensity α (t ^ (-(1 / α))))⁻¹ *
          ((t ^ ((n : ℝ) / α) * (t ^ (-(1 / α))) ^ n) *
            ((n : ℝ) ^ n / (Nat.factorial (n - 1) : ℝ)) *
            ∫ u in Set.Ioi (0 : ℝ),
              u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α)))) := by
          field_simp [hexp_ne, hfac_n1_ne, hc_pos.ne', hf_pos.ne']
    _ = (posStableDensity α (t ^ (-(1 / α))))⁻¹ *
          (((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
            ∫ u in Set.Ioi (0 : ℝ),
              u ^ n * Real.exp (-((n : ℝ) * u)) * posStableDensity α (u * t ^ (-(1 / α)))) := by
          rw [ht_cancel, one_mul, hfac_rel]

private lemma posStableDensity_bdd {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, posStableDensity α y ≤ M := by
  refine ⟨max 1 (Real.Gamma (2 * α / 2)⁻¹ / (Real.pi * (2 * α / 2) * stableSubScale (2 * α) 1)),
    lt_max_of_lt_left one_pos, fun y ↦ ?_⟩
  exact (stableSubDensity_le (by linarith) (by linarith) one_pos y).trans (le_max_right _ _)

/-- Pointwise convergence $d_n(t) / d_n^*(t) \to 1$ as $n \to \infty$ for every $\alpha \in (0, 1)$
and $t > 0$. -/
theorem tendsto_nbNormalizer_div_dStar {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n)
      atTop (𝓝 1) := by
  obtain ⟨M, hM_pos, hM⟩ := posStableDensity_bdd hα0 hα1
  set y₀ : ℝ := t ^ (-(1 / α))
  have hy₀ : 0 < y₀ := Real.rpow_pos_of_pos ht _
  have hf_pos : 0 < posStableDensity α y₀ := (posStableDensity_pos_iff hα0 hα1).mpr hy₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun u : ℝ ↦ posStableDensity α (u * y₀)) 1 :=
    (continuous_posStableDensity α).continuousAt.comp
      (continuous_id.mul continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε * posStableDensity α y₀ / 2)
    (by positivity)
  have hN_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 / η + 2)
    refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_gt : 3 / η + 2 < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hbound : ((n : ℝ) + 2) / (n : ℝ) ^ 2 ≤ 3 / (n : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      nlinarith
    have h2 : 3 / (n : ℝ) < η := by
      rw [div_lt_iff₀ hn_pos]
      have h := (div_lt_iff₀ hη).mp (by linarith : 3 / η < (n : ℝ))
      linarith
    exact hbound.trans_lt h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hN_lim
    (ε * posStableDensity α y₀ * δ ^ 2 / (2 * (M + posStableDensity α y₀))) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN_n := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity)] at hN_n
  rw [nbNormalizer_div_dStar_eq hα0 hα1 ht hn1]
  have hi_g : IntegrableOn (fun u : ℝ ↦ gammaWeight n u) (Set.Ioi 0) volume := by
    have hi0 := integrableOn_pow_mul_exp_neg_mul (m := n) hn1
    refine MeasureTheory.IntegrableOn.congr_fun
      (hi0.const_mul ((n : ℝ) ^ (n + 1) / (n ! : ℝ))) ?_ measurableSet_Ioi
    intro u _
    simp only [gammaWeight, mul_assoc]
  have hdiff :
      (posStableDensity α y₀)⁻¹ *
          (∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * posStableDensity α (u * y₀)) - 1 =
        (posStableDensity α y₀)⁻¹ *
          ∫ u in Set.Ioi (0 : ℝ),
            gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀) := by
    have hi_gf :
        IntegrableOn (fun u : ℝ ↦ gammaWeight n u * posStableDensity α (u * y₀))
          (Set.Ioi 0) volume := by
      refine (hi_g.const_mul M).mono' ?_ ?_
      · have hm : Measurable (fun u : ℝ ↦ gammaWeight n u * posStableDensity α (u * y₀)) := by
          have hm1 : Measurable (fun u : ℝ ↦ gammaWeight n u) := by unfold gammaWeight; fun_prop
          exact hm1.mul ((measurable_posStableDensity α).comp (measurable_id.mul measurable_const))
        exact hm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaWeight_nonneg n hu.le),
          abs_of_nonneg (posStableDensity_nonneg α _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (gammaWeight_nonneg n hu.le)
    have hi_c : IntegrableOn (fun u : ℝ ↦ gammaWeight n u * posStableDensity α y₀)
        (Set.Ioi 0) volume := hi_g.mul_const _
    have hfun :
        (fun u : ℝ ↦ gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀)) =
          fun u : ℝ ↦ gammaWeight n u * posStableDensity α (u * y₀) -
            gammaWeight n u * posStableDensity α y₀ := by
      ext u; ring
    rw [hfun, integral_sub hi_gf hi_c, integral_mul_const, setIntegral_gammaWeight hn1, one_mul,
      mul_sub, inv_mul_cancel₀ hf_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hf_pos)]
  have hi_sq : IntegrableOn (fun u : ℝ ↦ (u - 1) ^ 2 * gammaWeight n u) (Set.Ioi 0) volume := by
    have hi0 := integrableOn_pow_mul_exp_neg_mul (m := n) hn1
    have hi1 := integrableOn_pow_mul_exp_neg_mul (m := n + 1) hn1
    have hi2 := integrableOn_pow_mul_exp_neg_mul (m := n + 2) hn1
    have hfun : (fun u : ℝ ↦ (u - 1) ^ 2 * gammaWeight n u) =
        fun u : ℝ ↦ ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
          ((u ^ (n + 2) * Real.exp (-((n : ℝ) * u))) -
            2 * (u ^ (n + 1) * Real.exp (-((n : ℝ) * u))) +
            (u ^ n * Real.exp (-((n : ℝ) * u)))) := by
      ext u; unfold gammaWeight; rw [pow_add, pow_add]; ring
    rw [hfun]
    exact ((hi2.sub (hi1.const_mul 2)).add hi0).const_mul _
  have hi_abs :
      IntegrableOn (fun u : ℝ ↦ gammaWeight n u *
          |posStableDensity α (u * y₀) - posStableDensity α y₀|) (Set.Ioi 0) volume := by
    refine (hi_g.const_mul (M + posStableDensity α y₀)).mono' ?_ ?_
    · have hm1 : Measurable (fun u : ℝ ↦ gammaWeight n u) := by unfold gammaWeight; fun_prop
      have hm2 : Measurable (fun u : ℝ ↦ |posStableDensity α (u * y₀) - posStableDensity α y₀|) :=
        by fun_prop
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1 := posStableDensity_nonneg α (u * y₀)
      have h2 := hM (u * y₀)
      have hle : |posStableDensity α (u * y₀) - posStableDensity α y₀| ≤
          M + posStableDensity α y₀ := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaWeight_nonneg n hu.le), abs_abs,
        mul_comm (M + posStableDensity α y₀)]
      exact mul_le_mul_of_nonneg_left hle (gammaWeight_nonneg n hu.le)
  have hi_dom :
      IntegrableOn (fun u : ℝ ↦
          (ε * posStableDensity α y₀ / 2) * gammaWeight n u +
          ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u))
        (Set.Ioi 0) volume :=
    (hi_g.const_mul _).add (hi_sq.const_mul _)
  have hpt :
      ∀ u ∈ Set.Ioi (0 : ℝ),
        ‖gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀)‖ ≤
          (ε * posStableDensity α y₀ / 2) * gammaWeight n u +
          ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u) := by
    intro u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaWeight_nonneg n hu.le)]
    by_cases hud : |u - 1| < δ
    · have h1 : |posStableDensity α (u * y₀) - posStableDensity α y₀| <
          ε * posStableDensity α y₀ / 2 := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hud)
      have h2 : gammaWeight n u * |posStableDensity α (u * y₀) - posStableDensity α y₀| ≤
          (ε * posStableDensity α y₀ / 2) * gammaWeight n u := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h1.le (gammaWeight_nonneg n hu.le)
      have h3 : 0 ≤ ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u) :=
        mul_nonneg (div_nonneg (by linarith) (sq_nonneg δ))
          (mul_nonneg (sq_nonneg _) (gammaWeight_nonneg n hu.le))
      linarith
    · push Not at hud
      have h1 : |posStableDensity α (u * y₀) - posStableDensity α y₀| ≤
          M + posStableDensity α y₀ := by
        have ha := posStableDensity_nonneg α (u * y₀)
        have hb := hM (u * y₀)
        rw [abs_le]
        constructor <;> linarith
      have h2 : 1 ≤ (u - 1) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos), ← sq_abs (u - 1)]
        exact pow_le_pow_left₀ hδ_pos.le hud 2
      have h3 : gammaWeight n u * |posStableDensity α (u * y₀) - posStableDensity α y₀| ≤
          ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u) := by
        calc
          gammaWeight n u * |posStableDensity α (u * y₀) - posStableDensity α y₀|
            ≤ gammaWeight n u * (M + posStableDensity α y₀) :=
              mul_le_mul_of_nonneg_left h1 (gammaWeight_nonneg n hu.le)
          _ ≤ (gammaWeight n u * (M + posStableDensity α y₀)) * ((u - 1) ^ 2 / δ ^ 2) :=
              le_mul_of_one_le_right (mul_nonneg (gammaWeight_nonneg n hu.le) (by linarith)) h2
          _ = ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u) := by
              ring
      have h4 : 0 ≤ (ε * posStableDensity α y₀ / 2) * gammaWeight n u :=
        mul_nonneg (by positivity) (gammaWeight_nonneg n hu.le)
      linarith
  have hnorm_le :
      |∫ u in Set.Ioi (0 : ℝ),
          gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀)| ≤
        (ε * posStableDensity α y₀ / 2) * 1 +
          ((M + posStableDensity α y₀) / δ ^ 2) * (((n : ℝ) + 2) / (n : ℝ) ^ 2) := by
    have h1 := norm_integral_le_integral_norm
      (f := fun u : ℝ ↦ gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀))
      (μ := volume.restrict (Set.Ioi 0))
    have h2 :
        (∫ u in Set.Ioi (0 : ℝ),
            ‖gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀)‖) ≤
          ∫ u in Set.Ioi (0 : ℝ),
            ((ε * posStableDensity α y₀ / 2) * gammaWeight n u +
              ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hi_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hpt u hu
    have h3 :
        (∫ u in Set.Ioi (0 : ℝ),
            ((ε * posStableDensity α y₀ / 2) * gammaWeight n u +
              ((M + posStableDensity α y₀) / δ ^ 2) * ((u - 1) ^ 2 * gammaWeight n u))) =
          (ε * posStableDensity α y₀ / 2) * 1 +
            ((M + posStableDensity α y₀) / δ ^ 2) * (((n : ℝ) + 2) / (n : ℝ) ^ 2) := by
      rw [integral_add (hi_g.const_mul _) (hi_sq.const_mul _), integral_const_mul,
        integral_const_mul, setIntegral_gammaWeight hn1,
        setIntegral_sub_one_sq_mul_gammaWeight hn1]
    exact (h1.trans h2).trans_eq h3
  have hterm2 :
      ((M + posStableDensity α y₀) / δ ^ 2) * (((n : ℝ) + 2) / (n : ℝ) ^ 2) <
        ε * posStableDensity α y₀ / 2 := by
    have hmul := mul_lt_mul_of_pos_left hN_n
      (div_pos (by linarith : 0 < M + posStableDensity α y₀) (sq_pos_of_pos hδ_pos))
    have hval : ((M + posStableDensity α y₀) / δ ^ 2) *
        (ε * posStableDensity α y₀ * δ ^ 2 / (2 * (M + posStableDensity α y₀))) =
        ε * posStableDensity α y₀ / 2 := by
      field_simp [hδ_pos.ne', (by linarith : M + posStableDensity α y₀ ≠ 0)]
    rwa [hval] at hmul
  have htot :
      |∫ u in Set.Ioi (0 : ℝ),
          gammaWeight n u * (posStableDensity α (u * y₀) - posStableDensity α y₀)| <
        ε * posStableDensity α y₀ := by
    linarith
  have hfin := mul_lt_mul_of_pos_left htot (inv_pos.mpr hf_pos)
  have hcancel : (posStableDensity α y₀)⁻¹ * (ε * posStableDensity α y₀) = ε := by
    field_simp [hf_pos.ne']
  exact hfin.trans_eq hcancel

private lemma integral_nbNormalizer_div_dStar_mul_sml {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn
        (fun t : ℝ ↦ (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n) *
          scaledMittagLefflerPDFReal α θ t) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ),
          (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n) *
            scaledMittagLefflerPDFReal α θ t =
        Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθn_pos : 0 < (n : ℝ) + θ := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hθ1_pos : 0 < θ + 1 := by linarith
  have hθα1_pos : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  set C : ℝ := Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)
  have hC_pos : 0 < C := div_pos (Real.Gamma_pos_of_pos hθ1_pos) (Real.Gamma_pos_of_pos hθα1_pos)
  let g : ℝ → ℝ := fun t ↦
    (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n) * scaledMittagLefflerPDFReal α θ t
  have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := by
    intro t (ht : 0 < t)
    have hB : 0 < nbNormalizer α (t * (n : ℝ) ^ α) n :=
      nbNormalizer_pos_of_pos hα0 hα1 (mul_pos ht (Real.rpow_pos_of_pos hn_pos α)) hn
    have hd : 0 < dStar α t n := dStar_pos hα0 hα1 ht n
    have hs : 0 ≤ scaledMittagLefflerPDFReal α θ t :=
      scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
    exact mul_nonneg (div_nonneg hB.le hd.le) hs
  have hg_meas : Measurable g := by
    refine Measurable.mul (Measurable.div ?_ ?_) (measurable_scaledMittagLefflerPDFReal α θ)
    · simp_rw [nbNormalizer_def]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      fun_prop
    · unfold dStar
      have h1 : Measurable (fun t : ℝ ↦ posStableDensity α (t ^ (-(1 / α)))) :=
        (measurable_posStableDensity α).comp (measurable_id.pow_const _)
      fun_prop
  have hlint_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) =
        ENNReal.ofReal (Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)) := by
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g t) =
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α))) *
              (scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α))))) := by
      intro t (ht : 0 < t)
      have hc : 0 < t ^ (-(1 / α)) := Real.rpow_pos_of_pos ht _
      have hf_pos : 0 < posStableDensity α (t ^ (-(1 / α))) :=
        (posStableDensity_pos_iff hα0 hα1).mpr hc
      have hs_nn : 0 ≤ scaledMittagLefflerPDFReal α θ t :=
        scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
      have hfactor_nn :
          0 ≤ scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α))) :=
        div_nonneg hs_nn hf_pos.le
      have hrew : g t =
          (scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α)))) *
            ∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α))) := by
        dsimp only [g]
        rw [nbNormalizer_div_dStar_eq hα0 hα1 ht hn]
        ring
      rw [hrew, ENNReal.ofReal_mul hfactor_nn]
      obtain ⟨M, _, hM⟩ := posStableDensity_bdd hα0 hα1
      have hi_g : IntegrableOn (fun u : ℝ ↦ gammaWeight n u) (Set.Ioi 0) volume := by
        have hi0 := integrableOn_pow_mul_exp_neg_mul (m := n) hn
        refine MeasureTheory.IntegrableOn.congr_fun
          (hi0.const_mul ((n : ℝ) ^ (n + 1) / (n ! : ℝ))) ?_ measurableSet_Ioi
        intro u _
        simp only [gammaWeight, mul_assoc]
      have hi_gf :
          IntegrableOn (fun u : ℝ ↦ gammaWeight n u * posStableDensity α (u * t ^ (-(1 / α))))
            (Set.Ioi 0) volume := by
        refine (hi_g.const_mul M).mono' ?_ ?_
        · have hm1 : Measurable (fun u : ℝ ↦ gammaWeight n u) := by unfold gammaWeight; fun_prop
          have hm2 : Measurable (fun u : ℝ ↦ posStableDensity α (u * t ^ (-(1 / α)))) :=
            (measurable_posStableDensity α).comp (measurable_id.mul measurable_const)
          exact (hm1.mul hm2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaWeight_nonneg n hu.le),
            abs_of_nonneg (posStableDensity_nonneg α _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM _) (gammaWeight_nonneg n hu.le)
      rw [ofReal_integral_eq_lintegral_ofReal hi_gf
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (gammaWeight_nonneg n (mem_Ioi.mp hu).le) (posStableDensity_nonneg α _))]
      rw [← lintegral_const_mul _ (Measurable.ennreal_ofReal (by
        have h1 : Measurable (fun u : ℝ ↦ posStableDensity α (u * t ^ (-(1 / α)))) :=
          (measurable_posStableDensity α).comp (measurable_id.mul continuous_const.measurable)
        have h2 : Measurable (fun u : ℝ ↦ gammaWeight n u) := by
          unfold gammaWeight; fun_prop
        exact h2.mul h1))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul hfactor_nn]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (gammaWeight n p.2 * posStableDensity α (p.2 * p.1 ^ (-(1 / α))) *
        (scaledMittagLefflerPDFReal α θ p.1 / posStableDensity α (p.1 ^ (-(1 / α)))))
    have hΦ_meas : Measurable Φ := by
      refine Measurable.ennreal_ofReal ?_
      have h1 : Measurable (fun p : ℝ × ℝ ↦ gammaWeight n p.2) := by
        unfold gammaWeight; fun_prop
      have h2 : Measurable (fun p : ℝ × ℝ ↦ posStableDensity α (p.2 * p.1 ^ (-(1 / α)))) :=
        (measurable_posStableDensity α).comp (measurable_snd.mul (measurable_fst.pow_const _))
      have h3 : Measurable (fun p : ℝ × ℝ ↦
          scaledMittagLefflerPDFReal α θ p.1 / posStableDensity α (p.1 ^ (-(1 / α)))) :=
        ((measurable_scaledMittagLefflerPDFReal α θ).comp measurable_fst).div
          ((measurable_posStableDensity α).comp (measurable_fst.pow_const _))
      exact (h1.mul h2).mul h3
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    have houter : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫⁻ t in Set.Ioi (0 : ℝ), Φ (t, u)) =
          ENNReal.ofReal (gammaWeight n u * u ^ (θ - 1)) := by
      intro u (hu : 0 < u)
      have hfac_u : ∀ t ∈ Set.Ioi (0 : ℝ),
          Φ (t, u) = ENNReal.ofReal (gammaWeight n u) *
            ENNReal.ofReal (posStableDensity α (u * t ^ (-(1 / α))) *
              (scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α))))) := by
        intro t (ht : 0 < t)
        dsimp only [Φ]
        rw [← ENNReal.ofReal_mul (gammaWeight_nonneg n hu.le)]
        congr 1
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfac_u,
        lintegral_const_mul _ (Measurable.ennreal_ofReal (by
          have h1 : Measurable (fun t : ℝ ↦ posStableDensity α (u * t ^ (-(1 / α)))) :=
            (measurable_posStableDensity α).comp (measurable_const.mul (measurable_id.pow_const _))
          have h2 : Measurable (fun t : ℝ ↦
              scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α)))) :=
            (measurable_scaledMittagLefflerPDFReal α θ).div
              ((measurable_posStableDensity α).comp (measurable_id.pow_const _))
          exact h1.mul h2))]
      let f₁ : ℝ → ℝ := fun y ↦ y ^ (-α)
      let f₁' : ℝ → ℝ := fun y ↦ (-α) * y ^ (-α - 1)
      have hf₁_img : f₁ '' Set.Ioi 0 = Set.Ioi 0 := by
        ext t; simp only [mem_image, mem_Ioi, f₁]; constructor
        · rintro ⟨y, hy, rfl⟩; exact Real.rpow_pos_of_pos hy _
        · intro ht
          refine ⟨t ^ (-(1 / α)), Real.rpow_pos_of_pos ht _, ?_⟩
          rw [← Real.rpow_mul ht.le, neg_mul_neg, one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hf₁_inj : InjOn f₁ (Set.Ioi 0) := by
        intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) heq
        have h1 := congrArg (fun x : ℝ ↦ x ^ (-(1 / α))) heq
        dsimp only [f₁] at h1
        rwa [← Real.rpow_mul hy₁.le, ← Real.rpow_mul hy₂.le, neg_mul_neg,
          mul_one_div_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h1
      have hf₁_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f₁ (f₁' y) (Set.Ioi 0) y := by
        intro y (hy : 0 < y)
        exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).hasDerivWithinAt
      have hsubst1 :
          (∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (posStableDensity α (u * t ^ (-(1 / α))) *
                (scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α)))))) =
            ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (C * (y ^ (-θ) * posStableDensity α (u * y))) := by
        have h_img := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf₁_deriv hf₁_inj
          (fun t : ℝ ↦ ENNReal.ofReal (posStableDensity α (u * t ^ (-(1 / α))) *
            (scaledMittagLefflerPDFReal α θ t / posStableDensity α (t ^ (-(1 / α))))))
        rw [hf₁_img] at h_img
        rw [h_img]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        have habs : ENNReal.ofReal |f₁' y| = ENNReal.ofReal (|-α| * y ^ (-α - 1)) := by
          congr 1; dsimp only [f₁']; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
        have hy_pow : (y ^ (-α)) ^ (-(1 / α)) = y := by
          rw [← Real.rpow_mul hy.le, neg_mul_neg, mul_one_div_cancel hα0.ne', Real.rpow_one]
        have hf_y_pos : 0 < posStableDensity α y := (posStableDensity_pos_iff hα0 hα1).mpr hy
        have hsml_sub :
            (|-α| * y ^ (-α - 1)) * scaledMittagLefflerPDFReal α θ (y ^ (-α)) =
              C * (y ^ (-θ) * posStableDensity α y) := by
          have ht_pos : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy _
          rw [scaledMittagLefflerPDFReal_of_pos α θ ht_pos,
            show (y ^ (-α)) ^ (-(1 / α)) = y from hy_pow,
            ← Real.rpow_mul hy.le,
            show (-α) * ((θ - 1) / α - 1) = -θ + 1 + α by field_simp [hα0.ne']; ring,
            abs_neg, abs_of_pos hα0]
          have hy_mul : y ^ (-α - 1) * y ^ (-θ + 1 + α) = y ^ (-θ) := by
            rw [← Real.rpow_add hy]; congr 1; ring
          calc
            (α * y ^ (-α - 1)) *
                ((Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) * y ^ (-θ + 1 + α) *
                  posStableDensity α y)
              = (α * (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1)))) *
                  ((y ^ (-α - 1) * y ^ (-θ + 1 + α)) * posStableDensity α y) := by ring
            _ = C * (y ^ (-θ) * posStableDensity α y) := by
                rw [hy_mul]
                dsimp only [C]
                field_simp [hα0.ne']
        rw [habs, ← ENNReal.ofReal_mul (by positivity), show f₁ y = y ^ (-α) from rfl, hy_pow]
        congr 1
        calc
          (|-α| * y ^ (-α - 1)) *
              (posStableDensity α (u * y) *
                (scaledMittagLefflerPDFReal α θ (y ^ (-α)) / posStableDensity α y))
            = posStableDensity α (u * y) *
                (((|-α| * y ^ (-α - 1)) * scaledMittagLefflerPDFReal α θ (y ^ (-α))) /
                  posStableDensity α y) := by ring
          _ = C * (y ^ (-θ) * posStableDensity α (u * y)) := by
              rw [hsml_sub]; field_simp [hf_y_pos.ne']
      rw [hsubst1]
      have hsubst2 :
          (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * (y ^ (-θ) * posStableDensity α (u * y)))) =
            ENNReal.ofReal (C * u ^ (θ - 1)) *
              ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (w ^ (-θ) * posStableDensity α w) := by
        let f₂ : ℝ → ℝ := fun y ↦ u * y
        have hf₂_img : f₂ '' Set.Ioi 0 = Set.Ioi 0 := by
          ext w; simp only [mem_image, mem_Ioi, f₂]; constructor
          · rintro ⟨y, hy, rfl⟩; exact mul_pos hu hy
          · intro hw; exact ⟨w / u, div_pos hw hu, mul_div_cancel₀ w hu.ne'⟩
        have hf₂_inj : InjOn f₂ (Set.Ioi 0) :=
          fun _ _ _ _ h ↦ mul_left_cancel₀ hu.ne' h
        have hf₂_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f₂ u (Set.Ioi 0) y := by
          intro y _
          simpa using ((hasDerivAt_id y).const_mul u).hasDerivWithinAt
        have h_img := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf₂_deriv hf₂_inj
          (fun w : ℝ ↦
            ENNReal.ofReal (C * u ^ (θ - 1)) * ENNReal.ofReal (w ^ (-θ) * posStableDensity α w))
        have hm_w : Measurable (fun w : ℝ ↦
            ENNReal.ofReal (w ^ (-θ) * posStableDensity α w)) := by fun_prop
        rw [hf₂_img, lintegral_const_mul _ hm_w] at h_img
        rw [h_img]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rw [abs_of_pos hu, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * u ^ (θ - 1)),
          ← ENNReal.ofReal_mul hu.le]
        congr 1
        dsimp only [f₂]
        have hu_pow : u ^ (-θ) * u ^ θ = 1 := by
          rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
        rw [Real.mul_rpow hu.le hy.le]
        calc
          C * (y ^ (-θ) * posStableDensity α (u * y))
            = C * ((u ^ (θ - 1) * u) * u ^ (-θ)) * (y ^ (-θ) * posStableDensity α (u * y)) := by
                rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne', mul_comm (u ^ θ),
                  hu_pow, mul_one]
          _ = u * (C * u ^ (θ - 1) * (u ^ (-θ) * y ^ (-θ) * posStableDensity α (u * y))) := by
                ring
      rw [hsubst2]
      have hint_w :
          (∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (w ^ (-θ) * posStableDensity α w)) =
            ENNReal.ofReal C⁻¹ := by
        have hi_w := integrableOn_rpow_neg_mul_posStableDensity hα0 hα1 hθ
        have heq_w := integral_rpow_neg_mul_posStableDensity hα0 hα1 hθ
        rw [← ofReal_integral_eq_lintegral_ofReal hi_w
          (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦
            mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hw).le _) (posStableDensity_nonneg α w)),
          heq_w]
        congr 1
        dsimp only [C]
        rw [inv_div]
      rw [hint_w, ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm (u ^ (θ - 1)),
        ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul,
        ← ENNReal.ofReal_mul (gammaWeight_nonneg n hu.le)]
    rw [setLIntegral_congr_fun measurableSet_Ioi houter]
    have hi_fin :
        IntegrableOn (fun u : ℝ ↦ gammaWeight n u * u ^ (θ - 1)) (Set.Ioi 0) volume := by
      have hgam : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ (((n : ℝ) + θ) - 1))
          (Set.Ioi 0) volume :=
        Real.GammaIntegral_convergent hθn_pos
      have hcomp :
          IntegrableOn
            (fun u : ℝ ↦ Real.exp (-((n : ℝ) * u)) * ((n : ℝ) * u) ^ (((n : ℝ) + θ) - 1))
            (Set.Ioi 0) volume := by
        rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun v : ℝ ↦ Real.exp (-v) * v ^ (((n : ℝ) + θ) - 1)) 0 hn_pos, mul_zero]
        exact hgam
      refine MeasureTheory.IntegrableOn.congr_fun
        (hcomp.const_mul ((n : ℝ) ^ (n + 1) / (n ! : ℝ) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1))))
        ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      dsimp only [gammaWeight]
      rw [Real.mul_rpow hn_pos.le hu.le, ← Real.rpow_natCast u n]
      have hexp1 : (n : ℝ) + (θ - 1) = (n : ℝ) + θ - 1 := by ring
      have hexp2 : -(((n : ℝ) + θ) - 1) + (((n : ℝ) + θ) - 1) = 0 := by ring
      calc
        ((n : ℝ) ^ (n + 1) / (n ! : ℝ) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1))) *
            (Real.exp (-((n : ℝ) * u)) * ((n : ℝ) ^ ((n : ℝ) + θ - 1) * u ^ ((n : ℝ) + θ - 1)))
          = ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
              ((n : ℝ) ^ (-(((n : ℝ) + θ) - 1)) * (n : ℝ) ^ ((n : ℝ) + θ - 1)) *
              Real.exp (-((n : ℝ) * u)) * u ^ ((n : ℝ) + θ - 1) := by ring
        _ = ((n : ℝ) ^ (n + 1) / (n ! : ℝ)) *
              Real.exp (-((n : ℝ) * u)) * (u ^ (n : ℝ) * u ^ (θ - 1)) := by
              rw [← Real.rpow_add hn_pos, hexp2, Real.rpow_zero, mul_one,
                ← Real.rpow_add hu, hexp1]
        _ = (n : ℝ) ^ (n + 1) / (n ! : ℝ) * u ^ (n : ℝ) *
              Real.exp (-((n : ℝ) * u)) * u ^ (θ - 1) := by ring
    have heq_fin :
        (∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * u ^ (θ - 1)) =
          Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ) := by
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ v ^ ((n : ℝ) + θ - 1) * Real.exp (-v)) 0 hn_pos
      simp only [mul_zero] at hcomp
      have hgam :
          ∫ v in Set.Ioi (0 : ℝ), v ^ ((n : ℝ) + θ - 1) * Real.exp (-v) =
            Real.Gamma ((n : ℝ) + θ) := by
        rw [Real.Gamma_eq_integral hθn_pos]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
      have hfun1 :
          (∫ u in Set.Ioi (0 : ℝ), gammaWeight n u * u ^ (θ - 1)) =
            ((n : ℝ) ^ (n + 1) / (n ! : ℝ) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1))) *
              ∫ u in Set.Ioi (0 : ℝ),
                ((n : ℝ) * u) ^ ((n : ℝ) + θ - 1) * Real.exp (-((n : ℝ) * u)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        dsimp only [gammaWeight]
        rw [Real.mul_rpow hn_pos.le hu.le, ← Real.rpow_natCast u n]
        have hexp1 : (n : ℝ) + (θ - 1) = (n : ℝ) + θ - 1 := by ring
        have hexp2 : -(((n : ℝ) + θ) - 1) + ((n : ℝ) + θ - 1) = 0 := by ring
        calc
          (n : ℝ) ^ (n + 1) / (n ! : ℝ) * u ^ (n : ℝ) * Real.exp (-((n : ℝ) * u)) * u ^ (θ - 1)
            = (n : ℝ) ^ (n + 1) / (n ! : ℝ) * (u ^ (n : ℝ) * u ^ (θ - 1)) *
                Real.exp (-((n : ℝ) * u)) := by ring
          _ = (n : ℝ) ^ (n + 1) / (n ! : ℝ) * u ^ ((n : ℝ) + θ - 1) *
                Real.exp (-((n : ℝ) * u)) := by rw [← Real.rpow_add hu, hexp1]
          _ = (n : ℝ) ^ (n + 1) / (n ! : ℝ) *
                ((n : ℝ) ^ (-(((n : ℝ) + θ) - 1)) * (n : ℝ) ^ ((n : ℝ) + θ - 1)) *
                u ^ ((n : ℝ) + θ - 1) * Real.exp (-((n : ℝ) * u)) := by
                rw [← Real.rpow_add hn_pos, hexp2, Real.rpow_zero, mul_one]
          _ = ((n : ℝ) ^ (n + 1) / (n ! : ℝ) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1))) *
                ((n : ℝ) ^ ((n : ℝ) + θ - 1) * u ^ ((n : ℝ) + θ - 1) *
                  Real.exp (-((n : ℝ) * u))) := by ring
      rw [hfun1, hcomp, smul_eq_mul, hgam]
      have hfac_gam : (n ! : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
        rw [← Real.Gamma_nat_eq_factorial n, Real.Gamma_add_one hn_pos.ne']
      have hpow_simpl :
          (n : ℝ) ^ (n + 1) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1)) * (n : ℝ)⁻¹ =
            (n : ℝ) * ((n : ℝ) ^ θ)⁻¹ := by
        rw [← Real.rpow_natCast (n : ℝ) (n + 1), ← Real.rpow_neg_one (n : ℝ),
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        push_cast
        ring
      have hΓn_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
      have hnt_ne : (n : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hn_pos θ).ne'
      rw [hfac_gam]
      calc
        ((n : ℝ) ^ (n + 1) / ((n : ℝ) * Real.Gamma (n : ℝ)) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1))) *
            ((n : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + θ))
          = (((n : ℝ) ^ (n + 1) * (n : ℝ) ^ (-(((n : ℝ) + θ) - 1)) * (n : ℝ)⁻¹) /
              ((n : ℝ) * Real.Gamma (n : ℝ))) * Real.Gamma ((n : ℝ) + θ) := by ring
        _ = (((n : ℝ) * ((n : ℝ) ^ θ)⁻¹) / ((n : ℝ) * Real.Gamma (n : ℝ))) *
              Real.Gamma ((n : ℝ) + θ) := by rw [hpow_simpl]
        _ = Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ) := by
              field_simp [hn_pos.ne', hΓn_ne, hnt_ne]
    rw [← ofReal_integral_eq_lintegral_ofReal hi_fin
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (gammaWeight_nonneg n (mem_Ioi.mp hu).le)
            (Real.rpow_nonneg (mem_Ioi.mp hu).le _)),
      heq_fin]
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq_norm :
        (∫⁻ t in Set.Ioi (0 : ℝ), ‖g t‖ₑ) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.eNorm_eq_ofReal (hg_nonneg t ht)
    rw [heq_norm, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  have hgam_pos : 0 < Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ) :=
    div_pos (Real.Gamma_pos_of_pos hθn_pos)
      (mul_pos (Real.Gamma_pos_of_pos hn_pos) (Real.rpow_pos_of_pos hn_pos θ))
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg)) hgam_pos.le,
    ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg)]
  exact hlint_eq

/-- $L^1$ Scheffé convergence of the normalizer ratio:
$$\int_0^\infty \left|\frac{d_n(t)}{d_n^*(t)} - 1\right| f_{S_{\alpha,\theta}}(t)\,dt
  \longrightarrow 0 \qquad (n \to \infty).$$ -/
theorem tendsto_integral_abs_sub_dStar {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ t in Set.Ioi (0 : ℝ),
        |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
          scaledMittagLefflerPDFReal α θ t)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℕ → ℝ → ℝ := fun n t ↦
    if 1 ≤ n then
      (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n) * scaledMittagLefflerPDFReal α θ t
    else scaledMittagLefflerPDFReal α θ t
  let g : ℝ → ℝ := fun t ↦ scaledMittagLefflerPDFReal α θ t
  have hf_int : ∀ n : ℕ, Integrable (f n) μ := by
    intro n
    change IntegrableOn (f n) (Set.Ioi 0) volume
    by_cases hn : 1 ≤ n
    · refine (integral_nbNormalizer_div_dStar_mul_sml hα0 hα1 hθ hn).1.congr_fun ?_
        measurableSet_Ioi
      intro t _
      simp [f, hn]
    · refine (integrable_scaledMittagLefflerPDFReal hα0 hα1 hθ).integrableOn.congr_fun ?_
        measurableSet_Ioi
      intro t _
      simp [f, hn]
  have hg_int : Integrable g μ :=
    (integrable_scaledMittagLefflerPDFReal hα0 hα1 hθ).integrableOn
  have hf_nn : ∀ n : ℕ, 0 ≤ᵐ[μ] f n := by
    intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [f, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB := nbNormalizer_pos_of_pos hα0 hα1 (mul_pos ht (Real.rpow_pos_of_pos hn_pos α)) hn
      have hd := dStar_pos hα0 hα1 ht n
      have hs := scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
      exact mul_nonneg (div_nonneg hB.le hd.le) hs
    · simp only [f, hn, ↓reduceIte]
      exact scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
  have hg_nn : 0 ≤ᵐ[μ] g :=
    ae_of_all _ fun t ↦ scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
  have hlim_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpt := (tendsto_nbNormalizer_div_dStar hα0 hα1 ht).mul_const
      (scaledMittagLefflerPDFReal α θ t)
    rw [one_mul] at hpt
    refine hpt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [f, hn]
  have hint_lim : Tendsto (fun n ↦ ∫ t, f n t ∂μ) atTop (𝓝 (∫ t, g t ∂μ)) := by
    have hgam := tendsto_gamma_add_div_gamma_mul_rpow θ
    have h_eq : ∫ t, g t ∂μ = 1 := integral_scaledMittagLefflerPDFReal_Ioi hα0 hα1 hθ
    rw [h_eq]
    refine hgam.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [f, hn, ↓reduceIte]
    exact (integral_nbNormalizer_div_dStar_mul_sml hα0 hα1 hθ hn).2.symm
  have hscheffe :=
    MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae hf_int hg_int hf_nn hg_nn hlim_ae hint_lim
  refine hscheffe.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [f, g, hn, ↓reduceIte]
  rw [← sub_one_mul, abs_mul, abs_of_nonneg (scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t)]

end

end Papers.arxiv_2111_02731
