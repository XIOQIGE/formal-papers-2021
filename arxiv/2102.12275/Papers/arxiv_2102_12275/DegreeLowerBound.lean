module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.CurvatureAsymptotics
public import Papers.arxiv_2102_12275.Defs
public import Papers.arxiv_2102_12275.DegreeUpperBound

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Degree and Factorization of `P(\xi, t)` for `arXiv:2102.12275v1`

This module formalizes Section 6 (`\label{L:below}`) of Mark Agranovsky's paper
*"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`), proved under
standard Lean axioms.

## Main declarations

- `even_of_hasRadicalPolynomialChords`: evenness of the radical order $m$ from $\sqrt{t}$ chord
  asymptotics at a Morse extremal boundary point.
- `lemma_below_good`: exact degree $m$ and factorization
  $P(\xi, t) = c(\xi)(\rho_+(\xi) - t)^{m/2}(t - \rho_-(\xi))^{m/2}$ at non-exceptional
  directions $\xi \in S^1$.
- `exists_seq_sphere_tendsto_notMem`: approximation of any unit vector $\xi_0 \in S^1$ by unit
  vectors avoiding any finite bad set.
- `lemma_below`: global factorization and exact degree $\deg_t P(\xi, t) = m$ for all
  $\xi \in S^1$ (`\label{L:below}`).
-/

public section

namespace Papers.arxiv_2102_12275

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped InnerProductSpace Polynomial RealInnerProductSpace Topology

/-! ### 1. Root-Multiplicity Extraction from `√t` Asymptotics -/

section RootMultiplicity

private lemma pow_root_multiplicity_of_tendsto_div_sqrt
    {m : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0) {a c : ℝ} (hc : 0 < c)
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ^ m = P.eval (a + t))
    (htend : Tendsto (fun t ↦ f t / Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Even m ∧ P.rootMultiplicity a = m / 2 ∧ (Polynomial.X - Polynomial.C a) ^ (m / 2) ∣ P := by
  let k : ℕ := P.rootMultiplicity a
  obtain ⟨R, hPR⟩ := Polynomial.pow_rootMultiplicity_dvd P a
  have hRa_ne : R.eval a ≠ 0 := by
    intro hRa0
    obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hRa0
    have hdvd : (Polynomial.X - Polynomial.C a) ^ (k + 1) ∣ P := by
      refine ⟨S, ?_⟩
      rw [hPR, hRS, pow_succ]
      ring
    have hle : k + 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd
    omega
  have htend_pow : Tendsto (fun t ↦ (f t / Real.sqrt t) ^ m) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ m)) :=
    htend.pow m
  let α : ℝ := (k : ℝ) - (m : ℝ) / 2
  have hev_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (f t / Real.sqrt t) ^ m = t ^ α * R.eval (a + t) := by
    filter_upwards [heq, self_mem_nhdsWithin] with t hft ht_pos
    rw [Set.mem_Ioi] at ht_pos
    have hsqrt_pow : Real.sqrt t ^ m = t ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1; ring
    have hP_eval : P.eval (a + t) = t ^ (k : ℝ) * R.eval (a + t) := by
      rw [hPR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left, Real.rpow_natCast]
    rw [div_pow, hft, hP_eval, hsqrt_pow, mul_div_right_comm, ← Real.rpow_sub ht_pos]
  have htend_prod : Tendsto (fun t : ℝ ↦ t ^ α * R.eval (a + t)) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ m)) :=
    htend_pow.congr' hev_eq
  have htend_R : Tendsto (fun t : ℝ ↦ R.eval (a + t)) (𝓝[>] (0 : ℝ)) (𝓝 (R.eval a)) := by
    have hc_at : ContinuousAt (fun t : ℝ ↦ R.eval (a + t)) 0 :=
      R.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)
    simpa only [add_zero] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ m / R.eval a)) := by
    have hdiv := htend_prod.div htend_R hRa_ne
    refine hdiv.congr' ?_
    filter_upwards [htend_R.eventually_ne hRa_ne] with t htR
    exact mul_div_cancel_right₀ (t ^ α) htR
  have hL_ne : c ^ m / R.eval a ≠ 0 := div_ne_zero (pow_ne_zero m hc.ne') hRa_ne
  have hα_eq : α = 0 := by
    rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
    · exfalso
      have htend_top : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) atTop := by
        have htop : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (-α)) (𝓝[>] (0 : ℝ)) atTop :=
          (tendsto_rpow_atTop (by linarith)).comp tendsto_inv_nhdsGT_zero
        refine htop.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht_pos
        rw [Set.mem_Ioi] at ht_pos
        rw [Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le, inv_inv]
      exact not_tendsto_nhds_of_tendsto_atTop htend_top _ htend_rpow
    · exact hα_zero
    · exfalso
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)
      have htend_zero : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ α)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        rwa [Real.zero_rpow hα_pos.ne'] at h0
      exact hL_ne (tendsto_nhds_unique htend_rpow htend_zero)
  have hm_eq : 2 * k = m := by
    have hreal : (k : ℝ) = (m : ℝ) / 2 := sub_eq_zero.mp hα_eq
    have h2 : ((2 * k : ℕ) : ℝ) = (m : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  refine ⟨⟨k, by omega⟩, by omega, ?_⟩
  rw [show m / 2 = k by omega]
  exact Polynomial.pow_rootMultiplicity_dvd P a

private lemma pow_root_multiplicity_of_tendsto_div_sqrt_sub
    {m : ℕ} {f : ℝ → ℝ} {P : ℝ[X]} (hP : P ≠ 0) {b c : ℝ} (hc : 0 < c)
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ^ m = P.eval (b - t))
    (htend : Tendsto (fun t ↦ f t / Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Even m ∧ (Polynomial.C b - Polynomial.X) ^ (m / 2) ∣ P := by
  let Q : ℝ[X] := P.comp (Polynomial.C b - Polynomial.X)
  have hQP : Q.comp (Polynomial.C b - Polynomial.X) = P := by
    dsimp [Q]
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
      sub_sub_cancel, Polynomial.comp_X]
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hP (by rw [← hQP, hQ0, Polynomial.zero_comp])
  have heqQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ^ m = Q.eval (0 + t) := by
    filter_upwards [heq] with t hft
    rw [hft, zero_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
  obtain ⟨hm_even, _, S, hQS⟩ :=
    pow_root_multiplicity_of_tendsto_div_sqrt hQ_ne hc heqQ htend
  refine ⟨hm_even, S.comp (Polynomial.C b - Polynomial.X), ?_⟩
  conv_lhs => rw [← hQP, hQS]
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, map_zero, sub_zero]

end RootMultiplicity

/-! ### 2. Evenness of `m` and Good-Direction Factorization -/

section GoodDirections

/-- Under `IsConvexBody K`, `IsSmoothSemiAlgebraicBoundary K`, and
`HasRadicalPolynomialChords K m`, the order `m` is necessarily even. -/
theorem even_of_hasRadicalPolynomialChords {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    {m : ℕ} (hRad : HasRadicalPolynomialChords K m) :
    Even m := by
  obtain ⟨Q, hQ_irr, hQ_zero, hQ_grad⟩ := isSmoothSemiAlgebraicBoundary_iff.mp hSmooth
  let E_morse : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ | ‖ξ‖ = 1 ∧ ∃ p ∈ frontier K,
      (⟪p, ξ⟫_ℝ = rhoNeg K ξ ∨ ⟪p, ξ⟫_ℝ = rhoPos K ξ) ∧
      MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) = 0}
  have hE_fin : E_morse.Finite :=
    finite_exceptional_morse_directions hK Q hQ_irr hQ_zero hQ_grad
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [γ, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ θ)]
  have hγ_inj : Set.InjOn γ (Ioo (-1 : ℝ) 1) := fun θ₁ h₁ θ₂ h₂ h_eq ↦ by
    have hs : Real.sin θ₁ = Real.sin θ₂ := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h_eq
      simpa [γ] using h1
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    exact Real.injOn_sin ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hs
  have hpre_fin : (Ioo (-1 : ℝ) 1 ∩ γ ⁻¹' E_morse).Finite :=
    Set.Finite.of_finite_image (hE_fin.subset (image_subset_iff.mpr fun _ h ↦ h.2))
      (hγ_inj.mono inter_subset_left)
  obtain ⟨θ, hθ_Ioo, hθ_not⟩ :=
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff hpre_fin).nonempty
  have hξ : ‖γ θ‖ = 1 := hγ_norm θ
  have hξ_ne : γ θ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hξ_not : γ θ ∉ E_morse := fun hm ↦ hθ_not ⟨hθ_Ioo, hm⟩
  obtain ⟨P, hP_ne, hP⟩ := hRad.exists_poly_planarChordLength_Ioo hK hξ
  obtain ⟨p, hp_fr, hp_in⟩ := exists_mem_frontier_inner_eq_rhoNeg hK hξ_ne
  have hp_curv : MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) ≠ 0 :=
    fun h0 ↦ hξ_not ⟨hξ, p, hp_fr, Or.inl hp_in, h0⟩
  obtain ⟨c, hc, htend⟩ := tendsto_planarChordLength_div_sqrt_rhoNeg hK Q hQ_zero hQ_grad
    hξ hp_fr hp_in hp_curv
  have hlt : rhoNeg K (γ θ) < rhoPos K (γ θ) := rhoNeg_lt_rhoPos hK hξ_ne
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      planarChordLength K (γ θ) (rhoNeg K (γ θ) + t) ^ m = P.eval (rhoNeg K (γ θ) + t) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨rhoPos K (γ θ) - rhoNeg K (γ θ), sub_pos.mpr hlt, fun t ht_ball ht_pos ↦ ?_⟩
    rw [Set.mem_Ioi] at ht_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_ball
    exact hP (rhoNeg K (γ θ) + t) ⟨by linarith, by linarith⟩
  exact (pow_root_multiplicity_of_tendsto_div_sqrt hP_ne hc heq htend).1

private lemma natDegree_C_mul_sub_X_pow_mul_X_sub_C_pow
    {c a b : ℝ} (hc : c ≠ 0) (k : ℕ) :
    (Polynomial.C c * (Polynomial.C b - Polynomial.X) ^ k *
      (Polynomial.X - Polynomial.C a) ^ k).natDegree = 2 * k := by
  have hA_monic : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
  have hB_eq : Polynomial.C b - Polynomial.X = -(Polynomial.X - Polynomial.C b) := by ring
  have hB_ne : Polynomial.C b - Polynomial.X ≠ 0 := by
    rw [hB_eq, neg_ne_zero]
    exact (Polynomial.monic_X_sub_C b).ne_zero
  have hBk_ne : (Polynomial.C b - Polynomial.X) ^ k ≠ 0 := pow_ne_zero k hB_ne
  have hAk_ne : (Polynomial.X - Polynomial.C a) ^ k ≠ 0 := (hA_monic.pow k).ne_zero
  have hB_deg : (Polynomial.C b - Polynomial.X).natDegree = 1 := by
    rw [hB_eq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hA_deg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  rw [mul_assoc, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_mul hBk_ne hAk_ne,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, hB_deg, hA_deg]
  ring

/-- Good-direction factorization: if $\xi \in S^1$ avoids non-Morse support points of $Q$ and
$P$ agrees with $A_K(\xi, \cdot)^m$ on $(\rho_-(\xi), \rho_+(\xi))$ with $\deg P \le m$, then
$m$ is even, $\deg P = m$, and
$P(t) = c (\rho_+(\xi) - t)^{m/2} (t - \rho_-(\xi))^{m/2}$ for some $c > 0$. -/
theorem lemma_below_good {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {m : ℕ} {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    (hMorse : ∀ p ∈ frontier K, ⟪p, ξ⟫_ℝ = rhoNeg K ξ ∨ ⟪p, ξ⟫_ℝ = rhoPos K ξ →
      MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) ≠ 0)
    {P : ℝ[X]}
    (hP : ∀ t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ), planarChordLength K ξ t ^ m = P.eval t)
    (hP_deg : P.natDegree ≤ m) :
    Even m ∧ P.natDegree = m ∧
      ∃ c : ℝ, 0 < c ∧
        P = Polynomial.C c *
          (Polynomial.C (rhoPos K ξ) - Polynomial.X) ^ (m / 2) *
          (Polynomial.X - Polynomial.C (rhoNeg K ξ)) ^ (m / 2) := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hlt : rhoNeg K ξ < rhoPos K ξ := rhoNeg_lt_rhoPos hK hξ_ne
  let t₀ : ℝ := (rhoNeg K ξ + rhoPos K ξ) / 2
  have ht₀ : t₀ ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ) :=
    ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hPt₀_pos : 0 < P.eval t₀ := by
    rw [← hP t₀ ht₀]
    exact pow_pos (planarChordLength_pos hK hξ ht₀) m
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hPt₀_pos
    exact lt_irrefl 0 hPt₀_pos
  obtain ⟨p_neg, hp_neg_fr, hp_neg_in⟩ := exists_mem_frontier_inner_eq_rhoNeg hK hξ_ne
  obtain ⟨p_pos, hp_pos_fr, hp_pos_in⟩ := exists_mem_frontier_inner_eq_rhoPos hK hξ_ne
  have hp_neg_curv : MvPolynomial.eval (WithLp.ofLp p_neg) (curvaturePoly Q) ≠ 0 :=
    hMorse p_neg hp_neg_fr (Or.inl hp_neg_in)
  have hp_pos_curv : MvPolynomial.eval (WithLp.ofLp p_pos) (curvaturePoly Q) ≠ 0 :=
    hMorse p_pos hp_pos_fr (Or.inr hp_pos_in)
  obtain ⟨c_neg, hc_neg, htend_neg⟩ :=
    tendsto_planarChordLength_div_sqrt_rhoNeg hK Q hQ_zero hQ_grad hξ hp_neg_fr hp_neg_in
      hp_neg_curv
  obtain ⟨c_pos, hc_pos, htend_pos⟩ :=
    tendsto_planarChordLength_div_sqrt_rhoPos hK Q hQ_zero hQ_grad hξ hp_pos_fr hp_pos_in
      hp_pos_curv
  have heq_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      planarChordLength K ξ (rhoNeg K ξ + t) ^ m = P.eval (rhoNeg K ξ + t) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨rhoPos K ξ - rhoNeg K ξ, sub_pos.mpr hlt, fun t ht_ball ht_pos ↦ ?_⟩
    rw [Set.mem_Ioi] at ht_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_ball
    exact hP (rhoNeg K ξ + t) ⟨by linarith, by linarith⟩
  have heq_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      planarChordLength K ξ (rhoPos K ξ - t) ^ m = P.eval (rhoPos K ξ - t) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨rhoPos K ξ - rhoNeg K ξ, sub_pos.mpr hlt, fun t ht_ball ht_pos ↦ ?_⟩
    rw [Set.mem_Ioi] at ht_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_ball
    exact hP (rhoPos K ξ - t) ⟨by linarith, by linarith⟩
  obtain ⟨hm_even, _, hdvd_neg⟩ :=
    pow_root_multiplicity_of_tendsto_div_sqrt hP_ne hc_neg heq_neg htend_neg
  obtain ⟨_, hdvd_pos⟩ :=
    pow_root_multiplicity_of_tendsto_div_sqrt_sub hP_ne hc_pos heq_pos htend_pos
  have hcop_lin : IsCoprime (Polynomial.C (rhoPos K ξ) - Polynomial.X)
      (Polynomial.X - Polynomial.C (rhoNeg K ξ)) := by
    have hdiff : rhoPos K ξ - rhoNeg K ξ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    refine ⟨Polynomial.C ((rhoPos K ξ - rhoNeg K ξ)⁻¹),
      Polynomial.C ((rhoPos K ξ - rhoNeg K ξ)⁻¹), ?_⟩
    calc Polynomial.C ((rhoPos K ξ - rhoNeg K ξ)⁻¹) * (Polynomial.C (rhoPos K ξ) - Polynomial.X) +
          Polynomial.C ((rhoPos K ξ - rhoNeg K ξ)⁻¹) *
            (Polynomial.X - Polynomial.C (rhoNeg K ξ))
        = Polynomial.C ((rhoPos K ξ - rhoNeg K ξ)⁻¹) *
            Polynomial.C (rhoPos K ξ - rhoNeg K ξ) := by
          rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  have hcop : IsCoprime ((Polynomial.C (rhoPos K ξ) - Polynomial.X) ^ (m / 2))
      ((Polynomial.X - Polynomial.C (rhoNeg K ξ)) ^ (m / 2)) :=
    hcop_lin.pow
  let D : ℝ[X] := (Polynomial.C (rhoPos K ξ) - Polynomial.X) ^ (m / 2) *
    (Polynomial.X - Polynomial.C (rhoNeg K ξ)) ^ (m / 2)
  obtain ⟨S, hPS⟩ := hcop.mul_dvd hdvd_pos hdvd_neg
  change P = D * S at hPS
  have hm_eq : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even hm_even
  have hD_deg : D.natDegree = m := by
    have h1 := natDegree_C_mul_sub_X_pow_mul_X_sub_C_pow (a := rhoNeg K ξ) (b := rhoPos K ξ)
      one_ne_zero (m / 2)
    simpa [D, hm_eq] using h1
  have hD_ne : D ≠ 0 := by
    intro hD0
    rw [hD0, zero_mul] at hPS
    exact hP_ne hPS
  have hS_ne : S ≠ 0 := fun hS0 ↦ by
    rw [hS0, mul_zero] at hPS
    exact hP_ne hPS
  have hdeg_sum : P.natDegree = m + S.natDegree := by
    rw [hPS, Polynomial.natDegree_mul hD_ne hS_ne, hD_deg]
  have hS_deg : S.natDegree = 0 := by omega
  have hP_deg_eq : P.natDegree = m := by omega
  let c : ℝ := S.coeff 0
  have hS_eq : S = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hS_deg
  have hP_eq : P = Polynomial.C c * (Polynomial.C (rhoPos K ξ) - Polynomial.X) ^ (m / 2) *
      (Polynomial.X - Polynomial.C (rhoNeg K ξ)) ^ (m / 2) := by
    rw [hPS, hS_eq]
    dsimp [D]
    ring
  have hc_pos : 0 < c := by
    have heval : P.eval t₀ = c * (rhoPos K ξ - t₀) ^ (m / 2) * (t₀ - rhoNeg K ξ) ^ (m / 2) := by
      rw [hP_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
    have hpos_prod : 0 < (rhoPos K ξ - t₀) ^ (m / 2) * (t₀ - rhoNeg K ξ) ^ (m / 2) :=
      mul_pos (pow_pos (sub_pos.mpr ht₀.2) _) (pow_pos (sub_pos.mpr ht₀.1) _)
    rw [heval, mul_assoc] at hPt₀_pos
    exact pos_of_mul_pos_left hPt₀_pos hpos_prod.le
  exact ⟨hm_even, hP_deg_eq, c, hc_pos, hP_eq⟩

end GoodDirections

/-! ### 3. Density of Good Directions and Global Factorization (`\label{L:below}`) -/

section GlobalBelow

/-- Given any finite set `Bad` and unit vector `ξ₀ : EuclideanSpace ℝ (Fin 2)`, there is a
sequence `ξs : ℕ → EuclideanSpace ℝ (Fin 2)` on the unit circle avoiding `Bad` and converging to
`ξ₀`. -/
theorem exists_seq_sphere_tendsto_notMem
    {Bad : Set (EuclideanSpace ℝ (Fin 2))} (hBad : Bad.Finite)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    ∃ ξs : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ k : ℕ, ‖ξs k‖ = 1 ∧ ξs k ∉ Bad) ∧ Tendsto ξs atTop (𝓝 ξ₀) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    Real.cos θ • ξ₀ + Real.sin θ • perpUnit2 ξ₀
  have hγ_cont : Continuous γ :=
    (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hγ_zero : γ 0 = ξ₀ := by simp [γ]
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right,
        norm_smul, norm_smul, norm_perpUnit2, hξ₀, RCLike.conj_to_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (γ θ)]
  have hγ_inj : Set.InjOn γ (Ioo (-1 : ℝ) 1) := fun θ₁ h₁ θ₂ h₂ h_eq ↦ by
    have hs : Real.sin θ₁ = Real.sin θ₂ := by
      have h1 := congrArg (fun v ↦ ⟪v, perpUnit2 ξ₀⟫_ℝ) h_eq
      have heval : ∀ θ : ℝ, ⟪γ θ, perpUnit2 ξ₀⟫_ℝ = Real.sin θ := fun θ ↦ by
        dsimp [γ]
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, inner_perpUnit2_right, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, norm_perpUnit2, hξ₀, one_pow, mul_one]
      rwa [heval θ₁, heval θ₂] at h1
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    exact Real.injOn_sin ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hs
  have hpre_fin : (Ioo (-1 : ℝ) 1 ∩ γ ⁻¹' Bad).Finite :=
    Set.Finite.of_finite_image (hBad.subset (image_subset_iff.mpr fun _ h ↦ h.2))
      (hγ_inj.mono inter_subset_left)
  have hex : ∀ k : ℕ, ∃ θ : ℝ, θ ∈ Ioo (-(1 / ((k : ℝ) + 2))) (1 / ((k : ℝ) + 2)) ∧
      γ θ ∉ Bad := fun k ↦ by
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hsub : Ioo (-(1 / ((k : ℝ) + 2))) (1 / ((k : ℝ) + 2)) ⊆ Ioo (-1 : ℝ) 1 :=
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hinf : (Ioo (-(1 / ((k : ℝ) + 2))) (1 / ((k : ℝ) + 2))).Infinite :=
      Set.Ioo_infinite (by linarith)
    obtain ⟨θ, hθ_I, hθ_not⟩ := (hinf.sdiff hpre_fin).nonempty
    exact ⟨θ, hθ_I, fun hmem ↦ hθ_not ⟨hsub hθ_I, hmem⟩⟩
  choose θ hθ_I hθ_not using hex
  have hθ_tend : Tendsto θ atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact ⟨by linarith [(hθ_I k).1], by linarith [(hθ_I k).2]⟩
  refine ⟨fun k ↦ γ (θ k), fun k ↦ ⟨hγ_norm (θ k), hθ_not k⟩, ?_⟩
  have ht := hγ_cont.continuousAt.tendsto.comp hθ_tend
  simpa [Function.comp_def, hγ_zero] using ht

/-- **Lemma (`\label{L:below}`, Section 6 of `arXiv:2102.12275v1`)**:
If a convex body $K \subset \mathbb{R}^2$ has smooth semi-algebraic boundary and
radical-polynomial chords of order $m$, then $m$ is even, and for every direction $\xi \in S^1$,
every polynomial $P$ matching $A_K(\xi, \cdot)^m$ on $(\rho_-(\xi), \rho_+(\xi))$ satisfies
$\deg P = m$ and
$$P(t) = c(\xi) (\rho_+(\xi) - t)^{m/2} (t - \rho_-(\xi))^{m/2}$$
for some constant $c(\xi) > 0$. -/
theorem lemma_below {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    {m : ℕ} (hRad : HasRadicalPolynomialChords K m) :
    Even m ∧
      ∀ {ξ : EuclideanSpace ℝ (Fin 2)}, ‖ξ‖ = 1 →
        ∀ {P : ℝ[X]},
          (∀ t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ), planarChordLength K ξ t ^ m = P.eval t) →
          P.natDegree = m ∧
            ∃ c : ℝ, 0 < c ∧
              P = Polynomial.C c *
                (Polynomial.C (rhoPos K ξ) - Polynomial.X) ^ (m / 2) *
                (Polynomial.X - Polynomial.C (rhoNeg K ξ)) ^ (m / 2) := by
  have hm_even : Even m := even_of_hasRadicalPolynomialChords hK hSmooth hRad
  refine ⟨hm_even, fun {ξ₀} hξ₀ {P₀} hP₀ ↦ ?_⟩
  obtain ⟨Q, hQ_irr, hQ_zero, hQ_grad⟩ := isSmoothSemiAlgebraicBoundary_iff.mp hSmooth
  obtain ⟨E_above, hE_above_fin, hE_above⟩ :=
    lemma_above hK hQ_irr hQ_zero hQ_grad
  let E_morse : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ | ‖ξ‖ = 1 ∧ ∃ p ∈ frontier K,
      (⟪p, ξ⟫_ℝ = rhoNeg K ξ ∨ ⟪p, ξ⟫_ℝ = rhoPos K ξ) ∧
      MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) = 0}
  have hE_morse_fin : E_morse.Finite :=
    finite_exceptional_morse_directions hK Q hQ_irr hQ_zero hQ_grad
  let Bad : Set (EuclideanSpace ℝ (Fin 2)) := E_above ∪ E_morse
  have hBad_fin : Bad.Finite := hE_above_fin.union hE_morse_fin
  obtain ⟨ξs, hξs_good, hξs_tend⟩ := exists_seq_sphere_tendsto_notMem hBad_fin hξ₀
  have hξs_sphere : Tendsto ξs atTop (𝓝[Metric.sphere 0 1] ξ₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hξs_tend, Eventually.of_forall fun k ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using (hξs_good k).1⟩
  have hgood_k : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ t ∈ Ioo (rhoNeg K (ξs k)) (rhoPos K (ξs k)),
        planarChordLength K (ξs k) t ^ m =
          c * (rhoPos K (ξs k) - t) ^ (m / 2) * (t - rhoNeg K (ξs k)) ^ (m / 2) := fun k ↦ by
    have hξk : ‖ξs k‖ = 1 := (hξs_good k).1
    obtain ⟨Pk, _, hPk⟩ := hRad.exists_poly_planarChordLength_Ioo hK hξk
    have hPk_deg : Pk.natDegree ≤ m :=
      hE_above hξk (fun hmem ↦ (hξs_good k).2 (Or.inl hmem)) hPk
    have hMorse_k : ∀ p ∈ frontier K,
        ⟪p, ξs k⟫_ℝ = rhoNeg K (ξs k) ∨ ⟪p, ξs k⟫_ℝ = rhoPos K (ξs k) →
        MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) ≠ 0 :=
      fun p hp_fr hp_in h0 ↦ (hξs_good k).2 (Or.inr ⟨hξk, p, hp_fr, hp_in, h0⟩)
    obtain ⟨_, _, c, hc, hPk_eq⟩ :=
      lemma_below_good hK hQ_zero hQ_grad hξk hMorse_k hPk hPk_deg
    refine ⟨c, hc, fun t ht ↦ ?_⟩
    rw [hPk t ht, hPk_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
  choose ck hck_pos hck_eq using hgood_k
  let a₀ : ℝ := rhoNeg K ξ₀
  let b₀ : ℝ := rhoPos K ξ₀
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀; norm_num at hξ₀
  have hlt₀ : a₀ < b₀ := rhoNeg_lt_rhoPos hK hξ₀_ne
  let t₀ : ℝ := (a₀ + b₀) / 2
  let δ : ℝ := (b₀ - a₀) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ht₀_I : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hI_sub : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo a₀ b₀ := fun t ht ↦ by
    dsimp [t₀, δ] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₀_Ioo : t₀ ∈ Ioo a₀ b₀ := hI_sub ht₀_I
  have hrhoNeg_tend : Tendsto (fun k ↦ rhoNeg K (ξs k)) atTop (𝓝 a₀) :=
    (continuous_rhoNeg hK).continuousAt.tendsto.comp hξs_tend
  have hrhoPos_tend : Tendsto (fun k ↦ rhoPos K (ξs k)) atTop (𝓝 b₀) :=
    (continuous_rhoPos hK).continuousAt.tendsto.comp hξs_tend
  have hev_neg : ∀ᶠ k in atTop, rhoNeg K (ξs k) < t₀ - δ :=
    hrhoNeg_tend.eventually (Iio_mem_nhds (by dsimp [t₀, δ]; linarith))
  have hev_pos : ∀ᶠ k in atTop, t₀ + δ < rhoPos K (ξs k) :=
    hrhoPos_tend.eventually (Ioi_mem_nhds (by dsimp [t₀, δ]; linarith))
  have hev_I_sub : ∀ᶠ k in atTop,
      Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo (rhoNeg K (ξs k)) (rhoPos K (ξs k)) := by
    filter_upwards [hev_neg, hev_pos] with k hk_neg hk_pos t ht
    exact ⟨hk_neg.trans ht.1, ht.2.trans hk_pos⟩
  let denom₀ : ℝ := (b₀ - t₀) ^ (m / 2) * (t₀ - a₀) ^ (m / 2)
  have hdenom₀_pos : 0 < denom₀ :=
    mul_pos (pow_pos (sub_pos.mpr ht₀_Ioo.2) _) (pow_pos (sub_pos.mpr ht₀_Ioo.1) _)
  let c₀ : ℝ := P₀.eval t₀ / denom₀
  have hPt₀_pos : 0 < P₀.eval t₀ := by
    rw [← hP₀ t₀ ht₀_Ioo]
    exact pow_pos (planarChordLength_pos hK hξ₀ ht₀_Ioo) m
  have hc₀_pos : 0 < c₀ := div_pos hPt₀_pos hdenom₀_pos
  have hdenom_tend : Tendsto
      (fun k ↦ (rhoPos K (ξs k) - t₀) ^ (m / 2) * (t₀ - rhoNeg K (ξs k)) ^ (m / 2))
      atTop (𝓝 denom₀) :=
    ((hrhoPos_tend.sub tendsto_const_nhds).pow (m / 2)).mul
      ((tendsto_const_nhds.sub hrhoNeg_tend).pow (m / 2))
  have hlen_t₀_tend : Tendsto (fun k ↦ planarChordLength K (ξs k) t₀ ^ m) atTop
      (𝓝 (P₀.eval t₀)) := by
    rw [← hP₀ t₀ ht₀_Ioo]
    exact ((tendsto_planarChordLength_sphere hK hξ₀ ht₀_Ioo).comp hξs_sphere).pow m
  have hck_tend : Tendsto ck atTop (𝓝 c₀) := by
    have hdiv := hlen_t₀_tend.div hdenom_tend hdenom₀_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [hev_I_sub, hdenom_tend.eventually_ne hdenom₀_pos.ne'] with k hk_sub hk_den
    have heq := hck_eq k t₀ (hk_sub ht₀_I)
    rw [Pi.div_apply, heq, mul_assoc, mul_div_cancel_right₀ _ hk_den]
  let P₁ : ℝ[X] := Polynomial.C c₀ * (Polynomial.C b₀ - Polynomial.X) ^ (m / 2) *
    (Polynomial.X - Polynomial.C a₀) ^ (m / 2)
  have heval_agree : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), P₀.eval t = P₁.eval t := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo a₀ b₀ := hI_sub ht
    have hlim_lhs : Tendsto (fun k ↦ planarChordLength K (ξs k) t ^ m) atTop (𝓝 (P₀.eval t)) := by
      rw [← hP₀ t ht_Ioo]
      exact ((tendsto_planarChordLength_sphere hK hξ₀ ht_Ioo).comp hξs_sphere).pow m
    have hlim_rhs : Tendsto
        (fun k ↦ ck k * (rhoPos K (ξs k) - t) ^ (m / 2) * (t - rhoNeg K (ξs k)) ^ (m / 2))
        atTop (𝓝 (P₁.eval t)) := by
      have hev_p₁ : P₁.eval t = c₀ * (b₀ - t) ^ (m / 2) * (t - a₀) ^ (m / 2) := by
        dsimp [P₁]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hev_p₁]
      exact (hck_tend.mul ((hrhoPos_tend.sub tendsto_const_nhds).pow (m / 2))).mul
        ((tendsto_const_nhds.sub hrhoNeg_tend).pow (m / 2))
    have hlim_lhs' : Tendsto
        (fun k ↦ ck k * (rhoPos K (ξs k) - t) ^ (m / 2) * (t - rhoNeg K (ξs k)) ^ (m / 2))
        atTop (𝓝 (P₀.eval t)) := by
      refine hlim_lhs.congr' ?_
      filter_upwards [hev_I_sub] with k hk_sub
      exact hck_eq k t (hk_sub ht)
    exact tendsto_nhds_unique hlim_lhs' hlim_rhs
  have hinf : Set.Infinite {t : ℝ | P₀.eval t = P₁.eval t} :=
    (Set.Ioo_infinite (by linarith : t₀ - δ < t₀ + δ)).mono fun t ht ↦ heval_agree t ht
  have hP_eq : P₀ = P₁ := Polynomial.eq_of_infinite_eval_eq P₀ P₁ hinf
  have hP_deg : P₀.natDegree = m := by
    rw [hP_eq]
    have h1 := natDegree_C_mul_sub_X_pow_mul_X_sub_C_pow (a := a₀) (b := b₀) hc₀_pos.ne' (m / 2)
    rw [Nat.two_mul_div_two_of_even hm_even] at h1
    exact h1
  exact ⟨hP_deg, c₀, hc₀_pos, hP_eq⟩

end GlobalBelow

end Papers.arxiv_2102_12275
