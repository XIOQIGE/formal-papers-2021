module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.Defs

import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_2103_07174.Instanton
import Papers.arxiv_2103_07174.Minimax
import Papers.arxiv_2103_07174.Pohozaev
import Papers.arxiv_2103_07174.VariationalCalculus
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Normalized Ground States for Critical Kirchhoff Equations

Proves compactness of radial Pohozaev–Palais–Smale sequences on the mass sphere $S_r(c)$ and
establishes the existence of radial normalized ground-state solutions $(u_c, \lambda_c) \in S(c)
\times \mathbb{R}$ for the critical Kirchhoff equation
$-(a + b \|\nabla u\|_2^2) \Delta u = \lambda u + |u|^{p-2} u + u^5$ in $\mathbb{R}^3$ when
$a, b > 0$, $\frac{14}{3} \le p < 6$, and $c > 0$.

## Main declarations

* `isWeakKirchhoffSol_neg`: oddness of the Kirchhoff equation, transferring weak solutions
  $(u, \lambda)$ to $(-u, \lambda)$.
* `exists_radial_normalized_ground_state`: existence of a radial normalized ground state
  $(u, \lambda) \in S_r(c) \times (-\infty, 0)$ belonging to the Pohozaev manifold $V(c)$ and
  attaining $E(u) = \inf_{v \in V(c)} E(v)$.
* `exists_normalized_ground_state`: existence of a normalized ground-state solution
  $(u, \lambda) \in S(c) \times \mathbb{R}$ attaining $E(u) = \inf_{v \in V(c)} E(v)$.
* `exists_ground_state_pair`: existence of an opposite-sign pair of distinct radial normalized
  ground states $(u, \lambda)$ and $(-u, \lambda)$ on $S_r(c)$.
* `exists_normalized_ground_state_example`: concrete intended-domain ground-state existence and
  strict energy positivity at $a = 1$, $b = 1$, $p = 5$, $c = 1$.

## Source correspondence

Corresponds to `arXiv:2103.07174v1`:
* Theorem 1.1 and Eq. (1.3) (`exists_normalized_ground_state`,
  `exists_radial_normalized_ground_state`, `exists_ground_state_pair`)
* Eq. (4.1) (Step 1 constrained Lagrange multiplier extraction)
* Eq. (4.2) and Eqs. (4.3)–(4.4) (Step 2 multiplier identity
  $\lambda c^2 = (\beta_p - 1) \|v\|_p^p$ and negativity $\lambda < 0$)
* Eqs. (4.5) and (4.6) (Step 3 frozen-coefficient weak limit equation and Pohozaev
  decomposition of $J_\lambda(v)$)
* Eqs. (4.7)–(4.11) (Step 3 Brezis–Lieb missing-term splitting, Sobolev system comparison against
  $\gamma^*_c$, and strong $H^1(\mathbb{R}^3)$ convergence)

## Formalization notes

* `main.tex:196` (Lemma 2.1): $V(c) \triangleq \{u \in H : P(u) = 0\}$ omits the mass
  constraint $u \in S(c)$; `pohozaevInfimum` takes the infimum over the repaired Pohozaev manifold
  `pohozaevManifold a b p c = {u ∈ massSphereS c | kirchhoffP a b p u = 0}`.
* `main.tex:599, 627, 701, 705, 707, 710`: display-only typos (`o_n(1)` omitted on line 599;
  $l$ printed for $l^2$ on line 627; lowercase $s$ printed for $S$ on line 707; and $\frac{b}{4}
  A^2$ printed for $\frac{b}{4} A^4$ on both sides of lines 701, 705, 710 before canceling).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma gradient_neg_coe (w : H1R3) :
    TauCeti.W1p.gradient (-w).1 = -TauCeti.W1p.gradient w.1 := by
  rw [Submodule.coe_neg, ← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]

private lemma value_neg_coe (w : H1R3) :
    TauCeti.W1p.value (-w).1 = -TauCeti.W1p.value w.1 := by
  rw [Submodule.coe_neg, TauCeti.W1p.value_neg]

private lemma value_neg_ae (w : H1R3) :
    ∀ᵐ x ∂(volume : Measure R3), TauCeti.W1p.value (-w).1 x = -TauCeti.W1p.value w.1 x := by
  rw [value_neg_coe w]
  exact (ae_eq_top_iff.mp (Lp.coeFn_neg (TauCeti.W1p.value w.1))).mono fun x hx ↦ by
    rw [hx, Pi.neg_apply]

private lemma odd_rpow_eq {p a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ = -a₂) (hb : b₂ = -b₁) :
    |a₁| ^ (p - 2) * a₁ * b₁ = |a₂| ^ (p - 2) * a₂ * b₂ := by
  rw [ha, hb, abs_neg]; ring

private lemma odd_pow5_eq {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ = -a₂) (hb : b₂ = -b₁) :
    a₁ ^ 5 * b₁ = a₂ ^ 5 * b₂ := by
  rw [ha, hb]; ring

private lemma kirchhoff_eq_congr {a b lam g₁ g₂ i₁ i₂ v₁ v₂ p₁ p₂ s₁ s₂ : ℝ}
    (hg : g₁ = g₂) (hi : i₁ = i₂) (hv : v₁ = v₂) (hp : p₁ = p₂) (hs : s₁ = s₂)
    (h : (a + b * g₂) * i₂ = lam * v₂ + p₂ + s₂) :
    (a + b * g₁) * i₁ = lam * v₁ + p₁ + s₁ := by
  rw [hg, hi, hv, hp, hs, h]

/-! ### Oddness symmetry of weak Kirchhoff solutions -/

/-- Evenness of the Kirchhoff equation: if $(u, \lambda)$ is a weak solution in
$H^1(\mathbb{R}^3) \times \mathbb{R}$, then $(-u, \lambda)$ is also a weak solution with the same
multiplier $\lambda$. -/
theorem isWeakKirchhoffSol_neg {a b p : ℝ} {u : H1R3} {lam : ℝ}
    (h : IsWeakKirchhoffSol a b p u lam) :
    IsWeakKirchhoffSol a b p (-u) lam := by
  rw [isWeakKirchhoffSol_def] at h ⊢
  intro phi
  have hneg := h (-phi)
  have hg_neg : ⟪TauCeti.W1p.gradient (-u).1, TauCeti.W1p.gradient phi.1⟫_ℝ =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (-phi).1⟫_ℝ := by
    rw [gradient_neg_coe u, gradient_neg_coe phi, inner_neg_left, inner_neg_right]
  have hv_neg : ⟪TauCeti.W1p.value (-u).1, TauCeti.W1p.value phi.1⟫_ℝ =
      ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value (-phi).1⟫_ℝ := by
    rw [value_neg_coe u, value_neg_coe phi, inner_neg_left, inner_neg_right]
  have hi_p : (∫ x : R3, |TauCeti.W1p.value (-u).1 x| ^ (p - 2) *
        TauCeti.W1p.value (-u).1 x * TauCeti.W1p.value phi.1 x) =
      ∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
        TauCeti.W1p.value u.1 x * TauCeti.W1p.value (-phi).1 x :=
    integral_congr_ae ((value_neg_ae u).mp ((value_neg_ae phi).mono fun _ hpx hux ↦
      odd_rpow_eq hux hpx))
  have hi_5 : (∫ x : R3, (TauCeti.W1p.value (-u).1 x) ^ 5 * TauCeti.W1p.value phi.1 x) =
      ∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value (-phi).1 x :=
    integral_congr_ae ((value_neg_ae u).mp ((value_neg_ae phi).mono fun _ hpx hux ↦
      odd_pow5_eq hux hpx))
  exact kirchhoff_eq_congr (gradNormSq_neg u) hg_neg hv_neg hi_p hi_5 hneg

/-! ### Private analytic and norm helpers for Section 4 -/

private lemma norm_sub_sq_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ := by
  rw [norm_sub_sq_real, real_inner_comm]; ring

private lemma abs_rpow_four_mul_self (s : ℝ) : |s| ^ ((6 : ℝ) - 2) * s = s ^ 5 := by
  rw [show (6 : ℝ) - 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma abs_rpow_sub_two_mul_self_sq {q : ℝ} (hq : 0 < q) (s : ℝ) :
    |s| ^ (q - 2) * s * s = |s| ^ q := by
  rcases eq_or_lt_of_le (abs_nonneg s) with h0 | hpos
  · rw [abs_eq_zero.mp h0.symm, abs_zero, Real.zero_rpow hq.ne', mul_zero]
  · calc |s| ^ (q - 2) * s * s = |s| ^ (q - 2) * |s| ^ (2 : ℝ) := by
          rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
      _ = |s| ^ q := by rw [← Real.rpow_add hpos]; congr 1; ring

private lemma lpIntegral_pos_of_ne_zero {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) {u : H1R3}
    (hu : u ≠ 0) : 0 < lpIntegral q u := by
  by_contra hle
  push Not at hle
  have h0 : lpIntegral q u = 0 := le_antisymm hle (lpIntegral_nonneg q u)
  rw [lpIntegral_def] at h0
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    (integrable_abs_rpow_of_two_le_six hq2 hq6 u)).mp h0
  have hval0 : TauCeti.W1p.value u.1 = 0 := by
    apply Lp.ext
    apply ae_eq_top_iff.mpr
    filter_upwards [hae0, ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2
      ((volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)))] with x hx hz
    rw [hz, Pi.zero_apply]
    by_contra hne
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hx
  exact hu (TauCeti.W1p0.ext_value (by simpa only [Submodule.coe_zero,
    TauCeti.W1p.value_zero] using hval0))

private lemma eLpNorm_toReal_rpow_eq_lpIntegral {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (u : H1R3) :
    (eLpNorm (TauCeti.W1p.value u.1 : R3 → ℝ) (ENNReal.ofReal q) volume).toReal ^ q =
      lpIntegral q u := by
  have hq0 : 0 < q := by linarith
  have hm := memLp_value_of_two_le_six hq2 hq6 u
  have he := hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, ← lpIntegral_def] at he
  rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg (lpIntegral_nonneg q u) _),
    Real.rpow_inv_rpow (lpIntegral_nonneg q u) hq0.ne']

private lemma eLpNorm_sub_and_lpIntegral_tendsto {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6)
    {v : ℕ → H1R3} {u : H1R3}
    (h : Tendsto (fun n ↦ ∫ x : R3, |TauCeti.W1p.value (v n).1 x - TauCeti.W1p.value u.1 x| ^ q)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      ((TauCeti.W1p.value (v n).1 : R3 → ℝ) - (TauCeti.W1p.value u.1 : R3 → ℝ))
      (ENNReal.ofReal q) volume) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ lpIntegral q (v n)) atTop (𝓝 (lpIntegral q u)) := by
  have hq0 : 0 < q := by linarith
  let f : ℕ → R3 → ℝ := fun n ↦ TauCeti.W1p.value (v n).1
  let g : R3 → ℝ := TauCeti.W1p.value u.1
  have hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) volume :=
    fun n ↦ memLp_value_of_two_le_six hq2 hq6 (v n)
  have hg : MemLp g (ENNReal.ofReal q) volume := memLp_value_of_two_le_six hq2 hq6 u
  have hrpow : Tendsto (fun n ↦ (∫ x : R3, |f n x - g x| ^ q) ^ (1 / q)) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / q) (Or.inr (by positivity))).tendsto.comp h
    rwa [Real.zero_rpow (one_div_ne_zero hq0.ne')] at hc
  have heLp_sub : Tendsto (fun n ↦ eLpNorm (f n - g) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n ↦ ?_
    have he := (hf n |>.sub hg).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, Pi.sub_apply,
      one_div] using he.symm
  have heLp : Tendsto (fun n ↦ eLpNorm (f n) (ENNReal.ofReal q) volume) atTop
      (𝓝 (eLpNorm g (ENNReal.ofReal q) volume)) :=
    MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_sub (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hf hg heLp_sub
  have htoReal : Tendsto (fun n ↦ (eLpNorm (f n) (ENNReal.ofReal q) volume).toReal) atTop
      (𝓝 (eLpNorm g (ENNReal.ofReal q) volume).toReal) :=
    (ENNReal.tendsto_toReal hg.eLpNorm_ne_top).comp heLp
  have hpow : Tendsto (fun n ↦ (eLpNorm (f n) (ENNReal.ofReal q) volume).toReal ^ q) atTop
      (𝓝 ((eLpNorm g (ENNReal.ofReal q) volume).toReal ^ q)) :=
    (Real.continuousAt_rpow_const _ q (Or.inr hq0.le)).tendsto.comp htoReal
  have hlp : Tendsto (fun n ↦ lpIntegral q (v n)) atTop (𝓝 (lpIntegral q u)) := by
    dsimp only [g] at hpow
    rw [eLpNorm_toReal_rpow_eq_lpIntegral hq2 hq6 u] at hpow
    exact hpow.congr fun n ↦ eLpNorm_toReal_rpow_eq_lpIntegral hq2 hq6 (v n)
  exact ⟨heLp_sub, hlp⟩

/-! ### Step 1: Boundedness and radial compactness extraction -/

private lemma pps_sequence_norm_bounded {a b p c γ : ℝ} (ha : 0 < a) (hp14 : 14 / 3 ≤ p)
    {v : ℕ → H1R3} (hv : ∀ n, v n ∈ massSphereS c)
    (hE : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop (𝓝 γ))
    (hP : Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖v n‖ ≤ B := by
  have hp0 : 0 < p := by linarith
  have hcomb_lim : Tendsto
      (fun n ↦ kirchhoffEnergy a b p (v n) - (1 / 4 : ℝ) * kirchhoffP a b p (v n))
      atTop (𝓝 (γ - (1 / 4 : ℝ) * 0)) := hE.sub (hP.const_mul (1 / 4 : ℝ))
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hcomb_lim)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let B : ℝ := √(c ^ 2 + (4 / a) * M)
  refine ⟨B, Real.sqrt_nonneg _, fun n ↦ ?_⟩
  have hbd_n : kirchhoffEnergy a b p (v n) - (1 / 4 : ℝ) * kirchhoffP a b p (v n) ≤ M := by
    have hn := hM₀ _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans (hn.trans (le_max_left _ _))
  have hc_eq : betaP p / 4 - 1 / p = (3 * p - 14) / (8 * p) := by
    rw [betaP_def]; field_simp [hp0.ne']; ring
  have hgrad_le : (a / 4) * gradNormSq (v n) ≤
      kirchhoffEnergy a b p (v n) - (1 / 4 : ℝ) * kirchhoffP a b p (v n) := by
    rw [kirchhoffEnergy_def, kirchhoffP_def]
    have halg : (a / 2 * gradNormSq (v n) + b / 4 * (gradNormSq (v n)) ^ 2 -
          1 / p * lpIntegral p (v n) - 1 / 6 * lpIntegral 6 (v n)) -
        1 / 4 * (a * gradNormSq (v n) + b * (gradNormSq (v n)) ^ 2 -
          betaP p * lpIntegral p (v n) - lpIntegral 6 (v n)) =
        (a / 4) * gradNormSq (v n) + (betaP p / 4 - 1 / p) * lpIntegral p (v n) +
          (1 / 12 : ℝ) * lpIntegral 6 (v n) := by ring
    rw [halg, hc_eq]
    have hc_nn : 0 ≤ (3 * p - 14) / (8 * p) := div_nonneg (by linarith) (by positivity)
    linarith [mul_nonneg hc_nn (lpIntegral_nonneg p (v n)), lpIntegral_nonneg 6 (v n)]
  have hg_M : gradNormSq (v n) ≤ (4 / a) * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith [hgrad_le, hbd_n]
  have hnorm_sq : ‖v n‖ ^ 2 ≤ B ^ 2 := by
    dsimp only [B]
    rw [Real.sq_sqrt (by positivity), norm_sq_eq_l2NormSq_add_gradNormSq,
      mem_massSphereS_iff_l2NormSq.mp (hv n)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hnorm_sq

private structure RadialPPSSubseq (a b p c : ℝ) where
  v : ℕ → H1R3
  lam : ℕ → ℝ
  v_lim : H1R3
  L_grad : ℝ
  B : ℝ
  hB_nn : 0 ≤ B
  hB : ∀ n, ‖v n‖ ≤ B
  hL_nn : 0 ≤ L_grad
  hv_rad : ∀ n, v n ∈ radialMassSphere c
  hE : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
    (𝓝 (mountainPassLevel a b p c (barrierK a b p c)))
  hP : Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0)
  hLag : Tendsto (fun n ↦ ‖kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)‖)
    atTop (𝓝 0)
  hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n).1) atTop (𝓝 (toWeakSpace ℝ _ v_lim.1))
  hLq : ∀ q : ℝ, 2 < q → q < 6 →
    Tendsto (fun n ↦ ∫ x : R3, |TauCeti.W1p.value (v n).1 x - TauCeti.W1p.value v_lim.1 x| ^ q)
      atTop (𝓝 0)
  hae : ∀ᵐ x ∂(volume : Measure R3),
    Tendsto (fun n ↦ TauCeti.W1p.value (v n).1 x) atTop (𝓝 (TauCeti.W1p.value v_lim.1 x))
  hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 L_grad)

private lemma step1_extract_radial_subseq {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    Nonempty (RadialPPSSubseq a b p c) := by
  have hp2 : 2 < p := by linarith
  obtain ⟨v₀, hv₀_rad, hE₀, hP₀, _, ε, hε_nn, hε_lim, htan₀⟩ :=
    radial_pro_PPS ha hb hp14 hp6 hc
  have hv₀_sph : ∀ n, v₀ n ∈ massSphereS c := fun n ↦ (mem_radialMassSphere_iff.mp (hv₀_rad n)).1
  obtain ⟨lam₀, hLag₀⟩ := lagrange_multiplier_rule hp2 hp6.le hc hv₀_sph hε_nn hε_lim htan₀
  obtain ⟨B, hB_nn, hB_bd⟩ := pps_sequence_norm_bounded ha hp14 hv₀_sph hE₀ hP₀
  have hbdd_w1p : IsBounded (range (fun n ↦ (v₀ n).1)) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨n, rfl⟩; exact hB_bd n⟩
  obtain ⟨u₀_raw, φ₁, _, hφ₁, hweak₁, hLq₁⟩ :=
    TauCeti.exists_subseq_tendsto_Lp_of_isRadialW1p hbdd_w1p
      (fun n ↦ (mem_radialMassSphere_iff.mp (hv₀_rad n)).2)
  let v_lim : H1R3 := ⟨u₀_raw, TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u₀_raw⟩
  have hL4 := (eLpNorm_sub_and_lpIntegral_tendsto (q := 4) (by norm_num) (by norm_num)
    (v := fun n ↦ v₀ (φ₁ n)) (u := v_lim) (hLq₁ 4 (by norm_num) (by norm_num))).1
  have hinm := MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : ENNReal.ofReal 4 ≠ 0) hL4
  obtain ⟨φ₂, hφ₂, hae₂⟩ := hinm.exists_seq_tendsto_ae
  have hg_mem : ∀ n, gradNormSq (v₀ (φ₁ (φ₂ n))) ∈ Icc 0 (B ^ 2) := fun n ↦ by
    refine ⟨gradNormSq_nonneg _, ?_⟩
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hB_bd (φ₁ (φ₂ n))) 2
    rw [norm_sq_eq_l2NormSq_add_gradNormSq] at hn
    linarith [l2NormSq_nonneg (v₀ (φ₁ (φ₂ n)))]
  obtain ⟨L_grad, hL_mem, φ₃, hφ₃, hgrad_lim⟩ := isCompact_Icc.tendsto_subseq hg_mem
  let ψ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n))
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ₁.tendsto_atTop.comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  have hφ₂₃_top : Tendsto (fun n ↦ φ₂ (φ₃ n)) atTop atTop :=
    hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop
  exact ⟨{
    v := fun n ↦ v₀ (ψ n)
    lam := fun n ↦ lam₀ (ψ n)
    v_lim := v_lim
    L_grad := L_grad
    B := B
    hB_nn := hB_nn
    hB := fun n ↦ hB_bd (ψ n)
    hL_nn := hL_mem.1
    hv_rad := fun n ↦ hv₀_rad (ψ n)
    hE := hE₀.comp hψ_top
    hP := hP₀.comp hψ_top
    hLag := hLag₀.comp hψ_top
    hweak := hweak₁.comp hφ₂₃_top
    hLq := fun q hq2 hq6 ↦ (hLq₁ q hq2 hq6).comp hφ₂₃_top
    hae := hae₂.mono fun _ hx ↦ hx.comp hφ₃.tendsto_atTop
    hgrad := hgrad_lim
  }⟩

/-! ### Step 2: Multiplier limit identity, non-vanishing, and negativity -/

private lemma energyDeriv_self_eq {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (u : H1R3) :
    kirchhoffEnergyDeriv a b p u u = kirchhoffP a b p u + (betaP p - 1) * lpIntegral p u := by
  have hp0 : 0 < p := by linarith
  rw [kirchhoffEnergyDeriv_apply hp2 hp6 a b u u, kirchhoffP_def]
  have hg : ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient u.1⟫_ℝ = gradNormSq u := by
    rw [real_inner_self_eq_norm_sq, gradNormSq_def]
  have hip : (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value u.1 x) = lpIntegral p u := by
    rw [lpIntegral_def]
    exact integral_congr_ae
      (Eventually.of_forall fun x ↦ abs_rpow_sub_two_mul_self_sq hp0 (TauCeti.W1p.value u.1 x))
  have hi6 : (∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value u.1 x) =
      lpIntegral 6 u := by
    rw [lpIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [← abs_rpow_four_mul_self (TauCeti.W1p.value u.1 x)]
      exact abs_rpow_sub_two_mul_self_sq (by norm_num : (0 : ℝ) < 6) (TauCeti.W1p.value u.1 x))
  rw [hg, hip, hi6]; ring

private lemma step2_multiplier_tendsto {a b p c B : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hc : 0 < c)
    {v : ℕ → H1R3} {lam : ℕ → ℝ} {v_lim : H1R3}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hv_sph : ∀ n, v n ∈ massSphereS c)
    (hP : Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0))
    (hLag : Tendsto (fun n ↦ ‖kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)‖)
      atTop (𝓝 0))
    (hlp : Tendsto (fun n ↦ lpIntegral p (v n)) atTop (𝓝 (lpIntegral p v_lim))) :
    ∃ lam_lim : ℝ,
      Tendsto lam atTop (𝓝 lam_lim) ∧
      lam_lim * c ^ 2 = (betaP p - 1) * lpIntegral p v_lim := by
  let lam_lim : ℝ := ((betaP p - 1) * lpIntegral p v_lim) / c ^ 2
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hres : Tendsto (fun n ↦ (kirchhoffEnergyDeriv a b p (v n) -
      lam n • massFunctionalDeriv (v n)) (v n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      (by simpa only [zero_mul] using hLag.mul_const B)
    exact ((kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)).le_opNorm
      (v n)).trans (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
  have hnum : Tendsto (fun n ↦ kirchhoffP a b p (v n) + (betaP p - 1) * lpIntegral p (v n) -
      (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)) (v n))
      atTop (𝓝 ((betaP p - 1) * lpIntegral p v_lim)) := by
    simpa only [zero_add, sub_zero] using (hP.add (hlp.const_mul (betaP p - 1))).sub hres
  have hdiv := hnum.div_const (c ^ 2)
  have hlam_eq : lam = fun n ↦ (kirchhoffP a b p (v n) + (betaP p - 1) * lpIntegral p (v n) -
      (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)) (v n)) / c ^ 2 := by
    ext n
    have hev0 : (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)) (v n) =
        kirchhoffEnergyDeriv a b p (v n) (v n) - lam n * massFunctionalDeriv (v n) (v n) := rfl
    have hm_self : massFunctionalDeriv (v n) (v n) = c ^ 2 := by
      rw [massFunctionalDeriv_apply, real_inner_self_eq_norm_sq, ← l2NormSq_def,
        mem_massSphereS_iff_l2NormSq.mp (hv_sph n)]
    rw [hev0, hm_self, energyDeriv_self_eq hp2 hp6 (v n)]
    field_simp [hc2_pos.ne']; ring
  refine ⟨lam_lim, ?_, div_mul_cancel₀ _ hc2_pos.ne'⟩
  rwa [← hlam_eq] at hdiv

private lemma step2_v_lim_ne_zero {a b p c L_grad : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    (hL_nn : 0 ≤ L_grad) {v : ℕ → H1R3} {v_lim : H1R3}
    (hE : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
      (𝓝 (mountainPassLevel a b p c (barrierK a b p c))))
    (hP : Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0))
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 L_grad))
    (hlp : Tendsto (fun n ↦ lpIntegral p (v n)) atTop (𝓝 (lpIntegral p v_lim))) :
    v_lim ≠ 0 := by
  intro hv0
  have hp0 : 0 < p := by linarith
  rw [hv0, lpIntegral_zero hp0] at hlp
  have hl6 : Tendsto (fun n ↦ lpIntegral 6 (v n)) atTop (𝓝 (a * L_grad + b * L_grad ^ 2)) := by
    have hrew : (fun n ↦ lpIntegral 6 (v n)) = fun n ↦
        a * gradNormSq (v n) + b * (gradNormSq (v n)) ^ 2 - betaP p * lpIntegral p (v n) -
          kirchhoffP a b p (v n) := by
      ext n; rw [kirchhoffP_def]; ring
    rw [hrew]
    simpa only [mul_zero, sub_zero] using
      (((hgrad.const_mul a).add ((hgrad.pow 2).const_mul b)).sub (hlp.const_mul (betaP p))).sub hP
  set S := sobolevBestConstS
  have hS_pos : 0 < S := sobolevBestConstS_pos
  have hal_nn : 0 ≤ a * L_grad + b * L_grad ^ 2 := by positivity
  have hsob_lim : S * (a * L_grad + b * L_grad ^ 2) ^ (1 / 3 : ℝ) ≤ L_grad := by
    have hlhs : Tendsto (fun n ↦ S * (lpIntegral 6 (v n)) ^ (1 / 3 : ℝ)) atTop
        (𝓝 (S * (a * L_grad + b * L_grad ^ 2) ^ (1 / 3 : ℝ))) :=
      ((Real.continuousAt_rpow_const _ (1 / 3 : ℝ) (Or.inr (by positivity))).tendsto.comp
        hl6).const_mul S
    exact le_of_tendsto_of_tendsto' hlhs hgrad fun n ↦ sobolev_h1_integral_ineq (v n)
  have hcub : S ^ 3 * (a * L_grad + b * L_grad ^ 2) ≤ L_grad ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsob_lim 3
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hal_nn,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · subst hL0
    simp only [mul_zero, zero_pow two_ne_zero, add_zero] at hl6
    have hE0 : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop (𝓝 0) := by
      rw [show (fun n ↦ kirchhoffEnergy a b p (v n)) = fun n ↦
          (a / 2) * gradNormSq (v n) + (b / 4) * (gradNormSq (v n)) ^ 2 -
            (1 / p) * lpIntegral p (v n) - (1 / 6) * lpIntegral 6 (v n) from
          funext fun n ↦ kirchhoffEnergy_def a b p (v n)]
      simpa only [mul_zero, zero_pow two_ne_zero, add_zero, sub_zero] using
        (((hgrad.const_mul (a / 2)).add ((hgrad.pow 2).const_mul (b / 4))).sub
          (hlp.const_mul (1 / p))).sub (hl6.const_mul (1 / 6))
    have hγ0 := tendsto_nhds_unique hE hE0
    linarith [(lemma_gammac_mc ha hb hp14 hp6 hc).2.2.2]
  · have hmul_nn : 0 ≤ (L_grad ^ 2 - b * S ^ 3 * L_grad - a * S ^ 3) * L_grad := by linarith
    have hquad : 0 ≤ L_grad ^ 2 - b * S ^ 3 * L_grad - a * S ^ 3 :=
      nonneg_of_mul_nonneg_left hmul_nn hL_pos
    let R : ℝ := √(b ^ 2 * S ^ 6 / 4 + a * S ^ 3)
    have hR_sq : R ^ 2 = b ^ 2 * S ^ 6 / 4 + a * S ^ 3 := Real.sq_sqrt (by positivity)
    let l₀ : ℝ := b * S ^ 3 / 2 + R
    let l₁ : ℝ := b * S ^ 3 / 2 - R
    have hl₀_pos : 0 < l₀ := add_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have hl₁_neg : l₁ < 0 := by
      have hlt : b * S ^ 3 / 2 < R := by
        nlinarith [hR_sq, Real.sqrt_nonneg (b ^ 2 * S ^ 6 / 4 + a * S ^ 3), pow_pos hS_pos 3]
      dsimp only [l₁]; linarith
    have hfac : (L_grad - l₀) * (L_grad - l₁) = L_grad ^ 2 - b * S ^ 3 * L_grad - a * S ^ 3 := by
      dsimp only [l₀, l₁]; linarith [hR_sq]
    have hl₀_le : l₀ ≤ L_grad := by
      have hnn := nonneg_of_mul_nonneg_left (hfac ▸ hquad) (by linarith : 0 < L_grad - l₁)
      linarith
    have hE_lim2 : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n) - (1 / 6 : ℝ) * kirchhoffP a b p
        (v n)) atTop (𝓝 ((a / 3) * L_grad + (b / 12) * L_grad ^ 2)) := by
      have hrew : (fun n ↦ kirchhoffEnergy a b p (v n) - (1 / 6 : ℝ) * kirchhoffP a b p (v n)) =
          fun n ↦ (a / 3) * gradNormSq (v n) + (b / 12) * (gradNormSq (v n)) ^ 2 +
            (betaP p / 6 - 1 / p) * lpIntegral p (v n) := by
        ext n; rw [kirchhoffEnergy_def, kirchhoffP_def]; ring
      rw [hrew]
      simpa only [mul_zero, add_zero] using
        ((hgrad.const_mul (a / 3)).add ((hgrad.pow 2).const_mul (b / 12))).add
          (hlp.const_mul (betaP p / 6 - 1 / p))
    have hγ_eq : mountainPassLevel a b p c (barrierK a b p c) =
        (a / 3) * L_grad + (b / 12) * L_grad ^ 2 := by
      have h1 : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n) - (1 / 6 : ℝ) * kirchhoffP a b p (v n))
          atTop (𝓝 (mountainPassLevel a b p c (barrierK a b p c))) := by
        simpa only [mul_zero, sub_zero] using hE.sub (hP.const_mul (1 / 6 : ℝ))
      exact tendsto_nhds_unique h1 hE_lim2
    have hγ_ge : gammaStar a b ≤ mountainPassLevel a b p c (barrierK a b p c) := by
      rw [← gammaStar_eq_vanishing_val ha hb, hγ_eq]
      change (a / 3) * l₀ + (b / 12) * l₀ ^ 2 ≤ (a / 3) * L_grad + (b / 12) * L_grad ^ 2
      have h1 := mul_le_mul_of_nonneg_left hl₀_le (by positivity : 0 ≤ a / 3)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀_pos.le hl₀_le 2)
        (by positivity : 0 ≤ b / 12)
      linarith
    linarith [lemma_m_p_l_upbdd ha hb hp14 hp6 hc]

/-! ### Step 3a: Frozen-coefficient weak limit equation (Eq. (4.5)) -/

private lemma tendsto_abs_rpow_zero_gs {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ |t| ^ q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero] using continuous_abs.tendsto (0 : ℝ)
  have hc : Tendsto (fun t : ℝ ↦ |t| ^ q) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr hq.le)).tendsto.comp habs
  exact hc.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_abs_rpow_mul_self_gs {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (q - 2) * t) ((q - 1) * |x| ^ (q - 2)) x := by
  have hrpow_pos : ∀ {y : ℝ}, 0 < y → y ^ (q - 2) * y = y ^ (q - 1) := fun {y} hy ↦ by
    conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hd := ((Real.hasDerivAt_rpow_const (p := q - 1) (x := -x) (Or.inl hpos.ne')).comp x
      (hasDerivAt_id x).neg).neg
    have heq : (fun t : ℝ ↦ |t| ^ (q - 2) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ -((-t) ^ (q - 1))) :=
      (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht, ← hrpow_pos (neg_pos.mpr ht)]; ring
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [abs_of_neg hx, show q - 1 - 1 = q - 2 by ring, mul_neg, mul_one, neg_neg]
  · simp only [abs_zero, Real.zero_rpow (by linarith : q - 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ (tendsto_abs_rpow_zero_gs (by linarith : 0 < q - 2))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_zero, sub_zero]
    rw [mul_comm (|t| ^ (q - 2)), ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
  · have hd := Real.hasDerivAt_rpow_const (p := q - 1) (x := x) (Or.inl hx.ne')
    have heq : (fun t : ℝ ↦ |t| ^ (q - 2) * t) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ (q - 1)) :=
      (isOpen_Ioi.eventually_mem hx).mono fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht, hrpow_pos ht]
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hx, show q - 1 - 1 = q - 2 by ring]

private lemma abs_rpow_mul_self_sub_le_gs {q : ℝ} (hq : 2 < q) (r s : ℝ) :
    |(|r| ^ (q - 2) * r - |s| ^ (q - 2) * s)| ≤ (q - 1) * (|r| + |s|) ^ (q - 2) * |r - s| := by
  let g : ℝ → ℝ := fun t ↦ |s + t * (r - s)| ^ (q - 2) * (s + t * (r - s))
  have hg : ∀ t : ℝ, HasDerivAt g ((q - 1) * |s + t * (r - s)| ^ (q - 2) * (r - s)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ s + τ * (r - s)) (r - s) t := by
        simpa using ((hasDerivAt_id t).mul_const (r - s)).const_add s
      exact (hasDerivAt_abs_rpow_mul_self_gs hq (s + t * (r - s))).comp t hlin
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ hg t)
  have heq : |r| ^ (q - 2) * r - |s| ^ (q - 2) * s =
      (q - 1) * |s + θ * (r - s)| ^ (q - 2) * (r - s) := by
    have hg1 : g 1 = |r| ^ (q - 2) * r := by simp [g]
    have hg0 : g 0 = |s| ^ (q - 2) * s := by simp [g]
    rw [← hg1, ← hg0]; simpa only [sub_zero, div_one] using hslope.symm
  rw [heq, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q - 1),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hmid : |s + θ * (r - s)| ≤ |r| + |s| := by
    rw [show s + θ * (r - s) = (1 - θ) * s + θ * r by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1.le]
    nlinarith [abs_nonneg r, abs_nonneg s, hθ.1, hθ.2]
  gcongr; linarith

private lemma integrable_mul_of_memLp_conj_gs {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hconj : q₁.HolderConjugate q₂) {f₁ f₂ : R3 → ℝ} (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hf₁ : MemLp f₁ (ENNReal.ofReal q₁) volume)
    (hf₂ : MemLp f₂ (ENNReal.ofReal q₂) volume) : Integrable (fun x ↦ f₁ x * f₂ x) volume := by
  have h1 : 0 < q₁ := by linarith
  have h2 : 0 < q₂ := by linarith
  have hi1 : Integrable (fun x ↦ f₁ x ^ q₁) volume := by
    have hr := hf₁.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h1).ne' ENNReal.ofReal_ne_top
    exact hr.congr (Eventually.of_forall fun x ↦ by
      simp [ENNReal.toReal_ofReal h1.le, Real.norm_of_nonneg (hf₁_nn x)])
  have hi2 : Integrable (fun x ↦ f₂ x ^ q₂) volume := by
    have hr := hf₂.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2).ne' ENNReal.ofReal_ne_top
    exact hr.congr (Eventually.of_forall fun x ↦ by
      simp [ENNReal.toReal_ofReal h2.le, Real.norm_of_nonneg (hf₂_nn x)])
  refine (hi1.add hi2).mono' (continuous_mul.comp_aestronglyMeasurable₂ hf₁.aestronglyMeasurable
    hf₂.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf₁_nn x) (hf₂_nn x))]
  have hwm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr h1.le)
    (inv_nonneg.mpr h2.le) (Real.rpow_nonneg (hf₁_nn x) q₁) (Real.rpow_nonneg (hf₂_nn x) q₂)
    hconj.inv_add_inv_eq_one
  rw [← Real.rpow_mul (hf₁_nn x), mul_inv_cancel₀ h1.ne', Real.rpow_one,
    ← Real.rpow_mul (hf₂_nn x), mul_inv_cancel₀ h2.ne', Real.rpow_one] at hwm
  exact hwm.trans (add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg (hf₁_nn x) q₁)
    (inv_le_one_of_one_le₀ hq₁)) (mul_le_of_le_one_left (Real.rpow_nonneg (hf₂_nn x) q₂)
    (inv_le_one_of_one_le₀ hq₂)))

private lemma toReal_eLpNorm_value_le_gs {r : ℝ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1R3,
      (eLpNorm (TauCeti.W1p.value u.1 : R3 → ℝ) (ENNReal.ofReal r) volume).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, _, hbd⟩ := TauCeti.exists_eLpNorm_value_le_of_two_le_le_six hr2 hr6
  refine ⟨C, NNReal.coe_nonneg C, fun u ↦ ?_⟩
  have hbd' := hbd u.1; rw [← ofReal_norm] at hbd'
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_lt_top.ne) hbd'
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)] at hto

private lemma sum_abs_rpow_lp_bound_gs {q M_r : ℝ} (hq14 : 14 / 3 ≤ q) {un u0 : R3 → ℝ}
    (hun : MemLp un (ENNReal.ofReal (q - 1)) volume)
    (hu0 : MemLp u0 (ENNReal.ofReal (q - 1)) volume)
    (hM : (eLpNorm un (ENNReal.ofReal (q - 1)) volume).toReal +
      (eLpNorm u0 (ENNReal.ofReal (q - 1)) volume).toReal ≤ M_r) :
    MemLp (fun x ↦ (|un x| + |u0 x|) ^ (q - 2)) (ENNReal.ofReal ((q - 1) / (q - 2))) volume ∧
      (∫ x : R3, ((|un x| + |u0 x|) ^ (q - 2)) ^ ((q - 1) / (q - 2))) ^
        (1 / ((q - 1) / (q - 2))) ≤ M_r ^ (q - 2) := by
  have hq2_pos : 0 < q - 2 := by linarith
  set r : ℝ := q - 1
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set p₁ : ℝ := r / (q - 2)
  have hp₁_gt1 : 1 < p₁ := by dsimp only [p₁, r]; rw [one_lt_div hq2_pos]; linarith
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁_gt1
  let sn : R3 → ℝ := fun x ↦ |un x| + |u0 x|
  have hsn_mem : MemLp sn (ENNReal.ofReal r) volume := hun.abs.add hu0.abs
  have hsn_pow_mem : MemLp (fun x ↦ sn x ^ (q - 2)) (ENNReal.ofReal p₁) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ sn x ^ (q - 2)) volume :=
      (hsn_mem.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp₁_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₁_pos.le]
    refine (hsn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top).congr (Eventually.of_forall fun x ↦ ?_)
    have hsn_nn : 0 ≤ sn x := add_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [ENNReal.toReal_ofReal hr_pos.le, Real.norm_of_nonneg hsn_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hsn_nn _)]
    rw [← Real.rpow_mul hsn_nn]; congr 1; dsimp only [p₁]; field_simp [hq2_pos.ne']
  refine ⟨hsn_pow_mem, ?_⟩
  have heq_int : ∫ x : R3, (sn x ^ (q - 2)) ^ p₁ = ∫ x : R3, |sn x| ^ r :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ sn x := add_nonneg (abs_nonneg _) (abs_nonneg _)
      dsimp only; rw [abs_of_nonneg hnn, ← Real.rpow_mul hnn]
      congr 1; dsimp only [p₁]; field_simp [hq2_pos.ne'])
  have hsn_eLp : (∫ x : R3, |sn x| ^ r) ^ (1 / r) =
      (eLpNorm sn (ENNReal.ofReal r) volume).toReal := by
    rw [hsn_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hr_pos.le, one_div]
    simp only [Real.norm_eq_abs]
  have h1p1 : 1 / p₁ = (1 / r) * (q - 2) := by
    rw [show p₁ = r / (q - 2) from rfl, one_div_div]; ring
  rw [heq_int, h1p1, Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    hsn_eLp]
  have htri : (eLpNorm sn (ENNReal.ofReal r) volume).toReal ≤ M_r := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hun.abs.eLpNorm_ne_top, hu0.abs.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (f := |un|) (g := |u0|) (μ := volume) (by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [r]; linarith)))
    rw [ENNReal.toReal_add hun.abs.eLpNorm_ne_top hu0.abs.eLpNorm_ne_top] at hle
    have hna : eLpNorm |un| (ENNReal.ofReal r) volume = eLpNorm un (ENNReal.ofReal r) volume :=
      (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (un x)).symm)).trans
        (eLpNorm_norm un hun.aestronglyMeasurable)
    have hnb : eLpNorm |u0| (ENNReal.ofReal r) volume = eLpNorm u0 (ENNReal.ofReal r) volume :=
      (eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (u0 x)).symm)).trans
        (eLpNorm_norm u0 hu0.aestronglyMeasurable)
    rw [hna, hnb] at hle
    exact hle.trans hM
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg htri hq2_pos.le

private lemma nemytskii_diff_bound_gs {q K M_r : ℝ} (hq14 : 14 / 3 ≤ q) (hK_nn : 0 ≤ K)
    {un u0 φ : R3 → ℝ}
    (hi_diff : Integrable (fun x ↦ |un x| ^ (q - 2) * un x * φ x -
      |u0 x| ^ (q - 2) * u0 x * φ x) volume)
    (hun : MemLp un (ENNReal.ofReal (q - 1)) volume)
    (hu0 : MemLp u0 (ENNReal.ofReal (q - 1)) volume)
    (hM : (eLpNorm un (ENNReal.ofReal (q - 1)) volume).toReal +
      (eLpNorm u0 (ENNReal.ofReal (q - 1)) volume).toReal ≤ M_r)
    (hφ : ∀ᵐ x ∂(volume : Measure R3), |φ x| ≤ K) :
    |∫ x : R3, (|un x| ^ (q - 2) * un x * φ x - |u0 x| ^ (q - 2) * u0 x * φ x)| ≤
      (q - 1) * K * M_r ^ (q - 2) * (∫ x : R3, |un x - u0 x| ^ (q - 1)) ^ (1 / (q - 1)) := by
  have hq2 : 2 < q := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  set r : ℝ := q - 1
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  set p₁ : ℝ := r / (q - 2)
  have hp₁_gt1 : 1 < p₁ := by dsimp only [p₁, r]; rw [one_lt_div hq2_pos]; linarith
  have hconj : p₁.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
    rw [show p₁⁻¹ = (q - 2) / r from inv_div r (q - 2), inv_eq_one_div, ← add_div,
      div_eq_one_iff_eq hr_pos.ne']
    dsimp only [r]; ring⟩
  obtain ⟨hsn_pow_mem, hsn_rpow_le⟩ := sum_abs_rpow_lp_bound_gs hq14 hun hu0 hM
  have hd_mem : MemLp (fun x ↦ |un x - u0 x|) (ENNReal.ofReal r) volume := (hun.sub hu0).abs
  have hprod_int : Integrable (fun x ↦ (|un x| + |u0 x|) ^ (q - 2) * |un x - u0 x|) volume :=
    integrable_mul_of_memLp_conj_gs hp₁_gt1.le (by dsimp only [r]; linarith) hconj
      (fun _ ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
      (fun _ ↦ abs_nonneg _) hsn_pow_mem hd_mem
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hsn_pow_mem hd_mem
  have hpt_le : ∫ x : R3, |(|un x| ^ (q - 2) * un x * φ x - |u0 x| ^ (q - 2) * u0 x * φ x)| ≤
      (q - 1) * K * ∫ x : R3, (|un x| + |u0 x|) ^ (q - 2) * |un x - u0 x| := by
    rw [← integral_const_mul]
    refine integral_mono_ae hi_diff.norm (hprod_int.const_mul ((q - 1) * K))
      (hφ.mono fun x hwx ↦ ?_)
    dsimp only; rw [← sub_mul, abs_mul]
    calc |(|un x| ^ (q - 2) * un x - |u0 x| ^ (q - 2) * u0 x)| * |φ x|
        ≤ ((q - 1) * (|un x| + |u0 x|) ^ (q - 2) * |un x - u0 x|) * K :=
          mul_le_mul (abs_rpow_mul_self_sub_le_gs hq2 _ _) hwx (abs_nonneg _) (by positivity)
      _ = (q - 1) * K * ((|un x| + |u0 x|) ^ (q - 2) * |un x - u0 x|) := by ring
  refine abs_integral_le_integral_abs.trans (hpt_le.trans ?_)
  have hm := mul_le_mul_of_nonneg_left hhold (mul_nonneg (by linarith : 0 ≤ q - 1) hK_nn)
  refine hm.trans ?_
  have hint_nn : 0 ≤ ∫ x : R3, |un x - u0 x| ^ r :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (un x - u0 x)) r
  have hprod_le := mul_le_mul_of_nonneg_right hsn_rpow_le (Real.rpow_nonneg hint_nn (1 / r))
  exact (mul_le_mul_of_nonneg_left hprod_le
    (mul_nonneg (by linarith : 0 ≤ q - 1) hK_nn)).trans_eq (by dsimp only [r]; ring)

private lemma tendsto_nemytskii_testFunction {q B K : ℝ} (hq14 : 14 / 3 ≤ q) (hq6 : q ≤ 6)
    (_hB_nn : 0 ≤ B) {v : ℕ → H1R3} {v_lim : H1R3} (hB : ∀ n, ‖v n‖ ≤ B)
    (hLq : Tendsto (fun n ↦ ∫ x : R3,
      |TauCeti.W1p.value (v n).1 x - TauCeti.W1p.value v_lim.1 x| ^ (q - 1)) atTop (𝓝 0))
    (w : H1R3) (hK_nn : 0 ≤ K)
    (hw_ae : ∀ᵐ x ∂(volume : Measure R3), |TauCeti.W1p.value w.1 x| ≤ K) :
    Tendsto (fun n ↦ ∫ x : R3, |TauCeti.W1p.value (v n).1 x| ^ (q - 2) *
        TauCeti.W1p.value (v n).1 x * TauCeti.W1p.value w.1 x)
      atTop (𝓝 (∫ x : R3, |TauCeti.W1p.value v_lim.1 x| ^ (q - 2) *
        TauCeti.W1p.value v_lim.1 x * TauCeti.W1p.value w.1 x)) := by
  have hq2 : 2 ≤ q := by linarith
  have hr2 : 2 ≤ q - 1 := by linarith
  have hr6 : q - 1 ≤ 6 := by linarith
  have hr_pos : 0 < q - 1 := by linarith
  obtain ⟨C_gn, hC_nn, hC_gn⟩ := toReal_eLpNorm_value_le_gs hr2 hr6
  let u0 : R3 → ℝ := TauCeti.W1p.value v_lim.1
  have hu0_mem : MemLp u0 (ENNReal.ofReal (q - 1)) volume :=
    memLp_value_of_two_le_six hr2 hr6 v_lim
  let M_r : ℝ := C_gn * B + (eLpNorm u0 (ENNReal.ofReal (q - 1)) volume).toReal
  have hrpow_lim : Tendsto (fun n ↦ (q - 1) * K * M_r ^ (q - 2) *
      (∫ x : R3, |TauCeti.W1p.value (v n).1 x - u0 x| ^ (q - 1)) ^ (1 / (q - 1))) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / (q - 1))
      (Or.inr (by positivity))).tendsto.comp hLq
    rw [Real.zero_rpow (one_div_ne_zero hr_pos.ne')] at hc
    simpa only [Function.comp_def, mul_zero] using hc.const_mul ((q - 1) * K * M_r ^ (q - 2))
  have hdiff : Tendsto (fun n ↦ (∫ x : R3, |TauCeti.W1p.value (v n).1 x| ^ (q - 2) *
        TauCeti.W1p.value (v n).1 x * TauCeti.W1p.value w.1 x) -
      ∫ x : R3, |u0 x| ^ (q - 2) * u0 x * TauCeti.W1p.value w.1 x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hrpow_lim
    let un : R3 → ℝ := TauCeti.W1p.value (v n).1
    have hi1 := integrable_rpow_mul_value hq2 hq6 (v n) w
    have hi2 := integrable_rpow_mul_value hq2 hq6 v_lim w
    rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
    have hM : (eLpNorm un (ENNReal.ofReal (q - 1)) volume).toReal +
        (eLpNorm u0 (ENNReal.ofReal (q - 1)) volume).toReal ≤ M_r :=
      add_le_add_left ((hC_gn (v n)).trans (mul_le_mul_of_nonneg_left (hB n) hC_nn)) _
    exact nemytskii_diff_bound_gs hq14 hK_nn (hi1.sub hi2)
      (memLp_value_of_two_le_six hr2 hr6 (v n)) hu0_mem hM hw_ae
  have hsum := hdiff.add_const (∫ x : R3, |u0 x| ^ (q - 2) * u0 x * TauCeti.W1p.value w.1 x)
  rw [zero_add] at hsum
  exact hsum.congr fun _ ↦ sub_add_cancel _ _

private lemma weak_inner_gradient_tendsto {v : ℕ → H1R3} {v_lim w : H1R3}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n).1) atTop
      (𝓝 (toWeakSpace ℝ _ v_lim.1))) :
    Tendsto (fun n ↦ ⟪TauCeti.W1p.gradient (v n).1, TauCeti.W1p.gradient w.1⟫_ℝ)
      atTop (𝓝 ⟪TauCeti.W1p.gradient v_lim.1, TauCeti.W1p.gradient w.1⟫_ℝ) := by
  let f : StrongDual ℝ (TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :=
    (innerSL ℝ (TauCeti.W1p.gradient w.1)).comp TauCeti.W1p.gradientL
  have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f
  simpa only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.gradientL_apply, real_inner_comm] using hf

private lemma weak_inner_value_tendsto {v : ℕ → H1R3} {v_lim w : H1R3}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n).1) atTop
      (𝓝 (toWeakSpace ℝ _ v_lim.1))) :
    Tendsto (fun n ↦ ⟪TauCeti.W1p.value (v n).1, TauCeti.W1p.value w.1⟫_ℝ)
      atTop (𝓝 ⟪TauCeti.W1p.value v_lim.1, TauCeti.W1p.value w.1⟫_ℝ) := by
  let f : StrongDual ℝ (TauCeti.W1p (volume : Measure R3) (⊤ : Opens R3) 2) :=
    (innerSL ℝ (TauCeti.W1p.value w.1)).comp TauCeti.W1p.valueL
  have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f
  simpa only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, real_inner_comm] using hf

private lemma step3_isWeightedWeakEllipticSol {a b A p lam_lim B : ℝ}
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hB_nn : 0 ≤ B)
    {v : ℕ → H1R3} {lam : ℕ → ℝ} {v_lim : H1R3}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hLag : Tendsto (fun n ↦ ‖kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)‖)
      atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 lam_lim))
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n).1) atTop
      (𝓝 (toWeakSpace ℝ _ v_lim.1)))
    (hLq : ∀ q : ℝ, 2 < q → q < 6 →
      Tendsto (fun n ↦ ∫ x : R3, |TauCeti.W1p.value (v n).1 x - TauCeti.W1p.value v_lim.1 x| ^ q)
        atTop (𝓝 0)) :
    IsWeightedWeakEllipticSol a b A p lam_lim v_lim := by
  have hp2 : 2 ≤ p := by linarith
  rw [← weightedActionJDeriv_eq_zero_iff_isWeightedWeakEllipticSol hp2 hp6.le a b A lam_lim v_lim]
  let L : H1R3 →L[ℝ] ℝ := weightedActionJDeriv a b A p lam_lim v_lim
  let emb : 𝓓((⊤ : Opens R3), ℝ) → H1R3 := fun phi ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have htest_zero : ∀ phi : 𝓓((⊤ : Opens R3), ℝ), L (emb phi) = 0 := by
    intro phi
    let w : H1R3 := emb phi
    obtain ⟨K₀, hK₀⟩ := phi.hasCompactSupport.exists_bound_of_continuous phi.continuous
    let K : ℝ := max K₀ 0
    have hK_nn : 0 ≤ K := le_max_right _ _
    have hw_ae : ∀ᵐ x ∂(volume : Measure R3), |TauCeti.W1p.value w.1 x| ≤ K :=
      (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi).mono fun x hx ↦ by
        rw [show w.1 = TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi from rfl, hx,
          ← Real.norm_eq_abs]
        exact (hK₀ x).trans (le_max_left _ _)
    have hlhs : Tendsto (fun n ↦ (kirchhoffEnergyDeriv a b p (v n) -
        lam n • massFunctionalDeriv (v n)) w) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
        (by simpa only [zero_mul] using hLag.mul_const ‖w‖)
      exact (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)).le_opNorm w
    have ht1 : Tendsto (fun n ↦ (a + b * gradNormSq (v n)) *
        ⟪TauCeti.W1p.gradient (v n).1, TauCeti.W1p.gradient w.1⟫_ℝ) atTop
        (𝓝 ((a + b * A ^ 2) * ⟪TauCeti.W1p.gradient v_lim.1, TauCeti.W1p.gradient w.1⟫_ℝ)) :=
      ((tendsto_const_nhds (x := a)).add (hgrad.const_mul b)).mul
        (weak_inner_gradient_tendsto hweak)
    have ht2 : Tendsto (fun n ↦ lam n *
        ⟪TauCeti.W1p.value (v n).1, TauCeti.W1p.value w.1⟫_ℝ) atTop
        (𝓝 (lam_lim * ⟪TauCeti.W1p.value v_lim.1, TauCeti.W1p.value w.1⟫_ℝ)) :=
      hlam.mul (weak_inner_value_tendsto hweak)
    have ht3 := tendsto_nemytskii_testFunction hp14 hp6.le hB_nn hB
      (hLq (p - 1) (by linarith) (by linarith)) w hK_nn hw_ae
    have ht4_raw := tendsto_nemytskii_testFunction (q := 6) (by norm_num) le_rfl hB_nn hB
      (by simpa only [show (6 : ℝ) - 1 = 5 by norm_num] using
        hLq 5 (by norm_num) (by norm_num)) w hK_nn hw_ae
    have ht4 : Tendsto (fun n ↦ ∫ x : R3, (TauCeti.W1p.value (v n).1 x) ^ 5 *
        TauCeti.W1p.value w.1 x) atTop
        (𝓝 (∫ x : R3, (TauCeti.W1p.value v_lim.1 x) ^ 5 * TauCeti.W1p.value w.1 x)) := by
      have hc_lim : (∫ x : R3, |TauCeti.W1p.value v_lim.1 x| ^ ((6 : ℝ) - 2) *
          TauCeti.W1p.value v_lim.1 x * TauCeti.W1p.value w.1 x) =
          ∫ x : R3, (TauCeti.W1p.value v_lim.1 x) ^ 5 * TauCeti.W1p.value w.1 x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_rpow_four_mul_self])
      rw [hc_lim] at ht4_raw
      refine ht4_raw.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [abs_rpow_four_mul_self]
    have hrhs : Tendsto (fun n ↦ (kirchhoffEnergyDeriv a b p (v n) -
        lam n • massFunctionalDeriv (v n)) w) atTop (𝓝 (L w)) := by
      have hcomb := ((ht1.sub ht2).sub ht3).sub ht4
      rw [← weightedActionJDeriv_apply hp2 hp6.le a b A lam_lim v_lim w] at hcomb
      refine hcomb.congr fun n ↦ ?_
      have hev0 : (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)) w =
          kirchhoffEnergyDeriv a b p (v n) w - lam n * massFunctionalDeriv (v n) w := rfl
      exact (hev0.trans (kirchhoffEnergyDeriv_sub_mul_massFunctionalDeriv hp2 hp6.le a b (lam n)
        (v n) w)).symm
    exact tendsto_nhds_unique hrhs hlhs
  have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := R3) (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top
  ext w
  change L w = 0
  have hw_mem : w ∈ closure (range emb) := by
    rw [Metric.mem_closure_range_iff]
    intro δ hδ
    obtain ⟨phi, hphi⟩ := Metric.mem_closure_range_iff.mp (hdense w.1) δ hδ
    exact ⟨phi, hphi⟩
  exact closure_minimal (by rintro _ ⟨phi, rfl⟩; exact htest_zero phi)
    (isClosed_eq L.continuous continuous_const) hw_mem

/-! ### Step 3b & 3c: Brezis–Lieb splitting, threshold comparison, and strong convergence -/

private lemma gradNormSq_sub_eq (u w : H1R3) :
    gradNormSq (u - w) = gradNormSq u + gradNormSq w -
      2 * ⟪TauCeti.W1p.gradient w.1, TauCeti.W1p.gradient u.1⟫_ℝ := by
  have hsub : TauCeti.W1p.gradient (u - w).1 =
      TauCeti.W1p.gradient u.1 - TauCeti.W1p.gradient w.1 := by
    rw [Submodule.coe_sub, ← TauCeti.W1p.gradientL_apply, map_sub,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  rw [gradNormSq_def (u - w), gradNormSq_def u, gradNormSq_def w, hsub]
  exact norm_sub_sq_eq _ _

private lemma l2NormSq_sub_eq (u w : H1R3) :
    l2NormSq (u - w) = l2NormSq u + l2NormSq w -
      2 * ⟪TauCeti.W1p.value w.1, TauCeti.W1p.value u.1⟫_ℝ := by
  have hsub : TauCeti.W1p.value (u - w).1 =
      TauCeti.W1p.value u.1 - TauCeti.W1p.value w.1 := by
    rw [Submodule.coe_sub, ← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  rw [l2NormSq_def (u - w), l2NormSq_def u, l2NormSq_def w, hsub]
  exact norm_sub_sq_eq _ _

private lemma step3_weak_norm_splitting {A c : ℝ} {v : ℕ → H1R3} {v_lim : H1R3}
    (hv_sph : ∀ n, v n ∈ massSphereS c)
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n).1) atTop
      (𝓝 (toWeakSpace ℝ _ v_lim.1))) :
    Tendsto (fun n ↦ gradNormSq (v n - v_lim)) atTop (𝓝 (A ^ 2 - gradNormSq v_lim)) ∧
    Tendsto (fun n ↦ l2NormSq (v n - v_lim)) atTop (𝓝 (c ^ 2 - l2NormSq v_lim)) ∧
    gradNormSq v_lim ≤ A ^ 2 ∧
    l2NormSq v_lim ≤ c ^ 2 := by
  have hv_sub : ∀ n, l2NormSq (v n - v_lim) = c ^ 2 + l2NormSq v_lim -
      2 * ⟪TauCeti.W1p.value v_lim.1, TauCeti.W1p.value (v n).1⟫_ℝ := fun n ↦ by
    rw [l2NormSq_sub_eq (v n) v_lim, mem_massSphereS_iff_l2NormSq.mp (hv_sph n)]
  have hg_in : Tendsto (fun n ↦ ⟪TauCeti.W1p.gradient v_lim.1, TauCeti.W1p.gradient (v n).1⟫_ℝ)
      atTop (𝓝 (gradNormSq v_lim)) := by
    have h := weak_inner_gradient_tendsto (w := v_lim) hweak
    rw [real_inner_self_eq_norm_sq, ← gradNormSq_def] at h
    exact h.congr fun n ↦ real_inner_comm _ _
  have hv_in : Tendsto (fun n ↦ ⟪TauCeti.W1p.value v_lim.1, TauCeti.W1p.value (v n).1⟫_ℝ)
      atTop (𝓝 (l2NormSq v_lim)) := by
    have h := weak_inner_value_tendsto (w := v_lim) hweak
    rw [real_inner_self_eq_norm_sq, ← l2NormSq_def] at h
    exact h.congr fun n ↦ real_inner_comm _ _
  have hg_lim : Tendsto (fun n ↦ gradNormSq (v n - v_lim)) atTop
      (𝓝 (A ^ 2 - gradNormSq v_lim)) := by
    have hc := (hgrad.add_const (gradNormSq v_lim)).sub (hg_in.const_mul 2)
    rw [show A ^ 2 + gradNormSq v_lim - 2 * gradNormSq v_lim = A ^ 2 - gradNormSq v_lim by ring]
      at hc
    exact hc.congr fun n ↦ (gradNormSq_sub_eq (v n) v_lim).symm
  have hv_lim : Tendsto (fun n ↦ l2NormSq (v n - v_lim)) atTop
      (𝓝 (c ^ 2 - l2NormSq v_lim)) := by
    have hc := ((tendsto_const_nhds (x := c ^ 2)).add_const (l2NormSq v_lim)).sub
      (hv_in.const_mul 2)
    rw [show c ^ 2 + l2NormSq v_lim - 2 * l2NormSq v_lim = c ^ 2 - l2NormSq v_lim by ring] at hc
    exact hc.congr fun n ↦ (hv_sub n).symm
  have hg_le : gradNormSq v_lim ≤ A ^ 2 := by
    have h0 := ge_of_tendsto hg_lim (Eventually.of_forall fun n ↦ gradNormSq_nonneg (v n - v_lim))
    linarith
  have hv_le : l2NormSq v_lim ≤ c ^ 2 := by
    have h0 := ge_of_tendsto hv_lim (Eventually.of_forall fun n ↦ l2NormSq_nonneg (v n - v_lim))
    linarith
  exact ⟨hg_lim, hv_lim, hg_le, hv_le⟩

private lemma step3_brezis_lieb_six {B : ℝ} {v : ℕ → H1R3} {v_lim : H1R3}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hae : ∀ᵐ x ∂(volume : Measure R3),
      Tendsto (fun n ↦ TauCeti.W1p.value (v n).1 x) atTop (𝓝 (TauCeti.W1p.value v_lim.1 x))) :
    Tendsto (fun n ↦ lpIntegral 6 (v n) - lpIntegral 6 (v n - v_lim))
      atTop (𝓝 (lpIntegral 6 v_lim)) := by
  let f : ℕ → R3 → ℝ := fun n ↦ TauCeti.W1p.value (v n).1
  let g : R3 → ℝ := TauCeti.W1p.value v_lim.1
  obtain ⟨C_gn, _, hC_gn⟩ :=
    TauCeti.exists_eLpNorm_value_le_of_two_le_le_six (p := 6) (by norm_num) le_rfl
  have hbdd : ∃ M < ∞, ∀ᶠ n in atTop, eLpNorm (f n) (ENNReal.ofReal 6) volume ≤ M := by
    refine ⟨C_gn * ENNReal.ofReal B,
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top, Eventually.of_forall fun n ↦ ?_⟩
    have hb := hC_gn (v n).1; rw [← ofReal_norm] at hb
    exact hb.trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hB n)) (zero_le : (0 : ℝ≥0∞) ≤ C_gn))
  have hbl := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal (q := 6) (by norm_num)
    (fun n ↦ (memLp_value_of_two_le_six (by norm_num) le_rfl (v n)).aestronglyMeasurable)
    (memLp_value_of_two_le_six (by norm_num) le_rfl v_lim) hae hbdd
  simp only [Real.norm_eq_abs] at hbl
  rw [← lpIntegral_def 6 v_lim] at hbl
  refine hbl.congr fun n ↦ ?_
  have hw_eq : (∫ x : R3, |f n x - g x| ^ (6 : ℝ)) = lpIntegral 6 (v n - v_lim) := by
    rw [lpIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_top_iff.mp (TauCeti.W1p.value_sub_ae (v n).1 v_lim.1)] with x hx
    dsimp only [f, g] at hx ⊢; rw [Submodule.coe_sub, hx, Pi.sub_apply]
  rw [← lpIntegral_def 6 (v n), hw_eq]

private lemma step3_weightedActionJDeriv_self_tendsto {a b A p lam_lim B : ℝ}
    (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hB_nn : 0 ≤ B)
    {v : ℕ → H1R3} {lam : ℕ → ℝ} (hB : ∀ n, ‖v n‖ ≤ B)
    (hLag : Tendsto (fun n ↦ ‖kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)‖)
      atTop (𝓝 0))
    (hlam : Tendsto lam atTop (𝓝 lam_lim))
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2))) :
    Tendsto (fun n ↦ weightedActionJDeriv a b A p lam_lim (v n) (v n)) atTop (𝓝 0) := by
  have hop : Tendsto (fun n ↦ ‖weightedActionJDeriv a b A p lam_lim (v n) -
      (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n))‖) atTop (𝓝 0) := by
    have hcoef : Tendsto (fun n ↦ (|b| * |A ^ 2 - gradNormSq (v n)| + |lam n - lam_lim|) * B)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ |A ^ 2 - gradNormSq (v n)|) atTop (𝓝 0) := by
        have hs := (tendsto_const_nhds (x := A ^ 2)).sub hgrad
        rw [sub_self] at hs
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hs
      have h2 : Tendsto (fun n ↦ |lam n - lam_lim|) atTop (𝓝 0) := by
        have hs := hlam.sub (tendsto_const_nhds (x := lam_lim))
        rw [sub_self] at hs
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hs
      simpa only [mul_zero, add_zero, zero_mul] using ((h1.const_mul |b|).add h2).mul_const B
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcoef
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hev0 : (weightedActionJDeriv a b A p lam_lim (v n) -
        (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n))) h =
        weightedActionJDeriv a b A p lam_lim (v n) h -
          (kirchhoffEnergyDeriv a b p (v n) h - lam n * massFunctionalDeriv (v n) h) := rfl
    have hev : (weightedActionJDeriv a b A p lam_lim (v n) -
        (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n))) h =
        b * (A ^ 2 - gradNormSq (v n)) *
          ⟪TauCeti.W1p.gradient (v n).1, TauCeti.W1p.gradient h.1⟫_ℝ +
        (lam n - lam_lim) * ⟪TauCeti.W1p.value (v n).1, TauCeti.W1p.value h.1⟫_ℝ := by
      rw [hev0, weightedActionJDeriv_apply hp2 hp6,
        kirchhoffEnergyDeriv_sub_mul_massFunctionalDeriv hp2 hp6]; ring
    rw [hev, Real.norm_eq_abs]
    have hg_le : |⟪TauCeti.W1p.gradient (v n).1, TauCeti.W1p.gradient h.1⟫_ℝ| ≤ B * ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((TauCeti.W1p.norm_gradient_le (v n).1).trans (hB n))
        (TauCeti.W1p.norm_gradient_le h.1) (norm_nonneg _) hB_nn)
    have hv_le : |⟪TauCeti.W1p.value (v n).1, TauCeti.W1p.value h.1⟫_ℝ| ≤ B * ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((TauCeti.W1p.norm_value_le (v n).1).trans (hB n))
        (TauCeti.W1p.norm_value_le h.1) (norm_nonneg _) hB_nn)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    calc |b| * |A ^ 2 - gradNormSq (v n)| *
            |⟪TauCeti.W1p.gradient (v n).1, TauCeti.W1p.gradient h.1⟫_ℝ| +
          |lam n - lam_lim| * |⟪TauCeti.W1p.value (v n).1, TauCeti.W1p.value h.1⟫_ℝ|
        ≤ |b| * |A ^ 2 - gradNormSq (v n)| * (B * ‖h‖) + |lam n - lam_lim| * (B * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hg_le (by positivity))
            (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _))
      _ = (|b| * |A ^ 2 - gradNormSq (v n)| + |lam n - lam_lim|) * B * ‖h‖ := by ring
  have hnormJ : Tendsto (fun n ↦ ‖weightedActionJDeriv a b A p lam_lim (v n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hop.add hLag)
    simpa only [sub_add_cancel] using norm_add_le
      (weightedActionJDeriv a b A p lam_lim (v n) -
        (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n)))
      (kirchhoffEnergyDeriv a b p (v n) - lam n • massFunctionalDeriv (v n))
  refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
    (by simpa only [zero_mul] using hnormJ.mul_const B)
  exact ((weightedActionJDeriv a b A p lam_lim (v n)).le_opNorm (v n)).trans
    (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))

private lemma weightedActionJDeriv_self_eq {a b A p lam : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (u : H1R3) :
    weightedActionJDeriv a b A p lam u u =
      (a + b * A ^ 2) * gradNormSq u - lam * l2NormSq u - lpIntegral p u - lpIntegral 6 u := by
  have hp0 : 0 < p := by linarith
  rw [weightedActionJDeriv_apply hp2 hp6 a b A lam u u]
  have hg : ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient u.1⟫_ℝ = gradNormSq u := by
    rw [real_inner_self_eq_norm_sq, gradNormSq_def]
  have hv : ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value u.1⟫_ℝ = l2NormSq u := by
    rw [real_inner_self_eq_norm_sq, l2NormSq_def]
  have hip : (∫ x : R3, |TauCeti.W1p.value u.1 x| ^ (p - 2) *
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value u.1 x) = lpIntegral p u := by
    rw [lpIntegral_def]
    exact integral_congr_ae
      (Eventually.of_forall fun x ↦ abs_rpow_sub_two_mul_self_sq hp0 (TauCeti.W1p.value u.1 x))
  have hi6 : (∫ x : R3, (TauCeti.W1p.value u.1 x) ^ 5 * TauCeti.W1p.value u.1 x) =
      lpIntegral 6 u := by
    rw [lpIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [← abs_rpow_four_mul_self (TauCeti.W1p.value u.1 x)]
      exact abs_rpow_sub_two_mul_self_sq (by norm_num : (0 : ℝ) < 6) (TauCeti.W1p.value u.1 x))
  rw [hg, hv, hip, hi6]

private lemma step3_gammaStar_le_of_l1_pos {a b A c lam_lim : ℝ} {v : ℕ → H1R3} {v_lim : H1R3}
    (ha : 0 < a) (hb : 0 < b) (hlam_neg : lam_lim < 0) (hg_le : gradNormSq v_lim ≤ A ^ 2)
    (hg_w : Tendsto (fun n ↦ gradNormSq (v n - v_lim)) atTop (𝓝 (A ^ 2 - gradNormSq v_lim)))
    (hm_w : Tendsto (fun n ↦ l2NormSq (v n - v_lim)) atTop (𝓝 (c ^ 2 - l2NormSq v_lim)))
    (hl6_w : Tendsto (fun n ↦ lpIntegral 6 (v n - v_lim)) atTop
      (𝓝 ((a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)) +
        (b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
          b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim))))
    (hl₁_pos : 0 < a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)) :
    gammaStar a b ≤
      (1 / 3 : ℝ) * (a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)) +
      (1 / 12 : ℝ) * (b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
        b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim) := by
  set l₁ : ℝ := a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)
  set l₂ : ℝ := b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
    b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim
  have hl₂_nn : 0 ≤ l₂ :=
    add_nonneg (mul_nonneg hb.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hg_le)) (gradNormSq_nonneg _))
  set S := sobolevBestConstS
  have hS_pos : 0 < S := sobolevBestConstS_pos
  have heq_w : Tendsto (fun n ↦ a * gradNormSq (v n - v_lim) - lam_lim * l2NormSq (v n - v_lim))
      atTop (𝓝 l₁) := (hg_w.const_mul a).sub (hm_w.const_mul lam_lim)
  have h_l₂_seq : Tendsto (fun n ↦ b * (gradNormSq (v n - v_lim)) ^ 2 +
      b * gradNormSq (v n - v_lim) * gradNormSq v_lim) atTop (𝓝 l₂) :=
    ((hg_w.pow 2).const_mul b).add ((hg_w.const_mul b).mul_const (gradNormSq v_lim))
  have hsys1 : a * S * (l₁ + l₂) ^ (1 / 3 : ℝ) ≤ l₁ := by
    have hlhs : Tendsto (fun n ↦ a * S * (lpIntegral 6 (v n - v_lim)) ^ (1 / 3 : ℝ)) atTop
        (𝓝 (a * S * (l₁ + l₂) ^ (1 / 3 : ℝ))) :=
      ((Real.continuousAt_rpow_const _ (1 / 3 : ℝ) (Or.inr (by positivity))).tendsto.comp
        hl6_w).const_mul (a * S)
    refine le_of_tendsto_of_tendsto' hlhs heq_w fun n ↦ ?_
    have hs := mul_le_mul_of_nonneg_left (sobolev_h1_integral_ineq (v n - v_lim)) ha.le
    have hm_nn := mul_nonneg (neg_nonneg.mpr hlam_neg.le) (l2NormSq_nonneg (v n - v_lim))
    linarith
  have hsys2 : b * S ^ 2 * (l₁ + l₂) ^ (2 / 3 : ℝ) ≤ l₂ := by
    have hlhs : Tendsto (fun n ↦ b * S ^ 2 * (lpIntegral 6 (v n - v_lim)) ^ (2 / 3 : ℝ)) atTop
        (𝓝 (b * S ^ 2 * (l₁ + l₂) ^ (2 / 3 : ℝ))) :=
      ((Real.continuousAt_rpow_const _ (2 / 3 : ℝ) (Or.inr (by positivity))).tendsto.comp
        hl6_w).const_mul (b * S ^ 2)
    refine le_of_tendsto_of_tendsto' hlhs h_l₂_seq fun n ↦ ?_
    have hsq := pow_le_pow_left₀
      (mul_nonneg hS_pos.le (Real.rpow_nonneg (lpIntegral_nonneg 6 _) _))
      (sobolev_h1_integral_ineq (v n - v_lim)) 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul (lpIntegral_nonneg 6 _), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
      at hsq
    have hb_sq := mul_le_mul_of_nonneg_left hsq hb.le
    have hextra := mul_nonneg (mul_nonneg hb.le (gradNormSq_nonneg (v n - v_lim)))
      (gradNormSq_nonneg v_lim)
    linarith
  have hl₂_pos : 0 < l₂ := lt_of_lt_of_le (by positivity) hsys2
  obtain ⟨ht₀_le, hs₀_le⟩ := (system_unique_and_ge ha hb).2.2.2.2.2 l₁ l₂ hl₁_pos hl₂_pos
    (sub_nonneg.mpr hsys1) (sub_nonneg.mpr hsys2)
  rw [← gammaStar_eq_system_val ha hb]; linarith

private lemma step3_weightedActionJ_limit_eq {a b A p c lam_lim L₆ : ℝ}
    {v : ℕ → H1R3} {v_lim : H1R3}
    (hv_sph : ∀ n, v n ∈ massSphereS c)
    (hE : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
      (𝓝 (mountainPassLevel a b p c (barrierK a b p c))))
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)))
    (hlp : Tendsto (fun n ↦ lpIntegral p (v n)) atTop (𝓝 (lpIntegral p v_lim)))
    (hbl6 : Tendsto (fun n ↦ lpIntegral 6 (v n) - lpIntegral 6 (v n - v_lim))
      atTop (𝓝 (lpIntegral 6 v_lim)))
    (hl6_w : Tendsto (fun n ↦ lpIntegral 6 (v n - v_lim)) atTop (𝓝 L₆)) :
    mountainPassLevel a b p c (barrierK a b p c) - (lam_lim / 2) * c ^ 2 + (b / 4) * A ^ 4 =
      weightedActionJ a b A p lam_lim v_lim +
        ((a + b * A ^ 2) / 2) * (A ^ 2 - gradNormSq v_lim) -
        (lam_lim / 2) * (c ^ 2 - l2NormSq v_lim) - (1 / 6 : ℝ) * L₆ := by
  have hJ_lim1 : Tendsto (fun n ↦ weightedActionJ a b A p lam_lim (v n)) atTop
      (𝓝 (mountainPassLevel a b p c (barrierK a b p c) - (lam_lim / 2) * c ^ 2 +
        (b / 4) * A ^ 4)) := by
    have hrew : (fun n ↦ weightedActionJ a b A p lam_lim (v n)) = fun n ↦
        kirchhoffEnergy a b p (v n) - (lam_lim / 2) * c ^ 2 +
          (b * A ^ 2 / 2) * gradNormSq (v n) - (b / 4) * (gradNormSq (v n)) ^ 2 := by
      ext n
      rw [weightedActionJ_def, kirchhoffEnergy_def, mem_massSphereS_iff_l2NormSq.mp (hv_sph n)]
      ring
    rw [hrew]
    have hc1 := ((hE.sub_const ((lam_lim / 2) * c ^ 2)).add
      (hgrad.const_mul (b * A ^ 2 / 2))).sub ((hgrad.pow 2).const_mul (b / 4))
    have heq1 : mountainPassLevel a b p c (barrierK a b p c) - (lam_lim / 2) * c ^ 2 +
        (b * A ^ 2 / 2) * A ^ 2 - (b / 4) * (A ^ 2) ^ 2 =
        mountainPassLevel a b p c (barrierK a b p c) - (lam_lim / 2) * c ^ 2 +
          (b / 4) * A ^ 4 := by ring
    rwa [heq1] at hc1
  have hJ_lim2 : Tendsto (fun n ↦ weightedActionJ a b A p lam_lim (v n)) atTop
      (𝓝 (weightedActionJ a b A p lam_lim v_lim +
        ((a + b * A ^ 2) / 2) * (A ^ 2 - gradNormSq v_lim) -
        (lam_lim / 2) * (c ^ 2 - l2NormSq v_lim) - (1 / 6 : ℝ) * L₆)) := by
    have hl6_vn : Tendsto (fun n ↦ lpIntegral 6 (v n) - lpIntegral 6 v_lim) atTop (𝓝 L₆) := by
      have hs := (hbl6.sub_const (lpIntegral 6 v_lim)).add hl6_w
      rw [sub_self, zero_add] at hs
      exact hs.congr fun n ↦ by ring
    have hrew : (fun n ↦ weightedActionJ a b A p lam_lim (v n)) = fun n ↦
        weightedActionJ a b A p lam_lim v_lim +
          ((a + b * A ^ 2) / 2) * (gradNormSq (v n) - gradNormSq v_lim) -
          (lam_lim / 2) * (c ^ 2 - l2NormSq v_lim) -
          (1 / p) * (lpIntegral p (v n) - lpIntegral p v_lim) -
          (1 / 6 : ℝ) * (lpIntegral 6 (v n) - lpIntegral 6 v_lim) := by
      ext n
      rw [weightedActionJ_def, weightedActionJ_def, mem_massSphereS_iff_l2NormSq.mp (hv_sph n)]
      ring
    rw [hrew]
    have hc2 := (((((tendsto_const_nhds (x := weightedActionJ a b A p lam_lim v_lim)).add
      ((hgrad.sub_const (gradNormSq v_lim)).const_mul ((a + b * A ^ 2) / 2))).sub_const
        ((lam_lim / 2) * (c ^ 2 - l2NormSq v_lim))).sub
          ((hlp.sub_const (lpIntegral p v_lim)).const_mul (1 / p))).sub
            (hl6_vn.const_mul (1 / 6 : ℝ)))
    simpa only [sub_self, mul_zero, sub_zero] using hc2
  exact tendsto_nhds_unique hJ_lim1 hJ_lim2

private lemma step3_missing_critical_tendsto {a b A p c lam_lim : ℝ}
    (hp2 : 2 ≤ p) (hp6 : p ≤ 6) {v : ℕ → H1R3} {v_lim : H1R3}
    (hv_sph : ∀ n, v n ∈ massSphereS c)
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)))
    (hlp : Tendsto (fun n ↦ lpIntegral p (v n)) atTop (𝓝 (lpIntegral p v_lim)))
    (hsol_v : IsWeightedWeakEllipticSol a b A p lam_lim v_lim)
    (hbl6 : Tendsto (fun n ↦ lpIntegral 6 (v n) - lpIntegral 6 (v n - v_lim))
      atTop (𝓝 (lpIntegral 6 v_lim)))
    (hJ_self : Tendsto (fun n ↦ weightedActionJDeriv a b A p lam_lim (v n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpIntegral 6 (v n - v_lim)) atTop
      (𝓝 ((a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)) +
        (b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
          b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim))) := by
  have hJv_zero : weightedActionJDeriv a b A p lam_lim v_lim v_lim = 0 := by
    have hz := (weightedActionJDeriv_eq_zero_iff_isWeightedWeakEllipticSol hp2 hp6
      a b A lam_lim v_lim).mpr hsol_v
    rw [hz]; rfl
  have hrew : (fun n ↦ lpIntegral 6 (v n - v_lim)) = fun n ↦
      (a + b * A ^ 2) * (gradNormSq (v n) - gradNormSq v_lim) -
        lam_lim * (c ^ 2 - l2NormSq v_lim) -
        (lpIntegral p (v n) - lpIntegral p v_lim) -
        ((lpIntegral 6 (v n) - lpIntegral 6 (v n - v_lim)) - lpIntegral 6 v_lim) -
        (weightedActionJDeriv a b A p lam_lim (v n) (v n) -
          weightedActionJDeriv a b A p lam_lim v_lim v_lim) := by
    ext n
    rw [weightedActionJDeriv_self_eq hp2 hp6 (v n),
      weightedActionJDeriv_self_eq hp2 hp6 v_lim,
      mem_massSphereS_iff_l2NormSq.mp (hv_sph n)]; ring
  rw [hrew]
  have hlim := (((((hgrad.sub_const (gradNormSq v_lim)).const_mul (a + b * A ^ 2)).sub_const
    (lam_lim * (c ^ 2 - l2NormSq v_lim))).sub (hlp.sub_const (lpIntegral p v_lim))).sub
      (hbl6.sub_const (lpIntegral 6 v_lim))).sub
        (hJ_self.sub_const (weightedActionJDeriv a b A p lam_lim v_lim v_lim))
  have heq_lim : (a + b * A ^ 2) * (A ^ 2 - gradNormSq v_lim) -
      lam_lim * (c ^ 2 - l2NormSq v_lim) - (lpIntegral p v_lim - lpIntegral p v_lim) -
      (lpIntegral 6 v_lim - lpIntegral 6 v_lim) -
      (0 - weightedActionJDeriv a b A p lam_lim v_lim v_lim) =
      (a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)) +
        (b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
          b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim) := by
    rw [hJv_zero]; ring
  rwa [heq_lim] at hlim

private lemma step3_l1_eq_zero {a b A p c lam_lim : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    (hlam_neg : lam_lim < 0)
    {v : ℕ → H1R3} {v_lim : H1R3}
    (hv_sph : ∀ n, v n ∈ massSphereS c)
    (hE : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
      (𝓝 (mountainPassLevel a b p c (barrierK a b p c))))
    (hgrad : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)))
    (hlp : Tendsto (fun n ↦ lpIntegral p (v n)) atTop (𝓝 (lpIntegral p v_lim)))
    (hmult : lam_lim * c ^ 2 = (betaP p - 1) * lpIntegral p v_lim)
    (hsol_v : IsWeightedWeakEllipticSol a b A p lam_lim v_lim)
    (hg_w : Tendsto (fun n ↦ gradNormSq (v n - v_lim)) atTop (𝓝 (A ^ 2 - gradNormSq v_lim)))
    (hm_w : Tendsto (fun n ↦ l2NormSq (v n - v_lim)) atTop (𝓝 (c ^ 2 - l2NormSq v_lim)))
    (hg_le : gradNormSq v_lim ≤ A ^ 2)
    (hm_le : l2NormSq v_lim ≤ c ^ 2)
    (hbl6 : Tendsto (fun n ↦ lpIntegral 6 (v n) - lpIntegral 6 (v n - v_lim))
      atTop (𝓝 (lpIntegral 6 v_lim)))
    (hJ_self : Tendsto (fun n ↦ weightedActionJDeriv a b A p lam_lim (v n) (v n)) atTop (𝓝 0)) :
    a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim) = 0 := by
  have hp2 : 2 < p := by linarith only [hp14]
  have hp0 : 0 < p := by linarith only [hp14]
  let l₁ : ℝ := a * (A ^ 2 - gradNormSq v_lim) - lam_lim * (c ^ 2 - l2NormSq v_lim)
  let l₂ : ℝ := b * (A ^ 2 - gradNormSq v_lim) ^ 2 +
    b * (A ^ 2 - gradNormSq v_lim) * gradNormSq v_lim
  have hl₁_nn : 0 ≤ l₁ :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hlam_neg.le (sub_nonneg.mpr hm_le)).trans
      (mul_nonneg ha.le (sub_nonneg.mpr hg_le)))
  rcases eq_or_lt_of_le hl₁_nn with hl₁_zero | hl₁_pos
  · exact hl₁_zero.symm
  · exfalso
    have hl6_w :=
      step3_missing_critical_tendsto hp2.le hp6.le hv_sph hgrad hlp hsol_v hbl6 hJ_self
    have hstar_le : gammaStar a b ≤ (1 / 3 : ℝ) * l₁ + (1 / 12 : ℝ) * l₂ :=
      step3_gammaStar_le_of_l1_pos ha hb hlam_neg hg_le hg_w hm_w hl6_w hl₁_pos
    have hJ_raw :=
      step3_weightedActionJ_limit_eq (lam_lim := lam_lim) hv_sph hE hgrad hlp hbl6 hl6_w
    have hJ_eq : mountainPassLevel a b p c (barrierK a b p c) - (lam_lim / 2) * c ^ 2 +
        (b / 4) * A ^ 4 =
        weightedActionJ a b A p lam_lim v_lim + (1 / 3 : ℝ) * l₁ + (1 / 12 : ℝ) * l₂ +
          (b * A ^ 2 / 4) * (A ^ 2 - gradNormSq v_lim) := by
      rw [hJ_raw]; dsimp only [l₁, l₂]; ring
    have hμ : 0 < a + b * A ^ 2 := add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (sq_nonneg A))
    rw [weightedActionJ_eq_quarter_decomp hμ hp2 hp6 hsol_v] at hJ_eq
    have halg1 : ((a + b * A ^ 2) / 4) * gradNormSq v_lim +
        (b * A ^ 2 / 4) * (A ^ 2 - gradNormSq v_lim) =
        (a / 4) * gradNormSq v_lim + (b / 4) * A ^ 4 := by ring
    have hlam_m_ge : (lam_lim / 4) * c ^ 2 ≤ (lam_lim / 4) * l2NormSq v_lim := by
      nlinarith only [hlam_neg, hm_le]
    have hlp_coef : (3 / 4 : ℝ) * (lam_lim * c ^ 2) + (1 / (2 * p)) * lpIntegral p v_lim =
        ((3 * p - 14) / (8 * p)) * lpIntegral p v_lim := by
      rw [hmult, betaP_def]; field_simp [hp0.ne']; ring
    have h3p : 0 ≤ 3 * p - 14 := by linarith only [hp14]
    have h8p : 0 ≤ 8 * p := mul_nonneg (by norm_num) hp0.le
    have hlp_term_nn : 0 ≤ ((3 * p - 14) / (8 * p)) * lpIntegral p v_lim :=
      mul_nonneg (div_nonneg h3p h8p) (lpIntegral_nonneg p v_lim)
    have hγ_ge : gammaStar a b ≤ mountainPassLevel a b p c (barrierK a b p c) := by
      have hg_nn : 0 ≤ (a / 4) * gradNormSq v_lim :=
        mul_nonneg (div_nonneg ha.le (by norm_num)) (gradNormSq_nonneg v_lim)
      have hl6_nn : 0 ≤ (1 / 12 : ℝ) * lpIntegral 6 v_lim :=
        mul_nonneg (by norm_num) (lpIntegral_nonneg 6 v_lim)
      linarith only [hJ_eq, halg1, hstar_le, hlam_m_ge, hlp_coef, hlp_term_nn, hg_nn, hl6_nn]
    have hup := lemma_m_p_l_upbdd ha hb hp14 hp6 hc
    linarith only [hγ_ge, hup]

private lemma step3_strong_tendsto {a lam_lim : ℝ} (ha : 0 < a) (hlam_neg : lam_lim < 0)
    {v : ℕ → H1R3} {v_lim : H1R3}
    (heq_zero : Tendsto
      (fun n ↦ a * gradNormSq (v n - v_lim) - lam_lim * l2NormSq (v n - v_lim)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 v_lim) := by
  have hg0 : Tendsto (fun n ↦ gradNormSq (v n - v_lim)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ gradNormSq_nonneg _) (fun n ↦ ?_)
      (by simpa only [zero_div] using heq_zero.div_const a)
    rw [le_div_iff₀ ha, mul_comm]
    linarith [mul_nonneg (neg_nonneg.mpr hlam_neg.le) (l2NormSq_nonneg (v n - v_lim))]
  have hm0 : Tendsto (fun n ↦ l2NormSq (v n - v_lim)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ l2NormSq_nonneg _) (fun n ↦ ?_)
      (by simpa only [zero_div] using heq_zero.div_const (-lam_lim))
    rw [le_div_iff₀ (neg_pos.mpr hlam_neg)]
    linarith [mul_nonneg ha.le (gradNormSq_nonneg (v n - v_lim))]
  have hsq0 : Tendsto (fun n ↦ ‖v n - v_lim‖ ^ 2) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n ↦ l2NormSq (v n - v_lim) + gradNormSq (v n - v_lim))
        atTop (𝓝 0) := by simpa only [add_zero] using hm0.add hg0
    exact hadd.congr fun n ↦ (norm_sq_eq_l2NormSq_add_gradNormSq (v n - v_lim)).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### Main ground-state existence theorems -/

/-- Existence of a radial normalized ground state: for all $a, b > 0$, $\frac{14}{3} \le p < 6$,
and $c > 0$, there exists $(u, \lambda) \in S_r(c) \times (-\infty, 0)$ belonging to the Pohozaev
manifold $V(c)$, solving the critical Kirchhoff equation weakly in $H^1(\mathbb{R}^3)$, and
attaining $E(u) = \inf_{w \in V(c)} E(w)$. -/
theorem exists_radial_normalized_ground_state {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ (u : H1R3) (lam : ℝ),
      u ∈ radialMassSphere c ∧
      u ∈ pohozaevManifold a b p c ∧
      lam < 0 ∧
      IsWeakKirchhoffSol a b p u lam ∧
      kirchhoffEnergy a b p u = pohozaevInfimum a b p c := by
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨⟨v, lam, v_lim, L_grad, B, hB_nn, hB, hL_nn, hv_rad, hE, hP, hLag, hweak, hLq, hae,
    hgrad⟩⟩ := step1_extract_radial_subseq ha hb hp14 hp6 hc
  have hv_sph : ∀ n, v n ∈ massSphereS c := fun n ↦ (mem_radialMassSphere_iff.mp (hv_rad n)).1
  have hlp := (eLpNorm_sub_and_lpIntegral_tendsto hp2.le hp6.le (hLq p hp2 hp6)).2
  obtain ⟨lam_lim, hlam, hmult⟩ :=
    step2_multiplier_tendsto hp2.le hp6.le hc hB hv_sph hP hLag hlp
  have hv_ne : v_lim ≠ 0 := step2_v_lim_ne_zero ha hb hp14 hp6 hc hL_nn hE hP hgrad hlp
  have hlp_pos : 0 < lpIntegral p v_lim := lpIntegral_pos_of_ne_zero hp2.le hp6.le hv_ne
  have hlam_neg : lam_lim < 0 := by
    have hprod_neg : lam_lim * c ^ 2 < 0 := by
      rw [hmult]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (betaP_lt_one hp0 hp6)) hlp_pos
    nlinarith [sq_pos_of_pos hc, hprod_neg]
  let A : ℝ := √L_grad
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = L_grad := Real.sq_sqrt hL_nn
  have hgrad_A : Tendsto (fun n ↦ gradNormSq (v n)) atTop (𝓝 (A ^ 2)) := by rwa [hA_sq]
  have hsol_w :=
    step3_isWeightedWeakEllipticSol hp14 hp6 hB_nn hB hLag hlam hgrad_A hweak hLq
  obtain ⟨hg_w, hm_w, hg_le, hm_le⟩ := step3_weak_norm_splitting hv_sph hgrad_A hweak
  have hbl6 := step3_brezis_lieb_six hB hae
  have hJ_self :=
    step3_weightedActionJDeriv_self_tendsto hp2.le hp6.le hB_nn hB hLag hlam hgrad_A
  have hl1_zero := step3_l1_eq_zero ha hb hp14 hp6 hc hlam_neg hv_sph hE hgrad_A hlp hmult
    hsol_w hg_w hm_w hg_le hm_le hbl6 hJ_self
  have heq_zero : Tendsto
      (fun n ↦ a * gradNormSq (v n - v_lim) - lam_lim * l2NormSq (v n - v_lim)) atTop (𝓝 0) := by
    rw [← hl1_zero]
    exact (hg_w.const_mul a).sub (hm_w.const_mul lam_lim)
  have hv_tendsto : Tendsto v atTop (𝓝 v_lim) := step3_strong_tendsto ha hlam_neg heq_zero
  have hv_lim_rad : v_lim ∈ radialMassSphere c :=
    (isClosed_radialMassSphere c).mem_of_tendsto hv_tendsto (Eventually.of_forall hv_rad)
  have hv_lim_sph : v_lim ∈ massSphereS c := (mem_radialMassSphere_iff.mp hv_lim_rad).1
  have hA_eq : A = ‖TauCeti.W1p.gradient v_lim.1‖ := by
    have hg_cont := (continuous_gradNormSq.tendsto v_lim).comp hv_tendsto
    have hsq_eq : A ^ 2 = ‖TauCeti.W1p.gradient v_lim.1‖ ^ 2 := by
      rw [← gradNormSq_def]
      exact tendsto_nhds_unique hgrad_A hg_cont
    exact (sq_eq_sq₀ hA_nn (norm_nonneg _)).mp hsq_eq
  have hsol : IsWeakKirchhoffSol a b p v_lim lam_lim := by
    rw [isWeakKirchhoffSol_iff_weighted]
    rwa [← hA_eq]
  have hpoh : v_lim ∈ pohozaevManifold a b p c :=
    pohozaev_of_weakKirchhoffSol ha hb hp2 hp6 hv_lim_sph hsol
  have hE_eq : kirchhoffEnergy a b p v_lim = pohozaevInfimum a b p c := by
    have hE_cont := ((continuous_kirchhoffEnergy (a := a) (b := b) hp2.le hp6.le).tendsto
      v_lim).comp hv_tendsto
    exact (tendsto_nhds_unique hE_cont hE).trans (lemma_gammac_mc ha hb hp14 hp6 hc).1.symm
  exact ⟨v_lim, lam_lim, hv_lim_rad, hpoh, hlam_neg, hsol, hE_eq⟩

/-- Existence of a normalized ground-state solution for the critical Kirchhoff equation: for all
$a, b > 0$, $\frac{14}{3} \le p < 6$, and $c > 0$, there exists $(u, \lambda) \in S(c) \times
\mathbb{R}$ solving $-(a + b \|\nabla u\|_2^2) \Delta u = \lambda u + |u|^{p-2} u + u^5$ weakly in
$H^1(\mathbb{R}^3)$ and attaining the ground-state Pohozaev infimum
$E(u) = \inf_{v \in V(c)} E(v)$. -/
theorem exists_normalized_ground_state {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ (u : H1R3) (lam : ℝ),
      u ∈ massSphereS c ∧
      IsWeakKirchhoffSol a b p u lam ∧
      kirchhoffEnergy a b p u = pohozaevInfimum a b p c := by
  obtain ⟨u, lam, hu_rad, _, _, hsol, hE⟩ :=
    exists_radial_normalized_ground_state ha hb hp14 hp6 hc
  exact ⟨u, lam, (mem_radialMassSphere_iff.mp hu_rad).1, hsol, hE⟩

/-- Existence of an opposite-sign pair of distinct radial normalized ground states $(u, \lambda)$
and $(-u, \lambda)$ on $S_r(c)$ for all $a, b > 0$, $\frac{14}{3} \le p < 6$, and $c > 0$. -/
theorem exists_ground_state_pair {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ (u : H1R3) (lam : ℝ),
      u ≠ -u ∧
      u ∈ radialMassSphere c ∧ -u ∈ radialMassSphere c ∧
      IsWeakKirchhoffSol a b p u lam ∧ IsWeakKirchhoffSol a b p (-u) lam ∧
      kirchhoffEnergy a b p u = pohozaevInfimum a b p c ∧
      kirchhoffEnergy a b p (-u) = pohozaevInfimum a b p c := by
  obtain ⟨u, lam, hu_rad, _, _, hsol, hE⟩ :=
    exists_radial_normalized_ground_state ha hb hp14 hp6 hc
  obtain ⟨hu_sph, hu_rad_prop⟩ := mem_radialMassSphere_iff.mp hu_rad
  have hne : u ≠ -u := by
    intro heq
    have h2u : (2 : ℝ) • u = 0 := by
      rw [two_smul]; nth_rw 2 [heq]; exact add_neg_cancel u
    have hu0 : u = 0 := (smul_eq_zero.mp h2u).resolve_left two_ne_zero
    have hl2 := mem_massSphereS_iff_l2NormSq.mp hu_sph
    rw [hu0, l2NormSq_zero] at hl2
    exact (sq_pos_of_pos hc).ne hl2
  have hneg_rad : -u ∈ radialMassSphere c :=
    mem_radialMassSphere_iff.mpr ⟨neg_mem_massSphereS_iff.mpr hu_sph, hu_rad_prop.neg⟩
  exact ⟨u, lam, hne, hu_rad, hneg_rad, hsol, isWeakKirchhoffSol_neg hsol, hE,
    (kirchhoffEnergy_neg a b p u).trans hE⟩

/-- Concrete intended-domain ground-state existence and strict energy positivity at $a = 1$,
$b = 1$, $p = 5$, and $c = 1$. -/
theorem exists_normalized_ground_state_example :
    ∃ (u : H1R3) (lam : ℝ),
      u ∈ radialMassSphere 1 ∧
      u ∈ pohozaevManifold 1 1 5 1 ∧
      lam < 0 ∧
      IsWeakKirchhoffSol 1 1 5 u lam ∧
      kirchhoffEnergy 1 1 5 u = pohozaevInfimum 1 1 5 1 ∧
      0 < kirchhoffEnergy 1 1 5 u := by
  obtain ⟨u, lam, hu_rad, hpoh, hlam, hsol, hE⟩ :=
    exists_radial_normalized_ground_state (a := 1) (b := 1) (p := 5) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, lam, hu_rad, hpoh, hlam, hsol, hE, ?_⟩
  rw [hE]
  exact pohozaevInfimum_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2103_07174
