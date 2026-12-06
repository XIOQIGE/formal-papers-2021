module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11715.Defs
public import Papers.arxiv_2108_11715.ZeroStructure
public import Papers.arxiv_2108_11715.VolterraTheory
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.GlobalAttractor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Parameter Bifurcations for Scalar Caputo Fractional Differential Equations

Formalizes Section 4 of Doan and Kloeden (arXiv:2108.11715v1):
1. **Saddle-node bifurcation** (Example 4.1, Eq. \eqref{Bifur_02}): disproof of global existence
   for $\gamma < 0$ or $\eta < -\sqrt{\gamma}$, sharp finite-time blow-up repair, and convergence
   to $\sqrt{\gamma}$ for $\eta > -\sqrt{\gamma}$.
2. **Pitchfork bifurcation** (Example 4.2, Eq. \eqref{Bifur_03}): dissipativity, zero-set
   structure, global attraction to $\{0\}$ ($\gamma < 0$), and convergence to $\pm \sqrt{\gamma}$
   ($\gamma \ge 0$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology Bornology

private lemma rpow_inv_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : (x ^ (1 / α)) ^ α = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hα.ne', Real.rpow_one]


private lemma uniformlyAttracts_singleton_of_bound {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {x₀ : H} {D : Set H} {φ : ℝ → ℝ} (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hbd : ∀ᶠ t in atTop, ∀ y ∈ D, dist (S t y) x₀ ≤ φ t) :
    Dynamics.Semigroup.UniformlyAttracts S {x₀} D := by
  rw [Dynamics.Semigroup.uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, _, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hφ_lim δ (ENNReal.ofReal_pos.mp hδ_pos)
  filter_upwards [hbd, eventually_ge_atTop T] with t htD htT
  have htφ : φ t < δ := by
    have h1 := hT t htT; rw [Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
  refine (Metric.hausdorffESemidist_le_iff.mpr ?_).trans hδ_lt.le
  rintro _ ⟨y, hy, rfl⟩; rw [Metric.infEDist_singleton, edist_dist]
  exact ENNReal.ofReal_le_ofReal ((htD y hy).trans htφ.le)

/-! ### Part 1: Section 4 — Example 4.1 (Saddle-Node Bifurcation) and Finite-Time Blow-Up -/

/-- Saddle-node bifurcation vector field $g_\gamma(x) = \gamma - x^2$ (Eq. \eqref{Bifur_02}). -/
def saddleNodeField (γ x : ℝ) : ℝ := γ - x ^ 2

/-- Function-level definition of `saddleNodeField`. -/
lemma saddleNodeField_def (γ : ℝ) : saddleNodeField γ = fun x ↦ γ - x ^ 2 := by rfl

/-- Pointwise evaluation of `saddleNodeField`. -/
@[simp]
lemma saddleNodeField_apply (γ x : ℝ) : saddleNodeField γ x = γ - x ^ 2 := by rfl

/-- The saddle-node vector field $x \mapsto \gamma - x^2$ is $C^1$. -/
theorem contDiff_saddleNodeField (γ : ℝ) : ContDiff ℝ 1 (saddleNodeField γ) := by
  rw [saddleNodeField_def]; exact contDiff_const.sub (contDiff_id.pow 2)

/-- For $\gamma < 0$, the saddle-node vector field has no zeros. -/
theorem zeroSet_saddleNodeField_of_neg {γ : ℝ} (hγ : γ < 0) :
    zeroSet (saddleNodeField γ) = ∅ := by
  ext x; simp only [mem_zeroSet, saddleNodeField_apply, mem_empty_iff_false, iff_false]
  nlinarith [sq_nonneg x]

/-- For $\gamma \ge 0$, the zeros of $x \mapsto \gamma - x^2$ are $\pm \sqrt{\gamma}$. -/
theorem zeroSet_saddleNodeField_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    zeroSet (saddleNodeField γ) = {-Real.sqrt γ, Real.sqrt γ} := by
  ext x; simp only [mem_zeroSet, saddleNodeField_apply, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [Real.sq_sqrt hγ]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show x ^ 2 = Real.sqrt γ ^ 2 by rw [Real.sq_sqrt hγ]; linarith) with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma riemannLiouvilleIntegral_mono_lower {α a b t : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hab : a ≤ b) (hf_int : RiemannLiouvilleIntegrable α a f t)
    (hf_nn : ∀ s ∈ Ioo a t, 0 ≤ f s) :
    riemannLiouvilleIntegral α b f t ≤ riemannLiouvilleIntegral α a f t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hΓ := Real.Gamma_pos_of_pos hα
  refine setIntegral_mono_set (riemannLiouvilleIntegrable_iff.mp hf_int) ?_
    (Eventually.of_forall (Ioo_subset_Ioo_left hab))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [smul_eq_mul]
  exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hΓ.le) (hf_nn s hs)

private lemma volterra_blowup_contradiction {α c T₀ : ℝ} {u : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hc : 0 < c) (hu_cont : ContinuousOn u (Ici T₀))
    (hu_ge1 : ∀ t ≥ T₀, 1 ≤ u t)
    (hu_ineq : ∀ t ≥ T₀, c * riemannLiouvilleIntegral α T₀ (fun s ↦ (u s) ^ 2) t ≤ u t) :
    False := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  set C : ℝ := (2 * Real.Gamma (α + 1) / c) ^ (1 / α); set r : ℝ := (2 : ℝ) ^ (-(1 / α))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (one_div_pos.mpr hα.1))
  let δ : ℕ → ℝ := fun k ↦ C * r ^ k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ mul_pos hC_pos (pow_pos hr_pos k)
  have hδ_rpow : ∀ k : ℕ, (δ k) ^ α = (2 * Real.Gamma (α + 1) / c) / (2 : ℝ) ^ k := fun k ↦ by
    have hrα : r ^ α = (2 : ℝ)⁻¹ := by
      dsimp only [r]
      rw [← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hα.1.ne', Real.rpow_neg_one]
    have hrkα : (r ^ k) ^ α = ((2 : ℝ) ^ k)⁻¹ := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le, mul_comm, Real.rpow_mul hr_pos.le,
        hrα, Real.rpow_natCast, inv_pow]
    dsimp only [δ]
    rw [Real.mul_rpow hC_pos.le (pow_nonneg hr_pos.le k), rpow_inv_cancel hα.1 (by positivity),
      hrkα, ← div_eq_mul_inv]
  let T : ℕ → ℝ := fun n ↦ T₀ + ∑ k ∈ Finset.range n, δ k
  have hT_ge : ∀ n, T₀ ≤ T n := fun n ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ (hδ_pos k).le)
  set Tstar : ℝ := T₀ + C / (1 - r)
  have hT_le : ∀ n, T n ≤ Tstar := fun n ↦ by
    have hgeom : ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne,
        show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg hr_pos.le n]) (sub_pos.mpr hr_lt1).le
    dsimp only [T, Tstar]
    rw [show ∑ k ∈ Finset.range n, δ k = C * ∑ k ∈ Finset.range n, r ^ k by
      simp only [δ, ← Finset.mul_sum]]
    have : C * (1 / (1 - r)) = C / (1 - r) := by ring
    linarith [mul_le_mul_of_nonneg_left hgeom hC_pos.le]
  have hind : ∀ n : ℕ, ∀ t ≥ T n, (2 : ℝ) ^ n ≤ u t := by
    intro n; induction n with
    | zero =>
      intro t ht; simp only [T, Finset.range_zero, Finset.sum_empty, add_zero] at ht
      simpa using hu_ge1 t ht
    | succ n ih =>
      intro t ht
      have hTsucc : T (n + 1) = T n + δ n := by simp only [T, Finset.sum_range_succ]; ring
      have hTn_lt : T n < t := by linarith [hδ_pos n]
      have hu2 : ContinuousOn (fun s ↦ (u s) ^ 2) (Icc T₀ t) :=
        (hu_cont.mono fun s (hs : s ∈ Icc T₀ t) ↦ hs.1).pow 2
      have h1 := riemannLiouvilleIntegral_mono_lower hα.1 (hT_ge n)
        (hu2.riemannLiouvilleIntegrable hα.1) fun _ _ ↦ sq_nonneg _
      have h2 := riemannLiouvilleIntegral_mono_on hα.1
        (continuousOn_const.riemannLiouvilleIntegrable hα.1)
        ((hu2.mono (Icc_subset_Icc_left (hT_ge n))).riemannLiouvilleIntegrable hα.1)
        fun s hs ↦ pow_le_pow_left₀ (by positivity) (ih s hs.1.le) 2
      have hconst : riemannLiouvilleIntegral α (T n) (fun _ ↦ ((2 : ℝ) ^ n) ^ 2) t =
          ((t - T n) ^ α / Real.Gamma (α + 1)) * ((2 : ℝ) ^ n) ^ 2 := by
        simpa [smul_eq_mul] using
          riemannLiouvilleIntegral_const hα.1 hTn_lt.le (((2 : ℝ) ^ n) ^ 2)
      have hpow : (δ n) ^ α ≤ (t - T n) ^ α :=
        Real.rpow_le_rpow (hδ_pos n).le (by linarith) hα.1.le
      calc (2 : ℝ) ^ (n + 1)
          = c * (((δ n) ^ α / Real.Gamma (α + 1)) * ((2 : ℝ) ^ n) ^ 2) := by
              rw [hδ_rpow n, pow_succ]; field_simp [hc.ne', hΓ.ne', pow_ne_zero n two_ne_zero]
        _ ≤ c * (((t - T n) ^ α / Real.Gamma (α + 1)) * ((2 : ℝ) ^ n) ^ 2) := by gcongr
        _ ≤ c * riemannLiouvilleIntegral α T₀ (fun s ↦ (u s) ^ 2) t :=
              mul_le_mul_of_nonneg_left (hconst ▸ h2.trans h1) hc.le
        _ ≤ u t := hu_ineq t ((hT_ge (n + 1)).trans ht)
  set N : ℕ := Nat.ceil (max (u Tstar) 0) + 1
  have h1 := hind N Tstar (hT_le N)
  have h2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
  push_cast [N] at h2; linarith [Nat.le_ceil (max (u Tstar) 0), le_max_left (u Tstar) 0]

private lemma saddleNode_no_global_sol_of_drift {α γ η δ : ℝ} {x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hδ : 0 < δ) (hx : IsCaputoVolterraSol α (saddleNodeField γ) η x)
    (hdrift : ∀ s ≥ (0 : ℝ), δ ≤ (x s) ^ 2 - γ) : False := by
  rw [isCaputoVolterraSol_iff] at hx
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  set M : ℝ := max (Real.sqrt (2 * max γ 0)) 1; set K : ℝ := M + 2 * |η|
  have hK_pos : 0 < K := by dsimp only [K, M]; positivity
  set T₀ : ℝ := (K * Real.Gamma (α + 1) / δ) ^ (1 / α)
  have hT₀_nn : 0 ≤ T₀ := Real.rpow_nonneg (by positivity) _
  have hT₀_pow : δ * T₀ ^ α / Real.Gamma (α + 1) = K := by
    rw [rpow_inv_cancel hα.1 (by positivity)]; field_simp [hδ.ne', hΓ.ne']
  let u : ℝ → ℝ := fun t ↦ -x t
  have hu_eq : ∀ t ≥ (0 : ℝ),
      u t = -η + riemannLiouvilleIntegral α 0 (fun s ↦ (u s) ^ 2 - γ) t := fun t ht ↦ by
    have hxt := hx.2 t ht
    have hcomp : (saddleNodeField γ ∘ x) = -(fun s ↦ (u s) ^ 2 - γ) := by
      ext s; simp only [Function.comp_apply, saddleNodeField_apply, Pi.neg_apply, u, neg_sq]; ring
    rw [hcomp, riemannLiouvilleIntegral_neg] at hxt; simp only [u]; linarith
  have hrl_ge : ∀ t ≥ T₀,
      K ≤ riemannLiouvilleIntegral α 0 (fun s ↦ (u s) ^ 2 - γ) t := fun t ht ↦ by
    have hu2 : ContinuousOn (fun s ↦ (u s) ^ 2 - γ) (Icc 0 t) :=
      ((hx.1.neg.mono Icc_subset_Ici_self).pow 2).sub continuousOn_const
    have hmono := riemannLiouvilleIntegral_mono_on hα.1
      (continuousOn_const.riemannLiouvilleIntegrable hα.1) (hu2.riemannLiouvilleIntegrable hα.1)
      fun s hs ↦ by simpa [u, neg_sq] using hdrift s hs.1.le
    have hconst : riemannLiouvilleIntegral α 0 (fun _ ↦ δ) t = δ * t ^ α / Real.Gamma (α + 1) := by
      have h := riemannLiouvilleIntegral_const hα.1 (hT₀_nn.trans ht) δ
      simp only [sub_zero, smul_eq_mul] at h; rw [h]; ring
    have hpow : K ≤ δ * t ^ α / Real.Gamma (α + 1) := by
      rw [← hT₀_pow]; have := Real.rpow_le_rpow hT₀_nn ht hα.1.le; gcongr
    linarith
  have hu_ge_M : ∀ t ≥ T₀, M ≤ u t := fun t ht ↦ by
    have h1 := hu_eq t (hT₀_nn.trans ht); have h2 := hrl_ge t ht
    dsimp only [K] at h2; linarith [le_abs_self η, abs_nonneg η]
  refine volterra_blowup_contradiction (u := u) hα (by positivity : (0 : ℝ) < 1 / 4)
    (hx.1.neg.mono (Ici_subset_Ici.mpr hT₀_nn))
    (fun t ht ↦ (le_max_right _ _).trans (hu_ge_M t ht)) fun t ht ↦ ?_
  have hu2 : ContinuousOn (fun s ↦ (u s) ^ 2 - γ) (Icc 0 t) :=
    ((hx.1.neg.mono Icc_subset_Ici_self).pow 2).sub continuousOn_const
  have hu2T : ContinuousOn (fun s ↦ (u s) ^ 2) (Icc T₀ t) :=
    (hx.1.neg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₀_nn))).pow 2
  have h1 := riemannLiouvilleIntegral_mono_lower hα.1 hT₀_nn (hu2.riemannLiouvilleIntegrable hα.1)
    fun s hs ↦ by have := hdrift s hs.1.le; simp only [u, neg_sq]; linarith
  have h2 := riemannLiouvilleIntegral_mono_on (f := (1 / 2 : ℝ) • fun s ↦ (u s) ^ 2)
    (g := fun s ↦ (u s) ^ 2 - γ) hα.1
    (((continuousOn_const (c := (1 / 2 : ℝ))).mul hu2T).riemannLiouvilleIntegrable hα.1)
    ((hu2.mono (Icc_subset_Icc_left hT₀_nn)).riemannLiouvilleIntegrable hα.1) fun s hs ↦ by
      have hus : Real.sqrt (2 * max γ 0) ≤ u s := (le_max_left _ _).trans (hu_ge_M s hs.1.le)
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max γ 0)]) hus
      rw [Real.sq_sqrt (by positivity)] at hsq
      simp only [Pi.smul_apply, smul_eq_mul]; linarith [le_max_left γ 0]
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul] at h2
  have h3 := hrl_ge t ht; have h4 := hu_eq t (hT₀_nn.trans ht); dsimp only [K, M] at h3
  linarith [le_abs_self η, le_max_right (Real.sqrt (2 * max γ 0)) 1]

/-- Erratum for Example 4.1(i): for $\alpha \in (0, 1)$, $\gamma < 0$, and $\eta \in \mathbb{R}$,
${}^C D^\alpha_{0+} x(t) = \gamma - x(t)^2$ admits no global solution on $[0, \infty)$. -/
theorem saddleNode_no_global_sol_neg {α γ η : ℝ} (hα : α ∈ Ioo 0 1) (hγ : γ < 0) :
    ¬ ∃ x : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η x := fun ⟨x, hx⟩ ↦
  saddleNode_no_global_sol_of_drift hα (neg_pos.mpr hγ) hx fun s _ ↦ by
    nlinarith [sq_nonneg (x s)]

/-- Erratum for Example 4.1(ii): for $\alpha \in (0, 1)$, $\gamma \ge 0$, and
$\eta < -\sqrt{\gamma}$, ${}^C D^\alpha_{0+} x(t) = \gamma - x(t)^2$ admits no global continuous
solution on $[0, \infty)$. -/
theorem saddleNode_no_global_sol_lt_neg_sqrt {α γ η : ℝ} (hα : α ∈ Ioo 0 1)
    (hγ : 0 ≤ γ) (hη : η < -Real.sqrt γ) :
    ¬ ∃ x : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η x := by
  rintro ⟨x, hx⟩
  have hη_neg : η < 0 := lt_of_lt_of_le hη (neg_nonpos.mpr (Real.sqrt_nonneg γ))
  have hδ : 0 < η ^ 2 - γ := by
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg γ]) (by linarith : Real.sqrt γ < -η)
    rw [Real.sq_sqrt hγ, neg_sq] at hsq; linarith
  have hx' := isCaputoVolterraSol_iff.mp hx
  refine saddleNode_no_global_sol_of_drift hα hδ hx fun T hT ↦ ?_
  have hx_Icc : ContinuousOn x (Icc 0 T) := hx'.1.mono Icc_subset_Ici_self
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_Icc
  have hle : x T ≤ η := volterra_upper_barrier (G := fun _ u ↦ γ - u ^ 2) (M := η)
    (L := max R 0 + |η|) hα hT (by positivity) le_rfl hx_Icc (continuousOn_const.sub (hx_Icc.pow 2))
    (fun s hs ↦ hx'.2 s hs.1) (fun _ _ ↦ by linarith) (fun s hs ↦ by
      have hxs : |x s| ≤ max R 0 :=
        (show |x s| ≤ R by simpa only [Real.norm_eq_abs] using hR s hs).trans (le_max_left R 0)
      rw [show (γ - (x s) ^ 2) - (γ - η ^ 2) = -(x s + η) * (x s - η) by ring, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right ((abs_add_le (x s) η).trans (by linarith)) (abs_nonneg _))
    T ⟨hT, le_rfl⟩
  nlinarith

private def clampVal (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma clampVal_mem {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clampVal R u ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVal_eq {R u : ℝ} (hu : |u| ≤ R) : clampVal R u = u := by
  have h := abs_le.mp hu; simp only [clampVal, min_eq_right h.2, max_eq_right h.1]

private lemma saddleNode_clamped_lip (γ : ℝ) {R : ℝ} (hR : 0 ≤ R) (u v : ℝ) :
    |saddleNodeField γ (clampVal R u) - saddleNodeField γ (clampVal R v)| ≤ (2 * R) * |u - v| := by
  have hu := clampVal_mem hR u; have hv := clampVal_mem hR v
  have hmin : |min R u - min R v| ≤ |u - v| := by
    rcases le_total R u with h1 | h1 <;> rcases le_total R v with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcl : |clampVal R u - clampVal R v| ≤ |u - v| := by
    rw [clampVal, clampVal, max_comm (-R), max_comm (-R)]
    exact (abs_max_sub_max_le_abs _ _ (-R)).trans hmin
  rw [show saddleNodeField γ (clampVal R u) - saddleNodeField γ (clampVal R v) =
      -(clampVal R u + clampVal R v) * (clampVal R u - clampVal R v) by
        simp only [saddleNodeField_apply]; ring, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hcl (by linarith))

private lemma continuous_saddleNode_clamped (γ R : ℝ) :
    Continuous (fun u ↦ saddleNodeField γ (clampVal R u)) :=
  (contDiff_saddleNodeField γ).continuous.comp
    (continuous_const.max (continuous_const.min continuous_id))

private lemma saddleNode_unique_Icc {α γ η T R : ℝ} {x y : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_bd : ∀ s ∈ Icc 0 T, |x s| ≤ R) (hy_bd : ∀ s ∈ Icc 0 T, |y s| ≤ R)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = η + riemannLiouvilleIntegral α 0 (saddleNodeField γ ∘ x) t)
    (hy_eq : ∀ t ∈ Icc 0 T, y t = η + riemannLiouvilleIntegral α 0 (saddleNodeField γ ∘ y) t) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  have hg := continuous_saddleNode_clamped γ R
  refine volterra_unique_on_Icc (L := 2 * R) hα hT (by linarith)
    (G := fun _ u ↦ saddleNodeField γ (clampVal R u)) (f := fun _ ↦ η)
    (fun _ _ u v ↦ by simpa [Real.norm_eq_abs] using saddleNode_clamped_lip γ hR u v)
    hx_cont hy_cont (hg.comp_continuousOn hx_cont) (hg.comp_continuousOn hy_cont)
    (fun t ht ↦ by
      rw [hx_eq t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        simp only [Function.comp_apply, clampVal_eq (hx_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)])
    (fun t ht ↦ by
      rw [hy_eq t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        simp only [Function.comp_apply, clampVal_eq (hy_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)])

private lemma exists_clamped_saddleNode_sol {α γ η R : ℝ} (hα : α ∈ Ioo 0 1) (hR : 0 ≤ R) :
    ∃ z : ℝ → ℝ, IsNonAutonomousCaputoSol α (fun _ u ↦ saddleNodeField γ (clampVal R u)) η z :=
  let ⟨z, hz, _⟩ := existsUnique_isNonAutonomousCaputoSol_of_lipschitz
    (G := fun (_ : ℝ) (u : ℝ) ↦ saddleNodeField γ (clampVal R u)) hα
    ((continuous_saddleNode_clamped γ R).comp continuous_snd).continuousOn
    (fun _ _ ↦ ⟨2 * R, by linarith, fun _ _ u v ↦ saddleNode_clamped_lip γ hR u v⟩) (x₀ := η)
  ⟨z, hz⟩

private lemma saddleNode_clamped_barriers {α γ η R M : ℝ} {x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hR : 0 ≤ R) (hM : |M| ≤ R)
    (hx : IsNonAutonomousCaputoSol α (fun _ u ↦ saddleNodeField γ (clampVal R u)) η x) :
    (η ≤ M → saddleNodeField γ M ≤ 0 → ∀ t ≥ (0 : ℝ), x t ≤ M) ∧
    (M ≤ η → 0 ≤ saddleNodeField γ M → ∀ t ≥ (0 : ℝ), M ≤ x t) := by
  have hx' := isNonAutonomousCaputoSol_iff.mp hx; have hg := continuous_saddleNode_clamped γ R
  refine ⟨fun hη hG T hT ↦ volterra_upper_barrier (G := fun _ u ↦ saddleNodeField γ (clampVal R u))
      (M := M) (L := 2 * R) hα hT (by linarith) hη (hx'.1.mono Icc_subset_Ici_self)
      (hg.comp_continuousOn (hx'.1.mono Icc_subset_Ici_self)) (fun s hs ↦ hx'.2 s hs.1)
      (fun _ _ ↦ by rw [clampVal_eq hM]; exact hG)
      (fun s _ ↦ saddleNode_clamped_lip γ hR (x s) M) T ⟨hT, le_rfl⟩,
    fun hη hG T hT ↦ volterra_lower_barrier (G := fun _ u ↦ saddleNodeField γ (clampVal R u))
      (M := M) (L := 2 * R) hα hT (by linarith) hη (hx'.1.mono Icc_subset_Ici_self)
      (hg.comp_continuousOn (hx'.1.mono Icc_subset_Ici_self)) (fun s hs ↦ hx'.2 s hs.1)
      (fun _ _ ↦ by rw [clampVal_eq hM]; exact hG)
      (fun s _ ↦ saddleNode_clamped_lip γ hR (x s) M) T ⟨hT, le_rfl⟩⟩

/-- Sharp finite-time blow-up repair for Example 4.1(i)–(ii): when $\alpha \in (0, 1)$ and either
$\gamma < 0$ or ($\gamma \ge 0$, $\eta < -\sqrt{\gamma}$), there exist a maximal $T_{\max} > 0$
and a continuous solution $x$ on $[0, T_{\max})$ of ${}^C D^\alpha_{0+} x = \gamma - x^2$,
$x(0) = \eta$, unbounded below on $[0, T_{\max})$ and non-extendable beyond $T_{\max}$. -/
theorem saddleNode_finite_time_blowup {α γ η : ℝ} (hα : α ∈ Ioo 0 1)
    (hcase : γ < 0 ∨ (0 ≤ γ ∧ η < -Real.sqrt γ)) :
    ∃ Tmax > (0 : ℝ), ∃ x : ℝ → ℝ,
      IsCaputoVolterraSolOn α (saddleNodeField γ) η Tmax x ∧
      ¬ BddBelow (x '' Ico 0 Tmax) ∧
      ∀ T > Tmax, ¬ ∃ y : ℝ → ℝ, IsCaputoVolterraSolOn α (saddleNodeField γ) η T y := by
  classical
  have hno_glob : ¬ ∃ z : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η z :=
    hcase.elim (saddleNode_no_global_sol_neg hα) fun h ↦
      saddleNode_no_global_sol_lt_neg_sqrt hα h.1 h.2
  have hη_neg : saddleNodeField γ η ≤ 0 := by
    simp only [saddleNodeField_apply]
    rcases hcase with hγ | ⟨hγ, hη⟩
    · nlinarith [sq_nonneg η]
    · have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg γ]) (by linarith : Real.sqrt γ < -η)
      rw [Real.sq_sqrt hγ, neg_sq] at hsq; linarith
  let R : ℕ → ℝ := fun n ↦ |η| + (n : ℝ) + 1
  have hR_nn : ∀ n, 0 ≤ R n := fun n ↦ by dsimp only [R]; positivity
  have hR_η : ∀ n, |η| ≤ R n := fun n ↦ by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_mono : StrictMono R := fun m n hmn ↦ by
    dsimp only [R]; have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn; linarith
  let xs : ℕ → ℝ → ℝ := fun n ↦
    (exists_clamped_saddleNode_sol (α := α) (γ := γ) (η := η) hα (hR_nn n)).choose
  have hxs : ∀ n, IsNonAutonomousCaputoSol α
      (fun _ u ↦ saddleNodeField γ (clampVal (R n) u)) η (xs n) := fun n ↦
    (exists_clamped_saddleNode_sol hα (hR_nn n)).choose_spec
  have hxs' := fun n ↦ isNonAutonomousCaputoSol_iff.mp (hxs n)
  have hxs_le_η : ∀ n, ∀ t ≥ (0 : ℝ), xs n t ≤ η := fun n ↦
    (saddleNode_clamped_barriers hα (hR_nn n) (hR_η n) (hxs n)).1 le_rfl hη_neg
  have hhits : ∀ n : ℕ, ∃ t ≥ (0 : ℝ), xs n t ≤ -R n := fun n ↦ by
    by_contra hnot; push Not at hnot
    refine hno_glob ⟨xs n, isCaputoVolterraSol_iff.mpr ⟨(hxs' n).1, fun t ht ↦ ?_⟩⟩
    rw [(hxs' n).2 t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      have h2 := (hxs_le_η n s hs.1.le).trans ((le_abs_self η).trans (hR_η n))
      simp only [Function.comp_apply, clampVal_eq (abs_le.mpr ⟨(hnot s hs.1.le).le, h2⟩)]
  let S : ℕ → Set ℝ := fun n ↦ {t ∈ Ici (0 : ℝ) | xs n t ≤ -R n}
  let ts : ℕ → ℝ := fun n ↦ sInf (S n)
  have hts_mem : ∀ n, ts n ∈ S n := fun n ↦
    ((hxs' n).1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem
      (hhits n) ⟨0, fun _ ht ↦ ht.1⟩
  have hts_pos : ∀ n, 0 < ts n := fun n ↦ lt_of_le_of_ne (hts_mem n).1 fun h0 ↦ by
    have h1 := (hts_mem n).2; rw [← h0, (hxs n).at_zero] at h1
    dsimp only [R] at h1; linarith [neg_abs_le η, Nat.cast_nonneg (α := ℝ) n]
  have hxs_ts : ∀ n, xs n (ts n) = -R n := fun n ↦ le_antisymm (hts_mem n).2 <| by
    by_contra hlt; push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (((hxs' n).1 (ts n) (hts_mem n).1).eventually (Iio_mem_nhds hlt)))
    set s : ℝ := max 0 (ts n - ε / 2)
    have hs_lt : s < ts n := max_lt (hts_pos n) (by linarith)
    have hs_dist : dist s (ts n) < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) (ts n - ε / 2)]
    exact not_le.mpr hs_lt
      (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨le_max_left _ _, (hball hs_dist (le_max_left _ _)).le⟩)
  have hxs_bd_Icc : ∀ n, ∀ s ∈ Icc 0 (ts n), |xs n s| ≤ R n := fun n s hs ↦
    abs_le.mpr ⟨(eq_or_lt_of_le hs.2).elim (fun h ↦ by rw [h, hxs_ts n]) fun hlt ↦ by
      by_contra hlt'
      exact not_le.mpr hlt (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hs.1, (not_le.mp hlt').le⟩),
      (hxs_le_η n s hs.1).trans ((le_abs_self η).trans (hR_η n))⟩
  have hxs_eq_raw : ∀ n, ∀ t ∈ Icc 0 (ts n),
      xs n t = η + riemannLiouvilleIntegral α 0 (saddleNodeField γ ∘ xs n) t := fun n t ht ↦ by
    rw [(hxs' n).2 t ht.1]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      simp only [Function.comp_apply, clampVal_eq (hxs_bd_Icc n s ⟨hs.1.le, hs.2.le.trans ht.2⟩)]
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 (ts m), xs m t = xs n t := fun m n hmn ↦ by
    have hmI := (hxs' m).1.mono (Icc_subset_Ici_self : Icc 0 (ts m) ⊆ Ici 0)
    have hnI := (hxs' n).1.mono (Icc_subset_Ici_self : Icc 0 (ts m) ⊆ Ici 0)
    have hgn := continuous_saddleNode_clamped γ (R n)
    refine volterra_unique_on_Icc (L := 2 * R n) hα.1 (hts_pos m).le (by linarith [hR_nn n])
      (G := fun _ u ↦ saddleNodeField γ (clampVal (R n) u)) (f := fun _ ↦ η)
      (fun _ _ u v ↦ by simpa [Real.norm_eq_abs] using saddleNode_clamped_lip γ (hR_nn n) u v)
      hmI hnI (hgn.comp_continuousOn hmI) (hgn.comp_continuousOn hnI)
      (fun t ht ↦ by
        rw [hxs_eq_raw m t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          have hbd := (hxs_bd_Icc m s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans (hR_mono.monotone hmn)
          simp only [Function.comp_apply, clampVal_eq hbd])
      (fun t ht ↦ (hxs' n).2 t ht.1)
  have hts_mono : StrictMono ts := fun m n hmn ↦ by
    by_contra hle; push Not at hle
    have h1 := hagree m n hmn.le (ts n) ⟨(hts_pos n).le, hle⟩
    have h2 := hxs_bd_Icc m (ts n) ⟨(hts_pos n).le, hle⟩
    rw [h1, hxs_ts n, abs_neg, abs_of_nonneg (hR_nn n)] at h2; linarith [hR_mono hmn]
  let x : ℝ → ℝ := fun t ↦ if h : ∃ n, t ≤ ts n then xs h.choose t else 0
  have hx_eqOn : ∀ n, EqOn x (xs n) (Icc 0 (ts n)) := fun n t ht ↦ by
    have hex : ∃ k, t ≤ ts k := ⟨n, ht.2⟩
    rw [show x t = xs hex.choose t by simp only [x]; split_ifs; rfl]
    rcases le_total hex.choose n with hkn | hnk
    · exact hagree _ n hkn t ⟨ht.1, hex.choose_spec⟩
    · exact (hagree n _ hnk t ht).symm
  have hx_eq_of_lt : ∀ {n : ℕ} {t : ℝ}, 0 ≤ t → t < ts n →
      x t = η + riemannLiouvilleIntegral α 0 (saddleNodeField γ ∘ x) t := fun {n t} ht htn ↦ by
    rw [hx_eqOn n ⟨ht, htn.le⟩, hxs_eq_raw n t ⟨ht, htn.le⟩]; congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      simp only [Function.comp_apply, hx_eqOn n ⟨hs.1.le, hs.2.le.trans htn.le⟩]
  have hx_contAt : ∀ {n : ℕ} {t : ℝ} {U : Set ℝ}, t ∈ U → (∀ s ∈ U, 0 ≤ s) → t < ts n →
      ContinuousWithinAt x U t := fun {n t U} ht hU htn ↦
    (((hxs' n).1 t (hU t ht)).mono Icc_subset_Ici_self |>.congr (hx_eqOn n)
      (hx_eqOn n ⟨hU t ht, htn.le⟩)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio (ts n), isOpen_Iio, htn, fun s ⟨hs1, hs2⟩ ↦ ⟨hU s hs2, hs1.le⟩⟩)
  have hts_bdd : BddAbove (Set.range ts) := by
    by_contra hnot; rw [bddAbove_def] at hnot; push Not at hnot
    refine hno_glob ⟨x, isCaputoVolterraSol_iff.mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
    · obtain ⟨_, ⟨n, rfl⟩, htn⟩ := hnot t; exact hx_contAt ht (fun _ h ↦ h) htn
    · obtain ⟨_, ⟨n, rfl⟩, htn⟩ := hnot t; exact hx_eq_of_lt ht htn
  set Tmax : ℝ := ⨆ n, ts n
  have hts_le_Tmax : ∀ n, ts n ≤ Tmax := fun n ↦ le_ciSup hts_bdd n
  have hts_lt_Tmax : ∀ n, ts n < Tmax := fun n ↦
    lt_of_lt_of_le (hts_mono (Nat.lt_succ_self n)) (hts_le_Tmax (n + 1))
  refine ⟨Tmax, (hts_pos 0).trans (hts_lt_Tmax 0), x, isCaputoVolterraSolOn_iff.mpr
    ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨n, htn⟩ := (lt_ciSup_iff hts_bdd).mp ht.2; exact hx_contAt ht (fun _ h ↦ h.1) htn
  · obtain ⟨n, htn⟩ := (lt_ciSup_iff hts_bdd).mp ht.2; exact hx_eq_of_lt ht.1 htn
  · intro ⟨M, hM⟩; set n : ℕ := Nat.ceil (max (-M) 0) + 1
    have hle : M ≤ x (ts n) := hM ⟨ts n, ⟨(hts_pos n).le, hts_lt_Tmax n⟩, rfl⟩
    rw [hx_eqOn n ⟨(hts_pos n).le, le_rfl⟩, hxs_ts n] at hle; dsimp only [R, n] at hle
    push_cast at hle; linarith [Nat.le_ceil (max (-M) 0), abs_nonneg η, le_max_left (-M) 0]
  · intro T hT ⟨y, hy⟩; rw [isCaputoVolterraSolOn_iff] at hy
    have hIcc_sub : Icc 0 Tmax ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT⟩
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.1.mono hIcc_sub)
    set n : ℕ := Nat.ceil (max My 0) + 1
    have hMy_lt : max My 0 < R n := by
      dsimp only [R, n]; push_cast; linarith [Nat.le_ceil (max My 0), abs_nonneg η]
    have hts_Icc : Icc 0 (ts n) ⊆ Icc 0 Tmax := Icc_subset_Icc_right (hts_le_Tmax n)
    have heq_y := saddleNode_unique_Icc hα.1 (hts_pos n).le (hR_nn n)
      ((hy.1.mono hIcc_sub).mono hts_Icc) ((hxs' n).1.mono Icc_subset_Ici_self)
      (fun s hs ↦ (show |y s| ≤ My by simpa only [Real.norm_eq_abs] using hMy s (hts_Icc hs)).trans
        ((le_max_left My 0).trans hMy_lt.le))
      (hxs_bd_Icc n) (fun t ht ↦ hy.2 t (hIcc_sub (hts_Icc ht))) (hxs_eq_raw n)
      (ts n) ⟨(hts_pos n).le, le_rfl⟩
    have hbd_ts : |y (ts n)| ≤ My := by
      simpa only [Real.norm_eq_abs] using hMy (ts n) (hts_Icc ⟨(hts_pos n).le, le_rfl⟩)
    rw [heq_y, hxs_ts n, abs_neg, abs_of_nonneg (hR_nn n)] at hbd_ts; linarith [le_max_left My 0]

private lemma voc_le_mittagLeffler {α c y₀ t : ℝ} {y h : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hy_cont : ContinuousOn y (Ici 0)) (hh_cont : ContinuousOn h (Ici 0))
    (hh_np : ∀ s ≥ (0 : ℝ), h s ≤ 0)
    (hy_eq : ∀ r ≥ (0 : ℝ), y r = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ -c * y s + h s) r) :
    y t ≤ Real.mittagLefflerOne α (-c * t ^ α) * y₀ := by
  have hvoc := variation_of_constants (y := y) (h := h) (γ := c) (ζ := y₀) hα ht
    (hy_cont.mono Icc_subset_Ici_self) (hh_cont.mono Icc_subset_Ici_self)
    (fun r hr ↦ hy_eq r hr.1) t ⟨ht, le_rfl⟩
  linarith [prabhakarIntegral_mittagLeffler_nonpos hα hc (t := t) (h := h) fun s hs ↦
    hh_np s hs.1.le]

private lemma tendsto_zero_of_voc_le {α c y₀ : ℝ} {y h : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hc : 0 < c) (hy_cont : ContinuousOn y (Ici 0))
    (hy_nn : ∀ t ≥ (0 : ℝ), 0 ≤ y t) (hh_cont : ContinuousOn h (Ici 0))
    (hh_np : ∀ s ≥ (0 : ℝ), h s ≤ 0)
    (hy_eq : ∀ r ≥ (0 : ℝ), y r = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ -c * y s + h s) r) :
    Tendsto y atTop (𝓝 0) :=
  squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hy_nn t ht)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact voc_le_mittagLeffler hα hc.le ht hy_cont hh_cont hh_np hy_eq)
    (by simpa only [zero_mul] using
          (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hc).mul_const y₀)

private lemma tendsto_zero_of_eps_voc {α η : ℝ} {g x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hx_sol : IsCaputoVolterraSol α g η x)
    (hx_pos : ∀ t ≥ (0 : ℝ), 0 < x t)
    (heps : ∀ δ > (0 : ℝ), ∃ c > (0 : ℝ),
      ContinuousOn (fun s ↦ g (x s) + c * (x s - δ)) (Ici 0) ∧
      ∀ s ≥ (0 : ℝ), g (x s) + c * (x s - δ) ≤ 0) :
    Tendsto x atTop (𝓝 0) := by
  rw [isCaputoVolterraSol_iff] at hx_sol; rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  obtain ⟨c, hc, hh_cont, hh_np⟩ := heps δ hδ
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (show Tendsto
    (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α) * (η - δ)) atTop (𝓝 0) by
      simpa only [zero_mul] using
        (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hc).mul_const (η - δ))) δ hδ
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 := (le_max_right T 0).trans ht; have hdist := hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq, sub_zero] at hdist; rw [Real.dist_eq, sub_zero, abs_of_pos (hx_pos t ht0)]
  have hxt := voc_le_mittagLeffler (y := fun r ↦ x r - δ) (h := fun s ↦ g (x s) + c * (x s - δ))
    (y₀ := η - δ) hα hc.le ht0 (hx_sol.1.sub continuousOn_const) hh_cont hh_np fun r hr ↦ by
      have h1 := hx_sol.2 r hr
      rw [show (fun s ↦ -c * (x s - δ) + (g (x s) + c * (x s - δ))) = (g ∘ x) by
        ext s; simp only [Function.comp_apply]; ring]; linarith
  have hml := (abs_lt.mp hdist).2; dsimp only [δ] at hml hxt; linarith

private lemma saddleNode_clamped_cmp_const {α γ η R m : ℝ} {x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hR : 0 ≤ R) (hm_bd : |m| ≤ R) (hm_zero : saddleNodeField γ m = 0)
    (hx : IsNonAutonomousCaputoSol α (fun _ u ↦ saddleNodeField γ (clampVal R u)) η x) :
    (m < η → ∀ t ≥ (0 : ℝ), m < x t) ∧ (η < m → ∀ t ≥ (0 : ℝ), x t < m) := by
  rw [isNonAutonomousCaputoSol_iff] at hx; have hg := continuous_saddleNode_clamped γ R
  have hconst_eq : ∀ s : ℝ, m = m + riemannLiouvilleIntegral α 0
      (fun _ ↦ saddleNodeField γ (clampVal R m)) s := fun s ↦ by
    rw [clampVal_eq hm_bd, hm_zero]; change m = m + riemannLiouvilleIntegral α 0 (0 : ℝ → ℝ) s
    rw [riemannLiouvilleIntegral_zero, add_zero]
  have hlip : ∀ u v : ℝ, v ≤ u →
      -(2 * R) * (u - v) ≤ saddleNodeField γ (clampVal R u) - saddleNodeField γ (clampVal R v) :=
    fun u v hle ↦ by
      have habs := saddleNode_clamped_lip γ hR u v
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs; linarith [(abs_le.mp habs).1]
  refine ⟨fun hlt T hT ↦ volterra_comparison_strict
      (G := fun _ u ↦ saddleNodeField γ (clampVal R u)) (L := 2 * R) hα hT (by linarith) hlt
      continuousOn_const (hx.1.mono Icc_subset_Ici_self) (hg.comp_continuousOn continuousOn_const)
      (hg.comp_continuousOn (hx.1.mono Icc_subset_Ici_self)) (fun s _ ↦ hconst_eq s)
      (fun s hs ↦ hx.2 s hs.1) (fun s _ hle ↦ hlip (x s) m hle) T ⟨hT, le_rfl⟩,
    fun hlt T hT ↦ volterra_comparison_strict
      (G := fun _ u ↦ saddleNodeField γ (clampVal R u)) (L := 2 * R) hα hT (by linarith) hlt
      (hx.1.mono Icc_subset_Ici_self) continuousOn_const
      (hg.comp_continuousOn (hx.1.mono Icc_subset_Ici_self))
      (hg.comp_continuousOn continuousOn_const) (fun s hs ↦ hx.2 s hs.1)
      (fun s _ ↦ hconst_eq s) (fun s _ hle ↦ hlip m (x s) hle) T ⟨hT, le_rfl⟩⟩

/-- Example 4.1(ii) convergent branch: for $\alpha \in (0, 1)$, $\gamma \ge 0$, and
$\eta > -\sqrt{\gamma}$, ${}^C D^\alpha_{0+} x(t) = \gamma - x(t)^2$, $x(0) = \eta$ admits a
unique global solution on $[0, \infty)$, and every solution converges to $\sqrt{\gamma}$. -/
theorem saddleNode_converges_of_gt_neg_sqrt {α γ η : ℝ} (hα : α ∈ Ioo 0 1)
    (hγ : 0 ≤ γ) (hη : -Real.sqrt γ < η) :
    (∃ x : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η x ∧
      ∀ y : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η y → ∀ t ≥ (0 : ℝ), y t = x t) ∧
    ∀ x : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η x →
      Tendsto x atTop (𝓝 (Real.sqrt γ)) := by
  set s₀ : ℝ := Real.sqrt γ
  have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg γ; have hs₀_sq : s₀ ^ 2 = γ := Real.sq_sqrt hγ
  set M : ℝ := max η s₀; set R : ℝ := max |η| s₀ + 1
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨x, hx_na⟩ := exists_clamped_saddleNode_sol (α := α) (γ := γ) (η := η) hα hR_nn
  have hx := isNonAutonomousCaputoSol_iff.mp hx_na
  have hM_le : M ≤ max |η| s₀ := max_le ((le_abs_self η).trans (le_max_left _ _)) (le_max_right _ _)
  have hs₀_bd : |s₀| ≤ R := by
    rw [abs_of_nonneg hs₀_nn]; dsimp only [R]; linarith [le_max_right |η| s₀]
  have hx_gt : ∀ t ≥ (0 : ℝ), -s₀ < x t :=
    (saddleNode_clamped_cmp_const hα hR_nn (by rwa [abs_neg])
      (by simp [saddleNodeField_apply, hs₀_sq]) hx_na).1 hη
  have hx_le : ∀ t ≥ (0 : ℝ), x t ≤ M :=
    (saddleNode_clamped_barriers hα hR_nn (by
        rw [abs_of_nonneg (hs₀_nn.trans (le_max_right η s₀))]; dsimp only [R]; linarith) hx_na).1
      (le_max_left η s₀) (by
        simp only [saddleNodeField_apply]; linarith [pow_le_pow_left₀ hs₀_nn (le_max_right η s₀) 2])
  have hx_sol : IsCaputoVolterraSol α (saddleNodeField γ) η x := by
    rw [isCaputoVolterraSol_iff]; refine ⟨hx.1, fun t ht ↦ ?_⟩
    rw [hx.2 t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      have hbd : |x s| ≤ R := abs_le.mpr
        ⟨by have := hx_gt s hs.1.le; dsimp only [R]; linarith [le_max_right |η| s₀],
         (hx_le s hs.1.le).trans (by dsimp only [R]; linarith)⟩
      simp only [Function.comp_apply, clampVal_eq hbd]
  have huniq : ∀ y : ℝ → ℝ, IsCaputoVolterraSol α (saddleNodeField γ) η y →
      ∀ t ≥ (0 : ℝ), y t = x t := fun y hy T hT ↦ by
    rw [isCaputoVolterraSol_iff] at hy
    obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.1.mono Icc_subset_Ici_self)
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.1.mono Icc_subset_Ici_self)
    exact saddleNode_unique_Icc (R := max (max Ry Rx) 0) hα.1 hT (le_max_right _ _)
      (hy.1.mono Icc_subset_Ici_self) (hx.1.mono Icc_subset_Ici_self)
      (fun s hs ↦ (show |y s| ≤ Ry by simpa only [Real.norm_eq_abs] using hRy s hs).trans
        ((le_max_left Ry Rx).trans (le_max_left _ 0)))
      (fun s hs ↦ (show |x s| ≤ Rx by simpa only [Real.norm_eq_abs] using hRx s hs).trans
        ((le_max_right Ry Rx).trans (le_max_left _ 0)))
      (fun t ht ↦ hy.2 t ht.1) (fun t ht ↦ (isCaputoVolterraSol_iff.mp hx_sol).2 t ht.1)
      T ⟨hT, le_rfl⟩
  have hx_tendsto : Tendsto x atTop (𝓝 s₀) := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hs₀_zero : s₀ = 0 := by simp [s₀]
      rw [hs₀_zero]
      exact tendsto_zero_of_eps_voc hα hx_sol (fun t ht ↦ by simpa [hs₀_zero] using hx_gt t ht)
        fun δ hδ ↦ ⟨δ, hδ, (continuousOn_const.sub (hx.1.pow 2)).add
          (continuousOn_const.mul (hx.1.sub continuousOn_const)), fun s _ ↦ by
            simp only [saddleNodeField_apply]; nlinarith [sq_nonneg (x s - δ / 2), sq_nonneg δ]⟩
    · have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hγ_pos
      have hs₀_zero : saddleNodeField γ s₀ = 0 := by simp [saddleNodeField_apply, hs₀_sq]
      have hcmp := saddleNode_clamped_cmp_const hα hR_nn hs₀_bd hs₀_zero hx_na
      rcases lt_trichotomy η s₀ with hlt | rfl | hgt
      · have hx_lt_s₀ := hcmp.2 hlt
        have hx_ge_η : ∀ t ≥ (0 : ℝ), η ≤ x t :=
          (saddleNode_clamped_barriers hα hR_nn (by dsimp only [R]; linarith [le_max_left |η| s₀])
            hx_na).2 le_rfl (by
              simp only [saddleNodeField_apply]; linarith [sq_le_sq' (by linarith) hlt.le])
        have hlim0 : Tendsto (fun t ↦ s₀ - x t) atTop (𝓝 0) :=
          tendsto_zero_of_voc_le (y₀ := s₀ - η) (h := fun s ↦ (η + s₀ - (x s + s₀)) * (s₀ - x s))
            hα (by linarith : 0 < η + s₀) (continuousOn_const.sub hx.1)
            (fun t ht ↦ sub_nonneg.mpr (hx_lt_s₀ t ht).le)
            ((continuousOn_const.sub (hx.1.add continuousOn_const)).mul
              (continuousOn_const.sub hx.1))
            (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hx_ge_η s hs])
              (sub_nonneg.mpr (hx_lt_s₀ s hs).le)) fun r hr ↦ by
                have h1 := (isCaputoVolterraSol_iff.mp hx_sol).2 r hr
                rw [show (fun s ↦ -(η + s₀) * (s₀ - x s) + (η + s₀ - (x s + s₀)) * (s₀ - x s)) =
                    -(saddleNodeField γ ∘ x) by
                      ext s; simp only [Function.comp_apply, saddleNodeField_apply, Pi.neg_apply]
                      rw [← hs₀_sq]; ring, riemannLiouvilleIntegral_neg]; linarith
        simpa using (tendsto_const_nhds (x := s₀)).sub hlim0
      · have hs₀_sol : IsCaputoVolterraSol α (saddleNodeField γ) s₀ (fun _ ↦ s₀) := by
          rw [isCaputoVolterraSol_iff]; refine ⟨continuousOn_const, fun s _ ↦ ?_⟩
          have : saddleNodeField γ ∘ (fun _ : ℝ ↦ s₀) = (0 : ℝ → ℝ) := by ext _; exact hs₀_zero
          rw [this, riemannLiouvilleIntegral_zero, add_zero]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact huniq _ hs₀_sol t ht)
      · have hx_gt_s₀ := hcmp.1 hgt
        have hlim0 : Tendsto (fun t ↦ x t - s₀) atTop (𝓝 0) :=
          tendsto_zero_of_voc_le (y₀ := η - s₀) (h := fun s ↦ -(x s - s₀) ^ 2)
            hα (by positivity : 0 < 2 * s₀) (hx.1.sub continuousOn_const)
            (fun t ht ↦ sub_nonneg.mpr (hx_gt_s₀ t ht).le)
            (((hx.1.sub continuousOn_const).pow 2).neg)
            (fun s _ ↦ neg_nonpos.mpr (sq_nonneg (x s - s₀))) fun r hr ↦ by
              have h1 := (isCaputoVolterraSol_iff.mp hx_sol).2 r hr
              rw [show (fun s ↦ -(2 * s₀) * (x s - s₀) + -(x s - s₀) ^ 2) =
                  (saddleNodeField γ ∘ x) by
                    ext s; simp only [Function.comp_apply, saddleNodeField_apply]
                    rw [← hs₀_sq]; ring]; linarith
        simpa using hlim0.add (tendsto_const_nhds (x := s₀))
  exact ⟨⟨x, hx_sol, huniq⟩, fun y hy ↦ hx_tendsto.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (huniq y hy t ht).symm)⟩

/-! ### Part 2: Section 4 — Example 4.2 (Pitchfork Bifurcation) -/

/-- Pitchfork bifurcation vector field $g_\gamma(x) = \gamma x - x^3$ (Eq. \eqref{Bifur_03}). -/
def pitchforkField (γ x : ℝ) : ℝ := γ * x - x ^ 3

/-- Function-level definition of `pitchforkField`. -/
lemma pitchforkField_def (γ : ℝ) : pitchforkField γ = fun x ↦ γ * x - x ^ 3 := by rfl

/-- Pointwise evaluation of `pitchforkField`. -/
@[simp]
lemma pitchforkField_apply (γ x : ℝ) : pitchforkField γ x = γ * x - x ^ 3 := by rfl

/-- The pitchfork vector field $x \mapsto \gamma x - x^3$ is $C^1$. -/
theorem contDiff_pitchforkField (γ : ℝ) : ContDiff ℝ 1 (pitchforkField γ) := by
  rw [pitchforkField_def]; exact (contDiff_const.mul contDiff_id).sub (contDiff_id.pow 3)

/-- The pitchfork vector field $x \mapsto \gamma x - x^3$ satisfies the dissipativity condition
(H1) for every $\gamma \in \mathbb{R}$. -/
theorem isDissipativeScalar_pitchforkField (γ : ℝ) : IsDissipativeScalar (pitchforkField γ) := by
  rw [isDissipativeScalar_iff]
  refine ⟨(γ + 1) ^ 2 / 4 + 1, by positivity, 1, zero_lt_one, fun x ↦ ?_⟩
  simp only [pitchforkField_apply]; nlinarith [sq_nonneg (x ^ 2 - (γ + 1) / 2)]

private lemma scalarSol_pitchforkField_neg {α γ t η : ℝ} (hα : α ∈ Ioo 0 1) (ht : 0 ≤ t) :
    scalarSol α (pitchforkField γ) t (-η) = -scalarSol α (pitchforkField γ) t η := by
  have hg := contDiff_pitchforkField γ; have hdiss := isDissipativeScalar_pitchforkField γ
  have hsol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η)
  refine (scalarSol_unique hα hg hdiss (x := fun s ↦ -scalarSol α (pitchforkField γ) s η)
    (isCaputoVolterraSol_iff.mpr ⟨hsol.1.neg, fun s hs ↦ ?_⟩) t ht).symm
  have hcomp : pitchforkField γ ∘ (fun r ↦ -scalarSol α (pitchforkField γ) r η) =
      -(pitchforkField γ ∘ (fun r ↦ scalarSol α (pitchforkField γ) r η)) := by
    ext r; simp only [Function.comp_apply, pitchforkField_apply, Pi.neg_apply]; ring
  rw [hcomp, riemannLiouvilleIntegral_neg, hsol.2 s hs]; ring

/-- Example 4.2(i): for $\alpha \in (0, 1)$ and $\gamma < 0$, the pitchfork Caputo FDE
${}^C D^\alpha_{0+} x(t) = \gamma x(t) - x(t)^3$ has unique non-degenerate zero $\{0\}$, every
solution converges to $0$, and $\{0\}$ is a compact global attractor. -/
theorem pitchfork_neg {α γ : ℝ} (hα : α ∈ Ioo 0 1) (hγ : γ < 0) :
    zeroSet (pitchforkField γ) = {0} ∧
    IsNonDegenerateZeros (pitchforkField γ) ∧
    (∀ η : ℝ, Tendsto (fun t ↦ scalarSol α (pitchforkField γ) t η) atTop (𝓝 0)) ∧
    Dynamics.Semigroup.IsCompactGlobalAttractor (scalarSol α (pitchforkField γ)) {0} := by
  have hg := contDiff_pitchforkField γ; have hdiss := isDissipativeScalar_pitchforkField γ
  have hfix0 := scalarSol_of_zero hα hg hdiss (by simp : pitchforkField γ 0 = 0)
  have hzero_set : zeroSet (pitchforkField γ) = {0} := by
    ext x; simp only [mem_zeroSet, pitchforkField_apply, mem_singleton_iff]
    refine ⟨fun h ↦ (mul_eq_zero.mp (show x * (γ - x ^ 2) = 0 by linarith)).resolve_right
      fun h2 ↦ by nlinarith [sq_nonneg x], fun h ↦ by rw [h]; ring⟩
  have hnd : IsNonDegenerateZeros (pitchforkField γ) := by
    rw [isNonDegenerateZeros_iff, hzero_set]; intro x hx; rw [mem_singleton_iff.mp hx]
    have hderiv : HasDerivAt (pitchforkField γ) (γ * 1 - (3 : ℕ) * (0 : ℝ) ^ (3 - 1)) 0 := by
      rw [pitchforkField_def]; exact ((hasDerivAt_id (0 : ℝ)).const_mul γ).sub (hasDerivAt_pow 3 0)
    rw [hderiv.deriv]; norm_num; exact hγ.ne
  have hpos_bd : ∀ η > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      0 ≤ scalarSol α (pitchforkField γ) t η ∧
      scalarSol α (pitchforkField γ) t η ≤ Real.mittagLefflerOne α (-(-γ) * t ^ α) * η := by
    intro η hη t ht
    let x : ℝ → ℝ := fun s ↦ scalarSol α (pitchforkField γ) s η
    have hsol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η)
    have hpos : ∀ s ≥ (0 : ℝ), 0 ≤ x s := fun s hs ↦ by
      linarith [hfix0 s hs, scalarSol_strictMono_init hα hg hdiss s hs hη]
    refine ⟨hpos t ht, voc_le_mittagLeffler (y := x) (h := fun s ↦ -(x s) ^ 3) (y₀ := η)
      hα (by linarith) ht hsol.1 (hsol.1.pow 3).neg
      (fun s hs ↦ neg_nonpos.mpr (pow_nonneg (hpos s hs) 3)) fun r hr ↦ ?_⟩
    have hfun : (fun s ↦ -(-γ) * x s + -(x s) ^ 3) = (pitchforkField γ ∘ x) := by
      ext s; simp only [Function.comp_apply, pitchforkField_apply]; ring
    rw [hfun]; exact hsol.2 r hr
  have habs_bd : ∀ η : ℝ, ∀ t ≥ (0 : ℝ),
      |scalarSol α (pitchforkField γ) t η| ≤ Real.mittagLefflerOne α (-(-γ) * t ^ α) * |η| := by
    intro η t ht
    rcases lt_trichotomy η 0 with hlt | rfl | hgt
    · have h1 := hpos_bd (-η) (neg_pos.mpr hlt) t ht
      have hneg := scalarSol_pitchforkField_neg (α := α) (γ := γ) (η := -η) hα ht
      rw [neg_neg] at hneg; rw [hneg, abs_neg, abs_of_nonneg h1.1, abs_of_neg hlt]; exact h1.2
    · rw [hfix0 t ht, abs_zero, mul_zero]
    · have h1 := hpos_bd η hgt t ht; rw [abs_of_nonneg h1.1, abs_of_pos hgt]; exact h1.2
  have hml_lim : ∀ c : ℝ,
      Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-(-γ) * t ^ α) * c) atTop (𝓝 0) := fun c ↦ by
    simpa only [zero_mul] using
      (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ (neg_pos.mpr hγ)).mul_const c
  refine ⟨hzero_set, hnd, fun η ↦ ?_, Dynamics.Semigroup.isCompactGlobalAttractor_iff.mpr
    ⟨isCompact_singleton, fun t ht ↦ ?_, fun D hD ↦ ?_⟩⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          simpa [Real.norm_eq_abs] using habs_bd η t ht) (hml_lim |η|)
  · ext y; simp only [mem_image, mem_singleton_iff, exists_eq_left]; rw [hfix0 t ht, eq_comm]
  · obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : ℝ)
    refine uniformlyAttracts_singleton_of_bound (hml_lim (max R 0)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht η hηD
    have hE_nn : 0 ≤ Real.mittagLefflerOne α (-(-γ) * t ^ α) := by
      rw [neg_mul]
      exact (mittagLefflerOne_neg_pos hα.1 hα.2
        (mul_nonneg (by linarith) (Real.rpow_nonneg ht α))).le
    have hηR : |η| ≤ max R 0 := by
      have h1 := Metric.mem_closedBall.mp (hR hηD)
      rw [Real.dist_eq, sub_zero] at h1; exact h1.trans (le_max_left R 0)
    rw [Real.dist_eq, sub_zero]
    exact (habs_bd η t ht).trans (mul_le_mul_of_nonneg_left hηR hE_nn)

/-- Example 4.2(ii): for $\alpha \in (0, 1)$ and $\gamma \ge 0$, the pitchfork Caputo FDE
${}^C D^\alpha_{0+} x(t) = \gamma x(t) - x(t)^3$ has zero set
$\{-\sqrt{\gamma}, 0, \sqrt{\gamma}\}$, fixes $0$, attracts all $\eta < 0$ to $-\sqrt{\gamma}$,
and attracts all $\eta > 0$ to $\sqrt{\gamma}$. -/
theorem pitchfork_nonneg {α γ : ℝ} (hα : α ∈ Ioo 0 1) (hγ : 0 ≤ γ) :
    zeroSet (pitchforkField γ) = {-Real.sqrt γ, 0, Real.sqrt γ} ∧
    (∀ η < 0, Tendsto (fun t ↦ scalarSol α (pitchforkField γ) t η) atTop (𝓝 (-Real.sqrt γ))) ∧
    (∀ η > 0, Tendsto (fun t ↦ scalarSol α (pitchforkField γ) t η) atTop (𝓝 (Real.sqrt γ))) ∧
    (∀ t ≥ (0 : ℝ), scalarSol α (pitchforkField γ) t 0 = 0) := by
  have hg := contDiff_pitchforkField γ; have hdiss := isDissipativeScalar_pitchforkField γ
  set s₀ : ℝ := Real.sqrt γ; have hs₀_sq : s₀ ^ 2 = γ := Real.sq_sqrt hγ
  have hzero_set : zeroSet (pitchforkField γ) = {-s₀, 0, s₀} := by
    ext x; simp only [mem_zeroSet, pitchforkField_apply, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      rcases mul_eq_zero.mp (show x * (γ - x ^ 2) = 0 by linarith) with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (show x ^ 2 = s₀ ^ 2 by rw [hs₀_sq]; linarith) with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · rw [show (-s₀) ^ 3 = -s₀ * s₀ ^ 2 by ring, hs₀_sq]; ring
      · ring
      · rw [show s₀ ^ 3 = s₀ * s₀ ^ 2 by ring, hs₀_sq]; ring
  have hfix0 := scalarSol_of_zero hα hg hdiss (by simp : pitchforkField γ 0 = 0)
  have hpos_conv : ∀ η > (0 : ℝ),
      Tendsto (fun t ↦ scalarSol α (pitchforkField γ) t η) atTop (𝓝 s₀) := fun η hη ↦ by
    let x : ℝ → ℝ := fun t ↦ scalarSol α (pitchforkField γ) t η
    have hx_sol_raw := isCaputoVolterraSol_scalarSol hα hg hdiss η
    have hx_sol := isCaputoVolterraSol_iff.mp hx_sol_raw
    have hx_pos : ∀ t ≥ (0 : ℝ), 0 < x t := fun t ht ↦ by
      linarith [hfix0 t ht, scalarSol_strictMono_init hα hg hdiss t ht hη]
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hs₀_zero : s₀ = 0 := by simp [s₀]
      rw [hs₀_zero]
      exact tendsto_zero_of_eps_voc hα hx_sol_raw hx_pos fun δ hδ ↦
        ⟨δ ^ 2, sq_pos_of_pos hδ,
          ((continuousOn_const.mul hx_sol.1).sub (hx_sol.1.pow 3)).add
            (continuousOn_const.mul (hx_sol.1.sub continuousOn_const)),
          fun s hs ↦ by
            simp only [pitchforkField_apply, zero_mul, zero_sub]
            have hxs := (hx_pos s hs).le
            rcases le_total δ (x s) with hle | hle
            · have hcub : δ ^ 2 * x s ≤ (x s) ^ 3 := by
                have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hle 2) hxs
                linarith [pow_succ (x s) 2]
              have hδ3 : 0 ≤ δ ^ 2 * δ := mul_nonneg (sq_nonneg δ) hδ.le
              linarith
            · have hle' : δ ^ 2 * (x s - δ) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (sub_nonpos.mpr hle)
              linarith [pow_nonneg hxs 3]⟩
    · have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hγ_pos
      have hs₀_fix : ∀ t ≥ (0 : ℝ), scalarSol α (pitchforkField γ) t s₀ = s₀ :=
        scalarSol_of_zero hα hg hdiss (by
          simp only [pitchforkField_apply]; rw [show s₀ ^ 3 = s₀ * s₀ ^ 2 by ring, hs₀_sq]; ring)
      rcases lt_trichotomy η s₀ with hlt | rfl | hgt
      · have hx_lt : ∀ t ≥ (0 : ℝ), x t < s₀ := fun t ht ↦ by
          linarith [hs₀_fix t ht, scalarSol_strictMono_init hα hg hdiss t ht hlt]
        have hx_ge_η : ∀ t ≥ (0 : ℝ), η ≤ x t := fun T hT ↦ by
          have hx_Icc : ContinuousOn x (Icc 0 T) := hx_sol.1.mono Icc_subset_Ici_self
          obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_Icc
          set B : ℝ := max R |η|; set L : ℝ := |γ| + 3 * B ^ 2
          refine volterra_lower_barrier (G := fun _ u ↦ pitchforkField γ u) (M := η) (L := L)
            hα hT (by positivity) le_rfl hx_Icc (hg.continuous.comp_continuousOn hx_Icc)
            (fun s hs ↦ hx_sol.2 s hs.1)
            (fun _ _ ↦ by
              simp only [pitchforkField_apply]; nlinarith [pow_le_pow_left₀ hη.le hlt.le 2])
            (fun s hs ↦ ?_) T ⟨hT, le_rfl⟩
          have hxs : |x s| ≤ B :=
            (show |x s| ≤ R by simpa only [Real.norm_eq_abs] using hR s hs).trans
              (le_max_left R |η|)
          have hηB : |η| ≤ B := le_max_right R |η|
          rw [show pitchforkField γ (x s) - pitchforkField γ η =
              (γ - ((x s) ^ 2 + x s * η + η ^ 2)) * (x s - η) by
                simp only [pitchforkField_apply]; ring, abs_mul]
          have hq : |(x s) ^ 2 + x s * η + η ^ 2| ≤ 3 * B ^ 2 := by
            have h1 : |(x s) ^ 2| ≤ B ^ 2 := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxs 2
            have h2 : |x s * η| ≤ B ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul hxs hηB (abs_nonneg _) (by positivity)
            have h3 : |η ^ 2| ≤ B ^ 2 := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hηB 2
            linarith [abs_add_le ((x s) ^ 2 + x s * η) (η ^ 2), abs_add_le ((x s) ^ 2) (x s * η)]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub γ _).trans (by dsimp only [L]; linarith)) (abs_nonneg _)
        set c : ℝ := η * (η + s₀)
        have hlim0 : Tendsto (fun t ↦ s₀ - x t) atTop (𝓝 0) :=
          tendsto_zero_of_voc_le (y₀ := s₀ - η) (h := fun s ↦ (c - x s * (s₀ + x s)) * (s₀ - x s))
            hα (mul_pos hη (by linarith) : 0 < c) (continuousOn_const.sub hx_sol.1)
            (fun t ht ↦ sub_nonneg.mpr (hx_lt t ht).le)
            ((continuousOn_const.sub (hx_sol.1.mul (continuousOn_const.add hx_sol.1))).mul
              (continuousOn_const.sub hx_sol.1))
            (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
              (by dsimp only [c]; nlinarith [hx_ge_η s hs, hx_lt s hs])
              (sub_nonneg.mpr (hx_lt s hs).le))
            fun r hr ↦ by
              have h1 := hx_sol.2 r hr
              have hfun : (fun s ↦ -c * (s₀ - x s) + (c - x s * (s₀ + x s)) * (s₀ - x s)) =
                  -(pitchforkField γ ∘ x) := by
                ext s; simp only [Function.comp_apply, pitchforkField_apply, Pi.neg_apply]
                rw [← hs₀_sq]; ring
              rw [hfun, riemannLiouvilleIntegral_neg]; linarith
        simpa using (tendsto_const_nhds (x := s₀)).sub hlim0
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hs₀_fix t ht).symm)
      · have hx_gt : ∀ t ≥ (0 : ℝ), s₀ < x t := fun t ht ↦ by
          linarith [hs₀_fix t ht, scalarSol_strictMono_init hα hg hdiss t ht hgt]
        have hlim0 : Tendsto (fun t ↦ x t - s₀) atTop (𝓝 0) :=
          tendsto_zero_of_voc_le (y₀ := η - s₀)
            (h := fun s ↦ -(3 * s₀ * (x s - s₀) ^ 2 + (x s - s₀) ^ 3))
            hα (by positivity : 0 < 2 * γ) (hx_sol.1.sub continuousOn_const)
            (fun t ht ↦ sub_nonneg.mpr (hx_gt t ht).le)
            (((continuousOn_const.mul ((hx_sol.1.sub continuousOn_const).pow 2)).add
              ((hx_sol.1.sub continuousOn_const).pow 3)).neg)
            (fun s hs ↦ by
              have hy : 0 ≤ x s - s₀ := sub_nonneg.mpr (hx_gt s hs).le
              nlinarith [sq_nonneg (x s - s₀), pow_nonneg hy 3])
            fun r hr ↦ by
              have h1 := hx_sol.2 r hr
              have hfun : (fun s ↦ -(2 * γ) * (x s - s₀) +
                  -(3 * s₀ * (x s - s₀) ^ 2 + (x s - s₀) ^ 3)) = (pitchforkField γ ∘ x) := by
                ext s; simp only [Function.comp_apply, pitchforkField_apply]; rw [← hs₀_sq]; ring
              rw [hfun]; linarith
        simpa using hlim0.add (tendsto_const_nhds (x := s₀))
  refine ⟨hzero_set, fun η hη ↦ (hpos_conv (-η) (neg_pos.mpr hη)).neg.congr' ?_, hpos_conv, hfix0⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hneg := scalarSol_pitchforkField_neg (α := α) (γ := γ) (η := -η) hα ht
  rw [neg_neg] at hneg; exact hneg.symm


end Papers.arxiv_2108_11715
