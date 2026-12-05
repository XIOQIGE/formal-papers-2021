module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10431.StrictConvexityBregman

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Unique Minimization of `J_{λ, γ}` and Shifted Functional `J̃_{λ, γ}` (Theorem 4.3)

This module formalizes Theorem 4.3 (``), together with the shifted functional
`J̃_{λ, γ}` on `zeroClosedBall (2 M)`, of `arXiv:2103.10431v1` under standard Lean axioms,
building on and re-exporting `StrictConvexitySetup` and `StrictConvexityBregman`. See
`AccuracyEstimate` for Theorem 4.4 (``).

## Main declarations

* `Papers.arxiv_2103_10431.existsUnique_tikhonovMinimizer`,
  `Papers.arxiv_2103_10431.tikhonovMinimizer`,
  `Papers.arxiv_2103_10431.tikhonovMinimizer_variational_ineq`,
  `Papers.arxiv_2103_10431.tikhonovMinimizer_eq`: unique minimizer in
  `\overline{B(M, q₀, q₁)}` and variational inequality `\eqref{3.20}` (Theorem 4.3).
* `Papers.arxiv_2103_10431.shiftedTikhonovCost`,
  `Papers.arxiv_2103_10431.shiftedTikhonovMinimizer`: shifted Tikhonov functional on
  `\overline{B_0(2 M)} \subset H₀⁴(R)` and its unique minimizer.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2:
  Theorem 4.3 (``, lines 884–896) and shifted functional `J̃_{λ, γ}`
  (lines 928–956).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "shCast(" k1 ", " k2 ")" => WkpHilbert.castOrderLECLM (by decide : k1 ≤ k2)
local notation "edgeLp(" c ")" => Lp ℝ 2 (volume.restrict (Ioo 0 c))

/-! ### Abstract Hilbert-space strongly convex minimization and Theorem 4.3 -/

private theorem existsUnique_min_of_bregman_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_cv : Convex ℝ K)
    {J : H → ℝ} (hJ_cont : Continuous J)
    {J' : H → H →L[ℝ] ℝ} (hJ_deriv : ∀ u, HasFDerivAt J (J' u) u)
    {m : ℝ} (hm : 0 < m)
    (hBreg : ∀ u ∈ K, ∀ v ∈ K, (m / 2) * ‖v - u‖ ^ 2 ≤ J v - J u - J' u (v - u)) :
    (∃! umin ∈ K, ∀ v ∈ K, J umin ≤ J v) ∧
      ∀ umin ∈ K, (∀ v ∈ K, J umin ≤ J v) → ∀ v ∈ K, 0 ≤ J' umin (v - umin) := by
  have hmid : ∀ u ∈ K, ∀ v ∈ K,
      J (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) + (m / 8) * ‖u - v‖ ^ 2 ≤
        (J u + J v) / 2 := by
    intro u hu v hv
    let w := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hw : w ∈ K := hK_cv hu hv (by norm_num) (by norm_num) (by norm_num)
    have huw : u - w = (1 / 2 : ℝ) • (u - v) := by dsimp only [w]; module
    have hvw : v - w = -(1 / 2 : ℝ) • (u - v) := by dsimp only [w]; module
    have hbu := hBreg w hw u hu; have hbv := hBreg w hw v hv
    have hsum : J' w (u - w) + J' w (v - w) = 0 := by
      rw [← map_add, show (u - w) + (v - w) = 0 by dsimp only [w]; module, map_zero]
    have hnu : ‖u - w‖ ^ 2 = (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
      rw [huw, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have hnv : ‖v - w‖ ^ 2 = (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
      rw [hvw, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]; ring
    rw [hnu] at hbu; rw [hnv] at hbv; linarith
  have hbdd : BddBelow (J '' K) := by
    obtain ⟨u₀, hu₀⟩ := hK_ne
    refine ⟨J u₀ - ‖J' u₀‖ ^ 2 / (2 * m), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hBreg u₀ hu₀ v hv
    have h2 : -‖J' u₀‖ * ‖v - u₀‖ ≤ J' u₀ (v - u₀) := by
      have habs : |J' u₀ (v - u₀)| ≤ ‖J' u₀‖ * ‖v - u₀‖ := by
        simpa [Real.norm_eq_abs] using (J' u₀).le_opNorm (v - u₀)
      linarith [(abs_le.1 habs).1]
    have h3 : (m / 2) * ‖v - u₀‖ ^ 2 - ‖J' u₀‖ * ‖v - u₀‖ + ‖J' u₀‖ ^ 2 / (2 * m) =
        (m / 2) * (‖v - u₀‖ - ‖J' u₀‖ / m) ^ 2 := by
      have hmne : m ≠ 0 := hm.ne'; field_simp; ring
    have hsq : 0 ≤ (m / 2) * (‖v - u₀‖ - ‖J' u₀‖ / m) ^ 2 := by positivity
    linarith
  let I : ℝ := sInf (J '' K)
  have him_ne : (J '' K).Nonempty := hK_ne.image J
  have hex : ∀ n : ℕ, ∃ u : H, u ∈ K ∧ J u < I + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt him_ne (lt_add_of_pos_right I hpos)
    exact ⟨u, hu, hy⟩
  choose u hu_mem hu_lt using hex
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (m * ε ^ 2))
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hIk : I ≤ J (u k) := csInf_le hbdd ⟨u k, hu_mem k, rfl⟩
    have hIl : I ≤ J (u l) := csInf_le hbdd ⟨u l, hu_mem l, rfl⟩
    have hIm : I ≤ J ((1 / 2 : ℝ) • u k + (1 / 2 : ℝ) • u l) :=
      csInf_le hbdd ⟨_, hK_cv (hu_mem k) (hu_mem l) (by norm_num) (by norm_num) (by norm_num), rfl⟩
    have hmkl := hmid (u k) (hu_mem k) (u l) (hu_mem l)
    have hinvN : 1 / ((N : ℝ) + 1) < (m * ε ^ 2) / 8 := by
      have hpos : 0 < (m * ε ^ 2) / 8 := by positivity
      have h1 : 8 / (m * ε ^ 2) < (N : ℝ) + 1 := hN.trans (by linarith)
      rw [one_div_lt (by positivity) hpos]; simpa [div_eq_mul_inv, one_div] using h1
    have hinv_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hinv_l : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hnorm_sq : (m / 8) * ‖u k - u l‖ ^ 2 < (m / 8) * ε ^ 2 := by
      linarith [hu_lt k, hu_lt l, show (m / 8) * ε ^ 2 = (m * ε ^ 2) / 8 by ring]
    have hsq_lt : ‖u k - u l‖ ^ 2 < ε ^ 2 := by nlinarith
    rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hsq_lt
  obtain ⟨umin, humin_mem, humin_tend⟩ :=
    cauchySeq_tendsto_of_isComplete hK_cl.isComplete hu_mem hcauchy
  have hJ_min : ∀ v ∈ K, J umin ≤ J v := fun v hv ↦ by
    have hI_le : I ≤ J v := csInf_le hbdd ⟨v, hv, rfl⟩
    have hlim_le : J umin ≤ I := by
      have hadd : Tendsto (fun n : ℕ ↦ I + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 I) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_of_tendsto_of_tendsto (hJ_cont.continuousAt.tendsto.comp humin_tend)
        hadd (Eventually.of_forall fun n ↦ (hu_lt n).le)
    exact hlim_le.trans hI_le
  have hvar : ∀ v ∈ K, 0 ≤ J' umin (v - umin) := fun v hv ↦ by
    let g : ℝ → ℝ := fun t ↦ J (umin + t • (v - umin))
    have hg_d : HasDerivAt g (J' umin (v - umin)) 0 := by
      have hpt : HasDerivAt (fun t : ℝ ↦ umin + t • (v - umin)) (v - umin) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - umin)).const_add umin
      have hcomp := (hJ_deriv (umin + (0 : ℝ) • (v - umin))).comp_hasDerivAt 0 hpt
      have hpt0 : umin + (0 : ℝ) • (v - umin) = umin := by simp
      rw [hpt0] at hcomp; exact hcomp
    have hslope := hg_d.tendsto_slope_zero_right
    have hnn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (g (0 + t) - g 0) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hcv_pt : umin + t • (v - umin) = (1 - t) • umin + t • v := by module
      have htK : umin + t • (v - umin) ∈ K := by
        rw [hcv_pt]; exact hK_cv humin_mem hv (by linarith [ht.2]) ht.1.le (by ring)
      have hdiff_nn : 0 ≤ g (0 + t) - g 0 := sub_nonneg.2 (by
        dsimp only [g]; rw [zero_add, zero_smul, add_zero]; exact hJ_min _ htK)
      exact smul_nonneg (inv_nonneg.2 ht.1.le) hdiff_nn
    exact ge_of_tendsto hslope hnn
  have huniq : ∀ w ∈ K, (∀ v ∈ K, J w ≤ J v) → w = umin := fun w hw_mem hw_min ↦ by
    have hnorm0 : ‖w - umin‖ ^ 2 ≤ 0 := by
      nlinarith [hBreg umin humin_mem w hw_mem, hw_min umin humin_mem, hvar w hw_mem]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm0 (sq_nonneg _))))
  refine ⟨⟨umin, ⟨humin_mem, hJ_min⟩, fun w ⟨hw_mem, hw_min⟩ ↦ huniq w hw_mem hw_min⟩,
    fun w hw_mem hw_min v hv ↦ ?_⟩
  rw [huniq w hw_mem hw_min]; exact hvar v hv

/-- **Theorem 4.3 (``)**: existence and uniqueness of the minimizer of
`tikhonovCost` on `\overline{B(M, q₀, q₁)}`, together with variational inequality
`\eqref{3.20}`. -/
theorem existsUnique_tikhonovMinimizer {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty) :
    (∃! Vmin ∈ admClosedBall hb hT M q₀ q₁,
      ∀ V ∈ admClosedBall hb hT M q₀ q₁,
        tikhonovCost hb hT β lam γ Vmin ≤ tikhonovCost hb hT β lam γ V) ∧
    (∀ Vmin ∈ admClosedBall hb hT M q₀ q₁,
      (∀ V ∈ admClosedBall hb hT M q₀ q₁,
        tikhonovCost hb hT β lam γ Vmin ≤ tikhonovCost hb hT β lam γ V) →
      ∀ V ∈ admClosedBall hb hT M q₀ q₁,
        0 ≤ tikhonovFDeriv hb hT β lam γ Vmin (V - Vmin)) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ.1
  refine existsUnique_min_of_bregman_convex hne (isClosed_admClosedBall hb hT M q₀ q₁)
    (convex_admClosedBall hb hT M q₀ q₁) (continuous_tikhonovCost hb hT β lam γ)
    (hasFDerivAt_tikhonovCost hb hT β lam γ) hγ_pos fun u hu v hv ↦ ?_
  have hbreg := strictConvexity_bregman_fderiv_bound hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hu hv
  have _ := strictConvexityConst_pos hβ0 hβ hμ
  exact (le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity))).trans hbreg

private def IsTikhonovMin {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ M : ℝ) (q₀ q₁ : edgeLp(Ttilde)) (V : rectH(b, Ttilde, 4)) : Prop :=
  V ∈ admClosedBall hb hT M q₀ q₁ ∧
    (∀ W ∈ admClosedBall hb hT M q₀ q₁,
      tikhonovCost hb hT β lam γ V ≤ tikhonovCost hb hT β lam γ W) ∧
    ∀ W ∈ admClosedBall hb hT M q₀ q₁, 0 ≤ tikhonovFDeriv hb hT β lam γ V (W - V)

private theorem exists_tikhonovMin {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty) :
    ∃ Vmin, IsTikhonovMin hb hT β lam γ M q₀ q₁ Vmin := by
  obtain ⟨⟨Vmin, ⟨hmem, hmin⟩, _⟩, hvar⟩ :=
    existsUnique_tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
  exact ⟨Vmin, hmem, hmin, hvar Vmin hmem hmin⟩

/-- Unique minimizer `V_{\min, \lambda, \gamma}` of `tikhonovCost` on
`\overline{B(M, q₀, q₁)}`. -/
def tikhonovMinimizer {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty) : rectH(b, Ttilde, 4) :=
  (exists_tikhonovMin hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne).choose

private theorem tikhonovMinimizer_spec {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty) :
    IsTikhonovMin hb hT β lam γ M q₀ q₁
      (tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne) :=
  (exists_tikhonovMin hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne).choose_spec

/-- Membership of `tikhonovMinimizer` in `\overline{B(M, q₀, q₁)}`. -/
theorem tikhonovMinimizer_mem {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty) :
    tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne ∈
      admClosedBall hb hT M q₀ q₁ :=
  (tikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne).1

/-- Global optimality of `tikhonovMinimizer` on `\overline{B(M, q₀, q₁)}`. -/
theorem tikhonovMinimizer_le {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty)
    {V : rectH(b, Ttilde, 4)} (hV : V ∈ admClosedBall hb hT M q₀ q₁) :
    tikhonovCost hb hT β lam γ (tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne) ≤
      tikhonovCost hb hT β lam γ V :=
  (tikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne).2.1 V hV

/-- Variational inequality `\eqref{3.20}` for `tikhonovMinimizer` on `\overline{B(M, q₀, q₁)}`. -/
theorem tikhonovMinimizer_variational_ineq {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty)
    {V : rectH(b, Ttilde, 4)} (hV : V ∈ admClosedBall hb hT M q₀ q₁) :
    0 ≤ tikhonovFDeriv hb hT β lam γ
      (tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne)
      (V - tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne) :=
  (tikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne).2.2 V hV

/-- Uniqueness characterization of `tikhonovMinimizer`: any minimizer on
`\overline{B(M, q₀, q₁)}` equals `tikhonovMinimizer`. -/
theorem tikhonovMinimizer_eq {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT M β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    (hne : (admClosedBall hb hT M q₀ q₁).Nonempty)
    {V : rectH(b, Ttilde, 4)} (hV : V ∈ admClosedBall hb hT M q₀ q₁)
    (hmin : ∀ W ∈ admClosedBall hb hT M q₀ q₁,
      tikhonovCost hb hT β lam γ V ≤ tikhonovCost hb hT β lam γ W) :
    V = tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne := by
  obtain ⟨⟨w, _, hw⟩, _⟩ :=
    existsUnique_tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
  exact (hw V ⟨hV, hmin⟩).trans
    (hw _ ⟨tikhonovMinimizer_mem hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne,
      fun _ hW ↦ tikhonovMinimizer_le hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne hW⟩).symm

/-! ### Shifted Tikhonov functional `J̃_{λ, γ}` on `zeroClosedBall (2 M)` -/

/-- Shifted Tikhonov functional `J̃_{λ, γ}(W) = J_{λ, γ}(W + F)` on `H⁴(R)`. -/
def shiftedTikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (F W : rectH(b, Ttilde, 4)) : ℝ :=
  tikhonovCost hb hT β lam γ (W + F)

/-- Unfolded formula for `shiftedTikhonovCost`. -/
theorem shiftedTikhonovCost_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (F W : rectH(b, Ttilde, 4)) :
    shiftedTikhonovCost hb hT β lam γ F W = tikhonovCost hb hT β lam γ (W + F) := by rfl

/-- Fréchet derivative of `W ↦ shiftedTikhonovCost hb hT β lam γ F W`. -/
theorem hasFDerivAt_shiftedTikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (F W : rectH(b, Ttilde, 4)) :
    HasFDerivAt (shiftedTikhonovCost hb hT β lam γ F) (tikhonovFDeriv hb hT β lam γ (W + F)) W := by
  have heq : shiftedTikhonovCost hb hT β lam γ F = fun Z ↦ tikhonovCost hb hT β lam γ (Z + F) :=
    funext fun _ ↦ rfl
  have hadd : HasFDerivAt (fun Z : rectH(b, Ttilde, 4) ↦ Z + F) (ContinuousLinearMap.id ℝ _) W :=
    (hasFDerivAt_id W).add_const F
  rw [heq]
  exact ((hasFDerivAt_tikhonovCost hb hT β lam γ (W + F)).comp W hadd).congr_fderiv (by simp)

/-- Continuity of `W ↦ shiftedTikhonovCost hb hT β lam γ F W`. -/
theorem continuous_shiftedTikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (F : rectH(b, Ttilde, 4)) : Continuous (shiftedTikhonovCost hb hT β lam γ F) :=
  (continuous_tikhonovCost hb hT β lam γ).comp (continuous_id.add continuous_const)

/-- Strict convexity Bregman bound for `shiftedTikhonovCost` on `zeroClosedBall (2 M)` whenever
`F ∈ admClosedBall M`. -/
theorem strictConvexity_shiftedTikhonovCost {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F W₁ W₂ : rectH(b, Ttilde, 4)}
    (hF : F ∈ admClosedBall hb hT M q₀ q₁)
    (hW₁ : W₁ ∈ zeroClosedBall hb hT (2 * M))
    (hW₂ : W₂ ∈ zeroClosedBall hb hT (2 * M)) :
    strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
          (shCast(1, 4) (W₂ - W₁))‖ ^ 2 +
      strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
        ‖WkpHilbert.restrictCLM (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
          (traceBottomH1CLM hb hT (shCast(2, 4) (W₂ - W₁)))‖ ^ 2 +
      (γ / 2) * ‖W₂ - W₁‖ ^ 2 ≤
      shiftedTikhonovCost hb hT β lam γ F W₂ - shiftedTikhonovCost hb hT β lam γ F W₁ -
        tikhonovFDeriv hb hT β lam γ (W₁ + F) (W₂ - W₁) := by
  have h1 : W₁ + F ∈ admClosedBall hb hT (3 * M) q₀ q₁ :=
    add_mem_admClosedBall_of_mem_zeroClosedBall hb hT hW₁ hF
  have h2 : W₂ + F ∈ admClosedBall hb hT (3 * M) q₀ q₁ :=
    add_mem_admClosedBall_of_mem_zeroClosedBall hb hT hW₂ hF
  have hdiff : (W₂ + F) - (W₁ + F) = W₂ - W₁ := by module
  have hbreg := strictConvexity_bregman_fderiv_bound hb hT hT_ge hβ0 hβ hμ0 hμ
    (by positivity : 0 < 3 * M) hlam hγ h1 h2
  rw [hdiff] at hbreg
  simpa [shiftedTikhonovCost_def] using hbreg

/-- Existence and uniqueness of the minimizer of `shiftedTikhonovCost` on `zeroClosedBall (2 M)`,
together with its variational inequality. -/
theorem existsUnique_shiftedTikhonovMinimizer {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁) :
    (∃! Wmin ∈ zeroClosedBall hb hT (2 * M),
      ∀ W ∈ zeroClosedBall hb hT (2 * M),
        shiftedTikhonovCost hb hT β lam γ F Wmin ≤ shiftedTikhonovCost hb hT β lam γ F W) ∧
    (∀ Wmin ∈ zeroClosedBall hb hT (2 * M),
      (∀ W ∈ zeroClosedBall hb hT (2 * M),
        shiftedTikhonovCost hb hT β lam γ F Wmin ≤ shiftedTikhonovCost hb hT β lam γ F W) →
      ∀ W ∈ zeroClosedBall hb hT (2 * M),
        0 ≤ tikhonovFDeriv hb hT β lam γ (Wmin + F) (W - Wmin)) := by
  have hne : (zeroClosedBall hb hT (2 * M)).Nonempty :=
    ⟨0, (mem_zeroClosedBall_iff hb hT (2 * M)).2
      ⟨(h04Submodule hb hT).zero_mem, by rw [norm_zero]; positivity⟩⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ.1
  refine existsUnique_min_of_bregman_convex hne (isClosed_zeroClosedBall hb hT (2 * M))
    (convex_zeroClosedBall hb hT (2 * M)) (continuous_shiftedTikhonovCost hb hT β lam γ F)
    (hasFDerivAt_shiftedTikhonovCost hb hT β lam γ F) hγ_pos fun u hu v hv ↦ ?_
  have hbreg := strictConvexity_shiftedTikhonovCost hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF hu hv
  have _ := strictConvexityConst_pos hβ0 hβ hμ
  exact (le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity))).trans hbreg

private def IsShiftedTikhonovMin {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ M : ℝ) (F Wmin : rectH(b, Ttilde, 4)) : Prop :=
  Wmin ∈ zeroClosedBall hb hT (2 * M) ∧
    (∀ W ∈ zeroClosedBall hb hT (2 * M),
      shiftedTikhonovCost hb hT β lam γ F Wmin ≤ shiftedTikhonovCost hb hT β lam γ F W) ∧
    ∀ W ∈ zeroClosedBall hb hT (2 * M), 0 ≤ tikhonovFDeriv hb hT β lam γ (Wmin + F) (W - Wmin)

private theorem exists_shiftedTikhonovMin {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁) :
    ∃ Wmin, IsShiftedTikhonovMin hb hT β lam γ M F Wmin := by
  obtain ⟨⟨Wmin, ⟨hmem, hmin⟩, _⟩, hvar⟩ :=
    existsUnique_shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF
  exact ⟨Wmin, hmem, hmin, hvar Wmin hmem hmin⟩

/-- Unique minimizer `W_{\min, \lambda, \gamma}` of `shiftedTikhonovCost` on
`zeroClosedBall (2 M)`. -/
def shiftedTikhonovMinimizer {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁) : rectH(b, Ttilde, 4) :=
  (exists_shiftedTikhonovMin hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF).choose

private theorem shiftedTikhonovMinimizer_spec {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁) :
    IsShiftedTikhonovMin hb hT β lam γ M F
      (shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF) :=
  (exists_shiftedTikhonovMin hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF).choose_spec

/-- Membership of `shiftedTikhonovMinimizer` in `zeroClosedBall (2 M)`. -/
theorem shiftedTikhonovMinimizer_mem {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁) :
    shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF ∈
      zeroClosedBall hb hT (2 * M) :=
  (shiftedTikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF).1

/-- Global optimality of `shiftedTikhonovMinimizer` on `zeroClosedBall (2 M)`. -/
theorem shiftedTikhonovMinimizer_le {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁)
    {W : rectH(b, Ttilde, 4)} (hW : W ∈ zeroClosedBall hb hT (2 * M)) :
    shiftedTikhonovCost hb hT β lam γ F
        (shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF) ≤
      shiftedTikhonovCost hb hT β lam γ F W :=
  (shiftedTikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF).2.1 W hW

/-- Variational inequality for `shiftedTikhonovMinimizer` on `zeroClosedBall (2 M)`. -/
theorem shiftedTikhonovMinimizer_variational_ineq {b Ttilde β μ M lam γ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam)
    (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1) {q₀ q₁ : edgeLp(Ttilde)}
    {F : rectH(b, Ttilde, 4)} (hF : F ∈ admClosedBall hb hT M q₀ q₁)
    {W : rectH(b, Ttilde, 4)} (hW : W ∈ zeroClosedBall hb hT (2 * M)) :
    0 ≤ tikhonovFDeriv hb hT β lam γ
      (shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF + F)
      (W - shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF) :=
  (shiftedTikhonovMinimizer_spec hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF).2.2 W hW

end Papers.arxiv_2103_10431
