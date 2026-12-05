module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15993.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Properties of Nonsmooth Trust-Region Subproblems and Optimality Measures

Formalization of Sections 3.1–3.2 and Proposition 3.10 of Aravkin, Baraldi, and Orban,
*A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization*
(`arXiv:2103.15993`), under standard Lean axioms:

- Basic properties of `trVal`, `trArgmin`, and `optimMeasure`.
- Proposition 3.1 (`prop_tr_parametric_*`): domain, properness, lower semicontinuity, compactness
  of optimal sets, attentive outer semicontinuity, uniqueness under strict convexity, and
  continuity at interior-solution radii.
- Proposition 3.2 (`prop_g_delta`): equivalence of stationarity of `s = 0` for the trust-region
  subproblem and stationarity of `x` for the composite problem.
- Proposition 3.3 (`prop_xi_critical`): characterization of `optimMeasure = 0` via
  `0 ∈ pgArgmin` and implication of first-order stationarity.
- Proposition 3.10 (`prop_p1_literal_counterexample` and `prop_p1_repaired`): explicit 1D `ℓ₀`
  counterexample to the literal unconditioned statement of Proposition 3.10, together with its
  sharp repair.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Private EReal, semicontinuity, and compactness helpers -/

private theorem ereal_coe_add_ne_top_iff {r : ℝ} {a : EReal} :
    (r : EReal) + a ≠ ⊤ ↔ a ≠ ⊤ := by
  cases a using EReal.rec <;> simp [← EReal.coe_add]

private theorem ereal_coe_add_ne_bot_iff {r : ℝ} {a : EReal} :
    (r : EReal) + a ≠ ⊥ ↔ a ≠ ⊥ := by
  cases a using EReal.rec <;> simp [← EReal.coe_add]

private theorem ereal_add_top_of_ne_bot {a : EReal} (ha : a ≠ ⊥) : a + ⊤ = ⊤ := by
  rw [add_comm]
  exact EReal.top_add_of_ne_bot ha

private theorem ereal_exists_real_between_of_lt {a : EReal} {r : ℝ} (h : a < (r : EReal)) :
    ∃ t : ℝ, a < (t : EReal) ∧ t < r := by
  cases a using EReal.rec with
  | bot => exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
  | coe x =>
    have hxr : x < r := EReal.coe_lt_coe_iff.mp h
    exact ⟨(x + r) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  | top => exact absurd h (not_lt_of_ge le_top)

private theorem ereal_exists_real_between_of_coe_lt {r : ℝ} {a : EReal} (h : (r : EReal) < a) :
    ∃ t : ℝ, r < t ∧ (t : EReal) < a := by
  cases a using EReal.rec with
  | bot => exact absurd h (not_lt_of_ge bot_le)
  | coe x =>
    have hrx : r < x := EReal.coe_lt_coe_iff.mp h
    exact ⟨(r + x) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩

private theorem lowerSemicontinuousAt_coe_add {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {u : X → EReal} {x₀ : X}
    (hg : ContinuousAt g x₀) (hu : LowerSemicontinuousAt u x₀) (hu_bot : ∀ x, u x ≠ ⊥) :
    LowerSemicontinuousAt (fun x ↦ (g x : EReal) + u x) x₀ := by
  intro y hy
  dsimp only at hy
  cases y using EReal.rec with
  | bot =>
    exact Filter.Eventually.of_forall fun x ↦
      bot_lt_iff_ne_bot.mpr (ereal_coe_add_ne_bot_iff.mpr (hu_bot x))
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    have h1 : ((r - g x₀ : ℝ) : EReal) < u x₀ := by
      cases hu0 : u x₀ using EReal.rec with
      | bot => exact absurd hu0 (hu_bot x₀)
      | top => exact EReal.coe_lt_top _
      | coe v =>
        rw [hu0, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨t, hrt, htu⟩ := ereal_exists_real_between_of_coe_lt h1
    let ε : ℝ := (t - (r - g x₀)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hg.eventually (Ioi_mem_nhds (by linarith : g x₀ - ε < g x₀)),
      hu (t : EReal) htu] with x hgx hux
    have hr_lt : (r : EReal) < ((g x₀ - ε : ℝ) : EReal) + (t : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [ε]; linarith
    exact lt_of_lt_of_le hr_lt
      (add_le_add (EReal.coe_le_coe_iff.mpr (le_of_lt hgx)) (le_of_lt hux))

private theorem upperSemicontinuousAt_coe_add {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} {u : X → EReal} {x₀ : X}
    (hg : ContinuousAt g x₀) (hu : UpperSemicontinuousAt u x₀) :
    UpperSemicontinuousAt (fun x ↦ (g x : EReal) + u x) x₀ := by
  intro y hy
  dsimp only at hy
  cases y using EReal.rec with
  | bot => exact absurd hy (not_lt_of_ge bot_le)
  | top =>
    obtain ⟨t, ht⟩ : ∃ t : ℝ, u x₀ < (t : EReal) := by
      cases hu0 : u x₀ using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe v => exact ⟨v + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top =>
        rw [hu0, ereal_add_top_of_ne_bot (EReal.coe_ne_bot _)] at hy
        exact absurd hy (lt_irrefl _)
    filter_upwards [hu (t : EReal) ht] with x hux
    calc (g x : EReal) + u x
        ≤ (g x : EReal) + (t : EReal) := add_le_add le_rfl (le_of_lt hux)
      _ = ((g x + t : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ < ⊤ := EReal.coe_lt_top _
  | coe r =>
    have h1 : u x₀ < ((r - g x₀ : ℝ) : EReal) := by
      cases hu0 : u x₀ using EReal.rec with
      | bot => exact EReal.bot_lt_coe _
      | top =>
        rw [hu0, ereal_add_top_of_ne_bot (EReal.coe_ne_bot _)] at hy
        exact absurd hy (not_lt_of_ge le_top)
      | coe v =>
        rw [hu0, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨t, hut, htr⟩ := ereal_exists_real_between_of_lt h1
    let ε : ℝ := (r - g x₀ - t) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hg.eventually (Iio_mem_nhds (by linarith : g x₀ < g x₀ + ε)),
      hu (t : EReal) hut] with x hgx hux
    have hsum_lt : ((g x₀ + ε : ℝ) : EReal) + (t : EReal) < (r : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [ε]; linarith
    exact lt_of_le_of_lt
      (add_le_add (EReal.coe_le_coe_iff.mpr (le_of_lt hgx)) (le_of_lt hux)) hsum_lt

private theorem exists_seq_tendsto_le_of_not_lscAt {X : Type*} [PseudoMetricSpace X]
    {F : X → EReal} {x₀ : X} {y : EReal} (hnot : ¬ ∀ᶠ x in 𝓝 x₀, y < F x) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ ∀ k, F (u k) ≤ y := by
  have hstep : ∀ k : ℕ, ∃ x : X, dist x x₀ < 1 / ((k : ℝ) + 1) ∧ F x ≤ y := by
    intro k
    by_contra hall
    push Not at hall
    exact hnot (Metric.eventually_nhds_iff.mpr ⟨1 / ((k : ℝ) + 1), by positivity, hall⟩)
  choose u hu_dist hu_le using hstep
  refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hu_le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun k hk ↦ lt_trans (hu_dist k) (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN)⟩

private theorem lsc_le_of_tendsto_ereal {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {x_seq : ℕ → X} {x₀ : X} {v : EReal}
    (hg : LowerSemicontinuousAt g x₀) (hx : Tendsto x_seq atTop (𝓝 x₀))
    (hv : Tendsto (fun k ↦ g (x_seq k)) atTop (𝓝 v)) :
    g x₀ ≤ v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hvy, hyg⟩ := exists_between hlt
  obtain ⟨k, hk1, hk2⟩ := ((hx.eventually (hg y hyg)).and (hv.eventually (Iio_mem_nhds hvy))).exists
  exact not_lt_of_gt hk1 hk2

private theorem lsc_le_of_le_const {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {x_seq : ℕ → X} {x₀ : X} {y : EReal}
    (hg : LowerSemicontinuousAt g x₀) (hx : Tendsto x_seq atTop (𝓝 x₀))
    (hle : ∀ k, g (x_seq k) ≤ y) :
    g x₀ ≤ y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := (hx.eventually (hg y hlt)).exists
  exact not_le_of_gt hk (hle k)

private theorem exists_isMinOn_of_lsc_compact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {g : E → EReal}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hg : LowerSemicontinuous g) :
    ∃ s ∈ K, ∀ t ∈ K, g s ≤ g t := by
  let m : EReal := ⨅ t : K, g t
  have hle_m : ∀ t ∈ K, m ≤ g t := fun t ht ↦ iInf_le (fun u : K ↦ g u) ⟨t, ht⟩
  by_cases hm_top : m = ⊤
  · obtain ⟨s₀, hs₀⟩ := hK_ne
    exact ⟨s₀, hs₀, fun t ht ↦ le_trans le_top (by rw [← hm_top]; exact hle_m t ht)⟩
  · have hex_seq : ∃ u : ℕ → E, (∀ k, u k ∈ K) ∧ Tendsto (fun k ↦ g (u k)) atTop (𝓝 m) := by
      cases hm : m using EReal.rec with
      | top => exact absurd hm hm_top
      | bot =>
        have hstep : ∀ k : ℕ, ∃ x ∈ K, g x < (-(k : ℝ) : EReal) := by
          intro k
          by_contra h
          push Not at h
          exact not_le_of_gt (EReal.bot_lt_coe (-(k : ℝ)))
            (hm ▸ le_iInf fun ⟨x, hx⟩ ↦ h x hx)
        choose u huK hug using hstep
        refine ⟨u, huK, EReal.tendsto_nhds_bot_iff_real.mpr fun r ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (-r)
        exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ lt_trans (hug k)
          (EReal.coe_lt_coe_iff.mpr (by linarith [lt_of_lt_of_le hN (Nat.cast_le.mpr hk)]))⟩
      | coe r =>
        have hstep : ∀ k : ℕ, ∃ x ∈ K, g x < ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
          intro k
          by_contra h
          push Not at h
          have hlb : ((r + 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ (r : EReal) :=
            hm ▸ le_iInf fun ⟨x, hx⟩ ↦ h x hx
          rw [EReal.coe_le_coe_iff] at hlb
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        choose u huK hug using hstep
        refine ⟨u, huK, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
        · exact Filter.Eventually.of_forall fun k ↦ lt_of_lt_of_le (hm ▸ ha) (hle_m (u k) (huK k))
        · obtain ⟨t, hrt, htb⟩ := ereal_exists_real_between_of_coe_lt hb
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hrt)
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have h1 : 1 / ((k : ℝ) + 1) < t - r := lt_of_le_of_lt
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
            hN
          exact lt_trans (hug k) (lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) htb)
    obtain ⟨u, huK, hug⟩ := hex_seq
    obtain ⟨s, hsK, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq huK
    have hgs_le : g s ≤ m :=
      lsc_le_of_tendsto_ereal (hg s) hφ_tend (hug.comp hφ_mono.tendsto_atTop)
    exact ⟨s, hsK, fun t ht ↦ le_trans hgs_le (hle_m t ht)⟩

private theorem trObj_eq_add_of_mem_trBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ : ℝ} {x s : E}
    (hs : s ∈ trBall nTR Δ) :
    trObj nTR φ ψ Δ x s = (φ s x : EReal) + ψ s x := by
  rw [trObj_def, trIndicator_of_le (mem_trBall_iff.mp hs), add_zero]

private theorem trObj_eq_top_of_notMem_trBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ : ℝ} {x s : E}
    (hψ_bot : ψ s x ≠ ⊥) (hs : s ∉ trBall nTR Δ) :
    trObj nTR φ ψ Δ x s = ⊤ := by
  rw [trObj_def, trIndicator_of_lt (lt_of_not_ge (by rwa [← mem_trBall_iff]))]
  exact ereal_add_top_of_ne_bot (ereal_coe_add_ne_bot_iff.mpr hψ_bot)

private theorem mem_trBall_of_mem_trArgmin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ : ℝ} {x s : E}
    (hψ_bot : ψ s x ≠ ⊥) (hs : s ∈ trArgmin nTR φ ψ Δ x) :
    s ∈ trBall nTR Δ := by
  by_contra hnot
  rcases mem_trArgmin_iff.mp hs with ⟨_, htop, heq⟩
  rw [trObj_eq_top_of_notMem_trBall hψ_bot hnot] at heq
  exact htop heq.symm

private theorem mem_trBall_of_mem_pgArgmin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {nTR : Seminorm ℝ E} {f : E → ℝ} {ψ : E → E → EReal} {Δ ν : ℝ} {x s : E}
    (hψ_bot : ψ s x ≠ ⊥) (hs : s ∈ pgArgmin nTR f ψ Δ x ν) :
    s ∈ trBall nTR Δ :=
  mem_trBall_of_mem_trArgmin hψ_bot (pgArgmin_def nTR f ψ Δ x ν ▸ hs)

private theorem exists_mem_trArgmin_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ : ℝ} {x : E}
    (hn : IsTrustRegionNorm nTR) (hφ : Continuous (fun s ↦ φ s x))
    (hψ_bot : ∀ s, ψ s x ≠ ⊥) (hψ_lsc : LowerSemicontinuous (fun s ↦ ψ s x))
    (hψ0 : ψ 0 x ≠ ⊤) (hΔ : 0 ≤ Δ) :
    ∃ s ∈ trBall nTR Δ,
      trVal nTR φ ψ Δ x = (φ s x : EReal) + ψ s x ∧
      trVal nTR φ ψ Δ x ≠ ⊥ ∧ trVal nTR φ ψ Δ x ≠ ⊤ ∧
      s ∈ trArgmin nTR φ ψ Δ x := by
  have hg_lsc : LowerSemicontinuous (fun s ↦ (φ s x : EReal) + ψ s x) :=
    fun s ↦ lowerSemicontinuousAt_coe_add hφ.continuousAt (hψ_lsc s) hψ_bot
  obtain ⟨s, hsB, hs_min⟩ := exists_isMinOn_of_lsc_compact (isCompact_trBall hn Δ)
    ⟨0, zero_mem_trBall hΔ⟩ hg_lsc
  have hval_eq : trVal nTR φ ψ Δ x = (φ s x : EReal) + ψ s x := by
    apply le_antisymm
    · rw [trVal_def, ← trObj_eq_add_of_mem_trBall hsB]; exact iInf_le _ s
    · rw [trVal_def]
      refine le_iInf fun t ↦ ?_
      by_cases ht : t ∈ trBall nTR Δ
      · rw [trObj_eq_add_of_mem_trBall ht]; exact hs_min t ht
      · rw [trObj_eq_top_of_notMem_trBall (hψ_bot t) ht]; exact le_top
  have hne_bot : trVal nTR φ ψ Δ x ≠ ⊥ := by
    rw [hval_eq]; exact ereal_coe_add_ne_bot_iff.mpr (hψ_bot s)
  have hne_top : trVal nTR φ ψ Δ x ≠ ⊤ := by
    have hle : trVal nTR φ ψ Δ x ≤ (φ 0 x : EReal) + ψ 0 x := by
      rw [trVal_def, ← trObj_eq_add_of_mem_trBall (zero_mem_trBall hΔ)]; exact iInf_le _ 0
    intro htop
    rw [htop, top_le_iff] at hle
    exact (ereal_coe_add_ne_top_iff.mpr hψ0) hle
  refine ⟨s, hsB, hval_eq, hne_bot, hne_top, ?_⟩
  rw [mem_trArgmin_iff, trObj_eq_add_of_mem_trBall hsB]
  exact ⟨hne_bot, hne_top, hval_eq.symm⟩

private theorem frechetSubdiff_eq_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g₁ g₂ : E → EReal} {x : E} (h : g₁ =ᶠ[𝓝 x] g₂) :
    VariationalAnalysis.frechetSubdiff g₁ x = VariationalAnalysis.frechetSubdiff g₂ x := by
  ext ξ
  simp only [VariationalAnalysis.mem_frechetSubdiff_iff, h.self_of_nhds]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  constructor <;> intro hev
  · filter_upwards [hev, h] with y hy hyeq; rwa [← hyeq]
  · filter_upwards [hev, h] with y hy hyeq; rwa [hyeq]

private theorem limitingSubdiff_eq_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g₁ g₂ : E → EReal} {x : E} (h : g₁ =ᶠ[𝓝 x] g₂) :
    VariationalAnalysis.limitingSubdiff g₁ x = VariationalAnalysis.limitingSubdiff g₂ x := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp h
  have hsub : ∀ {f₁ f₂ : E → EReal}, (∀ y ∈ U, f₁ y = f₂ y) →
      VariationalAnalysis.limitingSubdiff f₁ x ⊆ VariationalAnalysis.limitingSubdiff f₂ x := by
    intro f₁ f₂ heq ξ hξ
    rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hξ ⊢
    rcases hξ with ⟨hbot, htop, u, η, hη_mem, hu, hval, hη⟩
    have hx_eq : f₁ x = f₂ x := heq x hxU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu.eventually (hU_open.mem_nhds hxU))
    refine ⟨hx_eq ▸ hbot, hx_eq ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
      hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
    · have hU_ev : f₁ =ᶠ[𝓝 (u (n + N))] f₂ :=
        Filter.mem_of_superset (hU_open.mem_nhds (hN (n + N) (Nat.le_add_left N n))) heq
      rw [← frechetSubdiff_eq_of_eventuallyEq hU_ev]
      exact hη_mem (n + N)
    · have hfun : (fun n ↦ (f₂ (u (n + N))).toReal) = fun n ↦ (f₁ (u (n + N))).toReal := by
        ext n; rw [heq (u (n + N)) (hN (n + N) (Nat.le_add_left N n))]
      rw [hfun, ← hx_eq]
      exact hval.comp (tendsto_add_atTop_nat N)
  exact Set.Subset.antisymm (hsub hU_sub) (hsub fun y hy ↦ (hU_sub hy).symm)

private theorem pgQuadModel_continuous_joint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x₀ s₀ : E} {ν₀ : ℝ} (hν₀ : ν₀ ≠ 0) :
    ContinuousAt (fun q : (E × ℝ) × E ↦ pgQuadModel f q.1.2 q.2 q.1.1) ((x₀, ν₀), s₀) := by
  have hgrad_cont : Continuous (gradient f) := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
    have heq : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
  have h1 : ContinuousAt (fun q : (E × ℝ) × E ↦ f q.1.1) ((x₀, ν₀), s₀) :=
    (hf.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt
  have h2 : ContinuousAt (fun q : (E × ℝ) × E ↦ ⟪gradient f q.1.1, q.2⟫) ((x₀, ν₀), s₀) :=
    ((hgrad_cont.comp (continuous_fst.comp continuous_fst)).inner continuous_snd).continuousAt
  have h3 : ContinuousAt (fun q : (E × ℝ) × E ↦ (2 * q.1.2)⁻¹ * ‖q.2‖ ^ 2) ((x₀, ν₀), s₀) :=
    (((continuous_const.mul (continuous_snd.comp continuous_fst)).continuousAt
      (x := ((x₀, ν₀), s₀))).inv₀ (mul_ne_zero two_ne_zero hν₀)).mul
      (((continuous_norm.comp continuous_snd).pow 2).continuousAt)
  convert (h1.add h2).add h3 using 1
  ext q
  rw [pgQuadModel_def]
  rfl

private theorem pgObj_joint_lscAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {ψ : E → E → EReal}
    (hf : ContDiff ℝ 1 f)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    {x₀ s₀ : E} {ν₀ : ℝ} (hν₀ : ν₀ ≠ 0) :
    LowerSemicontinuousAt
      (fun q : (E × ℝ) × E ↦ (pgQuadModel f q.1.2 q.2 q.1.1 : EReal) + ψ q.2 q.1.1)
      ((x₀, ν₀), s₀) :=
  lowerSemicontinuousAt_coe_add (pgQuadModel_continuous_joint hf hν₀)
    (fun y hy ↦
      ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).continuousAt
        (x := ((x₀, ν₀), s₀))).eventually (hψ_lsc (s₀, x₀) y hy))
    (fun q ↦ hψ_proper.ne_bot (q.2, q.1.1))

public section

/-! ### 1. Basic properties of `trVal`, `trArgmin`, and `optimMeasure` -/

section BasicProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For negative trust-region radius $\Delta < 0$, the trust-region value is $+\infty$. -/
theorem trVal_neg {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {Δ : ℝ} {x : E} (hψ_bot : ∀ s, ψ s x ≠ ⊥) (hΔ : Δ < 0) :
    trVal nTR φ ψ Δ x = ⊤ := by
  rw [trVal_def]
  have hall : ∀ s : E, trObj nTR φ ψ Δ x s = ⊤ := fun s ↦
    trObj_eq_top_of_notMem_trBall (hψ_bot s) (by
      rw [mem_trBall_iff, not_le]; exact lt_of_lt_of_le hΔ (apply_nonneg nTR s))
  simp [hall]

/-- At radius $\Delta = 0$, the trust-region value equals $\varphi(0; x) + \psi(0; x)$. -/
theorem trVal_zero {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E}
    (hn : IsTrustRegionNorm nTR) (hψ_bot : ∀ s, ψ s x ≠ ⊥) :
    trVal nTR φ ψ 0 x = (φ 0 x : EReal) + ψ 0 x := by
  apply le_antisymm
  · rw [trVal_def, ← trObj_eq_add_of_mem_trBall (zero_mem_trBall le_rfl)]; exact iInf_le _ 0
  · rw [trVal_def]
    refine le_iInf fun s ↦ ?_
    by_cases hs : s = 0
    · rw [hs, trObj_eq_add_of_mem_trBall (zero_mem_trBall le_rfl)]
    · rw [trObj_eq_top_of_notMem_trBall (hψ_bot s)
        (by rw [trBall_zero_eq_singleton hn, mem_singleton_iff]; exact hs)]
      exact le_top

/-- At radius $\Delta = 0$, when $\psi(0; x)$ is finite, the optimal set is $\{0\}$. -/
theorem trArgmin_zero {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E}
    (hn : IsTrustRegionNorm nTR) (hψ_bot : ∀ s, ψ s x ≠ ⊥) (hψ0 : ψ 0 x ≠ ⊤) :
    trArgmin nTR φ ψ 0 x = {0} := by
  have hval := trVal_zero (φ := φ) hn hψ_bot
  have hne_bot : trVal nTR φ ψ 0 x ≠ ⊥ := by
    rw [hval]; exact ereal_coe_add_ne_bot_iff.mpr (hψ_bot 0)
  have hne_top : trVal nTR φ ψ 0 x ≠ ⊤ := by rw [hval]; exact ereal_coe_add_ne_top_iff.mpr hψ0
  ext s
  rw [mem_trArgmin_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, _, heq⟩
    have hsB := mem_trBall_of_mem_trArgmin (hψ_bot s) (mem_trArgmin_iff.mpr ⟨hne_bot, hne_top, heq⟩)
    rwa [trBall_zero_eq_singleton hn, mem_singleton_iff] at hsB
  · rintro rfl
    exact ⟨hne_bot, hne_top, by rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall le_rfl), hval]⟩

/-- The trust-region value function $\Delta \mapsto p(\Delta; x)$ is antitone. -/
theorem trVal_antitone {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {Δ₁ Δ₂ : ℝ} {x : E} (hΔ : Δ₁ ≤ Δ₂) :
    trVal nTR φ ψ Δ₂ x ≤ trVal nTR φ ψ Δ₁ x := by
  rw [trVal_def, trVal_def]
  refine iInf_mono fun s ↦ ?_
  rw [trObj_def, trObj_def]
  refine add_le_add le_rfl ?_
  by_cases hs : nTR s ≤ Δ₁
  · rw [trIndicator_of_le (le_trans hs hΔ), trIndicator_of_le hs]
  · rw [trIndicator_of_lt (lt_of_not_ge hs)]; exact le_top

/-- The proximal-gradient quadratic model `pgQuadModel f ν · x` is $C^1$ in `s`. -/
theorem pgQuadModel_contDiff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (f : F → ℝ) (ν : ℝ) (x : F) :
    ContDiff ℝ 1 (fun s ↦ pgQuadModel f ν s x) := by
  have h1 : ContDiff ℝ 1 (fun _ : F ↦ f x) := contDiff_const
  have h2 : ContDiff ℝ 1 (fun s : F ↦ ⟪gradient f x, s⟫) := (innerSL ℝ (gradient f x)).contDiff
  have h3 : ContDiff ℝ 1 (fun s : F ↦ (2 * ν)⁻¹ * ‖s‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  simpa [pgQuadModel_def] using (h1.add h2).add h3

/-- At `s = 0`, the Fréchet derivative of `pgQuadModel f ν · x` equals `fderiv ℝ f x`. -/
theorem fderiv_pgQuadModel_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (f : F → ℝ) (x : F) (ν : ℝ) :
    fderiv ℝ (fun s ↦ pgQuadModel f ν s x) 0 = fderiv ℝ f x := by
  have h1 : HasFDerivAt (fun _ : F ↦ f x) (0 : F →L[ℝ] ℝ) (0 : F) := hasFDerivAt_const (f x) (0 : F)
  have h2 : HasFDerivAt (fun s : F ↦ ⟪gradient f x, s⟫) (innerSL ℝ (gradient f x)) (0 : F) :=
    (innerSL ℝ (gradient f x)).hasFDerivAt
  have h3 : HasFDerivAt (fun s : F ↦ (2 * ν)⁻¹ * ‖s‖ ^ 2) (0 : F →L[ℝ] ℝ) (0 : F) := by
    have hnsq : HasFDerivAt (fun s : F ↦ ‖s‖ ^ 2) (0 : F →L[ℝ] ℝ) (0 : F) := by
      have hin := (hasFDerivAt_id (0 : F)).inner ℝ (hasFDerivAt_id (0 : F))
      convert hin using 1
      · ext s; exact (real_inner_self_eq_norm_sq s).symm
      · ext v; simp
    simpa using hnsq.const_mul (2 * ν)⁻¹
  have hsum : HasFDerivAt (fun s ↦ pgQuadModel f ν s x) (innerSL ℝ (gradient f x)) (0 : F) := by
    convert (h1.add h2).add h3 using 1
    · ext s; rw [pgQuadModel_def]; rfl
    · ext v; simp
  rw [hsum.fderiv]
  ext v
  simp [gradient, InnerProductSpace.toDual_symm_apply]

end BasicProps

section OptimMeasureProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonnegativity of the optimality measure $\xi(\Delta; x, \nu) \ge 0$ for $\Delta \ge 0$. -/
theorem optimMeasure_nonneg {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {Δ ν : ℝ} {x : E}
    (hn : IsTrustRegionNorm nTR)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun s ↦ ψ s x))
    (hψ_lsc : LowerSemicontinuous (fun s ↦ ψ s x))
    (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤) (hΔ : 0 ≤ Δ) :
    0 ≤ optimMeasure nTR f h ψ Δ x ν := by
  have hh_bot : h x ≠ ⊥ := hψ0 ▸ hψ_proper.ne_bot 0
  obtain ⟨_, _, _, hbot, htop, _⟩ := exists_mem_trArgmin_of_continuous hn
    (pgQuadModel_contDiff f ν x).continuous hψ_proper.ne_bot hψ_lsc (hψ0.symm ▸ hh_top) hΔ
  rw [← pgVal_def] at hbot htop
  have hle : pgVal nTR f ψ Δ x ν ≤ (f x : EReal) + h x := by
    rw [pgVal_def, trVal_def]
    calc (⨅ s : E, trObj nTR (pgQuadModel f ν) ψ Δ x s)
        ≤ trObj nTR (pgQuadModel f ν) ψ Δ x 0 := iInf_le _ 0
      _ = (f x : EReal) + h x := by
        rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall hΔ), pgQuadModel_def, hψ0]; simp
  have hle_real : (pgVal nTR f ψ Δ x ν).toReal ≤ f x + (h x).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hh_top hh_bot,
      EReal.coe_toReal htop hbot]
    exact hle
  rw [optimMeasure_def]; linarith

/-- Monotonicity of the optimality measure in the trust-region radius:
$\xi(\Delta_1; x, \nu) \le \xi(\Delta_2; x, \nu)$ for $0 \le \Delta_1 \le \Delta_2$. -/
theorem optimMeasure_mono {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {Δ₁ Δ₂ ν : ℝ} {x : E}
    (hn : IsTrustRegionNorm nTR)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun s ↦ ψ s x))
    (hψ_lsc : LowerSemicontinuous (fun s ↦ ψ s x))
    (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    optimMeasure nTR f h ψ Δ₁ x ν ≤ optimMeasure nTR f h ψ Δ₂ x ν := by
  obtain ⟨_, _, _, hbot₁, htop₁, _⟩ := exists_mem_trArgmin_of_continuous hn
    (pgQuadModel_contDiff f ν x).continuous hψ_proper.ne_bot hψ_lsc (hψ0.symm ▸ hh_top) hΔ₁
  obtain ⟨_, _, _, hbot₂, htop₂, _⟩ := exists_mem_trArgmin_of_continuous hn
    (pgQuadModel_contDiff f ν x).continuous hψ_proper.ne_bot hψ_lsc (hψ0.symm ▸ hh_top)
    (le_trans hΔ₁ hΔ)
  rw [← pgVal_def] at hbot₁ htop₁ hbot₂ htop₂
  have hle : pgVal nTR f ψ Δ₂ x ν ≤ pgVal nTR f ψ Δ₁ x ν := by
    rw [pgVal_def, pgVal_def]; exact trVal_antitone hΔ
  have hle_real : (pgVal nTR f ψ Δ₂ x ν).toReal ≤ (pgVal nTR f ψ Δ₁ x ν).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop₂ hbot₂, EReal.coe_toReal htop₁ hbot₁]
    exact hle
  rw [optimMeasure_def, optimMeasure_def]; linarith

end OptimMeasureProps

/-! ### 2. Proposition 3.1: Properties of the parametric trust-region subproblem -/

section PropTRParametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Domain and finiteness of `trVal` in Proposition 3.1:
`trVal nTR φ ψ Δ x ≠ ⊥` for all `Δ`, and `trVal nTR φ ψ Δ x ≠ ⊤ ↔ 0 ≤ Δ`. -/
theorem prop_tr_parametric_domain {nTR : Seminorm ℝ E} {φ : E → E → ℝ} {ψ : E → E → EReal}
    {x : E} (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR)
    (hψ0 : ψ 0 x ≠ ⊤) (Δ : ℝ) :
    trVal nTR φ ψ Δ x ≠ ⊥ ∧ (trVal nTR φ ψ Δ x ≠ ⊤ ↔ 0 ≤ Δ) := by
  by_cases hΔ : 0 ≤ Δ
  · obtain ⟨_, _, _, hbot, htop, _⟩ := exists_mem_trArgmin_of_continuous hn
      (hAsm.φ_contDiff x).continuous (hAsm.ψ_proper x).ne_bot (hAsm.ψ_lsc x) hψ0 hΔ
    exact ⟨hbot, ⟨fun _ ↦ hΔ, fun _ ↦ htop⟩⟩
  · have hneg := trVal_neg (nTR := nTR) (φ := φ) (hAsm.ψ_proper x).ne_bot (lt_of_not_ge hΔ)
    exact ⟨by simp [hneg], ⟨fun h ↦ absurd hneg h, fun h ↦ absurd h hΔ⟩⟩

/-- Proposition 3.1, Part 1 (`prop:tr-parametric`, item 1):
$p(\cdot; x)$ is proper and lower semicontinuous, and for each $\Delta \ge 0$,
$P(\Delta; x)$ is nonempty and compact. -/
theorem prop_tr_parametric_lsc_nonempty_compact {nTR : Seminorm ℝ E}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E}
    (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR) (hψ0 : ψ 0 x ≠ ⊤) :
    VariationalAnalysis.IsProperPotential (fun Δ ↦ trVal nTR φ ψ Δ x) ∧
    LowerSemicontinuous (fun Δ ↦ trVal nTR φ ψ Δ x) ∧
    ∀ Δ : ℝ, 0 ≤ Δ →
      (trArgmin nTR φ ψ Δ x).Nonempty ∧ IsCompact (trArgmin nTR φ ψ Δ x) := by
  have hg_lsc : LowerSemicontinuous (fun s ↦ (φ s x : EReal) + ψ s x) :=
    fun s ↦ lowerSemicontinuousAt_coe_add (hAsm.φ_contDiff x).continuous.continuousAt
      (hAsm.ψ_lsc x s) (hAsm.ψ_proper x).ne_bot
  refine ⟨?_, ?_, ?_⟩
  · rw [VariationalAnalysis.isProperPotential_iff]
    exact ⟨fun Δ ↦ (prop_tr_parametric_domain hAsm hn hψ0 Δ).1,
      ⟨0, (prop_tr_parametric_domain hAsm hn hψ0 0).2.mpr le_rfl⟩⟩
  · intro Δ_bar y hy
    by_contra hnot
    obtain ⟨Δ_seq, hΔ_tend, hval_le⟩ := exists_seq_tendsto_le_of_not_lscAt hnot
    have hy_top : y ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hy le_top)
    have hΔ_nonneg : ∀ k, 0 ≤ Δ_seq k := fun k ↦
      (prop_tr_parametric_domain hAsm hn hψ0 (Δ_seq k)).2.mp fun htop ↦
        hy_top (top_le_iff.mp (htop ▸ hval_le k))
    have hex_s : ∀ k, ∃ s ∈ trBall nTR (Δ_seq k),
        trVal nTR φ ψ (Δ_seq k) x = (φ s x : EReal) + ψ s x := fun k ↦ by
      obtain ⟨s, hsB, hval, _, _, _⟩ := exists_mem_trArgmin_of_continuous hn
        (hAsm.φ_contDiff x).continuous (hAsm.ψ_proper x).ne_bot (hAsm.ψ_lsc x) hψ0 (hΔ_nonneg k)
      exact ⟨s, hsB, hval⟩
    choose s_seq hsB hs_val using hex_s
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hΔ_tend.eventually (Iio_mem_nhds (by linarith : Δ_bar < Δ_bar + 1)))
    let r0 : ℕ → ℕ := fun k ↦ k + N
    have hs_in_big : ∀ k, s_seq (r0 k) ∈ trBall nTR (Δ_bar + 1) := fun k ↦
      trBall_mono (le_of_lt (hN (r0 k) (Nat.le_add_left N k))) (hsB (r0 k))
    obtain ⟨s_bar, _, r, hr_mono, hr_tend⟩ := (isCompact_trBall hn (Δ_bar + 1)).tendsto_subseq
      hs_in_big
    have hs_bar_B : s_bar ∈ trBall nTR Δ_bar := by
      rw [mem_trBall_iff]
      exact le_of_tendsto_of_tendsto
        ((continuous_of_seminorm nTR).continuousAt.tendsto.comp hr_tend)
        ((hΔ_tend.comp (tendsto_add_atTop_nat N)).comp hr_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun k ↦ mem_trBall_iff.mp (hsB (r0 (r k))))
    have hg_le : (φ s_bar x : EReal) + ψ s_bar x ≤ y :=
      lsc_le_of_le_const (g := fun s ↦ (φ s x : EReal) + ψ s x) (hg_lsc s_bar) hr_tend
        (fun k ↦ (hs_val (r0 (r k))) ▸ hval_le (r0 (r k)))
    have hval_bar_le : trVal nTR φ ψ Δ_bar x ≤ y := calc
      trVal nTR φ ψ Δ_bar x
          ≤ trObj nTR φ ψ Δ_bar x s_bar := by rw [trVal_def]; exact iInf_le _ s_bar
        _ = (φ s_bar x : EReal) + ψ s_bar x := trObj_eq_add_of_mem_trBall hs_bar_B
        _ ≤ y := hg_le
    exact not_le_of_gt hy hval_bar_le
  · intro Δ hΔ
    obtain ⟨s₀, _, _, hbot, htop, hs₀_mem⟩ := exists_mem_trArgmin_of_continuous hn
      (hAsm.φ_contDiff x).continuous (hAsm.ψ_proper x).ne_bot (hAsm.ψ_lsc x) hψ0 hΔ
    refine ⟨⟨s₀, hs₀_mem⟩, ?_⟩
    have heq : trArgmin nTR φ ψ Δ x =
        trBall nTR Δ ∩ {s : E | (φ s x : EReal) + ψ s x ≤ trVal nTR φ ψ Δ x} := by
      ext s
      simp only [mem_trArgmin_iff, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hobj⟩
        have hsB := mem_trBall_of_mem_trArgmin ((hAsm.ψ_proper x).ne_bot s)
          (mem_trArgmin_iff.mpr ⟨hbot, htop, hobj⟩)
        rw [trObj_eq_add_of_mem_trBall hsB] at hobj
        exact ⟨hsB, le_of_eq hobj⟩
      · rintro ⟨hsB, hle⟩
        exact ⟨hbot, htop, le_antisymm (by rwa [trObj_eq_add_of_mem_trBall hsB])
          (by rw [trVal_def]; exact iInf_le _ s)⟩
    rw [heq]
    exact (isCompact_trBall hn Δ).inter_right (hg_lsc.isClosed_preimage (trVal nTR φ ψ Δ x))

/-- Proposition 3.1, Part 2 (`prop:tr-parametric`, item 2):
attentive outer semicontinuity of $\Delta \mapsto P(\Delta; x)$. -/
theorem prop_tr_parametric_osc {nTR : Seminorm ℝ E}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E} {Δ_bar : ℝ}
    {Δ_seq : ℕ → ℝ} {s_seq : ℕ → E}
    (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR) (hψ0 : ψ 0 x ≠ ⊤)
    (hΔ_bar : 0 ≤ Δ_bar) (hΔ_tend : Tendsto Δ_seq atTop (𝓝 Δ_bar))
    (hp_tend : Tendsto (fun k ↦ trVal nTR φ ψ (Δ_seq k) x) atTop (𝓝 (trVal nTR φ ψ Δ_bar x)))
    (hs : ∀ k, s_seq k ∈ trArgmin nTR φ ψ (Δ_seq k) x) :
    Bornology.IsBounded (Set.range s_seq) ∧
    ∀ s_bar : E, MapClusterPt s_bar atTop s_seq → s_bar ∈ trArgmin nTR φ ψ Δ_bar x := by
  have hsB : ∀ k, s_seq k ∈ trBall nTR (Δ_seq k) :=
    fun k ↦ mem_trBall_of_mem_trArgmin ((hAsm.ψ_proper x).ne_bot (s_seq k)) (hs k)
  constructor
  · obtain ⟨M, hM⟩ := hΔ_tend.isBoundedUnder_le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
    let M' : ℝ := max M (Finset.sup' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ Δ_seq)
    have hsub : Set.range s_seq ⊆ trBall nTR M' := by
      rintro _ ⟨k, rfl⟩
      refine trBall_mono ?_ (hsB k)
      by_cases hk : N ≤ k
      · exact le_trans (hN k hk) (le_max_left _ _)
      · exact le_trans (Finset.le_sup' Δ_seq (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    exact (isCompact_trBall hn M').isBounded.subset hsub
  · intro s_bar hclust
    obtain ⟨r, hr_mono, hr_tend⟩ := hclust.tendsto_subseq
    have hs_bar_B : s_bar ∈ trBall nTR Δ_bar := by
      rw [mem_trBall_iff]
      exact le_of_tendsto_of_tendsto
        ((continuous_of_seminorm nTR).continuousAt.tendsto.comp hr_tend)
        (hΔ_tend.comp hr_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun k ↦ mem_trBall_iff.mp (hsB (r k)))
    have hg_lsc : LowerSemicontinuousAt (fun s ↦ (φ s x : EReal) + ψ s x) s_bar :=
      lowerSemicontinuousAt_coe_add (hAsm.φ_contDiff x).continuous.continuousAt
        (hAsm.ψ_lsc x s_bar) (hAsm.ψ_proper x).ne_bot
    have hg_tend : Tendsto (fun k ↦ (φ (s_seq (r k)) x : EReal) + ψ (s_seq (r k)) x)
        atTop (𝓝 (trVal nTR φ ψ Δ_bar x)) := by
      have hfun : (fun k ↦ (φ (s_seq (r k)) x : EReal) + ψ (s_seq (r k)) x) =
          fun k ↦ trVal nTR φ ψ (Δ_seq (r k)) x := by
        ext k
        rw [← trObj_eq_add_of_mem_trBall (hsB (r k))]
        exact (mem_trArgmin_iff.mp (hs (r k))).2.2
      rw [hfun]
      exact hp_tend.comp hr_mono.tendsto_atTop
    have hle : (φ s_bar x : EReal) + ψ s_bar x ≤ trVal nTR φ ψ Δ_bar x :=
      lsc_le_of_tendsto_ereal (g := fun s ↦ (φ s x : EReal) + ψ s x) hg_lsc hr_tend hg_tend
    have hdom := prop_tr_parametric_domain hAsm hn hψ0 Δ_bar
    rw [mem_trArgmin_iff]
    exact ⟨hdom.1, hdom.2.mpr hΔ_bar, le_antisymm (by rwa [trObj_eq_add_of_mem_trBall hs_bar_B])
      (by rw [trVal_def]; exact iInf_le _ s_bar)⟩

omit [FiniteDimensional ℝ E] in
/-- Proposition 3.1, Part 3 (`prop:tr-parametric`, item 3):
if $\varphi(\cdot; x) + \psi(\cdot; x)$ is strictly convex on $\mathrm{dom}\,\psi(\cdot; x)$,
then $P(\Delta; x)$ is at most a singleton. -/
theorem prop_tr_parametric_single_valued {nTR : Seminorm ℝ E}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E} {Δ : ℝ}
    (hψ_bot : ∀ s, ψ s x ≠ ⊥)
    (hstrict : ∀ s₁ s₂ : E, s₁ ≠ s₂ → ψ s₁ x ≠ ⊤ → ψ s₂ x ≠ ⊤ →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        ((φ (a • s₁ + b • s₂) x : EReal) + ψ (a • s₁ + b • s₂) x) <
          (a : EReal) * ((φ s₁ x : EReal) + ψ s₁ x) +
            (b : EReal) * ((φ s₂ x : EReal) + ψ s₂ x)) :
    (trArgmin nTR φ ψ Δ x).Subsingleton := by
  intro s₁ hs₁ s₂ hs₂
  by_contra hne
  have hs₁B := mem_trBall_of_mem_trArgmin (hψ_bot s₁) hs₁
  have hs₂B := mem_trBall_of_mem_trArgmin (hψ_bot s₂) hs₂
  rcases mem_trArgmin_iff.mp hs₁ with ⟨hbot, htop, hobj₁⟩
  rcases mem_trArgmin_iff.mp hs₂ with ⟨_, _, hobj₂⟩
  rw [trObj_eq_add_of_mem_trBall hs₁B] at hobj₁
  rw [trObj_eq_add_of_mem_trBall hs₂B] at hobj₂
  have hψ₁ : ψ s₁ x ≠ ⊤ := ereal_coe_add_ne_top_iff.mp (hobj₁.symm ▸ htop)
  have hψ₂ : ψ s₂ x ≠ ⊤ := ereal_coe_add_ne_top_iff.mp (hobj₂.symm ▸ htop)
  let s_mid : E := (1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂
  have hs_midB : s_mid ∈ trBall nTR Δ :=
    convex_trBall nTR Δ hs₁B hs₂B (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict s₁ s₂ hne hψ₁ hψ₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [hobj₁, hobj₂] at hlt
  have hval_eq : (((1 / 2 : ℝ) : EReal) * trVal nTR φ ψ Δ x +
      ((1 / 2 : ℝ) : EReal) * trVal nTR φ ψ Δ x) = trVal nTR φ ψ Δ x := by
    have hv : trVal nTR φ ψ Δ x = ((trVal nTR φ ψ Δ x).toReal : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    rw [hv, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring
  rw [hval_eq] at hlt
  have hle : trVal nTR φ ψ Δ x ≤ (φ s_mid x : EReal) + ψ s_mid x := by
    rw [trVal_def, ← trObj_eq_add_of_mem_trBall hs_midB]; exact iInf_le _ s_mid
  exact not_lt_of_ge hle hlt

/-- Corollary of Proposition 3.1 Parts 1 and 3: for $\Delta \ge 0$, strict convexity implies
existence and uniqueness of the optimal step. -/
theorem prop_tr_parametric_existsUnique {nTR : Seminorm ℝ E}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E} {Δ : ℝ}
    (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR) (hψ0 : ψ 0 x ≠ ⊤)
    (hΔ : 0 ≤ Δ)
    (hstrict : ∀ s₁ s₂ : E, s₁ ≠ s₂ → ψ s₁ x ≠ ⊤ → ψ s₂ x ≠ ⊤ →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        ((φ (a • s₁ + b • s₂) x : EReal) + ψ (a • s₁ + b • s₂) x) <
          (a : EReal) * ((φ s₁ x : EReal) + ψ s₁ x) +
            (b : EReal) * ((φ s₂ x : EReal) + ψ s₂ x)) :
    ∃! s : E, s ∈ trArgmin nTR φ ψ Δ x := by
  obtain ⟨s, hs⟩ := ((prop_tr_parametric_lsc_nonempty_compact hAsm hn hψ0).2.2 Δ hΔ).1
  exact ⟨s, hs, fun t ht ↦
    prop_tr_parametric_single_valued (hAsm.ψ_proper x).ne_bot hstrict ht hs⟩

/-- Proposition 3.1, Part 4 (`prop:tr-parametric`, item 4):
if there is a strict interior minimizer $\bar{s} \in P(\bar{\Delta}; x)$ with
$n_{\mathrm{TR}}(\bar{s}) < \bar{\Delta}$ (which automatically entails $\bar{\Delta} > 0$),
then $p(\cdot; x)$ is continuous at $\bar{\Delta}$. -/
theorem prop_tr_parametric_continuous_of_strict_interior {nTR : Seminorm ℝ E}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {x : E} {Δ_bar : ℝ}
    (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR) (hψ0 : ψ 0 x ≠ ⊤)
    (hint : ∃ s_bar ∈ trArgmin nTR φ ψ Δ_bar x, nTR s_bar < Δ_bar) :
    ContinuousAt (fun Δ ↦ trVal nTR φ ψ Δ x) Δ_bar := by
  have hlsc : LowerSemicontinuousAt (fun Δ ↦ trVal nTR φ ψ Δ x) Δ_bar :=
    (prop_tr_parametric_lsc_nonempty_compact hAsm hn hψ0).2.1 Δ_bar
  have husc : UpperSemicontinuousAt (fun Δ ↦ trVal nTR φ ψ Δ x) Δ_bar := by
    obtain ⟨s_bar, hs_mem, hs_lt⟩ := hint
    have hsB := mem_trBall_of_mem_trArgmin ((hAsm.ψ_proper x).ne_bot s_bar) hs_mem
    have hobj : (φ s_bar x : EReal) + ψ s_bar x = trVal nTR φ ψ Δ_bar x := by
      rw [← trObj_eq_add_of_mem_trBall hsB]; exact (mem_trArgmin_iff.mp hs_mem).2.2
    intro y hy
    filter_upwards [Ioi_mem_nhds hs_lt] with Δ hΔ
    calc trVal nTR φ ψ Δ x
        ≤ trObj nTR φ ψ Δ x s_bar := by rw [trVal_def]; exact iInf_le _ s_bar
      _ = (φ s_bar x : EReal) + ψ s_bar x :=
          trObj_eq_add_of_mem_trBall (mem_trBall_iff.mpr (le_of_lt hΔ))
      _ = trVal nTR φ ψ Δ_bar x := hobj
      _ < y := hy
  exact continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨hlsc, husc⟩

end PropTRParametric

/-! ### 3. Proposition 3.2: Stationarity equivalence for the trust-region subproblem -/

section PropGDelta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Adding the trust-region indicator $\chi(\cdot; \Delta)$ with $\Delta > 0$ does not change
the limiting subdifferential at $s = 0$. -/
theorem limitingSubdiff_add_trIndicator_zero {nTR : Seminorm ℝ E}
    {ψ : E → E → EReal} {Δ : ℝ} {x : E} (hΔ : 0 < Δ) :
    VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x + trIndicator nTR Δ s) 0 =
      VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x) 0 := by
  refine limitingSubdiff_eq_of_eventuallyEq ?_
  filter_upwards [trBall_mem_nhds_zero nTR hΔ] with s hs
  rw [trIndicator_of_le (mem_trBall_iff.mp hs), add_zero]

/-- Proposition 3.2 (`prop:g-delta`):
if $0 \in P(\Delta; x)$ with $\Delta > 0$, then $s = 0$ is first-order stationary for the
trust-region subproblem, which holds if and only if $x$ is first-order stationary for
$\min (f + h)$. -/
theorem prop_g_delta {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ : ℝ} {x : E}
    (hAsm : ModelAssumptionParam φ ψ)
    (hgrad : fderiv ℝ (fun s ↦ φ s x) 0 = fderiv ℝ f x)
    (hf : ContDiffAt ℝ 1 f x)
    (hsub : VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x) 0 =
      VariationalAnalysis.limitingSubdiff h x)
    (hΔ : 0 < Δ) :
    ((0 : E) ∈ trArgmin nTR φ ψ Δ x →
      IsFirstOrderStationary (fun s ↦ φ s x) (fun s ↦ ψ s x + trIndicator nTR Δ s) 0) ∧
    (IsFirstOrderStationary (fun s ↦ φ s x) (fun s ↦ ψ s x + trIndicator nTR Δ s) 0 ↔
      IsFirstOrderStationary f h x) := by
  constructor
  · intro h0
    rcases mem_trArgmin_iff.mp h0 with ⟨hbot, htop, hobj⟩
    have hfun : (fun s ↦ (φ s x : EReal) + (ψ s x + trIndicator nTR Δ s)) =
        fun s ↦ trObj nTR φ ψ Δ x s := by
      ext s; rw [trObj_def, add_assoc]
    rw [isFirstOrderStationary_iff, hfun]
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (hobj.symm ▸ hbot) (hobj.symm ▸ htop) (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [hobj, trVal_def]; exact iInf_le _ s
  · rw [isFirstOrderStationary_iff_neg_fderiv_mem (hAsm.φ_contDiff x).contDiffAt,
      isFirstOrderStationary_iff_neg_fderiv_mem hf,
      limitingSubdiff_add_trIndicator_zero hΔ, hgrad, hsub]

end PropGDelta

/-! ### 4. Proposition 3.3: Characterization of the optimality measure $\xi(\Delta; x, \nu)$ -/

section PropXiCritical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proposition 3.3 (`prop:xi-critical`):
$\xi(\Delta; x, \nu) = 0 \iff 0 \in P(\Delta; x, \nu)$, and $0 \in P(\Delta; x, \nu)$ implies
that $x$ is first-order stationary for $\min (f + h)$. -/
theorem prop_xi_critical {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {Δ ν : ℝ} {x : E}
    (hAsm : ModelAssumptionParam φ ψ) (hn : IsTrustRegionNorm nTR)
    (hf : ContDiffAt ℝ 1 f x) (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤)
    (hsub : VariationalAnalysis.limitingSubdiff (fun s ↦ ψ s x) 0 =
      VariationalAnalysis.limitingSubdiff h x)
    (hΔ : 0 < Δ) :
    (optimMeasure nTR f h ψ Δ x ν = 0 ↔ (0 : E) ∈ pgArgmin nTR f ψ Δ x ν) ∧
    ((0 : E) ∈ pgArgmin nTR f ψ Δ x ν → IsFirstOrderStationary f h x) := by
  have hh_bot : h x ≠ ⊥ := hψ0 ▸ (hAsm.ψ_proper x).ne_bot 0
  have hAsm_pg : ModelAssumptionParam (pgQuadModel f ν) ψ :=
    { φ_contDiff := fun y ↦ pgQuadModel_contDiff f ν y
      ψ_proper := hAsm.ψ_proper
      ψ_lsc := hAsm.ψ_lsc }
  have hdom := prop_tr_parametric_domain hAsm_pg hn (hψ0.symm ▸ hh_top) Δ
  have hbot : pgVal nTR f ψ Δ x ν ≠ ⊥ := by rw [pgVal_def]; exact hdom.1
  have htop : pgVal nTR f ψ Δ x ν ≠ ⊤ := by rw [pgVal_def]; exact hdom.2.mpr (le_of_lt hΔ)
  have hobj0 : trObj nTR (pgQuadModel f ν) ψ Δ x 0 = (f x : EReal) + h x := by
    rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall (le_of_lt hΔ)), pgQuadModel_def, hψ0]; simp
  constructor
  · rw [optimMeasure_def, pgArgmin_def, mem_trArgmin_iff, ← pgVal_def, hobj0]
    constructor
    · intro hxi
      refine ⟨hbot, htop, ?_⟩
      have hreal : f x + (h x).toReal = (pgVal nTR f ψ Δ x ν).toReal := by linarith
      calc (f x : EReal) + h x
          = ((f x + (h x).toReal : ℝ) : EReal) := by
              rw [EReal.coe_add, EReal.coe_toReal hh_top hh_bot]
        _ = ((pgVal nTR f ψ Δ x ν).toReal : EReal) := by rw [hreal]
        _ = pgVal nTR f ψ Δ x ν := EReal.coe_toReal htop hbot
    · rintro ⟨_, _, heq⟩
      have hreal : f x + (h x).toReal = (pgVal nTR f ψ Δ x ν).toReal := by
        rw [← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_toReal hh_top hh_bot,
          EReal.coe_toReal htop hbot]
        exact heq
      linarith
  · intro h0
    have hgd := prop_g_delta (nTR := nTR) (f := f) (h := h) (φ := pgQuadModel f ν) (ψ := ψ)
      hAsm_pg (fderiv_pgQuadModel_zero f x ν) hf hsub hΔ
    exact hgd.2.mp (hgd.1 (pgArgmin_def nTR f ψ Δ x ν ▸ h0))

end PropXiCritical

/-! ### 5. Proposition 3.10 (`prop:p1`): Literal counterexample and sharp repair -/

section PropP1Counterexample

private noncomputable def ell0 : ℝ → EReal :=
  fun y ↦ if y = 0 then (0 : EReal) else (1 : EReal)

private theorem ell0_zero : ell0 0 = 0 := by simp [ell0]

private theorem ell0_of_ne_zero {y : ℝ} (hy : y ≠ 0) : ell0 y = 1 := by simp [ell0, hy]

private theorem ell0_ne_bot (y : ℝ) : ell0 y ≠ ⊥ := by
  by_cases hy : y = 0
  · simp [ell0, hy]
  · rw [ell0_of_ne_zero hy]; exact EReal.coe_ne_bot 1

private theorem ell0_lsc : LowerSemicontinuous ell0 := by
  intro y₀ a ha
  by_cases hy₀ : y₀ = 0
  · subst hy₀
    rw [ell0_zero] at ha
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only
    by_cases hy : y = 0
    · simpa [ell0, hy] using ha
    · rw [ell0_of_ne_zero hy]; exact lt_trans ha (EReal.coe_lt_coe_iff.mpr zero_lt_one)
  · rw [ell0_of_ne_zero hy₀] at ha
    filter_upwards [isOpen_ne.mem_nhds hy₀] with y hy
    rwa [ell0_of_ne_zero hy]

private theorem pgQuadModel_zero_one (s x : ℝ) :
    pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) 1 s x = s ^ 2 / 2 := by
  have hgrad : gradient (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  rw [pgQuadModel_def, hgrad]
  simp only [inner_zero_left, zero_add, Real.norm_eq_abs, sq_abs, mul_one]
  ring

private theorem pgVal_ell0_at_one :
    pgVal (normSeminorm ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun s x ↦ ell0 (x + s)) 1 1 1 =
      ((1 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [pgVal_def, trVal_def]
    calc (⨅ s : ℝ, trObj (normSeminorm ℝ ℝ) (pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) 1)
            (fun s x ↦ ell0 (x + s)) 1 1 s)
        ≤ trObj (normSeminorm ℝ ℝ) (pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) 1)
            (fun s x ↦ ell0 (x + s)) 1 1 (-1) := iInf_le _ (-1)
      _ = ((1 / 2 : ℝ) : EReal) := by
          have hmem : (-1 : ℝ) ∈ trBall (normSeminorm ℝ ℝ) 1 := by simp [mem_trBall_iff]
          rw [trObj_eq_add_of_mem_trBall hmem, pgQuadModel_zero_one]
          have h0 : (1 : ℝ) + (-1 : ℝ) = 0 := by ring
          rw [h0, ell0_zero, add_zero]; norm_num
  · rw [pgVal_def, trVal_def]
    refine le_iInf fun s ↦ ?_
    by_cases hs : s ∈ trBall (normSeminorm ℝ ℝ) 1
    · rw [trObj_eq_add_of_mem_trBall hs, pgQuadModel_zero_one]
      by_cases hs1 : s = -1
      · subst hs1
        have h0 : (1 : ℝ) + (-1 : ℝ) = 0 := by ring
        rw [h0, ell0_zero, add_zero]; norm_num
      · have hne : (1 : ℝ) + s ≠ 0 := fun h ↦ hs1 (by linarith)
        rw [ell0_of_ne_zero hne, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg s]
    · rw [trObj_eq_top_of_notMem_trBall (E := ℝ) (ell0_ne_bot _) hs]; exact le_top

private theorem pgVal_ell0_at_one_add {δ : ℝ} (hδ : 0 < δ) :
    pgVal (normSeminorm ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun s x ↦ ell0 (x + s)) 1 (1 + δ) 1 =
      (1 : EReal) := by
  apply le_antisymm
  · rw [pgVal_def, trVal_def]
    calc (⨅ s : ℝ, trObj (normSeminorm ℝ ℝ) (pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) 1)
            (fun s x ↦ ell0 (x + s)) 1 (1 + δ) s)
        ≤ trObj (normSeminorm ℝ ℝ) (pgQuadModel (fun _ : ℝ ↦ (0 : ℝ)) 1)
            (fun s x ↦ ell0 (x + s)) 1 (1 + δ) 0 := iInf_le _ 0
      _ = (1 : EReal) := by
          rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall zero_le_one), pgQuadModel_zero_one,
            ell0_of_ne_zero (by linarith : (1 + δ) + 0 ≠ 0)]
          norm_num
  · rw [pgVal_def, trVal_def]
    refine le_iInf fun s ↦ ?_
    by_cases hs : s ∈ trBall (normSeminorm ℝ ℝ) 1
    · rw [trObj_eq_add_of_mem_trBall hs, pgQuadModel_zero_one]
      have hs_abs : |s| ≤ 1 := by simpa [mem_trBall_iff] using hs
      rw [ell0_of_ne_zero (by linarith [(abs_le.mp hs_abs).1] : (1 + δ) + s ≠ 0),
        show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg s]
    · rw [trObj_eq_top_of_notMem_trBall (E := ℝ) (ell0_ne_bot _) hs]; exact le_top

/-- Counterexample to the literal unconditioned statement of Proposition 3.10 (`prop:p1`,
`trustregion.tex:596-618`): on $E = \mathbb{R}$ with $f \equiv 0$, the 1D $\ell_0$ regularizer
$h(y) = \mathbf{1}_{y \ne 0}$, $\psi(s; x) = h(x + s)$, and $\Delta_{\min} = 1$, all hypotheses of
Proposition 3.10 hold, yet $p(\Delta_{\min}; \cdot, \cdot)$ is discontinuous at $(1, 1)$,
$\xi(\Delta_{\min}; \cdot, \cdot)$ fails to be lower semicontinuous at $(1, 1)$, and
unconditioned outer semicontinuity of $P(\Delta_{\min}; \cdot, \cdot)$ fails along
$x_k = 1 + (k + 1)^{-1}$, $\nu_k = 1$. -/
theorem prop_p1_literal_counterexample :
    ∃ (f : ℝ → ℝ) (h : ℝ → EReal) (ψ : ℝ → ℝ → EReal) (x_seq ν_seq : ℕ → ℝ),
      let nTR := normSeminorm ℝ ℝ
      ProblemAssumption f h ∧
      VariationalAnalysis.IsProperPotential (fun p : ℝ × ℝ ↦ ψ p.1 p.2) ∧
      LowerSemicontinuous (fun p : ℝ × ℝ ↦ ψ p.1 p.2) ∧
      (∀ x : ℝ, ψ 0 x = h x) ∧
      VariationalAnalysis.IsLevelBoundedLocallyUniformly
        (fun p : ℝ × ℝ ↦ ψ p.2 p.1 + trIndicator nTR 1 p.2) ∧
      pgVal nTR f ψ 1 1 1 = ((1 / 2 : ℝ) : EReal) ∧
      (∀ δ : ℝ, 0 < δ → pgVal nTR f ψ 1 (1 + δ) 1 = (1 : EReal)) ∧
      ¬ ContinuousAt (fun p : ℝ × ℝ ↦ pgVal nTR f ψ 1 p.1 p.2) (1, 1) ∧
      optimMeasure nTR f h ψ 1 1 1 = 1 / 2 ∧
      (∀ δ : ℝ, 0 < δ → optimMeasure nTR f h ψ 1 (1 + δ) 1 = 0) ∧
      ¬ LowerSemicontinuousAt (fun p : ℝ × ℝ ↦ optimMeasure nTR f h ψ 1 p.1 p.2) (1, 1) ∧
      Tendsto x_seq atTop (𝓝 (1 : ℝ)) ∧
      Tendsto ν_seq atTop (𝓝 (1 : ℝ)) ∧
      (∀ k : ℕ, 0 < ν_seq k) ∧
      (∀ k : ℕ, (0 : ℝ) ∈ pgArgmin nTR f ψ 1 (x_seq k) (ν_seq k)) ∧
      (0 : ℝ) ∉ pgArgmin nTR f ψ 1 1 1 := by
  let f : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → EReal := ell0
  let ψ : ℝ → ℝ → EReal := fun s x ↦ ell0 (x + s)
  let x_seq : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let ν_seq : ℕ → ℝ := fun _ ↦ 1
  have hx_tend : Tendsto x_seq atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [x_seq] using tendsto_const_nhds.add h0
  have hp_tend : Tendsto (fun k ↦ (x_seq k, ν_seq k)) atTop (𝓝 ((1 : ℝ), (1 : ℝ))) :=
    hx_tend.prodMk_nhds tendsto_const_nhds
  refine ⟨f, h, ψ, x_seq, ν_seq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hx_tend,
    tendsto_const_nhds, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · exact
      { f_contDiff := contDiff_const
        h_proper := VariationalAnalysis.isProperPotential_iff.mpr
          ⟨ell0_ne_bot, ⟨0, by simp [h, ell0_zero]⟩⟩
        h_lsc := ell0_lsc }
  · rw [VariationalAnalysis.isProperPotential_iff]
    exact ⟨fun p ↦ ell0_ne_bot (p.2 + p.1), ⟨(0, 0), by simp [ψ, ell0_zero]⟩⟩
  · exact fun p y hy ↦
      ((continuous_snd.add continuous_fst).continuousAt (x := p)).eventually
        (ell0_lsc (p.2 + p.1) y hy)
  · intro x; simp [ψ, h]
  · rw [VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le]
    intro x₀ α
    refine ⟨Set.univ, Filter.univ_mem, 1, fun x _ s hs ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    rw [trIndicator_of_lt hgt, ereal_add_top_of_ne_bot (ell0_ne_bot _)] at hs
    exact not_le_of_gt (EReal.coe_lt_top α) hs
  · exact pgVal_ell0_at_one
  · intro δ hδ; exact pgVal_ell0_at_one_add hδ
  · intro hcont
    have hval_tend : Tendsto (fun k ↦ pgVal (normSeminorm ℝ ℝ) f ψ 1 (x_seq k) (ν_seq k))
        atTop (𝓝 (pgVal (normSeminorm ℝ ℝ) f ψ 1 1 1)) :=
      hcont.tendsto.comp hp_tend
    have hconst : (fun k ↦ pgVal (normSeminorm ℝ ℝ) f ψ 1 (x_seq k) (ν_seq k)) =
        fun _ ↦ (1 : EReal) := by
      ext k; exact pgVal_ell0_at_one_add (by positivity)
    rw [hconst, pgVal_ell0_at_one] at hval_tend
    have hreal : (1 : ℝ) = 1 / 2 :=
      EReal.coe_eq_coe_iff.mp (tendsto_nhds_unique tendsto_const_nhds hval_tend)
    norm_num at hreal
  · rw [optimMeasure_def, pgVal_ell0_at_one]
    simp [f, h, ell0_of_ne_zero one_ne_zero]; norm_num
  · intro δ hδ
    rw [optimMeasure_def, pgVal_ell0_at_one_add hδ]
    simp [f, h, ell0_of_ne_zero (by linarith : (1 : ℝ) + δ ≠ 0)]
  · intro hlsc
    have hgt : (1 / 4 : ℝ) < optimMeasure (normSeminorm ℝ ℝ) f h ψ 1 1 1 := by
      rw [optimMeasure_def, pgVal_ell0_at_one]
      simp [f, h, ell0_of_ne_zero one_ne_zero]; norm_num
    obtain ⟨k, hk⟩ := (hp_tend.eventually (hlsc (1 / 4) hgt)).exists
    have h0 : optimMeasure (normSeminorm ℝ ℝ) f h ψ 1 (x_seq k) (ν_seq k) = 0 := by
      rw [optimMeasure_def, pgVal_ell0_at_one_add (by positivity)]
      simp [f, h, ell0_of_ne_zero (by dsimp [x_seq]; positivity : x_seq k ≠ 0)]
    linarith
  · intro k
    rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def, pgVal_ell0_at_one_add (by positivity)]
    refine ⟨EReal.coe_ne_bot 1, EReal.coe_ne_top 1, ?_⟩
    rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall zero_le_one), pgQuadModel_zero_one]
    simp [ψ, ell0_of_ne_zero (by dsimp [x_seq]; positivity : x_seq k + 0 ≠ 0)]
  · intro h0
    rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def, pgVal_ell0_at_one] at h0
    have hobj0 : trObj (normSeminorm ℝ ℝ) (pgQuadModel f 1) ψ 1 1 0 = (1 : EReal) := by
      rw [trObj_eq_add_of_mem_trBall (zero_mem_trBall zero_le_one), pgQuadModel_zero_one]
      simp [ψ, ell0_of_ne_zero one_ne_zero]
    rw [hobj0] at h0
    have hreal : (1 : ℝ) = 1 / 2 := EReal.coe_eq_coe_iff.mp h0.2.2
    norm_num at hreal

end PropP1Counterexample

section PropP1Repaired

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sharp repair of Proposition 3.10, Part 1 (`prop:p1`):
nonemptiness, compactness, and finiteness of `pgArgmin` and `pgVal` on $E \times (0, \infty)$. -/
theorem prop_p1_repaired_nonempty_compact {nTR : Seminorm ℝ E}
    {f : E → ℝ} {ψ : E → E → EReal} {Δ_min : ℝ}
    (hn : IsTrustRegionNorm nTR) (hΔ : 0 < Δ_min)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    (hψ0 : ∀ x : E, ψ 0 x ≠ ⊤) :
    ∀ (x : E) (ν : ℝ), 0 < ν →
      (pgArgmin nTR f ψ Δ_min x ν).Nonempty ∧
      IsCompact (pgArgmin nTR f ψ Δ_min x ν) ∧
      pgVal nTR f ψ Δ_min x ν ≠ ⊥ ∧
      pgVal nTR f ψ Δ_min x ν ≠ ⊤ := by
  intro x ν _
  have hAsm : ModelAssumptionParam (pgQuadModel f ν) ψ :=
    { φ_contDiff := fun y ↦ pgQuadModel_contDiff f ν y
      ψ_proper := fun y ↦ VariationalAnalysis.isProperPotential_iff.mpr
        ⟨fun s ↦ hψ_proper.ne_bot (s, y), ⟨0, hψ0 y⟩⟩
      ψ_lsc := fun y s a ha ↦
        ((continuous_id.prodMk continuous_const).continuousAt (x := s)).eventually
          (hψ_lsc (s, y) a ha) }
  have hdom := prop_tr_parametric_domain hAsm hn (hψ0 x) Δ_min
  have hpart1 := (prop_tr_parametric_lsc_nonempty_compact hAsm hn (hψ0 x)).2.2 Δ_min (le_of_lt hΔ)
  rw [pgArgmin_def, pgVal_def]
  exact ⟨hpart1.1, hpart1.2, hdom.1, hdom.2.mpr (le_of_lt hΔ)⟩

/-- Sharp repair of Proposition 3.10, Part 2 (`prop:p1`):
$(x, \nu) \mapsto p(\Delta_{\min}; x, \nu)$ is lower semicontinuous on $E \times (0, \infty)$. -/
theorem prop_p1_repaired_lsc {nTR : Seminorm ℝ E}
    {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {Δ_min : ℝ}
    (hProb : ProblemAssumption f h) (hn : IsTrustRegionNorm nTR) (hΔ : 0 < Δ_min)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    (hψ0 : ∀ x : E, ψ 0 x ≠ ⊤) :
    LowerSemicontinuousOn (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p₀ hp₀ y hy
  have hν₀ : 0 < p₀.2 := hp₀.2
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  by_contra hnot
  obtain ⟨p_seq, hp_tend, hp_le⟩ := exists_seq_tendsto_le_of_not_lscAt hnot
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((continuous_snd.continuousAt.tendsto.comp hp_tend).eventually (Ioi_mem_nhds hν₀))
  let q_seq : ℕ → E × ℝ := fun k ↦ p_seq (k + N)
  have hq_tend : Tendsto q_seq atTop (𝓝 p₀) := hp_tend.comp (tendsto_add_atTop_nat N)
  have hex_s : ∀ k, ∃ s ∈ trBall nTR Δ_min,
      (pgQuadModel f (q_seq k).2 s (q_seq k).1 : EReal) + ψ s (q_seq k).1 =
        pgVal nTR f ψ Δ_min (q_seq k).1 (q_seq k).2 := fun k ↦ by
    obtain ⟨s, hs_mem⟩ := (prop_p1_repaired_nonempty_compact hn hΔ hψ_proper hψ_lsc hψ0
      (q_seq k).1 (q_seq k).2 (hN (k + N) (Nat.le_add_left N k))).1
    have hsB := mem_trBall_of_mem_pgArgmin (hψ_proper.ne_bot (s, (q_seq k).1)) hs_mem
    have hobj := (mem_trArgmin_iff.mp (pgArgmin_def nTR f ψ Δ_min _ _ ▸ hs_mem)).2.2
    rw [trObj_eq_add_of_mem_trBall hsB, ← pgVal_def] at hobj
    exact ⟨s, hsB, hobj⟩
  choose s_seq hsB hs_eq using hex_s
  obtain ⟨s_bar, hs_barB, r, hr_mono, hr_tend⟩ := (isCompact_trBall hn Δ_min).tendsto_subseq hsB
  have hle_bar : (pgQuadModel f p₀.2 s_bar p₀.1 : EReal) + ψ s_bar p₀.1 ≤ y :=
    lsc_le_of_le_const
      (g := fun q : (E × ℝ) × E ↦ (pgQuadModel f q.1.2 q.2 q.1.1 : EReal) + ψ q.2 q.1.1)
      (pgObj_joint_lscAt hProb.f_contDiff hψ_proper hψ_lsc (ne_of_gt hν₀))
      ((hq_tend.comp hr_mono.tendsto_atTop).prodMk_nhds hr_tend)
      (fun k ↦ by dsimp only [Function.comp_apply]; rw [hs_eq (r k)]; exact hp_le (r k + N))
  have hval_le : pgVal nTR f ψ Δ_min p₀.1 p₀.2 ≤ y := calc
    pgVal nTR f ψ Δ_min p₀.1 p₀.2
        ≤ trObj nTR (pgQuadModel f p₀.2) ψ Δ_min p₀.1 s_bar := by
          rw [pgVal_def, trVal_def]; exact iInf_le _ s_bar
      _ = (pgQuadModel f p₀.2 s_bar p₀.1 : EReal) + ψ s_bar p₀.1 :=
          trObj_eq_add_of_mem_trBall hs_barB
      _ ≤ y := hle_bar
  exact not_le_of_gt hy hval_le

/-- Sharp repair of Proposition 3.10, Part 3 (`prop:p1`):
attentive outer semicontinuity of $(x, \nu) \mapsto P(\Delta_{\min}; x, \nu)$. -/
theorem prop_p1_repaired_attentive_osc {nTR : Seminorm ℝ E}
    {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {Δ_min : ℝ}
    {x_bar : E} {ν_bar : ℝ} {x_seq : ℕ → E} {ν_seq : ℕ → ℝ} {s_seq : ℕ → E}
    (hProb : ProblemAssumption f h) (hn : IsTrustRegionNorm nTR) (hΔ : 0 < Δ_min)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    (hψ0 : ∀ x : E, ψ 0 x ≠ ⊤)
    (hν_bar : 0 < ν_bar)
    (hx_tend : Tendsto x_seq atTop (𝓝 x_bar))
    (hν_tend : Tendsto ν_seq atTop (𝓝 ν_bar))
    (hp_tend : Tendsto (fun k ↦ pgVal nTR f ψ Δ_min (x_seq k) (ν_seq k)) atTop
      (𝓝 (pgVal nTR f ψ Δ_min x_bar ν_bar)))
    (hs : ∀ k, s_seq k ∈ pgArgmin nTR f ψ Δ_min (x_seq k) (ν_seq k)) :
    Bornology.IsBounded (Set.range s_seq) ∧
    ∀ s_bar : E, MapClusterPt s_bar atTop s_seq → s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar := by
  have hsB : ∀ k, s_seq k ∈ trBall nTR Δ_min :=
    fun k ↦ mem_trBall_of_mem_pgArgmin (hψ_proper.ne_bot (s_seq k, x_seq k)) (hs k)
  constructor
  · exact (isCompact_trBall hn Δ_min).isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hsB k)
  · intro s_bar hclust
    obtain ⟨r, hr_mono, hr_tend⟩ := hclust.tendsto_subseq
    have hs_barB : s_bar ∈ trBall nTR Δ_min :=
      (isClosed_trBall nTR Δ_min).mem_of_tendsto hr_tend
        (Filter.Eventually.of_forall fun k ↦ hsB (r k))
    have hg_tend : Tendsto
        (fun k ↦ (pgQuadModel f (ν_seq (r k)) (s_seq (r k)) (x_seq (r k)) : EReal) +
          ψ (s_seq (r k)) (x_seq (r k)))
        atTop (𝓝 (pgVal nTR f ψ Δ_min x_bar ν_bar)) := by
      have hfun : (fun k ↦ (pgQuadModel f (ν_seq (r k)) (s_seq (r k)) (x_seq (r k)) : EReal) +
            ψ (s_seq (r k)) (x_seq (r k))) =
          fun k ↦ pgVal nTR f ψ Δ_min (x_seq (r k)) (ν_seq (r k)) := by
        ext k
        rw [← trObj_eq_add_of_mem_trBall (hsB (r k)), pgVal_def]
        exact (mem_trArgmin_iff.mp (pgArgmin_def nTR f ψ Δ_min _ _ ▸ hs (r k))).2.2
      rw [hfun]
      exact hp_tend.comp hr_mono.tendsto_atTop
    have hle : (pgQuadModel f ν_bar s_bar x_bar : EReal) + ψ s_bar x_bar ≤
        pgVal nTR f ψ Δ_min x_bar ν_bar :=
      lsc_le_of_tendsto_ereal
        (g := fun q : (E × ℝ) × E ↦ (pgQuadModel f q.1.2 q.2 q.1.1 : EReal) + ψ q.2 q.1.1)
        (pgObj_joint_lscAt hProb.f_contDiff hψ_proper hψ_lsc (ne_of_gt hν_bar))
        (((hx_tend.comp hr_mono.tendsto_atTop).prodMk_nhds
          (hν_tend.comp hr_mono.tendsto_atTop)).prodMk_nhds hr_tend)
        hg_tend
    have hfin := prop_p1_repaired_nonempty_compact (f := f) hn hΔ hψ_proper hψ_lsc hψ0
      x_bar ν_bar hν_bar
    rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def]
    exact ⟨hfin.2.2.1, hfin.2.2.2, le_antisymm (by rwa [trObj_eq_add_of_mem_trBall hs_barB])
      (by rw [pgVal_def, trVal_def]; exact iInf_le _ s_bar)⟩

/-- Sharp repair of Proposition 3.10, Part 4 (`prop:p1`):
if there exists $\bar{s} \in P(\Delta_{\min}; \bar{x}, \bar{\nu})$ such that
$x \mapsto \psi(\bar{s}; x)$ is upper semicontinuous at $\bar{x}$, then
$p(\Delta_{\min}; \cdot, \cdot)$ is continuous at $(\bar{x}, \bar{\nu})$,
$(x, \nu) \mapsto f(x) + h(x) - p(\Delta_{\min}; x, \nu)$ (and the real-valued `optimMeasure`
when $h$ is finite near $\bar{x}$) is lower semicontinuous at $(\bar{x}, \bar{\nu})$,
and unconditional outer semicontinuity holds at $(\bar{x}, \bar{\nu})$. -/
theorem prop_p1_repaired_continuous_of_usc {nTR : Seminorm ℝ E}
    {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {Δ_min : ℝ}
    {x_bar : E} {ν_bar : ℝ}
    (hProb : ProblemAssumption f h) (hn : IsTrustRegionNorm nTR) (hΔ : 0 < Δ_min)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    (hψ0 : ∀ x : E, ψ 0 x ≠ ⊤)
    (hν_bar : 0 < ν_bar)
    (husc : ∃ s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar,
      UpperSemicontinuousAt (fun x ↦ ψ s_bar x) x_bar) :
    ContinuousAt (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) ∧
    LowerSemicontinuousAt
      (fun p : E × ℝ ↦ (f p.1 : EReal) + h p.1 - pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) ∧
    ((∀ᶠ x in 𝓝 x_bar, h x ≠ ⊤) →
      LowerSemicontinuousAt (fun p : E × ℝ ↦ optimMeasure nTR f h ψ Δ_min p.1 p.2)
        (x_bar, ν_bar)) ∧
    (∀ (x_seq : ℕ → E) (ν_seq : ℕ → ℝ) (s_seq : ℕ → E),
      Tendsto x_seq atTop (𝓝 x_bar) →
      Tendsto ν_seq atTop (𝓝 ν_bar) →
      (∀ k, s_seq k ∈ pgArgmin nTR f ψ Δ_min (x_seq k) (ν_seq k)) →
      Bornology.IsBounded (Set.range s_seq) ∧
      ∀ s_bar : E, MapClusterPt s_bar atTop s_seq →
        s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar) := by
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hp₀ : (x_bar, ν_bar) ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (E × ℝ)) := ⟨trivial, hν_bar⟩
  have hlsc_at : LowerSemicontinuousAt (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2)
      (x_bar, ν_bar) := by
    intro y hy
    rw [← nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hp₀)]
    exact prop_p1_repaired_lsc hProb hn hΔ hψ_proper hψ_lsc hψ0 (x_bar, ν_bar) hp₀ y hy
  have husc_at : UpperSemicontinuousAt (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2)
      (x_bar, ν_bar) := by
    obtain ⟨s_bar, hs_mem, hs_usc⟩ := husc
    have hsB := mem_trBall_of_mem_pgArgmin (hψ_proper.ne_bot (s_bar, x_bar)) hs_mem
    have hobj_bar : (pgQuadModel f ν_bar s_bar x_bar : EReal) + ψ s_bar x_bar =
        pgVal nTR f ψ Δ_min x_bar ν_bar := by
      rw [← trObj_eq_add_of_mem_trBall hsB, pgVal_def]
      exact (mem_trArgmin_iff.mp (pgArgmin_def nTR f ψ Δ_min _ _ ▸ hs_mem)).2.2
    have hquad_cont : ContinuousAt (fun p : E × ℝ ↦ pgQuadModel f p.2 s_bar p.1) (x_bar, ν_bar) :=
      ContinuousAt.comp (f := fun p : E × ℝ ↦ (p, s_bar))
        (pgQuadModel_continuous_joint hProb.f_contDiff (ne_of_gt hν_bar)
          (x₀ := x_bar) (s₀ := s_bar))
        ((continuous_id.prodMk continuous_const).continuousAt (x := (x_bar, ν_bar)))
    have hpsi_usc : UpperSemicontinuousAt (fun p : E × ℝ ↦ ψ s_bar p.1) (x_bar, ν_bar) :=
      fun y hy ↦ (continuous_fst.continuousAt (x := (x_bar, ν_bar))).eventually (hs_usc y hy)
    have hsum_usc : UpperSemicontinuousAt
        (fun p : E × ℝ ↦ (pgQuadModel f p.2 s_bar p.1 : EReal) + ψ s_bar p.1) (x_bar, ν_bar) :=
      upperSemicontinuousAt_coe_add hquad_cont hpsi_usc
    intro y hy
    filter_upwards [hsum_usc y (by dsimp only at hy ⊢; rwa [hobj_bar])] with p hp
    calc pgVal nTR f ψ Δ_min p.1 p.2
        ≤ trObj nTR (pgQuadModel f p.2) ψ Δ_min p.1 s_bar := by
          rw [pgVal_def, trVal_def]; exact iInf_le _ s_bar
      _ = (pgQuadModel f p.2 s_bar p.1 : EReal) + ψ s_bar p.1 := trObj_eq_add_of_mem_trBall hsB
      _ < y := hp
  have hcont : ContinuousAt (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) :=
    continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨hlsc_at, husc_at⟩
  have hfin_bar := prop_p1_repaired_nonempty_compact (f := f) hn hΔ hψ_proper hψ_lsc hψ0
    x_bar ν_bar hν_bar
  have htoReal_cont :
      ContinuousAt (fun p : E × ℝ ↦ (pgVal nTR f ψ Δ_min p.1 p.2).toReal) (x_bar, ν_bar) :=
    (EReal.continuousOn_toReal.continuousAt
      (((isClosed_singleton.union isClosed_singleton).isOpen_compl).mem_nhds
        (by simp [hfin_bar.2.2.1, hfin_bar.2.2.2]))).comp hcont
  have hfin_ev : ∀ᶠ p : E × ℝ in 𝓝 (x_bar, ν_bar),
      pgVal nTR f ψ Δ_min p.1 p.2 ≠ ⊥ ∧ pgVal nTR f ψ Δ_min p.1 p.2 ≠ ⊤ := by
    filter_upwards [hopen.mem_nhds hp₀] with p hp
    have hfin := prop_p1_repaired_nonempty_compact (f := f) hn hΔ hψ_proper hψ_lsc hψ0
      p.1 p.2 hp.2
    exact ⟨hfin.2.2.1, hfin.2.2.2⟩
  have hsub_lsc : LowerSemicontinuousAt
      (fun p : E × ℝ ↦ (f p.1 : EReal) + h p.1 - pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) := by
    have hlsc_rewr : LowerSemicontinuousAt
        (fun p : E × ℝ ↦ ((f p.1 - (pgVal nTR f ψ Δ_min p.1 p.2).toReal : ℝ) : EReal) + h p.1)
        (x_bar, ν_bar) :=
      lowerSemicontinuousAt_coe_add (u := fun p : E × ℝ ↦ h p.1)
        ((hProb.f_contDiff.continuous.comp continuous_fst).continuousAt.sub htoReal_cont)
        (fun y hy ↦ (continuous_fst.continuousAt (x := (x_bar, ν_bar))).eventually
          (hProb.h_lsc x_bar y hy))
        (fun p ↦ hProb.h_proper.ne_bot p.1)
    have heq_ev : (fun p : E × ℝ ↦ (f p.1 : EReal) + h p.1 - pgVal nTR f ψ Δ_min p.1 p.2) =ᶠ[
        𝓝 (x_bar, ν_bar)]
        fun p : E × ℝ ↦ ((f p.1 - (pgVal nTR f ψ Δ_min p.1 p.2).toReal : ℝ) : EReal) + h p.1 := by
      filter_upwards [hfin_ev] with p ⟨hp_bot, hp_top⟩
      have hp_eq : pgVal nTR f ψ Δ_min p.1 p.2 = ((pgVal nTR f ψ Δ_min p.1 p.2).toReal : EReal) :=
        (EReal.coe_toReal hp_top hp_bot).symm
      rw [sub_eq_add_neg, hp_eq, ← EReal.coe_neg, add_assoc, add_comm (h p.1), ← add_assoc,
        ← EReal.coe_add, ← sub_eq_add_neg, EReal.toReal_coe]
    intro y hy
    have hself : (f x_bar : EReal) + h x_bar - pgVal nTR f ψ Δ_min x_bar ν_bar =
        ((f x_bar - (pgVal nTR f ψ Δ_min x_bar ν_bar).toReal : ℝ) : EReal) + h x_bar :=
      heq_ev.self_of_nhds
    have hy' : y < ((f x_bar - (pgVal nTR f ψ Δ_min x_bar ν_bar).toReal : ℝ) : EReal) +
        h x_bar := by
      rw [← hself]
      exact hy
    filter_upwards [hlsc_rewr y hy', heq_ev] with p hp hpeq
    rwa [hpeq]
  refine ⟨hcont, hsub_lsc, ?_, ?_⟩
  · intro hh_fin
    have hcoe_eq : ∀ᶠ p : E × ℝ in 𝓝 (x_bar, ν_bar),
        (optimMeasure nTR f h ψ Δ_min p.1 p.2 : EReal) =
          (f p.1 : EReal) + h p.1 - pgVal nTR f ψ Δ_min p.1 p.2 := by
      filter_upwards [(continuous_fst.continuousAt (x := (x_bar, ν_bar))).eventually hh_fin,
        hfin_ev] with p hp_htop ⟨hp_bot, hp_top⟩
      rw [optimMeasure_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_add, EReal.coe_neg,
        EReal.coe_toReal hp_htop (hProb.h_proper.ne_bot p.1),
        EReal.coe_toReal hp_top hp_bot, ← sub_eq_add_neg]
    intro r hr
    have hr' : (r : EReal) < (f x_bar : EReal) + h x_bar - pgVal nTR f ψ Δ_min x_bar ν_bar := by
      rw [← hcoe_eq.self_of_nhds]; exact EReal.coe_lt_coe_iff.mpr hr
    filter_upwards [hsub_lsc (r : EReal) hr', hcoe_eq] with p hp hpeq
    exact EReal.coe_lt_coe_iff.mp (hpeq.symm ▸ hp)
  · intro x_seq ν_seq s_seq hx_tend hν_tend hs
    exact prop_p1_repaired_attentive_osc hProb hn hΔ hψ_proper hψ_lsc hψ0
      hν_bar hx_tend hν_tend (hcont.tendsto.comp (hx_tend.prodMk_nhds hν_tend)) hs

/-- Combined sharp repair of Proposition 3.10 (`prop:p1`). -/
theorem prop_p1_repaired {nTR : Seminorm ℝ E}
    {f : E → ℝ} {h : E → EReal} {ψ : E → E → EReal} {Δ_min : ℝ}
    (hProb : ProblemAssumption f h) (hn : IsTrustRegionNorm nTR) (hΔ : 0 < Δ_min)
    (hψ_proper : VariationalAnalysis.IsProperPotential (fun p : E × E ↦ ψ p.1 p.2))
    (hψ_lsc : LowerSemicontinuous (fun p : E × E ↦ ψ p.1 p.2))
    (hψ0 : ∀ x : E, ψ 0 x ≠ ⊤) :
    (∀ (x : E) (ν : ℝ), 0 < ν →
      (pgArgmin nTR f ψ Δ_min x ν).Nonempty ∧
      IsCompact (pgArgmin nTR f ψ Δ_min x ν) ∧
      pgVal nTR f ψ Δ_min x ν ≠ ⊥ ∧
      pgVal nTR f ψ Δ_min x ν ≠ ⊤) ∧
    LowerSemicontinuousOn (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
    (∀ {x_bar : E} {ν_bar : ℝ} {x_seq : ℕ → E} {ν_seq : ℕ → ℝ} {s_seq : ℕ → E},
      0 < ν_bar →
      Tendsto x_seq atTop (𝓝 x_bar) →
      Tendsto ν_seq atTop (𝓝 ν_bar) →
      Tendsto (fun k ↦ pgVal nTR f ψ Δ_min (x_seq k) (ν_seq k)) atTop
        (𝓝 (pgVal nTR f ψ Δ_min x_bar ν_bar)) →
      (∀ k, s_seq k ∈ pgArgmin nTR f ψ Δ_min (x_seq k) (ν_seq k)) →
      Bornology.IsBounded (Set.range s_seq) ∧
      ∀ s_bar : E, MapClusterPt s_bar atTop s_seq →
        s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar) ∧
    (∀ {x_bar : E} {ν_bar : ℝ}, 0 < ν_bar →
      (∃ s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar,
        UpperSemicontinuousAt (fun x ↦ ψ s_bar x) x_bar) →
      ContinuousAt (fun p : E × ℝ ↦ pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) ∧
      LowerSemicontinuousAt
        (fun p : E × ℝ ↦ (f p.1 : EReal) + h p.1 - pgVal nTR f ψ Δ_min p.1 p.2) (x_bar, ν_bar) ∧
      ((∀ᶠ x in 𝓝 x_bar, h x ≠ ⊤) →
        LowerSemicontinuousAt (fun p : E × ℝ ↦ optimMeasure nTR f h ψ Δ_min p.1 p.2)
          (x_bar, ν_bar)) ∧
      (∀ (x_seq : ℕ → E) (ν_seq : ℕ → ℝ) (s_seq : ℕ → E),
        Tendsto x_seq atTop (𝓝 x_bar) →
        Tendsto ν_seq atTop (𝓝 ν_bar) →
        (∀ k, s_seq k ∈ pgArgmin nTR f ψ Δ_min (x_seq k) (ν_seq k)) →
        Bornology.IsBounded (Set.range s_seq) ∧
        ∀ s_bar : E, MapClusterPt s_bar atTop s_seq →
          s_bar ∈ pgArgmin nTR f ψ Δ_min x_bar ν_bar)) :=
  ⟨prop_p1_repaired_nonempty_compact hn hΔ hψ_proper hψ_lsc hψ0,
    prop_p1_repaired_lsc hProb hn hΔ hψ_proper hψ_lsc hψ0,
    fun hν hx hνt hp hs ↦
      prop_p1_repaired_attentive_osc hProb hn hΔ hψ_proper hψ_lsc hψ0 hν hx hνt hp hs,
    fun hν husc ↦
      prop_p1_repaired_continuous_of_usc hProb hn hΔ hψ_proper hψ_lsc hψ0 hν husc⟩

end PropP1Repaired

end

end Papers.arxiv_2103_15993
