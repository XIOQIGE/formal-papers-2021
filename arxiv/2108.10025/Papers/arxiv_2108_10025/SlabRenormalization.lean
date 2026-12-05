module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.CouplingTransition
public import Papers.arxiv_2108_10025.EnoughVertices
public import Papers.arxiv_2108_10025.SlabRenormalizationBlock

/-!
# Slab Renormalization for $k$-Cyclic Backbend Percolation (Proposition 3.1)

This module combines the Case 1 and Case 2 finite-box vertex estimates (`EnoughVertices`), the
coupling-at-$p - \delta$ lemmas (`CouplingTransition`), and the macro-block Peierls renormalization
bound (`SlabRenormalizationBlock`) to prove **Proposition 3.1** of Pinaki Mandal and Souvik Roy,
*"On percolation in a generalized backbend process"*, `arXiv:2108.10025v1`, together with its
half-slab survival corollary.

## Main declarations

- `prop_percolation_at_smaller_probability`: **Proposition 3.1**.
- `bccTheta_halfSlab_add_pos_of_seedBox_infinite_pos`,
  `exists_halfSlab_two_theta_pos_lt`, `exists_bccCritProb_halfSlab_two_lt`: half-slab survival
  and strict critical-threshold corollaries of Proposition 3.1.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{prop percolation at smaller probability}` and
  `\label{appendix proof of prop percolation at smaller probability}`:
  `prop_percolation_at_smaller_probability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

private lemma one_sub_etaStar_le_pow_four :
    let etaStar : ℝ := (1 / 32 : ℝ) ^ 32 / 2
    let epsStar : ℝ := etaStar / 8
    1 - etaStar ≤ (1 - epsStar) ^ 4 := by
  intro etaStar epsStar
  have heta0 : 0 < etaStar := by dsimp [etaStar]; positivity
  have heps1 : epsStar < 1 := by
    have : etaStar < 1 := by dsimp [etaStar]; norm_num
    dsimp [epsStar]; linarith
  have hpoly : (1 - epsStar) ^ 4 - (1 - 4 * epsStar) =
      epsStar ^ 2 * (6 - 4 * epsStar) + epsStar ^ 4 := by ring
  have hdiff : 0 ≤ epsStar ^ 2 * (6 - 4 * epsStar) + epsStar ^ 4 := by
    have h6 : 0 < 6 - 4 * epsStar := by linarith
    positivity
  have h4 : 4 * epsStar = etaStar / 2 := by dsimp [epsStar]; ring
  calc (1 - etaStar : ℝ)
      ≤ 1 - etaStar / 2 := by linarith
    _ = 1 - 4 * epsStar := by rw [h4]
    _ ≤ (1 - epsStar) ^ 4 := by linarith

private lemma two_dvd_int_of_two_mul_dvd {k l : ℕ} (hl : (2 * k) ∣ l) :
    (2 : ℤ) ∣ (l : ℤ) := by
  rcases hl with ⟨m, rfl⟩
  exact ⟨(k * m : ℕ), by push_cast; ring⟩

/-- **Proposition 3.1**: let $d \ge 2$, let
$\beta$ be $k$-cyclic (`IsKCyclic kHat β`), and suppose $0 < p < 1$ satisfies
$\theta^\beta_{\mathbb{H}}(p) > 0$. Then there exist $l, r > 0$ and $\delta \in (0, p)$ such that
at $q = p - \delta$, the $\beta$-backbend cluster of $B([-r, r]^{d-1} \times 0)$ inside the
$2$-dimensional half-slab $\mathbb{Q}_l^2$ is infinite with strictly positive probability. -/
theorem prop_percolation_at_smaller_probability {d kHat : ℕ} (hd : 2 ≤ d)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hpos : 0 < bccTheta d β (bccHalfSpace d) p) :
    ∃ l r : ℕ, 0 < l ∧ 0 < r ∧ ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧
      ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
        0 < ((bccGraph d).bondMeasure q).real
          {ω | (bccBackbendCluster ω β (bccHalfSlab d 2 l) (bccSeedBox d r)).Infinite} := by
  have hk : 0 < kHat := hcyc.pos
  let etaStar : ℝ := (1 / 32 : ℝ) ^ 32 / 2
  let epsStar : ℝ := etaStar / 8
  have heta0 : 0 < etaStar := by dsimp [etaStar]; positivity
  have heps0 : 0 < epsStar := by dsimp [epsStar]; linarith
  have heta1 : etaStar < 1 := by dsimp [etaStar]; norm_num
  have heps1 : epsStar < 1 := by dsimp [epsStar]; linarith
  have heta_pow : 1 - (1 / 32 : ℝ) ^ 32 / 2 ≤ (1 - epsStar) ^ 4 :=
    one_sub_etaStar_le_pow_four
  by_cases hcase : ∀ t : ℕ, 0 < t → bccTheta d β (bccSlab d t) p = 0
  · let η₁ : ℝ := 1 - (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1))
    have hη₁ : η₁ < 1 := by
      have hsub : 0 < (1 / (2 : ℝ) ^ (2 ^ (d - 1))) * (epsStar / 5) ^ (d * 2 ^ (d - 1)) := by
        positivity
      dsimp [η₁]
      linarith
    obtain ⟨rStar, hr_pos, hr_dvd, hr_max, hsurv₁⟩ := exists_seedBox_survival_gt hd hk β
      (bccHalfSpace d) (fun _ hv ↦ bccTranslateSet_bccHalfSpace_of_lastCoord_zero hv)
      p hpos (kCyclicMax kHat β) hη₁
    obtain ⟨mStar, nStar, hm_pos, hm_alpha, hn⟩ :=
      exists_case1_mStar_nStar (kHat := kHat) hd hr_pos hp0 heps0
    have hn_pos : 0 < nStar := by
      have hpow : 0 < (8 * rStar + 8 * kHat + 1) ^ d := pow_pos (by omega) d
      have : 0 < mStar * (8 * rStar + 8 * kHat + 1) ^ d := Nat.mul_pos hm_pos hpow
      omega
    obtain ⟨lStar, tStar, hl_pos, ht_pos, hl_dvd, ht_dvd, hrl, h_top, h_side⟩ :=
      lemma_enough_vertices_case1 hd hk β hp0 hp1 hcase rStar nStar hn_pos heps0 heps1 hsurv₁
    let sStar : ℕ := tStar + 2 * rStar + 2 * kHat
    have hs_pos : 0 < sStar := by dsimp [sStar]; omega
    have hs_dvd : (2 * kHat) ∣ sStar :=
      dvd_add (dvd_add ht_dvd (dvd_mul_of_dvd_right hr_dvd 2)) (dvd_refl _)
    have hl2 : (2 : ℤ) ∣ (lStar : ℤ) := two_dvd_int_of_two_mul_dvd hl_dvd
    obtain ⟨δ, hδ0, hδp, hcoupling⟩ := exists_delta_coupling_case1_strictTop hd hk hcyc
      hr_pos hr_dvd hr_max hp0 heps0 heps1 hm_alpha hn hrl hl_dvd rfl ht_dvd h_top h_side
    refine ⟨2 * lStar, rStar, by omega, hr_pos, δ, hδ0, hδp, fun q hq ↦ ?_⟩
    exact bccHalfSlab_two_survival_pos_of_coupling hd hk hl_pos hs_pos (by omega) hl2
      hl_dvd hs_dvd hcyc heps0 heps1 (hcoupling q hq) heta_pow
  · push Not at hcase
    obtain ⟨tHat, htHat_pos, hne⟩ := hcase
    have hpos_slab : 0 < bccTheta d β (bccSlab d tHat) p :=
      lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (Ne.symm hne)
    let η₂ : ℝ := 1 - (epsStar / 2) ^ ((d - 1) * 2 ^ (d - 1))
    have hη₂ : η₂ < 1 := by
      have hsub : 0 < (epsStar / 2) ^ ((d - 1) * 2 ^ (d - 1)) := by positivity
      dsimp [η₂]
      linarith
    obtain ⟨rStar, hr_pos, hr_dvd, hr_M, hsurv_tHat⟩ := exists_seedBox_survival_gt hd hk β
      (bccSlab d tHat) (fun _ hv ↦ bccTranslateSet_bccSlab_of_lastCoord_zero hv)
      p hpos_slab (max tHat (kCyclicMax kHat β)) hη₂
    let tStar : ℕ := 2 * rStar
    have htHat_le : tHat ≤ tStar := (le_max_left tHat (kCyclicMax kHat β)).trans hr_M
    have hr_max : kCyclicMax kHat β ≤ 2 * rStar :=
      (le_max_right tHat (kCyclicMax kHat β)).trans hr_M
    have hsurv₂ : η₂ < ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccSlab d tStar) (bccSeedBox d rStar)).Infinite} :=
      hsurv_tHat.trans_le (measureReal_mono
        (fun _ hω ↦ hω.mono (bccBackbendCluster_mono le_rfl le_rfl
          (bccSlab_mono htHat_le) Set.Subset.rfl))
        (measure_ne_top _ _))
    obtain ⟨mStar, nStar, _, hm_alpha, hn⟩ :=
      exists_case2_mStar_nStar (kHat := kHat) hd hr_pos hp0 heps0
    obtain ⟨lStar, hl_pos, hl_dvd, hrl, h_side⟩ :=
      lemma_enough_vertices_case2 hd hk β hp1 rStar tStar nStar heps0 hsurv₂
    let sStar : ℕ := tStar + 2 * kHat
    have hs_pos : 0 < sStar := by dsimp [sStar]; omega
    have ht_dvd : (2 * kHat) ∣ tStar := dvd_mul_of_dvd_right hr_dvd 2
    have hs_dvd : (2 * kHat) ∣ sStar := dvd_add ht_dvd (dvd_refl _)
    have hl2 : (2 : ℤ) ∣ (lStar : ℤ) := two_dvd_int_of_two_mul_dvd hl_dvd
    obtain ⟨δ, hδ0, hδp, hcoupling⟩ := exists_delta_coupling_case2_strictTop hd hk hcyc
      hr_pos hr_dvd hr_max hp0 heps0 heps1 hm_alpha hn hrl hl_dvd rfl rfl h_side
    refine ⟨2 * lStar, rStar, by omega, hr_pos, δ, hδ0, hδp, fun q hq ↦ ?_⟩
    exact bccHalfSlab_two_survival_pos_of_coupling hd hk hl_pos hs_pos (by omega) hl2
      hl_dvd hs_dvd hcyc heps0 heps1 (hcoupling q hq) heta_pow

/-- Horizontal pigeonhole extraction from seed-box survival in $\mathbb{Q}_l^2$ to origin-cluster
survival in $\mathbb{Q}_{l + r}^e$ for any $e \ge 2$ and arbitrary backbend sequence $\beta$. -/
theorem bccTheta_halfSlab_add_pos_of_seedBox_infinite_pos {d e l r : ℕ} (he : 2 ≤ e)
    (β : BackbendSeq) (q : unitInterval)
    (hpos : 0 < ((bccGraph d).bondMeasure q).real
      {ω | (bccBackbendCluster ω β (bccHalfSlab d 2 l) (bccSeedBox d r)).Infinite}) :
    0 < bccTheta d β (bccHalfSlab d e (l + r)) q := by
  classical
  let μ := (bccGraph d).bondMeasure q
  let Dfin : Finset (BCCVertex d) := (finite_bccSeedBox d r).toFinset
  have hsub : {ω : BCCBondConfig d |
        (bccBackbendCluster ω β (bccHalfSlab d 2 l) (bccSeedBox d r)).Infinite} ⊆
      ⋃ x ∈ Dfin, {ω | (bccBackbendCluster ω β
        (bccTranslateSet (bccHalfSlab d e (l + r)) x) {x}).Infinite} := by
    intro ω hω
    obtain ⟨x, hx, ray, hray⟩ :=
      (infinite_bccBackbendCluster_iff_exists_ray (finite_bccSeedBox d r)).mp hω
    have hx_seed := mem_bccSeedBox_iff.mp hx
    have hV_sub : bccHalfSlab d 2 l ⊆ bccTranslateSet (bccHalfSlab d e (l + r)) x := by
      intro u hu
      have hu' := mem_bccHalfSlab_iff.mp hu
      rw [mem_bccTranslateSet_iff, mem_bccHalfSlab_iff]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hi2 : i.1 < d - 2 := by omega
        have hi1 : i.1 < d - 1 := by omega
        have hui := abs_le.mp (hu'.1 i hi2)
        have hxi := abs_le.mp (hx_seed.1 i hi1)
        rw [BCCVertex.sub_val_apply, abs_le]
        push_cast
        exact ⟨by omega, by omega⟩
      · rw [map_sub, hx_seed.2, sub_zero]
        exact hu'.2
    refine Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr hx) ?_
    refine (infinite_bccBackbendCluster_iff_exists_ray (Set.finite_singleton x)).mpr
      ⟨x, rfl, ray, isInfOpenBackbendRay_iff.mpr ⟨(isInfOpenBackbendRay_iff.mp hray).1, fun n ↦ ?_⟩⟩
    exact ((isInfOpenBackbendRay_iff.mp hray).2 n).mono le_rfl le_rfl hV_sub
  have hsum_pos : 0 < ∑ x ∈ Dfin, μ.real {ω | (bccBackbendCluster ω β
      (bccTranslateSet (bccHalfSlab d e (l + r)) x) {x}).Infinite} :=
    hpos.trans_le ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _))
  obtain ⟨x, hx, hx_pos⟩ : ∃ x ∈ Dfin, 0 < μ.real {ω | (bccBackbendCluster ω β
      (bccTranslateSet (bccHalfSlab d e (l + r)) x) {x}).Infinite} := by
    by_contra! hle0
    have hsum_le : ∑ x ∈ Dfin, μ.real {ω | (bccBackbendCluster ω β
        (bccTranslateSet (bccHalfSlab d e (l + r)) x) {x}).Infinite} ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ hle0 x hx
    linarith
  have hx_last : bccLastCoord d x = 0 :=
    (mem_bccSeedBox_iff.mp ((Set.Finite.mem_toFinset _).mp hx)).2
  have htr := bondMeasure_real_infinite_bccBackbendCluster_translate β
    (bccHalfSlab d e (l + r)) hx_last q
  rw [← htr]
  exact hx_pos

/-- Half-slab survival corollary of Proposition 3.1: if $d \ge 2$, $\beta$ is $k$-cyclic,
$p < 1$, and $\theta^\beta_{\mathbb{H}}(p) > 0$, then there exist $l > 0$ and $\delta \in (0, p)$
such that $\theta^\beta_{\mathbb{Q}_l^2}(q) > 0$ whenever $q = p - \delta$. -/
theorem exists_halfSlab_two_theta_pos_lt {d kHat : ℕ} (hd : 2 ≤ d)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) (hpos : 0 < bccTheta d β (bccHalfSpace d) p) :
    ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧
      ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ → 0 < bccTheta d β (bccHalfSlab d 2 l) q := by
  have hp0 : 0 < (p : ℝ) := by
    refine lt_of_le_of_ne p.2.1 fun h ↦ ?_
    have hpz : p = 0 := Subtype.ext h.symm
    rw [hpz, bccTheta_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨l, r, hl, hr, δ, hδ0, hδp, hq⟩ :=
    prop_percolation_at_smaller_probability hd hcyc hp0 hp1 hpos
  refine ⟨l + r, by omega, δ, hδ0, hδp, fun q hq_eq ↦ ?_⟩
  exact bccTheta_halfSlab_add_pos_of_seedBox_infinite_pos le_rfl β q (hq q hq_eq)

/-- Under the hypotheses of Proposition 3.1, there exists $l > 0$ with
$p^\beta_c(\mathbb{Q}_l^2) < p$. -/
theorem exists_bccCritProb_halfSlab_two_lt {d kHat : ℕ} (hd : 2 ≤ d)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {p : unitInterval}
    (hp1 : (p : ℝ) < 1) (hpos : 0 < bccTheta d β (bccHalfSpace d) p) :
    ∃ l : ℕ, 0 < l ∧ bccCritProb d β (bccHalfSlab d 2 l) < (p : ℝ) := by
  obtain ⟨l, hl, δ, hδ0, hδp, hq⟩ := exists_halfSlab_two_theta_pos_lt hd hcyc hp1 hpos
  let q : unitInterval := ⟨(p : ℝ) - δ, by linarith, by have := p.2.2; linarith⟩
  have hle : bccCritProb d β (bccHalfSlab d 2 l) ≤ (q : ℝ) :=
    bccCritProb_le_of_bccTheta_pos (hq q rfl)
  exact ⟨l, hl, hle.trans_lt (by change (p : ℝ) - δ < (p : ℝ); linarith)⟩

end Papers.arxiv_2108_10025
