module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Antoniadis, Ruben Hoeksma, Sándor
   Kisfaludi-Bak, Kevin Schewior, "Online Search for a Hyperplane in High-Dimensional Euclidean
   Space", arXiv:2109.04340, https://arxiv.org/abs/2109.04340. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04340.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2109_04340.Auxiliary

/-!
# Lower Bound on Sphere Inspection Curves (Section 3, Lemma 4 & Theorem 1)

This module formalizes Section 3 (`lem:hemicover` and `thm:lower`) of Antoniadis, Hoeksma,
Kisfaludi-Bak, and Schewior, *"Online Search for a Hyperplane in High-Dimensional Euclidean Space"*
(`arXiv:2109.04340`), together with the Section 1 observation (`main.tex:94`) that no constant
competitive ratio is possible when searching over all affine subspaces of codimension at least `2`.

## Main results

- `Papers.arxiv_2109_04340.setSees_closedBall_iff_pointSees_apex`: for a ball `B = B̄(x, r)`
  of radius `r < 1`, the points on `S^{d-1}` seen by `B` coincide with those seen by the cone apex
  `(1 - r)⁻¹ • x` (Figure 1, `fig:cone`).
- `Papers.arxiv_2109_04340.exists_openHemisphere_of_closedBall`: any ball of radius `r < 1`
  sees a subset of a single open hemisphere of `S^{d-1}`.
- `Papers.arxiv_2109_04340.lem_hemicover`: Lemma 4 (`lem:hemicover`) — for `d ≥ 1`, the minimum
  number of open hemispheres covering `S^{d-1}` is `d + 1`.
- `Papers.arxiv_2109_04340.thm_lower`: Theorem 1 (`thm:lower`) — any continuous curve in `ℝ^d`
  that inspects `S^{d-1}` has arc length at least `2 * d`.
- `Papers.arxiv_2109_04340.no_constant_competitive_ratio_codim_ge_two`: Section 1 observation
  (`main.tex:94`) — if `𝒯` contains all nonempty affine subspaces of dimension `d' ≤ d - 2`, no
  constant competitive ratio is achievable.
-/

public section

namespace Papers.arxiv_2109_04340

open Set Filter
open scoped RealInnerProductSpace ENNReal Topology

/-! ### Ball Visibility and Cone Apex (Figure 1, `fig:cone`) -/

/-- A closed ball `B̄(x, r)` of radius `0 ≤ r < 1` sees a point `p ∈ S^{d-1}` if and only if
the tangent-cone apex `(1 - r)⁻¹ • x` sees `p`. -/
theorem setSees_closedBall_iff_pointSees_apex {d : ℕ}
    {x p : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    SetSees (Metric.closedBall x r) p ↔ PointSees ((1 - r)⁻¹ • x) p := by
  have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [setSees_iff_exists_one_le_inner hp, pointSees_iff_one_le_inner hp, real_inner_smul_left]
  constructor
  · rintro ⟨y, hy, hinner⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hdiff : ⟪y - x, p⟫ ≤ r := by
      calc
        ⟪y - x, p⟫ ≤ |⟪y - x, p⟫| := le_abs_self _
        _ ≤ ‖y - x‖ * ‖p‖ := abs_real_inner_le_norm _ _
        _ = ‖y - x‖ := by rw [hp_norm, mul_one]
        _ ≤ r := hy
    have hxp : 1 - r ≤ ⟪x, p⟫ := by
      have hsplit : ⟪y, p⟫ = ⟪x, p⟫ + ⟪y - x, p⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith
    have hmul : (1 - r)⁻¹ * (1 - r) ≤ (1 - r)⁻¹ * ⟪x, p⟫ :=
      mul_le_mul_of_nonneg_left hxp (inv_nonneg.mpr h1r.le)
    rwa [inv_mul_cancel₀ h1r.ne'] at hmul
  · intro hinner
    have hxp : 1 - r ≤ ⟪x, p⟫ := by
      have hmul := mul_le_mul_of_nonneg_left hinner h1r.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ h1r.ne', one_mul] at hmul
      exact hmul
    refine ⟨x + r • p, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0, hp_norm, mul_one]
    · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp_norm, one_pow,
        mul_one]
      linarith

/-- For `d ≥ 1`, the set of points on `S^{d-1}` seen by any closed ball `B̄(x, r)` of radius
`0 ≤ r < 1` is contained in a single open hemisphere of `S^{d-1}`. -/
theorem exists_openHemisphere_of_closedBall {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        SetSees (Metric.closedBall x r) p} ⊆ openHemisphere u := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  by_cases hx : x = 0
  · subst hx
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨u, by simp [u], ?_⟩
    rintro p ⟨hp, hsee⟩
    rw [setSees_closedBall_iff_pointSees_apex hr0 hr1 hp, pointSees_iff_one_le_inner hp,
      smul_zero, inner_zero_left] at hsee
    linarith
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    refine ⟨u, hu_norm, ?_⟩
    rintro p ⟨hp, hsee⟩
    rw [setSees_closedBall_iff_pointSees_apex hr0 hr1 hp, pointSees_iff_one_le_inner hp,
      real_inner_smul_left] at hsee
    have hxp : 0 < ⟪x, p⟫ := by
      have hmul := mul_le_mul_of_nonneg_left hsee h1r.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ h1r.ne', one_mul] at hmul
      linarith
    rw [mem_openHemisphere_iff]
    refine ⟨hp, ?_⟩
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hx_pos) hxp

/-! ### Open Hemisphere Covering Number (Lemma 4, `lem:hemicover`) -/

/-- Upper bound of Lemma 4 (`lem:hemicover`): `d + 1` open hemispheres suffice to cover `S^{d-1}`,
constructed from a simplex containing `S^{d-1}` via Lemma 3 (`lem:aux`). -/
theorem coveredByOpenHemispheres_add_one {d : ℕ} (hd : 1 ≤ d) :
    CoveredByOpenHemispheres (d + 1) d := by
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦
    if h : k.val < d then EuclideanSpace.single ⟨k.val, h⟩ 1
    else -(∑ i : Fin d, EuclideanSpace.single i 1)
  have hw_cast : ∀ i : Fin d, w i.castSucc = EuclideanSpace.single i 1 := fun i ↦ by
    simp [w, i.isLt]
  have hw_last : w (Fin.last d) = -(∑ i : Fin d, EuclideanSpace.single i 1) := by
    simp [w]
  have hw_sum : ∑ k : Fin (d + 1), w k = 0 := by
    rw [Fin.sum_univ_castSucc, hw_last]
    simp only [hw_cast, add_neg_cancel]
  let R : ℝ := 2 * (d : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ R • w k
  have hv_ne : ∀ k : Fin (d + 1), v k ≠ 0 := by
    intro k hk
    have hwk : w k = 0 := (smul_eq_zero.mp hk).resolve_left hR_pos.ne'
    by_cases hlt : k.val < d
    · have hnorm : ‖w k‖ = 1 := by simp [w, hlt]
      rw [hwk, norm_zero] at hnorm
      norm_num at hnorm
    · have hk_eq : k = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hk_eq, hw_last] at hwk
      have hcoord := congrFun (congrArg WithLp.ofLp hwk) ⟨0, by omega⟩
      simp only [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
      have hsum1 : (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) ⟨0, by omega⟩ = 1 := by
        simp [Finset.sum_apply]
      rw [hsum1] at hcoord
      norm_num at hcoord
  have hsphere_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ (range v) := by
    intro p hp
    have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    have hp_coord : ∀ i : Fin d, |p i| ≤ 1 := fun i ↦ by
      calc
        |p i| = ‖p i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖p‖ := PiLp.norm_apply_le p i
        _ = 1 := hp_norm
    let Ssum : ℝ := (∑ i : Fin d, (p i + 1)) + 1
    have hSsum_le : Ssum ≤ R := by
      have hsum_le : ∑ i : Fin d, (p i + 1) ≤ ∑ _i : Fin d, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hp_coord i)).2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      simp only [Ssum, R]
      linarith
    let c : ℝ := (R - Ssum) / (R * ((d : ℝ) + 1))
    have hc_nonneg : 0 ≤ c := div_nonneg (sub_nonneg.mpr hSsum_le) (by positivity)
    let μ : Fin (d + 1) → ℝ := fun k ↦
      (if h : k.val < d then (p ⟨k.val, h⟩ + 1) / R else 1 / R) + c
    have hμ_cast : ∀ i : Fin d, μ i.castSucc = (p i + 1) / R + c := fun i ↦ by
      simp [μ, i.isLt]
    have hμ_last : μ (Fin.last d) = 1 / R + c := by
      simp [μ]
    have hμ_nonneg : ∀ k : Fin (d + 1), 0 ≤ μ k := by
      intro k
      by_cases hlt : k.val < d
      · have hpi : 0 ≤ p ⟨k.val, hlt⟩ + 1 := by linarith [(abs_le.mp (hp_coord ⟨k.val, hlt⟩)).1]
        have hterm : 0 ≤ (p ⟨k.val, hlt⟩ + 1) / R := div_nonneg hpi hR_pos.le
        simp only [μ, hlt, ↓reduceDIte]
        linarith
      · have hterm : 0 ≤ 1 / R := div_nonneg zero_le_one hR_pos.le
        simp only [μ, hlt, ↓reduceDIte]
        linarith
    have hμ_sum : ∑ k : Fin (d + 1), μ k = 1 := by
      rw [Fin.sum_univ_castSucc, hμ_last]
      simp_rw [hμ_cast]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hc_mul : ((d : ℝ) + 1) * c = (R - Ssum) / R := by
        simp only [c]
        field_simp [hR_pos.ne', hd1]
      have hS : (∑ i : Fin d, (p i + 1)) / R + 1 / R = Ssum / R := by
        simp only [Ssum, add_div]
      calc
        (∑ i : Fin d, (p i + 1)) / R + (d : ℝ) * c + (1 / R + c)
            = ((∑ i : Fin d, (p i + 1)) / R + 1 / R) + ((d : ℝ) + 1) * c := by ring
        _ = Ssum / R + (R - Ssum) / R := by rw [hS, hc_mul]
        _ = 1 := by field_simp [hR_pos.ne']; ring
    have hcomb : ∑ k : Fin (d + 1), μ k • v k = p := by
      have hstep1 : ∑ k : Fin (d + 1), μ k • v k =
          ∑ k : Fin (d + 1), (μ k * R) • w k :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [v, smul_smul]
      rw [hstep1, Fin.sum_univ_castSucc, hw_last, hμ_last]
      have hcoeff_cast : ∀ i : Fin d, μ i.castSucc * R = (p i + 1) + c * R := fun i ↦ by
        rw [hμ_cast, add_mul, div_mul_cancel₀ _ hR_pos.ne']
      have hcoeff_last : (1 / R + c) * R = 1 + c * R := by
        rw [add_mul, div_mul_cancel₀ _ hR_pos.ne']
      rw [hcoeff_last]
      have hsplit : (∑ i : Fin d, (μ i.castSucc * R) • w i.castSucc) +
          (1 + c * R) • (-(∑ i : Fin d, EuclideanSpace.single i (1 : ℝ))) =
          ((∑ i : Fin d, (p i + 1) • EuclideanSpace.single i (1 : ℝ)) -
            ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) +
          (c * R) • ∑ k : Fin (d + 1), w k := by
        rw [Fin.sum_univ_castSucc, hw_last]
        simp_rw [hw_cast, hcoeff_cast, add_smul, Finset.sum_add_distrib, smul_add,
          ← Finset.smul_sum, smul_neg, one_smul]
        abel
      rw [hsplit, hw_sum, smul_zero, add_zero]
      ext j
      simp only [PiLp.sub_apply]
      have hsum_eval : ∀ f : Fin d → ℝ,
          (∑ i : Fin d, f i • EuclideanSpace.single i (1 : ℝ)) j = f j := fun f ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      have h1 := hsum_eval (fun i ↦ p i + 1)
      have h2 := hsum_eval (fun _ ↦ (1 : ℝ))
      simp only [one_smul] at h2
      rw [h1, h2]
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ (range v)).sum_mem (fun k _ ↦ hμ_nonneg k) hμ_sum
      fun k _ ↦ subset_convexHull ℝ (range v) (mem_range_self k)
  have hinsp : InspectsSphere (range v) := (lem_aux_of_finite (finite_range v)).mp hsphere_sub
  let poles : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ‖v k‖⁻¹ • v k
  have hpoles_norm : ∀ k, ‖poles k‖ = 1 := fun k ↦ by
    have hpos : 0 < ‖v k‖ := norm_pos_iff.mpr (hv_ne k)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  rw [coveredByOpenHemispheres_iff]
  refine ⟨poles, hpoles_norm, fun p hp ↦ ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, hsee⟩ := setSees_iff.mp (hinsp.setSees hp)
  rw [pointSees_iff_one_le_inner hp] at hsee
  refine mem_iUnion.mpr ⟨k, ?_⟩
  rw [mem_openHemisphere_iff]
  refine ⟨hp, ?_⟩
  have hpos : 0 < ‖v k‖ := norm_pos_iff.mpr (hv_ne k)
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hpos) (by linarith)

/-- Inductive core of the lower bound of Lemma 4 (`lem:hemicover`) on any finite-dimensional real
inner product space `E` of dimension `d ≥ 1`. -/
private lemma finrank_add_one_le_of_openHemisphere_cover :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {k : ℕ} (u : Fin k → E),
        (∀ p ∈ Metric.sphere (0 : E) 1, ∃ i, 0 < ⟪u i, p⟫) →
        d + 1 ≤ k := by
  intro d
  induction d with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ E _ _ _ hdim k u hcov
    have hne_E : ∃ x : E, x ≠ 0 := by
      have hpos : 0 < Module.finrank ℝ E := by omega
      have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
      exact exists_ne 0
    obtain ⟨x0, hx0⟩ := hne_E
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖x0‖⁻¹ • x0, ?_⟩
      simp [norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    rcases m with _ | m'
    · -- Base case `d = 1`: `S^0` contains `p0` and `-p0`, requiring at least `2` open hemispheres.
      obtain ⟨p0, hp0⟩ := hsph_ne
      have hneg_p0 : -p0 ∈ Metric.sphere (0 : E) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hp0
      match k with
      | 0 =>
        obtain ⟨i, -⟩ := hcov p0 hp0
        exact Fin.elim0 i
      | 1 =>
        obtain ⟨i1, hi1⟩ := hcov p0 hp0
        obtain ⟨i2, hi2⟩ := hcov (-p0) hneg_p0
        have heq : i1 = i2 := Subsingleton.elim i1 i2
        rw [← heq, inner_neg_right] at hi2
        linarith
      | k' + 2 => omega
    · -- Inductive step `d = m' + 2 ≥ 2`: restrict to the equator `(ℝ ∙ v)ᗮ`.
      match k with
      | 0 =>
        obtain ⟨p0, hp0⟩ := hsph_ne
        obtain ⟨i, -⟩ := hcov p0 hp0
        exact Fin.elim0 i
      | k' + 1 =>
        classical
        let v : E := if u 0 = 0 then x0 else u 0
        have hv_ne : v ≠ 0 := by
          dsimp only [v]
          split_ifs with h0
          · exact hx0
          · exact h0
        let W : Submodule ℝ E := (ℝ ∙ v)ᗮ
        have hW_dim : Module.finrank ℝ W = m' + 1 := by
          have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
          have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
          rw [hspan, hdim] at hadd
          dsimp only [W]
          omega
        let u' : Fin k' → W := fun j ↦ W.orthogonalProjectionOnto (u j.succ)
        have hcov_W : ∀ q ∈ Metric.sphere (0 : W) 1, ∃ j : Fin k', 0 < ⟪u' j, q⟫ := by
          intro q hq
          have hqE : (q : E) ∈ Metric.sphere (0 : E) 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using hq
          obtain ⟨i, hi⟩ := hcov (q : E) hqE
          have hi_ne0 : i ≠ 0 := by
            intro hi0
            subst hi0
            by_cases hu0 : u 0 = 0
            · rw [hu0, inner_zero_left] at hi
              exact lt_irrefl 0 hi
            · have hv_eq : v = u 0 := by simp [v, hu0]
              have hq_orth : (q : E) ∈ (ℝ ∙ u 0)ᗮ := hv_eq ▸ q.property
              have hzero : ⟪u 0, (q : E)⟫ = 0 :=
                (Submodule.mem_orthogonal (ℝ ∙ u 0) (q : E)).mp hq_orth (u 0)
                  (Submodule.mem_span_singleton_self _)
              linarith
          let j : Fin k' := i.pred hi_ne0
          have hj_succ : j.succ = i := Fin.succ_pred i hi_ne0
          refine ⟨j, ?_⟩
          dsimp only [u']
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hj_succ]
          exact hi
        have hIH := ih (by omega) hW_dim u' hcov_W
        omega

/-- Lower bound of Lemma 4 (`lem:hemicover`): any open-hemisphere cover of `S^{d-1}` (`d ≥ 1`)
requires at least `d + 1` open hemispheres. -/
theorem add_one_le_of_coveredByOpenHemispheres {d k : ℕ} (hd : 1 ≤ d)
    (hcov : CoveredByOpenHemispheres k d) : d + 1 ≤ k := by
  rcases coveredByOpenHemispheres_iff.mp hcov with ⟨poles, -, hsub⟩
  refine finrank_add_one_le_of_openHemisphere_cover d hd finrank_euclideanSpace_fin poles ?_
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hp)
  exact ⟨i, (mem_openHemisphere_iff.mp hi).2⟩

/-- Lemma 4 (`lem:hemicover`) of `arXiv:2109.04340`: for every `d ≥ 1`, the minimum number of
open hemispheres covering `S^{d-1}` is `d + 1`. -/
theorem lem_hemicover {d : ℕ} (hd : 1 ≤ d) :
    IsLeast {k : ℕ | CoveredByOpenHemispheres k d} (d + 1) :=
  ⟨coveredByOpenHemispheres_add_one hd, fun _ hk ↦ add_one_le_of_coveredByOpenHemispheres hd hk⟩

/-! ### Continuity of Arc Length and Lower Bound (Theorem 1, `thm:lower`) -/

/-- For a continuous curve `γ` of bounded variation on `[a, b]`, the cumulative arc-length
function `t ↦ (eVariationOn γ (Icc a t)).toReal` is continuous on `[a, b]`. -/
theorem continuousOn_arcLength {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    ContinuousOn (fun t ↦ (eVariationOn γ (Icc a t)).toReal) (Icc a b) := by
  let s : ℝ → ℝ := fun t ↦ (eVariationOn γ (Icc a t)).toReal
  have hfin_sub : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b →
      eVariationOn γ (Icc u v) ≠ ∞ := fun hu hv ↦
    ne_top_of_le_ne_top hbv (eVariationOn.mono γ (Icc_subset_Icc hu.1 hv.2))
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hleft_cont : ContinuousWithinAt γ (Icc a b ∩ Iic x) x :=
    (hcont x hx).mono inter_subset_left
  have hright_cont : ContinuousWithinAt γ (Icc a b ∩ Ici x) x :=
    (hcont x hx).mono inter_subset_left
  have hleft_tend : Tendsto (fun y ↦ (eVariationOn γ (Icc a b ∩ Icc y x)).toReal)
      (𝓝[Icc a b] x) (𝓝 0) := by
    have h0 := hbv.tendsto_eVariationOn_Icc_zero_left hleft_cont
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have hright_tend : Tendsto (fun y ↦ (eVariationOn γ (Icc a b ∩ Icc x y)).toReal)
      (𝓝[Icc a b] x) (𝓝 0) := by
    have h0 := hbv.tendsto_eVariationOn_Icc_zero_right hright_cont
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have hsum_tend : Tendsto
      (fun y ↦ (eVariationOn γ (Icc a b ∩ Icc y x)).toReal +
        (eVariationOn γ (Icc a b ∩ Icc x y)).toReal)
      (𝓝[Icc a b] x) (𝓝 0) := by
    simpa using hleft_tend.add hright_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hsum_tend
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  rcases le_total y x with hyx | hxy
  · have hadd := eVariationOn.Icc_add_Icc γ (s := univ) hy.1 hyx (mem_univ _)
    simp only [univ_inter] at hadd
    have hsub_eq : s x - s y = (eVariationOn γ (Icc y x)).toReal := by
      have htoReal : (eVariationOn γ (Icc a x)).toReal =
          (eVariationOn γ (Icc a y)).toReal + (eVariationOn γ (Icc y x)).toReal := by
        rw [← hadd, ENNReal.toReal_add (hfin_sub (left_mem_Icc.mpr hab) hy) (hfin_sub hy hx)]
      dsimp only [s]
      linarith
    have hinter : Icc a b ∩ Icc y x = Icc y x := inter_eq_right.mpr (Icc_subset_Icc hy.1 hx.2)
    rw [abs_sub_comm, abs_of_nonneg (by rw [hsub_eq]; exact ENNReal.toReal_nonneg), hsub_eq,
      hinter]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · have hadd := eVariationOn.Icc_add_Icc γ (s := univ) hx.1 hxy (mem_univ _)
    simp only [univ_inter] at hadd
    have hsub_eq : s y - s x = (eVariationOn γ (Icc x y)).toReal := by
      have htoReal : (eVariationOn γ (Icc a y)).toReal =
          (eVariationOn γ (Icc a x)).toReal + (eVariationOn γ (Icc x y)).toReal := by
        rw [← hadd, ENNReal.toReal_add (hfin_sub (left_mem_Icc.mpr hab) hx) (hfin_sub hx hy)]
      dsimp only [s]
      linarith
    have hinter : Icc a b ∩ Icc x y = Icc x y := inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)
    rw [abs_of_nonneg (by rw [hsub_eq]; exact ENNReal.toReal_nonneg), hsub_eq, hinter]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Theorem 1 (`thm:lower`) of `arXiv:2109.04340`: any continuous curve in `ℝ^d` that inspects
the unit sphere `S^{d-1}` has arc length at least `2 * d`. -/
theorem thm_lower {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (Icc a b))
    (hinsp : InspectsSphere (γ '' Icc a b)) :
    ENNReal.ofReal (2 * (d : ℝ)) ≤ eVariationOn γ (Icc a b) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  by_cases htop : eVariationOn γ (Icc a b) = ∞
  · rw [htop]
    exact le_top
  have hbv : BoundedVariationOn γ (Icc a b) := htop
  let L : ℝ := (eVariationOn γ (Icc a b)).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : ENNReal.ofReal L = eVariationOn γ (Icc a b) := ENNReal.ofReal_toReal hbv
  rw [← hL_eq]
  apply ENNReal.ofReal_le_ofReal
  -- First show `0 < L` (a zero-length curve is constant, hence covered by `1` open hemisphere).
  have hL_pos : 0 < L := by
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
    · exfalso
      have hvar0 : eVariationOn γ (Icc a b) = 0 := by
        rw [← hL_eq, ← hL0, ENNReal.ofReal_zero]
      obtain ⟨u, hu_norm, hu_sub⟩ :=
        exists_openHemisphere_of_closedBall hd (γ a) le_rfl zero_lt_one
      have himg_sub : γ '' Icc a b ⊆ Metric.closedBall (γ a) 0 := by
        rintro _ ⟨t, ht, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hed0 : edist (γ t) (γ a) = 0 :=
          (eVariationOn.eq_zero_iff γ).mp hvar0 t ht a (left_mem_Icc.mpr hab)
        have hdist0 : dist (γ t) (γ a) = 0 := by
          rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist, hed0, ENNReal.toReal_zero]
        rw [← dist_eq_norm, hdist0]
      have hcov1 : CoveredByOpenHemispheres 1 d := by
        rw [coveredByOpenHemispheres_iff]
        refine ⟨fun _ ↦ u, fun _ ↦ hu_norm, fun p hp ↦ ?_⟩
        refine mem_iUnion.mpr ⟨0, hu_sub ⟨hp, (hinsp.setSees hp).mono himg_sub⟩⟩
      have hge := add_one_le_of_coveredByOpenHemispheres hd hcov1
      omega
    · exact hLpos
  -- Now prove `2 * d ≤ L` by contradiction using `δ = (L / d + 2) / 2 ∈ (0, 2)`.
  by_contra hlt
  push Not at hlt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let δ : ℝ := (L / (d : ℝ) + 2) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < L / (d : ℝ) := div_pos hL_pos hd_pos
    simp only [δ]; linarith
  have hδ_lt2 : δ < 2 := by
    have hLd : L / (d : ℝ) < 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
    simp only [δ]; linarith
  have hLd_lt_δ : L / (d : ℝ) < δ := by
    have hLd : L / (d : ℝ) < 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
    simp only [δ]; linarith
  let n : ℕ := Nat.ceil (L / δ)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (div_pos hL_pos hδ_pos)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hL_le_nδ : L ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (L / δ))
  have hstep_le : L / (n : ℝ) ≤ δ := (div_le_iff₀ hn_pos_real).mpr (by linarith)
  have hn_le_d : n ≤ d := by
    rw [Nat.ceil_le]
    have hmul : L < δ * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hLd_lt_δ
    exact ((div_lt_iff₀ hδ_pos).mpr (by linarith)).le
  -- Choose `n` arc-length midpoints `m i ∈ [a, b]` so `B̄(γ (m i), δ / 2)` covers `γ '' [a, b]`.
  let s : ℝ → ℝ := fun t ↦ (eVariationOn γ (Icc a t)).toReal
  have hs_cont : ContinuousOn s (Icc a b) := continuousOn_arcLength hab hcont hbv
  have hs_a : s a = 0 := by simp [s]
  have hs_b : s b = L := rfl
  have hex_mid : ∀ i : Fin n, ∃ m ∈ Icc a b, s m = ((i : ℝ) + 1 / 2) * (L / (n : ℝ)) := by
    intro i
    have hval_mem : ((i : ℝ) + 1 / 2) * (L / (n : ℝ)) ∈ Icc (s a) (s b) := by
      rw [hs_a, hs_b, mem_Icc]
      have hi_lt : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      have h1 : 0 ≤ ((i : ℝ) + 1 / 2) * (L / (n : ℝ)) := by positivity
      have h2 : ((i : ℝ) + 1 / 2) * (L / (n : ℝ)) ≤ (n : ℝ) * (L / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hL_pos.le hn_pos_real.le)
      rw [mul_div_cancel₀ L hn_pos_real.ne'] at h2
      exact ⟨h1, h2⟩
    exact intermediate_value_Icc hab hs_cont hval_mem
  choose m hm_mem hm_val using hex_mid
  have hdist_le_s : ∀ {t1 t2 : ℝ}, t1 ∈ Icc a b → t2 ∈ Icc a b →
      dist (γ t1) (γ t2) ≤ |s t1 - s t2| := by
    intro t1 t2 ht1 ht2
    have hfin : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → eVariationOn γ (Icc u v) ≠ ∞ :=
      fun hu hv ↦ ne_top_of_le_ne_top hbv (eVariationOn.mono γ (Icc_subset_Icc hu.1 hv.2))
    rcases le_total t1 t2 with h12 | h21
    · have hadd := eVariationOn.Icc_add_Icc γ (s := univ) ht1.1 h12 (mem_univ _)
      simp only [univ_inter] at hadd
      have hsub : s t2 - s t1 = (eVariationOn γ (Icc t1 t2)).toReal := by
        have ht := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add (hfin (left_mem_Icc.mpr hab) ht1) (hfin ht1 ht2)] at ht
        dsimp only [s]
        linarith
      have hdist : dist (γ t1) (γ t2) ≤ (eVariationOn γ (Icc t1 t2)).toReal :=
        BoundedVariationOn.dist_le (hfin ht1 ht2) (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
      rw [abs_sub_comm, abs_of_nonneg (by rw [hsub]; exact ENNReal.toReal_nonneg), hsub]
      exact hdist
    · have hadd := eVariationOn.Icc_add_Icc γ (s := univ) ht2.1 h21 (mem_univ _)
      simp only [univ_inter] at hadd
      have hsub : s t1 - s t2 = (eVariationOn γ (Icc t2 t1)).toReal := by
        have ht := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add (hfin (left_mem_Icc.mpr hab) ht2) (hfin ht2 ht1)] at ht
        dsimp only [s]
        linarith
      have hdist : dist (γ t1) (γ t2) ≤ (eVariationOn γ (Icc t2 t1)).toReal :=
        BoundedVariationOn.dist_le (hfin ht2 ht1) (right_mem_Icc.mpr h21) (left_mem_Icc.mpr h21)
      rw [abs_of_nonneg (by rw [hsub]; exact ENNReal.toReal_nonneg), hsub]
      exact hdist
  have hcover_balls : γ '' Icc a b ⊆ ⋃ i : Fin n, Metric.closedBall (γ (m i)) (δ / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    have hst_nonneg : 0 ≤ s t := ENNReal.toReal_nonneg
    have hst_le_L : s t ≤ L :=
      ENNReal.toReal_mono hbv (eVariationOn.mono γ (Icc_subset_Icc_right ht.2))
    let q : ℝ := s t / (L / (n : ℝ))
    have hstep_pos : 0 < L / (n : ℝ) := div_pos hL_pos hn_pos_real
    have hq_nonneg : 0 ≤ q := div_nonneg hst_nonneg hstep_pos.le
    have hq_le_n : q ≤ (n : ℝ) := by
      simp only [q]
      rw [div_le_iff₀ hstep_pos, mul_div_cancel₀ L hn_pos_real.ne']
      exact hst_le_L
    let idxNat : ℕ := min (n - 1) (Nat.floor q)
    have hidx_lt : idxNat < n := by omega
    let i : Fin n := ⟨idxNat, hidx_lt⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [Metric.mem_closedBall]
    have hq_close : |q - ((i : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hfl : Nat.floor q ≤ n - 1
      · have hidx_eq : (i : ℝ) = (Nat.floor q : ℝ) := by
          simp only [i, idxNat, min_eq_right hfl]
        rw [hidx_eq, abs_le]
        have hlo : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_nonneg
        have hhi : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
        constructor <;> linarith
      · have hge : n ≤ Nat.floor q := by omega
        have hmin : min (n - 1) (Nat.floor q) = n - 1 := min_eq_left (by omega)
        have hidx_eq : (i : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          simp only [i, idxNat, hmin]
        have hq_ge_n : (n : ℝ) ≤ q := le_trans (by exact_mod_cast hge) (Nat.floor_le hq_nonneg)
        have hq_eq_n : q = (n : ℝ) := le_antisymm hq_le_n hq_ge_n
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
        rw [hq_eq_n, hidx_eq, hn1, abs_le]
        constructor <;> linarith
    have hs_diff : |s t - s (m i)| ≤ δ / 2 := by
      rw [hm_val i]
      have hst_eq : s t = q * (L / (n : ℝ)) := (div_mul_cancel₀ (s t) hstep_pos.ne').symm
      rw [hst_eq, ← sub_mul, abs_mul, abs_of_pos hstep_pos]
      calc
        |q - ((i : ℝ) + 1 / 2)| * (L / (n : ℝ)) ≤ (1 / 2) * (L / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_close hstep_pos.le
        _ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_left hstep_le (by norm_num)
        _ = δ / 2 := by ring
    exact (hdist_le_s ht (hm_mem i)).trans hs_diff
  -- Each ball of radius `δ / 2 < 1` fits in an open hemisphere; `n` hemispheres cover `S^{d-1}`.
  have hex_hemi : ∀ i : Fin n, ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        SetSees (Metric.closedBall (γ (m i)) (δ / 2)) p} ⊆ openHemisphere u := fun i ↦
    exists_openHemisphere_of_closedBall hd (γ (m i)) (by linarith) (by linarith)
  choose poles hpoles_norm hpoles_sub using hex_hemi
  have hcov_n : CoveredByOpenHemispheres n d := by
    rw [coveredByOpenHemispheres_iff]
    refine ⟨poles, hpoles_norm, fun p hp ↦ ?_⟩
    obtain ⟨x, hx_img, hsee_x⟩ := setSees_iff.mp (hinsp.setSees hp)
    obtain ⟨i, hx_ball⟩ := mem_iUnion.mp (hcover_balls hx_img)
    exact mem_iUnion.mpr ⟨i, hpoles_sub i ⟨hp, setSees_iff.mpr ⟨x, hx_ball, hsee_x⟩⟩⟩
  have hge := add_one_le_of_coveredByOpenHemispheres hd hcov_n
  omega

/-- Specialization of Theorem 1 (`thm:lower`) to curves parametrized on `[0, 1]`. -/
theorem thm_lower_unit_interval {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hinsp : InspectsSphere (γ '' Icc 0 1)) :
    ENNReal.ofReal (2 * (d : ℝ)) ≤ eVariationOn γ (Icc 0 1) :=
  thm_lower zero_le_one hcont hinsp

/-! ### Impossibility for Codimension `≥ 2` Affine Subspaces (Section 1, `main.tex:94`) -/

/-- Section 1 observation (`main.tex:94`): if `𝒯` contains all nonempty affine subspaces of
dimension `d' ≤ d - 2` (i.e. `d' + 2 ≤ d`), then no search strategy achieves a constant
competitive ratio, even for fixed `d`. -/
theorem no_constant_competitive_ratio_codim_ge_two {d d' : ℕ} (hd : d' + 2 ≤ d)
    {𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒯 : ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
      Module.finrank ℝ S.direction = d' →
      (S : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝒯)
    (ζ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ¬ IsCompetitiveFor 𝒯 ζ c := by
  intro hcomp
  rcases isCompetitiveFor_iff.mp hcomp with ⟨hcont, -, α, hα, hbound⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i1 1
  -- Build a `d'`-dimensional subspace `W` vanishing on coordinates `i0, i1`.
  let basis : Fin d' → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ EuclideanSpace.single ⟨j.val + 2, by omega⟩ 1
  have hbasis_li : LinearIndependent ℝ basis := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord := congrFun (congrArg WithLp.ofLp hg) ⟨j.val + 2, by omega⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single j] at hcoord
    · simpa [basis] using hcoord
    · intro k _ hkj
      have hne : (⟨j.val + 2, by omega⟩ : Fin d) ≠ ⟨k.val + 2, by omega⟩ := by
        intro h
        exact hkj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      simp [basis, hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (range basis)
  have hW_dim : Module.finrank ℝ W = d' := by
    simpa [W] using finrank_span_eq_card hbasis_li
  have hW_zero : ∀ w ∈ W, w i0 = 0 ∧ w i1 = 0 := by
    let Z : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {x | x i0 = 0 ∧ x i1 = 0}
        add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        zero_mem' := ⟨by simp, by simp⟩
        smul_mem' := fun r _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
    have hle : W ≤ Z := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have h0 : i0 ≠ ⟨j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      have h1 : i1 ≠ ⟨j.val + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      exact ⟨by simp [basis, h0], by simp [basis, h1]⟩
    exact fun w hw ↦ hle hw
  have hW_closed : IsClosed (W : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional W
  -- Choose grid size `m` large enough that `(m^2 - 1) / (2 * m) > max c 0 + α`.
  let B : ℝ := max c 0 + α
  have hB_nonneg : 0 ≤ B := add_nonneg (le_max_right c 0) hα
  let m : ℕ := Nat.ceil (2 * B + 2) + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  -- Grid points `p g` in `[0, 1/2]^2` (hence `‖p g‖ ≤ 1`) and translates `S g = p g + W`.
  let p : Fin m × Fin m → EuclideanSpace ℝ (Fin d) := fun g ↦
    ((g.1 : ℝ) / (2 * (m : ℝ))) • e0 + ((g.2 : ℝ) / (2 * (m : ℝ))) • e1
  let S : Fin m × Fin m → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun g ↦ AffineSubspace.mk' (p g) W
  have hS_closed : ∀ g, IsClosed (S g : Set (EuclideanSpace ℝ (Fin d))) := fun g ↦ by
    have hpre : (S g : Set (EuclideanSpace ℝ (Fin d))) =
        (fun x ↦ x - p g) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp [S, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    rw [hpre]
    exact hW_closed.preimage (continuous_id.sub continuous_const)
  have hS_coords : ∀ g (x : EuclideanSpace ℝ (Fin d)), x ∈ (S g : Set _) →
      x i0 = (g.1 : ℝ) / (2 * (m : ℝ)) ∧ x i1 = (g.2 : ℝ) / (2 * (m : ℝ)) := by
    intro g x hx
    have hw : x - p g ∈ W := by
      simpa [S, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] using hx
    have ⟨hw0, hw1⟩ := hW_zero (x - p g) hw
    have hp0 : p g i0 = (g.1 : ℝ) / (2 * (m : ℝ)) := by simp [p, e0, e1, hi01]
    have hp1 : p g i1 = (g.2 : ℝ) / (2 * (m : ℝ)) := by simp [p, e0, e1, hi01.symm]
    simp only [PiLp.sub_apply, sub_eq_zero] at hw0 hw1
    exact ⟨hw0.trans hp0, hw1.trans hp1⟩
  have hS_dist : ∀ g, Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (S g : Set _) ≤ 1 := fun g ↦ by
    have hpg_mem : p g ∈ (S g : Set (EuclideanSpace ℝ (Fin d))) := by simp [S]
    calc
      Metric.infDist 0 (S g : Set _) ≤ dist 0 (p g) := Metric.infDist_le_dist_of_mem hpg_mem
      _ = ‖p g‖ := dist_zero_left _
      _ ≤ ‖((g.1 : ℝ) / (2 * (m : ℝ))) • e0‖ + ‖((g.2 : ℝ) / (2 * (m : ℝ))) • e1‖ :=
            norm_add_le _ _
      _ = (g.1 : ℝ) / (2 * (m : ℝ)) + (g.2 : ℝ) / (2 * (m : ℝ)) := by
            have h1 : 0 ≤ (g.1 : ℝ) / (2 * (m : ℝ)) := div_nonneg (Nat.cast_nonneg _) h2m_pos.le
            have h2 : 0 ≤ (g.2 : ℝ) / (2 * (m : ℝ)) := div_nonneg (Nat.cast_nonneg _) h2m_pos.le
            have he0_norm : ‖e0‖ = 1 := by simp [e0]
            have he1_norm : ‖e1‖ = 1 := by simp [e1]
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, he0_norm,
              he1_norm, mul_one, mul_one]
      _ ≤ 1 / 2 + 1 / 2 := by
            have h1 : (g.1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ h2m_pos two_pos]
              have hlt : (g.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast g.1.isLt.le
              linarith
            have h2 : (g.2 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ h2m_pos two_pos]
              have hlt : (g.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast g.2.isLt.le
              linarith
            linarith
      _ = 1 := by norm_num
  have hS_sep : ∀ {g₁ g₂ : Fin m × Fin m}, g₁ ≠ g₂ →
      ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ (S g₁ : Set _) → y ∈ (S g₂ : Set _) →
      1 / (2 * (m : ℝ)) ≤ dist x y := by
    intro g₁ g₂ hne x y hx hy
    have ⟨hx0, hx1⟩ := hS_coords g₁ x hx
    have ⟨hy0, hy1⟩ := hS_coords g₂ y hy
    rw [dist_eq_norm]
    by_cases hfst : g₁.1 ≠ g₂.1
    · have h1 : (1 : ℝ) ≤ |(g₁.1 : ℝ) - (g₂.1 : ℝ)| := by
        have hval : g₁.1.val ≠ g₂.1.val := fun h ↦ hfst (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have hle : (g₁.1 : ℝ) + 1 ≤ (g₂.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : (g₂.1 : ℝ) + 1 ≤ (g₁.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      calc
        1 / (2 * (m : ℝ)) ≤ |(g₁.1 : ℝ) - (g₂.1 : ℝ)| / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_right h1 h2m_pos.le
        _ = |x i0 - y i0| := by
          rw [hx0, hy0, ← sub_div, abs_div, abs_of_pos h2m_pos]
        _ = ‖(x - y) i0‖ := by simp [PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ i0
    · push Not at hfst
      have hsnd : g₁.2 ≠ g₂.2 := fun h ↦ hne (Prod.ext hfst h)
      have h1 : (1 : ℝ) ≤ |(g₁.2 : ℝ) - (g₂.2 : ℝ)| := by
        have hval : g₁.2.val ≠ g₂.2.val := fun h ↦ hsnd (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have hle : (g₁.2 : ℝ) + 1 ≤ (g₂.2 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : (g₂.2 : ℝ) + 1 ≤ (g₁.2 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      calc
        1 / (2 * (m : ℝ)) ≤ |(g₁.2 : ℝ) - (g₂.2 : ℝ)| / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_right h1 h2m_pos.le
        _ = |x i1 - y i1| := by
          rw [hx1, hy1, ← sub_div, abs_div, abs_of_pos h2m_pos]
        _ = ‖(x - y) i1‖ := by simp [PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ i1
  -- Every `S g` is visited with hitting time `t g` and prefix arc length at most `B`.
  have hS_hit : ∀ g : Fin m × Fin m,
      0 ≤ hittingTime ζ (S g : Set _) ∧
      ζ (hittingTime ζ (S g : Set _)) ∈ (S g : Set _) ∧
      eVariationOn ζ (Icc 0 (hittingTime ζ (S g : Set _))) ≤ ENNReal.ofReal B := fun g ↦ by
    have hmem : (S g : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝒯 :=
      h𝒯 (S g) ⟨p g, by simp [S]⟩ (by rw [AffineSubspace.direction_mk']; exact hW_dim)
    obtain ⟨hvis, hlen⟩ := hbound (S g : Set _) hmem
    obtain ⟨ht0, htmem⟩ := hittingTime_mem_of_isClosed hcont (hS_closed g) hvis
    refine ⟨ht0, htmem, hlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hd0 : 0 ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (S g : Set _) :=
      Metric.infDist_nonneg
    have hd1 := hS_dist g
    have hc_le : c * Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (S g : Set _) ≤ max c 0 := by
      calc
        c * Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (S g : Set _)
            ≤ max c 0 * Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (S g : Set _) :=
          mul_le_mul_of_nonneg_right (le_max_left c 0) hd0
        _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left hd1 (le_max_right c 0)
        _ = max c 0 := mul_one _
    simp only [B]
    linarith
  -- Sort the `N = m * m` hitting times into a monotone sequence and sum the pairwise separations.
  let N : ℕ := m * m
  have hN_ge : 4 ≤ N := by
    have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm_ge2 hm_ge2
    simpa [N] using this
  let idx : Fin N → Fin m × Fin m := finProdFinEquiv.symm
  let f : Fin N → ℝ := fun k ↦ hittingTime ζ (S (idx k) : Set _)
  let σ : Equiv.Perm (Fin N) := Tuple.sort f
  have hσ_mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let Tmax : ℝ := f (σ lastIdx)
  let u : ℕ → ℝ := fun k ↦ if h : k < N then f (σ ⟨k, h⟩) else Tmax
  have hu_mono : Monotone u := by
    intro a b hab
    dsimp only [u]
    split_ifs with ha hb hb
    · exact hσ_mono (Fin.mk_le_mk.mpr hab)
    · exact hσ_mono (Fin.mk_le_mk.mpr (by omega))
    · omega
    · exact le_rfl
  have hu_mem : ∀ k, u k ∈ Icc 0 Tmax := fun k ↦ by
    dsimp only [u]
    split_ifs with hk
    · exact ⟨(hS_hit (idx (σ ⟨k, hk⟩))).1, hσ_mono (Fin.mk_le_mk.mpr (by omega))⟩
    · exact ⟨(hS_hit (idx (σ lastIdx))).1, le_rfl⟩
  have hvar_sum : ∑ k ∈ Finset.range (N - 1), edist (ζ (u (k + 1))) (ζ (u k)) ≤
      ENNReal.ofReal B :=
    (eVariationOn.sum_le (f := ζ) hu_mono hu_mem).trans (hS_hit (idx (σ lastIdx))).2.2
  have hstep_ge : ∀ k ∈ Finset.range (N - 1),
      ENNReal.ofReal (1 / (2 * (m : ℝ))) ≤ edist (ζ (u (k + 1))) (ζ (u k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : k + 1 < N := by omega
    have hk0 : k < N := by omega
    have hu1 : u (k + 1) = f (σ ⟨k + 1, hk1⟩) := by simp [u, hk1]
    have hu0 : u k = f (σ ⟨k, hk0⟩) := by simp [u, hk0]
    rw [hu1, hu0, edist_dist]
    have hne : idx (σ ⟨k + 1, hk1⟩) ≠ idx (σ ⟨k, hk0⟩) := by
      intro heq
      have hfin : (⟨k + 1, hk1⟩ : Fin N) = ⟨k, hk0⟩ :=
        σ.injective (finProdFinEquiv.symm.injective heq)
      have := congrArg Fin.val hfin
      simp at this
    exact ENNReal.ofReal_le_ofReal (hS_sep hne (hS_hit _).2.1 (hS_hit _).2.1)
  have hlow : ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ)))) ≤ ENNReal.ofReal B := by
    calc
      ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ))))
          = ((N - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (m : ℝ))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _k ∈ Finset.range (N - 1), ENNReal.ofReal (1 / (2 * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (N - 1), edist (ζ (u (k + 1))) (ζ (u k)) :=
            Finset.sum_le_sum hstep_ge
      _ ≤ ENNReal.ofReal B := hvar_sum
  have hreal : ((N - 1 : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp hlow
  have hNsub : ((N - 1 : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp [N]
  have hm_ge_ceil : 2 * B + 2 + 2 ≤ (m : ℝ) := by
    have hceil : 2 * B + 2 ≤ (Nat.ceil (2 * B + 2) : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (Nat.ceil (2 * B + 2) : ℝ) + 2 := by simp [m]
    linarith
  have hmul : (m : ℝ) * (m : ℝ) - 1 ≤ B * (2 * (m : ℝ)) := by
    rw [hNsub, mul_one_div, div_le_iff₀ h2m_pos] at hreal
    exact hreal
  nlinarith

end Papers.arxiv_2109_04340

end
