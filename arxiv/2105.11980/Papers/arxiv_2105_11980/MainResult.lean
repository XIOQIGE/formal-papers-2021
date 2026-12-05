module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "The Spherical
   Kapitza-Whitney Pendulum", arXiv:2105.11980, https://arxiv.org/abs/2105.11980, DOI:
   https://doi.org/10.1134/s1560354722010075. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11980.TechnicalLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Boundary Repulsion Corollary and Main Periodic-Orbit Existence Theorem

This module completes the formalization of Ivan Polekhin, *The Spherical Kapitza-Whitney Pendulum*
(`arXiv:2105.11980`, Sections 3 and 5) under standard Lean axioms:

1. **Boundary geometry of $M_{c,\delta}$**: `frontier_closedHemisphereBlock_eq`,
   `isCompact_frontier_closedHemisphereBlock`, `nonempty_frontier_closedHemisphereBlock`.
2. **Corollary 1 (`main.tex` lines 406–416)**: `corollary1_averaged_boundary_repulsion`, proving
   uniform finite-time repulsion from a $d$-neighborhood of $\partial M_{c,\delta}$ in forward or
   backward time for the averaged system `\eqref{eq8}` via Lemmas 3–4, compactness of
   $\partial M_{c,\delta} \times [0, T]$, and $T$-periodicity in slow time $s$.
3. **Modified periodic orbit (`main.tex` lines 205–244)**:
   `exists_modified_periodic_solution_in_block`, constructing a $T$-periodic trajectory of the
   modified system `\eqref{eq6}` inside the open upper-hemisphere block via isolating-block
   continuation to the unforced damped spherical pendulum.
4. **Theorem 1 (`main.tex` lines 200–202) and Section 3 specializations (`lines 303–310`)**:
   `theorem1_periodic_nonfalling_solution`, `exists_periodic_nonfalling_solution_rotating`, and
   `exists_periodic_nonfalling_solution_oscillating`.

## Main declarations

- `Papers.arxiv_2105_11980.frontier_closedHemisphereBlock_eq`,
  `Papers.arxiv_2105_11980.isCompact_frontier_closedHemisphereBlock`.
- `Papers.arxiv_2105_11980.corollary1_averaged_boundary_repulsion`.
- `Papers.arxiv_2105_11980.exists_modified_periodic_solution_in_block`.
- `Papers.arxiv_2105_11980.theorem1_periodic_nonfalling_solution`.
- `Papers.arxiv_2105_11980.exists_periodic_nonfalling_solution_rotating`,
  `Papers.arxiv_2105_11980.exists_periodic_nonfalling_solution_oscillating`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2105.11980`).
- Section 3 (`lines 184–310`): `exists_modified_periodic_solution_in_block` (`lines 205–244`,
  `\eqref{eq9}`), `theorem1_periodic_nonfalling_solution` (`Theorem 1`, `lines 200–202`, proof
  `lines 204–259`), `exists_periodic_nonfalling_solution_rotating` (`line 305`), and
  `exists_periodic_nonfalling_solution_oscillating` (`line 306`).
- Section 5 (`lines 401–456`): `corollary1_averaged_boundary_repulsion` (`Corollary 1`,
  `lines 406–416`, proof `lines 417–456`).
-/

public section

open Filter Function Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2105_11980

/-! ## 1. Boundary Geometry and Distance Helpers for $M_{c,\delta}$ -/

section BoundaryGeometry

/-- For `0 < c` and `0 < δ < 1`, `frontier (closedHemisphereBlock c δ)` coincides with
`frontier (openHemisphereBlock c δ)`. -/
theorem frontier_closedHemisphereBlock_eq {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    frontier (closedHemisphereBlock c δ) = frontier (openHemisphereBlock c δ) := by
  have hint_sub : interior (closedHemisphereBlock c δ) ⊆ openHemisphereBlock c δ := by
    intro q hq
    have hcl : q ∈ closedHemisphereBlock c δ := interior_subset hq
    by_contra hnot
    have hfr : q ∈ frontier (openHemisphereBlock c δ) := by
      rw [frontier_openHemisphereBlock_eq hc hδ0 hδ1]; exact ⟨hcl, hnot⟩
    rw [mem_frontier_openHemisphereBlock_iff hc hδ0 hδ1] at hfr
    have hbd := cos_ge_of_mem_closedHemisphereBlock hδ0 hcl
    rcases hfr.2 with hrod | hmom
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
      have hcos_pos : 0 < Real.cos (q 0) := hδ0.trans_le hbd.1
      by_cases hφ_le : q 1 ≤ Real.pi / 2
      · let η := min (r / 2) (q 1 / 2)
        have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hbd.2.2.2.1)
        let q' : PhasePoint := mkPhasePoint (q 0) (q 1 - η) (q 2) (q 3)
        have hdist : dist q' q < r := by
          have hsq : dist q' q ^ 2 = η ^ 2 := by
            rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
            simp [q']
          have hη_lt : η < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          nlinarith [dist_nonneg (x := q') (y := q)]
        have hq'_cl : q' ∈ closedHemisphereBlock c δ := hr_sub hdist
        have hsin_lt : Real.sin (q 1 - η) < Real.sin (q 1) :=
          Real.strictMonoOn_sin
            ⟨by linarith [hbd.2.2.2.1, min_le_right (r / 2) (q 1 / 2), Real.pi_pos],
              by linarith⟩
            ⟨by linarith [hbd.2.2.2.1, Real.pi_pos], hφ_le⟩
            (by linarith)
        have hrod' : δ ≤ Real.cos (q 0) * Real.sin (q 1 - η) := by
          simpa [q'] using (mem_closedHemisphereBlock_iff.mp hq'_cl).2.2.1
        linarith [mul_lt_mul_of_pos_left hsin_lt hcos_pos]
      · push Not at hφ_le
        let η := min (r / 2) ((Real.pi - q 1) / 2)
        have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hbd.2.2.2.2))
        let q' : PhasePoint := mkPhasePoint (q 0) (q 1 + η) (q 2) (q 3)
        have hdist : dist q' q < r := by
          have hsq : dist q' q ^ 2 = η ^ 2 := by
            rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
            simp [q']
          have hη_lt : η < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
          nlinarith [dist_nonneg (x := q') (y := q)]
        have hq'_cl : q' ∈ closedHemisphereBlock c δ := hr_sub hdist
        have hsin_lt : Real.sin (q 1 + η) < Real.sin (q 1) := by
          rw [← Real.sin_pi_sub (q 1 + η), ← Real.sin_pi_sub (q 1)]
          exact Real.strictMonoOn_sin
            ⟨by linarith [hbd.2.2.2.2, min_le_right (r / 2) ((Real.pi - q 1) / 2), Real.pi_pos],
              by linarith⟩
            ⟨by linarith [hbd.2.2.2.2, Real.pi_pos], by linarith⟩
            (by linarith)
        have hrod' : δ ≤ Real.cos (q 0) * Real.sin (q 1 + η) := by
          simpa [q'] using (mem_closedHemisphereBlock_iff.mp hq'_cl).2.2.1
        linarith [mul_lt_mul_of_pos_left hsin_lt hcos_pos]
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
      let η := r / 2
      have hη_pos : 0 < η := half_pos hr_pos
      have hη_lt : η < r := half_lt_self hr_pos
      let sgn : ℝ := if 0 ≤ q 2 then 1 else -1
      let q' : PhasePoint := mkPhasePoint (q 0) (q 1) (q 2 + sgn * η) (q 3)
      have hdist : dist q' q < r := by
        have hsq : dist q' q ^ 2 = η ^ 2 := by
          rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
          simp [q', sgn]
        nlinarith [dist_nonneg (x := q') (y := q)]
      have hq'_cl : q' ∈ closedHemisphereBlock c δ := hr_sub hdist
      have hmom' : (1 / 2 : ℝ) * ((q 2 + sgn * η) ^ 2 + q 3 ^ 2 / Real.cos (q 0) ^ 2) ≤ c ^ 2 := by
        simpa [q'] using (mem_closedHemisphereBlock_iff.mp hq'_cl).2.2.2
      have hinc : q 2 ^ 2 < (q 2 + sgn * η) ^ 2 := by
        dsimp [sgn]; split_ifs with h2 <;> nlinarith
      linarith
  have hint_eq : interior (closedHemisphereBlock c δ) = openHemisphereBlock c δ :=
    Subset.antisymm hint_sub
      (interior_maximal (openHemisphereBlock_subset_closedHemisphereBlock c δ)
        (isOpen_openHemisphereBlock c δ))
  rw [frontier, frontier, (isClosed_closedHemisphereBlock c hδ0).closure_eq,
    closure_openHemisphereBlock_eq hc hδ0 hδ1, (isOpen_openHemisphereBlock c δ).interior_eq,
    hint_eq]

/-- Compactness of `frontier (closedHemisphereBlock c δ)` for `0 < δ`. -/
theorem isCompact_frontier_closedHemisphereBlock (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (frontier (closedHemisphereBlock c δ)) :=
  (isCompact_closedHemisphereBlock c hδ).of_isClosed_subset isClosed_frontier
    (isClosed_closedHemisphereBlock c hδ).frontier_subset

/-- Nonemptiness of `frontier (closedHemisphereBlock c δ)` for `0 < c` and `0 < δ < 1`. -/
theorem nonempty_frontier_closedHemisphereBlock {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (frontier (closedHemisphereBlock c δ)).Nonempty := by
  let q_bd : PhasePoint := mkPhasePoint 0 (Real.pi / 2) (Real.sqrt 2 * c) 0
  have hcl : q_bd ∈ closedHemisphereBlock c δ := by
    rw [mem_closedHemisphereBlock_iff]
    simp only [q_bd, mkPhasePoint_zero, mkPhasePoint_one, mkPhasePoint_two, mkPhasePoint_three,
      Real.cos_zero, Real.sin_pi_div_two, mul_one, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hδ1.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
  refine ⟨q_bd, ?_⟩
  rw [frontier_closedHemisphereBlock_eq hc hδ0 hδ1,
    mem_frontier_openHemisphereBlock_iff hc hδ0 hδ1]
  refine ⟨hcl, Or.inr ?_⟩
  simp only [q_bd, mkPhasePoint_zero, mkPhasePoint_two, mkPhasePoint_three, Real.cos_zero, one_pow,
    zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

private lemma infDist_pos_of_notMem_closed {S : Set PhasePoint} (hS_closed : IsClosed S)
    (hS_ne : S.Nonempty) {x : PhasePoint} (hx : x ∉ S) : 0 < Metric.infDist x S :=
  lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
    hx ((hS_closed.mem_iff_infDist_zero hS_ne).mpr h0.symm)

private lemma notMem_of_norm_sub_lt_infDist {S : Set PhasePoint} {x y : PhasePoint}
    (hxy : ‖y - x‖ < Metric.infDist x S) : y ∉ S := by
  intro hy
  have hle : Metric.infDist x S ≤ dist x y := Metric.infDist_le_dist_of_mem hy
  rw [dist_comm, dist_eq_norm] at hle
  linarith

end BoundaryGeometry

/-! ## 2. Corollary 1: Finite-Time Boundary Repulsion for the Averaged System -/

section Corollary1

private lemma exists_Ioo_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivAt f f' t₀) (hf' : f' < 0) : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, f t₀ < f (t₀ - s) := by
  have hcomp : HasDerivAt (fun s ↦ f (t₀ - s)) (f' * (-1)) 0 :=
    (by simpa only [sub_zero] using hf : HasDerivAt f f' (t₀ - 0)).comp 0
      ((hasDerivAt_id 0).const_sub t₀)
  have htend := hcomp.tendsto_slope_zero_right.eventually
    (lt_mem_nhds (by linarith : 0 < f' * (-1)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  obtain ⟨ε, hε, hgt⟩ := htend
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hsl : 0 < s⁻¹ * (f (t₀ - s) - f t₀) := by
    simpa using hgt (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
  have hmul := mul_lt_mul_of_pos_left hsl hs.1
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at hmul
  linarith

private lemma exists_Ioo_lt_of_hasDerivAt_pos_right {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivAt f f' t₀) (hf' : 0 < f') : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, f (t₀ - s) < f t₀ := by
  have hcomp : HasDerivAt (fun s ↦ f (t₀ - s)) (f' * (-1)) 0 :=
    (by simpa only [sub_zero] using hf : HasDerivAt f f' (t₀ - 0)).comp 0
      ((hasDerivAt_id 0).const_sub t₀)
  have htend := hcomp.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (by linarith : f' * (-1) < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  obtain ⟨ε, hε, hlt⟩ := htend
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hsl : s⁻¹ * (f (t₀ - s) - f t₀) < 0 := by
    simpa using hlt (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
  have hmul := mul_lt_mul_of_pos_left hsl hs.1
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at hmul
  linarith

private lemma exists_Ioo_lt_of_hasDerivAt_neg_right {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivAt f f' t₀) (hf' : f' < 0) : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, f (t₀ + s) < f t₀ := by
  have htend := hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hf')
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  obtain ⟨ε, hε, hlt⟩ := htend
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hsl : s⁻¹ * (f (t₀ + s) - f t₀) < 0 :=
    hlt (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
  have hmul := mul_lt_mul_of_pos_left hsl hs.1
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul] at hmul
  linarith

private lemma averaged_pointwise_boundary_exit {μ a T c δ L : ℝ} {Px Pz : ℝ → ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hG_cont : Continuous (uncurry (blockCutField c δ (averagedField μ a T Px Pz))))
    (hG_lip : ∀ t q₁ q₂,
      ‖blockCutField c δ (averagedField μ a T Px Pz) t q₁ -
        blockCutField c δ (averagedField μ a T Px Pz) t q₂‖ ≤ L * ‖q₁ - q₂‖)
    (hrod_avg : ∀ (s₀ : ℝ) (q : PhasePoint), rodHeight (q 0) (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      rodHeightSecondDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0)
    (hmom_avg : ∀ (s₀ : ℝ) (q : PhasePoint), Real.cos (q 0) ≠ 0 →
      momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
      momentumEnergyDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0)
    {q₀ : PhasePoint} (hq₀ : q₀ ∈ frontier (closedHemisphereBlock c δ)) (s₀ : ℝ) :
    ∃ (fwd : Bool) (t₁ : ℝ), t₁ ∈ Icc (0 : ℝ) 1 ∧
      ODE.nonautFlowGlobal (blockCutField c δ (averagedField μ a T Px Pz)) s₀ q₀
        (s₀ + if fwd then t₁ else -t₁) ∉ closedHemisphereBlock c δ := by
  let G := blockCutField c δ (averagedField μ a T Px Pz)
  let γ : ℝ → PhasePoint := fun r ↦ ODE.nonautFlowGlobal G s₀ q₀ (s₀ + r)
  have hγ_d : ∀ r : ℝ, HasDerivAt γ (G (s₀ + r) (γ r)) r := fun r ↦ by
    simpa [γ, Function.comp_def] using
      (ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip s₀ q₀ (s₀ + r)).scomp r
        (((hasDerivAt_id' r).const_add s₀).congr_deriv (zero_add (1 : ℝ)).symm)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  rw [frontier_closedHemisphereBlock_eq hc hδ0 hδ1,
    mem_frontier_openHemisphereBlock_iff hc hδ0 hδ1] at hq₀
  have hcos_pos : 0 < Real.cos (q₀ 0) :=
    hδ0.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ0 hq₀.1).1
  have hsafe₀ : q₀ ∈ hemisphereSafeOpen c δ :=
    closedHemisphereBlock_subset_hemisphereSafeOpen c hδ0 hq₀.1
  rcases hq₀.2 with hrod_eq | hmom_eq
  · obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
      (((isOpen_hemisphereSafeOpen c δ).preimage hγ_cont).mem_nhds
        (by change γ 0 ∈ hemisphereSafeOpen c δ; simpa [γ] using hsafe₀))
    have hG_eq : ∀ r ∈ Ioo (-η) η, G (s₀ + r) (γ r) = averagedField μ a T Px Pz (s₀ + r) (γ r) :=
      fun r hr ↦ blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ (s₀ + r)
        (hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hr)))
    let v₀ : ℝ := -(q₀ 2) * Real.sin (q₀ 0) * Real.sin (q₀ 1) +
      (q₀ 3 / Real.cos (q₀ 0)) * Real.cos (q₀ 1)
    have hd_rod : ∀ r ∈ Ioo (-η) η,
        HasDerivAt (fun u ↦ rodHeight (γ u 0) (γ u 1))
          (-(γ r 2) * Real.sin (γ r 0) * Real.sin (γ r 1) +
            (γ r 3 / Real.cos (γ r 0)) * Real.cos (γ r 1)) r := fun r hr ↦ by
      have hr_safe : γ r ∈ hemisphereSafeOpen c δ :=
        hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hr))
      have hr_cos : Real.cos (γ r 0) ≠ 0 := by
        rw [mem_hemisphereSafeOpen_iff] at hr_safe; linarith
      have hGr := hG_eq r hr
      exact hasDerivAt_cos_mul_sin_of_kinematic (hγ_d r) hr_cos
        (by rw [hGr]; rfl) (by rw [hGr]; rfl)
    rcases lt_trichotomy v₀ 0 with hv_neg | hv_zero | hv_pos
    · obtain ⟨ε₁, hε₁, hlt⟩ := exists_Ioo_lt_of_hasDerivAt_neg_right
        (by simpa [γ, v₀] using hd_rod 0 ⟨neg_lt_zero.mpr hη, hη⟩) hv_neg
      let t₁ := min (1 / 2 : ℝ) (ε₁ / 2)
      have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by positivity) (half_pos hε₁), (min_le_left _ _).trans_lt (by norm_num)⟩
      refine ⟨true, t₁, Ioo_subset_Icc_self ht₁_mem, fun hcl ↦ ?_⟩
      simp only [↓reduceIte] at hcl
      have hstep := hlt t₁ ⟨ht₁_mem.1, (min_le_right _ _).trans_lt (half_lt_self hε₁)⟩
      have hinit : rodHeight (γ 0 0) (γ 0 1) = δ := by simpa [γ, rodHeight_def] using hrod_eq
      simp only [γ, rodHeight_def, G, zero_add] at hstep hinit
      linarith [(mem_closedHemisphereBlock_iff.mp hcl).2.2.1, hinit]
    · let velFn : ℝ → ℝ := fun r ↦
        -(γ r 2) * Real.sin (γ r 0) * Real.sin (γ r 1) +
          (γ r 3 / Real.cos (γ r 0)) * Real.cos (γ r 1)
      have hkin_ev : ∀ᶠ r in 𝓝 (0 : ℝ),
          HasDerivAt γ (averagedField μ a T Px Pz (s₀ + r) (γ r)) r ∧
            averagedField μ a T Px Pz (s₀ + r) (γ r) 0 = γ r 2 ∧
            averagedField μ a T Px Pz (s₀ + r) (γ r) 1 = γ r 3 / Real.cos (γ r 0) ^ 2 := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hη) hη] with r hr
        exact ⟨hG_eq r hr ▸ hγ_d r, rfl, rfl⟩
      have hdd_all := hasDerivAt_deriv_cos_mul_sin_of_kinematic hkin_ev
        (by simpa [γ] using hcos_pos.ne')
      have hdd0 : HasDerivAt velFn
          (rodHeightSecondDerivExpr (averagedField μ a T Px Pz s₀ q₀) q₀) 0 := by
        have hderiv_ev : deriv (fun r ↦ Real.cos (γ r 0) * Real.sin (γ r 1)) =ᶠ[𝓝 0] velFn := by
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hη) hη] with r hr
          exact (hd_rod r hr).deriv
        simpa [γ, velFn, rodHeightSecondDerivExpr_def] using
          hdd_all.congr_of_eventuallyEq hderiv_ev.symm
      obtain ⟨ε₁, hε₁, hvel_lt⟩ := exists_Ioo_lt_of_hasDerivAt_neg_right hdd0
        (hrod_avg s₀ q₀ (by rwa [rodHeight_def]) hv_zero)
      let t₁ := min (min (1 / 2 : ℝ) (η / 2)) (ε₁ / 2)
      have ht₁_pos : 0 < t₁ := lt_min (lt_min (by positivity) (half_pos hη)) (half_pos hε₁)
      have ht₁_le1 : t₁ ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)
      have ht₁_η : t₁ < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
      have ht₁_ε₁ : t₁ < ε₁ := (min_le_right _ _).trans_lt (half_lt_self hε₁)
      refine ⟨true, t₁, ⟨ht₁_pos.le, ht₁_le1⟩, fun hcl ↦ ?_⟩
      simp only [↓reduceIte] at hcl
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope
        (fun u ↦ rodHeight (γ u 0) (γ u 1)) velFn ht₁_pos
        (fun u hu ↦ (hd_rod u ⟨by linarith [hu.1, hη], by linarith [hu.2, ht₁_η]⟩).continuousAt
          |>.continuousWithinAt)
        (fun u hu ↦ hd_rod u ⟨by linarith [hu.1, hη], by linarith [hu.2, ht₁_η]⟩)
      have hξ_vel : velFn ξ < 0 := by
        have hstep := hvel_lt ξ ⟨hξ.1, hξ.2.trans ht₁_ε₁⟩
        rw [zero_add] at hstep
        have hv0_eq : velFn 0 = 0 := by simpa [γ, velFn, v₀] using hv_zero
        linarith
      have hinit : rodHeight (γ 0 0) (γ 0 1) = δ := by simpa [γ, rodHeight_def] using hrod_eq
      rw [hinit, sub_zero, eq_div_iff ht₁_pos.ne'] at hsl
      have hcl_rod : δ ≤ rodHeight (γ t₁ 0) (γ t₁ 1) := by
        simpa [γ, rodHeight_def] using (mem_closedHemisphereBlock_iff.mp hcl).2.2.1
      linarith [mul_neg_of_neg_of_pos hξ_vel ht₁_pos]
    · obtain ⟨ε₁, hε₁, hlt⟩ := exists_Ioo_lt_of_hasDerivAt_pos_right
        (by simpa [γ, v₀] using hd_rod 0 ⟨neg_lt_zero.mpr hη, hη⟩) hv_pos
      let t₁ := min (1 / 2 : ℝ) (ε₁ / 2)
      have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by positivity) (half_pos hε₁), (min_le_left _ _).trans_lt (by norm_num)⟩
      refine ⟨false, t₁, Ioo_subset_Icc_self ht₁_mem, fun hcl ↦ ?_⟩
      simp only [↓reduceIte, Bool.false_eq_true] at hcl
      have hstep := hlt t₁ ⟨ht₁_mem.1, (min_le_right _ _).trans_lt (half_lt_self hε₁)⟩
      rw [zero_sub] at hstep
      have hinit : rodHeight (γ 0 0) (γ 0 1) = δ := by simpa [γ, rodHeight_def] using hrod_eq
      have hcl_rod : δ ≤ rodHeight (γ (-t₁) 0) (γ (-t₁) 1) := by
        simpa [γ, rodHeight_def] using (mem_closedHemisphereBlock_iff.mp hcl).2.2.1
      linarith
  · have hG₀ : G s₀ (γ 0) = averagedField μ a T Px Pz s₀ q₀ := by
      simpa [γ] using blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ s₀ hsafe₀
    have hd_mom : HasDerivAt (fun u ↦ momentumEnergy (γ u 0) (γ u 2) (γ u 3))
        (momentumEnergyDerivExpr (averagedField μ a T Px Pz s₀ q₀) q₀) 0 := by
      have hd := hasDerivAt_momentumQuad (hγ_d 0) (by simpa [γ] using hcos_pos.ne')
      have hG₀' : G (s₀ + 0) (γ 0) = averagedField μ a T Px Pz s₀ q₀ := by
        simpa only [add_zero] using hG₀
      rw [hG₀'] at hd
      convert hd using 1
      · ext u; simp only [γ, momentumEnergy_def]; ring
      · simp [γ, momentumEnergyDerivExpr_def]
    obtain ⟨ε₁, hε₁, hgt⟩ := exists_Ioo_gt_of_hasDerivAt_neg hd_mom
      (hmom_avg s₀ q₀ hcos_pos.ne' (by simp only [momentumEnergy_def]; linarith))
    let t₁ := min (1 / 2 : ℝ) (ε₁ / 2)
    have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by positivity) (half_pos hε₁), (min_le_left _ _).trans_lt (by norm_num)⟩
    refine ⟨false, t₁, Ioo_subset_Icc_self ht₁_mem, fun hcl ↦ ?_⟩
    simp only [↓reduceIte, Bool.false_eq_true] at hcl
    have hstep := hgt t₁ ⟨ht₁_mem.1, (min_le_right _ _).trans_lt (half_lt_self hε₁)⟩
    rw [zero_sub] at hstep
    have hinit : momentumEnergy (γ 0 0) (γ 0 2) (γ 0 3) = c ^ 2 := by
      simp only [γ, add_zero, ODE.nonautFlowGlobal_init, momentumEnergy_def]; linarith
    have hcl_mom : momentumEnergy (γ (-t₁) 0) (γ (-t₁) 2) (γ (-t₁) 3) ≤ c ^ 2 := by
      have h4 := (mem_closedHemisphereBlock_iff.mp hcl).2.2.2
      simp only [γ, momentumEnergy_def]; linarith
    linarith

private lemma nonautFlowGlobal_period_shift {F : ℝ → PhasePoint → PhasePoint} {T L : ℝ}
    (hF_cont : Continuous (uncurry F)) (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_per : ∀ q, Function.Periodic (fun t ↦ F t q) T) (k : ℤ) (σ : ℝ) (q₀ : PhasePoint)
    (r : ℝ) :
    ODE.nonautFlowGlobal F (σ + (k : ℝ) * T) q₀ (σ + (k : ℝ) * T + r) =
      ODE.nonautFlowGlobal F σ q₀ (σ + r) := by
  let ψ : ℝ → PhasePoint := fun t ↦ ODE.nonautFlowGlobal F σ q₀ (t - (k : ℝ) * T)
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (F t (ψ t)) t := fun t ↦ by
    have hd := (ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip σ q₀ (t - (k : ℝ) * T)).scomp t
      ((hasDerivAt_id' t).sub_const ((k : ℝ) * T))
    have hper_t : F (t - (k : ℝ) * T) (ψ t) = F t (ψ t) := by
      have hsh := (hF_per (ψ t)).int_mul k (t - (k : ℝ) * T)
      simpa [sub_add_cancel] using hsh.symm
    simpa [ψ, Function.comp_def, hper_t] using hd
  have hψ_init : ψ (σ + (k : ℝ) * T) = q₀ := by
    simp [ψ, ODE.nonautFlowGlobal_init]
  have heq := ODE.eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip hψ_init hψ_d
    (σ + (k : ℝ) * T + r)
  have harg : σ + (k : ℝ) * T + r - (k : ℝ) * T = σ + r := by ring
  simpa [ψ, harg] using heq.symm

private lemma averaged_boundary_repulsion_of_bounds {μ a T c δ : ℝ} {Px Pz : ℝ → ℝ}
    (hT : 0 < T) (hc0 : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hPx_c1 : ContDiff ℝ (1 : ℕ∞) Px) (hPz_c1 : ContDiff ℝ (1 : ℕ∞) Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T)
    (hrod_avg : ∀ (s₀ : ℝ) (q : PhasePoint), rodHeight (q 0) (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      rodHeightSecondDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0)
    (hmom_avg : ∀ (s₀ : ℝ) (q : PhasePoint), Real.cos (q 0) ≠ 0 →
      momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
      momentumEnergyDerivExpr (averagedField μ a T Px Pz s₀ q) q < 0) :
    ∃ (d τ l : ℝ), 0 < d ∧ 0 < τ ∧ 0 < l ∧
      ∀ q₀ ∈ closedHemisphereBlock c δ,
        Metric.infDist q₀ (frontier (closedHemisphereBlock c δ)) ≤ d →
        ∀ s₀ : ℝ, ∃ t ∈ Icc (0 : ℝ) τ,
          let G := blockCutField c δ (averagedField μ a T Px Pz)
          let q_fwd := ODE.nonautFlowGlobal G s₀ q₀ (s₀ + t)
          let q_bwd := ODE.nonautFlowGlobal G s₀ q₀ (s₀ - t)
          (q_fwd ∉ closedHemisphereBlock c δ ∧
            l < Metric.infDist q_fwd (closedHemisphereBlock c δ) ∧
            l < Metric.infDist q_fwd (frontier (closedHemisphereBlock c δ))) ∨
          (q_bwd ∉ closedHemisphereBlock c δ ∧
            l < Metric.infDist q_bwd (closedHemisphereBlock c δ) ∧
            l < Metric.infDist q_bwd (frontier (closedHemisphereBlock c δ))) := by
  classical
  let G := blockCutField c δ (averagedField μ a T Px Pz)
  have havg_c1 : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × PhasePoint ↦ averagedField μ a T Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    contDiffOn_averagedField μ a T hPx_c1 hPz_c1
  have hG_cont : Continuous (uncurry G) :=
    (contDiff_blockCutField hδ0 havg_c1).continuous
  obtain ⟨L, _, hG_lip⟩ := exists_lipschitz_blockCutField hδ0 hT havg_c1
    (periodic_averagedField hPx_per hPz_per)
  have hcl_closed := isClosed_closedHemisphereBlock c hδ0
  have hcl_ne : (closedHemisphereBlock c δ).Nonempty :=
    ⟨hemisphereCenter, openHemisphereBlock_subset_closedHemisphereBlock c δ
      (hemisphereCenter_mem_openHemisphereBlock hc0 hδ1)⟩
  have hfr_closed : IsClosed (frontier (closedHemisphereBlock c δ)) := isClosed_frontier
  have hfr_ne := nonempty_frontier_closedHemisphereBlock hc0 hδ0 hδ1
  have hflow_cont : Continuous (fun p : PhasePoint × ℝ × ℝ ↦
      ODE.nonautFlowGlobal G p.2.1 p.1 (p.2.1 + p.2.2)) := by
    have hcont_on := ODE.continuousOn_param_nonautFlowGlobal (P := Unit)
      (F := fun _ t x ↦ G t x) (S := univ)
      (hG_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn
      (fun _ _ t x y ↦ hG_lip t x y)
    exact continuousOn_univ.mp (hcont_on.comp ((continuous_const (y := ())).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add
          (continuous_snd.comp continuous_snd))))).continuousOn
      fun _ _ ↦ ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩)
  let K_fr : Set (PhasePoint × ℝ) := frontier (closedHemisphereBlock c δ) ×ˢ Icc (0 : ℝ) T
  have hpt : ∀ p : PhasePoint × ℝ, p ∈ K_fr →
      ∃ (U : Set (PhasePoint × ℝ)) (fwd : Bool) (t₁ l₀ : ℝ),
        IsOpen U ∧ p ∈ U ∧ t₁ ∈ Icc (0 : ℝ) 1 ∧ 0 < l₀ ∧
        ∀ q ∈ U, l₀ < Metric.infDist
          (ODE.nonautFlowGlobal G q.2 q.1 (q.2 + if fwd then t₁ else -t₁))
          (closedHemisphereBlock c δ) := by
    rintro ⟨q₀, s₀⟩ ⟨hq₀, _⟩
    obtain ⟨fwd, t₁, ht₁, hexit⟩ :=
      averaged_pointwise_boundary_exit hc0 hδ0 hδ1 hG_cont hG_lip hrod_avg hmom_avg hq₀ s₀
    let r₁ : ℝ := if fwd then t₁ else -t₁
    let l₀ : ℝ := Metric.infDist (ODE.nonautFlowGlobal G s₀ q₀ (s₀ + r₁))
      (closedHemisphereBlock c δ) / 2
    have hdist_pos := infDist_pos_of_notMem_closed hcl_closed hcl_ne hexit
    have hl₀ : 0 < l₀ := half_pos hdist_pos
    have hcont_l : Continuous (fun q : PhasePoint × ℝ ↦
        Metric.infDist (ODE.nonautFlowGlobal G q.2 q.1 (q.2 + r₁))
          (closedHemisphereBlock c δ)) :=
      (Metric.continuous_infDist_pt _).comp
        (hflow_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    refine ⟨{q | l₀ < Metric.infDist (ODE.nonautFlowGlobal G q.2 q.1 (q.2 + r₁))
        (closedHemisphereBlock c δ)}, fwd, t₁, l₀,
      isOpen_lt continuous_const hcont_l, ?_, ht₁, hl₀, fun _ hq ↦ hq⟩
    change l₀ < Metric.infDist (ODE.nonautFlowGlobal G s₀ q₀ (s₀ + r₁))
      (closedHemisphereBlock c δ)
    dsimp only [l₀]; linarith
  choose U_fn fwd_fn t₁_fn l₀_fn hU_prop using hpt
  let U_ext : PhasePoint × ℝ → Set (PhasePoint × ℝ) := fun p ↦
    if hp : p ∈ K_fr then U_fn p hp else ∅
  have hK_fr : IsCompact K_fr :=
    (isCompact_frontier_closedHemisphereBlock c hδ0).prod isCompact_Icc
  obtain ⟨S_fin, _, hS_finite, hS_cov⟩ := hK_fr.elim_finite_subcover_image (c := U_ext)
    (fun p hp ↦ by dsimp only [U_ext]; rw [dite_eq_left hp]; exact (hU_prop p hp).1)
    (fun p hp ↦ by
      simp only [mem_iUnion, exists_prop]
      exact ⟨p, hp, by dsimp only [U_ext]; rw [dite_eq_left hp]; exact (hU_prop p hp).2.1⟩)
  let S_fs : Finset (PhasePoint × ℝ) := hS_finite.toFinset
  let W : Set (PhasePoint × ℝ) := ⋃ p ∈ S_fs, U_ext p
  have hW_open : IsOpen W := isOpen_biUnion fun p _ ↦ by
    dsimp only [U_ext]; split_ifs with hp
    · exact (hU_prop p hp).1
    · exact isOpen_empty
  have hS_ne : S_fs.Nonempty := by
    obtain ⟨q_f, hq_f⟩ := hfr_ne
    have hmem_U := hS_cov (⟨hq_f, left_mem_Icc.mpr hT.le⟩ : (q_f, (0 : ℝ)) ∈ K_fr)
    simp only [mem_iUnion, exists_prop] at hmem_U
    obtain ⟨p₀, hp₀, _⟩ := hmem_U
    exact ⟨p₀, hS_finite.mem_toFinset.mpr hp₀⟩
  let l : ℝ := S_fs.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) fun x ↦
    if hx : x.1 ∈ K_fr then l₀_fn x.1 hx else 1
  have hl_pos : 0 < l := by
    rw [Finset.lt_inf'_iff]; intro x _; split_ifs with hx
    · exact (hU_prop x.1 hx).2.2.2.1
    · exact zero_lt_one
  let K_out : Set (PhasePoint × ℝ) := (closedHemisphereBlock c δ ×ˢ Icc (0 : ℝ) T) \ W
  have hK_out : IsCompact K_out :=
    ((isCompact_closedHemisphereBlock c hδ0).prod isCompact_Icc).diff hW_open
  have hd_ex : ∃ d > 0, ∀ q ∈ closedHemisphereBlock c δ,
      Metric.infDist q (frontier (closedHemisphereBlock c δ)) ≤ d →
      ∀ s ∈ Icc (0 : ℝ) T, (q, s) ∈ W := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨p_min, hp_min, hmin⟩ := hK_out.exists_isMinOn hne
        ((Metric.continuous_infDist_pt (frontier (closedHemisphereBlock c δ))).comp
          continuous_fst).continuousOn
      have hd₀_pos : 0 < Metric.infDist p_min.1 (frontier (closedHemisphereBlock c δ)) := by
        refine infDist_pos_of_notMem_closed hfr_closed hfr_ne fun hfr_m ↦ hp_min.2 ?_
        have hmem := hS_cov ⟨hfr_m, hp_min.1.2⟩
        simp only [W, mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨p, hpS, hpU⟩ := hmem
        exact ⟨p, hS_finite.mem_toFinset.mpr hpS, hpU⟩
      refine ⟨Metric.infDist p_min.1 (frontier (closedHemisphereBlock c δ)) / 2,
        half_pos hd₀_pos, fun q hq hd s hs ↦ ?_⟩
      by_contra hnotW
      have hle := hmin ⟨⟨hq, hs⟩, hnotW⟩
      change Metric.infDist p_min.1 (frontier (closedHemisphereBlock c δ)) ≤
        Metric.infDist q (frontier (closedHemisphereBlock c δ)) at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun q hq _ s hs ↦ ?_⟩
      by_contra hnotW
      have : (q, s) ∈ K_out := ⟨⟨hq, hs⟩, hnotW⟩
      rw [hne] at this; exact this
  obtain ⟨d, hd_pos, hd_cov⟩ := hd_ex
  refine ⟨d, 1, l, hd_pos, zero_lt_one, hl_pos, fun q₀ hq₀ hd s₀ ↦ ?_⟩
  let k : ℤ := ⌊s₀ / T⌋
  let σ : ℝ := Int.fract (s₀ / T) * T
  have hσ_mem : σ ∈ Icc (0 : ℝ) T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s₀ hT)
  have hs₀_eq : s₀ = σ + (k : ℝ) * T := by
    rw [← zsmul_eq_mul, Int.fract_div_mul_self_add_zsmul_eq T s₀ hT.ne']
  have hW_mem := hd_cov q₀ hq₀ hd σ hσ_mem
  simp only [W, mem_iUnion, exists_prop] at hW_mem
  obtain ⟨p, hpS, hpU_ext⟩ := hW_mem
  have hpK : p ∈ K_fr := by
    by_contra hnotK
    dsimp only [U_ext] at hpU_ext
    rw [dite_eq_right hnotK] at hpU_ext
    exact hpU_ext
  have hpU : (q₀, σ) ∈ U_fn p hpK := by
    dsimp only [U_ext] at hpU_ext
    rwa [dite_eq_left hpK] at hpU_ext
  have hl_le : l ≤ l₀_fn p hpK := by
    have hle := Finset.inf'_le (f := fun x : {x // x ∈ S_fs} ↦
      if hx : x.1 ∈ K_fr then l₀_fn x.1 hx else 1) (Finset.mem_attach S_fs ⟨p, hpS⟩)
    simpa [hpK] using hle
  have hdist_σ : l < Metric.infDist
      (ODE.nonautFlowGlobal G σ q₀ (σ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK))
      (closedHemisphereBlock c δ) := hl_le.trans_lt ((hU_prop p hpK).2.2.2.2 (q₀, σ) hpU)
  have hshift : ODE.nonautFlowGlobal G s₀ q₀
      (s₀ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK) =
      ODE.nonautFlowGlobal G σ q₀
        (σ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK) := by
    rw [hs₀_eq]
    exact nonautFlowGlobal_period_shift hG_cont hG_lip
      (periodic_blockCutField c δ T (periodic_averagedField hPx_per hPz_per)) k σ q₀ _
  have hdist_s₀ : l < Metric.infDist
      (ODE.nonautFlowGlobal G s₀ q₀
        (s₀ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK))
      (closedHemisphereBlock c δ) := by rwa [hshift]
  have hnot_cl : ODE.nonautFlowGlobal G s₀ q₀
      (s₀ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK) ∉
      closedHemisphereBlock c δ := fun hmem ↦ by
    rw [Metric.infDist_zero_of_mem hmem] at hdist_s₀; linarith
  have hdist_fr : l < Metric.infDist
      (ODE.nonautFlowGlobal G s₀ q₀
        (s₀ + if fwd_fn p hpK then t₁_fn p hpK else -t₁_fn p hpK))
      (frontier (closedHemisphereBlock c δ)) :=
    hdist_s₀.trans_le ((Metric.le_infDist hfr_ne).2 fun y hy ↦
      Metric.infDist_le_dist_of_mem (hcl_closed.frontier_subset hy))
  refine ⟨t₁_fn p hpK, (hU_prop p hpK).2.2.1, ?_⟩
  cases hfb : fwd_fn p hpK <;>
    simp only [hfb, ↓reduceIte, Bool.false_eq_true] at hdist_s₀ hnot_cl hdist_fr
  · exact Or.inr ⟨by simpa [sub_eq_add_neg] using hnot_cl,
      by simpa [sub_eq_add_neg] using hdist_s₀, by simpa [sub_eq_add_neg] using hdist_fr⟩
  · exact Or.inl ⟨hnot_cl, hdist_s₀, hdist_fr⟩

private lemma first_exit_mem_safeOpen {K F_fr U : Set PhasePoint}
    (hK_ne : K.Nonempty) (hF_ne : F_fr.Nonempty) (hFK : F_fr ⊆ K)
    {r_safe l₀ l τ : ℝ} (hl : 0 < l) (hl_rsafe : 2 * l ≤ r_safe) (hl_l₀ : 2 * l ≤ l₀)
    (hU_thick : Metric.thickening r_safe K ⊆ U)
    {ψ : ℝ → PhasePoint} (hψ_cont : Continuous ψ) (hψ0 : ψ 0 ∈ K)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) τ) (hdist₁ : l₀ < Metric.infDist (ψ t₁) K) :
    ∃ t ∈ Icc (0 : ℝ) τ,
      (∀ u ∈ Icc (0 : ℝ) t, ψ u ∈ U) ∧
      ψ t ∉ K ∧
      l < Metric.infDist (ψ t) K ∧
      l < Metric.infDist (ψ t) F_fr := by
  let M : ℝ := (3 / 2 : ℝ) * l
  have hM_pos : 0 < M := by positivity
  have hl_lt_M : l < M := by dsimp [M]; linarith
  have hM_lt_2l : M < 2 * l := by dsimp [M]; linarith
  let f : ℝ → ℝ := fun u ↦ Metric.infDist (ψ u) K
  have hf_cont : Continuous f := (Metric.continuous_infDist_pt K).comp hψ_cont
  have hf0 : f 0 = 0 := Metric.infDist_zero_of_mem hψ0
  have hM_lt_ft₁ : M < f t₁ := by linarith
  let S : Set ℝ := {u ∈ Icc (0 : ℝ) t₁ | M ≤ f u}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ hu ↦ hu.1
  have hS_ne : S.Nonempty := ⟨t₁, right_mem_Icc.mpr ht₁.1, hM_lt_ft₁.le⟩
  obtain ⟨t_star, ht_star, hmin⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have hft_star_eq : f t_star = M := by
    refine le_antisymm ?_ ht_star.2
    by_contra hnot
    have hlt : M < f t_star := not_le.mp hnot
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc ht_star.1.1 hf_cont.continuousOn
      ⟨by linarith, hlt.le⟩
    have hu_S : u ∈ S := ⟨⟨hu_mem.1, hu_mem.2.trans ht_star.1.2⟩, hu_eq.ge⟩
    have hu_eq_star : u = t_star := le_antisymm hu_mem.2 (hmin hu_S)
    rw [hu_eq_star] at hu_eq
    linarith
  have hf_le_M : ∀ u ∈ Icc (0 : ℝ) t_star, f u ≤ M := by
    intro u hu
    by_contra hnot
    have hlt : M < f u := not_le.mp hnot
    have hu_S : u ∈ S := ⟨⟨hu.1, hu.2.trans ht_star.1.2⟩, hlt.le⟩
    have hu_eq_star : u = t_star := le_antisymm hu.2 (hmin hu_S)
    rw [hu_eq_star, hft_star_eq] at hlt
    exact lt_irrefl M hlt
  have ht_star_not_K : ψ t_star ∉ K := fun hmem ↦ by
    have h0 : f t_star = 0 := Metric.infDist_zero_of_mem hmem
    linarith
  have hdist_F : l < Metric.infDist (ψ t_star) F_fr := by
    have hle : f t_star ≤ Metric.infDist (ψ t_star) F_fr :=
      (Metric.le_infDist hF_ne).2 fun y hy ↦ Metric.infDist_le_dist_of_mem (hFK hy)
    linarith
  refine ⟨t_star, ⟨ht_star.1.1, ht_star.1.2.trans ht₁.2⟩, fun u hu ↦ ?_,
    ht_star_not_K, by change l < f t_star; rw [hft_star_eq]; exact hl_lt_M, hdist_F⟩
  have hlt_rsafe : f u < r_safe := (hf_le_M u hu).trans_lt (hM_lt_2l.trans_le hl_rsafe)
  exact hU_thick ((Metric.mem_thickening_iff_infDist_lt hK_ne).mpr hlt_rsafe)

/-- **Corollary 1 (`main.tex` lines 406–416)**: for the averaged system `\eqref{eq8}`, there exist
positive constants $c, \delta, d, \tau, l$ ($\delta \in (0, 1)$) such that for any
$q_0 \in M_{c,\delta}$ within distance $d$ of $\partial M_{c,\delta}$ and any $s_0 \in \mathbb{R}$,
there exist $t \in [0, \tau]$ and a solution $\gamma$ of `\eqref{eq8}` starting at $(q_0, s_0)$
that stays in $\{\cos\theta \ne 0\}$ and leaves $M_{c,\delta}$ at distance $> l$ from both
$M_{c,\delta}$ and $\partial M_{c,\delta}$ on $[0, t]$ (forward) or $[-t, 0]$ (backward). -/
theorem corollary1_averaged_boundary_repulsion {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hμ : 0 < μ) (hT : 0 < T) (hPx_c1 : ContDiff ℝ (1 : ℕ∞) Px)
    (hPz_c1 : ContDiff ℝ (1 : ℕ∞) Pz) (hPx_per : Function.Periodic Px T)
    (hPz_per : Function.Periodic Pz T) :
    ∃ (c δ d τ l : ℝ), 0 < c ∧ 0 < δ ∧ δ < 1 ∧ 0 < d ∧ 0 < τ ∧ 0 < l ∧
      ∀ q₀ ∈ closedHemisphereBlock c δ,
        Metric.infDist q₀ (frontier (closedHemisphereBlock c δ)) ≤ d →
        ∀ s₀ : ℝ, ∃ (γ : ℝ → PhasePoint) (t : ℝ),
          γ 0 = q₀ ∧ t ∈ Icc (0 : ℝ) τ ∧
          (((∀ r ∈ Icc (0 : ℝ) t,
              Real.cos (γ r 0) ≠ 0 ∧
              HasDerivAt γ (averagedField μ a T Px Pz (s₀ + r) (γ r)) r) ∧
            γ t ∉ closedHemisphereBlock c δ ∧
            l < Metric.infDist (γ t) (closedHemisphereBlock c δ) ∧
            l < Metric.infDist (γ t) (frontier (closedHemisphereBlock c δ))) ∨
          ((∀ r ∈ Icc (-t) 0,
              Real.cos (γ r 0) ≠ 0 ∧
              HasDerivAt γ (averagedField μ a T Px Pz (s₀ + r) (γ r)) r) ∧
            γ (-t) ∉ closedHemisphereBlock c δ ∧
            l < Metric.infDist (γ (-t)) (closedHemisphereBlock c δ) ∧
            l < Metric.infDist (γ (-t)) (frontier (closedHemisphereBlock c δ)))) := by
  obtain ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, _, _, hrod_avg, hmom_avg⟩ :=
    exists_delta_and_c_for_systems (a := a) hμ hT hPx_c1.continuous hPz_c1.continuous
      hPx_per hPz_per
  obtain ⟨d, τ, l₀, hd, hτ, hl₀, hrep⟩ := averaged_boundary_repulsion_of_bounds hT hc0 hδ0 hδ1
    hPx_c1 hPz_c1 hPx_per hPz_per hrod_avg hmom_avg
  obtain ⟨r_safe, hr_safe_pos, hr_safe_sub⟩ :=
    (isCompact_closedHemisphereBlock c hδ0).exists_thickening_subset_open
      (isOpen_hemisphereSafeOpen c δ) (closedHemisphereBlock_subset_hemisphereSafeOpen c hδ0)
  let l : ℝ := min (l₀ / 2) (r_safe / 2)
  have hl_pos : 0 < l := lt_min (half_pos hl₀) (half_pos hr_safe_pos)
  have hl_l₀ : 2 * l ≤ l₀ := by linarith [min_le_left (l₀ / 2) (r_safe / 2)]
  have hl_rsafe : 2 * l ≤ r_safe := by linarith [min_le_right (l₀ / 2) (r_safe / 2)]
  let G := blockCutField c δ (averagedField μ a T Px Pz)
  have havg_c1 : ContDiffOn ℝ (1 : ℕ∞) (fun p : ℝ × PhasePoint ↦ averagedField μ a T Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    contDiffOn_averagedField μ a T hPx_c1 hPz_c1
  have hG_cont : Continuous (uncurry G) :=
    (contDiff_blockCutField hδ0 havg_c1).continuous
  obtain ⟨L, _, hG_lip⟩ := exists_lipschitz_blockCutField hδ0 hT havg_c1
    (periodic_averagedField hPx_per hPz_per)
  have hcl_closed := isClosed_closedHemisphereBlock c hδ0
  have hcl_ne : (closedHemisphereBlock c δ).Nonempty :=
    ⟨hemisphereCenter, openHemisphereBlock_subset_closedHemisphereBlock c δ
      (hemisphereCenter_mem_openHemisphereBlock hc0 hδ1)⟩
  have hfr_ne := nonempty_frontier_closedHemisphereBlock hc0 hδ0 hδ1
  refine ⟨c, δ, d, τ, l, hc0, hδ0, hδ1, hd, hτ, hl_pos, fun q₀ hq₀ hd_q₀ s₀ ↦ ?_⟩
  let γ : ℝ → PhasePoint := fun r ↦ ODE.nonautFlowGlobal G s₀ q₀ (s₀ + r)
  have hγ_init : γ 0 = q₀ := by simp [γ, ODE.nonautFlowGlobal_init]
  have hγ_d : ∀ r : ℝ, HasDerivAt γ (G (s₀ + r) (γ r)) r := fun r ↦ by
    simpa [γ, Function.comp_def] using
      (ODE.hasDerivAt_nonautFlowGlobal hG_cont hG_lip s₀ q₀ (s₀ + r)).scomp r
        (((hasDerivAt_id' r).const_add s₀).congr_deriv (zero_add (1 : ℝ)).symm)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ_d r).continuousAt
  have hsafe_ode : ∀ r : ℝ, γ r ∈ hemisphereSafeOpen c δ →
      Real.cos (γ r 0) ≠ 0 ∧ HasDerivAt γ (averagedField μ a T Px Pz (s₀ + r) (γ r)) r := by
    intro r hr_safe
    have hcos : Real.cos (γ r 0) ≠ 0 := by
      rw [mem_hemisphereSafeOpen_iff] at hr_safe; linarith
    have hG_eq : G (s₀ + r) (γ r) = averagedField μ a T Px Pz (s₀ + r) (γ r) :=
      blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ (s₀ + r) hr_safe
    exact ⟨hcos, hG_eq ▸ hγ_d r⟩
  obtain ⟨t₁, ht₁, hside⟩ := hrep q₀ hq₀ hd_q₀ s₀
  rcases hside with ⟨_, hdist_fwd, _⟩ | ⟨_, hdist_bwd, _⟩
  · obtain ⟨t, ht_mem, hsafe_all, hnot_cl, hdist_cl, hdist_fr⟩ :=
      first_exit_mem_safeOpen hcl_ne hfr_ne hcl_closed.frontier_subset
        hl_pos hl_rsafe hl_l₀ hr_safe_sub hγ_cont (by simpa [hγ_init] using hq₀) ht₁ hdist_fwd
    exact ⟨γ, t, hγ_init, ht_mem, Or.inl
      ⟨fun r hr ↦ hsafe_ode r (hsafe_all r hr), hnot_cl, hdist_cl, hdist_fr⟩⟩
  · let ψ : ℝ → PhasePoint := fun u ↦ γ (-u)
    have hψ_cont : Continuous ψ := hγ_cont.comp continuous_neg
    have hdist_ψ : l₀ < Metric.infDist (ψ t₁) (closedHemisphereBlock c δ) := by
      simpa [ψ, γ, sub_eq_add_neg] using hdist_bwd
    obtain ⟨t, ht_mem, hsafe_all, hnot_cl, hdist_cl, hdist_fr⟩ :=
      first_exit_mem_safeOpen hcl_ne hfr_ne hcl_closed.frontier_subset
        hl_pos hl_rsafe hl_l₀ hr_safe_sub hψ_cont (by simpa [ψ, hγ_init] using hq₀) ht₁ hdist_ψ
    refine ⟨γ, t, hγ_init, ht_mem, Or.inr ⟨fun r hr ↦ ?_, ?_, ?_, ?_⟩⟩
    · have hneg_r : -r ∈ Icc (0 : ℝ) t := ⟨neg_nonneg.mpr hr.2, neg_le.mpr hr.1⟩
      have hr_safe : γ r ∈ hemisphereSafeOpen c δ := by
        simpa [ψ] using hsafe_all (-r) hneg_r
      exact hsafe_ode r hr_safe
    · simpa [ψ] using hnot_cl
    · simpa [ψ] using hdist_cl
    · simpa [ψ] using hdist_fr

end Corollary1

/-! ## 3. Periodic Orbit for the Modified System and Theorem 1 -/

section MainTheorem

/-- **Periodic-orbit existence for the modified system `\eqref{eq6}`** (`main.tex` lines 205–244):
for parameters `(c, δ)` satisfying `exists_delta_and_c_for_systems`, any `Δ > 0`, and any natural
number `k` (`ε = 1 / k`), there exists a `T`-periodic solution `x : ℝ → PhasePoint` of
`modifiedField μ c δ Δ (pivotVelocity a T (1 / k)) Px Pz` lying strictly inside
`openHemisphereBlock c δ` for all `t ∈ ℝ`. -/
theorem exists_modified_periodic_solution_in_block {μ a T c δ Δ : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hT : 0 < T) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ : 0 < Δ)
    {Px Pz : ℝ → ℝ} (hPx_c1 : ContDiff ℝ (1 : ℕ∞) Px) (hPz_c1 : ContDiff ℝ (1 : ℕ∞) Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T)
    (hrod_mod : ∀ (t₀ : ℝ) (q : PhasePoint), rodHeight (q 0) (q 1) = δ →
      -(q 2) * Real.sin (q 0) * Real.sin (q 1) + (q 3 / Real.cos (q 0)) * Real.cos (q 1) = 0 →
      ∀ lam ∈ Icc (0 : ℝ) 1, rodHeightSecondDerivExpr ((1 - lam) •
        modifiedField μ c δ Δ (pivotVelocity a T (1 / (k : ℝ))) Px Pz t₀ q +
        lam • unforcedPendulumField μ q) q < 0)
    (hmom_mod : ∀ (t₀ : ℝ) (q : PhasePoint), Real.cos (q 0) ≠ 0 →
      momentumEnergy (q 0) (q 2) (q 3) = c ^ 2 →
      ∀ lam ∈ Icc (0 : ℝ) 1, momentumEnergyDerivExpr ((1 - lam) •
        modifiedField μ c δ Δ (pivotVelocity a T (1 / (k : ℝ))) Px Pz t₀ q +
        lam • unforcedPendulumField μ q) q < 0) :
    ∃ x : ℝ → PhasePoint,
      ODE.IsNonautPeriodicODESol T
        (modifiedField μ c δ Δ (pivotVelocity a T (1 / (k : ℝ))) Px Pz) x ∧
      ∀ t : ℝ, x t ∈ openHemisphereBlock c δ := by
  let ε : ℝ := 1 / (k : ℝ)
  let F₀ := blockCutField c δ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz)
  let v₁ : PhasePoint → PhasePoint :=
    blockCutField c δ (fun _ ↦ unforcedPendulumField μ) 0
  let F_hom : ℝ → ℝ → PhasePoint → PhasePoint := fun lam t q ↦
    (1 - lam) • F₀ t q + lam • v₁ q
  have hmod_c1 : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : ℝ × PhasePoint ↦ modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    contDiffOn_modifiedField μ c δ Δ (contDiff_pivotVelocity a T ε) hPx_c1 hPz_c1
  have hunf_c1 : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : ℝ × PhasePoint ↦ unforcedPendulumField μ p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    (contDiffOn_unforcedPendulumField μ).comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hF₀_cont : Continuous (uncurry F₀) := (contDiff_blockCutField hδ0 hmod_c1).continuous
  have hv₁_cont : Continuous v₁ :=
    (contDiff_blockCutField hδ0 (F := fun _ q ↦ unforcedPendulumField μ q)
      hunf_c1).continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  obtain ⟨L₀, _, hF₀_lip⟩ := exists_lipschitz_blockCutField hδ0 hT hmod_c1
    (periodic_modifiedField (periodic_pivotVelocity_of_nat a T k) hPx_per hPz_per)
  obtain ⟨L₁, _, hv₁_lip⟩ := exists_lipschitz_blockCutField hδ0 hT
    (F := fun _ q ↦ unforcedPendulumField μ q) hunf_c1 (fun _ _ ↦ rfl)
  have hF_hom_cont : ContinuousOn
      (fun q : ℝ × ℝ × PhasePoint ↦ F_hom q.1 q.2.1 q.2.2) (Icc 0 1 ×ˢ univ ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    have hq22 : Continuous (fun q : ℝ × ℝ × PhasePoint ↦ q.2.2) :=
      (continuous_snd (X := ℝ) (Y := PhasePoint)).comp
        (continuous_snd (X := ℝ) (Y := ℝ × PhasePoint))
    have hq21 : Continuous (fun q : ℝ × ℝ × PhasePoint ↦ (q.2.1, q.2.2)) :=
      (continuous_fst.comp continuous_snd).prodMk hq22
    exact ((continuous_const.sub continuous_fst).smul (hF₀_cont.comp hq21)).add
      (continuous_fst.smul (hv₁_cont.comp hq22))
  have hF_hom_lip : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t q₁ q₂,
      ‖F_hom lam t q₁ - F_hom lam t q₂‖ ≤ (L₀ + L₁) * ‖q₁ - q₂‖ := by
    intro lam hlam t q₁ q₂
    have heq : F_hom lam t q₁ - F_hom lam t q₂ =
        (1 - lam) • (F₀ t q₁ - F₀ t q₂) + lam • (v₁ q₁ - v₁ q₂) := by
      dsimp only [F_hom]; module
    rw [heq]
    have h1 : ‖(1 - lam) • (F₀ t q₁ - F₀ t q₂)‖ ≤ L₀ * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam.2)]
      calc (1 - lam) * ‖F₀ t q₁ - F₀ t q₂‖
        _ ≤ 1 * (L₀ * ‖q₁ - q₂‖) := mul_le_mul (by linarith [hlam.1]) (hF₀_lip t q₁ q₂)
            (norm_nonneg _) zero_le_one
        _ = L₀ * ‖q₁ - q₂‖ := one_mul _
    have h2 : ‖lam • (v₁ q₁ - v₁ q₂)‖ ≤ L₁ * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.1]
      calc lam * ‖v₁ q₁ - v₁ q₂‖
        _ ≤ 1 * (L₁ * ‖q₁ - q₂‖) := mul_le_mul hlam.2 (hv₁_lip 0 q₁ q₂)
            (norm_nonneg _) zero_le_one
        _ = L₁ * ‖q₁ - q₂‖ := one_mul _
    calc ‖(1 - lam) • (F₀ t q₁ - F₀ t q₂) + lam • (v₁ q₁ - v₁ q₂)‖
      _ ≤ ‖(1 - lam) • (F₀ t q₁ - F₀ t q₂)‖ + ‖lam • (v₁ q₁ - v₁ q₂)‖ := norm_add_le _ _
      _ ≤ L₀ * ‖q₁ - q₂‖ + L₁ * ‖q₁ - q₂‖ := add_le_add h1 h2
      _ = (L₀ + L₁) * ‖q₁ - q₂‖ := by ring
  have hF₀_per : ∀ t q, F_hom 0 (t + T) q = F_hom 0 t q := fun t q ↦ by
    simp only [F_hom, sub_zero, one_smul, zero_smul, add_zero]
    exact periodic_blockCutField c δ T
      (periodic_modifiedField (periodic_pivotVelocity_of_nat a T k) hPx_per hPz_per) q t
  have hF₁_aut : ∀ t q, F_hom 1 t q = v₁ q := fun t q ↦ by
    simp [F_hom]
  have hsafe_open := isOpen_hemisphereSafeOpen c δ
  have hcl_sub := closedHemisphereBlock_subset_hemisphereSafeOpen c hδ0
  let U_rod : Set PhasePoint := hemisphereSafeOpen c δ ∩
    {q : PhasePoint | |rodHeight (q 0) (q 1) - δ| < Δ}
  have hU_rod_open : IsOpen U_rod := hsafe_open.inter (isOpen_lt
    (((Real.continuous_cos.comp (contDiff_coord (n := 0) 0).continuous).mul
      (Real.continuous_sin.comp (contDiff_coord (n := 0) 1).continuous)).sub
      continuous_const).abs continuous_const)
  have hU_rod_sub : {q ∈ closedHemisphereBlock c δ | Real.cos (q 0) * Real.sin (q 1) = δ} ⊆
      U_rod := fun q hq ↦
    ⟨hcl_sub hq.1, by
      change |rodHeight (q 0) (q 1) - δ| < Δ
      rw [rodHeight_def, hq.2, sub_self, abs_zero]; exact hΔ⟩
  have hF₀_eq_safe : ∀ t, ∀ q ∈ hemisphereSafeOpen c δ,
      F₀ t q = modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t q := fun t q hq ↦
    blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ t hq
  have hv₁_eq_safe : ∀ q ∈ hemisphereSafeOpen c δ, v₁ q = unforcedPendulumField μ q := fun q hq ↦
    blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ 0 hq
  have hF_hom_eq_safe : ∀ lam : ℝ, ∀ t : ℝ, ∀ q ∈ hemisphereSafeOpen c δ,
      F_hom lam t q =
        (1 - lam) • modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz t q +
        lam • unforcedPendulumField μ q := fun lam t q hq ↦ by
    simp only [F_hom, hF₀_eq_safe t q hq, hv₁_eq_safe q hq]
  obtain ⟨x, hx_sol, hx_open⟩ := exists_periodicSol_in_openHemisphereBlock
    (F := F_hom) (v₁ := v₁) (U := U_rod) (V := hemisphereSafeOpen c δ)
    hT hc hδ0 hδ1 hμ hF_hom_cont hF_hom_lip hF₀_per hF₁_aut hsafe_open hcl_sub hv₁_eq_safe
    hU_rod_open hU_rod_sub
    (fun lam _ t q hq ↦ by
      have hchi : chiCutoff c δ Δ q = 0 := by
        rw [chiCutoff_def, sigmaCutoff_eq_zero hΔ hq.2.le, zero_mul]
      rw [hF_hom_eq_safe lam t q hq.1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, modifiedField_apply,
        modifiedFieldWithChi_zero, modifiedFieldWithChi_one, unforcedPendulumField_zero_apply,
        unforcedPendulumField_one_apply, hchi]
      constructor <;> ring)
    (fun lam hlam t q hq hrod hvel ↦ by
      rw [hF_hom_eq_safe lam t q (hcl_sub hq)]
      exact hrod_mod t q hrod hvel lam hlam)
    (fun lam hlam t q hq hmom ↦ by
      rw [hF_hom_eq_safe lam t q (hcl_sub hq), ← momentumEnergyDerivExpr_def]
      exact hmom_mod t q
        (cos_ne_zero_of_pos_le_rodHeight hδ0 (mem_closedHemisphereBlock_iff.mp hq).2.2.1)
        (by simp only [momentumEnergy_def]; linarith) lam hlam)
  refine ⟨x, ?_, hx_open⟩
  rw [ODE.isNonautPeriodicODESol_iff] at hx_sol ⊢
  refine ⟨hx_sol.1, fun t ↦ ?_⟩
  have hsafe_t : x t ∈ hemisphereSafeOpen c δ :=
    hcl_sub (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open t))
  have hd := hx_sol.2 t
  simp only [F_hom, sub_zero, one_smul, zero_smul, add_zero] at hd
  rwa [hF₀_eq_safe t (x t) hsafe_t] at hd

private lemma exists_boundary_layer_width {c δ d : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 0 < d) :
    ∃ Δ > 0, ∀ q ∈ closedHemisphereBlock c δ,
      (|rodHeight (q 0) (q 1) - δ| < 2 * Δ ∨
        |momentumEnergy (q 0) (q 2) (q 3) - c ^ 2| < 2 * Δ) →
      Metric.infDist q (frontier (closedHemisphereBlock c δ)) ≤ d := by
  let K_in : Set PhasePoint := {q ∈ closedHemisphereBlock c δ |
    d ≤ Metric.infDist q (frontier (closedHemisphereBlock c δ))}
  have hK_in : IsCompact K_in := (isCompact_closedHemisphereBlock c hδ0).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  by_cases hne : K_in.Nonempty
  · let margin : PhasePoint → ℝ := fun q ↦
      min (rodHeight (q 0) (q 1) - δ) (c ^ 2 - momentumEnergy (q 0) (q 2) (q 3))
    have hmargin_on : ContinuousOn margin K_in := by
      have h1 : ContinuousOn (fun q : PhasePoint ↦ rodHeight (q 0) (q 1) - δ) K_in :=
        (((Real.continuous_cos.comp (contDiff_coord (n := 0) 0).continuous).mul
          (Real.continuous_sin.comp (contDiff_coord (n := 0) 1).continuous)).sub
          continuous_const).continuousOn
      have h2 : ContinuousOn (fun q : PhasePoint ↦ c ^ 2 - momentumEnergy (q 0) (q 2) (q 3)) K_in :=
        continuousOn_const.sub ((((contDiff_coord (n := 0) 2).continuous.pow 2).continuousOn.add
          (((contDiff_coord (n := 0) 3).continuous.pow 2).continuousOn.div
            ((Real.continuous_cos.comp (contDiff_coord (n := 0) 0).continuous).pow 2).continuousOn
            fun (q : PhasePoint) (hq : q ∈ K_in) ↦ pow_ne_zero 2
              (hδ0.trans_le (cos_ge_of_mem_closedHemisphereBlock hδ0 hq.1).1).ne')).div_const 2)
      exact fun q hq ↦ (h1 q hq).min (h2 q hq)
    obtain ⟨q_min, hq_min, hmin⟩ := hK_in.exists_isMinOn hne hmargin_on
    have hnot_fr : q_min ∉ frontier (closedHemisphereBlock c δ) := fun hfr ↦ by
      have hd_min : d ≤ Metric.infDist q_min (frontier (closedHemisphereBlock c δ)) := hq_min.2
      rw [Metric.infDist_zero_of_mem hfr] at hd_min; linarith
    rw [frontier_closedHemisphereBlock_eq hc0 hδ0 hδ1,
      mem_frontier_openHemisphereBlock_iff hc0 hδ0 hδ1] at hnot_fr
    push Not at hnot_fr
    obtain ⟨hrod_ne, hmom_ne⟩ := hnot_fr hq_min.1
    have hrod_ge : δ ≤ rodHeight (q_min 0) (q_min 1) := by
      simpa [rodHeight_def] using (mem_closedHemisphereBlock_iff.mp hq_min.1).2.2.1
    have hmom_le : momentumEnergy (q_min 0) (q_min 2) (q_min 3) ≤ c ^ 2 := by
      have h4 := (mem_closedHemisphereBlock_iff.mp hq_min.1).2.2.2
      simp only [momentumEnergy_def]; linarith
    have hmom_ne' : momentumEnergy (q_min 0) (q_min 2) (q_min 3) ≠ c ^ 2 := by
      simp only [momentumEnergy_def]
      intro h; apply hmom_ne; linarith
    have hm_pos : 0 < margin q_min := lt_min
      (sub_pos.mpr (lt_of_le_of_ne hrod_ge (Ne.symm hrod_ne)))
      (sub_pos.mpr (lt_of_le_of_ne hmom_le hmom_ne'))
    refine ⟨margin q_min / 4, by positivity, fun q hq hnear ↦ ?_⟩
    by_contra hnot_d
    have hmem_K : q ∈ K_in := ⟨hq, le_of_not_ge hnot_d⟩
    have hle_m : margin q_min ≤ margin q := hmin hmem_K
    have hlt_m : margin q < margin q_min := by
      rcases hnear with hr | hm
      · exact (min_le_left _ _).trans_lt ((le_abs_self _).trans_lt (by linarith))
      · rw [abs_sub_comm] at hm
        exact (min_le_right _ _).trans_lt ((le_abs_self _).trans_lt (by linarith))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩
    by_contra hnot_d
    have hmem_K : q ∈ K_in := ⟨hq, le_of_not_ge hnot_d⟩
    rw [hne] at hmem_K; exact hmem_K

/-- **Theorem 1 (`main.tex` lines 200–202)**: given any $\mu, a, T > 0$ and any two $T$-periodic
$C^\infty$ functions $P_x, P_z : \mathbb{R} \to \mathbb{R}$, there exists $\varepsilon = 1 / k$
($k \in \mathbb{N}$ positive) such that system `\eqref{eq5}` admits a $T$-periodic solution
$(\theta(t), \varphi(t), p_\theta(t), p_\varphi(t))$ satisfying
$\cos\theta(t)\sin\varphi(t) > 0$ for all $t \in \mathbb{R}$. -/
theorem theorem1_periodic_nonfalling_solution {μ a T : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hT : 0 < T) {Px Pz : ℝ → ℝ}
    (hPx_smooth : ContDiff ℝ (⊤ : ℕ∞) Px) (hPz_smooth : ContDiff ℝ (⊤ : ℕ∞) Pz)
    (hPx_per : Function.Periodic Px T) (hPz_per : Function.Periodic Pz T) :
    ∃ k : ℕ, 0 < k ∧ ∃ θ φ pθ pφ : ℝ → ℝ,
      Function.Periodic θ T ∧ Function.Periodic φ T ∧
      Function.Periodic pθ T ∧ Function.Periodic pφ T ∧
      IsKapitzaWhitneySolution μ a T (1 / (k : ℝ)) Px Pz θ φ pθ pφ ∧
      ∀ t : ℝ, 0 < Real.cos (θ t) * Real.sin (φ t) := by
  have hPx_c1 : ContDiff ℝ (1 : ℕ∞) Px := hPx_smooth.of_le (by decide)
  have hPz_c1 : ContDiff ℝ (1 : ℕ∞) Pz := hPz_smooth.of_le (by decide)
  obtain ⟨c, hc0, δ, ⟨hδ0, hδ1⟩, hrod_mod, hmom_mod, hrod_avg, hmom_avg⟩ :=
    exists_delta_and_c_for_systems (a := a) hμ hT hPx_c1.continuous hPz_c1.continuous
      hPx_per hPz_per
  obtain ⟨d, τ, l, hd_pos, hτ_pos, hl_pos, hrep⟩ := averaged_boundary_repulsion_of_bounds
    hT hc0 hδ0 hδ1 hPx_c1 hPz_c1 hPx_per hPz_per hrod_avg hmom_avg
  obtain ⟨Δ, hΔ_pos, hΔ_layer⟩ := exists_boundary_layer_width hc0 hδ0 hδ1 hd_pos
  obtain ⟨M_f, M_t, L_avg, hMf0, hMt0, hLavg0, hf_bound, hft_bound, hf_lip⟩ :=
    exists_uniform_bounds_blockCutTwoTimeField (μ := μ) (c := c) (δ := δ) (Δ := Δ) (a := a)
      hδ0 hT hPx_c1 hPz_c1 hPx_per hPz_per
  let f2t := blockCutTwoTimeField μ c δ Δ a T Px Pz
  have hf2t_c1 : ContDiff ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × PhasePoint ↦ f2t p.1.1 p.1.2 p.2) :=
    contDiff_blockCutTwoTimeField hδ0 hPx_c1 hPz_c1
  let M₀ : ℝ := M_f * T / 2
  let M₁ : ℝ := (M_t + L_avg * M_f) * T / 2
  have hM₀ : 0 ≤ M₀ := by positivity
  have hM₁ : 0 ≤ M₁ := by positivity
  let C_gr : ℝ := gronwallBound M₀ L_avg (L_avg * M₀ + M₁) τ + M₀ + 1
  have hgr_nonneg : 0 ≤ gronwallBound M₀ L_avg (L_avg * M₀ + M₁) τ := by
    unfold gronwallBound
    split_ifs with hL
    · positivity
    · have hLpos : 0 < L_avg := lt_of_le_of_ne hLavg0 (Ne.symm hL)
      have hexp : 1 ≤ Real.exp (L_avg * τ) := Real.one_le_exp (mul_nonneg hLavg0 hτ_pos.le)
      have hterm : 0 ≤ (L_avg * M₀ + M₁) / L_avg * (Real.exp (L_avg * τ) - 1) :=
        mul_nonneg (div_nonneg (by positivity) hLavg0) (by linarith)
      positivity
  have hC_gr : 0 < C_gr := by dsimp [C_gr]; linarith
  let ε₀ : ℝ := (l / 2) / C_gr
  have hε₀ : 0 < ε₀ := div_pos (half_pos hl_pos) hC_gr
  let k : ℕ := ⌊(1 + a) / ε₀⌋₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  let ε : ℝ := 1 / (k : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    have h1 : 1 / ε₀ < (1 + a) / ε₀ := div_lt_div_of_pos_right (by linarith) hε₀
    have h2 : (1 + a) / ε₀ < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
    dsimp only [ε]
    rw [one_div, inv_lt_comm₀ (by positivity) hε₀, ← one_div]
    exact h1.trans h2
  obtain ⟨x, hx_sol, hx_open⟩ := exists_modified_periodic_solution_in_block (k := k)
    hμ hT hc0 hδ0 hδ1 hΔ_pos hPx_c1 hPz_c1 hPx_per hPz_per
    (fun t₀ q hrod hvel ↦ (hrod_mod Δ ε t₀ hΔ_pos q hrod hvel).2)
    (fun t₀ q hcos hmom ↦ (hmom_mod Δ ε t₀ hΔ_pos q hcos hmom).2)
  let F_mod := blockCutField c δ (modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz)
  let G_avg := blockCutField c δ (averagedField μ a T Px Pz)
  have hmod_c1 : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : ℝ × PhasePoint ↦ modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    contDiffOn_modifiedField μ c δ Δ (contDiff_pivotVelocity a T ε) hPx_c1 hPz_c1
  have havg_c1 : ContDiffOn ℝ (1 : ℕ∞)
      (fun p : ℝ × PhasePoint ↦ averagedField μ a T Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
    contDiffOn_averagedField μ a T hPx_c1 hPz_c1
  have hFmod_cont : Continuous (uncurry F_mod) := (contDiff_blockCutField hδ0 hmod_c1).continuous
  have hGavg_cont : Continuous (uncurry G_avg) := (contDiff_blockCutField hδ0 havg_c1).continuous
  obtain ⟨L_mod, _, hFmod_lip⟩ := exists_lipschitz_blockCutField hδ0 hT hmod_c1
    (periodic_modifiedField (periodic_pivotVelocity_of_nat a T k) hPx_per hPz_per)
  obtain ⟨L_g, _, hGavg_lip⟩ := exists_lipschitz_blockCutField hδ0 hT havg_c1
    (periodic_averagedField hPx_per hPz_per)
  have havg_close : ∀ (t₀ : ℝ) (q₀ : PhasePoint) (r : ℝ), r ∈ Icc (-τ) τ →
      ‖ODE.nonautFlowGlobal F_mod t₀ q₀ (t₀ + r) -
        ODE.nonautFlowGlobal G_avg t₀ q₀ (t₀ + r)‖ < l / 2 := by
    intro t₀ q₀ r hr
    let a_i := t₀ - τ
    let b_i := t₀ + τ
    have ht₀_ab : t₀ ∈ Icc a_i b_i := ⟨by linarith, by linarith⟩
    have htr_ab : t₀ + r ∈ Icc a_i b_i := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hFmod_eq_f2t : (fun s z ↦ f2t s (s / ε) z) = F_mod :=
      funext fun s ↦ funext fun z ↦ blockCutTwoTimeField_eval_div μ c δ Δ a T ε Px Pz s z
    have hGavg_eq_avg : ODE.periodTimeAverage T f2t = G_avg :=
      funext fun s ↦ funext fun z ↦ periodTimeAverage_blockCutTwoTimeField μ c hδ0 Δ a hT Px Pz s z
    have hfl₁ : ODE.nonautFlowGlobal F_mod t₀ q₀ (t₀ + r) =
        ODE.nonautFlow (fun s z ↦ f2t s (s / ε) z) a_i b_i t₀ q₀ (t₀ + r) := by
      rw [hFmod_eq_f2t]
      exact ODE.nonautFlowGlobal_eq_nonautFlow ht₀_ab htr_ab hFmod_cont.continuousOn
        (fun τ' _ z₁ z₂ ↦ hFmod_lip τ' z₁ z₂) q₀
    have hfl₂ : ODE.nonautFlowGlobal G_avg t₀ q₀ (t₀ + r) =
        ODE.nonautFlow (ODE.periodTimeAverage T f2t) a_i b_i t₀ q₀ (t₀ + r) := by
      rw [hGavg_eq_avg]
      exact ODE.nonautFlowGlobal_eq_nonautFlow ht₀_ab htr_ab hGavg_cont.continuousOn
        (fun τ' _ z₁ z₂ ↦ hGavg_lip τ' z₁ z₂) q₀
    let φ_u : ℝ → ℝ × PhasePoint → (ℝ × ℝ) × PhasePoint := fun u p ↦ ((p.1, u), p.2)
    have hφ_diff : ∀ u (p : ℝ × PhasePoint), DifferentiableAt ℝ (φ_u u) p := fun u p ↦
      (differentiableAt_fst.prodMk (differentiableAt_const (c := u))).prodMk differentiableAt_snd
    let L_u : (ℝ × PhasePoint) →L[ℝ] ((ℝ × ℝ) × PhasePoint) :=
      ((ContinuousLinearMap.fst ℝ ℝ PhasePoint).prod 0).prod
        (ContinuousLinearMap.snd ℝ ℝ PhasePoint)
    have hφ_fderiv : ∀ u (p : ℝ × PhasePoint), HasFDerivAt (φ_u u) L_u p := fun u p ↦
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const u p)).prodMk hasFDerivAt_snd
    let proj_q : ℝ × ℝ × PhasePoint → (ℝ × ℝ) × PhasePoint := fun q ↦ ((q.1, q.2.1), q.2.2)
    have hproj_cont : Continuous proj_q :=
      (continuous_fst.prodMk
        (continuous_fst.comp (continuous_snd (X := ℝ) (Y := ℝ × PhasePoint)))).prodMk
        ((continuous_snd (X := ℝ) (Y := PhasePoint)).comp
          (continuous_snd (X := ℝ) (Y := ℝ × PhasePoint)))
    have hgr := ODE.norm_nonautFlow_sub_le_of_periodicAveraging (f := f2t) ht₀_ab hT hε_pos hLavg0
      (fun t _ z ↦ periodic_blockCutTwoTimeField_fast μ c δ Δ a T Px Pz t z)
      (hf2t_c1.continuous.comp hproj_cont).continuousOn
      (fun u _ t _ z ↦
        (hf2t_c1.differentiable one_ne_zero (φ_u u (t, z))).comp (t, z) (hφ_diff u (t, z)))
      (Continuous.continuousOn (by
        have hfd_cont : Continuous (fun p : (ℝ × ℝ) × PhasePoint ↦ fderiv ℝ
            (fun q : (ℝ × ℝ) × PhasePoint ↦ f2t q.1.1 q.1.2 q.2) p) :=
          hf2t_c1.continuous_fderiv one_ne_zero
        have heq_fderiv : (fun q : ℝ × ℝ × PhasePoint ↦
            fderiv ℝ (fun p : ℝ × PhasePoint ↦ f2t p.1 q.2.1 p.2) (q.1, q.2.2)) =
            fun q ↦ (fderiv ℝ (fun p : (ℝ × ℝ) × PhasePoint ↦ f2t p.1.1 p.1.2 p.2)
              (φ_u q.2.1 (q.1, q.2.2))).comp L_u := by
          funext q
          exact ((hf2t_c1.differentiable one_ne_zero (φ_u q.2.1 (q.1, q.2.2))).hasFDerivAt.comp
            (q.1, q.2.2) (hφ_fderiv q.2.1 (q.1, q.2.2))).fderiv
        rw [heq_fderiv]
        have hfd_comp : Continuous (fun q : ℝ × ℝ × PhasePoint ↦
            fderiv ℝ (fun p : (ℝ × ℝ) × PhasePoint ↦ f2t p.1.1 p.1.2 p.2)
              (φ_u q.2.1 (q.1, q.2.2))) :=
          hfd_cont.comp hproj_cont
        exact ((ContinuousLinearMap.compL ℝ (ℝ × PhasePoint) ((ℝ × ℝ) × PhasePoint)
          PhasePoint).flip L_u).continuous.comp hfd_comp))
      (fun t _ u _ z₁ z₂ ↦ hf_lip t u z₁ z₂)
      (fun s _ u _ ↦ hf_bound s u _)
      (fun s _ u _ ↦ hft_bound s u _)
      (x₀ := q₀) (y₀ := q₀) (t₀ + r) htr_ab
    rw [← hfl₁, ← hfl₂, sub_self, norm_zero, add_sub_cancel_left] at hgr
    have habs_r : |r| ≤ τ := abs_le.mpr hr
    have hscale : gronwallBound (0 + ε * M₀) L_avg (ε * (L_avg * M₀ + M₁)) |r| + ε * M₀ =
        ε * (gronwallBound M₀ L_avg (L_avg * M₀ + M₁) |r| + M₀) := by
      rw [zero_add]; unfold gronwallBound; split_ifs <;> ring
    have hmono := gronwallBound_mono hM₀ (add_nonneg (mul_nonneg hLavg0 hM₀) hM₁) hLavg0 habs_r
    calc ‖ODE.nonautFlowGlobal F_mod t₀ q₀ (t₀ + r) -
          ODE.nonautFlowGlobal G_avg t₀ q₀ (t₀ + r)‖
      _ ≤ gronwallBound (0 + ε * M₀) L_avg (ε * (L_avg * M₀ + M₁)) |r| + ε * M₀ := hgr
      _ = ε * (gronwallBound M₀ L_avg (L_avg * M₀ + M₁) |r| + M₀) := hscale
      _ ≤ ε * (gronwallBound M₀ L_avg (L_avg * M₀ + M₁) τ + M₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hmono le_rfl) hε_pos.le
      _ < ε * C_gr := mul_lt_mul_of_pos_left (by dsimp [C_gr]; linarith) hε_pos
      _ < ε₀ * C_gr := mul_lt_mul_of_pos_right hε_lt hC_gr
      _ = l / 2 := div_mul_cancel₀ (l / 2) hC_gr.ne'
  have hx_far : ∀ t₀ : ℝ,
      2 * Δ ≤ |rodHeight (x t₀ 0) (x t₀ 1) - δ| ∧
      2 * Δ ≤ |momentumEnergy (x t₀ 0) (x t₀ 2) (x t₀ 3) - c ^ 2| := by
    intro t₀
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    have hcl₀ := openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open t₀)
    have hd_le := hΔ_layer (x t₀) hcl₀ hnot
    obtain ⟨t, ht_mem, hside⟩ := hrep (x t₀) hcl₀ hd_le t₀
    have hx_flow : ∀ r : ℝ, x (t₀ + r) = ODE.nonautFlowGlobal F_mod t₀ (x t₀) (t₀ + r) := by
      intro r
      have hsol := (ODE.isNonautPeriodicODESol_iff.mp hx_sol).2
      have hsafe_all : ∀ s : ℝ, F_mod s (x s) =
          modifiedField μ c δ Δ (pivotVelocity a T ε) Px Pz s (x s) := fun s ↦
        blockCutField_eq_of_mem_hemisphereSafeOpen hδ0 _ s
          (closedHemisphereBlock_subset_hemisphereSafeOpen c hδ0
            (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open s)))
      exact ODE.eq_nonautFlowGlobal_of_hasDerivAt hFmod_cont (fun s z₁ z₂ ↦ hFmod_lip s z₁ z₂)
        rfl (fun s ↦ by rw [hsafe_all s]; exact hsol s) (t₀ + r)
    rcases hside with ⟨_, hdist_f, _⟩ | ⟨_, hdist_b, _⟩
    · have hclose := havg_close t₀ (x t₀) t ⟨by linarith [ht_mem.1, hτ_pos], ht_mem.2⟩
      rw [← hx_flow t] at hclose
      exact notMem_of_norm_sub_lt_infDist (hclose.trans (by linarith))
        (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open (t₀ + t)))
    · have hclose := havg_close t₀ (x t₀) (-t) ⟨neg_le_neg ht_mem.2, by linarith [ht_mem.1, hτ_pos]⟩
      rw [← hx_flow (-t), ← sub_eq_add_neg t₀ t] at hclose
      exact notMem_of_norm_sub_lt_infDist (hclose.trans (by linarith))
        (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open (t₀ - t)))
  have hx_orig : ODE.IsNonautPeriodicODESol T
      (kapitzaWhitneyField μ (pivotVelocity a T ε) Px Pz) x := by
    rw [ODE.isNonautPeriodicODESol_iff] at hx_sol ⊢
    refine ⟨hx_sol.1, fun t ↦ ?_⟩
    have hcos := cos_ne_zero_of_pos_le_rodHeight hδ0
      (mem_closedHemisphereBlock_iff.mp
        (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open t))).2.2.1
    rw [← modifiedField_eq_kapitzaWhitneyField_of_far hΔ_pos (hx_far t).1 (hx_far t).2 hcos]
    exact hx_sol.2 t
  let θ : ℝ → ℝ := fun t ↦ x t 0
  let φ : ℝ → ℝ := fun t ↦ x t 1
  let pθ : ℝ → ℝ := fun t ↦ x t 2
  let pφ : ℝ → ℝ := fun t ↦ x t 3
  have hx_mk : (fun t ↦ mkPhasePoint (θ t) (φ t) (pθ t) (pφ t)) = x :=
    funext fun t ↦ mkPhasePoint_coords (x t)
  rw [← hx_mk] at hx_orig
  have hcos_all : ∀ t : ℝ, Real.cos (θ t) ≠ 0 := fun t ↦
    cos_ne_zero_of_pos_le_rodHeight hδ0
      (mem_closedHemisphereBlock_iff.mp
        (openHemisphereBlock_subset_closedHemisphereBlock c δ (hx_open t))).2.2.1
  obtain ⟨⟨hper_θ, hper_φ, hper_pθ, hper_pφ⟩, hkw⟩ :=
    isKapitzaWhitneySolution_iff_nonautPeriodic.mpr ⟨hx_orig, hcos_all⟩
  exact ⟨k, hk_pos, θ, φ, pθ, pφ, hper_θ, hper_φ, hper_pθ, hper_pφ, hkw,
    fun t ↦ hδ0.trans (mem_openHemisphereBlock_iff.mp (hx_open t)).2.2.1⟩

/-- **Section 3 rotating-force instantiation (`main.tex` line 305)**: for any $\mu, a > 0$,
$T = 2\pi$, and rotating horizontal force $P_x(t) = A\cos t$, $P_z(t) = A\sin t$
($A \in \mathbb{R}$), system `\eqref{eq5}` admits a $2\pi$-periodic non-falling solution for
$\varepsilon = 1/k$ ($k > 0$). -/
theorem exists_periodic_nonfalling_solution_rotating {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (A : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∃ θ φ pθ pφ : ℝ → ℝ,
      Function.Periodic θ (2 * Real.pi) ∧ Function.Periodic φ (2 * Real.pi) ∧
      Function.Periodic pθ (2 * Real.pi) ∧ Function.Periodic pφ (2 * Real.pi) ∧
      IsKapitzaWhitneySolution μ a (2 * Real.pi) (1 / (k : ℝ))
        (rotatingForceX A) (rotatingForceZ A) θ φ pθ pφ ∧
      ∀ t : ℝ, 0 < Real.cos (θ t) * Real.sin (φ t) :=
  theorem1_periodic_nonfalling_solution hμ ha Real.two_pi_pos
    (contDiff_rotatingForceX A) (contDiff_rotatingForceZ A)
    (periodic_rotatingForceX A) (periodic_rotatingForceZ A)

/-- **Section 3 oscillating-force instantiation (`main.tex` line 306)**: for any $\mu, a > 0$,
$T = 2\pi$, and oscillating horizontal force $P_x^\alpha(t) = A\cos(\alpha - \alpha\cos t)$,
$P_z^\alpha(t) = A\sin(\alpha - \alpha\cos t)$ ($A, \alpha \in \mathbb{R}$), system `\eqref{eq5}`
admits a $2\pi$-periodic non-falling solution for $\varepsilon = 1/k$ ($k > 0$). -/
theorem exists_periodic_nonfalling_solution_oscillating {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (A α : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∃ θ φ pθ pφ : ℝ → ℝ,
      Function.Periodic θ (2 * Real.pi) ∧ Function.Periodic φ (2 * Real.pi) ∧
      Function.Periodic pθ (2 * Real.pi) ∧ Function.Periodic pφ (2 * Real.pi) ∧
      IsKapitzaWhitneySolution μ a (2 * Real.pi) (1 / (k : ℝ))
        (oscillatingForceX A α) (oscillatingForceZ A α) θ φ pθ pφ ∧
      ∀ t : ℝ, 0 < Real.cos (θ t) * Real.sin (φ t) :=
  theorem1_periodic_nonfalling_solution hμ ha Real.two_pi_pos
    (contDiff_oscillatingForceX A α) (contDiff_oscillatingForceZ A α)
    (periodic_oscillatingForceX A α) (periodic_oscillatingForceZ A α)

end MainTheorem

end Papers.arxiv_2105_11980
