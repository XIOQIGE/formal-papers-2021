module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import «Papers».arxiv_2110_15539.Distances
public import «Papers».arxiv_2110_15539.EpidemicRelaxation

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Particle Spatial and Epidemic Relaxation Analysis (Section 6)

Formalizes the complete two-particle (`N = 2`) analysis of Section 6 (`SIR.tex` lines 1256–1385)
of Ha, Park, and Yang (`arXiv:2110.15539v1`):

- `twoParticleEqDist`: asymptotic two-particle separation
  `r_∞ = (κ₃ ε_r / (κ₂ (1 + ε_a))) ^ (1 / (β - α))` (`SIR.tex` line 1308).
- `two_particle_center_const`: conservation of the two-particle center of mass
  `(x₁(t) + x₂(t)) / 2 = (x₁⁰ + x₂⁰) / 2` (`SIR.tex` line 1271).
- `theorem_6_1_two_particle`: unconditional two-particle spatial relaxation without any threshold
  on recovery rates `b_i` or initial distances (`SIR.tex` lines 1273–1309).
- `theorem_6_2_two_particle_decay`, `theorem_6_2_two_particle_decay_explicit_A`, and
  `counterexample_theorem_6_2_zero_infection`: exponential decay of `I₁(t) + I₂(t)` at rate `b / 2`
  under `2 κ₁ / (r_∞ + L)^γ < b` and counterexample showing `0 < I₁(0) + I₂(0)` is required for
  `0 < A` (`SIR.tex` lines 1311–1343).
- `remark_6_1_case_a` & `remark_6_1_total_infection`: improper integrability of `I_i` on `(0, ∞)`,
  total-recovery identities, Case A asymptotic Jacobian eigenvalues and exponential decay, and the
  Case B upper bound (`SIR.tex` lines 1344–1385).
-/

public section

namespace Papers.arxiv_2110_15539

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### Equilibrium Separation and Center-of-Mass Conservation -/

/-- Asymptotic two-particle equilibrium separation
`r_∞ = (κ₃ ε_r / (κ₂ (1 + ε_a))) ^ (1 / (β - α))` (`SIR.tex` line 1308). -/
noncomputable def twoParticleEqDist (P : FlockInteraction 2) : ℝ :=
  (P.κ₃ * P.ε_r / (P.κ₂ * (1 + P.ε_a))) ^ (1 / (P.β - P.α))

/-- Definitional unfolding of `twoParticleEqDist`. -/
lemma twoParticleEqDist_def (P : FlockInteraction 2) :
    twoParticleEqDist P = (P.κ₃ * P.ε_r / (P.κ₂ * (1 + P.ε_a))) ^ (1 / (P.β - P.α)) := by rfl

/-- Positivity of `twoParticleEqDist P` whenever `0 < P.κ₂` and `0 < P.κ₃`. -/
lemma twoParticleEqDist_pos {P : FlockInteraction 2} (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃) :
    0 < twoParticleEqDist P := by
  rw [twoParticleEqDist_def]
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos hκ₃ P.hε_r) (mul_pos hκ₂ (by linarith [P.hε_a]))) _

/-- Conservation of the two-particle spatial center of mass `(x₁(t) + x₂(t)) / 2 = (x₁⁰ + x₂⁰) / 2`
for all `t ≥ 0` (`SIR.tex` line 1271). -/
theorem two_particle_center_const {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) • (x t 0 + x t 1) = (1 / 2 : ℝ) • (x₀ 0 + x₀ 1) := by
  have hsum := (lemma_4_1 hSol).2.2 t ht
  simp only [Fin.sum_univ_two] at hsum; rw [hsum]

/-! ### Relative-Position ODE and Unconditional Two-Particle Spatial Convergence -/

private lemma erase_zero_fin2 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma erase_one_fin2 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private noncomputable def relCoeff {d : ℕ} (P : FlockInteraction 2)
    (W : ℝ → Fin 2 → SIRCompartment) (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) * ‖x t 0 - x t 1‖ ^ (-P.α) -
    P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * ‖x t 0 - x t 1‖ ^ (-P.β)

private lemma two_particle_posDeriv_sub {d : ℕ} (P : FlockInteraction 2)
    (W : Fin 2 → SIRCompartment) (x : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    posDeriv P W x 0 - posDeriv P W x 1 =
      -(P.κ₂ * attrWeight P.ε_a (W 0) (W 1) * ‖x 0 - x 1‖ ^ (-P.α) -
        P.κ₃ * repWeight P.ε_r (W 0) (W 1) * ‖x 0 - x 1‖ ^ (-P.β)) • (x 0 - x 1) := by
  rw [posDeriv_eq_sub, posDeriv_eq_sub, erase_zero_fin2, erase_one_fin2]
  simp only [Finset.sum_singleton, Nat.cast_ofNat]
  rw [attrWeight_comm P.ε_a (W 1) (W 0), repWeight_comm P.ε_r (W 1) (W 0),
    norm_sub_rev (x 0) (x 1), show x 1 - x 0 = -(x 0 - x 1) by abel, smul_neg, smul_neg,
    neg_smul]
  module

private lemma hasDerivAt_relative_factor {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    ContinuousOn (relCoeff P W x) (Ici 0) ∧
      ∀ t ≥ (0 : ℝ),
        x t 0 - x t 1 = Real.exp (-(∫ s in (0 : ℝ)..t, relCoeff P W x s)) • (x₀ 0 - x₀ 1) := by
  have hx01 : ContinuousOn (fun t ↦ x t 0 - x t 1) (Ici 0) :=
    ((continuous_apply (0 : Fin 2)).comp_continuousOn hSol.continuousOn_x).sub
      ((continuous_apply (1 : Fin 2)).comp_continuousOn hSol.continuousOn_x)
  have hnorm_pos : ∀ t ∈ Ici (0 : ℝ), ‖x t 0 - x t 1‖ ≠ 0 := fun t ht ↦ norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (isNoncollisional_iff.mp (hSol.noncollisional ht) 0 1 Fin.zero_ne_one))
  have ha_cont : ContinuousOn (fun t ↦ attrWeight P.ε_a (W t 0) (W t 1)) (Ici 0) := by
    simp_rw [attrWeight_def, similarityKernel_def]
    exact (((hSol.continuousOn_S 0).add (hSol.continuousOn_R 0)).mul
      ((hSol.continuousOn_S 1).add (hSol.continuousOn_R 1))).add
      ((hSol.continuousOn_I 0).mul (hSol.continuousOn_I 1)) |>.add continuousOn_const
  have hr_cont : ContinuousOn (fun t ↦ repWeight P.ε_r (W t 0) (W t 1)) (Ici 0) := by
    simp_rw [repWeight_def]
    exact (((hSol.continuousOn_S 0).add (hSol.continuousOn_R 0)).mul (hSol.continuousOn_I 1)).add
      (((hSol.continuousOn_S 1).add (hSol.continuousOn_R 1)).mul (hSol.continuousOn_I 0))
      |>.add continuousOn_const
  have hc_cont : ContinuousOn (relCoeff P W x) (Ici 0) :=
    ((continuousOn_const.mul ha_cont).mul
      (hx01.norm.rpow_const fun t ht ↦ Or.inl (hnorm_pos t ht))).sub
      ((continuousOn_const.mul hr_cont).mul
        (hx01.norm.rpow_const fun t ht ↦ Or.inl (hnorm_pos t ht)))
  refine ⟨hc_cont, fun t ht ↦ ?_⟩
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x s 0 - x s 1
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, relCoeff P W x u)
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ E s • z s
  have hE_cont : ContinuousOn E (Icc 0 t) := by
    have hI : IntervalIntegrable (relCoeff P W x) MeasureSpace.volume 0 t :=
      (hc_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [← uIcc_of_le ht]
    exact Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval' hI
        (by rw [uIcc_of_le ht]; exact ⟨le_rfl, ht⟩))
  have hy_const : y t = y 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · have hy_d : ∀ s ∈ Ioo 0 t, HasDerivAt y 0 s := fun s hs ↦ by
        have hII : IntervalIntegrable (relCoeff P W x) MeasureSpace.volume 0 s :=
          (hc_cont.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hprim := intervalIntegral.integral_hasDerivAt_right hII
          (((hc_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi) s hs.1)
          ((hc_cont s hs.1.le).continuousAt (Ici_mem_nhds hs.1))
        have hE_d : HasDerivAt E (relCoeff P W x s * E s) s :=
          hprim.exp.congr_deriv (by dsimp only [E]; ring)
        have hz_d : HasDerivAt z (-relCoeff P W x s • z s) s :=
          ((hSol.hasDerivAt_x hs.1 0).sub (hSol.hasDerivAt_x hs.1 1)).congr_deriv
            (two_particle_posDeriv_sub P (W s) (x s))
        exact (hE_d.smul hz_d).congr_deriv
          (by change E s • (-relCoeff P W x s • z s) + (relCoeff P W x s * E s) • z s = 0; module)
      obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_fderiv_eq_zero
        (convex_Ioo 0 t).isPreconnected
        (fun s hs ↦ (hy_d s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hy_d s hs).hasFDerivAt.fderiv]; ext v; simp)
      have hy_cont : ContinuousOn y (Icc 0 t) := hE_cont.smul (hx01.mono Icc_subset_Ici_self)
      have hconst (u : ℝ) (hu : u ∈ Icc 0 t) (hne : (𝓝[Ioo 0 t] u).NeBot) : y u = a :=
        tendsto_nhds_unique ((hy_cont u hu).mono_left (nhdsWithin_mono u Ioo_subset_Icc_self))
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ (ha v hv).symm))
      have hne_t : (𝓝[Ioo 0 t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ht_pos]; infer_instance
      exact (hconst t ⟨ht_pos.le, le_rfl⟩ hne_t).trans
        (hconst 0 ⟨le_rfl, ht_pos.le⟩ (left_nhdsWithin_Ioo_neBot ht_pos)).symm
  have hy0 : y 0 = x₀ 0 - x₀ 1 := by
    simp only [y, E, z, intervalIntegral.integral_same, Real.exp_zero, one_smul, hSol.x_zero]
  rw [hy0] at hy_const
  calc x t 0 - x t 1 = Real.exp (-(∫ s in (0 : ℝ)..t, relCoeff P W x s)) • y t := by
        dsimp only [y, E, z]
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-(∫ s in (0 : ℝ)..t, relCoeff P W x s)) • (x₀ 0 - x₀ 1) := by rw [hy_const]

private lemma two_particle_barrier_stay {r r' : ℝ → ℝ} {T B : ℝ}
    (hcont : ContinuousOn r (Ici T)) (hderiv : ∀ t ∈ Ioi T, HasDerivAt r (r' t) t)
    (hstay_dec : ∀ t ∈ Ioi T, B ≤ r t → r' t ≤ 0)
    {s : ℝ} (hs : T ≤ s) (hrs : r s ≤ B) {t : ℝ} (hst : s ≤ t) : r t ≤ B := by
  by_contra hnot
  let S : Set ℝ := {u ∈ Icc s t | r u ≤ B}
  have hS_closed : IsClosed S :=
    (hcont.mono (fun u (hu : u ∈ Icc s t) ↦ hs.trans hu.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let u₀ := sSup S
  have hu₀_mem : u₀ ∈ S := hS_closed.csSup_mem ⟨s, ⟨le_rfl, hst⟩, hrs⟩ ⟨t, fun _ h ↦ h.1.2⟩
  have hu₀_lt : u₀ < t := lt_of_le_of_ne hu₀_mem.1.2 fun h ↦ by linarith [h ▸ hu₀_mem.2, hnot]
  have hge_on : ∀ u ∈ Ioc u₀ t, B < r u := fun u hu ↦ by
    by_contra hle
    exact (not_le_of_gt hu.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hu₀_mem.1.1.trans hu.1.le, hu.2⟩, not_lt.mp hle⟩)
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope r r' hu₀_lt
    (hcont.mono (fun _ hu ↦ hs.trans (hu₀_mem.1.1.trans hu.1)))
    (fun u hu ↦ hderiv u (lt_of_le_of_lt (hs.trans hu₀_mem.1.1) hu.1))
  have hrc' : r' c ≤ 0 :=
    hstay_dec c (lt_of_le_of_lt (hs.trans hu₀_mem.1.1) hc.1) (hge_on c ⟨hc.1, hc.2.le⟩).le
  have hslope_pos : 0 < (r t - r u₀) / (t - u₀) :=
    div_pos (sub_pos.mpr (hu₀_mem.2.trans_lt (not_le.mp hnot))) (sub_pos.mpr hu₀_lt)
  linarith

private lemma two_particle_dist_barrier_above {r r' : ℝ → ℝ} {T R₀ η : ℝ}
    (hη : 0 < η) (hcont : ContinuousOn r (Ici T))
    (hderiv : ∀ t ∈ Ioi T, HasDerivAt r (r' t) t)
    (hstay_dec : ∀ t ∈ Ioi T, R₀ ≤ r t → r' t ≤ 0)
    (hdec : ∀ t ∈ Ioi T, R₀ ≤ r t → r' t ≤ -η) : ∀ᶠ t in atTop, r t ≤ R₀ := by
  have hreach : ∃ s ≥ T, r s ≤ R₀ := by
    by_contra hnone
    push Not at hnone
    let t := max (T + 1) (T + 1 + (r (T + 1) - R₀) / η)
    have hT1_lt : T + 1 < t := lt_max_iff.mpr (Or.inr
      (by linarith [div_pos (sub_pos.mpr (hnone (T + 1) (by linarith))) hη]))
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope r r' hT1_lt
      (hcont.mono (fun u (hu : u ∈ Icc (T + 1) t) ↦ (by linarith [hu.1] : T ≤ u)))
      (fun u (hu : u ∈ Ioo (T + 1) t) ↦ hderiv u (by linarith [hu.1] : T < u))
    have hrc' := hdec c (by linarith [hc.1] : T < c) (hnone c (by linarith [hc.1])).le
    have hdiff : 0 < t - (T + 1) := sub_pos.mpr hT1_lt
    have h1 : r t - r (T + 1) ≤ -η * (t - (T + 1)) := by
      have := mul_le_mul_of_nonneg_right (hce ▸ hrc') hdiff.le
      rwa [div_mul_cancel₀ _ hdiff.ne'] at this
    have h3 : r (T + 1) - R₀ ≤ η * (t - (T + 1)) := by
      have hsub : (r (T + 1) - R₀) / η ≤ t - (T + 1) := by
        linarith [le_max_right (T + 1) (T + 1 + (r (T + 1) - R₀) / η)]
      exact (div_le_iff₀' hη).mp hsub
    linarith [hnone t (by linarith [le_max_left (T + 1) (T + 1 + (r (T + 1) - R₀) / η)])]
  obtain ⟨s, hs, hrs⟩ := hreach
  exact eventually_atTop.mpr
    ⟨s, fun t ht ↦ two_particle_barrier_stay hcont hderiv hstay_dec hs hrs ht⟩

private lemma two_particle_dist_barrier_below {r r' : ℝ → ℝ} {T R₀ η : ℝ}
    (hη : 0 < η) (hcont : ContinuousOn r (Ici T))
    (hderiv : ∀ t ∈ Ioi T, HasDerivAt r (r' t) t)
    (hinc : ∀ t ∈ Ioi T, r t ≤ R₀ → η ≤ r' t) : ∀ᶠ t in atTop, R₀ ≤ r t := by
  filter_upwards [two_particle_dist_barrier_above (r := (-r ·)) (r' := (-r' ·))
    (R₀ := -R₀) hη hcont.neg (fun t ht ↦ (hderiv t ht).neg)
    (fun t ht hle ↦ by linarith [hinc t ht (by linarith)])
    (fun t ht hle ↦ by linarith [hinc t ht (by linarith)])] with t ht
  linarith

private lemma two_particle_weights_tendsto {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    Tendsto (fun t ↦ attrWeight P.ε_a (W t 0) (W t 1)) atTop (𝓝 (1 + P.ε_a)) ∧
      Tendsto (fun t ↦ repWeight P.ε_r (W t 0) (W t 1)) atTop (𝓝 P.ε_r) := by
  obtain ⟨_, _, _, hW_lim⟩ := (theorem_4_1_relaxation hSol).2.2.2
  have hlim0 : Tendsto (fun t ↦ (W t 0).I) atTop (𝓝 0) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hW_lim 0)
  have hlim1 : Tendsto (fun t ↦ (W t 1).I) atTop (𝓝 0) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hW_lim 1)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlim0.add hlim1) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_atTop.mpr ⟨0, fun t ht ↦
          abs_attrWeight_sub_max_le (hSol.mem_simplex ht 0) (hSol.mem_simplex ht 1)⟩)),
    tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hlim0.add hlim1) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_atTop.mpr ⟨0, fun t ht ↦
          abs_repWeight_sub_min_le (hSol.mem_simplex ht 0) (hSol.mem_simplex ht 1)⟩))⟩

private lemma two_particle_dist_tendsto {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃) :
    Tendsto (fun t ↦ ‖x t 0 - x t 1‖) atTop (𝓝 (twoParticleEqDist P)) := by
  obtain ⟨hc_cont, hrel⟩ := hasDerivAt_relative_factor hSol
  let c := relCoeff P W x
  let r : ℝ → ℝ := fun t ↦ ‖x t 0 - x t 1‖
  let lam : ℝ → ℝ := fun t ↦ Real.exp (-(∫ s in (0 : ℝ)..t, c s))
  let r₀ : ℝ := ‖x₀ 0 - x₀ 1‖
  have hr₀_pos : 0 < r₀ := by
    have hnc := isNoncollisional_iff.mp (hSol.noncollisional le_rfl) 0 1 Fin.zero_ne_one
    rw [hSol.x_zero] at hnc; exact norm_pos_iff.mpr (sub_ne_zero.mpr hnc)
  have hr_eq : ∀ t ≥ (0 : ℝ), r t = lam t * r₀ := fun t ht ↦ by
    dsimp only [r, lam, c, r₀]; rw [hrel t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hr_pos : ∀ t ≥ (0 : ℝ), 0 < r t := fun t ht ↦
    hr_eq t ht ▸ mul_pos (Real.exp_pos _) hr₀_pos
  have hr_cont : ContinuousOn r (Ici 0) :=
    ((continuous_apply (0 : Fin 2)).comp_continuousOn hSol.continuousOn_x |>.sub
      ((continuous_apply (1 : Fin 2)).comp_continuousOn hSol.continuousOn_x)).norm
  let r' : ℝ → ℝ := fun t ↦ -c t * r t
  have hr_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt r (r' t) t := fun t ht ↦ by
    have hprim := intervalIntegral.integral_hasDerivAt_right
      ((hc_cont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      (((hc_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi) t ht)
      ((hc_cont t ht.le).continuousAt (Ici_mem_nhds ht))
    have hlam_d : HasDerivAt lam (-c t * lam t) t := hprim.neg.exp.congr_deriv (by
      dsimp only [lam]
      change Real.exp (-∫ (τ : ℝ) in 0..t, c τ) * -c t = -c t * Real.exp (-∫ s in 0..t, c s)
      ring)
    exact ((hlam_d.mul_const r₀).congr_deriv
        (by dsimp only [r']; rw [hr_eq t ht.le]; ring)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ hr_eq s hs.le)
  have hr'_eq : ∀ t ≥ (0 : ℝ),
      r' t = -P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) * r t ^ (1 - P.α) +
        P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (1 - P.β) := fun t ht ↦ by
    have hp (p : ℝ) : r t ^ (-p) * r t = r t ^ (1 - p) := by
      conv_lhs => rhs; rw [← Real.rpow_one (r t)]
      rw [← Real.rpow_add (hr_pos t ht)]; ring_nf
    dsimp only [r', c, relCoeff, r] at *
    calc -(P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) * r t ^ (-P.α) -
            P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-P.β)) * r t
        = -P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) * (r t ^ (-P.α) * r t) +
            P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * (r t ^ (-P.β) * r t) := by ring
      _ = _ := by rw [hp P.α, hp P.β]
  obtain ⟨ha_lim, hr_lim⟩ := two_particle_weights_tendsto hSol
  let r_inf := twoParticleEqDist P
  have hr_inf_pos : 0 < r_inf := twoParticleEqDist_pos hκ₂ hκ₃
  have hr_inf_pow : P.κ₂ * (1 + P.ε_a) * r_inf ^ (P.β - P.α) = P.κ₃ * P.ε_r := by
    have hbase : 0 < P.κ₃ * P.ε_r / (P.κ₂ * (1 + P.ε_a)) :=
      div_pos (mul_pos hκ₃ P.hε_r) (mul_pos hκ₂ (by linarith [P.hε_a]))
    dsimp only [r_inf, twoParticleEqDist]
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel P.β_sub_α_pos.ne', Real.rpow_one,
      mul_div_cancel₀ _ (mul_pos hκ₂ (by linarith [P.hε_a])).ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' := min (ε / 2) (r_inf / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hr_inf_pos)
  let R_hi := r_inf + ε'; let R_lo := r_inf - ε'
  have hR_lo_pos : 0 < R_lo := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hr_inf_pos))
  have hR_hi_pos : 0 < R_hi := by linarith
  let g_hi := P.κ₂ * (1 + P.ε_a) - P.κ₃ * P.ε_r * R_hi ^ (-(P.β - P.α))
  let g_lo := P.κ₃ * P.ε_r * R_lo ^ (-(P.β - P.α)) - P.κ₂ * (1 + P.ε_a)
  have hgap_hi : 0 < g_hi := by
    have hmul : P.κ₃ * P.ε_r < P.κ₂ * (1 + P.ε_a) * R_hi ^ (P.β - P.α) :=
      hr_inf_pow ▸ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr_inf_pos.le
        (show r_inf < R_hi by dsimp only [R_hi]; linarith) P.β_sub_α_pos)
        (mul_pos hκ₂ (by linarith [P.hε_a]))
    have hlt : P.κ₃ * P.ε_r * R_hi ^ (-(P.β - P.α)) < P.κ₂ * (1 + P.ε_a) := by
      rwa [Real.rpow_neg hR_hi_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hR_hi_pos _)]
    dsimp only [g_hi]; linarith
  have hgap_lo : 0 < g_lo := by
    have hmul : P.κ₂ * (1 + P.ε_a) * R_lo ^ (P.β - P.α) < P.κ₃ * P.ε_r :=
      hr_inf_pow ▸ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR_lo_pos.le
        (show R_lo < r_inf by dsimp only [R_lo]; linarith) P.β_sub_α_pos)
        (mul_pos hκ₂ (by linarith [P.hε_a]))
    have hlt : P.κ₂ * (1 + P.ε_a) < P.κ₃ * P.ε_r * R_lo ^ (-(P.β - P.α)) := by
      rwa [Real.rpow_neg hR_lo_pos.le, lt_mul_inv_iff₀ (Real.rpow_pos_of_pos hR_lo_pos _)]
    dsimp only [g_lo]; linarith
  let δ := min (g_hi / (2 * (P.κ₂ + P.κ₃ * R_hi ^ (-(P.β - P.α)))))
    (g_lo / (2 * (P.κ₂ + P.κ₃ * R_lo ^ (-(P.β - P.α)))))
  have hδ_pos : 0 < δ := lt_min
    (div_pos hgap_hi
      (mul_pos two_pos (add_pos hκ₂ (mul_pos hκ₃ (Real.rpow_pos_of_pos hR_hi_pos _)))))
    (div_pos hgap_lo
      (mul_pos two_pos (add_pos hκ₂ (mul_pos hκ₃ (Real.rpow_pos_of_pos hR_lo_pos _)))))
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp ha_lim) δ hδ_pos
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hr_lim) δ hδ_pos
  let T := max 0 (max T₁ T₂)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hwa : ∀ t ≥ T, |attrWeight P.ε_a (W t 0) (W t 1) - (1 + P.ε_a)| < δ := fun t ht ↦ by
    simpa [Real.dist_eq] using hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hwr : ∀ t ≥ T, |repWeight P.ε_r (W t 0) (W t 1) - P.ε_r| < δ := fun t ht ↦ by
    simpa [Real.dist_eq] using hT₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hδ_mul {R : ℝ} (hR : 0 < R) {g : ℝ} (hmin : δ ≤ g / (2 * (P.κ₂ + P.κ₃ * R))) :
      δ * (P.κ₂ + P.κ₃ * R) ≤ (1 / 2) * g := by
    have hden : 0 < P.κ₂ + P.κ₃ * R := add_pos hκ₂ (mul_pos hκ₃ hR)
    calc δ * (P.κ₂ + P.κ₃ * R) ≤ g / (2 * (P.κ₂ + P.κ₃ * R)) * (P.κ₂ + P.κ₃ * R) :=
          mul_le_mul_of_nonneg_right hmin hden.le
      _ = (1 / 2) * g := by field_simp [hden.ne']
  have hrpow_anti {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) : b ^ (-p) ≤ a ^ (-p) := by
    rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab hp)
  have hsplit_pow (t : ℝ) (ht : 0 ≤ t) :
      r t ^ (1 - P.β) = r t ^ (1 - P.α) * r t ^ (-(P.β - P.α)) := by
    rw [← Real.rpow_add (hr_pos t ht)]; congr 1; ring
  have hhi_neg : ∀ t ∈ Ioi T, R_hi ≤ r t →
      r' t ≤ -((1 / 2) * g_hi * r t ^ (1 - P.α)) := fun t ht hrt ↦ by
    have ht_nn : 0 ≤ t := hT_nn.trans ht.le
    have hrt_pos := hr_pos t ht_nn
    have hwa_t := (abs_lt.mp (hwa t ht.le)).1
    have hwr_t := (abs_lt.mp (hwr t ht.le)).2
    have hδ_hi := hδ_mul (Real.rpow_pos_of_pos hR_hi_pos _) (min_le_left _ _)
    have h1 : P.κ₂ * (1 + P.ε_a - δ) ≤ P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ₂.le
    have h2 : P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-(P.β - P.α)) ≤
        P.κ₃ * (P.ε_r + δ) * R_hi ^ (-(P.β - P.α)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hκ₃.le)
        (hrpow_anti hR_hi_pos hrt P.β_sub_α_pos.le) (Real.rpow_nonneg hrt_pos.le _)
        (mul_nonneg hκ₃.le (by linarith [P.hε_r, hδ_pos]))
    have hcoef_le : (1 / 2) * g_hi ≤ P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) -
        P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-(P.β - P.α)) := by
      dsimp only [g_hi] at hδ_hi ⊢; linarith
    rw [hr'_eq t ht_nn, hsplit_pow t ht_nn, show -P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) *
        r t ^ (1 - P.α) + P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) *
        (r t ^ (1 - P.α) * r t ^ (-(P.β - P.α))) = -(P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) -
          P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-(P.β - P.α))) * r t ^ (1 - P.α) by ring,
      neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hrt_pos.le _))
  let B_top := max (r T) R_hi
  have hB_top_pos : 0 < B_top := lt_of_lt_of_le hR_hi_pos (le_max_right _ _)
  have hhi_nonpos : ∀ t ∈ Ioi T, R_hi ≤ r t → r' t ≤ 0 := fun t ht hrt ↦ (hhi_neg t ht hrt).trans
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hgap_hi.le)
      (Real.rpow_nonneg (hr_pos t (hT_nn.trans ht.le)).le _)))
  have hcap_le : ∀ t ≥ T, r t ≤ B_top := fun t ht ↦ two_particle_barrier_stay
    (hr_cont.mono (Ici_subset_Ici.mpr hT_nn)) (fun t ht ↦ hr_deriv t (hT_nn.trans_lt ht))
    (fun t ht hrt ↦ hhi_nonpos t ht ((le_max_right _ _).trans hrt)) le_rfl (le_max_left _ _) ht
  have hhi_ev : ∀ᶠ t in atTop, r t ≤ R_hi := by
    have hη_hi : 0 < (1 / 2) * g_hi * B_top ^ (1 - P.α) :=
      mul_pos (mul_pos (by norm_num) hgap_hi) (Real.rpow_pos_of_pos hB_top_pos _)
    refine two_particle_dist_barrier_above hη_hi (hr_cont.mono (Ici_subset_Ici.mpr hT_nn))
      (fun t ht ↦ hr_deriv t (hT_nn.trans_lt ht)) hhi_nonpos fun t ht hrt ↦ ?_
    have hpow : B_top ^ (1 - P.α) ≤ r t ^ (1 - P.α) := by
      rw [show 1 - P.α = -(P.α - 1) by ring]
      exact hrpow_anti (hr_pos t (hT_nn.trans ht.le)) (hcap_le t ht.le) (sub_nonneg.mpr P.hα)
    exact (hhi_neg t ht hrt).trans
      (neg_le_neg (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hgap_hi.le)))
  have hlo_ev : ∀ᶠ t in atTop, R_lo ≤ r t := by
    have hη_lo : 0 < (1 / 2) * g_lo * R_lo ^ (1 - P.α) :=
      mul_pos (mul_pos (by norm_num) hgap_lo) (Real.rpow_pos_of_pos hR_lo_pos _)
    refine two_particle_dist_barrier_below hη_lo (hr_cont.mono (Ici_subset_Ici.mpr hT_nn))
      (fun t ht ↦ hr_deriv t (hT_nn.trans_lt ht)) fun t ht hrt ↦ ?_
    have ht_nn : 0 ≤ t := hT_nn.trans ht.le
    have hrt_pos := hr_pos t ht_nn
    have hwa_t := (abs_lt.mp (hwa t ht.le)).2
    have hwr_t := (abs_lt.mp (hwr t ht.le)).1
    have hδ_lo := hδ_mul (Real.rpow_pos_of_pos hR_lo_pos _) (min_le_right _ _)
    have hpow_one_sub : R_lo ^ (1 - P.α) ≤ r t ^ (1 - P.α) := by
      rw [show 1 - P.α = -(P.α - 1) by ring]
      exact hrpow_anti hrt_pos hrt (sub_nonneg.mpr P.hα)
    have hrep_lb : P.κ₃ * (P.ε_r - δ) * R_lo ^ (-(P.β - P.α)) ≤
        P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-(P.β - P.α)) := by
      have hrep_pos : 0 ≤ repWeight P.ε_r (W t 0) (W t 1) := by
        linarith [(repWeight_mem_Icc (ε_r := P.ε_r)
          (hSol.mem_simplex ht_nn 0) (hSol.mem_simplex ht_nn 1)).1, P.hε_r]
      rcases le_or_gt (P.ε_r - δ) 0 with hle | hlt
      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ₃.le hle)
          (Real.rpow_nonneg hR_lo_pos.le _)).trans
          (mul_nonneg (mul_nonneg hκ₃.le hrep_pos) (Real.rpow_nonneg hrt_pos.le _))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hκ₃.le)
          (hrpow_anti hrt_pos hrt P.β_sub_α_pos.le) (Real.rpow_nonneg hR_lo_pos.le _)
          (mul_nonneg hκ₃.le hrep_pos)
    have hattr_ub : P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) ≤ P.κ₂ * (1 + P.ε_a + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ₂.le
    have hcoef_le : (1 / 2) * g_lo ≤ P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) * r t ^ (-(P.β - P.α)) -
        P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) := by
      dsimp only [g_lo] at hδ_lo ⊢; linarith
    rw [hr'_eq t ht_nn, hsplit_pow t ht_nn, show -P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1) *
        r t ^ (1 - P.α) + P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) *
        (r t ^ (1 - P.α) * r t ^ (-(P.β - P.α))) = (P.κ₃ * repWeight P.ε_r (W t 0) (W t 1) *
          r t ^ (-(P.β - P.α)) - P.κ₂ * attrWeight P.ε_a (W t 0) (W t 1)) * r t ^ (1 - P.α) by ring]
    exact (mul_le_mul_of_nonneg_left hpow_one_sub (mul_nonneg (by norm_num) hgap_lo.le)).trans
      (mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hrt_pos.le _))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hhi_ev.and hlo_ev)
  refine ⟨M, fun t ht ↦ ?_⟩
  obtain ⟨hup, hlo⟩ := hM t ht
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  dsimp only [R_hi, R_lo] at hup hlo
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 6.1 (Two-Particle Spatial Relaxation, `SIR.tex` lines 1273–1309)**: for `N = 2` and
any positive spatial couplings `0 < P.κ₂`, `0 < P.κ₃`, without any recovery threshold on `P.b` or
initial-distance threshold on `x₀`, every global classical solution `(W, x)` satisfies:
1. Constant unit relative direction (`\eqref{F-10}`):
   `x t 0 - x t 1 = ‖x t 0 - x t 1‖ • (‖x₀ 0 - x₀ 1‖⁻¹ • (x₀ 0 - x₀ 1))` for all `t ≥ 0`.
2. Asymptotic distance convergence (`SIR.tex` line 1308):
   `‖x t 0 - x t 1‖ → twoParticleEqDist P` as `t → +∞`.
3. Explicit asymptotic particle positions: with `x_cm = (1 / 2) • (x₀ 0 + x₀ 1)` and
   `u₀ = ‖x₀ 0 - x₀ 1‖⁻¹ • (x₀ 0 - x₀ 1)`, `x t 0 → x_cm + (twoParticleEqDist P / 2) • u₀`,
   `x t 1 → x_cm - (twoParticleEqDist P / 2) • u₀`, and the limit separation equals
   `twoParticleEqDist P`. -/
theorem theorem_6_1_two_particle {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃) :
    let x_cm := (1 / 2 : ℝ) • (x₀ 0 + x₀ 1)
    let u₀ := ‖x₀ 0 - x₀ 1‖⁻¹ • (x₀ 0 - x₀ 1)
    (∀ t ≥ (0 : ℝ), x t 0 - x t 1 = ‖x t 0 - x t 1‖ • u₀) ∧
      Tendsto (fun t ↦ ‖x t 0 - x t 1‖) atTop (𝓝 (twoParticleEqDist P)) ∧
      Tendsto (fun t ↦ x t 0) atTop (𝓝 (x_cm + (twoParticleEqDist P / 2) • u₀)) ∧
      Tendsto (fun t ↦ x t 1) atTop (𝓝 (x_cm - (twoParticleEqDist P / 2) • u₀)) ∧
      ‖(x_cm + (twoParticleEqDist P / 2) • u₀) -
        (x_cm - (twoParticleEqDist P / 2) • u₀)‖ = twoParticleEqDist P := by
  intro x_cm u₀
  have hrel := (hasDerivAt_relative_factor hSol).2
  have hr₀_pos : 0 < ‖x₀ 0 - x₀ 1‖ := by
    have hnc := isNoncollisional_iff.mp (hSol.noncollisional le_rfl) 0 1 Fin.zero_ne_one
    rw [hSol.x_zero] at hnc; exact norm_pos_iff.mpr (sub_ne_zero.mpr hnc)
  have hdir : ∀ t ≥ (0 : ℝ), x t 0 - x t 1 = ‖x t 0 - x t 1‖ • u₀ := fun t ht ↦ by
    have hrel_t := hrel t ht
    let E := Real.exp (-(∫ s in (0 : ℝ)..t, relCoeff P W x s))
    have hnorm : ‖x t 0 - x t 1‖ = E * ‖x₀ 0 - x₀ 1‖ := by
      rw [hrel_t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc x t 0 - x t 1 = E • (x₀ 0 - x₀ 1) := hrel_t
      _ = (E * ‖x₀ 0 - x₀ 1‖) • u₀ := by
          dsimp only [u₀]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr₀_pos.ne', mul_one]
      _ = ‖x t 0 - x t 1‖ • u₀ := by rw [← hnorm]
  have hdist := two_particle_dist_tendsto hSol hκ₂ hκ₃
  have hx0_eq : ∀ t ≥ (0 : ℝ), x t 0 = x_cm + ((1 / 2 : ℝ) * ‖x t 0 - x t 1‖) • u₀ := fun t ht ↦ by
    calc x t 0 = (1 / 2 : ℝ) • (x t 0 + x t 1) + (1 / 2 : ℝ) • (x t 0 - x t 1) := by module
      _ = x_cm + ((1 / 2 : ℝ) * ‖x t 0 - x t 1‖) • u₀ := by
          rw [two_particle_center_const hSol ht, ← smul_smul]; congr 1
          exact congrArg ((1 / 2 : ℝ) • ·) (hdir t ht)
  have hx1_eq : ∀ t ≥ (0 : ℝ), x t 1 = x_cm - ((1 / 2 : ℝ) * ‖x t 0 - x t 1‖) • u₀ := fun t ht ↦ by
    calc x t 1 = (1 / 2 : ℝ) • (x t 0 + x t 1) - (1 / 2 : ℝ) • (x t 0 - x t 1) := by module
      _ = x_cm - ((1 / 2 : ℝ) * ‖x t 0 - x t 1‖) • u₀ := by
          rw [two_particle_center_const hSol ht, ← smul_smul]; congr 1
          exact congrArg ((1 / 2 : ℝ) • ·) (hdir t ht)
  have hlim_half : Tendsto (fun t ↦ ((1 / 2 : ℝ) * ‖x t 0 - x t 1‖) • u₀) atTop
      (𝓝 ((twoParticleEqDist P / 2) • u₀)) :=
    ((show Tendsto (fun t ↦ (1 / 2 : ℝ) * ‖x t 0 - x t 1‖) atTop (𝓝 (twoParticleEqDist P / 2))
      from by rw [show twoParticleEqDist P / 2 = (1 / 2 : ℝ) * twoParticleEqDist P by ring]
              exact hdist.const_mul (1 / 2 : ℝ))).smul_const u₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
      inv_mul_cancel₀ hr₀_pos.ne']
  exact ⟨hdir, hdist,
    (tendsto_const_nhds.add hlim_half).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hx0_eq t ht).symm⟩),
    (tendsto_const_nhds.sub hlim_half).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hx1_eq t ht).symm⟩),
    by rw [show (x_cm + (twoParticleEqDist P / 2) • u₀) - (x_cm - (twoParticleEqDist P / 2) • u₀) =
          (twoParticleEqDist P) • u₀ by module, norm_smul, hu₀_norm, mul_one,
        Real.norm_of_nonneg (twoParticleEqDist_pos hκ₂ hκ₃).le]⟩

/-! ### Sharpened Two-Particle Infection Decay (`SIR.tex` lines 1311–1343) -/

private lemma two_particle_infection_sum_deriv {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (W s 0).I + (W s 1).I)
      (P.κ₁ / (‖x t 0 - x t 1‖ + P.L) ^ P.γ * ((W t 0).S * (W t 1).I + (W t 1).S * (W t 0).I) -
        b * ((W t 0).I + (W t 1).I)) (Ici t) t := by
  refine (((hSol.hasDerivWithinAt_I ht 0).mono (Ici_subset_Ici.mpr ht)).add
    ((hSol.hasDerivWithinAt_I ht 1).mono (Ici_subset_Ici.mpr ht))).congr_deriv ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, interactionWeight_self, interactionWeight_self,
    interactionWeight_of_ne P.hL P.γ (x t) Fin.zero_ne_one,
    interactionWeight_of_ne P.hL P.γ (x t) Fin.zero_ne_one.symm,
    norm_sub_rev (x t 1) (x t 0), hb_eq 0, hb_eq 1]
  simp only [zero_mul, zero_add, add_zero]; rw [div_eq_mul_inv]; ring

private lemma two_particle_decay_of_const_pos {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b)
    (hb_thresh : 2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b) :
    ∃ ε_star > (0 : ℝ), ∃ t_eps > (0 : ℝ), ∀ A > (0 : ℝ), ∃ t₀ ≥ t_eps,
      ∀ t > t₀, |(W t 0).I + (W t 1).I| < A * Real.exp (-(b / 2) * t) := by
  let r_inf := twoParticleEqDist P
  have hr_inf : 0 < r_inf := twoParticleEqDist_pos hκ₂ hκ₃
  let g : ℝ → ℝ := fun ε ↦ P.κ₁ / (r_inf - ε + P.L) ^ P.γ
  have hg_cont : ContinuousAt g 0 := by
    have hbase : 0 < r_inf - (0 : ℝ) + P.L := by linarith [P.hL]
    exact ContinuousAt.div continuousAt_const (((continuousAt_const.sub continuousAt_id).add
      continuousAt_const).rpow_const (Or.inl hbase.ne')) (Real.rpow_pos_of_pos hbase _).ne'
  have hg0 : g 0 < b / 2 := by
    dsimp only [g]; rw [sub_zero]
    have := div_lt_div_of_pos_right hb_thresh zero_lt_two
    have heq : (2 * P.κ₁ / (r_inf + P.L) ^ P.γ) / 2 = P.κ₁ / (r_inf + P.L) ^ P.γ := by ring
    linarith
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.tendsto_nhds_nhds.mp hg_cont.tendsto (b / 2 - g 0) (sub_pos.mpr hg0)
  let ε_star := min (r_inf / 2) (δ / 2)
  have hε_pos : 0 < ε_star := lt_min (half_pos hr_inf) (half_pos hδ)
  have hε_lt_r : ε_star < r_inf := (min_le_left _ _).trans_lt (half_lt_self hr_inf)
  have hlt_half : g ε_star < b / 2 := by
    have hdist : dist ε_star 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_prop hdist)).2]
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp (two_particle_dist_tendsto hSol hκ₂ hκ₃))
    ε_star hε_pos
  let t_eps := max 1 T₁
  have ht_eps_pos : 0 < t_eps := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let μ := b - g ε_star
  have hμ_gt : b / 2 < μ := by dsimp only [μ]; linarith
  have hV_le : ∀ s ∈ Ici t_eps,
      P.κ₁ / (‖x s 0 - x s 1‖ + P.L) ^ P.γ * ((W s 0).S * (W s 1).I + (W s 1).S * (W s 0).I) -
        b * ((W s 0).I + (W s 1).I) ≤ -μ * ((W s 0).I + (W s 1).I) := fun s hs ↦ by
    have hs_nn : 0 ≤ s := ht_eps_pos.le.trans hs
    have h0 := mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs_nn 0)
    have h1 := mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs_nn 1)
    have hdist_s : r_inf - ε_star < ‖x s 0 - x s 1‖ := by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hT₁ s ((le_max_right _ _).trans hs))).1]
    have hdiv_le : P.κ₁ / (‖x s 0 - x s 1‖ + P.L) ^ P.γ ≤ g ε_star :=
      div_le_div_of_nonneg_left P.hκ₁ (Real.rpow_pos_of_pos (by linarith [P.hL, hε_lt_r]) _)
        (Real.rpow_le_rpow (by linarith [P.hL, hε_lt_r]) (by linarith) P.hγ)
    have hSI_le : (W s 0).S * (W s 1).I + (W s 1).S * (W s 0).I ≤ (W s 0).I + (W s 1).I := by
      nlinarith [h0.2.1, h0.2.2.1, h1.2.1, h1.2.2.1]
    have hflux1 : P.κ₁ / (‖x s 0 - x s 1‖ + P.L) ^ P.γ *
        ((W s 0).S * (W s 1).I + (W s 1).S * (W s 0).I) ≤ g ε_star * ((W s 0).I + (W s 1).I) :=
      (mul_le_mul_of_nonneg_left hSI_le
        (div_nonneg P.hκ₁ (Real.rpow_nonneg (add_nonneg (norm_nonneg _) P.hL.le) _))).trans
        (mul_le_mul_of_nonneg_right hdiv_le (add_nonneg h0.2.2.1 h1.2.2.1))
    dsimp only [μ]; linarith
  have hdecay : ∀ t ≥ t_eps, (W t 0).I + (W t 1).I ≤
      ((W t_eps 0).I + (W t_eps 1).I) * Real.exp (-μ * (t - t_eps)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (((hSol.continuousOn_I 0).add (hSol.continuousOn_I 1)).mono
        (Ici_subset_Ici.mpr ht_eps_pos.le))
      (fun s hs ↦ two_particle_infection_sum_deriv hSol hb_eq (ht_eps_pos.le.trans hs)) hV_le ht
  refine ⟨ε_star, hε_pos, t_eps, ht_eps_pos, fun A hA ↦ ?_⟩
  let C₀ := ((W t_eps 0).I + (W t_eps 1).I) * Real.exp (μ * t_eps)
  have hgap_pos : 0 < μ - b / 2 := sub_pos.mpr hμ_gt
  have hC0_nn : 0 ≤ C₀ := mul_nonneg (add_nonneg
    (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht_eps_pos.le 0)).2.2.1
    (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht_eps_pos.le 1)).2.2.1) (Real.exp_pos _).le
  obtain ⟨t₀, ht₀_ge, ht₀_bound⟩ : ∃ t₀ ≥ t_eps, C₀ * Real.exp (-(μ - b / 2) * t₀) < A := by
    rcases le_or_gt C₀ 0 with hC0 | hC0
    · exact ⟨t_eps, le_rfl, (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.exp_pos _).le).trans_lt hA⟩
    · let t₀ := max t_eps ((Real.log (C₀ / A) + 1) / (μ - b / 2))
      refine ⟨t₀, le_max_left _ _, ?_⟩
      have harg : Real.log (C₀ / A) < (μ - b / 2) * t₀ := by
        have h2 := mul_le_mul_of_nonneg_left
          (le_max_right t_eps ((Real.log (C₀ / A) + 1) / (μ - b / 2))) hgap_pos.le
        rw [mul_div_cancel₀ _ hgap_pos.ne'] at h2; linarith
      have h4 : C₀ < A * Real.exp ((μ - b / 2) * t₀) := (div_lt_iff₀' hA).mp
        (by rw [← Real.exp_log (div_pos hC0 hA)]; exact Real.exp_lt_exp.mpr harg)
      calc C₀ * Real.exp (-(μ - b / 2) * t₀)
          < A * Real.exp ((μ - b / 2) * t₀) * Real.exp (-(μ - b / 2) * t₀) :=
            mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
        _ = A := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨t₀, ht₀_ge, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht_eps_pos.le.trans (ht₀_ge.trans ht.le)
  rw [abs_of_nonneg (add_nonneg
    (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht_nn 0)).2.2.1
    (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht_nn 1)).2.2.1)]
  have hmul_strict : C₀ * Real.exp (-(μ - b / 2) * t) < A :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hgap_pos, ht])) hC0_nn).trans_lt
      ht₀_bound
  calc (W t 0).I + (W t 1).I
      ≤ ((W t_eps 0).I + (W t_eps 1).I) * Real.exp (-μ * (t - t_eps)) :=
        hdecay t (ht₀_ge.trans ht.le)
    _ = C₀ * Real.exp (-(μ - b / 2) * t) * Real.exp (-(b / 2) * t) := by
        dsimp only [C₀]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ < A * Real.exp (-(b / 2) * t) := mul_lt_mul_of_pos_right hmul_strict (Real.exp_pos _)

/-- **Two-Particle Infection Decay (`SIR.tex` lines 1311–1343)**: under `P.b i = b` and
`2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b`, `(W t 0).I + (W t 1).I` decays exponentially at
rate `b / 2`. -/
theorem theorem_6_2_two_particle_decay {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b)
    (hb_thresh : 2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b) :
    ∃ A > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t > t₀,
      |(W t 0).I + (W t 1).I| < A * Real.exp (-(b / 2) * t) := by
  obtain ⟨_, _, t_eps, ht_eps, hA_all⟩ :=
    two_particle_decay_of_const_pos hSol hκ₂ hκ₃ hb_eq hb_thresh
  obtain ⟨t₀, ht₀_ge, hbound⟩ := hA_all 1 zero_lt_one
  exact ⟨1, zero_lt_one, t₀, ht_eps.trans_le ht₀_ge, hbound⟩

/-- **Explicit-Constant Two-Particle Infection Decay (`SIR.tex` lines 1311–1323)**: when
`0 < (W₀ 0).I + (W₀ 1).I`, the decay bound holds with
`A = Real.exp t_eps * ∫ τ in 0..t_eps, ((W τ 0).I + (W τ 1).I)`. -/
theorem theorem_6_2_two_particle_decay_explicit_A {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b)
    (hb_thresh : 2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b)
    (hI_pos : 0 < (W₀ 0).I + (W₀ 1).I) :
    ∃ ε_star > (0 : ℝ), ∃ t_eps > (0 : ℝ), ∃ t₀ ≥ t_eps,
      let A := Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I)
      0 < A ∧ ∀ t > t₀, |(W t 0).I + (W t 1).I| < A * Real.exp (-(b / 2) * t) := by
  obtain ⟨ε_star, hε_pos, t_eps, ht_eps_pos, hA_all⟩ :=
    two_particle_decay_of_const_pos hSol hκ₂ hκ₃ hb_eq hb_thresh
  let A := Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I)
  have hA : 0 < A := mul_pos (Real.exp_pos _) (intervalIntegral.integral_pos ht_eps_pos
    (((hSol.continuousOn_I 0).add (hSol.continuousOn_I 1)).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ add_nonneg (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hτ.1.le 0)).2.2.1
      (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hτ.1.le 1)).2.2.1)
    ⟨0, ⟨le_rfl, ht_eps_pos.le⟩, by simpa only [hSol.W_zero] using hI_pos⟩)
  obtain ⟨t₀, ht₀_ge, hbound⟩ := hA_all A hA
  exact ⟨ε_star, hε_pos, t_eps, ht_eps_pos, t₀, ht₀_ge, hA, hbound⟩

/-- **Necessity of `0 < (W₀ 0).I + (W₀ 1).I` in `theorem_6_2_two_particle_decay_explicit_A`**:
for `N = 2`, `d = 1`, `P : FlockInteraction 2` (`α = 1`, `β = 2`, `L = 3`, `γ = 3`,
`ε_a = ε_r = 1 / 5`, `κ₁ = κ₂ = 1`, `κ₃ = 5`, `P.b i = 1 > 2 * P.κ₁ / (r_∞ + P.L) ^ P.γ`),
stationary equilibrium separation `‖x₀ 0 - x₀ 1‖ = twoParticleEqDist P`, and completely
susceptible initial states `W₀ = ((1, 0, 0), (1, 0, 0))`, the global classical solution `(W, x)`
satisfies `I₀ + I₁ ≡ 0`, so `A := Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I)`
equals `0` for every `t_eps > 0`, refuting `0 < A` (`SIR.tex` lines 1317–1322). -/
theorem counterexample_theorem_6_2_zero_infection :
    ∃ (P : FlockInteraction 2) (W₀ : Fin 2 → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (W : ℝ → Fin 2 → SIRCompartment)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      0 < P.κ₂ ∧ 0 < P.κ₃ ∧ (∀ i : Fin 2, P.b i = b) ∧
      2 * P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ < b ∧
      IsSIRFlockSolution P W₀ x₀ W x ∧
      ∀ t_eps : ℝ,
        let A := Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I)
        A = 0 ∧ ¬ 0 < A := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two,
      L := 3, hL := by norm_num, γ := 3, hγ := by norm_num,
      ε_a := 1 / 5, hε_a := by norm_num, ε_r := 1 / 5, hε_r := by norm_num,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 1, hκ₂ := zero_le_one, κ₃ := 5, hκ₃ := by norm_num,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  have hκ₂ : 0 < P.κ₂ := one_pos
  have hκ₃ : 0 < P.κ₃ := by dsimp only [P]; norm_num
  let r_inf : ℝ := twoParticleEqDist P
  have hr_inf : 0 < r_inf := twoParticleEqDist_pos hκ₂ hκ₃
  have hb_thresh : 2 * P.κ₁ / (r_inf + P.L) ^ P.γ < 1 := by
    change 2 * (1 : ℝ) / (r_inf + 3) ^ (3 : ℝ) < 1
    have hpow : (27 : ℝ) ≤ (r_inf + 3) ^ (3 : ℝ) := by
      have h3 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h3]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [mul_one, div_lt_one (Real.rpow_pos_of_pos (by linarith) _)]
    linarith
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let W₀ : Fin 2 → SIRCompartment := fun _ ↦ (1, 0, 0)
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then 0 else r_inf • u₀
  let W : ℝ → Fin 2 → SIRCompartment := fun _ ↦ W₀
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx0_diff : x₀ 1 - x₀ 0 = r_inf • u₀ := by simp [x₀, h10]
  have hx1_diff : x₀ 0 - x₀ 1 = -(r_inf • u₀) := by rw [← hx0_diff]; abel
  have hx10 : ‖x₀ 1 - x₀ 0‖ = r_inf := by
    rw [hx0_diff, norm_smul, hu₀, mul_one, Real.norm_eq_abs, abs_of_pos hr_inf]
  have hx01 : ‖x₀ 0 - x₀ 1‖ = r_inf := by rw [norm_sub_rev, hx10]
  have hnc : IsNoncollisional x₀ := isNoncollisional_iff.mpr fun i j hij heq ↦ by
    have hn : ‖x₀ i - x₀ j‖ = r_inf := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hx01
      · exact hx10
      · exact absurd rfl hij
    rw [heq, sub_self, norm_zero] at hn; linarith
  have ha_eq : ∀ i j : Fin 2, attrWeight P.ε_a (W₀ i) (W₀ j) = 1 + P.ε_a := fun i j ↦ by
    simp [W₀, attrWeight_def, similarityKernel_def]
  have hr_eq : ∀ i j : Fin 2, repWeight P.ε_r (W₀ i) (W₀ j) = P.ε_r := fun i j ↦ by
    simp [W₀, repWeight_def]
  have hden : 1 + P.ε_a ≠ 0 := (add_pos one_pos P.hε_a).ne'
  have hr_pow : r_inf ^ (P.β - P.α) = P.κ₃ * P.ε_r / (P.κ₂ * (1 + P.ε_a)) := by
    dsimp only [r_inf, twoParticleEqDist]
    rw [← Real.rpow_mul (div_pos (mul_pos hκ₃ P.hε_r) (mul_pos hκ₂ (add_pos one_pos P.hε_a))).le,
      one_div_mul_cancel P.β_sub_α_pos.ne', Real.rpow_one]
  have hbal : (P.κ₂ / 2) * ((1 + P.ε_a) * r_inf ^ (-P.α)) -
      (P.κ₃ / 2) * (P.ε_r * r_inf ^ (-P.β)) = 0 := by
    have hsub : r_inf ^ (-P.α) = r_inf ^ (P.β - P.α) * r_inf ^ (-P.β) := by
      rw [← Real.rpow_add hr_inf]; congr 1; ring
    rw [hsub, hr_pow]; field_simp [hκ₂.ne', hden]; ring
  have hpos0 : posDeriv P W₀ x₀ 0 = 0 := by
    rw [posDeriv_eq_sub]
    change (P.κ₂ / 2) • ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (attrWeight P.ε_a (W₀ 0) (W₀ j) * ‖x₀ j - x₀ 0‖ ^ (-P.α)) • (x₀ j - x₀ 0) -
      (P.κ₃ / 2) • ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (repWeight P.ε_r (W₀ 0) (W₀ j) * ‖x₀ j - x₀ 0‖ ^ (-P.β)) • (x₀ j - x₀ 0) = 0
    simp only [erase_zero_fin2, Finset.sum_singleton, ha_eq, hr_eq]
    rw [hx10, hx0_diff]
    simp_rw [smul_smul]
    rw [← sub_smul, show P.κ₂ / 2 * ((1 + P.ε_a) * r_inf ^ (-P.α) * r_inf) -
        P.κ₃ / 2 * (P.ε_r * r_inf ^ (-P.β) * r_inf) =
      (P.κ₂ / 2 * ((1 + P.ε_a) * r_inf ^ (-P.α)) -
        P.κ₃ / 2 * (P.ε_r * r_inf ^ (-P.β))) * r_inf by ring, hbal, zero_mul, zero_smul]
  have hpos1 : posDeriv P W₀ x₀ 1 = 0 := by
    rw [posDeriv_eq_sub]
    change (P.κ₂ / 2) • ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (attrWeight P.ε_a (W₀ 1) (W₀ j) * ‖x₀ j - x₀ 1‖ ^ (-P.α)) • (x₀ j - x₀ 1) -
      (P.κ₃ / 2) • ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (repWeight P.ε_r (W₀ 1) (W₀ j) * ‖x₀ j - x₀ 1‖ ^ (-P.β)) • (x₀ j - x₀ 1) = 0
    simp only [erase_one_fin2, Finset.sum_singleton, ha_eq, hr_eq]
    rw [hx01, hx1_diff]
    simp_rw [smul_neg, smul_smul]
    rw [neg_sub_neg, ← sub_smul,
      show P.κ₃ / 2 * (P.ε_r * r_inf ^ (-P.β) * r_inf) -
          P.κ₂ / 2 * ((1 + P.ε_a) * r_inf ^ (-P.α) * r_inf) =
        -(P.κ₂ / 2 * ((1 + P.ε_a) * r_inf ^ (-P.α)) -
          P.κ₃ / 2 * (P.ε_r * r_inf ^ (-P.β))) * r_inf by ring,
      hbal, neg_zero, zero_mul, zero_smul]
  have hpos_zero : ∀ i : Fin 2, posDeriv P W₀ x₀ i = 0 := fun i ↦ by
    fin_cases i
    · exact hpos0
    · exact hpos1
  have hepid_zero : ∀ i : Fin 2, epidemicDeriv P W₀ x₀ i = 0 := fun i ↦ by
    rw [SIRCompartment.ext_iff, epidemicDeriv_S, epidemicDeriv_I, epidemicDeriv_R]
    simp [W₀, SIRCompartment.S_def, SIRCompartment.I_def, SIRCompartment.R_def]
  have hSol : IsSIRFlockSolution P W₀ x₀ W x := by
    rw [isSIRFlockSolution_iff]
    refine ⟨fun i ↦ by rw [mem_epidemicSimplex_iff]; norm_num [W₀], fun _ _ ↦ hnc,
      continuousOn_const, continuousOn_const, rfl, rfl, fun t _ i ↦ ?_, fun t _ i ↦ ?_⟩
    · rw [hepid_zero i]; exact hasDerivWithinAt_const t (Ici 0) (W₀ i)
    · rw [hpos_zero i]; exact hasDerivWithinAt_const t (Ici 0) (x₀ i)
  refine ⟨P, W₀, x₀, W, x, 1, hκ₂, hκ₃, fun _ ↦ rfl, hb_thresh, hSol, fun t_eps ↦ ?_⟩
  have hA0 : Real.exp t_eps * ∫ τ in (0 : ℝ)..t_eps, ((W τ 0).I + (W τ 1).I) = 0 := by
    simp [W, W₀]
  exact ⟨hA0, by rw [hA0]; exact lt_irrefl 0⟩

/-! ### Total Infection Integrability, Case A Eigenvalues/Decay, and Case B Bound -/

private lemma two_particle_caseA_decay {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b) {S_inf R_inf : Fin 2 → ℝ}
    (hmem_inf : ∀ i : Fin 2, (S_inf i, (0 : ℝ), R_inf i) ∈ epidemicSimplex)
    (hW_lim : ∀ i : Fin 2, Tendsto (fun t ↦ W t i) atTop (𝓝 (S_inf i, 0, R_inf i)))
    (hcaseA : (P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ) *
      Real.sqrt (S_inf 0 * S_inf 1) < b) :
    ∃ C > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      (W t 0).I + (W t 1).I ≤ C * Real.exp (-lam * t) := by
  let a_inf : ℝ := P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ
  have ha_inf_nn : 0 ≤ a_inf := div_nonneg P.hκ₁
    (Real.rpow_nonneg (add_nonneg (twoParticleEqDist_pos hκ₂ hκ₃).le P.hL.le) _)
  let f_δ : ℝ → ℝ := fun δ ↦ a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))
  have hf_cont : ContinuousAt f_δ 0 := continuousAt_const.mul
    (((continuousAt_const.add continuousAt_id).mul
      (continuousAt_const.add continuousAt_id)).sqrt)
  have hf0 : f_δ 0 < b := by simpa only [f_δ, add_zero] using hcaseA
  obtain ⟨r, hr_pos, hr_lt⟩ :=
    Metric.mem_nhds_iff.mp (hf_cont.tendsto.eventually (Iio_mem_nhds hf0))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_lt : a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ)) < b := by
    have hmem : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hr_pos
    have hmem_lt : f_δ δ < b := hr_lt hmem
    exact hmem_lt
  have hS_nn : ∀ i : Fin 2, 0 ≤ S_inf i := fun i ↦ (mem_epidemicSimplex_iff.mp (hmem_inf i)).1
  let c₀ : ℝ := Real.sqrt (S_inf 1 + δ)
  let c₁ : ℝ := Real.sqrt (S_inf 0 + δ)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by linarith [hS_nn 1])
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by linarith [hS_nn 0])
  let η : ℝ := b - a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))
  have hη_pos : 0 < η := sub_pos.mpr hδ_lt
  let μ : ℝ := η / 2
  have hμ_pos : 0 < μ := half_pos hη_pos
  let a_fn : ℝ → ℝ := fun s ↦ P.κ₁ / (‖x s 0 - x s 1‖ + P.L) ^ P.γ
  have ha_lim : Tendsto a_fn atTop (𝓝 a_inf) := by
    have hbase : 0 < twoParticleEqDist P + P.L := add_pos (twoParticleEqDist_pos hκ₂ hκ₃) P.hL
    have hrpow : Tendsto (fun s ↦ (‖x s 0 - x s 1‖ + P.L) ^ P.γ) atTop
        (𝓝 ((twoParticleEqDist P + P.L) ^ P.γ)) :=
      (Real.continuousAt_rpow_const _ P.γ (Or.inl hbase.ne')).tendsto.comp
        ((two_particle_dist_tendsto hSol hκ₂ hκ₃).add tendsto_const_nhds)
    exact tendsto_const_nhds.div hrpow (Real.rpow_pos_of_pos hbase _).ne'
  have hS_lim : ∀ i : Fin 2, Tendsto (fun s ↦ (W s i).S) atTop (𝓝 (S_inf i)) := fun i ↦
    (continuous_fst.continuousAt.tendsto.comp (hW_lim i))
  have hcof_lim0 : Tendsto (fun s ↦ c₁ * (a_fn s * (W s 1).S) - c₀ * b) atTop
      (𝓝 (c₁ * (a_inf * S_inf 1) - c₀ * b)) :=
    ((tendsto_const_nhds.mul (ha_lim.mul (hS_lim 1))).sub tendsto_const_nhds)
  have hcof_lim1 : Tendsto (fun s ↦ c₀ * (a_fn s * (W s 0).S) - c₁ * b) atTop
      (𝓝 (c₀ * (a_inf * S_inf 0) - c₁ * b)) :=
    ((tendsto_const_nhds.mul (ha_lim.mul (hS_lim 0))).sub tendsto_const_nhds)
  have hsqrt_mul : c₁ * c₀ = Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ)) := by
    dsimp only [c₁, c₀]; rw [← Real.sqrt_mul (by linarith [hS_nn 0])]
  have hcof_lt0 : c₁ * (a_inf * S_inf 1) - c₀ * b < -μ * c₀ := by
    have hle1 : S_inf 1 ≤ c₀ * c₀ := by
      dsimp only [c₀]; rw [Real.mul_self_sqrt (by linarith [hS_nn 1])]; linarith
    have hprod :
        c₁ * (a_inf * S_inf 1) ≤ c₀ * (a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))) := by
      rw [← hsqrt_mul]
      calc c₁ * (a_inf * S_inf 1) = (c₁ * a_inf) * S_inf 1 := by ring
        _ ≤ (c₁ * a_inf) * (c₀ * c₀) :=
            mul_le_mul_of_nonneg_left hle1 (mul_nonneg hc₁_pos.le ha_inf_nn)
        _ = c₀ * (a_inf * (c₁ * c₀)) := by ring
    have hsub_eq : c₀ * (a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))) - c₀ * b = -η * c₀ := by
      dsimp only [η]; ring
    have hmu_lt : -η * c₀ < -μ * c₀ := by dsimp only [μ]; nlinarith
    linarith
  have hcof_lt1 : c₀ * (a_inf * S_inf 0) - c₁ * b < -μ * c₁ := by
    have hle0 : S_inf 0 ≤ c₁ * c₁ := by
      dsimp only [c₁]; rw [Real.mul_self_sqrt (by linarith [hS_nn 0])]; linarith
    have hprod :
        c₀ * (a_inf * S_inf 0) ≤ c₁ * (a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))) := by
      rw [← hsqrt_mul]
      calc c₀ * (a_inf * S_inf 0) = (c₀ * a_inf) * S_inf 0 := by ring
        _ ≤ (c₀ * a_inf) * (c₁ * c₁) :=
            mul_le_mul_of_nonneg_left hle0 (mul_nonneg hc₀_pos.le ha_inf_nn)
        _ = c₁ * (a_inf * (c₁ * c₀)) := by ring
    have hsub_eq : c₁ * (a_inf * Real.sqrt ((S_inf 0 + δ) * (S_inf 1 + δ))) - c₁ * b = -η * c₁ := by
      dsimp only [η]; ring
    have hmu_lt : -η * c₁ < -μ * c₁ := by dsimp only [μ]; nlinarith
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (((hcof_lim0.eventually (Iio_mem_nhds hcof_lt0)).and
      (hcof_lim1.eventually (Iio_mem_nhds hcof_lt1))).and (eventually_ge_atTop (0 : ℝ)))
  let T₁ : ℝ := max T₀ 0
  have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
  let V : ℝ → ℝ := fun s ↦ c₀ * (W s 0).I + c₁ * (W s 1).I
  let V' : ℝ → ℝ := fun s ↦
    c₀ * (epidemicDeriv P (W s) (x s) 0).I + c₁ * (epidemicDeriv P (W s) (x s) 1).I
  have hV_cont : ContinuousOn V (Ici T₁) :=
    ((continuousOn_const.mul (hSol.continuousOn_I 0)).add
      (continuousOn_const.mul (hSol.continuousOn_I 1))).mono (Ici_subset_Ici.mpr hT₁_nn)
  have hV_d : ∀ s ∈ Ici T₁, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hs_nn : 0 ≤ s := hT₁_nn.trans hs
    have hs0 := (hSol.hasDerivWithinAt_I hs_nn 0).mono (Ici_subset_Ici.mpr hs_nn)
    have hs1 := (hSol.hasDerivWithinAt_I hs_nn 1).mono (Ici_subset_Ici.mpr hs_nn)
    exact ((hs0.const_mul c₀).fun_add (hs1.const_mul c₁)).congr_deriv
      (by simp [V', epidemicDeriv_I])
  have hV_le : ∀ s ∈ Ici T₁, V' s ≤ -μ * V s := fun s hs ↦ by
    have hs_nn : 0 ≤ s := hT₁_nn.trans hs
    have h_eq0 : (epidemicDeriv P (W s) (x s) 0).I =
        a_fn s * (W s 0).S * (W s 1).I - b * (W s 0).I := by
      simp only [epidemicDeriv_I, Fin.sum_univ_two, interactionWeight_self,
        interactionWeight_of_ne P.hL P.γ (x s) Fin.zero_ne_one, hb_eq 0, a_fn]
      rw [div_eq_mul_inv]; ring
    have h_eq1 : (epidemicDeriv P (W s) (x s) 1).I =
        a_fn s * (W s 1).S * (W s 0).I - b * (W s 1).I := by
      simp only [epidemicDeriv_I, Fin.sum_univ_two, interactionWeight_self,
        interactionWeight_of_ne P.hL P.γ (x s) Fin.zero_ne_one.symm, hb_eq 1, a_fn,
        norm_sub_rev (x s 1) (x s 0)]
      rw [div_eq_mul_inv]; ring
    have hV'_eq : V' s = (c₁ * (a_fn s * (W s 1).S) - c₀ * b) * (W s 0).I +
        (c₀ * (a_fn s * (W s 0).S) - c₁ * b) * (W s 1).I := by
      dsimp only [V']; rw [h_eq0, h_eq1]; ring
    have hbounds := hT₀ s ((le_max_left T₀ 0).trans hs)
    have hI0_nn := (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs_nn 0)).2.2.1
    have hI1_nn := (mem_epidemicSimplex_iff.mp (hSol.mem_simplex hs_nn 1)).2.2.1
    have hb0 := mul_le_mul_of_nonneg_right hbounds.1.1.le hI0_nn
    have hb1 := mul_le_mul_of_nonneg_right hbounds.1.2.le hI1_nn
    rw [hV'_eq]; dsimp only [V]; linarith
  have hV_decay : ∀ t ≥ T₁, V t ≤ V T₁ * Real.exp (-μ * (t - T₁)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_d hV_le ht
  let c_min : ℝ := min c₀ c₁
  have hc_min_pos : 0 < c_min := lt_min hc₀_pos hc₁_pos
  let C : ℝ := max 1 (max (2 * Real.exp (μ * T₁)) (V T₁ * Real.exp (μ * T₁) / c_min))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, μ, hμ_pos, fun t ht ↦ ?_⟩
  have hI0_mem := mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht 0)
  have hI1_mem := mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht 1)
  rcases le_or_gt t T₁ with hle | hlt
  · have hexp_ge : 1 ≤ Real.exp (μ * T₁) * Real.exp (-μ * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    have h2 : (W t 0).I + (W t 1).I ≤ 2 := by linarith [hI0_mem.2.1, hI1_mem.2.1]
    have hC_ge : 2 * Real.exp (μ * T₁) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc (W t 0).I + (W t 1).I ≤ 2 * (Real.exp (μ * T₁) * Real.exp (-μ * t)) := by nlinarith
      _ = (2 * Real.exp (μ * T₁)) * Real.exp (-μ * t) := by ring
      _ ≤ C * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
  · have hc_min_mul : c_min * ((W t 0).I + (W t 1).I) ≤ V t := by
      dsimp only [V]
      have h0 := mul_le_mul_of_nonneg_right (min_le_left c₀ c₁ : c_min ≤ c₀) hI0_mem.2.2.1
      have h1 := mul_le_mul_of_nonneg_right (min_le_right c₀ c₁ : c_min ≤ c₁) hI1_mem.2.2.1
      linarith
    have hV_t : V t ≤ (V T₁ * Real.exp (μ * T₁)) * Real.exp (-μ * t) := by
      have hd := hV_decay t hlt.le
      rw [show -μ * (t - T₁) = μ * T₁ + (-μ * t) by ring, Real.exp_add, ← mul_assoc] at hd
      exact hd
    have hdiv : (W t 0).I + (W t 1).I ≤
        (V T₁ * Real.exp (μ * T₁) / c_min) * Real.exp (-μ * t) := by
      have h1 : (W t 0).I + (W t 1).I ≤ V t / c_min := (le_div_iff₀' hc_min_pos).mpr hc_min_mul
      have h2 := (div_le_div_of_nonneg_right hV_t hc_min_pos.le).trans_eq
        (mul_div_right_comm (V T₁ * Real.exp (μ * T₁)) (Real.exp (-μ * t)) c_min)
      exact h1.trans h2
    have hC_ge : V T₁ * Real.exp (μ * T₁) / c_min ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le)

private lemma two_particle_caseA_jacobian {a_inf b S0 S1 : ℝ} (hb_pos : 0 < b)
    (ha_inf_nn : 0 ≤ a_inf) (hS0_nn : 0 ≤ S0) (hS1_nn : 0 ≤ S1)
    (hcaseA : a_inf * Real.sqrt (S0 * S1) < b) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-b, a_inf * S0; a_inf * S1, -b]
    let lam_minus := -b - a_inf * Real.sqrt (S0 * S1)
    let lam_plus := -b + a_inf * Real.sqrt (S0 * S1)
    lam_minus < 0 ∧ lam_plus < 0 ∧
      (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 ↔
        μ = lam_minus ∨ μ = lam_plus) ∧
      (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 → μ < 0) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_minus • v) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_plus • v) := by
  intro J lam_minus lam_plus
  have hsqrt_nn : 0 ≤ Real.sqrt (S0 * S1) := Real.sqrt_nonneg _
  have hlam_minus_lt : lam_minus < 0 := by
    dsimp only [lam_minus]; linarith [mul_nonneg ha_inf_nn hsqrt_nn]
  have hlam_plus_lt : lam_plus < 0 := by dsimp only [lam_plus]; linarith
  have hdet_eq : ∀ μ : ℝ,
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = (μ - lam_minus) * (μ - lam_plus) := fun μ ↦ by
    rw [Matrix.det_fin_two]
    simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt (S0 * S1) ^ 2 = S0 * S1 := Real.sq_sqrt (mul_nonneg hS0_nn hS1_nn)
    dsimp only [lam_minus, lam_plus]
    calc (μ - -b) * (μ - -b) - (0 - a_inf * S0) * (0 - a_inf * S1)
        = (μ + b) ^ 2 - a_inf ^ 2 * (S0 * S1) := by ring
      _ = (μ + b) ^ 2 - a_inf ^ 2 * Real.sqrt (S0 * S1) ^ 2 := by rw [hsq]
      _ = (μ - (-b - a_inf * Real.sqrt (S0 * S1))) * (μ - (-b + a_inf * Real.sqrt (S0 * S1))) := by
          ring
  have hroots : ∀ μ : ℝ,
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 ↔ μ = lam_minus ∨ μ = lam_plus := fun μ ↦ by
    rw [hdet_eq μ, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hroot_neg : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 → μ < 0 := by
    intro μ hμ; rcases (hroots μ).mp hμ with rfl | rfl <;> assumption
  refine ⟨hlam_minus_lt, hlam_plus_lt, hroots, hroot_neg, ?_, ?_⟩
  · by_cases hS0 : S0 = 0
    · refine ⟨![0, 1], fun h ↦ one_ne_zero (congr_fun h 1), ?_⟩
      ext i; change (∑ j : Fin 2, J i j * ![0, 1] j) = lam_minus * ![0, 1] i
      fin_cases i <;> simp [Fin.sum_univ_two, J, lam_minus, hS0]
    · refine ⟨![S0, -Real.sqrt (S0 * S1)], fun h ↦ hS0 (congr_fun h 0), ?_⟩
      have h0 : (J.mulVec ![S0, -Real.sqrt (S0 * S1)]) 0 =
          (lam_minus • ![S0, -Real.sqrt (S0 * S1)]) 0 := by
        change (∑ j : Fin 2, J 0 j * ![S0, -Real.sqrt (S0 * S1)] j) =
          lam_minus * ![S0, -Real.sqrt (S0 * S1)] 0
        simp [Fin.sum_univ_two, J, lam_minus]; ring
      have h1 : (J.mulVec ![S0, -Real.sqrt (S0 * S1)]) 1 =
          (lam_minus • ![S0, -Real.sqrt (S0 * S1)]) 1 := by
        change (∑ j : Fin 2, J 1 j * ![S0, -Real.sqrt (S0 * S1)] j) =
          lam_minus * ![S0, -Real.sqrt (S0 * S1)] 1
        simp only [Fin.sum_univ_two, J, lam_minus, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg]
        have hsq : Real.sqrt (S0 * S1) * Real.sqrt (S0 * S1) = S0 * S1 :=
          Real.mul_self_sqrt (mul_nonneg hS0_nn hS1_nn)
        nlinarith [hsq]
      ext i; fin_cases i
      · exact h0
      · exact h1
  · by_cases hS0 : S0 = 0
    · refine ⟨![0, 1], fun h ↦ one_ne_zero (congr_fun h 1), ?_⟩
      ext i; change (∑ j : Fin 2, J i j * ![0, 1] j) = lam_plus * ![0, 1] i
      fin_cases i <;> simp [Fin.sum_univ_two, J, lam_plus, hS0]
    · refine ⟨![S0, Real.sqrt (S0 * S1)], fun h ↦ hS0 (congr_fun h 0), ?_⟩
      have h0 : (J.mulVec ![S0, Real.sqrt (S0 * S1)]) 0 =
          (lam_plus • ![S0, Real.sqrt (S0 * S1)]) 0 := by
        change (∑ j : Fin 2, J 0 j * ![S0, Real.sqrt (S0 * S1)] j) =
          lam_plus * ![S0, Real.sqrt (S0 * S1)] 0
        simp [Fin.sum_univ_two, J, lam_plus]; ring
      have h1 : (J.mulVec ![S0, Real.sqrt (S0 * S1)]) 1 =
          (lam_plus • ![S0, Real.sqrt (S0 * S1)]) 1 := by
        change (∑ j : Fin 2, J 1 j * ![S0, Real.sqrt (S0 * S1)] j) =
          lam_plus * ![S0, Real.sqrt (S0 * S1)] 1
        simp only [Fin.sum_univ_two, J, lam_plus, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsq : Real.sqrt (S0 * S1) * Real.sqrt (S0 * S1) = S0 * S1 :=
          Real.mul_self_sqrt (mul_nonneg hS0_nn hS1_nn)
        nlinarith [hsq]
      ext i; fin_cases i
      · exact h0
      · exact h1

/-- **Remark 6.1, Case A (`SIR.tex` lines 1354–1372)**: for `N = 2` with `0 < P.κ₁`, `0 < P.κ₂`,
`0 < P.κ₃`, `P.b i = b`, `R_i(0) = 0`, `S_∞ i = 1 - b ∫_0^∞ I_i`, and
`a_∞ = P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ`, whenever `a_∞ * √(S_∞ 0 * S_∞ 1) < b`, both
eigenvalues of the asymptotic `(I₁, I₂)` Jacobian matrix `!![-b, a_∞ * S_∞ 0; a_∞ * S_∞ 1, -b]`
are real and strictly negative, and `(W t 0).I + (W t 1).I` decays exponentially to `0` as
`t → +∞`. -/
theorem remark_6_1_case_a {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₁ : 0 < P.κ₁) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b) (hR₀ : ∀ i : Fin 2, (W₀ i).R = 0)
    (hcaseA : (P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ) *
        Real.sqrt ((1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I) *
          (1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I)) < b) :
    let a_inf := P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ
    let S0 := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I
    let S1 := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-b, a_inf * S0; a_inf * S1, -b]
    let lam_minus := -b - a_inf * Real.sqrt (S0 * S1)
    let lam_plus := -b + a_inf * Real.sqrt (S0 * S1)
    (lam_minus < 0 ∧ lam_plus < 0 ∧
      (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 ↔
        μ = lam_minus ∨ μ = lam_plus) ∧
      (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 → μ < 0) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_minus • v) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_plus • v)) ∧
    (∃ C > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      (W t 0).I + (W t 1).I ≤ C * Real.exp (-lam * t)) := by
  have hb_pos : 0 < b := hb_eq 0 ▸ P.hb 0
  obtain ⟨S_inf, R_inf, hmem_inf, hW_lim⟩ := (theorem_4_1_relaxation hSol).2.2.2
  have hR_int_eq (i : Fin 2) : R_inf i = b * ∫ τ in Ioi (0 : ℝ), (W τ i).I := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg (hSol.continuousOn_R i 0 le_rfl)
      (fun t ht ↦ (hSol.hasDerivAt_R ht i).congr_deriv (by rw [hb_eq i]))
      (fun t ht ↦ mul_nonneg hb_pos.le
        (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht.le i)).2.2.1)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (hW_lim i))
    dsimp only [Function.comp_apply] at hftc
    rw [hSol.W_zero, hR₀ i, sub_zero] at hftc; rw [← hftc, integral_const_mul]
  have hS_int_eq (i : Fin 2) : S_inf i = 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ i).I := by
    have hsum := (mem_epidemicSimplex_iff.mp (hmem_inf i)).2.2.2.2.2.2
    rw [← hR_int_eq i]; linarith
  have ha_inf_nn : 0 ≤ P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ :=
    div_nonneg hκ₁.le (Real.rpow_nonneg (add_nonneg (twoParticleEqDist_pos hκ₂ hκ₃).le P.hL.le) _)
  have hS0_nn : 0 ≤ 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I :=
    hS_int_eq 0 ▸ (mem_epidemicSimplex_iff.mp (hmem_inf 0)).1
  have hS1_nn : 0 ≤ 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I :=
    hS_int_eq 1 ▸ (mem_epidemicSimplex_iff.mp (hmem_inf 1)).1
  refine ⟨two_particle_caseA_jacobian hb_pos ha_inf_nn hS0_nn hS1_nn hcaseA, ?_⟩
  exact two_particle_caseA_decay hSol hκ₂ hκ₃ hb_eq hmem_inf hW_lim
    (by rwa [hS_int_eq 0, hS_int_eq 1])

/-- **Remark 6.1 (Total Infection Integrability, Case A, and Case B, `SIR.tex` lines 1344–1385)**:
for `N = 2` with `0 < P.κ₁`, `0 < P.κ₂`, `0 < P.κ₃`, `P.b i = b`, and `R_i(0) = 0`, proves improper
integrability of `I_i` on `(0, ∞)`, exact asymptotic identities `R_∞ i = b ∫_0^∞ I_i` and
`S_∞ i = 1 - b ∫_0^∞ I_i`, Case A (negative real eigenvalues of the asymptotic `(I₁, I₂)` Jacobian
and exponential decay of `I₁ + I₂`), and Case B (`∫_0^∞ (I₁ + I₂) ≤ 2/b - 2(r_∞ + L)^γ/κ₁`). -/
theorem remark_6_1_total_infection {d : ℕ} {P : FlockInteraction 2}
    {W₀ : Fin 2 → SIRCompartment} {x₀ : Fin 2 → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin 2 → SIRCompartment} {x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) (hκ₁ : 0 < P.κ₁) (hκ₂ : 0 < P.κ₂) (hκ₃ : 0 < P.κ₃)
    {b : ℝ} (hb_eq : ∀ i : Fin 2, P.b i = b) (hR₀ : ∀ i : Fin 2, (W₀ i).R = 0) :
    IntegrableOn (fun τ ↦ (W τ 0).I) (Ioi 0) volume ∧
      IntegrableOn (fun τ ↦ (W τ 1).I) (Ioi 0) volume ∧
      (∃ S_inf R_inf : Fin 2 → ℝ,
        (∀ i : Fin 2, (S_inf i, (0 : ℝ), R_inf i) ∈ epidemicSimplex) ∧
        (∀ i : Fin 2, Tendsto (fun t ↦ W t i) atTop (𝓝 (S_inf i, 0, R_inf i))) ∧
        (∀ i : Fin 2, R_inf i = b * ∫ τ in Ioi (0 : ℝ), (W τ i).I) ∧
        (∀ i : Fin 2, S_inf i = 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ i).I)) ∧
      (((P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ) *
          Real.sqrt ((1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I) *
            (1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I)) < b) →
        let a_inf := P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ
        let S0 := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I
        let S1 := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I
        let J : Matrix (Fin 2) (Fin 2) ℝ := !![-b, a_inf * S0; a_inf * S1, -b]
        let lam_minus := -b - a_inf * Real.sqrt (S0 * S1)
        let lam_plus := -b + a_inf * Real.sqrt (S0 * S1)
        (lam_minus < 0 ∧ lam_plus < 0 ∧
          (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 ↔
            μ = lam_minus ∨ μ = lam_plus) ∧
          (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J).det = 0 → μ < 0) ∧
          (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_minus • v) ∧
          (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J.mulVec v = lam_plus • v)) ∧
        (∃ C > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t ≥ (0 : ℝ),
          (W t 0).I + (W t 1).I ≤ C * Real.exp (-lam * t))) ∧
      ((b ≤ (P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ) *
          Real.sqrt ((1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I) *
            (1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I))) →
        (∫ τ in Ioi (0 : ℝ), ((W τ 0).I + (W τ 1).I)) ≤
          2 / b - 2 * (twoParticleEqDist P + P.L) ^ P.γ / P.κ₁) := by
  have hb_pos : 0 < b := hb_eq 0 ▸ P.hb 0
  obtain ⟨S_inf, R_inf, hmem_inf, hW_lim⟩ := (theorem_4_1_relaxation hSol).2.2.2
  have hbI_int (i : Fin 2) : IntegrableOn (fun τ ↦ b * (W τ i).I) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hSol.continuousOn_R i 0 le_rfl)
      (fun t ht ↦ (hSol.hasDerivAt_R ht i).congr_deriv (by rw [hb_eq i]))
      (fun t ht ↦ mul_nonneg hb_pos.le
        (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht.le i)).2.2.1)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (hW_lim i))
  have hI_int (i : Fin 2) : IntegrableOn (fun τ ↦ (W τ i).I) (Ioi 0) volume :=
    ((hbI_int i).const_mul b⁻¹).congr (Eventually.of_forall fun τ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul])
  have hR_int_eq (i : Fin 2) : R_inf i = b * ∫ τ in Ioi (0 : ℝ), (W τ i).I := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg (hSol.continuousOn_R i 0 le_rfl)
      (fun t ht ↦ (hSol.hasDerivAt_R ht i).congr_deriv (by rw [hb_eq i]))
      (fun t ht ↦ mul_nonneg hb_pos.le
        (mem_epidemicSimplex_iff.mp (hSol.mem_simplex ht.le i)).2.2.1)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (hW_lim i))
    dsimp only [Function.comp_apply] at hftc
    rw [hSol.W_zero, hR₀ i, sub_zero] at hftc; rw [← hftc, integral_const_mul]
  have hS_int_eq (i : Fin 2) : S_inf i = 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ i).I := by
    have hsum := (mem_epidemicSimplex_iff.mp (hmem_inf i)).2.2.2.2.2.2
    rw [← hR_int_eq i]; linarith
  refine ⟨hI_int 0, hI_int 1, ⟨S_inf, R_inf, hmem_inf, hW_lim, hR_int_eq, hS_int_eq⟩,
    fun hcaseA ↦ remark_6_1_case_a hSol hκ₁ hκ₂ hκ₃ hb_eq hR₀ hcaseA, ?_⟩
  intro hcaseB
  have hS_nn (i : Fin 2) : 0 ≤ 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ i).I :=
    hS_int_eq i ▸ (mem_epidemicSimplex_iff.mp (hmem_inf i)).1
  let u := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 0).I
  let v := 1 - b * ∫ τ in Ioi (0 : ℝ), (W τ 1).I
  have hamgm : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
    rw [show (Real.sqrt u - Real.sqrt v) ^ 2 =
        Real.sqrt u ^ 2 - 2 * (Real.sqrt u * Real.sqrt v) + Real.sqrt v ^ 2 by ring,
      Real.sq_sqrt (hS_nn 0), Real.sq_sqrt (hS_nn 1), ← Real.sqrt_mul (hS_nn 0)] at hsq
    linarith
  have hcoeff_pos : 0 < P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ :=
    div_pos hκ₁ (Real.rpow_pos_of_pos (add_pos (twoParticleEqDist_pos hκ₂ hκ₃) P.hL) _)
  have hineq1 : b ≤ (P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ) * ((u + v) / 2) :=
    hcaseB.trans (mul_le_mul_of_nonneg_left hamgm hcoeff_pos.le)
  have hineq2 : 2 * (twoParticleEqDist P + P.L) ^ P.γ / P.κ₁ * b ≤ u + v := by
    have h2 : 2 * (b / (P.κ₁ / (twoParticleEqDist P + P.L) ^ P.γ)) ≤ u + v := by
      linarith [(div_le_iff₀' hcoeff_pos).mpr hineq1]
    refine le_trans ?_ h2
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_div]; ring_nf; rfl
  rw [show u + v = 2 - b * ∫ τ in Ioi (0 : ℝ), ((W τ 0).I + (W τ 1).I) by
    dsimp only [u, v]; rw [integral_add (hI_int 0) (hI_int 1)]; ring] at hineq2
  have hmul : b * ∫ τ in Ioi (0 : ℝ), ((W τ 0).I + (W τ 1).I) ≤
      2 - 2 * (twoParticleEqDist P + P.L) ^ P.γ / P.κ₁ * b := by linarith
  refine ((le_div_iff₀' hb_pos).mpr hmul).trans_eq ?_
  field_simp [hb_pos.ne']

end Papers.arxiv_2110_15539
