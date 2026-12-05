module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Yu. Morozov, Oleg Kuzenkov, Simran
   K. Sandhu, "Global Optimisation in Hilbert Spaces using the Survival of the Fittest
   Algorithm", arXiv:2101.01485, https://arxiv.org/abs/2101.01485. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01485.Theorem1

import Papers.arxiv_2101_01485.Errata

/-!
# Convergence of the SoFA Trajectory in Probability to the Unique Global Maximiser

This module formalizes under standard Lean axioms the second main convergence theorem of
Morozov, Kuzenkov, and Sandhu, *Global Optimisation in Hilbert Spaces using the Survival of the
Fittest Algorithm* (`arXiv:2101.01485`): for any positive coordinate side-length sequence
$c \in \ell^2$, any centre $a \in \ell^2$, and any strictly positive objective $J$ continuous on
the Hilbert cube $\Pi(a, c)$ with a unique global maximiser $z^* \in \Pi(a, c)$, the SoFA
iterates converge in probability to $z^*$, and the probability of convergence $P_\delta(k)$
tends to $1$ as $k \to \infty$ for every tolerance $\delta > 0$.

## Main declarations

* `Papers.arxiv_2101_01485.omegaHalf`: strict half-radius finite-coordinate cylinder box
  $\omega_{1/2}(z^*, N, \varepsilon) \subset \Pi(a, c)$, together with `omegaHalf_def`,
  `mem_omegaHalf_iff`, `omegaHalf_subset_omegaBox`, and `isCompact_hilbertCube_diff_omegaHalf`.
* `Papers.arxiv_2101_01485.tendsto_sofaLaw_mem_ball_maximizer`: convergence in probability of
  `sofaLaw` iterates `ω k` to `Metric.ball zStar ε` for every `ε > 0`.
* `Papers.arxiv_2101_01485.tendsto_probConvergence_sofaLaw`: convergence to `1` of the
  objective-value tolerance probability `probConvergence J zStar (sofaLaw ...) k δ` for every
  `δ > 0`.
* `Papers.arxiv_2101_01485.tendsto_sofaLaw_mem_ball_unique_max`: existential uniqueness wrapper
  formulated directly in terms of `∃! zStar, zStar ∈ hilbertCube a c ∧ IsMaxOn J ...`.
* `Papers.arxiv_2101_01485.nonvacuous_sofa_harmonicDecaySeq`: infinite-dimensional non-vacuity
  witness on `hilbertCube 0 harmonicDecaySeq` verifying all hypotheses and main conclusions.

## Source correspondence

* Section 3.1 (, second theorem and proof, `arXiv:2101.01485`, lines 330–369):
  `omegaHalf`, `isCompact_hilbertCube_diff_omegaHalf`, `tendsto_sofaLaw_mem_ball_maximizer`,
  `tendsto_sofaLaw_mem_ball_unique_max`.
* Section 2.2, Definition 2.2 (, eq. ):
  `tendsto_probConvergence_sofaLaw`.

## Formalization Notes

None beyond the repaired selection-failure cardinality factor and Gaussian error-function bounds
formalized in `Papers.arxiv_2101_01485.Errata` (`line347_repaired_bound`,
`line347_repaired_tendsto`, and `line356_repaired_uniform_interior_tendsto`), which this proof uses
directly.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_01485

open scoped Papers.arxiv_2101_01485

/-! ### Half-radius finite-coordinate cylinder boxes $\omega_{1/2} \subset \Pi(a, c)$ -/

/-- Strict half-radius finite-coordinate cylinder box inside `hilbertCube a c` approximating
`zStar : Ell2` strictly within `ε / 2 ^ (n + 2)` on the first `N` coordinates. -/
def omegaHalf (a c zStar : Ell2) (N : ℕ) (ε : ℝ) : Set Ell2 :=
  {y ∈ hilbertCube a c | ∀ n < N, |y n - zStar n| < ε / (2 : ℝ) ^ (n + 2)}

/-- Definitional unfolding of `omegaHalf`. -/
theorem omegaHalf_def (a c zStar : Ell2) (N : ℕ) (ε : ℝ) :
    omegaHalf a c zStar N ε =
      {y ∈ hilbertCube a c | ∀ n < N, |y n - zStar n| < ε / (2 : ℝ) ^ (n + 2)} :=
  rfl

/-- Membership characterization for `omegaHalf`. -/
@[simp, grind =]
theorem mem_omegaHalf_iff {a c zStar y : Ell2} {N : ℕ} {ε : ℝ} :
    y ∈ omegaHalf a c zStar N ε ↔
      y ∈ hilbertCube a c ∧ ∀ n < N, |y n - zStar n| < ε / (2 : ℝ) ^ (n + 2) :=
  Iff.rfl

/-- Every strict half-radius box `omegaHalf a c zStar N ε` is contained in the closed full-radius
box `omegaBox a c zStar N ε`. -/
theorem omegaHalf_subset_omegaBox (a c zStar : Ell2) (N : ℕ) (ε : ℝ) :
    omegaHalf a c zStar N ε ⊆ omegaBox a c zStar N ε := by
  intro y hy
  refine ⟨hy.1, fun n hn ↦ ?_⟩
  have hlt : |y n - zStar n| < ε / (2 : ℝ) ^ (n + 2) := hy.2 n hn
  have hpos : 0 < ε / (2 : ℝ) ^ (n + 2) := (abs_nonneg _).trans_lt hlt
  have hpow : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
  have hdiv : ε / (2 : ℝ) ^ (n + 1) = 2 * (ε / (2 : ℝ) ^ (n + 2)) := by
    rw [hpow]
    ring
  linarith

private def omegaStrip (zStar : Ell2) (N : ℕ) (ε : ℝ) : Set Ell2 :=
  {y | ∀ n < N, |y n - zStar n| < ε / (2 : ℝ) ^ (n + 2)}

private lemma isOpen_omegaStrip (zStar : Ell2) (N : ℕ) (ε : ℝ) :
    IsOpen (omegaStrip zStar N ε) := by
  have heq : omegaStrip zStar N ε =
      ⋂ i : Fin N, {y : Ell2 | |y i.1 - zStar i.1| < ε / (2 : ℝ) ^ (i.1 + 2)} := by
    ext y
    simp only [omegaStrip, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i ↦ h i.1 i.2, fun h n hn ↦ h ⟨n, hn⟩⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_lt (((continuous_eval_ell2 i.1).sub continuous_const).abs) continuous_const

private lemma diff_omegaHalf_eq_diff_omegaStrip (a c zStar : Ell2) (N : ℕ) (ε : ℝ) :
    hilbertCube a c \ omegaHalf a c zStar N ε = hilbertCube a c \ omegaStrip zStar N ε := by
  ext y
  simp only [Set.mem_sdiff, mem_omegaHalf_iff, omegaStrip, Set.mem_ofPred_eq]
  tauto

/-- Complement of `omegaHalf a c zStar N ε` inside `hilbertCube a c` is compact whenever all
coordinate side lengths `c n` are nonnegative. -/
theorem isCompact_hilbertCube_diff_omegaHalf (a c : Ell2) (hc : ∀ n, 0 ≤ c n)
    (zStar : Ell2) (N : ℕ) (ε : ℝ) :
    IsCompact (hilbertCube a c \ omegaHalf a c zStar N ε) := by
  rw [diff_omegaHalf_eq_diff_omegaStrip]
  exact (isCompact_hilbertCube a c hc).diff (isOpen_omegaStrip zStar N ε)

private lemma self_mem_omegaHalf {a c zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    zStar ∈ omegaHalf a c zStar N ε := by
  refine ⟨hzStar, fun n _ ↦ ?_⟩
  rw [sub_self, abs_zero]
  positivity

private lemma exists_ball_subset_omegaHalf_and_lt {a c zStar : Ell2} {J : Ell2 → ℝ}
    (hzStar : zStar ∈ hilbertCube a c) (hJ_cont : ContinuousOn J (hilbertCube a c))
    (N : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr : r < J zStar) :
    ∃ η > 0, ∀ y ∈ hilbertCube a c, y ∈ Metric.ball zStar η →
      y ∈ omegaHalf a c zStar N ε ∧ r < J y := by
  have hzS : zStar ∈ omegaStrip zStar N ε := fun n _ ↦ by
    rw [sub_self, abs_zero]
    positivity
  have hS_mem : omegaStrip zStar N ε ∈ 𝓝[hilbertCube a c] zStar :=
    nhdsWithin_le_nhds ((isOpen_omegaStrip zStar N ε).mem_nhds hzS)
  have hJ_mem : {y : Ell2 | r < J y} ∈ 𝓝[hilbertCube a c] zStar :=
    (hJ_cont zStar hzStar).tendsto (Ioi_mem_nhds hr)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hS_mem hJ_mem)
  refine ⟨η, hη_pos, fun y hy_cube hy_ball ↦ ?_⟩
  have hmem := hη_sub ⟨hy_ball, hy_cube⟩
  exact ⟨⟨hy_cube, hmem.1⟩, hmem.2⟩

/-! ### Uniform lower bounds on selection and mutation steps -/

private noncomputable def coordRatioLB (c : Ell2) (n : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  max 0 (1 - 2 * (1 - TauCeti.Real.erf ((ε / 2 ^ (n + 2)) *
      (√(Real.log ((k : ℝ) + 2) / 2) / ‖c‖))) /
    TauCeti.Real.erf ((c n / 2) * (√(Real.log ((k : ℝ) + 2) / 2) / ‖c‖)))

private lemma coordRatioLB_nonneg (c : Ell2) (n : ℕ) (ε : ℝ) (k : ℕ) :
    0 ≤ coordRatioLB c n ε k :=
  le_max_left _ _

private lemma tendsto_coordRatioLB_prod (a c : Ell2) (hc : ∀ n, 0 < c n)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ ∏ n : Fin N, coordRatioLB c n.1 ε k) atTop (𝓝 1) := by
  have hR : 0 < ‖c‖ := norm_pos_of_coord_pos (hc 0)
  have hcoord : ∀ n : Fin N, Tendsto (fun k : ℕ ↦ coordRatioLB c n.1 ε k) atTop (𝓝 1) := by
    intro n
    exact (line356_repaired_uniform_interior_tendsto n.1 hR hε (hc n.1)
      (mem_hilbertCube_iff_Icc.mp hzStar n.1)).2
  simpa using tendsto_finsetProd Finset.univ fun n _ ↦ hcoord n

private lemma sofaMutationMeasure_omegaBox_ge_coordRatioLB (a c : Ell2) (hc : ∀ n, 0 < c n)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c) {ε : ℝ} (hε : 0 < ε)
    {N k : ℕ} (hNk : N ≤ k + 2) {xbar : Ell2} (hxbar : xbar ∈ omegaHalf a c zStar N ε) :
    ENNReal.ofReal (∏ n : Fin N, coordRatioLB c n.1 ε k) ≤
      sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) xbar (omegaBox a c zStar N ε) := by
  let u₀ : Fin N → ℝ := fun j ↦ max (a j.1 - c j.1 / 2) (zStar j.1 - ε / 2 ^ (j.1 + 1))
  let v₀ : Fin N → ℝ := fun j ↦ min (a j.1 + c j.1 / 2) (zStar j.1 + ε / 2 ^ (j.1 + 1))
  have hbase : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hN : N ≤ (k + 1) + 1 := by omega
  have hu₀ : ∀ j : Fin N, a j.1 - c j.1 / 2 ≤ u₀ j := fun _ ↦ le_max_left _ _
  have hv₀ : ∀ j : Fin N, v₀ j ≤ a j.1 + c j.1 / 2 := fun _ ↦ min_le_left _ _
  have huv₀ : ∀ j : Fin N, u₀ j ≤ v₀ j := fun j ↦ by
    have hzj := mem_hilbertCube_iff_Icc.mp hzStar j.1
    have hδ : 0 < ε / (2 : ℝ) ^ (j.1 + 1) := by positivity
    exact le_trans (max_le hzj.1 (by linarith)) (le_min hzj.2 (by linarith))
  have hR : 0 < ‖c‖ := norm_pos_of_coord_pos (hc 0)
  rw [omegaBox_eq_cylinder,
    sofaMutationMeasure_cylinder_eq_prod hc hbase hN xbar hu₀ huv₀ hv₀]
  refine ENNReal.ofReal_le_ofReal ?_
  refine Finset.prod_le_prod₀ (fun n _ ↦ coordRatioLB_nonneg c n.1 ε k) fun n _ ↦ ?_
  have hrep := (line356_repaired_uniform_interior_tendsto n.1 hR hε (hc n.1)
    (mem_hilbertCube_iff_Icc.mp hzStar n.1)).1 k (xbar n.1) (hxbar.2 n.1 n.2).le
  simpa only [coordRatioLB, gaussWeight_def, auxExponent_def, u₀, v₀] using hrep

private def goodPrefix (a c zStar : Ell2) (η : ℝ) (k p : ℕ) : Set (Finset.Iic k → Ell2) :=
  {u | (∀ i, u i ∈ hilbertCube a c) ∧ ∃ i : Finset.Iic k, i.1 ≤ p ∧ u i ∈ Metric.ball zStar η}

private lemma measurableSet_goodPrefix (a c zStar : Ell2) (η : ℝ) (k p : ℕ) :
    MeasurableSet (goodPrefix a c zStar η k p) := by
  have heq : goodPrefix a c zStar η k p =
      (⋂ i : Finset.Iic k, (fun u : Finset.Iic k → Ell2 ↦ u i) ⁻¹' hilbertCube a c) ∩
        (⋃ i : {i : Finset.Iic k // i.1 ≤ p},
          (fun u : Finset.Iic k → Ell2 ↦ u i.1) ⁻¹' Metric.ball zStar η) := by
    ext u
    simp only [goodPrefix, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨h1, i, hip, hiball⟩
      exact ⟨h1, ⟨i, hip⟩, hiball⟩
    · rintro ⟨h1, ⟨i, hip⟩, hiball⟩
      exact ⟨h1, i, hip, hiball⟩
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.iUnion fun i ↦ ?_)
  · exact (measurableSet_hilbertCube a c).preimage (measurable_pi_apply i)
  · exact Metric.isOpen_ball.measurableSet.preimage (measurable_pi_apply i.1)

private lemma tendsto_stepFactor_one {J₀ r : ℝ} (hr0 : 0 ≤ J₀ / r) (hr1 : J₀ / r < 1) :
    Tendsto (fun k : ℕ ↦ max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1))) atTop (𝓝 1) := by
  have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) * (J₀ / r) ^ m) atTop (𝓝 0) :=
    line347_repaired_tendsto hr0 hr1
  have hshift : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hlin.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hshift
  have hcont : Continuous (fun x : ℝ ↦ max (0 : ℝ) x) := continuous_const.max continuous_id
  simpa only [Function.comp_def, max_eq_right zero_le_one] using
    hcont.continuousAt.tendsto.comp hsub

private lemma sofaStepKernel_omegaBox_ge_of_goodPrefix (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J))
    (hJ_pos : ∀ z ∈ hilbertCube a c, 0 < J z)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c)
    {N : ℕ} {ε η J₀ r : ℝ} (hε : 0 < ε) (hr_pos : 0 < r) (hJ₀_nn : 0 ≤ J₀)
    (hK_bound : ∀ y ∈ hilbertCube a c \ omegaHalf a c zStar N ε, J y ≤ J₀)
    (hball : ∀ y ∈ hilbertCube a c, y ∈ Metric.ball zStar η →
      y ∈ omegaHalf a c zStar N ε ∧ r < J y)
    {k p : ℕ} (hNk : N ≤ k + 2) {u : Finset.Iic k → Ell2}
    (hu : u ∈ goodPrefix a c zStar η k p) :
    ENNReal.ofReal (max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) *
        ∏ n : Fin N, coordRatioLB c n.1 ε k) ≤
      sofaStepKernel a c hc J hJ k u (omegaBox a c zStar N ε) := by
  classical
  obtain ⟨hu_cube, i₀, _, hi₀_ball⟩ := hu
  have hi₀_prop := hball (u i₀) (hu_cube i₀) hi₀_ball
  let Iin : Finset (Finset.Iic k) :=
    Finset.univ.filter (fun i : Finset.Iic k ↦ u i ∈ omegaHalf a c zStar N ε)
  let Iout : Finset (Finset.Iic k) :=
    Finset.univ.filter (fun i : Finset.Iic k ↦ u i ∉ omegaHalf a c zStar N ε)
  let w : Finset.Iic k → ℝ := fun i ↦
    J (u i) ^ (k + 1) / ∑ j : Finset.Iic k, J (u j) ^ (k + 1)
  have hsum_pos : 0 < ∑ j : Finset.Iic k, J (u j) ^ (k + 1) :=
    Finset.sum_pos' (fun j _ ↦ pow_nonneg (hJ_pos (u j) (hu_cube j)).le _)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (hJ_pos (u i₀) (hu_cube i₀)) _⟩
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    div_nonneg (pow_nonneg (hJ_pos (u i) (hu_cube i)).le _) hsum_pos.le
  have hw_sum : ∑ i : Finset.Iic k, w i = 1 := by
    simp only [w, ← Finset.sum_div, div_self hsum_pos.ne']
  have hsplit : ∑ i ∈ Iin, w i + ∑ i ∈ Iout, w i = 1 := by
    rw [← hw_sum]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ u i ∈ omegaHalf a c zStar N ε) w
  have hIout_le : ∑ i ∈ Iout, w i ≤ ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1) := by
    have hdiv_eq : ∑ i ∈ Iout, w i =
        (∑ i ∈ Iout, J (u i) ^ (k + 1)) / ∑ j : Finset.Iic k, J (u j) ^ (k + 1) := by
      simp [w, Finset.sum_div]
    have h347 := line347_repaired_bound Iout i₀ (k + 1) (fun j ↦ J (u j)) J₀
      (hJ_pos (u i₀) (hu_cube i₀)) (fun j ↦ (hJ_pos (u j) (hu_cube j)).le)
      fun j hj ↦ hK_bound (u j) ⟨hu_cube j, (Finset.mem_filter.mp hj).2⟩
    have hcard : (Iout.card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_univ Iout).trans_eq (by simp)
    have hq_nn : 0 ≤ J₀ / J (u i₀) :=
      div_nonneg hJ₀_nn (hJ_pos (u i₀) (hu_cube i₀)).le
    have hq_le : J₀ / J (u i₀) ≤ J₀ / r :=
      div_le_div_of_nonneg_left hJ₀_nn hr_pos hi₀_prop.2.le
    have hpow_le : (J₀ / J (u i₀)) ^ (k + 1) ≤ (J₀ / r) ^ (k + 1) :=
      pow_le_pow_left₀ hq_nn hq_le (k + 1)
    have hmul : (Iout.card : ℝ) * (J₀ / J (u i₀)) ^ (k + 1) ≤
        ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1) :=
      mul_le_mul hcard hpow_le (pow_nonneg hq_nn _) (by positivity)
    exact hdiv_eq ▸ h347.trans hmul
  have hIin_ge : max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) ≤ ∑ i ∈ Iin, w i :=
    max_le (Finset.sum_nonneg fun i _ ↦ hw_nn i) (by linarith)
  have hprod_nn : 0 ≤ ∏ n : Fin N, coordRatioLB c n.1 ε k :=
    Finset.prod_nonneg fun n _ ↦ coordRatioLB_nonneg c n.1 ε k
  rw [sofaStepKernel_apply_of_pos a c hc J hJ k
      (fun i ↦ ⟨hu_cube i, hJ_pos (u i) (hu_cube i)⟩), _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  calc
    ENNReal.ofReal (max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) *
        ∏ n : Fin N, coordRatioLB c n.1 ε k)
        = ENNReal.ofReal (max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1))) *
            ENNReal.ofReal (∏ n : Fin N, coordRatioLB c n.1 ε k) :=
          ENNReal.ofReal_mul (le_max_left _ _)
    _ ≤ ENNReal.ofReal (∑ i ∈ Iin, w i) *
          ENNReal.ofReal (∏ n : Fin N, coordRatioLB c n.1 ε k) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hIin_ge) zero_le
    _ = (∑ i ∈ Iin, ENNReal.ofReal (w i)) *
          ENNReal.ofReal (∏ n : Fin N, coordRatioLB c n.1 ε k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i]
    _ = ∑ i ∈ Iin, ENNReal.ofReal (w i) *
          ENNReal.ofReal (∏ n : Fin N, coordRatioLB c n.1 ε k) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Iin, ENNReal.ofReal (w i) *
          sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) (omegaBox a c zStar N ε) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (sofaMutationMeasure_omegaBox_ge_coordRatioLB a c hc hzStar hε hNk
            (Finset.mem_filter.mp hi).2) zero_le
    _ ≤ ∑ i : Finset.Iic k, ENNReal.ofReal (w i) *
          sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) (omegaBox a c zStar N ε) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ Iin)

private lemma sofaLaw_ball_ge_of_goodPrefix (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ_cont : ContinuousOn J (hilbertCube a c))
    (hJ_pos : ∀ z ∈ hilbertCube a c, 0 < J z)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c)
    {N p K₁ : ℕ} {ε η δ J₀ r : ℝ} (hε : 0 < ε) (hδ1 : δ ≤ 1)
    (hr_pos : 0 < r) (hJ₀_nn : 0 ≤ J₀)
    (hsub_ball : omegaBox a c zStar N ε ⊆ Metric.ball zStar ε)
    (hK_bound : ∀ y ∈ hilbertCube a c \ omegaHalf a c zStar N ε, J y ≤ J₀)
    (hball : ∀ y ∈ hilbertCube a c, y ∈ Metric.ball zStar η →
      y ∈ omegaHalf a c zStar N ε ∧ r < J y)
    (hp_hit : 1 - δ ≤
      (sofaLaw a c hc J (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)).real
        {ω | ∃ i ≤ p, ω i ∈ Metric.ball zStar η})
    (hg_ge : ∀ k ≥ K₁, 1 - δ ≤
      max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) *
        ∏ n : Fin N, coordRatioLB c n.1 ε k)
    {k : ℕ} (hk_p : p ≤ k) (hk_N : N ≤ k + 2) (hk_K : K₁ ≤ k) :
    (1 - δ) ^ 2 ≤
      (sofaLaw a c hc J (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)).real
        {ω | ω (k + 1) ∈ Metric.ball zStar ε} := by
  let hJ := measurable_indicator_hilbertCube_of_continuousOn hJ_cont
  let P := sofaLaw a c hc J hJ
  let S : Set (ℕ → Ell2) := {ω | ∀ m : ℕ, ω m ∈ hilbertCube a c}
  let E_hit : Set (ℕ → Ell2) := {ω | ∃ i ≤ p, ω i ∈ Metric.ball zStar η}
  have hS_compl : P Sᶜ = 0 := ae_iff.mp (ae_mem_hilbertCube_sofaLaw a c hc J hJ)
  have hpre : E_hit ∩ S ⊆
      Preorder.frestrictLe (π := fun _ ↦ Ell2) k ⁻¹' goodPrefix a c zStar η k p := by
    intro ω ⟨⟨i, hip, hiball⟩, hS⟩
    exact ⟨fun j ↦ hS j.1, ⟨i, Finset.mem_Iic.mpr (hip.trans hk_p)⟩, hip, hiball⟩
  have hE_le : P E_hit ≤ (P.map (Preorder.frestrictLe k)) (goodPrefix a c zStar η k p) := by
    calc
      P E_hit ≤ P ((E_hit ∩ S) ∪ Sᶜ) :=
        measure_mono fun ω hω ↦ by
          by_cases hS : ω ∈ S
          · exact Or.inl ⟨hω, hS⟩
          · exact Or.inr hS
      _ ≤ P (E_hit ∩ S) + P Sᶜ := measure_union_le _ _
      _ = P (E_hit ∩ S) := by rw [hS_compl, add_zero]
      _ ≤ P (Preorder.frestrictLe (π := fun _ ↦ Ell2) k ⁻¹' goodPrefix a c zStar η k p) :=
          measure_mono hpre
      _ = (P.map (Preorder.frestrictLe k)) (goodPrefix a c zStar η k p) :=
          (Measure.map_apply (Preorder.measurable_frestrictLe k)
            (measurableSet_goodPrefix a c zStar η k p)).symm
  have hdelta_le_map : ENNReal.ofReal (1 - δ) ≤
      (P.map (Preorder.frestrictLe k)) (goodPrefix a c zStar η k p) :=
    (ENNReal.ofReal_le_ofReal hp_hit).trans (by rw [ofReal_measureReal]; exact hE_le)
  have hker_ge : ∀ u ∈ goodPrefix a c zStar η k p,
      ENNReal.ofReal (1 - δ) ≤ sofaStepKernel a c hc J hJ k u (omegaBox a c zStar N ε) := by
    intro u hu
    refine (ENNReal.ofReal_le_ofReal (hg_ge k hk_K)).trans ?_
    exact sofaStepKernel_omegaBox_ge_of_goodPrefix a c hc J hJ hJ_pos hzStar hε
      hr_pos hJ₀_nn hK_bound hball hk_N hu
  have henn : ENNReal.ofReal ((1 - δ) ^ 2) ≤ P {ω | ω (k + 1) ∈ Metric.ball zStar ε} := by
    calc
      ENNReal.ofReal ((1 - δ) ^ 2)
          = ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - δ) := by
            rw [sq, ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (1 - δ) *
            (P.map (Preorder.frestrictLe k)) (goodPrefix a c zStar η k p) :=
          mul_le_mul_of_nonneg_left hdelta_le_map zero_le
      _ = ∫⁻ _u in goodPrefix a c zStar η k p, ENNReal.ofReal (1 - δ)
            ∂(P.map (Preorder.frestrictLe k)) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ u in goodPrefix a c zStar η k p,
            sofaStepKernel a c hc J hJ k u (omegaBox a c zStar N ε)
            ∂(P.map (Preorder.frestrictLe k)) :=
          setLIntegral_mono' (measurableSet_goodPrefix a c zStar η k p) hker_ge
      _ ≤ ∫⁻ u, sofaStepKernel a c hc J hJ k u (omegaBox a c zStar N ε)
            ∂(P.map (Preorder.frestrictLe k)) := setLIntegral_le_lintegral _ _
      _ = ((sofaStepKernel a c hc J hJ k) ∘ₘ (P.map (Preorder.frestrictLe k)))
            (omegaBox a c zStar N ε) :=
          (Measure.bind_apply (measurableSet_omegaBox a c zStar N ε)
            (Kernel.measurable _).aemeasurable).symm
      _ = (P.map (fun ω : ℕ → Ell2 ↦ ω (k + 1))) (omegaBox a c zStar N ε) := by
          rw [← sofaLaw_map_succ]
      _ = P ((fun ω : ℕ → Ell2 ↦ ω (k + 1)) ⁻¹' omegaBox a c zStar N ε) :=
          Measure.map_apply (measurable_pi_apply (k + 1))
            (measurableSet_omegaBox a c zStar N ε)
      _ ≤ P {ω | ω (k + 1) ∈ Metric.ball zStar ε} :=
          measure_mono fun ω hω ↦ hsub_ball hω
  have hreal := ENNReal.toReal_mono (measure_ne_top P _) henn
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hreal

/-! ### Convergence in probability to the unique global maximiser -/

/-- Convergence in probability of the infinite-dimensional SoFA trajectory `sofaLaw` to the unique
global maximiser `zStar` on `hilbertCube a c` whenever `J` is continuous and strictly positive on
`hilbertCube a c`. -/
theorem tendsto_sofaLaw_mem_ball_maximizer (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ_cont : ContinuousOn J (hilbertCube a c))
    (hJ_pos : ∀ z ∈ hilbertCube a c, 0 < J z)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c)
    (hmax : ∀ z ∈ hilbertCube a c, z ≠ zStar → J z < J zStar)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
        (sofaLaw a c hc J (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)).real
          {ω | ω k ∈ Metric.ball zStar ε})
      atTop (𝓝 1) := by
  let hJ := measurable_indicator_hilbertCube_of_continuousOn hJ_cont
  let P := sofaLaw a c hc J hJ
  obtain ⟨N, htail⟩ := exists_tsum_sq_tail_le c (by positivity : 0 < ε ^ 2 / 2)
  have hsub_ball : omegaBox a c zStar N ε ⊆ Metric.ball zStar ε :=
    omegaBox_subset_ball hzStar hε htail
  have hhalf_ball : omegaHalf a c zStar N ε ⊆ Metric.ball zStar ε :=
    (omegaHalf_subset_omegaBox a c zStar N ε).trans hsub_ball
  rcases (hilbertCube a c \ omegaHalf a c zStar N ε).eq_empty_or_nonempty with hK_empty | hK_ne
  · have hcube_ball : hilbertCube a c ⊆ Metric.ball zStar ε := fun y hy ↦ by
      have hy_half : y ∈ omegaHalf a c zStar N ε := by
        by_contra hnot
        have hmem : y ∈ hilbertCube a c \ omegaHalf a c zStar N ε := ⟨hy, hnot⟩
        rw [hK_empty] at hmem
        exact hmem
      exact hhalf_ball hy_half
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hae : ∀ᵐ ω ∂P, ω k ∈ Metric.ball zStar ε :=
      (ae_mem_hilbertCube_sofaLaw a c hc J hJ).mono fun ω hω ↦ hcube_ball (hω k)
    have hmeas : MeasurableSet {ω : ℕ → Ell2 | ω k ∈ Metric.ball zStar ε} :=
      Metric.isOpen_ball.measurableSet.preimage (measurable_pi_apply k)
    have hcompl : P {ω : ℕ → Ell2 | ω k ∈ Metric.ball zStar ε}ᶜ = 0 := ae_iff.mp hae
    have hone : P {ω : ℕ → Ell2 | ω k ∈ Metric.ball zStar ε} = 1 :=
      (prob_compl_eq_zero_iff hmeas).mp hcompl
    change 1 = (P {ω | ω k ∈ Metric.ball zStar ε}).toReal
    rw [hone, ENNReal.toReal_one]
  · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      (isCompact_hilbertCube_diff_omegaHalf a c (fun n ↦ (hc n).le) zStar N ε).exists_isMaxOn
        hK_ne (hJ_cont.mono Set.sdiff_subset)
    set J₀ : ℝ := J y₀
    have hy₀_ne : y₀ ≠ zStar := fun heq ↦
      hy₀_mem.2 (heq ▸ self_mem_omegaHalf hzStar N hε)
    have hJ₀_pos : 0 < J₀ := hJ_pos y₀ hy₀_mem.1
    have hJ₀_lt : J₀ < J zStar := hmax y₀ hy₀_mem.1 hy₀_ne
    set r : ℝ := (J₀ + J zStar) / 2
    have hJ₀_lt_r : J₀ < r := by simp only [r]; linarith
    have hr_lt_JStar : r < J zStar := by simp only [r]; linarith
    have hr_pos : 0 < r := lt_trans hJ₀_pos hJ₀_lt_r
    have hq_nn : 0 ≤ J₀ / r := div_nonneg hJ₀_pos.le hr_pos.le
    have hq_lt : J₀ / r < 1 := (div_lt_one hr_pos).mpr hJ₀_lt_r
    obtain ⟨η, hη_pos, hη_ball⟩ :=
      exists_ball_subset_omegaHalf_and_lt hzStar hJ_cont N hε hr_lt_JStar
    have hg_tendsto : Tendsto
        (fun k : ℕ ↦ max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) *
          ∏ n : Fin N, coordRatioLB c n.1 ε k)
        atTop (𝓝 1) := by
      simpa only [mul_one] using
        (tendsto_stepFactor_one hq_nn hq_lt).mul
          (tendsto_coordRatioLB_prod a c hc hzStar N hε)
    rw [Metric.tendsto_atTop]
    intro γ hγ
    set δ : ℝ := min (γ / 2) 1 / 4
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 4 := by
      have hmin : min (γ / 2) 1 ≤ 1 := min_le_right _ _
      dsimp only [δ]
      linarith
    have hδ_le_half_γ : 2 * δ ≤ γ / 2 := by
      have hmin : min (γ / 2) 1 ≤ γ / 2 := min_le_left _ _
      dsimp only [δ]
      linarith
    have hgamma_sq : 1 - γ / 2 ≤ (1 - δ) ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hhit_lim := tendsto_sofaLaw_hit_ball_one a c hc J hJ hzStar hη_pos
    obtain ⟨p, hp⟩ := Metric.tendsto_atTop.mp hhit_lim δ hδ_pos
    have hp_hit : 1 - δ ≤ P.real {ω | ∃ i ≤ p, ω i ∈ Metric.ball zStar η} := by
      have hp0 := hp p le_rfl
      rw [Real.dist_eq] at hp0
      linarith [(abs_lt.mp hp0).1]
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hg_tendsto δ hδ_pos
    have hg_ge : ∀ k ≥ K₁, 1 - δ ≤
        max 0 (1 - ((k : ℝ) + 1) * (J₀ / r) ^ (k + 1)) *
          ∏ n : Fin N, coordRatioLB c n.1 ε k := by
      intro k hk
      have hdk := hK₁ k hk
      rw [Real.dist_eq] at hdk
      linarith [(abs_lt.mp hdk).1]
    refine ⟨max p (max N K₁) + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk_ge : max p (max N K₁) ≤ k := by omega
    have hlow := sofaLaw_ball_ge_of_goodPrefix a c hc J hJ_cont hJ_pos hzStar hε
      (by linarith) hr_pos hJ₀_pos.le hsub_ball (fun y hy ↦ hy₀_max hy) hη_ball
      hp_hit hg_ge ((le_max_left _ _).trans hk_ge)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge |>.trans (by omega))
      (((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge)
    have hup : P.real {ω | ω (k + 1) ∈ Metric.ball zStar ε} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by simp [Measure.real, measure_univ])
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### Convergence of `probConvergence`, uniqueness wrapper, and infinite-dimensional witness -/

/-- Under the hypotheses of `tendsto_sofaLaw_mem_ball_maximizer`, the probability of convergence
`probConvergence J zStar (sofaLaw ...) k δ` converges to `1` as `k → ∞` for every tolerance
`δ > 0`. -/
theorem tendsto_probConvergence_sofaLaw (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ_cont : ContinuousOn J (hilbertCube a c))
    (hJ_pos : ∀ z ∈ hilbertCube a c, 0 < J z)
    {zStar : Ell2} (hzStar : zStar ∈ hilbertCube a c)
    (hmax : ∀ z ∈ hilbertCube a c, z ≠ zStar → J z < J zStar)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦
        probConvergence J zStar
          (sofaLaw a c hc J (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)) k δ)
      atTop (𝓝 1) := by
  let hJ := measurable_indicator_hilbertCube_of_continuousOn hJ_cont
  let P := sofaLaw a c hc J hJ
  obtain ⟨ε, hε_pos, hε_cont⟩ := Metric.continuousWithinAt_iff.mp (hJ_cont zStar hzStar) δ hδ
  have hball_tendsto := tendsto_sofaLaw_mem_ball_maximizer a c hc J hJ_cont hJ_pos hzStar hmax
    hε_pos
  let S : Set (ℕ → Ell2) := {ω | ∀ m : ℕ, ω m ∈ hilbertCube a c}
  have hS_compl : P Sᶜ = 0 := ae_iff.mp (ae_mem_hilbertCube_sofaLaw a c hc J hJ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hball_tendsto tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ probConvergence_le_one J zStar P k δ)
  let A : Set (ℕ → Ell2) := {ω | ω k ∈ Metric.ball zStar ε}
  let B : Set (ℕ → Ell2) := {ω | |J zStar - J (ω k)| < δ}
  have hAB : A ∩ S ⊆ B := by
    intro ω ⟨hωA, hωS⟩
    have hd : dist (J (ω k)) (J zStar) < δ := hε_cont (hωS k) hωA
    rwa [Real.dist_eq, abs_sub_comm] at hd
  have hmeas_le : P A ≤ P B := by
    calc
      P A ≤ P (B ∪ Sᶜ) :=
        measure_mono fun ω hω ↦ by
          by_cases hS : ω ∈ S
          · exact Or.inl (hAB ⟨hω, hS⟩)
          · exact Or.inr hS
      _ ≤ P B + P Sᶜ := measure_union_le B Sᶜ
      _ = P B := by rw [hS_compl, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top P B) hmeas_le

/-- Unique-maximiser `∃!` wrapper for `tendsto_sofaLaw_mem_ball_maximizer`: if `J` is continuous
and strictly positive on `hilbertCube a c` and admits a unique maximiser `zStar` on
`hilbertCube a c`, then `zStar` is the unique maximiser satisfying ball convergence in probability
for every radius `ε > 0`. -/
theorem tendsto_sofaLaw_mem_ball_unique_max (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ_cont : ContinuousOn J (hilbertCube a c))
    (hJ_pos : ∀ z ∈ hilbertCube a c, 0 < J z)
    (huniq : ∃! zStar, zStar ∈ hilbertCube a c ∧ IsMaxOn J (hilbertCube a c) zStar) :
    ∃! zStar, zStar ∈ hilbertCube a c ∧ IsMaxOn J (hilbertCube a c) zStar ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun k : ℕ ↦
            (sofaLaw a c hc J (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)).real
              {ω | ω k ∈ Metric.ball zStar ε})
          atTop (𝓝 1) := by
  obtain ⟨zStar, ⟨hzStar, hmaxOn⟩, hz_uniq⟩ := huniq
  have hstrict : ∀ z ∈ hilbertCube a c, z ≠ zStar → J z < J zStar := by
    intro z hz hne
    refine lt_of_le_of_ne (hmaxOn hz) fun heq ↦ hne (hz_uniq z ⟨hz, fun w hw ↦ ?_⟩)
    exact (hmaxOn hw).trans_eq heq.symm
  refine ⟨zStar, ⟨hzStar, hmaxOn, fun {ε} hε ↦
    tendsto_sofaLaw_mem_ball_maximizer a c hc J hJ_cont hJ_pos hzStar hstrict hε⟩, ?_⟩
  intro y ⟨hy_cube, hy_max, _⟩
  exact hz_uniq y ⟨hy_cube, hy_max⟩

/-- Non-vacuity witness on the genuinely infinite-dimensional Hilbert cube
`hilbertCube 0 harmonicDecaySeq` with objective `J z = 1 / (1 + ‖z‖ ^ 2)` and unique global
maximiser `0`: verifies infinite dimensionality, joint satisfaction of all convergence hypotheses,
almost-sure density in the cube, convergence in probability to `0`, and `probConvergence` tending
to `1`. -/
theorem nonvacuous_sofa_harmonicDecaySeq :
    let a : Ell2 := 0
    let c : Ell2 := harmonicDecaySeq
    let J : Ell2 → ℝ := fun z ↦ 1 / (1 + ‖z‖ ^ 2)
    let zStar : Ell2 := 0
    let hJ_cont : ContinuousOn J (hilbertCube a c) :=
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖z‖)).ne').continuousOn
    let P := sofaLaw a c harmonicDecaySeq_pos J
      (measurable_indicator_hilbertCube_of_continuousOn hJ_cont)
    (hilbertCube a c).Infinite ∧
      (∀ n : ℕ, 0 < c n) ∧
      ContinuousOn J (hilbertCube a c) ∧
      (∀ z ∈ hilbertCube a c, 0 < J z) ∧
      zStar ∈ hilbertCube a c ∧
      (∀ z ∈ hilbertCube a c, z ≠ zStar → J z < J zStar) ∧
      (∀ᵐ ω ∂P, (∀ k : ℕ, ω k ∈ hilbertCube a c) ∧ hilbertCube a c ⊆ closure (Set.range ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → Tendsto (fun k : ℕ ↦ P.real {ω | ω k ∈ Metric.ball zStar ε})
        atTop (𝓝 1)) ∧
      (∀ {δ : ℝ}, 0 < δ → Tendsto (fun k : ℕ ↦ probConvergence J zStar P k δ)
        atTop (𝓝 1)) := by
  dsimp only
  let J : Ell2 → ℝ := fun z ↦ 1 / (1 + ‖z‖ ^ 2)
  have hJ_cont : ContinuousOn J (hilbertCube (0 : Ell2) harmonicDecaySeq) :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun z ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖z‖)).ne').continuousOn
  have hJ_pos : ∀ z ∈ hilbertCube (0 : Ell2) harmonicDecaySeq, 0 < J z := fun z _ ↦ by
    dsimp only [J]
    positivity
  have hzStar : (0 : Ell2) ∈ hilbertCube (0 : Ell2) harmonicDecaySeq :=
    self_mem_hilbertCube 0 harmonicDecaySeq harmonicDecaySeq_nonneg
  have hmax : ∀ z ∈ hilbertCube (0 : Ell2) harmonicDecaySeq, z ≠ 0 → J z < J 0 := by
    intro z _ hz
    dsimp only [J]
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_zero, zero_pow two_ne_zero, add_zero, div_one, div_lt_one (by positivity)]
    linarith [sq_pos_of_pos hnorm]
  refine ⟨infinite_hilbertCube_harmonicDecaySeq, harmonicDecaySeq_pos, hJ_cont, hJ_pos, hzStar,
    hmax, ae_dense_range_sofaLaw 0 harmonicDecaySeq harmonicDecaySeq_pos J
      (measurable_indicator_hilbertCube_of_continuousOn hJ_cont),
    fun {ε} hε ↦ tendsto_sofaLaw_mem_ball_maximizer 0 harmonicDecaySeq harmonicDecaySeq_pos
      J hJ_cont hJ_pos hzStar hmax hε,
    fun {δ} hδ ↦ tendsto_probConvergence_sofaLaw 0 harmonicDecaySeq harmonicDecaySeq_pos
      J hJ_cont hJ_pos hzStar hmax hδ⟩

end Papers.arxiv_2101_01485
