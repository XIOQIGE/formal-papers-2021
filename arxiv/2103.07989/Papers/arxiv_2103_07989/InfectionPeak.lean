module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.SingularComparison
public import Papers.arxiv_2103_07989.TrappingMerging

/-!
# Infection-Peak Convergence in the Focus and Monotone-Node Regimes

Formalization of the main infection-peak convergence theorems from §3.5 (`\label{p3}`, lines
646–678) and Appendix 6.4 (lines 1301–1303) of Dmitrii Rachinskii and Samiha Rouf
(`arXiv:2103.07989v1`), under standard Lean axioms:

- `proposition_four`, `proposition_four_nhds`: Proposition 4 (`\label{p3}`), proving that in the
  focus regime (`IsEnvelopeFocus`), `sup_{t > 0} I(t)` converges to the focus heteroclinic peak
  `I^0_M = heteroclinicPeakI` as `(I(0), S(0)) → (0, 1)` with `0 < I(0)` and `I(0) + S(0) ≤ 1`,
  uniformly with respect to all compatible initial Preisach state functions `r₀`.
- `node_monotone_peak_convergence`, `node_monotone_peak_convergence_nhds`: repaired positive
  node-regime theorem under the linear-barrier condition `m > 1 / ρ` (`linearBarrierCond`),
  proving that the unstable heteroclinic orbit `Γ₀` stays strictly above the `I`-nullcline and
  monotonically approaches `E₀` (`sup_{t ∈ ℝ} (Γ₀ t).1 = E₀.1`), trajectories starting near
  `E_*` never overshoot `E₀.1` (`∀ t ≥ 0, I(t) ≤ E₀.1`), and `sup_{t > 0} I(t) → E₀.1` uniformly
  in `r₀`.
- `uniform_node_peak_convergence`: unconditional specialization on `uniformPreisachDensity` with
  `Rnat = 5 / 4`, `Rint = 9 / 8`, `ρ = 9 / 10`, certifying `IsEnvelopeNode`, `I(t) ≤ E₀.1`,
  monotonicity of `Γ₀`, and uniform convergence `sup_{t > 0} I(t) → E₀.1`.

## Formalization notes

- §3.5, line 653: the `I(0) = 0` boundary yields `I(t) = 0` identically
  (`exists_counterexample_prop4_zero_initial_infection` in `NodeRegime.lean`); the punctured domain
  `0 < I(0)`, `I(0) + S(0) ≤ 1` matches `initialNearInfectionFreeSet ε` (Appendix 6.4, line 1227).
- §3.5, lines 673–678: `IsEnvelopeNode` alone is insufficient for peak non-overshoot
  (`exists_counterexample_node_peak_overshoot` in `NodeRegime.lean`);
  `node_monotone_peak_convergence` adds the linear-barrier condition (`m > 1 / ρ`) verified on
  `uniformPreisachDensity` in `uniform_node_peak_convergence`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

/-! ### 1. Shared Trajectory-Lifting and Singular Lower-Bound Helpers -/

private lemma preisachTrajectoryI_at_heteroclinicPeak {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) :
    let u_anc := heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq
    let tM₀ := heteroclinicPeakTime hRint hR hρ hρ₁.le hq
    (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq tM₀ u_anc).I₀ =
      heteroclinicPeakI hRint hR hρ hρ₁.le hq := by
  intro u_anc tM₀
  obtain ⟨htM_pos, _, _, _, _, _, _, _⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  obtain ⟨_, hsol_on⟩ := heteroclinicOrbit_isPreisachSIRSolutionOn_to_peak hRint hR hρ hρ₁ hq hfoc
    (t₀ := 0) htM_pos.le
  let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
  have hr₀_eq : upperEnvelopeState (Γ₀ 0).1 = u_anc.r₀ := by
    dsimp only [Γ₀, u_anc]
    rw [heteroclinicOrbit_zero, heteroclinicAnchorPoint_r₀]
  have hI0_eq : (Γ₀ (0 + 0)).1 = u_anc.I₀ := by
    dsimp only [Γ₀, u_anc]
    rw [add_zero, heteroclinicOrbit_zero, heteroclinicAnchorPoint_I₀]
  have hS0_eq : (Γ₀ (0 + 0)).2 = u_anc.S₀ := by
    dsimp only [Γ₀, u_anc]
    rw [add_zero, heteroclinicOrbit_zero, heteroclinicAnchorPoint_S₀]
  have hsol_on' : IsPreisachSIRSolutionOn Rnat Rint ρ q u_anc.r₀
      (fun u ↦ (Γ₀ (0 + u)).1) (fun u ↦ (Γ₀ (0 + u)).2) tM₀ := by
    rw [← hr₀_eq]
    simpa only [sub_zero] using hsol_on
  have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u_anc
  have hgron := preisachSIR_gronwall_bound (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq
    htM_pos.le (isPreisachSIRSolutionOn_of_solution hspec.2.2.1) hsol_on'
    (hspec.1.symm ▸ u_anc.compat) (hI0_eq.symm ▸ u_anc.compat)
    (by rw [hspec.1, hspec.2.1, mem_sirSimplex_iff]
        exact ⟨u_anc.nonneg_I, u_anc.nonneg_S, u_anc.sum_le_one⟩)
    (by rw [hI0_eq, hS0_eq, mem_sirSimplex_iff]
        exact ⟨u_anc.nonneg_I, u_anc.nonneg_S, u_anc.sum_le_one⟩)
    tM₀ ⟨htM_pos.le, le_rfl⟩
  have hC0 : |preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u_anc 0 - (Γ₀ (0 + 0)).1| +
      |preisachTrajectoryS (by linarith) hR.le hρ.le hρ₁.le hq u_anc 0 - (Γ₀ (0 + 0)).2| +
      2 * ((Rnat - Rint) * preisachSup q) * tM₀ *
        ∫ α in preisachTriangle, |u_anc.r₀ α - u_anc.r₀ α| = 0 := by
    rw [hspec.1, hspec.2.1, hI0_eq, hS0_eq]
    simp
  rw [hC0, zero_mul] at hgron
  have hI_eq : preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u_anc tM₀ =
      (Γ₀ (0 + tM₀)).1 := by
    have hS_nn : 0 ≤ |preisachTrajectoryS (by linarith) hR.le hρ.le hρ₁.le hq u_anc tM₀ -
        (Γ₀ (0 + tM₀)).2| := abs_nonneg _
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [hS_nn, hgron.1]))
  rw [preisachSemiflow_I₀ _ _ _ _ _ htM_pos.le, hI_eq, zero_add, heteroclinicPeakI_def,
    heteroclinicPeak_def]

private lemma preisachTrajectoryI_at_heteroclinic_of_monotone {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hmono : Monotone fun t ↦ (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1)
    {T : ℝ} (hT : 0 ≤ T) :
    let u_anc := heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq
    (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T u_anc).I₀ =
      (heteroclinicOrbit hRint hR hρ hρ₁.le hq T).1 := by
  intro u_anc
  obtain ⟨_, hsol_gl⟩ := heteroclinicOrbit_isPreisachSIRSolution_of_monotone hRint hR hρ hρ₁ hq
    hmono 0
  let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
  have hr₀_eq : upperEnvelopeState (Γ₀ 0).1 = u_anc.r₀ := by
    dsimp only [Γ₀, u_anc]
    rw [heteroclinicOrbit_zero, heteroclinicAnchorPoint_r₀]
  have hI0_eq : (Γ₀ (0 + 0)).1 = u_anc.I₀ := by
    dsimp only [Γ₀, u_anc]
    rw [add_zero, heteroclinicOrbit_zero, heteroclinicAnchorPoint_I₀]
  have hS0_eq : (Γ₀ (0 + 0)).2 = u_anc.S₀ := by
    dsimp only [Γ₀, u_anc]
    rw [add_zero, heteroclinicOrbit_zero, heteroclinicAnchorPoint_S₀]
  have hsol_gl' : IsPreisachSIRSolution Rnat Rint ρ q u_anc.r₀
      (fun u ↦ (Γ₀ (0 + u)).1) (fun u ↦ (Γ₀ (0 + u)).2) := by
    rw [← hr₀_eq]
    exact hsol_gl
  have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u_anc
  have h_eq := (hspec.2.2.2 (fun u ↦ (Γ₀ (0 + u)).1) (fun u ↦ (Γ₀ (0 + u)).2)
    hI0_eq hS0_eq hsol_gl' T hT).1
  rw [preisachSemiflow_I₀ _ _ _ _ _ hT, ← h_eq, zero_add]

private lemma exists_singular_lower_bound_of_semiflow_I {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {T target η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (h_reach : target - η / 2 <
      (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T
        (heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq)).I₀) :
    ∃ ε₂ > 0, ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε₂ →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        ∃ t' > 0, target - η < I (t' + T) := by
  set u_anc := heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq
  have hcont := (preisachSemiflow_continuous (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq).comp
    (continuous_const.prodMk continuous_id : Continuous fun v : PreisachPhasePoint ↦
      ((⟨T, hT.le⟩ : NNReal), v))
  obtain ⟨δ, hδ_pos, hδ_map⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := u_anc))
    (η / 2) (half_pos hη)
  obtain ⟨ε₂, hε₂_mem, hcmp⟩ := preisach_singular_comparison_uniform hRint hR hρ hρ₁.le hq hδ_pos
  refine ⟨ε₂, hε₂_mem.1, fun u hu I S hI0 hS0 hsol ↦ ?_⟩
  obtain ⟨t', ht'_pos, _, _, hdist⟩ := hcmp u hu
  have hclose := hδ_map hdist
  have hI_diff : |(preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T
      (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq t' u)).I₀ -
      (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T u_anc).I₀| < η / 2 := by
    refine lt_of_le_of_lt ?_ hclose
    rw [phaseDist_eq]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hadd := (preisachSemiflow_add_components (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq
    ht'_pos.le hT.le u).1
  have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u
  have hI_uniq := (hspec.2.2.2 I S hI0 hS0 hsol (t' + T) (add_pos ht'_pos hT).le).1
  refine ⟨t', ht'_pos, ?_⟩
  rw [hI_uniq, ← preisachSemiflow_I₀ _ _ _ _ _ (add_pos ht'_pos hT).le, hadd]
  linarith [(abs_lt.mp hI_diff).1]

private lemma initialNearInfectionFreeSet_iff_mem_ball {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ initialNearInfectionFreeSet ε ↔
      p ∈ ball (0, 1) ε ∩ {x : ℝ × ℝ | 0 < x.1 ∧ x.1 + x.2 ≤ 1} := by
  rw [mem_initialNearInfectionFreeSet, mem_inter_iff, mem_ball, Prod.dist_eq, Real.dist_eq,
    Real.dist_eq, sub_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨hp1, hp12, hp2⟩
    have h1 : |p.1| < ε := by rw [abs_of_pos hp1]; linarith
    have h2 : |p.2 - 1| < ε := by rw [abs_of_neg (by linarith)]; linarith
    exact ⟨max_lt h1 h2, hp1, by linarith⟩
  · rintro ⟨hdist, hp1, hsum⟩
    have h2 : |p.2 - 1| < ε := (le_max_right _ _).trans_lt hdist
    have h1S : 1 - ε < p.2 := by linarith [(abs_lt.mp h2).1]
    exact ⟨hp1, by linarith, by linarith⟩

/-! ### 2. Focus Regime: Proposition 4 (`\label{p3}`) -/

/-- **Focus-regime uniform infection-peak convergence**: when `1 < R₀^{int} < R₀^{nat}`,
`0 < ρ < 1`, `IsPreisachDensity q`, and `E₀` is a focus (`IsEnvelopeFocus`), for every `η > 0`
there exists `ε > 0` such that every coupled SIR–Preisach trajectory starting at `u` with
`0 < u.I₀`, `u.I₀ + u.S₀ ≤ 1`, and `1 - ε < u.S₀` satisfies `I(t) < I^0_M + η` for all `t ≥ 0`
and `|sup_{t > 0} I(t) - I^0_M| < η`, uniformly with respect to all compatible initial Preisach
state functions `u.r₀`. -/
theorem proposition_four {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) {η : ℝ} (hη : 0 < η) :
    let I_M := heteroclinicPeakI hRint hR hρ hρ₁.le hq
    ∃ ε > 0, ∀ u : PreisachPhasePoint,
      0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε < u.S₀ →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        (∀ t ≥ 0, I t < I_M + η) ∧
          |sSup (I '' Ioi 0) - I_M| < η ∧
          |(⨆ t : {t : ℝ // 0 < t}, I t.1) - I_M| < η := by
  intro I_M
  have hlim_fst : Tendsto (fun ε ↦ (perturbedPeak Rnat Rint ρ hq ε).1) (𝓝[>] 0) (𝓝 I_M) := by
    dsimp only [I_M]
    rw [heteroclinicPeakI_def]
    exact continuous_fst.continuousAt.tendsto.comp (tendsto_perturbedPeak hRint hR hρ hρ₁ hq hfoc)
  have hev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioo 0 (1 - 1 / Rint) ∧
      (perturbedPeak Rnat Rint ρ hq ε).1 < I_M + η := by
    have hR_inv : 0 < 1 - 1 / Rint := sub_pos.mpr ((div_lt_one (by linarith)).mpr hRint)
    exact (Filter.eventually_of_mem (Ioo_mem_nhdsGT hR_inv) fun _ h ↦ h).and
      (hlim_fst.eventually (Iio_mem_nhds (by linarith : I_M < I_M + η)))
  obtain ⟨ε₁, hε₁_mem, hε₁_lt⟩ := hev.exists
  obtain ⟨htM_pos, _, _, _, _, _, _, _⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  have h_anc_I :
      (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq
        (heteroclinicPeakTime hRint hR hρ hρ₁.le hq)
        (heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq)).I₀ = I_M :=
    preisachTrajectoryI_at_heteroclinicPeak hRint hR hρ hρ₁ hq hfoc
  obtain ⟨ε₂, hε₂_pos, h_low⟩ := exists_singular_lower_bound_of_semiflow_I hRint hR hρ hρ₁ hq
    (target := I_M) htM_pos hη (by rw [h_anc_I]; linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁_mem.1 hε₂_pos, fun u huI husum huS I S hI0 hS0 hsol ↦ ?_⟩
  have hu_mem₁ : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε₁ :=
    mem_initialNearInfectionFreeSet.mpr ⟨huI, by linarith, by linarith [min_le_left ε₁ ε₂]⟩
  have hu_mem₂ : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε₂ :=
    mem_initialNearInfectionFreeSet.mpr ⟨huI, by linarith, by linarith [min_le_right ε₁ ε₂]⟩
  obtain ⟨hI_le, hsup_le⟩ := trappingDomain_fst_le_peakI hRint hR hρ hρ₁ hq hfoc
    hε₁_mem le_rfl u hu_mem₁ hI0 hS0 hsol
  obtain ⟨t', ht'_pos, hI_gt⟩ := h_low u hu_mem₂ I S hI0 hS0 hsol
  have hpos_t : 0 < t' + heteroclinicPeakTime hRint hR hρ hρ₁.le hq :=
    add_pos ht'_pos htM_pos
  have hbdd_img : BddAbove (I '' Ioi 0) :=
    ⟨(perturbedPeak Rnat Rint ρ hq ε₁).1, fun y ⟨t, ht, hy⟩ ↦ hy ▸ hI_le t ht.le⟩
  have hsup_ge : I_M - η < sSup (I '' Ioi 0) :=
    hI_gt.trans_le (le_csSup hbdd_img ⟨t' + heteroclinicPeakTime hRint hR hρ hρ₁.le hq,
      hpos_t, rfl⟩)
  have hbdd_rng : BddAbove (range fun t : {t : ℝ // 0 < t} ↦ I t.1) :=
    ⟨(perturbedPeak Rnat Rint ρ hq ε₁).1, fun y ⟨t, hy⟩ ↦ hy ▸ hI_le t.1 t.2.le⟩
  have hiSup_ge : I_M - η < ⨆ t : {t : ℝ // 0 < t}, I t.1 :=
    hI_gt.trans_le (le_ciSup hbdd_rng ⟨t' + heteroclinicPeakTime hRint hR hρ hρ₁.le hq, hpos_t⟩)
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  have hiSup_le : (⨆ t : {t : ℝ // 0 < t}, I t.1) ≤ (perturbedPeak Rnat Rint ρ hq ε₁).1 :=
    ciSup_le fun t ↦ hI_le t.1 t.2.le
  exact ⟨fun t ht ↦ (hI_le t ht).trans_lt hε₁_lt,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Filter-neighborhood form of uniform focus-regime peak convergence**: `sup_{t > 0} I(t)`
converges to `I^0_M` along
`comap (fun u ↦ (u.I₀, u.S₀)) (𝓝[{p | 0 < p.1 ∧ p.1 + p.2 ≤ 1}] (0, 1))`, uniformly in
`u.r₀`. -/
theorem proposition_four_nhds {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) :
    let I_M := heteroclinicPeakI hRint hR hρ hρ₁.le hq
    let D := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 + p.2 ≤ 1}
    Tendsto (fun u : PreisachPhasePoint ↦
        sSup (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u '' Ioi 0))
      (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 I_M) ∧
    Tendsto (fun u : PreisachPhasePoint ↦
        ⨆ t : {t : ℝ // 0 < t},
          preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u t.1)
      (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 I_M) ∧
    ∀ η > 0, ∀ᶠ p in 𝓝[D] (0, 1), ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) = p →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        |sSup (I '' Ioi 0) - I_M| < η ∧ |(⨆ t : {t : ℝ // 0 < t}, I t.1) - I_M| < η := by
  intro I_M D
  have hev : ∀ η > 0, ∀ᶠ p in 𝓝[D] (0, 1), ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) = p →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        |sSup (I '' Ioi 0) - I_M| < η ∧ |(⨆ t : {t : ℝ // 0 < t}, I t.1) - I_M| < η := by
    intro η hη
    obtain ⟨ε, hε, hprop⟩ := proposition_four hRint hR hρ hρ₁ hq hfoc hη
    refine Filter.mem_of_superset (inter_mem_nhdsWithin D (Metric.ball_mem_nhds (0, 1) hε)) ?_
    rintro p ⟨hpD, hp_ball⟩ u rfl I S hI0 hS0 hsol
    have hmem : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε :=
      initialNearInfectionFreeSet_iff_mem_ball.mpr ⟨hp_ball, hpD⟩
    rw [mem_initialNearInfectionFreeSet] at hmem
    exact (hprop u hmem.1 (by linarith [hmem.2.1]) (by linarith [hmem.2.2]) I S hI0 hS0 hsol).2
  refine ⟨Metric.tendsto_nhds.mpr fun η hη ↦ ?_, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, hev⟩
  · refine mem_comap.mpr ⟨_, hev η hη, fun u hu ↦ ?_⟩
    have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u
    rw [mem_ofPred_eq, Real.dist_eq]
    exact (hu u rfl _ _ hspec.1 hspec.2.1 hspec.2.2.1).1
  · refine mem_comap.mpr ⟨_, hev η hη, fun u hu ↦ ?_⟩
    have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u
    rw [mem_ofPred_eq, Real.dist_eq]
    exact (hu u rfl _ _ hspec.1 hspec.2.1 hspec.2.2.1).2

/-! ### 3. Monotone-Node Regime: Global Non-Overshoot and Peak Convergence -/

private lemma heteroclinicOrbit_cross_gt_of_le {Rnat Rint ρ t : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hle : (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).2 ≤
      1 / upperEnvelopeR0 Rnat Rint q (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    ∃ t₁ : ℝ, (∀ s < t₁, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ s).1 < (Γ₀ s).2) ∧
      E₀.1 < (Γ₀ t₁).1 := by
  intro Γ₀ E₀
  have hb := heteroclinicParams_bounds hRint hR hρ
  obtain ⟨hsol, hmem, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  rw [isTwoSidedEnvelopeSol_iff] at hsol
  have hnonpos : ∀ s ≤ 0, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ s).1 < (Γ₀ s).2 := fun s hs ↦ by
    have hRb := envelopeR0_bounds hR.le hq (Γ₀ s).1
    have h1 := one_div_le_one_div_of_le (by linarith : 0 < Rint) (hRb.1.trans hRb.2.1)
    have hS := (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq hs).2.2.1
    exact lt_of_le_of_lt h1 (hb.1.trans_le hS)
  have ht_pos : 0 < t := lt_of_not_ge fun hle0 ↦ not_lt_of_ge hle (hnonpos t hle0)
  let g : ℝ → ℝ := fun s ↦ (Γ₀ s).2 - 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ s).1
  have hΓc : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  have hg_cont : Continuous g :=
    (continuous_snd.comp hΓc).sub (continuous_const.div
      ((continuous_upperEnvelopeR0 Rnat Rint hq).comp (continuous_fst.comp hΓc))
      fun s ↦ by linarith [envelopeR0_bounds hR.le hq (Γ₀ s).1])
  let Sset : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have hcl : IsClosed Sset := hg_cont.continuousOn.preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  let t₁ : ℝ := sInf Sset
  have ht₁_mem : t₁ ∈ Sset := hcl.csInf_mem ⟨t, ⟨ht_pos.le, le_rfl⟩, sub_nonpos.mpr hle⟩
    ⟨0, fun _ h ↦ h.1.1⟩
  have hg0 : 0 < g 0 := sub_pos.mpr (hnonpos 0 le_rfl)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
    have : g 0 ≤ 0 := h ▸ ht₁_mem.2; linarith
  have hbefore_pos : ∀ s ∈ Ico 0 t₁, 0 < g s := fun s hs ↦ by
    by_contra hbad; push Not at hbad
    exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hbad⟩)
  have hg_t₁ : g t₁ = 0 := by
    have hcont : ContinuousWithinAt g (Ico 0 t₁) t₁ := hg_cont.continuousWithinAt
    have : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
    have hge : 0 ≤ g t₁ := ge_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore_pos s hs).le)
    exact le_antisymm ht₁_mem.2 hge
  have hnull_le : ∀ s ≤ t₁, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ s).1 ≤ (Γ₀ s).2 := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs_pos
    · exact (hnonpos s hs0).le
    · rcases hs.eq_or_lt with rfl | hlt
      · dsimp [g] at hg_t₁; linarith
      · exact (sub_pos.mp (hbefore_pos s ⟨hs_pos.le, hlt⟩)).le
  have hline := heteroclinicOrbit_above_endemic_line_of_le_nullcline hRint hR hρ hρ₁ hq
    hnull_le le_rfl
  have hcr : (Γ₀ t₁).2 = 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t₁).1 := by
    dsimp [g] at hg_t₁; linarith
  have hbal_pos : 0 < endemicBalanceFn Rnat Rint ρ q 0 (Γ₀ t₁).1 := by
    rw [endemicBalanceFn_def, thetaEnvelopeR0_zero, ← hcr]
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hsimp := mem_sirSimplex_iff.mp (hmem t₁).1
  have hI_mem : (Γ₀ t₁).1 ∈ Icc 0 1 := ⟨hsimp.1, by linarith [hsimp.2.1, hsimp.2.2]⟩
  have hE₀_fst : E₀.1 = endemicContinuumI hRint hR hρ hρ₁.le hq 0 :=
    endemicContinuumEq_fst hRint hR hρ hρ₁.le hq h0_mem
  have hE₀_gt : E₀.1 < (Γ₀ t₁).1 := by
    by_contra hle_i; push Not at hle_i
    have hbal_le := (strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq h0_mem).monotoneOn
      hI_mem (endemicContinuumI_spec hRint hR hρ hρ₁.le hq h0_mem).1 (hE₀_fst ▸ hle_i)
    linarith [(endemicContinuumI_spec hRint hR hρ hρ₁.le hq h0_mem).2]
  exact ⟨t₁, fun s hs ↦ (le_or_gt s 0).elim (hnonpos s)
    fun hs_pos ↦ sub_pos.mp (hbefore_pos s ⟨hs_pos.le, hs⟩), hE₀_gt⟩

private lemma heteroclinicOrbit_monotone_of_fst_le {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hle : ∀ t : ℝ, (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1 ≤
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0).1) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    (∀ t : ℝ, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2) ∧
      StrictMono (fun t ↦ (Γ₀ t).1) ∧
      (∀ t : ℝ, (Γ₀ t).1 < E₀.1) ∧
      sSup (range fun t ↦ (Γ₀ t).1) = E₀.1 := by
  intro Γ₀ E₀
  obtain ⟨hsol, hmem, _, htop⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  rw [isTwoSidedEnvelopeSol_iff] at hsol
  have habove : ∀ t : ℝ, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2 := fun t ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, _, ht₁_gt⟩ := heteroclinicOrbit_cross_gt_of_le hRint hR hρ hρ₁ hq hnot
    exact absurd (hle t₁) ht₁_gt.not_ge
  have hmono : StrictMono (fun t ↦ (Γ₀ t).1) :=
    strictMono_of_deriv_pos (fun t ↦ by
      have hd : HasDerivAt (fun s ↦ (Γ₀ s).1) (envelopeSIRField Rnat Rint ρ q (Γ₀ t)).1 t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
      have hRt : 0 < upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 := by
        linarith [envelopeR0_bounds hR.le hq (Γ₀ t).1]
      have hRS := mul_lt_mul_of_pos_left (habove t) hRt
      rw [mul_one_div_cancel hRt.ne'] at hRS
      rw [hd.deriv, envelopeSIRField_fst]
      nlinarith [(hmem t).2.1])
  have hlt_all : ∀ t : ℝ, (Γ₀ t).1 < E₀.1 := fun t ↦ (hmono (lt_add_one t)).trans_le (hle (t + 1))
  have hbdd : BddAbove (range fun t ↦ (Γ₀ t).1) := ⟨E₀.1, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  have hsup : sSup (range fun t ↦ (Γ₀ t).1) = E₀.1 := by
    refine le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hle t)) ?_
    by_contra hlt; push Not at hlt
    have hlim := continuous_fst.continuousAt.tendsto.comp htop
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim ((E₀.1 - sSup (range fun t ↦ (Γ₀ t).1)) / 2)
      (by linarith)
    have hd := hT T le_rfl
    change |(Γ₀ T).1 - E₀.1| < (E₀.1 - sSup (range fun t ↦ (Γ₀ t).1)) / 2 at hd
    have hle_s := le_csSup hbdd ⟨T, rfl⟩
    linarith [(abs_lt.mp hd).1]
  exact ⟨habove, hmono, hlt_all, hsup⟩

private lemma heteroclinicOrbit_fst_le_of_linearBarrier {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm_rho : 1 / ρ < m)
    (hbar : let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
      ∀ I ∈ Icc 0 E₀.1, I < E₀.1 →
        (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).2 +
          m * (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).1 < 0) :
    ∀ t : ℝ, (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1 ≤
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0).1 := by
  let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
  let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : 1 < m := (one_lt_one_div hρ hρ₁).trans hm_rho
  have hE₀1 : 0 < E₀.1 := (mem_openPosQuadrant_iff.mp
    (endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq)).1
  have hE₀2 : E₀.2 = 1 - E₀.1 / ρ :=
    (endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁.le hq h0_mem).trans
      (by rw [endemicContinuumEq_fst hRint hR hρ hρ₁.le hq h0_mem])
  have hbar_line : 1 < E₀.2 + m * E₀.1 := by
    have hmul := mul_lt_mul_of_pos_right hm_rho hE₀1
    rw [one_div_mul_eq_div] at hmul
    dsimp [E₀] at hE₀2 ⊢; linarith
  obtain ⟨hsol, hmem, hbot, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  rw [isTwoSidedEnvelopeSol_iff] at hsol
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, hbad⟩ := hnot
  have hex_branch : ∃ t₁ : ℝ,
      (∀ s < t₁, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ s).1 < (Γ₀ s).2) ∧ E₀.1 < (Γ₀ t₁).1 := by
    by_cases hhit : ∃ t ≤ t_bad, (Γ₀ t).2 ≤ 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1
    · obtain ⟨t_c, _, ht_c⟩ := hhit
      exact heteroclinicOrbit_cross_gt_of_le hRint hR hρ hρ₁ hq ht_c
    · push Not at hhit
      exact ⟨t_bad, fun s hs ↦ hhit s hs.le, hbad⟩
  obtain ⟨t₁, h_above_t₁, ht₁_gt⟩ := hex_branch
  have hΓc : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  have hmono_ic : StrictMonoOn (fun s ↦ (Γ₀ s).1) (Iic t₁) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic t₁)
      (continuous_fst.comp hΓc).continuousOn
      (fun s _ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hsol s)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Iic] at hs
        have hRt : 0 < upperEnvelopeR0 Rnat Rint q (Γ₀ s).1 := by
          linarith [envelopeR0_bounds hR.le hq (Γ₀ s).1]
        have hRS := mul_lt_mul_of_pos_left (h_above_t₁ s hs) hRt
        rw [mul_one_div_cancel hRt.ne'] at hRS
        change (envelopeSIRField Rnat Rint ρ q (Γ₀ s)).1 > 0
        rw [envelopeSIRField_fst]
        nlinarith [(hmem s).2.1])
  let δ_bar : ℝ := min E₀.1 ((E₀.2 + m * E₀.1 - 1) / (m - 1))
  have hδ_bar : 0 < δ_bar := lt_min hE₀1 (div_pos (by linarith) (by linarith))
  have hIb : Tendsto (fun s ↦ (Γ₀ s).1) atBot (𝓝 0) := by
    simpa [Function.comp_def, infectionFreeEq_fst] using
      continuous_fst.continuousAt.tendsto.comp hbot
  obtain ⟨T_a, hT_a⟩ := Filter.eventually_atBot.mp
    ((hIb.eventually (Iio_mem_nhds hδ_bar)).and (eventually_le_atBot t₁))
  let T₀ := min T_a t₁
  have hT₀_pred := hT_a T₀ (min_le_left _ _)
  have hT₀_lt : (Γ₀ T₀).1 < δ_bar := hT₀_pred.1
  have hT₀_le : T₀ ≤ t₁ := min_le_right _ _
  have hx_sol : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex
      (Γ₀ (T₀ + 0)) (t₁ - T₀) (fun u ↦ Γ₀ (T₀ + u)) :=
    ⟨sub_nonneg.mpr hT₀_le, rfl, fun u _ ↦ (hmem (T₀ + u)).1, fun u _ ↦ by
      have hsh : HasDerivAt (fun s : ℝ ↦ T₀ + s) 1 u := by
        simpa using (hasDerivAt_id' u).const_add T₀
      exact ((hsol (T₀ + u)).scomp u hsh |>.congr_deriv (one_smul ℝ _)).hasDerivWithinAt⟩
  have hx_mono : MonotoneOn (fun u ↦ (Γ₀ (T₀ + u)).1) (Icc 0 (t₁ - T₀)) := fun u hu v hv huv ↦
    hmono_ic.monotoneOn (mem_Iic.mpr (by linarith [hu.2])) (mem_Iic.mpr (by linarith [hv.2]))
      (by linarith)
  have h_lift := isPreisachSIRSolutionOn_of_monotone_envelope q hx_sol hx_mono
  have hm0 := mem_sirSimplex_iff.mp (hmem T₀).1
  let u₀ : PreisachPhasePoint :=
    ⟨(Γ₀ T₀).1, (Γ₀ T₀).2, upperEnvelopeState (Γ₀ T₀).1,
      hm0.1, hm0.2.1, hm0.2.2, isCompatibleInit_upperEnvelopeState _⟩
  have hsol_on' : IsPreisachSIRSolutionOn Rnat Rint ρ q u₀.r₀
      (fun u ↦ (Γ₀ (T₀ + u)).1) (fun u ↦ (Γ₀ (T₀ + u)).2) (t₁ - T₀) := by
    simpa only [add_zero] using h_lift.2.2.2
  have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u₀
  have hgron := preisachSIR_gronwall_bound (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq
    (sub_nonneg.mpr hT₀_le) (isPreisachSIRSolutionOn_of_solution hspec.2.2.1) hsol_on'
    (hspec.1.symm ▸ u₀.compat) (by simpa only [add_zero] using u₀.compat)
    (by rw [hspec.1, hspec.2.1, mem_sirSimplex_iff]
        exact ⟨u₀.nonneg_I, u₀.nonneg_S, u₀.sum_le_one⟩)
    (by simpa only [add_zero] using (hmem T₀).1)
    (t₁ - T₀) ⟨sub_nonneg.mpr hT₀_le, le_rfl⟩
  have hC0 : |preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u₀ 0 - (Γ₀ (T₀ + 0)).1| +
      |preisachTrajectoryS (by linarith) hR.le hρ.le hρ₁.le hq u₀ 0 - (Γ₀ (T₀ + 0)).2| +
      2 * ((Rnat - Rint) * preisachSup q) * (t₁ - T₀) *
        ∫ α in preisachTriangle, |u₀.r₀ α - u₀.r₀ α| = 0 := by
    rw [hspec.1, hspec.2.1]
    simp [u₀]
  rw [hC0, zero_mul] at hgron
  have hI_eq : preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u₀ (t₁ - T₀) =
      (Γ₀ t₁).1 := by
    have h1 : preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u₀ (t₁ - T₀) =
        (Γ₀ (T₀ + (t₁ - T₀))).1 := by
      have hS_nn : 0 ≤ |preisachTrajectoryS (by linarith) hR.le hρ.le hρ₁.le hq u₀ (t₁ - T₀) -
          (Γ₀ (T₀ + (t₁ - T₀))).2| := abs_nonneg _
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [hS_nn, hgron.1]))
    rw [show T₀ + (t₁ - T₀) = t₁ by ring] at h1
    exact h1
  have hu₀_I : u₀.I₀ ≤ E₀.1 := hT₀_lt.le.trans (min_le_left _ _)
  have hu₀_S : u₀.S₀ ≤ E₀.2 + m * (E₀.1 - u₀.I₀) := by
    have h1 : u₀.I₀ ≤ (E₀.2 + m * E₀.1 - 1) / (m - 1) := hT₀_lt.le.trans (min_le_right _ _)
    have h2 : u₀.I₀ * (m - 1) ≤ E₀.2 + m * E₀.1 - 1 :=
      (le_div_iff₀ (by linarith : 0 < m - 1)).mp h1
    change (Γ₀ T₀).2 ≤ _
    linarith [hm0.2.2]
  have hbar_bd := (preisach_linear_barrier_upper_bound hRint hR hρ hρ₁.le hq hm1 hbar u₀
    hu₀_I hu₀_S hspec.1 hspec.2.1 hspec.2.2.1 (t₁ - T₀) (sub_nonneg.mpr hT₀_le)).1
  linarith [ht₁_gt, hI_eq, hbar_bd]

/-- **Repaired monotone-node infection-peak convergence**: when `1 < R₀^{int} < R₀^{nat}`,
`0 < ρ < 1`, `IsPreisachDensity q`, and a linear barrier `S + m I = S^*_0 + m I^*_0` with slope
`m > 1 / ρ` points strictly inward on `[0, I^*_0)` (`hbar`), then:
1. the unstable heteroclinic orbit `Γ₀` stays strictly above `S = 1 / R̂⁰(I)` for all `t ∈ ℝ`,
   `(Γ₀ ·).1` is strictly increasing with `(Γ₀ t).1 < I^*_0` and `sup_{t ∈ ℝ} (Γ₀ t).1 = I^*_0`;
2. there exists `ε₀ > 0` such that every trajectory starting with `0 < u.I₀`, `u.I₀ + u.S₀ ≤ 1`,
   `1 - ε₀ < u.S₀` satisfies `I(t) ≤ I^*_0` for all `t ≥ 0`;
3. for every `η > 0` there exists `ε > 0` such that `I(t) ≤ I^*_0` for all `t ≥ 0`,
   `|sup_{t > 0} I(t) - I^*_0| < η`, and `|(⨆ t : {t : ℝ // 0 < t}, I t.1) - I^*_0| < η`,
   uniformly across all compatible initial Preisach state functions `u.r₀`. -/
theorem node_monotone_peak_convergence {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm_rho : 1 / ρ < m)
    (hbar : let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
      ∀ I ∈ Icc 0 E₀.1, I < E₀.1 →
        (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).2 +
          m * (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).1 < 0) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    (∀ t : ℝ, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2) ∧
      StrictMono (fun t ↦ (Γ₀ t).1) ∧
      (∀ t : ℝ, (Γ₀ t).1 < E₀.1) ∧
      sSup (range fun t ↦ (Γ₀ t).1) = E₀.1 ∧
      (∃ ε₀ > 0, ∀ u : PreisachPhasePoint,
        0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε₀ < u.S₀ →
        ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
          IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S → ∀ t ≥ 0, I t ≤ E₀.1) ∧
      ∀ η > 0, ∃ ε > 0, ∀ u : PreisachPhasePoint,
        0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε < u.S₀ →
        ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
          IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
          (∀ t ≥ 0, I t ≤ E₀.1) ∧
            |sSup (I '' Ioi 0) - E₀.1| < η ∧
            |(⨆ t : {t : ℝ // 0 < t}, I t.1) - E₀.1| < η := by
  intro Γ₀ E₀
  have hle_Γ := heteroclinicOrbit_fst_le_of_linearBarrier hRint hR hρ hρ₁ hq hm_rho hbar
  obtain ⟨habove, hmono, hlt_all, hsup⟩ :=
    heteroclinicOrbit_monotone_of_fst_le hRint hR hρ hρ₁ hq hle_Γ
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : 1 < m := (one_lt_one_div hρ hρ₁).trans hm_rho
  have hE₀1 : 0 < E₀.1 := (mem_openPosQuadrant_iff.mp
    (endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq)).1
  have hE₀2 : E₀.2 = 1 - E₀.1 / ρ :=
    (endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁.le hq h0_mem).trans
      (by rw [endemicContinuumEq_fst hRint hR hρ hρ₁.le hq h0_mem])
  have hbar_line : 1 < E₀.2 + m * E₀.1 := by
    have hmul := mul_lt_mul_of_pos_right hm_rho hE₀1
    rw [one_div_mul_eq_div] at hmul
    dsimp [E₀] at hE₀2 ⊢; linarith
  let ε₁ : ℝ := min E₀.1 ((E₀.2 + m * E₀.1 - 1) / (m - 1))
  have hε₁_pos : 0 < ε₁ := lt_min hE₀1 (div_pos (by linarith) (by linarith))
  have h_upper : ∀ u : PreisachPhasePoint,
      0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε₁ < u.S₀ →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S → ∀ t ≥ 0, I t ≤ E₀.1 := by
    intro u _ husum huS I S hI0 hS0 hsol t ht
    have huI_lt : u.I₀ < ε₁ := by linarith
    have huI_le : u.I₀ ≤ E₀.1 := huI_lt.le.trans (min_le_left _ _)
    have huS_le : u.S₀ ≤ E₀.2 + m * (E₀.1 - u.I₀) := by
      have h1 : u.I₀ ≤ (E₀.2 + m * E₀.1 - 1) / (m - 1) := huI_lt.le.trans (min_le_right _ _)
      have h2 : u.I₀ * (m - 1) ≤ E₀.2 + m * E₀.1 - 1 :=
        (le_div_iff₀ (by linarith : 0 < m - 1)).mp h1
      linarith
    exact (preisach_linear_barrier_upper_bound hRint hR hρ hρ₁.le hq hm1 hbar u
      huI_le huS_le hI0 hS0 hsol t ht).1
  refine ⟨habove, hmono, hlt_all, hsup, ⟨ε₁, hε₁_pos, h_upper⟩, fun η hη ↦ ?_⟩
  obtain ⟨_, _, _, htop⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  have hlim_I : Tendsto (fun t ↦ (Γ₀ t).1) atTop (𝓝 E₀.1) :=
    continuous_fst.continuousAt.tendsto.comp htop
  obtain ⟨T_a, hT_a⟩ := Filter.eventually_atTop.mp
    ((hlim_I.eventually (Ioi_mem_nhds (by linarith : E₀.1 - η / 2 < E₀.1))).and
      (eventually_gt_atTop (0 : ℝ)))
  let T := max T_a 1
  have hT_pred := hT_a T (le_max_left _ _)
  have hT_pos : 0 < T := hT_pred.2
  have hT_reach :
      (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T
        (heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq)).I₀ = (Γ₀ T).1 :=
    preisachTrajectoryI_at_heteroclinic_of_monotone hRint hR hρ hρ₁ hq hmono.monotone hT_pos.le
  obtain ⟨ε₂, hε₂_pos, h_low⟩ := exists_singular_lower_bound_of_semiflow_I hRint hR hρ hρ₁ hq
    hT_pos hη (by rw [hT_reach]; exact hT_pred.1)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun u huI husum huS I S hI0 hS0 hsol ↦ ?_⟩
  have hu_le : ∀ t ≥ 0, I t ≤ E₀.1 :=
    h_upper u huI husum (by linarith [min_le_left ε₁ ε₂]) I S hI0 hS0 hsol
  have hu_mem₂ : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε₂ :=
    mem_initialNearInfectionFreeSet.mpr ⟨huI, by linarith, by linarith [min_le_right ε₁ ε₂]⟩
  obtain ⟨t', ht'_pos, hI_gt⟩ := h_low u hu_mem₂ I S hI0 hS0 hsol
  have hpos_t : 0 < t' + T := add_pos ht'_pos hT_pos
  have hbdd_img : BddAbove (I '' Ioi 0) :=
    ⟨E₀.1, fun y ⟨t, ht, hy⟩ ↦ hy ▸ hu_le t ht.le⟩
  have hsup_le : sSup (I '' Ioi 0) ≤ E₀.1 :=
    csSup_le ⟨I 1, 1, zero_lt_one, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ hy ▸ hu_le t ht.le
  have hsup_ge : E₀.1 - η < sSup (I '' Ioi 0) :=
    hI_gt.trans_le (le_csSup hbdd_img ⟨t' + T, hpos_t, rfl⟩)
  have hbdd_rng : BddAbove (range fun t : {t : ℝ // 0 < t} ↦ I t.1) :=
    ⟨E₀.1, fun y ⟨t, hy⟩ ↦ hy ▸ hu_le t.1 t.2.le⟩
  have hiSup_ge : E₀.1 - η < ⨆ t : {t : ℝ // 0 < t}, I t.1 :=
    hI_gt.trans_le (le_ciSup hbdd_rng ⟨t' + T, hpos_t⟩)
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  have hiSup_le : (⨆ t : {t : ℝ // 0 < t}, I t.1) ≤ E₀.1 :=
    ciSup_le fun t ↦ hu_le t.1 t.2.le
  exact ⟨hu_le, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Filter-neighborhood form of monotone-node peak convergence**: `sup_{t > 0} I(t)` converges
to `E₀.1` along `comap (fun u ↦ (u.I₀, u.S₀)) (𝓝[{p | 0 < p.1 ∧ p.1 + p.2 ≤ 1}] (0, 1))`,
uniformly in `u.r₀`. -/
theorem node_monotone_peak_convergence_nhds {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm_rho : 1 / ρ < m)
    (hbar : let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
      ∀ I ∈ Icc 0 E₀.1, I < E₀.1 →
        (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).2 +
          m * (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).1 < 0) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    let D := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 + p.2 ≤ 1}
    Tendsto (fun u : PreisachPhasePoint ↦
        sSup (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u '' Ioi 0))
      (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 E₀.1) ∧
    Tendsto (fun u : PreisachPhasePoint ↦
        ⨆ t : {t : ℝ // 0 < t},
          preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u t.1)
      (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 E₀.1) ∧
    ∀ η > 0, ∀ᶠ p in 𝓝[D] (0, 1), ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) = p →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        (∀ t ≥ 0, I t ≤ E₀.1) ∧ |sSup (I '' Ioi 0) - E₀.1| < η ∧
          |(⨆ t : {t : ℝ // 0 < t}, I t.1) - E₀.1| < η := by
  intro E₀ D
  have hev : ∀ η > 0, ∀ᶠ p in 𝓝[D] (0, 1), ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) = p →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        (∀ t ≥ 0, I t ≤ E₀.1) ∧ |sSup (I '' Ioi 0) - E₀.1| < η ∧
          |(⨆ t : {t : ℝ // 0 < t}, I t.1) - E₀.1| < η := by
    intro η hη
    obtain ⟨_, _, _, _, _, hconv⟩ :=
      node_monotone_peak_convergence hRint hR hρ hρ₁ hq hm_rho hbar
    obtain ⟨ε, hε, hprop⟩ := hconv η hη
    refine Filter.mem_of_superset (inter_mem_nhdsWithin D (Metric.ball_mem_nhds (0, 1) hε)) ?_
    rintro p ⟨hpD, hp_ball⟩ u rfl I S hI0 hS0 hsol
    have hmem : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε :=
      initialNearInfectionFreeSet_iff_mem_ball.mpr ⟨hp_ball, hpD⟩
    rw [mem_initialNearInfectionFreeSet] at hmem
    exact hprop u hmem.1 (by linarith [hmem.2.1]) (by linarith [hmem.2.2]) I S hI0 hS0 hsol
  refine ⟨Metric.tendsto_nhds.mpr fun η hη ↦ ?_, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, hev⟩
  · refine mem_comap.mpr ⟨_, hev η hη, fun u hu ↦ ?_⟩
    have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u
    rw [mem_ofPred_eq, Real.dist_eq]
    exact (hu u rfl _ _ hspec.1 hspec.2.1 hspec.2.2.1).2.1
  · refine mem_comap.mpr ⟨_, hev η hη, fun u hu ↦ ?_⟩
    have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁.le hq u
    rw [mem_ofPred_eq, Real.dist_eq]
    exact (hu u rfl _ _ hspec.1 hspec.2.1 hspec.2.2.1).2.2

/-- **Unconditional uniform-density monotone-node theorem**: on `uniformPreisachDensity` with
`Rnat = 5 / 4`, `Rint = 9 / 8`, `ρ = 9 / 10`, the equilibrium `E₀` is a stable node
(`IsEnvelopeNode`), `Γ₀` stays strictly above `S = 1 / R̂⁰(I)` with `StrictMono (Γ₀ ·).1` and
`sup_{t ∈ ℝ} (Γ₀ t).1 = E₀.1`, every trajectory with `u.I₀ ≤ 1 / 20` satisfies `I(t) ≤ E₀.1`
for all `t ≥ 0`, and `sup_{t > 0} I(t)` converges uniformly in `u.r₀` to `E₀.1`. -/
theorem uniform_node_peak_convergence :
    let hRint : (1 : ℝ) < 9 / 8 := by norm_num
    let hR : (9 / 8 : ℝ) < 5 / 4 := by norm_num
    let hρ : (0 : ℝ) < 9 / 10 := by norm_num
    let hρ₁ : (9 / 10 : ℝ) < 1 := by norm_num
    let hq := isPreisachDensity_uniform
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let D := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 + p.2 ≤ 1}
    IsEnvelopeNode hRint hR hρ hρ₁.le hq ∧
      (∀ t : ℝ, 1 / upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity (Γ₀ t).1 < (Γ₀ t).2) ∧
      StrictMono (fun t ↦ (Γ₀ t).1) ∧
      (∀ t : ℝ, (Γ₀ t).1 < E₀.1) ∧
      sSup (range fun t ↦ (Γ₀ t).1) = E₀.1 ∧
      (∀ u : PreisachPhasePoint, u.I₀ ≤ 1 / 20 → ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity u.r₀ I S →
        ∀ t ≥ 0, I t ≤ E₀.1) ∧
      Tendsto (fun u : PreisachPhasePoint ↦
          sSup (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u '' Ioi 0))
        (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 E₀.1) ∧
      ∀ η > 0, ∃ ε > 0, ∀ u : PreisachPhasePoint,
        0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε < u.S₀ →
        ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
          IsPreisachSIRSolution (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity u.r₀ I S →
          (∀ t ≥ 0, I t ≤ E₀.1) ∧
            |sSup (I '' Ioi 0) - E₀.1| < η ∧
            |(⨆ t : {t : ℝ // 0 < t}, I t.1) - E₀.1| < η := by
  intro hRint hR hρ hρ₁ hq E₀ Γ₀ D
  obtain ⟨hnode, hpreisach_bd, henv_bd⟩ := uniform_node_barrier_bound
  obtain ⟨hsol, hmem, hbot, htop⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  rw [isTwoSidedEnvelopeSol_iff] at hsol
  have hIb : Tendsto (fun s ↦ (Γ₀ s).1) atBot (𝓝 0) := by
    simpa [Function.comp_def, infectionFreeEq_fst] using
      continuous_fst.continuousAt.tendsto.comp hbot
  obtain ⟨T_a, hT_a⟩ := Filter.eventually_atBot.mp
    ((hIb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))).and
      (eventually_le_atBot (0 : ℝ)))
  let T₀ := min T_a 0
  have hT₀_pred := hT_a T₀ (min_le_left _ _)
  have hT₀_le : (Γ₀ T₀).1 ≤ 1 / 20 := hT₀_pred.1
  have hT₀_nonpos : T₀ ≤ 0 := min_le_right _ _
  have hΓ_fwd : ODE.IsGlobalForwardODESol
      (envelopeSIRField (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity) sirSimplex
      (Γ₀ T₀) (fun s ↦ Γ₀ (T₀ + s)) := by
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨by simp only [add_zero], fun s _ ↦ (hmem (T₀ + s)).1, fun s _ ↦ ?_⟩
    have hsh : HasDerivAt (fun u : ℝ ↦ T₀ + u) 1 s := by
      simpa using (hasDerivAt_id' s).const_add T₀
    exact ((hsol (T₀ + s)).scomp s hsh |>.congr_deriv (one_smul ℝ _)).hasDerivWithinAt
  have hge_bd := (henv_bd (Γ₀ T₀) (hmem T₀).1 hT₀_le (fun s ↦ Γ₀ (T₀ + s)) hΓ_fwd).1
  have hnonpos : ∀ s ≤ 0, 1 / upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity
      (Γ₀ s).1 < (Γ₀ s).2 := fun s hs ↦ by
    have hb := heteroclinicParams_bounds hRint hR hρ
    have hRb := envelopeR0_bounds hR.le hq (Γ₀ s).1
    have h1 := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 9 / 8) (hRb.1.trans hRb.2.1)
    have hS := (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq hs).2.2.1
    exact lt_of_le_of_lt h1 (hb.1.trans_le hS)
  have hΓc : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  have hmono_nonpos : StrictMonoOn (fun s ↦ (Γ₀ s).1) (Iic 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0)
      (continuous_fst.comp hΓc).continuousOn
      (fun s _ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hsol s)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Iic] at hs
        have hRt : 0 < upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity (Γ₀ s).1 := by
          linarith [envelopeR0_bounds hR.le hq (Γ₀ s).1]
        have hRS := mul_lt_mul_of_pos_left (hnonpos s hs.le) hRt
        rw [mul_one_div_cancel hRt.ne'] at hRS
        change (envelopeSIRField (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity (Γ₀ s)).1 > 0
        rw [envelopeSIRField_fst]
        nlinarith [(hmem s).2.1])
  have hE₀_gt_20 : (1 / 20 : ℝ) < E₀.1 := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁.le hq h0_mem
    have hfst := endemicContinuumEq_fst hRint hR hρ hρ₁.le hq h0_mem
    have h_int : (1 / 20 : ℝ) < (endemicEq (9 / 8) (9 / 10)).1 := by
      rw [endemicEq_fst]; norm_num
    linarith [h_int, hsb.1, hfst]
  have hle_all : ∀ t : ℝ, (Γ₀ t).1 ≤ E₀.1 := fun t ↦ by
    rcases le_or_gt T₀ t with hle | hlt
    · simpa only [add_sub_cancel] using (hge_bd (t - T₀) (sub_nonneg.mpr hle)).1
    · have hlt_T₀ := hmono_nonpos (hlt.le.trans hT₀_nonpos) hT₀_nonpos hlt
      linarith [hlt_T₀, hT₀_le, hE₀_gt_20]
  obtain ⟨habove, hmono, hlt_all, hsup⟩ :=
    heteroclinicOrbit_monotone_of_fst_le hRint hR hρ hρ₁ hq hle_all
  have h_upper : ∀ u : PreisachPhasePoint, u.I₀ ≤ 1 / 20 →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity u.r₀ I S →
        ∀ t ≥ 0, I t ≤ E₀.1 := fun u hu I S hI0 hS0 hsol_u t ht ↦
    ((hpreisach_bd u hu I S hI0 hS0 hsol_u).1 t ht).1
  have hconv : ∀ η > 0, ∃ ε > 0, ∀ u : PreisachPhasePoint,
      0 < u.I₀ → u.I₀ + u.S₀ ≤ 1 → 1 - ε < u.S₀ →
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity u.r₀ I S →
        (∀ t ≥ 0, I t ≤ E₀.1) ∧
          |sSup (I '' Ioi 0) - E₀.1| < η ∧
          |(⨆ t : {t : ℝ // 0 < t}, I t.1) - E₀.1| < η := by
    intro η hη
    have hlim_I : Tendsto (fun t ↦ (Γ₀ t).1) atTop (𝓝 E₀.1) :=
      continuous_fst.continuousAt.tendsto.comp htop
    obtain ⟨T_a, hT_a⟩ := Filter.eventually_atTop.mp
      ((hlim_I.eventually (Ioi_mem_nhds (by linarith : E₀.1 - η / 2 < E₀.1))).and
        (eventually_gt_atTop (0 : ℝ)))
    let T := max T_a 1
    have hT_pred := hT_a T (le_max_left _ _)
    have hT_pos : 0 < T := hT_pred.2
    have hT_reach :
        (preisachSemiflow (by linarith) hR.le hρ.le hρ₁.le hq T
          (heteroclinicAnchorPoint hRint hR hρ hρ₁.le hq)).I₀ = (Γ₀ T).1 :=
      preisachTrajectoryI_at_heteroclinic_of_monotone hRint hR hρ hρ₁ hq hmono.monotone hT_pos.le
    obtain ⟨ε₂, hε₂_pos, h_low⟩ := exists_singular_lower_bound_of_semiflow_I hRint hR hρ hρ₁ hq
      hT_pos hη (by rw [hT_reach]; exact hT_pred.1)
    refine ⟨min (1 / 20) ε₂, lt_min (by norm_num) hε₂_pos,
      fun u huI husum huS I S hI0 hS0 hsol_u ↦ ?_⟩
    have hu_le : ∀ t ≥ 0, I t ≤ E₀.1 :=
      h_upper u (by linarith [min_le_left (1 / 20 : ℝ) ε₂]) I S hI0 hS0 hsol_u
    have hu_mem₂ : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε₂ :=
      mem_initialNearInfectionFreeSet.mpr ⟨huI, by linarith,
        by linarith [min_le_right (1 / 20 : ℝ) ε₂]⟩
    obtain ⟨t', ht'_pos, hI_gt⟩ := h_low u hu_mem₂ I S hI0 hS0 hsol_u
    have hpos_t : 0 < t' + T := add_pos ht'_pos hT_pos
    have hbdd_img : BddAbove (I '' Ioi 0) :=
      ⟨E₀.1, fun y ⟨t, ht, hy⟩ ↦ hy ▸ hu_le t ht.le⟩
    have hsup_le : sSup (I '' Ioi 0) ≤ E₀.1 :=
      csSup_le ⟨I 1, 1, zero_lt_one, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ hy ▸ hu_le t ht.le
    have hsup_ge : E₀.1 - η < sSup (I '' Ioi 0) :=
      hI_gt.trans_le (le_csSup hbdd_img ⟨t' + T, hpos_t, rfl⟩)
    have hbdd_rng : BddAbove (range fun t : {t : ℝ // 0 < t} ↦ I t.1) :=
      ⟨E₀.1, fun y ⟨t, hy⟩ ↦ hy ▸ hu_le t.1 t.2.le⟩
    have hiSup_ge : E₀.1 - η < ⨆ t : {t : ℝ // 0 < t}, I t.1 :=
      hI_gt.trans_le (le_ciSup hbdd_rng ⟨t' + T, hpos_t⟩)
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
    have hiSup_le : (⨆ t : {t : ℝ // 0 < t}, I t.1) ≤ E₀.1 :=
      ciSup_le fun t ↦ hu_le t.1 t.2.le
    exact ⟨hu_le, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have htend : Tendsto (fun u : PreisachPhasePoint ↦
      sSup (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁.le hq u '' Ioi 0))
      (comap (fun u : PreisachPhasePoint ↦ (u.I₀, u.S₀)) (𝓝[D] (0, 1))) (𝓝 E₀.1) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨ε, hε, hprop⟩ := hconv η hη
    refine mem_comap.mpr ⟨_, inter_mem_nhdsWithin D (Metric.ball_mem_nhds (0, 1) hε), ?_⟩
    rintro u ⟨hpD, hp_ball⟩
    have hmem : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε :=
      initialNearInfectionFreeSet_iff_mem_ball.mpr ⟨hp_ball, hpD⟩
    rw [mem_initialNearInfectionFreeSet] at hmem
    have hspec := preisachTrajectory_spec (by norm_num : (0 : ℝ) ≤ 9 / 8)
      hR.le hρ.le hρ₁.le hq u
    rw [mem_ofPred_eq, Real.dist_eq]
    exact (hprop u hmem.1 (by linarith [hmem.2.1]) (by linarith [hmem.2.2])
      _ _ hspec.1 hspec.2.1 hspec.2.2.1).2.1
  exact ⟨hnode, habove, hmono, hlt_all, hsup, h_upper, htend, hconv⟩

end Papers.arxiv_2103_07989
