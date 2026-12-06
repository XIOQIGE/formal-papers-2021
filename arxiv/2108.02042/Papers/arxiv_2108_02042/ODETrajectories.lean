module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Dozsa, Ferenc Schipp, "A
   generalization of the root function", arXiv:2108.02042 (v1), https://arxiv.org/abs/2108.02042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02042.RadialTrajectories

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2108_02042.CircleBranches
import Papers.arxiv_2108_02042.NewtonAlgorithm

/-!
# Maximal Radial ODE Trajectories, Dichotomy, Coverage of $\Omega$, and $(0, R)$ Counterexample

This module completes Section 2 (`cikk_SD_formazott.tex`, lines 296–316) of Tamás Dózsa and Ferenc
Schipp, *A generalization of the root function* (`arXiv:2108.02042v1`):

- Existence, uniqueness, maximality, and boundary-escape behavior of the extended ODE solution
  $\chi_{z_0} : J \to \Omega$ ($J \subseteq I$) for every $(r_0, z_0) \in I \times \Omega$ on any
  open interval $I \subseteq (0, \infty)$.
- Trajectory dichotomy (`maximal_ode_trajectory_disjoint_or_eq`): any two maximal trajectories in
  $\Omega$ are either disjoint or identical.
- Full regular-domain coverage (`iUnion_maximal_ode_trajectory_eq_regularDomain`): taking the union
  of all maximal trajectories yields $\Omega = \mathbb{D}_R \setminus (A \cup A')$.
- Counterexample (`radialLift_on_Ioo_R_counterexample`) showing why the critical-ray subintervals
  in `cikk_SD_formazott.tex:298-315` must stay within $(0, 1)$ rather than extending to $(0, R)$.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Maximal extended ODE trajectories and boundary escape -/

section MaximalODETrajectories

/-- **Section 2 (Maximal extended ODE solution to the boundary)**: for any open interval
$I \subseteq (0, \infty)$ and any initial condition $(r_0, z_0) \in I \times \Omega$, the radial
differential equation $\chi'(r) = f(\chi(r)) / r$, $\chi(r_0) = z_0$ admits a unique maximal
smooth solution $\chi : J \to \Omega$ on an open convex interval $J \subseteq I$ containing $r_0$;
furthermore, at every boundary point $r_{\mathrm{bd}} \in \partial J \cap I$, $\chi(r)$ escapes
every compact subset of $\Omega$ as $r \to r_{\mathrm{bd}}$ in $J$. -/
theorem exists_maximal_ode_trajectory_on (u : Circle) (A : Multiset ℂ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_pos : I ⊆ Ioi (0 : ℝ))
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) {z₀ : ℂ} (hz₀ : z₀ ∈ regularDomain u A) :
    ∃ (J : Set ℝ) (χ : ℝ → ℂ),
      J ⊆ I ∧ r₀ ∈ J ∧
      IsOpen J ∧ Convex ℝ J ∧ J ⊆ Ioi (0 : ℝ) ∧
      ContDiffOn ℝ ⊤ χ J ∧
      MapsTo χ J (regularDomain u A) ∧
      χ r₀ = z₀ ∧
      (∀ r ∈ J, deriv χ r = blaschkeRatio u A (χ r) / (r : ℂ)) ∧
      (∀ (J' : Set ℝ) (χ' : ℝ → ℂ),
        J' ⊆ I → r₀ ∈ J' → IsRadialODESolutionOn u A J' χ' → χ' r₀ = z₀ →
        J' ⊆ J ∧ EqOn χ' χ J') ∧
      (∀ r_bd ∈ frontier J ∩ I, ∀ C ⊆ regularDomain u A, IsCompact C →
        ∀ᶠ r in 𝓝[J] r_bd, χ r ∉ C) := by
  classical
  let _ := hI_conv
  let S : Set (Set ℝ) :=
    {J : Set ℝ | J ⊆ I ∧ r₀ ∈ J ∧ ∃ χ : ℝ → ℂ, IsRadialODESolutionOn u A J χ ∧ χ r₀ = z₀}
  let J_max : Set ℝ := ⋃ J ∈ S, J
  have hS_ball : ∃ δ > 0, Metric.ball r₀ δ ∈ S := by
    obtain ⟨δ, hδ_pos, hball_sub, χ, hχ_cd, hχ_mem, hχ_r₀, _, hχ_ode⟩ :=
      exists_local_ode_extension hI_open hI_pos hr₀ hz₀
    refine ⟨δ, hδ_pos, hball_sub, Metric.mem_ball_self hδ_pos, χ,
      ⟨Metric.isOpen_ball, convex_ball r₀ δ, hball_sub.trans hI_pos, hχ_mem,
        hχ_cd.differentiableOn (by simp), hχ_ode⟩, hχ_r₀⟩
  have hJ_max_sub : J_max ⊆ I := iUnion₂_subset fun _ hJ ↦ hJ.1
  have hr₀_max : r₀ ∈ J_max := by
    obtain ⟨δ, hδ_pos, hball_S⟩ := hS_ball
    exact mem_biUnion hball_S (Metric.mem_ball_self hδ_pos)
  have hJ_max_open : IsOpen J_max :=
    isOpen_biUnion fun _ hJ ↦ hJ.2.2.choose_spec.1.1
  have hJ_max_conv : Convex ℝ J_max := by
    intro x hx y hy a b ha hb hab
    rcases mem_iUnion₂.mp hx with ⟨J₁, hJ₁S, hx₁⟩
    rcases mem_iUnion₂.mp hy with ⟨J₂, hJ₂S, hy₂⟩
    have hJ₁_conv : Convex ℝ J₁ := hJ₁S.2.2.choose_spec.1.2.1
    have hJ₂_conv : Convex ℝ J₂ := hJ₂S.2.2.choose_spec.1.2.1
    have h_union : Convex ℝ (J₁ ∪ J₂) :=
      (hJ₁_conv.isPreconnected.union r₀ hJ₁S.2.1 hJ₂S.2.1 hJ₂_conv.isPreconnected).convex
    have hpt : a • x + b • y ∈ J₁ ∪ J₂ :=
      h_union (Or.inl hx₁) (Or.inr hy₂) ha hb hab
    rcases hpt with h1 | h2
    · exact mem_biUnion hJ₁S h1
    · exact mem_biUnion hJ₂S h2
  have hJ_max_pos : J_max ⊆ Ioi (0 : ℝ) := hJ_max_sub.trans hI_pos
  have hex_witness : ∀ r ∈ J_max, ∃ J, J ∈ S ∧ r ∈ J := fun r hr ↦ by
    rcases mem_iUnion₂.mp hr with ⟨J, hJS, hrJ⟩
    exact ⟨J, hJS, hrJ⟩
  let χ_max : ℝ → ℂ := fun r ↦
    if hr : r ∈ J_max then
      (hex_witness r hr).choose_spec.1.2.2.choose r
    else z₀
  have hχ_max_agree : ∀ {J : Set ℝ} (hJS : J ∈ S) {χ : ℝ → ℂ},
      IsRadialODESolutionOn u A J χ → χ r₀ = z₀ → EqOn χ_max χ J := by
    intro J hJS χ hχ_sol hχ_r₀ r hr
    have hr_max : r ∈ J_max := mem_biUnion hJS hr
    simp only [χ_max, hr_max, ↓reduceDIte]
    let J' := (hex_witness r hr_max).choose
    have hJ'S : J' ∈ S := (hex_witness r hr_max).choose_spec.1
    have hr' : r ∈ J' := (hex_witness r hr_max).choose_spec.2
    let χ' := hJ'S.2.2.choose
    have hχ'_sol : IsRadialODESolutionOn u A J' χ' := hJ'S.2.2.choose_spec.1
    have hχ'_r₀ : χ' r₀ = z₀ := hJ'S.2.2.choose_spec.2
    have hinter_open : IsOpen (J' ∩ J) := hχ'_sol.1.inter hχ_sol.1
    have hinter_conv : Convex ℝ (J' ∩ J) := hχ'_sol.2.1.inter hχ_sol.2.1
    have hinter_pos : J' ∩ J ⊆ Ioi (0 : ℝ) := inter_subset_left.trans hχ'_sol.2.2.1
    have hr₀_inter : r₀ ∈ J' ∩ J := ⟨hJ'S.2.1, hJS.2.1⟩
    have hχ'_deriv : ∀ s ∈ J' ∩ J, HasDerivAt χ' (deriv χ' s) s := fun s hs ↦
      (hχ'_sol.2.2.2.2.1.differentiableAt (hχ'_sol.1.mem_nhds hs.1)).hasDerivAt
    have hχ_deriv : ∀ s ∈ J' ∩ J, HasDerivAt χ (deriv χ s) s := fun s hs ↦
      (hχ_sol.2.2.2.2.1.differentiableAt (hχ_sol.1.mem_nhds hs.2)).hasDerivAt
    exact ode_trajectory_eqOn_of_isOpen_convex hinter_open hinter_conv hinter_pos hr₀_inter
      (hχ'_sol.2.2.2.1.mono_left inter_subset_left) (hχ_sol.2.2.2.1.mono_left inter_subset_right)
      hχ'_deriv hχ_deriv hχ'_r₀ hχ_r₀
      (fun s hs ↦ hχ'_sol.2.2.2.2.2 s hs.1) (fun s hs ↦ hχ_sol.2.2.2.2.2 s hs.2) ⟨hr', hr⟩
  have hχ_max_mem : MapsTo χ_max J_max (regularDomain u A) := by
    intro r hr
    obtain ⟨J, hJS, hrJ⟩ := hex_witness r hr
    let χ := hJS.2.2.choose
    have hχ_sol : IsRadialODESolutionOn u A J χ := hJS.2.2.choose_spec.1
    rw [hχ_max_agree hJS hχ_sol hJS.2.2.choose_spec.2 hrJ]
    exact hχ_sol.2.2.2.1 hrJ
  have hχ_max_r₀ : χ_max r₀ = z₀ := by
    obtain ⟨δ, hδ_pos, hball_S⟩ := hS_ball
    let χ := hball_S.2.2.choose
    rw [hχ_max_agree hball_S hball_S.2.2.choose_spec.1 hball_S.2.2.choose_spec.2
      (Metric.mem_ball_self hδ_pos)]
    exact hball_S.2.2.choose_spec.2
  have hχ_max_cd : ContDiffOn ℝ ⊤ χ_max J_max := by
    intro r hr
    obtain ⟨J, hJS, hrJ⟩ := hex_witness r hr
    let χ := hJS.2.2.choose
    have hχ_sol : IsRadialODESolutionOn u A J χ := hJS.2.2.choose_spec.1
    have hev : χ_max =ᶠ[𝓝 r] χ := Filter.eventuallyEq_of_mem (hχ_sol.1.mem_nhds hrJ)
      (hχ_max_agree hJS hχ_sol hJS.2.2.choose_spec.2)
    have hcd_χ := contDiffOn_of_isRadialODESolutionOn hχ_sol r hrJ
    exact ((hcd_χ.contDiffAt (hχ_sol.1.mem_nhds hrJ)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hχ_max_ode : ∀ r ∈ J_max, deriv χ_max r = blaschkeRatio u A (χ_max r) / (r : ℂ) := by
    intro r hr
    obtain ⟨J, hJS, hrJ⟩ := hex_witness r hr
    let χ := hJS.2.2.choose
    have hχ_sol : IsRadialODESolutionOn u A J χ := hJS.2.2.choose_spec.1
    have heq := hχ_max_agree hJS hχ_sol hJS.2.2.choose_spec.2
    have hev : χ_max =ᶠ[𝓝 r] χ := Filter.eventuallyEq_of_mem (hχ_sol.1.mem_nhds hrJ) heq
    rw [hev.deriv_eq, heq hrJ]
    exact hχ_sol.2.2.2.2.2 r hrJ
  have hmax : ∀ (J' : Set ℝ) (χ' : ℝ → ℂ),
      J' ⊆ I → r₀ ∈ J' → IsRadialODESolutionOn u A J' χ' → χ' r₀ = z₀ →
      J' ⊆ J_max ∧ EqOn χ' χ_max J' := by
    intro J' χ' hJ'I hr₀' hχ'_sol hχ'_r₀
    have hJ'S : J' ∈ S := ⟨hJ'I, hr₀', χ', hχ'_sol, hχ'_r₀⟩
    refine ⟨subset_biUnion_of_mem (u := id) hJ'S,
      fun r hr ↦ (hχ_max_agree hJ'S hχ'_sol hχ'_r₀ hr).symm⟩
  refine ⟨J_max, χ_max, hJ_max_sub, hr₀_max, hJ_max_open, hJ_max_conv, hJ_max_pos,
    hχ_max_cd, hχ_max_mem, hχ_max_r₀, hχ_max_ode, hmax, ?_⟩
  intro r_bd ⟨hr_bd_fr, hr_bd_I⟩ C hC_sub hC_comp
  by_contra h_not_ev
  have h_freq : ∃ᶠ r in 𝓝[J_max] r_bd, χ_max r ∈ C := by
    simpa only [not_not] using Filter.not_eventually.mp h_not_ev
  have hne_bot : (𝓝[J_max ∩ χ_max ⁻¹' C] r_bd).NeBot := by
    rw [nhdsWithin_inter']
    exact Filter.frequently_iff_neBot.mp h_freq
  obtain ⟨u₀_seq, hu₀_lim⟩ := Filter.exists_seq_tendsto (𝓝[J_max ∩ χ_max ⁻¹' C] r_bd)
  rw [tendsto_nhdsWithin_iff] at hu₀_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu₀_lim.2
  let u_seq : ℕ → ℝ := fun n ↦ u₀_seq (n + N₀)
  have hu_tendsto : Tendsto u_seq atTop (𝓝 r_bd) :=
    hu₀_lim.1.comp (tendsto_add_atTop_nat N₀)
  have hu_mem : ∀ n, u_seq n ∈ J_max ∩ χ_max ⁻¹' C := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  obtain ⟨z_star, hz_star_C, φ, hφ_mono, hχ_subseq⟩ :=
    hC_comp.tendsto_subseq (fun n ↦ (hu_mem n).2)
  have hz_star_reg : z_star ∈ regularDomain u A := hC_sub hz_star_C
  have hB_max : ∀ r ∈ J_max,
      blaschkeProd u A (χ_max r) = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by
    intro r hr
    have hχ_hasDeriv : ∀ s ∈ J_max, HasDerivAt χ_max (deriv χ_max s) s := fun s hs ↦
      ((hχ_max_cd s hs).contDiffAt (hJ_max_open.mem_nhds hs)).differentiableAt (by simp)
        |>.hasDerivAt
    have hdiv := blaschkeProd_div_eq_const_of_ode hJ_max_open hJ_max_conv hJ_max_pos hr₀_max
      hχ_max_mem hχ_hasDeriv hχ_max_ode r hr
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ_max_pos hr).ne'
    rw [hχ_max_r₀] at hdiv
    calc blaschkeProd u A (χ_max r)
        = (blaschkeProd u A (χ_max r) / (r : ℂ)) * (r : ℂ) := (div_mul_cancel₀ _ hr_ne).symm
      _ = (blaschkeProd u A z₀ / (r₀ : ℂ)) * (r : ℂ) := by rw [hdiv]
      _ = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by ring
  have hw_star_eq :
      blaschkeProd u A z_star = ((r_bd : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by
    have hB_cont : ContinuousAt (blaschkeProd u A) z_star :=
      (analyticOnNhd_blaschkeProd_poleFreeDisc u A z_star
        (mem_regularDomain_iff.mp hz_star_reg).1).continuousAt
    have hlim1 : Tendsto (fun n ↦ blaschkeProd u A (χ_max (u_seq (φ n)))) atTop
        (𝓝 (blaschkeProd u A z_star)) :=
      hB_cont.tendsto.comp hχ_subseq
    have hu_φ_lim : Tendsto (fun n ↦ u_seq (φ n)) atTop (𝓝 r_bd) :=
      hu_tendsto.comp hφ_mono.tendsto_atTop
    have hlim2 : Tendsto (fun n ↦ ((u_seq (φ n) : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀) atTop
        (𝓝 (((r_bd : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀)) :=
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hu_φ_lim).div_const
        (r₀ : ℂ)).mul_const (blaschkeProd u A z₀))
    have heq_seq : (fun n ↦ blaschkeProd u A (χ_max (u_seq (φ n)))) =
        fun n ↦ ((u_seq (φ n) : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by
      ext n
      exact hB_max _ (hu_mem (φ n)).1
    rw [heq_seq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨δ, hδ_pos, hball_sub, ψ, hψ_cd, hψ_mem, hψ_r_bd, hψ_B, hψ_ode⟩ :=
    exists_local_ode_extension hI_open hI_pos hr_bd_I hz_star_reg
  have hderiv_star : deriv (blaschkeProd u A) z_star ≠ 0 :=
    deriv_blaschkeProd_ne_zero_of_mem_regularDomain hz_star_reg
  have hana_star : AnalyticAt ℂ (blaschkeProd u A) z_star :=
    analyticOnNhd_blaschkeProd_poleFreeDisc u A z_star
      (mem_regularDomain_iff.mp hz_star_reg).1
  let e_star : OpenPartialHomeomorph ℂ ℂ :=
    (hana_star.hasStrictDerivAt.hasStrictFDerivAt_equiv hderiv_star).toOpenPartialHomeomorph
      (blaschkeProd u A)
  have he_star_coe : (e_star : ℂ → ℂ) = blaschkeProd u A :=
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have hz_star_src : z_star ∈ e_star.source :=
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hψ_cont_at : ContinuousAt ψ r_bd :=
    ((hψ_cd r_bd (Metric.mem_ball_self hδ_pos)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).continuousAt
  have hu_φ_lim : Tendsto (fun n ↦ u_seq (φ n)) atTop (𝓝 r_bd) :=
    hu_tendsto.comp hφ_mono.tendsto_atTop
  have h_ev_ball : ∀ᶠ n in atTop, u_seq (φ n) ∈ Metric.ball r_bd δ :=
    hu_φ_lim.eventually (Metric.ball_mem_nhds r_bd hδ_pos)
  have h_ev_src : ∀ᶠ n in atTop, χ_max (u_seq (φ n)) ∈ e_star.source :=
    hχ_subseq.eventually (e_star.open_source.mem_nhds hz_star_src)
  have h_ev_ψ_src : ∀ᶠ n in atTop, ψ (u_seq (φ n)) ∈ e_star.source := by
    refine (hψ_cont_at.tendsto.comp hu_φ_lim).eventually ?_
    simpa [hψ_r_bd] using e_star.open_source.mem_nhds hz_star_src
  obtain ⟨N, ⟨hN_ball, hN_src⟩, hN_ψ_src⟩ := ((h_ev_ball.and h_ev_src).and h_ev_ψ_src).exists
  let r_int := u_seq (φ N)
  have hr_int_J : r_int ∈ J_max := (hu_mem (φ N)).1
  have hr_int_ball : r_int ∈ Metric.ball r_bd δ := hN_ball
  have hψ_B' : ∀ r ∈ Metric.ball r_bd δ,
      blaschkeProd u A (ψ r) = ((r : ℂ) / (r₀ : ℂ)) * blaschkeProd u A z₀ := by
    intro r hr
    rw [hψ_B r hr, hw_star_eq]
    have hr_bd_ne : (r_bd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hI_pos hr_bd_I).ne'
    field_simp [hr_bd_ne]
  have h_int_eq : χ_max r_int = ψ r_int := by
    have hB_eq : e_star (χ_max r_int) = e_star (ψ r_int) := by
      rw [he_star_coe, hB_max r_int hr_int_J, hψ_B' r_int hr_int_ball]
    calc χ_max r_int = e_star.symm (e_star (χ_max r_int)) := (e_star.left_inv hN_src).symm
      _ = e_star.symm (e_star (ψ r_int)) := congrArg e_star.symm hB_eq
      _ = ψ r_int := e_star.left_inv hN_ψ_src
  have h_agree_inter : EqOn χ_max ψ (J_max ∩ Metric.ball r_bd δ) := by
    have hinter_open : IsOpen (J_max ∩ Metric.ball r_bd δ) := hJ_max_open.inter Metric.isOpen_ball
    have hinter_conv : Convex ℝ (J_max ∩ Metric.ball r_bd δ) :=
      hJ_max_conv.inter (convex_ball r_bd δ)
    have hinter_pos : J_max ∩ Metric.ball r_bd δ ⊆ Ioi (0 : ℝ) :=
      inter_subset_left.trans hJ_max_pos
    have hχ_deriv : ∀ r ∈ J_max ∩ Metric.ball r_bd δ, HasDerivAt χ_max (deriv χ_max r) r :=
      fun r hr ↦ ((hχ_max_cd r hr.1).contDiffAt (hJ_max_open.mem_nhds hr.1)).differentiableAt
        (by simp) |>.hasDerivAt
    have hψ_deriv : ∀ r ∈ J_max ∩ Metric.ball r_bd δ, HasDerivAt ψ (deriv ψ r) r :=
      fun r hr ↦ ((hψ_cd r hr.2).contDiffAt (Metric.isOpen_ball.mem_nhds hr.2)).differentiableAt
        (by simp) |>.hasDerivAt
    exact ode_trajectory_eqOn_of_isOpen_convex hinter_open hinter_conv hinter_pos
      ⟨hr_int_J, hr_int_ball⟩
      (hχ_max_mem.mono_left inter_subset_left) (hψ_mem.mono_left inter_subset_right)
      hχ_deriv hψ_deriv rfl h_int_eq.symm
      (fun r hr ↦ hχ_max_ode r hr.1) (fun r hr ↦ hψ_ode r hr.2)
  let J_ext : Set ℝ := J_max ∪ Metric.ball r_bd δ
  let χ_ext : ℝ → ℂ := fun r ↦ if r ∈ J_max then χ_max r else ψ r
  have hJ_ext_open : IsOpen J_ext := hJ_max_open.union Metric.isOpen_ball
  have hJ_ext_conv : Convex ℝ J_ext :=
    (hJ_max_conv.isPreconnected.union r_int hr_int_J hr_int_ball
      (convex_ball r_bd δ).isPreconnected).convex
  have hJ_ext_sub : J_ext ⊆ I := union_subset hJ_max_sub hball_sub
  have hJ_ext_pos : J_ext ⊆ Ioi (0 : ℝ) := hJ_ext_sub.trans hI_pos
  have hχ_ext_agree_J : EqOn χ_ext χ_max J_max := fun r hr ↦ by simp [χ_ext, hr]
  have hχ_ext_agree_ball : EqOn χ_ext ψ (Metric.ball r_bd δ) := by
    intro r hr
    by_cases hrJ : r ∈ J_max
    · simp only [χ_ext, hrJ, ↓reduceIte]
      exact h_agree_inter ⟨hrJ, hr⟩
    · simp [χ_ext, hrJ]
  have hχ_ext_mem : MapsTo χ_ext J_ext (regularDomain u A) := by
    rintro r (hr | hr)
    · rw [hχ_ext_agree_J hr]; exact hχ_max_mem hr
    · rw [hχ_ext_agree_ball hr]; exact hψ_mem hr
  have hχ_ext_diff : DifferentiableOn ℝ χ_ext J_ext := by
    rintro r (hr | hr)
    · have hev : χ_ext =ᶠ[𝓝 r] χ_max :=
        Filter.eventuallyEq_of_mem (hJ_max_open.mem_nhds hr) hχ_ext_agree_J
      exact ((hχ_max_cd r hr).contDiffAt (hJ_max_open.mem_nhds hr) |>.differentiableAt
        (by simp) |>.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : χ_ext =ᶠ[𝓝 r] ψ :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hr) hχ_ext_agree_ball
      exact ((hψ_cd r hr).contDiffAt (Metric.isOpen_ball.mem_nhds hr) |>.differentiableAt
        (by simp) |>.congr_of_eventuallyEq hev).differentiableWithinAt
  have hχ_ext_ode : ∀ r ∈ J_ext, deriv χ_ext r = blaschkeRatio u A (χ_ext r) / (r : ℂ) := by
    rintro r (hr | hr)
    · have hev : χ_ext =ᶠ[𝓝 r] χ_max :=
        Filter.eventuallyEq_of_mem (hJ_max_open.mem_nhds hr) hχ_ext_agree_J
      rw [hev.deriv_eq, hχ_ext_agree_J hr]
      exact hχ_max_ode r hr
    · have hev : χ_ext =ᶠ[𝓝 r] ψ :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hr) hχ_ext_agree_ball
      rw [hev.deriv_eq, hχ_ext_agree_ball hr]
      exact hψ_ode r hr
  have hχ_ext_sol : IsRadialODESolutionOn u A J_ext χ_ext :=
    ⟨hJ_ext_open, hJ_ext_conv, hJ_ext_pos, hχ_ext_mem, hχ_ext_diff, hχ_ext_ode⟩
  have hJ_ext_le : J_ext ⊆ J_max :=
    (hmax J_ext χ_ext hJ_ext_sub (Or.inl hr₀_max) hχ_ext_sol
      ((hχ_ext_agree_J hr₀_max).trans hχ_max_r₀)).1
  have hr_bd_J : r_bd ∈ J_max := hJ_ext_le (Or.inr (Metric.mem_ball_self hδ_pos))
  exact hr_bd_fr.2 (hJ_max_open.interior_eq.symm ▸ hr_bd_J)

end MaximalODETrajectories

/-! ### Canonical trajectories on $(0, \infty)$, dichotomy, and $\bigcup = \Omega$ -/

section TrajectoryDichotomyAndUnion

private lemma maximal_ode_solution_dichotomy_aux {u : Circle} {A : Multiset ℂ}
    {r₁ : ℝ} {z₁ : ℂ} {J₁ J₂ : Set ℝ} {χ₁ χ₂ : ℝ → ℂ}
    (hJ₁_open : IsOpen J₁) (hJ₁_conv : Convex ℝ J₁) (hJ₁_pos : J₁ ⊆ Ioi (0 : ℝ))
    (hr₁_mem : r₁ ∈ J₁) (hχ₁_mem : MapsTo χ₁ J₁ (regularDomain u A))
    (hχ₁_diff : DifferentiableOn ℝ χ₁ J₁) (hχ₁_r₁ : χ₁ r₁ = z₁)
    (hχ₁_ode : ∀ r ∈ J₁, deriv χ₁ r = blaschkeRatio u A (χ₁ r) / (r : ℂ))
    (hmax₁ : ∀ (J' : Set ℝ) (χ' : ℝ → ℂ),
      J' ⊆ Ioi (0 : ℝ) → r₁ ∈ J' → IsRadialODESolutionOn u A J' χ' → χ' r₁ = z₁ →
      J' ⊆ J₁ ∧ EqOn χ' χ₁ J')
    (hJ₂_open : IsOpen J₂) (hJ₂_conv : Convex ℝ J₂) (hJ₂_pos : J₂ ⊆ Ioi (0 : ℝ))
    (hχ₂_mem : MapsTo χ₂ J₂ (regularDomain u A))
    (hχ₂_diff : DifferentiableOn ℝ χ₂ J₂)
    (hχ₂_ode : ∀ r ∈ J₂, deriv χ₂ r = blaschkeRatio u A (χ₂ r) / (r : ℂ))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J₁) (hs₂ : s₂ ∈ J₂) (heq : χ₁ s₁ = χ₂ s₂) :
    J₂ ⊆ (fun r ↦ (s₁ / s₂) * r) ⁻¹' J₁ ∧
      ∀ r ∈ J₂, χ₂ r = χ₁ ((s₁ / s₂) * r) := by
  classical
  have hs₁_pos : 0 < s₁ := hJ₁_pos hs₁
  have hs₂_pos : 0 < s₂ := hJ₂_pos hs₂
  let c : ℝ := s₂ / s₁
  have hc_pos : 0 < c := div_pos hs₂_pos hs₁_pos
  let J₂' : Set ℝ := (fun r ↦ c * r) ⁻¹' J₂
  let χ₂' : ℝ → ℂ := fun r ↦ χ₂ (c * r)
  have hJ₂'_sub : J₂' ⊆ Ioi (0 : ℝ) := by
    intro r hr
    have hcr : 0 < c * r := hJ₂_pos hr
    exact pos_of_mul_pos_right hcr hc_pos.le
  have hJ₂'_open : IsOpen J₂' := hJ₂_open.preimage (continuous_const.mul continuous_id)
  have hJ₂'_conv : Convex ℝ J₂' := by
    intro x hx y hy a b ha hb hab
    change c * (a • x + b • y) ∈ J₂
    have hlin : c * (a • x + b • y) = a • (c * x) + b • (c * y) := by
      simp only [smul_eq_mul]; ring
    rw [hlin]
    exact hJ₂_conv hx hy ha hb hab
  have hs₁_J₂' : s₁ ∈ J₂' := by
    change c * s₁ ∈ J₂
    have hcs₁ : c * s₁ = s₂ := by simp [c, hs₁_pos.ne']
    rwa [hcs₁]
  have hχ₂'_mem : MapsTo χ₂' J₂' (regularDomain u A) := fun _ hr ↦ hχ₂_mem hr
  have hχ₂'_diff : DifferentiableOn ℝ χ₂' J₂' :=
    hχ₂_diff.comp (differentiable_const c |>.mul differentiable_id).differentiableOn
      fun _ hr ↦ hr
  have hχ₂'_ode : ∀ r ∈ J₂', deriv χ₂' r = blaschkeRatio u A (χ₂' r) / (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < r := hJ₂'_sub hr
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c r := by
      simpa using (hasDerivAt_id r).const_mul c
    have hχ₂_at : HasDerivAt χ₂ (deriv χ₂ (c * r)) (c * r) :=
      (hχ₂_diff.differentiableAt (hJ₂_open.mem_nhds hr)).hasDerivAt
    have hcomp : HasDerivAt χ₂' (c • deriv χ₂ (c * r)) r :=
      hχ₂_at.scomp r hlin
    rw [hcomp.deriv, real_smul]
    dsimp only [χ₂']
    rw [hχ₂_ode (c * r) hr]
    push_cast
    field_simp [hr_ne, hc_ne]
  have hχ₂'_sol : IsRadialODESolutionOn u A J₂' χ₂' :=
    ⟨hJ₂'_open, hJ₂'_conv, hJ₂'_sub, hχ₂'_mem, hχ₂'_diff, hχ₂'_ode⟩
  have h_agree_inter : EqOn χ₂' χ₁ (J₁ ∩ J₂') := by
    have hinter_open : IsOpen (J₁ ∩ J₂') := hJ₁_open.inter hJ₂'_open
    have hinter_conv : Convex ℝ (J₁ ∩ J₂') := hJ₁_conv.inter hJ₂'_conv
    have hinter_pos : J₁ ∩ J₂' ⊆ Ioi (0 : ℝ) := inter_subset_left.trans hJ₁_pos
    have h1_deriv : ∀ r ∈ J₁ ∩ J₂', HasDerivAt χ₁ (deriv χ₁ r) r := fun r hr ↦
      (hχ₁_diff.differentiableAt (hJ₁_open.mem_nhds hr.1)).hasDerivAt
    have h2_deriv : ∀ r ∈ J₁ ∩ J₂', HasDerivAt χ₂' (deriv χ₂' r) r := fun r hr ↦
      (hχ₂'_diff.differentiableAt (hJ₂'_open.mem_nhds hr.2)).hasDerivAt
    have hχ₂'_s₁ : χ₂' s₁ = χ₁ s₁ := by
      dsimp only [χ₂', c]
      rw [div_mul_cancel₀ _ hs₁_pos.ne', heq]
    exact ode_trajectory_eqOn_of_isOpen_convex hinter_open hinter_conv hinter_pos
      ⟨hs₁, hs₁_J₂'⟩ (hχ₁_mem.mono_left inter_subset_left)
      (hχ₂'_mem.mono_left inter_subset_right) h1_deriv h2_deriv rfl hχ₂'_s₁
      (fun r hr ↦ hχ₁_ode r hr.1) (fun r hr ↦ hχ₂'_ode r hr.2) |>.symm
  let J_ext : Set ℝ := J₁ ∪ J₂'
  let χ_ext : ℝ → ℂ := fun r ↦ if r ∈ J₁ then χ₁ r else χ₂' r
  have hJ_ext_open : IsOpen J_ext := hJ₁_open.union hJ₂'_open
  have hJ_ext_conv : Convex ℝ J_ext :=
    (hJ₁_conv.isPreconnected.union s₁ hs₁ hs₁_J₂' hJ₂'_conv.isPreconnected).convex
  have hJ_ext_pos : J_ext ⊆ Ioi (0 : ℝ) := union_subset hJ₁_pos hJ₂'_sub
  have hχ_ext_agree_1 : EqOn χ_ext χ₁ J₁ := fun r hr ↦ by simp [χ_ext, hr]
  have hχ_ext_agree_2 : EqOn χ_ext χ₂' J₂' := by
    intro r hr
    by_cases hr₁J : r ∈ J₁
    · simp only [χ_ext, hr₁J, ↓reduceIte]
      exact (h_agree_inter ⟨hr₁J, hr⟩).symm
    · simp [χ_ext, hr₁J]
  have hχ_ext_mem : MapsTo χ_ext J_ext (regularDomain u A) := by
    rintro r (hr | hr)
    · rw [hχ_ext_agree_1 hr]; exact hχ₁_mem hr
    · rw [hχ_ext_agree_2 hr]; exact hχ₂'_mem hr
  have hχ_ext_diff : DifferentiableOn ℝ χ_ext J_ext := by
    rintro r (hr | hr)
    · have hev : χ_ext =ᶠ[𝓝 r] χ₁ :=
        Filter.eventuallyEq_of_mem (hJ₁_open.mem_nhds hr) hχ_ext_agree_1
      exact ((hχ₁_diff.differentiableAt (hJ₁_open.mem_nhds hr)).congr_of_eventuallyEq
        hev).differentiableWithinAt
    · have hev : χ_ext =ᶠ[𝓝 r] χ₂' :=
        Filter.eventuallyEq_of_mem (hJ₂'_open.mem_nhds hr) hχ_ext_agree_2
      exact ((hχ₂'_diff.differentiableAt (hJ₂'_open.mem_nhds hr)).congr_of_eventuallyEq
        hev).differentiableWithinAt
  have hχ_ext_ode : ∀ r ∈ J_ext, deriv χ_ext r = blaschkeRatio u A (χ_ext r) / (r : ℂ) := by
    rintro r (hr | hr)
    · have hev : χ_ext =ᶠ[𝓝 r] χ₁ :=
        Filter.eventuallyEq_of_mem (hJ₁_open.mem_nhds hr) hχ_ext_agree_1
      rw [hev.deriv_eq, hχ_ext_agree_1 hr]
      exact hχ₁_ode r hr
    · have hev : χ_ext =ᶠ[𝓝 r] χ₂' :=
        Filter.eventuallyEq_of_mem (hJ₂'_open.mem_nhds hr) hχ_ext_agree_2
      rw [hev.deriv_eq, hχ_ext_agree_2 hr]
      exact hχ₂'_ode r hr
  have h_le := (hmax₁ J_ext χ_ext hJ_ext_pos (Or.inl hr₁_mem)
    ⟨hJ_ext_open, hJ_ext_conv, hJ_ext_pos, hχ_ext_mem, hχ_ext_diff, hχ_ext_ode⟩
    ((hχ_ext_agree_1 hr₁_mem).trans hχ₁_r₁)).1
  have hJ₂'_sub_J₁ : J₂' ⊆ J₁ := subset_union_right.trans h_le
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr' : (s₁ / s₂) * r ∈ J₂' := by
      change (s₂ / s₁) * ((s₁ / s₂) * r) ∈ J₂
      have hmul : (s₂ / s₁) * ((s₁ / s₂) * r) = r := by
        field_simp [hs₁_pos.ne', hs₂_pos.ne']
      rwa [hmul]
    exact hJ₂'_sub_J₁ hr'
  · have hr' : (s₁ / s₂) * r ∈ J₂' := by
      change (s₂ / s₁) * ((s₁ / s₂) * r) ∈ J₂
      have hmul : (s₂ / s₁) * ((s₁ / s₂) * r) = r := by
        field_simp [hs₁_pos.ne', hs₂_pos.ne']
      rwa [hmul]
    have h_eq' := h_agree_inter ⟨hJ₂'_sub_J₁ hr', hr'⟩
    dsimp only [χ₂', c] at h_eq'
    have hmul : (s₂ / s₁) * ((s₁ / s₂) * r) = r := by
      field_simp [hs₁_pos.ne', hs₂_pos.ne']
    rwa [hmul] at h_eq'

/-- **Section 2 (Trajectory dichotomy for maximal ODE solutions on $(0, \infty)$)**: any two
maximal radial ODE trajectories in $\Omega$ are either disjoint or identical as subsets of
$\Omega$. -/
theorem maximal_ode_trajectory_range_disjoint_or_eq {u : Circle} {A : Multiset ℂ}
    {r₁ r₂ : ℝ} {z₁ z₂ : ℂ}
    {J₁ J₂ : Set ℝ} {χ₁ χ₂ : ℝ → ℂ}
    (hJ₁_open : IsOpen J₁) (hJ₁_conv : Convex ℝ J₁) (hJ₁_pos : J₁ ⊆ Ioi (0 : ℝ))
    (hr₁_mem : r₁ ∈ J₁) (hχ₁_mem : MapsTo χ₁ J₁ (regularDomain u A))
    (hχ₁_diff : DifferentiableOn ℝ χ₁ J₁) (hχ₁_r₁ : χ₁ r₁ = z₁)
    (hχ₁_ode : ∀ r ∈ J₁, deriv χ₁ r = blaschkeRatio u A (χ₁ r) / (r : ℂ))
    (hmax₁ : ∀ (J' : Set ℝ) (χ' : ℝ → ℂ),
      J' ⊆ Ioi (0 : ℝ) → r₁ ∈ J' → IsRadialODESolutionOn u A J' χ' → χ' r₁ = z₁ →
      J' ⊆ J₁ ∧ EqOn χ' χ₁ J')
    (hJ₂_open : IsOpen J₂) (hJ₂_conv : Convex ℝ J₂) (hJ₂_pos : J₂ ⊆ Ioi (0 : ℝ))
    (hr₂_mem : r₂ ∈ J₂) (hχ₂_mem : MapsTo χ₂ J₂ (regularDomain u A))
    (hχ₂_diff : DifferentiableOn ℝ χ₂ J₂) (hχ₂_r₂ : χ₂ r₂ = z₂)
    (hχ₂_ode : ∀ r ∈ J₂, deriv χ₂ r = blaschkeRatio u A (χ₂ r) / (r : ℂ))
    (hmax₂ : ∀ (J' : Set ℝ) (χ' : ℝ → ℂ),
      J' ⊆ Ioi (0 : ℝ) → r₂ ∈ J' → IsRadialODESolutionOn u A J' χ' → χ' r₂ = z₂ →
      J' ⊆ J₂ ∧ EqOn χ' χ₂ J') :
    Disjoint (χ₁ '' J₁) (χ₂ '' J₂) ∨ χ₁ '' J₁ = χ₂ '' J₂ := by
  by_cases hdisj : Disjoint (χ₁ '' J₁) (χ₂ '' J₂)
  · exact Or.inl hdisj
  · right
    rw [Set.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨z_int, ⟨s₁, hs₁, hχ₁s₁⟩, ⟨s₂, hs₂, hχ₂s₂⟩⟩
    have h12 := maximal_ode_solution_dichotomy_aux hJ₂_open hJ₂_conv hJ₂_pos hr₂_mem
      hχ₂_mem hχ₂_diff hχ₂_r₂ hχ₂_ode hmax₂ hJ₁_open hJ₁_conv hJ₁_pos hχ₁_mem hχ₁_diff
      hχ₁_ode hs₂ hs₁ (hχ₂s₂.trans hχ₁s₁.symm)
    have h21 := maximal_ode_solution_dichotomy_aux hJ₁_open hJ₁_conv hJ₁_pos hr₁_mem
      hχ₁_mem hχ₁_diff hχ₁_r₁ hχ₁_ode hmax₁ hJ₂_open hJ₂_conv hJ₂_pos hχ₂_mem hχ₂_diff
      hχ₂_ode hs₁ hs₂ (hχ₁s₁.trans hχ₂s₂.symm)
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(s₂ / s₁) * r, h12.1 hr, (h12.2 r hr).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(s₁ / s₂) * r, h21.1 hr, (h21.2 r hr).symm⟩

/-- The canonical maximal radial ODE trajectory through $z_0 \in \Omega$ (normalized by
$r_0 = \lVert \mathrm{B}(z_0) \rVert > 0$ on $(0, \infty)$), returning $\emptyset$ when
$z_0 \notin \Omega$. -/
@[nolint defsWithUnderscore]
noncomputable def maximalODETrajectoryRange (u : Circle) (A : Multiset ℂ) (z₀ : ℂ) : Set ℂ :=
  ⋃ (hz₀ : z₀ ∈ regularDomain u A),
    let r₀ : ℝ := ‖blaschkeProd u A z₀‖
    let hr₀_pos : 0 < r₀ := norm_pos_iff.mpr (blaschkeProd_ne_zero_of_mem_regularDomain hz₀)
    let h := exists_maximal_ode_trajectory_on u A isOpen_Ioi (convex_Ioi 0) subset_rfl hr₀_pos hz₀
    h.choose_spec.choose '' h.choose

/-- Every point $z_0 \in \Omega$ lies on its own canonical maximal ODE trajectory. -/
theorem mem_maximalODETrajectoryRange_self {u : Circle} {A : Multiset ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ regularDomain u A) :
    z₀ ∈ maximalODETrajectoryRange u A z₀ := by
  classical
  simp only [maximalODETrajectoryRange, hz₀, iUnion_true]
  let r₀ : ℝ := ‖blaschkeProd u A z₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr (blaschkeProd_ne_zero_of_mem_regularDomain hz₀)
  let h := exists_maximal_ode_trajectory_on u A isOpen_Ioi (convex_Ioi 0) subset_rfl hr₀_pos hz₀
  refine ⟨r₀, h.choose_spec.choose_spec.2.1, ?_⟩
  exact h.choose_spec.choose_spec.2.2.2.2.2.2.2.1

/-- Every canonical maximal ODE trajectory lies inside $\Omega$. -/
theorem maximalODETrajectoryRange_subset_regularDomain (u : Circle) (A : Multiset ℂ) (z₀ : ℂ) :
    maximalODETrajectoryRange u A z₀ ⊆ regularDomain u A := by
  classical
  by_cases hz₀ : z₀ ∈ regularDomain u A
  · simp only [maximalODETrajectoryRange, hz₀, iUnion_true]
    let r₀ : ℝ := ‖blaschkeProd u A z₀‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr (blaschkeProd_ne_zero_of_mem_regularDomain hz₀)
    let h := exists_maximal_ode_trajectory_on u A isOpen_Ioi (convex_Ioi 0) subset_rfl hr₀_pos hz₀
    rintro z ⟨r, hr, rfl⟩
    exact h.choose_spec.choose_spec.2.2.2.2.2.2.1 hr
  · simp [maximalODETrajectoryRange, hz₀]

/-- **Section 2 (Trajectory dichotomy)**: any two canonical maximal radial ODE trajectories in
$\Omega$ are either disjoint or identical. -/
theorem maximal_ode_trajectory_disjoint_or_eq (u : Circle) (A : Multiset ℂ) (z₁ z₂ : ℂ) :
    Disjoint (maximalODETrajectoryRange u A z₁) (maximalODETrajectoryRange u A z₂) ∨
      maximalODETrajectoryRange u A z₁ = maximalODETrajectoryRange u A z₂ := by
  classical
  by_cases hz₁ : z₁ ∈ regularDomain u A
  · by_cases hz₂ : z₂ ∈ regularDomain u A
    · simp only [maximalODETrajectoryRange, hz₁, hz₂, iUnion_true]
      let r₁ : ℝ := ‖blaschkeProd u A z₁‖
      let r₂ : ℝ := ‖blaschkeProd u A z₂‖
      have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr (blaschkeProd_ne_zero_of_mem_regularDomain hz₁)
      have hr₂_pos : 0 < r₂ := norm_pos_iff.mpr (blaschkeProd_ne_zero_of_mem_regularDomain hz₂)
      let h₁ :=
        exists_maximal_ode_trajectory_on u A isOpen_Ioi (convex_Ioi 0) subset_rfl hr₁_pos hz₁
      let h₂ :=
        exists_maximal_ode_trajectory_on u A isOpen_Ioi (convex_Ioi 0) subset_rfl hr₂_pos hz₂
      have hs₁ := h₁.choose_spec.choose_spec
      have hs₂ := h₂.choose_spec.choose_spec
      exact maximal_ode_trajectory_range_disjoint_or_eq
        hs₁.2.2.1 hs₁.2.2.2.1 hs₁.2.2.2.2.1 hs₁.2.1 hs₁.2.2.2.2.2.2.1
        (hs₁.2.2.2.2.2.1.differentiableOn (by simp)) hs₁.2.2.2.2.2.2.2.1
        hs₁.2.2.2.2.2.2.2.2.1 hs₁.2.2.2.2.2.2.2.2.2.1
        hs₂.2.2.1 hs₂.2.2.2.1 hs₂.2.2.2.2.1 hs₂.2.1 hs₂.2.2.2.2.2.2.1
        (hs₂.2.2.2.2.2.1.differentiableOn (by simp)) hs₂.2.2.2.2.2.2.2.1
        hs₂.2.2.2.2.2.2.2.2.1 hs₂.2.2.2.2.2.2.2.2.2.1
    · left; simp [maximalODETrajectoryRange, hz₂]
  · left; simp [maximalODETrajectoryRange, hz₁]

/-- **Section 2 (Full regular-domain coverage)**: taking the union of all maximal ODE
trajectories in $\Omega$ yields $\Omega = \mathbb{D}_R \setminus (A \cup A')$. -/
theorem iUnion_maximal_ode_trajectory_eq_regularDomain (u : Circle) (A : Multiset ℂ) :
    (⋃ z₀ ∈ regularDomain u A, maximalODETrajectoryRange u A z₀) = regularDomain u A := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z₀, _, hz⟩
    exact maximalODETrajectoryRange_subset_regularDomain u A z₀ hz
  · intro hz
    exact ⟨z, hz, mem_maximalODETrajectoryRange_self hz⟩

end TrajectoryDichotomyAndUnion

/-! ### Counterexample to $(0, R)$ critical-ray lifting (`cikk_SD_formazott.tex:298-315`) -/

section CriticalRayRCounterexample

/-- Counterexample showing why `IsNoncriticalRadialIoo` and `exists_smooth_radialLift_on_Ioo`
restrict $\widehat{J} = (a, b)$ to $(0, 1)$ rather than the pole radius $(0, R)$ printed in
`cikk_SD_formazott.tex:298-315`: for $u = 1$ and $A = \{1/2\}$ (so $R = 2$ and $K = \emptyset$),
at angle $t = \pi$ and radius $r = 5/4 \in (0, R)$, the unique solution of
$\mathrm{B}(z) = r e^{i\pi}$ is $z = -2$, which lies outside $\mathbb{D}_R$ (and hence outside
$\Omega$). Moreover, at $r = R = 2$ there is no $z \in \mathbb{C}$ with
$\mathrm{B}(z) = 2e^{i\pi}$. -/
theorem radialLift_on_Ioo_R_counterexample :
    let A : Multiset ℂ := {(1 / 2 : ℂ)}
    Complex.IsUnitDiscBlaschkeZeros A ∧
      A ≠ 0 ∧
      criticalValues 1 A = ∅ ∧
      (∀ z : ℂ, (∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) →
        (blaschkeProd 1 A z =
          ((5 / 4 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) ↔ z = (-2 : ℂ))) ∧
      (-2 : ℂ) ∉ poleFreeDisc A ∧
      (-2 : ℂ) ∉ regularDomain 1 A ∧
      ∀ z : ℂ, (∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) → blaschkeProd 1 A z ≠
        ((2 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
  intro A
  have hA : Complex.IsUnitDiscBlaschkeZeros A := by
    intro a ha
    have ha' : a = (1 / 2 : ℂ) := by simpa [A] using ha
    subst ha'
    norm_num
  have hne : A ≠ 0 := by simp [A]
  have hcrit_empty : criticalValues 1 A = ∅ := by
    rw [criticalValues_def, image_eq_empty]
    ext b
    simp only [mem_criticalPoints_iff, mem_empty_iff_false, iff_false, not_and]
    intro hden
    have hb_den : starRingEnd ℂ (1 / 2 : ℂ) * b ≠ 1 := hden (1 / 2) (by simp [A])
    have hB_eq : blaschkeProd 1 A = blaschkeFn (1 / 2) := by
      ext z
      rw [blaschkeProd_def]
      simp [A]
    rw [hB_eq, (hasDerivAt_blaschkeFn (1 / 2) b hb_den).deriv]
    have hnum : (1 - starRingEnd ℂ (1 / 2 : ℂ) * (1 / 2 : ℂ)) ≠ 0 := by
      simp only [map_div₀, map_one, map_ofNat]
      norm_num
    have hden' : (1 - starRingEnd ℂ (1 / 2 : ℂ) * b) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hb_den))
    exact div_ne_zero hnum hden'
  have hB_val : ∀ z : ℂ, blaschkeProd 1 A z = (z - 1 / 2) / (1 - (1 / 2 : ℂ) * z) := by
    intro z
    rw [blaschkeProd_def]
    simp [A, Complex.blaschkeFactor_def, map_ofNat]
  refine ⟨hA, hne, hcrit_empty, ?_, ?_, ?_, ?_⟩
  · intro z hz_pole
    have hden_ne : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
      have hp : starRingEnd ℂ (1 / 2 : ℂ) * z ≠ 1 := hz_pole (1 / 2) (by simp [A])
      have hp' : (1 / 2 : ℂ) * z ≠ 1 := by simpa [map_ofNat] using hp
      exact sub_ne_zero.mpr hp'.symm
    rw [hB_val z, Complex.exp_pi_mul_I]
    push_cast
    constructor
    · intro hz
      rw [div_eq_iff hden_ne] at hz
      linear_combination (8 / 3 : ℂ) * hz
    · intro hz
      subst hz
      norm_num
  · intro hmem
    have hlt := hmem (1 / 2 : ℂ) (by simp [A])
    norm_num at hlt
  · intro hmem
    have hlt := (mem_regularDomain_iff.mp hmem).1 (1 / 2 : ℂ) (by simp [A])
    norm_num at hlt
  · intro z hz_pole hz
    have hden_ne : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
      have hp : starRingEnd ℂ (1 / 2 : ℂ) * z ≠ 1 := hz_pole (1 / 2) (by simp [A])
      have hp' : (1 / 2 : ℂ) * z ≠ 1 := by simpa [map_ofNat] using hp
      exact sub_ne_zero.mpr hp'.symm
    rw [hB_val z, Complex.exp_pi_mul_I] at hz
    push_cast at hz
    rw [div_eq_iff hden_ne] at hz
    have hcontr : (3 / 2 : ℂ) = 0 := by linear_combination hz
    norm_num at hcontr

end CriticalRayRCounterexample

end Papers.arxiv_2108_02042

end
