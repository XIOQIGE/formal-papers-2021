module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10475.Convergence
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Convergence Principle and Up-Directed Supremum Principle for Caloric Functions

This module formalizes the remaining two theorems of Appendix A of `arXiv:2106.10475v1`:
1. The convergence principle (`Theorem A1.2`): if a sequence of caloric functions on an open set
   $\Omega \subseteq \mathbb{R}^{N+1}$ converges uniformly on every compact subset of $\Omega$ to
   a function $u$, then $u$ is smooth ($C^\infty$) and caloric on $\Omega$.
2. The up-directed supremum convergence principle (`Theorem A1.3`): if $\mathscr{F}$ is a
   nonempty up-directed family of caloric functions on an open set $\Omega \subseteq
   \mathbb{R}^{N+1}$ whose pointwise supremum $u = \sup \mathscr{F}$ is bounded above on every
   compact subset of $\Omega$, then $u$ is smooth ($C^\infty$) and caloric on $\Omega$.

## Main declarations

* `Papers.arxiv_2106_10475.isCaloricOn_of_tendstoUniformlyOn_compact`: uniform-on-compacts
  convergence principle for caloric functions (`Theorem A1.2`).
* `Papers.arxiv_2106_10475.isCaloricOn_iSup_of_directed`: up-directed supremum convergence
  principle (`Theorem A1.3`).

## Source correspondence

* Appendix A (`dirichlet.tex`, lines 260–284, Theorem `\ref{A1.2}`): uniform-on-compacts limit of
  caloric functions is caloric.
* Appendix A (`dirichlet.tex`, lines 293–309, Theorem `\ref{A1.3}`): pointwise supremum of an
  up-directed family of caloric functions bounded above on compact sets is caloric.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff

/-! ### 1. Local Smoothness from Interior Caloric Disk Kernel Representation -/

private lemma exists_caloricDisk_double_subset {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) {z₀ : SpaceTime N} (hz₀ : z₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ closure (caloricDisk z₀ (2 * r)) ⊆ Ω := by
  obtain ⟨R, hR, hsubR⟩ := (nhds_hasBasis_caloricDisk z₀).mem_iff.mp (hΩ.mem_nhds hz₀)
  refine ⟨R / 4, by positivity, ?_⟩
  have h2 : 2 * (R / 4) = R / 2 := by ring
  have h4 : 2 * (R / 2) = R := by ring
  rw [h2]
  exact (closure_caloricDisk_subset_caloricDisk_two z₀ (by positivity)).trans
    (by rw [h4]; exact hsubR)

private lemma contDiffOn_of_caloricDisk_kernel_repr {N : ℕ}
    (z₀ : SpaceTime N) {r : ℝ} {K_D : SpaceTime N → SpaceTime N → ℝ}
    {U : Set (SpaceTime N × SpaceTime N)} (hU_open : IsOpen U)
    (hK_sub : closure (caloricDisk z₀ r) ×ˢ closure (caloricDisk z₀ (2 * r)) ⊆ U)
    (hK_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry K_D) U)
    {u : SpaceTime N → ℝ} (hu_int : IntegrableOn u (caloricDisk z₀ (2 * r)) volume)
    (hu_repr : ∀ z ∈ caloricDisk z₀ r,
      u z = ∫ ζ in caloricDisk z₀ (2 * r), K_D z ζ * u ζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) u (caloricDisk z₀ r) := by
  let D := caloricDisk z₀ r
  let D₂ := caloricDisk z₀ (2 * r)
  have hKcl_closed : IsClosed (closure D₂) := isClosed_closure
  have : CompactSpace (closure D₂) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_caloricDisk z₀ (2 * r))
  let μ₀ : Measure (SpaceTime N) := volume.restrict D₂
  let μ : Measure (closure D₂) := μ₀.comap Subtype.val
  have hu_int_cl : IntegrableOn u (closure D₂) μ₀ := by
    rw [IntegrableOn, Measure.restrict_restrict hKcl_closed.measurableSet,
      inter_eq_right.mpr subset_closure]
    exact hu_int
  have hg_int : Integrable (fun y : closure D₂ ↦ u y.1) μ :=
    (integrableOn_iff_comap_subtypeVal hKcl_closed.measurableSet).mp hu_int_cl
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : SpaceTime N ↦ ∫ y : closure D₂, u y.1 • Function.uncurry K_D (z, y.1) ∂μ) D :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtype_val hU_open hK_cd
      fun z hz y ↦ hK_sub ⟨subset_closure hz, y.2⟩
  refine hparam.congr fun z hz ↦ ?_
  rw [hu_repr z hz,
    integral_subtype_comap hKcl_closed.measurableSet (fun ζ ↦ u ζ • Function.uncurry K_D (z, ζ)),
    Measure.restrict_restrict hKcl_closed.measurableSet, inter_eq_right.mpr subset_closure]
  refine setIntegral_congr_fun (isOpen_caloricDisk z₀ (2 * r)).measurableSet fun ζ _ ↦ ?_
  simp only [smul_eq_mul, Function.uncurry_apply_pair, mul_comm]

/-! ### 2. Convergence Principle for Caloric Functions (Theorem `A1.2`) -/

/-- **Convergence principle** (`Theorem A1.2`): if $(u_k)_{k \in \mathbb{N}}$ is a sequence of
caloric functions on an open set $\Omega \subseteq \mathbb{R}^{N+1}$ converging uniformly on
every compact subset of $\Omega$ to $u : \mathbb{R}^{N+1} \to \mathbb{R}$, then $u \in
C^\infty(\Omega)$ and $H u = 0$ on $\Omega$. -/
theorem isCaloricOn_of_tendstoUniformlyOn_compact {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) {u_seq : ℕ → SpaceTime N → ℝ} {u : SpaceTime N → ℝ}
    (hcal : ∀ k : ℕ, IsCaloricOn (u_seq k) Ω)
    (hunif : ∀ K : Set (SpaceTime N), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn u_seq u atTop K) :
    IsCaloricOn u Ω := by
  refine isCaloricOn_of_forall_open_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨r, hr, hsub⟩ := exists_caloricDisk_double_subset hΩ hz₀
  let D := caloricDisk z₀ r
  let D₂ := caloricDisk z₀ (2 * r)
  have hD_open : IsOpen D := isOpen_caloricDisk z₀ r
  have hD₂_open : IsOpen D₂ := isOpen_caloricDisk z₀ (2 * r)
  have hD₂_cpt : IsCompact (closure D₂) := isCompact_closure_caloricDisk z₀ (2 * r)
  have hunif_D₂ : TendstoUniformlyOn u_seq u atTop (closure D₂) :=
    hunif (closure D₂) hD₂_cpt hsub
  have hu_cont_D₂ : ContinuousOn u (closure D₂) :=
    hunif_D₂.continuousOn (Filter.Frequently.of_forall fun k ↦ (hcal k).continuousOn.mono hsub)
  obtain ⟨K_D, U, hU_open, hK_sub, hK_cd, hK_repr⟩ :=
    exists_smooth_caloricDisk_kernel hΩ z₀ hr hsub
  have hu_repr : ∀ z ∈ D, u z = ∫ ζ in D₂, K_D z ζ * u ζ := by
    intro z hzD
    have hz_cl : z ∈ closure D₂ :=
      subset_closure (closure_caloricDisk_subset_caloricDisk_two z₀ hr (subset_closure hzD))
    have hlim_lhs : Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (u z)) :=
      hunif_D₂.tendsto_at hz_cl
    have hK_cont_z : ContinuousOn (fun ζ : SpaceTime N ↦ K_D z ζ) (closure D₂) := by
      have hcomp : ContinuousOn (fun ζ : SpaceTime N ↦ Function.uncurry K_D (z, ζ)) (closure D₂) :=
        hK_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun ζ hζ ↦ hK_sub ⟨subset_closure hzD, hζ⟩
      simpa only [Function.uncurry_apply_pair] using hcomp
    obtain ⟨CK, hCK⟩ := hD₂_cpt.exists_bound_of_continuousOn hK_cont_z
    obtain ⟨Cu, hCu⟩ := hD₂_cpt.exists_bound_of_continuousOn hu_cont_D₂
    have hev_bound : ∀ᶠ k in atTop, ∀ ζ ∈ closure D₂, ‖u_seq k ζ‖ ≤ max Cu 0 + 1 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_D₂ 1 one_pos] with k hk ζ hζ
      have hdist : ‖u ζ - u_seq k ζ‖ ≤ 1 := (Real.dist_eq _ _ ▸ hk ζ hζ).le
      have h1 : ‖u_seq k ζ‖ ≤ ‖u ζ‖ + ‖u ζ - u_seq k ζ‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (u ζ) (u ζ - u_seq k ζ)
      linarith [hCu ζ hζ, le_max_left Cu (0 : ℝ)]
    have hmeas_D₂ : MeasurableSet D₂ := hD₂_open.measurableSet
    have hfin_D₂ : volume D₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hD₂_cpt.measure_lt_top.ne (measure_mono subset_closure)
    let Ctot : ℝ := max CK 0 * (max Cu 0 + 1)
    have hlim_rhs : Tendsto (fun k ↦ ∫ ζ in D₂, K_D z ζ * u_seq k ζ) atTop
        (𝓝 (∫ ζ in D₂, K_D z ζ * u ζ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Ctot)
        (.of_forall fun k ↦ ((hK_cont_z.mono subset_closure).mul
          ((hcal k).continuousOn.mono (subset_closure.trans hsub))).aestronglyMeasurable
            hmeas_D₂)
        ?_ (integrableOn_const (C := Ctot) (hs := hfin_D₂)) ?_
      · filter_upwards [hev_bound] with k hk
        filter_upwards [ae_restrict_mem hmeas_D₂] with ζ hζ
        rw [norm_mul]
        exact mul_le_mul ((hCK ζ (subset_closure hζ)).trans (le_max_left _ _))
          (hk ζ (subset_closure hζ)) (norm_nonneg _) (le_max_right CK 0)
      · filter_upwards [ae_restrict_mem hmeas_D₂] with ζ hζ
        exact tendsto_const_nhds.mul (hunif_D₂.tendsto_at (subset_closure hζ))
    have hlim_rhs' : Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (∫ ζ in D₂, K_D z ζ * u ζ)) :=
      hlim_rhs.congr fun k ↦ (hK_repr (u_seq k) (hcal k) z hzD).symm
    exact tendsto_nhds_unique hlim_lhs hlim_rhs'
  have hu_cd_D : ContDiffOn ℝ (⊤ : ℕ∞) u D :=
    contDiffOn_of_caloricDisk_kernel_repr z₀ hU_open hK_sub hK_cd
      ((hu_cont_D₂.integrableOn_compact hD₂_cpt).mono_set subset_closure) hu_repr
  refine ⟨D, hD_open, mem_caloricDisk_self z₀ hr, ?_⟩
  refine isCaloricOn_of_forall_integral_mul_heatAdjointOp_eq_zero hD_open hu_cd_D ?_
  intro φ hφ hφc hφD
  have hD_sub_Ω : D ⊆ Ω :=
    subset_closure.trans ((closure_caloricDisk_subset_caloricDisk_two z₀ hr).trans
      (subset_closure.trans hsub))
  have hHφ_cont : Continuous (heatAdjointOp φ) :=
    continuous_heatAdjointOp_of_contDiff (hφ.of_le (by simp))
  have hHφ_cpt : HasCompactSupport (heatAdjointOp φ) := hasCompactSupport_heatAdjointOp hφc
  let Ksupp : Set (SpaceTime N) := tsupport (heatAdjointOp φ)
  have hKsupp_cpt : IsCompact Ksupp := hHφ_cpt.isCompact
  have hKsupp_meas : MeasurableSet Ksupp := hKsupp_cpt.measurableSet
  have hKsupp_sub_D : Ksupp ⊆ D :=
    (closure_minimal (fun ζ hζ ↦ by_contra fun hnot ↦
      Function.mem_support.mp hζ (heatAdjointOp_eq_zero_of_notMem_tsupport hnot))
      (isClosed_tsupport φ)).trans hφD
  have hKsupp_sub_Ω : Ksupp ⊆ Ω := hKsupp_sub_D.trans hD_sub_Ω
  have hunif_K : TendstoUniformlyOn u_seq u atTop Ksupp :=
    hunif Ksupp hKsupp_cpt hKsupp_sub_Ω
  obtain ⟨CH, hCH⟩ := hKsupp_cpt.exists_bound_of_continuousOn hHφ_cont.continuousOn
  obtain ⟨CuK, hCuK⟩ := hKsupp_cpt.exists_bound_of_continuousOn
    ((hu_cd_D.continuousOn).mono hKsupp_sub_D)
  have hev_K : ∀ᶠ k in atTop, ∀ ζ ∈ Ksupp, ‖u_seq k ζ‖ ≤ max CuK 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_K 1 one_pos] with k hk ζ hζ
    have hdist : ‖u ζ - u_seq k ζ‖ ≤ 1 := (Real.dist_eq _ _ ▸ hk ζ hζ).le
    have h1 : ‖u_seq k ζ‖ ≤ ‖u ζ‖ + ‖u ζ - u_seq k ζ‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (u ζ) (u ζ - u_seq k ζ)
    linarith [hCuK ζ hζ, le_max_left CuK (0 : ℝ)]
  let Cφ : ℝ := (max CuK 0 + 1) * max CH 0
  have hlim_φ : Tendsto (fun k ↦ ∫ ζ in Ksupp, u_seq k ζ * heatAdjointOp φ ζ) atTop
      (𝓝 (∫ ζ in Ksupp, u ζ * heatAdjointOp φ ζ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cφ)
      (.of_forall fun k ↦ (((hcal k).continuousOn.mono hKsupp_sub_Ω).mul
        hHφ_cont.continuousOn).aestronglyMeasurable hKsupp_meas)
      ?_ (integrableOn_const (C := Cφ) (hs := hKsupp_cpt.measure_lt_top.ne)) ?_
    · filter_upwards [hev_K] with k hk
      filter_upwards [ae_restrict_mem hKsupp_meas] with ζ hζ
      rw [norm_mul]
      exact mul_le_mul (hk ζ hζ) ((hCH ζ hζ).trans (le_max_left CH 0)) (norm_nonneg _)
        (by positivity)
    · filter_upwards [ae_restrict_mem hKsupp_meas] with ζ hζ
      exact (hunif_K.tendsto_at hζ).mul tendsto_const_nhds
  have hzero_k : ∀ k : ℕ, ∫ ζ in Ksupp, u_seq k ζ * heatAdjointOp φ ζ = 0 := by
    intro k
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := heatAdjointOp φ) hζ],
      ← integral_heatOp_mul_eq_integral_mul_heatAdjointOp hΩ (hcal k).contDiffOn_two hφ hφc
        (hφD.trans hD_sub_Ω)]
    refine integral_eq_zero_of_ae (.of_forall fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ tsupport φ
    · simp [(hcal k).heatOp_eq_zero (hD_sub_Ω (hφD hζ))]
    · simp [image_eq_zero_of_notMem_tsupport (f := φ) hζ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
    simp [image_eq_zero_of_notMem_tsupport (f := heatAdjointOp φ) hζ]]
  exact tendsto_nhds_unique hlim_φ (by
    have hlim_zero : Tendsto (fun k ↦ ∫ ζ in Ksupp, u_seq k ζ * heatAdjointOp φ ζ) atTop (𝓝 0) := by
      simp [hzero_k]
    exact hlim_zero)

/-! ### 3. Up-Directed Supremum Principle for Caloric Functions (Theorem `A1.3`) -/

/-- **Up-directed supremum convergence principle** (`Theorem A1.3`): let $\mathscr{F}$ be a
nonempty up-directed family of caloric functions on an open set $\Omega \subseteq
\mathbb{R}^{N+1}$. If $u(z) = \sup_{f \in \mathscr{F}} f(z)$ is bounded above on every compact
subset of $\Omega$, then $u \in C^\infty(\Omega)$ and $H u = 0$ on $\Omega$. -/
theorem isCaloricOn_iSup_of_directed {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) {𝓕 : Set (SpaceTime N → ℝ)}
    (hne : 𝓕.Nonempty) (hdir : DirectedOn (fun f g ↦ ∀ z ∈ Ω, f z ≤ g z) 𝓕)
    (hcal : ∀ f ∈ 𝓕, IsCaloricOn f Ω)
    (hbdd : ∀ K : Set (SpaceTime N), IsCompact K → K ⊆ Ω →
      ∃ M : ℝ, ∀ f ∈ 𝓕, ∀ z ∈ K, f z ≤ M) :
    IsCaloricOn (fun z ↦ ⨆ f : 𝓕, (f : SpaceTime N → ℝ) z) Ω := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact isCaloricOn_empty _
  let u : SpaceTime N → ℝ := fun z ↦ ⨆ f : 𝓕, (f : SpaceTime N → ℝ) z
  have : Nonempty 𝓕 := hne.to_subtype
  have hbdd_pt : ∀ z ∈ Ω, BddAbove (Set.range fun f : 𝓕 ↦ (f : SpaceTime N → ℝ) z) := by
    intro z hz
    obtain ⟨M, hM⟩ := hbdd {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨M, by rintro _ ⟨⟨f, hf⟩, rfl⟩; exact hM f hf z rfl⟩
  have hle_u : ∀ z ∈ Ω, ∀ f ∈ 𝓕, f z ≤ u z := fun z hz f hf ↦
    le_ciSup (hbdd_pt z hz) ⟨f, hf⟩
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense Ω
  let Q : Set (SpaceTime N) := Subtype.val '' S
  have hQ_sub : Q ⊆ Ω := Subtype.coe_image_subset Ω S
  have hQ_dense : ∀ z ∈ Ω, z ∈ closure Q := by
    intro z hz
    have hmem : (⟨z, hz⟩ : Ω) ∈ closure S := hS_dense ⟨z, hz⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨z, hz⟩, hmem, rfl⟩
  have hQ_ne : Q.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    obtain ⟨y, hyQ, _⟩ := Metric.mem_closure_iff.mp (hQ_dense z₀ hz₀) 1 one_pos
    exact ⟨y, hyQ⟩
  obtain ⟨q, hq_range⟩ := (hS_cnt.image Subtype.val).exists_eq_range hQ_ne
  have hq_mem : ∀ i : ℕ, q i ∈ Q := fun i ↦ by
    dsimp only [Q]; rw [hq_range]; exact mem_range_self i
  have hg_ex : ∀ (z : SpaceTime N) (m : ℕ),
      ∃ g ∈ 𝓕, z ∈ Ω → u z - 1 / ((m : ℝ) + 1) < g z := by
    intro z m
    by_cases hz : z ∈ Ω
    · have hlt : u z - 1 / ((m : ℝ) + 1) < u z := by
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      obtain ⟨⟨g, hg⟩, hgt⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨g, hg, fun _ ↦ hgt⟩
    · obtain ⟨f₀, hf₀⟩ := hne
      exact ⟨f₀, hf₀, fun h ↦ absurd h hz⟩
  let g : SpaceTime N → ℕ → SpaceTime N → ℝ := fun z m ↦ Classical.choose (hg_ex z m)
  have hg_mem : ∀ z m, g z m ∈ 𝓕 := fun z m ↦ (Classical.choose_spec (hg_ex z m)).1
  have hg_gt : ∀ {z : SpaceTime N} (hz : z ∈ Ω) (m : ℕ),
      u z - 1 / ((m : ℝ) + 1) < g z m z :=
    fun hz m ↦ (Classical.choose_spec (hg_ex _ m)).2 hz
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let step : (SpaceTime N → ℝ) → ℕ → SpaceTime N → ℝ := fun f k ↦
    if hf : f ∈ 𝓕 then
      Classical.choose (hdir f hf (g (q (e k).1) (e k).2) (hg_mem _ _))
    else f
  have hstep_mem : ∀ {f} (hf : f ∈ 𝓕) (k : ℕ), step f k ∈ 𝓕 := by
    intro f hf k
    simp only [step, hf, ↓reduceDIte]
    exact (Classical.choose_spec (hdir f hf (g (q (e k).1) (e k).2) (hg_mem _ _))).1
  have hstep_left : ∀ {f} (hf : f ∈ 𝓕) (k : ℕ), ∀ z ∈ Ω, f z ≤ step f k z := by
    intro f hf k
    simp only [step, hf, ↓reduceDIte]
    exact (Classical.choose_spec (hdir f hf (g (q (e k).1) (e k).2) (hg_mem _ _))).2.1
  have hstep_right : ∀ {f} (hf : f ∈ 𝓕) (k : ℕ),
      ∀ z ∈ Ω, g (q (e k).1) (e k).2 z ≤ step f k z := by
    intro f hf k
    simp only [step, hf, ↓reduceDIte]
    exact (Classical.choose_spec (hdir f hf (g (q (e k).1) (e k).2) (hg_mem _ _))).2.2
  let u_seq : ℕ → SpaceTime N → ℝ := Nat.rec (g (q (e 0).1) (e 0).2) fun k prev ↦ step prev (k + 1)
  have hseq_mem : ∀ k : ℕ, u_seq k ∈ 𝓕 := by
    intro k
    induction k with
    | zero => exact hg_mem _ _
    | succ k ih => exact hstep_mem ih (k + 1)
  have hseq_mono : ∀ z ∈ Ω, Monotone (fun k ↦ u_seq k z) := fun z hz ↦
    monotone_nat_of_le_succ fun k ↦ hstep_left (hseq_mem k) (k + 1) z hz
  have hseq_ge_g : ∀ k : ℕ, ∀ z ∈ Ω, g (q (e k).1) (e k).2 z ≤ u_seq k z := by
    intro k z hz
    cases k with
    | zero => exact le_rfl
    | succ k => exact hstep_right (hseq_mem k) (k + 1) z hz
  let v : SpaceTime N → ℝ := fun z ↦ ⨆ k : ℕ, u_seq k z
  have hv_le_u : ∀ z ∈ Ω, v z ≤ u z := fun z hz ↦
    ciSup_le fun k ↦ hle_u z hz (u_seq k) (hseq_mem k)
  have hv_tendsto : ∀ z ∈ Ω, Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (v z)) := fun z hz ↦
    tendsto_atTop_ciSup (hseq_mono z hz)
      ⟨u z, by rintro _ ⟨k, rfl⟩; exact hle_u z hz (u_seq k) (hseq_mem k)⟩
  have hv_eq_Q : ∀ y ∈ Q, v y = u y := by
    intro y hyQ
    have hyΩ : y ∈ Ω := hQ_sub hyQ
    refine le_antisymm (hv_le_u y hyΩ) ?_
    dsimp only [Q] at hyQ
    rw [hq_range] at hyQ
    obtain ⟨i, rfl⟩ := hyQ
    have hlim_sub : Tendsto (fun m : ℕ ↦ u (q i) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (u (q i))) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds (x := u (q i)).sub h0
    refine le_of_tendsto_of_tendsto hlim_sub tendsto_const_nhds (.of_forall fun m ↦ ?_)
    · let k := e.symm (i, m)
      have hek : e k = (i, m) := e.apply_symm_apply (i, m)
      have h1 : u (q i) - 1 / ((m : ℝ) + 1) < g (q i) m (q i) := hg_gt hyΩ m
      have h2 : g (q i) m (q i) ≤ u_seq k (q i) := by
        have := hseq_ge_g k (q i) hyΩ
        simpa [hek] using this
      have h3 : u_seq k (q i) ≤ v (q i) :=
        le_ciSup ⟨u (q i), by rintro _ ⟨n, rfl⟩; exact hle_u (q i) hyΩ (u_seq n) (hseq_mem n)⟩ k
      linarith
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) v Ω := by
    intro z₀ hz₀
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨r, hr, hsub⟩ := exists_caloricDisk_double_subset hΩ hz₀
    let D := caloricDisk z₀ r
    let D₂ := caloricDisk z₀ (2 * r)
    have hD_open : IsOpen D := isOpen_caloricDisk z₀ r
    have hD₂_open : IsOpen D₂ := isOpen_caloricDisk z₀ (2 * r)
    have hD₂_cpt : IsCompact (closure D₂) := isCompact_closure_caloricDisk z₀ (2 * r)
    obtain ⟨M_top, hM_top⟩ := hbdd (closure D₂) hD₂_cpt hsub
    obtain ⟨M_bot, hM_bot⟩ := hD₂_cpt.exists_bound_of_continuousOn
      ((hcal _ (hseq_mem 0)).continuousOn.mono hsub)
    let B₀ : ℝ := max (max |M_top| M_bot) 0
    have hbound_D₂ : ∀ k : ℕ, ∀ ζ ∈ closure D₂, ‖u_seq k ζ‖ ≤ B₀ := by
      intro k ζ hζ
      have hup : u_seq k ζ ≤ M_top := hM_top (u_seq k) (hseq_mem k) ζ hζ
      have hlo : -M_bot ≤ u_seq k ζ := by
        have h0 : ‖u_seq 0 ζ‖ ≤ M_bot := hM_bot ζ hζ
        rw [Real.norm_eq_abs, abs_le] at h0
        exact h0.1.trans (hseq_mono ζ (hsub hζ) (Nat.zero_le k))
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · linarith [neg_le_neg (le_max_right |M_top| M_bot), le_max_left (max |M_top| M_bot) (0 : ℝ)]
      · linarith [le_abs_self M_top, le_max_left |M_top| M_bot,
          le_max_left (max |M_top| M_bot) (0 : ℝ)]
    obtain ⟨K_D, U, hU_open, hK_sub, hK_cd, hK_repr⟩ :=
      exists_smooth_caloricDisk_kernel hΩ z₀ hr hsub
    have hD₂_sub_Ω : D₂ ⊆ Ω := subset_closure.trans hsub
    have hv_repr : ∀ z ∈ D, v z = ∫ ζ in D₂, K_D z ζ * v ζ := by
      intro z hzD
      have hzΩ : z ∈ Ω :=
        hD₂_sub_Ω (closure_caloricDisk_subset_caloricDisk_two z₀ hr (subset_closure hzD))
      have hK_cont_z : ContinuousOn (fun ζ : SpaceTime N ↦ K_D z ζ) (closure D₂) := by
        have hcomp : ContinuousOn
            (fun ζ : SpaceTime N ↦ Function.uncurry K_D (z, ζ)) (closure D₂) :=
          hK_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun ζ hζ ↦ hK_sub ⟨subset_closure hzD, hζ⟩
        simpa only [Function.uncurry_apply_pair] using hcomp
      obtain ⟨CK, hCK⟩ := hD₂_cpt.exists_bound_of_continuousOn hK_cont_z
      have hmeas_D₂ : MeasurableSet D₂ := hD₂_open.measurableSet
      have hfin_D₂ : volume D₂ ≠ ⊤ :=
        ne_top_of_le_ne_top hD₂_cpt.measure_lt_top.ne (measure_mono subset_closure)
      let Ctot : ℝ := max CK 0 * B₀
      have hlim_rhs : Tendsto (fun k ↦ ∫ ζ in D₂, K_D z ζ * u_seq k ζ) atTop
          (𝓝 (∫ ζ in D₂, K_D z ζ * v ζ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ctot) ?_
          (integrableOn_const (C := Ctot) (hs := hfin_D₂)) ?_ ?_
        · intro k
          exact ((hK_cont_z.mono subset_closure).mul
            ((hcal _ (hseq_mem k)).continuousOn.mono hD₂_sub_Ω)).aestronglyMeasurable hmeas_D₂
        · intro k
          filter_upwards [ae_restrict_mem hmeas_D₂] with ζ hζ
          rw [norm_mul]
          exact mul_le_mul ((hCK ζ (subset_closure hζ)).trans (le_max_left _ _))
            (hbound_D₂ k ζ (subset_closure hζ)) (norm_nonneg _) (le_max_right CK 0)
        · filter_upwards [ae_restrict_mem hmeas_D₂] with ζ hζ
          exact tendsto_const_nhds.mul (hv_tendsto ζ (hD₂_sub_Ω hζ))
      have hlim_rhs' : Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (∫ ζ in D₂, K_D z ζ * v ζ)) :=
        hlim_rhs.congr fun k ↦ (hK_repr (u_seq k) (hcal _ (hseq_mem k)) z hzD).symm
      exact tendsto_nhds_unique (hv_tendsto z hzΩ) hlim_rhs'
    have hv_int_D₂ : IntegrableOn v D₂ volume := by
      have hmeas_v : AEStronglyMeasurable v (volume.restrict D₂) :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun k ↦ ((hcal _ (hseq_mem k)).continuousOn.mono hD₂_sub_Ω).aestronglyMeasurable
            hD₂_open.measurableSet)
          (by filter_upwards [ae_restrict_mem hD₂_open.measurableSet] with ζ hζ
              exact hv_tendsto ζ (hD₂_sub_Ω hζ))
      refine (integrableOn_const (C := B₀) (hs :=
        ne_top_of_le_ne_top hD₂_cpt.measure_lt_top.ne (measure_mono subset_closure))).mono'
        hmeas_v ?_
      filter_upwards [ae_restrict_mem hD₂_open.measurableSet] with ζ hζ
      exact le_of_tendsto (hv_tendsto ζ (hD₂_sub_Ω hζ)).norm
        (.of_forall fun k ↦ hbound_D₂ k ζ (subset_closure hζ))
    have hv_cd_D : ContDiffOn ℝ (⊤ : ℕ∞) v D :=
      contDiffOn_of_caloricDisk_kernel_repr z₀ hU_open hK_sub hK_cd hv_int_D₂ hv_repr
    exact hv_cd_D.contDiffAt (hD_open.mem_nhds (mem_caloricDisk_self z₀ hr))
  have hu_eq_v : Set.EqOn u v Ω := by
    intro z hz
    refine le_antisymm ?_ (hv_le_u z hz)
    refine ciSup_le fun ⟨f, hf⟩ ↦ ?_
    obtain ⟨y_seq, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp (hQ_dense z hz)
    have hf_at : ContinuousAt f z := (hcal f hf).continuousOn.continuousAt (hΩ.mem_nhds hz)
    have hv_at : ContinuousAt v z := hv_cd.continuousOn.continuousAt (hΩ.mem_nhds hz)
    refine le_of_tendsto_of_tendsto (hf_at.tendsto.comp hy_lim) (hv_at.tendsto.comp hy_lim)
      (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hv_eq_Q (y_seq n) (hy_mem n)]
    exact hle_u (y_seq n) (hQ_sub (hy_mem n)) f hf
  refine isCaloricOn_of_tendstoUniformlyOn_compact hΩ (fun k ↦ hcal _ (hseq_mem k)) ?_
  intro K hK hKΩ
  refine Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun k ↦ (hcal _ (hseq_mem k)).continuousOn.mono hKΩ)
    (fun z hz ↦ hseq_mono z (hKΩ hz))
    ((hv_cd.continuousOn.mono hKΩ).congr fun z hz ↦ hu_eq_v (hKΩ hz))
    (fun z hz ↦ ?_)
  change Tendsto (fun k ↦ u_seq k z) atTop (𝓝 (u z))
  rw [hu_eq_v (hKΩ hz)]
  exact hv_tendsto z (hKΩ hz)

end Papers.arxiv_2106_10475

end
