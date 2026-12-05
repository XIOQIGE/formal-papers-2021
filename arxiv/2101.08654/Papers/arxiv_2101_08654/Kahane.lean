module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Hemicompact
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2101_08654.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Analysis.Complex.RungePeakSeries
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Kahane's Density Theorem on Subsets of the Unit Disk

Formalizes Proposition 3.2 of Kahane (*Baire's category theorem and trigonometric series*, J. Anal.
Math. 80 (2000), 143--182), cited in `arXiv:2101.08654` (*Generic power series on subsets of the
unit disk*, Section 1) as background motivation for generic power series results on `unitDisk`.

Also includes an intended-domain non-vacuity witness demonstrating that bounded non-collinear
$G_\delta$ coefficient sets in `ℂ` jointly satisfy all hypotheses of the paper's coefficient-space
theorems.

## Main declarations

* `Papers.arxiv_2101_08654.baireSpace_holomorphicFunctions`: `BaireSpace` instance on
  `TauCeti.holomorphicFunctions unitDiskOpen` via completeness and hemicompact metrizability.
* `Papers.arxiv_2101_08654.prop_Kah`: Kahane's theorem — if `U ⊆ unitDisk` is open and
  `((closure U) ∩ unitCircle).Nonempty`, then generically in
  `TauCeti.holomorphicFunctions unitDiskOpen`,
  `TauCeti.HolomorphicFunctions.extend f '' U = Set.univ`.
* `Papers.arxiv_2101_08654.nonVacuity_triangle_coeffSet`: joint intended-domain non-vacuity
  witness showing `Λ = {0, 1, Complex.I, -1 - Complex.I}` is bounded, nontrivial, $G_\delta$, not
  contained in any real line, and not contained in any closed half-plane `originHalfPlane α`.

## Source correspondence

* `main.tex` (Section 1):
  * ``: `Papers.arxiv_2101_08654.prop_Kah`.
  * Section 1 standing assumptions: `Papers.arxiv_2101_08654.nonVacuity_triangle_coeffSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology
open scoped Polynomial Uniformity

/-! ### Baire space structure on `H(D)` -/

/-- The open unit disk `unitDiskOpen` is hemicompact, as an open (hence weakly locally compact)
and $\sigma$-compact subset of $\mathbb{C}$. -/
lemma hemicompactSpace_unitDiskOpen : HemicompactSpace unitDiskOpen := by
  have _ : WeaklyLocallyCompactSpace unitDiskOpen := by
    have _ : LocallyCompactSpace unitDiskOpen := unitDiskOpen.isOpen.locallyCompactSpace
    infer_instance
  have hsig : SigmaCompactSpace unitDiskOpen := by
    refine ⟨⟨fun n ↦ (Subtype.val : unitDiskOpen → ℂ) ⁻¹'
      Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)), ?_, ?_⟩⟩
    · intro n
      let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have hr : r < 1 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have himg : (Subtype.val : unitDiskOpen → ℂ) ''
          ((Subtype.val : unitDiskOpen → ℂ) ⁻¹' Metric.closedBall (0 : ℂ) r) =
          Metric.closedBall (0 : ℂ) r := by
        rw [Set.image_preimage_eq_iff]
        intro z hz
        have hz_open : z ∈ unitDiskOpen := by
          rw [mem_unitDiskOpen_iff]
          exact (mem_closedBall_zero_iff.mp hz).trans_lt hr
        exact ⟨⟨z, hz_open⟩, rfl⟩
      rw [Subtype.isCompact_iff, himg]
      exact isCompact_closedBall 0 r
    · ext z
      simp only [mem_iUnion, mem_preimage, mem_closedBall_zero_iff, mem_univ, iff_true]
      have hz1 : ‖(z : ℂ)‖ < 1 := mem_unitDiskOpen_iff.mp z.2
      have hpos : 0 < 1 - ‖(z : ℂ)‖ := sub_pos.mpr hz1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, ?_⟩
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
        gcongr
        linarith
      linarith
  exact HemicompactSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace

/-- `TauCeti.holomorphicFunctions unitDiskOpen` is a Baire space, since `unitDiskOpen` is
hemicompact (making `C(unitDiskOpen, ℂ)` metrizable) and `holomorphicFunctions unitDiskOpen` is a
closed complete subspace. -/
theorem baireSpace_holomorphicFunctions :
    BaireSpace (TauCeti.holomorphicFunctions unitDiskOpen) := by
  have _ : HemicompactSpace unitDiskOpen := hemicompactSpace_unitDiskOpen
  have _ : LocallyCompactSpace unitDiskOpen := unitDiskOpen.isOpen.locallyCompactSpace
  have hsub : IsClosed (TauCeti.holomorphicFunctions unitDiskOpen : Set C(unitDiskOpen, ℂ)) :=
    TauCeti.isClosed_holomorphicFunctions unitDiskOpen
  have hcm : TopologicalSpace.IsCompletelyPseudoMetrizableSpace C(unitDiskOpen, ℂ) := by
    let _ := ContinuousMap.instPseudoMetrizableSpaceOfHemicompactSpace (X := unitDiskOpen)
      (Y := ℂ)
    exact TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  have hcm_sub : TopologicalSpace.IsCompletelyPseudoMetrizableSpace
      (TauCeti.holomorphicFunctions unitDiskOpen) :=
    hsub.isCompletelyPseudoMetrizableSpace
  exact BaireSpace.of_completelyPseudoMetrizable

/-! ### Approximation helpers on `H(D)` and Proposition `prop:Kah` -/

private lemma isPreconnected_compl_closedBall (r : ℝ) :
    IsPreconnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
  rcases le_or_gt 0 r with hr | hr
  · by_cases hr0 : r = 0
    · subst hr0
      simp only [closedBall_zero]
      have hpre : IsPreconnected (Set.univ \ ({0} : Set ℂ)) :=
        PaperLib.Complex.isPreconnected_sdiff_singleton_of_isOpen isOpen_univ
          isPreconnected_univ (mem_univ 0)
      simpa [Set.compl_eq_univ_sdiff] using hpre
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        norm_num
      have hcompl_eq : (Metric.closedBall (0 : ℂ) r)ᶜ =
          ⋃ t : Set.Ioi r, (Metric.sphere (0 : ℂ) t.1 ∪ Complex.ofReal '' Set.Ioi r) := by
        ext z
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_iUnion, mem_union,
          mem_sphere_zero_iff_norm, Subtype.exists]
        constructor
        · intro hz
          exact ⟨‖z‖, hz, Or.inl rfl⟩
        · rintro ⟨t, ht, hsph | ⟨s, hs, rfl⟩⟩
          · exact hsph ▸ ht
          · rw [Complex.norm_real, Real.norm_of_nonneg (hrpos.trans hs).le]
            exact hs
      have hray : IsPreconnected (Complex.ofReal '' Set.Ioi r) :=
        (convex_Ioi r).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
      rw [hcompl_eq]
      refine isPreconnected_iUnion ⟨((r + 1 : ℝ) : ℂ), mem_iInter.mpr fun t ↦
        Or.inr ⟨r + 1, by simp, rfl⟩⟩ fun t ↦ ?_
      have hsph : IsPreconnected (Metric.sphere (0 : ℂ) t.1) :=
        isPreconnected_sphere hrank (0 : ℂ) t.1
      have hpt : (((t.1 : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) t.1 ∩ Complex.ofReal '' Set.Ioi r) :=
        ⟨by rw [mem_sphere_zero_iff_norm, Complex.norm_real,
            Real.norm_of_nonneg (hrpos.trans t.2).le],
          ⟨t.1, t.2, rfl⟩⟩
      exact hsph.union' ⟨((t.1 : ℝ) : ℂ), hpt⟩ hray
  · have hcb : Metric.closedBall (0 : ℂ) r = ∅ := Metric.closedBall_eq_empty.mpr hr
    rw [hcb, compl_empty]
    exact isPreconnected_univ

/-- For any compact disk `closedBall 0 r`, its filled hull equals itself. -/
private lemma filledHull_closedBall (r : ℝ) :
    TauCeti.filledHull (Metric.closedBall (0 : ℂ) r) = Metric.closedBall (0 : ℂ) r := by
  refine TauCeti.filledHull_eq_self (isPreconnected_compl_closedBall r) ?_
  intro hbd
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
  let M : ℝ := max (max r R) 0 + 1
  have hnotin : (M : ℂ) ∉ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left r R, le_max_left (max r R) 0]
  have hin : (M : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR hnotin
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hin
  linarith [le_max_right r R, le_max_left (max r R) 0]

private noncomputable def polynomialOfUnitDisk (Q : ℂ[X]) :
    TauCeti.holomorphicFunctions unitDiskOpen :=
  TauCeti.HolomorphicFunctions.of unitDiskOpen (fun z ↦ Q.eval z)
    ((AnalyticOnNhd.eval_polynomial Q).differentiableOn.mono (subset_univ _))

@[simp]
private lemma extend_polynomialOfUnitDisk (Q : ℂ[X]) {z : ℂ} (hz : z ∈ unitDisk) :
    TauCeti.HolomorphicFunctions.extend (polynomialOfUnitDisk Q) z = Q.eval z := by
  have hz' : z ∈ unitDiskOpen := by simpa [coe_unitDiskOpen] using hz
  rw [TauCeti.HolomorphicFunctions.extend_apply (polynomialOfUnitDisk Q) ⟨z, hz'⟩]
  exact TauCeti.HolomorphicFunctions.of_apply _ _ ⟨z, hz'⟩

/-- A subbasis neighborhood in `TauCeti.holomorphicFunctions unitDiskOpen` defined by uniform
`ε`-closeness on a compact subset `K ⊆ unitDiskOpen`. -/
private lemma mem_nhds_of_isCompact_ball
    (f : TauCeti.holomorphicFunctions unitDiskOpen)
    {K : Set unitDiskOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    {g : TauCeti.holomorphicFunctions unitDiskOpen |
      ∀ z ∈ K, ‖TauCeti.HolomorphicFunctions.extend g z -
        TauCeti.HolomorphicFunctions.extend f z‖ < ε} ∈ 𝓝 f := by
  have htend : Tendsto (fun g : TauCeti.holomorphicFunctions unitDiskOpen ↦ g) (𝓝 f) (𝓝 f) :=
    tendsto_id
  rw [TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn] at htend
  let K_ℂ : Set ℂ := Subtype.val '' K
  have hK_cpt : IsCompact K_ℂ := hK.image continuous_subtype_val
  have hK_sub : K_ℂ ⊆ (unitDiskOpen : Set ℂ) := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hunif : TendstoUniformlyOn (fun g ↦ TauCeti.HolomorphicFunctions.extend g)
      (TauCeti.HolomorphicFunctions.extend f) (𝓝 f) K_ℂ :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp
      (htend.mono hK_sub)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif ε hε] with g hg
  intro z hzK
  rw [norm_sub_rev]
  simpa [dist_eq_norm] using hg (z : ℂ) (mem_image_of_mem _ hzK)

/-- Any neighborhood in `TauCeti.holomorphicFunctions unitDiskOpen` contains a uniform
`ε`-ball around `f` over some compact `K ⊆ unitDiskOpen`. -/
private lemma eventually_mem_nhds_compact_ball
    (f : TauCeti.holomorphicFunctions unitDiskOpen)
    {V : Set (TauCeti.holomorphicFunctions unitDiskOpen)} (hV : V ∈ 𝓝 f) :
    ∃ (K : Set unitDiskOpen) (_ : IsCompact K) (ε : ℝ) (_ : 0 < ε),
      {g : TauCeti.holomorphicFunctions unitDiskOpen |
        ∀ z ∈ K, ‖TauCeti.HolomorphicFunctions.extend g z -
          TauCeti.HolomorphicFunctions.extend f z‖ < ε} ⊆ V := by
  rw [_root_.mem_nhds_iff] at hV
  obtain ⟨W, hWV, hW_open, hfW⟩ := hV
  rw [isOpen_induced_iff] at hW_open
  obtain ⟨T, hT_open, hT_eq⟩ := hW_open
  have hfT : f.val ∈ T := by
    rw [← hT_eq] at hfW
    exact hfW
  obtain ⟨S, hSf, hS, hST⟩ := ContinuousMap.mem_nhds_iff.mp (hT_open.mem_nhds hfT)
  classical
  let K : Set unitDiskOpen := ⋃ KU ∈ S, KU.1
  have hK_cpt : IsCompact K := hSf.isCompact_biUnion fun KU hKU ↦ (hS KU.1 KU.2 hKU).1
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ KU ∈ S, ∀ z ∈ KU.1,
      Metric.ball (f.val z) ε ⊆ KU.2 := by
    by_cases hSne : S.Nonempty
    · have hKU_ex : ∀ KU ∈ S, ∃ δ : ℝ, 0 < δ ∧
          ∀ z ∈ KU.1, Metric.ball (f.val z) δ ⊆ KU.2 := by
        intro KU hKU
        obtain ⟨hK1, hU2, hmaps⟩ := hS KU.1 KU.2 hKU
        rcases KU.1.eq_empty_or_nonempty with hEmp | hKne
        · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
          rw [hEmp] at hz
          exact hz.elim
        · have himg_cpt : IsCompact (f.val '' KU.1) :=
            hK1.image f.val.continuous
          obtain ⟨δ, hδ_pos, hlebesgue⟩ := lebesgue_number_lemma_of_metric himg_cpt
            (fun _ : Unit ↦ hU2)
            (fun y hy ↦ by
              rcases hy with ⟨z, hz, rfl⟩
              exact mem_iUnion.mpr ⟨(), hmaps hz⟩)
          refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
          obtain ⟨_, hsub⟩ := hlebesgue _ (mem_image_of_mem _ hz)
          exact hsub
      choose! δ hδ_pos hδ_sub using hKU_ex
      have hfin_set : (hSf.toFinset.image δ).Nonempty := by
        obtain ⟨KU, hKU⟩ := hSne
        exact ⟨δ KU, Finset.mem_image_of_mem δ (hSf.mem_toFinset.mpr hKU)⟩
      let ε : ℝ := (hSf.toFinset.image δ).min' hfin_set
      have hε_pos : 0 < ε := by
        obtain ⟨KU, hKU, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hfin_set)
        have hpos : 0 < δ KU := hδ_pos KU (hSf.mem_toFinset.mp hKU)
        dsimp [ε]
        linarith
      refine ⟨ε, hε_pos, fun KU hKU z hz ↦ ?_⟩
      have hle : ε ≤ δ KU :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem δ (hSf.mem_toFinset.mpr hKU))
      exact (Metric.ball_subset_ball hle).trans (hδ_sub KU hKU z hz)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨1, zero_lt_one, fun KU hKU ↦ ?_⟩
      rw [hSne] at hKU
      exact hKU.elim
  obtain ⟨ε, hε_pos, hε_sub⟩ := hε_ex
  refine ⟨K, hK_cpt, ε, hε_pos, fun g hg ↦ hWV (hT_eq ▸ hST fun K₁ U₁ hKU z hz ↦ ?_)⟩
  have hzK : z ∈ K := mem_biUnion hKU hz
  have hdist : dist (g.val z) (f.val z) < ε := by
    rw [dist_eq_norm, ← TauCeti.HolomorphicFunctions.extend_apply g z,
      ← TauCeti.HolomorphicFunctions.extend_apply f z]
    exact hg z hzK
  exact hε_sub (K₁, U₁) hKU z hz (Metric.mem_ball.mpr hdist)

/-- For fixed `n : ℕ`, the set `openCoverSet U n` of functions `f ∈ H(D)` for which there exists
`closedBall z₀ r ⊆ U` (`r > 0`) on whose boundary sphere `‖f z - f z₀‖` exceeds
`2 * (n + 1 + ‖f z₀‖)` is open in `H(D)`. -/
private noncomputable def openCoverSet (U : Set ℂ) (n : ℕ) :
    Set (TauCeti.holomorphicFunctions unitDiskOpen) :=
  {f : TauCeti.holomorphicFunctions unitDiskOpen |
    ∃ z₀ ∈ U, ∃ r > 0, Metric.closedBall z₀ r ⊆ U ∧
      ∀ z ∈ Metric.sphere z₀ r,
        2 * ((n : ℝ) + 1 + ‖TauCeti.HolomorphicFunctions.extend f z₀‖) <
          ‖TauCeti.HolomorphicFunctions.extend f z -
            TauCeti.HolomorphicFunctions.extend f z₀‖}

private lemma openCoverSet_subset_image (U : Set ℂ) (hU_sub : U ⊆ unitDisk) (n : ℕ) :
    openCoverSet U n ⊆
      {f : TauCeti.holomorphicFunctions unitDiskOpen |
        Metric.closedBall (0 : ℂ) n ⊆ TauCeti.HolomorphicFunctions.extend f '' U} := by
  rintro f ⟨z₀, hz₀, r, hr, hcb_sub, hsph⟩
  have hcb_disk : Metric.closedBall z₀ r ⊆ (unitDiskOpen : Set ℂ) := by
    rw [coe_unitDiskOpen]
    exact hcb_sub.trans hU_sub
  have hdiff : DiffContOnCl ℂ (TauCeti.HolomorphicFunctions.extend f) (Metric.ball z₀ r) := by
    have hd := (TauCeti.HolomorphicFunctions.differentiableOn_extend f).mono hcb_disk
    refine ⟨hd.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball z₀ hr.ne']
    exact hd.continuousOn
  have hsph_ne : (Metric.sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨w, hw_sph⟩ := hsph_ne
  let ε : ℝ := 2 * ((n : ℝ) + 1 + ‖TauCeti.HolomorphicFunctions.extend f z₀‖)
  have hε_pos : 0 < ε := by positivity
  have hw_ne : TauCeti.HolomorphicFunctions.extend f w ≠
      TauCeti.HolomorphicFunctions.extend f z₀ := by
    intro heq
    have hlt := hsph w hw_sph
    rw [heq, sub_self, norm_zero] at hlt
    linarith
  have hfreq : ∃ᶠ z in 𝓝 z₀,
      TauCeti.HolomorphicFunctions.extend f z ≠
        TauCeti.HolomorphicFunctions.extend f z₀ := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : TauCeti.HolomorphicFunctions.extend f =ᶠ[𝓝 z₀]
        fun _ ↦ TauCeti.HolomorphicFunctions.extend f z₀ :=
      hnot.mono fun z hz ↦ not_ne_iff.mp hz
    have heq_on :=
      ((TauCeti.HolomorphicFunctions.analyticOnNhd_extend
        hcb_disk f).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_closedBall z₀ r).isPreconnected
        (mem_closedBall_self hr.le) hev)
    exact hw_ne (heq_on (Metric.sphere_subset_closedBall hw_sph))
  have hball := hdiff.ball_subset_image_closedBall hr (fun z hz ↦ (hsph z hz).le) hfreq
  have hcov : Metric.closedBall (0 : ℂ) n ⊆
      Metric.ball (TauCeti.HolomorphicFunctions.extend f z₀) (ε / 2) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm]
    have hv_le : ‖v‖ ≤ n := mem_closedBall_zero_iff.mp hv
    have htri : ‖v - TauCeti.HolomorphicFunctions.extend f z₀‖ ≤
        ‖v‖ + ‖TauCeti.HolomorphicFunctions.extend f z₀‖ := norm_sub_le _ _
    have hhalf : ε / 2 = (n : ℝ) + 1 + ‖TauCeti.HolomorphicFunctions.extend f z₀‖ := by
      dsimp [ε]
      ring
    linarith
  exact hcov.trans (hball.trans (Set.image_mono hcb_sub))

private lemma isOpen_openCoverSet {U : Set ℂ} (hU_sub : U ⊆ unitDisk) (n : ℕ) :
    IsOpen (openCoverSet U n) := by
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨z₀, hz₀, r, hr, hcb_sub, hsph⟩
  have hK_cpt : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hK_sub : Metric.closedBall z₀ r ⊆ (unitDiskOpen : Set ℂ) := by
    rw [coe_unitDiskOpen]
    exact hcb_sub.trans hU_sub
  let K : Set unitDiskOpen := (Subtype.val : unitDiskOpen → ℂ) ⁻¹' Metric.closedBall z₀ r
  have hK_sub_cpt : IsCompact K := by
    have himg : (Subtype.val : unitDiskOpen → ℂ) '' K = Metric.closedBall z₀ r := by
      rw [Set.image_preimage_eq_iff]
      intro z hz
      exact ⟨⟨z, hK_sub hz⟩, rfl⟩
    rw [Subtype.isCompact_iff, himg]
    exact hK_cpt
  have hsph_ne : (Metric.sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  have hcont : ContinuousOn
      (fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z -
        TauCeti.HolomorphicFunctions.extend f z₀‖)
      (Metric.sphere z₀ r) := by
    refine continuous_norm.comp_continuousOn ?_
    exact ((TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
      (Metric.sphere_subset_closedBall.trans hK_sub)).sub continuousOn_const
  obtain ⟨w, hw_sph, hw_min⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsph_ne hcont
  let M : ℝ := ‖TauCeti.HolomorphicFunctions.extend f w -
    TauCeti.HolomorphicFunctions.extend f z₀‖
  have hM_gt : 2 * ((n : ℝ) + 1 + ‖TauCeti.HolomorphicFunctions.extend f z₀‖) < M :=
    hsph w hw_sph
  let δ : ℝ := (M - 2 * ((n : ℝ) + 1 + ‖TauCeti.HolomorphicFunctions.extend f z₀‖)) / 5
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  refine Filter.mem_of_superset (mem_nhds_of_isCompact_ball f hK_sub_cpt hδ_pos) ?_
  rintro g hg
  refine ⟨z₀, hz₀, r, hr, hcb_sub, fun z hz ↦ ?_⟩
  have hz_mem : (⟨z, hK_sub (Metric.sphere_subset_closedBall hz)⟩ : unitDiskOpen) ∈ K :=
    Metric.sphere_subset_closedBall hz
  have hz₀_mem : (⟨z₀, hK_sub (Metric.mem_closedBall_self hr.le)⟩ : unitDiskOpen) ∈ K :=
    Metric.mem_closedBall_self hr.le
  have hdz : ‖TauCeti.HolomorphicFunctions.extend g z -
      TauCeti.HolomorphicFunctions.extend f z‖ < δ := hg _ hz_mem
  have hdz₀ : ‖TauCeti.HolomorphicFunctions.extend g z₀ -
      TauCeti.HolomorphicFunctions.extend f z₀‖ < δ := hg _ hz₀_mem
  have hnorm_g : ‖TauCeti.HolomorphicFunctions.extend g z₀‖ ≤
      ‖TauCeti.HolomorphicFunctions.extend f z₀‖ + δ := by
    have htri := norm_sub_le (TauCeti.HolomorphicFunctions.extend g z₀ -
      TauCeti.HolomorphicFunctions.extend f z₀) (-(TauCeti.HolomorphicFunctions.extend f z₀))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    linarith
  have hM_le : M ≤ ‖TauCeti.HolomorphicFunctions.extend f z -
      TauCeti.HolomorphicFunctions.extend f z₀‖ := hw_min hz
  have hdiff_le : ‖TauCeti.HolomorphicFunctions.extend f z -
      TauCeti.HolomorphicFunctions.extend f z₀‖ ≤
      ‖TauCeti.HolomorphicFunctions.extend g z -
        TauCeti.HolomorphicFunctions.extend g z₀‖ +
      ‖TauCeti.HolomorphicFunctions.extend g z -
        TauCeti.HolomorphicFunctions.extend f z‖ +
      ‖TauCeti.HolomorphicFunctions.extend g z₀ -
        TauCeti.HolomorphicFunctions.extend f z₀‖ := by
    have h1 := norm_sub_le (TauCeti.HolomorphicFunctions.extend g z -
      TauCeti.HolomorphicFunctions.extend g z₀) (TauCeti.HolomorphicFunctions.extend g z -
      TauCeti.HolomorphicFunctions.extend f z)
    have h2 : TauCeti.HolomorphicFunctions.extend f z -
        TauCeti.HolomorphicFunctions.extend f z₀ =
        (TauCeti.HolomorphicFunctions.extend g z - TauCeti.HolomorphicFunctions.extend g z₀) -
        (TauCeti.HolomorphicFunctions.extend g z - TauCeti.HolomorphicFunctions.extend f z) +
        (TauCeti.HolomorphicFunctions.extend g z₀ -
          TauCeti.HolomorphicFunctions.extend f z₀) := by ring
    calc ‖TauCeti.HolomorphicFunctions.extend f z - TauCeti.HolomorphicFunctions.extend f z₀‖
        ≤ ‖(TauCeti.HolomorphicFunctions.extend g z - TauCeti.HolomorphicFunctions.extend g z₀) -
            (TauCeti.HolomorphicFunctions.extend g z - TauCeti.HolomorphicFunctions.extend f z)‖ +
          ‖TauCeti.HolomorphicFunctions.extend g z₀ -
            TauCeti.HolomorphicFunctions.extend f z₀‖ := by rw [h2]; exact norm_add_le _ _
      _ ≤ _ := by gcongr
  dsimp [δ] at hnorm_g hdz hdz₀
  linarith

private lemma isPreconnected_compl_union_closedBall
    {ρ r : ℝ} {z₀ : ℂ} (hρ : 0 < ρ) (hr : 0 < r) (hsep : ρ + r < ‖z₀‖) :
    IsPreconnected (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r)ᶜ := by
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsep
    linarith
  have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let u : ℂ := ((‖z₀‖ : ℝ) : ℂ)⁻¹ * z₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  -- Write every point in rotated coordinates via `z ↦ u⁻¹ * z`:
  -- `closedBall 0 ρ` stays fixed and `closedBall z₀ r` becomes `closedBall (‖z₀‖ : ℂ) r`,
  -- separated by the vertical strip `{w | ρ < w.re ∧ w.re < ‖z₀‖ - r}`.
  have hreal_pre : ∀ c : ℝ, ρ + r < c →
      IsPreconnected (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
    intro c hc
    let L : Set ℂ := {z : ℂ | z.re < (ρ + (c - r)) / 2}
    let M : Set ℂ := {z : ℂ | ρ < z.re ∧ z.re < c - r}
    let R : Set ℂ := {z : ℂ | (ρ + (c - r)) / 2 < z.re}
    have hM_sub : M ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
      intro z ⟨hz1, hz2⟩ hmem
      rcases hmem with hz | hz
      · have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
        have hle2 : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
        linarith
      · have hle : c - z.re ≤ ‖z - (c : ℂ)‖ := by
          have := Complex.re_le_norm ((c : ℂ) - z)
          rw [norm_sub_rev] at this
          simpa using this
        have hle2 : ‖z - (c : ℂ)‖ ≤ r := mem_closedBall_iff_norm.mp hz
        linarith
    -- Every point outside `closedBall 0 ρ ∪ closedBall c r` connects via a single vertical ray
    -- or strip to the outer rectangular frame `(H_top ∪ H_bot) ∪ (H_left ∪ H_right)`.
    let B : ℝ := max ρ r
    let H_top : Set ℂ := {z : ℂ | B < z.im}
    let H_bot : Set ℂ := {z : ℂ | z.im < -B}
    let H_left : Set ℂ := {z : ℂ | z.re < -ρ}
    let H_right : Set ℂ := {z : ℂ | c + r < z.re}
    let C : Set ℂ := (H_top ∪ H_bot) ∪ (H_left ∪ H_right)
    have hH_top_sub : H_top ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
      intro z hz hmem
      have hzgt : B < z.im := hz
      have hBρ : ρ ≤ B := le_max_left _ _
      have hBr : r ≤ B := le_max_right _ _
      rcases hmem with h1 | h2
      · have habs := Complex.im_le_norm z
        have hcb := mem_closedBall_zero_iff.mp h1
        linarith
      · have habs := Complex.im_le_norm (z - (c : ℂ))
        have hcb := mem_closedBall_iff_norm.mp h2
        have him : (z - (c : ℂ)).im = z.im := by simp
        rw [him] at habs
        linarith
    have hH_bot_sub : H_bot ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
      intro z hz hmem
      have hzlt : z.im < -B := hz
      have hBρ : ρ ≤ B := le_max_left _ _
      have hBr : r ≤ B := le_max_right _ _
      rcases hmem with h1 | h2
      · have habs := Complex.im_le_norm (-z)
        have hcb := mem_closedBall_zero_iff.mp h1
        rw [Complex.neg_im, norm_neg] at habs
        linarith
      · have habs := Complex.im_le_norm ((c : ℂ) - z)
        have hcb := mem_closedBall_iff_norm.mp h2
        have him : ((c : ℂ) - z).im = -z.im := by simp
        rw [him, norm_sub_rev] at habs
        linarith
    have hH_left_sub : H_left ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
      intro z hz hmem
      have hzlt : z.re < -ρ := hz
      rcases hmem with h1 | h2
      · have hle : (-z).re ≤ ‖-z‖ := Complex.re_le_norm (-z)
        have hcb : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp h1
        rw [Complex.neg_re, norm_neg] at hle
        linarith
      · have hle : ((c : ℂ) - z).re ≤ ‖(c : ℂ) - z‖ := Complex.re_le_norm ((c : ℂ) - z)
        have hcb : ‖z - (c : ℂ)‖ ≤ r := mem_closedBall_iff_norm.mp h2
        have hre : ((c : ℂ) - z).re = c - z.re := by simp
        rw [hre, norm_sub_rev] at hle
        linarith
    have hH_right_sub : H_right ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
      intro z hz hmem
      have hzgt : c + r < z.re := hz
      rcases hmem with h1 | h2
      · have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
        have hcb : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp h1
        linarith
      · have hle : (z - (c : ℂ)).re ≤ ‖z - (c : ℂ)‖ := Complex.re_le_norm (z - (c : ℂ))
        have hcb : ‖z - (c : ℂ)‖ ≤ r := mem_closedBall_iff_norm.mp h2
        have hre : (z - (c : ℂ)).re = z.re - c := by simp
        rw [hre] at hle
        linarith
    have hC_pre : IsPreconnected C := by
      have ht : IsPreconnected H_top := (convex_halfSpace_gt Complex.imLm.isLinear B).isPreconnected
      have hb : IsPreconnected H_bot :=
        (convex_halfSpace_lt Complex.imLm.isLinear (-B)).isPreconnected
      have hl : IsPreconnected H_left :=
        (convex_halfSpace_lt Complex.reLm.isLinear (-ρ)).isPreconnected
      have hr' : IsPreconnected H_right :=
        (convex_halfSpace_gt Complex.reLm.isLinear (c + r)).isPreconnected
      have htl : IsPreconnected (H_top ∪ H_left) :=
        ht.union' ⟨((-ρ - 1 : ℝ) : ℂ) + ((B + 1 : ℝ) : ℂ) * Complex.I,
          by simp [H_top], by simp [H_left]⟩ hl
      have htlb : IsPreconnected ((H_top ∪ H_left) ∪ H_bot) :=
        htl.union' ⟨((-ρ - 1 : ℝ) : ℂ) - ((B + 1 : ℝ) : ℂ) * Complex.I,
          Or.inr (by simp [H_left]), by simp [H_bot]⟩ hb
      have hall : IsPreconnected (((H_top ∪ H_left) ∪ H_bot) ∪ H_right) :=
        htlb.union' ⟨((c + r + 1 : ℝ) : ℂ) + ((B + 1 : ℝ) : ℂ) * Complex.I,
          Or.inl (Or.inl (by simp [H_top])), by simp [H_right]⟩ hr'
      have heq : C = ((H_top ∪ H_left) ∪ H_bot) ∪ H_right := by
        ext z
        simp only [C, mem_union]
        tauto
      rw [heq]
      exact hall
    let p₀ : ℂ := ((B + 1 : ℝ) : ℂ) * Complex.I
    have hp₀_mem : p₀ ∈ C := Or.inl (Or.inl (by simp [p₀, H_top]))
    have hreach : ∀ z ∈ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ,
        ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ (Metric.closedBall (0 : ℂ) ρ ∪
          Metric.closedBall (c : ℂ) r)ᶜ ∧ z ∈ S ∧ p₀ ∈ S := by
      intro z hz
      have hnot1 : ρ < ‖z‖ := by
        by_contra hle
        exact hz (Or.inl (mem_closedBall_zero_iff.mpr (not_lt.mp hle)))
      have hnot2 : r < ‖z - (c : ℂ)‖ := by
        by_contra hle
        exact hz (Or.inr (mem_closedBall_iff_norm.mpr (not_lt.mp hle)))
      by_cases hzC : z ∈ C
      · refine ⟨C, hC_pre, ?_, hzC, hp₀_mem⟩
        rintro w ((hw | hw) | (hw | hw))
        · exact hH_top_sub hw
        · exact hH_bot_sub hw
        · exact hH_left_sub hw
        · exact hH_right_sub hw
      · by_cases hreM : ρ < z.re ∧ z.re < c - r
        · have hM_pre : IsPreconnected M :=
            ((convex_halfSpace_gt Complex.reLm.isLinear ρ).inter
              (convex_halfSpace_lt Complex.reLm.isLinear (c - r))).isPreconnected
          let q : ℂ := (((ρ + (c - r)) / 2 : ℝ) : ℂ) + ((B + 1 : ℝ) : ℂ) * Complex.I
          have hqM : q ∈ M := ⟨by simp [q]; linarith, by simp [q]; linarith⟩
          have hqT : q ∈ H_top := by simp [q, H_top]
          have hC_sub : C ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
            rintro w ((hw | hw) | (hw | hw))
            · exact hH_top_sub hw
            · exact hH_bot_sub hw
            · exact hH_left_sub hw
            · exact hH_right_sub hw
          refine ⟨C ∪ M, hC_pre.union' ⟨q, Or.inl (Or.inl hqT), hqM⟩ hM_pre,
            union_subset hC_sub hM_sub, Or.inr hreM, Or.inl hp₀_mem⟩
        · have hz_not_top : ¬ B < z.im := fun h ↦ hzC (Or.inl (Or.inl h))
          have hz_not_bot : ¬ z.im < -B := fun h ↦ hzC (Or.inl (Or.inr h))
          have hz_not_left : ¬ z.re < -ρ := fun h ↦ hzC (Or.inr (Or.inl h))
          have hz_not_right : ¬ c + r < z.re := fun h ↦ hzC (Or.inr (Or.inr h))
          have him_ne : z.im ≠ 0 := by
            intro him0
            have hnorm1 : ‖z‖ = |z.re| := by
              rw [Complex.norm_eq_sqrt_sq_add_sq, him0, zero_pow two_ne_zero, add_zero,
                Real.sqrt_sq_eq_abs]
            have hnorm2 : ‖z - (c : ℂ)‖ = |z.re - c| := by
              have hre' : (z - (c : ℂ)).re = z.re - c := by simp
              have him' : (z - (c : ℂ)).im = 0 := by simp [him0]
              rw [Complex.norm_eq_sqrt_sq_add_sq, hre', him', zero_pow two_ne_zero, add_zero,
                Real.sqrt_sq_eq_abs]
            rw [hnorm1] at hnot1
            rw [hnorm2] at hnot2
            rcases abs_cases z.re with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases abs_cases (z.re - c) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            simp_all <;> linarith
          have hray_fn : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
              0 < sgn * z.im →
              let Rset : Set ℂ := (fun t : ℝ ↦ z + ((sgn * t : ℝ) : ℂ) * Complex.I) '' Set.Ici 0
              IsPreconnected (C ∪ Rset) ∧
                C ∪ Rset ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ ∧
                z ∈ C ∪ Rset ∧ p₀ ∈ C ∪ Rset := by
            intro sgn hsgn him_pos Rset
            have hR_pre : IsPreconnected Rset := by
              refine (convex_Ici (0 : ℝ)).isPreconnected.image _ ?_
              fun_prop
            have hR_sub : Rset ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
              rintro _ ⟨t, ht, rfl⟩ hmem
              have hw_re : (z + ((sgn * t : ℝ) : ℂ) * Complex.I).re = z.re := by simp
              have hw_im : (z + ((sgn * t : ℝ) : ℂ) * Complex.I).im = z.im + sgn * t := by simp
              have him_sq : z.im ^ 2 ≤ (z.im + sgn * t) ^ 2 := by
                have ht0 : 0 ≤ t := ht
                rcases hsgn with rfl | rfl
                · have hzpos : 0 < z.im := by linarith
                  nlinarith
                · have hzneg : z.im < 0 := by linarith
                  nlinarith
              rcases hmem with h1 | h2
              · have hsq1 : z.re ^ 2 + z.im ^ 2 ≤ (z.re ^ 2 + (z.im + sgn * t) ^ 2) := by linarith
                have hn1 : ‖z‖ ≤ ‖z + ((sgn * t : ℝ) : ℂ) * Complex.I‖ := by
                  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, hw_re, hw_im]
                  exact Real.sqrt_le_sqrt hsq1
                have hn2 : ‖z + ((sgn * t : ℝ) : ℂ) * Complex.I‖ ≤ ρ :=
                  mem_closedBall_zero_iff.mp h1
                linarith
              · have hw_re2 : ((z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)).re = z.re - c := by
                  simp
                have hw_im2 : ((z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)).im =
                    z.im + sgn * t := by simp
                have hsq2 : (z.re - c) ^ 2 + z.im ^ 2 ≤ (z.re - c) ^ 2 + (z.im + sgn * t) ^ 2 := by
                  linarith
                have hn1 : ‖z - (c : ℂ)‖ ≤
                    ‖(z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)‖ := by
                  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
                  have hre_eq : ((z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)).re =
                      (z - (c : ℂ)).re := by simp
                  have him_eq : ((z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)).im =
                      z.im + sgn * t := by simp
                  have him2 : (z - (c : ℂ)).im = z.im := by simp
                  rw [hre_eq, him_eq, him2]
                  exact Real.sqrt_le_sqrt (by linarith)
                have hn2 : ‖(z + ((sgn * t : ℝ) : ℂ) * Complex.I) - (c : ℂ)‖ ≤ r :=
                  mem_closedBall_iff_norm.mp h2
                linarith
            let t₀ : ℝ := B + 1 + |z.im|
            have ht₀_nonneg : 0 ≤ t₀ := by positivity
            have hhit : (C ∩ Rset).Nonempty := by
              refine ⟨z + ((sgn * t₀ : ℝ) : ℂ) * Complex.I, ?_, ⟨t₀, ht₀_nonneg, rfl⟩⟩
              rcases hsgn with rfl | rfl
              · left; left
                simp only [H_top, mem_ofPred_eq, Complex.add_im, Complex.mul_im,
                  Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
                  mul_zero, add_zero, t₀]
                linarith [neg_le_abs z.im]
              · left; right
                simp only [H_bot, mem_ofPred_eq, Complex.add_im, Complex.mul_im,
                  Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
                  mul_zero, add_zero, t₀]
                linarith [le_abs_self z.im]
            have hC_sub : C ⊆ (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ := by
              rintro w ((hw | hw) | (hw | hw))
              · exact hH_top_sub hw
              · exact hH_bot_sub hw
              · exact hH_left_sub hw
              · exact hH_right_sub hw
            exact ⟨hC_pre.union' hhit hR_pre, union_subset hC_sub hR_sub,
              Or.inr ⟨0, le_rfl, by simp⟩, Or.inl hp₀_mem⟩
          rcases lt_or_gt_of_ne him_ne with hneg | hpos
          · refine ⟨_, hray_fn (-1) (Or.inr rfl) ?_⟩
            rw [neg_one_mul]
            exact neg_pos.mpr hneg
          · refine ⟨_, hray_fn 1 (Or.inl rfl) ?_⟩
            rw [one_mul]
            exact hpos
    choose S hS_pre hS_sub hS_mem hS_p₀ using
      fun z : ↥(Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ ↦ hreach z.1 z.2
    have hcomp_eq : (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ =
        ⋃ z : ↥(Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (c : ℂ) r)ᶜ, S z := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨⟨w, hw⟩, hS_mem ⟨w, hw⟩⟩
      · intro hw
        obtain ⟨z, hwz⟩ := mem_iUnion.mp hw
        exact hS_sub z hwz
    rw [hcomp_eq]
    refine isPreconnected_iUnion ⟨p₀, mem_iInter.mpr fun z ↦ hS_p₀ z⟩ hS_pre
  have hrot : (fun w : ℂ ↦ u * w) ''
      (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall (‖z₀‖ : ℂ) r)ᶜ =
      (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r)ᶜ := by
    have hu_ne : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu_norm
      norm_num at hu_norm
    have huz : u * (‖z₀‖ : ℂ) = z₀ := by
      dsimp [u]
      rw [mul_assoc, mul_comm z₀ (‖z₀‖ : ℂ), ← mul_assoc]
      have hne : ((‖z₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      rw [inv_mul_cancel₀ hne, one_mul]
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      apply hy
      rcases hmem with h1 | h2
      · left
        rw [mem_closedBall_zero_iff] at h1 ⊢
        rwa [norm_mul, hu_norm, one_mul] at h1
      · right
        rw [mem_closedBall_iff_norm] at h2 ⊢
        rwa [← huz, ← mul_sub, norm_mul, hu_norm, one_mul] at h2
    · intro hw
      refine ⟨u⁻¹ * w, fun hy ↦ hw ?_, mul_inv_cancel_left₀ hu_ne w⟩
      rcases hy with h1 | h2
      · left
        rw [mem_closedBall_zero_iff] at h1 ⊢
        rwa [norm_mul, norm_inv, hu_norm, inv_one, one_mul] at h1
      · right
        rw [mem_closedBall_iff_norm] at h2 ⊢
        have heq : w - z₀ = u * (u⁻¹ * w - (‖z₀‖ : ℂ)) := by
          rw [mul_sub, mul_inv_cancel_left₀ hu_ne, huz]
        rw [heq, norm_mul, hu_norm, one_mul]
        exact h2
  rw [← hrot]
  exact (hreal_pre ‖z₀‖ hsep).image _ (continuous_const.mul continuous_id).continuousOn

private lemma dense_openCoverSet {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ unitDisk)
    (hU_acc : ((closure U) ∩ unitCircle).Nonempty) (n : ℕ) :
    Dense (openCoverSet U n) := by
  classical
  rw [dense_iff_inter_open]
  intro V hV_open ⟨f, hfV⟩
  obtain ⟨K, hK_cpt, ε, hε_pos, hK_sub⟩ := eventually_mem_nhds_compact_ball f (hV_open.mem_nhds hfV)
  let K_ℂ : Set ℂ := Subtype.val '' K
  have hK_ℂ_cpt : IsCompact K_ℂ := hK_cpt.image continuous_subtype_val
  have hK_ℂ_sub : K_ℂ ⊆ unitDisk := by
    rintro _ ⟨z, _, rfl⟩
    simp [← coe_unitDiskOpen]
  have hK_bd_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ K_ℂ ⊆ Metric.closedBall (0 : ℂ) ρ := by
    rcases K_ℂ.eq_empty_or_nonempty with hEmp | hKne
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [hEmp]
      exact empty_subset _
    · obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        hK_ℂ_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz_lt : ‖z_max‖ < 1 := mem_unitDisk_iff.mp (hK_ℂ_sub hz_max_mem)
      let ρ : ℝ := (‖z_max‖ + 1) / 2
      refine ⟨ρ, by positivity, by dsimp [ρ]; linarith, fun z hz ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have hle : ‖z‖ ≤ ‖z_max‖ := hz_max hz
      dsimp [ρ]
      linarith
  obtain ⟨ρ, hρ_pos, hρ_lt, hK_sub_cb⟩ := hK_bd_ex
  obtain ⟨ζ, hζ_cl, hζ_sph⟩ := hU_acc
  have hζ_norm : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ_sph
  obtain ⟨z₀, hz₀_U, hz₀_dist⟩ := Metric.mem_closure_iff.mp hζ_cl ((1 - ρ) / 2) (by linarith)
  have hz₀_norm_gt : (1 + ρ) / 2 < ‖z₀‖ := by
    rw [dist_eq_norm] at hz₀_dist
    have htri : ‖ζ‖ - ‖z₀‖ ≤ ‖ζ - z₀‖ := norm_sub_norm_le ζ z₀
    linarith
  have hz₀_notin_cb : z₀ ∉ Metric.closedBall (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff]
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
  let r : ℝ := min (r₁ / 2) ((‖z₀‖ - ρ) / 4)
  have hnorm_diff_pos : 0 < (‖z₀‖ - ρ) / 4 := by linarith
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) hnorm_diff_pos
  have hcb_U : Metric.closedBall z₀ r ⊆ U := by
    refine (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))).trans hr₁_sub
  have hsep : ρ + r < ‖z₀‖ := by
    have hr_le : r ≤ (‖z₀‖ - ρ) / 4 := min_le_right _ _
    linarith
  have hL_pre : IsPreconnected (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r)ᶜ :=
    isPreconnected_compl_union_closedBall hρ_pos hr_pos hsep
  have hL_cpt : IsCompact (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r) :=
    (isCompact_closedBall (0 : ℂ) ρ).union (isCompact_closedBall z₀ r)
  have hL_fill : TauCeti.filledHull (Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r) =
      Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r := by
    refine TauCeti.filledHull_eq_self hL_pre ?_
    intro hbd
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
    let M : ℝ := max (max ρ (‖z₀‖ + r)) R + 1
    have hnotin1 : (M : ℂ) ∉ Metric.closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_max_left ρ (‖z₀‖ + r), le_max_left (max ρ (‖z₀‖ + r)) R]
    have hnotin2 : (M : ℂ) ∉ Metric.closedBall z₀ r := by
      rw [mem_closedBall_iff_norm]
      have htri : ‖(M : ℂ)‖ - ‖z₀‖ ≤ ‖(M : ℂ) - z₀‖ := norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
      linarith [le_max_right ρ (‖z₀‖ + r), le_max_left (max ρ (‖z₀‖ + r)) R]
    have hin : (M : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (not_or.mpr ⟨hnotin1, hnotin2⟩)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hin
    linarith [le_max_right (max ρ (‖z₀‖ + r)) R]
  let s_gap : ℝ := (‖z₀‖ - (ρ + r)) / 2
  let ρ' : ℝ := min ((ρ + 1) / 2) (ρ + s_gap)
  let r' : ℝ := r + s_gap
  have hs_gap_pos : 0 < s_gap := by
    dsimp [s_gap]
    linarith
  have hρ_lt_ρ' : ρ < ρ' := lt_min (by linarith) (by linarith)
  have hρ'_lt_1 : ρ' < 1 := (min_le_left _ _).trans_lt (by linarith)
  have hr_lt_r' : r < r' := by
    dsimp [r']
    linarith
  have hr'_pos : 0 < r' := hr_pos.trans hr_lt_r'
  let W₁ : Set ℂ := Metric.ball (0 : ℂ) ρ'
  let W₂ : Set ℂ := Metric.ball z₀ r'
  have hW_disj : Disjoint W₁ W₂ := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    have h1 : ‖z‖ < ρ' := mem_ball_zero_iff.mp hz₁
    have h2 : ‖z - z₀‖ < r' := mem_ball_iff_norm.mp hz₂
    have htri : ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ := by
      simpa [norm_sub_rev] using norm_sub_le z (z - z₀)
    have hρ'_le : ρ' ≤ ρ + s_gap := min_le_right _ _
    dsimp [s_gap, r'] at *
    linarith
  let C_val : ℝ := (2 * ((n : ℝ) + 2) + 1) / r
  have hC_pos : 0 < C_val := by positivity
  let target : ℂ → ℂ := fun z ↦
    if z ∈ W₁ then TauCeti.HolomorphicFunctions.extend f z
    else (C_val : ℂ) * (z - z₀)
  have htarget_diff : DifferentiableOn ℂ target (W₁ ∪ W₂) := by
    intro z hz
    rcases hz with hz₁ | hz₂
    · have hnhds : W₁ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz₁
      have heq : target =ᶠ[𝓝 z] TauCeti.HolomorphicFunctions.extend f :=
        Filter.mem_of_superset hnhds fun w hw ↦ by simp [target, hw]
      have hW₁_sub : W₁ ⊆ (unitDiskOpen : Set ℂ) := fun w hw ↦ by
        rw [coe_unitDiskOpen, mem_unitDisk_iff]
        exact (mem_ball_zero_iff.mp hw).trans hρ'_lt_1
      exact ((TauCeti.HolomorphicFunctions.differentiableOn_extend f).mono hW₁_sub z
        hz₁).differentiableAt (Metric.isOpen_ball.mem_nhds hz₁)
        |>.congr_of_eventuallyEq heq |>.differentiableWithinAt
    · have hnhds : W₂ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz₂
      have heq : target =ᶠ[𝓝 z] fun w : ℂ ↦ (C_val : ℂ) * (w - z₀) :=
        Filter.mem_of_superset hnhds fun w hw ↦ by
          have hnot : w ∉ W₁ := disjoint_left.mp hW_disj.symm hw
          simp [target, hnot]
      exact (((differentiableAt_id.sub_const z₀).const_mul (C_val : ℂ)).congr_of_eventuallyEq
        heq).differentiableWithinAt
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hL_sub_W : Metric.closedBall (0 : ℂ) ρ ∪ Metric.closedBall z₀ r ⊆ W₁ ∪ W₂ :=
    union_subset_union (Metric.closedBall_subset_ball hρ_lt_ρ')
      (Metric.closedBall_subset_ball hr_lt_r')
  obtain ⟨Q, hQ⟩ := Complex.runge_polynomial_approx hL_cpt hL_fill
    (Metric.isOpen_ball.union Metric.isOpen_ball) hL_sub_W htarget_diff hδ_pos
  refine ⟨polynomialOfUnitDisk Q, ?_, ?_⟩
  · refine hK_sub fun z hzK ↦ ?_
    have hz_cb : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ :=
      hK_sub_cb (mem_image_of_mem _ hzK)
    have hz_W₁ : (z : ℂ) ∈ W₁ := Metric.closedBall_subset_ball hρ_lt_ρ' hz_cb
    have htar : target (z : ℂ) = TauCeti.HolomorphicFunctions.extend f (z : ℂ) := by
      simp [target, hz_W₁]
    have hlt := hQ (z : ℂ) (Or.inl hz_cb)
    have hz_disk : (z : ℂ) ∈ unitDisk := by
      simp [← coe_unitDiskOpen]
    rw [extend_polynomialOfUnitDisk Q hz_disk, norm_sub_rev, ← htar]
    exact lt_of_lt_of_le hlt ((min_le_left _ _).trans (by linarith))
  · refine ⟨z₀, hz₀_U, r, hr_pos, hcb_U, fun z hz ↦ ?_⟩
    have hz₀_cb : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr_pos.le
    have hz_cb : z ∈ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall hz
    have hz₀_W₂ : z₀ ∈ W₂ := Metric.mem_ball_self hr'_pos
    have hz_W₂ : z ∈ W₂ := Metric.closedBall_subset_ball hr_lt_r' hz_cb
    have htar0 : target z₀ = 0 := by
      have hnot : z₀ ∉ W₁ := disjoint_left.mp hW_disj.symm hz₀_W₂
      simp [target, hnot]
    have htarz : target z = (C_val : ℂ) * (z - z₀) := by
      have hnot : z ∉ W₁ := disjoint_left.mp hW_disj.symm hz_W₂
      simp [target, hnot]
    have hQ0 : ‖Q.eval z₀‖ < δ := by
      have h := hQ z₀ (Or.inr hz₀_cb)
      simpa [htar0] using h
    have hQz : ‖(C_val : ℂ) * (z - z₀) - Q.eval z‖ < δ := by
      have h := hQ z (Or.inr hz_cb)
      rwa [htarz] at h
    have hnorm_target : ‖(C_val : ℂ) * (z - z₀)‖ = C_val * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        mem_sphere_iff_norm.mp hz]
    have hC_mul_r : C_val * r = 2 * ((n : ℝ) + 2) + 1 := by
      dsimp [C_val]
      field_simp [hr_pos.ne']
    have hz_disk : z ∈ unitDisk := hU_sub (hcb_U hz_cb)
    have hz₀_disk : z₀ ∈ unitDisk := hU_sub hz₀_U
    rw [extend_polynomialOfUnitDisk Q hz_disk, extend_polynomialOfUnitDisk Q hz₀_disk]
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have hnorm_Qz0 : ‖Q.eval z₀‖ ≤ 1 / 4 := hQ0.le.trans hδ_le
    have htri1 : ‖(C_val : ℂ) * (z - z₀)‖ ≤ ‖Q.eval z - Q.eval z₀‖ +
        ‖(C_val : ℂ) * (z - z₀) - Q.eval z‖ + ‖Q.eval z₀‖ := by
      have hdecomp : (C_val : ℂ) * (z - z₀) =
          (Q.eval z - Q.eval z₀ + ((C_val : ℂ) * (z - z₀) - Q.eval z)) + Q.eval z₀ := by ring
      have h1 : ‖(C_val : ℂ) * (z - z₀)‖ ≤
          ‖Q.eval z - Q.eval z₀ + ((C_val : ℂ) * (z - z₀) - Q.eval z)‖ + ‖Q.eval z₀‖ := by
        calc ‖(C_val : ℂ) * (z - z₀)‖
            = ‖(Q.eval z - Q.eval z₀ + ((C_val : ℂ) * (z - z₀) - Q.eval z)) + Q.eval z₀‖ := by
              rw [← hdecomp]
          _ ≤ ‖Q.eval z - Q.eval z₀ + ((C_val : ℂ) * (z - z₀) - Q.eval z)‖ + ‖Q.eval z₀‖ :=
              norm_add_le _ _
      have h2 : ‖Q.eval z - Q.eval z₀ + ((C_val : ℂ) * (z - z₀) - Q.eval z)‖ ≤
          ‖Q.eval z - Q.eval z₀‖ + ‖(C_val : ℂ) * (z - z₀) - Q.eval z‖ :=
        norm_add_le _ _
      linarith
    linarith

/-- **Kahane's theorem** (`prop:Kah`): if `U ⊆ unitDisk` is open and `closure U` meets `unitCircle`,
then for generic `f` in `TauCeti.holomorphicFunctions unitDiskOpen` (a residual set), the image
`TauCeti.HolomorphicFunctions.extend f '' U` equals `Set.univ : Set ℂ`. -/
theorem prop_Kah {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ unitDisk)
    (hU_acc : ((closure U) ∩ unitCircle).Nonempty) :
    let _ : BaireSpace (TauCeti.holomorphicFunctions unitDiskOpen) :=
      baireSpace_holomorphicFunctions
    ∀ᶠ f : TauCeti.holomorphicFunctions unitDiskOpen in
      residual (TauCeti.holomorphicFunctions unitDiskOpen),
      TauCeti.HolomorphicFunctions.extend f '' U = Set.univ := by
  have : BaireSpace (TauCeti.holomorphicFunctions unitDiskOpen) :=
    baireSpace_holomorphicFunctions
  have hres : (⋂ n : ℕ, openCoverSet U n) ∈
      residual (TauCeti.holomorphicFunctions unitDiskOpen) :=
    countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (isOpen_openCoverSet hU_sub n)
        (dense_openCoverSet hU_open hU_sub hU_acc n)
  refine Filter.mem_of_superset hres fun f hf ↦ ?_
  change TauCeti.HolomorphicFunctions.extend f '' U = Set.univ
  rw [Set.eq_univ_iff_forall]
  intro w
  obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
  have hf_n : f ∈ openCoverSet U n := Set.mem_iInter.mp hf n
  exact openCoverSet_subset_image U hU_sub n hf_n (mem_closedBall_zero_iff.mpr hn)

/-! ### Intended-domain non-vacuity witness -/

/-- The finite set `Λ = {0, 1, Complex.I, -1 - Complex.I}` satisfies every hypothesis appearing
in the paper's theorems: it is bounded, nontrivial, $G_\delta$ (closed), not contained in any real
line, and not contained in any closed half-plane `originHalfPlane α`. -/
theorem nonVacuity_triangle_coeffSet :
    let Λ : Set ℂ := {0, 1, Complex.I, -1 - Complex.I}
    Bornology.IsBounded Λ ∧ Λ.Nontrivial ∧ IsGδ Λ ∧
      (¬ ∃ L : Set ℂ, IsRealLine L ∧ Λ ⊆ L) ∧
      (¬ ∃ α : ℝ, Λ ⊆ originHalfPlane α) := by
  intro Λ
  have hfin : Λ.Finite :=
    (((Set.finite_singleton (-1 - Complex.I)).insert Complex.I).insert 1).insert 0
  refine ⟨hfin.isBounded, ⟨0, by simp [Λ], 1, by simp [Λ], zero_ne_one⟩,
    hfin.isClosed.isGδ, ?_, ?_⟩
  · rintro ⟨L, hline, hsub⟩
    rw [isRealLine_def] at hline
    obtain ⟨S, hdim, hSL⟩ := hline
    rw [← hSL] at hsub
    have h0 : (0 : ℂ) ∈ (S : Set ℂ) := hsub (by simp [Λ])
    have h1 : (1 : ℂ) ∈ (S : Set ℂ) := hsub (by simp [Λ])
    have hI : (Complex.I : ℂ) ∈ (S : Set ℂ) := hsub (by simp [Λ])
    have hv1 : (1 : ℂ) ∈ S.direction := by simpa using S.vsub_mem_direction h1 h0
    have hvI : (Complex.I : ℂ) ∈ S.direction := by simpa using S.vsub_mem_direction hI h0
    have hspan : (⊤ : Submodule ℝ ℂ) ≤ S.direction := by
      intro z _
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      rw [hz]
      exact S.direction.add_mem (S.direction.smul_mem z.re hv1) (S.direction.smul_mem z.im hvI)
    have htop : S.direction = ⊤ := top_unique hspan
    rw [htop, finrank_top, Complex.finrank_real_complex] at hdim
    omega
  · rintro ⟨α, hsub⟩
    obtain ⟨r₁, hr₁, θ₁, hθ₁, h1eq⟩ :=
      mem_originHalfPlane_iff.mp (hsub (by simp [Λ] : (1 : ℂ) ∈ Λ))
    obtain ⟨r₂, hr₂, θ₂, hθ₂, hIeq⟩ :=
      mem_originHalfPlane_iff.mp (hsub (by simp [Λ] : (Complex.I : ℂ) ∈ Λ))
    obtain ⟨r₃, hr₃, θ₃, hθ₃, h3eq⟩ :=
      mem_originHalfPlane_iff.mp (hsub (by simp [Λ] : (-1 - Complex.I : ℂ) ∈ Λ))
    let rot : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
    have him_nonneg : ∀ (r : ℝ) (θ : ℝ), 0 ≤ r → θ ∈ Set.Icc α (α + Real.pi) →
        0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * rot).im := by
      intro r θ hr ⟨hαl, hαu⟩
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * rot =
          Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) := by
        dsimp [rot]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_assoc, hexp]
      have hreim : ((r : ℂ) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)).im =
          r * Real.sin (θ - α) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      rw [hreim]
      exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hαl) (by linarith))
    have him1 : 0 ≤ (1 * rot).im := by
      rw [h1eq]
      exact him_nonneg r₁ θ₁ hr₁ hθ₁
    have himI : 0 ≤ (Complex.I * rot).im := by
      rw [hIeq]
      exact him_nonneg r₂ θ₂ hr₂ hθ₂
    have him3 : 0 ≤ ((-1 - Complex.I) * rot).im := by
      rw [h3eq]
      exact him_nonneg r₃ θ₃ hr₃ hθ₃
    have hsum : (1 * rot).im + (Complex.I * rot).im + ((-1 - Complex.I) * rot).im = 0 := by
      have hz : 1 * rot + Complex.I * rot + (-1 - Complex.I) * rot = 0 := by ring
      simpa using congrArg Complex.im hz
    have h1zero : (1 * rot).im = 0 := by linarith
    have hIzero : (Complex.I * rot).im = 0 := by linarith
    have hrot_im : rot.im = 0 := by simpa using h1zero
    have hrot_re : rot.re = 0 := by
      simpa [Complex.I_mul] using hIzero
    have hrot_zero : rot = 0 := Complex.ext hrot_re hrot_im
    exact Complex.exp_ne_zero _ hrot_zero

end Papers.arxiv_2101_08654
