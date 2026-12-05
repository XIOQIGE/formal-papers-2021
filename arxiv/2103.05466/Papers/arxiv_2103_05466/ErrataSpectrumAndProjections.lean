module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2103_05466.ConvexityAndBounds
public import Papers.arxiv_2103_05466.ErrataDimensions
public import Papers.arxiv_2103_05466.Spectrum
public import Papers.arxiv_2103_05466.SpectrumBounds

/-!
# Discrepancy Counterexamples: Spectrum and Orthogonal Projections

Explicit counterexamples and vacuity proofs under standard Lean axioms on genuine Borel probability
measures in `EuclideanSpace ℝ (Fin d)` for discrepancies 7, 8, and 10 in `arXiv:2103.05466v1`
(see `README.md`, `## Formalization Notes`):

- **Discrepancy 7 — Misprinted RHS level sets** (Proposition 4.1 items 6 and 8, lines 836--847):
  for $\mu_1 = \nu_0$, $\gamma = q = e_0 / 2$, $t = 0$, $\delta = 1/10$,
  $A = \mathrm{supp}(\nu_0) \subseteq \underline{K}_\gamma$ has infinite mixed measures while
  $\overline{\mathcal{K}}^\gamma = \emptyset$ has zero gauge measure.
- **Discrepancy 8 — Boundary of slope interval** (`\label{upperbounds}`, Theorem 4.1): for
  $\mu_1 = \nu_0$, `aLowerBound = aUpperBound = 1`, yet $\gamma = e_0$ outside $(1, 1)$ satisfies
  $\dim_\nu(K(\gamma)) = 1 > 0$.
- **Discrepancy 10 — Vacuity and projection failure** (`\label{projectionresult}`, Theorem 5.2): for
  every $q \le 0$, $1 \le B_\xi(q)$ so $B_\xi(q) < 1$ is unsatisfiable; moreover, even when
  $(H_1)$--$(H_3)$ hold for $q = (1/2)$ on a planar line measure $\nu$ in $\mathbb{R}^2$, vertical
  orthogonal projection `planarVerticalProj` collapses $\nu$ to `Measure.dirac 0`, falsifying the
  projected multifractal formalism.

## Main declarations

- `erratum_prop4_1_items6_8_counterexample`
- `erratum_theorem4_1_counterexample`
- `xAxisEmbed`, `xAxisEmbed_def`, `xAxisEmbed_apply`,
  `erratum_theorem5_2_vacuous_hypotheses`, `erratum_theorem5_2_projection_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): lines 836--990,
  1023--1062, and 1119--1155.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466


/-! ### Proposition 4.1 and Theorem 4.1 Counterexamples -/

section SpectrumCounterexamples

/-- Explicit $k = 1, d = 1$ counterexample showing $A \subseteq \underline{K}_\gamma$ with
$0 < \delta \le \langle\gamma, q\rangle + t$ can have
$\mathcal{H}_\xi^{q,t}(A) = \mathcal{P}_\xi^{q,t}(A) = \top$ while the upper level set
$\overline{\mathcal{K}}^\gamma$ is empty and has zero gauge measure. -/
theorem erratum_prop4_1_items6_8_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let γ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let A : Set (EuclideanSpace ℝ (Fin 1)) := ν₀.support
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let t : ℝ := 0
    let δ : ℝ := 1 / 10
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧ IsAhlforsMeasure ν₀ 1 ∧
      (∀ j, 0 ≤ γ.ofLp j) ∧ (∀ j, 0 ≤ q.ofLp j) ∧ 0 < δ ∧ δ ≤ inner ℝ γ q + t ∧
      MeasurableSet A ∧ A ⊆ lowerLevelGe μ ν₀ γ ∧ upperLevelLe μ ν₀ γ = ∅ ∧
      mixedHausdorffMeasure μ ν₀ q t A = ⊤ ∧
      mixedHausdorffMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ) = 0 ∧
      mixedPackingMeasure μ ν₀ q t A = ⊤ ∧
      mixedPackingMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ) = 0 ∧
      ¬ (mixedHausdorffMeasure μ ν₀ q t A ≤
        mixedHausdorffMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ)) ∧
      ¬ (mixedPackingMeasure μ ν₀ q t A ≤
        mixedPackingMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ)) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let γ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let A : Set (EuclideanSpace ℝ (Fin 1)) := ν₀.support
  let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let t : ℝ := 0
  let δ : ℝ := 1 / 10
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hahl.1
  have hγ_nn : ∀ j : Fin 1, 0 ≤ γ.ofLp j := fun j ↦ by fin_cases j; simp [γ]
  have hq_nn : ∀ j : Fin 1, 0 ≤ q.ofLp j := fun j ↦ by fin_cases j; simp [q]
  have hinner : inner ℝ γ q + t = 1 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [γ, q, t]; norm_num
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδ_le : δ ≤ inner ℝ γ q + t := by rw [hinner]; norm_num [δ]
  have hA_sub : A ⊆ lowerLevelGe μ ν₀ γ := fun x hx ↦ by
    refine mem_lowerLevelGe_iff.mpr ⟨mem_commonSupport_iff.mpr ⟨fun _ ↦ hx, hx⟩, fun j ↦ ?_⟩
    fin_cases j
    change ENNReal.ofReal (1 / 2) ≤ relLowerDim ν₀ ν₀ x
    rw [relLowerDim_self hqa hx, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
    norm_num
  have hupper_empty : upperLevelLe μ ν₀ γ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨hx_sup, hle⟩ := mem_upperLevelLe_iff.mp hx
    have hxν : x ∈ ν₀.support := (mem_commonSupport_iff.mp hx_sup).2
    have h0 := hle 0
    change relUpperDim ν₀ ν₀ x ≤ ENNReal.ofReal (1 / 2) at h0
    rw [relUpperDim_self hqa hxν, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)]
      at h0
    norm_num at h0
  have hlt_hdim : (t : EReal) < mixedHausdorffDim μ ν₀ q A := by
    rw [show mixedHausdorffDim μ ν₀ q A =
        mixedHausdorffDim (fun _ : Fin 1 ↦ ν₀) ν₀ q ν₀.support from
      rfl, mixedHausdorffDim_const_support ν₀ hqa q, Fin.sum_univ_one]
    simp only [q, t, PiLp.single_apply, ↓reduceIte, EReal.coe_lt_coe_iff]
    norm_num
  have hlt_pdim : (t : EReal) < mixedPackingDim μ ν₀ q A := by
    rw [show mixedPackingDim μ ν₀ q A =
        mixedPackingDim (fun _ : Fin 1 ↦ ν₀) ν₀ q ν₀.support from
      rfl, mixedPackingDim_const_support ν₀ hqa q, Fin.sum_univ_one]
    simp only [q, t, PiLp.single_apply, ↓reduceIte, EReal.coe_lt_coe_iff]
    norm_num
  have hH_top : mixedHausdorffMeasure μ ν₀ q t A = ⊤ :=
    mixedHausdorffMeasure_eq_top_of_lt_mixedHausdorffDim μ ν₀ q hqa hlt_hdim
  have hH_zero :
      mixedHausdorffMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ) = 0 := by
    rw [hupper_empty, mixedHausdorffMeasure_empty]
  have hP_top : mixedPackingMeasure μ ν₀ q t A = ⊤ :=
    mixedPackingMeasure_eq_top_of_lt_mixedPackingDim μ ν₀ q hqa hlt_pdim
  have hP_zero :
      mixedPackingMeasure μ ν₀ 0 (inner ℝ γ q + t - (1 : ℕ) * δ) (upperLevelLe μ ν₀ γ) = 0 := by
    rw [hupper_empty, mixedPackingMeasure_empty]
  refine ⟨fun _ ↦ hprob, hprob, hahl, hγ_nn, hq_nn, hδ_pos, hδ_le,
    Measure.isClosed_support.measurableSet, hA_sub, hupper_empty,
    hH_top, hH_zero, hP_top, hP_zero, ?_, ?_⟩
  · rw [hH_top, hH_zero]; exact not_le_of_gt ENNReal.zero_lt_top
  · rw [hP_top, hP_zero]; exact not_le_of_gt ENNReal.zero_lt_top

/-- Explicit $k = 1, d = 1$ counterexample showing $K(\gamma)$ at an endpoint $\gamma = e_0$ of the
degenerate open slope interval $(1, 1) = \emptyset$ can still satisfy
$\dim_\nu(K(\gamma)) = \mathrm{Dim}_\nu(K(\gamma)) = 1 > 0$. -/
theorem erratum_theorem4_1_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let γ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧ IsAhlforsMeasure ν₀ 1 ∧
      (∀ j, 0 ≤ γ.ofLp j) ∧
      aLowerBound μ ν₀ = 1 ∧ aUpperBound μ ν₀ = 1 ∧
      ALowerBound μ ν₀ = 1 ∧ AUpperBound μ ν₀ = 1 ∧
      ¬ (aLowerBound μ ν₀ < (γ.ofLp 0 : EReal) ∧ (γ.ofLp 0 : EReal) < aUpperBound μ ν₀) ∧
      nuHausdorffDim ν₀ (relLevelSet μ ν₀ γ) = 1 ∧
      0 < nuHausdorffDim ν₀ (relLevelSet μ ν₀ γ) ∧
      nuPackingDim ν₀ (relLevelSet μ ν₀ γ) = 1 ∧
      0 < nuPackingDim ν₀ (relLevelSet μ ν₀ γ) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let γ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hahl.1
  have hγ_nn : ∀ j : Fin 1, 0 ≤ γ.ofLp j := fun j ↦ by fin_cases j; simp [γ]
  obtain ⟨haL, haU⟩ := aBounds_const_volume_restrict
  have hdim_eq : ∀ q : EuclideanSpace ℝ (Fin 1),
      mixedPackingDim μ ν₀ q (jointSupport μ ν₀) =
        mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) := fun q ↦ by
    have hsup : jointSupport μ ν₀ = ν₀.support := by
      ext x; simp [μ, jointSupport_def, vectorSupport_eq_iUnion]
    rw [hsup, mixedPackingDim_const_support ν₀ hqa q, mixedHausdorffDim_const_support ν₀ hqa q]
  have hAL : ALowerBound μ ν₀ = aLowerBound μ ν₀ := by
    simp only [ALowerBound_def, aLowerBound_def, hdim_eq]
  have hAU : AUpperBound μ ν₀ = aUpperBound μ ν₀ := by
    simp only [AUpperBound_def, aUpperBound_def, hdim_eq]
  have hnot_open :
      ¬ (aLowerBound μ ν₀ < (γ.ofLp 0 : EReal) ∧ (γ.ofLp 0 : EReal) < aUpperBound μ ν₀) := by
    rw [haL]
    rintro ⟨hlt, _⟩
    have h1 : (γ.ofLp 0 : EReal) = 1 := by simp [γ]
    rw [h1] at hlt
    exact lt_irrefl (1 : EReal) hlt
  have hH1 : nuHausdorffDim ν₀ (relLevelSet μ ν₀ γ) = 1 :=
    nuHausdorffDim_relLevelSet_const_volume_restrict_single
  have hP1 : nuPackingDim ν₀ (relLevelSet μ ν₀ γ) = 1 :=
    nuPackingDim_relLevelSet_const_volume_restrict_single
  have h01 : (0 : EReal) < 1 := by
    rw [← EReal.coe_zero, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  refine ⟨fun _ ↦ hprob, hprob, hahl, hγ_nn, haL, haU, hAL.trans haL, hAU.trans haU,
    hnot_open, hH1, hH1 ▸ h01, hP1, hP1 ▸ h01⟩

end SpectrumCounterexamples

/-! ### Theorem 5.2 Vacuity and Orthogonal Collapse -/

section ProjectionCounterexamples

/-- Universal vacuity proof: for every quasi-Ahlfors probability gauge $\nu$ and $q \le 0$,
$1 \le B_\xi(q)$, so the hypothesis $B_\xi(q) < 1$ is unsatisfiable. -/
theorem erratum_theorem5_2_vacuous_hypotheses {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0) :
    (1 : EReal) ≤ mixedPackingDim μ ν q (jointSupport μ ν) ∧
      ¬ (mixedPackingDim μ ν q (jointSupport μ ν) < 1) := by
  have hle : (1 : EReal) ≤ mixedPackingDim μ ν q (jointSupport μ ν) := by
    calc (1 : EReal) = mixedPackingDim μ ν 0 ν.support := (mixedPackingDim_zero_support μ ν hν).symm
      _ ≤ mixedPackingDim μ ν 0 (jointSupport μ ν) :=
          mixedPackingDim_mono_set μ ν 0 fun _ hx ↦ Or.inr hx
      _ ≤ mixedPackingDim μ ν q (jointSupport μ ν) :=
          mixedPackingDim_anti_q μ ν hq (jointSupport μ ν)
  exact ⟨hle, fun hlt ↦ hlt.not_ge hle⟩

/-- Linear isometry embedding `EuclideanSpace ℝ (Fin 1)` onto the first coordinate axis in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def xAxisEmbed : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul]
  norm_map' x := by
    change ‖x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ‖x‖
    have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

/-- Definitional unfolding of `xAxisEmbed`. -/
theorem xAxisEmbed_def (x : EuclideanSpace ℝ (Fin 1)) :
    xAxisEmbed x = x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- Evaluation lemma for `xAxisEmbed`. -/
@[simp, grind =]
theorem xAxisEmbed_apply (x : EuclideanSpace ℝ (Fin 1)) :
    xAxisEmbed x = x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

private lemma planarVerticalProj_xAxisEmbed (x : EuclideanSpace ℝ (Fin 1)) :
    planarVerticalProj (xAxisEmbed x) = 0 := by
  rw [← MeasureTheory.orthComplProjEquiv_stdCoordProj_two_one,
    MeasureTheory.coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply]
  apply WithLp.ofLp_injective 2
  ext i
  rw [WithLp.ofLp_sub, Pi.sub_apply, MeasureTheory.stdCoordProj_apply_ofLp]
  fin_cases i <;> simp [xAxisEmbed_apply]

private lemma nuPackingDim_singleton_eq_zero {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hν : IsAhlforsMeasure ν α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    nuPackingDim ν ({x₀} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hge : (0 : EReal) ≤ nuPackingDim ν {x₀} :=
    zero_le_nuPackingDim_of_nonempty ν hν.1 (singleton_nonempty x₀)
  refine le_antisymm ?_ hge
  refine (mixedPackingDim_le_mixedPackingPreDim Fin.elim0 ν 0 {x₀}).trans ?_
  rw [mixedPackingPreDim_def]
  refine le_of_not_gt fun hgt ↦ ?_
  obtain ⟨t, ht0, hlt_d⟩ : ∃ t : ℝ, 0 < t ∧ (t : EReal) <
      sInf (((↑) : ℝ → EReal) '' {u : ℝ | mixedPackingPre Fin.elim0 ν 0 u {x₀} = 0}) := by
    generalize hs : sInf (((↑) : ℝ → EReal) '' {u : ℝ | mixedPackingPre Fin.elim0 ν 0 u {x₀} = 0}) =
      d₀ at hgt
    induction d₀ using EReal.rec with
    | bot => simp at hgt
    | coe y =>
      have hy : 0 < y := by simpa [← EReal.coe_zero, EReal.coe_lt_coe_iff] using hgt
      exact ⟨y / 2, half_pos hy, by simp [EReal.coe_lt_coe_iff, hy]⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  have hpre0 : mixedPackingPre Fin.elim0 ν 0 t {x₀} = 0 := by
    obtain ⟨M, hM, δ, hδ, hball⟩ := hν.1.exists_bound_ball
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) zero_le
    rw [zero_add]
    have hα : 0 < α := hν.1.alpha_pos
    let c : ℝ := ((η : ℝ) / (2 * M ^ t)) ^ (1 / (α * t))
    have hc : 0 < c := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hη)
      (mul_pos two_pos (Real.rpow_pos_of_pos hM t))) _
    let ε : ℝ := min δ c
    have hε : 0 < ε := lt_min hδ hc
    refine (mixedPackingPre_le_mixedPackingPreAux Fin.elim0 ν 0 t hε {x₀}).trans ?_
    refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have hS_sub : S = {i₀} := eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj ↦ by
      by_contra hne
      have hdisj := hp.2 hj hi₀ hne
      have hxj : x j = x₀ := mem_singleton_iff.mp (hp.1 j hj).1
      have hxi : x i₀ = x₀ := mem_singleton_iff.mp (hp.1 i₀ hi₀).1
      have h0j : x₀ ∈ ball (x j) (r j) := by rw [hxj, mem_ball, dist_self]; exact (hp.1 j hj).2.1
      have h0i : x₀ ∈ ball (x i₀) (r i₀) := by
        rw [hxi, mem_ball, dist_self]; exact (hp.1 i₀ hi₀).2.1
      exact disjoint_left.mp hdisj h0j h0i⟩
    subst hS_sub
    rw [tsum_eq_single ⟨i₀, mem_singleton i₀⟩ fun j hj ↦
        (hj (Subtype.ext (mem_singleton_iff.mp j.2))).elim,
      mixedBallWeight_zero_q]
    have hr_pos : 0 < r i₀ := (hp.1 i₀ (mem_singleton i₀)).2.1
    have h2r_lt : 2 * r i₀ < ε := (hp.1 i₀ (mem_singleton i₀)).2.2
    have hν_le : ν (ball (x i₀) (r i₀)) ≤ ENNReal.ofReal (M * ε ^ α) := by
      calc ν (ball (x i₀) (r i₀))
          ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * r i₀) ^ α :=
            hball (x i₀) (r i₀) hr_pos (h2r_lt.trans_le (min_le_left δ c))
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal ε ^ α :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2r_lt.le) hα.le)
        _ = ENNReal.ofReal (M * ε ^ α) := by
            rw [ENNReal.ofReal_rpow_of_pos hε, ← ENNReal.ofReal_mul hM.le]
    have hpow_le : (ν (ball (x i₀) (r i₀))) ^ t ≤ ENNReal.ofReal ((M * ε ^ α) ^ t) :=
      (ENNReal.rpow_le_rpow hν_le ht0.le).trans_eq
        (ENNReal.ofReal_rpow_of_pos (mul_pos hM (Real.rpow_pos_of_pos hε α)))
    have hreal_lt : (M * ε ^ α) ^ t < (η : ℝ) := by
      have hε_c : ε ≤ c := min_le_right δ c
      have hpow1 : (M * ε ^ α) ^ t ≤ (M * c ^ α) ^ t := Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hε_c hα.le) hM.le) ht0.le
      have hpow2 : (M * c ^ α) ^ t = (η : ℝ) / 2 := by
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hc.le α), ← Real.rpow_mul hc.le]
        dsimp [c]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (mul_pos hα ht0).ne',
          Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hM t).ne']
      linarith [NNReal.coe_pos.mpr hη]
    exact hpow_le.trans ((ENNReal.ofReal_le_ofReal hreal_lt.le).trans_eq ENNReal.ofReal_coe_nnreal)
  exact hlt_d.not_ge (sInf_le ⟨t, hpre0, rfl⟩)

/-- Explicit counterexample in $\mathbb{R}^2$ showing that even when $(H_1)$--$(H_3)$ all hold at
$q = (1/2)$ on a compactly supported Ahlfors $1$-regular planar line measure $\nu$, the orthogonal
projection `planarVerticalProj` in `projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1` collapses
$\nu$ to `Measure.dirac 0`, falsifying both the projected level-set dimension equalities and
quasi-Ahlfors regularity of the projected measure. -/
theorem erratum_theorem5_2_projection_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ν₀.map xAxisEmbed.toContinuousLinearMap
    let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let B : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal
    let ν_P : Measure (EuclideanSpace ℝ (Fin 2)) := ν.map planarVerticalProj
    let μ_P : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν_P
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν ∧
      IsAhlforsMeasure ν 1 ∧ IsDoublingMeasure ν ∧
      vectorSupport μ = ν.support ∧ IsCompact ν.support ∧
      0 < mixedHausdorffMeasure μ ν q
        (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν) ∧
      mixedPackingDim μ ν q (jointSupport μ ν) < 1 ∧
      DifferentiableAt ℝ B q ∧
      planarVerticalProj ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ∧
      (orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = planarVerticalProj ∧
      ν_P = Measure.dirac 0 ∧ (∀ α : ℝ, ¬ IsQuasiAhlforsMeasure ν_P α) ∧
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) (-gradient B q) = 1 ∧
      nuHausdorffDim ν (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ ∧
      nuPackingDim ν (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ ∧
      nuHausdorffDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ ∧
      nuPackingDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ ∧
      nuHausdorffDim ν (exactLevelSet μ_P ν_P (-gradient B q)) <
        legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) (-gradient B q) ∧
      nuHausdorffDim ν (exactLevelSet μ_P ν_P (-gradient B q)) ≠ 1 ∧
      nuPackingDim ν (exactLevelSet μ_P ν_P (-gradient B q)) ≠ 1 ∧
      nuHausdorffDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) ≠ 1 ∧
      nuPackingDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) ≠ 1 ∧
      nuHausdorffDim ν ν_P.support = 0 ∧ nuPackingDim ν ν_P.support = 0 ∧
      nuHausdorffDim ν_P ν_P.support = ⊤ := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ν₀.map xAxisEmbed.toContinuousLinearMap
  let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν
  let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let B : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal
  let ν_P : Measure (EuclideanSpace ℝ (Fin 2)) := ν.map planarVerticalProj
  let μ_P : Fin 1 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν_P
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl_ν₀ : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      xAxisEmbed.toContinuousLinearMap.continuous.measurable.aemeasurable).mpr inferInstance
  have hsup_ν₀ : ν₀.support = closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
    support_volume_restrict_closedBall_fin1 0 (by norm_num)
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    xAxisEmbed '' closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)).image xAxisEmbed.continuous
  have hsup_ν : ν.support = K₂ := by
    refine subset_antisymm ?_ ?_
    · intro y hy; by_contra hyK
      have h0 : ν K₂ᶜ = 0 := by
        change ν₀.map xAxisEmbed K₂ᶜ = 0
        rw [Measure.map_apply xAxisEmbed.continuous.measurable
          hK₂_comp.isClosed.measurableSet.compl]
        have hsub : xAxisEmbed ⁻¹' K₂ᶜ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))ᶜ :=
          fun x hx hxK ↦ hx (mem_image_of_mem xAxisEmbed hxK)
        have h0' : ν₀ (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))ᶜ = 0 := by
          dsimp [ν₀]; rw [Measure.restrict_apply' measurableSet_closedBall, compl_inter_self,
            measure_empty]
        exact measure_mono_null hsub h0'
      exact ((Measure.mem_support_iff_forall y).mp hy K₂ᶜ
        (hK₂_comp.isClosed.isOpen_compl.mem_nhds hyK)).ne' h0
    · rintro _ ⟨x, hx, rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro U hUx
      obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hUx
      have hpre_open : IsOpen (xAxisEmbed ⁻¹' V) := hVopen.preimage xAxisEmbed.continuous
      have hx_pre : x ∈ xAxisEmbed ⁻¹' V := hxV
      have hν₀_pos : 0 < ν₀ (xAxisEmbed ⁻¹' V) :=
        (Measure.mem_support_iff_forall x).mp (hsup_ν₀ ▸ hx) _ (hpre_open.mem_nhds hx_pre)
      have hνV : ν V = ν₀ (xAxisEmbed ⁻¹' V) := by
        change ν₀.map xAxisEmbed V = ν₀ (xAxisEmbed ⁻¹' V)
        exact Measure.map_apply xAxisEmbed.continuous.measurable hVopen.measurableSet
      exact pos_iff_ne_zero.mpr fun hU0 ↦ hν₀_pos.ne' (hνV ▸ measure_mono_null hVU hU0)
  have hahl_ν : IsAhlforsMeasure ν 1 := by
    have hqa : IsQuasiAhlforsMeasure ν 1 := by
      obtain ⟨_, M₀, hM₀, δ₀, hδ₀, hbd₀⟩ := hahl_ν₀.1
      refine ⟨zero_lt_one, M₀, hM₀, δ₀, hδ₀, fun U hU ↦ ?_⟩
      have hdiam_pre : Metric.ediam (xAxisEmbed ⁻¹' closure U) ≤ Metric.ediam U := by
        rw [← Metric.ediam_closure (s := U)]
        exact Metric.ediam_le fun x hx y hy ↦
          (xAxisEmbed.edist_map x y) ▸ Metric.edist_le_ediam_of_mem hx hy
      have hmap : ν (closure U) = ν₀ (xAxisEmbed ⁻¹' closure U) := by
        change ν₀.map xAxisEmbed (closure U) = _
        exact Measure.map_apply xAxisEmbed.continuous.measurable isClosed_closure.measurableSet
      calc ν U ≤ ν (closure U) := measure_mono subset_closure
        _ = ν₀ (xAxisEmbed ⁻¹' closure U) := hmap
        _ ≤ ENNReal.ofReal M₀ * (Metric.ediam (xAxisEmbed ⁻¹' closure U)) ^ (1 : ℝ) :=
            hbd₀ _ (hdiam_pre.trans_lt hU)
        _ ≤ ENNReal.ofReal M₀ * (Metric.ediam U) ^ (1 : ℝ) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdiam_pre zero_le_one)
    obtain ⟨_, c₀, hc₀, δ₀, hδ₀, hlow₀⟩ := hahl_ν₀
    refine ⟨hqa, c₀, hc₀, δ₀, hδ₀, fun y hy r hr hrδ ↦ ?_⟩
    rw [hsup_ν] at hy; rcases hy with ⟨x, hx, rfl⟩
    have hpre_ball : xAxisEmbed ⁻¹' ball (xAxisEmbed x) r = ball x r := by
      ext z; simp only [mem_preimage, mem_ball]; rw [xAxisEmbed.dist_map]
    have hmap : ν (ball (xAxisEmbed x) r) = ν₀ (ball x r) := by
      change ν₀.map xAxisEmbed (ball (xAxisEmbed x) r) = _
      rw [Measure.map_apply xAxisEmbed.continuous.measurable measurableSet_ball, hpre_ball]
    exact hmap ▸ hlow₀ x (hsup_ν₀ ▸ hx) r hr hrδ
  have hsup_eq : vectorSupport μ = ν.support := by
    ext x; simp [μ, vectorSupport_eq_iUnion]
  have hjoint : jointSupport μ ν = ν.support := by rw [jointSupport_def, hsup_eq, union_self]
  have hcomp_ν : IsCompact ν.support := hsup_ν ▸ hK₂_comp
  have hB_eq : ∀ p : EuclideanSpace ℝ (Fin 1), B p = 1 - p.ofLp 0 := fun p ↦ by
    dsimp [B]
    rw [hjoint, mixedPackingDim_const_support ν hahl_ν.1 p, Fin.sum_univ_one, EReal.toReal_coe]
  have hB_dim : mixedPackingDim μ ν q (jointSupport μ ν) = ((1 / 2 : ℝ) : EReal) := by
    rw [hjoint, mixedPackingDim_const_support ν hahl_ν.1 q, Fin.sum_univ_one]
    simp only [q, PiLp.single_apply, ↓reduceIte]; norm_num
  have hH₂ : mixedPackingDim μ ν q (jointSupport μ ν) < 1 := by
    rw [hB_dim, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  have hH₁ : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν) := by
    rw [hB_dim, EReal.toReal_coe, hjoint]
    have hwt_eq : ∀ x r, mixedBallWeight μ ν q (1 / 2) x r = mixedBallWeight μ ν 0 1 x r :=
      fun x r ↦ by
      rw [mixedBallWeight_single, mixedBallWeight_zero_q]
      change (ν (ball x r)) ^ (1 / 2 : ℝ) * (ν (ball x r)) ^ (1 / 2 : ℝ) = (ν (ball x r)) ^ (1 : ℝ)
      rcases eq_or_ne (ν (ball x r)) 0 with h0 | hne0
      · simp [h0]
      · have htop : ν (ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
        rw [← ENNReal.rpow_add (1 / 2) (1 / 2) hne0 htop, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    have hmeas_eq : mixedHausdorffMeasure μ ν q (1 / 2) ν.support =
        mixedHausdorffMeasure μ ν 0 1 ν.support := by
      simp only [mixedHausdorffMeasure_def, mixedHausdorffPre_def, mixedHausdorffPreAux_def, hwt_eq]
    rw [hmeas_eq]
    exact zero_lt_one.trans_le (one_le_mixedHausdorffMeasure_zero_support μ ν le_rfl)
  have hgrad : HasGradientAt B (-EuclideanSpace.single 0 (1 : ℝ)) q := by
    rw [hasGradientAt_iff_isLittleO]
    have hzero : (fun p' : EuclideanSpace ℝ (Fin 1) ↦
        B p' - B q - inner ℝ (-EuclideanSpace.single 0 (1 : ℝ)) (p' - q)) = 0 := by
      funext p'
      rw [hB_eq p', hB_eq q, inner_neg_left, EuclideanSpace.inner_single_left]
      simp [PiLp.sub_apply]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have hdiff : DifferentiableAt ℝ B q := hgrad.differentiableAt
  have hneg_grad : -gradient B q = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [hgrad.gradient, neg_neg]
  have hν_P_eq : ν_P = Measure.dirac 0 := by
    dsimp [ν_P, ν]
    rw [Measure.map_map planarVerticalProj.continuous.measurable xAxisEmbed.continuous.measurable]
    have hcomp : (planarVerticalProj ∘ xAxisEmbed) = fun _ ↦ 0 :=
      funext planarVerticalProj_xAxisEmbed
    rw [hcomp, Measure.map_const, measure_univ, one_smul]
  have hnot_qa : ∀ α : ℝ, ¬ IsQuasiAhlforsMeasure ν_P α := fun α hqa ↦ by
    have h0 := hqa.measure_singleton_eq_zero 0
    rw [hν_P_eq, Measure.dirac_apply_of_mem (mem_singleton 0)] at h0
    exact one_ne_zero h0
  have hleg :
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) (-gradient B q) = 1 := by
    rw [hneg_grad, legendreConj_def]
    simp_rw [show ∀ p : EuclideanSpace ℝ (Fin 1),
        ((inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) p : ℝ) : EReal) +
          mixedPackingDim μ ν p (jointSupport μ ν) = (1 : EReal) from fun p ↦ by
      rw [hjoint, mixedPackingDim_const_support ν hahl_ν.1 p, Fin.sum_univ_one,
        EuclideanSpace.inner_single_left, ← EReal.coe_add, ← EReal.coe_one]
      congr 1; simp]
    exact ciInf_const
  have hdirac_sup : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).support = {0} := by
    ext y; rw [Measure.mem_support_iff_forall, mem_singleton_iff]
    constructor
    · intro hy; by_contra hne
      have h0 : Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) ({0}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl]
        simp
      exact (hy ({0}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne' h0
    · rintro rfl U hU
      rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      exact zero_lt_one
  have hexact_empty : exactLevelSet μ_P ν_P (-gradient B q) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨hy_sup, hγ⟩ := mem_exactLevelSet_iff.mp hy
    have hy0 : y = 0 := by
      have hy_supp : y ∈ ν_P.support := (mem_commonSupport_iff.mp hy_sup).2
      rwa [hν_P_eq, hdirac_sup, mem_singleton_iff] at hy_supp
    subst hy0
    have hrat0 : ∀ᶠ r : ℝ in 𝓝[>] 0, relDimRatio (μ_P 0) ν_P 0 r = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have h1 : ν_P (ball 0 r) = 1 := by
        rw [hν_P_eq, Measure.dirac_apply_of_mem (Metric.mem_ball_self hr)]
      dsimp [μ_P]
      rw [relDimRatio_def, h1, ite_eq_right one_ne_zero, ite_eq_right ENNReal.one_ne_top,
        ite_eq_left (Or.inr le_rfl)]
    have hlow0 : relLowerDim (μ_P 0) ν_P 0 = 0 := by
      rw [relLowerDim_def, Filter.liminf_congr hrat0, Filter.liminf_const]
    have h0 := (hγ 0).1
    rw [hlow0, hneg_grad] at h0
    simp only [PiLp.single_apply, ↓reduceIte, ENNReal.ofReal_one] at h0
    exact zero_ne_one h0
  have hdim_bot : nuHausdorffDim ν (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ := by
    rw [hexact_empty, nuHausdorffDim_def, mixedHausdorffDim_empty]
  have hdim_pbot : nuPackingDim ν (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ := by
    rw [hexact_empty, nuPackingDim_def, mixedPackingDim_empty]
  have hdim_P_bot : nuHausdorffDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ := by
    rw [hexact_empty, nuHausdorffDim_def, mixedHausdorffDim_empty]
  have hdim_P_pbot : nuPackingDim ν_P (exactLevelSet μ_P ν_P (-gradient B q)) = ⊥ := by
    rw [hexact_empty, nuPackingDim_def, mixedPackingDim_empty]
  have hbot_ne1 : (⊥ : EReal) ≠ 1 := EReal.bot_ne_coe 1
  have hsup_P : ν_P.support = {0} := by rw [hν_P_eq, hdirac_sup]
  have hP_sing : nuPackingDim ν ν_P.support = 0 := by
    rw [hsup_P]; exact nuPackingDim_singleton_eq_zero ν hahl_ν 0
  have hH_sing : nuHausdorffDim ν ν_P.support = 0 := by
    refine le_antisymm ((mixedHausdorffDim_le_mixedPackingDim Fin.elim0 ν 0 _).trans_eq hP_sing) ?_
    rw [hsup_P]
    exact zero_le_nuHausdorffDim_of_nonempty ν hahl_ν.1 (singleton_nonempty 0)
  have hH_P_top : nuHausdorffDim ν_P ν_P.support = ⊤ := by
    rw [hsup_P, nuHausdorffDim_def, mixedHausdorffDim_def]
    have hne0 : ∀ t : ℝ, mixedHausdorffMeasure Fin.elim0 ν_P 0 t {0} ≠ 0 := fun t ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ mixedHausdorffPreAux Fin.elim0 ν_P 0 t 1 {0} := by
        refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
        obtain ⟨i, hiS, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton 0))
        obtain ⟨hxi, hri_pos, _⟩ := hc.1 i hiS
        have hxi0 : x i = 0 := mem_singleton_iff.mp hxi
        have hwt1 : mixedBallWeight Fin.elim0 ν_P 0 t (x i) (r i) = 1 := by
          rw [mixedBallWeight_zero_q, hxi0, hν_P_eq,
            Measure.dirac_apply_of_mem (Metric.mem_ball_self hri_pos), ENNReal.one_rpow]
        exact hwt1 ▸ le_tsum (fun j : ↥S ↦ mixedBallWeight Fin.elim0 ν_P 0 t (x j.1) (r j.1))
          ⟨i, hiS⟩
      have hle := h1.trans ((mixedHausdorffPreAux_le_mixedHausdorffPre Fin.elim0 ν_P 0 t zero_lt_one
        {0}).trans (mixedHausdorffPre_le_mixedHausdorffMeasure Fin.elim0 ν_P 0 t {0}))
      exact (zero_lt_one.trans_le hle).ne'
    have hemp : {t : ℝ | mixedHausdorffMeasure Fin.elim0 ν_P 0 t {0} = 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht ↦ hne0 t ht
    rw [hemp, image_empty, sInf_empty]
  exact ⟨fun _ ↦ hprob_ν, hprob_ν, hahl_ν, hahl_ν.isDoublingMeasure, hsup_eq, hcomp_ν, hH₁, hH₂,
    hdiff, planarVerticalProj_mem_and_tilt_eq_two.1, orthComplProjEquiv_stdCoordProj_two_one,
    hν_P_eq, hnot_qa, hleg, hdim_bot, hdim_pbot, hdim_P_bot, hdim_P_pbot,
    hdim_bot ▸ hleg ▸ EReal.bot_lt_coe 1, hdim_bot ▸ hbot_ne1, hdim_pbot ▸ hbot_ne1,
    hdim_P_bot ▸ hbot_ne1, hdim_P_pbot ▸ hbot_ne1, hH_sing, hP_sing, hH_P_top⟩

end ProjectionCounterexamples

end Papers.arxiv_2103_05466
