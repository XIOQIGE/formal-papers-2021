module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05169.Convergence
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

/-!
# $\Gamma$-Convergence and Strong Resolvent Convergence (`arXiv:2105.05169`, §6.2)

Second half of Section 6 (`main.tex:690–778`, Definitions 6.3–6.4, the extended-real energy
functional $F_{\kappa,\theta}$, and Proposition 6.5) from Ait Oussaid, Akhlil, Ben Aadi, and
El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `IsGammaConvergent`, `isGammaConvergent_iff_tendstoGamma` (Definition 6.3).
* `energyFunctional`, `energyFunctional_of_mem`, `energyFunctional_of_notMem` (`main.tex:715–723`).
* `TendstoGammaMeasures`, `tendstoGammaMeasures_iff_tendstoGamma` (Definition 6.4).
* `proposition_6_5_gamma_resolvent_convergence`,
  `proposition_6_5_gamma_semigroup_convergence` (Proposition 6.5).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 6 (cont.): $\gamma$-Convergence of Measures (`main.tex:690–778`) -/

section GammaConvergenceSection

/-- Definition 6.3 (`main.tex:690–702`): sequential $\Gamma$-convergence on a metric space $X$ of a
sequence of extended-real functionals $F_n : X \to \overline{\mathbb{R}}$ to
$F_{\mathrm{lim}} : X \to \overline{\mathbb{R}}$ (using codomain `EReal` so extended-real energy
functionals taking $+\infty$ outside their form domains are faithfully represented). -/
def IsGammaConvergent {X : Type*} [MetricSpace X]
    (F : ℕ → X → EReal) (F_lim : X → EReal) : Prop :=
  (∀ (u : X) (us : ℕ → X), Tendsto us atTop (𝓝 u) →
    F_lim u ≤ liminf (fun n ↦ F n (us n)) atTop) ∧
  (∀ u : X, ∃ us : ℕ → X, Tendsto us atTop (𝓝 u) ∧
    F_lim u = limsup (fun n ↦ F n (us n)) atTop)

/-- Sequential `IsGammaConvergent` (with equality on recovery sequences, `main.tex:699`) is
equivalent to `TauCeti.TendstoGamma` (with `≤` on recovery sequences). -/
theorem isGammaConvergent_iff_tendstoGamma {X : Type*} [MetricSpace X]
    (F : ℕ → X → EReal) (F_lim : X → EReal) :
    IsGammaConvergent F F_lim ↔ TauCeti.TendstoGamma F F_lim := by
  refine ⟨fun ⟨hli, hrec⟩ ↦ ⟨fun u us hus ↦ hli u us hus, fun u ↦ ?_⟩,
    fun h ↦ ⟨fun u us hus ↦ h.le_liminf hus, fun u ↦ ?_⟩⟩
  · obtain ⟨us, hus, heq⟩ := hrec u
    exact ⟨us, hus, heq.symm.le⟩
  · obtain ⟨us, hus, hle⟩ := h.exists_tendsto_limsup_le u
    exact ⟨us, hus, le_antisymm ((h.le_liminf hus).trans liminf_le_limsup) hle⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-real energy functional $F_{\kappa, \theta} : L^2(\Omega) \to \overline{\mathbb{R}}$
(`main.tex:715–723`): equals $\overline{\mathcal{E}}_{\kappa,\theta}(u, u)$ for
$u \in D(\overline{\mathcal{E}}_{\kappa,\theta})$ and $+\infty$ (`⊤`) otherwise. -/
def energyFunctional (Ω : Opens E) (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) (u : L2Omega Ω) : EReal :=
  by
    classical
    exact if hu : u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain then
      (((nonlocalRobinClosedForm Ω κ θ hsym hadm).form ⟨u, hu⟩ ⟨u, hu⟩ : ℝ) : EReal)
    else ⊤

theorem energyFunctional_of_mem {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u : L2Omega Ω}
    (hu : u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain) :
    energyFunctional Ω κ θ hsym hadm u =
      (((nonlocalRobinClosedForm Ω κ θ hsym hadm).form ⟨u, hu⟩ ⟨u, hu⟩ : ℝ) : EReal) := by
  unfold energyFunctional
  split
  · rfl
  · next h => exact absurd hu h

theorem energyFunctional_of_notMem {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u : L2Omega Ω}
    (hu : u ∉ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain) :
    energyFunctional Ω κ θ hsym hadm u = ⊤ := by
  unfold energyFunctional
  split
  · next h => exact absurd h hu
  · rfl

/-- Definition 6.4 (`main.tex:726–728`): a sequence of admissible measure pairs
$(\kappa_n, \theta_n)$ $\gamma$-converges to $(\kappa, \theta)$ if $F_{\kappa_n, \theta_n}$
$\Gamma$-converges to $F_{\kappa, \theta}$ in $L^2(\Omega)$. -/
def TendstoGammaMeasures (Ω : Opens E)
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) : Prop :=
  IsGammaConvergent
    (fun n ↦ energyFunctional Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
    (energyFunctional Ω κ θ hsym hadm)

theorem tendstoGammaMeasures_iff_tendstoGamma (Ω : Opens E)
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    TendstoGammaMeasures Ω κs θs hsym_n hadm_n κ θ hsym hadm ↔
      TauCeti.TendstoGamma
        (fun n ↦ energyFunctional Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
        (energyFunctional Ω κ θ hsym hadm) :=
  isGammaConvergent_iff_tendstoGamma _ _

private lemma totallyBounded_range_of_w1p_and_ae_le {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {u : ℕ → L2Omega Ω} {w : ℕ → W1p volume Ω 2} {R M : ℝ} (hM : 0 < M)
    (hw_val : ∀ n, W1p.value (w n) = u n) (hw_norm : ∀ n, ‖w n‖ ≤ R)
    (hu_bdd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u n x| ≤ M) :
    TotallyBounded (Set.range u) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ : ℝ := (ε / 2) ^ 2 / (4 * M ^ 2 + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have hexK : ∃ K : Set E, IsCompact K ∧ K ⊆ (Ω : Set E) ∧
      (volume ((Ω : Set E) \ K)).toReal ≤ δ := by
    by_cases hsmall : (volume (Ω : Set E)).toReal ≤ δ
    · exact ⟨∅, isCompact_empty, empty_subset _, by rw [sdiff_empty]; exact hsmall⟩
    push Not at hsmall
    have hlt : ENNReal.ofReal ((volume (Ω : Set E)).toReal - δ) <
        (volume.restrict (Ω : Set E)) (Ω : Set E) := by
      rw [Measure.restrict_apply_self,
        ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hΩ.measure_lt_top.ne]
      linarith
    obtain ⟨K, hKΩ, hK_cpt, hK_gt⟩ := Ω.isOpen.measurableSet.exists_lt_isCompact hlt
    rw [Measure.restrict_apply hK_cpt.isClosed.measurableSet, inter_eq_left.mpr hKΩ] at hK_gt
    have hK_real : (volume (Ω : Set E)).toReal - δ < (volume K).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith)
        ((measure_mono hKΩ).trans_lt hΩ.measure_lt_top).ne).mp hK_gt
    have hsplit : (volume ((Ω : Set E) \ K)).toReal =
        (volume (Ω : Set E)).toReal - (volume K).toReal := by
      rw [measure_sdiff hKΩ hK_cpt.isClosed.nullMeasurableSet
        ((measure_mono hKΩ).trans_lt hΩ.measure_lt_top).ne,
        ENNReal.toReal_sub_of_le (measure_mono hKΩ) hΩ.measure_lt_top.ne]
    exact ⟨K, hK_cpt, hKΩ, by linarith⟩
  obtain ⟨K, hK_cpt, hKΩ, hK_tail⟩ := hexK
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_cpt.exists_cthickening_subset_open Ω.isOpen hKΩ
  let V : Opens E := ⟨Metric.thickening (r / 2) K, Metric.isOpen_thickening⟩
  have hVO : closure (V : Set E) ⊆ (Ω : Set E) :=
    (Metric.closure_thickening_subset_cthickening (r / 2) K).trans
      ((Metric.cthickening_mono (by linarith) K).trans hr_sub)
  have hVc : IsCompact (closure (V : Set E)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hΩ.subset hVO)
  have hVΩ : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have hKV : K ⊆ (V : Set E) := Metric.self_subset_thickening (half_pos hr_pos) K
  let T : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (V : Set E)) :=
    (TauCeti.W1p.valueL (mu := volume) (Omega := V) (p := 2)).comp (TauCeti.W1p.restrictL hVΩ)
  have hT : IsCompactOperator T.toLinearMap :=
    TauCeti.W1p.isCompactOperator_valueL_restrictL hVc hVO
  have hsub_ball : Set.range (fun n ↦ T (w n)) ⊆ ⇑T.toLinearMap '' Metric.closedBall 0 R :=
    range_subset_iff.mpr fun n ↦ ⟨w n, mem_closedBall_zero_iff.mpr (hw_norm n), rfl⟩
  have htb_V : TotallyBounded (Set.range fun n ↦ T (w n)) :=
    (hT.isCompact_closure_image_closedBall R).totallyBounded.subset
      (hsub_ball.trans subset_closure)
  obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ := Metric.totallyBounded_iff.mp htb_V (ε / 4) (by positivity)
  classical
  let S_good : Finset (Lp ℝ 2 (volume.restrict (V : Set E))) :=
    ht₀_fin.toFinset.filter fun y ↦ ∃ n : ℕ, dist (T (w n)) y < ε / 4
  let idx (y : Lp ℝ 2 (volume.restrict (V : Set E))) : ℕ :=
    if h : ∃ n : ℕ, dist (T (w n)) y < ε / 4 then h.choose else 0
  let F : Finset ℕ := S_good.image idx
  refine ⟨u '' (F : Set ℕ), F.finite_toSet.image u, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨y, hy_t₀, hny⟩ := mem_iUnion₂.mp (ht₀_cov (mem_range_self n))
  rw [Metric.mem_ball] at hny
  have hy_ex : ∃ m : ℕ, dist (T (w m)) y < ε / 4 := ⟨n, hny⟩
  let i : ℕ := idx y
  have hi_F : u i ∈ u '' (F : Set ℕ) :=
    mem_image_of_mem u (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨ht₀_fin.mem_toFinset.mpr hy_t₀, hy_ex⟩, rfl⟩))
  have hiy : dist (T (w i)) y < ε / 4 := by
    dsimp only [i, idx]
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hy_ex h
  have hd_V : ‖T (w n) - T (w i)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact (dist_triangle (T (w n)) y (T (w i))).trans_lt (by rw [dist_comm y]; linarith)
  refine mem_biUnion hi_F (Metric.mem_ball.mpr ?_)
  rw [dist_eq_norm]
  have hsq_lt : ‖u n - u i‖ ^ 2 < ε ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    have hsplit_set : (Ω : Set E) = (V : Set E) ∪ ((Ω : Set E) \ (V : Set E)) :=
      (union_sdiff_cancel (SetLike.coe_subset_coe.mpr hVΩ)).symm
    have hdisj : Disjoint (V : Set E) ((Ω : Set E) \ (V : Set E)) := disjoint_sdiff_self_right
    have hint_diff : Integrable (fun x ↦ ((u n - u i) x) ^ 2) (volume.restrict (Ω : Set E)) :=
      (Lp.memLp (u n - u i)).integrable_sq
    have hunion_eq : ∫ x, ((u n - u i) x) ^ 2 ∂volume.restrict (Ω : Set E) =
        ∫ x in (V : Set E), ((u n - u i) x) ^ 2 ∂volume +
          ∫ x in ((Ω : Set E) \ (V : Set E)), ((u n - u i) x) ^ 2 ∂volume := by
      have h := setIntegral_union (f := fun x ↦ ((u n - u i) x) ^ 2) (μ := volume) hdisj
        (Ω.isOpen.measurableSet.diff V.isOpen.measurableSet)
        (hint_diff.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hVΩ) le_rfl))
        (hint_diff.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
      rwa [← hsplit_set] at h
    rw [hunion_eq]
    have hV_eq : ∫ x in (V : Set E), ((u n - u i) x) ^ 2 ∂volume = ‖T (w n) - T (w i)‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      have hn_ae : ⇑(T (w n)) =ᵐ[volume.restrict (V : Set E)] ⇑(u n) := by
        dsimp only [T, ContinuousLinearMap.comp_apply]
        rw [TauCeti.W1p.valueL_apply, ← hw_val n]
        exact TauCeti.W1p.value_restrictL_ae hVΩ (w n)
      have hi_ae : ⇑(T (w i)) =ᵐ[volume.restrict (V : Set E)] ⇑(u i) := by
        dsimp only [T, ContinuousLinearMap.comp_apply]
        rw [TauCeti.W1p.valueL_apply, ← hw_val i]
        exact TauCeti.W1p.value_restrictL_ae hVΩ (w i)
      have hsub_u : ⇑(u n - u i) =ᵐ[volume.restrict (V : Set E)] fun x ↦ u n x - u i x :=
        (Lp.coeFn_sub (u n) (u i)).filter_mono
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hVΩ) le_rfl))
      filter_upwards [hn_ae, hi_ae, hsub_u, Lp.coeFn_sub (T (w n)) (T (w i))]
        with x h1 h2 h3 h4
      rw [h3, h4, Pi.sub_apply, h1, h2]
    have htail_le : ∫ x in ((Ω : Set E) \ (V : Set E)), ((u n - u i) x) ^ 2 ∂volume ≤
        4 * M ^ 2 * δ := by
      have hsub_diff : (Ω : Set E) \ (V : Set E) ⊆ (Ω : Set E) \ K :=
        sdiff_subset_sdiff_right hKV
      have hfin_diff : volume ((Ω : Set E) \ (V : Set E)) < ⊤ :=
        (measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top
      have : IsFiniteMeasure (volume.restrict ((Ω : Set E) \ (V : Set E))) :=
        isFiniteMeasure_restrict.mpr hfin_diff.ne
      calc ∫ x in ((Ω : Set E) \ (V : Set E)), ((u n - u i) x) ^ 2 ∂volume
          ≤ ∫ _ in ((Ω : Set E) \ (V : Set E)), (2 * M) ^ 2 ∂volume := by
            refine setIntegral_mono_ae_restrict
              (hint_diff.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
              (integrable_const ((2 * M) ^ 2)) ?_
            filter_upwards [((hu_bdd n).and (hu_bdd i)).filter_mono
              (ae_mono (Measure.restrict_mono sdiff_subset le_rfl)),
              (Lp.coeFn_sub (u n) (u i)).filter_mono
                (ae_mono (Measure.restrict_mono sdiff_subset le_rfl))]
              with x ⟨hnx, hix⟩ hsub
            rw [hsub, Pi.sub_apply, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
        _ = 4 * M ^ 2 * (volume ((Ω : Set E) \ (V : Set E))).toReal := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]; ring
        _ ≤ 4 * M ^ 2 * (volume ((Ω : Set E) \ K)).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top).ne
                (measure_mono hsub_diff)) (by positivity)
        _ ≤ 4 * M ^ 2 * δ := mul_le_mul_of_nonneg_left hK_tail (by positivity)
    have hV_lt : ‖T (w n) - T (w i)‖ ^ 2 < (ε / 2) ^ 2 := by
      nlinarith [norm_nonneg (T (w n) - T (w i)), hd_V]
    have htail_lt : 4 * M ^ 2 * δ < (ε / 2) ^ 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos (half_pos hε)]
    rw [hV_eq]; nlinarith
  nlinarith [norm_nonneg (u n - u i)]

/-- Proposition 6.5 (`main.tex:731–778`): on a bounded open set $\Omega$, if a sequence of
admissible symmetric pairs $(\kappa_n, \theta_n)$ $\gamma$-converges to $(\kappa, \theta)$
(`TendstoGammaMeasures`), then $\Delta_{\kappa_n, \theta_n} \to \Delta_{\kappa, \theta}$ in the
strong resolvent sense. -/
theorem proposition_6_5_gamma_resolvent_convergence {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hgamma : TendstoGammaMeasures Ω κs θs hsym_n hadm_n κ θ hsym hadm)
    {lam : ℝ} (hlam : 0 < lam) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinResolvent Ω (κs n) (θs n) (hsym_n n) (hadm_n n) hlam f)
      atTop (𝓝 (nonlocalRobinResolvent Ω κ θ hsym hadm hlam f)) := by
  simp_rw [nonlocalRobinResolvent_eq]
  let a : ℕ → Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n)
  let aLim : Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    nonlocalRobinClosedForm Ω κ θ hsym hadm
  have hgamma' : TauCeti.TendstoGamma
      (fun n ↦ energyFunctional Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
      (energyFunctional Ω κ θ hsym hadm) :=
    (tendstoGammaMeasures_iff_tendstoGamma Ω κs θs hsym_n hadm_n κ θ hsym hadm).mp hgamma
  have hbounded_case {g : L2Omega Ω} {M : ℝ} (hM : 0 < M)
      (hgM : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M) :
      Tendsto (fun n ↦ (a n).resolvent hlam g) atTop (𝓝 (aLim.resolvent hlam g)) := by
    let u : ℕ → L2Omega Ω := fun n ↦ lam • (a n).resolvent hlam g
    let uLim : L2Omega Ω := lam • aLim.resolvent hlam g
    suffices hu_tend : Tendsto u atTop (𝓝 uLim) by
      have hsm := hu_tend.const_smul lam⁻¹
      simp only [u, uLim, inv_smul_smul₀ hlam.ne'] at hsm
      exact hsm
    have hu_mem (n : ℕ) : u n ∈ (a n).domain :=
      (a n).domain.smul_mem lam ((a n).resolvent_mem_domain hlam g)
    have huLim_mem : uLim ∈ aLim.domain :=
      aLim.domain.smul_mem lam (aLim.resolvent_mem_domain hlam g)
    have hu_bdd (n : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set E), |u n x| ≤ M :=
      (a n).abs_smul_resolvent_ae_le
        (proposition_4_1_isSubMarkovian Ω (κs n) (θs n) (hsym_n n) (hadm_n n)) hlam hM.le hgM
    have hex_w (n : ℕ) : ∃ wn : W1p volume Ω 2,
        W1p.value wn = u n ∧ ‖wn‖ ≤ Real.sqrt ((1 + lam) * ‖g‖ ^ 2) := by
      have hdom : u n ∈ closedDomain Ω (κs n) (θs n) (hsym_n n) (hadm_n n) := by
        rw [← nonlocalRobinClosedForm_domain]; exact hu_mem n
      obtain ⟨wn, hwn_dom, hwn_val⟩ := mem_closedDomain_iff.mp hdom
      obtain ⟨ht_wn, _, _⟩ := mem_closedDomainW1p_iff.mp hwn_dom
      refine ⟨wn, hwn_val, ?_⟩
      have hmin0 := (a n).dirichletEnergy_min hlam g 0
      simp only [Analysis.ClosedSymmetricForm.dirichletEnergy_apply, Submodule.coe_zero, map_zero,
        zero_sub, norm_neg, zero_add] at hmin0
      have hsub_eq : (⟨u n, hu_mem n⟩ : (a n).domain) =
          ⟨W1p.value wn, value_mem_nonlocalRobinClosedForm_domain hwn_dom⟩ :=
        Subtype.ext hwn_val.symm
      rw [hsub_eq, nonlocalRobinClosedForm_apply_diag_w1p (hsym_n n) (hadm_n n) hwn_dom ht_wn]
        at hmin0
      have hgrad_le : ‖W1p.gradient wn‖ ^ 2 ≤ lam * ‖g‖ ^ 2 := by
        linarith [hmin0, mul_nonneg hlam.le (sq_nonneg ‖u n - g‖),
          integral_nonneg (μ := κs n) (fun z ↦ sq_nonneg (rqcBoundaryTrace Ω ⟨wn, ht_wn⟩ z)),
          integral_nonneg (μ := θs n) (fun q ↦ sq_nonneg (rqcJump Ω ⟨wn, ht_wn⟩ q))]
      have hval_le : ‖W1p.value wn‖ ≤ ‖g‖ := by
        rw [hwn_val]; dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
        exact (a n).mul_norm_resolvent_le hlam g
      have hval_sq : ‖W1p.value wn‖ ^ 2 ≤ ‖g‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hval_le 2
      have hnorm_sq : ‖wn‖ ^ 2 ≤ (1 + lam) * ‖g‖ ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith
      exact Real.le_sqrt_of_sq_le hnorm_sq
    choose w hw_val hw_norm using hex_w
    have htb : TotallyBounded (Set.range u) :=
      totallyBounded_range_of_w1p_and_ae_le hΩ hM hw_val hw_norm hu_bdd
    have hK_cpt : IsCompact (closure (Set.range u)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
    let pen (v : L2Omega Ω) : ℝ := lam * ‖v - g‖ ^ 2
    have hpen_cont : Continuous pen :=
      continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)
    let Gn (n : ℕ) (v : L2Omega Ω) : EReal :=
      energyFunctional Ω (κs n) (θs n) (hsym_n n) (hadm_n n) v + (pen v : EReal)
    let Glim (v : L2Omega Ω) : EReal :=
      energyFunctional Ω κ θ hsym hadm v + (pen v : EReal)
    have hG_gamma : TauCeti.TendstoGamma Gn Glim := hgamma'.add_continuous hpen_cont
    have hGn_min (n : ℕ) : IsMinOn (Gn n) Set.univ (u n) := fun v _ ↦ by
      change Gn n (u n) ≤ Gn n v
      have hun_eq : Gn n (u n) = (((a n).dirichletEnergy lam g ⟨u n, hu_mem n⟩ : ℝ) : EReal) := by
        dsimp only [Gn, pen]
        rw [energyFunctional_of_mem (hsym_n n) (hadm_n n) (hu_mem n), ← EReal.coe_add,
          Analysis.ClosedSymmetricForm.dirichletEnergy_apply]
      rw [hun_eq]
      by_cases hv : v ∈ (a n).domain
      · have hv_eq : Gn n v = (((a n).dirichletEnergy lam g ⟨v, hv⟩ : ℝ) : EReal) := by
          dsimp only [Gn, pen]
          rw [energyFunctional_of_mem (hsym_n n) (hadm_n n) hv, ← EReal.coe_add,
            Analysis.ClosedSymmetricForm.dirichletEnergy_apply]
        rw [hv_eq, EReal.coe_le_coe_iff]
        exact (a n).dirichletEnergy_min hlam g ⟨v, hv⟩
      · dsimp only [Gn]
        rw [energyFunctional_of_notMem (hsym_n n) (hadm_n n) hv,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨v₀, _, ms, hms_mono, hms_lim⟩ :=
      hK_cpt.tendsto_subseq fun k ↦ subset_closure (mem_range_self (ns k))
    have hmin_lim : IsMinOn Glim Set.univ v₀ :=
      hG_gamma.isMinOn_of_tendsto hGn_min (hns.comp hms_mono.tendsto_atTop) hms_lim
    have hv₀_le : Glim v₀ ≤ Glim uLim := hmin_lim (mem_univ uLim)
    have huLim_G : Glim uLim =
        ((aLim.dirichletEnergy lam g ⟨uLim, huLim_mem⟩ : ℝ) : EReal) := by
      dsimp only [Glim, pen]
      rw [energyFunctional_of_mem hsym hadm huLim_mem, ← EReal.coe_add,
        Analysis.ClosedSymmetricForm.dirichletEnergy_apply]
    have hv₀_dom : v₀ ∈ aLim.domain := by
      by_contra hnot
      have htop : Glim v₀ = ⊤ := by
        dsimp only [Glim]
        rw [energyFunctional_of_notMem hsym hadm hnot,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop, huLim_G] at hv₀_le
      exact (EReal.coe_lt_top _).not_ge hv₀_le
    have hv₀_G : Glim v₀ = ((aLim.dirichletEnergy lam g ⟨v₀, hv₀_dom⟩ : ℝ) : EReal) := by
      dsimp only [Glim, pen]
      rw [energyFunctional_of_mem hsym hadm hv₀_dom, ← EReal.coe_add,
        Analysis.ClosedSymmetricForm.dirichletEnergy_apply]
    rw [hv₀_G, huLim_G, EReal.coe_le_coe_iff] at hv₀_le
    have hv₀_eq : v₀ = uLim := aLim.eq_smul_resolvent_of_dirichletEnergy_le hlam hv₀_le
    exact ⟨ms, hv₀_eq ▸ hms_lim⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let clampK (k : ℕ) (t : ℝ) : ℝ := max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) t)
  have hclamp_le (k : ℕ) (t : ℝ) : |clampK k t| ≤ |t| := by
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    dsimp only [clampK]
    rcases le_total t (-((k : ℝ) + 1)) with h1 | h1
    · have h2 : min ((k : ℝ) + 1) t = t := min_eq_right (by linarith)
      rw [h2, max_eq_left h1, abs_neg, abs_of_pos hk_pos, abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total t ((k : ℝ) + 1) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_pos hk_pos,
          abs_of_nonneg (by linarith)]
        exact h2
  have hclamp_bdd (k : ℕ) (t : ℝ) : |clampK k t| ≤ (k : ℝ) + 1 := by
    dsimp only [clampK]
    exact abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩
  have hg_mem (k : ℕ) : MemLp (fun x ↦ clampK k (f x)) 2 (volume.restrict (Ω : Set E)) :=
    (Lp.memLp f).of_le
      ((measurable_const.max (measurable_const.min (Lp.stronglyMeasurable f).measurable))
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hclamp_le k (f x))
  let g_seq (k : ℕ) : L2Omega Ω := (hg_mem k).toLp (fun x ↦ clampK k (f x))
  have hg_approx : Tendsto (fun k ↦ ‖f - g_seq k‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _ : E, (0 : ℝ) ∂volume.restrict (Ω : Set E) = 0 := integral_zero _ _
    simp_rw [l2_norm_sq_eq_integral]
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * (f x) ^ 2)
      (fun k ↦ ((Lp.aestronglyMeasurable (f - g_seq k)).pow 2))
      (((Lp.memLp f).integrable_sq).const_mul 4)
      (fun k ↦ ?_) ?_
    · filter_upwards [Lp.coeFn_sub f (g_seq k), MemLp.coeFn_toLp (hg_mem k)] with x hsub hgk
      rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, hgk]
      have hc : |clampK k (f x)| ≤ |f x| := hclamp_le k (f x)
      have habs : |f x - clampK k (f x)| ≤ 2 * |f x| :=
        (abs_sub _ _).trans (by linarith)
      have hsq : |f x - clampK k (f x)| ^ 2 ≤ (2 * |f x|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith [sq_abs (f x - clampK k (f x)), sq_abs (f x)]
    · have hall (x : E) : Tendsto (fun k : ℕ ↦ (f x - clampK k (f x)) ^ 2) atTop (𝓝 0) := by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt |f x|
        refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk ↦ ?_
        have hk' : |f x| ≤ (k : ℝ) + 1 := by
          have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        have heq : clampK k (f x) = f x := by
          dsimp only [clampK]
          rw [min_eq_right (abs_le.mp hk').2, max_eq_right (abs_le.mp hk').1]
        rw [heq, sub_self, zero_pow two_ne_zero]
      have hae_k : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ k : ℕ,
          (f - g_seq k) x = f x - clampK k (f x) :=
        ae_all_iff.mpr fun k ↦ by
          filter_upwards [Lp.coeFn_sub f (g_seq k), MemLp.coeFn_toLp (hg_mem k)] with x h1 h2
          rw [h1, Pi.sub_apply, h2]
      exact hae_k.mono fun x hx ↦ (hall x).congr fun k ↦ by rw [hx k]
  let δ : ℝ := lam * (ε / 3)
  have hδ : 0 < δ := mul_pos hlam (by positivity)
  obtain ⟨k, hk⟩ := (hg_approx.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  have hfgk : ‖f - g_seq k‖ < δ := by nlinarith [norm_nonneg (f - g_seq k)]
  have hgk_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g_seq k x| ≤ (k : ℝ) + 1 := by
    filter_upwards [MemLp.coeFn_toLp (hg_mem k)] with x hx
    rw [hx]; exact hclamp_bdd k (f x)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hbounded_case (by positivity) hgk_bdd))
    (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hn_fg : ‖(a n).resolvent hlam f - (a n).resolvent hlam (g_seq k)‖ < ε / 3 := by
    rw [← map_sub]
    calc ‖(a n).resolvent hlam (f - g_seq k)‖
        ≤ ‖(a n).resolvent hlam‖ * ‖f - g_seq k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ lam⁻¹ * ‖f - g_seq k‖ :=
          mul_le_mul_of_nonneg_right ((a n).norm_resolvent_le hlam) (norm_nonneg _)
      _ < lam⁻¹ * δ := mul_lt_mul_of_pos_left hfgk (inv_pos.mpr hlam)
      _ = ε / 3 := by dsimp only [δ]; field_simp [hlam.ne']
  have hlim_fg : ‖aLim.resolvent hlam (g_seq k) - aLim.resolvent hlam f‖ < ε / 3 := by
    rw [norm_sub_rev, ← map_sub]
    calc ‖aLim.resolvent hlam (f - g_seq k)‖
        ≤ ‖aLim.resolvent hlam‖ * ‖f - g_seq k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ lam⁻¹ * ‖f - g_seq k‖ :=
          mul_le_mul_of_nonneg_right (aLim.norm_resolvent_le hlam) (norm_nonneg _)
      _ < lam⁻¹ * δ := mul_lt_mul_of_pos_left hfgk (inv_pos.mpr hlam)
      _ = ε / 3 := by dsimp only [δ]; field_simp [hlam.ne']
  have hmid := hN n hn
  rw [dist_eq_norm] at hmid
  have htri : ‖(a n).resolvent hlam f - aLim.resolvent hlam f‖ ≤
      ‖(a n).resolvent hlam f - (a n).resolvent hlam (g_seq k)‖ +
      ‖(a n).resolvent hlam (g_seq k) - aLim.resolvent hlam (g_seq k)‖ +
      ‖aLim.resolvent hlam (g_seq k) - aLim.resolvent hlam f‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (aLim.resolvent hlam (g_seq k)) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ ((a n).resolvent hlam (g_seq k)) _) le_rfl)
  linarith

/-- Proposition 6.5 (strong semigroup convergence, `main.tex:641–643, 731–733`): on a bounded open
set $\Omega$, if $(\kappa_n, \theta_n)$ $\gamma$-converges to $(\kappa, \theta)$, then
$e^{t\Delta_{\kappa_n, \theta_n}} f \to e^{t\Delta_{\kappa, \theta}} f$ strongly in $L^2(\Omega)$
for every $t \ge 0$ and $f \in L^2(\Omega)$. -/
theorem proposition_6_5_gamma_semigroup_convergence {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hgamma : TendstoGammaMeasures Ω κs θs hsym_n hadm_n κ θ hsym hadm)
    (t : ℝ≥0) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinSemigroup Ω (κs n) (θs n) (hsym_n n) (hadm_n n) t f)
      atTop (𝓝 (nonlocalRobinSemigroup Ω κ θ hsym hadm t f)) := by
  simp_rw [nonlocalRobinSemigroup_eq]
  refine tendsto_semigroup_of_tendsto_form_resolvent
    (fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
    (nonlocalRobinClosedForm Ω κ θ hsym hadm) zero_lt_one (fun g ↦ ?_) t f
  simpa only [nonlocalRobinResolvent_eq] using
    proposition_6_5_gamma_resolvent_convergence hΩ κs θs hsym_n hadm_n κ θ hsym hadm
      hgamma zero_lt_one g

end GammaConvergenceSection

end Papers.arxiv_2105_05169
