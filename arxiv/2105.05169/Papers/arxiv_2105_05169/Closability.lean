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

public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2105_05169.ClosabilityExamples

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Closability Criterion and Form Closure Characterization (`arXiv:2105.05169`, §3)

Lemma 3.5 (`main.tex:317–342`), Remark 3.8(2) (`main.tex:463–466`), Theorem 3.6 (`main.tex:345–425`,
both the unconditional $(\Rightarrow)$ direction on $\Gamma_{\kappa,\theta}$, the public Case-1
counterexample to $(\Leftarrow)$ from $\Gamma_{\kappa,\theta}$-admissibility when $\hat{\theta}$ is
locally infinite everywhere and $\kappa = 0$, and the sharp locally-finite $(\iff)$), and
Theorem 3.7 (`main.tex:429–440`, both the public Case-1 counterexample to the spurious $\frac{1}{2}$
factor and the sharp form-closure identification `closureForm = nonlocalRobinClosedForm`) from
Ait Oussaid, Akhlil, Ben Aadi, and El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary
Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `lemma_3_5_exists_disjoint_compact_pos_theta`,
  `lemma_3_5_exists_disjoint_compact_pos_theta_symm` (Lemma 3.5, `main.tex:317–342`).
* `IsSeparatedCompactAdmissiblePair`, `isSeparatedCompactAdmissiblePair_iff_isAdmissiblePair`
  (Remark 3.8(2), `main.tex:463–466`).
* `theorem_3_6_isAdmissibleOnGamma_of_closable`,
  `theorem_3_6_converse_gamma_counterexample`,
  `theorem_3_6_converse_gamma_counterexample_nonvacuous`,
  `theorem_3_6_isClosable_iff_admissible`,
  `theorem_3_6_isClosable_iff_admissibleOnGamma` (Theorem 3.6, `main.tex:345–425`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

private lemma submodule_coe_sub {M : Type*} [SeminormedAddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (a b : S) : ((a - b : S) : M) = a.1 - b.1 := rfl

private lemma submodule_coe_smul {M : Type*} [SeminormedAddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (c : ℝ) (a : S) : ((c • a : S) : M) = c • a.1 := rfl

private lemma submodule_coe_sum {M : Type*} [SeminormedAddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} {ι : Type*} (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : M) = ∑ i ∈ s, (f i).1 :=
  map_sum S.subtype f s

private lemma w1p_value_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    ContinuousLinearMap.map_sub]

private lemma w1p_value_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (c : ℝ) (u : W1p volume Ω 2) :
    W1p.value (c • u) = c • W1p.value u := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ContinuousLinearMap.map_smul]

private lemma w1p_value_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    {ι : Type*} (s : Finset ι) (f : ι → W1p volume Ω 2) :
    W1p.value (∑ i ∈ s, f i) = ∑ i ∈ s, W1p.value (f i) := by
  simp_rw [← TauCeti.W1p.valueL_apply]; exact map_sum _ f s

/-! ### Lemma 3.5 and Remark 3.8(2) (`main.tex:317–342, 463–466`) -/

section Lemma3_5_and_Remark3_8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

instance polishSpace_boundary (Ω : Opens E) : PolishSpace (Boundary Ω) :=
  isClosed_frontier.polishSpace

instance polishSpace_offDiagBoundary (Ω : Opens E) : PolishSpace (OffDiagBoundary Ω) :=
  (isOpen_ne_fun continuous_fst continuous_snd).polishSpace

/-- Lemma 3.5 (`main.tex:317–342`): for any Radon (`IsLocallyFiniteMeasure`) Borel measure $\theta$
on $(\partial\Omega \times \partial\Omega) \setminus d$ and any Borel subset $B \subseteq
\partial\Omega$ with $\hat{\theta}(B) > 0$, there exist disjoint compact subsets $K, C \subseteq
\partial\Omega$ with $K \subseteq B$ and $\theta(K \times C) > 0$. -/
theorem lemma_3_5_exists_disjoint_compact_pos_theta {Ω : Opens E}
    (θ : Measure (OffDiagBoundary Ω)) [IsLocallyFiniteMeasure θ] {B : Set (Boundary Ω)}
    (hB : MeasurableSet B) (hpos : 0 < hatTheta θ B) :
    ∃ K C : Set (Boundary Ω),
      IsCompact K ∧ IsCompact C ∧ Disjoint K C ∧ K ⊆ B ∧ 0 < liftJumpMeasure θ (K ×ˢ C) := by
  rw [hatTheta_apply θ hB] at hpos
  have hA_meas : MeasurableSet {q : OffDiagBoundary Ω | q.1.1 ∈ B} :=
    (measurable_fst.comp measurable_subtype_coe) hB
  obtain ⟨S, hSB, hS_cpt, hS_pos⟩ := hA_meas.exists_lt_isCompact hpos
  have hS_ne : S.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hS_pos
  let d_fn : OffDiagBoundary Ω → ℝ := fun q ↦ dist q.1.1 q.1.2
  have hd_cont : Continuous d_fn :=
    (continuous_fst.comp continuous_subtype_val).dist (continuous_snd.comp continuous_subtype_val)
  obtain ⟨q_min, _, hq_min⟩ := hS_cpt.exists_isMinOn hS_ne hd_cont.continuousOn
  let a : ℝ := d_fn q_min / 5
  have ha : 0 < a := div_pos (dist_pos.mpr q_min.2) (by norm_num)
  let U : OffDiagBoundary Ω → Set (OffDiagBoundary Ω) :=
    fun q ↦ {w | dist w.1.1 q.1.1 < a ∧ dist w.1.2 q.1.2 < a}
  have hU_open (q : OffDiagBoundary Ω) : IsOpen (U q) :=
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).dist continuous_const)
      continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_subtype_val).dist continuous_const)
        continuous_const)
  have hcov : S ⊆ ⋃ q ∈ S, U q := fun q hq ↦ mem_biUnion hq ⟨by simp [ha], by simp [ha]⟩
  obtain ⟨F_set, _, hF_fin, hSF⟩ := hS_cpt.elim_finite_subcover_image (fun q _ ↦ hU_open q) hcov
  let F : Finset (OffDiagBoundary Ω) := hF_fin.toFinset
  have hex_q₀ : ∃ q₀ ∈ F, 0 < θ (S ∩ U q₀) := by
    by_contra! hall
    have hzero : ∀ q ∈ F, θ (S ∩ U q) = 0 := fun q hq ↦ nonpos_iff_eq_zero.mp (hall q hq)
    have hsub : S ⊆ ⋃ q ∈ F, (S ∩ U q) := fun w hw ↦ by
      obtain ⟨q, hqF, hwU⟩ := mem_iUnion₂.mp (hSF hw)
      exact mem_biUnion (hF_fin.mem_toFinset.mpr hqF) ⟨hw, hwU⟩
    have hle : θ S ≤ ∑ q ∈ F, θ (S ∩ U q) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le F _)
    rw [Finset.sum_eq_zero hzero] at hle
    exact hS_pos.not_ge hle
  obtain ⟨q₀, _, hpos_q₀⟩ := hex_q₀
  obtain ⟨w₀, hw₀S, hw₀_1, hw₀_2⟩ : (S ∩ U q₀).Nonempty :=
    nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hpos_q₀
  let S₁ : Set (Boundary Ω) := (fun w : OffDiagBoundary Ω ↦ w.1.1) '' S
  let S₂ : Set (Boundary Ω) := (fun w : OffDiagBoundary Ω ↦ w.1.2) '' S
  let K : Set (Boundary Ω) := S₁ ∩ Metric.closedBall q₀.1.1 a
  let C : Set (Boundary Ω) := S₂ ∩ Metric.closedBall q₀.1.2 a
  have hK_cpt : IsCompact K :=
    (hS_cpt.image (continuous_fst.comp continuous_subtype_val)).inter_right isClosed_closedBall
  have hC_cpt : IsCompact C :=
    (hS_cpt.image (continuous_snd.comp continuous_subtype_val)).inter_right isClosed_closedBall
  have hKB : K ⊆ B := by rintro _ ⟨⟨w, hwS, rfl⟩, _⟩; exact hSB hwS
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    have hmin_w₀ : 5 * a ≤ dist w₀.1.1 w₀.1.2 := by
      have hle : d_fn q_min ≤ d_fn w₀ := hq_min hw₀S
      dsimp only [a, d_fn] at hle ⊢; linarith
    have htri : dist w₀.1.1 w₀.1.2 ≤
        dist w₀.1.1 q₀.1.1 + dist q₀.1.1 z + dist z q₀.1.2 + dist q₀.1.2 w₀.1.2 :=
      (dist_triangle w₀.1.1 q₀.1.2 w₀.1.2).trans
        (add_le_add (dist_triangle4 w₀.1.1 q₀.1.1 z q₀.1.2) le_rfl)
    rw [Metric.mem_closedBall] at hz1 hz2
    rw [dist_comm q₀.1.1 z, dist_comm q₀.1.2 w₀.1.2] at htri
    linarith
  refine ⟨K, C, hK_cpt, hC_cpt, hdisj, hKB, ?_⟩
  rw [liftJumpMeasure_apply θ (hK_cpt.isClosed.measurableSet.prod hC_cpt.isClosed.measurableSet)]
  refine hpos_q₀.trans_le (measure_mono ?_)
  rintro w ⟨hwS, hw1, hw2⟩
  exact ⟨⟨⟨w, hwS, rfl⟩, hw1.le⟩, ⟨⟨w, hwS, rfl⟩, hw2.le⟩⟩

/-- Symmetric version of Lemma 3.5 (`main.tex:363`): when $\theta$ is symmetric, both
$\theta(K \times C) > 0$ and $\theta(C \times K) > 0$. -/
theorem lemma_3_5_exists_disjoint_compact_pos_theta_symm {Ω : Opens E}
    {θ : Measure (OffDiagBoundary Ω)} [IsLocallyFiniteMeasure θ] (hsym : IsSymmetricJumpMeasure θ)
    {B : Set (Boundary Ω)} (hB : MeasurableSet B) (hpos : 0 < hatTheta θ B) :
    ∃ K C : Set (Boundary Ω),
      IsCompact K ∧ IsCompact C ∧ Disjoint K C ∧ K ⊆ B ∧
        0 < liftJumpMeasure θ (K ×ˢ C) ∧ 0 < liftJumpMeasure θ (C ×ˢ K) := by
  obtain ⟨K, C, hK, hC, hdisj, hKB, hKC⟩ := lemma_3_5_exists_disjoint_compact_pos_theta θ hB hpos
  refine ⟨K, C, hK, hC, hdisj, hKB, hKC, ?_⟩
  have heq : liftJumpMeasure θ (C ×ˢ K) = liftJumpMeasure θ (K ×ˢ C) := by
    rw [liftJumpMeasure_apply θ (hC.isClosed.measurableSet.prod hK.isClosed.measurableSet),
      liftJumpMeasure_apply θ (hK.isClosed.measurableSet.prod hC.isClosed.measurableSet)]
    nth_rw 1 [← isSymmetricJumpMeasure_iff.mp hsym]
    rw [Measure.map_apply measurable_offDiagSwap
      (measurable_subtype_coe (hC.isClosed.measurableSet.prod hK.isClosed.measurableSet))]
    congr 1; ext q
    simp only [mem_preimage, mem_prod, offDiagSwap_fst, offDiagSwap_snd]
    exact and_comm
  rwa [heq]

/-- Remark 3.8(2) separated-compact admissibility (`main.tex:463–466`, following [AS]):
$\kappa$ is admissible and for every pair of disjoint compact subsets $K_1, K_2 \subseteq
\partial\Omega$ at least one of which is relatively polar, $\theta(K_1 \times K_2) = 0$. -/
def IsSeparatedCompactAdmissiblePair {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Prop :=
  IsAdmissibleMeasure κ ∧
    ∀ K₁ K₂ : Set (Boundary Ω), IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ →
      (Analysis.IsRelPolar Ω (Subtype.val '' K₁) ∨ Analysis.IsRelPolar Ω (Subtype.val '' K₂)) →
      liftJumpMeasure θ (K₁ ×ˢ K₂) = 0

@[simp] theorem isSeparatedCompactAdmissiblePair_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} :
    IsSeparatedCompactAdmissiblePair κ θ ↔
      IsAdmissibleMeasure κ ∧
        ∀ K₁ K₂ : Set (Boundary Ω), IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ →
          (Analysis.IsRelPolar Ω (Subtype.val '' K₁) ∨
            Analysis.IsRelPolar Ω (Subtype.val '' K₂)) →
          liftJumpMeasure θ (K₁ ×ˢ K₂) = 0 := by rfl

theorem IsAdmissiblePair.isSeparatedCompactAdmissiblePair {Ω : Opens E}
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (h : IsAdmissiblePair κ θ) :
    IsSeparatedCompactAdmissiblePair κ θ := by
  refine ⟨h.kappa, fun K₁ K₂ hK₁ hK₂ _ hpol ↦ ?_⟩
  rw [liftJumpMeasure_apply θ (hK₁.isClosed.measurableSet.prod hK₂.isClosed.measurableSet)]
  rcases hpol with hp1 | hp2
  · refine measure_mono_null (t := {q : OffDiagBoundary Ω | q.1.1 ∈ K₁}) (fun q hq ↦ hq.1) ?_
    rw [← hatTheta_apply θ hK₁.isClosed.measurableSet]
    exact isAdmissibleMeasure_iff.mp h.hatTheta K₁ hK₁.isClosed.measurableSet hp1
  · refine measure_mono_null (t := {q : OffDiagBoundary Ω | q.1.2 ∈ K₂}) (fun q hq ↦ hq.2) ?_
    rw [← hatTheta_apply_snd hsym hK₂.isClosed.measurableSet]
    exact isAdmissibleMeasure_iff.mp h.hatTheta K₂ hK₂.isClosed.measurableSet hp2

/-- Remark 3.8(2) (`main.tex:463–466`): when $\theta$ is a symmetric Radon measure
(`IsLocallyFiniteMeasure θ`), separated-compact admissibility coincides with global admissibility
`IsAdmissiblePair κ θ`. -/
theorem isSeparatedCompactAdmissiblePair_iff_isAdmissiblePair {Ω : Opens E}
    (κ : Measure (Boundary Ω)) {θ : Measure (OffDiagBoundary Ω)} [IsLocallyFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) :
    IsSeparatedCompactAdmissiblePair κ θ ↔ IsAdmissiblePair κ θ := by
  refine ⟨fun ⟨hκ, hsep⟩ ↦ ?_, IsAdmissiblePair.isSeparatedCompactAdmissiblePair hsym⟩
  rw [isAdmissiblePair_iff, isAdmissibleMeasure_iff]
  intro B hB hpol
  rw [FunLike.coe_add, Pi.add_apply, isAdmissibleMeasure_iff.mp hκ B hB hpol, zero_add]
  by_contra hne
  obtain ⟨K, C, hK, hC, hdisj, hKB, hpos⟩ :=
    lemma_3_5_exists_disjoint_compact_pos_theta θ hB (pos_iff_ne_zero.mpr hne)
  have hK_pol : Analysis.IsRelPolar Ω (Subtype.val '' K) :=
    Analysis.isRelPolar_mono (image_mono hKB) hpol
  exact hpos.ne' (hsep K C hK hC hdisj (Or.inl hK_pol))

end Lemma3_5_and_Remark3_8

/-! ### Theorem 3.6: Closability Criterion (`main.tex:345–425`) -/

section Theorem3_6

/-- Banach–Saks subsequence Cesàro lemma in the form Hilbert space `FormHilbert a`: any sequence in
`a.domain` tending to `0` in `H` with bounded form energy admits a subsequence whose Cesàro means
have form energy tending to `0`. -/
private lemma exists_cesaro_tendsto_zero_of_bdd_form {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a : Analysis.ClosedSymmetricForm H)
    (g : ℕ → a.domain) {M : ℝ} (hM : ∀ n, a.form (g n) (g n) ≤ M)
    (hlim : Tendsto (fun n ↦ (g n : H)) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (fun N : ℕ ↦
        let s : a.domain := ((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), g (m r)
        a.form s s) atTop (𝓝 0) := by
  obtain ⟨M₂, hM₂⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall (0 : H)
  let R : ℝ := Real.sqrt (max M 0 + max M₂ 0 ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let x : ℕ → Analysis.FormHilbert a := fun n ↦ ⟨g n⟩
  have hx_norm (n : ℕ) : ‖x n‖ ≤ R := by
    rw [Analysis.FormHilbert.norm_eq_formNorm, Analysis.ClosedSymmetricForm.formNorm_def]
    refine Real.sqrt_le_sqrt ?_; rw [Analysis.ClosedSymmetricForm.formNormSq_def]
    have h1 : a.form (g n) (g n) ≤ max M 0 := (hM n).trans (le_max_left _ _)
    have hn2 : ‖(g n : H)‖ ≤ M₂ := by simpa [Metric.mem_closedBall] using hM₂ ⟨n, rfl⟩
    have h2 : ‖(g n : H)‖ ^ 2 ≤ max M₂ 0 ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g n : H), le_max_right M₂ 0])
        (hn2.trans (le_max_left _ _))
    linarith
  have hball (n : ℕ) : x n ∈ Metric.closedBall (0 : Analysis.FormHilbert a) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm n
  obtain ⟨w, -, φ, hφ, hw_lim⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (InnerProductSpace.isCompact_toWeakSpace_closedBall
      (𝕜 := ℝ) (0 : Analysis.FormHilbert a) R))
    (x := fun n ↦ toWeakSpace ℝ (Analysis.FormHilbert a) (x n))
    (fun n ↦ Set.mem_image_of_mem _ (hball n))
  set wFH : Analysis.FormHilbert a := (toWeakSpace ℝ (Analysis.FormHilbert a)).symm w
  have hw_lim' : Tendsto (fun k ↦ toWeakSpace ℝ (Analysis.FormHilbert a) (x (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (Analysis.FormHilbert a) wFH)) := by
    simpa only [wFH, LinearEquiv.apply_symm_apply, Function.comp_def] using hw_lim
  have hw0 : wFH = 0 := by
    have hweak_H : Tendsto (fun k ↦ toWeakSpace ℝ H (g (φ k) : H)) atTop
        (𝓝 (toWeakSpace ℝ H (wFH.val : H))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      simpa only [ContinuousLinearMap.comp_apply, Analysis.FormHilbert.toH_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mp hw_lim'
          (f.comp (Analysis.FormHilbert.toH a))
    have hsw : Tendsto (fun k ↦ toWeakSpace ℝ H (g (φ k) : H)) atTop
        (𝓝 (toWeakSpace ℝ H 0)) := by
      have h0 := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp (hlim.comp hφ.tendsto_atTop)
      exact h0.congr fun k ↦ by
        simp only [Function.comp_apply, toWeakSpaceCLM_eq_toWeakSpace]
    have hval0 : (wFH.val : H) = 0 :=
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique hweak_H hsw)
    exact Analysis.FormHilbert.ext (SetLike.coe_eq_coe.mp hval0)
  rw [hw0] at hw_lim'
  have hweak_inner (z : Analysis.FormHilbert a) :
      Tendsto (fun k ↦ ⟪z, x (φ k)⟫_ℝ) atTop (𝓝 0) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mp hw_lim' (innerSL ℝ z)
    simpa only [ContinuousLinearMap.map_zero, innerSL_apply_apply] using hev
  let step (r_idx : ℕ) (S : Analysis.FormHilbert a) :
      {k : ℕ // r_idx < k ∧ |⟪S, x (φ k)⟫_ℝ| ≤ 1} :=
    let hex : ∃ k, r_idx < k ∧ |⟪S, x (φ k)⟫_ℝ| ≤ 1 :=
      ((eventually_gt_atTop r_idx).and
        ((hweak_inner S).eventually (Metric.closedBall_mem_nhds 0 one_pos))).exists.imp
        fun _ ⟨h1, h2⟩ ↦ ⟨h1, by simpa [Real.dist_eq] using h2⟩
    ⟨hex.choose, hex.choose_spec⟩
  let seq : ℕ → ℕ × Analysis.FormHilbert a :=
    Nat.rec (0, x (φ 0)) fun _ p ↦
      let k := (step p.1 p.2).1
      (k, p.2 + x (φ k))
  let idx : ℕ → ℕ := fun r ↦ (seq r).1
  have hseq_snd (N : ℕ) : (seq N).2 = ∑ r ∈ Finset.range (N + 1), x (φ (idx r)) := by
    induction N with
    | zero => simp [seq, idx]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      change (seq N).2 + x (φ (idx (N + 1))) = _
      rw [ih]
  have hidx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun r ↦ (step (seq r).1 (seq r).2).2.1
  let m : ℕ → ℕ := fun r ↦ φ (idx r)
  have hm_mono : StrictMono m := hφ.comp hidx_mono
  have hsum_norm_sq (N : ℕ) :
      ‖∑ r ∈ Finset.range (N + 1), x (m r)‖ ^ 2 ≤ ((N : ℝ) + 1) * (R ^ 2 + 2) := by
    induction N with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_mul]
      have hsq : ‖x (m 0)‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x (m 0))]) (hx_norm _)
      linarith
    | succ N ih =>
      rw [Finset.sum_range_succ, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hinn_symm : ⟪x (m (N + 1)), ∑ r ∈ Finset.range (N + 1), x (m r)⟫_ℝ =
          ⟪∑ r ∈ Finset.range (N + 1), x (m r), x (m (N + 1))⟫_ℝ := real_inner_comm _ _
      have hinn_le : ⟪∑ r ∈ Finset.range (N + 1), x (m r), x (m (N + 1))⟫_ℝ ≤ 1 := by
        have habs := (step (seq N).1 (seq N).2).2.2
        nth_rw 1 [hseq_snd N] at habs
        exact le_of_abs_le habs
      have hsq : ‖x (m (N + 1))‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x (m (N + 1)))]) (hx_norm _)
      push_cast; linarith
  refine ⟨m, hm_mono, ?_⟩
  have hub_tend : Tendsto (fun N : ℕ ↦ (R ^ 2 + 2) * (((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [mul_zero, one_div] using
      (tendsto_const_nhds (x := R ^ 2 + 2)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero (fun N ↦ a.nonneg _) (fun N ↦ ?_) hub_tend
  dsimp only
  let sFH : Analysis.FormHilbert a :=
    ((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), x (m r)
  have hs_val : sFH.val = (((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), g (m r)) := by
    change (((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), x (m r)).val = _
    rw [Analysis.FormHilbert.val_smul]
    congr 1
    induction N + 1 with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, Analysis.FormHilbert.val_add, ih, Finset.sum_range_succ]
  calc a.form (((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), g (m r))
        (((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), g (m r))
      ≤ a.formNormSq sFH.val := by rw [hs_val]; exact a.form_le_formNormSq _
    _ = ‖sFH‖ ^ 2 := (Analysis.FormHilbert.norm_sq_eq_formNormSq sFH).symm
    _ = (((N : ℝ) + 1)⁻¹) ^ 2 * ‖∑ r ∈ Finset.range (N + 1), x (m r)‖ ^ 2 := by
        dsimp only [sFH]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow]
    _ ≤ (((N : ℝ) + 1)⁻¹) ^ 2 * (((N : ℝ) + 1) * (R ^ 2 + 2)) :=
        mul_le_mul_of_nonneg_left (hsum_norm_sq N) (sq_nonneg _)
    _ = (R ^ 2 + 2) * (((N : ℝ) + 1)⁻¹) := by
        have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma contBoundaryTrace_finset_sum {Ω : Opens E} {ι : Type*} (s : Finset ι)
    (f : ι → Analysis.h1ContCompact Ω) :
    contBoundaryTrace Ω (∑ i ∈ s, f i) = ∑ i ∈ s, contBoundaryTrace Ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, contBoundaryTrace_add, ih, Finset.sum_insert ha]

/-- Unified contradiction engine for Theorem 3.6 $(\Rightarrow)$: given a compact polar subset
$K \subseteq B(z_0, r) \subseteq \partial\Omega$ where $\kappa(B(z_0, r)) + \hat{\theta}(B(z_0, r))
< \infty$ and an open neighborhood $V \subseteq E$ of $K$ with $V \cap \partial\Omega \subseteq
B(z_0, r)$, closability implies both $\kappa(K) = 0$ and $\theta(K \times C) = 0$ whenever
$V \cap C = \emptyset$. -/
private lemma closable_polar_compact_vanish {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hclos : Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ))
    {z₀ : Boundary Ω} {r : ℝ} (hfin_k : κ (Metric.ball z₀ r) < ⊤)
    (hfin_t : hatTheta θ (Metric.ball z₀ r) < ⊤)
    {K : Set (Boundary Ω)} (hK : IsCompact K) (hK_pol : Analysis.IsRelPolar Ω (Subtype.val '' K))
    {V : Set E} (hV_open : IsOpen V) (hKV : Subtype.val '' K ⊆ V)
    (hV_ball : ∀ z : Boundary Ω, z.1 ∈ V → z ∈ Metric.ball z₀ r) :
    κ K = 0 ∧ ∀ C : Set (Boundary Ω), IsCompact C → (∀ z ∈ C, z.1 ∉ V) →
      liftJumpMeasure θ (K ×ˢ C) = 0 := by
  obtain ⟨v, hv01, hv1, hv_norm⟩ := Analysis.exists_contCompact_unit_on_compact_of_isRelPolar hΩ
    (hK.image continuous_subtype_val)
    (by rintro _ ⟨z, _, rfl⟩; exact frontier_subset_closure z.2) hK_pol
  obtain ⟨ψ, hψ, hψ01, hψ_one, hψ_cpt, hψ_ts⟩ :=
    (hK.image continuous_subtype_val).exists_contDiff_cutoff hV_open hKV
  obtain ⟨Cψ, hCψ⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ_cpt.fderiv (𝕜 := ℝ))
  let M : ℝ := max 1 Cψ
  have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
  have hψM : ∀ x ∈ Ω, |ψ x| ≤ M := fun x _ ↦ by
    have hx := hψ01 (mem_range_self x)
    exact (abs_of_nonneg hx.1).trans_le (hx.2.trans (le_max_left 1 Cψ))
  have hgM : ∀ x ∈ Ω, ‖_root_.gradient ψ x‖ ≤ M := fun x _ ↦ by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (hCψ x).trans (le_max_right 1 Cψ)
  let w : ℕ → W1p volume Ω 2 :=
    fun n ↦ TauCeti.W1p.contDiffSMul ψ hψ hM0 hψM hgM (v n : W1p volume Ω 2)
  have hw_cc (n : ℕ) : w n ∈ Analysis.h1ContCompact Ω :=
    Analysis.contDiffSMul_mem_h1ContCompact hψ hM0 hψM hgM (v n).2
  have hw_tr_01 (n : ℕ) (z : Boundary Ω) :
      0 ≤ contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z ∧ contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z ≤ 1 := by
    rw [contBoundaryTrace_apply]
    dsimp only [w]
    rw [Analysis.contCompactRep_contDiffSMul]
    have h1 := hψ01 (mem_range_self z.1)
    have h2 := hv01 n ⟨z.1, frontier_subset_closure z.2⟩
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hw_tr_K (n : ℕ) {z : Boundary Ω} (hzK : z ∈ K) :
      contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z = 1 := by
    rw [contBoundaryTrace_apply]
    dsimp only [w]
    rw [Analysis.contCompactRep_contDiffSMul,
      (interior_subset (hψ_one ⟨z, hzK, rfl⟩) : ψ z.1 = 1),
      (hv1 n z.1 ⟨z, hzK, rfl⟩).2, mul_one]
  have hw_tr_out (n : ℕ) {z : Boundary Ω} (hzV : z.1 ∉ V) :
      contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z = 0 := by
    rw [contBoundaryTrace_apply]
    dsimp only [w]
    rw [Analysis.contCompactRep_contDiffSMul,
      Function.notMem_support.mp (fun hs ↦ hzV (hψ_ts (subset_tsupport _ hs))), zero_mul]
  let B₀ : Set (Boundary Ω) := Metric.ball z₀ r
  have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
  let J₀ : Set (OffDiagBoundary Ω) := {q | q.1.1 ∈ B₀} ∪ {q | q.1.2 ∈ B₀}
  have hJ₀_meas : MeasurableSet J₀ :=
    ((measurable_fst.comp measurable_subtype_coe) hB₀_meas).union
      ((measurable_snd.comp measurable_subtype_coe) hB₀_meas)
  have hθ_J₀ : θ J₀ < ⊤ := by
    calc θ J₀ ≤ θ {q | q.1.1 ∈ B₀} + θ {q | q.1.2 ∈ B₀} := measure_union_le _ _
      _ = hatTheta θ B₀ + hatTheta θ B₀ := by
          rw [← hatTheta_apply θ hB₀_meas, ← hatTheta_apply_snd hsym hB₀_meas]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin_t, hfin_t⟩
  have hmem_k (n : ℕ) : MemLp (contBoundaryTrace Ω ⟨w n, hw_cc n⟩) 2 κ := by
    rw [memLp_two_iff_integrable_sq
      (measurable_contBoundaryTrace Ω ⟨w n, hw_cc n⟩).aestronglyMeasurable]
    refine ((integrableOn_const (C := (1 : ℝ)) hfin_k.ne).integrable_indicator hB₀_meas).mono'
      ((measurable_contBoundaryTrace Ω ⟨w n, hw_cc n⟩).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ B₀
    · rw [indicator_of_mem hz]; nlinarith [(hw_tr_01 n z).1, (hw_tr_01 n z).2]
    · have hzV : z.1 ∉ V := fun hV ↦ hz (hV_ball z hV)
      rw [indicator_of_notMem hz, hw_tr_out n hzV, zero_pow two_ne_zero]
  have hmem_t (n : ℕ) : MemLp (contJump Ω ⟨w n, hw_cc n⟩) 2 θ := by
    rw [memLp_two_iff_integrable_sq (measurable_contJump Ω ⟨w n, hw_cc n⟩).aestronglyMeasurable]
    refine ((integrableOn_const (C := (1 : ℝ)) hθ_J₀.ne).integrable_indicator hJ₀_meas).mono'
      ((measurable_contJump Ω ⟨w n, hw_cc n⟩).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hq : q ∈ J₀
    · rw [indicator_of_mem hq, contJump_apply]
      have h1 := hw_tr_01 n q.1.1; have h2 := hw_tr_01 n q.1.2
      nlinarith
    · have hq1 : q.1.1.1 ∉ V := fun hV ↦ hq (Or.inl (hV_ball q.1.1 hV))
      have hq2 : q.1.2.1 ∉ V := fun hV ↦ hq (Or.inr (hV_ball q.1.2 hV))
      rw [indicator_of_notMem hq, contJump_apply, hw_tr_out n hq1, hw_tr_out n hq2, sub_self,
        zero_pow two_ne_zero]
  have hw_pre (n : ℕ) : w n ∈ preDomainW1p Ω κ θ :=
    mem_preDomainW1p_iff.mpr ⟨hw_cc n, hmem_k n, hmem_t n⟩
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    let T := TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := Ω) (p := 2) ψ hψ hM0 hψM hgM
    have hv0 : Tendsto (fun n ↦ ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm
    have hT := (T.continuous.tendsto 0).comp hv0
    rw [ContinuousLinearMap.map_zero] at hT
    exact hT.congr fun n ↦
      TauCeti.W1p.contDiffSMulL_apply (mu := volume) (Omega := Ω) (p := 2) hψ hM0 hψM hgM
        ((v n : Analysis.h1ContCompact Ω) : W1p volume Ω 2)
  obtain ⟨M_w, hM_w⟩ := (Metric.isBounded_range_of_tendsto _ hw_tend).subset_closedBall 0
  let a := Analysis.closureForm (dense_preDomain Ω κ θ) hclos
  let f : ℕ → preDomain Ω κ θ := fun n ↦ ⟨W1p.value (w n), value_mem_preDomain (hw_pre n)⟩
  let g : ℕ → a.domain := fun n ↦
    ⟨(f n : L2Omega Ω),
      Analysis.le_closureForm_domain (dense_preDomain Ω κ θ) hclos (f n).2⟩
  have hg_form_eq (h : preDomain Ω κ θ) :
      a.form ⟨(h : L2Omega Ω), Analysis.le_closureForm_domain (dense_preDomain Ω κ θ) hclos h.2⟩
        ⟨(h : L2Omega Ω), Analysis.le_closureForm_domain (dense_preDomain Ω κ θ) hclos h.2⟩ =
        nonlocalRobinPreForm Ω κ θ h h :=
    Analysis.closureForm_apply_coe (dense_preDomain Ω κ θ) hclos h h
  have h_int_k_le (n : ℕ) :
      ∫ z, contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z * contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z ∂κ ≤
        κ.real B₀ := by
    calc ∫ z, contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z * contBoundaryTrace Ω ⟨w n, hw_cc n⟩ z ∂κ
        ≤ ∫ z, B₀.indicator (fun _ ↦ (1 : ℝ)) z ∂κ := by
          refine integral_mono ((hmem_k n).integrable_mul (hmem_k n))
            ((integrableOn_const hfin_k.ne).integrable_indicator isOpen_ball.measurableSet)
            fun z ↦ ?_
          by_cases hz : z ∈ B₀
          · rw [indicator_of_mem hz]
            nlinarith [(hw_tr_01 n z).1, (hw_tr_01 n z).2]
          · have hzV : z.1 ∉ V := fun hV ↦ hz (hV_ball z hV)
            rw [indicator_of_notMem hz, hw_tr_out n hzV, mul_zero]
      _ = κ.real B₀ := by
          rw [integral_indicator_const _ hB₀_meas, smul_eq_mul, mul_one]
  have h_int_t_le (n : ℕ) :
      ∫ q, contJump Ω ⟨w n, hw_cc n⟩ q * contJump Ω ⟨w n, hw_cc n⟩ q ∂θ ≤ θ.real J₀ := by
    calc ∫ q, contJump Ω ⟨w n, hw_cc n⟩ q * contJump Ω ⟨w n, hw_cc n⟩ q ∂θ
        ≤ ∫ q, J₀.indicator (fun _ ↦ (1 : ℝ)) q ∂θ := by
          refine integral_mono ((hmem_t n).integrable_mul (hmem_t n))
            ((integrableOn_const hθ_J₀.ne).integrable_indicator hJ₀_meas) fun q ↦ ?_
          by_cases hq : q ∈ J₀
          · rw [indicator_of_mem hq, contJump_apply]
            have h1 := hw_tr_01 n q.1.1; have h2 := hw_tr_01 n q.1.2
            nlinarith
          · have hq1 : q.1.1.1 ∉ V := fun hV ↦ hq (Or.inl (hV_ball q.1.1 hV))
            have hq2 : q.1.2.1 ∉ V := fun hV ↦ hq (Or.inr (hV_ball q.1.2 hV))
            rw [indicator_of_notMem hq, contJump_apply, hw_tr_out n hq1, hw_tr_out n hq2,
              sub_self, mul_zero]
      _ = θ.real J₀ := by rw [integral_indicator_const _ hJ₀_meas, smul_eq_mul, mul_one]
  have hg_bdd (n : ℕ) : a.form (g n) (g n) ≤ max M_w 0 ^ 2 + κ.real B₀ + θ.real J₀ := by
    rw [hg_form_eq (f n)]
    dsimp only [f]
    rw [nonlocalRobinPreForm_apply_w1p κ θ (hw_pre n) (hw_pre n) (hw_cc n) (hw_cc n),
      real_inner_self_eq_norm_sq]
    have hwn : ‖w n‖ ≤ max M_w 0 :=
      (by simpa [Metric.mem_closedBall] using hM_w ⟨n, rfl⟩ : ‖w n‖ ≤ M_w).trans (le_max_left _ _)
    have hgrad_le : ‖W1p.gradient (w n)‖ ^ 2 ≤ max M_w 0 ^ 2 := by
      have h1 : ‖W1p.gradient (w n)‖ ^ 2 ≤ ‖w n‖ ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖W1p.value (w n)‖]
      exact h1.trans (sq_le_sq' (by linarith [norm_nonneg (w n), le_max_right M_w 0]) hwn)
    linarith [h_int_k_le n, h_int_t_le n]
  have hg_l2 : Tendsto (fun n ↦ (g n : L2Omega Ω)) atTop (𝓝 0) := by
    have hv := ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.tendsto 0).comp
      hw_tend
    rw [ContinuousLinearMap.map_zero] at hv
    exact hv.congr fun n ↦ TauCeti.W1p.valueL_apply (w n)
  obtain ⟨m, _, hcesaro⟩ := exists_cesaro_tendsto_zero_of_bdd_form a g hg_bdd hg_l2
  let W : ℕ → W1p volume Ω 2 :=
    fun N ↦ ((N + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), w (m i)
  have hW_pre (N : ℕ) : W N ∈ preDomainW1p Ω κ θ :=
    (preDomainW1p Ω κ θ).smul_mem _ ((preDomainW1p Ω κ θ).sum_mem fun i _ ↦ hw_pre (m i))
  have hW_cc (N : ℕ) : W N ∈ Analysis.h1ContCompact Ω :=
    (Analysis.h1ContCompact Ω).smul_mem _
      ((Analysis.h1ContCompact Ω).sum_mem fun i _ ↦ hw_cc (m i))
  have hW_tr (N : ℕ) : contBoundaryTrace Ω ⟨W N, hW_cc N⟩ =
      ((N + 1 : ℝ)⁻¹) •
        ∑ i ∈ Finset.range (N + 1), contBoundaryTrace Ω ⟨w (m i), hw_cc (m i)⟩ := by
    have hmk : (⟨W N, hW_cc N⟩ : Analysis.h1ContCompact Ω) =
        ((N + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (N + 1), ⟨w (m i), hw_cc (m i)⟩ := by
      apply SetLike.coe_eq_coe.mp
      rw [submodule_coe_smul, submodule_coe_sum]
    rw [hmk, contBoundaryTrace_smul, contBoundaryTrace_finset_sum]
  have hW_K (N : ℕ) {z : Boundary Ω} (hzK : z ∈ K) :
      contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z = 1 := by
    rw [hW_tr N, Pi.smul_apply, Finset.sum_apply,
      Finset.sum_congr rfl (fun i _ ↦ hw_tr_K (m i) hzK), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have hW_out (N : ℕ) {z : Boundary Ω} (hzV : z.1 ∉ V) :
      contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z = 0 := by
    rw [hW_tr N, Pi.smul_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun i _ ↦ hw_tr_out (m i) hzV), smul_zero]
  have hform_cesaro : Tendsto (fun N : ℕ ↦
      nonlocalRobinPreForm Ω κ θ ⟨W1p.value (W N), value_mem_preDomain (hW_pre N)⟩
        ⟨W1p.value (W N), value_mem_preDomain (hW_pre N)⟩) atTop (𝓝 0) := by
    refine hcesaro.congr fun N ↦ ?_
    dsimp only
    have hs_eq : (((N + 1 : ℝ)⁻¹) • ∑ r ∈ Finset.range (N + 1), g (m r)) =
        ⟨W1p.value (W N),
          Analysis.le_closureForm_domain (dense_preDomain Ω κ θ) hclos
            (value_mem_preDomain (hW_pre N))⟩ := by
      apply SetLike.coe_eq_coe.mp
      rw [submodule_coe_smul, submodule_coe_sum]
      dsimp only [W, g, f]
      rw [w1p_value_smul, w1p_value_sum]
    rw [hs_eq, hg_form_eq ⟨W1p.value (W N), value_mem_preDomain (hW_pre N)⟩]
  have hmem_W_kN (N : ℕ) : MemLp (contBoundaryTrace Ω ⟨W N, hW_cc N⟩) 2 κ := by
    obtain ⟨_, hk, _⟩ := mem_preDomainW1p_iff.mp (hW_pre N); exact hk
  have hmem_W_tN (N : ℕ) : MemLp (contJump Ω ⟨W N, hW_cc N⟩) 2 θ := by
    obtain ⟨_, _, ht⟩ := mem_preDomainW1p_iff.mp (hW_pre N); exact ht
  have hKB₀ : K ⊆ B₀ := fun z hz ↦ hV_ball z (hKV ⟨z, hz, rfl⟩)
  have hκK_fin : κ K < ⊤ := (measure_mono hKB₀).trans_lt hfin_k
  refine ⟨?_, fun C hC hCV ↦ ?_⟩
  · have hle0 : κ.real K ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hform_cesaro
        (Eventually.of_forall fun N ↦ ?_)
      dsimp only
      rw [nonlocalRobinPreForm_apply_w1p κ θ (hW_pre N) (hW_pre N) (hW_cc N) (hW_cc N),
        real_inner_self_eq_norm_sq]
      have hnn_j : 0 ≤ ∫ q, contJump Ω ⟨W N, hW_cc N⟩ q * contJump Ω ⟨W N, hW_cc N⟩ q ∂θ :=
        integral_nonneg fun _ ↦ mul_self_nonneg _
      have hk_ge : κ.real K ≤
          ∫ z, contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z * contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z ∂κ := by
        calc κ.real K = ∫ z, K.indicator (fun _ ↦ (1 : ℝ)) z ∂κ := by
              rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_one]
          _ ≤ ∫ z, contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z *
                contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z ∂κ := by
              refine integral_mono
                ((integrableOn_const hκK_fin.ne).integrable_indicator hK.isClosed.measurableSet)
                ((hmem_W_kN N).integrable_mul (hmem_W_kN N)) fun z ↦ ?_
              by_cases hz : z ∈ K
              · rw [indicator_of_mem hz, hW_K N hz, mul_one]
              · rw [indicator_of_notMem hz]; exact mul_self_nonneg _
      linarith [sq_nonneg ‖W1p.gradient (W N)‖]
    have hreal0 : κ.real K = 0 := le_antisymm hle0 measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right hκK_fin.ne
  · let KC : Set (OffDiagBoundary Ω) := Subtype.val ⁻¹' (K ×ˢ C)
    have hKC_meas : MeasurableSet KC :=
      measurable_subtype_coe (hK.isClosed.measurableSet.prod hC.isClosed.measurableSet)
    have hKC_fin : θ KC < ⊤ :=
      (measure_mono (t := J₀) (fun q (hq : q ∈ KC) ↦ Or.inl (hKB₀ hq.1))).trans_lt hθ_J₀
    have hle0 : θ.real KC ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hform_cesaro
        (Eventually.of_forall fun N ↦ ?_)
      dsimp only
      rw [nonlocalRobinPreForm_apply_w1p κ θ (hW_pre N) (hW_pre N) (hW_cc N) (hW_cc N),
        real_inner_self_eq_norm_sq]
      have hnn_k : 0 ≤ ∫ z, contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z *
          contBoundaryTrace Ω ⟨W N, hW_cc N⟩ z ∂κ := integral_nonneg fun _ ↦ mul_self_nonneg _
      have ht_ge : θ.real KC ≤
          ∫ q, contJump Ω ⟨W N, hW_cc N⟩ q * contJump Ω ⟨W N, hW_cc N⟩ q ∂θ := by
        calc θ.real KC = ∫ q, KC.indicator (fun _ ↦ (1 : ℝ)) q ∂θ := by
              rw [integral_indicator_const _ hKC_meas, smul_eq_mul, mul_one]
          _ ≤ ∫ q, contJump Ω ⟨W N, hW_cc N⟩ q * contJump Ω ⟨W N, hW_cc N⟩ q ∂θ := by
              refine integral_mono
                ((integrableOn_const hKC_fin.ne).integrable_indicator hKC_meas)
                ((hmem_W_tN N).integrable_mul (hmem_W_tN N)) fun q ↦ ?_
              by_cases hq : q ∈ KC
              · rw [indicator_of_mem hq, contJump_apply, hW_K N hq.1, hW_out N (hCV q.1.2 hq.2),
                  sub_zero, mul_one]
              · rw [indicator_of_notMem hq]; exact mul_self_nonneg _
      linarith [sq_nonneg ‖W1p.gradient (W N)‖]
    have hreal0 : θ.real KC = 0 := le_antisymm hle0 measureReal_nonneg
    rw [liftJumpMeasure_apply θ (hK.isClosed.measurableSet.prod hC.isClosed.measurableSet)]
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right hKC_fin.ne

/-- Theorem 3.6 $(\Rightarrow)$ (`main.tex:345–347, 358–425`): on a bounded open set $\Omega$,
for any Borel measure $\kappa$ on $\partial\Omega$ and symmetric Radon (`IsLocallyFiniteMeasure`)
jump measure $\theta$, if $(\mathcal{E}_{\kappa,\theta}, E)$ is closable, then $(\kappa, \theta)$
is admissible on $\Gamma_{\kappa,\theta}$ (`IsAdmissibleOnGamma κ θ`). -/
theorem theorem_3_6_isAdmissibleOnGamma_of_closable {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)} [IsLocallyFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ)
    (hclos : Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ)) :
    IsAdmissibleOnGamma κ θ := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  rw [isAdmissibleOnGamma_iff]
  intro A hA hA_sub hA_pol
  let rad : gammaLocus κ θ → ℝ := fun z ↦ (mem_gammaLocus_iff.mp z.2).choose
  have hrad_pos (z : gammaLocus κ θ) : 0 < rad z :=
    (mem_gammaLocus_iff.mp z.2).choose_spec.1
  have hrad_fin (z : gammaLocus κ θ) :
      κ (Metric.ball z.1 (rad z)) + hatTheta θ (Metric.ball z.1 (rad z)) < ⊤ :=
    (mem_gammaLocus_iff.mp z.2).choose_spec.2
  let U : gammaLocus κ θ → Set (Boundary Ω) := fun z ↦ Metric.ball z.1 (rad z)
  obtain ⟨t, ht_cnt, ht_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U (fun _ ↦ Metric.isOpen_ball)
  have hA_cov : A = ⋃ z ∈ t, (A ∩ U z) := by
    ext w; constructor
    · intro hw
      have hw_i : w ∈ ⋃ z, U z :=
        mem_iUnion.mpr ⟨⟨w, hA_sub hw⟩, Metric.mem_ball_self (hrad_pos _)⟩
      rw [← ht_eq] at hw_i
      obtain ⟨z, hzt, hwU⟩ := mem_iUnion₂.mp hw_i
      exact mem_biUnion hzt ⟨hw, hwU⟩
    · intro hw; obtain ⟨_, _, h1, _⟩ := mem_iUnion₂.mp hw; exact h1
  rw [hA_cov]
  refine (measure_biUnion_null_iff ht_cnt).mpr fun z _ ↦ ?_
  have hfin_k : κ (U z) < ⊤ := (le_self_add.trans_lt (hrad_fin z))
  have hfin_t : hatTheta θ (U z) < ⊤ := (le_add_self.trans_lt (hrad_fin z))
  rw [FunLike.coe_add, Pi.add_apply]
  have hk_zero : κ (A ∩ U z) = 0 := by
    by_contra hne
    have : IsFiniteMeasure (κ.restrict (U z)) := ⟨by simp [hfin_k]⟩
    obtain ⟨K', hK'_sub, hK'_cpt, hK'_pos⟩ :=
      (hA.inter isOpen_ball.measurableSet).exists_lt_isCompact (μ := κ.restrict (U z))
        (by rw [Measure.restrict_apply (hA.inter isOpen_ball.measurableSet), inter_assoc,
              inter_self]; exact pos_iff_ne_zero.mpr hne)
    have hK'_pos_k : 0 < κ K' :=
      hK'_pos.trans_le (Measure.restrict_apply_le _ _)
    have hK'_pol : Analysis.IsRelPolar Ω (Subtype.val '' K') :=
      Analysis.isRelPolar_mono (image_mono (hK'_sub.trans inter_subset_left)) hA_pol
    have hK'_ball : Subtype.val '' K' ⊆ Metric.ball z.1.1 (rad z) := by
      rintro _ ⟨w, hw, rfl⟩; exact (hK'_sub hw).2
    have h0 := (closable_polar_compact_vanish hΩ hsym hclos hfin_k hfin_t hK'_cpt hK'_pol
      Metric.isOpen_ball hK'_ball (fun w hw ↦ hw)).1
    exact hK'_pos_k.ne' h0
  have ht_zero : hatTheta θ (A ∩ U z) = 0 := by
    by_contra hne
    obtain ⟨K, C, hK_cpt, hC_cpt, hdisj, hK_sub, hKC_pos⟩ :=
      lemma_3_5_exists_disjoint_compact_pos_theta θ (hA.inter isOpen_ball.measurableSet)
        (pos_iff_ne_zero.mpr hne)
    have hK_pol : Analysis.IsRelPolar Ω (Subtype.val '' K) :=
      Analysis.isRelPolar_mono (image_mono (hK_sub.trans inter_subset_left)) hA_pol
    let V : Set E := Metric.ball z.1.1 (rad z) ∩ (Subtype.val '' C)ᶜ
    have hV_open : IsOpen V :=
      Metric.isOpen_ball.inter (hC_cpt.image continuous_subtype_val).isClosed.isOpen_compl
    have hKV : Subtype.val '' K ⊆ V := by
      rintro _ ⟨w, hwK, rfl⟩
      refine ⟨(hK_sub hwK).2, ?_⟩
      rintro ⟨c, hcC, hwc⟩
      exact Set.disjoint_left.mp hdisj hwK (Subtype.ext hwc.symm ▸ hcC)
    have h0 := (closable_polar_compact_vanish hΩ hsym hclos hfin_k hfin_t hK_cpt hK_pol hV_open
      hKV (fun w hw ↦ hw.1)).2 C hC_cpt (fun c hc hV ↦ hV.2 ⟨c, hc, rfl⟩)
    exact hKC_pos.ne' h0
  simp [hk_zero, ht_zero]

end Necessity

section CounterexampleAndIff

private lemma summable_four_inv_prod :
    Summable (fun p : ℕ × ℕ ↦ 2 * (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1)) := by
  have h1 : Summable (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hprod : Summable (fun p : ℕ × ℕ ↦ (4⁻¹ : ℝ) ^ p.1 * (4⁻¹ : ℝ) ^ p.2) :=
    Summable.mul_of_nonneg h1 h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (hprod.mul_left (2 * (4⁻¹ : ℝ))).congr fun p ↦ ?_
  rw [pow_add, pow_add, pow_one]; ring

section AbstractGammaCounterexample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_dense_seq_compl {Ω : Opens E} {z₀ z₁ : Boundary Ω} (hz01 : z₀ ≠ z₁)
    (rot : ℝ → Boundary Ω → Boundary Ω)
    (hrot : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z : Boundary Ω, rot α z ≠ z ∧ dist (rot α z) z ≤ α) :
    ∃ d : ℕ → Boundary Ω, (∀ k, d k ≠ z₀) ∧ DenseRange d := by
  classical
  have : Nonempty (Boundary Ω) := ⟨z₁⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq (Boundary Ω)
  let d : ℕ → Boundary Ω := fun k ↦ if d₀ k = z₀ then z₁ else d₀ k
  have hne (k : ℕ) : d k ≠ z₀ := by
    dsimp only [d]; split_ifs with h
    · exact hz01.symm
    · exact h
  refine ⟨d, hne, Metric.denseRange_iff.mpr fun z r hr ↦ ?_⟩
  let α : ℝ := min (r / 3) (1 / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_lt1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let y : Boundary Ω := if z = z₀ then rot α z₀ else z
  have hy_ne : y ≠ z₀ := by
    dsimp only [y]; split_ifs with hz
    · exact (hrot hα_pos hα_lt1 z₀).1
    · exact hz
  have hy_dist : dist y z ≤ r / 3 := by
    dsimp only [y]; split_ifs with hz
    · rw [hz]
      exact (hrot hα_pos hα_lt1 z₀).2.trans (min_le_left _ _)
    · rw [dist_self]; positivity
  let δ : ℝ := min (r / 3) (dist y z₀)
  have hδ : 0 < δ := lt_min (by positivity) (dist_pos.mpr hy_ne)
  obtain ⟨k, hk⟩ := hd₀.exists_dist_lt y hδ
  have hk_ne : d₀ k ≠ z₀ := fun heq ↦ by
    have hk_lt : dist y (d₀ k) < dist y z₀ := hk.trans_le (min_le_right _ _)
    rw [heq] at hk_lt
    exact hk_lt.ne rfl
  refine ⟨k, ?_⟩
  have hdk : d k = d₀ k := by dsimp only [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne
  rw [dist_comm, hdk]
  calc dist (d₀ k) z ≤ dist (d₀ k) y + dist y z := dist_triangle _ _ _
    _ < δ + r / 3 := add_lt_add_of_lt_of_le (by rwa [dist_comm]) hy_dist
    _ ≤ r / 3 + r / 3 := add_le_add_left (min_le_left _ _) _
    _ < r := by linarith

private lemma exists_localized_polar_seq {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z₀ z₁ : Boundary Ω} (hz01 : z₀ ≠ z₁) (hz₀_pol : IsRelativelyPolarSet Ω {z₀.1}) :
    ∃ w : ℕ → Analysis.h1ContCompact Ω,
      (∀ n, ‖(w n : W1p volume Ω 2)‖ ≤ (2⁻¹ : ℝ) ^ n) ∧
      (∀ n, contBoundaryTrace Ω (w n) z₀ = 1) ∧
      (∀ n, contBoundaryTrace Ω (w n) z₁ = 0) ∧
      ∀ (n : ℕ) (z : Boundary Ω), (2⁻¹ : ℝ) ^ n ≤ dist z z₀ →
        contBoundaryTrace Ω (w n) z = 0 := by
  obtain ⟨v, _, hv1, hv_norm⟩ := Analysis.exists_contCompact_unit_on_compact_of_isRelPolar
    hΩ isCompact_singleton (singleton_subset_iff.mpr (frontier_subset_closure z₀.2))
    (Analysis.isRelPolar_iff.mpr (isRelativelyPolarSet_iff.mp hz₀_pol))
  have hd01 : 0 < dist z₁ z₀ := dist_pos.mpr hz01.symm
  have hex_w (n : ℕ) : ∃ w : Analysis.h1ContCompact Ω,
      ‖(w : W1p volume Ω 2)‖ ≤ (2⁻¹ : ℝ) ^ n ∧
      contBoundaryTrace Ω w z₀ = 1 ∧
      ∀ z : Boundary Ω, min (dist z₁ z₀) ((2⁻¹ : ℝ) ^ n) ≤ dist z z₀ →
        contBoundaryTrace Ω w z = 0 := by
    let rn : ℝ := min (dist z₁ z₀) ((2⁻¹ : ℝ) ^ n)
    have hrn_pos : 0 < rn := lt_min hd01 (pow_pos (by norm_num) n)
    have hpown : 0 < (2⁻¹ : ℝ) ^ n := pow_pos (by norm_num) n
    obtain ⟨ψ, hψ, hψ01, hψ_one, hψ_cpt, hψ_ts⟩ :=
      isCompact_singleton.exists_contDiff_cutoff
        (Metric.isOpen_ball (x := z₀.1) (ε := rn))
        (singleton_subset_iff.mpr (Metric.mem_ball_self hrn_pos))
    obtain ⟨Cψ, hCψ⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hψ_cpt.fderiv (𝕜 := ℝ))
    let M : ℝ := max 1 Cψ
    have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
    have hψM : ∀ x ∈ Ω, |ψ x| ≤ M := fun x _ ↦
      (abs_of_nonneg (hψ01 (mem_range_self x)).1).trans_le
        ((hψ01 (mem_range_self x)).2.trans (le_max_left 1 Cψ))
    have hgM : ∀ x ∈ Ω, ‖_root_.gradient ψ x‖ ≤ M := fun x _ ↦ by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map]
      exact (hCψ x).trans (le_max_right 1 Cψ)
    let T := TauCeti.W1p.contDiffSMulL (mu := volume) (Omega := Ω) (p := 2) ψ hψ hM0 hψM hgM
    have hv0 : Tendsto (fun k ↦ T ((v k : Analysis.h1ContCompact Ω) : W1p volume Ω 2))
        atTop (𝓝 0) := by
      have hT := (T.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm)
      rwa [ContinuousLinearMap.map_zero] at hT
    obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hv0).eventually
      (Metric.closedBall_mem_nhds 0 hpown)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    let wk : W1p volume Ω 2 :=
      TauCeti.W1p.contDiffSMul ψ hψ hM0 hψM hgM ((v k : Analysis.h1ContCompact Ω) : W1p volume Ω 2)
    have hwk_cc : wk ∈ Analysis.h1ContCompact Ω :=
      Analysis.contDiffSMul_mem_h1ContCompact hψ hM0 hψM hgM (v k).2
    have hwk_norm : ‖wk‖ ≤ (2⁻¹ : ℝ) ^ n := by
      rwa [TauCeti.W1p.contDiffSMulL_apply (mu := volume) (Omega := Ω) (p := 2) hψ hM0 hψM hgM
        ((v k : Analysis.h1ContCompact Ω) : W1p volume Ω 2)] at hk
    refine ⟨⟨wk, hwk_cc⟩, hwk_norm, ?_, ?_⟩
    · rw [contBoundaryTrace_apply, Analysis.contCompactRep_contDiffSMul,
        (interior_subset (hψ_one (mem_singleton _)) : ψ z₀.1 = 1),
        (hv1 k z₀.1 (mem_singleton _)).2, mul_one]
    · intro z hz
      rw [contBoundaryTrace_apply, Analysis.contCompactRep_contDiffSMul]
      have hz_out : ψ z.1 = 0 := Function.notMem_support.mp fun hs ↦ by
        have hball : z.1 ∈ Metric.ball z₀.1 rn := hψ_ts (subset_tsupport _ hs)
        rw [Metric.mem_ball] at hball
        exact hball.not_ge hz
      rw [hz_out, zero_mul]
  choose w hw_norm hw_z0 hw_out using hex_w
  exact ⟨w, hw_norm, hw_z0, fun n ↦ hw_out n z₁ (min_le_left _ _),
    fun n z hz ↦ hw_out n z ((min_le_right _ _).trans hz)⟩

private lemma converse_gamma_counterexample_of_rot {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {z₀ z₁ : Boundary Ω} (hz01 : z₀ ≠ z₁)
    (hz₀_pol : IsRelativelyPolarSet Ω {z₀.1})
    (rot : ℝ → Boundary Ω → Boundary Ω)
    (hrot : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z : Boundary Ω, rot α z ≠ z ∧ dist (rot α z) z ≤ α) :
    ∃ θ' : Measure (OffDiagBoundary Ω),
      IsLocallyFiniteMeasure θ' ∧
      IsSymmetricJumpMeasure θ' ∧
      gammaLocus (0 : Measure (Boundary Ω)) θ' = ∅ ∧
      IsAdmissibleOnGamma (0 : Measure (Boundary Ω)) θ' ∧
      ¬ Analysis.IsClosableForm (preDomain Ω 0 θ') (nonlocalRobinPreForm Ω 0 θ') := by
  obtain ⟨w, hw_norm, hw_z0, hw_z1, hw_out⟩ := exists_localized_polar_seq hΩ hz01 hz₀_pol
  obtain ⟨d, hd_ne, hd_dense⟩ := exists_dense_seq_compl hz01 rot hrot
  have hex_Mk (k : ℕ) : ∃ M : ℕ, (2⁻¹ : ℝ) ^ M < dist (d k) z₀ / 3 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).eventually
      (gt_mem_nhds (div_pos (dist_pos.mpr (hd_ne k)) (by norm_num)))).exists
  choose M_k hM_k using hex_Mk
  let idx : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2 + M_k p.1
  have hex_α (p : ℕ × ℕ) : ∃ α : ℝ,
      0 < α ∧ α < 1 / ((p.1 : ℝ) + (p.2 : ℝ) + 2) ∧ α < dist (d p.1) z₀ / 3 ∧
      ∀ j ≤ idx p, |contBoundaryTrace Ω (w j) (rot α (d p.1)) -
        contBoundaryTrace Ω (w j) (d p.1)| ≤ (2⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := by
    have hε : 0 < (2⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := pow_pos (by norm_num) _
    choose δ_fn hδ_pos hδ_lt using fun j ↦
      Metric.continuousAt_iff.mp (continuous_contBoundaryTrace Ω (w j)).continuousAt _ hε
    let δ₀ : ℝ := (Finset.range (idx p + 1)).inf' Finset.nonempty_range_add_one δ_fn
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
    let bnd : ℝ := min (1 / ((p.1 : ℝ) + (p.2 : ℝ) + 2)) (min (dist (d p.1) z₀ / 3) δ₀)
    have hbnd_pos : 0 < bnd :=
      lt_min (by positivity) (lt_min (div_pos (dist_pos.mpr (hd_ne p.1)) (by norm_num)) hδ₀_pos)
    refine ⟨bnd / 2, half_pos hbnd_pos, (half_lt_self hbnd_pos).trans_le (min_le_left _ _),
      (half_lt_self hbnd_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      fun j hj ↦ ?_⟩
    have hα_lt1 : bnd / 2 < 1 :=
      ((half_lt_self hbnd_pos).trans_le (min_le_left _ _)).trans
        (by rw [div_lt_one (by positivity)]; linarith)
    have hdist_rot : dist (rot (bnd / 2) (d p.1)) (d p.1) < δ_fn j := by
      calc dist (rot (bnd / 2) (d p.1)) (d p.1)
          ≤ bnd / 2 := (hrot (half_pos hbnd_pos) hα_lt1 (d p.1)).2
        _ < bnd := half_lt_self hbnd_pos
        _ ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ δ_fn j := Finset.inf'_le _ (Finset.mem_range_succ_iff.mpr hj)
    exact (hδ_lt j hdist_rot).le
  choose α hα_pos hα_inv hα_z0 hα_jump using hex_α
  have hα_lt1 (p : ℕ × ℕ) : α p < 1 :=
    (hα_inv p).trans (by rw [div_lt_one (by positivity)]; linarith)
  let q' : ℕ × ℕ → OffDiagBoundary Ω := fun p ↦
    offDiagSwap ⟨(rot (α p) (d p.1), d p.1), (hrot (hα_pos p) (hα_lt1 p) (d p.1)).1⟩
  let term : ℕ × ℕ → Measure (OffDiagBoundary Ω) :=
    fun p ↦ Measure.dirac (q' p) + Measure.dirac (offDiagSwap (q' p))
  let θ_diag : Measure (OffDiagBoundary Ω) := Measure.sum term
  let θ₀ : Measure (OffDiagBoundary Ω) := antipodalJumpMeasure hz01
  let θ' : Measure (OffDiagBoundary Ω) := θ₀ + θ_diag
  have hloc_diag : IsLocallyFiniteMeasure θ_diag := by
    refine ⟨fun q₀ ↦ ?_⟩
    let δ : ℝ := dist q₀.1.1 q₀.1.2 / 3
    have hδ : 0 < δ := div_pos (dist_pos.mpr q₀.2) (by norm_num)
    let U : Set (OffDiagBoundary Ω) := {z | dist z.1.1 q₀.1.1 < δ ∧ dist z.1.2 q₀.1.2 < δ}
    have hU_open : IsOpen U :=
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).dist continuous_const)
        continuous_const).inter
        (isOpen_lt ((continuous_snd.comp continuous_subtype_val).dist continuous_const)
          continuous_const)
    refine ⟨U, hU_open.mem_nhds ⟨by simp [hδ], by simp [hδ]⟩, ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
    have hzero_off (p : ℕ × ℕ) (hp : p ∉ S) : term p U = 0 := by
      have hsum_ge : (M : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
        rcases hp with h1 | h2
        · linarith [show (M : ℝ) ≤ (p.1 : ℝ) from mod_cast h1, Nat.cast_nonneg (α := ℝ) p.2]
        · linarith [show (M : ℝ) ≤ (p.2 : ℝ) from mod_cast h2, Nat.cast_nonneg (α := ℝ) p.1]
      have hdist_qp : dist (q' p).1.1 (q' p).1.2 < δ := by
        have hle := (hrot (hα_pos p) (hα_lt1 p) (d p.1)).2
        have hd_eq : dist (q' p).1.1 (q' p).1.2 = dist (rot (α p) (d p.1)) (d p.1) := by
          dsimp only [q']; rw [offDiagSwap_fst, offDiagSwap_snd, dist_comm]
        rw [hd_eq]
        refine (hle.trans_lt (hα_inv p)).trans ?_
        rw [div_lt_iff₀ (by positivity)]
        have hM' : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
        nlinarith
      have hnot1 : q' p ∉ U := fun ⟨h1, h2⟩ ↦ by
        have htri := dist_triangle4 q₀.1.1 (q' p).1.1 (q' p).1.2 q₀.1.2
        rw [dist_comm q₀.1.1 (q' p).1.1] at htri
        dsimp [δ] at h1 h2 hdist_qp; linarith
      have hnot2 : offDiagSwap (q' p) ∉ U := fun ⟨h1, h2⟩ ↦ by
        rw [offDiagSwap_fst] at h1; rw [offDiagSwap_snd] at h2
        have htri := dist_triangle4 q₀.1.1 (q' p).1.2 (q' p).1.1 q₀.1.2
        rw [dist_comm q₀.1.1 (q' p).1.2, dist_comm (q' p).1.2 (q' p).1.1] at htri
        dsimp [δ] at h1 h2 hdist_qp; linarith
      dsimp only [term]
      simp [Measure.dirac_apply' _ hU_open.measurableSet, hnot1, hnot2]
    rw [Measure.sum_apply _ hU_open.measurableSet, tsum_eq_sum hzero_off]
    refine ENNReal.sum_lt_top.mpr fun p _ ↦ ?_
    dsimp only [term]
    rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hU_open.measurableSet,
      Measure.dirac_apply' _ hU_open.measurableSet]
    exact ENNReal.add_lt_top.mpr
      ⟨(Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _).trans_lt ENNReal.one_lt_top,
       (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _).trans_lt ENNReal.one_lt_top⟩
  have hloc_θ' : IsLocallyFiniteMeasure θ' := by
    refine ⟨fun q₀ ↦ ?_⟩
    obtain ⟨U, hU_nhds, hU_fin⟩ := hloc_diag.1 q₀
    refine ⟨U, hU_nhds, ?_⟩
    dsimp only [θ']
    rw [FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top θ₀ U, hU_fin⟩
  have hsym_diag : IsSymmetricJumpMeasure θ_diag := by
    rw [isSymmetricJumpMeasure_iff]; ext A hA
    rw [Measure.map_apply measurable_offDiagSwap hA,
      Measure.sum_apply _ (measurable_offDiagSwap hA), Measure.sum_apply _ hA]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term]
    rw [FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      dirac_preimage_offDiagSwap _ hA, dirac_preimage_offDiagSwap _ hA,
      offDiagSwap_involutive, add_comm]
  have hsym_θ' : IsSymmetricJumpMeasure θ' :=
    (isSymmetricJumpMeasure_antipodalJumpMeasure hz01).add hsym_diag
  have hinf_diag : IsLocallyInfiniteEverywhere (hatTheta θ_diag) := by
    rw [isLocallyInfiniteEverywhere_iff]; intro z r hr
    obtain ⟨k, hk⟩ := hd_dense.exists_dist_lt z hr
    have hk_ball : d k ∈ Metric.ball z r := by rwa [Metric.mem_ball, dist_comm]
    have hmeas_b : MeasurableSet {y : OffDiagBoundary Ω | y.1.1 ∈ Metric.ball z r} :=
      (measurable_fst.comp measurable_subtype_coe) Metric.isOpen_ball.measurableSet
    rw [hatTheta_apply θ_diag Metric.isOpen_ball.measurableSet, Measure.sum_apply _ hmeas_b,
      tsum_prod']
    refine eq_top_iff.mpr (le_trans ?_ (le_tsum _ k))
    have hge (m : ℕ) : (1 : ℝ≥0∞) ≤ term (k, m) {y | y.1.1 ∈ Metric.ball z r} := by
      dsimp only [term]
      rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hmeas_b]
      have hmem : q' (k, m) ∈ {y : OffDiagBoundary Ω | y.1.1 ∈ Metric.ball z r} := by
        change (q' (k, m)).1.1 ∈ Metric.ball z r
        dsimp only [q']; rw [offDiagSwap_fst]; exact hk_ball
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact le_self_add
    exact le_trans (by simp) (tsum_le_tsum hge)
  have hgamma_empty : gammaLocus (0 : Measure (Boundary Ω)) θ' = ∅ := by
    ext z; simp only [mem_empty_iff_false, iff_false, mem_gammaLocus_iff, not_exists, not_and]
    intro r hr
    have htop : hatTheta θ' (Metric.ball z r) = ⊤ := by
      rw [eq_top_iff, ← isLocallyInfiniteEverywhere_iff.mp hinf_diag z hr]
      exact hatTheta_mono (Measure.le_add_left le_rfl) (Metric.ball z r)
    simp [htop]
  have hadm_gamma : IsAdmissibleOnGamma (0 : Measure (Boundary Ω)) θ' := by
    rw [isAdmissibleOnGamma_iff, hgamma_empty]
    intro A _ hA _; rw [subset_empty_iff.mp hA]; simp
  have hjump_zero_gt (p : ℕ × ℕ) {n : ℕ} (hn : idx p < n) :
      contJump Ω (w n) (q' p) = 0 ∧ contJump Ω (w n) (offDiagSwap (q' p)) = 0 := by
    have hn_M : M_k p.1 ≤ n := by dsimp [idx] at hn; omega
    have hpow_le : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ M_k p.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_M
    have hd1 : (2⁻¹ : ℝ) ^ n ≤ dist (d p.1) z₀ :=
      (hpow_le.trans (hM_k p.1).le).trans (by linarith [dist_nonneg (x := d p.1) (y := z₀)])
    have hd2 : (2⁻¹ : ℝ) ^ n ≤ dist (rot (α p) (d p.1)) z₀ := by
      have htri := dist_triangle (d p.1) (rot (α p) (d p.1)) z₀
      have hrot_le : dist (d p.1) (rot (α p) (d p.1)) < dist (d p.1) z₀ / 3 := by
        rw [dist_comm]
        exact ((hrot (hα_pos p) (hα_lt1 p) (d p.1)).2).trans_lt (hα_z0 p)
      linarith [hpow_le.trans_lt (hM_k p.1)]
    have htr1 := hw_out n (d p.1) hd1
    have htr2 := hw_out n (rot (α p) (d p.1)) hd2
    refine ⟨?_, ?_⟩
    · rw [contJump_apply]; dsimp only [q']
      rw [offDiagSwap_fst, offDiagSwap_snd, htr1, htr2, sub_self]
    · rw [contJump_apply, offDiagSwap_involutive]; dsimp only [q']
      rw [htr2, htr1, sub_self]
  have hjump_le_all (p : ℕ × ℕ) (n : ℕ) :
      (contJump Ω (w n) (q' p)) ^ 2 ≤ (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1) ∧
        (contJump Ω (w n) (offDiagSwap (q' p))) ^ 2 ≤ (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := by
    rcases lt_or_ge (idx p) n with hn | hn
    · obtain ⟨h1, h2⟩ := hjump_zero_gt p hn
      rw [h1, h2, zero_pow two_ne_zero]; exact ⟨by positivity, by positivity⟩
    · have habs := hα_jump p n hn
      have h1 : |contJump Ω (w n) (q' p)| ≤ (2⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := by
        rw [contJump_apply]; dsimp only [q']
        rw [offDiagSwap_fst, offDiagSwap_snd, abs_sub_comm]
        exact habs
      have h2 : |contJump Ω (w n) (offDiagSwap (q' p))| ≤ (2⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := by
        rw [contJump_apply, offDiagSwap_involutive]; exact habs
      have h4 : ((2⁻¹ : ℝ) ^ (p.1 + p.2 + 1)) ^ 2 = (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact ⟨(sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq h4),
        (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq h4)⟩
  have hl2_diag (n : ℕ) :
      ∫⁻ q, ENNReal.ofReal ((contJump Ω (w n) q) ^ 2) ∂θ_diag ≤
        ∑' p : ℕ × ℕ, ENNReal.ofReal (2 * (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1)) := by
    rw [lintegral_sum_measure]
    refine tsum_le_tsum fun p ↦ ?_
    dsimp only [term]
    rw [lintegral_add_measure,
      lintegral_dirac' _ ((measurable_contJump _ _).pow_const 2).ennreal_ofReal,
      lintegral_dirac' _ ((measurable_contJump _ _).pow_const 2).ennreal_ofReal,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hjump_le_all p n).1, (hjump_le_all p n).2])
  have hsum_enn_lt_top :
      (∑' p : ℕ × ℕ, ENNReal.ofReal (2 * (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_four_inv_prod]
    exact ENNReal.ofReal_lt_top
  have hmem_diag (n : ℕ) : MemLp (contJump Ω (w n)) 2 θ_diag := by
    have hint_sq : Integrable (fun q ↦ (contJump Ω (w n) q) ^ 2) θ_diag :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_contJump _ _).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
        ((hl2_diag n).trans_lt hsum_enn_lt_top).ne
    rw [memLp_two_iff_integrable_sq (measurable_contJump _ _).aestronglyMeasurable]
    exact hint_sq
  have hint_diag_tend : Tendsto (fun n ↦ ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ_diag) atTop (𝓝 0) := by
    let B : ℕ × ℕ → ℝ := fun p ↦ 2 * (4⁻¹ : ℝ) ^ (p.1 + p.2 + 1)
    let f_term (n : ℕ) (p : ℕ × ℕ) : ℝ :=
      (contJump Ω (w n) (q' p)) ^ 2 + (contJump Ω (w n) (offDiagSwap (q' p))) ^ 2
    have hf_nn (n : ℕ) (p : ℕ × ℕ) : 0 ≤ f_term n p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hf_le (n : ℕ) (p : ℕ × ℕ) : f_term n p ≤ B p := by
      dsimp only [f_term, B]; linarith [(hjump_le_all p n).1, (hjump_le_all p n).2]
    have hf_sum (n : ℕ) : Summable (f_term n) :=
      Summable.of_nonneg_of_le (hf_nn n) (hf_le n) summable_four_inv_prod
    have h_int_sum (n : ℕ) : ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ_diag = ∑' p : ℕ × ℕ, f_term n p := by
      rw [integral_sum_measure (hmem_diag n).integrable_sq]
      refine tsum_congr fun p ↦ ?_
      dsimp only [term, f_term]
      rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
    simp_rw [h_int_sum]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp summable_four_inv_prod.hasSum ε hε)
    have hS_dist : |(∑ p ∈ S, B p) - ∑' p, B p| < ε := by
      rw [← Real.dist_eq]; exact hS S le_rfl
    refine ⟨S.sup idx + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (hf_nn n))]
    let g_S : ℕ × ℕ → ℝ := fun p ↦ if p ∈ S then B p else 0
    have hg_sum : Summable g_S :=
      Summable.of_nonneg_of_le (fun p ↦ by dsimp [g_S]; split_ifs <;> positivity)
        (fun p ↦ by dsimp [g_S]; split_ifs <;> [exact le_rfl; positivity]) summable_four_inv_prod
    have hg_tsum : ∑' p, g_S p = ∑ p ∈ S, B p := by
      rw [tsum_eq_sum (s := S) (fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
      exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
    have hfg_le (p : ℕ × ℕ) : f_term n p + g_S p ≤ B p := by
      dsimp only [g_S]; split_ifs with hp
      · have hgt : idx p < n := Nat.lt_of_le_of_lt (S.le_sup hp) hn
        obtain ⟨h1, h2⟩ := hjump_zero_gt p hgt
        dsimp only [f_term]; rw [h1, h2, zero_pow two_ne_zero, add_zero, zero_add]
      · rw [add_zero]; exact hf_le n p
    have htsum_add : ∑' p, f_term n p + ∑ p ∈ S, B p ≤ ∑' p, B p := by
      rw [← hg_tsum, ← (hf_sum n).tsum_add hg_sum]
      exact Summable.tsum_le_tsum hfg_le ((hf_sum n).add hg_sum) summable_four_inv_prod
    linarith [(abs_lt.mp hS_dist).1]
  have hmem_ex (n : ℕ) : MemLp (contJump Ω (w n)) 2 θ₀ := by
    obtain ⟨_, _, ht⟩ := mem_preDomainW1p_iff.mp
      (h1ContCompact_mem_preDomainW1p_of_finite hΩ 0 θ₀ (w n).2)
    exact ht
  have hmem_θ' (n : ℕ) : MemLp (contJump Ω (w n)) 2 θ' := by
    rw [memLp_two_iff_integrable_sq (measurable_contJump _ _).aestronglyMeasurable]
    exact (hmem_ex n).integrable_sq.add_measure (hmem_diag n).integrable_sq
  have hw_pre (n : ℕ) : (w n : W1p volume Ω 2) ∈ preDomainW1p Ω 0 θ' :=
    mem_preDomainW1p_iff.mpr ⟨(w n).2, MemLp.zero.ae_eq (by simp [EventuallyEq]), hmem_θ' n⟩
  have hw_tend : Tendsto (fun n ↦ (w n : W1p volume Ω 2)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hw_norm
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hex_int_one (n : ℕ) : ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ₀ = 1 := by
    dsimp only [θ₀]
    rw [integral_antipodalJumpMeasure hz01, contJump_apply, contJump_apply]
    dsimp only
    rw [hw_z0 n, hw_z1 n]; norm_num
  have hex_int_diff (m n : ℕ) : ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ₀ = 0 := by
    dsimp only [θ₀]
    rw [integral_antipodalJumpMeasure hz01, contJump_sub, Pi.sub_apply, Pi.sub_apply,
      contJump_apply, contJump_apply, contJump_apply, contJump_apply]
    dsimp only
    rw [hw_z0 m, hw_z0 n, hw_z1 m, hw_z1 n]; norm_num
  have hjump_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ' < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hint_diag_tend (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hint_ex_diff : Integrable (fun q ↦ (contJump Ω (w m - w n) q) ^ 2) θ₀ := by
      simp_rw [contJump_sub]
      exact ((hmem_ex m).sub (hmem_ex n)).integrable_sq
    have hint_diag_diff : Integrable (fun q ↦ (contJump Ω (w m - w n) q) ^ 2) θ_diag := by
      simp_rw [contJump_sub]
      exact ((hmem_diag m).sub (hmem_diag n)).integrable_sq
    have hint_split : ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ' =
        ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ₀ +
          ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ_diag :=
      integral_add_measure hint_ex_diff hint_diag_diff
    rw [hint_split, hex_int_diff m n, zero_add]
    have hdiag_le : ∫ q, (contJump Ω (w m - w n) q) ^ 2 ∂θ_diag ≤
        2 * ∫ q, (contJump Ω (w m) q) ^ 2 ∂θ_diag +
          2 * ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ_diag := by
      have hi1 := (hmem_diag m).integrable_sq.const_mul 2
      have hi2 := (hmem_diag n).integrable_sq.const_mul 2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      refine integral_mono hint_diag_diff (hi1.add hi2) fun q ↦ ?_
      dsimp only; rw [contJump_sub, Pi.sub_apply]
      nlinarith [sq_nonneg (contJump Ω (w m) q + contJump Ω (w n) q)]
    have hdm := hN m hm
    have hdn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdm hdn
    linarith
  have hjump_ge (n : ℕ) : 1 ≤ ∫ q, (contJump Ω (w n) q) ^ 2 ∂θ' := by
    rw [integral_add_measure (hmem_ex n).integrable_sq (hmem_diag n).integrable_sq, hex_int_one n]
    linarith [integral_nonneg (μ := θ_diag) fun q ↦ sq_nonneg (contJump Ω (w n) q)]
  exact ⟨θ', hloc_θ', hsym_θ', hgamma_empty, hadm_gamma,
    not_isClosableForm_zero_left_of_seq w hw_pre hw_tend hjump_cauchy hjump_ge⟩

end AbstractGammaCounterexample

/-- **Case-1 Counterexample to the $(\Leftarrow)$ direction of Theorem 3.6 under
`IsAdmissibleOnGamma`** (`main.tex:345–347`): on the planar unit disk $\Omega = B(0, 1) \subset
\mathbb{R}^2$, there exists a symmetric Radon (`IsLocallyFiniteMeasure`) jump measure $\theta'$
such that $\Gamma_{0, \theta'} = \emptyset$ (so $(0, \theta')$ is vacuously admissible on
$\Gamma_{0, \theta'}$), yet $(\mathcal{E}_{0, \theta'}, E)$ is **not** closable. -/
theorem theorem_3_6_converse_gamma_counterexample :
    ∃ θ' : Measure (OffDiagBoundary unitDiskFin2),
      IsLocallyFiniteMeasure θ' ∧
      IsSymmetricJumpMeasure θ' ∧
      gammaLocus (0 : Measure (Boundary unitDiskFin2)) θ' = ∅ ∧
      IsAdmissibleOnGamma (0 : Measure (Boundary unitDiskFin2)) θ' ∧
      ¬ Analysis.IsClosableForm (preDomain unitDiskFin2 0 θ')
          (nonlocalRobinPreForm unitDiskFin2 0 θ') :=
  converse_gamma_counterexample_of_rot isBounded_unitDiskFin2 eastPoleFin2_ne_westPoleFin2
    (isRelPolar_singleton_fin2 unitDiskFin2 eastPoleFin2.1)
    rotBoundary (fun hα0 hα1 z ↦ rotBoundary_dist_pos_and_le_of_pos hα0 hα1 z)

/-- Non-vacuity witness for Theorem 3.6's Case-1 $\Gamma_{\kappa,\theta}$ counterexample. -/
theorem theorem_3_6_converse_gamma_counterexample_nonvacuous :
    ∃ θ' : Measure (OffDiagBoundary unitDiskFin2),
      IsLocallyFiniteMeasure θ' ∧ IsSymmetricJumpMeasure θ' ∧
        IsAdmissibleOnGamma (0 : Measure (Boundary unitDiskFin2)) θ' := by
  obtain ⟨θ', h1, h2, _, h4, _⟩ := theorem_3_6_converse_gamma_counterexample
  exact ⟨θ', h1, h2, h4⟩

section SharpIff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Theorem 3.6 (`main.tex:345–347`, sharp locally-finite equivalence): on a bounded open set
$\Omega$, when $\kappa$ and $\hat{\theta}$ are locally finite on $\partial\Omega$ and $\theta$ is
symmetric, $(\mathcal{E}_{\kappa,\theta}, E)$ is closable if and only if $(\kappa, \theta)$ is
admissible (`IsAdmissiblePair κ θ`). -/
theorem theorem_3_6_isClosable_iff_admissible {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsLocallyFiniteMeasure κ] [IsLocallyFiniteMeasure (hatTheta θ)]
    (hsym : IsSymmetricJumpMeasure θ) :
    Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ) ↔
      IsAdmissiblePair κ θ := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  have : IsFiniteMeasure (hatTheta θ) := inferInstance
  have : IsFiniteMeasure θ := (isFiniteMeasure_hatTheta_iff θ).mp inferInstance
  refine ⟨fun hclos ↦ ?_, isClosableForm_of_isAdmissiblePair hsym⟩
  exact (isAdmissibleOnGamma_iff_isAdmissiblePair κ θ).mp
    (theorem_3_6_isAdmissibleOnGamma_of_closable hΩ hsym hclos)

/-- Theorem 3.6 equivalence with `IsAdmissibleOnGamma` when $\kappa$ and $\hat{\theta}$ are
locally finite on $\partial\Omega$. -/
theorem theorem_3_6_isClosable_iff_admissibleOnGamma {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsLocallyFiniteMeasure κ] [IsLocallyFiniteMeasure (hatTheta θ)]
    (hsym : IsSymmetricJumpMeasure θ) :
    Analysis.IsClosableForm (preDomain Ω κ θ) (nonlocalRobinPreForm Ω κ θ) ↔
      IsAdmissibleOnGamma κ θ := by
  rw [isAdmissibleOnGamma_iff_isAdmissiblePair]
  exact theorem_3_6_isClosable_iff_admissible hΩ κ θ hsym

end SharpIff

end CounterexampleAndIff

end Theorem3_6

end Papers.arxiv_2105_05169
