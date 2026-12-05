module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.MixedTruncatedPoisson
public import Papers.arxiv_2103_11407.SubclusterDefs
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Conditional and Unconditional Joint Subcluster Representations for Spike-and-Slab HIBPs

Conditional and unconditional finite-sum, compound-Poisson, and mixed zero-truncated Poisson
(`MtP`) representations for hierarchical spike-and-slab Indian Buffet processes (`HIBP`), proved
under standard Lean axioms.

## Main declarations

- Laplace determination: `measure_depPi_eq_of_joint_laplaceFunctional_eq`.
- Conditional laws given `B₀`: `ibpLaw_eq_map_finitePoissonLawOf_activeMarkMeasure`,
  `ibpLaw_eq_poisson_sum_jointTruncMarkMeasure`,
  `hibpGroupKernel_eq_pi_poisson_sum_jointTruncMarkMeasure`,
  `hibpGroupKernel_eq_pi_poisson_sum_tiltedJumpMeasure`.
- Slices and paired jumps: `map_restrict_card_poisson_sum_jointTruncMarkMeasure`,
  `piMarkovKernel`, `piMarkovKernel_def`, `piMarkovKernel_apply`, `isMarkovKernel_piMarkovKernel`,
  `map_pi_pairedJumps_eq_compProd_groupJumpPosteriorKernel`.
- Compound-Poisson atomic laws: `isFiniteMeasure_jointTruncMarkMeasure`,
  `atomIBPLaw_eq_compoundPoissonMeasure`, `ibpLaw_fixedAtomMeasure_eq_compoundPoisson_sum`,
  `hibpGroupKernel_fixedAtomMeasure_eq_compoundPoisson_sum`, `compoundPoissonMarkKernel`,
  `compoundPoissonMarkKernel_def`, `compoundPoissonMarkKernel_apply`,
  `isMarkovKernel_compoundPoissonMarkKernel`,
  `compoundPoissonMarkKernel_jointTruncMarkMeasure_singleton_zero`,
  `hibpGroupKernel_fixedAtomMeasure_eq_pi_compoundPoissonMarkKernel`.
- `MtP` bridges, Poisson sharing, and HIBP subclusters: `mtpTotalRate_pushRealToNNReal`,
  `mtpMeasureNNReal_pushRealToNNReal`, `map_sum_mtpMeasureNNReal_pushRealToNNReal`,
  `laplaceFunctional_poissonSharingLaw`, `poissonSharingLaw_eq_poisson_sum_mtp`,
  `hibpLaw_eq_poisson_sum_mtp_subclusters`, `map_sum_hibpLaw_eq_poisson_sum_mtp`.

## Source correspondence

Formalizes Section 2.6 (``, ``,
``, ``, ``,
``, ``, ``,
``), Section 3 (``, ``,
``, ``, ``), and
Section 3.1 (``, ``) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure
  TauCeti.Probability.measurable_compoundPoissonMeasure measurable_zeroTruncPoissonMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Two finite laws on `∀ j : Fin J, Fin (M j) → Measure X` coincide whenever their joint Laplace
functionals agree on all measurable test arrays `f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞`. -/
theorem measure_depPi_eq_of_joint_laplaceFunctional_eq {J : ℕ} {M : Fin J → ℕ}
    {P Q : Measure (∀ j : Fin J, Fin (M j) → Measure X)} [IsFiniteMeasure P]
    (h : ∀ f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞, (∀ j i, Measurable (f j i)) →
      ∫⁻ Z, (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) ∂P =
        ∫⁻ Z, (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) ∂Q) : P = Q := by
  let e := Fintype.equivFin (Σ j : Fin J, Fin (M j))
  let toFin (Z : ∀ j : Fin J, Fin (M j) → Measure X) k := Z (e.symm k).1 (e.symm k).2
  let fromFin (W : Fin (Fintype.card (Σ j : Fin J, Fin (M j))) → Measure X) j i := W (e ⟨j, i⟩)
  have hto : Measurable toFin := by fun_prop
  have hfrom : Measurable fromFin := by fun_prop
  have hleft : fromFin ∘ toFin = id := by
    funext Z j i; dsimp [fromFin, toFin]; rw [e.symm_apply_apply]
  have hmap : P.map toFin = Q.map toFin :=
    map_pi_eq_of_joint_laplaceFunctional_eq hto.aemeasurable hto.aemeasurable fun g hg ↦ by
      have hsum (Z : ∀ j : Fin J, Fin (M j) → Measure X) :
          (∑ k, ∫⁻ x, g k x ∂toFin Z k) = ∑ j, ∑ i, ∫⁻ x, g (e ⟨j, i⟩) x ∂Z j i := by
        rw [← Equiv.sum_comp e fun k ↦ ∫⁻ x, g k x ∂toFin Z k, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          dsimp [toFin]; rw [e.symm_apply_apply]
      simpa only [hsum] using h (fun j i ↦ g (e ⟨j, i⟩)) fun j i ↦ hg (e ⟨j, i⟩)
  rw [← Measure.map_id (μ := P), ← Measure.map_id (μ := Q), ← hleft,
    ← Measure.map_map hfrom hto, ← Measure.map_map hfrom hto, hmap]

private lemma isProb_inv_smul (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ (measure_ne_top μ Set.univ)]⟩
private lemma one_sub_lintegral_eq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {h : α → ℝ≥0∞} (hh : Measurable h) (hle : ∀ a, h a ≤ 1) :
    1 - ∫⁻ a, h a ∂P = ∫⁻ a, (1 - h a) ∂P := by
  rw [lintegral_sub hh (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hle).trans
    (by simp))) (ae_of_all _ hle), lintegral_const, measure_univ, mul_one]
private lemma measure_pi_ennreal_eq_of_forall_laplace_eq {M : ℕ}
    {μ ν : Measure (Fin M → ℝ≥0∞)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : Fin M → ℝ≥0∞, ∫⁻ a, (ENNReal.expNeg (∑ i, a i * u i) : ℝ≥0∞) ∂μ =
      ∫⁻ a, (ENNReal.expNeg (∑ i, a i * u i) : ℝ≥0∞) ∂ν) : μ = ν := by
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
  have hpt (x : Fin M → ℝ≥0∞) : ∏ i : Fin M, EReal.exp (-(x i : EReal)) ^ n i =
      (ENNReal.expNeg (∑ i : Fin M, x i * (n i : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.coe_expNeg, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast]
  simp_rw [hpt]; exact h fun i ↦ (n i : ℝ≥0∞)
private lemma lintegral_pow_poissonMeasure_eq_expNeg (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∫⁻ n : ℕ, q ^ n ∂poissonMeasure r = (ENNReal.expNeg ((r : ℝ≥0∞) * (1 - q)) : ℝ≥0∞) := by
  simp_rw [show ∀ n : ℕ, q ^ n = ENNReal.ofReal (q.toReal ^ n) from fun n ↦ by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)]]
  rw [lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) r (hasSum_pow_poissonMeasure r _),
    ← ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self : 1 - q ≠ ∞),
    ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
  change ENNReal.ofReal (Real.exp ((q.toReal - 1) * (r : ℝ))) =
    ENNReal.ofReal (Real.exp (-((r : ℝ) * (1 - q).toReal)))
  rw [ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top, ENNReal.toReal_one]; congr 2; ring
private lemma mul_inv_cancel_two {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (hb0 : b ≠ 0) (hbt : b ≠ ∞) : (a * b) * (b⁻¹ * (a⁻¹ * c)) = c := by
  rw [mul_assoc a b, ← mul_assoc b b⁻¹, ENNReal.mul_inv_cancel hb0 hbt, one_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]
private lemma measurable_smul_dirac {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℝ≥0∞} {loc : Ω → X}
    (hw : Measurable w) (hloc : Measurable loc) :
    Measurable fun ω : Ω ↦ w ω • Measure.dirac (loc ω) :=
  Measure.measurable_measure.mpr fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact hw.mul ((measurable_one.indicator hs).comp hloc)
private lemma measurable_poissonDiracSum {α ι : Type*} [MeasurableSpace α]
    (w : α → ι → ℝ≥0∞) (hw : ∀ i, Measurable fun a ↦ w a i) :
    Measurable fun (q : ℕ × ((ℕ → X) × (ℕ → α))) (i : ι) ↦
      ∑ k ∈ Finset.range q.1, w (q.2.2 k) i • Measure.dirac (q.2.1 k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun k _ ↦
      measurable_smul_dirac ((hw i).comp ((measurable_pi_apply k).comp measurable_snd))
        ((measurable_pi_apply k).comp measurable_fst)
private lemma lintegral_finsetSum_smul_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (loc : ι → X) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(∑ k ∈ s, w k • Measure.dirac (loc k)) = ∑ k ∈ s, w k * h (loc k) := by
  rw [lintegral_finsetSum_measure]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' (loc k) hh, smul_eq_mul]
private lemma lintegral_infinitePi_prod_range {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) {h : ℕ → α → ℝ≥0∞} (hh : ∀ k, Measurable (h k)) :
    ∫⁻ z : ℕ → α, (∏ k ∈ Finset.range n, h k (z k)) ∂Measure.infinitePi (fun _ : ℕ ↦ μ) =
      ∏ k ∈ Finset.range n, ∫⁻ a, h k a ∂μ := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
    (fun k (z : ℕ → α) ↦ h k (z k)) (iIndepFun_infinitePi hh)
    fun k ↦ (hh k).comp (measurable_pi_apply k)]
  exact Finset.prod_congr rfl fun k _ ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).lintegral_comp (hh k)
private lemma lintegral_infinitePi_prod_finset_range {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) {h : α → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : ℕ → α, (∏ k ∈ Finset.range n, h (z k)) ∂Measure.infinitePi (fun _ : ℕ ↦ μ) =
      (∫⁻ a, h a ∂μ) ^ n := by simpa using lintegral_infinitePi_prod_range μ n fun _ ↦ hh
private lemma laplace_poisson_prod_infinitePi_prod {α : Type*} [MeasurableSpace α] (r : ℝ≥0)
    (μX : Measure X) [IsProbabilityMeasure μX] (μA : Measure α) [IsProbabilityMeasure μA]
    {g : X × α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : ℕ × ((ℕ → X) × (ℕ → α)),
        (ENNReal.expNeg (∑ k ∈ Finset.range q.1, g (q.2.1 k, q.2.2 k)) : ℝ≥0∞)
        ∂((poissonMeasure r).prod
          ((Measure.infinitePi fun _ : ℕ ↦ μX).prod (Measure.infinitePi fun _ : ℕ ↦ μA))) =
      (ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ x, ∫⁻ a, (1 - (ENNReal.expNeg (g (x, a)) : ℝ≥0∞)) ∂μA ∂μX) : ℝ≥0∞) := by
  let H : X × α → ℝ≥0∞ := fun p ↦ ENNReal.expNeg (g p)
  have hH : Measurable H := by fun_prop
  have hle (p : X × α) : H p ≤ 1 := ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hmInt : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → α)) ↦
      ∏ k ∈ Finset.range q.1, H (q.2.1 k, q.2.2 k) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_prod (Finset.range n)
      fun k _ ↦ hH.comp (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  rw [lintegral_prod _ hmInt.aemeasurable]
  have hinner (n : ℕ) : ∫⁻ p : (ℕ → X) × (ℕ → α), (∏ k ∈ Finset.range n, H (p.1 k, p.2 k))
      ∂((Measure.infinitePi fun _ : ℕ ↦ μX).prod (Measure.infinitePi fun _ : ℕ ↦ μA)) =
        (∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX) ^ n := by
    have hmP : Measurable fun p : (ℕ → X) × (ℕ → α) ↦ ∏ k ∈ Finset.range n, H (p.1 k, p.2 k) := by
      simpa only [Function.comp_def, id_eq] using
        hmInt.comp (measurable_const (a := n).prodMk measurable_id)
    rw [lintegral_prod _ hmP.aemeasurable]
    simp_rw [show ∀ ω : ℕ → X, ∫⁻ y : ℕ → α, (∏ k ∈ Finset.range n, H (ω k, y k))
      ∂Measure.infinitePi (fun _ : ℕ ↦ μA) = ∏ k ∈ Finset.range n, ∫⁻ a, H (ω k, a) ∂μA from
        fun ω ↦ lintegral_infinitePi_prod_range μA n
          fun _ ↦ hH.comp (measurable_const.prodMk measurable_id)]
    exact lintegral_infinitePi_prod_finset_range μX n hH.lintegral_prod_right'
  simp_rw [hinner]
  have hleI : ∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX ≤ 1 :=
    (lintegral_mono fun x ↦ lintegral_mono fun a ↦ hle (x, a)).trans (by simp)
  have hm1H : Measurable fun p : X × α ↦ 1 - H p := measurable_const.sub hH
  rw [lintegral_pow_poissonMeasure_eq_expNeg r hleI]; congr 3
  rw [← lintegral_prod _ hH.aemeasurable, ← lintegral_prod _ hm1H.aemeasurable]
  exact one_sub_lintegral_eq (μX.prod μA) hH hle
private lemma lintegral_activeMarkMeasure_one_sub_expNeg
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ} (u : Fin M → ℝ≥0∞) :
    ∫⁻ a, (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)) ∂activeMarkMeasure ν G M =
      ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν := by
  let g : (Fin M → ℝ≥0) → ℝ≥0∞ := fun a ↦ 1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
  have hmE : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by fun_prop
  have hg : Measurable g := measurable_const.sub hmE
  have htot := lintegral_add_compl g (measurableSet_activeMarkEvent M)
    (μ := ν.bind (piMarkKernel G M))
  rw [compl_activeMarkEvent_eq_singleton_zero, setLIntegral_eq_zero (measurableSet_singleton 0)
    fun a ha ↦ by rw [mem_singleton_iff.mp ha]; simp [g], add_zero] at htot
  rw [activeMarkMeasure_def, htot,
    Measure.lintegral_bind (piMarkKernel G M).measurable.aemeasurable hg.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [piMarkKernel_apply, ← one_sub_lintegral_eq _ hmE
    fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)]
  congr 1; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  exact lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
    fun i ↦ measurable_expNeg_mul_nnreal (u i)
private lemma measurable_lintegral_one_sub_prod_mark
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    {f : Fin M → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x : X ↦
      ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i x) : ℝ≥0∞) ∂G s) ∂ν := by
  have hmQ : Measurable fun q : X × ℝ≥0 ↦
      1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i q.1) : ℝ≥0∞) ∂G q.2 := by
    refine measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
    exact (show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f i r.1.1) : ℝ≥0∞) by fun_prop).lintegral_kernel_prod_right'
        (κ := G.comap Prod.snd measurable_snd)
  exact hmQ.lintegral_prod_right'

/-- Finite-PRM representation of `ibpLaw B₀ ν G M` under coordinate mark weighting and projection
when `B₀` is finite and `ibpRate ν G M < ∞`. -/
theorem ibpLaw_eq_map_finitePoissonLawOf_activeMarkMeasure
    (B₀ : Measure X) [IsFiniteMeasure B₀] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ} (htop : ibpRate ν G M < ∞) :
    ibpLaw B₀ ν G M = (B₀.prod (activeMarkMeasure ν G M)).finitePoissonLawOf.map
      (fun N i ↦ (N.withDensity fun p ↦ (p.2 i : ℝ≥0∞)).map Prod.fst) := by
  let _ : IsFiniteMeasure (activeMarkMeasure ν G M) := ⟨by rwa [activeMarkMeasure_univ]⟩
  let Φ (N : Measure (X × (Fin M → ℝ≥0))) (i : Fin M) :=
    (N.withDensity fun p ↦ (p.2 i : ℝ≥0∞)).map Prod.fst
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    (Measure.measurable_map Prod.fst measurable_fst).comp
      (Measure.measurable_withDensity_const (by fun_prop))
  refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  have hmZ : Measurable fun Z : Fin M → Measure X ↦
      (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) := by fun_prop
  change _ = ∫⁻ Z, _ ∂Measure.map Φ _
  rw [laplaceFunctional_ibpLaw B₀ ν G M hf, lintegral_map hmZ hΦ]
  let F : X × (Fin M → ℝ≥0) → ℝ≥0∞ := fun p ↦ ∑ i, (p.2 i : ℝ≥0∞) * f i p.1
  have hF : Measurable F := by fun_prop
  have hw (i : Fin M) : Measurable fun p : X × (Fin M → ℝ≥0) ↦ (p.2 i : ℝ≥0∞) := by fun_prop
  have hfi (i : Fin M) : Measurable fun p : X × (Fin M → ℝ≥0) ↦ f i p.1 := by fun_prop
  have hlin (N : Measure (X × (Fin M → ℝ≥0))) : ∑ i, ∫⁻ x, f i x ∂Φ N i = ∫⁻ p, F p ∂N := by
    simp_rw [show ∀ i, ∫⁻ x, f i x ∂Φ N i = ∫⁻ p, (p.2 i : ℝ≥0∞) * f i p.1 ∂N from fun i ↦ by
      rw [lintegral_map (hf i) measurable_fst,
        lintegral_withDensity_eq_lintegral_mul₀ (hw i).aemeasurable (hfi i).aemeasurable]; rfl]
    exact (lintegral_finsetSum Finset.univ fun i _ ↦ (hw i).mul (hfi i)).symm
  simp_rw [hlin]
  have hPL := Measure.laplaceFunctional_finitePoissonLawOf (B₀.prod (activeMarkMeasure ν G M)) hF
  rw [Measure.laplaceFunctional_def] at hPL; simp only [id_eq] at hPL
  have hm1F : Measurable fun p : X × (Fin M → ℝ≥0) ↦ 1 - (ENNReal.expNeg (F p) : ℝ≥0∞) := by
    fun_prop
  rw [hPL, lintegral_prod _ hm1F.aemeasurable]; congr 2
  exact lintegral_congr fun x ↦
    (lintegral_activeMarkMeasure_one_sub_expNeg ν G fun i ↦ f i x).symm

/-- Explicit Poisson-sum representation of `ibpLaw B₀ ν G M` via normalized locations from
`(B₀ univ)⁻¹ • B₀` and active mark vectors from `jointTruncMarkMeasure ν G M`. -/
theorem ibpLaw_eq_poisson_sum_jointTruncMarkMeasure
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0) {ν : Measure ℝ≥0}
    [SigmaFinite ν] {G : Kernel ℝ≥0 ℝ≥0} [IsMarkovKernel G] {M : ℕ}
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    ibpLaw B₀ ν G M = ((poissonMeasure (ibpRate ν G M * B₀ Set.univ).toNNReal).prod
      ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
        (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M))).map
      (fun q i ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  let _ := isProb_inv_smul B₀ hB₀
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let Φ (q : ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0))) (i : Fin M) :=
    ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)
  have hΦ : Measurable Φ :=
    measurable_poissonDiracSum (fun (a : Fin M → ℝ≥0) (i : Fin M) ↦ (a i : ℝ≥0∞)) fun _ ↦ by
      fun_prop
  refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  have hmZ : Measurable fun Z : Fin M → Measure X ↦
      (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) := by fun_prop
  change _ = ∫⁻ Z, _ ∂Measure.map Φ _
  rw [laplaceFunctional_ibpLaw B₀ ν G M hf, lintegral_map hmZ hΦ]
  let g : X × (Fin M → ℝ≥0) → ℝ≥0∞ := fun p ↦ ∑ i, (p.2 i : ℝ≥0∞) * f i p.1
  have hlin (q : ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0))) :
      ∑ i, ∫⁻ x, f i x ∂Φ q i = ∑ ℓ ∈ Finset.range q.1, g (q.2.1 ℓ, q.2.2 ℓ) := by
    simp_rw [Φ, lintegral_finsetSum_smul_dirac _ _ _ (hf _)]; exact Finset.sum_comm
  simp_rw [hlin]; rw [laplace_poisson_prod_infinitePi_prod _ _ _ (by fun_prop)]; congr 2
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top htop.ne (measure_ne_top B₀ Set.univ)),
    lintegral_smul_measure, smul_eq_mul]
  simp_rw [jointTruncMarkMeasure_def, lintegral_smul_measure, smul_eq_mul,
    show ∀ x, ∫⁻ a, (1 - (ENNReal.expNeg (g (x, a)) : ℝ≥0∞)) ∂activeMarkMeasure ν G M = _ from
      fun x ↦ lintegral_activeMarkMeasure_one_sub_expNeg ν G fun i ↦ f i x]
  rw [lintegral_const_mul _ (measurable_lintegral_one_sub_prod_mark ν G hf)]
  exact (mul_inv_cancel_two h0 htop.ne hB₀ (measure_ne_top B₀ Set.univ)).symm

/-- Multi-group conditional Poisson-sum representation of `hibpGroupKernel ν G M B₀` across
`j : Fin J` using `jointTruncMarkMeasure (ν j) (G j) (M j)`. -/
theorem hibpGroupKernel_eq_pi_poisson_sum_jointTruncMarkMeasure {J : ℕ}
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < ibpRate (ν j) (G j) (M j) ∧ ibpRate (ν j) (G j) (M j) < ∞) :
    hibpGroupKernel ν G M B₀ = Measure.pi fun j : Fin J ↦
      ((poissonMeasure (ibpRate (ν j) (G j) (M j) * B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j)))).map
        (fun q i ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure]
  exact congrArg Measure.pi (funext fun j ↦
    ibpLaw_eq_poisson_sum_jointTruncMarkMeasure B₀ hB₀ (hψ j).1.ne' (hψ j).2)

/-- Two-stage jump-and-mark conditional representation of `hibpGroupKernel ν G M B₀` via
`tiltedJumpMeasure (ν j) (G j) (M j)` and conditioned product mark kernels. -/
theorem hibpGroupKernel_eq_pi_poisson_sum_tiltedJumpMeasure {J : ℕ}
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < ibpRate (ν j) (G j) (M j) ∧ ibpRate (ν j) (G j) (M j) < ∞) :
    hibpGroupKernel ν G M B₀ = Measure.pi fun j : Fin J ↦
      ((poissonMeasure (ibpRate (ν j) (G j) (M j) * B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ (tiltedJumpMeasure (ν j) (G j) (M j)).bind
            (fun s ↦ cond (piMarkKernel (G j) (M j) s) (activeMarkEvent (M j)))))).map
        (fun q i ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ i : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  rw [hibpGroupKernel_eq_pi_poisson_sum_jointTruncMarkMeasure B₀ hB₀ ν G M hψ]
  simp_rw [bind_tiltedJumpMeasure_cond_piMarkKernel]

private lemma pi_smul_const {α : Type*} [MeasurableSpace α] (d : ℕ) (c : ℝ≥0∞)
    (μ : Measure α) [IsFiniteMeasure μ] (hc : c ≠ ∞) :
    (Measure.pi fun _ : Fin d ↦ c • μ) = (c ^ d) • Measure.pi (fun _ : Fin d ↦ μ) := by
  let _ : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)⟩
  refine Measure.pi_eq (μ := fun _ : Fin d ↦ c • μ) fun E _ ↦ ?_
  simp_rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Restricting the `(count, location, mark)` Poisson-sum sample law to `{q | q.1 = d}` and
projecting onto the first `d` coordinates yields the unnormalized `d`-fold product of `B₀` and
`jointTruncMarkMeasure ν G M` scaled by `exp(-(ibpRate ν G M * B₀ univ)) * (ibpRate ν G M)^d`
divided by `d!`. -/
theorem map_restrict_card_poisson_sum_jointTruncMarkMeasure
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0) {ν : Measure ℝ≥0}
    {G : Kernel ℝ≥0 ℝ≥0} [IsMarkovKernel G] {M : ℕ}
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) (d : ℕ) :
    ((((poissonMeasure (ibpRate ν G M * B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M))).restrict
        {q | q.1 = d}).map (fun q ↦ (fun ℓ : Fin d ↦ q.2.1 ℓ, fun ℓ : Fin d ↦ q.2.2 ℓ))) =
      ENNReal.ofReal (Real.exp (-((ibpRate ν G M * B₀ Set.univ).toReal)) *
          (ibpRate ν G M).toReal ^ d / (d.factorial : ℝ)) •
        ((Measure.pi fun _ : Fin d ↦ B₀).prod
          (Measure.pi fun _ : Fin d ↦ jointTruncMarkMeasure ν G M)) := by
  let r : ℝ≥0 := (ibpRate ν G M * B₀ Set.univ).toNNReal
  let _ := isProb_inv_smul B₀ hB₀
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let Bbar₀ : ProbabilityMeasure X := ⟨(B₀ Set.univ)⁻¹ • B₀, inferInstance⟩
  let S : ProbabilityMeasure (Fin M → ℝ≥0) := ⟨jointTruncMarkMeasure ν G M, inferInstance⟩
  let P_tail := (Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
    (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M)
  let projX : (ℕ → X) → Fin d → X := fun ω ℓ ↦ ω ℓ
  let projS : (ℕ → Fin M → ℝ≥0) → Fin d → Fin M → ℝ≥0 := fun a ℓ ↦ a ℓ
  have hprojX : Measurable projX := by fun_prop
  have hprojS : Measurable projS := by fun_prop
  rw [show ({q : ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0)) | q.1 = d} : Set _) = ({d} : Set ℕ) ×ˢ univ by
      ext q; simp,
    ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_singleton, Measure.prod_smul_left,
    show (fun q : ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0)) ↦
      (fun ℓ : Fin d ↦ q.2.1 ℓ, fun ℓ : Fin d ↦ q.2.2 ℓ)) = (Prod.map projX projS) ∘ Prod.snd
      from rfl,
    Measure.map_smul _ ((hprojX.prodMap hprojS).comp measurable_snd).aemeasurable,
    ← Measure.map_map (hprojX.prodMap hprojS) measurable_snd]
  have hsnd : ((Measure.dirac d).prod P_tail).map Prod.snd = P_tail := Measure.snd_prod
  rw [hsnd, ← Measure.map_prod_map _ _ hprojX hprojS,
    show (Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀) =
      Measure.infinitePi fun _ : ℕ ↦ (Bbar₀ : Measure X) from rfl,
    show (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M) =
      Measure.infinitePi fun _ : ℕ ↦ (S : Measure (Fin M → ℝ≥0)) from rfl,
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const Bbar₀ d,
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const S d,
    show (Bbar₀ : Measure X) = (B₀ Set.univ)⁻¹ • B₀ from rfl,
    pi_smul_const d (B₀ Set.univ)⁻¹ B₀ (ENNReal.inv_ne_top.mpr hB₀),
    show (S : Measure (Fin M → ℝ≥0)) = jointTruncMarkMeasure ν G M from rfl,
    Measure.prod_smul_left, smul_smul]; congr 1
  have hb_fin : B₀ Set.univ ≠ ∞ := measure_ne_top B₀ Set.univ
  have hb_pos : 0 < (B₀ Set.univ).toReal := ENNReal.toReal_pos hB₀ hb_fin
  have hinv_pow : (B₀ Set.univ)⁻¹ ^ d = ENNReal.ofReal (((B₀ Set.univ).toReal ^ d)⁻¹) := by
    calc (B₀ Set.univ)⁻¹ ^ d = ((B₀ Set.univ) ^ d)⁻¹ := ENNReal.inv_pow.symm
      _ = (ENNReal.ofReal ((B₀ Set.univ).toReal ^ d))⁻¹ := by
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb_fin]
      _ = ENNReal.ofReal (((B₀ Set.univ).toReal ^ d)⁻¹) :=
          (ENNReal.ofReal_inv_of_pos (pow_pos hb_pos d)).symm
  rw [poissonMeasure_singleton, hinv_pow, ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [show (r : ℝ) = (ibpRate ν G M * B₀ Set.univ).toReal from rfl, ENNReal.toReal_mul, mul_pow]
  field_simp [pow_ne_zero d hb_pos.ne']

/-- Finite-product Markov kernel sending `a : α` to `Measure.pi fun i ↦ K i a`. -/
def piMarkovKernel {ι α : Type*} {β : ι → Type*} [Fintype ι] [MeasurableSpace α]
    [∀ i, MeasurableSpace (β i)] (K : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel α (∀ i, β i) where
  toFun a := Measure.pi fun i ↦ K i a
  measurable' := by
    let p (i : ι) (a : α) : ProbabilityMeasure (β i) := ⟨K i a, inferInstance⟩
    rw [show (fun a : α ↦ Measure.pi fun i ↦ K i a) =
      fun a ↦ (ProbabilityMeasure.pi fun i ↦ p i a).toMeasure by
        funext a; simp only [ProbabilityMeasure.toMeasure_pi]; rfl]
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p
      fun i ↦ (K i).measurable.subtype_mk

/-- Defining equation for `piMarkovKernel` on inputs. -/
theorem piMarkovKernel_def {ι α : Type*} {β : ι → Type*} [Fintype ι] [MeasurableSpace α]
    [∀ i, MeasurableSpace (β i)] (K : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (K i)] (a : α) :
    piMarkovKernel K a = Measure.pi fun i ↦ K i a := (rfl)

/-- Evaluation of `piMarkovKernel` at `a : α`. -/
@[simp, grind =] theorem piMarkovKernel_apply {ι α : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)] (K : ∀ i, Kernel α (β i))
    [∀ i, IsMarkovKernel (K i)] (a : α) : piMarkovKernel K a = Measure.pi fun i ↦ K i a := (rfl)

/-- Every `piMarkovKernel K` is a Markov kernel. -/
instance isMarkovKernel_piMarkovKernel {ι α : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)] (K : ∀ i, Kernel α (β i))
    [∀ i, IsMarkovKernel (K i)] : IsMarkovKernel (piMarkovKernel K) :=
  ⟨fun a ↦ by rw [piMarkovKernel_apply]; infer_instance⟩

private lemma prod_compProd_assoc_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] (κ : Kernel β γ) [IsMarkovKernel κ] :
    (μ.prod (ν ⊗ₘ κ)).map (fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) =
      (μ.prod ν) ⊗ₘ (κ.comap Prod.snd measurable_snd) := by
  have hm : Measurable fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2) := by fun_prop
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply hm (hE.prod hF), Measure.compProd_apply_prod hE hF,
    Measure.prod_apply (hm (hE.prod hF))]
  simp_rw [show ∀ x : α, (ν ⊗ₘ κ)
      (Prod.mk x ⁻¹' ((fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) ⁻¹' (E ×ˢ F))) =
      ∫⁻ b, E.indicator (fun p : α × β ↦ κ p.2 F) (x, b) ∂ν from fun x ↦ by
    rw [show Prod.mk x ⁻¹' ((fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) ⁻¹' (E ×ˢ F)) =
      (Prod.mk x ⁻¹' E) ×ˢ F by ext p; simp,
      Measure.compProd_apply_prod (measurable_prodMk_left hE) hF,
      ← lintegral_indicator (measurable_prodMk_left hE)]
    exact lintegral_congr fun b ↦ by by_cases hxb : (x, b) ∈ E <;> simp [hxb]]
  have hmInd : Measurable (E.indicator fun p : α × β ↦ κ p.2 F) :=
    ((Kernel.measurable_coe κ hF).comp measurable_snd).indicator hE
  rw [← lintegral_prod _ hmInd.aemeasurable, lintegral_indicator hE]; rfl
private lemma eq_of_forall_univ_pi {ι : Type*} [Finite ι] {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] {μ₁ μ₂ : Measure (∀ i, γ i)} [IsFiniteMeasure μ₁]
    (h : ∀ (C : ∀ i, Set (γ i)), (∀ i, MeasurableSet (C i)) →
      μ₁ (Set.univ.pi C) = μ₂ (Set.univ.pi C)) : μ₁ = μ₂ := by
  refine ext_of_generate_finite
    (Set.pi Set.univ '' Set.pi Set.univ fun i ↦ {s : Set (γ i) | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨C, hC, rfl⟩; exact h C fun i ↦ hC i (mem_univ i)
  · rw [show (Set.univ : Set (∀ i, γ i)) = Set.univ.pi (fun _ ↦ Set.univ) by ext; simp]
    exact h (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ
private lemma map_unzip_pi_compProd {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    (Measure.pi fun i ↦ μ i ⊗ₘ κ i).map
        (fun u : ∀ i, α i × β i ↦ (fun i ↦ (u i).1, fun i ↦ (u i).2)) =
      (Measure.pi μ) ⊗ₘ
        piMarkovKernel (fun i ↦ (κ i).comap (fun p ↦ p i) (measurable_pi_apply i)) := by
  let unzip : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) :=
    fun u ↦ (fun i ↦ (u i).1, fun i ↦ (u i).2)
  have hunzip : Measurable unzip := by fun_prop
  let LHS := (Measure.pi fun i ↦ μ i ⊗ₘ κ i).map unzip
  let RHS := (Measure.pi μ) ⊗ₘ
    piMarkovKernel (fun i ↦ (κ i).comap (fun p ↦ p i) (measurable_pi_apply i))
  let _ : IsProbabilityMeasure LHS :=
    (Measure.isProbabilityMeasure_map_iff hunzip.aemeasurable).mpr inferInstance
  have hrect (A : ∀ i, Set (α i)) (hA : ∀ i, MeasurableSet (A i))
      (B : ∀ i, Set (β i)) (hB : ∀ i, MeasurableSet (B i)) :
      LHS ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) = RHS ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) := by
    rw [Measure.map_apply hunzip ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB)),
      show unzip ⁻¹' ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) = Set.univ.pi (fun i ↦ A i ×ˢ B i) by
        ext u; simp [unzip, forall_and], Measure.pi_pi]
    simp_rw [Measure.compProd_apply_prod (hA _) (hB _)]
    rw [show RHS = _ from rfl,
      Measure.compProd_apply_prod (MeasurableSet.univ_pi hA) (MeasurableSet.univ_pi hB),
      ← lintegral_indicator (MeasurableSet.univ_pi hA)]
    simp_rw [show ∀ p : ∀ i, α i, (Set.univ.pi A).indicator (fun q ↦ piMarkovKernel
        (fun i ↦ (κ i).comap (fun r ↦ r i) (measurable_pi_apply i)) q (Set.univ.pi B)) p =
        ∏ i, (A i).indicator (fun x ↦ κ i x (B i)) (p i) from fun p ↦ by
      by_cases hp : p ∈ Set.univ.pi A
      · rw [indicator_of_mem hp, piMarkovKernel_apply, Measure.pi_pi]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Kernel.comap_apply, indicator_of_mem (hp i (mem_univ i))]
      · obtain ⟨i, hi⟩ : ∃ i, p i ∉ A i := by simpa [Set.mem_univ_pi] using hp
        rw [indicator_of_notMem hp]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm]
    rw [lintegral_pi_prod_of_isProbabilityMeasure μ
      fun i ↦ (Kernel.measurable_coe (κ i) (hB i)).indicator (hA i)]
    exact Finset.prod_congr rfl fun i _ ↦ (lintegral_indicator (hA i) _).symm
  have hright (A : ∀ i, Set (α i)) (hA : ∀ i, MeasurableSet (A i))
      {T : Set (∀ i, β i)} (hT : MeasurableSet T) :
      LHS ((Set.univ.pi A) ×ˢ T) = RHS ((Set.univ.pi A) ×ˢ T) := by
    have hev (M : Measure ((∀ i, α i) × (∀ i, β i))) {E : Set (∀ i, β i)} (hE : MeasurableSet E) :
        ((M.restrict ((Set.univ.pi A) ×ˢ Set.univ)).map Prod.snd) E =
          M ((Set.univ.pi A) ×ˢ E) := by
      rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
      congr 1; ext q; simp [and_comm]
    have hm : (LHS.restrict ((Set.univ.pi A) ×ˢ Set.univ)).map Prod.snd =
        (RHS.restrict ((Set.univ.pi A) ×ˢ Set.univ)).map Prod.snd :=
      eq_of_forall_univ_pi fun B hB ↦ by
        rw [hev LHS (MeasurableSet.univ_pi hB), hev RHS (MeasurableSet.univ_pi hB)]
        exact hrect A hA B hB
    simpa only [hev _ hT] using congrArg (· T) hm
  refine Measure.ext_prod fun {S T} hS hT ↦ ?_
  have hev (M : Measure ((∀ i, α i) × (∀ i, β i))) {E : Set (∀ i, α i)} (hE : MeasurableSet E) :
      ((M.restrict (Set.univ ×ˢ T)).map Prod.fst) E = M (E ×ˢ T) := by
    rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
    congr 1; ext q; simp
  have hn : (LHS.restrict (Set.univ ×ˢ T)).map Prod.fst =
      (RHS.restrict (Set.univ ×ˢ T)).map Prod.fst :=
    eq_of_forall_univ_pi fun A hA ↦ by
      rw [hev LHS (MeasurableSet.univ_pi hA), hev RHS (MeasurableSet.univ_pi hA)]
      exact hright A hA hT
  simpa only [hev _ hS] using congrArg (· S) hn

/-- Conditional independence of paired group jumps: for `d` i.i.d. normalized active
`(location, mark, jump)` triples, the joint `(location, mark)` and jump law disintegrates via the
independent product of `groupJumpPosteriorKernel ν G M` along each active mark coordinate. -/
theorem map_pi_pairedJumps_eq_compProd_groupJumpPosteriorKernel
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦
        (((B₀ Set.univ)⁻¹ • B₀).prod ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M))).map
        (fun t ↦ (fun ℓ : Fin d ↦ ((t ℓ).1, (t ℓ).2.1), fun ℓ : Fin d ↦ (t ℓ).2.2)) =
      (Measure.pi fun _ : Fin d ↦ ((B₀ Set.univ)⁻¹ • B₀).prod (jointTruncMarkMeasure ν G M)) ⊗ₘ
        piMarkovKernel fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M).comap
          (fun p : Fin d → X × (Fin M → ℝ≥0) ↦ (p ℓ).2)
          (measurable_snd.comp (measurable_pi_apply ℓ)) := by
  let _ := isProb_inv_smul B₀ hB₀
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let assoc : X × ((Fin M → ℝ≥0) × ℝ≥0) → (X × (Fin M → ℝ≥0)) × ℝ≥0 :=
    fun q ↦ ((q.1, q.2.1), q.2.2)
  have hassoc : Measurable assoc := by fun_prop
  let mapCoord (t : Fin d → X × ((Fin M → ℝ≥0) × ℝ≥0)) (ℓ : Fin d) := assoc (t ℓ)
  let unzip (u : Fin d → (X × (Fin M → ℝ≥0)) × ℝ≥0) := (fun ℓ ↦ (u ℓ).1, fun ℓ ↦ (u ℓ).2)
  rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel ν G htop,
    show (fun t : Fin d → X × ((Fin M → ℝ≥0) × ℝ≥0) ↦
      (fun ℓ : Fin d ↦ ((t ℓ).1, (t ℓ).2.1), fun ℓ : Fin d ↦ (t ℓ).2.2)) =
      unzip ∘ mapCoord from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.pi_map_pi fun _ ↦ hassoc.aemeasurable]
  dsimp only [assoc]
  simp_rw [prod_compProd_assoc_eq ((B₀ Set.univ)⁻¹ • B₀) (jointTruncMarkMeasure ν G M)
    (groupJumpPosteriorKernel ν G M)]
  exact map_unzip_pi_compProd _ _

/-- Every `jointTruncMarkMeasure ν G M` is a finite measure of total mass at most `1`. -/
instance isFiniteMeasure_jointTruncMarkMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) : IsFiniteMeasure (jointTruncMarkMeasure ν G M) := by
  refine ⟨?_⟩; rw [jointTruncMarkMeasure_def, smul_apply, smul_eq_mul, activeMarkMeasure_univ]
  rcases eq_or_ne (ibpRate ν G M) 0 with h0 | h0; · simp [h0]
  rcases eq_or_ne (ibpRate ν G M) ∞ with htop | htop; · simp [htop]
  rw [ENNReal.inv_mul_cancel h0 htop]; exact ENNReal.one_lt_top

private lemma measurable_sum_range_marks {M : ℕ} :
    Measurable fun z : ℕ × (ℕ → Fin M → ℝ≥0) ↦ ∑ l ∈ Finset.range z.1, z.2 l :=
  measurable_from_prod_countable_right fun n ↦ measurable_pi_iff.mpr fun i ↦ by
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum (Finset.range n) fun _ _ ↦ by fun_prop

/-- Per-atom compound-Poisson representation of `atomIBPLaw ν G M t` via `compoundPoissonMeasure`
of `jointTruncMarkMeasure ν G M` when `ibpRate ν G M < ∞`. -/
theorem atomIBPLaw_eq_compoundPoissonMeasure
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (htop : ibpRate ν G M < ∞) (t : ℝ≥0) :
    atomIBPLaw ν G M t = (compoundPoissonMeasure ((ibpRate ν G M).toNNReal * t)
      (jointTruncMarkMeasure ν G M)).map (fun v i ↦ (v i : ℝ≥0∞)) := by
  let coeVec : (Fin M → ℝ≥0) → Fin M → ℝ≥0∞ := fun v i ↦ (v i : ℝ≥0∞)
  have hcoe : Measurable coeVec := by fun_prop
  rcases eq_or_ne (ibpRate ν G M) 0 with h0 | h0
  · rw [show (ibpRate ν G M).toNNReal * t = 0 by simp [h0], compoundPoissonMeasure_zero,
      Measure.map_dirac' hcoe, show coeVec 0 = 0 by funext i; simp [coeVec]]
    refine measure_pi_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
    rw [laplace_atomIBPLaw, lintegral_dirac' 0 (by fun_prop)]
    have hle : ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν ≤
        ibpRate ν G M := by
      rw [ibpRate_def]; refine lintegral_mono fun s ↦ tsub_le_tsub_left ?_ 1
      rw [show (G s {0}) ^ M = ∏ _ : Fin M, G s {0} by simp [Finset.prod_const]]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      calc G s {0} = ∫⁻ _ in {0}, (1 : ℝ≥0∞) ∂G s := by simp
        _ = ∫⁻ b in {0}, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s :=
            setLIntegral_congr_fun (measurableSet_singleton 0) fun b hb ↦ by
              rw [mem_singleton_iff.mp hb]; simp
        _ ≤ ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s :=
            setLIntegral_le_lintegral {0} _
    simp [nonpos_iff_eq_zero.mp (hle.trans_eq h0)]
  · let S := jointTruncMarkMeasure ν G M
    let _ : IsProbabilityMeasure S := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
    let _ : IsProbabilityMeasure
        ((compoundPoissonMeasure ((ibpRate ν G M).toNNReal * t) S).map coeVec) :=
      (Measure.isProbabilityMeasure_map_iff hcoe.aemeasurable).mpr inferInstance
    refine measure_pi_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
    let sumR : ℕ × (ℕ → Fin M → ℝ≥0) → Fin M → ℝ≥0 := fun z ↦ ∑ l ∈ Finset.range z.1, z.2 l
    have hmE : Measurable fun a : Fin M → ℝ≥0∞ ↦
        (ENNReal.expNeg (∑ i, a i * u i) : ℝ≥0∞) := by fun_prop
    have hcomp : Measurable (coeVec ∘ sumR) := hcoe.comp measurable_sum_range_marks
    have hmInt : Measurable fun z ↦ (ENNReal.expNeg (∑ i, (coeVec ∘ sumR) z i * u i) : ℝ≥0∞) :=
      hmE.comp hcomp
    rw [laplace_atomIBPLaw, ← map_sum_range_prod_poissonMeasure]
    change _ = ∫⁻ a, _ ∂(Measure.map sumR ((poissonMeasure ((ibpRate ν G M).toNNReal * t)).prod
      (Measure.infinitePi fun _ : ℕ ↦ S))).map coeVec
    rw [Measure.map_map hcoe measurable_sum_range_marks, lintegral_map hmE hcomp,
      lintegral_prod _ hmInt.aemeasurable]
    let H : (Fin M → ℝ≥0) → ℝ≥0∞ := fun a ↦ (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞)
    have hH : Measurable H := by fun_prop
    have hstep (n : ℕ) : ∫⁻ y : ℕ → Fin M → ℝ≥0,
        (ENNReal.expNeg (∑ i, (coeVec (∑ l ∈ Finset.range n, y l)) i * u i) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ S) = (∫⁻ a, H a ∂S) ^ n := by
      have hrew (y : ℕ → Fin M → ℝ≥0) :
          (ENNReal.expNeg (∑ i, (coeVec (∑ l ∈ Finset.range n, y l)) i * u i) : ℝ≥0∞) =
            ∏ l ∈ Finset.range n, H (y l) := by
        simp_rw [show ∀ i, (coeVec (∑ l ∈ Finset.range n, y l)) i =
          ∑ l ∈ Finset.range n, (y l i : ℝ≥0∞) by intro i; simp [coeVec], Finset.sum_mul]
        rw [Finset.sum_comm, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      simp_rw [hrew]; exact lintegral_infinitePi_prod_finset_range S n hH
    dsimp only [Function.comp_apply, sumR]; simp_rw [hstep]
    have hleH (a : Fin M → ℝ≥0) : H a ≤ 1 := ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    rw [lintegral_pow_poissonMeasure_eq_expNeg _ ((lintegral_mono hleH).trans (by simp))]; congr 2
    rw [one_sub_lintegral_eq S hH hleH, show S = jointTruncMarkMeasure ν G M from rfl,
      jointTruncMarkMeasure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_activeMarkMeasure_one_sub_expNeg ν G u, ENNReal.coe_mul,
      ENNReal.coe_toNNReal htop.ne]
    calc (t : ℝ≥0∞) * _ = (ibpRate ν G M * (ibpRate ν G M)⁻¹) * ((t : ℝ≥0∞) * _) := by
          rw [ENNReal.mul_inv_cancel h0 htop.ne, one_mul]
      _ = _ := mul_mul_mul_comm _ _ _ _

/-- Atomic compound-Poisson sum representation of `ibpLaw (fixedAtomMeasure Y τ) ν G M` via
per-atom Poisson counts and active mark vectors from `jointTruncMarkMeasure ν G M`. -/
theorem ibpLaw_fixedAtomMeasure_eq_compoundPoisson_sum
    {ι : Type*} [Countable ι] (Y : ι → X) (τ : ι → ℝ≥0) [SigmaFinite (fixedAtomMeasure Y τ)]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    ibpLaw (fixedAtomMeasure Y τ) ν G M =
      (Measure.infinitePi fun k : ι ↦
        (poissonMeasure ((ibpRate ν G M).toNNReal * τ k)).prod
          (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M)).map
        (fun P i ↦ fixedAtomMeasureENNReal Y
          (fun k ↦ ∑ l ∈ Finset.range (P k).1, ((P k).2 l i : ℝ≥0∞))) := by
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let sumMap : ℕ × (ℕ → Fin M → ℝ≥0) → Fin M → ℝ≥0∞ :=
    fun z i ↦ ∑ l ∈ Finset.range z.1, (z.2 l i : ℝ≥0∞)
  have hsumMap : Measurable sumMap := measurable_pi_iff.mpr fun i ↦
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun _ _ ↦ by fun_prop
  have hatom (k : ι) : atomIBPLaw ν G M (τ k) =
      ((poissonMeasure ((ibpRate ν G M).toNNReal * τ k)).prod
        (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ν G M)).map sumMap := by
    rw [atomIBPLaw_eq_compoundPoissonMeasure ν G htop (τ k), ← map_sum_range_prod_poissonMeasure,
      Measure.map_map (by fun_prop) measurable_sum_range_marks]
    congr 1; funext z i; simp [sumMap]
  rw [ibpLaw_fixedAtomMeasure_eq_sum_atoms ν G M Y τ]; simp_rw [hatom]
  have hmPi : Measurable fun (x : ι → ℕ × (ℕ → Fin M → ℝ≥0)) k ↦ sumMap (x k) :=
    measurable_pi_iff.mpr fun k ↦ hsumMap.comp (measurable_pi_apply k)
  rw [← Measure.infinitePi_map_pi _ fun _ ↦ hsumMap, Measure.map_map (by fun_prop) hmPi]; rfl

/-- Multi-group atomic compound-Poisson sum representation of
`hibpGroupKernel ν G M (fixedAtomMeasure Y τ)` for a finite purely atomic base measure. -/
theorem hibpGroupKernel_fixedAtomMeasure_eq_compoundPoisson_sum
    {ι : Type*} [Countable ι] {J : ℕ} (Y : ι → X) (τ : ι → ℝ≥0)
    [IsFiniteMeasure (fixedAtomMeasure Y τ)] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < ibpRate (ν j) (G j) (M j) ∧ ibpRate (ν j) (G j) (M j) < ∞) :
    hibpGroupKernel ν G M (fixedAtomMeasure Y τ) =
      Measure.pi fun j : Fin J ↦
        (Measure.infinitePi fun k : ι ↦
          (poissonMeasure ((ibpRate (ν j) (G j) (M j)).toNNReal * τ k)).prod
            (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j))).map
          (fun P (i : Fin (M j)) ↦ fixedAtomMeasureENNReal Y
            (fun k ↦ ∑ l ∈ Finset.range (P k).1, ((P k).2 l i : ℝ≥0∞))) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure]
  exact congrArg Measure.pi (funext fun j ↦
    ibpLaw_fixedAtomMeasure_eq_compoundPoisson_sum Y τ (ν j) (G j) (hψ j).1.ne' (hψ j).2)

/-- Giry-measurable kernel sending `lam` to `compoundPoissonMeasure (ψ * lam) S`. -/
def compoundPoissonMarkKernel {M : ℕ} (ψ : ℝ≥0) (S : Measure (Fin M → ℝ≥0)) :
    Kernel ℝ≥0 (Fin M → ℝ≥0) where
  toFun lam := compoundPoissonMeasure (ψ * lam) S
  measurable' := by fun_prop

/-- Defining equation for `compoundPoissonMarkKernel` at `lam : ℝ≥0`. -/
theorem compoundPoissonMarkKernel_def {M : ℕ} (ψ : ℝ≥0) (S : Measure (Fin M → ℝ≥0)) (lam : ℝ≥0) :
    compoundPoissonMarkKernel ψ S lam = compoundPoissonMeasure (ψ * lam) S := (rfl)

/-- Evaluation of `compoundPoissonMarkKernel` at `lam : ℝ≥0`. -/
@[simp, grind =] theorem compoundPoissonMarkKernel_apply {M : ℕ} (ψ : ℝ≥0)
    (S : Measure (Fin M → ℝ≥0)) (lam : ℝ≥0) :
    compoundPoissonMarkKernel ψ S lam = compoundPoissonMeasure (ψ * lam) S := (rfl)

/-- When `S` is a probability measure, `compoundPoissonMarkKernel ψ S` is a Markov kernel. -/
instance isMarkovKernel_compoundPoissonMarkKernel {M : ℕ} (ψ : ℝ≥0) (S : Measure (Fin M → ℝ≥0))
    [IsProbabilityMeasure S] : IsMarkovKernel (compoundPoissonMarkKernel ψ S) :=
  ⟨fun lam ↦ by rw [compoundPoissonMarkKernel_apply]; infer_instance⟩

/-- Positive zero-spike mass `expNeg (ψ * lam)` of
`compoundPoissonMarkKernel ψ (jointTruncMarkMeasure ν G M) lam` at `{0}`. -/
theorem compoundPoissonMarkKernel_jointTruncMarkMeasure_singleton_zero
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ} (ψ lam : ℝ≥0) :
    compoundPoissonMarkKernel ψ (jointTruncMarkMeasure ν G M) lam {0} =
      (ENNReal.expNeg ((ψ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
  have hconv0 (n : ℕ) : (jointTruncMarkMeasure ν G M).convolutionPower (n + 1) {0} = 0 := by
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add (measurableSet_singleton 0),
      show (fun p : (Fin M → ℝ≥0) × (Fin M → ℝ≥0) ↦ p.1 + p.2) ⁻¹' {0} =
        ({0} : Set (Fin M → ℝ≥0)) ×ˢ ({0} : Set (Fin M → ℝ≥0)) by ext ⟨a, b⟩; simp [funext_iff],
      Measure.prod_prod, jointTruncMarkMeasure_singleton_zero, mul_zero]
  rw [compoundPoissonMarkKernel_apply, compoundPoissonMeasure_apply_eq_tsum, tsum_eq_single 0]
  · rw [Measure.convolutionPower_zero, Measure.dirac_apply' 0 (measurableSet_singleton 0),
      indicator_of_mem (mem_singleton 0), Pi.one_apply, mul_one]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [hconv0 k, mul_zero]

/-- Multi-group conditional representation of `hibpGroupKernel ν G M (fixedAtomMeasure Y τ)` via
per-atom draws from `compoundPoissonMarkKernel`. -/
theorem hibpGroupKernel_fixedAtomMeasure_eq_pi_compoundPoissonMarkKernel
    {ι : Type*} [Countable ι] {J : ℕ} (Y : ι → X) (τ : ι → ℝ≥0)
    [IsFiniteMeasure (fixedAtomMeasure Y τ)] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, 0 < ibpRate (ν j) (G j) (M j) ∧ ibpRate (ν j) (G j) (M j) < ∞) :
    hibpGroupKernel ν G M (fixedAtomMeasure Y τ) =
      Measure.pi fun j : Fin J ↦
        (Measure.infinitePi fun k : ι ↦
          compoundPoissonMarkKernel (ibpRate (ν j) (G j) (M j)).toNNReal
            (jointTruncMarkMeasure (ν j) (G j) (M j)) (τ k)).map
          (fun V (i : Fin (M j)) ↦ fixedAtomMeasureENNReal Y (fun k ↦ (V k i : ℝ≥0∞))) := by
  rw [hibpGroupKernel_apply_of_isFiniteMeasure]
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  let _ := isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1.ne' (hψ j).2
  let coeJ : (Fin (M j) → ℝ≥0) → Fin (M j) → ℝ≥0∞ := fun v i ↦ (v i : ℝ≥0∞)
  have hcoe : Measurable coeJ := by fun_prop
  have hmPi : Measurable fun (x : ι → Fin (M j) → ℝ≥0) k ↦ coeJ (x k) :=
    measurable_pi_iff.mpr fun k ↦ hcoe.comp (measurable_pi_apply k)
  rw [ibpLaw_fixedAtomMeasure_eq_sum_atoms (ν j) (G j) (M j) Y τ]
  simp_rw [atomIBPLaw_eq_compoundPoissonMeasure (ν j) (G j) (hψ j).2,
    ← compoundPoissonMarkKernel_apply]
  rw [← Measure.infinitePi_map_pi _ fun _ ↦ hcoe, Measure.map_map (by fun_prop) hmPi]; rfl

private lemma lintegral_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F s ∂((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (τ x) * F x.toNNReal := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ x)
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hτ_zero x hx]
  have hae : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := by rw [ae_iff]; convert hIic0 using 2; ext x; simp
  rw [show (volume.withDensity fun x ↦ ENNReal.ofReal (τ x)) = μ from rfl,
    lintegral_map hF measurable_real_toNNReal]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact setLIntegral_withDensity_eq_setLIntegral_mul _ hτ_m.ennreal_ofReal
    (hF.comp measurable_real_toNNReal) measurableSet_Ioi

/-- Real-density bridge for `mtpTotalRate` of a measurable nonnegative density `τ` vanishing on
`(-∞, 0]`. -/
theorem mtpTotalRate_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x) (κ : ℝ≥0)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * (κ : ℝ))) * τ x) (Ioi 0)) :
    mtpTotalRate ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) κ =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * (κ : ℝ))) * τ x) := by
  rw [mtpTotalRate_def, lintegral_pushRealToNNReal hτ_m hτ_zero (by fun_prop)]
  have hmul : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (τ x) *
        (1 - (ENNReal.expNeg ((κ : ℝ≥0∞) * (x.toNNReal : ℝ≥0∞)) : ℝ≥0∞)) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * (κ : ℝ))) * τ x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
        Real.coe_toNNReal x hx.out.le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ← ENNReal.ofReal_mul (hτ_nn x hx)]
      congr 1; rw [show -((κ : ℝ) * x) = -x * (κ : ℝ) by ring]; ring
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [hx.out, NNReal.coe_nonneg κ]))) (hτ_nn x hx)))]

/-- Real-density bridge identifying `mtpMeasureNNReal` of a Lebesgue-density Lévy measure with
`mtpMultivariateMeasure τ w (normalizedSimplex w hw)`. -/
theorem mtpMeasureNNReal_pushRealToNNReal {ι : Type*} [Fintype ι] {τ : ℝ → ℝ}
    (hτ_m : Measurable τ) (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    {w : ι → ℝ≥0} (hw : ∑ i, w i ≠ 0)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * ∑ i, (w i : ℝ))) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ i, (w i : ℝ))) * τ x) :
    mtpMeasureNNReal ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) w =
      mtpMultivariateMeasure τ w (normalizedSimplex w hw) := by
  classical
  let τ₀ := (volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal
  let κR : ℝ := ∑ i, (w i : ℝ)
  have hκR_eq : ((∑ i, w i : ℝ≥0) : ℝ) = κR := NNReal.coe_sum _ _
  have hκR_pos : 0 < κR := by rw [← hκR_eq]; exact_mod_cast pos_iff_ne_zero.mpr hw
  have hrate : mtpTotalRate τ₀ (∑ i, w i) =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κR)) * τ x) := by
    simpa only [hκR_eq] using mtpTotalRate_pushRealToNNReal hτ_m hτ_zero hτ_nn (∑ i, w i)
      (by simpa only [hκR_eq] using hint)
  apply Measure.ext_of_singleton; intro k
  by_cases hk : 0 < ∑ i, k i
  · have hn0 : ∑ i, k i ≠ 0 := Nat.ne_of_gt hk
    rw [mtpMeasureNNReal_singleton_of_pos τ₀ w hk, mtpMultivariateMeasure_singleton]
    have hfac (lam : ℝ≥0) : (∏ i, poissonMeasure (w i * lam) {k i}) =
        multinomialWeight (normalizedSimplex w hw).weights k *
          poissonMeasure ((∑ i, w i) * lam) {∑ i, k i} := by
      rw [← Measure.pi_singleton,
        pi_poissonMeasure_singleton_eq_multinomial_mul_poisson w hw lam k,
        multinomialMeasure_singleton, ite_eq_left rfl]
    simp_rw [hfac]
    have hmP : Measurable fun lam : ℝ≥0 ↦ poissonMeasure ((∑ i, w i) * lam) {∑ i, k i} :=
      (Measure.measurable_coe (measurableSet_singleton _)).comp (by fun_prop)
    rw [lintegral_const_mul _ hmP, ← mul_assoc, mul_comm (mtpTotalRate τ₀ (∑ i, w i))⁻¹,
      mul_assoc]
    congr 1
    have hm2 : Measurable fun x : ℝ ↦ ENNReal.ofReal (τ x) *
        poissonMeasure ((∑ i, w i) * x.toNNReal) {∑ i, k i} :=
      hτ_m.ennreal_ofReal.mul (hmP.comp measurable_real_toNNReal)
    rw [hrate, ← ENNReal.ofReal_inv_of_pos hpos, lintegral_pushRealToNNReal hτ_m hτ_zero hmP,
      ← lintegral_const_mul _ hm2]
    have hdens_m : Measurable fun x : ℝ ↦ ENNReal.ofReal (mtpMixingDensity τ κR x) := by
      refine (show Measurable fun x : ℝ ↦ mtpMixingDensity τ κR x from ?_).ennreal_ofReal
      simp_rw [mtpMixingDensity_def]
      exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)
    have hmZTP : Measurable fun lam : ℝ ↦ zeroTruncPoissonMeasure (lam * κR) := by fun_prop
    have hmPMF : Measurable fun x : ℝ ↦
        ENNReal.ofReal (zeroTruncPoissonPMF (x * κR) (∑ i, k i)) := by
      refine (show Measurable fun x : ℝ ↦ zeroTruncPoissonPMF (x * κR) (∑ i, k i) from ?_
        ).ennreal_ofReal
      simp_rw [zeroTruncPoissonPMF_of_ne_zero _ hn0]; fun_prop
    change _ = mtpUnivariateMeasure τ κR {∑ i, k i}
    rw [mtpUnivariateMeasure_def,
      Measure.bind_apply (measurableSet_singleton _) hmZTP.aemeasurable]
    simp_rw [zeroTruncPoissonMeasure_singleton]
    rw [mtpMixingMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens_m hmPMF]
    have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (mtpMixingDensity τ κR x) *
        ENNReal.ofReal (zeroTruncPoissonPMF (x * κR) (∑ i, k i)) = 0 :=
      setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
        simp only [Pi.zero_apply, mtpMixingDensity_of_nonpos τ κR (not_lt.mp hx),
          ENNReal.ofReal_zero, zero_mul]
    change _ = ∫⁻ x, ENNReal.ofReal (mtpMixingDensity τ κR x) *
      ENNReal.ofReal (zeroTruncPoissonPMF (x * κR) (∑ i, k i))
    conv_rhs => rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h1 : 0 < 1 - Real.exp (-x * κR) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.out, hκR_pos]))
    have hfac_ne : ((∑ i, k i).factorial : ℝ) ≠ 0 := by positivity
    rw [poissonMeasure_singleton, NNReal.coe_mul, hκR_eq, Real.coe_toNNReal x hx.out.le,
      mtpMixingDensity_of_pos τ κR hx, zeroTruncPoissonPMF_of_ne_zero _ hn0,
      ← ENNReal.ofReal_mul (hτ_nn x hx), ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h1.le (hτ_nn x hx)) hpos.le)]
    congr 1
    have hneg : -(x * κR) = -x * κR := by ring
    have h1' : 1 - Real.exp (-(x * κR)) ≠ 0 := by rw [hneg]; exact h1.ne'
    rw [mul_comm κR x, ← hneg]; field_simp [h1', hpos.ne', hfac_ne]
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring_nf)
  · have hk0 : k = 0 := funext fun i ↦
      Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hk) i (Finset.mem_univ i)
    subst hk0; rw [mtpMeasureNNReal_singleton_zero, mtpMultivariateMeasure_singleton_zero]

/-- Pushing `mtpMeasureNNReal` of a Lebesgue-density Lévy measure forward by `n ↦ ∑ i, n i`
recovers `mtpUnivariateMeasure τ (∑ i, (w i : ℝ))`. -/
theorem map_sum_mtpMeasureNNReal_pushRealToNNReal {ι : Type*} [Fintype ι] {τ : ℝ → ℝ}
    (hτ_m : Measurable τ) (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    {w : ι → ℝ≥0} (hw : ∑ i, w i ≠ 0)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * ∑ i, (w i : ℝ))) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ i, (w i : ℝ))) * τ x) :
    (mtpMeasureNNReal ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) w).map
      (fun n ↦ ∑ i, n i) = mtpUnivariateMeasure τ (∑ i, (w i : ℝ)) := by
  classical
  rw [mtpMeasureNNReal_pushRealToNNReal hτ_m hτ_zero hτ_nn hw hint hpos,
    mtpMultivariateMeasure_def,
    Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hsum_mn (n : ℕ) : (multinomialMeasure n (normalizedSimplex w hw)).map (fun k ↦ ∑ i, k i) =
      Measure.dirac n := by
    let _ := isProbabilityMeasure_multinomialMeasure n (normalizedSimplex w hw)
    apply Measure.ext_of_singleton; intro m
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton m),
      Measure.dirac_apply' n (measurableSet_singleton m)]
    by_cases hmn : n = m
    · subst hmn; rw [indicator_of_mem (mem_singleton n), Pi.one_apply]
      exact multinomialMeasure_sum_eq n (normalizedSimplex w hw)
    · rw [indicator_of_notMem (by simpa [eq_comm] using hmn)]
      refine measure_mono_null (t := ({k : ι → ℕ | ∑ i, k i = n})ᶜ)
        (fun k (hk : ∑ i, k i = m) (hkn : ∑ i, k i = n) ↦ hmn (hkn.symm.trans hk)) ?_
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
        multinomialMeasure_sum_eq, tsub_self]
  simp_rw [hsum_mn]; exact Measure.bind_dirac

/-- Joint Laplace functional of `poissonSharingLaw G₀ τ₀ ψ` for a finite base measure `G₀` and
Lévy-integrable `τ₀`. -/
theorem laplaceFunctional_poissonSharingLaw {J : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ψ : Fin J → ℝ≥0) {f : Fin J → X → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ N, (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂N j) : ℝ≥0∞) ∂poissonSharingLaw G₀ τ₀ ψ =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) *
        ∑ j, (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞))) : ℝ≥0∞)) ∂τ₀ ∂G₀) : ℝ≥0∞) := by
  have hmN : Measurable fun N : Fin J → Measure X ↦
      (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂N j) : ℝ≥0∞) := by fun_prop
  rw [poissonSharingLaw_def, Measure.lintegral_bind
    (poissonSharingKernel (X := X) ψ).measurable.aemeasurable hmN.aemeasurable]
  let g : X → ℝ≥0∞ := fun y ↦ ∑ j, (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞))
  have hae : (fun B₀ ↦ ∫⁻ N, (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂N j) : ℝ≥0∞)
      ∂poissonSharingKernel ψ B₀) =ᵐ[crmLaw τ₀ G₀]
        fun B₀ ↦ (ENNReal.expNeg (∫⁻ y, g y ∂B₀) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀] with B₀ hB₀
    let _ : IsFiniteMeasure B₀ := hB₀
    rw [poissonSharingKernel_apply]; simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    rw [lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ ((ψ j) • B₀).finitePoissonLawOf)
      (g := fun j (Nj : Measure X) ↦ (ENNReal.expNeg (∫⁻ x, f j x ∂Nj) : ℝ≥0∞))
      fun j ↦ by fun_prop]
    have hm1 (j : Fin J) :
        Measurable fun y : X ↦ 1 - (ENNReal.expNeg (f j y) : ℝ≥0∞) := by fun_prop
    have hm2 (j : Fin J) :
        Measurable fun y : X ↦ (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞)) := by fun_prop
    have hfac (j : Fin J) : ∫⁻ Nj, (ENNReal.expNeg (∫⁻ x, f j x ∂Nj) : ℝ≥0∞)
        ∂((ψ j) • B₀).finitePoissonLawOf = (ENNReal.expNeg (∫⁻ y,
          (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞)) ∂B₀) : ℝ≥0∞) := by
      have hL := Measure.laplaceFunctional_finitePoissonLawOf ((ψ j) • B₀) (hf j)
      rw [Measure.laplaceFunctional_def] at hL; simp only [id_eq] at hL
      rw [hL, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        lintegral_const_mul _ (hm1 j)]
    simp_rw [hfac, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum]
    rw [← lintegral_finsetSum Finset.univ fun j _ ↦ hm2 j]
  rw [lintegral_congr_ae hae]
  have hL := laplaceFunctional_crmLaw τ₀ G₀ (show Measurable g by fun_prop)
  rw [Measure.laplaceFunctional_def] at hL; simp only [id_eq] at hL; exact hL

private lemma lintegral_mtpMeasureNNReal_one_sub_prod_pow {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) (w : ι → ℝ≥0) {p : ι → ℝ≥0∞} (hp : ∀ i, p i ≤ 1) :
    ∫⁻ n : ι → ℕ, (1 - ∏ i, (p i) ^ (n i)) ∂mtpMeasureNNReal τ₀ w =
      (mtpTotalRate τ₀ (∑ i, w i))⁻¹ * ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) *
        ∑ i, (w i : ℝ≥0∞) * (1 - p i)) : ℝ≥0∞)) ∂τ₀ := by
  let g : (ι → ℕ) → ℝ≥0∞ := fun n ↦ 1 - ∏ i, (p i) ^ (n i)
  have hm : Measurable fun lam : ℝ≥0 ↦ Measure.pi fun i : ι ↦ poissonMeasure (w i * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  have hc : ({n : ι → ℕ | 0 < ∑ i, n i} : Set (ι → ℕ))ᶜ = {0} := by
    ext n; simp [funext_iff, Finset.sum_eq_zero_iff]
  have htot := lintegral_add_compl g (MeasurableSet.of_discrete (s := {n : ι → ℕ | 0 < ∑ i, n i}))
    (μ := τ₀.bind fun lam ↦ Measure.pi fun i ↦ poissonMeasure (w i * lam))
  rw [hc, setLIntegral_eq_zero (measurableSet_singleton 0) fun n hn ↦ by
    rw [mem_singleton_iff.mp hn]; simp [g], add_zero] at htot
  rw [mtpMeasureNNReal_def, lintegral_smul_measure, smul_eq_mul]; congr 1
  rw [htot, Measure.lintegral_bind hm.aemeasurable Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun lam ↦ ?_
  rw [← one_sub_lintegral_eq _ Measurable.of_discrete
    fun n ↦ Finset.prod_le_one fun i _ ↦ pow_le_one₀ bot_le (hp i)]; congr 1
  rw [lintegral_pi_prod_of_isProbabilityMeasure (fun i ↦ poissonMeasure (w i * lam))
    fun _ ↦ Measurable.of_discrete]
  have hcoord (i : ι) : ∫⁻ m : ℕ, (p i) ^ m ∂poissonMeasure (w i * lam) =
      (ENNReal.expNeg ((lam : ℝ≥0∞) * ((w i : ℝ≥0∞) * (1 - p i))) : ℝ≥0∞) := by
    rw [lintegral_pow_poissonMeasure_eq_expNeg (w i * lam) (hp i), ENNReal.coe_mul,
      mul_comm (w i : ℝ≥0∞) (lam : ℝ≥0∞), mul_assoc]
  simp_rw [hcoord, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.mul_sum]

/-- Unconditional finite-sum representation of `poissonSharingLaw G₀ τ₀ ψ` via normalized
locations and i.i.d. multivariate `MtP` count vectors from `mtpMeasureNNReal τ₀ ψ`. -/
theorem poissonSharingLaw_eq_poisson_sum_mtp {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ψ : Fin J → ℝ≥0) (hmtp0 : mtpTotalRate τ₀ (∑ j, ψ j) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, ψ j) < ∞) :
    poissonSharingLaw G₀ τ₀ ψ =
      ((poissonMeasure (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (G₀ Set.univ)⁻¹ • G₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ))).map
        (fun q j ↦ ∑ k ∈ Finset.range q.1, (q.2.2 k j : ℝ≥0∞) • Measure.dirac (q.2.1 k)) := by
  let _ := isProb_inv_smul G₀ hG₀
  let _ := isProbabilityMeasure_mtpMeasureNNReal hmtp0 hmtptop
  let Φ (q : ℕ × ((ℕ → X) × (ℕ → Fin J → ℕ))) (j : Fin J) :=
    ∑ k ∈ Finset.range q.1, (q.2.2 k j : ℝ≥0∞) • Measure.dirac (q.2.1 k)
  have hΦ : Measurable Φ :=
    measurable_poissonDiracSum (fun (a : Fin J → ℕ) (j : Fin J) ↦ (a j : ℝ≥0∞))
      fun _ ↦ by fun_prop
  refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  have hmN : Measurable fun N : Fin J → Measure X ↦
      (ENNReal.expNeg (∑ j, ∫⁻ x, f j x ∂N j) : ℝ≥0∞) := by fun_prop
  change _ = ∫⁻ N, _ ∂Measure.map Φ _
  rw [laplaceFunctional_poissonSharingLaw G₀ τ₀ hτ₀ ψ hf, lintegral_map hmN hΦ]
  let g : X × (Fin J → ℕ) → ℝ≥0∞ := fun p ↦ ∑ j, (p.2 j : ℝ≥0∞) * f j p.1
  have hlin (q : ℕ × ((ℕ → X) × (ℕ → Fin J → ℕ))) :
      ∑ j, ∫⁻ x, f j x ∂Φ q j = ∑ k ∈ Finset.range q.1, g (q.2.1 k, q.2.2 k) := by
    simp_rw [Φ, lintegral_finsetSum_smul_dirac _ _ _ (hf _)]; exact Finset.sum_comm
  simp_rw [hlin]; rw [laplace_poisson_prod_infinitePi_prod _ _ _ (by fun_prop)]; congr 2
  have hinner (y : X) : ∫⁻ n, (1 - (ENNReal.expNeg (g (y, n)) : ℝ≥0∞)) ∂mtpMeasureNNReal τ₀ ψ =
      (mtpTotalRate τ₀ (∑ j, ψ j))⁻¹ * ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) *
        ∑ j, (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞))) : ℝ≥0∞)) ∂τ₀ := by
    have hpow_eq (n : Fin J → ℕ) : (ENNReal.expNeg (g (y, n)) : ℝ≥0∞) =
        ∏ j, ((ENNReal.expNeg (f j y) : ℝ≥0∞)) ^ (n j) := by
      simp only [g, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [mul_comm (n j : ℝ≥0∞) (f j y), ENNReal.expNeg_mul_natCast, ENNReal.coe_pow]
    simp_rw [hpow_eq]
    exact lintegral_mtpMeasureNNReal_one_sub_prod_pow τ₀ ψ
      fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (measure_ne_top G₀ Set.univ) hmtptop.ne),
    lintegral_smul_measure, smul_eq_mul]; simp_rw [hinner]
  have hmLam : Measurable fun y : X ↦ ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) *
      ∑ j, (ψ j : ℝ≥0∞) * (1 - (ENNReal.expNeg (f j y) : ℝ≥0∞))) : ℝ≥0∞)) ∂τ₀ := by
    simpa using (measurable_one_sub_expNeg_mul (by fun_prop)).lintegral_prod_right'
  rw [lintegral_const_mul _ hmLam, mul_comm (G₀ Set.univ) (mtpTotalRate τ₀ (∑ j, ψ j))]
  exact (mul_inv_cancel_two hmtp0 hmtptop.ne hG₀ (measure_ne_top G₀ Set.univ)).symm

private def hibpSubclusterMap {J : ℕ} {M : Fin J → ℕ}
    (q : ℕ × ((ℕ → X) × ((ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0))))
    (j : Fin J) (i : Fin (M j)) : Measure X :=
  ∑ k ∈ Finset.range q.1,
    (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l i : ℝ≥0∞)) • Measure.dirac (q.2.1 k)
private lemma measurable_hibpSubclusterMap {J : ℕ} {M : Fin J → ℕ} :
    Measurable (hibpSubclusterMap (X := X) (J := J) (M := M)) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_
  have hstep : Measurable fun p :
      ℕ × ((ℕ → X) × ((ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0))) ↦
      ∑ l ∈ Finset.range p.1, (p.2.2.2 j k l i : ℝ≥0∞) :=
    measurable_from_prod_countable_right fun m ↦
      Finset.measurable_sum (Finset.range m) fun l _ ↦ by fun_prop
  exact measurable_smul_dirac (hstep.comp ((show Measurable fun r :
    (ℕ → X) × ((ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0)) ↦ r.2.1 k j by fun_prop
    ).prodMk measurable_id)) ((measurable_pi_apply k).comp measurable_fst)

/-- Unconditional finite-sum subcluster representation of `hibpLaw G₀ τ₀ ν G M` over i.i.d. dish
locations, `MtP` subcluster count vectors, and active mark arrays. -/
theorem hibpLaw_eq_poisson_sum_mtp_subclusters {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal
    let Gbar₀ : Measure X := (G₀ Set.univ)⁻¹ • G₀
    hibpLaw G₀ τ₀ ν G M =
      ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j))))).map
        (fun q j i ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l i : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k)) := by
  intro ψ φ Gbar₀
  let _ : IsProbabilityMeasure Gbar₀ := isProb_inv_smul G₀ hG₀
  let _ := isProbabilityMeasure_mtpMeasureNNReal hmtp0 hmtptop
  let S (j : Fin J) := jointTruncMarkMeasure (ν j) (G j) (M j)
  let _ (j : Fin J) : IsProbabilityMeasure (S j) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let P_marks : Measure (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0) :=
    Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ S j
  let Ω_tail := (ℕ → X) × ((ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0))
  refine measure_depPi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  have hmZ : Measurable fun Z : ∀ j : Fin J, Fin (M j) → Measure X ↦
      (ENNReal.expNeg (∑ j, ∑ i, ∫⁻ x, f j i x ∂Z j i) : ℝ≥0∞) := by fun_prop
  change _ = ∫⁻ Z, _ ∂Measure.map hibpSubclusterMap _
  rw [laplaceFunctional_hibpLaw G₀ τ₀ hτ₀ ν G M hf,
    lintegral_map hmZ measurable_hibpSubclusterMap]
  let L (j : Fin J) (y : X) : ℝ≥0∞ :=
    ∫⁻ a, (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂S j
  have hL_le (j : Fin J) (y : X) : L j y ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans (by simp)
  have hL_meas (j : Fin J) : Measurable (L j) :=
    (show Measurable fun p : X × (Fin (M j) → ℝ≥0) ↦
      (ENNReal.expNeg (∑ i, (p.2 i : ℝ≥0∞) * f j i p.1) : ℝ≥0∞) by fun_prop).lintegral_prod_right'
  have h1_sub_L (j : Fin J) (y : X) : 1 - L j y = (ibpRate (ν j) (G j) (M j))⁻¹ *
      ∫⁻ s, (1 - ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j := by
    rw [one_sub_lintegral_eq (S j) (by fun_prop)
      (fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
      show S j = jointTruncMarkMeasure (ν j) (G j) (M j) from rfl, jointTruncMarkMeasure_def,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_activeMarkMeasure_one_sub_expNeg (ν j) (G j) fun i ↦ f j i y]
  let E (n : ℕ) (Y : ℕ → X) (Xk : ℕ → Fin J → ℕ) (A : ∀ j, ℕ → ℕ → Fin (M j) → ℝ≥0) : ℝ≥0∞ :=
    (ENNReal.expNeg (∑ j, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (Xk k j),
      ∑ i, (A j k l i : ℝ≥0∞) * f j i (Y k)) : ℝ≥0∞)
  have hlin (q : ℕ × Ω_tail) : (∑ j, ∑ i, ∫⁻ x, f j i x ∂hibpSubclusterMap q j i) =
      ∑ j, ∑ k ∈ Finset.range q.1, ∑ l ∈ Finset.range (q.2.2.1 k j),
        ∑ i, (q.2.2.2 j k l i : ℝ≥0∞) * f j i (q.2.1 k) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [hibpSubclusterMap, lintegral_finsetSum_smul_dirac _ _ _ (hf j _), Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hmFull : Measurable fun q : ℕ × Ω_tail ↦ E q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    dsimp only [E]
    simpa only [Function.comp_def, hlin] using hmZ.comp measurable_hibpSubclusterMap
  simp_rw [hlin]; change _ = ∫⁻ q : ℕ × Ω_tail, E q.1 q.2.1 q.2.2.1 q.2.2.2 ∂_
  rw [lintegral_prod _ hmFull.aemeasurable]
  let M_y (y : X) : ℝ≥0∞ := ∫⁻ Xk : Fin J → ℕ, (∏ j, (L j y) ^ (Xk j)) ∂mtpMeasureNNReal τ₀ ψ
  have hmLY : Measurable M_y :=
    (measurable_from_prod_countable_left fun Xk ↦ Finset.measurable_prod Finset.univ
      fun j _ ↦ (hL_meas j).pow_const (Xk j) :
      Measurable fun p : X × (Fin J → ℕ) ↦ ∏ j, (L j p.1) ^ (p.2 j)).lintegral_prod_right'
  have hstep_n (n : ℕ) : ∫⁻ r : Ω_tail, E n r.1 r.2.1 r.2.2
      ∂((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod P_marks)) =
      (∫⁻ y, M_y y ∂Gbar₀) ^ n := by
    have hmR : Measurable fun r : Ω_tail ↦ E n r.1 r.2.1 r.2.2 := by
      simpa only [Function.comp_def, id_eq] using
        hmFull.comp (measurable_const (a := n).prodMk measurable_id)
    rw [lintegral_prod _ hmR.aemeasurable]
    have hstep_Y (Yseq : ℕ → X) :
        ∫⁻ p : (ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0), E n Yseq p.1 p.2
          ∂((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod P_marks) =
        ∏ k ∈ Finset.range n, M_y (Yseq k) := by
      have hmRY : Measurable fun p :
          (ℕ → Fin J → ℕ) × (∀ j : Fin J, ℕ → ℕ → Fin (M j) → ℝ≥0) ↦ E n Yseq p.1 p.2 := by
        simpa only [Function.comp_def, id_eq] using
          hmR.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hmRY.aemeasurable]
      have hstep_X (Xseq : ℕ → Fin J → ℕ) : ∫⁻ A, E n Yseq Xseq A ∂P_marks =
          ∏ k ∈ Finset.range n, ∏ j : Fin J, (L j (Yseq k)) ^ (Xseq k j) := by
        dsimp only [E, P_marks]
        simp_rw [ENNReal.expNeg_sum (Finset.univ : Finset (Fin J)), ENNReal.ofNNReal_finsetProd]
        have hmAj (j : Fin J) : Measurable fun Aj : ℕ → ℕ → Fin (M j) → ℝ≥0 ↦
            (ENNReal.expNeg (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (Xseq k j),
              ∑ i, (Aj k l i : ℝ≥0∞) * f j i (Yseq k)) : ℝ≥0∞) :=
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (Finset.measurable_sum (Finset.range n) fun k _ ↦
              Finset.measurable_sum (Finset.range (Xseq k j)) fun l _ ↦ by fun_prop))
        rw [lintegral_pi_prod_of_isProbabilityMeasure _ hmAj]
        have hj (j : Fin J) : ∫⁻ Aj : ℕ → ℕ → Fin (M j) → ℝ≥0,
            (ENNReal.expNeg (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (Xseq k j),
              ∑ i, (Aj k l i : ℝ≥0∞) * f j i (Yseq k)) : ℝ≥0∞)
            ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ S j) =
            ∏ k ∈ Finset.range n, (L j (Yseq k)) ^ (Xseq k j) := by
          simp_rw [ENNReal.expNeg_sum (Finset.range n), ENNReal.ofNNReal_finsetProd]
          have hmk (k : ℕ) : Measurable fun Ak : ℕ → Fin (M j) → ℝ≥0 ↦
              (ENNReal.expNeg (∑ l ∈ Finset.range (Xseq k j),
                ∑ i, (Ak l i : ℝ≥0∞) * f j i (Yseq k)) : ℝ≥0∞) :=
            measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (Finset.measurable_sum (Finset.range (Xseq k j)) fun l _ ↦ by fun_prop))
          rw [lintegral_infinitePi_prod_range _ n hmk]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp_rw [ENNReal.expNeg_sum (Finset.range (Xseq k j)), ENNReal.ofNNReal_finsetProd]
          exact lintegral_infinitePi_prod_finset_range (S j) (Xseq k j)
            (h := fun a : Fin (M j) → ℝ≥0 ↦
              (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * f j i (Yseq k)) : ℝ≥0∞)) (by fun_prop)
        simp_rw [hj]; exact Finset.prod_comm
      simp only [hstep_X]
      exact lintegral_infinitePi_prod_range (mtpMeasureNNReal τ₀ ψ) n
        (h := fun k (Xk : Fin J → ℕ) ↦ ∏ j : Fin J, (L j (Yseq k)) ^ (Xk j))
        fun _ ↦ Measurable.of_discrete
    simp only [hstep_Y]; exact lintegral_infinitePi_prod_finset_range Gbar₀ n hmLY
  change _ = ∫⁻ n : ℕ, ∫⁻ r : Ω_tail, E n r.1 r.2.1 r.2.2
    ∂((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
      ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod P_marks)) ∂poissonMeasure φ
  simp_rw [hstep_n]
  have hle_y (y : X) : M_y y ≤ 1 :=
    (lintegral_mono fun _ ↦ Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hL_le j y)).trans
      (by simp)
  rw [lintegral_pow_poissonMeasure_eq_expNeg φ ((lintegral_mono hle_y).trans (by simp))]; congr 2
  rw [one_sub_lintegral_eq Gbar₀ hmLY hle_y, show Gbar₀ = (G₀ Set.univ)⁻¹ • G₀ from rfl,
    lintegral_smul_measure, smul_eq_mul]
  have hinner_y (y : X) : 1 - M_y y = (mtpTotalRate τ₀ (∑ j, ψ j))⁻¹ *
      ∫⁻ s₀, (1 - (ENNReal.expNeg ((s₀ : ℝ≥0∞) * ∑ j, ∫⁻ s,
        (1 - ∏ i, ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s)
          ∂ν j) : ℝ≥0∞)) ∂τ₀ := by
    rw [one_sub_lintegral_eq _ Measurable.of_discrete
      (fun _ ↦ Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hL_le j y)),
      lintegral_mtpMeasureNNReal_one_sub_prod_pow τ₀ ψ fun j ↦ hL_le j y]
    congr 1; refine lintegral_congr fun s₀ ↦ ?_; congr 4; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1_sub_L j y, show (ψ j : ℝ≥0∞) = ibpRate (ν j) (G j) (M j) from
      ENNReal.coe_toNNReal (hψ j).2.ne, ← mul_assoc, ENNReal.mul_inv_cancel (hψ j).1 (hψ j).2.ne,
      one_mul]
  simp_rw [hinner_y]
  have hmInner : Measurable fun y : X ↦ ∫⁻ s₀, (1 - (ENNReal.expNeg ((s₀ : ℝ≥0∞) *
      ∑ j, ∫⁻ s, (1 - ∏ i, ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s)
        ∂ν j) : ℝ≥0∞)) ∂τ₀ := by
    simpa using (measurable_one_sub_expNeg_mul (Finset.measurable_sum Finset.univ
      fun j _ ↦ measurable_lintegral_one_sub_prod_mark (ν j) (G j) (hf j))).lintegral_prod_right'
  rw [lintegral_const_mul _ hmInner,
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top (measure_ne_top G₀ Set.univ) hmtptop.ne),
    mul_comm (G₀ Set.univ) (mtpTotalRate τ₀ (∑ j, ψ j))]
  exact (mul_inv_cancel_two hmtp0 hmtptop.ne hG₀ (measure_ne_top G₀ Set.univ)).symm

/-- Pushing `hibpLaw G₀ τ₀ ν G M` forward by summing customer random measures within each group
yields the unconditional Poisson-`MtP` subcluster sum weighted by total mark sums. -/
theorem map_sum_hibpLaw_eq_poisson_sum_mtp {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0) (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0)
    [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ (∑ j, ψ j)).toNNReal
    let Gbar₀ : Measure X := (G₀ Set.univ)⁻¹ • G₀
    (hibpLaw G₀ τ₀ ν G M).map (fun Z j ↦ ∑ i : Fin (M j), Z j i) =
      ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ Gbar₀).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ₀ ψ).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j))))).map
        (fun q j ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), ∑ i : Fin (M j), (q.2.2.2 j k l i : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k)) := by
  intro ψ φ Gbar₀
  rw [hibpLaw_eq_poisson_sum_mtp_subclusters G₀ hG₀ τ₀ hτ₀ ν G M hψ hmtp0 hmtptop]
  change (Measure.map hibpSubclusterMap _).map _ = _
  rw [Measure.map_map (by fun_prop) measurable_hibpSubclusterMap]; congr 1; funext q j
  change (∑ i : Fin (M j), ∑ k ∈ Finset.range q.1,
      (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l i : ℝ≥0∞)) • Measure.dirac (q.2.1 k)) = _
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext s hs
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul]; rw [Finset.sum_comm]

end Papers.arxiv_2103_11407
