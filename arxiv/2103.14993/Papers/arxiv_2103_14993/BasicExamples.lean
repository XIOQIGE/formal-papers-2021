module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Plancherel
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Basic Examples and Remarks on `(p, q)`-Frame Measures

This module formalizes the Section 2 examples and remarks from `arXiv:2103.14993` under
standard Lean axioms:

* Boundedness and uniform continuity of the Fourier–Stieltjes transform of a finite Borel measure.
* Finite convolutions of Dirac measures and countable weighted Dirac frame measures on the dual.
* Hausdorff–Young `(p, q)`-Bessel property for Haar and Plancherel measures (`1 < p ≤ 2`) proved
  from Plancherel's theorem and the Riesz–Thorin interpolation theorem.
* Frame measures obtained from restricted Haar measures and bounded positive dual densities.
* Bessel weight scaling: counterexample to the stated `B / μ(G)` bound, sharp `B / μ(G)^(q / p')`
  repair, and universal existence of `(p, q)`-Bessel measures for finite Borel measures.
* Relationship between `(p, q)`-frame-spectral sets and purely atomic `(p, q)`-frame measures:
  forward implication, counterexample to the unscaled frequency-rescaling converse on `ℝ`, and
  repaired weighted `q`-frame converse.

## Source correspondence

* `rem2.4` (`main.tex:187-190`): `norm_fourierStieltjes_le`,
  `fourierStieltjes_group_uniformContinuous`, `uniformContinuous_fourierStieltjes`.
* `exam2.8` (`main.tex:200-205`): `isPQFrameMeasureWith_dirac`, `foldl_conv_dirac`,
  `conv_list_dirac_eq_dirac_sum`, `isPQFrameMeasureWith_conv_dirac`.
* `exam2.81` (`main.tex:208-212`): `isPQBesselMeasureOnL1InterLpWith_plancherelMeasure`.
* `exam2.9` (`main.tex:213-226`): `isFrameMeasureWith_restrict_haar_withDensity`,
  `isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable`.
* `rem2.10` (`main.tex:227-233`): `rem2_10_counterexample`, `rem2_10_repair_zero`,
  `rem2_10_repair`, `exists_pqBesselMeasure`.
* `rem2.12` (`main.tex:242-254`): `rem2_12_forward`, `rem2_12_counterexample`,
  `rem2_12_converse_repaired`.

## Formalization notes

* In `rem2.10`, the stated condition `∑ c_ω ≤ B / μ(G)` omits the exponent `q / p'` on `μ(G)`;
  `rem2_10_counterexample` refutes the unexponentiated bound and `rem2_10_repair` proves the sharp
  bound with `B / μ(G)^(q / p')`.
* In `rem2.12`, the converse claiming that `Λ = {c_ω^(1/q) ω}` is a `q`-frame for `L^p(μ)`
  fails both syntactically on general LCA groups and quantitatively on `ℝ`;
  `rem2_12_counterexample` gives a counterexample on `ℝ`, and `rem2_12_converse_repaired` proves
  the repaired weighted `q`-frame equivalence.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise MeasureTheory Uniformity

namespace Papers.arxiv_2103_14993

private lemma aestronglyMeasurable_sum_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {Ω : Set X} (hΩ : Ω.Countable) (w : Ω → ℝ≥0∞) (g : X → ℂ) :
    AEStronglyMeasurable g (Measure.sum (fun ω : Ω ↦ w ω • Measure.dirac ω.1)) := by
  have _ : Countable Ω := hΩ.to_subtype
  rw [aestronglyMeasurable_sum_measure_iff]
  exact fun _ ↦ aestronglyMeasurable_dirac.smul_measure _

private lemma enorm_star_charPairing {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (x : G) (γ : PontryaginDual (Multiplicative G)) :
    ‖star (charPairing x γ)‖ₑ = 1 := by
  rw [← eNorm_norm, norm_star, norm_charPairing]; simp

/-! ### Boundedness and uniform continuity of the Fourier–Stieltjes transform -/

section FourierStieltjesProperties

/-- The Fourier–Stieltjes transform is uniformly bounded by `(μ Set.univ).toReal`. -/
theorem norm_fourierStieltjes_le {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) :
    ‖fourierStieltjes μ γ‖ ≤ (μ Set.univ).toReal := by
  rw [← fourierTransform_one_eq_fourierStieltjes]
  exact (norm_fourierTransform_le μ _ γ).trans_eq (by simp [measureReal_def])

private lemma integrable_star_charPairing {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (γ : PontryaginDual (Multiplicative G)) :
    Integrable (fun x : G ↦ star (charPairing x γ)) μ :=
  (integrable_const (1 : ℝ)).mono' ((continuous_charPairing_left γ).star).aestronglyMeasurable
    (.of_forall fun _ ↦ by simp)

/-- The Fourier–Stieltjes transform of a finite Borel measure on a `σ`-compact Hausdorff LCA
group is uniformly continuous with respect to the group neighborhood filter at `1`. -/
theorem fourierStieltjes_group_uniformContinuous {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [T2Space G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] :
    ∀ ε > 0, ∃ U ∈ 𝓝 (1 : PontryaginDual (Multiplicative G)),
      ∀ γ₁ γ₂, γ₂⁻¹ * γ₁ ∈ U → ‖fourierStieltjes μ γ₁ - fourierStieltjes μ γ₂‖ < ε := by
  intro ε hε
  let B : ℕ → Set G := Set.accumulate (compactCovering G)
  have hB_comp : ∀ n, IsCompact (B n) := fun n ↦
    (Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ isCompact_compactCovering G k
  have htend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 (μ Set.univ)) := by
    rw [← show (⋃ n, B n) = Set.univ by rw [Set.iUnion_accumulate, iUnion_compactCovering]]
    exact tendsto_measure_iUnion_atTop Set.monotone_accumulate
  have hcompl_tend : Tendsto (fun n ↦ μ (B n)ᶜ) atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl (measure_ne_top μ Set.univ))
    rw [tsub_self] at hsub
    exact hsub.congr fun n ↦
      (measure_compl (hB_comp n).isClosed.measurableSet (measure_ne_top μ _)).symm
  obtain ⟨n, hn⟩ := (hcompl_tend.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)))).exists
  let K : Set G := B n
  have hK_comp : IsCompact K := hB_comp n
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_compl_real : μ.real Kᶜ < ε / 4 := by
    rw [measureReal_def]; exact ENNReal.toReal_lt_of_lt_ofReal hn
  let M : ℝ := (μ Set.univ).toReal + 1
  let δ : ℝ := ε / (2 * M)
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := by positivity
  let U : Set (PontryaginDual (Multiplicative G)) :=
    PontryaginDual.compactBall 1 ((multiplicativeHomeomorph G).symm '' K) δ
  have hU_mem : U ∈ 𝓝 (1 : PontryaginDual (Multiplicative G)) :=
    (PontryaginDual.isOpen_compactBall 1
      (hK_comp.image (multiplicativeHomeomorph G).symm.continuous) δ).mem_nhds
      (PontryaginDual.self_mem_compactBall 1 _ hδ)
  refine ⟨U, hU_mem, fun γ₁ γ₂ hγ ↦ ?_⟩
  have hint1 := integrable_star_charPairing μ γ₁
  have hint2 := integrable_star_charPairing μ γ₂
  have hnorm_diff : ∀ x : G, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ =
      ‖charPairing x (γ₂⁻¹ * γ₁) - 1‖ := fun x ↦ by
    have hmul : charPairing x γ₁ = charPairing x γ₂ * charPairing x (γ₂⁻¹ * γ₁) := by
      rw [← charPairing_mul, mul_inv_cancel_left]
    calc
      ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖
          = ‖star (charPairing x γ₂) * (star (charPairing x (γ₂⁻¹ * γ₁)) - 1)‖ := by
            rw [hmul, star_mul', mul_sub, mul_one]
      _ = ‖star (charPairing x γ₂)‖ * ‖star (charPairing x (γ₂⁻¹ * γ₁) - 1)‖ := by
            rw [norm_mul, star_sub, star_one]
      _ = ‖charPairing x (γ₂⁻¹ * γ₁) - 1‖ := by
            rw [norm_star, norm_charPairing, one_mul, norm_star]
  have hnorm_int : Integrable (fun x : G ↦ ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖)
      μ := (hint1.sub hint2).norm
  have hle_split : ‖fourierStieltjes μ γ₁ - fourierStieltjes μ γ₂‖ ≤
      (∫ x in K, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ ∂μ) +
        (∫ x in Kᶜ, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ ∂μ) := by
    rw [fourierStieltjes_def, fourierStieltjes_def, ← integral_sub hint1 hint2]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_add_compl hK_meas hnorm_int).symm
  have hK_bound : ∫ x in K, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ ∂μ ≤
      δ * μ.real K := by
    have hpt : ∀ x ∈ K, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ ≤ δ := fun x hx ↦ by
      rw [hnorm_diff, charPairing_def]
      simpa using ((PontryaginDual.mem_compactBall_iff.mp hγ) _ (Set.mem_image_of_mem _ hx)).le
    exact (setIntegral_mono_on hnorm_int.integrableOn (integrable_const δ) hK_meas hpt).trans_eq
      (by simp [mul_comm])
  have hKc_bound : ∫ x in Kᶜ, ‖star (charPairing x γ₁) - star (charPairing x γ₂)‖ ∂μ ≤
      2 * μ.real Kᶜ :=
    (setIntegral_mono_on hnorm_int.integrableOn (integrable_const 2) hK_meas.compl fun x _ ↦
      (norm_sub_le _ _).trans_eq (by simp; norm_num)).trans_eq (by simp [mul_comm])
  have hK_real_le : μ.real K ≤ (μ Set.univ).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (subset_univ K))
  have hterm1 : δ * μ.real K < ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK_real_le hδ.le
    have h2 : δ * (μ Set.univ).toReal < δ * M := mul_lt_mul_of_pos_left (by linarith) hδ
    have h3 : δ * M = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
    linarith
  linarith

/-- The Fourier–Stieltjes transform of a finite Borel measure is uniformly continuous with
respect to the topological group uniformity on `PontryaginDual (Multiplicative G)`. -/
theorem uniformContinuous_fourierStieltjes {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] :
    @UniformContinuous _ _ (IsTopologicalGroup.rightUniformSpace _) _ (fourierStieltjes μ) := by
  change Tendsto (Prod.map (fourierStieltjes μ) (fourierStieltjes μ))
    (IsTopologicalGroup.rightUniformSpace (PontryaginDual (Multiplicative G))).uniformity (𝓤 ℂ)
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  obtain ⟨U, hU_mem, hU⟩ := fourierStieltjes_group_uniformContinuous μ ε hε
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(fun p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G) ↦
      p.2 * p.1⁻¹) ⁻¹' U, preimage_mem_comap hU_mem, fun p hp ↦ ?_⟩
  change dist (fourierStieltjes μ p.1) (fourierStieltjes μ p.2) < ε
  rw [dist_comm, Complex.dist_eq]
  exact hU p.2 p.1 (by simpa [mul_comm] using hp)

end FourierStieltjesProperties

/-! ### Dirac convolutions and countable weighted atomic dual frame measures -/

section DiracExamples

/-- Single-Dirac `(p, q)`-frame measure: any countable weighted sum of Dirac measures on the dual
with total mass in `[A, B]` (`0 < A ≤ B`) is a `(p, q)`-frame measure for `Measure.dirac x`. -/
theorem isPQFrameMeasureWith_dirac {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) {x : G} {Ω : Set (PontryaginDual (Multiplicative G))} (hΩ : Ω.Countable)
    {c : Ω → ℝ} (hc_pos : ∀ ω, 0 < c ω) (hc_sum : Summable c)
    (hA_le : A ≤ ∑' ω : Ω, c ω) (h_le_B : ∑' ω : Ω, c ω ≤ B) :
    IsPQFrameMeasureWith p q A B (Measure.dirac x)
      (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)) := by
  let ν : Measure (PontryaginDual (Multiplicative G)) :=
    Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)
  have haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) (Measure.dirac x) →
      AEStronglyMeasurable (fourierTransform (Measure.dirac x) f) ν := fun f _ ↦
    aestronglyMeasurable_sum_dirac hΩ (fun ω ↦ ENNReal.ofReal (c ω)) _
  rw [isPQFrameMeasureWith_iff_lintegral hp hq hA (hA_le.trans h_le_B) haesm]
  intro f _
  have hft_norm : ∀ γ, ‖fourierTransform (Measure.dirac x) f γ‖ₑ = ‖f x‖ₑ := fun γ ↦ by
    rw [fourierTransform_def, integral_dirac (fun y ↦ f y * star (charPairing y γ)) x, eNorm_mul,
      enorm_star_charPairing, mul_one]
  have hlhs : (∫⁻ y, ‖f y‖ₑ ^ p ∂Measure.dirac x) ^ (q / p) = ‖f x‖ₑ ^ q := by
    rw [lintegral_dirac, ← ENNReal.rpow_mul, mul_div_cancel₀ q (by linarith : (0 : ℝ) < p).ne']
  have hrhs : ∫⁻ γ, ‖fourierTransform (Measure.dirac x) f γ‖ₑ ^ q ∂ν =
      ENNReal.ofReal (∑' ω : Ω, c ω) * ‖f x‖ₑ ^ q := by
    rw [lintegral_sum_measure]
    have hterm : ∀ ω : Ω, ∫⁻ γ, ‖fourierTransform (Measure.dirac x) f γ‖ₑ ^ q ∂
        (ENNReal.ofReal (c ω) • Measure.dirac ω.1) = ENNReal.ofReal (c ω) * ‖f x‖ₑ ^ q :=
      fun ω ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hft_norm]
    simp_rw [hterm, ENNReal.tsum_mul_right,
      ENNReal.ofReal_tsum_of_nonneg (fun ω ↦ (hc_pos ω).le) hc_sum]
  rw [hlhs, hrhs]
  exact ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal hA_le) _,
    mul_le_mul_left (ENNReal.ofReal_le_ofReal h_le_B) _⟩

/-- Folding additive convolution with Dirac measures shifts a Dirac measure by the list sum. -/
theorem foldl_conv_dirac {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (x₀ : G) (xs : List G) :
    xs.foldl (fun acc x ↦ acc ∗ Measure.dirac x) (Measure.dirac x₀) =
      Measure.dirac (x₀ + xs.sum) := by
  induction xs generalizing x₀ with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Measure.dirac_conv_dirac, List.sum_cons]
    rw [ih (x₀ + x), add_assoc]

/-- Any nonempty finite convolution of Dirac measures equals the Dirac measure at the sum. -/
theorem conv_list_dirac_eq_dirac_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (xs : List G) (hxs : xs ≠ []) :
    xs.tail.foldl (fun acc x ↦ acc ∗ Measure.dirac x) (Measure.dirac (xs.head hxs)) =
      Measure.dirac xs.sum := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons x t =>
    simp only [List.tail_cons, List.head_cons, List.sum_cons]
    exact foldl_conv_dirac x t

/-- Finite-convolution Dirac `(p, q)`-frame measure: any countable weighted sum of dual Diracs
with total weight in `[A, B]` is a `(p, q)`-frame measure for `δ_{x₁} ∗ ... ∗ δ_{x_n}`. -/
theorem isPQFrameMeasureWith_conv_dirac {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) (xs : List G) (hxs : xs ≠ []) {Ω : Set (PontryaginDual (Multiplicative G))}
    (hΩ : Ω.Countable) {c : Ω → ℝ} (hc_pos : ∀ ω, 0 < c ω) (hc_sum : Summable c)
    (hA_le : A ≤ ∑' ω : Ω, c ω) (h_le_B : ∑' ω : Ω, c ω ≤ B) :
    IsPQFrameMeasureWith p q A B
      (xs.tail.foldl (fun acc x ↦ acc ∗ Measure.dirac x) (Measure.dirac (xs.head hxs)))
      (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)) := by
  rw [conv_list_dirac_eq_dirac_sum xs hxs]
  exact isPQFrameMeasureWith_dirac hp hq hA hΩ hc_pos hc_sum hA_le h_le_B

end DiracExamples

/-! ### Hausdorff–Young `(p, q)`-Bessel property for Haar and Plancherel measures -/

section HausdorffYoungExample

private lemma two_le_of_le_two_holder {p q : ℝ} (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    2 ≤ q :=
  (inv_le_inv₀ hpq.symm.pos (by norm_num)).mp
    (by linarith [inv_anti₀ hpq.pos hp2, hpq.inv_add_inv_eq_one])

/-- Hausdorff–Young inequality: for `1 < p ≤ 2` and conjugate `q` (`p⁻¹ + q⁻¹ = 1`), the
Plancherel measure `μ_hat` on `PontryaginDual (Multiplicative G)` is `(p, q)`-Bessel on
`L¹(μ_G) ∩ L^p(μ_G)` with Bessel constant `B = 1`. -/
theorem isPQBesselMeasureOnL1InterLpWith_plancherelMeasure {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure]
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) :
    let μ' : Measure (Multiplicative G) := μ_G
    IsPQBesselMeasureOnL1InterLpWith p q 1 μ_G
      (@MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
        (t2Space_multiplicative G) _ _ _ _ μ'
        (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)) := by
  intro μ'
  have _ : T2Space (Multiplicative G) := t2Space_multiplicative G
  have _ : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ_G
  have _ : μ'.Regular := regular_multiplicative G μ_G
  let μ_hat : Measure (PontryaginDual (Multiplicative G)) :=
    MeasureTheory.plancherelMeasure (G := Multiplicative G) μ'
  have _ : μ_hat.IsHaarMeasure := MeasureTheory.plancherelMeasure_isHaarMeasure μ'
  have _ : μ_hat.Regular := MeasureTheory.plancherelMeasure_regular μ'
  have hconjR : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp, hpq⟩
  have hq : 1 < q := hconjR.symm.lt
  have _ : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hconjR.ennrealOfReal
  have hq2E : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (two_le_of_le_two_holder hp2 hconjR)
  rw [isPQBesselMeasureOnL1InterLpWith_iff]
  refine ⟨hp, hq, one_pos, fun f hf₁ hfp ↦ ?_⟩
  let T : Lp ℂ 2 μ' →L[ℂ] Lp ℂ 2 μ_hat :=
    (Lp.plancherelEquiv (G := Multiplicative G) μ').toLinearIsometry.toContinuousLinearMap
  have hT_L2 : ‖T‖ ≤ ((1 : ℝ≥0) : ℝ) := T.opNorm_le_bound zero_le_one fun u ↦ by simp [T]
  have hT_L1Linf : ∀ u : Lp ℂ 2 μ', Integrable (u : Multiplicative G → ℂ) μ' →
      eLpNorm (T u) ∞ μ_hat ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (u : Multiplicative G → ℂ) 1 μ' := by
    intro u hu1
    have hTu_ae : T u =ᵐ[μ_hat] MeasureTheory.fourierTransform μ' (u : Multiplicative G → ℂ) := by
      simpa [T, Lp.toLp_coeFn] using
        Integrable.coeFn_plancherelEquiv_toLp (μ := μ') hu1 (Lp.memLp u)
    rw [eLpNorm_congr_ae hTu_ae, ENNReal.coe_one, one_mul,
      eLpNorm_exponent_top (MeasureTheory.continuous_fourierTransform hu1).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (.of_forall fun χ ↦
      MeasureTheory.norm_fourierTransform_le μ' (u : Multiplicative G → ℂ) χ)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hu1.norm (.of_forall fun _ ↦ norm_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm hu1.aestronglyMeasurable]
    exact lintegral_congr fun x ↦ by rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  let g : G → ℂ := hf₁.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ_G] g := hf₁.aestronglyMeasurable.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf₁.aestronglyMeasurable.stronglyMeasurable_mk
  have hg1 : Integrable g μ_G := hf₁.congr hfg
  have hgp : MemLp g (ENNReal.ofReal p) μ_G := hfp.ae_eq hfg
  let g_seq : ℕ → G → ℂ := fun n x ↦ if ‖g x‖ ≤ (n : ℝ) then g x else 0
  have hg_seq_sm : ∀ n, StronglyMeasurable (g_seq n) := fun n ↦
    StronglyMeasurable.ite (measurableSet_le hg_sm.norm.measurable measurable_const) hg_sm
      stronglyMeasurable_const
  have hg_seq_norm : ∀ n x, ‖g_seq n x‖ ≤ ‖g x‖ := fun n x ↦ by dsimp [g_seq]; split_ifs <;> simp
  have hg_seq_l1 : ∀ n, Integrable (g_seq n) μ_G := fun n ↦
    hg1.norm.mono' (hg_seq_sm n).aestronglyMeasurable (.of_forall fun x ↦ hg_seq_norm n x)
  have hg_seq_lp : ∀ n, MemLp (g_seq n) (ENNReal.ofReal p) μ_G := fun n ↦
    hgp.norm.mono' (hg_seq_sm n).aestronglyMeasurable (.of_forall fun x ↦ hg_seq_norm n x)
  have hg_seq_l2 : ∀ n, MemLp (g_seq n) 2 μ_G := fun n ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hg_seq_sm n).aestronglyMeasurable).mpr ?_
    refine (hg1.norm.const_mul (n : ℝ)).mono'
      ((hg_seq_sm n).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hbdd : ‖g_seq n x‖ ≤ (n : ℝ) := by dsimp [g_seq]; split_ifs with h <;> [exact h; simp]
    simpa [sq, Real.norm_of_nonneg (sq_nonneg _)] using
      mul_le_mul hbdd (hg_seq_norm n x) (norm_nonneg _) (Nat.cast_nonneg n)
  have hgn_bound : ∀ n, eLpNorm (fourierTransform μ_G (g_seq n)) (ENNReal.ofReal q) μ_hat ≤
      eLpNorm g (ENNReal.ofReal p) μ_G := fun n ↦ by
    let gnM : Multiplicative G → ℂ := fun x ↦ g_seq n x.toAdd
    have hgn1' : Integrable gnM μ' := hg_seq_l1 n
    have hgn2' : MemLp gnM 2 μ' := hg_seq_l2 n
    have hrt := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm T
      (M₀ := 1) (M₁ := 1) hT_L1Linf hT_L2 (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      hq2E (hgn2'.toLp gnM) ((hg_seq_lp n).ae_eq hgn2'.coeFn_toLp.symm)
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at hrt
    have hinv_norm : eLpNorm (fourierTransform μ_G (g_seq n)) (ENNReal.ofReal q) μ_hat =
        eLpNorm (MeasureTheory.fourierTransform μ' gnM) (ENNReal.ofReal q) μ_hat := by
      rw [show fourierTransform μ_G (g_seq n) = (MeasureTheory.fourierTransform μ' gnM) ∘
        Inv.inv from funext fun γ ↦ fourierTransform_eq_measureTheory_inv μ_G (g_seq n) γ]
      exact eLpNorm_comp_measurePreserving
        (MeasureTheory.continuous_fourierTransform hgn1').aestronglyMeasurable
        (Measure.measurePreserving_inv μ_hat)
    rw [hinv_norm, ← eLpNorm_congr_ae (Integrable.coeFn_plancherelEquiv_toLp (μ := μ') hgn1' hgn2')]
    refine hrt.trans ?_
    rw [eLpNorm_congr_ae hgn2'.coeFn_toLp]
    exact eLpNorm_mono (hg_seq_sm n).aestronglyMeasurable fun x ↦ hg_seq_norm n x
  have hgn_tendsto : ∀ γ : PontryaginDual (Multiplicative G),
      Tendsto (fun n ↦ fourierTransform μ_G (g_seq n) γ) atTop
        (𝓝 (fourierTransform μ_G g γ)) := fun γ ↦ by
    simp_rw [fourierTransform_def]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ ((hg_seq_sm n).mul
        (continuous_charPairing_left γ).star.stronglyMeasurable).aestronglyMeasurable)
      hg1.norm (fun n ↦ .of_forall fun x ↦ by simpa [norm_charPairing] using hg_seq_norm n x)
      (.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g x‖
    have hev : ∀ᶠ n : ℕ in atTop, g_seq n x = g x := eventually_atTop.mpr ⟨N, fun m hm ↦ by
      dsimp [g_seq]; split_ifs with h
      · rfl
      · exact absurd (hN.trans (Nat.cast_le.mpr hm)) h⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn])
  have hq0 : (0 : ℝ) < q := by linarith
  have hft_eq_g : fourierTransform μ_G f = fourierTransform μ_G g :=
    funext fun γ ↦ fourierTransform_congr_ae hfg γ
  have hft_ae : AEStronglyMeasurable (fourierTransform μ_G f) μ_hat :=
    hft_eq_g ▸ (Papers.arxiv_2103_14993.continuous_fourierTransform hg1).aestronglyMeasurable
  have hlint_le : ∫⁻ γ, ‖fourierTransform μ_G f γ‖ₑ ^ q ∂μ_hat ≤
      eLpNorm f (ENNReal.ofReal p) μ_G ^ q := by
    rw [hft_eq_g, eLpNorm_congr_ae hfg]
    calc
      ∫⁻ γ, ‖fourierTransform μ_G g γ‖ₑ ^ q ∂μ_hat
          ≤ ∫⁻ γ, liminf (fun n ↦ ‖fourierTransform μ_G (g_seq n) γ‖ₑ ^ q) atTop ∂μ_hat :=
            lintegral_mono fun γ ↦ ((ENNReal.continuous_rpow_const
              (y := q)).continuousAt.tendsto.comp (hgn_tendsto γ).eNorm).liminf_eq.symm.le
      _ ≤ liminf (fun n ↦ ∫⁻ γ, ‖fourierTransform μ_G (g_seq n) γ‖ₑ ^ q ∂μ_hat) atTop :=
            lintegral_liminf_le fun n ↦ ((Papers.arxiv_2103_14993.continuous_fourierTransform
              (hg_seq_l1 n)).measurable.eNorm).pow_const q
      _ ≤ eLpNorm g (ENNReal.ofReal p) μ_G ^ q := by
            refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n ↦ ?_))
            rw [← eLpNorm_ofReal_rpow_eq_lintegral hq
              (Papers.arxiv_2103_14993.continuous_fourierTransform
                (hg_seq_l1 n)).aestronglyMeasurable]
            exact ENNReal.rpow_le_rpow (hgn_bound n) hq0.le
  have heq := eLpNorm_ofReal_rpow_eq_lintegral hq hft_ae
  refine ⟨memLp_iff.2 ?_, by rw [heq, ENNReal.ofReal_one, one_mul]; exact hlint_le⟩
  rw [← ENNReal.rpow_lt_top_iff_of_pos hq0, heq]
  exact hlint_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le hfp.eLpNorm_lt_top.ne)

end HausdorffYoungExample

/-! ### Frame measures from restricted Haar measures and dual densities -/

section RestrictedHaarExample

/-- A bounded positive a.e.-measurable density `φ` (`A ≤ φ ≤ B` a.e. with respect to `μ_hat`)
defines a frame measure `φ dμ_hat` for the restricted Haar measure `μ_G.restrict E` on a positive
finite Haar-measure set `E`. Unlike the `L¹(μ_hat)` version, this holds on non-compact dual groups
such as `ℝ^d` and `𝕋^d` as well as discrete groups. -/
theorem isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure]
    {E : Set G} (hE_meas : MeasurableSet E) (hE_pos : 0 < μ_G E) (hE_lt : μ_G E < ⊤)
    {φ : PontryaginDual (Multiplicative G) → ℝ}
    (hφ_meas : AEMeasurable φ (@MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ (μ_G : Measure (Multiplicative G))
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)))
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hφ_bounds : ∀ᵐ γ ∂(@MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ (μ_G : Measure (Multiplicative G))
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)),
      A ≤ φ γ ∧ φ γ ≤ B) :
    let μ' : Measure (Multiplicative G) := μ_G
    let μ_hat := @MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ μ'
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)
    μ_G.restrict E ≠ 0 ∧ IsFrameMeasureWith A B (μ_G.restrict E)
      (μ_hat.withDensity (fun γ ↦ ENNReal.ofReal (φ γ))) := by
  intro μ' μ_hat
  let μ : Measure G := μ_G.restrict E
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hE_pos.ne' (by
    have hu : μ Set.univ = 0 := by rw [h0]; rfl
    simpa [μ, Measure.restrict_apply_univ] using hu)
  refine ⟨hμ_ne, ?_⟩
  let ν : Measure (PontryaginDual (Multiplicative G)) :=
    μ_hat.withDensity (fun γ ↦ ENNReal.ofReal (φ γ))
  have _ : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hE_lt⟩
  have _ : T2Space (Multiplicative G) := t2Space_multiplicative G
  have _ : μ'.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μ_G
  have _ : μ'.Regular := regular_multiplicative G μ_G
  have _ : μ_hat.IsHaarMeasure := MeasureTheory.plancherelMeasure_isHaarMeasure μ'
  have _ : μ_hat.Regular := MeasureTheory.plancherelMeasure_regular μ'
  have hft_eq : ∀ f : G → ℂ, fourierTransform μ f = fourierTransform μ_G (E.indicator f) :=
    fun f ↦ funext fun γ ↦ by
      rw [fourierTransform_def, fourierTransform_def, ← integral_indicator hE_meas]
      exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])
  have haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal 2) μ →
      AEStronglyMeasurable (fourierTransform μ f) ν := fun f hf ↦ by
    have hg1 : Integrable (E.indicator f) μ_G :=
      (integrable_indicator_iff hE_meas).2 (integrable_of_memLp_of_one_lt one_lt_two hf)
    exact hft_eq f ▸
      (Papers.arxiv_2103_14993.continuous_fourierTransform hg1).aestronglyMeasurable
  rw [isFrameMeasureWith_iff, isPQFrameMeasureWith_iff_lintegral one_lt_two one_lt_two hA hAB haesm]
  intro f hf
  have h2E : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hg1 : Integrable (E.indicator f) μ_G :=
    (integrable_indicator_iff hE_meas).2 (integrable_of_memLp_of_one_lt one_lt_two hf)
  have heLp_ind : eLpNorm (E.indicator f) 2 μ_G = eLpNorm f 2 μ := by
    simpa [μ] using eLpNorm_indicator_eq_eLpNorm_restrict (f := f) hE_meas.nullMeasurableSet
  have hg2 : MemLp (E.indicator f) 2 μ_G :=
    memLp_iff.2 (by rw [heLp_ind, ← h2E]; exact hf.eLpNorm_lt_top)
  let gM : Multiplicative G → ℂ := fun x ↦ E.indicator f x.toAdd
  have hgM1 : Integrable gM μ' := hg1
  have hgM2 : MemLp gM 2 μ' := hg2
  have hnorm_eq : eLpNorm (MeasureTheory.fourierTransform μ' gM) 2 μ_hat = eLpNorm gM 2 μ' := by
    rw [← eLpNorm_congr_ae (Integrable.coeFn_plancherelEquiv_toLp (μ := μ') hgM1 hgM2),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
      (Lp.plancherelEquiv (G := Multiplicative G) μ').norm_map, Lp.norm_toLp gM hgM2,
      ENNReal.ofReal_toReal hgM2.eLpNorm_ne_top]
  have hinv_norm : eLpNorm (fourierTransform μ_G (E.indicator f)) 2 μ_hat =
      eLpNorm (MeasureTheory.fourierTransform μ' gM) 2 μ_hat := by
    rw [show fourierTransform μ_G (E.indicator f) = (MeasureTheory.fourierTransform μ' gM) ∘ Inv.inv
      from funext fun γ ↦ fourierTransform_eq_measureTheory_inv μ_G (E.indicator f) γ]
    exact eLpNorm_comp_measurePreserving
      (MeasureTheory.continuous_fourierTransform hgM1).aestronglyMeasurable
      (Measure.measurePreserving_inv μ_hat)
  have hplanch_eq : eLpNorm (fourierTransform μ f) 2 μ_hat = eLpNorm f 2 μ := by
    rw [hft_eq f, hinv_norm, hnorm_eq]; exact heLp_ind
  have hft_aesm : AEStronglyMeasurable (fourierTransform μ f) μ_hat :=
    hft_eq f ▸ (Papers.arxiv_2103_14993.continuous_fourierTransform hg1).aestronglyMeasurable
  have hplanch_lint : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂μ_hat =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 2) := by
    rw [div_self two_ne_zero, ENNReal.rpow_one,
      ← eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hft_aesm,
      ← eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hf.aestronglyMeasurable, h2E, hplanch_eq]
  have hft_ae : AEMeasurable (fun γ ↦ ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ)) μ_hat :=
    (hft_eq f ▸ (Papers.arxiv_2103_14993.continuous_fourierTransform
      hg1).measurable.eNorm.pow_const 2).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hφ_meas.ennreal_ofReal hft_ae, ← hplanch_lint]
  constructor <;>
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hφ_bounds.mono fun γ hγ ↦
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (by first | exact hγ.1 | exact hγ.2)) _)

/-- A bounded positive density `φ ∈ L¹(μ_hat)` (`A ≤ φ ≤ B` a.e.) defines a frame measure
`φ dμ_hat` for the restricted Haar measure `μ_G.restrict E` on a positive finite Haar-measure
set `E`. -/
theorem isFrameMeasureWith_restrict_haar_withDensity {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (μ_G : Measure G) [μ_G.IsAddHaarMeasure]
    {E : Set G} (hE_meas : MeasurableSet E) (hE_pos : 0 < μ_G E) (hE_lt : μ_G E < ⊤)
    {φ : PontryaginDual (Multiplicative G) → ℝ}
    (hφ_int : Integrable φ (@MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ (μ_G : Measure (Multiplicative G))
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)))
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hφ_bounds : ∀ᵐ γ ∂(@MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ (μ_G : Measure (Multiplicative G))
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)),
      A ≤ φ γ ∧ φ γ ≤ B) :
    let μ' : Measure (Multiplicative G) := μ_G
    let μ_hat := @MeasureTheory.plancherelMeasure (Multiplicative G) _ _ _ _
      (t2Space_multiplicative G) _ _ _ _ μ'
      (TauCeti.instIsHaarMeasureMultiplicative μ_G) (regular_multiplicative G μ_G)
    μ_G.restrict E ≠ 0 ∧ IsFrameMeasureWith A B (μ_G.restrict E)
      (μ_hat.withDensity (fun γ ↦ ENNReal.ofReal (φ γ))) :=
  isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable μ_G hE_meas hE_pos hE_lt
    hφ_int.aemeasurable hA hAB hφ_bounds

end RestrictedHaarExample

/-! ### Bessel weight scaling: counterexample, sharp repair, and non-emptiness -/

section BesselScalingAndExistence

/-- Counterexample refuting the unexponentiated `B / μ(G)` bound for `(p, q)`-Bessel measures:
on `G = Unit` with `p = 2, q = 4, B = 1, μ = 4 • δ_()`, `Ω = {1}`, and `c _ = 1 / 4`, we have
`∑ c_ω ≤ B / μ(G)`, yet `ν = (1 / 4) • δ_1` is not `(2, 4)`-Bessel for `μ` with bound `1`. -/
theorem rem2_10_counterexample :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative Unit)) := borel _
    let μ : Measure Unit := (4 : ℝ≥0∞) • Measure.dirac ()
    let Ω : Set (PontryaginDual (Multiplicative Unit)) := {1}
    let c : Ω → ℝ := fun _ ↦ 1 / 4
    let ν : Measure (PontryaginDual (Multiplicative Unit)) :=
      Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)
    IsFiniteMeasure μ ∧ Ω.Countable ∧ (∀ ω, 0 < c ω) ∧ Summable c ∧
      (∑' ω : Ω, c ω) ≤ 1 / (μ Set.univ).toReal ∧ ¬ IsPQBesselMeasureWith 2 4 1 μ ν := by
  intro mDual μ Ω c ν
  have _ : BorelSpace (PontryaginDual (Multiplicative Unit)) := ⟨rfl⟩
  have hΩ : Ω.Countable := Set.to_countable Ω
  have _ : Unique Ω := ⟨⟨⟨1, rfl⟩⟩, fun ω ↦ Subtype.ext ω.2⟩
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine ⟨inferInstance, hΩ, fun _ ↦ by norm_num [c], Summable.of_finite, by simp [c, μ],
    fun hB ↦ ?_⟩
  rw [isPQBesselMeasureWith_iff] at hB
  let f : Unit → ℂ := fun _ ↦ 1
  have hbound := (hB.2.2.2 f (memLp_const 1)).2
  have hlhs : eLpNorm (fourierTransform μ f) (ENNReal.ofReal 4) ν ^ (4 : ℝ) = 64 := by
    have haesm := aestronglyMeasurable_sum_dirac hΩ (fun ω ↦ ENNReal.ofReal (c ω))
      (fourierTransform μ f)
    rw [eLpNorm_ofReal_rpow_eq_lintegral (by norm_num) haesm, lintegral_sum_measure,
      tsum_eq_single (⟨1, rfl⟩ : Ω) fun ω h ↦ (h (Subsingleton.elim _ _)).elim,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hft1 : fourierTransform μ f 1 = 4 := by rw [fourierTransform_def]; simp [μ, f]
    have h4n : ‖(4 : ℂ)‖ₑ = ENNReal.ofReal 4 := by
      rw [← eNorm_norm, show ‖(4 : ℂ)‖ = 4 by norm_num, Real.eNorm_eq_ofReal (by norm_num)]
    have h4 : ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal 4 ^ (4 : ℝ) = 64 := by
      rw [show ENNReal.ofReal (4 : ℝ) ^ (4 : ℝ) = ENNReal.ofReal ((4 : ℝ) ^ (4 : ℝ)) from
          ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        show (1 / 4 : ℝ) * (4 : ℝ) ^ (4 : ℝ) = 64 by norm_num]
      simp
    rw [hft1, h4n]; dsimp only [c]; exact h4
  have hrhs : ENNReal.ofReal 1 * eLpNorm f (ENNReal.ofReal 2) μ ^ (4 : ℝ) = 16 := by
    have hp2 : eLpNorm f (ENNReal.ofReal 2) μ ^ (2 : ℝ) = 4 := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral one_lt_two continuous_const.aestronglyMeasurable]
      simp [μ]
    rw [ENNReal.ofReal_one, one_mul, show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.rpow_mul, hp2]
    norm_num
  rw [hlhs, hrhs] at hbound
  norm_num at hbound

/-- Zero-measure base case for `(p, q)`-Bessel measures: any dual measure is `(p, q)`-Bessel for
the zero measure with arbitrary bound `B > 0`. -/
theorem rem2_10_repair_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hB : 0 < B) (ν : Measure (PontryaginDual (Multiplicative G))) :
    IsPQBesselMeasureWith p q B (0 : Measure G) ν := by
  rw [isPQBesselMeasureWith_iff]
  refine ⟨hp, hq, hB, fun f _ ↦ ?_⟩
  have hft : fourierTransform (0 : Measure G) f = 0 :=
    funext fun _ ↦ by simp
  rw [hft]
  exact ⟨MemLp.zero, by simp [eLpNorm_zero, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < q)]⟩

/-- Repaired Bessel weight criterion for nonzero finite measures `μ ≠ 0`: if `p.HolderConjugate p'`
and `∑' ω : Ω, c ω ≤ B / (μ Set.univ).toReal ^ (q / p')`, then `∑ c_ω δ_ω` is `(p, q)`-Bessel for
`μ` with bound `B`. -/
theorem rem2_10_repair {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p p' q B : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hB : 0 < B) (hp' : p.HolderConjugate p')
    {μ : Measure G} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {Ω : Set (PontryaginDual (Multiplicative G))} (hΩ : Ω.Countable)
    {c : Ω → ℝ} (hc_pos : ∀ ω, 0 < c ω) (hc_sum : Summable c)
    (h_le : ∑' ω : Ω, c ω ≤ B / (μ Set.univ).toReal ^ (q / p')) :
    IsPQBesselMeasureWith p q B μ
      (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)) := by
  have haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (fourierTransform μ f)
        (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)) := fun f _ ↦
    aestronglyMeasurable_sum_dirac hΩ (fun ω ↦ ENNReal.ofReal (c ω)) _
  refine isPQBesselMeasureWith_of_lintegral hp hq hB haesm fun f hf ↦ ?_
  have hq0 : (0 : ℝ) < q := by linarith
  have hpt : ∀ γ : PontryaginDual (Multiplicative G),
      ‖fourierTransform μ f γ‖ₑ ^ q ≤
        (μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := fun γ ↦ by
    have h1 : ‖fourierTransform μ f γ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
      rw [fourierTransform_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x ↦ ?_)
      rw [eNorm_mul, enorm_star_charPairing, mul_one]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp'
      hf.aestronglyMeasurable.eNorm aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hholder
    calc
      ‖fourierTransform μ f γ‖ₑ ^ q
          ≤ ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 / p')) ^ q :=
            ENNReal.rpow_le_rpow (h1.trans hholder) hq0.le
      _ = (μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_eq_div, one_div_mul_eq_div, mul_comm]
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ Set.univ)
  have hpow_pos : 0 < (μ Set.univ).toReal ^ (q / p') := Real.rpow_pos_of_pos hμ_pos _
  have hsum_le_B : ENNReal.ofReal (∑' ω : Ω, c ω) * (μ Set.univ) ^ (q / p') ≤ ENNReal.ofReal B := by
    rw [show (μ Set.univ) ^ (q / p') = ENNReal.ofReal ((μ Set.univ).toReal ^ (q / p')) by
        rw [← ENNReal.ofReal_rpow_of_pos hμ_pos, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)],
      ← ENNReal.ofReal_mul (tsum_nonneg fun ω ↦ (hc_pos ω).le)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right h_le hpow_pos.le).trans_eq (div_mul_cancel₀ B hpow_pos.ne'))
  rw [lintegral_sum_measure]
  calc
    ∑' ω : Ω, ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂(ENNReal.ofReal (c ω) • Measure.dirac ω.1)
        = ∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q :=
          tsum_congr fun ω ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    _ ≤ ∑' ω : Ω, ENNReal.ofReal (c ω) *
          ((μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p)) :=
          tsum_le_tsum fun ω ↦ mul_le_mul_right (hpt ω.1) _
    _ = (ENNReal.ofReal (∑' ω : Ω, c ω) * (μ Set.univ) ^ (q / p')) *
          (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
          rw [ENNReal.tsum_mul_right,
            ENNReal.ofReal_tsum_of_nonneg (fun ω ↦ (hc_pos ω).le) hc_sum, mul_assoc]
    _ ≤ ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := mul_le_mul_left hsum_le_B _

/-- Every finite Borel measure on an LCA group admits at least one `(p, q)`-Bessel measure for
any `1 < p, q < ∞`. -/
theorem exists_pqBesselMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (μ : Measure G) [IsFiniteMeasure μ] :
    ∃ ν : Measure (PontryaginDual (Multiplicative G)), IsPQBesselMeasure p q μ ν := by
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨0, isPQBesselMeasure_iff.mpr ⟨1, rem2_10_repair_zero hp hq one_pos 0⟩⟩
  · let p' : ℝ := Real.conjExponent p
    let Ω : Set (PontryaginDual (Multiplicative G)) := {1}
    let c : Ω → ℝ := fun _ ↦ 1 / (μ Set.univ).toReal ^ (q / p')
    have hμ_pos : 0 < (μ Set.univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ Set.univ)
    have _ : Unique Ω := ⟨⟨⟨1, rfl⟩⟩, fun ω ↦ Subtype.ext ω.2⟩
    exact ⟨_, isPQBesselMeasure_iff.mpr ⟨1, rem2_10_repair (c := c) hp hq one_pos
      (Real.HolderConjugate.conjExponent hp) hμ (Set.to_countable Ω)
      (fun _ ↦ div_pos one_pos (Real.rpow_pos_of_pos hμ_pos _)) Summable.of_finite
      (by rw [tsum_eq_single ⟨1, rfl⟩ fun ω h ↦ (h (Subsingleton.elim _ _)).elim])⟩⟩

end BesselScalingAndExistence

/-! ### Frame-spectral sets and purely atomic frame measures -/

section FrameSpectralAndAtomicConverse

/-- Forward implication: if `Ω ⊆ Ĝ` is a `q`-frame for `L^p(μ)` with bounds `A, B`, then the
counting measure `∑_{ω ∈ Ω} δ_ω` is a `(p, q)`-frame measure for `μ` with bounds `A, B`. -/
theorem rem2_12_forward {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSingletonClass (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} {Ω : Set (PontryaginDual (Multiplicative G))}
    (h : IsQFrameForLpWith p q A B μ Ω) :
    IsPQFrameMeasureWith p q A B μ (Measure.sum (fun ω : Ω ↦ Measure.dirac ω.1)) := by
  rw [isQFrameForLpWith_iff] at h
  rcases h with ⟨hp, hq, hA, hAB, hΩ, hframe⟩
  have haesm : ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (fourierTransform μ f)
        (Measure.sum (fun ω : Ω ↦ Measure.dirac ω.1)) := fun f _ ↦ by
    simpa only [one_smul] using aestronglyMeasurable_sum_dirac hΩ (fun _ ↦ 1) (fourierTransform μ f)
  rw [isPQFrameMeasureWith_iff_lintegral hp hq hA hAB haesm]
  intro f hf
  have hlint : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂
      (Measure.sum (fun ω : Ω ↦ Measure.dirac ω.1)) =
      ∑' ω : Ω, ‖fourierTransform μ f ω.1‖ₑ ^ q := by
    rw [lintegral_sum_measure]; exact tsum_congr fun ω ↦ lintegral_dirac _ _
  have hp0 : (0 : ℝ) < p := by linarith
  have hfp : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) = eLpNorm f (ENNReal.ofReal p) μ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp0)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hlint, hfp]
  exact hframe f hf

/-- Counterexample on `G = ℝ` refuting the unscaled frequency-rescaling converse: the purely atomic
measure `ν = δ_{e₁} + 4 δ_{e_{1/2}}` is a `(2, 2)`-frame measure for `μ = δ₀ + δ_{2π}`, whereas
`Λ = {c_ω^(1/2) ω} = {e₁}` fails to be a `2`-frame for `L²(μ)` for all bounds `0 < A ≤ B`. -/
theorem rem2_12_counterexample :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    let μ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (2 * Real.pi)
    let ω₁ : PontryaginDual (Multiplicative ℝ) := PontryaginDual.realExpChar 1
    let ω₂ : PontryaginDual (Multiplicative ℝ) := PontryaginDual.realExpChar (1 / 2)
    let Ω : Set (PontryaginDual (Multiplicative ℝ)) := {ω₁, ω₂}
    let c : Ω → ℝ := fun ω ↦ @ite _ (ω.1 = ω₁) (Classical.propDecidable _) 1 4
    let ν : Measure (PontryaginDual (Multiplicative ℝ)) :=
      Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)
    let Λ : Set (PontryaginDual (Multiplicative ℝ)) :=
      {PontryaginDual.realExpChar ((1 : ℝ) ^ (1 / 2 : ℝ) * 1),
       PontryaginDual.realExpChar ((4 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2))}
    IsFiniteMeasure μ ∧ Ω.Countable ∧ (∀ ω, 0 < c ω) ∧
      (∃ A B : ℝ, IsPQFrameMeasureWith 2 2 A B μ ν) ∧
      ∀ A B : ℝ, 0 < A → A ≤ B → ¬ IsQFrameForLpWith 2 2 A B μ Λ := by
  intro mDual μ ω₁ ω₂ Ω c ν Λ
  classical
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  have hΩ : Ω.Countable := Set.to_countable Ω
  have hω_ne : ω₁ ≠ ω₂ := by
    intro heq
    have h := congrArg (fun χ : PontryaginDual (Multiplicative ℝ) ↦
      (χ (Multiplicative.ofAdd Real.pi) : ℂ)) heq
    simp only [ω₁, ω₂, PontryaginDual.realExpChar_apply, toAdd_ofAdd, one_mul,
      Circle.coe_exp, Complex.exp_pi_mul_I] at h
    rw [show (↑(1 / 2 * Real.pi) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I] at h
    have him := congrArg Complex.im h
    norm_num at him
  let e : Bool ≃ Ω :=
    { toFun := fun b ↦ if b then ⟨ω₁, by simp [Ω]⟩ else ⟨ω₂, by simp [Ω]⟩
      invFun := fun ω ↦ decide (ω.1 = ω₁)
      left_inv := fun b ↦ by cases b <;> simp [hω_ne.symm]
      right_inv := fun ω ↦ by
        rcases ω.2 with h | h
        · exact Subtype.ext (by simp [h])
        · rw [Set.mem_singleton_iff] at h; exact Subtype.ext (by simp [h, hω_ne.symm]) }
  have hchar1_0 : charPairing (0 : ℝ) ω₁ = 1 := charPairing_zero ω₁
  have hchar2_0 : charPairing (0 : ℝ) ω₂ = 1 := charPairing_zero ω₂
  have hchar1_2pi : charPairing (2 * Real.pi) ω₁ = 1 := by
    simp [ω₁, PontryaginDual.realExpChar_apply]
  have hchar2_2pi : charPairing (2 * Real.pi) ω₂ = -1 := by
    simp only [charPairing_def, ω₂, PontryaginDual.realExpChar_apply, toAdd_ofAdd, Circle.coe_exp]
    rw [show (↑((1 / 2 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hft_val : ∀ (g : ℝ → ℂ) (γ : PontryaginDual (Multiplicative ℝ)), fourierTransform μ g γ =
      g 0 * star (charPairing 0 γ) + g (2 * Real.pi) * star (charPairing (2 * Real.pi) γ) :=
    fun g γ ↦ by
      rw [fourierTransform_def, integral_add_measure (integrable_dirac eNorm_lt_top)
        (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  have hframe : IsPQFrameMeasureWith 2 2 2 8 μ ν := by
    have haesm : ∀ f : ℝ → ℂ, MemLp f (ENNReal.ofReal 2) μ →
        AEStronglyMeasurable (fourierTransform μ f) ν := fun f _ ↦
      aestronglyMeasurable_sum_dirac hΩ (fun ω ↦ ENNReal.ofReal (c ω)) _
    rw [isPQFrameMeasureWith_iff_lintegral one_lt_two one_lt_two (by norm_num) (by norm_num) haesm]
    intro f _
    have hft1 : fourierTransform μ f ω₁ = f 0 + f (2 * Real.pi) := by
      rw [hft_val, hchar1_0, hchar1_2pi]; simp
    have hft2 : fourierTransform μ f ω₂ = f 0 - f (2 * Real.pi) := by
      rw [hft_val, hchar2_0, hchar2_2pi]; simp [sub_eq_add_neg]
    have hlhs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 2) =
        ENNReal.ofReal (‖f 0‖ ^ 2 + ‖f (2 * Real.pi)‖ ^ 2) := by
      rw [div_self two_ne_zero, ENNReal.rpow_one, lintegral_add_measure, lintegral_dirac,
        lintegral_dirac, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    have hnu : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂ν =
        ENNReal.ofReal (‖f 0 + f (2 * Real.pi)‖ ^ 2 + 4 * ‖f 0 - f (2 * Real.pi)‖ ^ 2) := by
      rw [lintegral_sum_measure, ← Equiv.tsum_eq e, tsum_fintype, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hft1, hft2]
      have hc1 : c ⟨ω₁, by simp [Ω]⟩ = 1 := by simp [c]
      have hc2 : c ⟨ω₂, by simp [Ω]⟩ = 4 := by simp [c, hω_ne.symm]
      rw [hc1, hc2, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ENNReal.ofReal_mul (by norm_num)]
      simp [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    have hpar : ‖f 0 + f (2 * Real.pi)‖ ^ 2 + ‖f 0 - f (2 * Real.pi)‖ ^ 2 =
        2 * (‖f 0‖ ^ 2 + ‖f (2 * Real.pi)‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℂ (f 0) (f (2 * Real.pi))
      linarith [sq ‖f 0 + f (2 * Real.pi)‖, sq ‖f 0 - f (2 * Real.pi)‖,
        sq ‖f 0‖, sq ‖f (2 * Real.pi)‖]
    rw [hlhs, hnu, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    constructor <;> refine ENNReal.ofReal_le_ofReal ?_
    · nlinarith [sq_nonneg ‖f 0 - f (2 * Real.pi)‖]
    · nlinarith [sq_nonneg ‖f 0 + f (2 * Real.pi)‖]
  refine ⟨by dsimp [μ]; infer_instance, hΩ, fun ω ↦ by dsimp [c]; split_ifs <;> norm_num,
    ⟨2, 8, hframe⟩, fun A B hA _ hqframe ↦ ?_⟩
  rw [isQFrameForLpWith_iff] at hqframe
  let f : ℝ → ℂ := fun x ↦ if x = 0 then 1 else -1
  have hf : MemLp f (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound ?_ 1 (.of_forall fun x ↦ by dsimp [f]; split_ifs <;> simp)
    rw [aestronglyMeasurable_add_measure_iff]
    exact ⟨aestronglyMeasurable_dirac, aestronglyMeasurable_dirac⟩
  have hbad := (hqframe.2.2.2.2.2 f hf).1
  have hΛ_eq : Λ = {ω₁} := by
    have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) * 1 = 1 := by norm_num
    have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    dsimp [Λ]; rw [h1, h2]; simp [ω₁]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hft_f : fourierTransform μ f ω₁ = 0 := by
    rw [hft_val, hchar1_0, hchar1_2pi]; simp [f, h2pi_ne]
  have htsum_zero : (∑' ω : Λ, ‖fourierTransform μ f ω.1‖ₑ ^ (2 : ℝ)) = 0 := by
    have : Unique Λ := by rw [hΛ_eq]; exact ⟨⟨⟨ω₁, rfl⟩⟩, fun ω ↦ Subtype.ext ω.2⟩
    rw [tsum_eq_single ⟨ω₁, by simp [hΛ_eq]⟩ fun ω h ↦ (h (Subsingleton.elim _ _)).elim, hft_f]
    simp
  have heLp_pos : 0 < eLpNorm f (ENNReal.ofReal 2) μ ^ (2 : ℝ) := by
    rw [eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hf.aestronglyMeasurable, lintegral_add_measure,
      lintegral_dirac, lintegral_dirac]
    simp [f, h2pi_ne]
  rw [htsum_zero] at hbad
  exact not_le_of_gt (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hA).ne' heLp_pos.ne') hbad

/-- Repaired converse of Remark 2.12: if a purely atomic measure `ν = ∑_{ω ∈ Ω} c_ω δ_ω` on a
countable set `Ω` with positive weights `c_ω > 0` is a `(p, q)`-frame measure for `μ` with bounds
`A, B`, then `(Ω, c)` is a weighted `q`-frame for `L^p(μ)` with bounds `A, B`. -/
theorem rem2_12_converse_repaired {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSingletonClass (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} {Ω : Set (PontryaginDual (Multiplicative G))}
    (hΩ : Ω.Countable) {c : Ω → ℝ} (hc_pos : ∀ ω, 0 < c ω)
    (h : IsPQFrameMeasureWith p q A B μ
      (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1))) :
    IsWeightedQFrameForLpWith p q A B μ Ω c := by
  rw [isPQFrameMeasureWith_iff] at h
  rcases h with ⟨hp, hq, hA, hAB, hframe⟩
  rw [isWeightedQFrameForLpWith_iff]
  refine ⟨hp, hq, hA, hAB, hΩ, hc_pos, fun f hf ↦ ?_⟩
  rcases hframe f hf with ⟨hhat_mem, hlow, hupp⟩
  have hlint : eLpNorm (fourierTransform μ f) (ENNReal.ofReal q)
        (Measure.sum (fun ω : Ω ↦ ENNReal.ofReal (c ω) • Measure.dirac ω.1)) ^ q =
      ∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q := by
    rw [eLpNorm_ofReal_rpow_eq_lintegral hq hhat_mem.aestronglyMeasurable, lintegral_sum_measure]
    exact tsum_congr fun ω ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hlint] at hlow hupp
  exact ⟨hlow, hupp⟩

end FrameSpectralAndAtomicConverse

end Papers.arxiv_2103_14993
