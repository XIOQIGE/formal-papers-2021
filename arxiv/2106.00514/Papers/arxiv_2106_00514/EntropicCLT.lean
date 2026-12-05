module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Entropy and the discrete central limit theorem", arXiv:2106.00514,
   https://arxiv.org/abs/2106.00514, DOI: https://doi.org/10.1016/j.spa.2023.104294. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.LatticeDither
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2106_00514.BernoulliPart
public import Papers.arxiv_2106_00514.BinomialSmoothing
public import Papers.arxiv_2106_00514.QuantizedGaussian

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Entropy Convergence and the Discrete Entropic Central Limit Theorem

Main synthesis of Gavalakis and Kontoyiannis, *"Entropy and the discrete central limit theorem"*
(`arXiv:2106.00514`), establishing the binomial relative-entropy corollary, the general lattice
entropy convergence theorem, the discrete entropic central limit theorem, Pinsker total-variation
convergence corollaries, and concrete intended-domain instantiations.

## Main declarations

- Binomial relative-entropy corollary (Section 3, lines 1768–1777):
  `discreteGaussianKLDiv_symmBinomial_le`, `discreteGaussianKLDiv_symmBinomial_rv_le`.
- Main Theorem 1 — Entropy convergence (``, Section 1 & Section 4):
  `entropy_convergence`.
- Main Theorem 2 — Discrete entropic CLT (``, Section 1):
  `discrete_entropic_clt`, `discrete_entropic_clt_ennreal`,
  `discrete_entropic_clt_of_isRealLatticeLaw`.
- Pinsker total-variation convergence corollaries (Section 1, lines 1270–1286):
  `tendsto_probTvDist_quantizedGaussian`, `tendsto_probTvDist_dithered_gaussianReal`.
- Intended-domain non-vacuity instantiations:
  `entropy_convergence_symmBernoulli`, `discrete_entropic_clt_unifZeroTwoFive`.

## Source correspondence

In `main.tex` (`arXiv:2106.00514`):
- Section 3 (``, lines 1768–1777):
  `discreteGaussianKLDiv_symmBinomial_le`, `discreteGaussianKLDiv_symmBinomial_rv_le`.
- Section 1 & Section 4 (``, ``, lines 1188–1199,
  2224–2337): `entropy_convergence`.
- Section 1 (``, ``, lines 1258–1268):
  `discrete_entropic_clt`, `discrete_entropic_clt_ennreal`,
  `discrete_entropic_clt_of_isRealLatticeLaw`.
- Section 1 (Pinsker TV discussion, lines 1270–1286): `tendsto_probTvDist_quantizedGaussian`
  (faithful to lines 1283–1286) and `tendsto_probTvDist_dithered_gaussianReal` (repaired form of
  lines 1277–1282, replacing the singular discrete-vs-continuous TV distance with the dithered sum).

## Formalization Notes

See `README.md#formalization-notes` for full details and compiling counterexamples regarding
the total-variation singularity remark on lines 1277–1282 (`QuantizedGaussian.lean`) and the
single-step positivity claim `q > 0` on lines 2123–2128 (`BernoulliPart.lean`). All main theorems
(`thm:entropycD`, `thm:relentropycD`, `discreteDH`, `entropyupperboundbyuni`, `discretecontinuousD`,
`demoivreentropy`, `bernsmooth`, `Sndecomp`) hold as stated.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2106_00514

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩

private lemma memLp_id_dirac_zero : MemLp (id : ℝ → ℝ) 2 (Measure.dirac 0) :=
  (memLp_const (0 : ℝ)).ae_eq (by rw [ae_dirac_eq]; rfl)

private lemma memLp_finset_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    ∀ n : ℕ, MemLp (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) 2 P
  | 0 => by simp
  | n + 1 => by
      simp_rw [Finset.sum_range_succ]
      exact (memLp_finset_sum_range hX n).add (hX n)

private lemma memLp_finset_sum_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    MemLp (fun ω ↦ ∑ i : ι, X i ω) 2 P := by
  classical
  have hS : ∀ s : Finset ι, MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hX a).add ih
  exact hS Finset.univ

private lemma integral_finset_sum_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    ∫ ω, (∑ i : ι, X i ω) ∂P = ∑ i : ι, ∫ ω, X i ω ∂P := by
  classical
  have hS : ∀ s : Finset ι, (Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P) ∧
      ∫ ω, (∑ i ∈ s, X i ω) ∂P = ∑ i ∈ s, ∫ ω, X i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hX a).add ih.1, by rw [integral_add (hX a) ih.1, ih.2]⟩
  exact (hS Finset.univ).2

private lemma integrable_finset_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    ∀ n : ℕ, Integrable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P
  | 0 => by simp
  | n + 1 => by
      simp_rw [Finset.sum_range_succ]
      exact (integrable_finset_sum_range hX n).add (hX n)

private lemma integral_finset_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) :
    ∀ n : ℕ, ∫ ω, (∑ i ∈ Finset.range n, X i ω) ∂P = ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P
  | 0 => by simp
  | n + 1 => by
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (integrable_finset_sum_range hX n) (hX n),
        integral_finset_sum_range hX n]

/-! ### Section 1: Binomial relative-entropy corollary -/

section BinomialRelativeEntropy

/-- Finite-`n` relative-entropy bound for the standardized symmetric binomial sum
`S_n / √n` (`n ≥ 2`): `D(S_n / √n) ≤ 8 / √n` (Section 3, lines 1768–1777). -/
theorem discreteGaussianKLDiv_symmBinomial_le {n : ℕ} (hn : 2 ≤ n) :
    (discreteGaussianKLDiv
      ((symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x))).toReal ≤ 8 / Real.sqrt n := by
  have hn1 : 1 ≤ n := by omega
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 hsqrt_pos
  set μn : Measure ℝ := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x)
  have _ : IsProbabilityMeasure μn := isProb_map (by fun_prop)
  have hμn_max : HasMaximalLatticeSpan μn (Real.sqrt n)⁻¹ := by
    have haff := (hasMaximalLatticeSpan_map_affine_iff (μ := symmBinomialMeasure n) (h := 1)
      hinv_pos.ne' 0).2 (hasMaximalLatticeSpan_symmBinomialMeasure hn1)
    simpa [μn, abs_of_pos hinv_pos] using haff
  have hμn_2 : MemLp id 2 μn := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (memLp_id_two_symmBinomialMeasure n).const_mul (Real.sqrt n)⁻¹
  have hμn_var : Var[id; μn] = 4⁻¹ := by
    rw [variance_id_map (by fun_prop),
      show (fun x : ℝ ↦ (Real.sqrt n)⁻¹ * x) = fun x : ℝ ↦ (Real.sqrt n)⁻¹ * id x from rfl,
      variance_const_mul, variance_id_symmBinomialMeasure, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  have hμn_ent : shannonEntropy μn = shannonEntropy (symmBinomialMeasure n) := by
    simpa [μn] using shannonEntropy_map_affine (symmBinomialMeasure n) hinv_pos.ne' 0
  have hsol := abs_toReal_discreteGaussianKLDiv_sub_entropy_deficit_le hμn_max hμn_2
  rw [hμn_var, hμn_ent, Real.log_inv] at hsol
  have hsqrt4 : Real.sqrt (4⁻¹ : ℝ) = 2⁻¹ := by
    rw [show (4⁻¹ : ℝ) = (2⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at hsol
  have hbin := demoivreentropy hn
  have hlog_eq : 2 * Real.pi * Real.exp 1 * (4⁻¹ : ℝ) = 2⁻¹ * Real.pi * Real.exp 1 := by ring
  rw [hlog_eq] at hsol
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2_le_sqrt : (1 : ℝ) ≤ Real.sqrt n :=
    le_trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) hsqrt2
  have herr_le : ((Real.sqrt n)⁻¹ / (2⁻¹ : ℝ)) * (1 + (Real.sqrt n)⁻¹ / (2 * (2⁻¹ : ℝ))) ≤
      4 / Real.sqrt n := by
    have hsimp : ((Real.sqrt n)⁻¹ / (2⁻¹ : ℝ)) * (1 + (Real.sqrt n)⁻¹ / (2 * (2⁻¹ : ℝ))) =
        (2 + 2 * (Real.sqrt n)⁻¹) / Real.sqrt n := by
      field_simp [hsqrt_pos.ne']
    rw [hsimp]
    refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
    have : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2_le_sqrt
    linarith
  have h1 := (abs_sub_le_iff.1 hsol).1
  have h2 := (abs_sub_le_iff.1 hbin).2
  have hsub : (shannonEntropy (symmBinomialMeasure n)).toReal + -Real.log (Real.sqrt n) =
      (shannonEntropy (symmBinomialMeasure n)).toReal - Real.log (Real.sqrt n) := by ring
  have h44 : (4 : ℝ) / Real.sqrt n + 4 / Real.sqrt n = 8 / Real.sqrt n := by ring
  rw [hsub] at h1
  linarith

/-- Random-variable form of `discreteGaussianKLDiv_symmBinomial_le` for any `S ~ Bin(n, 1 / 2)`
(`n ≥ 2`). -/
theorem discreteGaussianKLDiv_symmBinomial_rv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {n : ℕ} (hn : 2 ≤ n) (hS : P.map S = symmBinomialMeasure n)
    (hSm : AEMeasurable S P) :
    (discreteGaussianKLDiv (P.map fun ω ↦ (Real.sqrt n)⁻¹ * S ω)).toReal ≤ 8 / Real.sqrt n := by
  have hmap : P.map (fun ω ↦ (Real.sqrt n)⁻¹ * S ω) =
      (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x) := by
    rw [← hS]
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hSm).symm
  rw [hmap]
  exact discreteGaussianKLDiv_symmBinomial_le hn

end BinomialRelativeEntropy

/-! ### Section 2: Convolution powers, conditional products, and entropy lower bound -/

section EntropyConvergenceProof

private noncomputable def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convPow μ n ∗ μ

private lemma isProbabilityMeasure_convPow (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, IsProbabilityMeasure (convPow μ n)
  | 0 => by rw [convPow]; infer_instance
  | n + 1 => by rw [convPow]; have _ := isProbabilityMeasure_convPow μ n; infer_instance

private lemma memLp_id_two_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∀ n : ℕ, MemLp id 2 (convPow μ n)
  | 0 => by rw [convPow]; exact memLp_id_dirac_zero
  | n + 1 => by
      have _ := isProbabilityMeasure_convPow μ n
      rw [convPow]; exact memLp_id_two_conv (memLp_id_two_convPow hμ n) hμ

private lemma convPow_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    ∀ n : ℕ, convPow μ (m + n) = convPow μ m ∗ convPow μ n
  | 0 => by have _ := isProbabilityMeasure_convPow μ m; simp [convPow, Measure.conv_dirac_zero]
  | n + 1 => by
      have _ := isProbabilityMeasure_convPow μ m
      have _ := isProbabilityMeasure_convPow μ n
      rw [← Nat.add_assoc, convPow, convPow_add μ m n, convPow, Measure.conv_assoc]

private lemma convPow_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    ∀ k : ℕ, convPow (convPow μ m) k = convPow μ (k * m)
  | 0 => by simp [convPow]
  | k + 1 => by rw [convPow, convPow_mul μ m k, Nat.add_mul, one_mul, convPow_add]

private lemma map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hindep : IndepFun U V P) :
    P.map (fun ω ↦ U ω + V ω) = (P.map U) ∗ (P.map V) := by
  rw [Measure.conv, ← (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hindep]
  exact (AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hU.prodMk hV)).symm

private lemma map_sum_range_eq_convPow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ n : ℕ, P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = convPow (P.map (X 0)) n
  | 0 => by simp [convPow, Measure.map_const]
  | n + 1 => by
      have hXaem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
      have hind_n : IndepFun (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (X n) P := by
        convert hindep.indepFun_finsetSum_of_notMem₀ hXaem Finset.notMem_range_self using 1
        ext ω; simp
      simp_rw [Finset.sum_range_succ]
      rw [map_add_eq_conv_of_indepFun (Finset.aemeasurable_fun_sum _ fun i _ ↦ hXaem i)
        (hXaem n) hind_n, map_sum_range_eq_convPow hindep hident n, (hident n).map_eq, convPow]

private lemma map_sum_finset_pi_eq_convPow {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ρ : Fin k → Measure α} [∀ i, IsProbabilityMeasure (ρ i)] {f : α → ℝ} (hf : Measurable f)
    {η : Measure ℝ} {I : Finset (Fin k)}
    (hI : ∀ i ∈ I, (ρ i).map f = η) :
    (Measure.pi ρ).map (fun ω : Fin k → α ↦ ∑ i ∈ I, f (ω i)) = convPow η I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [convPow, Measure.map_const]
  | @insert j s hj ih =>
      have hind_all : iIndepFun (fun (i : Fin k) (ω : Fin k → α) ↦ f (ω i)) (Measure.pi ρ) :=
        iIndepFun_pi fun _ ↦ hf.aemeasurable
      have hmeas : ∀ i : Fin k, Measurable (fun ω : Fin k → α ↦ f (ω i)) :=
        fun i ↦ hf.comp (measurable_pi_apply i)
      have hind_js : IndepFun (fun ω ↦ ∑ i ∈ s, f (ω i)) (fun ω ↦ f (ω j)) (Measure.pi ρ) := by
        convert hind_all.indepFun_finsetSum_of_notMem hmeas hj using 1
        ext ω; simp
      have hsum_eq : (fun ω : Fin k → α ↦ ∑ i ∈ insert j s, f (ω i)) =
          fun ω ↦ (∑ i ∈ s, f (ω i)) + f (ω j) := by
        ext ω; rw [Finset.sum_insert hj, add_comm]
      have hmap_j : (Measure.pi ρ).map (fun ω : Fin k → α ↦ f (ω j)) = η := by
        rw [show (fun ω : Fin k → α ↦ f (ω j)) = f ∘ (fun ω : Fin k → α ↦ ω j) from rfl,
          ← Measure.map_map hf (measurable_pi_apply j), Measure.pi_map_eval]
        simp [measure_univ, hI j (Finset.mem_insert_self j s)]
      rw [hsum_eq, map_add_eq_conv_of_indepFun
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmeas i).aemeasurable)
          (hmeas j).aemeasurable hind_js,
        ih (fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)), hmap_j,
        Finset.card_insert_of_notMem hj, convPow]

private lemma cond_measure_pi_univ_pi {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Fin k → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (hpos : ∀ i, μ (s i) ≠ 0) :
    (Measure.pi (fun _ : Fin k ↦ μ))[| Set.univ.pi s] = Measure.pi (fun i : Fin k ↦ μ[| s i]) := by
  have _ : ∀ i, IsProbabilityMeasure (μ[| s i]) := fun i ↦ cond_isProbabilityMeasure (hpos i)
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  have hinter : Set.univ.pi s ∩ Set.univ.pi t = Set.univ.pi (fun i ↦ s i ∩ t i) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [cond_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun i _ _ _ _ ↦ Or.inl (hpos i)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply (hs i) μ (t i)).symm

private lemma memLp_cond_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hpos : μ s ≠ 0)
    {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp f 2 (μ[| s]) := by
  have hle : μ[| s] ≤ (μ s)⁻¹ • μ := fun t ↦ by
    rw [cond_apply hs, smul_apply, smul_eq_mul]
    exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
  exact (hf.smul_measure (ENNReal.inv_ne_top.2 hpos)).mono_measure hle

private lemma hasLatticeSpan_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
    (hμ : HasLatticeSpan μ h) : ∀ n : ℕ, HasLatticeSpan (convPow μ n) h
  | 0 => ⟨hμ.pos, 0, by rw [convPow, ae_dirac_eq]; exact ⟨0, by simp⟩⟩
  | n + 1 => by
      have _ := isProbabilityMeasure_convPow μ n
      rw [convPow]; exact (hasLatticeSpan_convPow hμ n).conv hμ

private lemma hasLatticeSpan_map_sum_pi {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ρ : Fin k → Measure α} [∀ i, IsProbabilityMeasure (ρ i)] {f : α → ℝ} (hf : Measurable f)
    (hlat : ∀ i : Fin k, HasLatticeSpan ((ρ i).map f) 1) (S : Finset (Fin k)) :
    HasLatticeSpan ((Measure.pi ρ).map (fun ω : Fin k → α ↦ ∑ i ∈ S, f (ω i))) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
      exact ⟨zero_lt_one, 0, by rw [ae_dirac_eq]; exact ⟨0, by simp⟩⟩
  | @insert j s hj ih =>
      have hind_all : iIndepFun (fun (i : Fin k) (ω : Fin k → α) ↦ f (ω i)) (Measure.pi ρ) :=
        iIndepFun_pi fun _ ↦ hf.aemeasurable
      have hmeas : ∀ i : Fin k, Measurable (fun ω : Fin k → α ↦ f (ω i)) :=
        fun i ↦ hf.comp (measurable_pi_apply i)
      have hind_js : IndepFun (fun ω ↦ ∑ i ∈ s, f (ω i)) (fun ω ↦ f (ω j)) (Measure.pi ρ) := by
        convert hind_all.indepFun_finsetSum_of_notMem hmeas hj using 1
        ext ω; simp
      have hsum_eq : (fun ω : Fin k → α ↦ ∑ i ∈ insert j s, f (ω i)) =
          fun ω ↦ (∑ i ∈ s, f (ω i)) + f (ω j) := by
        ext ω; rw [Finset.sum_insert hj, add_comm]
      have hmap_j : (Measure.pi ρ).map (fun ω : Fin k → α ↦ f (ω j)) = (ρ j).map f := by
        rw [show (fun ω : Fin k → α ↦ f (ω j)) = f ∘ (fun ω : Fin k → α ↦ ω j) from rfl,
          ← Measure.map_map hf (measurable_pi_apply j), Measure.pi_map_eval]
        simp [measure_univ]
      have _ : IsProbabilityMeasure ((ρ j).map f) := isProb_map hf.aemeasurable
      rw [hsum_eq, map_add_eq_conv_of_indepFun
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmeas i).aemeasurable)
          (hmeas j).aemeasurable hind_js, hmap_j]
      exact ih.conv (hlat j)

private lemma bernsmooth_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hμspan : HasLatticeSpan μ 1) :
    Tendsto (fun m : ℕ ↦
      (shannonEntropy (convPow (μ ∗ symmBernoulliMeasure) m)).toReal - Real.log (Real.sqrt m))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + 4⁻¹)))) := by
  set P₀ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ.prod symmBernoulliMeasure)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1 + (ω i).2
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_infinitePi fun _ ↦ measurable_add
  have hZ_map (i : ℕ) : P₀.map (Z i) = μ ∗ symmBernoulliMeasure := by
    rw [show Z i = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_add (measurable_pi_apply i),
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ.prod symmBernoulliMeasure) (i := i)]
    rfl
  have hZ_ident (i : ℕ) : IdentDistrib (Z i) (Z 0) P₀ P₀ :=
    ⟨(measurable_add.comp (measurable_pi_apply i)).aemeasurable,
     (measurable_add.comp (measurable_pi_apply 0)).aemeasurable,
     (hZ_map i).trans (hZ_map 0).symm⟩
  refine (bernsmooth_measure hμ2 hμspan).congr fun m ↦ ?_
  rw [shannonEntropyRV_def, map_sum_range_eq_convPow hZ_indep hZ_ident m, hZ_map 0]

private lemma entropy_cond_drop_lower {ν : Measure (ℝ × Bool)} [IsProbabilityMeasure ν]
    {b : ℝ} (hν_supp : ∀ᵐ p ∂ν, p.1 ∈ Set.range (fun k : ℤ ↦ b + (k : ℝ)))
    (hν_2 : MemLp Prod.fst 2 ν) (hq_pos : 0 < ν.real {p | p.2 = true}) (k m : ℕ) :
    let μP : Measure ((ℝ × Bool) × ℝ) := ν.prod symmBernoulliMeasure
    let Pk : Measure (Fin k → (ℝ × Bool) × ℝ) := Measure.pi (fun _ : Fin k ↦ μP)
    let addBern : (ℝ × Bool) × ℝ → ℝ := fun p ↦ p.1.1 + if p.1.2 then p.2 else 0
    let A : Finset (Fin k → Bool) :=
      Finset.univ.filter fun w ↦ m ≤ (Finset.univ.filter fun i ↦ w i = true).card
    let η : Measure ℝ := ((ν[|{p | p.2 = true}]).map Prod.fst) ∗ symmBernoulliMeasure
    Pk.real {ω | (fun i ↦ (ω i).1.2) ∈ A} * (shannonEntropy (convPow η m)).toReal ≤
      (shannonEntropy (convPow (μP.map addBern) k)).toReal := by
  intro μP Pk addBern A η
  have haddBern_m : Measurable addBern :=
    (measurable_fst.comp measurable_fst).add
      (Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton true))
        measurable_snd measurable_const)
  let Ysum : (Fin k → (ℝ × Bool) × ℝ) → ℝ := fun ω ↦ ∑ i : Fin k, addBern (ω i)
  let Wvec : (Fin k → (ℝ × Bool) × ℝ) → (Fin k → Bool) := fun ω i ↦ (ω i).1.2
  have hYsum_m : Measurable Ysum :=
    Finset.measurable_sum _ fun i _ ↦ haddBern_m.comp (measurable_pi_apply i)
  have hWvec_m : Measurable Wvec :=
    measurable_pi_iff.2 fun i ↦ (measurable_snd.comp measurable_fst).comp (measurable_pi_apply i)
  have _ : IsProbabilityMeasure (μP.map addBern) := isProb_map haddBern_m.aemeasurable
  have haeP : ∀ᵐ p ∂μP, addBern p ∈ Set.range (fun j : ℤ ↦ b + (j : ℝ) * 1) := by
    have h1 : ∀ᵐ p ∂μP, p.1.1 ∈ Set.range (fun j : ℤ ↦ b + (j : ℝ)) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hν_supp
    have h2 : ∀ᵐ p ∂μP, p.2 = 0 ∨ p.2 = 1 := by
      rw [ae_iff]
      change (ν.prod symmBernoulliMeasure) {p | ¬(p.2 = 0 ∨ p.2 = 1)} = 0
      have hset : {p : (ℝ × Bool) × ℝ | ¬(p.2 = 0 ∨ p.2 = 1)} =
          Set.univ ×ˢ {x : ℝ | ¬(x = 0 ∨ x = 1)} := by ext p; simp
      rw [hset, Measure.prod_prod]
      simp [symmBernoulliMeasure_def]
    filter_upwards [h1, h2] with p ⟨j, hj⟩ hb
    cases h12 : p.1.2
    · exact ⟨j, by simp [addBern, h12, hj]⟩
    · rcases hb with h0 | h1'
      · exact ⟨j, by simp [addBern, h12, h0, hj]⟩
      · exact ⟨j + 1, by simp [addBern, h12, h1', ← hj]; ring⟩
  have hP_span : HasLatticeSpan (μP.map addBern) 1 :=
    ⟨zero_lt_one, b, (ae_map_iff haddBern_m.aemeasurable
      (Set.countable_range (fun j : ℤ ↦ b + (j : ℝ) * 1)).measurableSet).2 haeP⟩
  have hP_2 : MemLp id 2 (μP.map addBern) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id haddBern_m.aemeasurable]
    have h1 : MemLp (fun p : (ℝ × Bool) × ℝ ↦ p.1.1) 2 μP := hν_2.comp_fst symmBernoulliMeasure
    have h2 : MemLp (fun p : (ℝ × Bool) × ℝ ↦ if p.1.2 then p.2 else 0) 2 μP := by
      have hB2 : MemLp (fun p : (ℝ × Bool) × ℝ ↦ p.2) 2 μP :=
        memLp_id_two_symmBernoulliMeasure.comp_snd ν
      refine hB2.mono ((Measurable.ite
        (measurable_snd.comp measurable_fst (measurableSet_singleton true))
        measurable_snd measurable_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      cases h12 : p.1.2
      · simp
      · exact le_rfl
    exact h1.add h2
  have hYsum_map : Pk.map Ysum = convPow (μP.map addBern) k := by
    have := map_sum_finset_pi_eq_convPow (ρ := fun _ : Fin k ↦ μP) haddBern_m
      (η := μP.map addBern) (I := Finset.univ) (fun _ _ ↦ rfl)
    simpa [Ysum, Fintype.card_fin] using this
  have hYsum_fin : shannonEntropy (Pk.map Ysum) ≠ ⊤ := by
    rw [hYsum_map]
    have _ := isProbabilityMeasure_convPow (μP.map addBern) k
    exact shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two
      (hasLatticeSpan_convPow hP_span k) (memLp_id_two_convPow hP_2 k)
  have hcond_le := sum_mul_toReal_shannonEntropy_cond_le Pk hYsum_m hWvec_m hYsum_fin A
  rw [hYsum_map] at hcond_le
  have hν_true_ne : ν {p | p.2 = true} ≠ 0 := fun h0 ↦ hq_pos.ne' (by simp [Measure.real, h0])
  have _ : IsProbabilityMeasure ((ν[|{p | p.2 = true}]).map Prod.fst) := by
    have _ := cond_isProbabilityMeasure hν_true_ne
    exact isProb_map measurable_fst.aemeasurable
  have _ : IsProbabilityMeasure η := inferInstance
  have hterm_ge : ∀ w ∈ A, Pk.real (Wvec ⁻¹' {w}) * (shannonEntropy (convPow η m)).toReal ≤
      Pk.real (Wvec ⁻¹' {w}) * (shannonEntropy ((Pk[|Wvec ⁻¹' {w}]).map Ysum)).toReal := by
    intro w hw
    by_cases hpw : Pk (Wvec ⁻¹' {w}) = 0
    · simp [Measure.real, hpw]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hs_eq : Wvec ⁻¹' {w} =
          Set.univ.pi (fun i : Fin k ↦ {p : (ℝ × Bool) × ℝ | p.1.2 = w i}) := by
        ext ω; simp [Wvec, funext_iff]
      have hms : ∀ i : Fin k, MeasurableSet {p : (ℝ × Bool) × ℝ | p.1.2 = w i} :=
        fun i ↦ (measurable_snd.comp measurable_fst) (measurableSet_singleton (w i))
      have hpos_i : ∀ i : Fin k, μP {p : (ℝ × Bool) × ℝ | p.1.2 = w i} ≠ 0 := fun i hi ↦
        hpw (by rw [hs_eq, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hPk_cond : Pk[|Wvec ⁻¹' {w}] = Measure.pi (fun i : Fin k ↦ μP[|{p | p.1.2 = w i}]) := by
        rw [hs_eq]; exact cond_measure_pi_univ_pi μP _ hms hpos_i
      have _ : ∀ i : Fin k, IsProbabilityMeasure (μP[|{p | p.1.2 = w i}]) :=
        fun i ↦ cond_isProbabilityMeasure (hpos_i i)
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hw).2
      have hI_true : ∀ i ∈ I, w i = true := fun i hi ↦ (Finset.mem_filter.1 (hI_sub hi)).2
      let ρ : Fin k → Measure ((ℝ × Bool) × ℝ) := fun i ↦ μP[|{p | p.1.2 = w i}]
      have hρ_span : ∀ i : Fin k, HasLatticeSpan ((ρ i).map addBern) 1 := fun i ↦ by
        have hle : ρ i ≤ (μP {p | p.1.2 = w i})⁻¹ • μP := fun t ↦ by
          rw [cond_apply (hms i), smul_apply, smul_eq_mul]
          exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
        exact ⟨zero_lt_one, b, (ae_map_iff haddBern_m.aemeasurable
          (Set.countable_range (fun j : ℤ ↦ b + (j : ℝ) * 1)).measurableSet).2
          (ae_mono hle (Measure.ae_smul_measure haeP _))⟩
      have hind_all : iIndepFun (fun (i : Fin k) (ω : Fin k → (ℝ × Bool) × ℝ) ↦ addBern (ω i))
          (Measure.pi ρ) := iIndepFun_pi fun _ ↦ haddBern_m.aemeasurable
      have hmeas_i : ∀ i : Fin k, Measurable (fun ω : Fin k → (ℝ × Bool) × ℝ ↦ addBern (ω i)) :=
        fun i ↦ haddBern_m.comp (measurable_pi_apply i)
      have hind_split : IndepFun (fun ω ↦ ∑ i ∈ I, addBern (ω i))
          (fun ω ↦ ∑ i ∈ Finset.univ \ I, addBern (ω i)) (Measure.pi ρ) := by
        have hcomp := (hind_all.indepFun_finset I (Finset.univ \ I) Finset.disjoint_sdiff
          hmeas_i).comp
          (Finset.measurable_sum Finset.univ fun (i : I) _ ↦ measurable_pi_apply i)
          (Finset.measurable_sum Finset.univ fun (i : (Finset.univ \ I : Finset (Fin k))) _ ↦
            measurable_pi_apply i)
        have h1 : ((fun a : I → ℝ ↦ ∑ i : I, a i) ∘ fun ω (i : I) ↦ addBern (ω i.1)) =
            fun ω : Fin k → (ℝ × Bool) × ℝ ↦ ∑ i ∈ I, addBern (ω i) := by
          ext ω; exact Finset.sum_coe_sort I fun i ↦ addBern (ω i)
        have h2 : ((fun a : (Finset.univ \ I : Finset (Fin k)) → ℝ ↦ ∑ i, a i) ∘
            fun ω (i : (Finset.univ \ I : Finset (Fin k))) ↦ addBern (ω i.1)) =
            fun ω : Fin k → (ℝ × Bool) × ℝ ↦ ∑ i ∈ Finset.univ \ I, addBern (ω i) := by
          ext ω; exact Finset.sum_coe_sort (Finset.univ \ I) fun i ↦ addBern (ω i)
        rwa [h1, h2] at hcomp
      have hY_split : Ysum = fun ω ↦ (∑ i ∈ I, addBern (ω i)) +
          (∑ i ∈ Finset.univ \ I, addBern (ω i)) := by
        ext ω; exact (Finset.sum_add_sum_compl I fun i ↦ addBern (ω i)).symm
      have hmono := shannonEntropyRV_le_shannonEntropyRV_add_of_isRealLatticeLaw
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmeas_i i).aemeasurable)
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hmeas_i i).aemeasurable)
        hind_split (hasLatticeSpan_map_sum_pi haddBern_m hρ_span (Finset.univ \ I)).isRealLatticeLaw
      have hI_law : (Measure.pi ρ).map (fun ω ↦ ∑ i ∈ I, addBern (ω i)) = convPow η m := by
        rw [← hI_card]
        refine map_sum_finset_pi_eq_convPow haddBern_m fun i hi ↦ ?_
        change (μP[|{p | p.1.2 = w i}]).map addBern = η
        rw [hI_true i hi]
        simpa [μP, η, symmBernoulliMeasure_def, addBern] using
          cond_prod_snd_true_map_add_bern (ν := ν)
      have hfin_rhs : shannonEntropy ((Measure.pi ρ).map Ysum) ≠ ⊤ := by
        have _ : IsProbabilityMeasure ((Measure.pi ρ).map Ysum) := isProb_map hYsum_m.aemeasurable
        have hρ_2 : ∀ i : Fin k, MemLp id 2 ((ρ i).map addBern) := fun i ↦ by
          rw [memLp_map_measure_iff aestronglyMeasurable_id haddBern_m.aemeasurable]
          exact memLp_cond_of_memLp (hms i) (hpos_i i)
            ((memLp_map_measure_iff aestronglyMeasurable_id haddBern_m.aemeasurable).1 hP_2)
        have hY_2 : MemLp id 2 ((Measure.pi ρ).map Ysum) := by
          rw [memLp_map_measure_iff aestronglyMeasurable_id hYsum_m.aemeasurable]
          change MemLp (fun ω ↦ ∑ i : Fin k, addBern (ω i)) 2 (Measure.pi ρ)
          refine memLp_finset_sum_univ fun i ↦ ?_
          have hi_map : (Measure.pi ρ).map (fun ω : Fin k → (ℝ × Bool) × ℝ ↦ ω i) = ρ i := by
            rw [Measure.pi_map_eval]; simp [measure_univ]
          have hρ_i2 :
              MemLp addBern 2 ((Measure.pi ρ).map (fun ω : Fin k → (ℝ × Bool) × ℝ ↦ ω i)) := by
            rw [hi_map]
            exact (memLp_map_measure_iff aestronglyMeasurable_id haddBern_m.aemeasurable).1
              (hρ_2 i)
          exact (memLp_map_measure_iff haddBern_m.aestronglyMeasurable
            (measurable_pi_apply i).aemeasurable).1 hρ_i2
        exact shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two
          (hasLatticeSpan_map_sum_pi haddBern_m hρ_span Finset.univ) hY_2
      rw [hPk_cond, hY_split]
      rw [shannonEntropyRV_def, shannonEntropyRV_def, hI_law] at hmono
      exact ENNReal.toReal_mono (hY_split ▸ hfin_rhs) hmono
  have hsum_A : Pk.real {ω | Wvec ω ∈ A} = ∑ w ∈ A, Pk.real (Wvec ⁻¹' {w}) := by
    have hset : {ω | Wvec ω ∈ A} = ⋃ w ∈ A, Wvec ⁻¹' {w} := by ext ω; simp
    have hdisj : Set.PairwiseDisjoint (A : Set (Fin k → Bool)) (fun w ↦ Wvec ⁻¹' {w}) :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.2 fun ω hw1 hw2 ↦
        hne ((Set.mem_preimage.1 hw1).symm.trans (Set.mem_preimage.1 hw2))
    rw [hset, Measure.real, measure_biUnion_finset hdisj
      (fun w _ ↦ hWvec_m (measurableSet_singleton w)),
      ENNReal.toReal_sum (fun w _ ↦ measure_ne_top Pk _)]
    rfl
  calc Pk.real {ω | Wvec ω ∈ A} * (shannonEntropy (convPow η m)).toReal
      = ∑ w ∈ A, Pk.real (Wvec ⁻¹' {w}) * (shannonEntropy (convPow η m)).toReal := by
          rw [hsum_A, Finset.sum_mul]
    _ ≤ ∑ w ∈ A, Pk.real (Wvec ⁻¹' {w}) * (shannonEntropy ((Pk[|Wvec ⁻¹' {w}]).map Ysum)).toReal :=
          Finset.sum_le_sum hterm_ge
    _ ≤ (shannonEntropy (convPow (μP.map addBern) k)).toReal := hcond_le

private lemma chebyshev_bern_tail {ν : Measure (ℝ × Bool)} [IsProbabilityMeasure ν]
    {q ε : ℝ} (hq : ν.real {p | p.2 = true} = q) (hε : 0 < ε) (k : ℕ) (hk : 1 ≤ k) :
    let μP : Measure ((ℝ × Bool) × ℝ) := ν.prod symmBernoulliMeasure
    let Pk : Measure (Fin k → (ℝ × Bool) × ℝ) := Measure.pi (fun _ : Fin k ↦ μP)
    let m : ℕ := ⌊(k : ℝ) * (q - ε / 2)⌋₊
    let A : Finset (Fin k → Bool) :=
      Finset.univ.filter fun w ↦ m ≤ (Finset.univ.filter fun i ↦ w i = true).card
    1 - Pk.real {ω | (fun i ↦ (ω i).1.2) ∈ A} ≤ 4 / ((k : ℝ) * ε ^ 2) := by
  intro μP Pk m A
  let Z : Fin k → (Fin k → (ℝ × Bool) × ℝ) → ℝ := fun i ω ↦ if (ω i).1.2 then 1 else 0
  let N : (Fin k → (ℝ × Bool) × ℝ) → ℝ := fun ω ↦ ∑ i : Fin k, Z i ω
  have hZ_m : ∀ i, Measurable (Z i) := fun i ↦
    Measurable.ite ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply i)
      (measurableSet_singleton true)) measurable_const measurable_const
  have hZ_bdd : ∀ i ω, ‖Z i ω‖ ≤ 1 := fun i ω ↦ by by_cases h : (ω i).1.2 = true <;> simp [Z, h]
  have hZ_2 : ∀ i, MemLp (Z i) 2 Pk :=
    fun i ↦ MemLp.of_bound (hZ_m i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hZ_bdd i))
  have hN_2 : MemLp N 2 Pk := memLp_finset_sum_univ hZ_2
  have hZ_indep : iIndepFun Z Pk :=
    iIndepFun_pi fun _ ↦ (Measurable.ite
      (measurable_snd.comp measurable_fst (measurableSet_singleton true))
      measurable_const measurable_const).aemeasurable
  have hZ_int : ∀ i, ∫ ω, Z i ω ∂Pk = q := by
    intro i
    let g : (ℝ × Bool) × ℝ → ℝ := fun p ↦ if p.1.2 then (1 : ℝ) else 0
    have hg_m : Measurable g :=
      Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton true))
        measurable_const measurable_const
    have hmap_i : Pk.map (fun ω : Fin k → (ℝ × Bool) × ℝ ↦ ω i) = μP := by
      rw [Measure.pi_map_eval]; simp [measure_univ]
    have hint_eq : ∫ ω, Z i ω ∂Pk = ∫ p, g p ∂μP := by
      rw [← hmap_i, integral_map (measurable_pi_apply i).aemeasurable
        (hmap_i ▸ hg_m.aestronglyMeasurable)]
    rw [hint_eq]
    rw [show g = ((Prod.snd ∘ Prod.fst) ⁻¹' ({true} : Set Bool)).indicator (fun _ ↦ (1 : ℝ)) from
      funext fun p ↦ by by_cases hp : p.1.2 = true <;> simp [g, hp],
      integral_indicator_const (1 : ℝ)
        (measurable_snd.comp measurable_fst (measurableSet_singleton true)), smul_eq_mul, mul_one]
    have hpre : ((Prod.snd ∘ Prod.fst) ⁻¹' ({true} : Set Bool) : Set ((ℝ × Bool) × ℝ)) =
        {p : ℝ × Bool | p.2 = true} ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨⟨_, w⟩, _⟩; simp
    rw [hpre, Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hq
  have hZ_var_le : ∀ i, Var[Z i; Pk] ≤ 1 := by
    intro i
    rw [variance_eq_integral (hZ_m i).aemeasurable]
    have hq_nn : 0 ≤ q := hq ▸ ENNReal.toReal_nonneg
    have hq_le1 : q ≤ 1 := by
      rw [← hq, ← probReal_univ (μ := ν)]
      exact measureReal_mono (Set.subset_univ _)
    have hle1 : ∀ ω, (Z i ω - ∫ ω', Z i ω' ∂Pk) ^ 2 ≤ 1 := fun ω ↦ by
      rw [hZ_int i]
      by_cases h : (ω i).1.2 = true
      · simp only [Z, h, ↓reduceIte]; nlinarith
      · simp only [Z, h, Bool.false_eq_true, ↓reduceIte]; nlinarith
    calc ∫ ω, (Z i ω - ∫ ω', Z i ω' ∂Pk) ^ 2 ∂Pk
        ≤ ∫ _, (1 : ℝ) ∂Pk := integral_mono ((hZ_2 i).sub (memLp_const _)).integrable_sq
          (integrable_const 1) hle1
      _ = 1 := by simp
  have hN_int : ∫ ω, N ω ∂Pk = (k : ℝ) * q := by
    simp only [N]
    rw [integral_finset_sum_univ fun i ↦ (hZ_2 i).integrable one_le_two]
    simp [hZ_int]
  have hN_var_le : Var[N; Pk] ≤ (k : ℝ) := by
    have hN_eq : N = ∑ i : Fin k, Z i := funext fun ω ↦ (Finset.sum_apply ω _ _).symm
    have hvar_sum : Var[N; Pk] = ∑ i : Fin k, Var[Z i; Pk] := by
      rw [hN_eq]
      exact IndepFun.variance_sum (fun i _ ↦ hZ_2 i) (fun i _ j _ hij ↦ hZ_indep.indepFun hij)
    rw [hvar_sum]
    calc ∑ i : Fin k, Var[Z i; Pk] ≤ ∑ _i : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hZ_var_le i
      _ = (k : ℝ) := by simp
  have hA_meas : MeasurableSet {ω : Fin k → (ℝ × Bool) × ℝ | (fun i ↦ (ω i).1.2) ∈ A} :=
    (measurable_pi_iff.2 fun i ↦
      (measurable_snd.comp measurable_fst).comp (measurable_pi_apply i))
      (Finset.measurableSet A)
  have hcompl_eq : 1 - Pk.real {ω | (fun i ↦ (ω i).1.2) ∈ A} =
      Pk.real {ω | (fun i ↦ (ω i).1.2) ∉ A} := by
    rw [show {ω : Fin k → (ℝ × Bool) × ℝ | (fun i ↦ (ω i).1.2) ∉ A} =
      {ω | (fun i ↦ (ω i).1.2) ∈ A}ᶜ from rfl, probReal_compl_eq_one_sub hA_meas]
  rw [hcompl_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < (k : ℝ) * (ε / 2) := by positivity
  have hsub : {ω : Fin k → (ℝ × Bool) × ℝ | (fun i ↦ (ω i).1.2) ∉ A} ⊆
      {ω | (k : ℝ) * (ε / 2) ≤ |N ω - ∫ ω', N ω' ∂Pk|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hω
    have hN_eq : N ω = ((Finset.univ.filter fun i : Fin k ↦ (ω i).1.2 = true).card : ℝ) := by
      simp [N, Z, Finset.sum_boole]
    have hlt_m : N ω < (m : ℝ) := by rw [hN_eq]; exact_mod_cast hω
    have hm_le : (m : ℝ) ≤ (k : ℝ) * (q - ε / 2) := by
      by_cases hneg : (k : ℝ) * (q - ε / 2) < 0
      · exfalso
        have hm0 : m = 0 := Nat.floor_eq_zero.2 (lt_of_lt_of_le hneg zero_le_one)
        rw [hm0, Nat.cast_zero] at hlt_m
        have hN_nn : 0 ≤ N ω := by rw [hN_eq]; exact Nat.cast_nonneg _
        linarith
      · exact Nat.floor_le (not_lt.1 hneg)
    rw [Set.mem_ofPred_eq, hN_int, abs_of_neg (by linarith)]
    linarith
  have hcheb := meas_ge_le_variance_div_sq hN_2 hc_pos
  have hmeas_le : Pk.real {ω | (fun i ↦ (ω i).1.2) ∉ A} ≤
      Pk.real {ω | (k : ℝ) * (ε / 2) ≤ |N ω - ∫ ω', N ω' ∂Pk|} :=
    measureReal_mono hsub
  have hcheb_real : Pk.real {ω | (k : ℝ) * (ε / 2) ≤ |N ω - ∫ ω', N ω' ∂Pk|} ≤
      Var[N; Pk] / ((k : ℝ) * (ε / 2)) ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono (by finiteness) hcheb).trans
      (by rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))])
  calc Pk.real {ω | (fun i ↦ (ω i).1.2) ∉ A}
      ≤ Var[N; Pk] / ((k : ℝ) * (ε / 2)) ^ 2 := hmeas_le.trans hcheb_real
    _ ≤ (k : ℝ) / ((k : ℝ) * (ε / 2)) ^ 2 :=
        div_le_div_of_nonneg_right hN_var_le (sq_nonneg _)
    _ = 4 / ((k : ℝ) * ε ^ 2) := by field_simp [hk_pos.ne', hε.ne']; ring

private lemma entropy_convergence_of_zero_mean_span_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hm : HasMaximalLatticeSpan (P.map (X 0)) 1) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal - Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]))) := by
  set σ2 : ℝ := Var[X 0; P]
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map hX0_aem
  have hμ_2 : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX0_aem).2 h2
  have hσ2_pos : 0 < σ2 := by
    have := hm.variance_pos hμ_2
    rwa [variance_id_map hX0_aem] at this
  set L : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2)
  obtain ⟨-, a, hae_map⟩ := hm.hasLatticeSpan
  have hsupp : ∀ᵐ ω ∂P, X 0 ω ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) := by
    have hae' : ∀ᵐ x ∂(P.map (X 0)), x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) := by
      simpa only [mul_one] using hae_map
    exact (ae_map_iff hX0_aem (Set.countable_range _).measurableSet).1 hae'
  obtain ⟨ν, q, hν_prob, hν_supp, hν_q, hν_map, hν_2, hq_lim, hvar_lim⟩ :=
    lemma_sndecomp hindep hident h2 hmean hsupp hm
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hup_lim : Tendsto (fun n : ℕ ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + 1 / (12 * (n : ℝ))))) atTop (𝓝 L) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (12 * (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).congr fun n ↦ by ring
    have harg : Tendsto (fun n : ℕ ↦ 2 * Real.pi * Real.exp 1 * (σ2 + 1 / (12 * (n : ℝ))))
        atTop (𝓝 (2 * Real.pi * Real.exp 1 * σ2)) := by
      simpa using ((tendsto_const_nhds (x := σ2)).add hinv).const_mul (2 * Real.pi * Real.exp 1)
    exact (harg.log (by positivity)).const_mul 2⁻¹
  obtain ⟨N_up, hN_up⟩ := Metric.tendsto_atTop.1 hup_lim δ hδ
  have hev_up : ∀ᶠ n : ℕ in atTop,
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n) < L + δ := by
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N_up] with n hn hnu
    have hbound := entropyupperboundbyuni hindep hident h2 hm hn
    simp only [div_one, one_pow] at hbound
    have hlt := (abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hN_up n hnu)).1
    dsimp only [σ2] at hlt
    linarith
  have hlog_cont : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := continuousAt_const.sub continuousAt_id
    simpa using (h1.log (by norm_num)).tendsto
  obtain ⟨r, hr_pos, hr_log⟩ := Metric.tendsto_nhds_nhds.1 hlog_cont (δ / 2) (by linarith)
  set ε : ℝ := min (4⁻¹ : ℝ) (r / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt_half : ε < 2⁻¹ := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_eps : -(δ / 2) < Real.log (1 - ε) := by
    have hdist : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have := hr_log hdist
    rw [Real.dist_eq, sub_zero] at this
    linarith [(abs_lt.1 this).1]
  have hM_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ 1 - ε / 2 < q M ∧
      1 - ε < Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
        ((ν M).prod symmBernoulliMeasure)[|{p | p.1.2 = true}]] / ((M : ℝ) * σ2) := by
    have h1 := (tendsto_order.1 hq_lim).1 (1 - ε / 2) (by linarith)
    have h2' := (tendsto_order.1 hvar_lim).1 (1 - ε) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop 1, h1, h2'] with M hM1 hMq hMvar
    exact ⟨hM1, hMq, by simpa [symmBernoulliMeasure_def] using hMvar⟩
  obtain ⟨M, hM1, hMq, hMvar⟩ := hM_ev.exists
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have _ : IsProbabilityMeasure (ν M) := hν_prob M hM1
  have hqM_pos : 0 < q M := by linarith
  have hqM_real : (ν M).real {p | p.2 = true} = q M := hν_q M hM1
  have hνM_true_ne : (ν M) {p | p.2 = true} ≠ 0 :=
    fun h0 ↦ hqM_pos.ne' (by rw [← hqM_real, Measure.real, h0, ENNReal.toReal_zero])
  set μc : Measure ℝ := ((ν M)[|{p | p.2 = true}]).map Prod.fst
  have _ : IsProbabilityMeasure μc := by
    have _ := cond_isProbabilityMeasure hνM_true_ne
    exact isProb_map measurable_fst.aemeasurable
  have hμc_span : HasLatticeSpan μc 1 := hasLatticeSpan_cond_snd_true_map_fst (hν_supp M hM1)
  have hμc_2 : MemLp id 2 μc :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (memLp_cond_of_memLp (measurable_snd (measurableSet_singleton true)) hνM_true_ne (hν_2 M hM1))
  have hvar_cond_eq : Var[id; μc] + 4⁻¹ =
      Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
        ((ν M).prod symmBernoulliMeasure)[|{p | p.1.2 = true}]] := by
    simpa [μc, symmBernoulliMeasure_def] using
      (variance_cond_prod_snd_true_eq_add_quarter (hν_2 M hM1) (hqM_real.symm ▸ hqM_pos)).symm
  have hvar_cond_ge : (1 - ε) * ((M : ℝ) * σ2) ≤ Var[id; μc] + 4⁻¹ := by
    rw [hvar_cond_eq]
    exact ((lt_div_iff₀ (mul_pos hM_real_pos hσ2_pos)).1 hMvar).le
  set c : ℝ := q M - ε / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_ge : 1 - ε < c := by dsimp only [c]; linarith
  let kn : ℕ → ℕ := fun n ↦ n / M
  let mn : ℕ → ℕ := fun n ↦ ⌊(kn n : ℝ) * c⌋₊
  have hkn_top : Tendsto kn atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b * M, fun n hn ↦ (Nat.le_div_iff_mul_le hM_pos).2 hn⟩
  have hmn_top : Tendsto mn atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ((b : ℝ) / c)
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hkn_top K
    refine ⟨N, fun n hn ↦ Nat.le_floor ?_⟩
    have hK_le : (K : ℝ) ≤ (kn n : ℝ) := by exact_mod_cast hN n hn
    calc (b : ℝ) = ((b : ℝ) / c) * c := by field_simp [hc_pos.ne']
      _ ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right hK.le hc_pos.le
      _ ≤ (kn n : ℝ) * c := mul_le_mul_of_nonneg_right hK_le hc_pos.le
  have hinv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio_lim : Tendsto (fun n : ℕ ↦ (mn n : ℝ) / (n : ℝ)) atTop (𝓝 (c / (M : ℝ))) := by
    have hkn_ratio : Tendsto (fun n : ℕ ↦ (kn n : ℝ) / (n : ℝ)) atTop (𝓝 ((M : ℝ)⁻¹)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ (M : ℝ)⁻¹ - (n : ℝ)⁻¹) (h := fun _ ↦ (M : ℝ)⁻¹)
        (by simpa using (tendsto_const_nhds (x := (M : ℝ)⁻¹)).sub hinv_nat)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hdm : ((n / M * M + n % M : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod n M)
        push_cast at hdm
        have hmod_lt : ((n % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast Nat.mod_lt n hM_pos
        have hnum : (0 : ℝ) ≤ (kn n : ℝ) * (M : ℝ) + (M : ℝ) - (n : ℝ) := by
          dsimp only [kn]; linarith
        have hquot : 0 ≤ ((kn n : ℝ) * (M : ℝ) + (M : ℝ) - (n : ℝ)) / ((M : ℝ) * (n : ℝ)) :=
          div_nonneg hnum (mul_pos hM_real_pos hn_pos).le
        have hid : ((kn n : ℝ) * (M : ℝ) + (M : ℝ) - (n : ℝ)) / ((M : ℝ) * (n : ℝ)) =
            (kn n : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
          field_simp [hM_real_pos.ne', hn_pos.ne']
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hle : (kn n : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self n M)
        have hsub : 0 ≤ ((n : ℝ) - (kn n : ℝ) * (M : ℝ)) / ((M : ℝ) * (n : ℝ)) :=
          div_nonneg (by linarith) (mul_pos hM_real_pos hn_pos).le
        have hid : ((n : ℝ) - (kn n : ℝ) * (M : ℝ)) / ((M : ℝ) * (n : ℝ)) =
            (M : ℝ)⁻¹ - (kn n : ℝ) / (n : ℝ) := by
          field_simp [hM_real_pos.ne', hn_pos.ne']
        linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ ((kn n : ℝ) / (n : ℝ)) * c - (n : ℝ)⁻¹)
      (h := fun n : ℕ ↦ ((kn n : ℝ) / (n : ℝ)) * c)
      (by simpa [div_eq_inv_mul, mul_comm] using (hkn_ratio.mul_const c).sub hinv_nat)
      (by simpa [div_eq_inv_mul, mul_comm] using hkn_ratio.mul_const c) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfl : (kn n : ℝ) * c - 1 < (mn n : ℝ) := Nat.sub_one_lt_floor _
      rw [show (kn n : ℝ) / (n : ℝ) * c - (n : ℝ)⁻¹ = ((kn n : ℝ) * c - 1) / (n : ℝ) by
        field_simp [hn_pos.ne']]
      exact div_le_div_of_nonneg_right hfl.le hn_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfl : (mn n : ℝ) ≤ (kn n : ℝ) * c := Nat.floor_le (by positivity)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hfl hn_pos.le
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (mn n)) - Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (c / (M : ℝ)))) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2⁻¹ * Real.log ((mn n : ℝ) / (n : ℝ)))
        atTop (𝓝 (2⁻¹ * Real.log (c / (M : ℝ)))) :=
      (hratio_lim.log (by positivity)).const_mul 2⁻¹
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Filter.tendsto_atTop.1 hmn_top 1)] with n hn hmn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmn_pos : (0 : ℝ) < (mn n : ℝ) := by exact_mod_cast hmn1
    rw [Real.log_sqrt hmn_pos.le, Real.log_sqrt hn_pos.le, Real.log_div hmn_pos.ne' hn_pos.ne']
    ring
  set η : Measure ℝ := μc ∗ symmBernoulliMeasure
  have hη_lim : Tendsto (fun n : ℕ ↦
      (shannonEntropy (convPow η (mn n))).toReal - Real.log (Real.sqrt (mn n)))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹)))) :=
    (bernsmooth_convPow hμc_2 hμc_span).comp hmn_top
  have htail_lim : Tendsto (fun n : ℕ ↦
      (4 / ((kn n : ℝ) * ε ^ 2)) * (shannonEntropy (convPow η (mn n))).toReal)
      atTop (𝓝 0) := by
    have hC_lim : Tendsto (fun n : ℕ ↦
        (4 / ((kn n : ℝ) * ε ^ 2)) * (Real.log (Real.sqrt (mn n)) +
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + 1))))
        atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (mn n)) / (kn n : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hkn_real : Tendsto (fun n : ℕ ↦ (kn n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hkn_top
        have hlog_k : Tendsto (fun n : ℕ ↦ Real.log (kn n : ℝ) / (kn n : ℝ)) atTop (𝓝 0) :=
          h1.comp hkn_real
        refine squeeze_zero' ?_ ?_ (by simpa using hlog_k.const_mul (2⁻¹ : ℝ))
        · filter_upwards [Filter.tendsto_atTop.1 hmn_top 1,
            Filter.tendsto_atTop.1 hkn_top 1] with n hmn1 hkn1
          exact div_nonneg (Real.log_nonneg (by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hmn1)))
            (Nat.cast_nonneg _)
        · filter_upwards [Filter.tendsto_atTop.1 hmn_top 1,
            Filter.tendsto_atTop.1 hkn_top 1] with n hmn1 hkn1
          have hmn_le_kn : (mn n : ℝ) ≤ (kn n : ℝ) := by
            have hc1 : c ≤ 1 := by
              have hq1 : q M ≤ 1 := by
                rw [← hqM_real, ← probReal_univ (μ := ν M)]
                exact measureReal_mono (Set.subset_univ _)
              dsimp only [c]; linarith
            exact (Nat.floor_le (by positivity)).trans
              (mul_le_of_le_one_right (Nat.cast_nonneg _) hc1)
          have hmn_pos : (0 : ℝ) < (mn n : ℝ) := by exact_mod_cast hmn1
          have hkn_pos : (0 : ℝ) < (kn n : ℝ) := by exact_mod_cast hkn1
          rw [Real.log_sqrt hmn_pos.le, show 2⁻¹ * (Real.log (kn n : ℝ) / (kn n : ℝ)) =
            (Real.log (kn n : ℝ) / 2) / (kn n : ℝ) by ring]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.log_le_log hmn_pos hmn_le_kn) (by norm_num))
            hkn_pos.le
      have hconst_div : Tendsto (fun n : ℕ ↦ (kn n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hkn_top)
      have hcomb := ((hlog_div.const_mul (4 / ε ^ 2)).add
        (hconst_div.const_mul ((4 / ε ^ 2) *
          (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + 1))))))
      simpa [mul_add, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hcomb
    refine squeeze_zero' ?_ ?_ hC_lim
    · exact Filter.Eventually.of_forall fun n ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
    · filter_upwards [Filter.tendsto_atTop.1 hmn_top 1] with n hmn1
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hη_span : HasLatticeSpan η 1 := hμc_span.conv hasLatticeSpan_symmBernoulliMeasure
      have hη_2 : MemLp id 2 η := memLp_id_two_conv hμc_2 memLp_id_two_symmBernoulliMeasure
      have hη_var : Var[id; η] = Var[id; μc] + 4⁻¹ := by
        rw [variance_id_conv hμc_2 memLp_id_two_symmBernoulliMeasure,
          variance_id_symmBernoulliMeasure]
      have _ := isProbabilityMeasure_convPow η (mn n)
      have hpow_span : HasLatticeSpan (convPow η (mn n)) 1 := hasLatticeSpan_convPow hη_span (mn n)
      have hpow_2_all : ∀ j : ℕ, MemLp id 2 (convPow η j) := by
        intro j; induction j with
        | zero => rw [convPow]; exact memLp_id_dirac_zero
        | succ t iht =>
            have _ := isProbabilityMeasure_convPow η t
            rw [convPow]; exact memLp_id_two_conv iht hη_2
      have hpow_var_all : ∀ j : ℕ, Var[id; convPow η j] = (j : ℝ) * (Var[id; μc] + 4⁻¹) := by
        intro j; induction j with
        | zero => simp [convPow]
        | succ t iht =>
            have _ := isProbabilityMeasure_convPow η t
            rw [convPow, variance_id_conv (hpow_2_all t) hη_2, iht, hη_var]; push_cast; ring
      set μs : Measure ℝ := (convPow η (mn n)).map (fun x ↦ (Real.sqrt (mn n))⁻¹ * x)
      have hmn_pos : (0 : ℝ) < (mn n : ℝ) := by exact_mod_cast hmn1
      have hsr_pos : 0 < Real.sqrt (mn n) := Real.sqrt_pos.2 hmn_pos
      have _ : IsProbabilityMeasure μs := isProb_map (by fun_prop)
      have hμs_span : HasLatticeSpan μs (Real.sqrt (mn n))⁻¹ := by
        have := (hasLatticeSpan_map_affine_iff (μ := convPow η (mn n)) (h := 1)
          (inv_pos.2 hsr_pos).ne' 0).2 hpow_span
        simpa [μs, abs_of_pos (inv_pos.2 hsr_pos)] using this
      have hμs_2 : MemLp id 2 μs :=
        (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
          ((hpow_2_all (mn n)).const_mul _)
      have hμs_var : Var[id; μs] = Var[id; μc] + 4⁻¹ := by
        rw [variance_id_map (by fun_prop),
          show (fun x : ℝ ↦ (Real.sqrt (mn n))⁻¹ * x) = fun x : ℝ ↦ (Real.sqrt (mn n))⁻¹ * id x
            from rfl, variance_const_mul, hpow_var_all (mn n), inv_pow, Real.sq_sqrt hmn_pos.le]
        field_simp [hmn_pos.ne']
      have hμs_ent : shannonEntropy μs = shannonEntropy (convPow η (mn n)) := by
        simpa [μs] using shannonEntropy_map_affine (convPow η (mn n)) (inv_pos.2 hsr_pos).ne' 0
      have hub := toReal_shannonEntropy_add_log_le hμs_span hμs_2
      rw [hμs_ent, hμs_var, Real.log_inv, inv_pow, Real.sq_sqrt hmn_pos.le] at hub
      have hvar_c_nn : 0 ≤ Var[id; μc] := variance_nonneg _ _
      have hmn_inv_le : (mn n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hmn1)
      have harg_pos : 0 < 2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + (mn n : ℝ)⁻¹ / 12) := by
        positivity
      have harg_le : 2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + (mn n : ℝ)⁻¹ / 12) ≤
          2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hlog_le : Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + (mn n : ℝ)⁻¹ / 12)) ≤
          Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹ + 1)) :=
        Real.log_le_log harg_pos harg_le
      linarith
  set L_low : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹)) +
      2⁻¹ * Real.log (c / (M : ℝ))
  have hL_low_ge : L + Real.log (1 - ε) ≤ L_low := by
    have hvar_c_nn : 0 ≤ Var[id; μc] := variance_nonneg _ _
    have h2pi_pos : 0 < 2 * Real.pi * Real.exp 1 * (Var[id; μc] + 4⁻¹) := by positivity
    have hcm_pos : 0 < c / (M : ℝ) := by positivity
    have hlog_split : L_low =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((Var[id; μc] + 4⁻¹) * (c / (M : ℝ)))) := by
      dsimp only [L_low]
      rw [← mul_add, ← Real.log_mul h2pi_pos.ne' hcm_pos.ne']
      congr 2; ring
    have h1e_pos : 0 < 1 - ε := by linarith
    have hL_add : L + Real.log (1 - ε) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ε) ^ 2 * σ2)) := by
      rw [show Real.log (1 - ε) = 2⁻¹ * Real.log ((1 - ε) ^ 2) by rw [Real.log_pow]; ring]
      simp only [L]
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2; ring
    rw [hL_add, hlog_split]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    have hprod : (1 - ε) ^ 2 * σ2 ≤ (Var[id; μc] + 4⁻¹) * (c / (M : ℝ)) := by
      have h1 : (1 - ε) * σ2 ≤ (Var[id; μc] + 4⁻¹) / (M : ℝ) := by
        rw [le_div_iff₀ hM_real_pos]; linarith
      calc (1 - ε) ^ 2 * σ2 = ((1 - ε) * σ2) * (1 - ε) := by ring
        _ ≤ ((Var[id; μc] + 4⁻¹) / (M : ℝ)) * c :=
            mul_le_mul h1 hc_ge.le h1e_pos.le (by positivity)
        _ = (Var[id; μc] + 4⁻¹) * (c / (M : ℝ)) := by ring
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hlow_comb : Tendsto (fun n : ℕ ↦
      ((shannonEntropy (convPow η (mn n))).toReal - Real.log (Real.sqrt (mn n))) +
        (Real.log (Real.sqrt (mn n)) - Real.log (Real.sqrt n)) -
        (4 / ((kn n : ℝ) * ε ^ 2)) * (shannonEntropy (convPow η (mn n))).toReal)
      atTop (𝓝 L_low) := by
    simpa [L_low] using (hη_lim.add hlog_ratio).sub htail_lim
  obtain ⟨N_low, hN_low⟩ := Metric.tendsto_atTop.1 hlow_comb (δ / 2) (by linarith)
  have hev_low : ∀ᶠ n : ℕ in atTop,
      L - δ < (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n) := by
    filter_upwards [Filter.eventually_ge_atTop M, Filter.tendsto_atTop.1 hkn_top 1,
      Filter.eventually_ge_atTop N_low] with n hnM hkn1 hnl
    have hdrop := entropy_cond_drop_lower (hν_supp M hM1) (hν_2 M hM1)
      (hqM_real.symm ▸ hqM_pos) (kn n) (mn n)
    have hcheb := chebyshev_bern_tail hqM_real hε_pos (kn n) hkn1
    dsimp only at hdrop hcheb
    have hP_eq : ((ν M).prod symmBernoulliMeasure).map
        (fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0) =
        convPow (P.map (X 0)) M := by
      rw [← map_sum_range_eq_convPow hindep hident M]
      simpa [symmBernoulliMeasure_def] using hν_map M hM1
    have hS_kM_le : (shannonEntropy (convPow (P.map (X 0)) (kn n * M))).toReal ≤
        (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal := by
      have hn_eq : kn n * M + n % M = n := by
        dsimp only [kn]; rw [mul_comm]; exact Nat.div_add_mod n M
      have hconv_eq : P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) =
          convPow (P.map (X 0)) (kn n * M) ∗ convPow (P.map (X 0)) (n % M) := by
        conv_lhs => rw [map_sum_range_eq_convPow hindep hident n, ← hn_eq, convPow_add]
      have _ := isProbabilityMeasure_convPow (P.map (X 0)) (kn n * M)
      have _ := isProbabilityMeasure_convPow (P.map (X 0)) (n % M)
      have hmono := shannonEntropy_le_shannonEntropy_conv_of_isRealLatticeLaw
        (μ := convPow (P.map (X 0)) (kn n * M)) (ν := convPow (P.map (X 0)) (n % M))
        (hasLatticeSpan_convPow hm.hasLatticeSpan (n % M)).isRealLatticeLaw
      have hfin_n : shannonEntropy (P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)) ≠ ⊤ := by
        have hn1 : 1 ≤ n := le_trans hM1 hnM
        have hprobS : IsProbabilityMeasure (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω) :=
          isProb_map (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst)
        have hS2 : MemLp id 2 (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω) :=
          (memLp_map_measure_iff aestronglyMeasurable_id
            (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst)).2
            (memLp_finset_sum_range (fun i ↦ (hident i).memLp_iff.2 h2) n)
        exact shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two
          (hm.map_sum_range_iid hindep hident hn1).hasLatticeSpan hS2
      rw [shannonEntropyRV_def]
      exact ENNReal.toReal_mono hfin_n (hconv_eq ▸ hmono)
    rw [hP_eq, convPow_mul] at hdrop
    change _ * (shannonEntropy (convPow η (mn n))).toReal ≤ _ at hdrop
    change 1 - _ ≤ _ at hcheb
    have hcomb_n :
        (shannonEntropy (convPow η (mn n))).toReal -
          (4 / ((kn n : ℝ) * ε ^ 2)) * (shannonEntropy (convPow η (mn n))).toReal ≤
        (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal := by
      have h1 : (1 - 4 / ((kn n : ℝ) * ε ^ 2)) * (shannonEntropy (convPow η (mn n))).toReal ≤
          (shannonEntropy (convPow (P.map (X 0)) (kn n * M))).toReal := by
        calc (1 - 4 / ((kn n : ℝ) * ε ^ 2)) * (shannonEntropy (convPow η (mn n))).toReal
            ≤ _ * (shannonEntropy (convPow η (mn n))).toReal :=
              mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
          _ ≤ (shannonEntropy (convPow (P.map (X 0)) (kn n * M))).toReal := hdrop
      linarith
    have hcl_lo := (abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hN_low n hnl)).2
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev_up.and hev_low)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).2], by linarith [(hN n hn).1]⟩

/-- **Theorem (Entropy convergence)** (``, Section 1 & Section 4):
for partial sums `S_n = ∑_{i < n} X_i` of i.i.d. lattice random variables with finite variance
`σ²` and maximal lattice span `h > 0`,
`H(S_n) - log (√n / h) → (1 / 2) log (2 π e σ²)` as `n → ∞`. -/
theorem entropy_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n / h))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]))) := by
  have hh_pos : 0 < h := hm.pos
  set μ : ℝ := ∫ ω, X 0 ω ∂P
  let f : ℝ → ℝ := fun x ↦ h⁻¹ * x + (-h⁻¹ * μ)
  have hf_m : Measurable f := by fun_prop
  let Y : ℕ → Ω → ℝ := fun i ω ↦ f (X i ω)
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ f) (fun _ ↦ hf_m)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦ (hident i).comp hf_m
  have hY_2 : MemLp (Y 0) 2 P := (h2.const_mul h⁻¹).add (memLp_const _)
  have hY_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    have hX0_int : Integrable (X 0) P := h2.integrable one_le_two
    simp only [Y, f]
    rw [integral_add (hX0_int.const_mul h⁻¹) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  have hY_max : HasMaximalLatticeSpan (P.map (Y 0)) 1 := by
    have hmap : P.map (Y 0) = (P.map (X 0)).map f :=
      (AEMeasurable.map_map_of_aemeasurable hf_m.aemeasurable hX0_aem).symm
    rw [hmap]
    have := (hasMaximalLatticeSpan_map_affine_iff (μ := P.map (X 0)) (h := h)
      (inv_pos.2 hh_pos).ne' (-h⁻¹ * μ)).2 hm
    simpa [f, abs_of_pos (inv_pos.2 hh_pos), inv_mul_cancel₀ hh_pos.ne'] using this
  have hY_var : Var[Y 0; P] = h⁻¹ ^ 2 * Var[X 0; P] := by
    have : Y 0 = fun ω ↦ h⁻¹ * X 0 ω + (-h⁻¹ * μ) := rfl
    rw [this, variance_add_const (hX0_aem.const_mul h⁻¹).aestronglyMeasurable, variance_const_mul]
  have hvar0_pos : 0 < Var[X 0; P] := by
    have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map hX0_aem
    have := hm.variance_pos ((memLp_map_measure_iff aestronglyMeasurable_id hX0_aem).2 h2)
    rwa [variance_id_map hX0_aem] at this
  have hlimY := entropy_convergence_of_zero_mean_span_one hY_indep hY_ident hY_2 hY_mean hY_max
  rw [hY_var] at hlimY
  have hlim_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (h⁻¹ ^ 2 * Var[X 0; P])) +
      Real.log h = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) := by
    rw [show 2 * Real.pi * Real.exp 1 * (h⁻¹ ^ 2 * Var[X 0; P]) =
      (2 * Real.pi * Real.exp 1 * Var[X 0; P]) * h⁻¹ ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    ring
  rw [← hlim_eq]
  refine (hlimY.add_const (Real.log h)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) =
      (fun x ↦ h⁻¹ * x + (-(n : ℝ) * h⁻¹ * μ)) ∘ (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) := by
    ext ω
    simp only [Function.comp_apply, Y, f, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hent_eq : shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) P =
      shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P := by
    rw [shannonEntropyRV_def, shannonEntropyRV_def, hsum_eq,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS_aem,
      shannonEntropy_map_affine _ (inv_pos.2 hh_pos).ne']
  have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [hent_eq, Real.log_div hsr_pos.ne' hh_pos.ne']
  ring

end EntropyConvergenceProof

/-! ### Section 3: Discrete entropic CLT and Pinsker total-variation corollaries -/

section DiscreteEntropicCLT

private lemma hasMaximalLatticeSpan_and_memLp_stdSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∧
    HasMaximalLatticeSpan
      (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) (h / Real.sqrt n) ∧
    MemLp id 2 (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) := by
  have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hShat_aem : AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) P :=
    hS_aem.const_mul _
  refine ⟨isProb_map hShat_aem, ?_, ?_⟩
  · have hmap : P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) =
        (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map (fun x ↦ (Real.sqrt n)⁻¹ * x + 0) := by
      simpa only [Function.comp_def, add_zero] using
        (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (Real.sqrt n)⁻¹).aemeasurable
          hS_aem).symm
    rw [hmap]
    have := (hasMaximalLatticeSpan_map_affine_iff (h := h) (inv_pos.2 hsr_pos).ne' 0).2
      (hm.map_sum_range_iid hindep hident hn)
    simpa [abs_of_pos (inv_pos.2 hsr_pos), div_eq_inv_mul] using this
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hShat_aem).2
      ((memLp_finset_sum_range (fun i ↦ (hident i).memLp_iff.2 h2) n).const_mul _)

/-- **Theorem (Discrete entropic CLT)** (``, Section 1):
for i.i.d. lattice random variables `X_n` with finite variance, mean `μ`, and maximal lattice
span `h > 0`, the standardized sums `Shat_n = n^(-1/2) ∑_{i < n} X_i` satisfy
`D(n^(-1/2) ∑_{i < n} (X_i - μ)) = D(Shat_n) → 0` as `n → ∞`. -/
theorem discrete_entropic_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    (∀ n : ℕ, 1 ≤ n →
      discreteGaussianKLDiv (P.map fun ω ↦
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂P)) =
      discreteGaussianKLDiv (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)) ∧
    Tendsto (fun n : ℕ ↦
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal)
      atTop (𝓝 0) := by
  set μ : ℝ := ∫ ω, X 0 ω ∂P
  constructor
  · intro n hn
    have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hShat_aem : AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _
    obtain ⟨_, hShat_max, hShat_2⟩ :=
      hasMaximalLatticeSpan_and_memLp_stdSum hindep hident h2 hm hn
    have hshift : P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - μ)) =
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω).map
          (fun x ↦ x + (-(Real.sqrt n * μ))) := by
      have hsr_sq : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
        rw [inv_mul_eq_iff_eq_mul₀ hsr_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hcomp : (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - μ)) =
          (fun x ↦ x + (-(Real.sqrt n * μ))) ∘
            (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) := by
        ext ω
        simp only [Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        calc (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * μ)
            = (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, X i ω) + -((Real.sqrt n)⁻¹ * (n : ℝ) * μ) :=
                by ring
          _ = (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, X i ω) + -(Real.sqrt n * μ) := by
                rw [hsr_sq]
      rw [hcomp]
      exact (AEMeasurable.map_map_of_aemeasurable
        (measurable_add_const (-(Real.sqrt n * μ))).aemeasurable hShat_aem).symm
    rw [hshift, discreteGaussianKLDiv_map_add_const hShat_max hShat_2]
  · have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
    have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map hX0_aem
    have hσ2_pos : 0 < Var[X 0; P] := by
      have := hm.variance_pos ((memLp_map_measure_iff aestronglyMeasurable_id hX0_aem).2 h2)
      rwa [variance_id_map hX0_aem] at this
    set σ : ℝ := Real.sqrt Var[X 0; P]
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 hσ2_pos
    set L : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P])
    have hdef_lim : Tendsto (fun n : ℕ ↦
        L - ((shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
          Real.log (Real.sqrt n / h))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := L)).sub (entropy_convergence hindep hident h2 hm)
      simpa only [L, sub_self] using this
    have herr_lim : Tendsto (fun n : ℕ ↦
        (h / (σ * Real.sqrt n)) * (1 + h / (2 * σ * Real.sqrt n))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ ↦ h / (σ * Real.sqrt n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hinv.const_mul (h / σ)).congr fun n ↦ by ring
      have h2' : Tendsto (fun n : ℕ ↦ 1 + h / (2 * σ * Real.sqrt n)) atTop (𝓝 1) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (h / (2 * σ)))).congr
            fun n ↦ by ring
      simpa using h1.mul h2'
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
      (by simpa using hdef_lim.add herr_lim)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsol := discreteDH_bound hindep hident h2 hm hn
    have h1 := (abs_sub_le_iff.1 hsol).1
    dsimp only [L]
    linarith

/-- Extended-real (`ℝ≥0∞`) form of the discrete entropic CLT (``). -/
theorem discrete_entropic_clt_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    Tendsto (fun n : ℕ ↦
      discreteGaussianKLDiv (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω))
      atTop (𝓝 0) := by
  have hreal := (discrete_entropic_clt hindep hident h2 hm).2
  have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine hof.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨_, hShat_max, hShat_2⟩ :=
    hasMaximalLatticeSpan_and_memLp_stdSum hindep hident h2 hm hn
  exact ENNReal.ofReal_toReal (discreteGaussianKLDiv_ne_top hShat_max hShat_2)

/-- Discrete entropic CLT (``) stated directly for any non-degenerate real
lattice law (`IsRealLatticeLaw` with `0 < Var[X 0; P]`), without explicitly specifying the maximal
span `h`. -/
theorem discrete_entropic_clt_of_isRealLatticeLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hlat : IsRealLatticeLaw (P.map (X 0))) (hvar : 0 < Var[X 0; P]) :
    (∀ n : ℕ, 1 ≤ n →
      discreteGaussianKLDiv (P.map fun ω ↦
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂P)) =
      discreteGaussianKLDiv (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)) ∧
    Tendsto (fun n : ℕ ↦
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal)
      atTop (𝓝 0) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map hX0_aem
  obtain ⟨h, hm⟩ := exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_variance_pos hlat
    (by rwa [variance_id_map hX0_aem])
  exact discrete_entropic_clt hindep hident h2 hm

/-- Total-variation convergence to the quantized Gaussian (`\|\hat{S}_n - Z_n\|_{\mathrm{TV}} → 0`,
Introduction, lines 1283–1286), deduced from `discrete_entropic_clt` via Pinsker's inequality. -/
theorem tendsto_probTvDist_quantizedGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    (hsupp : ∀ᵐ ω ∂P, X 0 ω ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    Tendsto (fun n : ℕ ↦
      probTvDist
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
        (quantizedGaussianMeasure (Real.sqrt n * a) (h / Real.sqrt n)
          (Real.sqrt n * ∫ ω, X 0 ω ∂P) (Var[X 0; P]).toNNReal))
      atTop (𝓝 0) := by
  have hclt := (discrete_entropic_clt hindep hident h2 hm).2
  have hmul : Tendsto (fun n : ℕ ↦ 2⁻¹ *
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal)
      atTop (𝓝 0) := by simpa only [mul_zero] using hclt.const_mul (2⁻¹ : ℝ)
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (2⁻¹ *
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_ hsqrt_lim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hShat_aem : AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _
  set νn : Measure ℝ := P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  obtain ⟨_, hνn_max, hνn_2⟩ :=
    hasMaximalLatticeSpan_and_memLp_stdSum hindep hident h2 hm hn
  let S_lat : Set ℝ := Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)
  have hS_meas : MeasurableSet S_lat := (Set.countable_range _).measurableSet
  have hνn_supp : ∀ᵐ x ∂νn,
      x ∈ Set.range (fun k : ℤ ↦ Real.sqrt n * a + (k : ℝ) * (h / Real.sqrt n)) := by
    refine (ae_map_iff hShat_aem (Set.countable_range _).measurableSet).2 ?_
    have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ i ∈ Finset.range m, X i ω ∈ S_lat := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          have hi : ∀ᵐ ω ∂P, X m ω ∈ S_lat := by
            have h0 : ∀ᵐ x ∂(P.map (X 0)), x ∈ S_lat :=
              (ae_map_iff (hident 0).aemeasurable_fst hS_meas).2 hsupp
            rw [← (hident m).map_eq] at h0
            exact (ae_map_iff (hident m).aemeasurable_fst hS_meas).1 h0
          filter_upwards [ihm, hi] with ω h1 h2 i hi_mem
          rcases Nat.le_iff_lt_or_eq.1 (Finset.mem_range_succ_iff.1 hi_mem) with hlt | rfl
          · exact h1 i (Finset.mem_range.2 hlt)
          · exact h2
    filter_upwards [hall n] with ω hω
    choose k hk using fun i (hi : i ∈ Finset.range n) ↦ hω i hi
    refine ⟨∑ i ∈ (Finset.range n).attach, k i.1 i.2, ?_⟩
    have hsum : ∑ i ∈ Finset.range n, X i ω =
        (n : ℝ) * a + ((∑ i ∈ (Finset.range n).attach, k i.1 i.2 : ℤ) : ℝ) * h := by
      have h1 : ∑ i ∈ Finset.range n, X i ω =
          ∑ i ∈ (Finset.range n).attach, (a + (k i.1 i.2 : ℝ) * h) := by
        rw [← Finset.sum_attach (Finset.range n)]
        exact Finset.sum_congr rfl fun i _ ↦ (hk i.1 i.2).symm
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul, Int.cast_sum]
    rw [hsum, mul_add]
    have hsr_sq : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
      rw [inv_mul_eq_iff_eq_mul₀ hsr_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [← mul_assoc, hsr_sq]; ring
  have hνn_mean : ∫ x, x ∂νn = Real.sqrt n * ∫ ω, X 0 ω ∂P := by
    change ∫ x, id x ∂νn = _
    rw [integral_map hShat_aem aestronglyMeasurable_id]
    simp only [id_eq, integral_const_mul]
    rw [integral_finset_sum_range (fun i ↦ ((hident i).memLp_iff.2 h2).integrable one_le_two)]
    have hint_i : ∀ i, ∫ ω, X i ω ∂P = ∫ ω, X 0 ω ∂P := fun i ↦ (hident i).integral_eq
    simp only [hint_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsr_sq : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
      rw [inv_mul_eq_iff_eq_mul₀ hsr_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [← mul_assoc, hsr_sq]
  have hνn_var : Var[id; νn] = Var[X 0; P] := by
    have hS_eq : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i :=
      funext fun ω ↦ (Finset.sum_apply ω _ _).symm
    rw [variance_id_map hShat_aem, variance_const_mul, hS_eq,
      IndepFun.variance_sum (fun i _ ↦ (hident i).memLp_iff.2 h2)
        (fun i _ j _ hij ↦ hindep.indepFun hij)]
    have hvar_i : ∀ i, Var[X i; P] = Var[X 0; P] := fun i ↦ (hident i).variance_eq
    simp only [hvar_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  have hp := probTvDist_quantizedGaussian_le hνn_max hνn_supp hνn_2
  rwa [hνn_mean, hνn_var] at hp

/-- Repaired total-variation convergence to the continuous Gaussian (addressing the singular
discrete-vs-continuous remark on lines 1277–1282): the uniformly dithered standardized sum
`\hat{S}_n + (h / √n) U` converges in total variation to `N(√n μ, σ²)`. -/
theorem tendsto_probTvDist_dithered_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    Tendsto (fun n : ℕ ↦
      probTvDist
        ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
          uniformCenteredMeasure (h / Real.sqrt n))
        (gaussianReal (Real.sqrt n * ∫ ω, X 0 ω ∂P) (Var[X 0; P]).toNNReal))
      atTop (𝓝 0) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map hX0_aem
  have hσ2_pos : 0 < Var[X 0; P] := by
    have := hm.variance_pos ((memLp_map_measure_iff aestronglyMeasurable_id hX0_aem).2 h2)
    rwa [variance_id_map hX0_aem] at this
  set σ : ℝ := Real.sqrt Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hσ2_pos
  have hclt := (discrete_entropic_clt hindep hident h2 hm).2
  have hdith_kl_lim : Tendsto (fun n : ℕ ↦
      (gaussianKLDiv ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))).toReal) atTop (𝓝 0) := by
    have herr_lim : Tendsto (fun n : ℕ ↦
        (h / (σ * Real.sqrt n)) * (1 + 13 * h / (24 * σ * Real.sqrt n))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ ↦ h / (σ * Real.sqrt n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hinv.const_mul (h / σ)).congr fun n ↦ by ring
      have h2' : Tendsto (fun n : ℕ ↦ 1 + 13 * h / (24 * σ * Real.sqrt n)) atTop (𝓝 1) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (13 * h / (24 * σ)))).congr
            fun n ↦ by ring
      simpa using h1.mul h2'
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
      (by simpa using hclt.add herr_lim)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hdc := discretecontinuousD_bound hindep hident h2 hm hn
    linarith [(abs_sub_le_iff.1 hdc).2]
  have hgauss_kl_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt ((2⁻¹ * (Real.log (Var[X 0; P] / (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)))) +
        (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))) / Var[X 0; P] - 1)) / 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ h ^ 2 / (12 * (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (h ^ 2 / 12)).congr fun n ↦ by ring
    have hv_lim : Tendsto (fun n : ℕ ↦ Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)))
        atTop (𝓝 Var[X 0; P]) := by
      simpa using (tendsto_const_nhds (x := Var[X 0; P])).add hinv
    have h1 : Tendsto (fun n : ℕ ↦ Var[X 0; P] / (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))))
        atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := Var[X 0; P])).div hv_lim hσ2_pos.ne'
      rw [div_self hσ2_pos.ne'] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have h2' : Tendsto (fun n : ℕ ↦ (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))) / Var[X 0; P])
        atTop (𝓝 1) := by
      simpa only [div_self hσ2_pos.ne'] using hv_lim.div_const Var[X 0; P]
    have hinner : Tendsto (fun n : ℕ ↦
        (2⁻¹ * (Real.log (Var[X 0; P] / (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)))) +
          (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))) / Var[X 0; P] - 1)) / 2) atTop (𝓝 0) := by
      have := ((((h1.log one_ne_zero).add h2').sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        2⁻¹).div_const 2
      simpa only [Real.log_one, zero_add, sub_self, mul_zero, zero_div] using this
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinner
  have hdith_half : Tendsto (fun n : ℕ ↦ 2⁻¹ * (gaussianKLDiv ((P.map fun ω ↦
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
      uniformCenteredMeasure (h / Real.sqrt n))).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdith_kl_lim.const_mul (2⁻¹ : ℝ)
  have hterm1_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (2⁻¹ * (gaussianKLDiv ((P.map fun ω ↦
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))).toReal)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdith_half
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
    (by simpa only [add_zero] using hterm1_lim.add hgauss_kl_lim)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  set νn := (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
    uniformCenteredMeasure (h / Real.sqrt n)
  set mn : ℝ := Real.sqrt n * ∫ ω, X 0 ω ∂P
  set v1 : ℝ≥0 := (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))).toNNReal
  set v2 : ℝ≥0 := (Var[X 0; P]).toNNReal
  have hv1_pos : (0 : ℝ) < Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)) := by positivity
  have hv1_ne : v1 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, Real.coe_toNNReal _ hv1_pos.le]; exact hv1_pos.ne'
  have hv2_ne : v2 ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, Real.coe_toNNReal _ hσ2_pos.le]; exact hσ2_pos.ne'
  have htri : probTvDist νn (gaussianReal mn v2) ≤
      probTvDist νn (gaussianReal mn v1) +
        probTvDist (gaussianReal mn v1) (gaussianReal mn v2) := by
    have hS_aem : AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _
    have hprobShat :
        IsProbabilityMeasure (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) :=
      isProb_map hS_aem
    have _ : IsProbabilityMeasure νn := inferInstance
    rw [probTvDist_def, probTvDist_def, probTvDist_def]
    linarith [tvDist_triangle νn (gaussianReal mn v1) (gaussianReal mn v2)]
  have hbound1 := probTvDist_dithered_gaussianReal_le hindep hident h2 hm hn
  have hbound2 : probTvDist (gaussianReal mn v1) (gaussianReal mn v2) ≤
      Real.sqrt ((2⁻¹ * (Real.log (Var[X 0; P] / (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)))) +
        (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))) / Var[X 0; P] - 1)) / 2) := by
    have hp2 := probTvDist_le_sqrt_half_klDiv (klDiv_gaussianReal_ne_top (m₁ := mn) (m₂ := mn)
      hv1_ne hv2_ne)
    rw [toReal_klDiv_gaussianReal mn mn hv1_ne hv2_ne, sub_self, zero_pow two_ne_zero, add_zero,
      Real.coe_toNNReal _ hv1_pos.le, Real.coe_toNNReal _ hσ2_pos.le] at hp2
    exact hp2
  exact htri.trans (add_le_add hbound1 hbound2)

end DiscreteEntropicCLT

/-! ### Section 4: Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain instantiation of `entropy_convergence` on an i.i.d. symmetric
Bernoulli sequence (`h = 1`, `Var = 1 / 4`). -/
theorem entropy_convergence_symmBernoulli :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ symmBernoulliMeasure)
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, ω i) P).toReal -
        Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1))) := by
  intro P
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmap (i : ℕ) : P.map (X i) = symmBernoulliMeasure :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ symmBernoulliMeasure) (i := i)
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap i).trans (hmap 0).symm⟩
  have h2 : MemLp (X 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1
      (hmap 0 ▸ memLp_id_two_symmBernoulliMeasure)
  have hvar : Var[X 0; P] = 4⁻¹ := by
    rw [← variance_id_map (measurable_pi_apply 0).aemeasurable, hmap 0,
      variance_id_symmBernoulliMeasure]
  have hconv := entropy_convergence (iIndepFun_infinitePi fun _ ↦ measurable_id) hident h2
    (hmap 0 ▸ hasMaximalLatticeSpan_symmBernoulliMeasure)
  change Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n / 1))
    atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]))) at hconv
  rw [hvar, show 2 * Real.pi * Real.exp 1 * (4⁻¹ : ℝ) = 2⁻¹ * Real.pi * Real.exp 1 by ring] at hconv
  simpa [X, div_one] using hconv

/-- Concrete intended-domain instantiation of `discrete_entropic_clt` on an i.i.d. sequence with
common law `Unif{0, 2, 5}` (`h = 1`, `bernoulliPartParam = 0`), verifying that the main theorem
handles maximal-span-1 distributions with no adjacent atoms in a single step. -/
theorem discrete_entropic_clt_unifZeroTwoFive :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ unifZeroTwoFive)
    Tendsto (fun n : ℕ ↦
      (discreteGaussianKLDiv
        (P.map fun ω : ℕ → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ω i)).toReal)
      atTop (𝓝 0) := by
  intro P
  have _ : IsProbabilityMeasure unifZeroTwoFive := isProbabilityMeasure_unifZeroTwoFive
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmap (i : ℕ) : P.map (X i) = unifZeroTwoFive :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ unifZeroTwoFive) (i := i)
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap i).trans (hmap 0).symm⟩
  have h2 : MemLp (X 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1
      (hmap 0 ▸ memLp_id_two_unifZeroTwoFive)
  exact (discrete_entropic_clt (iIndepFun_infinitePi fun _ ↦ measurable_id) hident h2
    (hmap 0 ▸ hasMaximalLatticeSpan_unifZeroTwoFive)).2

end NonVacuityWitnesses

end Papers.arxiv_2106_00514
