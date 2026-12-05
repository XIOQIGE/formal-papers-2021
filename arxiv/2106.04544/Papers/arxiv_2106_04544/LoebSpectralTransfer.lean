module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2106_04544.LoebSpectral
public import Papers.arxiv_2106_04544.NonstandardHull
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
/-!
# Loeb Spectral Measure Transfer and Standard-Part Agreement

Formalizes the real and Cayley-circle standard-part maps on `*ℝ`, moment transfer between
stagewise spectral sums and Loeb integrals on the unit circle `S¹`, Stone–Weierstrass
identification of the Loeb spectral measure on `st⁻¹(E)` with the standard projection-valued
spectral measure `⟪φ, P^A(E) φ⟫` (`main.tex:400, 414`), and invariance under infinitesimal
perturbations of nearstandard states.
-/
@[expose] public section

open Filter Set Submodule TopologicalSpace MeasureTheory TauCeti
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2106_04544

universe u v

/-! ### Standard-part maps on `*ℝ` -/

section StandardPartMaps

variable {I : Type u} (U : Ultrafilter I)

/-- Real standard-part map `st : *ℝ → ℝ` (defaulting to `0` on infinite hyperreals). -/
noncomputable def stdPartReal (r : Germ U.toFilter ℝ) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, U.InfinitesimallyClose r (t : Germ U.toFilter ℝ) then h.choose else 0

theorem stdPartReal_eq_of_infinitesimallyClose {r : Germ U.toFilter ℝ} {t : ℝ}
    (ht : U.InfinitesimallyClose r (t : Germ U.toFilter ℝ)) :
    stdPartReal U r = t := by
  classical
  have hex : ∃ t' : ℝ, U.InfinitesimallyClose r (t' : Germ U.toFilter ℝ) := ⟨t, ht⟩
  rw [stdPartReal, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨g₁, hg₁, hg₁'⟩ := U.infinitesimallyClose_iff.mp hex.choose_spec
  obtain ⟨g₂, hg₂, hg₂'⟩ := U.infinitesimallyClose_iff.mp ht
  have h1 : g₁ = hex.choose := U.eq_of_mem_monadSet hg₁' (U.const_mem_monadSet _)
  have h2 : g₂ = t := U.eq_of_mem_monadSet hg₂' (U.const_mem_monadSet _)
  subst h1; subst h2
  exact U.eq_of_mem_monadSet hg₁ hg₂

theorem stdPartReal_mem_finHyperreal_iff (r : Germ U.toFilter ℝ) :
    r ∈ FinHyperreal U ↔
      U.InfinitesimallyClose r ((stdPartReal U r : ℝ) : Germ U.toFilter ℝ) := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨stdPartReal U r, h⟩⟩
  rwa [stdPartReal_eq_of_infinitesimallyClose U ht]

theorem measurable_stdPartReal :
    @Measurable (Germ U.toFilter ℝ) ℝ (loebMeasurableSpace U ℝ) _ (stdPartReal U) := by
  intro E hE
  by_cases h0 : (0 : ℝ) ∈ E
  · have hpre : (stdPartReal U) ⁻¹' E = stdPartPreimage U E ∪ (FinHyperreal U)ᶜ := by
      ext r
      rw [stdPartPreimage_def]
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hr : r ∈ FinHyperreal U
      · obtain ⟨t, ht⟩ := hr
        rw [stdPartReal_eq_of_infinitesimallyClose U ht]
        refine ⟨fun htE ↦ Or.inl ⟨t, htE, ht⟩, ?_⟩
        rintro (⟨t', ht'E, ht'⟩ | hnot)
        · have htt' : t = t' := by
            rw [← stdPartReal_eq_of_infinitesimallyClose U ht,
              ← stdPartReal_eq_of_infinitesimallyClose U ht']
          exact htt' ▸ ht'E
        · exact False.elim (hnot ⟨t, ht⟩)
      · classical
        have hnot_ex : ¬ ∃ t : ℝ, U.InfinitesimallyClose r (t : Germ U.toFilter ℝ) := hr
        dsimp only [stdPartReal]
        rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hnot_ex h)]
        refine ⟨fun _ ↦ Or.inr hr, fun _ ↦ h0⟩
    rw [hpre, ← stdPartPreimage_univ]
    exact (measurableSet_stdPartPreimage U hE).union
      (measurableSet_stdPartPreimage_of_isClosed U isClosed_univ).compl
  · have hpre : (stdPartReal U) ⁻¹' E = stdPartPreimage U E := by
      ext r
      rw [stdPartPreimage_def]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases hr : r ∈ FinHyperreal U
      · obtain ⟨t, ht⟩ := hr
        rw [stdPartReal_eq_of_infinitesimallyClose U ht]
        refine ⟨fun htE ↦ ⟨t, htE, ht⟩, ?_⟩
        rintro ⟨t', ht'E, ht'⟩
        have htt' : t = t' := by
          rw [← stdPartReal_eq_of_infinitesimallyClose U ht,
            ← stdPartReal_eq_of_infinitesimallyClose U ht']
        exact htt' ▸ ht'E
      · classical
        have hnot_ex : ¬ ∃ t : ℝ, U.InfinitesimallyClose r (t : Germ U.toFilter ℝ) := hr
        dsimp only [stdPartReal]
        rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hnot_ex h)]
        refine ⟨fun h1 ↦ False.elim (h0 h1),
          fun ⟨t', _, ht'⟩ ↦ False.elim (hr ⟨t', ht'⟩)⟩
    rw [hpre]
    exact measurableSet_stdPartPreimage U hE

/-- Cayley map `ℝ → S¹` sending `t ↦ (t - i) / (t + i)`. -/
noncomputable def cayleySphere (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨LinearPMap.cayleyMap t, mem_sphere_zero_iff_norm.2 (LinearPMap.norm_cayleyMap t)⟩

/-- Extended Cayley standard-part map `*ℝ → S¹`, sending infinite hyperreals to `1 ∈ S¹`. -/
noncomputable def stdPartCayley (r : Germ U.toFilter ℝ) : Metric.sphere (0 : ℂ) 1 := by
  classical
  exact if r ∈ FinHyperreal U then cayleySphere (stdPartReal U r) else ⟨1, by simp⟩

theorem measurable_stdPartCayley :
    @Measurable (Germ U.toFilter ℝ) (Metric.sphere (0 : ℂ) 1)
      (loebMeasurableSpace U ℝ) _ (stdPartCayley U) := by
  classical
  have hpiece : stdPartCayley U =
      Set.piecewise (FinHyperreal U) (fun r ↦ cayleySphere (stdPartReal U r))
        (fun _ ↦ (⟨1, by simp⟩ : Metric.sphere (0 : ℂ) 1)) := by
    ext r
    simp [stdPartCayley, Set.piecewise]
  rw [hpiece]
  have hfin_meas : MeasurableSet[loebMeasurableSpace U ℝ] (FinHyperreal U) := by
    rw [← stdPartPreimage_univ]
    exact measurableSet_stdPartPreimage_of_isClosed U isClosed_univ
  have hcs : Continuous cayleySphere := LinearPMap.continuous_cayleyMap.subtype_mk _
  exact Measurable.piecewise hfin_meas (hcs.measurable.comp (measurable_stdPartReal U))
    measurable_const

theorem cayleyMap_infinitesimallyClose_stdPartCayley (r : Germ U.toFilter ℝ) :
    U.InfinitesimallyClose ((fun i ↦ LinearPMap.cayleyMap (Quot.out r i)) : Germ U.toFilter ℂ)
      (((stdPartCayley U r : Metric.sphere (0 : ℂ) 1) : ℂ) : Germ U.toFilter ℂ) := by
  classical
  by_cases hr : r ∈ FinHyperreal U
  · dsimp only [stdPartCayley]
    split_ifs
    dsimp only [cayleySphere]
    have hclose := (stdPartReal_mem_finHyperreal_iff U r).mp hr
    obtain ⟨g, hg1, hg2⟩ := U.infinitesimallyClose_iff.mp hclose
    have hgt : g = stdPartReal U r := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet _)
    subst hgt
    have hg1' :
        ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) ∈ U.monadSet (stdPartReal U r) := by
      rwa [show ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) = r from Quot.out_eq r]
    rw [U.coe_mem_monadSet_iff_tendsto_nhds] at hg1'
    have htend : Tendsto (fun i ↦ LinearPMap.cayleyMap (Quot.out r i)) U.toFilter
        (𝓝 (LinearPMap.cayleyMap (stdPartReal U r))) :=
      (LinearPMap.continuous_cayleyMap.tendsto _).comp hg1'
    rw [U.infinitesimallyClose_iff]
    refine ⟨LinearPMap.cayleyMap (stdPartReal U r), ?_, U.const_mem_monadSet _⟩
    rwa [U.coe_mem_monadSet_iff_tendsto_nhds]
  · dsimp only [stdPartCayley]
    split_ifs
    rw [U.infinitesimallyClose_iff]
    refine ⟨(1 : ℂ), ?_, U.const_mem_monadSet (1 : ℂ)⟩
    rw [U.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
    have hlarge : ∀ᶠ i in U.toFilter, (N : ℝ) < |Quot.out r i| := by
      by_contra hnot
      have hle : ∀ᶠ i in U.toFilter, Quot.out r i ∈ Set.Icc (-(N : ℝ)) N := by
        have h1 : ∀ᶠ i in U.toFilter, ¬ ((N : ℝ) < |Quot.out r i|) :=
          U.frequently_iff_eventually.mp (Filter.not_eventually.mp hnot)
        exact h1.mono fun _ hi ↦ abs_le.mp (not_lt.mp hi)
      obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds
        (U.map (Quot.out r)) (Filter.le_principal_iff.mpr hle)
      apply hr
      refine ⟨t, ?_⟩
      rw [U.infinitesimallyClose_iff]
      refine ⟨t, ?_, U.const_mem_monadSet t⟩
      have hr_rep : ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) = r := Quot.out_eq r
      rw [← hr_rep, U.coe_mem_monadSet_iff_tendsto_nhds]
      exact ht
    filter_upwards [hlarge] with i hi
    rw [dist_eq_norm, LinearPMap.cayleyMap_def]
    have hdenom_ne : ((Quot.out r i : ℝ) : ℂ) + Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have hdiff : (((Quot.out r i : ℝ) : ℂ) - Complex.I) /
        (((Quot.out r i : ℝ) : ℂ) + Complex.I) - 1 =
        (-2 * Complex.I) / (((Quot.out r i : ℝ) : ℂ) + Complex.I) := by
      field_simp [hdenom_ne]
      ring
    rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hre_le : |Quot.out r i| ≤ ‖((Quot.out r i : ℝ) : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_re_le_norm (((Quot.out r i : ℝ) : ℂ) + Complex.I)
    have hdenom_pos : 0 < ‖((Quot.out r i : ℝ) : ℂ) + Complex.I‖ :=
      lt_of_lt_of_le (lt_trans hN_pos hi) hre_le
    calc 2 / ‖((Quot.out r i : ℝ) : ℂ) + Complex.I‖
        ≤ 2 / |Quot.out r i| := div_le_div_of_nonneg_left (by norm_num) (lt_trans hN_pos hi) hre_le
      _ < 2 / (N : ℝ) := div_lt_div_of_pos_left (by norm_num) hN_pos hi
      _ < ε := by
          rw [div_lt_iff₀ hN_pos]
          have : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          linarith

end StandardPartMaps

/-! ### Loeb spectral measure and moment transfer -/

section LoebSpectralAgreement

variable {I : Type u} {U : Ultrafilter I} {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma vecGermRep_coe {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    (vecGermRep x : Germ U.toFilter H) = x.1 :=
  Quot.out_eq x.1

private lemma vecGermRep_mem {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, vecGermRep x i ∈ H_hyp.stage i := by
  have h1 := x.2.1
  rwa [← vecGermRep_coe x, HyperfiniteSubspace.internalMem_coe] at h1

private lemma vecGermRep_fin {H_hyp : HyperfiniteSubspace U H} (x : finSubmodule H_hyp) :
    IsFiniteNorm U (vecGermRep x : Germ U.toFilter H) :=
  (vecGermRep_coe x).symm ▸ x.2.2

private lemma stageSpectralWeight_sub_abs_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (v₁ v₂ : V) (S : Set ℝ) :
    |stageSpectralWeight T v₁ S - stageSpectralWeight T v₂ S| ≤
      ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
  classical
  have : FiniteDimensional ℂ V := hfd
  rw [stageSpectralWeight_def, stageSpectralWeight_def]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
  let n := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin n) ℂ V := hsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin n,
      |‖b.repr v₁ k‖ ^ 2 - ‖b.repr v₂ k‖ ^ 2| ≤
        ‖b.repr (v₁ - v₂) k‖ * (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) := by
    intro k
    have hdiff : ‖b.repr v₁ k‖ ^ 2 - ‖b.repr v₂ k‖ ^ 2 =
        (‖b.repr v₁ k‖ - ‖b.repr v₂ k‖) * (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      map_sub, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun k ↦ ‖b.repr (v₁ - v₂) k‖) (fun k ↦ ‖b.repr v₁ k‖ + ‖b.repr v₂ k‖)
  have hnorm1 : √(∑ k : Fin n, ‖b.repr (v₁ - v₂) k‖ ^ 2) = ‖v₁ - v₂‖ := by
    have hsq : ∑ k : Fin n, ‖b.repr (v₁ - v₂) k‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
      rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm2 : √(∑ k : Fin n, (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) ^ 2) ≤ ‖v₁‖ + ‖v₂‖ := by
    have h1 : ∑ k : Fin n, ‖b.repr v₁ k‖ ^ 2 = ‖v₁‖ ^ 2 := by
      rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
    have h2 : ∑ k : Fin n, ‖b.repr v₂ k‖ ^ 2 = ‖v₂‖ ^ 2 := by
      rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
    have hcross := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun k ↦ ‖b.repr v₁ k‖) (fun k ↦ ‖b.repr v₂ k‖)
    rw [h1, h2, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcross
    have hsq_le : ∑ k : Fin n, (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) ^ 2 ≤ (‖v₁‖ + ‖v₂‖) ^ 2 := by
      have hexp : ∑ k : Fin n, (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) ^ 2 =
          (∑ k : Fin n, ‖b.repr v₁ k‖ ^ 2) +
          2 * (∑ k : Fin n, ‖b.repr v₁ k‖ * ‖b.repr v₂ k‖) +
          (∑ k : Fin n, ‖b.repr v₂ k‖ ^ 2) := by
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, h1, h2]
      nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), hsq_le⟩)
  calc |∑ k ∈ Finset.univ.filter (fun k ↦ ev k ∈ S),
          (‖b.repr v₁ k‖ ^ 2 - ‖b.repr v₂ k‖ ^ 2)|
      ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ev k ∈ S),
          |‖b.repr v₁ k‖ ^ 2 - ‖b.repr v₂ k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |‖b.repr v₁ k‖ ^ 2 - ‖b.repr v₂ k‖ ^ 2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ k : Fin n, ‖b.repr (v₁ - v₂) k‖ * (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ ≤ √(∑ k : Fin n, ‖b.repr (v₁ - v₂) k‖ ^ 2) *
          √(∑ k : Fin n, (‖b.repr v₁ k‖ + ‖b.repr v₂ k‖) ^ 2) := hcs
    _ ≤ ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
        rw [hnorm1]
        exact mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg _)

private lemma internalRealContent_ext {c₁ c₂ : InternalRealContent U ℝ}
    (h : ∀ S : Set (Germ U.toFilter ℝ), c₁.val S = c₂.val S) : c₁ = c₂ := by
  cases c₁ with
  | mk v₁ _ _ _ =>
    cases c₂ with
    | mk v₂ _ _ _ =>
      have hv : v₁ = v₂ := funext h
      subst hv
      rfl

/-- Two finite-norm internal vectors representing the same element of `NonstandardHull H_hyp`
induce the exact same Loeb spectral measure. -/
theorem loebSpectralMeasure_eq_of_toHull_eq
    (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp)
    {ψ₁ ψ₂ : finSubmodule H_hyp} (h : toHull H_hyp ψ₁ = toHull H_hyp ψ₂) :
    loebSpectralMeasure hU B ψ₁ = loebSpectralMeasure hU B ψ₂ := by
  classical
  suffices hval : ∀ S : Set (Germ U.toFilter ℝ),
      (internalSpectralContent B ψ₁).val S = (internalSpectralContent B ψ₂).val S by
    rw [loebSpectralMeasure_def, loebSpectralMeasure_def, internalRealContent_ext hval]
  intro S
  rw [internalSpectralContent_val, internalSpectralContent_val]
  by_cases hS : S ∈ InternalSubsetAlgebra U ℝ
  · rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_left_of_eq_true (eq_true hS)]
    rw [← sub_eq_zero, ← (toHull H_hyp).map_sub, toHull_eq_zero_iff] at h
    change IsInfinitesimalNorm U (ψ₁ - ψ₂).1 at h
    have hout_sub : ((Quot.out (ψ₁ - ψ₂).1 : I → H) : Germ U.toFilter H) = (ψ₁ - ψ₂).1 :=
      Quot.out_eq _
    have hdiff_tend :
        Tendsto (fun i ↦ ‖vecGermRep ψ₁ i - vecGermRep ψ₂ i‖) U.toFilter (𝓝 0) := by
      have hsub_rep : ∀ᶠ i in U.toFilter,
          Quot.out (ψ₁ - ψ₂).1 i = vecGermRep ψ₁ i - vecGermRep ψ₂ i := by
        refine Germ.coe_eq.mp ?_
        rw [hout_sub]
        have hout₁ : ((vecGermRep ψ₁ : I → H) : Germ U.toFilter H) = ψ₁.1 := Quot.out_eq _
        have hout₂ : ((vecGermRep ψ₂ : I → H) : Germ U.toFilter H) = ψ₂.1 := Quot.out_eq _
        change ψ₁.1 - ψ₂.1 =
          ((fun i ↦ vecGermRep ψ₁ i - vecGermRep ψ₂ i) : Germ U.toFilter H)
        rw [← hout₁, ← hout₂]
        rfl
      rw [← hout_sub, isInfinitesimalNorm_coe] at h
      exact h.congr' (hsub_rep.mono fun _ hi ↦ congrArg norm hi)
    obtain ⟨M₁, hM₁⟩ := vecGermRep_fin ψ₁
    obtain ⟨M₂, hM₂⟩ := vecGermRep_fin ψ₂
    have hmem₁ := vecGermRep_mem ψ₁
    have hmem₂ := vecGermRep_mem ψ₂
    let f₁ : I → ℝ := fun i ↦
      if hv : vecGermRep ψ₁ i ∈ H_hyp.stage i then
        stageSpectralWeight (B.op i) ⟨vecGermRep ψ₁ i, hv⟩ (intSetRep hS.choose i)
      else 0
    let f₂ : I → ℝ := fun i ↦
      if hv : vecGermRep ψ₂ i ∈ H_hyp.stage i then
        stageSpectralWeight (B.op i) ⟨vecGermRep ψ₂ i, hv⟩ (intSetRep hS.choose i)
      else 0
    have hf₁_lim : Tendsto f₁ U.toFilter (𝓝 (limUnder U.toFilter f₁)) := by
      have hbd : ∀ᶠ i in U.toFilter, f₁ i ∈ Set.Icc (0 : ℝ) (max M₁ 0 ^ 2) := by
        filter_upwards [hmem₁, hM₁] with i hvi hnorm
        simp only [f₁, hvi, ↓reduceDIte, Set.mem_Icc]
        exact ⟨stageSpectralWeight_nonneg _ _ _, (stageSpectralWeight_le_norm_sq _ _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (le_max_left M₁ 0)) 2)⟩
      obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds
        (U.map f₁) (Filter.le_principal_iff.mpr hbd)
      exact tendsto_nhds_limUnder ⟨r, hr⟩
    have hf₂_lim : Tendsto f₂ U.toFilter (𝓝 (limUnder U.toFilter f₂)) := by
      have hbd : ∀ᶠ i in U.toFilter, f₂ i ∈ Set.Icc (0 : ℝ) (max M₂ 0 ^ 2) := by
        filter_upwards [hmem₂, hM₂] with i hvi hnorm
        simp only [f₂, hvi, ↓reduceDIte, Set.mem_Icc]
        exact ⟨stageSpectralWeight_nonneg _ _ _, (stageSpectralWeight_le_norm_sq _ _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (le_max_left M₂ 0)) 2)⟩
      obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds
        (U.map f₂) (Filter.le_principal_iff.mpr hbd)
      exact tendsto_nhds_limUnder ⟨r, hr⟩
    have hsub0 : Tendsto (fun i ↦ f₁ i - f₂ i) U.toFilter (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hdiff_tend.mul_const (max M₁ 0 + max M₂ 0))
      filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
        hmem₁, hmem₂, hM₁, hM₂] with i hfd hsym hv₁ hv₂ hn₁ hn₂
      simp only [f₁, f₂, hv₁, hv₂, ↓reduceDIte, Real.norm_eq_abs]
      refine (stageSpectralWeight_sub_abs_le hfd hsym _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hn₁.trans (le_max_left M₁ 0)) (hn₂.trans (le_max_left M₂ 0)))
        (norm_nonneg _)
    exact tendsto_nhds_unique hf₁_lim (by simpa using hf₂_lim.add hsub0)
  · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hS h),
      dite_eq_right_iff.mpr fun h ↦ False.elim (hS h)]

/-- Stagewise spectral sum `∑_k g(λ_k) |⟪b_k, v⟫|^2` for a finite-dimensional symmetric
endomorphism `T : V →ₗ[ℂ] V`. -/
noncomputable def stageSpectralSum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) (v : V) (g : ℝ → ℂ) : ℂ := by
  classical
  exact if h : FiniteDimensional ℂ V ∧ T.IsSymmetric then
    have : FiniteDimensional ℂ V := h.1
    let n := Module.finrank ℂ V
    let b : OrthonormalBasis (Fin n) ℂ V := h.2.eigenvectorBasis rfl
    ∑ k : Fin n, g (h.2.eigenvalues rfl k) * ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ)
  else 0

private lemma stageResolventNegI_apply_eigenvector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (w : V) :
    stageResolventNegI T w =
      ∑ j : Fin (Module.finrank ℂ V),
        ((-Complex.I - (hsym.eigenvalues rfl j : ℂ))⁻¹ *
          (hsym.eigenvectorBasis rfl).repr w j) • (hsym.eigenvectorBasis rfl) j := by
  classical
  rw [stageResolventNegI_def, dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]

theorem stageResolventNegI_pow_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V) (hsym : T.IsSymmetric) (p : ℕ) (v : V) :
    (stageResolventNegI T ^ p) v =
      ∑ k : Fin (Module.finrank ℂ V),
        (((-Complex.I - (hsym.eigenvalues rfl k : ℂ))⁻¹) ^ p *
          (hsym.eigenvectorBasis rfl).repr v k) • (hsym.eigenvectorBasis rfl) k := by
  classical
  induction p with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul]
    exact ((hsym.eigenvectorBasis rfl).sum_repr v).symm
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, stageResolventNegI_apply_eigenvector hfd hsym]
    set b := hsym.eigenvectorBasis rfl
    set ev := hsym.eigenvalues rfl
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    have hofLp : (∑ x : Fin (Module.finrank ℂ V),
        b.repr ((((-Complex.I - (ev x : ℂ))⁻¹) ^ p * b.repr v x) • b x)).ofLp j =
        ∑ x : Fin (Module.finrank ℂ V),
          (b.repr ((((-Complex.I - (ev x : ℂ))⁻¹) ^ p * b.repr v x) • b x)).ofLp j := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hofLp]
    have hcoord : (∑ k : Fin (Module.finrank ℂ V),
        b.repr ((((-Complex.I - (ev k : ℂ))⁻¹) ^ p * b.repr v k) • b k) j) =
        ((-Complex.I - (ev j : ℂ))⁻¹) ^ p * b.repr v j := by
      rw [Finset.sum_eq_single j]
      · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
      · intro k _ hkj
        simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hkj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    have hfactor : ((-Complex.I - (ev j : ℂ))⁻¹ *
        ∑ k : Fin (Module.finrank ℂ V),
          b.repr ((((-Complex.I - (ev k : ℂ))⁻¹) ^ p * b.repr v k) • b k) j) =
        ((-Complex.I - (ev j : ℂ))⁻¹) ^ (p + 1) * b.repr v j := by
      rw [hcoord, ← mul_assoc, ← pow_succ']
    exact congrArg (fun c : ℂ ↦ c • b j) hfactor

theorem stageSpectralSum_cayleyMap_pow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (p : ℕ) (v : V) :
    stageSpectralSum T v (fun t ↦ LinearPMap.cayleyMap t ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : ℂ) * (2 * Complex.I) ^ j * ⟪v, (stageResolventNegI T ^ j) v⟫_ℂ := by
  classical
  have : FiniteDimensional ℂ V := hfd
  dsimp only [stageSpectralSum]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
  let n := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin n) ℂ V := hsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  have hinner : ∀ j : ℕ, ⟪v, (stageResolventNegI T ^ j) v⟫_ℂ =
      ∑ k : Fin n, ((-Complex.I - (ev k : ℂ))⁻¹) ^ j * ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [stageResolventNegI_pow_apply hfd hsym j v, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrepr : b.repr v k = ⟪b k, v⟫_ℂ := b.repr_apply_apply v k
    rw [inner_smul_right, hrepr, ← inner_conj_symm v (b k)]
    have hmul : ⟪b k, v⟫_ℂ * starRingEnd ℂ ⟪b k, v⟫_ℂ = ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc ((-Complex.I - (ev k : ℂ))⁻¹) ^ j * ⟪b k, v⟫_ℂ * starRingEnd ℂ ⟪b k, v⟫_ℂ
        = ((-Complex.I - (ev k : ℂ))⁻¹) ^ j * (⟪b k, v⟫_ℂ * starRingEnd ℂ ⟪b k, v⟫_ℂ) := by ring
      _ = ((-Complex.I - (ev k : ℂ))⁻¹) ^ j * ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearPMap.cayleyMap_eq_one_add, add_comm (1 : ℂ),
    (Commute.one_right _).add_pow p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, mul_pow]
  simp only [n, b, ev]
  ring

/-- Stagewise representative of the `p`-th power of the internal resolvent `(B - (-i)I)⁻¹`. -/
noncomputable def stageResolventPowFun {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : ℕ) (x : finSubmodule H_hyp) : I → H := by
  classical
  exact fun i ↦ if h : vecGermRep x i ∈ H_hyp.stage i then
    (((stageResolventNegI (B.op i) ^ p) ⟨vecGermRep x i, h⟩) : H) else 0

private lemma norm_stageResolventNegI_pow_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (p : ℕ) (v : V) :
    ‖(stageResolventNegI T ^ p) v‖ ≤ ‖v‖ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_stageResolventNegI_le hfd hsym _).trans ih

private lemma stageResolventPowFun_mem {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : ℕ) (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, stageResolventPowFun B p x i ∈ H_hyp.stage i := by
  classical
  filter_upwards [vecGermRep_mem x] with i hxi
  simp only [stageResolventPowFun, hxi, ↓reduceDIte]
  exact ((stageResolventNegI (B.op i) ^ p) ⟨vecGermRep x i, hxi⟩).2

private lemma stageResolventPowFun_norm_le {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : ℕ) (x : finSubmodule H_hyp) :
    ∀ᶠ i in U.toFilter, ‖stageResolventPowFun B p x i‖ ≤ ‖vecGermRep x i‖ := by
  classical
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
    vecGermRep_mem x] with i hfd hsym hxi
  simp only [stageResolventPowFun, hxi, ↓reduceDIte]
  exact norm_stageResolventNegI_pow_le hfd hsym p ⟨vecGermRep x i, hxi⟩

/-- Action of the `p`-th power of the internal resolvent `(B - (-i)I)⁻¹` on `finSubmodule H_hyp`. -/
noncomputable def stageResolventPowFin {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : ℕ) (x : finSubmodule H_hyp) : finSubmodule H_hyp where
  val := (stageResolventPowFun B p x : Germ U.toFilter H)
  property := by
    refine ⟨stageResolventPowFun_mem B p x, ?_⟩
    obtain ⟨Mx, hMx⟩ := vecGermRep_fin x
    refine ⟨max Mx 0, ?_⟩
    filter_upwards [stageResolventPowFun_norm_le B p x, hMx] with i hle hnorm
    exact hle.trans (hnorm.trans (le_max_left Mx 0))

theorem InternalSelfAdjointOp.hullResolventNegI_pow_toHull {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (p : ℕ) (x : finSubmodule H_hyp) :
    (B.hullResolventNegI ^ p) (toHull H_hyp x) = toHull H_hyp (stageResolventPowFin B p x) := by
  classical
  induction p with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    congr 1
    apply Subtype.ext
    rw [← vecGermRep_coe x]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [vecGermRep_mem x] with i hxi
    simp only [stageResolventPowFun, hxi, ↓reduceDIte, pow_zero, one_apply_eq_self]
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, B.hullResolventNegI_toHull]
    congr 1
    apply Subtype.ext
    refine Germ.coe_eq.mpr ?_
    have hrep_p : ∀ᶠ i in U.toFilter,
        vecGermRep (stageResolventPowFin B p x) i = stageResolventPowFun B p x i :=
      Germ.coe_eq.mp (vecGermRep_coe (stageResolventPowFin B p x))
    filter_upwards [vecGermRep_mem x, vecGermRep_mem (stageResolventPowFin B p x), hrep_p] with
      i hxi hpi hrepi
    have hpi' : finRep (stageResolventPowFin B p x) i ∈ H_hyp.stage i := hpi
    rw [stageResolventFun_def]
    simp only [stageResolventPowFun, hxi, hpi', ↓reduceDIte]
    have hsub : (⟨finRep (stageResolventPowFin B p x) i, hpi'⟩ : H_hyp.stage i) =
        (stageResolventNegI (B.op i) ^ p) ⟨vecGermRep x i, hxi⟩ := by
      apply Subtype.ext
      change vecGermRep (stageResolventPowFin B p x) i = _
      rw [hrepi]
      simp only [stageResolventPowFun, hxi, ↓reduceDIte]
    rw [hsub, pow_succ', mul_apply_eq_comp]

theorem InternalSelfAdjointOp.hullResolventNegI_pow_hullEmbed_eq [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hExt : B.IsHullExtensionOf hM_dense hadapt A) (p : ℕ) (u : H) :
    (B.hullResolventNegI ^ p) (hullEmbed H_hyp hM_dense hadapt u) =
      hullEmbed H_hyp hM_dense hadapt ((A.resolvent (-Complex.I) ^ p) u) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih,
      B.hullResolventNegI_hullEmbed_eq hA hExt, pow_succ', mul_apply_eq_comp]

private lemma stageSpectralSum_pow_sub_approx_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (p : ℕ) (v : V) {m : ℕ}
    {fz : Fin m → Metric.sphere (0 : ℂ) 1} {T_real : Fin m → Set ℝ}
    (hpart : ∀ t : ℝ, ∃! j : Fin m, t ∈ T_real j) {ε : ℝ}
    (hdist : ∀ (j : Fin m) (t : ℝ), t ∈ T_real j →
      ‖(LinearPMap.cayleyMap t) ^ p - (fz j : ℂ) ^ p‖ ≤ ε) :
    ‖(∑ j : Fin m, ((fz j : ℂ) ^ p) * ((stageSpectralWeight T v (T_real j) : ℝ) : ℂ)) -
      stageSpectralSum T v (fun t ↦ LinearPMap.cayleyMap t ^ p)‖ ≤ ε * ‖v‖ ^ 2 := by
  classical
  have : FiniteDimensional ℂ V := hfd
  simp_rw [stageSpectralWeight_def]
  simp only [stageSpectralSum, hfd, hsym, and_self, ↓reduceDIte]
  let n := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin n) ℂ V := hsym.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  have hsum_j :
      (∑ j : Fin m, ((fz j : ℂ) ^ p) *
        ((∑ k ∈ Finset.univ.filter (fun k ↦ ev k ∈ T_real j), ‖b.repr v k‖ ^ 2 : ℝ) : ℂ)) =
      ∑ k : Fin n,
        (∑ j : Fin m, if ev k ∈ T_real j then (fz j : ℂ) ^ p else 0) *
          ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_j, ← Finset.sum_sub_distrib]
  have hv_sq : ∑ k : Fin n, ‖b.repr v k‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm_eq : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map]
    rw [← hnorm_eq, PiLp.norm_sq_eq_of_L2]
  calc ‖∑ k : Fin n, ((∑ j : Fin m, if ev k ∈ T_real j then (fz j : ℂ) ^ p else 0) *
          ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ) -
          (LinearPMap.cayleyMap (ev k) ^ p) * ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ∑ k : Fin n, ‖((∑ j : Fin m, if ev k ∈ T_real j then (fz j : ℂ) ^ p else 0) -
          LinearPMap.cayleyMap (ev k) ^ p) * ((‖b.repr v k‖ ^ 2 : ℝ) : ℂ)‖ := by
          simpa only [sub_mul] using norm_sum_le _ _
    _ ≤ ∑ k : Fin n, ε * ‖b.repr v k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          obtain ⟨j₀, hj₀, huniq⟩ := hpart (ev k)
          have hpick :
              (∑ j : Fin m, if ev k ∈ T_real j then (fz j : ℂ) ^ p else 0) = (fz j₀ : ℂ) ^ p := by
            rw [Finset.sum_eq_single j₀]
            · simp [hj₀]
            · intro j _ hne
              have hnot : ev k ∉ T_real j := fun hj ↦ hne (huniq j hj)
              simp [hnot]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
          rw [hpick, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hdist j₀ (ev k) hj₀) (sq_nonneg _)
    _ = ε * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hv_sq]

/-- Loeb integral of `(stdPartCayley U r) ^ p` against `loebSpectralMeasure hU B ψ` equals the
ultralimit of the internal spectral sums of `LinearPMap.cayleyMap t ^ p`. -/
theorem integral_stdPartCayley_pow_loebSpectralMeasure
    {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} (B : InternalSelfAdjointOp H_hyp)
    (ψ : finSubmodule H_hyp) (p : ℕ) :
    ∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂(loebSpectralMeasure hU B ψ) =
      limUnder U.toFilter fun i ↦
        by classical
        exact if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
          stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
        else 0 := by
  classical
  let μ := loebSpectralMeasure hU B ψ
  let L := limUnder U.toFilter fun i ↦
    if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
      stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
    else 0
  have hμ_univ : μ Set.univ = ENNReal.ofReal (‖toHull H_hyp ψ‖ ^ 2) :=
    loebSpectralMeasure_univ hU B ψ
  have hfin_μ : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  suffices hbound : ∀ ε : ℝ, 0 < ε →
      ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) - L‖ ≤ 4 * ε * ‖toHull H_hyp ψ‖ ^ 2 by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have hden : 0 < 4 * (‖toHull H_hyp ψ‖ ^ 2 + 1) := by positivity
    have hε : 0 < δ / (4 * (‖toHull H_hyp ψ‖ ^ 2 + 1)) := div_pos hδ hden
    refine (hbound _ hε).trans ?_
    have hmul : 4 * (δ / (4 * (‖toHull H_hyp ψ‖ ^ 2 + 1))) * ‖toHull H_hyp ψ‖ ^ 2 =
        δ * (‖toHull H_hyp ψ‖ ^ 2 / (‖toHull H_hyp ψ‖ ^ 2 + 1)) := by
      have hne : (‖toHull H_hyp ψ‖ ^ 2 + 1) ≠ 0 := by positivity
      field_simp
    rw [hmul]
    have hfrac : ‖toHull H_hyp ψ‖ ^ 2 / (‖toHull H_hyp ψ‖ ^ 2 + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  intro ε hε
  let S1 := Metric.sphere (0 : ℂ) 1
  have hpow_unif : UniformContinuous fun z : S1 ↦ (z : ℂ) ^ p :=
    (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)).uniformContinuous_of_continuous
      (continuous_subtype_val.pow p)
  rw [Metric.uniformContinuous_iff] at hpow_unif
  obtain ⟨δ, hδ_pos, hδ_pow⟩ := hpow_unif (ε / 2) (half_pos hε)
  have hS1_comp : IsCompact (Set.univ : Set S1) := isCompact_univ
  obtain ⟨t, ht⟩ := hS1_comp.elim_nhds_subcover (fun z : S1 ↦ Metric.ball z (δ / 2))
    (fun z _ ↦ Metric.ball_mem_nhds z (half_pos hδ_pos))
  let m := t.card
  let fz : Fin m → S1 := fun k ↦ (t.equivFin.symm k).1
  have hcover_S1 : ∀ w : S1, ∃ k : Fin m, dist (w : ℂ) (fz k : ℂ) < δ / 2 := by
    intro w
    obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ w))
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
    simpa [fz, Subtype.dist_eq] using hwz
  let W : Fin m → Set S1 := fun k ↦
    {w : S1 | dist (w : ℂ) (fz k : ℂ) < δ / 2 ∧
      ∀ j : Fin m, j < k → ¬ (dist (w : ℂ) (fz j : ℂ) < δ / 2)}
  have hW_meas : ∀ k : Fin m, MeasurableSet (W k) := by
    intro k
    have h1 : MeasurableSet {w : S1 | dist (w : ℂ) (fz k : ℂ) < δ / 2} :=
      (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
    have h2 : MeasurableSet
        (⋂ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < k),
          {w : S1 | ¬ (dist (w : ℂ) (fz j : ℂ) < δ / 2)}) :=
      Finset.measurableSet_biInter _ fun j _ ↦
        (isOpen_lt (continuous_subtype_val.dist continuous_const)
          continuous_const).measurableSet.compl
    convert h1.inter h2 using 1
    ext w; simp [W]
  have hW_part : ∀ w : S1, ∃! k : Fin m, w ∈ W k := by
    intro w
    let S_w := Finset.univ.filter (fun k : Fin m ↦ dist (w : ℂ) (fz k : ℂ) < δ / 2)
    have hSw_ne : S_w.Nonempty := by
      obtain ⟨k, hk⟩ := hcover_S1 w
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ := S_w.min' hSw_ne
    have hk₀_mem := Finset.mem_filter.mp (S_w.min'_mem hSw_ne)
    refine ⟨k₀, ⟨hk₀_mem.2, fun j hj hdj ↦ ?_⟩, fun k hk ↦ ?_⟩
    · exact not_lt_of_ge (S_w.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)) hj
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (S_w.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1⟩)) hlt
      · exact (hk.2 k₀ hgt) hk₀_mem.2
  let T_real : Fin m → Set ℝ := fun k ↦
    {r : ℝ | dist (LinearPMap.cayleyMap r) (fz k : ℂ) < δ ∧
      ∀ j : Fin m, j < k → ¬ (dist (LinearPMap.cayleyMap r) (fz j : ℂ) < δ)}
  have hT_part : ∀ r : ℝ, ∃! k : Fin m, r ∈ T_real k := by
    intro r
    let S_r := Finset.univ.filter (fun k : Fin m ↦ dist (LinearPMap.cayleyMap r) (fz k : ℂ) < δ)
    have hSr_ne : S_r.Nonempty := by
      obtain ⟨k, hk⟩ := hcover_S1 (cayleySphere r)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans (half_lt_self hδ_pos)⟩⟩
    let k₀ := S_r.min' hSr_ne
    have hk₀_mem := Finset.mem_filter.mp (S_r.min'_mem hSr_ne)
    refine ⟨k₀, ⟨hk₀_mem.2, fun j hj hdj ↦ ?_⟩, fun k hk ↦ ?_⟩
    · exact not_lt_of_ge (S_r.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)) hj
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (S_r.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1⟩)) hlt
      · exact (hk.2 k₀ hgt) hk₀_mem.2
  let A : Fin m → Set (Germ U.toFilter ℝ) := fun k ↦ (stdPartCayley U) ⁻¹' W k
  let D_int : Fin m → U.InternalSet ℝ := fun k ↦ ((fun _ : I ↦ T_real k) : U.InternalSet ℝ)
  let D : Fin m → Set (Germ U.toFilter ℝ) := fun k ↦ (D_int k).toSet
  have hA_meas : ∀ k : Fin m, MeasurableSet[loebMeasurableSpace U ℝ] (A k) := fun k ↦
    measurable_stdPartCayley U (hW_meas k)
  have hD_meas : ∀ k : Fin m, MeasurableSet[loebMeasurableSpace U ℝ] (D k) := fun k ↦
    MeasurableSpace.measurableSet_generateFrom ⟨D_int k, rfl⟩
  have hA_part : ∀ r : Germ U.toFilter ℝ, ∃! k : Fin m, r ∈ A k := fun r ↦
    hW_part (stdPartCayley U r)
  have hD_part : ∀ r : Germ U.toFilter ℝ, ∃! k : Fin m, r ∈ D k := by
    intro r
    have hr_rep : ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) = r := Quot.out_eq r
    rw [← hr_rep]
    let S_r := Finset.univ.filter
      (fun k : Fin m ↦ ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) ∈ D k)
    have hSr_ne : S_r.Nonempty := by
      have hex : ∃ k : Fin m, ∀ᶠ i in U.toFilter, Quot.out r i ∈ T_real k := by
        by_contra hall
        push Not at hall
        have hnone : ∀ᶠ i in U.toFilter, ∀ k : Fin m, Quot.out r i ∉ T_real k :=
          eventually_all.mpr hall
        obtain ⟨i, hi⟩ := hnone.exists
        obtain ⟨k, hk, _⟩ := hT_part (Quot.out r i)
        exact hi k hk
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
      simpa [D, D_int, Ultrafilter.InternalSet.mem_toSet_iff, Ultrafilter.internalMem_coe] using hk
    let k₀ := S_r.min' hSr_ne
    have hk₀_mem := Finset.mem_filter.mp (S_r.min'_mem hSr_ne)
    refine ⟨k₀, hk₀_mem.2, fun k hk ↦ ?_⟩
    by_contra hne
    have hdisj : Disjoint (D k₀) (D k) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx_rep : ((Quot.out x : I → ℝ) : Germ U.toFilter ℝ) = x := Quot.out_eq x
      rw [← hx_rep] at hx1 hx2
      simp only [D, D_int, Ultrafilter.InternalSet.mem_toSet_iff,
        Ultrafilter.internalMem_coe] at hx1 hx2
      obtain ⟨i, hi1, hi2⟩ := (hx1.and hx2).exists
      exact hne ((hT_part (Quot.out x i)).unique hi2 hi1)
    exact Set.disjoint_left.mp hdisj hk₀_mem.2 hk
  have hA_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A :=
    fun k _ j _ hne ↦ Set.disjoint_left.mpr fun r hk hj ↦ hne ((hA_part r).unique hk hj)
  have hD_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint D :=
    fun k _ j _ hne ↦ Set.disjoint_left.mpr fun r hk hj ↦ hne ((hD_part r).unique hk hj)
  have hA_union : (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) = Set.univ := by
    ext r; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    exact (hA_part r).exists
  have hD_union : (⋃ k ∈ (Finset.univ : Finset (Fin m)), D k) = Set.univ := by
    ext r; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    exact (hD_part r).exists
  have hA_sum : ∑ k : Fin m, (μ (A k)).toReal = ‖toHull H_hyp ψ‖ ^ 2 := by
    have hm_u : μ (⋃ k ∈ (Finset.univ : Finset (Fin m)), A k) = ∑ k : Fin m, μ (A k) :=
      measure_biUnion_finset hA_disj (fun k _ ↦ hA_meas k)
    rw [hA_union, hμ_univ] at hm_u
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (A k)), ← hm_u,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hD_sum : ∑ j : Fin m, (μ (D j)).toReal = ‖toHull H_hyp ψ‖ ^ 2 := by
    have hm_u : μ (⋃ j ∈ (Finset.univ : Finset (Fin m)), D j) = ∑ j : Fin m, μ (D j) :=
      measure_biUnion_finset hD_disj (fun j _ ↦ hD_meas j)
    rw [hD_union, hμ_univ] at hm_u
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ (D j)), ← hm_u,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hstep1 : ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
      ∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)‖ ≤
      (ε / 2) * ‖toHull H_hyp ψ‖ ^ 2 := by
    have hint_eq : ∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ =
        ∑ k : Fin m, ∫ r in A k, ((stdPartCayley U r : ℂ) ^ p) ∂μ := by
      have h1 := integral_biUnion_finset (μ := μ) (t := Finset.univ)
        (fun k _ ↦ hA_meas k) hA_disj
        (f := fun r ↦ (stdPartCayley U r : ℂ) ^ p)
        (fun k _ ↦ (Integrable.of_bound
          ((((continuous_subtype_val : Continuous fun z : S1 ↦ (z : ℂ)).pow p).measurable.comp
            (measurable_stdPartCayley U)).aestronglyMeasurable) 1
          (Eventually.of_forall fun r ↦ by simp)).integrableOn)
      rw [hA_union, setIntegral_univ] at h1
      exact h1
    rw [hint_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin m, ((∫ r in A k, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
            ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ))‖
        ≤ ∑ k : Fin m, ‖(∫ r in A k, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
            ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m, (ε / 2) * (μ (A k)).toReal := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hconst : ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ) =
              ∫ _ in A k, ((fz k : ℂ) ^ p) ∂μ := by
            rw [setIntegral_const, Complex.real_smul, mul_comm]; rfl
          rw [hconst, ← integral_sub
            (f := fun r ↦ ((stdPartCayley U r : ℂ) ^ p))
            (g := fun _ ↦ ((fz k : ℂ) ^ p))
            (Integrable.of_bound
              ((((continuous_subtype_val : Continuous fun z : S1 ↦ (z : ℂ)).pow p).measurable.comp
                (measurable_stdPartCayley U)).aestronglyMeasurable).restrict 1
              (Eventually.of_forall fun r ↦ by simp))
            (integrableOn_const (hs := measure_ne_top μ (A k)))]
          refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (A k))
            (fun r hr ↦ ?_)
          have hd : dist (stdPartCayley U r) (fz k) < δ :=
            (hr.1 : dist (stdPartCayley U r : ℂ) (fz k : ℂ) < δ / 2).trans (half_lt_self hδ_pos)
          simpa [dist_eq_norm] using (hδ_pow hd).le
      _ = (ε / 2) * ‖toHull H_hyp ψ‖ ^ 2 := by rw [← Finset.mul_sum, hA_sum]
  have hstep2 : ‖(∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) -
      ∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)‖ ≤
      2 * ε * ‖toHull H_hyp ψ‖ ^ 2 := by
    have hA_split : ∀ k : Fin m,
        (μ (A k)).toReal = ∑ j : Fin m, (μ (A k ∩ D j)).toReal := by
      intro k
      have hu : A k = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (A k ∩ D j) := by
        rw [← Set.inter_iUnion₂, hD_union, Set.inter_univ]
      have hm : μ (A k) = ∑ j : Fin m, μ (A k ∩ D j) := by
        nth_rw 1 [hu]
        exact measure_biUnion_finset (hD_disj.mono fun _ ↦ Set.inter_subset_right)
          (fun j _ ↦ (hA_meas k).inter (hD_meas j))
      rw [hm, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    have hD_split : ∀ j : Fin m,
        (μ (D j)).toReal = ∑ k : Fin m, (μ (A k ∩ D j)).toReal := by
      intro j
      have hu : D j = ⋃ k ∈ (Finset.univ : Finset (Fin m)), (A k ∩ D j) := by
        rw [← Set.iUnion₂_inter, hA_union, Set.univ_inter]
      have hm : μ (D j) = ∑ k : Fin m, μ (A k ∩ D j) := by
        nth_rw 1 [hu]
        exact measure_biUnion_finset (hA_disj.mono fun _ ↦ Set.inter_subset_left)
          (fun k _ ↦ (hA_meas k).inter (hD_meas j))
      rw [hm, ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _)]
    have hdiff_eq :
        (∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) -
        (∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)) =
        ∑ k : Fin m, ∑ j : Fin m,
          (((fz k : ℂ) ^ p) - ((fz j : ℂ) ^ p)) * ((μ (A k ∩ D j)).toReal : ℂ) := by
      simp_rw [hA_split, hD_split, Complex.ofReal_sum, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j k ↦ ((fz j : ℂ) ^ p) * ((μ (A k ∩ D j)).toReal : ℂ)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_eq]
    calc ‖∑ k : Fin m, ∑ j : Fin m,
            (((fz k : ℂ) ^ p) - ((fz j : ℂ) ^ p)) * ((μ (A k ∩ D j)).toReal : ℂ)‖
        ≤ ∑ k : Fin m, ∑ j : Fin m,
            ‖(((fz k : ℂ) ^ p) - ((fz j : ℂ) ^ p)) * ((μ (A k ∩ D j)).toReal : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
      _ ≤ ∑ k : Fin m, ∑ j : Fin m, 2 * ε * (μ (A k ∩ D j)).toReal := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          by_cases hne : (A k ∩ D j).Nonempty
          · obtain ⟨r, hrA, hrD⟩ := hne
            have hr_rep : ((Quot.out r : I → ℝ) : Germ U.toFilter ℝ) = r := Quot.out_eq r
            rw [← hr_rep] at hrD
            simp only [D, D_int, Ultrafilter.InternalSet.mem_toSet_iff,
              Ultrafilter.internalMem_coe] at hrD
            have hclose := cayleyMap_infinitesimallyClose_stdPartCayley U r
            obtain ⟨g, hg1, hg2⟩ := U.infinitesimallyClose_iff.mp hclose
            have hg_eq : g = (stdPartCayley U r : ℂ) :=
              U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet _)
            subst hg_eq
            rw [U.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds] at hg1
            obtain ⟨i, hi1, hi2⟩ := (hrD.and (hg1 (δ / 2) (half_pos hδ_pos))).exists
            have h1 : dist (fz k) (stdPartCayley U r) < δ / 2 := by
              simpa [Subtype.dist_eq, dist_comm] using hrA.1
            have h2 : dist (stdPartCayley U r) (cayleySphere (Quot.out r i)) < δ / 2 := by
              simpa [Subtype.dist_eq, cayleySphere, dist_comm] using hi2
            have h3 : dist (cayleySphere (Quot.out r i)) (fz j) < δ := by
              simpa [Subtype.dist_eq, cayleySphere] using hi1.1
            have hpow1 : ‖(fz k : ℂ) ^ p - (stdPartCayley U r : ℂ) ^ p‖ < ε / 2 := by
              simpa [dist_eq_norm] using hδ_pow (h1.trans (half_lt_self hδ_pos))
            have hpow2 : ‖(stdPartCayley U r : ℂ) ^ p -
                (LinearPMap.cayleyMap (Quot.out r i)) ^ p‖ < ε / 2 := by
              simpa [dist_eq_norm, cayleySphere] using hδ_pow (h2.trans (half_lt_self hδ_pos))
            have hpow3 : ‖(LinearPMap.cayleyMap (Quot.out r i)) ^ p - (fz j : ℂ) ^ p‖ < ε / 2 := by
              simpa [dist_eq_norm, cayleySphere] using hδ_pow h3
            have htri1_ij : ‖((fz k : ℂ) ^ p) - ((fz j : ℂ) ^ p)‖ ≤
                ‖(fz k : ℂ) ^ p - (stdPartCayley U r : ℂ) ^ p‖ +
                ‖(stdPartCayley U r : ℂ) ^ p - (fz j : ℂ) ^ p‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le
                ((fz k : ℂ) ^ p - (stdPartCayley U r : ℂ) ^ p)
                ((stdPartCayley U r : ℂ) ^ p - (fz j : ℂ) ^ p)
            have htri2_ij : ‖(stdPartCayley U r : ℂ) ^ p - (fz j : ℂ) ^ p‖ ≤
                ‖(stdPartCayley U r : ℂ) ^ p - (LinearPMap.cayleyMap (Quot.out r i)) ^ p‖ +
                ‖(LinearPMap.cayleyMap (Quot.out r i)) ^ p - (fz j : ℂ) ^ p‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le
                ((stdPartCayley U r : ℂ) ^ p - (LinearPMap.cayleyMap (Quot.out r i)) ^ p)
                ((LinearPMap.cayleyMap (Quot.out r i)) ^ p - (fz j : ℂ) ^ p)
            have htri : ‖((fz k : ℂ) ^ p) - ((fz j : ℂ) ^ p)‖ ≤ 2 * ε := by
              linarith
            exact mul_le_mul_of_nonneg_right htri ENNReal.toReal_nonneg
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            simp [hne]
      _ = 2 * ε * ‖toHull H_hyp ψ‖ ^ 2 := by
          simp_rw [← Finset.mul_sum, ← hA_split]
          rw [hA_sum]
  have hstep3 : ‖(∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)) - L‖ ≤
      ε * ‖toHull H_hyp ψ‖ ^ 2 := by
    have hD_lim : ∀ j : Fin m,
        Tendsto (fun i ↦
          if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
          else 0) U.toFilter (𝓝 (μ (D j)).toReal) := by
      intro j
      obtain ⟨Mψ, hMψ⟩ := ψ.2.2
      rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at hMψ
      have hmem_v : ∀ᶠ i in U.toFilter, Quot.out ψ.1 i ∈ H_hyp.stage i := by
        have h1 := ψ.2.1
        rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at h1
        exact h1
      have hbd : ∀ᶠ i in U.toFilter,
          (if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
          else 0) ∈ Set.Icc (0 : ℝ) (max Mψ 0 ^ 2) := by
        filter_upwards [hmem_v, hMψ] with i hvi hnorm
        simp only [hvi, ↓reduceDIte, Set.mem_Icc]
        exact ⟨stageSpectralWeight_nonneg _ _ _, (stageSpectralWeight_le_norm_sq _ _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (le_max_left Mψ 0)) 2)⟩
      obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds
        (U.map _) (Filter.le_principal_iff.mpr hbd)
      have hmu_eq : (μ (D j)).toReal = limUnder U.toFilter (fun i ↦
          if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
          else 0) := by
        dsimp only [μ, D]
        rw [loebSpectralMeasure_internalSet]
        have hev_rep : ∀ᶠ i in U.toFilter, intSetRep (D_int j) i = T_real j :=
          Germ.coe_eq.mp (Quot.out_eq (D_int j))
        have hcongr : ∀ᶠ i in U.toFilter,
            (if hv : vecGermRep ψ i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨vecGermRep ψ i, hv⟩ (intSetRep (D_int j) i)
            else 0) =
            (if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
            else 0) := by
          filter_upwards [hev_rep] with i hrep
          simp only [hrep]
          rfl
        have hr' : Tendsto (fun i ↦
            if hv : vecGermRep ψ i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨vecGermRep ψ i, hv⟩ (intSetRep (D_int j) i)
            else 0) U.toFilter (𝓝 r) :=
          Filter.Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) hr
        have hlim1 : limUnder U.toFilter (fun i ↦
            if hv : vecGermRep ψ i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨vecGermRep ψ i, hv⟩ (intSetRep (D_int j) i)
            else 0) = r :=
          tendsto_nhds_unique (tendsto_nhds_limUnder ⟨r, hr'⟩) hr'
        have hlim2 : limUnder U.toFilter (fun i ↦
            if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
            else 0) = r :=
          tendsto_nhds_unique (tendsto_nhds_limUnder ⟨r, hr⟩) hr
        rw [hlim1, hlim2]
        exact ENNReal.toReal_ofReal (ge_of_tendsto' hr fun i ↦ by
          split_ifs
          · exact stageSpectralWeight_nonneg _ _ _
          · exact le_rfl)
      rw [hmu_eq]
      exact tendsto_nhds_limUnder ⟨r, hr⟩
    have hL_tend : Tendsto (fun i ↦
        if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
          stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
        else 0) U.toFilter (𝓝 L) := by
      obtain ⟨Mψ, hMψ⟩ := ψ.2.2
      rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at hMψ
      have hmem_v : ∀ᶠ i in U.toFilter, Quot.out ψ.1 i ∈ H_hyp.stage i := by
        have h1 := ψ.2.1
        rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at h1
        exact h1
      have hbd : ∀ᶠ i in U.toFilter,
          (if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
          else 0) ∈ Metric.closedBall (0 : ℂ) (max Mψ 0 ^ 2) := by
        filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
          hmem_v, hMψ] with i hfd hsym hvi hnorm
        simp only [hvi, ↓reduceDIte, Metric.mem_closedBall, dist_zero_right]
        have hsum_le : ‖stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hvi⟩
            (fun t ↦ LinearPMap.cayleyMap t ^ p)‖ ≤ ‖Quot.out ψ.1 i‖ ^ 2 := by
          have : FiniteDimensional ℂ (H_hyp.stage i) := hfd
          dsimp only [stageSpectralSum]
          rw [dite_eq_left_of_eq_true (eq_true ⟨hfd, hsym⟩)]
          let n := Module.finrank ℂ (H_hyp.stage i)
          let b : OrthonormalBasis (Fin n) ℂ (H_hyp.stage i) := hsym.eigenvectorBasis rfl
          have hv_sq : ∑ k : Fin n, ‖b.repr ⟨Quot.out ψ.1 i, hvi⟩ k‖ ^ 2 =
              ‖Quot.out ψ.1 i‖ ^ 2 := by
            have hnorm_eq : ‖b.repr ⟨Quot.out ψ.1 i, hvi⟩‖ ^ 2 = ‖Quot.out ψ.1 i‖ ^ 2 := by
              rw [b.repr.norm_map]; rfl
            rw [← hnorm_eq, PiLp.norm_sq_eq_of_L2]
          calc ‖∑ k : Fin n, (LinearPMap.cayleyMap (hsym.eigenvalues rfl k) ^ p) *
                  ((‖b.repr ⟨Quot.out ψ.1 i, hvi⟩ k‖ ^ 2 : ℝ) : ℂ)‖
              ≤ ∑ k : Fin n, ‖(LinearPMap.cayleyMap (hsym.eigenvalues rfl k) ^ p) *
                  ((‖b.repr ⟨Quot.out ψ.1 i, hvi⟩ k‖ ^ 2 : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ = ∑ k : Fin n, ‖b.repr ⟨Quot.out ψ.1 i, hvi⟩ k‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, norm_pow, LinearPMap.norm_cayleyMap, one_pow, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            _ = ‖Quot.out ψ.1 i‖ ^ 2 := hv_sq
        exact hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (le_max_left Mψ 0)) 2)
      obtain ⟨z, _, hz⟩ :=
        (ProperSpace.isCompact_closedBall (0 : ℂ) (max Mψ 0 ^ 2)).ultrafilter_le_nhds
          (U.map _) (Filter.le_principal_iff.mpr hbd)
      exact tendsto_nhds_limUnder ⟨z, hz⟩
    have hdiff_tend : Tendsto (fun i ↦
        ‖(∑ j : Fin m, ((fz j : ℂ) ^ p) *
            ((if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
            else 0 : ℝ) : ℂ)) -
          (if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
          else 0)‖) U.toFilter
        (𝓝 ‖(∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)) - L‖) := by
      refine Tendsto.norm (Tendsto.sub ?_ hL_tend)
      have hterm_j : ∀ j : Fin m, Tendsto (fun i ↦
          ((fz j : ℂ) ^ p) *
            ((if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
              stageSpectralWeight (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (T_real j)
            else 0 : ℝ) : ℂ)) U.toFilter
          (𝓝 (((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ))) := fun j ↦
        tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hD_lim j))
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_j a).add ih
    have hnorm_tend : Tendsto (fun i ↦ ε * ‖Quot.out ψ.1 i‖ ^ 2) U.toFilter
        (𝓝 (ε * ‖toHull H_hyp ψ‖ ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := ε)).mul ((tendsto_norm_toHull ψ).pow 2)
      refine h1.congr' ?_
      have hrep_eq : ∀ᶠ i in U.toFilter, finRep ψ i = Quot.out ψ.1 i :=
        Eventually.of_forall fun _ ↦ rfl
      filter_upwards [hrep_eq] with i hi
      rw [hi]
    refine le_of_tendsto_of_tendsto hdiff_tend hnorm_tend ?_
    have hmem_v : ∀ᶠ i in U.toFilter, Quot.out ψ.1 i ∈ H_hyp.stage i := by
      have h1 := ψ.2.1
      rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at h1
      exact h1
    filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hmem_v] with
      i hfd hsym hvi
    simp only [hvi, ↓reduceDIte]
    exact stageSpectralSum_pow_sub_approx_le hfd hsym p ⟨Quot.out ψ.1 i, hvi⟩ hT_part
      (fun j r hr ↦ by
        have hle : dist (LinearPMap.cayleyMap r ^ p) ((fz j : ℂ) ^ p) ≤ ε / 2 :=
          (hδ_pow (a := cayleySphere r) (b := fz j) hr.1).le
        rw [dist_eq_norm] at hle
        linarith)
  have htri1 : ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) - L‖ ≤
      ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
        ∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)‖ +
      ‖(∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) - L‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      ((∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
        ∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ))
      ((∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) - L)
  have htri2 : ‖(∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) - L‖ ≤
      ‖(∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) -
        ∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)‖ +
      ‖(∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)) - L‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      ((∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) -
        ∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ))
      ((∑ j : Fin m, ((fz j : ℂ) ^ p) * ((μ (D j)).toReal : ℂ)) - L)
  calc ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) - L‖
      ≤ ‖(∫ r, ((stdPartCayley U r : ℂ) ^ p) ∂μ) -
          ∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)‖ +
        ‖(∑ k : Fin m, ((fz k : ℂ) ^ p) * ((μ (A k)).toReal : ℂ)) - L‖ := htri1
    _ ≤ (ε / 2) * ‖toHull H_hyp ψ‖ ^ 2 +
        (2 * ε * ‖toHull H_hyp ψ‖ ^ 2 + ε * ‖toHull H_hyp ψ‖ ^ 2) := by
        linarith [htri2, hstep1, hstep2, hstep3]
    _ ≤ 4 * ε * ‖toHull H_hyp ψ‖ ^ 2 := by
        nlinarith [sq_nonneg ‖toHull H_hyp ψ‖]

private lemma resolvent_eq_integral_realSpectralPVM_clm [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.resolvent (-Complex.I) =
      (A.realSpectralPVM hA).integral
        (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) :=
  A.resolvent_eq_integral_realSpectralPVM hA (by simp)

/-- **Spectral measure agreement (`main.tex:400, 414`)**: if `B` is a hull extension of a
self-adjoint operator `A` on `H`, then for every `φ : H` and every Borel subset `E ⊆ ℝ`,
the Loeb spectral measure `μ_L^{B, φ}(st⁻¹(E))` coincides with `⟪φ, P^A(E) φ⟫`. -/
theorem loebSpectralMeasure_stdPartPreimage_eq_realSpectralPVM
    [CompleteSpace H] (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hExt : B.IsHullExtensionOf hM_dense hadapt A)
    (φ : H) {E : Set ℝ} (hE : MeasurableSet E) :
    loebSpectralMeasure hU B (projFin H_hyp φ) (stdPartPreimage U E) =
      (A.realSpectralPVM hA).diag φ E := by
  classical
  let S1 := Metric.sphere (0 : ℂ) 1
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let : MeasurableSpace (Germ U.toFilter ℝ) := loebMeasurableSpace U ℝ
  let ψ := projFin H_hyp φ
  let μ₁ : Measure S1 := (loebSpectralMeasure hU B ψ).map (stdPartCayley U)
  let μ₂ : Measure S1 := ((A.realSpectralPVM hA).diag φ).map cayleySphere
  have hcs : Continuous cayleySphere := LinearPMap.continuous_cayleyMap.subtype_mk _
  have hμ₁_univ : μ₁ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [Measure.map_apply (measurable_stdPartCayley U) MeasurableSet.univ, Set.preimage_univ,
      loebSpectralMeasure_univ hU B ψ]
    have hnorm : ‖toHull H_hyp ψ‖ = ‖φ‖ := (hullEmbed H_hyp hM_dense hadapt).norm_map φ
    rw [hnorm]
  have hμ₂_univ : μ₂ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [Measure.map_apply hcs.measurable MeasurableSet.univ, Set.preimage_univ,
      TauCeti.ProjValMeasure.diag_univ, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg φ)]
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨by rw [hμ₂_univ]; exact ENNReal.ofReal_lt_top⟩
  have hmom_pos : ∀ p : ℕ, ∫ z : S1, ((z : ℂ) ^ p) ∂μ₁ = ∫ z : S1, ((z : ℂ) ^ p) ∂μ₂ := by
    intro p
    dsimp only [μ₁, μ₂]
    have hpow_aesm : AEStronglyMeasurable (fun z : S1 ↦ (z : ℂ) ^ p)
        ((loebSpectralMeasure hU B ψ).map (stdPartCayley U)) :=
      (continuous_subtype_val.pow p).aestronglyMeasurable
    have hpow_aesm₂ : AEStronglyMeasurable (fun z : S1 ↦ (z : ℂ) ^ p)
        (((A.realSpectralPVM hA).diag φ).map cayleySphere) :=
      (continuous_subtype_val.pow p).aestronglyMeasurable
    rw [integral_map (measurable_stdPartCayley U).aemeasurable hpow_aesm,
        integral_map hcs.measurable.aemeasurable hpow_aesm₂,
        integral_stdPartCayley_pow_loebSpectralMeasure hU B ψ p]
    have hRHS : ∫ t : ℝ, ((cayleySphere t : ℂ) ^ p) ∂((A.realSpectralPVM hA).diag φ) =
        ∑ j ∈ Finset.range (p + 1),
          (p.choose j : ℂ) * (2 * Complex.I) ^ j * ⟪φ, (A.resolvent (-Complex.I) ^ j) φ⟫_ℂ := by
      have hfun : (fun t : ℝ ↦ (cayleySphere t : ℂ) ^ p) =
          fun t : ℝ ↦ ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j := by
        ext t
        dsimp only [cayleySphere]
        rw [LinearPMap.cayleyMap_eq_one_add, add_comm (1 : ℂ),
          (Commute.one_right _).add_pow p]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, mul_pow]
        ring
      have hint_j : ∀ j : ℕ, Integrable
          (fun t : ℝ ↦ (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j)
          ((A.realSpectralPVM hA).diag φ) := by
        intro j
        have hsym_j : (fun t : ℝ ↦
            (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j) =
            ⇑(((p.choose j : ℂ) * (2 * Complex.I) ^ j) •
              ((TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) ^ j)) := by
          ext t
          change (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j =
            (p.choose j : ℂ) * (2 * Complex.I) ^ j *
              ((TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp) t) ^ j)
          congr 2
          exact (TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) (by simp) t).symm
        rw [hsym_j]
        exact (((p.choose j : ℂ) * (2 * Complex.I) ^ j) •
          ((TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) ^ j)).integrable _
      have hint_sum_int : ∀ s : Finset ℕ, Integrable
          (fun t : ℝ ↦ ∑ j ∈ s,
            (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j)
          ((A.realSpectralPVM hA).diag φ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hint_j a).add ih
      have hint_sum : ∀ s : Finset ℕ,
          (∫ t : ℝ, ∑ j ∈ s,
              (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j
              ∂((A.realSpectralPVM hA).diag φ)) =
            ∑ j ∈ s, ∫ t : ℝ,
              (p.choose j : ℂ) * (2 * Complex.I) ^ j * ((-Complex.I - (t : ℂ))⁻¹) ^ j
              ∂((A.realSpectralPVM hA).diag φ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [integral_add (hint_j a) (hint_sum_int s), ih]
      rw [hfun, hint_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hsym_j : ∀ t : ℝ, ((-Complex.I - (t : ℂ))⁻¹) ^ j =
          ((TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp)) ^ j) t := fun t ↦ by
        change ((-Complex.I - (t : ℂ))⁻¹) ^ j =
          ((TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) (by simp) t) ^ j)
        congr 1
        exact (TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) (by simp) t).symm
      simp_rw [hsym_j]
      rw [← TauCeti.ProjValMeasure.integral_polarizedComplexMeasure_self,
        TauCeti.ProjValMeasure.integral_polarizedComplexMeasure_eq_inner_integral,
        map_pow, resolvent_eq_integral_realSpectralPVM_clm hA]
    have hLHS_lim : Tendsto (fun i ↦
        if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
          stageSpectralSum (B.op i) ⟨Quot.out ψ.1 i, hv⟩ (fun t ↦ LinearPMap.cayleyMap t ^ p)
        else 0) U.toFilter
        (𝓝 (∑ j ∈ Finset.range (p + 1),
          (p.choose j : ℂ) * (2 * Complex.I) ^ j * ⟪φ, (A.resolvent (-Complex.I) ^ j) φ⟫_ℂ)) := by
      have hterm_lim : ∀ j : ℕ, Tendsto (fun i ↦
          if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            (p.choose j : ℂ) * (2 * Complex.I) ^ j *
              ⟪(⟨Quot.out ψ.1 i, hv⟩ : H_hyp.stage i),
                (stageResolventNegI (B.op i) ^ j) ⟨Quot.out ψ.1 i, hv⟩⟫_ℂ
          else 0) U.toFilter
          (𝓝 ((p.choose j : ℂ) * (2 * Complex.I) ^ j *
            ⟪φ, (A.resolvent (-Complex.I) ^ j) φ⟫_ℂ)) := by
        intro j
        have hres_lim : Tendsto (fun i ↦
            ⟪finRep ψ i, finRep (stageResolventPowFin B j ψ) i⟫_ℂ) U.toFilter
            (𝓝 ⟪toHull H_hyp ψ, toHull H_hyp (stageResolventPowFin B j ψ)⟫_ℂ) :=
          inner_toHull_eq ψ (stageResolventPowFin B j ψ) ▸
            tendsto_finInnerLim ψ (stageResolventPowFin B j ψ)
        have heq_inner : ⟪toHull H_hyp ψ, toHull H_hyp (stageResolventPowFin B j ψ)⟫_ℂ =
            ⟪φ, (A.resolvent (-Complex.I) ^ j) φ⟫_ℂ := by
          have h1 := B.hullResolventNegI_pow_hullEmbed_eq hA hExt j φ
          change (B.hullResolventNegI ^ j) (toHull H_hyp ψ) =
            hullEmbed H_hyp hM_dense hadapt _ at h1
          rw [B.hullResolventNegI_pow_toHull] at h1
          rw [h1]
          exact (hullEmbed H_hyp hM_dense hadapt).inner_map_map φ _
        rw [heq_inner] at hres_lim
        refine (tendsto_const_nhds.mul hres_lim).congr' ?_
        have hrep_v : ∀ᶠ i in U.toFilter, finRep ψ i = Quot.out ψ.1 i :=
          Eventually.of_forall fun _ ↦ rfl
        have hrep_res : ∀ᶠ i in U.toFilter,
            finRep (stageResolventPowFin B j ψ) i = stageResolventPowFun B j ψ i :=
          Germ.coe_eq.mp (vecGermRep_coe (stageResolventPowFin B j ψ))
        have hmem_v : ∀ᶠ i in U.toFilter, finRep ψ i ∈ H_hyp.stage i := vecGermRep_mem ψ
        filter_upwards [hrep_v, hrep_res, hmem_v] with i hvi hresi hmemi
        have hmemi' : Quot.out ψ.1 i ∈ H_hyp.stage i := hvi ▸ hmemi
        rw [dite_eq_left_of_eq_true (eq_true hmemi')]
        congr 1
        have hsub_v : (⟨Quot.out ψ.1 i, hmemi'⟩ : H_hyp.stage i) = ⟨finRep ψ i, hmemi⟩ :=
          Subtype.ext hvi.symm
        rw [hsub_v, hresi]
        have hmemi'' : vecGermRep ψ i ∈ H_hyp.stage i := hmemi'
        dsimp only [stageResolventPowFun]
        rw [dite_eq_left_of_eq_true (eq_true hmemi'')]
        rfl
      have hsum_lim : ∀ s : Finset ℕ, Tendsto (fun i ↦ ∑ j ∈ s,
          if hv : Quot.out ψ.1 i ∈ H_hyp.stage i then
            (p.choose j : ℂ) * (2 * Complex.I) ^ j *
              ⟪(⟨Quot.out ψ.1 i, hv⟩ : H_hyp.stage i),
                (stageResolventNegI (B.op i) ^ j) ⟨Quot.out ψ.1 i, hv⟩⟫_ℂ
          else 0) U.toFilter
          (𝓝 (∑ j ∈ s, (p.choose j : ℂ) * (2 * Complex.I) ^ j *
            ⟪φ, (A.resolvent (-Complex.I) ^ j) φ⟫_ℂ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_lim a).add ih
      refine (hsum_lim (Finset.range (p + 1))).congr' ?_
      have hmem_v : ∀ᶠ i in U.toFilter, Quot.out ψ.1 i ∈ H_hyp.stage i := by
        have h1 := ψ.2.1
        rw [← show ((Quot.out ψ.1 : I → H) : Germ U.toFilter H) = ψ.1 from Quot.out_eq _] at h1
        exact h1
      filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hmem_v] with
        i hfd hsym hvi
      simp only [hvi, ↓reduceDIte]
      exact (stageSpectralSum_cayleyMap_pow hfd hsym p ⟨Quot.out ψ.1 i, hvi⟩).symm
    rw [hRHS]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hLHS_lim⟩) hLHS_lim
  let zId : C(S1, ℂ) := ⟨fun z : S1 ↦ (z : ℂ), continuous_subtype_val⟩
  have hzId_mul_star : zId * star zId = 1 := by
    ext z
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.one_apply, zId,
      ContinuousMap.coe_mk, RCLike.star_def]
    rw [Complex.mul_conj', mem_sphere_zero_iff_norm.mp z.2]
    norm_num
  have hstar_mul_zId : star zId * zId = 1 := by rw [mul_comm, hzId_mul_star]
  let trigSpan : Submodule ℂ C(S1, ℂ) :=
    Submodule.span ℂ (Set.range (fun p : ℕ ↦ zId ^ p) ∪ Set.range (fun p : ℕ ↦ (star zId) ^ p))
  have hgen_mul : ∀ a b : ℕ, (zId ^ a) * ((star zId) ^ b) ∈ trigSpan := by
    intro a
    induction a with
    | zero =>
      intro b
      rw [pow_zero, one_mul]
      exact Submodule.subset_span (Or.inr ⟨b, rfl⟩)
    | succ a ih =>
      intro b
      cases b with
      | zero =>
        rw [pow_zero, mul_one]
        exact Submodule.subset_span (Or.inl ⟨a + 1, rfl⟩)
      | succ b =>
        have hrew : (zId ^ (a + 1)) * ((star zId) ^ (b + 1)) =
            (zId ^ a) * ((star zId) ^ b) := by
          calc (zId ^ (a + 1)) * ((star zId) ^ (b + 1))
              = (zId ^ a) * (zId * star zId) * ((star zId) ^ b) := by
                rw [pow_succ, pow_succ']; ring
            _ = (zId ^ a) * ((star zId) ^ b) := by rw [hzId_mul_star, mul_one]
        rw [hrew]
        exact ih b
  have hstar_gen_mul : ∀ a b : ℕ, ((star zId) ^ a) * (zId ^ b) ∈ trigSpan := by
    intro a b
    rw [mul_comm]
    exact hgen_mul b a
  let trigAlg : StarSubalgebra ℂ C(S1, ℂ) :=
    { trigSpan with
      one_mem' := Submodule.subset_span (Or.inl ⟨0, pow_zero zId⟩)
      mul_mem' := fun {f g} hf hg ↦ by
        induction hf using Submodule.span_induction with
        | mem u hu =>
          induction hg using Submodule.span_induction with
          | mem v hv =>
            rcases hu with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hv with ⟨b, rfl⟩ | ⟨b, rfl⟩
            · rw [← pow_add]; exact Submodule.subset_span (Or.inl ⟨a + b, rfl⟩)
            · exact hgen_mul a b
            · exact hstar_gen_mul a b
            · rw [← pow_add]; exact Submodule.subset_span (Or.inr ⟨a + b, rfl⟩)
          | zero => simp
          | add x y _ _ ihx ihy => rw [mul_add]; exact trigSpan.add_mem ihx ihy
          | smul c x _ ihx => rw [mul_smul_comm]; exact trigSpan.smul_mem c ihx
        | zero => simp
        | add x y _ _ ihx ihy => rw [add_mul]; exact trigSpan.add_mem ihx ihy
        | smul c x _ ihx => rw [smul_mul_assoc]; exact trigSpan.smul_mem c ihx
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact trigSpan.smul_mem c (Submodule.subset_span (Or.inl ⟨0, pow_zero zId⟩))
      star_mem' := fun {f} hf ↦ by
        induction hf using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · rw [star_pow]; exact Submodule.subset_span (Or.inr ⟨p, rfl⟩)
          · rw [star_pow, star_star]; exact Submodule.subset_span (Or.inl ⟨p, rfl⟩)
        | zero => simp
        | add x y _ _ ihx ihy => rw [star_add]; exact trigSpan.add_mem ihx ihy
        | smul c x _ ihx => rw [star_smul]; exact trigSpan.smul_mem (star c) ihx }
  have hadj_le : StarAlgebra.adjoin ℂ ({zId} : Set C(S1, ℂ)) ≤ trigAlg :=
    StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Or.inl ⟨1, pow_one zId⟩)))
  have hsep : (StarAlgebra.adjoin ℂ ({zId} : Set C(S1, ℂ))).SeparatesPoints := by
    intro z₁ z₂ hne
    exact ⟨⇑zId, ⟨zId, StarAlgebra.subset_adjoin (R := ℂ) (s := {zId}) (Set.mem_singleton zId),
      rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩
  have hdense : (StarAlgebra.adjoin ℂ ({zId} : Set C(S1, ℂ))).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hint_trig : ∀ g ∈ trigSpan, ∫ z : S1, g z ∂μ₁ = ∫ z : S1, g z ∂μ₂ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact hmom_pos p
      · have hconj : ∀ (μ : Measure S1),
            ∫ z : S1, ((star zId ^ p) z) ∂μ = starRingEnd ℂ (∫ z : S1, ((z : ℂ) ^ p) ∂μ) := by
          intro μ
          have hfun : (fun z : S1 ↦ ((star zId ^ p) z)) =
              fun z : S1 ↦ starRingEnd ℂ ((z : ℂ) ^ p) := by
            ext z; simp [zId]
          rw [hfun, integral_conj]
        rw [hconj μ₁, hconj μ₂, hmom_pos p]
    | zero => simp
    | add x y _ _ ihx ihy =>
      have hadd_f : (fun z : S1 ↦ (x + y) z) = fun z : S1 ↦ x z + y z := funext fun _ ↦ rfl
      rw [hadd_f,
        integral_add (x.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        integral_add (x.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), ihx, ihy]
    | smul c x _ ihx =>
      have hsm_f : (fun z : S1 ↦ (c • x) z) = fun z : S1 ↦ c • x z := funext fun _ ↦ rfl
      rw [hsm_f, integral_smul, integral_smul, ihx]
  have hint_all : ∀ f : C(S1, ℂ), ∫ z : S1, f z ∂μ₁ = ∫ z : S1, f z ∂μ₂ := by
    intro f
    have hf_mem : f ∈ (StarAlgebra.adjoin ℂ ({zId} : Set C(S1, ℂ))).topologicalClosure := by
      rw [hdense]; trivial
    have hf_cl :
        f ∈ closure ((StarAlgebra.adjoin ℂ ({zId} : Set C(S1, ℂ))) : Set C(S1, ℂ)) := hf_mem
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let C := (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal + 1
    have hC_pos : 0 < C := by positivity
    rw [Metric.mem_closure_iff] at hf_cl
    obtain ⟨g, hg_mem, hg_dist⟩ := hf_cl (δ / C) (div_pos hδ hC_pos)
    have hg_eq : ∫ z : S1, g z ∂μ₁ = ∫ z : S1, g z ∂μ₂ := hint_trig g (hadj_le hg_mem)
    have h1 : ‖(∫ z : S1, f z ∂μ₁) - ∫ z : S1, g z ∂μ₁‖ ≤ (δ / C) * (μ₁ Set.univ).toReal := by
      rw [← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine (norm_integral_le_of_norm_le_const (C := δ / C)
        (Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
      · have hpt : dist (g z) (f z) < δ / C :=
          (ContinuousMap.dist_apply_le_dist z).trans_lt (dist_comm f g ▸ hg_dist)
        rw [norm_sub_rev, ← dist_eq_norm]
        exact hpt.le
      · rw [Measure.real_def, mul_comm]
    have h2 : ‖(∫ z : S1, f z ∂μ₂) - ∫ z : S1, g z ∂μ₂‖ ≤ (δ / C) * (μ₂ Set.univ).toReal := by
      rw [← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine (norm_integral_le_of_norm_le_const (C := δ / C)
        (Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
      · have hpt : dist (g z) (f z) < δ / C :=
          (ContinuousMap.dist_apply_le_dist z).trans_lt (dist_comm f g ▸ hg_dist)
        rw [norm_sub_rev, ← dist_eq_norm]
        exact hpt.le
      · rw [Measure.real_def, mul_comm]
    calc ‖(∫ z : S1, f z ∂μ₁) - ∫ z : S1, f z ∂μ₂‖
        ≤ ‖(∫ z : S1, f z ∂μ₁) - ∫ z : S1, g z ∂μ₁‖ +
            ‖(∫ z : S1, g z ∂μ₂) - ∫ z : S1, f z ∂μ₂‖ := by
          rw [← hg_eq]
          simpa using norm_add_le
            ((∫ z : S1, f z ∂μ₁) - ∫ z : S1, g z ∂μ₁)
            ((∫ z : S1, g z ∂μ₁) - ∫ z : S1, f z ∂μ₂)
      _ ≤ (δ / C) * (μ₁ Set.univ).toReal + (δ / C) * (μ₂ Set.univ).toReal := by
          rw [norm_sub_rev (∫ z : S1, g z ∂μ₂)]; exact add_le_add h1 h2
      _ ≤ (δ / C) * C := by
          have : (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal ≤ C := by dsimp only [C]; linarith
          nlinarith [div_nonneg hδ.le hC_pos.le]
      _ = δ := div_mul_cancel₀ δ hC_pos.ne'
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    let fC : C(S1, ℂ) := ⟨fun z : S1 ↦ ((g z : ℝ) : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hre1 : (∫ z : S1, ((g z : ℝ) : ℂ) ∂μ₁) = ((∫ z : S1, g z ∂μ₁ : ℝ) : ℂ) := integral_ofReal
    have hre2 : (∫ z : S1, ((g z : ℝ) : ℂ) ∂μ₂) = ((∫ z : S1, g z ∂μ₂ : ℝ) : ℂ) := integral_ofReal
    have hC : ∫ z : S1, ((g z : ℝ) : ℂ) ∂μ₁ = ∫ z : S1, ((g z : ℝ) : ℂ) ∂μ₂ := hint_all fC
    rw [hre1, hre2] at hC
    exact Complex.ofReal_inj.mp hC
  let F_S1 : Set S1 := {z : S1 | (z : ℂ) ≠ 1 ∧ LinearPMap.cayleyInv (z : ℂ) ∈ E}
  have hF_meas : MeasurableSet F_S1 :=
    (isOpen_ne.measurableSet.preimage continuous_subtype_val.measurable).inter
      ((LinearPMap.measurable_cayleyInv hE).preimage continuous_subtype_val.measurable)
  have hpre₁ : (stdPartCayley U) ⁻¹' F_S1 = stdPartPreimage U E := by
    ext r
    change ((stdPartCayley U r : ℂ) ≠ 1 ∧ LinearPMap.cayleyInv (stdPartCayley U r : ℂ) ∈ E) ↔
      ∃ t ∈ E, U.InfinitesimallyClose r (t : Germ U.toFilter ℝ)
    by_cases hr : r ∈ FinHyperreal U
    · have hval : (stdPartCayley U r : ℂ) = LinearPMap.cayleyMap (stdPartReal U r) := by
        rw [show stdPartCayley U r = cayleySphere (stdPartReal U r) from
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hr)]; rfl
      rw [hval, LinearPMap.cayleyInv_cayleyMap]
      refine ⟨fun h ↦ ⟨stdPartReal U r, h.2, (stdPartReal_mem_finHyperreal_iff U r).mp hr⟩,
        fun ⟨t, htE, ht⟩ ↦ ⟨LinearPMap.cayleyMap_ne_one _, ?_⟩⟩
      rwa [stdPartReal_eq_of_infinitesimallyClose U ht]
    · have hval : (stdPartCayley U r : ℂ) = 1 := by
        rw [show stdPartCayley U r = ⟨1, by simp⟩ from
          ite_eq_right_iff.mpr fun hpos ↦ False.elim (hr hpos)]
      rw [hval]; simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_exists, not_and]
      exact fun t _ ht ↦ hr ⟨t, ht⟩
  have hpre₂ : cayleySphere ⁻¹' F_S1 = E := by
    ext t
    change (LinearPMap.cayleyMap t ≠ 1 ∧ LinearPMap.cayleyInv (LinearPMap.cayleyMap t) ∈ E) ↔ t ∈ E
    rw [LinearPMap.cayleyInv_cayleyMap]
    exact ⟨fun h ↦ h.2, fun ht ↦ ⟨LinearPMap.cayleyMap_ne_one t, ht⟩⟩
  have heval := congrArg (fun ν : Measure S1 ↦ ν F_S1) hμ_eq
  dsimp only [μ₁, μ₂] at heval
  rw [Measure.map_apply (measurable_stdPartCayley U) hF_meas,
    Measure.map_apply hcs.measurable hF_meas, hpre₁, hpre₂] at heval
  exact heval

/-- **General nearstandard Loeb spectral agreement (`main.tex:400`)**: for any nearstandard
internal state `x ∈ ns(H_hyp)` and any Borel subset `E ⊆ ℝ`,
`μ_L^{B, x}(st⁻¹(E)) = ⟪st(x), P^A(E) st(x)⟫`. -/
theorem loebSpectralMeasure_stdPartPreimage_eq_of_isNearstandard
    [CompleteSpace H] (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hExt : B.IsHullExtensionOf hM_dense hadapt A)
    {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x)
    {E : Set ℝ} (hE : MeasurableSet E) :
    loebSpectralMeasure hU B ⟨x, hx.1, hx.isFiniteNorm⟩ (stdPartPreimage U E) =
      (A.realSpectralPVM hA).diag (stdPart H_hyp hx) E := by
  have heq : toHull H_hyp ⟨x, hx.1, hx.isFiniteNorm⟩ =
      toHull H_hyp (projFin H_hyp (stdPart H_hyp hx)) := by
    rw [toHull_nearstandard_eq_hullEmbed hM_dense hadapt hx, hullEmbed_apply]
  rw [loebSpectralMeasure_eq_of_toHull_eq hU B heq]
  exact loebSpectralMeasure_stdPartPreimage_eq_realSpectralPVM hU hA hExt (stdPart H_hyp hx) hE
end LoebSpectralAgreement
end Papers.arxiv_2106_04544
