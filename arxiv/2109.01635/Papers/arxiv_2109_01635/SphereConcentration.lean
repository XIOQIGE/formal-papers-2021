module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# Modulus of Concentration and Maximum Modulus of Concentration (`arXiv:2109.01635`)

Formalizes the spherical maximum `b_ℓ`, spherical median `M_ℓ` (with existence and uniqueness on
`TauCeti.Probability.uniformSphereMeasure`), modulus of concentration `mc(ℓ) = b_ℓ / M_ℓ`, and
maximum modulus of concentration `mmc(ℓ) = max_{1 ≤ k ≤ n} mc(ℓ^{(k)})` (`main.tex:739-751`).

## Main definitions

- `Papers.arxiv_2109_01635.sphereMax`: maximum `b_ℓ` of `ℓ` on the Euclidean unit sphere.
- `Papers.arxiv_2109_01635.IsSphereMedian`, `sphereMedian`: median `M_ℓ` of `ℓ(X)` for
  `X ∼ Unif(S^{n-1})`.
- `Papers.arxiv_2109_01635.mc`, `mmc`: modulus and maximum modulus of concentration.

## Main results

- `Papers.arxiv_2109_01635.existsUnique_isSphereMedian`: uniqueness of the spherical median for
  every symmetric norm on `ℝⁿ` (`n ≥ 1`).
- `Papers.arxiv_2109_01635.one_le_mc`, `one_le_mmc`, `mc_restrict_le_mmc`, `mmc_le_iff`.
-/

public section

namespace Papers.arxiv_2109_01635

open MeasureTheory Metric Set Finset
open scoped BigOperators RealInnerProductSpace

/-- The maximum `b_ℓ` of `ℓ(x)` over the Euclidean unit sphere `S^{n-1}` (`main.tex:742`). -/
noncomputable def sphereMax {n : ℕ} (ℓ : SymmetricNorm n) : ℝ :=
  sSup ((fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ℓ x) '' Set.univ)

theorem exists_mem_sphere_eq_sphereMax {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℓ x = sphereMax ℓ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne ℓ.continuous.continuousOn
  refine ⟨⟨x, hx⟩, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    refine ⟨ℓ x, ?_⟩
    rintro _ ⟨⟨y, hy⟩, -, rfl⟩
    exact hmax hy
  · refine csSup_le ⟨ℓ x, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨⟨y, hy⟩, -, rfl⟩
    exact hmax hy

theorem apply_le_sphereMax {n : ℕ} (ℓ : SymmetricNorm n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ℓ x ≤ sphereMax ℓ := by
  have hn : 1 ≤ n := by
    by_contra h
    push Not at h
    have h0 : n = 0 := Nat.lt_one_iff.mp h
    subst h0
    have hx : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    have hnorm := mem_sphere_zero_iff_norm.mp x.property
    simp [hx] at hnorm
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn ⟨x.val, x.property⟩ ℓ.continuous.continuousOn
  refine le_csSup ?_ ⟨x, Set.mem_univ _, rfl⟩
  refine ⟨ℓ z, ?_⟩
  rintro _ ⟨⟨w, hw⟩, -, rfl⟩
  exact hmax hw

theorem sphereMax_pos {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) : 0 < sphereMax ℓ := by
  obtain ⟨x, hx⟩ := exists_mem_sphere_eq_sphereMax hn ℓ
  rw [← hx]
  refine ℓ.apply_pos_of_ne_zero ?_
  intro h0
  have hnorm := mem_sphere_zero_iff_norm.mp x.property
  simp [h0] at hnorm

/-- Every vector `x` satisfies `ℓ x ≤ sphereMax ℓ * ‖x‖`. -/
theorem apply_le_sphereMax_mul_norm {n : ℕ} (ℓ : SymmetricNorm n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ℓ x ≤ sphereMax ℓ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩
    have hle := apply_le_sphereMax ℓ u
    have hu : ℓ u = ‖x‖⁻¹ * ℓ x := by
      change ℓ (‖x‖⁻¹ • x) = ‖x‖⁻¹ * ℓ x
      rw [ℓ.map_smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [hu, inv_mul_le_iff₀ hpos, mul_comm] at hle
    exact hle

/-- Predicate stating that `m` is a median of `ℓ(X)` for `X` uniformly distributed on the Euclidean
unit sphere `S^{n-1}` (`main.tex:740-741`). -/
def IsSphereMedian {n : ℕ} (ℓ : SymmetricNorm n) (m : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | m ≤ ℓ x} ∧
    (1 / 2 : ℝ) ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ m}

/-- The canonical median `M_ℓ` of `ℓ(X)` for `X ∼ Unif(S^{n-1})` (`main.tex:741`). -/
noncomputable def sphereMedian {n : ℕ} (ℓ : SymmetricNorm n) : ℝ :=
  sInf {t : ℝ | (1 / 2 : ℝ) ≤
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ t}}

theorem uniformSphereMeasure_real_univ {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real Set.univ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin n))
  simp [Measure.real]

/-- The spherical median `sphereMedian ℓ` satisfies `IsSphereMedian ℓ (sphereMedian ℓ)`. -/
theorem isSphereMedian_sphereMedian {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) :
    IsSphereMedian ℓ (sphereMedian ℓ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let S : Set ℝ := {t : ℝ | (1 / 2 : ℝ) ≤ μ.real {x | ℓ x ≤ t}}
  have hS_ne : S.Nonempty := by
    refine ⟨sphereMax ℓ, ?_⟩
    have huniv : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ sphereMax ℓ} =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ apply_le_sphereMax ℓ x
    change (1 / 2 : ℝ) ≤ μ.real {x | ℓ x ≤ sphereMax ℓ}
    rw [huniv, uniformSphereMeasure_real_univ hn]
    norm_num
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro t ht
    by_contra hlt
    push Not at hlt
    have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hlt.trans_le (ℓ.apply_nonneg x)
    have hle : (1 / 2 : ℝ) ≤ μ.real {x | ℓ x ≤ t} := ht
    rw [hempty, measureReal_empty] at hle
    norm_num at hle
  set m := sInf S
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ℓ x) :=
    ℓ.continuous.comp continuous_subtype_val
  have hle_m : (1 / 2 : ℝ) ≤ μ.real {x | ℓ x ≤ m} := by
    have hseq : ∀ k : ℕ, (1 / 2 : ℝ) ≤ μ.real {x | ℓ x ≤ m + 1 / ((k : ℝ) + 1)} := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨t, htS, htm⟩ := Real.lt_sInf_add_pos hS_ne hk_pos
      have hsub : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ t} ⊆
          {x | ℓ x ≤ m + 1 / ((k : ℝ) + 1)} := fun x hx ↦ hx.trans htm.le
      exact htS.trans (measureReal_mono hsub)
    have hinter :
        (⋂ k : ℕ, {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ℓ x ≤ m + 1 / ((k : ℝ) + 1)}) =
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ m} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx
        by_contra hgt
        push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        have hxk := hx k
        linarith
      · intro hx k
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hanti : Antitone (fun k : ℕ ↦
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ℓ x ≤ m + 1 / ((k : ℝ) + 1)}) := by
      intro a b hab x hx
      have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hx' : ℓ x ≤ m + 1 / ((b : ℝ) + 1) := hx
      change ℓ x ≤ m + 1 / ((a : ℝ) + 1)
      linarith
    have hmeas : ∀ k : ℕ, MeasurableSet
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ℓ x ≤ m + 1 / ((k : ℝ) + 1)} := fun k ↦
      (isClosed_le hcont continuous_const).measurableSet
    have htend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (hmeas k).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter] at htend
    have htendReal : Filter.Tendsto
        (fun k : ℕ ↦ μ.real {x | ℓ x ≤ m + 1 / ((k : ℝ) + 1)}) Filter.atTop
        (nhds (μ.real {x | ℓ x ≤ m})) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
    exact ge_of_tendsto htendReal (Filter.Eventually.of_forall hseq)
  have hge_m : (1 / 2 : ℝ) ≤ μ.real {x | m ≤ ℓ x} := by
    have hlt_le : μ.real {x | ℓ x < m} ≤ 1 / 2 := by
      have hunion :
          (⋃ k : ℕ, {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            ℓ x ≤ m - 1 / ((k : ℝ) + 1)}) =
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x < m} := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk⟩
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨k, by linarith⟩
      have hmono : Monotone (fun k : ℕ ↦
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            ℓ x ≤ m - 1 / ((k : ℝ) + 1)}) := by
        intro a b hab x hx
        have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        have hx' : ℓ x ≤ m - 1 / ((a : ℝ) + 1) := hx
        change ℓ x ≤ m - 1 / ((b : ℝ) + 1)
        linarith
      have hseq : ∀ k : ℕ, μ.real {x | ℓ x ≤ m - 1 / ((k : ℝ) + 1)} ≤ 1 / 2 := by
        intro k
        by_contra hgt
        push Not at hgt
        have hmem : m - 1 / ((k : ℝ) + 1) ∈ S := hgt.le
        have hle := csInf_le hS_bdd hmem
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [hunion] at htend
      have htendReal : Filter.Tendsto
          (fun k : ℕ ↦ μ.real {x | ℓ x ≤ m - 1 / ((k : ℝ) + 1)}) Filter.atTop
          (nhds (μ.real {x | ℓ x < m})) :=
        (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
      exact le_of_tendsto htendReal (Filter.Eventually.of_forall hseq)
    have hcompl :
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | m ≤ ℓ x} =
          {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x < m}ᶜ := by
      ext x; simp [not_lt]
    have hmeas_lt : MeasurableSet
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x < m} :=
      (isOpen_lt hcont continuous_const).measurableSet
    rw [hcompl, measureReal_compl hmeas_lt, uniformSphereMeasure_real_univ hn]
    linarith
  exact ⟨hge_m, hle_m⟩

/-- **Uniqueness of the spherical median** (`main.tex:741`): every symmetric norm on `ℝⁿ` (`n ≥ 1`)
has a unique median on `S^{n-1}` under `uniformSphereMeasure`. -/
theorem existsUnique_isSphereMedian {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) :
    ∃! m : ℝ, IsSphereMedian ℓ m := by
  refine ⟨sphereMedian ℓ, isSphereMedian_sphereMedian hn ℓ, ?_⟩
  intro m hm
  by_contra hne
  have hcases : m < sphereMedian ℓ ∨ sphereMedian ℓ < m := lt_or_gt_of_ne hne
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ℓ x) :=
    ℓ.continuous.comp continuous_subtype_val
  have hgap : ∀ {a b : ℝ}, a < b → IsSphereMedian ℓ a → IsSphereMedian ℓ b → False := by
    intro a b hab ha hb
    let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := {x | a < ℓ x ∧ ℓ x < b}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    have hU_zero : μ U = 0 := by
      have hdisj : Disjoint {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ a}
          {x | b ≤ ℓ x} := Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr (h2.trans h1) hab
      have hmeas_a :
          MeasurableSet {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ a} :=
        (isClosed_le hcont continuous_const).measurableSet
      have hmeas_b :
          MeasurableSet {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | b ≤ ℓ x} :=
        (isClosed_le continuous_const hcont).measurableSet
      have hsub : U ⊆ ({x | ℓ x ≤ a} ∪ {x | b ≤ ℓ x})ᶜ := by
        intro x ⟨h1, h2⟩ hx
        rcases hx with hx | hx
        · exact not_lt.mpr hx h1
        · exact not_lt.mpr hx h2
      have hsum_ge : 1 ≤ μ.real ({x | ℓ x ≤ a} ∪ {x | b ≤ ℓ x}) := by
        rw [measureReal_union hdisj hmeas_b]
        linarith [ha.2, hb.1]
      have hcompl0 : μ.real ({x | ℓ x ≤ a} ∪ {x | b ≤ ℓ x})ᶜ = 0 := by
        rw [measureReal_compl (hmeas_a.union hmeas_b), uniformSphereMeasure_real_univ hn]
        have hle1 : μ.real ({x | ℓ x ≤ a} ∪ {x | b ≤ ℓ x}) ≤ 1 := by
          have huniv : μ.real Set.univ = 1 := uniformSphereMeasure_real_univ hn
          exact (measureReal_mono (Set.subset_univ _)).trans huniv.le
        linarith
      have hU_real0 : μ.real U = 0 :=
        le_antisymm ((measureReal_mono hsub).trans hcompl0.le) measureReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp hU_real0 |>.resolve_right (measure_ne_top μ U)
    have hU_empty : U = ∅ := by
      by_contra hneU
      obtain ⟨x, hxU⟩ := Set.nonempty_iff_ne_empty.mpr hneU
      have hmem_supp : x ∈ μ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]
        exact Set.mem_univ x
      have hpos : 0 < μ U :=
        ((Measure.mem_support_iff_forall x).mp hmem_supp) U (hU_open.mem_nhds hxU)
      exact hpos.ne' hU_zero
    by_cases hn2 : n = 1
    · subst hn2
      let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      have hconst : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℓ x = ℓ e0 := by
        intro x
        have hx : |x.val 0| = 1 := by
          have hnorm := mem_sphere_zero_iff_norm.mp x.property
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
            Real.norm_eq_abs] at hnorm
          exact hnorm
        rw [← ℓ.map_abs' x.val, ← ℓ.map_abs' e0.val]
        congr 1
        ext i
        fin_cases i
        simp [absVec_apply, hx, e0]
      have hle_a : ℓ e0 ≤ a := by
        by_contra hgt
        push Not at hgt
        have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | ℓ x ≤ a} = ∅ := by
          ext x; simp [hconst x, not_le.mpr hgt]
        have h := ha.2
        simp [hempty] at h
        norm_num at h
      have hge_b : b ≤ ℓ e0 := by
        by_contra hlt
        push Not at hlt
        have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | b ≤ ℓ x} = ∅ := by
          ext x; simp [hconst x, not_le.mpr hlt]
        have h := hb.1
        simp [hempty] at h
        norm_num at h
      linarith
    · have hn_ge2 : 2 ≤ n := by omega
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast hn_ge2
      have hconn_sph : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        isConnected_sphere hrank 0 zero_le_one
      have hconn_img : IsConnected (ℓ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        hconn_sph.image ℓ ℓ.continuous.continuousOn
      have hex_le : ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℓ x ≤ a := by
        by_contra hall
        push Not at hall
        have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ a} = ∅ := by
          ext x; simp [not_le.mpr (hall x.val x.property)]
        have h := ha.2
        simp [hempty] at h
        norm_num at h
      have hex_ge : ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, b ≤ ℓ x := by
        by_contra hall
        push Not at hall
        have hempty : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | b ≤ ℓ x} = ∅ := by
          ext x; simp [not_le.mpr (hall x.val x.property)]
        have h := hb.1
        simp [hempty] at h
        norm_num at h
      obtain ⟨x₁, hx₁, hle1⟩ := hex_le
      obtain ⟨x₂, hx₂, hge2⟩ := hex_ge
      have hmid_mem : (a + b) / 2 ∈ ℓ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        hconn_img.isPreconnected.Icc_subset ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          ⟨by linarith, by linarith⟩
      obtain ⟨xm, hxm, hlm⟩ := hmid_mem
      have hm_in_U : (⟨xm, hxm⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ U :=
        ⟨by linarith, by linarith⟩
      rw [hU_empty] at hm_in_U
      exact hm_in_U
  rcases hcases with hlt | hgt
  · exact hgap hlt hm (isSphereMedian_sphereMedian hn ℓ)
  · exact hgap hgt (isSphereMedian_sphereMedian hn ℓ) hm

theorem sphereMedian_pos {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) : 0 < sphereMedian ℓ := by
  obtain ⟨c, hc, hle⟩ := ℓ.exists_pos_mul_norm_le
  by_contra hnotpos
  push Not at hnotpos
  have hmed := (isSphereMedian_sphereMedian hn ℓ).2
  have hempty :
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ sphereMedian ℓ} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hnorm := mem_sphere_zero_iff_norm.mp x.property
    have hxpos : 0 < ℓ x := lt_of_lt_of_le (by simpa [hnorm] using hc) (hle x)
    linarith
  simp [hempty] at hmed
  norm_num at hmed

theorem sphereMedian_le_sphereMax {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) :
    sphereMedian ℓ ≤ sphereMax ℓ := by
  by_contra hgt
  push Not at hgt
  have hmed := (isSphereMedian_sphereMedian hn ℓ).1
  have hempty :
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | sphereMedian ℓ ≤ ℓ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt (apply_le_sphereMax ℓ x) hgt
  simp [hempty] at hmed
  norm_num at hmed

private theorem uniformSphereMeasure_real_union_le_one {n : ℕ} (hn : 1 ≤ n)
    {s t : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hdisj : Disjoint s t) (ht : MeasurableSet t) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real s +
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real t ≤ 1 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hle1 : μ.real (s ∪ t) ≤ 1 := by
    have huniv : μ.real Set.univ = 1 := uniformSphereMeasure_real_univ hn
    exact (measureReal_mono (Set.subset_univ _)).trans huniv.le
  rwa [measureReal_union hdisj ht] at hle1

/-- If `Pr[ℓ(X) ≤ t] > 1/2`, then `sphereMedian ℓ ≤ t`. -/
theorem sphereMedian_le_of_measureReal_le_gt_half {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n)
    {t : ℝ}
    (ht : (1 / 2 : ℝ) <
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ t}) :
    sphereMedian ℓ ≤ t := by
  by_contra hgt
  push Not at hgt
  have hdisj : Disjoint
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ t}
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | sphereMedian ℓ ≤ ℓ x} :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr (h2.trans h1) hgt
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ℓ x) :=
    ℓ.continuous.comp continuous_subtype_val
  have hmeas : MeasurableSet
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | sphereMedian ℓ ≤ ℓ x} :=
    (isClosed_le continuous_const hcont).measurableSet
  have hmed := (isSphereMedian_sphereMedian hn ℓ).1
  have hle1 := uniformSphereMeasure_real_union_le_one hn hdisj hmeas
  linarith

/-- If `Pr[t ≤ ℓ(X)] > 1/2`, then `t ≤ sphereMedian ℓ`. -/
theorem le_sphereMedian_of_measureReal_ge_gt_half {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n)
    {t : ℝ}
    (ht : (1 / 2 : ℝ) <
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | t ≤ ℓ x}) :
    t ≤ sphereMedian ℓ := by
  by_contra hlt
  push Not at hlt
  have hdisj : Disjoint
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ℓ x ≤ sphereMedian ℓ}
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | t ≤ ℓ x} :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr (h2.trans h1) hlt
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ℓ x) :=
    ℓ.continuous.comp continuous_subtype_val
  have hmeas : MeasurableSet
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | t ≤ ℓ x} :=
    (isClosed_le continuous_const hcont).measurableSet
  have hmed := (isSphereMedian_sphereMedian hn ℓ).2
  have hle1 := uniformSphereMeasure_real_union_le_one hn hdisj hmeas
  linarith

/-- If `∀ x ∈ S^{n-1}, c ≤ ℓ x`, then `c ≤ sphereMedian ℓ`. -/
theorem le_sphereMedian_of_forall_le {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) {c : ℝ}
    (hc : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, c ≤ ℓ x) :
    c ≤ sphereMedian ℓ := by
  refine le_sphereMedian_of_measureReal_ge_gt_half hn ℓ ?_
  have huniv : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | c ≤ ℓ x} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hc
  rw [huniv, uniformSphereMeasure_real_univ hn]
  norm_num

/-- **Modulus of concentration** `mc(ℓ) = b_ℓ / M_ℓ` (`main.tex:739-743`). -/
noncomputable def mc {n : ℕ} (ℓ : SymmetricNorm n) : ℝ :=
  sphereMax ℓ / sphereMedian ℓ

theorem mc_eq {n : ℕ} (ℓ : SymmetricNorm n) : mc ℓ = sphereMax ℓ / sphereMedian ℓ := by
  rfl

theorem one_le_mc {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) : 1 ≤ mc ℓ := by
  rw [mc, one_le_div (sphereMedian_pos hn ℓ)]
  exact sphereMedian_le_sphereMax hn ℓ

/-- **Maximum modulus of concentration** `mmc(ℓ) = max_{1 ≤ k ≤ n} mc(ℓ^{(k)})`
(`main.tex:748-751`). -/
noncomputable def mmc {n : ℕ} (ℓ : SymmetricNorm n) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k ↦ if hk : k ≤ n then mc (ℓ.restrict hk) else 1)
  else 1

theorem mc_restrict_le_mmc {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ℓ : SymmetricNorm n) :
    mc (ℓ.restrict hkn) ≤ mmc ℓ := by
  have hn : 1 ≤ n := hk1.trans hkn
  simp only [mmc, hn, ↓reduceDIte]
  have hle := Finset.le_sup' (f := fun j ↦ if hj : j ≤ n then mc (ℓ.restrict hj) else 1)
    (b := k) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  simpa [hkn] using hle

theorem one_le_mmc {n : ℕ} (ℓ : SymmetricNorm n) : 1 ≤ mmc ℓ := by
  by_cases hn : 1 ≤ n
  · exact (one_le_mc hn (ℓ.restrict le_rfl)).trans (mc_restrict_le_mmc hn le_rfl ℓ)
  · simp [mmc, hn]

theorem mmc_le_iff {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) {B : ℝ} :
    mmc ℓ ≤ B ↔ ∀ k, 1 ≤ k → ∀ (hkn : k ≤ n), mc (ℓ.restrict hkn) ≤ B := by
  constructor
  · intro h k hk1 hkn
    exact (mc_restrict_le_mmc hk1 hkn ℓ).trans h
  · intro h
    simp only [mmc, hn, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    simpa [hkn] using h k hk1 hkn

end Papers.arxiv_2109_01635
