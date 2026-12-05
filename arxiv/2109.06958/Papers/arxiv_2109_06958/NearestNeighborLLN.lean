module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.NearestNeighborMoments

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Nearest-Neighbor Law of Large Numbers (`lem:large-numbers`, `lem:random`)

This module proves Lemma `lem:large-numbers` (Penrose 2003, Theorem 2.4 for Euclidean nearest
neighbors) and Lemma `lem:random` from Section 4.2 of Mathieu and Zhou (`arXiv:2109.06958`),
completely from standard Lean axioms.

## Main results

- `nearestNeighbor_wlln_rayleigh`: weak law of large numbers (via `L²` convergence) for
  `(1 / n) ∑_{x ∈ V} φ(√n · δ(x, V \ {x}))` converging in probability to
  `∫ r in (0, ∞), φ(r) · 2 π r exp(-π r²)` for any bounded nonnegative measurable `φ`.
- `nearestNeighbor_wlln` (`lem:large-numbers`): exact statement comparing with `E[φ(δ_P)]` for a
  unit-intensity homogeneous Poisson point process on `ℝ²`.
- `random_nn_sum_lower_bound` (`lem:random`): a.a.s. uniform lower bound
  `∑_{x ∈ U} δ(x, V \ {x}) > (ξ_λ - ε) √n` over all subsets `U ⊆ V` with `|U| > (λ + ε/2) n`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958


section WeakLawAndLemmaRandom

private theorem sample_fin_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ) :
    let ν := uniformMeasure unitSquare
    AEMeasurable (fun ω (i : Fin n) ↦ X i.val ω) P ∧
    P.map (fun ω (i : Fin n) ↦ X i.val ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
  intro ν
  rw [isUniformIID_iff] at hX
  obtain ⟨hProb, hInd, hLaw⟩ := hX
  have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ X i.val ω) P := fun i ↦ (hLaw i.val).aemeasurable
  have hmap : P.map (fun ω (i : Fin n) ↦ X i.val ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
    have hInd_fin : iIndepFun (fun (i : Fin n) ω ↦ X i.val ω) P :=
      hInd.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hInd_fin]
    congr 1; funext i
    exact (hLaw i.val).map_eq
  exact ⟨aemeasurable_pi_iff.mpr hmeas, hmap⟩

/-- Almost surely the first `n` i.i.d. uniform points on `[0, 1]²` are pairwise distinct. -/
theorem ae_injective_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i.val ω) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  let ν := uniformMeasure unitSquare
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  obtain ⟨haem, hmap⟩ := sample_fin_law hX n
  have hpair_zero : ∀ i j : Fin n, i ≠ j →
      (Measure.pi (fun _ : Fin n ↦ ν)) { x : Fin n → Plane | x i = x j } = 0 := by
    intro i j hij
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      cases m with
      | zero => exact (hij (Fin.ext (by omega))).elim
      | succ m' =>
        let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ Plane) i
        let j' : Fin (m' + 1) := (Fin.exists_succAbove_eq hij.symm).choose
        have hj' : i.succAbove j' = j := (Fin.exists_succAbove_eq hij.symm).choose_spec
        let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ Plane) j'
        let e := e₁.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Plane) e₂)
        have mp : MeasurePreserving e (Measure.pi (fun _ : Fin (m' + 2) ↦ ν))
            (ν.prod (ν.prod (Measure.pi (fun _ : Fin m' ↦ ν)))) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ν) i).trans
            ((MeasurePreserving.id ν).prod
              (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ν) j'))
        have hdiag : { x : Fin (m' + 2) → Plane | x i = x j } =
            e ⁻¹' { q : Plane × (Plane × (Fin m' → Plane)) | q.1 = q.2.1 } := by
          ext x
          change x i = x j ↔ x i = x (i.succAbove j')
          rw [hj']
        have hmD : MeasurableSet { q : Plane × (Plane × (Fin m' → Plane)) | q.1 = q.2.1 } :=
          measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
        rw [hdiag, mp.measure_preimage hmD.nullMeasurableSet, Measure.prod_apply hmD]
        have hzero : ∀ p : Plane,
            (ν.prod (Measure.pi (fun _ : Fin m' ↦ ν)))
              { q : Plane × (Fin m' → Plane) | p = q.1 } = 0 := by
          intro p
          have hpre : { q : Plane × (Fin m' → Plane) | p = q.1 } =
              ({p} : Set Plane) ×ˢ Set.univ := by
            ext ⟨q₁, y⟩; simp [eq_comm]
          rw [hpre, Measure.prod_prod]
          have hsing : ν {p} = 0 := by
            change uniformMeasure unitSquare {p} = 0
            rw [uniformMeasure_unitSquare, Measure.restrict_apply (measurableSet_singleton p)]
            exact measure_mono_null Set.inter_subset_left (by simp)
          rw [hsing, zero_mul]
        change ∫⁻ p, (ν.prod (Measure.pi (fun _ : Fin m' ↦ ν)))
            { q : Plane × (Fin m' → Plane) | p = q.1 } ∂ν = 0
        simp_rw [hzero]
        simp
  have hbad_zero : (Measure.pi (fun _ : Fin n ↦ ν))
      { x : Fin n → Plane | ¬ Function.Injective x } = 0 := by
    have hsub : { x : Fin n → Plane | ¬ Function.Injective x } ⊆
        ⋃ (i : Fin n) (j : Fin n), if i ≠ j then { x : Fin n → Plane | x i = x j } else ∅ := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
      obtain ⟨i, j, heq, hne⟩ := hx
      simp only [Set.mem_iUnion]
      exact ⟨i, j, by simp [hne, heq]⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
    split_ifs with hij
    · exact hpair_zero i j hij
    · exact measure_empty
  have hm_bad : MeasurableSet { x : Fin n → Plane | ¬ Function.Injective x } := by
    have heq : { x : Fin n → Plane | ¬ Function.Injective x } =
        ⋃ (i : Fin n) (j : Fin n), if i ≠ j then { x : Fin n → Plane | x i = x j } else ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion]
      constructor
      · rintro ⟨i, j, heq, hne⟩; exact ⟨i, j, by simp [hne, heq]⟩
      · rintro ⟨i, j, hij⟩
        split_ifs at hij with hne
        · exact ⟨i, j, hij, hne⟩
        · exact False.elim hij
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    split_ifs
    · exact measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    · exact MeasurableSet.empty
  have hP_zero : P ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹'
      { x : Fin n → Plane | ¬ Function.Injective x }) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable haem hm_bad, hmap, hbad_zero]
  rw [ae_iff]
  exact hP_zero

/-- Almost surely `sampleFinset X n ω` has cardinality `n` for all `n`. -/
theorem ae_card_sampleFinset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ) :
    ∀ᵐ ω ∂P, (sampleFinset X n ω).card = n := by
  classical
  filter_upwards [ae_injective_sample hX n] with ω hinj
  rw [sampleFinset_eq_image_range]
  have hinj_range : Set.InjOn (fun i : ℕ ↦ X i ω) (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    exact congrArg Fin.val (hinj (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hab)
  rw [Finset.card_image_of_injOn hinj_range, Finset.card_range]

/-- Weak law of large numbers (Rayleigh-integral form) for rescaled Euclidean nearest-neighbor
distances on `[0, 1]²`. -/
theorem nearestNeighbor_wlln_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r) {M : ℝ} (hφM : ∀ r, φ r ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    let Iφ := ∫ r in Set.Ioi (0 : ℝ), φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
    EventAAS P (fun n ↦ { ω |
      |(1 / (n : ℝ)) *
        ∑ x ∈ sampleFinset X n ω,
          φ (Real.sqrt (n : ℝ) * nnDist x ((sampleFinset X n ω).erase x)) - Iφ| < ε }) := by
  classical
  intro Iφ
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  let ν := uniformMeasure unitSquare
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  let S (n : ℕ) (x : Fin n → Plane) : ℝ :=
    (1 / (n : ℝ)) * ∑ i : Fin n, φ (Real.sqrt (n : ℝ) * coordNNDist n i x)
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hφ.comp (measurable_const.mul (measurable_coordNNDist n i)))
  have hL2 : Tendsto (fun n : ℕ ↦
      ∫ x, (S n x - Iφ) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ ν)) atTop (𝓝 0) := by
    have hE1 := tendsto_first_moment hφ hφ0 hφM
    have hE2 := tendsto_second_moment hφ hφ0 hφM
    have hinv : Tendsto (fun n : ℕ ↦ M ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (M ^ 2)
    have hfrac : Tendsto (fun n : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        M ^ 2 / (n : ℝ) +
        (((n : ℝ) - 1) / (n : ℝ)) *
          (if h : 4 ≤ n then
            ∫ x, φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨0, by omega⟩ x) *
                φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨1, by omega⟩ x)
              ∂Measure.pi (fun _ : Fin n ↦ ν)
          else 0) -
        2 * Iφ *
          (if h : 2 ≤ n then
            ∫ x, φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨0, by omega⟩ x)
              ∂Measure.pi (fun _ : Fin n ↦ ν)
          else 0) +
        Iφ ^ 2) atTop (𝓝 0) := by
      have h := ((hinv.add (hfrac.mul hE2)).sub (hE1.const_mul (2 * Iφ))).add
        (tendsto_const_nhds (x := Iφ ^ 2))
      have hval : 0 + 1 * Iφ ^ 2 - 2 * Iφ * Iφ + Iφ ^ 2 = 0 := by ring
      rwa [hval] at h
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hn2 : 2 ≤ n := by omega
    simp only [hn4, hn2, ↓reduceDIte]
    let μn := Measure.pi (fun _ : Fin n ↦ ν)
    let f (i : Fin n) (x : Fin n → Plane) : ℝ := φ (Real.sqrt (n : ℝ) * coordNNDist n i x)
    have hf_int : ∀ i : Fin n, Integrable (f i) μn := fun i ↦
      Integrable.of_bound
        (hφ.comp (measurable_const.mul (measurable_coordNNDist n i))).aestronglyMeasurable
        M (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφM _)
    have hf2_int : ∀ i j : Fin n, Integrable (fun x ↦ f i x * f j x) μn := fun i j ↦
      Integrable.of_bound
        ((hφ.comp (measurable_const.mul (measurable_coordNNDist n i))).mul
          (hφ.comp (measurable_const.mul (measurable_coordNNDist n j)))).aestronglyMeasurable
        (M ^ 2) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hφ0 _) (hφ0 _)), sq]
          exact mul_le_mul (hφM _) (hφM _) (hφ0 _) hM0)
    have hS_int : Integrable (S n) μn :=
      (integrable_finsetSum _ fun i _ ↦ hf_int i).const_mul _
    have hS2_int : Integrable (fun x ↦ (S n x) ^ 2) μn := by
      have hbd : ∀ x, 0 ≤ S n x ∧ S n x ≤ M := fun x ↦ by
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hφ0 _), ?_⟩
        calc S n x ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφM _) (by positivity)
          _ = M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hn0 : (n : ℝ) ≠ 0 := by positivity
              field_simp [hn0]
      exact Integrable.of_bound ((hS_meas n).pow_const 2).aestronglyMeasurable (M ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq, sq]
          exact mul_le_mul (hbd x).2 (hbd x).2 (hbd x).1 hM0)
    have hexpand : ∫ x, (S n x - Iφ) ^ 2 ∂μn =
        (∫ x, (S n x) ^ 2 ∂μn) - 2 * Iφ * (∫ x, S n x ∂μn) + Iφ ^ 2 := by
      have h1 : (fun x ↦ (S n x - Iφ) ^ 2) = fun x ↦ (S n x) ^ 2 - 2 * Iφ * S n x + Iφ ^ 2 := by
        ext x; ring
      have hsub_int : Integrable (fun x ↦ (S n x) ^ 2 - 2 * Iφ * S n x) μn :=
        hS2_int.sub (hS_int.const_mul (2 * Iφ))
      rw [h1, integral_add hsub_int (integrable_const _),
        integral_sub hS2_int (hS_int.const_mul (2 * Iφ)), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    rw [hexpand]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel (by omega : 2 ≤ n)).symm⟩
    have hm1 : 1 ≤ m := by omega
    have hsym1 : ∀ i : Fin (m + 2), ∫ x, f i x ∂μn = ∫ x, f ⟨0, by omega⟩ x ∂μn := by
      intro i
      have hpi : ∀ a : Fin (m + 2), ∫ x, f a x ∂μn =
          ∫ q : Plane × (Fin (m + 1) → Plane),
            φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo q.1 q.2)
            ∂(ν.prod (Measure.pi (fun _ : Fin (m + 1) ↦ ν))) := fun a ↦ by
        let ea := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Plane) a
        have mpa := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) a
        have hcomp : ∀ x, f a x =
            φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo (ea x).1 (ea x).2) := fun x ↦ by
          dsimp only [f, ea]
          rw [coordNNDist_eq_minDistTo_piFinSuccAbove (by omega : 1 ≤ m + 1) a x]; rfl
        simp_rw [hcomp]
        exact mpa.integral_comp'
          (g := fun q : Plane × (Fin (m + 1) → Plane) ↦
            φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo q.1 q.2))
      rw [hpi i, hpi ⟨0, by omega⟩]
    have hsym2 : ∀ i j : Fin (m + 2), i ≠ j →
        ∫ x, f i x * f j x ∂μn = ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn := by
      intro i j hij
      have hpair_int : ∀ a b : Fin (m + 2), a ≠ b →
          ∫ x, f a x * f b x ∂μn =
            ∫ q : Plane × (Plane × (Fin m → Plane)),
              φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.1 q.2.1) (minDistTo q.1 q.2.2)) *
              φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.2.1 q.1) (minDistTo q.2.1 q.2.2))
              ∂(ν.prod (ν.prod (Measure.pi (fun _ : Fin m ↦ ν)))) := fun a b hab ↦ by
        let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Plane) a
        let b' : Fin (m + 1) := (Fin.exists_succAbove_eq hab.symm).choose
        let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Plane) b'
        let e := e₁.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Plane) e₂)
        have mp : MeasurePreserving e μn (ν.prod (ν.prod (Measure.pi (fun _ : Fin m ↦ ν)))) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) a).trans
            ((MeasurePreserving.id ν).prod
              (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) b'))
        have hcomp : ∀ x, f a x * f b x =
            φ (Real.sqrt ((m + 2 : ℕ) : ℝ) *
              min (dist (e x).1 (e x).2.1) (minDistTo (e x).1 (e x).2.2)) *
            φ (Real.sqrt ((m + 2 : ℕ) : ℝ) *
              min (dist (e x).2.1 (e x).1) (minDistTo (e x).2.1 (e x).2.2)) := fun x ↦ by
          have hpair := coordNNDist_pair_eq_min hm1 a b hab x
          dsimp only [f, e, e₁, e₂]
          rw [hpair.1, hpair.2]; rfl
        simp_rw [hcomp]
        exact mp.integral_comp' (g := fun q : Plane × (Plane × (Fin m → Plane)) ↦
          φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.1 q.2.1) (minDistTo q.1 q.2.2)) *
          φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.2.1 q.1) (minDistTo q.2.1 q.2.2)))
      rw [hpair_int i j hij, hpair_int ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)]
    have hmean_eq : ∫ x, S (m + 2) x ∂μn = ∫ x, f ⟨0, by omega⟩ x ∂μn := by
      dsimp only [S]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hf_int i]
      simp_rw [hsym1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hsq_le : ∫ x, (S (m + 2) x) ^ 2 ∂μn ≤
        M ^ 2 / ((m + 2 : ℕ) : ℝ) +
        ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) *
          ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn := by
      have hsq_eq : (fun x ↦ (S (m + 2) x) ^ 2) = fun x ↦
          (1 / (((m + 2 : ℕ) : ℝ) ^ 2)) *
            ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), f i x * f j x := by
        ext x
        dsimp only [S, f]
        rw [mul_pow, one_div_pow, sq (∑ i : Fin (m + 2), _), Finset.sum_mul_sum]
      rw [hsq_eq, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf2_int i j]
      have hsplit_i : ∀ i : Fin (m + 2),
          ∫ x, (∑ j : Fin (m + 2), f i x * f j x) ∂μn ≤
            M ^ 2 + (((m + 2 : ℕ) : ℝ) - 1) * ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn := by
        intro i
        rw [integral_finsetSum _ fun j _ ↦ hf2_int i j,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : ∫ x, f i x * f i x ∂μn ≤ M ^ 2 :=
          (integral_mono (hf2_int i i) (integrable_const (M ^ 2)) fun x ↦ by
            rw [sq]; exact mul_le_mul (hφM _) (hφM _) (hφ0 _) hM0).trans
            (by rw [integral_const, probReal_univ, one_smul])
        have hoff : ∑ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase i, ∫ x, f i x * f j x ∂μn =
            (((m + 2 : ℕ) : ℝ) - 1) * ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn := by
          have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase i,
              ∫ x, f i x * f j x ∂μn = ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn :=
            fun j hj ↦ hsym2 i j (Finset.mem_erase.mp hj).1.symm
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m + 2), Nat.cast_one]
        linarith
      have hsum_le : ∑ i : Fin (m + 2), ∫ x, (∑ j : Fin (m + 2), f i x * f j x) ∂μn ≤
          ((m + 2 : ℕ) : ℝ) *
            (M ^ 2 + (((m + 2 : ℕ) : ℝ) - 1) * ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn) := by
        calc _ ≤ ∑ _i : Fin (m + 2),
                (M ^ 2 + (((m +
                  2 : ℕ) : ℝ) - 1) * ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn) :=
              Finset.sum_le_sum fun i _ ↦ hsplit_i i
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / ((m + 2 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (m + 2), ∫ x, (∑ j : Fin (m + 2), f i x * f j x) ∂μn
          ≤ (1 / ((m + 2 : ℕ) : ℝ) ^ 2) *
              (((m + 2 : ℕ) : ℝ) *
                (M ^ 2 + (((m + 2 : ℕ) : ℝ) - 1) *
                  ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M ^ 2 / ((m + 2 : ℕ) : ℝ) +
              ((((m + 2 : ℕ) : ℝ) - 1) / ((m + 2 : ℕ) : ℝ)) *
                ∫ x, f ⟨0, by omega⟩ x * f ⟨1, by omega⟩ x ∂μn := by
            have hn0 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hn0]
    rw [hmean_eq]
    linarith
  have hbad_to_zero : Tendsto (fun n : ℕ ↦
      P.real { ω | ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ| }) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦
        (∫ x, (S n x - Iφ) ^ 2 ∂Measure.pi (fun _ : Fin n ↦ ν)) / ε ^ 2) atTop (𝓝 0) := by
      simpa using hL2.div_const (ε ^ 2)
    refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ ?_) hupper
    obtain ⟨haem, hmap⟩ := sample_fin_law hX n
    let A : Set (Fin n → Plane) := { x | ε ≤ |S n x - Iφ| }
    have hmA : MeasurableSet A :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hS_meas n).sub measurable_const))
    have hpre : { ω | ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ| } =
        (fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' A := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable haem hmA, hmap]
    let μn := Measure.pi (fun _ : Fin n ↦ ν)
    have hsq_int : Integrable (fun x ↦ (S n x - Iφ) ^ 2) μn := by
      have hbd : ∀ x, |S n x| ≤ M := fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hφ0 _))]
        cases n with
        | zero => simp [hM0]
        | succ k =>
          calc S (k + 1) x ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ∑ _i : Fin (k + 1), M :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφM _) (by positivity)
            _ = M := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hk0]
      exact Integrable.of_bound
        (((hS_meas n).sub measurable_const).pow_const 2).aestronglyMeasurable
        ((M + |Iφ|) ^ 2) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : |S n x - Iφ| ≤ M + |Iφ| := le_trans (abs_sub _ _) (by linarith [hbd x])
          have hsq : (S n x - Iφ) ^ 2 = |S n x - Iφ| ^ 2 := (sq_abs _).symm
          rw [hsq]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
    have hmarkov : ε ^ 2 * μn.real A ≤ ∫ x, (S n x - Iφ) ^ 2 ∂μn := by
      calc ε ^ 2 * μn.real A = ∫ _x in A, ε ^ 2 ∂μn := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A, (S n x - Iφ) ^ 2 ∂μn :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hsq_int.integrableOn hmA fun x hx ↦ by
                rw [← sq_abs (S n x - Iφ)]
                exact pow_le_pow_left₀ (le_of_lt hε) hx 2
        _ ≤ ∫ x, (S n x - Iφ) ^ 2 ∂μn :=
            setIntegral_le_integral hsq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← measureReal_def, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact hmarkov
  have haas_S : EventAAS P (fun n ↦ { ω | |S n (fun i : Fin n ↦ X i.val ω) - Iφ| < ε }) := by
    rw [eventAAS_iff]
    have h1 : Tendsto (fun n ↦ 1 - P.real { ω | ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ| })
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hbad_to_zero
    refine h1.congr fun n ↦ ?_
    obtain ⟨haem, _⟩ := sample_fin_law hX n
    have hm_set : NullMeasurableSet { ω | ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ| } P := by
      have hmS : MeasurableSet { x : Fin n → Plane | ε ≤ |S n x - Iφ| } :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hS_meas n).sub measurable_const))
      refine ((haem.measurable_mk hmS).nullMeasurableSet).congr ?_
      filter_upwards [haem.ae_eq_mk] with ω hω
      change (haem.mk _ ω ∈ { x : Fin n → Plane | ε ≤ |S n x - Iφ| }) ↔
        (ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ|)
      rw [← hω]; rfl
    have hcompl : { ω | |S n (fun i : Fin n ↦ X i.val ω) - Iφ| < ε } =
        { ω | ε ≤ |S n (fun i : Fin n ↦ X i.val ω) - Iφ| }ᶜ := by ext ω; simp [not_le]
    rw [hcompl, measureReal_def, measureReal_def, prob_compl_eq_one_sub₀ hm_set,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [eventAAS_iff] at haas_S ⊢
  refine haas_S.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  rw [measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [ae_injective_sample hX n] with ω hinj
  suffices hsum_eq :
      ∑ x ∈ sampleFinset X n ω,
        φ (Real.sqrt (n : ℝ) * nnDist x ((sampleFinset X n ω).erase x)) =
      ∑ i : Fin n, φ (Real.sqrt (n : ℝ) * coordNNDist n i (fun j : Fin n ↦ X j.val ω)) by
    dsimp only [S]; rw [hsum_eq]
  have himg : sampleFinset X n ω =
      (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ X i.val ω) :=
    sampleFinset_eq_image_fin X n ω
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  have herase :
      ((Finset.univ : Finset (Fin n)).image (fun j : Fin n ↦ X j.val ω)).erase (X i.val ω) =
      ((Finset.univ : Finset (Fin n)).erase i).image (fun j : Fin n ↦ X j.val ω) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hp, j, rfl⟩; exact ⟨j, fun hji ↦ hp (by rw [hji]), rfl⟩
    · rintro ⟨j, hji, rfl⟩; exact ⟨fun h ↦ hji (hinj h), j, rfl⟩
  rw [herase]
  have hne : ((Finset.univ : Finset (Fin n)).erase i).Nonempty := by
    have hcard : 1 ≤ ((Finset.univ : Finset (Fin n)).erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  rw [nnDist_eq_inf' (hne.image _), coordNNDist_eq_inf' i _ hne, Finset.inf'_image]
  rfl

/-- **Lemma `lem:large-numbers`** (Penrose 2003, Thm 2.4; `main.tex:746-753`): for a homogeneous
unit-intensity Poisson point process `N` on `ℝ²` with closest-point distance `δ_P` to the origin,
`n` i.i.d. uniform random points `V` in `[0, 1]²`, and any bounded nonnegative measurable function
`φ : ℝ → ℝ`, `(1 / n) ∑_{x ∈ V} φ(√n · δ(x, V \ {x})) → E[φ(δ_P)]` in probability (a.a.s.). -/
theorem nearestNeighbor_wlln {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P_pois : Measure Ω'} {X : ℕ → Ω → Plane} {N : Ω' → Measure Plane}
    (hX : IsUniformIID P X unitSquare)
    (hP : TauCeti.Probability.IsPoissonRandomMeasure P_pois N volume)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r) {M : ℝ} (hφM : ∀ r, φ r ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    EventAAS P (fun n ↦ { ω |
      |(1 / (n : ℝ)) *
        ∑ x ∈ sampleFinset X n ω,
          φ (Real.sqrt (n : ℝ) * nnDist x ((sampleFinset X n ω).erase x)) -
        ∫ ω', φ (poissonNNDist N ω') ∂P_pois| < ε }) := by
  rw [integral_poissonNNDist hP hφ]
  exact nearestNeighbor_wlln_rayleigh hX hφ hφ0 hφM hε

private theorem integral_xi_formula {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let r₀ := Real.sqrt ((1 / Real.pi) * Real.log (1 / (1 - lam)))
    ∫ r in Set.Ioi (0 : ℝ),
      (if 0 ≤ r ∧ r ≤ r₀ then r else 0) * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) =
    xi lam := by
  intro r₀
  have h1m : 0 < 1 - lam := by linarith
  have hlog_pos : 0 < Real.log (1 / (1 - lam)) := by
    rw [Real.log_pos_iff (by positivity)]
    exact (one_lt_div h1m).mpr (by linarith)
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = (1 / Real.pi) * Real.log (1 / (1 - lam)) :=
    Real.sq_sqrt (by positivity)
  have hsplit : ∫ r in Set.Ioi (0 : ℝ),
      (if 0 ≤ r ∧ r ≤ r₀ then r else 0) * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) =
      ∫ r in Set.Ioc (0 : ℝ) r₀, r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hmem : r ∈ Set.Ioc (0 : ℝ) r₀
    · have h1 : r ∈ Set.Ioi (0 : ℝ) := hmem.1
      have h2 : 0 ≤ r ∧ r ≤ r₀ := ⟨le_of_lt hmem.1, hmem.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem]
      simp only [h2, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem hmem]
      by_cases h1 : r ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem h1]
        have hnot : ¬ (0 ≤ r ∧ r ≤ r₀) := fun h ↦ hmem ⟨h1, h.2⟩
        simp only [hnot, ↓reduceIte, zero_mul]
      · rw [Set.indicator_of_notMem h1]
  rw [hsplit, ← intervalIntegral.integral_of_le hr₀_nn]
  have hderiv : ∀ r : ℝ,
      HasDerivAt
        (fun t : ℝ ↦ (1 / 2) * TauCeti.Real.erf (Real.sqrt Real.pi * t) -
          t * Real.exp (-Real.pi * t ^ 2))
        (r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) r := by
    intro r
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi * t) (Real.sqrt Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.sqrt Real.pi)
    have herf :=
      ((TauCeti.Real.hasDerivAt_erf (Real.sqrt Real.pi * r)).comp r hlin).const_mul (1 / 2)
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2) (-Real.pi * (2 * r)) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (-Real.pi)
    have hprod := (hasDerivAt_id r).mul hexp_arg.exp
    have hsub := herf.sub hprod
    have hsq_pi : (Real.sqrt Real.pi * r) ^ 2 = Real.pi * r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfun : (fun t : ℝ ↦ (1 / 2) * TauCeti.Real.erf (Real.sqrt Real.pi * t) -
          t * Real.exp (-Real.pi * t ^ 2)) =
        (fun y ↦ (1 / 2) * (TauCeti.Real.erf ∘ HMul.hMul (Real.sqrt Real.pi)) y) -
          id * (fun x ↦ Real.exp (-Real.pi * x ^ 2)) := rfl
    rw [hfun]
    refine hsub.congr_deriv ?_
    simp only [id_eq, hsq_pi, neg_mul]
    field_simp [hpi_ne]
    ring
  have hcont : Continuous (fun r : ℝ ↦ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hcont.intervalIntegrable 0 r₀)]
  simp only [mul_zero, TauCeti.Real.erf_zero, zero_mul, sub_zero]
  rw [xi_eq]
  have harg : Real.sqrt Real.pi * r₀ = Real.sqrt (Real.log (1 / (1 - lam))) := by
    dsimp only [r₀]
    rw [← Real.sqrt_mul (le_of_lt Real.pi_pos)]
    congr 1
    field_simp [Real.pi_pos.ne']
  have hexp : Real.exp (-Real.pi * r₀ ^ 2) = 1 - lam := by
    rw [hr₀_sq]
    have hsimp : -Real.pi * ((1 / Real.pi) * Real.log (1 / (1 - lam))) =
        Real.log (1 - lam) := by
      rw [one_div (1 - lam), Real.log_inv]
      field_simp [Real.pi_pos.ne']
    rw [hsimp, Real.exp_log h1m]
  rw [harg, hexp]
  ring

/-- **Lemma `lem:random`** (`main.tex:756-765`): for `n` i.i.d. uniform random points `V` in
`[0, 1]²` and constants `0 < lam`, `0 < eps` with `lam + eps < 1`, asymptotically almost surely
every subset `U ⊆ V` with `|U| > (lam + eps / 2) * n` satisfies
`∑_{x ∈ U} δ(x, V \ {x}) > (ξ_lam - eps) * √n`. -/
theorem random_nn_sum_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hsum : lam + eps < 1) :
    EventAAS P (fun n ↦ { ω |
      ∀ U : Finset Plane, U ⊆ sampleFinset X n ω →
        (lam + eps / 2) * (n : ℝ) < (U.card : ℝ) →
        (xi lam - eps) * Real.sqrt (n : ℝ) <
          ∑ x ∈ U, nnDist x ((sampleFinset X n ω).erase x) }) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hlam1 : lam < 1 := by linarith
  have h1m : 0 < 1 - lam := by linarith
  let r₀ : ℝ := Real.sqrt ((1 / Real.pi) * Real.log (1 / (1 - lam)))
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = (1 / Real.pi) * Real.log (1 / (1 - lam)) :=
    Real.sq_sqrt (by
      have hlog : 0 < Real.log (1 / (1 - lam)) := by
        rw [Real.log_pos_iff (by positivity)]
        exact (one_lt_div h1m).mpr (by linarith)
      positivity)
  let φ₁ : ℝ → ℝ := fun r ↦ if r ≤ r₀ then 1 else 0
  have hφ₁_meas : Measurable φ₁ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hφ₁_int : ∫ r in Set.Ioi (0 : ℝ),
      φ₁ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) = lam := by
    have hsplit : ∫ r in Set.Ioi (0 : ℝ),
        φ₁ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) =
        ∫ r in Set.Ioc (0 : ℝ) r₀, 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext r
      by_cases hmem : r ∈ Set.Ioc (0 : ℝ) r₀
      · have h1 : r ∈ Set.Ioi (0 : ℝ) := hmem.1
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem]
        simp [φ₁, hmem.2]
      · rw [Set.indicator_of_notMem hmem]
        by_cases h1 : r ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h1]
          have hnot : ¬ r ≤ r₀ := fun h ↦ hmem ⟨h1, h⟩
          simp [φ₁, hnot]
        · rw [Set.indicator_of_notMem h1]
    rw [hsplit, ← intervalIntegral.integral_of_le hr₀_nn]
    have hderiv : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-Real.pi * t ^ 2))
        (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) r := by
      intro r
      have h1 : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2) (-Real.pi * (2 * r)) r := by
        simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (-Real.pi)
      convert h1.exp.neg using 1
      ring
    have hcont : Continuous (fun r : ℝ ↦ 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hcont.intervalIntegrable 0 r₀)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      sub_neg_eq_add]
    have hexp : Real.exp (-Real.pi * r₀ ^ 2) = 1 - lam := by
      rw [hr₀_sq]
      have hsimp : -Real.pi * ((1 / Real.pi) * Real.log (1 / (1 - lam))) = Real.log (1 - lam) := by
        rw [one_div (1 - lam), Real.log_inv]; field_simp [Real.pi_pos.ne']
      rw [hsimp, Real.exp_log h1m]
    rw [hexp]; ring
  let φ₂ : ℝ → ℝ := fun r ↦ if 0 ≤ r ∧ r ≤ r₀ then r else 0
  have hφ₂_meas : Measurable φ₂ :=
    Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) measurable_id measurable_const
  have hφ₂_int : ∫ r in Set.Ioi (0 : ℝ),
      φ₂ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) = xi lam :=
    integral_xi_formula hlam hlam1
  have hE1 := nearestNeighbor_wlln_rayleigh hX hφ₁_meas
    (fun r ↦ by dsimp only [φ₁]; split_ifs <;> norm_num)
    (M := 1) (fun r ↦ by dsimp only [φ₁]; split_ifs <;> norm_num) (show 0 < eps / 2 by linarith)
  rw [hφ₁_int] at hE1
  have hE2 := nearestNeighbor_wlln_rayleigh hX hφ₂_meas
    (fun r ↦ by
      dsimp only [φ₂]
      split_ifs with h
      · exact h.1
      · exact le_rfl)
    (M := r₀)
    (fun r ↦ by
      dsimp only [φ₂]
      split_ifs with h
      · exact h.2
      · exact hr₀_nn) heps
  rw [hφ₂_int] at hE2
  let E1 (n : ℕ) : Set Ω := { ω |
    |(1 / (n : ℝ)) *
      ∑ x ∈ sampleFinset X n ω,
        φ₁ (Real.sqrt (n : ℝ) * nnDist x ((sampleFinset X n ω).erase x)) - lam| < eps / 2 }
  let E2 (n : ℕ) : Set Ω := { ω |
    |(1 / (n : ℝ)) *
      ∑ x ∈ sampleFinset X n ω,
        φ₂ (Real.sqrt (n : ℝ) * nnDist x ((sampleFinset X n ω).erase x)) - xi lam| < eps }
  have hInter : EventAAS P (fun n ↦ E1 n ∩ E2 n) := by
    refine hE1.inter₀ hE2 fun n ↦ ?_
    obtain ⟨haem, _⟩ := sample_fin_law hX n
    let S₂ (x : Fin n → Plane) : ℝ :=
      (1 / (n : ℝ)) * ∑ i : Fin n, φ₂ (Real.sqrt (n : ℝ) * coordNNDist n i x)
    have hS₂_meas : Measurable S₂ := measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦
        hφ₂_meas.comp (measurable_const.mul (measurable_coordNNDist n i)))
    have hmA : NullMeasurableSet
        ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' { x | |S₂ x - xi lam| < eps }) P := by
      have hmS : MeasurableSet { x : Fin n → Plane | |S₂ x - xi lam| < eps } :=
        measurableSet_lt (continuous_abs.measurable.comp (hS₂_meas.sub measurable_const))
          measurable_const
      refine ((haem.measurable_mk hmS).nullMeasurableSet).congr ?_
      filter_upwards [haem.ae_eq_mk] with ω hω
      change (haem.mk _ ω ∈ { x : Fin n → Plane | |S₂ x - xi lam| < eps }) ↔
        ((fun i : Fin n ↦ X i.val ω) ∈ { x : Fin n → Plane | |S₂ x - xi lam| < eps })
      rw [← hω]
    refine hmA.congr ?_
    filter_upwards [ae_injective_sample hX n] with ω hinj
    change (|S₂ (fun i : Fin n ↦ X i.val ω) - xi lam| < eps) ↔ ω ∈ E2 n
    cases n with
    | zero => simp [S₂, E2]
    | succ k =>
      have himg : sampleFinset X (k + 1) ω =
          (Finset.univ : Finset (Fin (k + 1))).image (fun i : Fin (k + 1) ↦ X i.val ω) :=
        sampleFinset_eq_image_fin X (k + 1) ω
      have hsum : ∑ x ∈ sampleFinset X (k + 1) ω,
          φ₂ (Real.sqrt ((k + 1 : ℕ) : ℝ) * nnDist x ((sampleFinset X (k + 1) ω).erase x)) =
          ∑ i : Fin (k + 1),
            φ₂ (Real.sqrt ((k + 1 : ℕ) : ℝ) *
              coordNNDist (k + 1) i (fun j : Fin (k + 1) ↦ X j.val ω)) := by
        rw [himg, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        apply Finset.sum_congr rfl; intro i _; congr 2
        have herase : ((Finset.univ : Finset (Fin (k + 1))).image
            (fun j : Fin (k + 1) ↦ X j.val ω)).erase (X i.val ω) =
            ((Finset.univ : Finset (Fin (k + 1))).erase i).image
              (fun j : Fin (k + 1) ↦ X j.val ω) := by
          ext p
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
          exact ⟨fun ⟨hp, j, h⟩ ↦ ⟨j, fun hji ↦ hp (by rw [← h, hji]), h⟩,
            fun ⟨j, hji, h⟩ ↦ ⟨fun hp ↦ hji (hinj (h.trans hp)), j, h⟩⟩
        rw [herase]
        by_cases hne : ((Finset.univ : Finset (Fin (k + 1))).erase i).Nonempty
        · rw [nnDist_eq_inf' (hne.image _), coordNNDist_eq_inf' i _ hne, Finset.inf'_image]
          rfl
        · have hemp : ((Finset.univ : Finset (Fin (k + 1))).erase i).image
              (fun j : Fin (k + 1) ↦ X j.val ω) = ∅ := by
            rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
          rw [hemp, nnDist_empty, coordNNDist_eq_zero_of_not_nonempty i _ hne]
      dsimp only [S₂, E2, Set.mem_ofPred_eq]
      rw [hsum]
  refine hInter.mono ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1 ω ⟨hω1, hω2⟩ U hUV hUcard
  set V := sampleFinset X n ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set Z := V.filter (fun x ↦ nnDist x (V.erase x) ≤ r₀ / Real.sqrt (n : ℝ))
  have hZ_sum1 : ∑ x ∈ V, φ₁ (Real.sqrt (n : ℝ) * nnDist x (V.erase x)) = (Z.card : ℝ) := by
    have hcongr : ∀ x ∈ V, φ₁ (Real.sqrt (n : ℝ) * nnDist x (V.erase x)) =
        if nnDist x (V.erase x) ≤ r₀ / Real.sqrt (n : ℝ) then 1 else 0 := fun x _ ↦ by
      simp only [φ₁, le_div_iff₀' hsq_pos]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
  have hZ_lt : (Z.card : ℝ) < (lam + eps / 2) * (n : ℝ) := by
    have h1 : (1 / (n : ℝ)) * (Z.card : ℝ) - lam < eps / 2 := by
      rw [← hZ_sum1]
      exact (abs_lt.mp (show |(1 / (n : ℝ)) *
        ∑ x ∈ V, φ₁ (Real.sqrt (n : ℝ) * nnDist x (V.erase x)) - lam| < eps / 2 from hω1)).2
    have h2 : (1 / (n : ℝ)) * (Z.card : ℝ) < lam + eps / 2 := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hn_pos
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hlhs : (1 / (n : ℝ)) * (Z.card : ℝ) * (n : ℝ) = (Z.card : ℝ) := by field_simp [hn0]
    linarith
  have hZU_card : Z.card ≤ U.card := by
    have : (Z.card : ℝ) < (U.card : ℝ) := lt_trans hZ_lt hUcard
    exact le_of_lt (by exact_mod_cast this)
  have hZ_le_U : ∑ x ∈ Z, nnDist x (V.erase x) ≤ ∑ x ∈ U, nnDist x (V.erase x) := by
    have hZ_split : ∑ x ∈ Z, nnDist x (V.erase x) =
        (∑ x ∈ Z ∩ U, nnDist x (V.erase x)) + ∑ x ∈ Z \ U, nnDist x (V.erase x) := by
      have hdisj : Disjoint (Z ∩ U) (Z \ U) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (Z ∩ U) ∪ (Z \ U) = Z := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hU_split : ∑ x ∈ U, nnDist x (V.erase x) =
        (∑ x ∈ Z ∩ U, nnDist x (V.erase x)) + ∑ x ∈ U \ Z, nnDist x (V.erase x) := by
      have hdisj : Disjoint (U ∩ Z) (U \ Z) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (U ∩ Z) ∪ (U \ Z) = U := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [Finset.inter_comm, ← Finset.sum_union hdisj, hunion]
    have hcard_sdiff : (Z \ U).card ≤ (U \ Z).card := by
      have h1 := Finset.card_sdiff_add_card_inter Z U
      have h2 := Finset.card_sdiff_add_card_inter U Z
      rw [Finset.inter_comm U Z] at h2
      omega
    have h1 : ∑ x ∈ Z \ U, nnDist x (V.erase x) ≤ ((Z \ U).card : ℝ) * (r₀ / Real.sqrt (n : ℝ)) :=
      (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ((U \ Z).card : ℝ) * (r₀ / Real.sqrt (n : ℝ)) ≤
      ∑ x ∈ U \ Z, nnDist x (V.erase x) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
      have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hx).2
      have hnot : ¬ nnDist x (V.erase x) ≤ r₀ / Real.sqrt (n : ℝ) := fun hle ↦
        hxZ (Finset.mem_filter.mpr ⟨hUV hxU, hle⟩)
      exact le_of_lt (lt_of_not_ge hnot)
    have h3 : ((Z \ U).card : ℝ) * (r₀ / Real.sqrt (n : ℝ)) ≤
        ((U \ Z).card : ℝ) * (r₀ / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff)
        (div_nonneg hr₀_nn (le_of_lt hsq_pos))
    linarith
  have hZ_sum2 : ∑ x ∈ V, φ₂ (Real.sqrt (n : ℝ) * nnDist x (V.erase x)) =
      Real.sqrt (n : ℝ) * ∑ x ∈ Z, nnDist x (V.erase x) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * nnDist x (V.erase x) :=
      mul_nonneg (le_of_lt hsq_pos) (nnDist_nonneg _ _)
    simp only [φ₂, hnn, true_and, le_div_iff₀' hsq_pos]
  have hZ_gt : (xi lam - eps) * Real.sqrt (n : ℝ) < ∑ x ∈ Z, nnDist x (V.erase x) := by
    have h1 : xi lam - eps <
        (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * ∑ x ∈ Z, nnDist x (V.erase x)) := by
      rw [← hZ_sum2]
      have h2 := (abs_lt.mp (show |(1 / (n : ℝ)) *
        ∑ x ∈ V, φ₂ (Real.sqrt (n : ℝ) * nnDist x (V.erase x)) - xi lam| < eps from hω2)).1
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 hsq_pos
    have hsimp : (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * ∑ x ∈ Z, nnDist x (V.erase x)) *
        Real.sqrt (n : ℝ) = ∑ x ∈ Z, nnDist x (V.erase x) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) *
              ∑ x ∈ Z, nnDist x (V.erase x) := by ring
        _ = (n : ℝ) / (n : ℝ) * ∑ x ∈ Z, nnDist x (V.erase x) := by rw [hsq]
        _ = ∑ x ∈ Z, nnDist x (V.erase x) := by rw [div_self hn0, one_mul]
    linarith
  exact lt_of_lt_of_le hZ_gt hZ_le_U

end WeakLawAndLemmaRandom

end Papers.arxiv_2109_06958
