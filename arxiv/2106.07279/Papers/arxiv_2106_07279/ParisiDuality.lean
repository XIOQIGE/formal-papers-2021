module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.ParisiCalculus
public import Papers.arxiv_2106_07279.RelativeEntropy

import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Parisi Duality and Minimizer Existence for Chain Perceptron GREMs

Step-wise relative entropy decomposition, weak duality between the Boltzmann-Gibbs and Parisi
variational principles along a chain `T`, equality rigidity for the generalized Gibbs measure,
and existence of minimizers of the Parisi functional on the Parisi simplex `parisiSimplex n`.

## Main declarations

- `stepRef`, `stepTilt`, `gibbsObjective_add_tilt_eq`,
  `gibbsObjective_le_normalizedParisiFunctional`,
  `eq_gibbsMeasure_of_gibbsObjective_eq_normalizedParisiFunctional`,
  `chainGibbsValue_le_normalizedParisiFunctional`: weak duality and equality rigidity.
- `exists_isMinOn_parisiFunctional`, `exists_isMinOn_normalizedParisiFunctional`: existence of
  minimizers on `parisiSimplex n`.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 4: Parisi variational principle `\label{P_T}`, weak duality, and compactness on
  `\Delta` (Bolthausen-Kistler 2012, Theorem 2.5 and Proposition 3.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Step-wise KL decomposition and weak duality -/

section WeakDuality

theorem fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
    rw [ih (fun l ↦ f l.castSucc),
      show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp), Fin.castSucc_zero]
    ring

theorem card_filter_le_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ i ≤ k)).card = k.1 + 1 := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i ≤ k)).card =
      (Finset.univ : Finset (Fin (k.1 + 1))).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
      ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 j.isLt⟩, rfl⟩
  simpa using hbij

private theorem abel_sum_fin {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (hb0 : b 0 = 0) :
    (∑ k : Fin n, a k * (b k.succ - b k.castSucc)) =
      (∑ k : Fin n, if h : k.1 + 1 < n then (a k - a ⟨k.1 + 1, h⟩) * b k.succ else 0) +
      a ⟨n - 1, Nat.sub_lt hn one_pos⟩ * b (Fin.last n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  conv_lhs =>
    arg 1; rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 2; rw [Fin.sum_univ_succ]
  conv_rhs =>
    arg 1; rw [Fin.sum_univ_castSucc]
  have h0 : b (0 : Fin (m + 1)).castSucc = 0 := by simpa [Fin.castSucc_zero] using hb0
  have hlast_z : (if h : (Fin.last m).1 + 1 < m + 1 then
      (a (Fin.last m) - a ⟨(Fin.last m).1 + 1, h⟩) * b (Fin.last m).succ else 0) = 0 :=
    dite_eq_right_iff.mpr fun h ↦ by simp at h
  have hmid : (∑ i : Fin m, if h : i.castSucc.1 + 1 < m + 1 then
      (a i.castSucc - a ⟨i.castSucc.1 + 1, h⟩) * b i.castSucc.succ else 0) =
      (∑ i : Fin m, a i.castSucc * b i.castSucc.succ) -
        ∑ i : Fin m, a i.succ * b i.succ.castSucc := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.1 + 1 < m + 1 := by simp [i.isLt]
    simp only [hi, ↓reduceDIte]
    have h1 : (⟨i.castSucc.1 + 1, hi⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
    have h2 : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [h1, h2]; ring
  have hl1 : (⟨m + 1 - 1, Nat.sub_lt hn one_pos⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have hl2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
  rw [h0, mul_zero, zero_add, hlast_z, add_zero, hmid, hl1, hl2]; ring

theorem sum_inv_sub_mul_linear {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) :
    (∑ k : Fin n, if h : k.1 + 1 < n then
        ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) * (((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2) else 0) +
      ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) * Real.log 2 =
      (Real.log 2 / (n : ℝ)) * (∑ k : Fin n, (m k)⁻¹) - Real.log 2 := by
  have hab := abel_sum_fin hn (fun k ↦ (m k)⁻¹)
    (fun l : Fin (n + 1) ↦ ((l.1 : ℝ) / (n : ℝ)) * Real.log 2) (by simp)
  have hdiff (k : Fin n) :
      (((k.succ.1 : ℝ) / (n : ℝ)) * Real.log 2 - ((k.castSucc.1 : ℝ) / (n : ℝ)) * Real.log 2) =
        Real.log 2 / (n : ℝ) := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hlast : (((Fin.last n).1 : ℝ) / (n : ℝ)) * Real.log 2 = Real.log 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [Fin.val_last, hn0]
  simp_rw [hdiff] at hab
  simp only [hlast, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hab
  rw [← Finset.sum_mul, mul_comm] at hab
  linarith

private def prefixLastEquiv {n : ℕ} {S : Type*} [MeasurableSpace S] (T : Chain n) :
    (PSet n → S) ≃ᵐ (prefixPSet T (Fin.last n) → S) where
  toFun := coordProj (prefixPSet T (Fin.last n))
  invFun x A := x ⟨A, (prefixPSet_last T).symm ▸ Finset.mem_univ A⟩
  left_inv x := funext fun _ ↦ coordProj_apply _ x _
  right_inv _ := funext fun A ↦ coordProj_apply _ _ A
  measurable_toFun := measurable_coordProj _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

section StepRefBase

variable {n : ℕ} {S : Type*} [MeasurableSpace S]
  (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

/-- One-step reference measure `ν^{(P_k^T)} ⊗ μ^{(T_k)}` pushed to `prefixPSet T k.succ → S`. -/
def stepRef (ν : ProbabilityMeasure (PSet n → S)) (k : Fin n) :
    Measure (prefixPSet T k.succ → S) :=
  ((marginal ν (prefixPSet T k.castSucc) : Measure (prefixPSet T k.castSucc → S)).prod
    (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))).map
    (prefixSuccMeasurableEquiv T k)

theorem stepRef_def (ν : ProbabilityMeasure (PSet n → S)) (k : Fin n) :
    stepRef μ T ν k =
      ((marginal ν (prefixPSet T k.castSucc) : Measure (prefixPSet T k.castSucc → S)).prod
        (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))).map
        (prefixSuccMeasurableEquiv T k) := by rfl

instance instIsProbabilityMeasure_stepRef (ν : ProbabilityMeasure (PSet n → S)) (k : Fin n) :
    IsProbabilityMeasure (stepRef μ T ν k) := by
  rw [stepRef_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (prefixSuccMeasurableEquiv T k).measurable.aemeasurable).2 inferInstance

theorem toMeasure_marginalProd_prefixSucc_eq_stepRef (ν : ProbabilityMeasure (PSet n → S))
    (k : Fin n) :
    (marginal (marginalProd ν (productPSet μ) (prefixPSet T k.castSucc))
        (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
      stepRef μ T ν k := by
  let e1 := MeasurableEquiv.piFinsetUnion (fun _ : PSet n ↦ S) (disjoint_prefixPSet_levelSet T k)
  have hsub : prefixPSet T k.succ ⊆ prefixPSet T k.castSucc ∪ levelSet T k :=
    fun _ h ↦ (prefixPSet_succ T k) ▸ h
  have hcomp : (subCoordProj hsub ∘ e1) = prefixSuccMeasurableEquiv (S := S) T k := by
    ext ⟨u, v⟩ i
    simp only [Function.comp_apply, subCoordProj_apply, prefixSuccMeasurableEquiv_apply]
    by_cases hi : i.1 ∈ prefixPSet T k.castSucc
    · rw [prefixSuccEquiv_apply_mem T k _ hi, piFinsetUnion_apply_left _ _ _ hi]
    · have hi2 : i.1 ∈ levelSet T k :=
        (Finset.mem_union.1 ((prefixPSet_succ T k) ▸ i.2)).resolve_left hi
      rw [prefixSuccEquiv_apply_not_mem T k _ hi hi2, piFinsetUnion_apply_right _ _ _ hi2]
  rw [stepRef_def, ← toMeasure_marginal_map_subCoordProj (marginalProd ν (productPSet μ)
      (prefixPSet T k.castSucc)) hsub,
    toMeasure_marginal_marginalProd_union ν (productPSet μ) Subset.rfl
      (disjoint_prefixPSet_levelSet T k),
    Measure.map_map (measurable_subCoordProj _) e1.measurable, hcomp]

theorem klDiv_prefixZero_eq_zero (ν : ProbabilityMeasure (PSet n → S)) :
    klDiv (marginal ν (prefixPSet T 0) : Measure (prefixPSet T 0 → S))
      (marginal (productPSet μ) (prefixPSet T 0) : Measure (prefixPSet T 0 → S)) = 0 := by
  have heq : (marginal ν (prefixPSet T 0) : Measure (prefixPSet T 0 → S)) =
      (marginal (productPSet μ) (prefixPSet T 0) : Measure (prefixPSet T 0 → S)) := by
    have : Subsingleton (prefixPSet T 0 → S) := ⟨fun _ _ ↦ funext fun i ↦ by
      have hi : i.1 ∈ prefixPSet T 0 := i.2; simp at hi⟩
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, measure_univ]
  rw [heq, klDiv_self]

end StepRefBase

section StepLogBase

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

/-- Log-density `m_k (\phi^T_{k+1} - \phi^T_k)` lifted to `prefixPSet T k.succ → S`. -/
def stepLogDensity (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n)
    (w : prefixPSet T k.succ → S) : ℝ :=
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  m k * (parisiPhi μ T m φ k.succ (patchCoord (prefixPSet T k.succ) x₀ w) -
    parisiPhi μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w))

theorem stepLogDensity_comp_coordProj (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n)
    (x : PSet n → S) :
    stepLogDensity μ T m φ k (coordProj (prefixPSet T k.succ) x) =
      m k * (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x) := by
  dsimp only [stepLogDensity]
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  have hs : coordProj (prefixPSet T k.succ)
      (patchCoord (prefixPSet T k.succ) x₀ (coordProj (prefixPSet T k.succ) x)) =
      coordProj (prefixPSet T k.succ) x := by simp
  have hc : coordProj (prefixPSet T k.castSucc)
      (patchCoord (prefixPSet T k.succ) x₀ (coordProj (prefixPSet T k.succ) x)) =
      coordProj (prefixPSet T k.castSucc) x := by
    rw [← subCoordProj_comp_coordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)),
      ← subCoordProj_comp_coordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)) x, hs]
  rw [parisiPhi_eq_of_coordProj μ T m φ k.succ hs, parisiPhi_eq_of_coordProj μ T m φ k.castSucc hc]

/-- Tilted one-step probability measure `stepRef` weighted by `exp (stepLogDensity)`. -/
def stepTilt (ν : ProbabilityMeasure (PSet n → S)) (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) : Measure (prefixPSet T k.succ → S) :=
  (stepRef μ T ν k).withDensity fun w ↦ ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k w))

theorem stepTilt_def (ν : ProbabilityMeasure (PSet n → S)) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    stepTilt μ T ν m φ k =
      (stepRef μ T ν k).withDensity fun w ↦
        ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k w)) := by rfl

end StepLogBase

section StepMeasures

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
  [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

theorem continuous_stepLogDensity {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) : Continuous (stepLogDensity μ T m φ k) :=
  continuous_const.mul (((continuous_parisiPhi μ T hm φ k.succ).sub
    (continuous_parisiPhi μ T hm φ k.castSucc)).comp
    (continuous_patchCoord_snd (prefixPSet T k.succ) _))

theorem abs_stepLogDensity_le {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) (w : prefixPSet T k.succ → S) :
    |stepLogDensity μ T m φ k w| ≤ m k * (2 * ‖φ‖) := by
  dsimp only [stepLogDensity]; rw [abs_mul, abs_of_pos (hm k)]
  exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm φ k _ _) (hm k).le

theorem isProbabilityMeasure_stepTilt (ν : ProbabilityMeasure (PSet n → S)) {m : Fin n → ℝ}
    (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    IsProbabilityMeasure (stepTilt μ T ν m φ k) := ⟨by
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  have hf_m : Measurable (fun w : prefixPSet T k.succ → S ↦
      ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k w))) :=
    (Real.continuous_exp.comp (continuous_stepLogDensity μ T hm φ k)).measurable.ennreal_ofReal
  rw [stepTilt_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, stepRef_def,
    lintegral_map hf_m (prefixSuccMeasurableEquiv T k).measurable,
    lintegral_prod (fun z ↦ ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k
      (prefixSuccMeasurableEquiv T k z))))
      (hf_m.comp (prefixSuccMeasurableEquiv T k).measurable).aemeasurable]
  have hinner (u : prefixPSet T k.castSucc → S) :
      ∫⁻ v : levelSet T k → S, ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k
        (prefixSuccMeasurableEquiv T k (u, v))))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure _) = 1 := by
    have hcongr : (fun v : levelSet T k → S ↦ ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k
        (prefixSuccMeasurableEquiv T k (u, v))))) = fun v ↦ gibbsStepDensity μ T m φ k
          (patchCoord (levelSet T k) (patchCoord (prefixPSet T k.castSucc) x₀ u) v) := by
      ext v; dsimp only [stepLogDensity]
      rw [gibbsStepDensity_def, prefixSuccMeasurableEquiv_apply, patchCoord_prefixSuccEquiv]
    rw [hcongr, integral_gibbsStepDensity_eq_one μ T hm φ k]
  simp_rw [hinner]; simp⟩

theorem stepTilt_gibbsMeasure_eq (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) :
    stepTilt μ T (gibbsMeasure μ T m hm φ) m φ k =
      (gibbsPrefixMarginal μ T m hm φ k.succ : Measure (prefixPSet T k.succ → S)) := by
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  have hd_cast : Measurable (fun u : prefixPSet T k.castSucc → S ↦
      gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.castSucc) x₀ u)) :=
    (measurable_gibbsPrefixDensity μ T hm φ k.castSucc).comp
      (continuous_patchCoord_snd (prefixPSet T k.castSucc) x₀).measurable
  have hc_m : Measurable (fun w : prefixPSet T k.succ → S ↦
      gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w)) :=
    (measurable_gibbsPrefixDensity μ T hm φ k.castSucc).comp
      (continuous_patchCoord_snd (prefixPSet T k.succ) x₀).measurable
  have hP_eq : stepRef μ T (gibbsMeasure μ T m hm φ) k =
      (marginal (productPSet μ) (prefixPSet T k.succ) : Measure _).withDensity
        fun w ↦ gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w) := by
    rw [stepRef_def, ← gibbsPrefixMarginal_def μ T m hm φ k.castSucc,
      toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.castSucc x₀,
      prod_withDensity_left hd_cast]
    refine Measure.ext fun s hs ↦ ?_
    let e := prefixSuccMeasurableEquiv (S := S) T k
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
      ← (measurePreserving_prefixSuccMeasurableEquiv μ T k).lintegral_comp (hc_m.indicator hs)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    dsimp only
    by_cases hmem : e (u, v) ∈ s
    · rw [Set.indicator_of_mem (show (u, v) ∈ e ⁻¹' s from hmem), Set.indicator_of_mem hmem]
      refine gibbsPrefixDensity_eq_of_coordProj μ T m φ k.castSucc ?_
      ext i
      rw [coordProj_apply, coordProj_apply, patchCoord_apply_mem _ _ i.2,
        patchCoord_apply_mem _ _ (prefixPSet_mono T (Fin.castSucc_le_succ k) i.2),
        prefixSuccMeasurableEquiv_apply, prefixSuccEquiv_apply_mem T k (u, v) i.2]
    · rw [Set.indicator_of_notMem (show (u, v) ∉ e ⁻¹' s from hmem), Set.indicator_of_notMem hmem]
  have hs_m : Measurable (fun w : prefixPSet T k.succ → S ↦
      ENNReal.ofReal (Real.exp (stepLogDensity μ T m φ k w))) :=
    (Real.continuous_exp.comp (continuous_stepLogDensity μ T hm φ k)).measurable.ennreal_ofReal
  rw [stepTilt_def, hP_eq, toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.succ x₀,
    ← withDensity_mul₀ hc_m.aemeasurable hs_m.aemeasurable]
  congr 1; ext w; rw [Pi.mul_apply, gibbsPrefixDensity_succ, gibbsStepDensity_def]; rfl

theorem klDiv_prefixSucc_eq_add_stepRef (ν : ProbabilityMeasure (PSet n → S)) (k : Fin n) :
    klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
      klDiv (marginal ν (prefixPSet T k.castSucc) : Measure (prefixPSet T k.castSucc → S))
        (marginal (productPSet μ) (prefixPSet T k.castSucc) :
          Measure (prefixPSet T k.castSucc → S)) +
      klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepRef μ T ν k) := by
  let e := prefixSuccMeasurableEquiv (S := S) T k
  let ρ : Measure ((prefixPSet T k.castSucc → S) × (levelSet T k → S)) :=
    (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)).map e.symm
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hfst : ρ.fst = (marginal ν (prefixPSet T k.castSucc) : Measure _) := by
    have hcomp : Prod.fst ∘ (e.symm : (prefixPSet T k.succ → S) → _) =
        subCoordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)) := by
      ext w i
      have h1 : e (e.symm w) ⟨i.1, prefixPSet_mono T (Fin.castSucc_le_succ k) i.2⟩ =
          w ⟨i.1, prefixPSet_mono T (Fin.castSucc_le_succ k) i.2⟩ := by simp
      rw [prefixSuccMeasurableEquiv_apply, prefixSuccEquiv_apply_mem T k _ i.2] at h1
      simpa [subCoordProj_apply] using h1
    rw [Measure.fst, Measure.map_map measurable_fst e.symm.measurable, hcomp,
      toMeasure_marginal_map_subCoordProj]
  have hne : Nonempty (levelSet T k → S) := by obtain ⟨x⟩ := ν.nonempty; exact ⟨fun i ↦ x i.1⟩
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  have hμ_map : (marginal (productPSet μ) (prefixPSet T k.succ) :
        Measure (prefixPSet T k.succ → S)).map e.symm =
      (marginal (productPSet μ) (prefixPSet T k.castSucc) : Measure _) ⊗ₘ
        Kernel.const _ (marginal (productPSet μ) (levelSet T k) : Measure _) := by
    rw [(measurePreserving_prefixSuccMeasurableEquiv μ T k).symm.map_eq, Measure.compProd_const]
  have href_map : (stepRef μ T ν k).map e.symm =
      ρ.fst ⊗ₘ Kernel.const _ (marginal (productPSet μ) (levelSet T k) : Measure _) := by
    rw [stepRef_def, Measure.map_map e.symm.measurable e.measurable]
    simp [e, hfst, Measure.compProd_const]
  have hstep1 :
      klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
        klDiv ρ ((marginal (productPSet μ) (prefixPSet T k.succ) :
          Measure (prefixPSet T k.succ → S)).map e.symm) :=
    (klDiv_map_measurableEquiv e.symm _ _).symm
  have hstep2 :
      klDiv ρ ((marginal (productPSet μ) (prefixPSet T k.succ) :
          Measure (prefixPSet T k.succ → S)).map e.symm) =
        klDiv ρ.fst (marginal (productPSet μ) (prefixPSet T k.castSucc) :
            Measure (prefixPSet T k.castSucc → S)) +
          klDiv (ρ.fst ⊗ₘ ρ.condKernel)
            (ρ.fst ⊗ₘ Kernel.const _ (marginal (productPSet μ) (levelSet T k) :
              Measure (levelSet T k → S))) := by
    conv_lhs => rw [← hdis, hμ_map]
    exact InformationTheory.klDiv_compProd_eq_add _ _ _ _
  have hstep3 :
      klDiv ρ.fst (marginal (productPSet μ) (prefixPSet T k.castSucc) :
            Measure (prefixPSet T k.castSucc → S)) +
          klDiv (ρ.fst ⊗ₘ ρ.condKernel)
            (ρ.fst ⊗ₘ Kernel.const _ (marginal (productPSet μ) (levelSet T k) :
              Measure (levelSet T k → S))) =
        klDiv (marginal ν (prefixPSet T k.castSucc) : Measure (prefixPSet T k.castSucc → S))
          (marginal (productPSet μ) (prefixPSet T k.castSucc) :
            Measure (prefixPSet T k.castSucc → S)) +
        klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (stepRef μ T ν k) := by
    rw [hdis, ← href_map, hfst]
    exact congrArg (_ + ·) (klDiv_map_measurableEquiv e.symm _ _)
  exact hstep1.trans (hstep2.trans hstep3)

private theorem klDiv_withDensity_exp_change {α : Type*} [MeasurableSpace α]
    (γ R : Measure α) [IsProbabilityMeasure γ] [IsProbabilityMeasure R]
    {f : α → ℝ} (hf_m : Measurable f) (B : ℝ) (hf_b : ∀ x, |f x| ≤ B)
    (hfin : klDiv γ R ≠ ∞) :
    let Q := R.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))
    IsProbabilityMeasure Q →
      klDiv γ Q ≠ ∞ ∧ (klDiv γ Q).toReal = (klDiv γ R).toReal - ∫ x, f x ∂γ := by
  intro Q hQ
  obtain ⟨hγR, hllr_γR⟩ := InformationTheory.klDiv_ne_top_iff.1 hfin
  have hRQ : R ≪ Q := Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ by
    rw [withDensity_apply _ hs] at hQs
    have h0 := (lintegral_eq_zero_iff (hf_m.exp.ennreal_ofReal)).1 hQs
    have hae : ∀ᵐ x ∂(R.restrict s), False := h0.mono fun x hx ↦
      (ENNReal.ofReal_pos.2 (Real.exp_pos (f x))).ne' hx
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at hae
  have hγQ : γ ≪ Q := hγR.trans hRQ
  have hf_int : Integrable f γ := Integrable.of_bound hf_m.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_b x)
  have hllr_γQ : llr γ Q =ᵐ[γ] fun x ↦ llr γ R x - f x := by
    filter_upwards [TauCeti.llr_add_llr hγQ hγR,
      hγR.ae_le (TauCeti.llr_withDensity_exp hf_m.aemeasurable)] with x hx1 hx2
    have : llr γ Q x + llr Q R x = llr γ R x := hx1; linarith
  have hllr_γQ_int : Integrable (llr γ Q) γ := (integrable_congr hllr_γQ).2 (hllr_γR.sub hf_int)
  have hreal (P : Measure α) [IsProbabilityMeasure P] : P.real Set.univ = 1 := by
    simp [MeasureTheory.measureReal_def]
  have hkl_R : klDiv γ R = ENNReal.ofReal (∫ x, llr γ R x ∂γ) := by
    rw [klDiv_of_ac_of_integrable hγR hllr_γR, hreal R, hreal γ, add_sub_cancel_right]
  have hnn_R : 0 ≤ ∫ x, llr γ R x ∂γ := by
    simpa [hreal R, hreal γ] using integral_llr_add_sub_measure_univ_nonneg hγR hllr_γR
  have hkl_Q : klDiv γ Q = ENNReal.ofReal (∫ x, llr γ Q x ∂γ) := by
    rw [klDiv_of_ac_of_integrable hγQ hllr_γQ_int, hreal Q, hreal γ, add_sub_cancel_right]
  have hnn_Q : 0 ≤ ∫ x, llr γ Q x ∂γ := by
    simpa [hreal Q, hreal γ] using integral_llr_add_sub_measure_univ_nonneg hγQ hllr_γQ_int
  refine ⟨by rw [hkl_Q]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hkl_Q, hkl_R, ENNReal.toReal_ofReal hnn_Q, ENNReal.toReal_ofReal hnn_R,
    integral_congr_ae hllr_γQ, integral_sub hllr_γR hf_int]

theorem toReal_klDiv_stepTilt_eq {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k) ≠ ∞ ∧
    (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k)).toReal =
      (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (stepRef μ T ν k)).toReal -
        m k * (∫ x, parisiPhi μ T m φ k.succ x ∂(ν : Measure (PSet n → S)) -
               ∫ x, parisiPhi μ T m φ k.castSucc x ∂(ν : Measure (PSet n → S))) := by
  have hfin_succ : klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
      (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (klDiv_marginal_le_klDiv ν (productPSet μ) (prefixPSet T k.succ))
  have hfin_ref : klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
      (stepRef μ T ν k) ≠ ∞ := by
    rw [klDiv_prefixSucc_eq_add_stepRef μ T ν k] at hfin_succ
    exact (ENNReal.add_ne_top.1 hfin_succ).2
  obtain ⟨hne_top, hEq⟩ := klDiv_withDensity_exp_change
    (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) (stepRef μ T ν k)
    (continuous_stepLogDensity μ T hm φ k).measurable (m k * (2 * ‖φ‖))
    (abs_stepLogDensity_le μ T hm φ k) hfin_ref (isProbabilityMeasure_stepTilt μ T ν hm φ k)
  refine ⟨hne_top, ?_⟩
  rw [stepTilt_def, hEq]; congr 1
  rw [toMeasure_marginal, integral_map (measurable_coordProj _).aemeasurable
    (continuous_stepLogDensity μ T hm φ k).aestronglyMeasurable]
  simp_rw [stepLogDensity_comp_coordProj]
  have hint (l : Fin (n + 1)) : Integrable (parisiPhi μ T m φ l) (ν : Measure _) :=
    Integrable.of_bound (continuous_parisiPhi μ T hm φ l).aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_parisiPhi_le μ T hm φ l x)
  rw [integral_const_mul, integral_sub (hint k.succ) (hint k.castSucc)]

theorem gibbsObjective_add_tilt_eq (hn : 0 < n) {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsObjective μ φ ν + ∑ k : Fin n, (m k)⁻¹ *
        (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (stepTilt μ T ν m φ k)).toReal =
      parisiPhiZero μ T m φ +
        (∑ k : Fin n, if h : k.1 + 1 < n then
          ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) *
            (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
              (marginal (productPSet μ) (prefixPSet T k.succ) :
                Measure (prefixPSet T k.succ → S))).toReal
        else 0) +
        ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) *
          (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal := by
  let S_kl (l : Fin (n + 1)) : ℝ :=
    (klDiv (marginal ν (prefixPSet T l) : Measure (prefixPSet T l → S))
      (marginal (productPSet μ) (prefixPSet T l) : Measure (prefixPSet T l → S))).toReal
  have hS0 : S_kl 0 = 0 := by dsimp [S_kl]; rw [klDiv_prefixZero_eq_zero, ENNReal.toReal_zero]
  have hSlast : S_kl (Fin.last n) =
      (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal := by
    dsimp [S_kl]; rw [toMeasure_marginal, toMeasure_marginal]
    exact congrArg ENNReal.toReal (klDiv_map_measurableEquiv (prefixLastEquiv T)
      (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)))
  have hstep (k : Fin n) :
      (m k)⁻¹ * (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (stepTilt μ T ν m φ k)).toReal =
        (m k)⁻¹ * (S_kl k.succ - S_kl k.castSucc) -
          (∫ x, parisiPhi μ T m φ k.succ x ∂(ν : Measure _) -
           ∫ x, parisiPhi μ T m φ k.castSucc x ∂(ν : Measure _)) := by
    have hch := klDiv_prefixSucc_eq_add_stepRef μ T ν k
    have hfin_s : klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (klDiv_marginal_le_klDiv ν (productPSet μ) (prefixPSet T k.succ))
    rw [hch] at hfin_s; obtain ⟨hfin_c, hfin_r⟩ := ENNReal.add_ne_top.1 hfin_s
    have hsub_kl : (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepRef μ T ν k)).toReal = S_kl k.succ - S_kl k.castSucc := by
      dsimp [S_kl]; rw [hch, ENNReal.toReal_add hfin_c hfin_r]; ring
    rw [(toReal_klDiv_stepTilt_eq μ T hfin hm φ k).2, hsub_kl, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (hm k).ne', one_mul]
  have htele :
      (∑ k : Fin n, (∫ x, parisiPhi μ T m φ k.succ x ∂(ν : Measure _) -
        ∫ x, parisiPhi μ T m φ k.castSucc x ∂(ν : Measure _))) =
      (∫ x, φ x ∂(ν : Measure _)) - parisiPhiZero μ T m φ := by
    rw [fin_sum_sub (fun l : Fin (n + 1) ↦ ∫ x, parisiPhi μ T m φ l x ∂(ν : Measure _))]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ parisiPhi_last ..)
    · rw [show (fun x ↦ parisiPhi μ T m φ 0 x) = fun _ ↦ parisiPhiZero μ T m φ from
        funext fun x ↦ (parisiPhiZero_eq_parisiPhi μ T m φ x).symm, integral_const, smul_eq_mul]
      simp
  have hsum : ∑ k : Fin n, (m k)⁻¹ * (klDiv (marginal ν (prefixPSet T k.succ) :
      Measure (prefixPSet T k.succ → S)) (stepTilt μ T ν m φ k)).toReal =
      (∑ k : Fin n, (m k)⁻¹ * (S_kl k.succ - S_kl k.castSucc)) -
        ((∫ x, φ x ∂(ν : Measure _)) - parisiPhiZero μ T m φ) := by
    simp_rw [hstep]; rw [Finset.sum_sub_distrib, htele]
  rw [gibbsObjective_def, hsum, abel_sum_fin hn (fun k ↦ (m k)⁻¹) S_kl hS0, hSlast]; ring

private theorem gibbsObjective_add_tilt_le_normalizedParisiFunctional (hn : 0 < n)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ chainFeasibleSet n μ T)
    (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsObjective μ φ ν + ∑ k : Fin n, (m k)⁻¹ *
        (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
          (stepTilt μ T ν m φ k)).toReal ≤
      normalizedParisiFunctional n μ T m φ := by
  obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
  have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
    klDiv_ne_top_of_mem_chainFeasibleSet hν
  have heq := gibbsObjective_add_tilt_eq μ T hn hfin hm_pos φ
  have hS_le (k : Fin n) :
      (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (marginal (productPSet μ) (prefixPSet T k.succ) :
          Measure (prefixPSet T k.succ → S))).toReal ≤
        ((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2 := by
    have hk := (mem_constraintSet n μ (T.level k.succ) ν).1 ((mem_chainFeasibleSet n μ T ν).1 hν k)
    rw [T.card_level, Fin.val_succ, Nat.cast_add, Nat.cast_one, psetMarginal_def,
      psetMarginal_def, ← prefixPSet_def] at hk
    have hnn : 0 ≤ ((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2 := by positivity
    simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  have hS_last :
      (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal ≤
        Real.log 2 := by
    have hk := hS_le ⟨n - 1, Nat.sub_lt hn one_pos⟩
    have hkl : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).succ = Fin.last n :=
      Fin.ext (by simp; omega)
    have hkl_eq : klDiv
        (marginal ν (prefixPSet T (Fin.last n)) : Measure (prefixPSet T (Fin.last n) → S))
        (marginal (productPSet μ) (prefixPSet T (Fin.last n)) :
          Measure (prefixPSet T (Fin.last n) → S)) =
        klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) := by
      rw [toMeasure_marginal, toMeasure_marginal]
      exact klDiv_map_measurableEquiv (prefixLastEquiv T) _ _
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hkl, hkl_eq] at hk
    have h1 : (((n - 1 : ℕ) : ℝ) + 1) / (n : ℝ) * Real.log 2 = Real.log 2 := by
      rw [Nat.cast_sub hn, Nat.cast_one]; field_simp; ring
    linarith
  have hsum_le :
      (∑ k : Fin n, if h : k.1 + 1 < n then
        ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) *
          (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
            (marginal (productPSet μ) (prefixPSet T k.succ) :
              Measure (prefixPSet T k.succ → S))).toReal
      else 0) ≤
      ∑ k : Fin n, if h : k.1 + 1 < n then
        ((m k)⁻¹ - (m ⟨k.1 + 1, h⟩)⁻¹) * (((k.1 + 1 : ℝ) / (n : ℝ)) * Real.log 2) else 0 :=
    Finset.sum_le_sum fun k _ ↦ by
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hS_le k)
          (sub_nonneg.2 (inv_anti₀ (hm_pos k) (hm_mono (Fin.le_def.2 (Nat.le_succ k.1)))))
      · exact le_rfl
  have hlast_le :
      ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) *
        (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal ≤
      ((m ⟨n - 1, Nat.sub_lt hn one_pos⟩)⁻¹ - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hS_last (sub_nonneg.2 ((one_le_inv₀ (hm_pos _)).2 (hm_le1 _)))
  rw [heq, normalizedParisiFunctional_def, parisiFunctional_def]
  linarith [sum_inv_sub_mul_linear hn m]

/-- **Weak Duality**: For any `m ∈ parisiSimplex n` and chain-feasible `ν ∈ chainFeasibleSet n μ T`,
`gibbsObjective μ φ ν ≤ normalizedParisiFunctional n μ T m φ`. -/
theorem gibbsObjective_le_normalizedParisiFunctional (hn : 0 < n)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ chainFeasibleSet n μ T)
    (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsObjective μ φ ν ≤ normalizedParisiFunctional n μ T m φ := by
  have hm_pos := (mem_parisiSimplex.1 hm).1
  have htilt_nn : 0 ≤ ∑ k : Fin n, (m k)⁻¹ *
      (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k)).toReal :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.2 (hm_pos k).le) ENNReal.toReal_nonneg
  linarith [gibbsObjective_add_tilt_le_normalizedParisiFunctional μ T hn hm hν φ]

/-- Equality rigidity in weak duality: if `gibbsObjective μ φ ν = normalizedParisiFunctional`,
then `ν = gibbsMeasure μ T m hm φ`. -/
theorem eq_gibbsMeasure_of_gibbsObjective_eq_normalizedParisiFunctional (hn : 0 < n)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ chainFeasibleSet n μ T)
    (φ : (PSet n → S) →ᵇ ℝ)
    (heq_val : gibbsObjective μ φ ν = normalizedParisiFunctional n μ T m φ) :
    ν = gibbsMeasure μ T m (mem_parisiSimplex.1 hm).1 φ := by
  have hm_pos := (mem_parisiSimplex.1 hm).1
  have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
    klDiv_ne_top_of_mem_chainFeasibleSet hν
  have hle := gibbsObjective_add_tilt_le_normalizedParisiFunctional μ T hn hm hν φ
  have htilt_nn : 0 ≤ ∑ k : Fin n, (m k)⁻¹ *
      (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k)).toReal :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.2 (hm_pos k).le) ENNReal.toReal_nonneg
  have htilt_zero : ∑ k : Fin n, (m k)⁻¹ *
      (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k)).toReal = 0 := by linarith
  have hstep_eq (k : Fin n) :
      (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
        stepTilt μ T ν m φ k := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.2 (hm_pos i).le) ENNReal.toReal_nonneg).1
      htilt_zero k (Finset.mem_univ k)
    have htr : (klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k)).toReal = 0 :=
      (mul_eq_zero.1 hterm).resolve_left (inv_ne_zero (hm_pos k).ne')
    have hkl0 : klDiv (marginal ν (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))
        (stepTilt μ T ν m φ k) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 htr |>.resolve_right
        (toReal_klDiv_stepTilt_eq μ T hfin hm_pos φ k).1
    have _ := isProbabilityMeasure_stepTilt μ T ν hm_pos φ k
    exact (InformationTheory.klDiv_eq_zero_iff).1 hkl0
  have hmarg_eq : ∀ l : Fin (n + 1),
      (marginal ν (prefixPSet T l) : Measure (prefixPSet T l → S)) =
        (gibbsPrefixMarginal μ T m hm_pos φ l : Measure (prefixPSet T l → S)) := by
    intro l
    induction l using Fin.induction with
    | zero =>
      have : Subsingleton (prefixPSet T 0 → S) := ⟨fun _ _ ↦ funext fun i ↦ by
        have hi : i.1 ∈ prefixPSet T 0 := i.2; simp at hi⟩
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        rw [hs, measure_univ, measure_univ]
    | succ k ih =>
      rw [hstep_eq k, ← stepTilt_gibbsMeasure_eq μ T m hm_pos φ k, stepTilt_def, stepTilt_def,
        stepRef_def, stepRef_def, ih, gibbsPrefixMarginal_def]
  apply ProbabilityMeasure.toMeasure_injective
  have hl := hmarg_eq (Fin.last n)
  let e := prefixLastEquiv (S := S) T
  rw [toMeasure_marginal, toMeasure_gibbsPrefixMarginal] at hl
  have hproj : (e : (PSet n → S) → _) = coordProj (prefixPSet T (Fin.last n)) := rfl
  rw [← hproj] at hl
  have hmap := congrArg (Measure.map e.symm) hl
  simpa only [Measure.map_map e.symm.measurable e.measurable,
    show (e.symm ∘ e : (PSet n → S) → _) = id from funext e.left_inv, Measure.map_id] using hmap

/-- Corollary of weak duality: `chainGibbsValue n μ T φ ≤ normalizedParisiFunctional n μ T m φ`. -/
theorem chainGibbsValue_le_normalizedParisiFunctional (hn : 0 < n)
    {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n) (φ : (PSet n → S) →ᵇ ℝ) :
    chainGibbsValue n μ T φ ≤ normalizedParisiFunctional n μ T m φ := by
  rw [chainGibbsValue_def]
  refine csSup_le ⟨_, ⟨productPSet μ, productPSet_mem_chainFeasibleSet n μ T, rfl⟩⟩ ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact gibbsObjective_le_normalizedParisiFunctional μ T hn hm hν φ

end StepMeasures

end WeakDuality

/-! ### 2. Existence of a minimizer on the Parisi simplex -/

section MinimizerExistence

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
  [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

/-- Existence of a minimizer of `parisiFunctional` on `parisiSimplex n`. -/
theorem exists_isMinOn_parisiFunctional (hn : 0 < n) (φ : (PSet n → S) →ᵇ ℝ) :
    ∃ m ∈ parisiSimplex n,
      IsMinOn (fun m' ↦ parisiFunctional n μ T m' φ) (parisiSimplex n) m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let ε : ℝ := min 1 ((Real.log 2 / (n : ℝ)) / (Real.log 2 + 2 * ‖φ‖ + 1))
  have hε_pos : 0 < ε :=
    lt_min one_pos (div_pos (div_pos hlog2 hnR) (by linarith [norm_nonneg φ]))
  let K : Set (Fin n → ℝ) := { m | (∀ k, ε ≤ m k) ∧ Monotone m ∧ (∀ k, m k ≤ 1) }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { m : Fin n → ℝ | ∀ k, ε ≤ m k } := by
      rw [show { m : Fin n → ℝ | ∀ k, ε ≤ m k } = ⋂ k : Fin n, { m | ε ≤ m k } by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed { m : Fin n → ℝ | Monotone m } := by
      rw [show { m : Fin n → ℝ | Monotone m } =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), { m : Fin n → ℝ | m i ≤ m j } by
          ext m; simp [Monotone]]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j)
    have h3 : IsClosed { m : Fin n → ℝ | ∀ k, m k ≤ 1 } := by
      rw [show { m : Fin n → ℝ | ∀ k, m k ≤ 1 } = ⋂ k : Fin n, { m | m k ≤ 1 } by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le (continuous_apply k) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).of_isClosed_subset
      hK_closed fun m hm k _ ↦ ⟨hm.1 k, hm.2.2 k⟩
  have hones_K : (fun _ : Fin n ↦ (1 : ℝ)) ∈ K :=
    ⟨fun _ ↦ min_le_left _ _, monotone_const, fun _ ↦ le_rfl⟩
  have hcont_K : ContinuousOn (fun m ↦ parisiFunctional n μ T m φ) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_parisiFunctional μ T φ).comp
      (continuous_subtype_val.subtype_mk (fun m k ↦ hε_pos.trans_le (m.2.1 k)))
  obtain ⟨mstar, hmstar_K, hmstar_min⟩ := hK_compact.exists_isMinOn ⟨_, hones_K⟩ hcont_K
  refine ⟨mstar, mem_parisiSimplex.2 ⟨fun k ↦ hε_pos.trans_le (hmstar_K.1 k), hmstar_K.2⟩,
    fun m hm ↦ ?_⟩
  by_cases hmK : m ∈ K
  · exact hmstar_min hmK
  · obtain ⟨hm_pos, hm_mono, hm_le1⟩ := mem_parisiSimplex.1 hm
    obtain ⟨k, hk⟩ : ∃ k : Fin n, m k < ε := by
      by_contra hall; push Not at hall; exact hmK ⟨hall, hm_mono, hm_le1⟩
    have hm0_lt : m ⟨0, hn⟩ < ε := (hm_mono (Fin.le_def.2 (Nat.zero_le k.1))).trans_lt hk
    have hinv_le : (Real.log 2 + 2 * ‖φ‖ + 1) / (Real.log 2 / (n : ℝ)) ≤ ε⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ hε_pos (min_le_right _ _)
    have hinv_gt : (Real.log 2 + 2 * ‖φ‖ + 1) / (Real.log 2 / (n : ℝ)) < (m ⟨0, hn⟩)⁻¹ :=
      hinv_le.trans_lt (inv_strictAnti₀ (hm_pos ⟨0, hn⟩) hm0_lt)
    have hsum_ge : (m ⟨0, hn⟩)⁻¹ ≤ ∑ j : Fin n, (m j)⁻¹ :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (m j)⁻¹)
        (fun j _ ↦ inv_nonneg.2 (hm_pos j).le) (Finset.mem_univ _)
    have hterm_gt : Real.log 2 + 2 * ‖φ‖ + 1 < (Real.log 2 / (n : ℝ)) * (∑ j : Fin n, (m j)⁻¹) := by
      have h1 := mul_lt_mul_of_pos_left (hinv_gt.trans_le hsum_ge) (div_pos hlog2 hnR)
      rwa [mul_div_cancel₀ _ (div_pos hlog2 hnR).ne'] at h1
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (productPSet μ : Measure (PSet n → S))
    have hφ0_m : -‖φ‖ ≤ parisiPhiZero μ T m φ := by
      rw [parisiPhiZero_eq_parisiPhi μ T m φ x₀]
      exact (abs_le.1 (abs_parisiPhi_le μ T hm_pos φ 0 x₀)).1
    have hφ0_ones : parisiPhiZero μ T (fun _ ↦ 1) φ ≤ ‖φ‖ := by
      rw [parisiPhiZero_eq_parisiPhi μ T (fun _ ↦ 1) φ x₀]
      exact (abs_le.1 (abs_parisiPhi_le μ T (fun _ ↦ one_pos) φ 0 x₀)).2
    have hones_val : parisiFunctional n μ T (fun _ ↦ 1) φ ≤ Real.log 2 + ‖φ‖ := by
      rw [parisiFunctional_def]
      simp only [inv_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, div_mul_cancel₀ _ hnR.ne']
      linarith
    have hmstar_le : parisiFunctional n μ T mstar φ ≤ parisiFunctional n μ T (fun _ ↦ 1) φ :=
      hmstar_min hones_K
    change parisiFunctional n μ T mstar φ ≤ parisiFunctional n μ T m φ
    rw [parisiFunctional_def n μ T m φ]; linarith

/-- Existence of a minimizer of `normalizedParisiFunctional` on `parisiSimplex n`. -/
theorem exists_isMinOn_normalizedParisiFunctional (hn : 0 < n) (φ : (PSet n → S) →ᵇ ℝ) :
    ∃ m ∈ parisiSimplex n,
      IsMinOn (fun m' ↦ normalizedParisiFunctional n μ T m' φ) (parisiSimplex n) m := by
  obtain ⟨m, hm, hmin⟩ := exists_isMinOn_parisiFunctional μ T hn φ
  refine ⟨m, hm, fun m' hm' ↦ ?_⟩
  simp only [normalizedParisiFunctional_def]
  exact sub_le_sub_right (hmin hm') (Real.log 2)

end MinimizerExistence

end Papers.arxiv_2106_07279
