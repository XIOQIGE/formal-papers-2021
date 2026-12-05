module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.GaussianDice
public import Papers.arxiv_2101_07464.HaarDice
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# GOE(n) and GUE(n) Ensembles and Ginibre Symmetrization Laws

Formalization of the Gaussian Orthogonal Ensemble (`GOE(n)`) and Gaussian Unitary Ensemble
(`GUE(n)`) from Section 3.4 (``) of `arXiv:2101.07464` (Yue M. Lu,
"Householder Dice"):

* Orthogonal invariance of finite i.i.d. standard normal families
  (`measurePreserving_pi_gaussianReal_of_normSq`) proved via `map_pi_eq_stdGaussian` and
  `stdGaussian_map`.
* Direct coordinate constructions `goeMeasure` and `gueMeasure`, almost-sure symmetry and
  Hermitianness, exact bridges to `TauCeti.Probability.gaussianEnsemble` (`β = 1, 2`), and
  Ginibre symmetrization/Hermitianization laws `stdRealMatrixMeasure_symm_eq_goeMeasure`,
  `stdComplexMatrixMeasure_herm_eq_gueMeasure`, and `unitComplexGinibre_herm_eq_gueMeasure`.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix NNReal

/-! ### Orthogonal invariance of i.i.d. standard real Gaussians -/

section OrthInvariance

/-- Any `ℝ`-linear map `T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)` preserving squared Euclidean norm
`∑ i, x i ^ 2` preserves `Measure.pi fun _ : ι ↦ gaussianReal 0 1`. -/
theorem measurePreserving_pi_gaussianReal_of_normSq {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hnorm : ∀ x : ι → ℝ, ∑ i : ι, (T x i) ^ 2 = ∑ i : ι, (x i) ^ 2) :
    MeasurePreserving T (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 (T x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun c x ↦ by ext i; simp [map_smul] }
  let iso : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    ⟨f, fun x ↦ by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simpa [f, Real.norm_eq_abs, sq_abs] using hnorm x.ofLp
      nlinarith [norm_nonneg (f x), norm_nonneg x]⟩
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := iso.toLinearIsometryEquiv rfl
  have hcomp : (⇑T) = WithLp.ofLp (p := 2) ∘ ⇑e ∘ WithLp.toLp 2 := rfl
  have hT_cont : Continuous T := by
    rw [hcomp]
    exact (PiLp.continuous_ofLp 2 _).comp (e.continuous.comp (PiLp.continuous_toLp 2 _))
  refine ⟨hT_cont.measurable, ?_⟩
  rw [hcomp, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (e.continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable),
    ← Measure.map_map e.continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
    map_pi_eq_stdGaussian, stdGaussian_map e, ← map_pi_eq_stdGaussian,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  have hid : (WithLp.ofLp (p := 2) (V := ι → ℝ)) ∘ WithLp.toLp 2 = id := rfl
  rw [hid, Measure.map_id]

private lemma measurePreserving_uncurry_matMeasure {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    MeasurePreserving (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2)
      (matMeasure μ₀ p n) (Measure.pi fun _ : Fin p × Fin n ↦ μ₀) := by
  refine ⟨measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2, symm ?_⟩
  refine Measure.pi_eq (μ := fun _ : Fin p × Fin n ↦ μ₀) fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi fun i : Fin p ↦ Set.univ.pi fun j : Fin n ↦ s (i, j) := by
    ext A
    rw [Set.mem_preimage, Set.mem_univ_pi]
    change (∀ q : Fin p × Fin n, A q.1 q.2 ∈ s q) ↔
      (∀ i ∈ Set.univ, ∀ j ∈ Set.univ, A i j ∈ s (i, j))
    exact ⟨fun h i _ j _ ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i (Set.mem_univ i) j (Set.mem_univ j)⟩
  rw [matMeasure_def, hpre]
  change (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀)
      (Set.univ.pi fun i : Fin p ↦ Set.univ.pi fun j : Fin n ↦ s (i, j)) = ∏ i, μ₀ (s i)
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.pi_pi _ _

private lemma measurePreserving_curry_matMeasure {𝕜 : Type*} [MeasurableSpace 𝕜]
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] (p n : ℕ) :
    MeasurePreserving (fun (f : Fin p × Fin n → 𝕜) ↦ Matrix.of fun i j ↦ f (i, j))
      (Measure.pi fun _ : Fin p × Fin n ↦ μ₀) (matMeasure μ₀ p n) := by
  have hf1 : Measurable (fun (f : Fin p × Fin n → 𝕜) ↦ Matrix.of fun i j ↦ f (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hf2 : Measurable (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2) :=
    measurable_pi_iff.mpr fun q ↦ measurable_matrix_entry q.1 q.2
  refine ⟨hf1, ?_⟩
  rw [← (measurePreserving_uncurry_matMeasure μ₀ p n).map_eq, Measure.map_map hf1 hf2]
  have hid : ((fun (f : Fin p × Fin n → 𝕜) ↦ Matrix.of fun i j ↦ f (i, j)) ∘
      (fun (A : Matrix (Fin p) (Fin n) 𝕜) (q : Fin p × Fin n) ↦ A q.1 q.2)) = id := rfl
  rw [hid, Measure.map_id]

private lemma sum_prod_double_eq {n : ℕ} (f : Fin n × Fin n → ℝ) :
    2 * ∑ p : Fin n × Fin n, f p = ∑ p : Fin n × Fin n, (f p + f (p.2, p.1)) := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact (Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun _ ↦ rfl).symm

end OrthInvariance

/-! ### Gaussian Orthogonal Ensemble `GOE(n)` (``) -/

section GOE

/-- Upper-triangular coordinate index set `{(i, j) | i ≤ j}` for `GOE(n)`. -/
@[expose, reducible] def goeCoord (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Symmetric `n × n` real matrix built from upper-triangular coordinates `c : goeCoord n → ℝ`. -/
def goeSymmMatrixOfCoords (n : ℕ) (c : goeCoord n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), (not_le.mp h).le⟩

theorem goeSymmMatrixOfCoords_def (n : ℕ) (c : goeCoord n → ℝ) :
    goeSymmMatrixOfCoords n c =
      Matrix.of fun i j ↦ if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), (not_le.mp h).le⟩ :=
  (rfl)

@[simp] theorem goeSymmMatrixOfCoords_apply (n : ℕ) (c : goeCoord n → ℝ) (i j : Fin n) :
    goeSymmMatrixOfCoords n c i j =
      if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), (not_le.mp h).le⟩ := (rfl)

theorem isSymm_goeSymmMatrixOfCoords (n : ℕ) (c : goeCoord n → ℝ) :
    (goeSymmMatrixOfCoords n c).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, goeSymmMatrixOfCoords_apply, goeSymmMatrixOfCoords_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [dite_eq_right (not_le.mpr hij), dite_eq_left hij.le]
  · simp
  · rw [dite_eq_left hji.le, dite_eq_right (not_le.mpr hji)]

theorem measurable_goeSymmMatrixOfCoords (n : ℕ) : Measurable (goeSymmMatrixOfCoords n) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hij : i ≤ j
  · simp_rw [goeSymmMatrixOfCoords_apply, dite_eq_left hij]
    exact measurable_pi_apply (⟨(i, j), hij⟩ : goeCoord n)
  · simp_rw [goeSymmMatrixOfCoords_apply, dite_eq_right hij]
    exact measurable_pi_apply (⟨(j, i), (not_le.mp hij).le⟩ : goeCoord n)

/-- Direct law of `GOE(n)`: independent `N(0, 2)` diagonal and `N(0, 1)` off-diagonal entries
mapped into symmetric `n × n` real matrices. -/
def goeMeasure (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.pi fun p : goeCoord n ↦
    if p.1.1 = p.1.2 then gaussianReal 0 2 else gaussianReal 0 1).map (goeSymmMatrixOfCoords n)

theorem goeMeasure_def (n : ℕ) :
    goeMeasure n = (Measure.pi fun p : goeCoord n ↦
      if p.1.1 = p.1.2 then gaussianReal 0 2 else gaussianReal 0 1).map
        (goeSymmMatrixOfCoords n) := (rfl)

instance isProbabilityMeasure_goeMeasure (n : ℕ) : IsProbabilityMeasure (goeMeasure n) := by
  rw [goeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_goeSymmMatrixOfCoords n).aemeasurable).mpr inferInstance

/-- Every sample `G ~ goeMeasure n` is symmetric (`Gᵀ = G`) almost surely. -/
theorem ae_isSymm_goeMeasure (n : ℕ) : ∀ᵐ G ∂goeMeasure n, G.IsSymm := by
  rw [goeMeasure_def]
  have hs : MeasurableSet {G : Matrix (Fin n) (Fin n) ℝ | G.IsSymm} := by
    have heq : {G : Matrix (Fin n) (Fin n) ℝ | G.IsSymm} =
        ⋂ i : Fin n, ⋂ j : Fin n, {G : Matrix (Fin n) (Fin n) ℝ | G j i = G i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ by simpa [Matrix.transpose_apply] using congrFun (congrFun h i) j,
        fun h ↦ by ext i j; exact h i j⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_matrix_entry j i) (measurable_matrix_entry i j)
  rw [ae_map_iff (measurable_goeSymmMatrixOfCoords n).aemeasurable hs]
  exact Filter.Eventually.of_forall fun c ↦ isSymm_goeSymmMatrixOfCoords n c

/-- Symmetric `n × n` GOE matrix built from `n²` real entries `g` (using only `i ≤ j`). -/
def goeMatrixOfArray (n : ℕ) (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * g (i, i) else if i < j then g (i, j) else g (j, i)

theorem goeMatrixOfArray_def (n : ℕ) (g : Fin n × Fin n → ℝ) :
    goeMatrixOfArray n g = Matrix.of fun i j ↦
      if i = j then Real.sqrt 2 * g (i, i) else if i < j then g (i, j) else g (j, i) := (rfl)

@[simp] theorem goeMatrixOfArray_apply (n : ℕ) (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    goeMatrixOfArray n g i j =
      if i = j then Real.sqrt 2 * g (i, i) else if i < j then g (i, j) else g (j, i) := (rfl)

theorem measurable_goeMatrixOfArray (n : ℕ) : Measurable (goeMatrixOfArray n) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · simp_rw [goeMatrixOfArray_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    exact measurable_const.mul (measurable_pi_apply (i, i))
  · by_cases hlt : i < j
    · simp_rw [goeMatrixOfArray_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact measurable_pi_apply (i, j)
    · simp_rw [goeMatrixOfArray_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact measurable_pi_apply (j, i)

/-- Pushing `N(0, 1)^{⊗(n²)}` forward under `goeMatrixOfArray n` yields `goeMeasure n`. -/
theorem map_goeMatrixOfArray_pi_eq_goeMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map (goeMatrixOfArray n) =
      goeMeasure n := by
  let emb : goeCoord n ↪ Fin n × Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hproj : (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
      (fun g (p : goeCoord n) ↦ g (emb p)) = Measure.pi fun _ : goeCoord n ↦ gaussianReal 0 1 :=
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      emb).map_eq
  let scale : goeCoord n → ℝ → ℝ := fun p x ↦ if p.1.1 = p.1.2 then Real.sqrt 2 * x else x
  have hscale_meas : ∀ p : goeCoord n, Measurable (scale p) := fun p ↦ by
    by_cases hp : p.1.1 = p.1.2
    · simp only [scale, hp, ↓reduceIte]; exact measurable_const.mul measurable_id
    · simp only [scale, hp, ↓reduceIte]; exact measurable_id
  have hscale_map : (Measure.pi fun _ : goeCoord n ↦ gaussianReal 0 1).map
      (fun c (p : goeCoord n) ↦ scale p (c p)) =
      Measure.pi fun p : goeCoord n ↦
        if p.1.1 = p.1.2 then gaussianReal 0 2 else gaussianReal 0 1 := by
    rw [Measure.pi_map_pi fun p ↦ (hscale_meas p).aemeasurable]
    congr 1; funext p
    by_cases hp : p.1.1 = p.1.2
    · simp only [scale, hp, ↓reduceIte, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1; exact NNReal.eq (by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    · simp only [scale, hp, ↓reduceIte]; exact Measure.map_id
  have hcomp : goeMatrixOfArray n =
      goeSymmMatrixOfCoords n ∘ (fun c (p : goeCoord n) ↦ scale p (c p)) ∘
        (fun (g : Fin n × Fin n → ℝ) (p : goeCoord n) ↦ g (emb p)) := by
    funext g; ext i j
    simp only [Function.comp_apply, goeMatrixOfArray_apply, goeSymmMatrixOfCoords_apply, scale, emb]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij, hij.le]
    · simp
    · simp [hji.ne', hji.not_gt, not_le.mpr hji, hji.ne]
  have hf1 : Measurable (fun (g : Fin n × Fin n → ℝ) (p : goeCoord n) ↦ g (emb p)) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (emb p)
  have hf2 : Measurable (fun (c : goeCoord n → ℝ) (p : goeCoord n) ↦ scale p (c p)) :=
    measurable_pi_iff.mpr fun p ↦ (hscale_meas p).comp (measurable_pi_apply p)
  rw [hcomp, ← Measure.map_map (measurable_goeSymmMatrixOfCoords n) (hf2.comp hf1),
    ← Measure.map_map hf2 hf1, hproj, hscale_map, goeMeasure_def]

/-- Bridge to `TauCeti.Probability.gaussianEnsemble 1 n`: for `0 < n`, scaling
`gaussianEnsemble 1 n` by `√n` and taking real parts yields `goeMeasure n`. -/
theorem map_gaussianEnsemble_one_eq_goeMeasure {n : ℕ} (hn : 0 < n) :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        (fun g ↦ (Real.sqrt n) • (TauCeti.Probability.gaussianEnsemble 1 n g).map Complex.re) =
      goeMeasure n := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hfun : (fun g : Fin n × Fin n → ℝ ↦
      (Real.sqrt n) • (TauCeti.Probability.gaussianEnsemble 1 n g).map Complex.re) =
      goeMatrixOfArray n := by
    funext g; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, goeMatrixOfArray_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv_cancel_left₀ hs]
    · rw [TauCeti.Probability.gaussianEnsemble_apply_self_of_eq_one g rfl i,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv_cancel_left₀ hs]
    · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_eq_one g rfl hji,
        ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hji.not_gt]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv_cancel_left₀ hs]
  rw [hfun, map_goeMatrixOfArray_pi_eq_goeMeasure]

private def goeRot (n : ℕ) : (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun g p :=
    if p.1 = p.2 then g p
    else if p.1 < p.2 then (Real.sqrt 2)⁻¹ * (g p + g (p.2, p.1))
    else (Real.sqrt 2)⁻¹ * (g (p.2, p.1) - g p)
  map_add' u v := by
    ext p; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma goeRot_sum_sq {n : ℕ} (g : Fin n × Fin n → ℝ) :
    ∑ p : Fin n × Fin n, (goeRot n g p) ^ 2 = ∑ p : Fin n × Fin n, g p ^ 2 := by
  have h2 : 2 * ∑ p : Fin n × Fin n, (goeRot n g p) ^ 2 = 2 * ∑ p : Fin n × Fin n, g p ^ 2 := by
    rw [sum_prod_double_eq, sum_prod_double_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp only [goeRot, LinearMap.coe_mk, AddHom.coe_mk, hp.ne, hp.ne', hp, hp.not_gt, ↓reduceIte]
      calc ((Real.sqrt 2)⁻¹ * (g p + g (p.2, p.1))) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (g p - g (p.2, p.1))) ^ 2
          = ((Real.sqrt 2)⁻¹) ^ 2 * ((g p + g (p.2, p.1)) ^ 2 + (g p - g (p.2, p.1)) ^ 2) := by
            ring
        _ = g p ^ 2 + g (p.2, p.1) ^ 2 := by rw [hs2]; ring
    · simp [goeRot, hp]
    · simp only [goeRot, LinearMap.coe_mk, AddHom.coe_mk, hp.ne', hp.ne, hp.not_gt, hp, ↓reduceIte]
      calc ((Real.sqrt 2)⁻¹ * (g (p.2, p.1) - g p)) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (g (p.2, p.1) + g p)) ^ 2
          = ((Real.sqrt 2)⁻¹) ^ 2 * ((g (p.2, p.1) - g p) ^ 2 + (g (p.2, p.1) + g p) ^ 2) := by
            ring
        _ = g p ^ 2 + g (p.2, p.1) ^ 2 := by rw [hs2]; ring
  linarith

/-- Symmetrizing a real Ginibre matrix `Q ~ stdRealMatrixMeasure n n` by `(Q + Qᵀ) / √2` yields
`goeMeasure n` (Section 3.4, ``). -/
theorem stdRealMatrixMeasure_symm_eq_goeMeasure (n : ℕ) :
    (stdRealMatrixMeasure n n).map (fun Q ↦ (Real.sqrt 2)⁻¹ • (Q + Qᵀ)) = goeMeasure n := by
  let unc : Matrix (Fin n) (Fin n) ℝ → (Fin n × Fin n → ℝ) := fun Q p ↦ Q p.1 p.2
  have hunc := measurePreserving_uncurry_matMeasure (gaussianReal 0 1) n n
  rw [← stdRealMatrixMeasure_eq_matMeasure] at hunc
  have hrot := measurePreserving_pi_gaussianReal_of_normSq (goeRot n) (@goeRot_sum_sq n)
  have hcomp : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Real.sqrt 2)⁻¹ • (Q + Qᵀ)) =
      goeMatrixOfArray n ∘ goeRot n ∘ unc := by
    funext Q; ext i j
    simp only [Function.comp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, goeMatrixOfArray_apply, goeRot, LinearMap.coe_mk, AddHom.coe_mk, unc]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij]
    · have hs : Real.sqrt 2 * Q i i = (Real.sqrt 2)⁻¹ * (Q i i + Q i i) := by
        have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
          have hsne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hsne]
          rw [Real.sq_sqrt (by norm_num)]
        rw [← two_mul, ← mul_assoc, h2]
      simpa using hs.symm
    · simp [hji.ne', hji.ne, hji.not_gt, hji, add_comm]
  rw [hcomp,
    ← Measure.map_map (measurable_goeMatrixOfArray n) (hrot.measurable.comp hunc.measurable),
    ← Measure.map_map hrot.measurable hunc.measurable, hunc.map_eq, hrot.map_eq,
    map_goeMatrixOfArray_pi_eq_goeMeasure]

end GOE

/-! ### Gaussian Unitary Ensemble `GUE(n)` (``) -/

section GUE

/-- Hermitian `n × n` complex matrix built from `n²` real standard normal entries `g`, matching
`(√n) • TauCeti.Probability.gaussianEnsemble 2 n g`. -/
def gueHermitianMatrixOfCoords (n : ℕ) (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (g (i, i) : ℂ)
    else if i < j then ((g (i, j) : ℂ) + Complex.I * g (j, i)) / (Real.sqrt 2 : ℝ)
    else ((g (j, i) : ℂ) - Complex.I * g (i, j)) / (Real.sqrt 2 : ℝ)

theorem gueHermitianMatrixOfCoords_def (n : ℕ) (g : Fin n × Fin n → ℝ) :
    gueHermitianMatrixOfCoords n g = Matrix.of fun i j ↦
      if i = j then (g (i, i) : ℂ)
      else if i < j then ((g (i, j) : ℂ) + Complex.I * g (j, i)) / (Real.sqrt 2 : ℝ)
      else ((g (j, i) : ℂ) - Complex.I * g (i, j)) / (Real.sqrt 2 : ℝ) := (rfl)

@[simp] theorem gueHermitianMatrixOfCoords_apply (n : ℕ) (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    gueHermitianMatrixOfCoords n g i j =
      if i = j then (g (i, i) : ℂ)
      else if i < j then ((g (i, j) : ℂ) + Complex.I * g (j, i)) / (Real.sqrt 2 : ℝ)
      else ((g (j, i) : ℂ) - Complex.I * g (i, j)) / (Real.sqrt 2 : ℝ) := (rfl)

theorem isHermitian_gueHermitianMatrixOfCoords (n : ℕ) (g : Fin n × Fin n → ℝ) :
    (gueHermitianMatrixOfCoords n g).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, gueHermitianMatrixOfCoords_apply,
    gueHermitianMatrixOfCoords_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij.ne', hij, hij.not_gt, Complex.conj_ofReal, div_eq_mul_inv]
  · simp [Complex.conj_ofReal]
  · simp [hji.ne, hji.ne', hji, hji.not_gt, Complex.conj_ofReal, div_eq_mul_inv, sub_eq_add_neg]

theorem measurable_gueHermitianMatrixOfCoords (n : ℕ) :
    Measurable (gueHermitianMatrixOfCoords n) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · simp_rw [gueHermitianMatrixOfCoords_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    exact Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (i, i))
  · by_cases hlt : i < j
    · simp_rw [gueHermitianMatrixOfCoords_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (i, j))).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_pi_apply (j, i))))).div_const _
    · simp_rw [gueHermitianMatrixOfCoords_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (j, i))).sub
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_pi_apply (i, j))))).div_const _

/-- Direct law of `GUE(n)`: pushforward of `N(0, 1)^{⊗(n²)}` under `gueHermitianMatrixOfCoords`. -/
def gueMeasure (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map (gueHermitianMatrixOfCoords n)

theorem gueMeasure_def (n : ℕ) :
    gueMeasure n =
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map (gueHermitianMatrixOfCoords n) :=
  (rfl)

instance isProbabilityMeasure_gueMeasure (n : ℕ) : IsProbabilityMeasure (gueMeasure n) := by
  rw [gueMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_gueHermitianMatrixOfCoords n).aemeasurable).mpr inferInstance

/-- Every sample `G ~ gueMeasure n` is Hermitian (`Gᴴ = G`) almost surely. -/
theorem ae_isHermitian_gueMeasure (n : ℕ) : ∀ᵐ G ∂gueMeasure n, G.IsHermitian := by
  rw [gueMeasure_def]
  have hs : MeasurableSet {G : Matrix (Fin n) (Fin n) ℂ | G.IsHermitian} := by
    have heq : {G : Matrix (Fin n) (Fin n) ℂ | G.IsHermitian} =
        ⋂ i : Fin n, ⋂ j : Fin n,
          {G : Matrix (Fin n) (Fin n) ℂ | star (G j i) = G i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j,
        fun h ↦ by ext i j; exact h i j⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (continuous_star.measurable.comp (measurable_matrix_entry j i))
        (measurable_matrix_entry i j)
  rw [ae_map_iff (measurable_gueHermitianMatrixOfCoords n).aemeasurable hs]
  exact Filter.Eventually.of_forall fun g ↦ isHermitian_gueHermitianMatrixOfCoords n g

/-- Bridge to `TauCeti.Probability.gaussianEnsemble 2 n`: for `0 < n`, scaling
`gaussianEnsemble 2 n` by `√n` yields `gueMeasure n`. -/
theorem map_gaussianEnsemble_two_eq_gueMeasure {n : ℕ} (hn : 0 < n) :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        (fun g ↦ ((Real.sqrt n : ℝ) : ℂ) • TauCeti.Probability.gaussianEnsemble 2 n g) =
      gueMeasure n := by
  have hs : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hfun : (fun g : Fin n × Fin n → ℝ ↦
      ((Real.sqrt n : ℝ) : ℂ) • TauCeti.Probability.gaussianEnsemble 2 n g) =
      gueHermitianMatrixOfCoords n := by
    funext g; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, gueHermitianMatrixOfCoords_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne, ite_eq_left_iff.mpr fun h ↦ absurd hij h,
        mul_inv_cancel_left₀ hs]
    · rw [TauCeti.Probability.gaussianEnsemble_apply_self_of_ne_one g (by decide) i,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_inv_cancel_left₀ hs]
    · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_ne_one g (by decide) hji,
        ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hji.not_gt,
        mul_inv_cancel_left₀ hs]
  rw [hfun, gueMeasure_def]

private def gueRot (n : ℕ) :
    ((Fin n × Fin n) × Fin 2 → ℝ) →ₗ[ℝ] ((Fin n × Fin n) × Fin 2 → ℝ) where
  toFun u q :=
    if q.1.1 = q.1.2 then u q
    else if q.1.1 < q.1.2 then
      if q.2 = 0 then (Real.sqrt 2)⁻¹ * (u (q.1, 0) + u ((q.1.2, q.1.1), 0))
      else (Real.sqrt 2)⁻¹ * (u (q.1, 0) - u ((q.1.2, q.1.1), 0))
    else
      if q.2 = 0 then (Real.sqrt 2)⁻¹ * (u ((q.1.2, q.1.1), 1) - u (q.1, 1))
      else (Real.sqrt 2)⁻¹ * (u ((q.1.2, q.1.1), 1) + u (q.1, 1))
  map_add' u v := by
    ext ⟨p, j⟩; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by
    ext ⟨p, j⟩; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma gueRot_sum_sq {n : ℕ} (u : (Fin n × Fin n) × Fin 2 → ℝ) :
    ∑ q : (Fin n × Fin n) × Fin 2, (gueRot n u q) ^ 2 =
      ∑ q : (Fin n × Fin n) × Fin 2, u q ^ 2 := by
  have hsplit : ∀ f : (Fin n × Fin n) × Fin 2 → ℝ,
      ∑ q : (Fin n × Fin n) × Fin 2, f q =
        ∑ p : Fin n × Fin n, (f (p, 0) + f (p, 1)) := fun f ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ Fin.sum_univ_two _
  have h2 : 2 * ∑ q : (Fin n × Fin n) × Fin 2, (gueRot n u q) ^ 2 =
      2 * ∑ q : (Fin n × Fin n) × Fin 2, u q ^ 2 := by
    rw [hsplit, hsplit, sum_prod_double_eq, sum_prod_double_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp only [gueRot, LinearMap.coe_mk, AddHom.coe_mk, hp.ne, hp.ne', hp, hp.not_gt, h10,
        ↓reduceIte]
      calc ((Real.sqrt 2)⁻¹ * (u (p, 0) + u ((p.2, p.1), 0))) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (u (p, 0) - u ((p.2, p.1), 0))) ^ 2 +
              (((Real.sqrt 2)⁻¹ * (u (p, 1) - u ((p.2, p.1), 1))) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (u (p, 1) + u ((p.2, p.1), 1))) ^ 2)
          = ((Real.sqrt 2)⁻¹) ^ 2 *
              ((u (p, 0) + u ((p.2, p.1), 0)) ^ 2 + (u (p, 0) - u ((p.2, p.1), 0)) ^ 2 +
               (u (p, 1) - u ((p.2, p.1), 1)) ^ 2 + (u (p, 1) + u ((p.2, p.1), 1)) ^ 2) := by
            ring
        _ = u (p, 0) ^ 2 + u (p, 1) ^ 2 + (u ((p.2, p.1), 0) ^ 2 + u ((p.2, p.1), 1) ^ 2) := by
            rw [hs2]; ring
    · simp [gueRot, hp]
    · simp only [gueRot, LinearMap.coe_mk, AddHom.coe_mk, hp.ne', hp.ne, hp.not_gt, hp, h10,
        ↓reduceIte]
      calc ((Real.sqrt 2)⁻¹ * (u ((p.2, p.1), 1) - u (p, 1))) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (u ((p.2, p.1), 1) + u (p, 1))) ^ 2 +
              (((Real.sqrt 2)⁻¹ * (u ((p.2, p.1), 0) + u (p, 0))) ^ 2 +
              ((Real.sqrt 2)⁻¹ * (u ((p.2, p.1), 0) - u (p, 0))) ^ 2)
          = ((Real.sqrt 2)⁻¹) ^ 2 *
              ((u ((p.2, p.1), 1) - u (p, 1)) ^ 2 + (u ((p.2, p.1), 1) + u (p, 1)) ^ 2 +
               (u ((p.2, p.1), 0) + u (p, 0)) ^ 2 + (u ((p.2, p.1), 0) - u (p, 0)) ^ 2) := by
            ring
        _ = u (p, 0) ^ 2 + u (p, 1) ^ 2 + (u ((p.2, p.1), 0) ^ 2 + u ((p.2, p.1), 1) ^ 2) := by
            rw [hs2]; ring
  linarith

private lemma measurePreserving_toComplexMat (n : ℕ) :
    MeasurePreserving (fun (u : (Fin n × Fin n) × Fin 2 → ℝ) ↦
        Matrix.of fun i j : Fin n ↦ (⟨u ((i, j), 0), u ((i, j), 1)⟩ : ℂ))
      (Measure.pi fun _ : (Fin n × Fin n) × Fin 2 ↦ gaussianReal 0 1)
      (stdComplexMatrixMeasure n n) := by
  let toPair : (Fin 2 → ℝ) → ℂ := fun v ↦ (⟨v 0, v 1⟩ : ℂ)
  have hc : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) := by
    have : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [this]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hpair_meas : Measurable toPair := by
    have heq : toPair = (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) :=
      rfl
    rw [heq]
    exact hc.measurable.comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply 1))
  have hpair_mp : MeasurePreserving toPair (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
      stdComplexGaussian := by
    refine ⟨hpair_meas, ?_⟩
    have h2 := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
    have hcomp : toPair =
        (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) := rfl
    rw [hcomp, ← Measure.map_map hc.measurable (MeasurableEquiv.piFinTwo _).measurable, h2,
      stdComplexGaussian_def]
  have hcurry := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin n × Fin n) (_ : Fin 2) ↦ gaussianReal 0 1)
  let uncurryIdx : ((Fin n × Fin n) × Fin 2 → ℝ) → ((p : Fin n × Fin n) × Fin 2 → ℝ) :=
    fun u s ↦ u (s.1, s.2)
  have hidx_mp : MeasurePreserving uncurryIdx
      (Measure.pi fun _ : (Fin n × Fin n) × Fin 2 ↦ gaussianReal 0 1)
      (Measure.pi fun _ : (p : Fin n × Fin n) × Fin 2 ↦ gaussianReal 0 1) := by
    have heq : uncurryIdx = ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
        (Equiv.sigmaEquivProd (Fin n × Fin n) (Fin 2)).symm) := rfl
    rw [heq]
    exact measurePreserving_piCongrLeft (fun _ : (_ : Fin n × Fin n) × Fin 2 ↦ gaussianReal 0 1)
      (Equiv.sigmaEquivProd (Fin n × Fin n) (Fin 2)).symm
  have hmap_pair : MeasurePreserving (fun (f : Fin n × Fin n → Fin 2 → ℝ) (p : Fin n × Fin n) ↦
        toPair (f p)) (Measure.pi fun _ : Fin n × Fin n ↦ Measure.pi fun _ : Fin 2 ↦
        gaussianReal 0 1) (Measure.pi fun _ : Fin n × Fin n ↦ stdComplexGaussian) :=
    measurePreserving_pi _ _ fun _ ↦ hpair_mp
  have hmat := measurePreserving_curry_matMeasure stdComplexGaussian n n
  rw [← stdComplexMatrixMeasure_eq_matMeasure] at hmat
  exact hmat.comp (hmap_pair.comp (hcurry.comp hidx_mp))

/-- Hermitianizing a complex Ginibre matrix `Q ~ stdComplexMatrixMeasure n n` by
`(1/2) • (Q + Qᴴ)` yields `gueMeasure n` (Section 3.4, ``). -/
theorem stdComplexMatrixMeasure_herm_eq_gueMeasure (n : ℕ) :
    (stdComplexMatrixMeasure n n).map (fun Q ↦ ((2 : ℝ)⁻¹ : ℂ) • (Q + Qᴴ)) = gueMeasure n := by
  let toMat : ((Fin n × Fin n) × Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun u ↦ Matrix.of fun i j ↦ (⟨u ((i, j), 0), u ((i, j), 1)⟩ : ℂ)
  have htoMat := measurePreserving_toComplexMat n
  have hrot := measurePreserving_pi_gaussianReal_of_normSq (gueRot n) (@gueRot_sum_sq n)
  let emb : Fin n × Fin n ↪ (Fin n × Fin n) × Fin 2 :=
    ⟨fun p ↦ (p, 0), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hemb : ∀ p : Fin n × Fin n, emb p = (p, 0) := fun _ ↦ rfl
  have hproj := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : (Fin n × Fin n) × Fin 2 ↦ gaussianReal 0 1) emb
  have hherm : (fun u : (Fin n × Fin n) × Fin 2 → ℝ ↦
      ((2 : ℝ)⁻¹ : ℂ) • (toMat u + (toMat u)ᴴ)) =
      gueHermitianMatrixOfCoords n ∘ (fun v (p : Fin n × Fin n) ↦ v (emb p)) ∘ gueRot n := by
    funext u; ext i j
    simp only [Function.comp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, toMat, Matrix.of_apply, gueHermitianMatrixOfCoords_apply, gueRot,
      LinearMap.coe_mk, AddHom.coe_mk, hemb]
    rcases lt_trichotomy i j with hij | rfl | hji
    · apply Complex.ext
      · simp [hij.ne, hij.ne', hij, hij.not_gt, Complex.div_ofReal_re]; field_simp
      · simp [hij.ne, hij.ne', hij, hij.not_gt, Complex.div_ofReal_im]; field_simp; ring
    · apply Complex.ext
      · simp; ring
      · simp
    · apply Complex.ext
      · simp [hji.ne, hji.ne', hji, hji.not_gt, Complex.div_ofReal_re]; field_simp; ring
      · simp [hji.ne, hji.ne', hji, hji.not_gt, Complex.div_ofReal_im]; field_simp; ring
  have hm_herm : Measurable fun Q : Matrix (Fin n) (Fin n) ℂ ↦ ((2 : ℝ)⁻¹ : ℂ) • (Q + Qᴴ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact measurable_const.mul ((measurable_matrix_entry i j).add
      (continuous_star.measurable.comp (measurable_matrix_entry j i)))
  rw [← htoMat.map_eq, Measure.map_map hm_herm htoMat.measurable]
  change (Measure.pi fun _ ↦ gaussianReal 0 1).map
      (fun u ↦ ((2 : ℝ)⁻¹ : ℂ) • (toMat u + (toMat u)ᴴ)) = _
  rw [hherm, ← Measure.map_map (measurable_gueHermitianMatrixOfCoords n)
      (hproj.measurable.comp hrot.measurable),
    ← Measure.map_map hproj.measurable hrot.measurable, hrot.map_eq, hproj.map_eq, gueMeasure_def]

/-- Scaling corollary for unit-variance complex Ginibre `M = (√2)⁻¹ • Q`
(`E[|M_{ij}|²] = 1`): `(1/√2) • (M + Mᴴ) ~ gueMeasure n`. -/
theorem unitComplexGinibre_herm_eq_gueMeasure (n : ℕ) :
    ((stdComplexMatrixMeasure n n).map
        (fun Q : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Q)).map
        (fun M ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (M + Mᴴ)) = gueMeasure n := by
  have hsc : Measurable (fun Q : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Q) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul (measurable_matrix_entry i j)
  have hherm : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (M + Mᴴ)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact measurable_const.mul ((measurable_matrix_entry i j).add
      (continuous_star.measurable.comp (measurable_matrix_entry j i)))
  have hcomp : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (M + Mᴴ)) ∘
      (fun Q ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Q) =
      fun Q ↦ ((2 : ℝ)⁻¹ : ℂ) • (Q + Qᴴ) := by
    funext Q; ext i j
    simp only [Function.comp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, star_mul', map_inv₀, Complex.star_def, Complex.conj_ofReal]
    have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Q i j +
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (starRingEnd ℂ) (Q j i))
        = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (Q i j + (starRingEnd ℂ) (Q j i)) := by ring
      _ = ((2 : ℝ)⁻¹ : ℂ) * (Q i j + (starRingEnd ℂ) (Q j i)) := by rw [h2]
  rw [Measure.map_map hherm hsc, hcomp, stdComplexMatrixMeasure_herm_eq_gueMeasure]

end GUE

end Papers.arxiv_2101_07464
