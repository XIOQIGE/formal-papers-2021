module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.JiangKL
public import Papers.arxiv_2108_09887.TVDataProcessing

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Upper Bound on Total Variation Distance for Products of Gaussian Matrices

Formalizes Section 3 (`upperbound.tex`) and Theorem 1 part `(a)` (`main.tex`): a product $A_r$
of $r \ge 2$ independent normalized Gaussian matrices satisfies
$d_{TV}(A_r, A_1) \le 3 \sum_{i=1}^{r-1} \sqrt{pq / d_i}$.

## Main declarations

- `etvDist_prod_map_le`, `tvDistHalf_prod_map_le`, `map_topLeftBlock_scaledStdGaussianMatrix`,
  `map_mul_transpose_haar_eq_haarSubmatrix`, `map_scaledStdGaussian_mul_transpose_haar`,
  `twoFactorGaussianLaw`.
- `erratum_upperbound_lemma_shape_mismatch`, `tvDistHalf_mul_gaussian_orth_le`,
  `tvDistHalf_mul_gaussian_orth_le_of_beta`, `tvDistHalf_rand_mul_gaussian_orth_le`.
- `tvDistHalf_normalizedGaussianProduct_twoFactor_le`,
  `tvDistHalf_normalizedGaussianProduct_twoFactor_le_inner`,
  `tvDistHalf_normalizedGaussianProduct_twoFactor_le_sum_all`.
- `tvDistHalf_twoFactorGaussianLaw_single_le`, `tvDistHalf_normalizedGaussianProduct_single_le`,
  `exists_upperbound_nonvacuous_witness`.

## Source correspondence & formalization notes

- `upperbound.tex` (13-69), `main.tex` (140-146, 187-192);
  see `README.md#formalization-notes` for `erratum_upperbound_lemma_shape_mismatch`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Product TV Fiberwise Bound and Gaussian/Haar Helpers -/

section ProductTVAndEnsembles

private lemma measurable_matMul (p m q : ℕ) :
    Measurable (fun x : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin m) (Fin q) ℝ ↦ x.1 * x.2) :=
  (continuous_fst.matrix_mul continuous_snd).measurable

private lemma measurable_matTr (p q : ℕ) :
    Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin p) ℝ) :=
  continuous_id.matrix_transpose.measurable

private lemma measurable_smulMat (p q : ℕ) (s : ℝ) :
    Measurable (fun M : Matrix (Fin p) (Fin q) ℝ ↦ s • M) :=
  (continuous_const_smul s).measurable

private lemma prod_map_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → γ} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  rw [← Measure.map_id (μ := ν), Measure.map_prod_map μ ν hf measurable_id, Measure.map_id]

private lemma prod_map_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {g : β → γ} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (Prod.map id g) := by
  rw [← Measure.map_id (μ := μ), Measure.map_prod_map μ ν measurable_id hg, Measure.map_id]

private lemma map_prod_mul_left_lin {a b c d : ℕ}
    (μ : Measure (Matrix (Fin a) (Fin b) ℝ)) (ν : Measure (Matrix (Fin b) (Fin c) ℝ))
    [SFinite ν] {f : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin d) (Fin b) ℝ}
    {F : Matrix (Fin a) (Fin c) ℝ → Matrix (Fin d) (Fin c) ℝ}
    (hf : Measurable f) (hF : Measurable F) (hlin : ∀ A B, F (A * B) = f A * B) :
    ((μ.prod ν).map (fun x ↦ x.1 * x.2)).map F = ((μ.map f).prod ν).map (fun x ↦ x.1 * x.2) := by
  rw [Measure.map_map hF (measurable_matMul a b c),
    show F ∘ (fun x : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ x.1 * x.2) =
        (fun x ↦ x.1 * x.2) ∘ Prod.map f id by funext ⟨_, _⟩; simp [hlin],
    ← Measure.map_map (measurable_matMul d b c) (hf.prodMap measurable_id), ← prod_map_left μ ν hf]

private lemma map_prod_smul_right {p m q : ℕ} (μ : Measure (Matrix (Fin p) (Fin m) ℝ))
    (ν : Measure (Matrix (Fin m) (Fin q) ℝ)) [SFinite ν] (c : ℝ) :
    (μ.prod (ν.map (fun G ↦ c • G))).map (fun x ↦ x.1 * x.2) =
      ((μ.prod ν).map (fun x ↦ x.1 * x.2)).map (fun M ↦ c • M) := by
  rw [prod_map_right μ ν (measurable_smulMat m q c),
    Measure.map_map (measurable_matMul p m q) (measurable_id.prodMap (measurable_smulMat m q c)),
    show (fun x : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin m) (Fin q) ℝ ↦ x.1 * x.2) ∘
        Prod.map id (fun G ↦ c • G) = (fun M ↦ c • M) ∘ (fun x ↦ x.1 * x.2) by
      funext ⟨_, _⟩; simp [Matrix.mul_smul],
    ← Measure.map_map (measurable_smulMat p q c) (measurable_matMul p m q)]

/-- If every fiber pushforward `μ1.map (f a)` is within `etvDist` at most `c` of `μ2.map (g a)`,
then the joint pushforwards under `(a, b) ↦ f a b` and `(a, b) ↦ g a b` along `μA.prod μ1` and
`μA.prod μ2` are also within `etvDist` at most `c`. -/
theorem etvDist_prod_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μA : Measure α) (μ1 μ2 : Measure β)
    [IsProbabilityMeasure μA] [IsFiniteMeasure μ1] (hμ : μ1 univ = μ2 univ)
    {f g : α → β → γ} (hf : Measurable (fun x : α × β ↦ f x.1 x.2))
    (hg : Measurable (fun x : α × β ↦ g x.1 x.2))
    {c : ℝ≥0∞} (hc : ∀ a, etvDist (μ1.map (f a)) (μ2.map (g a)) ≤ c) :
    etvDist ((μA.prod μ1).map (fun x : α × β ↦ f x.1 x.2))
      ((μA.prod μ2).map (fun x : α × β ↦ g x.1 x.2)) ≤ c := by
  have _ : IsFiniteMeasure μ2 := ⟨hμ ▸ measure_lt_top μ1 univ⟩
  have hmap_eq : ((μA.prod μ1).map (fun x : α × β ↦ f x.1 x.2)) univ =
      ((μA.prod μ2).map (fun x : α × β ↦ g x.1 x.2)) univ := by
    rw [Measure.map_apply hf .univ, Measure.map_apply hg .univ, preimage_univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.prod_prod, hμ]
  have _ : IsFiniteMeasure ((μA.prod μ1).map (fun x : α × β ↦ f x.1 x.2)) :=
    ⟨by rw [Measure.map_apply hf .univ, preimage_univ]; exact measure_lt_top _ _⟩
  have hc_eq : 2 * (c / 2) = c := ENNReal.mul_div_cancel' (by norm_num) (by norm_num)
  rw [← hc_eq, etvDist_le_two_mul_iff hmap_eq]
  intro E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hg hE,
    Measure.prod_apply (hf hE), Measure.prod_apply (hg hE)]
  have hpt (a : α) : μ1 (Prod.mk a ⁻¹' ((fun x : α × β ↦ f x.1 x.2) ⁻¹' E)) ≤
      μ2 (Prod.mk a ⁻¹' ((fun x : α × β ↦ g x.1 x.2) ⁻¹' E)) + c / 2 := by
    have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
    have hga : Measurable (g a) := hg.comp measurable_prodMk_left
    have hmap_a : (μ1.map (f a)) univ = (μ2.map (g a)) univ := by
      simp [Measure.map_apply hfa .univ, Measure.map_apply hga .univ, hμ]
    have _ : IsFiniteMeasure (μ1.map (f a)) :=
      ⟨by rw [Measure.map_apply hfa .univ, preimage_univ]; exact measure_lt_top _ _⟩
    have hE_a := (etvDist_le_two_mul_iff hmap_a).mp ((hc a).trans_eq hc_eq.symm) E hE
    rwa [Measure.map_apply hfa hE, Measure.map_apply hga hE] at hE_a
  calc ∫⁻ a, μ1 (Prod.mk a ⁻¹' ((fun x : α × β ↦ f x.1 x.2) ⁻¹' E)) ∂μA
      ≤ ∫⁻ a, (μ2 (Prod.mk a ⁻¹' ((fun x : α × β ↦ g x.1 x.2) ⁻¹' E)) + c / 2) ∂μA :=
        lintegral_mono hpt
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp [lintegral_const]

/-- Fiberwise bound for `tvDistHalf`: if `tvDistHalf (μ1.map (f a)) (μ2.map (g a)) ≤ c` for all
`a`, then `tvDistHalf ((μA.prod μ1).map (fun x ↦ f x.1 x.2))
((μA.prod μ2).map (fun x ↦ g x.1 x.2)) ≤ c`. -/
theorem tvDistHalf_prod_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μA : Measure α) (μ1 μ2 : Measure β)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    {f g : α → β → γ} (hf : Measurable (fun x : α × β ↦ f x.1 x.2))
    (hg : Measurable (fun x : α × β ↦ g x.1 x.2))
    {c : ℝ} (hc : ∀ a, tvDistHalf (μ1.map (f a)) (μ2.map (g a)) ≤ c) :
    tvDistHalf ((μA.prod μ1).map (fun x : α × β ↦ f x.1 x.2))
      ((μA.prod μ2).map (fun x : α × β ↦ g x.1 x.2)) ≤ c := by
  have ⟨a0⟩ : Nonempty α := by
    by_contra h
    have h1 : μA univ = 1 := measure_univ
    rw [show (univ : Set α) = ∅ by ext x; exact (h ⟨x⟩).elim, measure_empty] at h1
    exact zero_ne_one h1
  have hc_nn : 0 ≤ c := (tvDistHalf_nonneg _ _).trans (hc a0)
  have hetv (a : α) : etvDist (μ1.map (f a)) (μ2.map (g a)) ≤ ENNReal.ofReal (2 * c) := by
    have _ : IsProbabilityMeasure (μ1.map (f a)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hf.comp measurable_prodMk_left).aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (μ2.map (g a)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hg.comp measurable_prodMk_left).aemeasurable).mpr inferInstance
    have hle := hc a; rw [tvDistHalf_def, tvDist] at hle
    rw [← ENNReal.ofReal_toReal (etvDist_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hprod := etvDist_prod_map_le μA μ1 μ2 (by simp) hf hg hetv
  have _ : IsProbabilityMeasure ((μA.prod μ1).map (fun x : α × β ↦ f x.1 x.2)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((μA.prod μ2).map (fun x : α × β ↦ g x.1 x.2)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [tvDistHalf_def, tvDist]; linarith [ENNReal.toReal_le_of_le_ofReal (by linarith) hprod]

private lemma map_smul_scaledStdGaussianMatrix (m n : ℕ) (s1 s2 : ℝ) :
    (scaledStdGaussianMatrix m n s2).map (fun G : Matrix (Fin m) (Fin n) ℝ ↦ s1 • G) =
      scaledStdGaussianMatrix m n (s1 * s2) := by
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def, scaledStdGaussianMatrix_def,
    scaledGaussianMatrix_def,
    Measure.map_map (measurable_smulMat m n s1) (measurable_smulMat m n s2)]
  congr 1; funext G; simp [smul_smul]

/-- Pushing `scaledStdGaussianMatrix d q s` forward by extracting the top $p$ rows ($p \le d$)
yields `scaledStdGaussianMatrix p q s`. -/
theorem map_topLeftBlock_scaledStdGaussianMatrix {p q d : ℕ} (hp : p ≤ d) (s : ℝ) :
    (scaledStdGaussianMatrix d q s).map (topLeftBlock hp le_rfl) =
      scaledStdGaussianMatrix p q s := by
  let Q : Matrix (Fin d) (Fin p) ℝ := Matrix.of fun k i ↦ if k = Fin.castLE hp i then 1 else 0
  have hQ : Qᵀ * Q = 1 := by
    ext i j; simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.castLE hp i)]
    · simp [(Fin.castLE_injective hp).eq_iff]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_mul (G : Matrix (Fin d) (Fin q) ℝ) : Qᵀ * G = topLeftBlock hp le_rfl G := by
    ext i j; simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      topLeftBlock_apply, Fin.castLE_rfl]
    rw [Finset.sum_eq_single (Fin.castLE hp i)]; · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop_std : (stdGaussianMatrix d q).map (topLeftBlock hp le_rfl) = stdGaussianMatrix p q := by
    simpa [funext hQ_mul] using
      (measurePreserving_transpose_mul_stdGaussianMatrix (n := q) hQ).map_eq
  rw [scaledStdGaussianMatrix_def, scaledGaussianMatrix_def, scaledStdGaussianMatrix_def,
    scaledGaussianMatrix_def, Measure.map_map (measurable_topLeftBlock hp le_rfl)
      (measurable_smulMat d q s),
    show topLeftBlock (p := p) (q := q) (m := d) (n := q) hp le_rfl ∘
        (fun G : Matrix (Fin d) (Fin q) ℝ ↦ s • G) =
        (fun G : Matrix (Fin p) (Fin q) ℝ ↦ s • G) ∘ topLeftBlock hp le_rfl by
      funext G; ext i j; simp [topLeftBlock_apply],
    ← Measure.map_map (measurable_smulMat p q s) (measurable_topLeftBlock hp le_rfl), htop_std]

/-- Multiplying independent Haar orthonormal-row matrices $U \sim \mathcal{O}_{p, d}$ and
$Z^\top$ ($Z \sim \mathcal{O}_{q, d}$) yields the $p \times q$ Haar submatrix distribution
`haarSubmatrixMeasure hp hq`. -/
theorem map_mul_transpose_haar_eq_haarSubmatrix {p q d : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    ((haarOrthonormalRowsMeasure hp).prod (haarOrthonormalRowsMeasure hq)).map
      (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin q) (Fin d) ℝ ↦ x.1 * x.2ᵀ) =
      haarSubmatrixMeasure hp hq := by
  let μU := haarOrthonormalRowsMeasure hp; let μZ := haarOrthonormalRowsMeasure hq
  have hm_mul : Measurable (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin q) (Fin d) ℝ ↦
      x.1 * x.2ᵀ) := (continuous_fst.matrix_mul continuous_snd.matrix_transpose).measurable
  have hfiber (Z : Matrix (Fin q) (Fin d) ℝ) (hZ : Z * Zᵀ = 1) :
      μU.map (fun U : Matrix (Fin p) (Fin d) ℝ ↦ U * Zᵀ) = haarSubmatrixMeasure hp hq := by
    obtain ⟨Q, hQ, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Z
      (Fin.castLE_injective hq) (by simpa using hZ)
    let Qg : Matrix.orthogonalGroup (Fin d) ℝ :=
      ⟨Q, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simpa using hQ)⟩
    have hmp := measurePreserving_mul_right_haarOrthonormalRowsMeasure hp Qg⁻¹
    rw [show (fun U : Matrix (Fin p) (Fin d) ℝ ↦ U * Zᵀ) = topLeftBlock le_rfl hq ∘
          (fun U : Matrix (Fin p) (Fin d) ℝ ↦
            U * ((Qg⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) by
        funext U; rw [coe_inv_orthogonalGroup Qg, ← hsub]; ext i j
        dsimp only [Qg]; simp [topLeftBlock_apply, Matrix.mul_apply, Matrix.transpose_apply],
      ← Measure.map_map (measurable_topLeftBlock le_rfl hq) hmp.measurable, hmp.map_eq]
    exact map_topLeftBlock_haarOrthonormalRowsMeasure hp hq
  ext B hB; rw [Measure.map_apply hm_mul hB, Measure.prod_apply_symm (hm_mul hB)]
  have hae : (fun Z : Matrix (Fin q) (Fin d) ℝ ↦ μU ((fun U ↦ U * Zᵀ) ⁻¹' B)) =ᵐ[μZ]
      fun _ ↦ haarSubmatrixMeasure hp hq B := by
    filter_upwards [ae_mul_transpose_eq_one_haarOrthonormalRowsMeasure hq] with Z hZ
    have hm_Z : Measurable (fun U : Matrix (Fin p) (Fin d) ℝ ↦ U * Zᵀ) :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [← Measure.map_apply hm_Z hB, hfiber Z hZ]
  exact (lintegral_congr_ae hae).trans (by simp [lintegral_const])

/-- Multiplying a scaled Gaussian matrix $G \sim s \cdot \mathcal{G}_{p, d'}$ on the right by
an independent matrix $L$ with $L^\top \sim \mathcal{O}_{q, d'}$ ($q \le d'$) gives
$s \cdot \mathcal{G}_{p, q}$. -/
theorem map_scaledStdGaussian_mul_transpose_haar {p q d' : ℕ} (hq : q ≤ d') (s : ℝ) :
    ((scaledStdGaussianMatrix p d' s).prod
        ((haarOrthonormalRowsMeasure hq).map Matrix.transpose)).map
      (fun x : Matrix (Fin p) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦ x.1 * x.2) =
      scaledStdGaussianMatrix p q s := by
  let μR := haarOrthonormalRowsMeasure hq; let μG := scaledStdGaussianMatrix d' p s
  have hprod_eq : (scaledStdGaussianMatrix p d' s).prod (μR.map Matrix.transpose) =
      ((μR.prod μG).map (Prod.map Matrix.transpose Matrix.transpose)).map Prod.swap := by
    rw [← map_transpose_scaledStdGaussianMatrix d' p s, ← Measure.prod_swap,
      ← Measure.map_prod_map μR μG (measurable_matTr q d') (measurable_matTr d' p)]
  rw [hprod_eq, Measure.map_map (measurable_matMul p d' q) measurable_swap,
    Measure.map_map ((measurable_matMul p d' q).comp measurable_swap)
      ((measurable_matTr q d').prodMap (measurable_matTr d' p)),
    show ((fun x : Matrix (Fin p) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦ x.1 * x.2) ∘
        Prod.swap) ∘ Prod.map Matrix.transpose Matrix.transpose = Matrix.transpose ∘
        (fun y : Matrix (Fin q) (Fin d') ℝ × Matrix (Fin d') (Fin p) ℝ ↦ y.1 * y.2) by
      funext ⟨_, _⟩; simp [Matrix.transpose_mul],
    ← Measure.map_map (measurable_matTr q p) (measurable_matMul q d' p),
    map_haar_mul_scaledStdGaussian hq s, map_transpose_scaledStdGaussianMatrix]

/-- Law of the two-factor normalized Gaussian product
$W_1 W_r = \left(\frac{1}{\sqrt{d_1}} G_1\right) \left(\frac{1}{\sqrt{d_1}} G_r\right)$
of dimensions $p \times q$. -/
def twoFactorGaussianLaw (p q d1 : ℕ) : Measure (Matrix (Fin p) (Fin q) ℝ) :=
  ((scaledStdGaussianMatrix p d1 ((Real.sqrt (d1 : ℝ))⁻¹)).prod
    (scaledStdGaussianMatrix d1 q ((Real.sqrt (d1 : ℝ))⁻¹))).map
      (fun x : Matrix (Fin p) (Fin d1) ℝ × Matrix (Fin d1) (Fin q) ℝ ↦ x.1 * x.2)

/-- Definitional unfolding of `twoFactorGaussianLaw`. -/
theorem twoFactorGaussianLaw_def (p q d1 : ℕ) :
    twoFactorGaussianLaw p q d1 =
      ((scaledStdGaussianMatrix p d1 ((Real.sqrt (d1 : ℝ))⁻¹)).prod
        (scaledStdGaussianMatrix d1 q ((Real.sqrt (d1 : ℝ))⁻¹))).map
          (fun x : Matrix (Fin p) (Fin d1) ℝ × Matrix (Fin d1) (Fin q) ℝ ↦ x.1 * x.2) := rfl

/-- `twoFactorGaussianLaw` is a probability measure. -/
instance instIsProbabilityMeasure_twoFactorGaussianLaw (p q d1 : ℕ) :
    IsProbabilityMeasure (twoFactorGaussianLaw p q d1) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_matMul p d1 q).aemeasurable).mpr inferInstance

end ProductTVAndEnsembles

/-! ### 2. Erratum Witness and Repaired Gaussian-Times-Orthogonal Lemma -/

section RepairedUpperBoundLemma

/-- **Erratum witness (`upperbound.tex:13-20`)**: under $1 \le p$, $1 \le q$, $\beta < 1$, and
$pq \le \beta d$, we must have $q < d$ (and in particular $d \ne q$). Thus writing
$L \sim \mathcal{O}_{d', d}$ in `upperbound.tex:15` gives $A G L \in \mathbb{R}^{p \times d}$,
incompatible with $A Z^\top \in \mathbb{R}^{p \times q}$; the repaired statement takes
$L \in \mathbb{R}^{d' \times q}$ with $L^\top \sim \mathcal{O}_{q, d'}$. -/
theorem erratum_upperbound_lemma_shape_mismatch {p q d : ℕ} {β : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hβ : β < 1) (hpd : (p : ℝ) * q ≤ β * d) :
    q < d ∧ d ≠ q := by
  have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_le_pq : (q : ℝ) ≤ (p : ℝ) * q := by nlinarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, mul_zero] at hpd; linarith
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hqd : q < d := Nat.cast_lt.mp (lt_of_le_of_lt (hq_le_pq.trans hpd) (by nlinarith))
    exact ⟨hqd, hqd.ne'⟩

/-- **Repaired Lemma (`upperbound.tex:13-20`)**: for deterministic $A \in \mathbb{R}^{p \times d}$
with $1 \le p, q$, $p, q \le d$, and $q \le d'$, if $G \sim \frac{1}{\sqrt{d}} \mathcal{G}_{d, d'}$
and $L^\top \sim \mathcal{O}_{q, d'}$ are independent, and $Z \sim \mathcal{O}_{q, d}$, then
$$d_{TV}(A G L, A Z^\top) \le 3 \sqrt{\frac{pq}{d}}.$$ -/
theorem tvDistHalf_mul_gaussian_orth_le {p q d d' : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : p ≤ d) (hqd : q ≤ d) (hqd' : q ≤ d') (A : Matrix (Fin p) (Fin d) ℝ) :
    tvDistHalf
      ((((scaledStdGaussianMatrix d d' ((Real.sqrt (d : ℝ))⁻¹)).prod
          ((haarOrthonormalRowsMeasure hqd').map Matrix.transpose)).map
            (fun x : Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦
              x.1 * x.2)).map (fun M ↦ A * M))
      (((haarOrthonormalRowsMeasure hqd).map Matrix.transpose).map (fun M ↦ A * M)) ≤
    3 * Real.sqrt ((p * q : ℝ) / d) := by
  obtain ⟨B, Q, hAQ, hB⟩ := exists_square_factor_mul_orthogonal hp A
  let B0 : Matrix (Fin p) (Fin p) ℝ := topLeftBlock le_rfl hp B
  let s : ℝ := (Real.sqrt (d : ℝ))⁻¹
  let μG := scaledStdGaussianMatrix d d' s
  let μL := (haarOrthonormalRowsMeasure hqd').map Matrix.transpose
  let μGL := (μG.prod μL).map (fun x : Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦
    x.1 * x.2)
  let μZt := (haarOrthonormalRowsMeasure hqd).map Matrix.transpose
  have hm_Q : Measurable (fun M : Matrix (Fin d) (Fin q) ℝ ↦
      (Q : Matrix (Fin d) (Fin d) ℝ) * M) := (continuous_const.matrix_mul continuous_id).measurable
  have hm_top := measurable_topLeftBlock (p := p) (q := q) (m := d) (n := q) hp le_rfl
  have hm_B0 : Measurable (fun M : Matrix (Fin p) (Fin q) ℝ ↦ B0 * M) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hQ_inv_GL : μGL.map (fun M ↦ (Q : Matrix (Fin d) (Fin d) ℝ) * M) = μGL := by
    have hm_QG : Measurable (fun G : Matrix (Fin d) (Fin d') ℝ ↦
        (Q : Matrix (Fin d) (Fin d) ℝ) * G) :=
      (continuous_const.matrix_mul continuous_id).measurable
    rw [map_prod_mul_left_lin μG μL hm_QG hm_Q (fun G L ↦ (Matrix.mul_assoc _ G L).symm),
      mul_left_invariant_scaledStdGaussianMatrix d d' s Q]
  have htop_GL : μGL.map (topLeftBlock hp le_rfl) = scaledStdGaussianMatrix p q s := by
    rw [map_prod_mul_left_lin μG μL (measurable_topLeftBlock hp le_rfl) hm_top
        (fun G L ↦ by ext i j; simp [topLeftBlock_apply, Matrix.mul_apply]),
      map_topLeftBlock_scaledStdGaussianMatrix hp s, map_scaledStdGaussian_mul_transpose_haar]
  have hQ_inv_Zt : μZt.map (fun M ↦ (Q : Matrix (Fin d) (Fin d) ℝ) * M) = μZt := by
    have hm_R : Measurable (fun Z : Matrix (Fin q) (Fin d) ℝ ↦
        Z * ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [show μZt = (haarOrthonormalRowsMeasure hqd).map Matrix.transpose from rfl,
      Measure.map_map hm_Q (measurable_matTr q d),
      show (fun M : Matrix (Fin d) (Fin q) ℝ ↦ (Q : Matrix (Fin d) (Fin d) ℝ) * M) ∘
          Matrix.transpose = Matrix.transpose ∘ (fun Z : Matrix (Fin q) (Fin d) ℝ ↦
            Z * ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) by
        funext Z; simp only [Function.comp_apply]
        rw [coe_inv_orthogonalGroup Q, Matrix.transpose_mul, Matrix.transpose_transpose],
      ← Measure.map_map (measurable_matTr q d) hm_R,
      (measurePreserving_mul_right_haarOrthonormalRowsMeasure hqd Q⁻¹).map_eq]
  have htop_Zt : μZt.map (topLeftBlock hp le_rfl) = haarSubmatrixMeasure hp hqd := by
    rw [show μZt = (haarOrthonormalRowsMeasure hqd).map Matrix.transpose from rfl,
      Measure.map_map hm_top (measurable_matTr q d),
      show topLeftBlock (p := p) (q := q) (m := d) (n := q) hp le_rfl ∘ Matrix.transpose =
          Matrix.transpose ∘ topLeftBlock (p := q) (q := p) (m := q) (n := d) le_rfl hp by
        funext Z; ext i j; simp [topLeftBlock_apply],
      ← Measure.map_map (measurable_matTr q p) (measurable_topLeftBlock le_rfl hp),
      map_topLeftBlock_haarOrthonormalRowsMeasure hqd hp, map_transpose_haarSubmatrixMeasure hqd hp]
  have hcomp_A : (fun M : Matrix (Fin d) (Fin q) ℝ ↦ A * M) =
      ((fun M : Matrix (Fin p) (Fin q) ℝ ↦ B0 * M) ∘ (topLeftBlock hp le_rfl)) ∘
        (fun M : Matrix (Fin d) (Fin q) ℝ ↦ (Q : Matrix (Fin d) (Fin d) ℝ) * M) := by
    funext M; simp only [Function.comp_apply, B0]; rw [hAQ, Matrix.mul_assoc]
    exact topRows_mul_topLeftBlock_eq hp B hB _
  change tvDistHalf (μGL.map (fun M ↦ A * M)) (μZt.map (fun M ↦ A * M)) ≤ _
  rw [hcomp_A, ← Measure.map_map (hm_B0.comp hm_top) hm_Q,
    ← Measure.map_map (hm_B0.comp hm_top) hm_Q, hQ_inv_GL, hQ_inv_Zt,
    ← Measure.map_map hm_B0 hm_top, ← Measure.map_map hm_B0 hm_top, htop_GL, htop_Zt]
  exact (tvDistHalf_map_le (scaledStdGaussianMatrix p q s)
      (haarSubmatrixMeasure hp hqd) hm_B0).trans
    (tvDistHalf_scaledGaussian_haarSubmatrix_le hp1 hq1 hp hqd)

/-- Specialization of `tvDistHalf_mul_gaussian_orth_le` under the `upperbound.tex:14` hypotheses
$pq \le \beta d$ and $pq \le \beta d'$ ($\beta < 1$). -/
theorem tvDistHalf_mul_gaussian_orth_le_of_beta {p q d d' : ℕ} {β : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hβ : β < 1)
    (hpd : (p : ℝ) * q ≤ β * d) (hqd' : (p : ℝ) * q ≤ β * d')
    (A : Matrix (Fin p) (Fin d) ℝ) :
    tvDistHalf
      ((((scaledStdGaussianMatrix d d' ((Real.sqrt (d : ℝ))⁻¹)).prod
          ((haarOrthonormalRowsMeasure
              ((erratum_upperbound_lemma_shape_mismatch hp1 hq1 hβ hqd').1.le)).map
            Matrix.transpose)).map
            (fun x : Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦
              x.1 * x.2)).map (fun M ↦ A * M))
      (((haarOrthonormalRowsMeasure
          ((erratum_upperbound_lemma_shape_mismatch hp1 hq1 hβ hpd).1.le)).map
        Matrix.transpose).map (fun M ↦ A * M)) ≤
    3 * Real.sqrt ((p * q : ℝ) / d) :=
  tvDistHalf_mul_gaussian_orth_le hp1 hq1
    ((erratum_upperbound_lemma_shape_mismatch hq1 hp1 hβ (by simpa [mul_comm] using hpd)).1.le)
    ((erratum_upperbound_lemma_shape_mismatch hp1 hq1 hβ hpd).1.le)
    ((erratum_upperbound_lemma_shape_mismatch hp1 hq1 hβ hqd').1.le) A

/-- Random-`A` version of `tvDistHalf_mul_gaussian_orth_le`: for any probability measure `μA` on
`Matrix (Fin p) (Fin d) ℝ` independent of $(G, L)$ and $Z$,
$d_{TV}(A G L, A Z^\top) \le 3 \sqrt{pq / d}$. -/
theorem tvDistHalf_rand_mul_gaussian_orth_le {p q d d' : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : p ≤ d) (hqd : q ≤ d) (hqd' : q ≤ d')
    (μA : Measure (Matrix (Fin p) (Fin d) ℝ)) [IsProbabilityMeasure μA] :
    tvDistHalf
      ((μA.prod
        (((scaledStdGaussianMatrix d d' ((Real.sqrt (d : ℝ))⁻¹)).prod
          ((haarOrthonormalRowsMeasure hqd').map Matrix.transpose)).map
            (fun x : Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦
              x.1 * x.2))).map
        (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin q) ℝ ↦ x.1 * x.2))
      ((μA.prod ((haarOrthonormalRowsMeasure hqd).map Matrix.transpose)).map
        (fun x : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin d) (Fin q) ℝ ↦ x.1 * x.2)) ≤
    3 * Real.sqrt ((p * q : ℝ) / d) := by
  have _ : IsProbabilityMeasure (((scaledStdGaussianMatrix d d' ((Real.sqrt (d : ℝ))⁻¹)).prod
      ((haarOrthonormalRowsMeasure hqd').map Matrix.transpose)).map
      (fun x : Matrix (Fin d) (Fin d') ℝ × Matrix (Fin d') (Fin q) ℝ ↦ x.1 * x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_matMul d d' q).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((haarOrthonormalRowsMeasure hqd).map Matrix.transpose) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_matTr q d).aemeasurable).mpr inferInstance
  exact tvDistHalf_prod_map_le μA _ _ (measurable_matMul p d q) (measurable_matMul p d q)
    (fun A ↦ tvDistHalf_mul_gaussian_orth_le hp1 hq1 hp hqd hqd' A)

end RepairedUpperBoundLemma

/-! ### 3. Reduction of `normalizedGaussianProductLaw` to `twoFactorGaussianLaw` -/

section ProductUpperBoundTheorem

private lemma map_splitLast_stdGaussianChainMeasure {r : ℕ} (d : Fin (r + 2) → ℕ) :
    (stdGaussianChainMeasure (r + 1) d).map
        (fun G : gaussChainSpace (r + 1) d ↦ (fun i : Fin r ↦ G i.castSucc, G (Fin.last r))) =
      (stdGaussianChainMeasure r (fun j : Fin (r + 1) ↦ d j.castSucc)).prod
        (TauCeti.Probability.stdGaussianMatrix (d (Fin.last r).castSucc)
          (d (Fin.last r).succ)) := by
  let α : Fin (r + 1) → Type := fun i ↦ Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) ℝ
  let μ : ∀ i : Fin (r + 1), Measure (α i) :=
    fun i ↦ TauCeti.Probability.stdGaussianMatrix (d i.castSucc) (d i.succ)
  let e0 : ((∀ i : Fin r, α i.castSucc) × α (Fin.last r)) ≃ ∀ i : Fin (r + 1), α i :=
    { toFun := fun p i ↦ Fin.lastCases p.2 (fun j ↦ p.1 j) i
      invFun := fun G ↦ (fun i : Fin r ↦ G i.castSucc, G (Fin.last r))
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
  have hm_to : Measurable e0 := by
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ ?_)
    · rw [show (fun p : (∀ i : Fin r, α i.castSucc) × α (Fin.last r) ↦ e0 p (Fin.last r)) =
          Prod.snd by funext _; simp [e0]]; exact measurable_snd
    · intro j
      rw [show (fun p : (∀ i : Fin r, α i.castSucc) × α (Fin.last r) ↦ e0 p j.castSucc) =
          (fun f : ∀ i : Fin r, α i.castSucc ↦ f j) ∘ Prod.fst by funext _; simp [e0]]
      exact (measurable_pi_apply j).comp measurable_fst
  let e : ((∀ i : Fin r, α i.castSucc) × α (Fin.last r)) ≃ᵐ ∀ i : Fin (r + 1), α i :=
    { toEquiv := e0, measurable_toFun := hm_to,
      measurable_invFun := (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
        (measurable_pi_apply (Fin.last r)) }
  have hmap : (((Measure.pi fun i : Fin r ↦ μ i.castSucc).prod (μ (Fin.last r))).map e) =
      Measure.pi μ := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hpre : e ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : Fin r ↦ s i.castSucc) ×ˢ s (Fin.last r) := by
      ext ⟨_, _⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun j ↦ by simpa [e, e0] using h j.castSucc,
          by simpa [e, e0] using h (Fin.last r)⟩,
        fun ⟨h1, h2⟩ i ↦ Fin.lastCases (by simp [e, e0, h2]) (fun j ↦ by simp [e, e0, h1 j]) i⟩
    rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  have hsymm := congrArg (Measure.map e.symm) hmap
  rw [Measure.map_map e.symm.measurable e.measurable,
    show (e.symm ∘ e) = id from funext e.left_inv, Measure.map_id] at hsymm
  rw [stdGaussianChainMeasure_def, stdGaussianChainMeasure_def]; exact hsymm.symm

private lemma map_prod_normalizedPrefixProdLaw_scaled {r : ℕ} (d : Fin (r + 2) → ℕ) (s : ℝ) :
    ((normalizedPrefixProdLaw (fun j : Fin (r + 1) ↦ d j.castSucc)).prod
      (scaledStdGaussianMatrix (d (Fin.last r).castSucc) (d (Fin.last r).succ) s)).map
        (fun x : Matrix (Fin (d (Fin.castSucc 0))) (Fin (d (Fin.last r).castSucc)) ℝ ×
            Matrix (Fin (d (Fin.last r).castSucc)) (Fin (d (Fin.last r).succ)) ℝ ↦ x.1 * x.2) =
      (stdGaussianChainMeasure (r + 1) d).map (fun G ↦
        normalizedPrefixProd (fun j : Fin (r + 1) ↦ d j.castSucc) (fun i ↦ G i.castSucc) *
          (s • G (Fin.last r))) := by
  let d' : Fin (r + 1) → ℕ := fun j ↦ d j.castSucc
  have hm1 := measurable_normalizedPrefixProd d'
  have hm2 := measurable_smulMat (d (Fin.last r).castSucc) (d (Fin.last r).succ) s
  have hm_sp : Measurable (fun G : gaussChainSpace (r + 1) d ↦
      (fun i : Fin r ↦ G i.castSucc, G (Fin.last r))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last r))
  rw [normalizedPrefixProdLaw_def, scaledStdGaussianMatrix_def, scaledGaussianMatrix_def,
    Measure.map_prod_map _ _ hm1 hm2, ← map_splitLast_stdGaussianChainMeasure,
    Measure.map_map (measurable_matMul _ _ _) (hm1.prodMap hm2),
    Measure.map_map ((measurable_matMul _ _ _).comp (hm1.prodMap hm2)) hm_sp]; rfl

private lemma map_prod_mul_transpose_right {p m q : ℕ}
    (μP : Measure (Matrix (Fin p) (Fin m) ℝ)) (μZ : Measure (Matrix (Fin m) (Fin q) ℝ))
    (νB : Measure (Matrix (Fin q) (Fin q) ℝ))
    [IsProbabilityMeasure μP] [IsProbabilityMeasure μZ] [IsProbabilityMeasure νB] :
    (((μP.prod μZ).map (fun x : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin m) (Fin q) ℝ ↦
        x.1 * x.2)).prod νB).map
      (fun x : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ ↦ x.1 * x.2ᵀ) =
      (μP.prod ((μZ.prod νB).map
        (fun x : Matrix (Fin m) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ ↦ x.1 * x.2ᵀ))).map
        (fun x : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin m) (Fin q) ℝ ↦ x.1 * x.2) := by
  let μPZ := (μP.prod μZ).map (fun x : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin m) (Fin q) ℝ ↦
    x.1 * x.2)
  rw [show (μPZ.prod νB).map (fun x ↦ x.1 * x.2ᵀ) =
        (μPZ.prod (νB.map Matrix.transpose)).map (fun x ↦ x.1 * x.2) by
      rw [prod_map_right μPZ νB (measurable_matTr q q),
        Measure.map_map (measurable_matMul p q q) (measurable_id.prodMap (measurable_matTr q q))]
      rfl,
    show (μZ.prod νB).map (fun x ↦ x.1 * x.2ᵀ) =
        (μZ.prod (νB.map Matrix.transpose)).map (fun x ↦ x.1 * x.2) by
      rw [prod_map_right μZ νB (measurable_matTr q q),
        Measure.map_map (measurable_matMul m q q) (measurable_id.prodMap (measurable_matTr q q))]
      rfl,
    map_prod_mul_assoc]

private lemma map_haar_mul_transpose_nuB_congr {q n1 n2 : ℕ} (hn : n1 = n2)
    (hq1 : q ≤ n1) (hq2 : q ≤ n2) (s : ℝ)
    (νB : Measure (Matrix (Fin q) (Fin q) ℝ)) [IsProbabilityMeasure νB]
    (hνB : (νB.prod (haarOrthonormalRowsMeasure hq1)).map
        (fun x : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin n1) ℝ ↦ x.1 * x.2) =
      scaledStdGaussianMatrix q n1 s) :
    (((haarOrthonormalRowsMeasure hq2).map Matrix.transpose).prod νB).map
        (fun x : Matrix (Fin n2) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ ↦ x.1 * x.2ᵀ) =
      scaledStdGaussianMatrix n2 q s := by
  subst hn
  have hm1 : Measurable (fun x : Matrix (Fin n1) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ ↦
      x.1 * x.2ᵀ) := (continuous_fst.matrix_mul continuous_snd.matrix_transpose).measurable
  have hprod : ((haarOrthonormalRowsMeasure hq1).map Matrix.transpose).prod νB =
      ((νB.prod (haarOrthonormalRowsMeasure hq1)).map (Prod.map id Matrix.transpose)).map
        Prod.swap := by
    rw [← Measure.prod_swap, prod_map_right νB (haarOrthonormalRowsMeasure hq1)
      (measurable_matTr q n1)]
  rw [hprod, Measure.map_map hm1 measurable_swap,
    Measure.map_map (hm1.comp measurable_swap) (measurable_id.prodMap (measurable_matTr q n1)),
    show ((fun x : Matrix (Fin n1) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ ↦ x.1 * x.2ᵀ) ∘
        Prod.swap) ∘ Prod.map id Matrix.transpose = Matrix.transpose ∘
        (fun y : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin n1) ℝ ↦ y.1 * y.2) by
      funext ⟨_, _⟩; simp [Matrix.transpose_mul],
    ← Measure.map_map (measurable_matTr q n1) (measurable_matMul q q n1), hνB,
    map_transpose_scaledStdGaussianMatrix]

private abbrev midIdx {k : ℕ} (m : ℕ) (hm : m ≤ k + 1) : Fin (k + 3) :=
  ⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hm)⟩

private def prefixProdLaw {k : ℕ} (d : Fin (k + 3) → ℕ) :
    (m : ℕ) → (hm : m ≤ k) →
      Measure (Matrix (Fin (d 0)) (Fin (d (midIdx m (hm.trans (Nat.le_succ k))))) ℝ)
  | 0, _ =>
      scaledStdGaussianMatrix (d 0) (d (midIdx 0 (Nat.zero_le _)))
        ((Real.sqrt (d (midIdx 0 (Nat.zero_le _)) : ℝ))⁻¹)
  | m + 1, hm =>
      ((prefixProdLaw d m (Nat.le_of_succ_le hm)).prod
        (scaledStdGaussianMatrix (d (midIdx m ((Nat.le_of_succ_le hm).trans (Nat.le_succ k))))
          (d (midIdx (m + 1) (hm.trans (Nat.le_succ k))))
          ((Real.sqrt (d (midIdx (m + 1) (hm.trans (Nat.le_succ k))) : ℝ))⁻¹))).map
        (fun x ↦ x.1 * x.2)

private lemma instIsProbabilityMeasure_prefixProdLaw {k : ℕ} (d : Fin (k + 3) → ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), IsProbabilityMeasure (prefixProdLaw d m hm)
  | 0, _ => by rw [prefixProdLaw]; infer_instance
  | m + 1, hm => by
      rw [prefixProdLaw]
      have _ := instIsProbabilityMeasure_prefixProdLaw d m (Nat.le_of_succ_le hm)
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_matMul _ _ _).aemeasurable).mpr inferInstance

private lemma prefixProdLaw_eq_normalizedPrefixProdLaw {k : ℕ} (d : Fin (k + 3) → ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      prefixProdLaw d m hm =
        normalizedPrefixProdLaw (fun j : Fin (m + 2) ↦ d ⟨j.1, by omega⟩)
  | 0, _ => by
      let d1 : Fin 2 → ℕ := fun j ↦ d ⟨j.1, by omega⟩
      let μ : ∀ i : Fin 1, Measure (Matrix (Fin (d1 i.castSucc)) (Fin (d1 i.succ)) ℝ) :=
        fun i ↦ TauCeti.Probability.stdGaussianMatrix (d1 i.castSucc) (d1 i.succ)
      have hfn : normalizedPrefixProd d1 =
          (fun G : Matrix (Fin (d1 0)) (Fin (d1 1)) ℝ ↦ ((Real.sqrt (d1 1 : ℝ))⁻¹) • G) ∘
            (Function.eval 0) := by
        funext G; simp [normalizedPrefixProd_succ, normalizedPrefixProd_zero]
      rw [prefixProdLaw, normalizedPrefixProdLaw_def, stdGaussianChainMeasure_def, hfn,
        ← Measure.map_map (measurable_smulMat _ _ _) (measurable_pi_apply 0),
        (measurePreserving_eval μ 0).map_eq, scaledStdGaussianMatrix_def,
        scaledGaussianMatrix_def]; rfl
  | m + 1, hm => by
      let d' : Fin (m + 3) → ℕ := fun j ↦ d ⟨j.1, by omega⟩
      rw [prefixProdLaw, prefixProdLaw_eq_normalizedPrefixProdLaw d m (Nat.le_of_succ_le hm)]
      change ((normalizedPrefixProdLaw (fun j : Fin (m + 2) ↦ d' j.castSucc)).prod
        (scaledStdGaussianMatrix (d' (Fin.last (m + 1)).castSucc) (d' (Fin.last (m + 1)).succ)
          ((Real.sqrt (d' (Fin.last (m + 1)).succ : ℝ))⁻¹))).map (fun x ↦ x.1 * x.2) = _
      rw [map_prod_normalizedPrefixProdLaw_scaled d', normalizedPrefixProdLaw_def]
      exact congrArg (fun f ↦ (stdGaussianChainMeasure (m + 2) d').map f)
        (funext fun G ↦ (normalizedPrefixProd_succ d' G).symm)

private def prefixOrthLaw {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (m : ℕ) (hm : m ≤ k) :
    Measure (Matrix (Fin (d 0)) (Fin (d (Fin.last (k + 2)))) ℝ) :=
  let s : ℝ := Real.sqrt ((d (midIdx m (hm.trans (Nat.le_succ k))) : ℝ) /
    (d (midIdx k (Nat.le_succ k)) : ℝ))
  let hq_m : d (Fin.last (k + 2)) ≤ d (midIdx m (hm.trans (Nat.le_succ k))) :=
    (le_max_right _ _).trans (hd_ge ⟨m, Nat.lt_succ_of_le hm⟩)
  ((prefixProdLaw d m hm).prod ((haarOrthonormalRowsMeasure hq_m).map Matrix.transpose)).map
    (fun x ↦ s • (x.1 * x.2))

private lemma instIsProbabilityMeasure_prefixOrthLaw {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (m : ℕ) (hm : m ≤ k) :
    IsProbabilityMeasure (prefixOrthLaw d hd_ge m hm) := by
  rw [prefixOrthLaw]; have _ := instIsProbabilityMeasure_prefixProdLaw d m hm
  have hm_f : Measurable (fun x :
      Matrix (Fin (d 0)) (Fin (d (midIdx m (hm.trans (Nat.le_succ k))))) ℝ ×
      Matrix (Fin (d (midIdx m (hm.trans (Nat.le_succ k))))) (Fin (d (Fin.last (k + 2)))) ℝ ↦
      Real.sqrt ((d (midIdx m (hm.trans (Nat.le_succ k))) : ℝ) /
        (d (midIdx k (Nat.le_succ k)) : ℝ)) • (x.1 * x.2)) :=
    ((continuous_const_smul _).comp (continuous_fst.matrix_mul continuous_snd)).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm_f.aemeasurable).mpr inferInstance

private lemma tvDistHalf_prefixOrthLaw_step {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (m : ℕ) (hm : m < k) :
    tvDistHalf (prefixOrthLaw d hd_ge (m + 1) hm) (prefixOrthLaw d hd_ge m hm.le) ≤
      3 * Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨m + 1, by omega⟩) := by
  have hm1 : m ≤ k + 1 := hm.le.trans (Nat.le_succ k)
  have hm2 : m + 1 ≤ k + 1 := Nat.le_succ_of_le hm
  have hp_m1 : d 0 ≤ d (midIdx m hm1) := (le_max_left _ _).trans (hd_ge ⟨m, by omega⟩)
  have hq_m1 : d (Fin.last (k + 2)) ≤ d (midIdx m hm1) :=
    (le_max_right _ _).trans (hd_ge ⟨m, by omega⟩)
  have hq_m2 : d (Fin.last (k + 2)) ≤ d (midIdx (m + 1) hm2) :=
    (le_max_right _ _).trans (hd_ge ⟨m + 1, by omega⟩)
  have hd_m1_pos : (0 : ℝ) < (d (midIdx m hm1) : ℝ) := by exact_mod_cast (hp1.trans hp_m1)
  have hd_m2_pos : (0 : ℝ) < (d (midIdx (m + 1) hm2) : ℝ) := by exact_mod_cast (hq1.trans hq_m2)
  let s_m : ℝ := Real.sqrt ((d (midIdx m hm1) : ℝ) / (d (midIdx k (Nat.le_succ k)) : ℝ))
  let s_m1 : ℝ := Real.sqrt ((d (midIdx (m + 1) hm2) : ℝ) / (d (midIdx k (Nat.le_succ k)) : ℝ))
  let c : ℝ := Real.sqrt ((d (midIdx m hm1) : ℝ) / (d (midIdx (m + 1) hm2) : ℝ))
  have hs_mul : s_m1 * c = s_m := by
    dsimp [s_m, s_m1, c]
    rw [← Real.sqrt_mul (div_nonneg hd_m2_pos.le (Nat.cast_nonneg _))]
    congr 1; field_simp [hd_m2_pos.ne']
  let μA := prefixProdLaw d m hm.le
  have _ := instIsProbabilityMeasure_prefixProdLaw d m hm.le
  let μG' := scaledStdGaussianMatrix (d (midIdx m hm1)) (d (midIdx (m + 1) hm2))
    ((Real.sqrt (d (midIdx m hm1) : ℝ))⁻¹)
  let μW := scaledStdGaussianMatrix (d (midIdx m hm1)) (d (midIdx (m + 1) hm2))
    ((Real.sqrt (d (midIdx (m + 1) hm2) : ℝ))⁻¹)
  let μZt_m2 := (haarOrthonormalRowsMeasure hq_m2).map Matrix.transpose
  let μZt_m1 := (haarOrthonormalRowsMeasure hq_m1).map Matrix.transpose
  have hμW : μW = μG'.map (fun G ↦ c • G) := by
    dsimp only [μW, μG']; rw [map_smul_scaledStdGaussianMatrix]; congr 1
    have hsq1 : Real.sqrt (d (midIdx m hm1) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_m1_pos).ne'
    have hsq2 : Real.sqrt (d (midIdx (m + 1) hm2) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_m2_pos).ne'
    dsimp [c]; rw [Real.sqrt_div hd_m1_pos.le]; field_simp [hsq1, hsq2]
  have hLHS : prefixOrthLaw d hd_ge (m + 1) hm =
      ((μA.prod ((μG'.prod μZt_m2).map (fun x ↦ x.1 * x.2))).map (fun x ↦ x.1 * x.2)).map
        (fun M ↦ s_m • M) := by
    change ((prefixProdLaw d (m + 1) hm).prod μZt_m2).map
      ((fun M ↦ s_m1 • M) ∘ (fun x ↦ x.1 * x.2)) = _
    rw [← Measure.map_map (measurable_smulMat _ _ s_m1) (measurable_matMul _ _ _),
      show prefixProdLaw d (m + 1) hm = (μA.prod μW).map (fun x ↦ x.1 * x.2) from rfl,
      map_prod_mul_assoc μA μW μZt_m2, hμW,
      ← map_prod_mul_left_lin μG' μZt_m2 (measurable_smulMat _ _ c) (measurable_smulMat _ _ c)
        (fun A B ↦ (Matrix.smul_mul c A B).symm),
      map_prod_smul_right, Measure.map_map (measurable_smulMat _ _ s_m1) (measurable_smulMat _ _ c)]
    simp [Function.comp_def, smul_smul, hs_mul]
  have hRHS : prefixOrthLaw d hd_ge m hm.le =
      ((μA.prod μZt_m1).map (fun x ↦ x.1 * x.2)).map (fun M ↦ s_m • M) := by
    rw [Measure.map_map (measurable_smulMat _ _ s_m) (measurable_matMul _ _ _)]; rfl
  rw [hLHS, hRHS]
  have _ : IsProbabilityMeasure
      ((μA.prod ((μG'.prod μZt_m2).map (fun x ↦ x.1 * x.2))).map (fun x ↦ x.1 * x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_matMul _ _ _).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((μA.prod μZt_m1).map (fun x ↦ x.1 * x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_matMul _ _ _).aemeasurable).mpr inferInstance
  exact (tvDistHalf_map_le _ _ (measurable_smulMat _ _ s_m)).trans
    (tvDistHalf_rand_mul_gaussian_orth_le hp1 hq1 hp_m1 hq_m1 hq_m2 μA)

/-- **Upper bound theorem (`upperbound.tex:38-43`)**: for $r = k + 2 \ge 2$ normalized Gaussian
matrices with dimensions $d : \mathrm{Fin}(k + 3) \to \mathbb{N}$ satisfying $p = d_0 \ge 1$,
$q = d_{k+2} \ge 1$, $\max(p, q) \le d_i$ for all $1 \le i \le k + 1$, and $d_{k+1} = d_1$,
$$d_{TV}(A_r, W_1 W_r) \le 3 \sum_{i=1}^{k} \sqrt{\frac{pq}{d_i}}.$$ -/
theorem tvDistHalf_normalizedGaussianProduct_twoFactor_le {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hd_symm : d ⟨k + 1, by omega⟩ = d 1) :
    tvDistHalf (normalizedGaussianProductLaw d)
        (twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
      3 * ∑ i : Fin k, Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩) := by
  have h1_mk : midIdx (k := k) 0 (Nat.zero_le _) = 1 := Fin.ext (by simp)
  have hq_k1 : d (Fin.last (k + 2)) ≤ d (midIdx k (Nat.le_succ k)) :=
    (le_max_right _ _).trans (hd_ge (Fin.last k))
  have hq_1 : d (Fin.last (k + 2)) ≤ d (midIdx 0 (Nat.zero_le _)) :=
    (le_max_right _ _).trans (hd_ge ⟨0, by omega⟩)
  have hd_symm' : d (midIdx k (Nat.le_succ k)) = d (midIdx 0 (Nat.zero_le _)) :=
    hd_symm.trans (congrArg d h1_mk.symm)
  obtain ⟨νB, _, hνB⟩ := exists_measure_mul_haar_eq_scaledStdGaussianMatrix hq_k1
    ((Real.sqrt (d 1 : ℝ))⁻¹)
  have hm_mulB1 : Measurable (fun x : Matrix (Fin (d 0)) (Fin (d (Fin.last (k + 2)))) ℝ ×
      Matrix (Fin (d (Fin.last (k + 2)))) (Fin (d (Fin.last (k + 2)))) ℝ ↦ x.1 * x.2ᵀ) :=
    (continuous_fst.matrix_mul continuous_snd.matrix_transpose).measurable
  have hk_eq : ((prefixOrthLaw d hd_ge k le_rfl).prod νB).map
      (fun x ↦ x.1 * x.2ᵀ) = normalizedGaussianProductLaw d := by
    have hk_pos : (0 : ℝ) < (d (midIdx k (Nat.le_succ k)) : ℝ) := by
      exact_mod_cast (hq1.trans hq_k1)
    have hs_one : Real.sqrt ((d (midIdx k (Nat.le_succ k)) : ℝ) /
        (d (midIdx k (Nat.le_succ k)) : ℝ)) = 1 := by rw [div_self hk_pos.ne', Real.sqrt_one]
    have hk_law : prefixOrthLaw d hd_ge k le_rfl =
        ((prefixProdLaw d k le_rfl).prod
          ((haarOrthonormalRowsMeasure hq_k1).map Matrix.transpose)).map
          (fun x ↦ x.1 * x.2) := by rw [prefixOrthLaw]; simp only [hs_one, one_smul]
    have _ := instIsProbabilityMeasure_prefixProdLaw d k le_rfl
    rw [hk_law, map_prod_mul_transpose_right,
      map_haar_mul_transpose_nuB_congr rfl hq_k1 hq_k1 _ νB hνB,
      prefixProdLaw_eq_normalizedPrefixProdLaw d k le_rfl]
    change ((normalizedPrefixProdLaw (fun j : Fin (k + 2) ↦ d j.castSucc)).prod
      (scaledStdGaussianMatrix (d (Fin.last (k + 1)).castSucc) (d (Fin.last (k + 1)).succ)
        ((Real.sqrt (d 1 : ℝ))⁻¹))).map (fun x ↦ x.1 * x.2) = _
    rw [map_prod_normalizedPrefixProdLaw_scaled, normalizedGaussianProductLaw_def]
    exact congrArg (fun f ↦ (stdGaussianChainMeasure (k + 2) d).map f)
      (funext fun G ↦ (normalizedGaussianProduct_def d G).symm)
  have h0_eq : ((prefixOrthLaw d hd_ge 0 (Nat.zero_le k)).prod νB).map
      (fun x ↦ x.1 * x.2ᵀ) = twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1) := by
    have h1_pos : (0 : ℝ) < (d (midIdx 0 (Nat.zero_le _)) : ℝ) := by
      exact_mod_cast (hq1.trans hq_1)
    have hs_one : Real.sqrt ((d (midIdx 0 (Nat.zero_le _)) : ℝ) /
        (d (midIdx k (Nat.le_succ k)) : ℝ)) = 1 := by
      rw [hd_symm', div_self h1_pos.ne', Real.sqrt_one]
    have h0_law : prefixOrthLaw d hd_ge 0 (Nat.zero_le k) =
        ((scaledStdGaussianMatrix (d 0) (d (midIdx 0 (Nat.zero_le _)))
            ((Real.sqrt (d (midIdx 0 (Nat.zero_le _)) : ℝ))⁻¹)).prod
          ((haarOrthonormalRowsMeasure hq_1).map Matrix.transpose)).map (fun x ↦ x.1 * x.2) := by
      rw [prefixOrthLaw, prefixProdLaw]; simp only [hs_one, one_smul]
    rw [h0_law, map_prod_mul_transpose_right,
      map_haar_mul_transpose_nuB_congr hd_symm' hq_k1 hq_1 _ νB hνB,
      h1_mk, ← twoFactorGaussianLaw_def]
  have _ := instIsProbabilityMeasure_prefixOrthLaw d hd_ge k le_rfl
  have _ := instIsProbabilityMeasure_prefixOrthLaw d hd_ge 0 (Nat.zero_le k)
  have hdrop_B : tvDistHalf (normalizedGaussianProductLaw d)
      (twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
      tvDistHalf (prefixOrthLaw d hd_ge k le_rfl) (prefixOrthLaw d hd_ge 0 (Nat.zero_le k)) := by
    rw [← hk_eq, ← h0_eq]
    exact (tvDistHalf_map_le _ _ hm_mulB1).trans
      (tvDistHalf_prod_right_le (prefixOrthLaw d hd_ge k le_rfl)
        (prefixOrthLaw d hd_ge 0 (Nat.zero_le k)) νB)
  have hchain : ∀ m : ℕ, (hm : m ≤ k) →
      tvDistHalf (prefixOrthLaw d hd_ge m hm) (prefixOrthLaw d hd_ge 0 (Nat.zero_le k)) ≤
        3 * ∑ i : Fin m, Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro hm; simp [tvDistHalf_self]
    | succ m ih =>
        intro hm
        have _ := instIsProbabilityMeasure_prefixOrthLaw d hd_ge m (Nat.le_of_succ_le hm)
        have htri := tvDistHalf_triangle (prefixOrthLaw d hd_ge (m + 1) hm)
          (prefixOrthLaw d hd_ge m (Nat.le_of_succ_le hm)) (prefixOrthLaw d hd_ge 0 (Nat.zero_le k))
        have hstep := tvDistHalf_prefixOrthLaw_step d hp1 hq1 hd_ge m hm
        have hih := ih (Nat.le_of_succ_le hm)
        rw [Fin.sum_univ_castSucc]; dsimp only [Fin.val_castSucc, Fin.val_last]; linarith
  exact hdrop_B.trans (hchain k le_rfl)

/-- Equal shifted form of `tvDistHalf_normalizedGaussianProduct_twoFactor_le`, indexing the sum
over intermediate dimensions $d_2, \dots, d_{r-1}$ (`upperbound.tex:59`) via $d_{k+1} = d_1$. -/
theorem tvDistHalf_normalizedGaussianProduct_twoFactor_le_inner {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hd_symm : d ⟨k + 1, by omega⟩ = d 1) :
    tvDistHalf (normalizedGaussianProductLaw d)
        (twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
      3 * ∑ i : Fin k, Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 2, by omega⟩) := by
  refine (tvDistHalf_normalizedGaussianProduct_twoFactor_le d hp1 hq1 hd_ge hd_symm).trans_eq ?_
  congr 1; rcases k with _ | k'
  · simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, zero_add]
    rw [add_comm, show (⟨1, by omega⟩ : Fin (k' + 4)) = 1 from Fin.ext (by simp),
      show (⟨k' + 2, by omega⟩ : Fin (k' + 4)) = ⟨k' + 1 + 1, by omega⟩ from rfl, hd_symm]

/-- Full $i = 1, \dots, r$ headline form of `tvDistHalf_normalizedGaussianProduct_twoFactor_le`
matching `upperbound.tex:40`. -/
theorem tvDistHalf_normalizedGaussianProduct_twoFactor_le_sum_all {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hd_symm : d ⟨k + 1, by omega⟩ = d 1) :
    tvDistHalf (normalizedGaussianProductLaw d)
        (twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
      3 * ∑ i : Fin (k + 2),
        Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩) := by
  refine (tvDistHalf_normalizedGaussianProduct_twoFactor_le d hp1 hq1 hd_ge hd_symm).trans ?_
  gcongr; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have h1 := Real.sqrt_nonneg ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨k + 1, by omega⟩)
  have h2 := Real.sqrt_nonneg ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨k + 1 + 1, by omega⟩)
  linarith

end ProductUpperBoundTheorem

/-! ### 4. Two-Factor Comparison, Corollary `cor:upperbound`, and Non-Vacuity Witness -/

section UpperBoundCorollary

/-- **Four-step $r = 2$ upper bound (`main.tex:187-192`, `upperbound.tex:63`)**: for $1 \le p, q$
and $\max(p, q) \le d_1$,
$$d_{TV}(W_1 W_2, A_1) \le 3 \sqrt{\frac{pq}{d_1}}.$$ -/
theorem tvDistHalf_twoFactorGaussianLaw_single_le {p q d1 : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hd : max p q ≤ d1) :
    tvDistHalf (twoFactorGaussianLaw p q d1) (singleNormalizedGaussianLaw p q d1) ≤
      3 * Real.sqrt ((p * q : ℝ) / d1) := by
  have hp : p ≤ d1 := (le_max_left p q).trans hd
  have hq : q ≤ d1 := (le_max_right p q).trans hd
  let s : ℝ := (Real.sqrt (d1 : ℝ))⁻¹
  obtain ⟨νB, _, hνB⟩ := exists_measure_mul_haar_eq_scaledStdGaussianMatrix hp s
  have hstep1 : twoFactorGaussianLaw p q d1 =
      (νB.prod (scaledStdGaussianMatrix p q s)).map
        (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin q) ℝ ↦ x.1 * x.2) := by
    rw [twoFactorGaussianLaw_def, ← hνB, map_prod_mul_assoc, map_haar_mul_scaledStdGaussian hp s]
  have hstep34 :
      (νB.prod (haarSubmatrixMeasure hp hq)).map
        (fun x : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin q) ℝ ↦ x.1 * x.2) =
      singleNormalizedGaussianLaw p q d1 := by
    have hZ_eq : haarSubmatrixMeasure hp hq =
        ((haarOrthonormalRowsMeasure hp).prod
          ((haarOrthonormalRowsMeasure hq).map Matrix.transpose)).map (fun x ↦ x.1 * x.2) := by
      rw [← map_mul_transpose_haar_eq_haarSubmatrix hp hq,
        prod_map_right (haarOrthonormalRowsMeasure hp) (haarOrthonormalRowsMeasure hq)
          (measurable_matTr q d1),
        Measure.map_map (measurable_matMul p d1 q) (measurable_id.prodMap (measurable_matTr q d1))]
      rfl
    rw [hZ_eq, ← map_prod_mul_assoc, hνB, map_scaledStdGaussian_mul_transpose_haar hq s,
      singleNormalizedGaussianLaw_def]
  rw [hstep1, ← hstep34]
  exact (tvDistHalf_map_le _ _ (measurable_matMul p p q)).trans
    ((tvDistHalf_prod_left_le νB (scaledStdGaussianMatrix p q s)
      (haarSubmatrixMeasure hp hq)).trans
      (tvDistHalf_scaledGaussian_haarSubmatrix_le hp1 hq1 hp hq))

/-- **Main Theorem part (a) / Corollary `cor:upperbound` (`upperbound.tex:64-69`,
`main.tex:143-146`)**: for $r = k + 2 \ge 2$ normalized Gaussian matrices with $p = d_0 \ge 1$,
$q = d_r \ge 1$, $\max(p, q) \le d_i$ for $1 \le i \le r - 1$, and $d_{r-1} = d_1$,
$$d_{TV}(A_r, A_1) \le 3 \sum_{i=1}^{r-1} \sqrt{\frac{pq}{d_i}}.$$ -/
theorem tvDistHalf_normalizedGaussianProduct_single_le {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hd_symm : d ⟨k + 1, by omega⟩ = d 1) :
    tvDistHalf (normalizedGaussianProductLaw d)
        (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
      3 * ∑ i : Fin (k + 1),
        Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩) := by
  have htri := tvDistHalf_triangle (normalizedGaussianProductLaw d)
    (twoFactorGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))
    (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))
  have h1 := tvDistHalf_normalizedGaussianProduct_twoFactor_le_inner d hp1 hq1 hd_ge hd_symm
  have hidx0 : (⟨(0 : Fin (k + 1)).1 + 1, by omega⟩ : Fin (k + 3)) = 1 := Fin.ext (by simp)
  have h2 := tvDistHalf_twoFactorGaussianLaw_single_le hp1 hq1 (hidx0 ▸ hd_ge 0)
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_add, Fin.val_succ]
  rw [show (⟨1, by omega⟩ : Fin (k + 3)) = 1 from Fin.ext (by simp)]; linarith

/-- Intended-domain non-vacuity check for `tvDistHalf_normalizedGaussianProduct_single_le`:
for $r = 3$ ($k = 1$), $p = q = 2$, and $d = (2, 256, 256, 2)$, all standing hypotheses hold
and the upper bound gives $d_{TV}(A_3, A_1) \le \frac{3}{4} < 1$. -/
theorem exists_upperbound_nonvacuous_witness :
    ∃ (k : ℕ) (d : Fin (k + 3) → ℕ),
      1 ≤ k ∧ 2 ≤ d 0 ∧ 2 ≤ d (Fin.last (k + 2)) ∧
        (∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) ∧
        d ⟨k + 1, by omega⟩ = d 1 ∧
        tvDistHalf (normalizedGaussianProductLaw d)
          (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) < 1 := by
  refine ⟨1, ![2, 256, 256, 2], le_rfl, le_rfl, le_rfl, ?_, rfl, ?_⟩
  · intro i; fin_cases i <;> decide
  · have hd_ge : ∀ i : Fin 2, max (![2, 256, 256, 2] 0) (![2, 256, 256, 2] (Fin.last 3)) ≤
        ![2, 256, 256, 2] ⟨i.1 + 1, by omega⟩ := by intro i; fin_cases i <;> decide
    have hbd := tvDistHalf_normalizedGaussianProduct_single_le (k := 1) ![2, 256, 256, 2]
      (by decide) (by decide) hd_ge rfl
    have hcalc : (3 : ℝ) * ∑ i : Fin 2, Real.sqrt
        ((![2, 256, 256, 2] 0 * ![2, 256, 256, 2] (Fin.last 3) : ℝ) /
          ![2, 256, 256, 2] ⟨i.1 + 1, by omega⟩) = 3 / 4 := by
      have h64 : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Fin.sum_univ_two]; norm_num [h64]
    exact lt_of_le_of_lt (hbd.trans_eq hcalc) (by norm_num)

end UpperBoundCorollary

end Papers.arxiv_2108_09887

end
