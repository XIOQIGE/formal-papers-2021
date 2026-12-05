module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusef Maleki, "Stereographic Geometry of
   Coherence and Which-path Information", arXiv:2106.06884 (v1),
   https://arxiv.org/abs/2106.06884, DOI: https://doi.org/10.1364/OL.44.005513. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06884.StereographicHopf
public import PaperLib.Analysis.Fourier.QuaternionFourier

/-!
# Product States and Complementarity-Sensitivity Subspaces on $\tilde{\mathbb{H}}$

Formalizes product states, $\tilde{\mathbb{C}} \leftrightarrow \mathbb{C}P^1$ with $S^3$ fiber
independence, and complementarity subspaces of $\tilde{\mathbb{H}}$ ($V=0$, $D=0$, $V=1$, $D=1$,
$C=1$) under standard Lean axioms; exports `norm_of_sq_eq_one`, `norm_fin2_sq`,
`smul_inv_norm_eq`, and `real_smul_inv_mul_self`.
-/

public section

namespace Papers.arxiv_2106_06884

open QuantumInformation
open scoped Quaternion InnerProductSpace Kronecker Matrix OnePoint TensorProduct

/-! ### Shared Algebraic and Stereographic Lemmas -/

/-- Sum of two real squares vanishes iff both vanish. -/
theorem sq_add_sq_eq_zero_iff (a b : ℝ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
/-- Vanishing of `quaternify ψ 0` is equivalent to `q1NormSq ψ = 0`. -/
theorem q1_sq_eq_zero_iff {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} :
    quaternify ψ 0 = 0 ↔ q1NormSq ψ = 0 :=
  by rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_quaternify_zero]
/-- Vanishing of `quaternify ψ 1` is equivalent to `q2NormSq ψ = 0`. -/
theorem q2_sq_eq_zero_iff {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} :
    quaternify ψ 1 = 0 ↔ q2NormSq ψ = 0 :=
  by rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_quaternify_one]
/-- On $S^7$, `q1NormSq ψ + q2NormSq ψ = 1`. -/
theorem q1_add_q2_eq_one {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    q1NormSq ψ + q2NormSq ψ = 1 :=
  by rw [q1NormSq_add_q2NormSq, mem_sphere_zero_iff_norm.mp hψ, one_pow]
/-- On $S^7$, `visibility ψ ^ 2 + predictability ψ ^ 2 + concurrence ψ ^ 2 = 1`. -/
theorem duality_sum_eq_one {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    visibility ψ ^ 2 + predictability ψ ^ 2 + concurrence ψ ^ 2 = 1 :=
  by rw [duality_entanglement_identity_of_norm, mem_sphere_zero_iff_norm.mp hψ, one_pow]
/-- Nonnegativity of `visibility ψ`. -/
theorem visibility_nonneg (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : 0 ≤ visibility ψ :=
  by rw [visibility_apply]; positivity
/-- Nonnegativity of `concurrence ψ`. -/
theorem concurrence_nonneg (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : 0 ≤ concurrence ψ :=
  by rw [concurrence_apply]; exact norm_nonneg _
/-- Zero visibility forces `pi1 ψ = 0`. -/
theorem pi1_eq_zero_of_V_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hV : visibility ψ = 0) :
    pi1 ψ = 0 :=
  by rw [visibility_apply, mul_eq_zero] at hV; exact norm_eq_zero.mp (hV.resolve_left (by norm_num))
/-- Vanishing of either `q1NormSq ψ` or `q2NormSq ψ` forces `pi1 ψ = 0 ∧ pi2 ψ = 0`. -/
theorem pi1_pi2_zero_of_qNormSq_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (h : q1NormSq ψ = 0 ∨ q2NormSq ψ = 0) : pi1 ψ = 0 ∧ pi2 ψ = 0 :=
  by simpa [sq_add_sq_eq_zero_iff, norm_eq_zero] using
    (norm_sq_pi1_add_norm_sq_pi2 ψ).trans (mul_eq_zero.mpr h)
/-- Stereographic projection evaluates to `∞` iff `quaternify ψ 1 = 0`. -/
theorem stereoProj_eq_infty_iff (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    stereoProj ψ = ∞ ↔ quaternify ψ 1 = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦
    OnePoint.coe_ne_infty _ ((stereoProj_of_ne_zero hne).symm.trans h), stereoProj_of_eq_zero⟩
/-- Componentwise expansion of `r • (ofComplex z + ofComplex w * Quaternion.quatJ)`. -/
theorem smul_pi1_pi2_eq (r : ℝ) (z w : ℂ) :
    r • (Quaternion.ofComplex z + Quaternion.ofComplex w * Quaternion.quatJ) =
      ⟨r * z.re, r * z.im, r * w.re, r * w.im⟩ := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.re_quatJ, Quaternion.imI_quatJ,
    Quaternion.imJ_quatJ, Quaternion.imK_quatJ]
/-- Any vector with `‖x‖ ^ 2 = 1` has `‖x‖ = 1`. -/
theorem norm_of_sq_eq_one {X : Type*} [NormedAddCommGroup X] {x : X} (hsq : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]
/-- Squared Euclidean norm on `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_fin2_sq (u : EuclideanSpace ℂ (Fin 2)) :
    ‖u‖ ^ 2 = ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
/-- Normalizing a nonzero vector `u : EuclideanSpace ℂ (Fin 2)` yields a point on $S^3$. -/
theorem smul_inv_norm_eq {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ ≠ 0) :
    ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hu]
/-- Rescaling `((‖u‖⁻¹ : ℝ) : ℂ) • u` by `(‖u‖ : ℂ)` recovers `u`. -/
theorem real_smul_inv_mul_self {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ ≠ 0) :
    (‖u‖ : ℂ) • (((‖u‖⁻¹ : ℝ) : ℂ) • u) = u :=
  by rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hu, Complex.ofReal_one, one_smul]

private lemma stereoProj_eq_pi1_pi2_quatJ {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hq2 : quaternify ψ 1 ≠ 0) :
    stereoProj ψ = (((q2NormSq ψ)⁻¹ • (Quaternion.ofComplex (pi1 ψ) +
      Quaternion.ofComplex (pi2 ψ) * Quaternion.quatJ) : ℍ) : OnePoint ℍ) :=
  stereoProj_eq_pi1_pi2 hq2
private lemma quaternify_one_ne_zero_of_coe {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} {q : ℍ}
    (h : stereoProj ψ = (q : OnePoint ℍ)) : quaternify ψ 1 ≠ 0 :=
  fun h0 ↦ OnePoint.coe_ne_infty q ((stereoProj_of_eq_zero h0).symm.trans h).symm
private lemma stereoProj_coe_inv_q2 {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} {q : ℍ}
    (hq : stereoProj ψ = (q : OnePoint ℍ)) : (q2NormSq ψ)⁻¹ ≠ 0 ∧
      q = ⟨(q2NormSq ψ)⁻¹ * (pi1 ψ).re, (q2NormSq ψ)⁻¹ * (pi1 ψ).im,
        (q2NormSq ψ)⁻¹ * (pi2 ψ).re, (q2NormSq ψ)⁻¹ * (pi2 ψ).im⟩ := by
  have hq2 := quaternify_one_ne_zero_of_coe hq
  rw [stereoProj_eq_pi1_pi2_quatJ hq2, smul_pi1_pi2_eq, OnePoint.coe_eq_coe] at hq
  exact ⟨inv_ne_zero (norm_sq_quaternify_one ψ ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hq2)),
    hq.symm⟩
private lemma pi_zero_of_stereoProj_comp {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} {q : ℍ}
    (hq : stereoProj ψ = (q : OnePoint ℍ)) :
    (q.re = 0 ∧ q.imI = 0 → pi1 ψ = 0) ∧ (q.imJ = 0 ∧ q.imK = 0 → pi2 ψ = 0) := by
  obtain ⟨_, rfl⟩ := stereoProj_coe_inv_q2 hq
  exact ⟨fun ⟨h0, h1⟩ ↦ Complex.ext (by simp_all) (by simp_all),
    fun ⟨h2, h3⟩ ↦ Complex.ext (by simp_all) (by simp_all)⟩

/-! ### Section 1: Product States, $\tilde{\mathbb{C}} \leftrightarrow \mathbb{C}P^1$, and $S^3$ -/

/-- Tensor-product vector $u \otimes v \in \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def tensorVec (u v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ u.ofLp p.1 * v.ofLp p.2
/-- Definitional expansion of `tensorVec`. -/
theorem tensorVec_def : tensorVec = fun u v ↦
    WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ u.ofLp p.1 * v.ofLp p.2 := by rfl
/-- Coordinatewise evaluation of `tensorVec`. -/
@[simp] theorem tensorVec_apply (u v : EuclideanSpace ℂ (Fin 2)) (p : Fin 2 × Fin 2) :
    (tensorVec u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 := by rfl
/-- Multiplicativity of the Euclidean norm on `tensorVec u v`. -/
theorem norm_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) : ‖tensorVec u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, norm_fin2_sq, norm_fin2_sq, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [tensorVec_apply, mul_pow]; ring
/-- The tensor product of two unit vectors in $\mathbb{C}^2$ lies on $S^7$. -/
theorem mem_sphere_tensorVec {u v : EuclideanSpace ℂ (Fin 2)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    tensorVec u v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 :=
  by rw [mem_sphere_zero_iff_norm, norm_tensorVec, mem_sphere_zero_iff_norm.mp hu,
    mem_sphere_zero_iff_norm.mp hv, mul_one]
/-- Evaluation of `q1NormSq` on `tensorVec u v`. -/
theorem q1NormSq_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) :
    q1NormSq (tensorVec u v) = ‖u.ofLp 0‖ ^ 2 * ‖v‖ ^ 2 :=
  by rw [q1NormSq_apply, norm_fin2_sq]; simp [mul_pow]; ring
/-- Evaluation of `q2NormSq` on `tensorVec u v`. -/
theorem q2NormSq_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) :
    q2NormSq (tensorVec u v) = ‖u.ofLp 1‖ ^ 2 * ‖v‖ ^ 2 :=
  by rw [q2NormSq_apply, norm_fin2_sq]; simp [mul_pow]; ring
/-- Evaluation of `pi1` on `tensorVec u v`. -/
theorem pi1_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) :
    pi1 (tensorVec u v) = star (u.ofLp 1) * u.ofLp 0 * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hv : ((‖v‖ ^ 2 : ℝ) : ℂ) = star (v.ofLp 0) * v.ofLp 0 + star (v.ofLp 1) * v.ofLp 1 := by
    rw [norm_fin2_sq]; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [pi1_apply, hv]; simp only [tensorVec_apply, star_mul]; ring
/-- On `tensorVec u v`, the entanglement invariant `pi2` vanishes. -/
theorem pi2_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) : pi2 (tensorVec u v) = 0 :=
  by simp only [pi2_apply, tensorVec_apply]; ring
/-- The pure-state density matrix of `tensorVec u v` factors as a Kronecker product. -/
theorem pureStateDensity_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) :
    Matrix.pureStateDensity (tensorVec u v) =
      Matrix.pureStateDensity u ⊗ₖ Matrix.pureStateDensity v := by
  rw [Matrix.pureStateDensity_def, Matrix.pureStateDensity_def, Matrix.pureStateDensity_def,
    show (tensorVec u v).ofLp = fun p : Fin 2 × Fin 2 ↦ u.ofLp p.1 * v.ofLp p.2 from
      funext (tensorVec_apply u v), Matrix.pureVecDensity_prod]
/-- Identification of `tensorVec u v` with `TensorProduct.piLpTensorEquiv` on $u \otimes v$. -/
theorem tensorVec_eq_piLpTensorEquiv (u v : EuclideanSpace ℂ (Fin 2)) :
    tensorVec u v = WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦
      (TensorProduct.piLpTensorEquiv ℂ (Fin 2) (EuclideanSpace ℂ (Fin 2))
        (u ⊗ₜ[ℂ] v)) p.1 p.2) := by
  rw [TensorProduct.piLpTensorEquiv_tmul]
  ext p
  rfl
/-- Predicate asserting that `ψ` is a separable (product) two-qubit vector `tensorVec u v`. -/
def isProductState (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : Prop := ∃ u v, ψ = tensorVec u v
/-- Definitional expansion of `isProductState`. -/
theorem isProductState_def : isProductState = fun ψ ↦ ∃ u v, ψ = tensorVec u v := by rfl
/-- Characterization of `isProductState`. -/
@[simp] theorem isProductState_iff (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    isProductState ψ ↔ ∃ u v : EuclideanSpace ℂ (Fin 2), ψ = tensorVec u v := by rfl
/-- Every `tensorVec u v` is a product state. -/
theorem isProductState_tensorVec (u v : EuclideanSpace ℂ (Fin 2)) :
    isProductState (tensorVec u v) :=
  ⟨u, v, rfl⟩
/-- A two-qubit state `ψ` is a product state if and only if `pi2 ψ = 0`. -/
theorem isProductState_iff_pi2_eq_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    isProductState ψ ↔ pi2 ψ = 0 := by
  classical
  refine ⟨fun ⟨u, v, h⟩ ↦ h ▸ pi2_tensorVec u v, fun hpi2 ↦ ?_⟩
  have hdet : ψ.ofLp (0, 1) * ψ.ofLp (1, 0) = ψ.ofLp (0, 0) * ψ.ofLp (1, 1) := by
    simpa [pi2_apply, sub_eq_zero] using hpi2
  by_cases h00 : ψ.ofLp (0, 0) = 0
  · by_cases h01 : ψ.ofLp (0, 1) = 0
    · exact ⟨!₂[0, 1], !₂[ψ.ofLp (1, 0), ψ.ofLp (1, 1)],
        by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h00, h01]⟩
    · have h10 : ψ.ofLp (1, 0) = 0 :=
        (mul_eq_zero.mp (by rw [hdet, h00, zero_mul])).resolve_left h01
      exact ⟨!₂[1, ψ.ofLp (1, 1) / ψ.ofLp (0, 1)], !₂[ψ.ofLp (0, 0), ψ.ofLp (0, 1)],
        by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h00, h10, div_mul_cancel₀ _ h01]⟩
  · refine ⟨!₂[1, ψ.ofLp (1, 0) / ψ.ofLp (0, 0)], !₂[ψ.ofLp (0, 0), ψ.ofLp (0, 1)], ?_⟩
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [div_mul_cancel₀ _ h00]
    field_simp [h00]; linear_combination -hdet
/-- A two-qubit state `ψ` is a product state if and only if `concurrence ψ = 0`. -/
theorem isProductState_iff_concurrence_eq_zero (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    isProductState ψ ↔ concurrence ψ = 0 :=
  by rw [isProductState_iff_pi2_eq_zero, concurrence_eq]; simp [norm_eq_zero]
/-- Every unit product state factors as `tensorVec u.1 v.1` for unit vectors `u, v ∈ S³`. -/
theorem exists_unit_tensorVec_of_isProductState {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) (hprod : isProductState ψ) :
    ∃ u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ψ = tensorVec u.1 v.1 := by
  obtain ⟨u₀, v₀, rfl⟩ := hprod
  have hnorm1 : ‖u₀‖ * ‖v₀‖ = 1 := by simpa [norm_tensorVec] using mem_sphere_zero_iff_norm.mp hψ
  have hu0 : ‖u₀‖ ≠ 0 := left_ne_zero_of_mul_eq_one hnorm1
  refine ⟨⟨((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀, smul_inv_norm_eq hu0⟩, ⟨((‖u₀‖ : ℝ) : ℂ) • v₀,
    mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hnorm1])⟩, ?_⟩
  ext p; simp only [tensorVec_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (u₀.ofLp p.1), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hu0, Complex.ofReal_one, one_mul]
/-- Canonical embedding of $\tilde{\mathbb{C}}$ into $\tilde{\mathbb{H}}$. -/
def coeComplexOnePoint : OnePoint ℂ → OnePoint ℍ := OnePoint.map Quaternion.ofComplex
/-- Definitional expansion of `coeComplexOnePoint`. -/
theorem coeComplexOnePoint_def : coeComplexOnePoint = OnePoint.map Quaternion.ofComplex := by rfl
/-- Evaluation of `coeComplexOnePoint` at `∞`. -/
@[simp] theorem coeComplexOnePoint_infty : coeComplexOnePoint ∞ = ∞ := by rfl
/-- Evaluation of `coeComplexOnePoint` at a finite complex number `z : ℂ`. -/
@[simp] theorem coeComplexOnePoint_coe (z : ℂ) :
    coeComplexOnePoint (z : OnePoint ℂ) = ((Quaternion.ofComplex z : ℍ) : OnePoint ℍ) := by rfl
private lemma norm_ofComplex (z : ℂ) : ‖Quaternion.ofComplex z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
      Complex.normSq_apply]; simp [Quaternion.coe_ofComplex]; ring
private lemma isometry_ofComplex : Isometry Quaternion.ofComplex :=
  isometry_iff_dist_eq.mpr fun z w ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_ofComplex]
/-- Injectivity of `coeComplexOnePoint : OnePoint ℂ → OnePoint ℍ`. -/
theorem injective_coeComplexOnePoint : Function.Injective coeComplexOnePoint := by
  intro x y h; induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · simp at h
  · simp at h
  · rw [coeComplexOnePoint_coe, coeComplexOnePoint_coe, OnePoint.coe_eq_coe] at h
    exact congrArg _ (isometry_ofComplex.injective h)
/-- Continuity of `coeComplexOnePoint : OnePoint ℂ → OnePoint ℍ`. -/
theorem continuous_coeComplexOnePoint : Continuous coeComplexOnePoint := by
  rw [coeComplexOnePoint_def]; refine OnePoint.continuous_map isometry_ofComplex.continuous ?_
  rw [Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact]
  rintro s ⟨_, hs⟩; obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℍ)
  refine ⟨Metric.closedBall (0 : ℂ) R, ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩,
    fun z hz hzs ↦ hz ?_⟩
  have hmem := hR hzs; rwa [Metric.mem_closedBall, dist_zero_right, norm_ofComplex,
    ← dist_zero_right] at hmem
/-- A two-qubit state `ψ` is a product state iff `stereoProj ψ ∈ Set.range coeComplexOnePoint`. -/
theorem isProductState_iff_stereoProj_mem_complex (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    isProductState ψ ↔ stereoProj ψ ∈ Set.range coeComplexOnePoint := by
  rw [isProductState_iff_pi2_eq_zero]; refine ⟨fun hpi2 ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · by_cases hq2 : quaternify ψ 1 = 0
    · exact ⟨∞, by rw [coeComplexOnePoint_infty, stereoProj_of_eq_zero hq2]⟩
    · exact ⟨(((q2NormSq ψ)⁻¹ • pi1 ψ : ℂ) : OnePoint ℂ), by
        rw [coeComplexOnePoint_coe, stereoProj_eq_pi1_pi2_quatJ hq2, hpi2, map_zero, zero_mul,
          add_zero, map_smul]⟩
  · by_cases hq2 : quaternify ψ 1 = 0
    · exact (pi1_pi2_zero_of_qNormSq_zero (Or.inr (q2_sq_eq_zero_iff.mp hq2))).2
    · induction w using OnePoint.rec with
      | infty => exact absurd ((stereoProj_eq_infty_iff ψ).mp (by simpa using hw.symm)) hq2
      | coe z => rw [coeComplexOnePoint_coe] at hw
                 exact (pi_zero_of_stereoProj_comp hw.symm).2 (by simp [Quaternion.coe_ofComplex])
/-- `ℂ`-linear isometric coordinate swap `![v₀, v₁] ↦ ![v₁, v₀]` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def swapComplexPair :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := !₂[v.ofLp 1, v.ofLp 0]; invFun v := !₂[v.ofLp 1, v.ofLp 0]
  map_add' _ _ := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_smul' _ _ := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  left_inv _ := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  right_inv _ := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_fin2_sq, norm_fin2_sq]; dsimp; ring
/-- Definitional expansion of `swapComplexPair`. -/
theorem swapComplexPair_def (v : EuclideanSpace ℂ (Fin 2)) :
    swapComplexPair v = !₂[v.ofLp 1, v.ofLp 0] := by rfl
/-- Zeroth coordinate of `swapComplexPair v`. -/
@[simp] theorem swapComplexPair_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    swapComplexPair v 0 = v.ofLp 1 := by rfl
/-- First coordinate of `swapComplexPair v`. -/
@[simp] theorem swapComplexPair_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    swapComplexPair v 1 = v.ofLp 0 := by rfl
/-- `swapComplexPair` is self-inverse. -/
@[simp] theorem swapComplexPair_symm : swapComplexPair.symm = swapComplexPair := by rfl
/-- Stereographic projection of `u ⊗ v` depends only on the $\mathbb{C}P^1$ class of `u`. -/
theorem stereoProj_tensorVec (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    stereoProj (tensorVec u.1 v.1) = coeComplexOnePoint
      (TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
        (TauCeti.ComplexProjectiveSpace.mk 1 (swapComplexPair.unitSphereIsometryEquiv u))) := by
  have hvnorm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hswap0 : (swapComplexPair.unitSphereIsometryEquiv u).1 0 = u.1.ofLp 1 :=
    congrArg (· 0) (swapComplexPair.coe_unitSphereIsometryEquiv_apply u)
  have hswap1 : (swapComplexPair.unitSphereIsometryEquiv u).1 1 = u.1.ofLp 0 :=
    congrArg (· 1) (swapComplexPair.coe_unitSphereIsometryEquiv_apply u)
  by_cases hu1 : u.1.ofLp 1 = 0
  · rw [stereoProj_of_eq_zero (by rw [quaternify_apply_one]; simp [tensorVec_apply, hu1]),
      TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_mk_of_eq_zero (by rw [hswap0, hu1]),
      coeComplexOnePoint_infty]
  · have hq2n : q2NormSq (tensorVec u.1 v.1) = ‖u.1.ofLp 1‖ ^ 2 :=
      by rw [q2NormSq_tensorVec, hvnorm, one_pow, mul_one]
    have hq2 : quaternify (tensorVec u.1 v.1) 1 ≠ 0 := fun h0 ↦
      hu1 (norm_eq_zero.mp (sq_eq_zero_iff.mp (hq2n.symm.trans (q2_sq_eq_zero_iff.mp h0))))
    have hratio : ((q2NormSq (tensorVec u.1 v.1))⁻¹ • pi1 (tensorVec u.1 v.1) : ℂ) =
        u.1.ofLp 0 / u.1.ofLp 1 := by
      rw [hq2n, pi1_tensorVec, hvnorm, one_pow, Complex.ofReal_one, mul_one, Complex.real_smul,
        Complex.ofReal_inv, show ((‖u.1.ofLp 1‖ ^ 2 : ℝ) : ℂ) = u.1.ofLp 1 * star (u.1.ofLp 1) by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
      field_simp [hu1, star_ne_zero.mpr hu1]
    rw [stereoProj_eq_pi1_pi2_quatJ hq2, pi2_tensorVec, map_zero, zero_mul, add_zero,
      ← map_smul Quaternion.ofComplex, hratio,
      TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_mk_of_ne_zero (by rw [hswap0]; exact hu1),
      hswap0, hswap1, coeComplexOnePoint_coe]
/-- Explicit $S^3$ fiber independence for `u, v₁, v₂ ∈ S³`. -/
theorem stereoProj_tensorVec_eq (u v₁ v₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    stereoProj (tensorVec u.1 v₁.1) = stereoProj (tensorVec u.1 v₂.1) :=
  by rw [stereoProj_tensorVec u v₁, stereoProj_tensorVec u v₂]
/-- Image of unit product states under `stereoProj` is `Set.range coeComplexOnePoint`. -/
theorem surjective_stereoProj_product :
    Set.range (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ stereoProj (tensorVec p.1.1 p.2.1)) =
      Set.range coeComplexOnePoint := by
  ext Q; refine ⟨fun ⟨⟨u, v⟩, h⟩ ↦ h ▸ (isProductState_iff_stereoProj_mem_complex _).mp
    (isProductState_tensorVec u.1 v.1), fun ⟨w, hw⟩ ↦ ?_⟩; subst hw
  let v₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨!₂[1, 0], mem_sphere_zero_iff_norm.mpr (norm_of_sq_eq_one (by rw [norm_fin2_sq]; simp))⟩
  induction w using OnePoint.rec with
  | infty => exact ⟨(v₀, v₀), by
      change stereoProj (tensorVec v₀.1 v₀.1) = coeComplexOnePoint ∞
      rw [stereoProj_of_eq_zero (by rw [quaternify_apply_one]; simp [v₀]),
        coeComplexOnePoint_infty]⟩
  | coe z =>
    let d : ℝ := ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖
    have hd : d ≠ 0 := (norm_pos_iff.mpr fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h).ne'
    let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
      ⟨((d⁻¹ : ℝ) : ℂ) • !₂[z, 1], smul_inv_norm_eq hd⟩
    refine ⟨(u, v₀), ?_⟩
    change stereoProj (tensorVec u.1 v₀.1) = coeComplexOnePoint (z : OnePoint ℂ)
    rw [stereoProj_tensorVec, TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_mk_of_ne_zero (by
      rw [swapComplexPair.coe_unitSphereIsometryEquiv_apply, swapComplexPair_apply_zero]
      simp [u, hd])]
    simp [u, coeComplexOnePoint_coe, mul_comm _ (z : ℂ), mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd)]
/-- Homeomorphism $\mathbb{C}P^1 \simeq_t \tilde{\mathbb{C}}$ identifying the photon
projective line with the product-state stereographic image. -/
noncomputable def productPhotonHomeomorph : TauCeti.ComplexProjectiveSpace 1 ≃ₜ OnePoint ℂ where
  toFun := TauCeti.ComplexProjectiveSpace.lift 1
    (fun u ↦ TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
      (TauCeti.ComplexProjectiveSpace.mk 1 (swapComplexPair.unitSphereIsometryEquiv u)))
    fun c u ↦ by
      rw [show swapComplexPair.unitSphereIsometryEquiv (c • u) =
        c • swapComplexPair.unitSphereIsometryEquiv u from by ext i; simp,
        TauCeti.ComplexProjectiveSpace.mk_smul]
  invFun z := TauCeti.ComplexProjectiveSpace.lift 1
    (fun u ↦ TauCeti.ComplexProjectiveSpace.mk 1 (swapComplexPair.unitSphereIsometryEquiv u))
    (fun c u ↦ by
      rw [show swapComplexPair.unitSphereIsometryEquiv (c • u) =
        c • swapComplexPair.unitSphereIsometryEquiv u from by ext i; simp,
        TauCeti.ComplexProjectiveSpace.mk_smul])
    (TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.symm z)
  left_inv x := by
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | _ u =>
      simp only [TauCeti.ComplexProjectiveSpace.lift_mk, Homeomorph.symm_apply_apply]
      congr 1; ext i
      simp only [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      fin_cases i <;> rfl
  right_inv z := by
    obtain ⟨x, rfl⟩ := TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.surjective z
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | _ u =>
      simp only [Homeomorph.symm_apply_apply, TauCeti.ComplexProjectiveSpace.lift_mk]
      congr 2; ext i
      simp only [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | _ u =>
      apply TauCeti.ComplexProjectiveSpace.continuousAt_lift
      exact (TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.continuous.comp
        ((TauCeti.ComplexProjectiveSpace.continuous_mk (n := 1)).comp
          swapComplexPair.unitSphereIsometryEquiv.continuous)).continuousAt
  continuous_invFun := by
    refine Continuous.comp ?_ TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.symm.continuous
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | _ u =>
      apply TauCeti.ComplexProjectiveSpace.continuousAt_lift
      exact ((TauCeti.ComplexProjectiveSpace.continuous_mk (n := 1)).comp
        swapComplexPair.unitSphereIsometryEquiv.continuous).continuousAt
/-- Definitional expansion of `productPhotonHomeomorph`. -/
theorem productPhotonHomeomorph_def :
    (productPhotonHomeomorph : TauCeti.ComplexProjectiveSpace 1 → OnePoint ℂ) =
      TauCeti.ComplexProjectiveSpace.lift 1
        (fun u ↦ TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
          (TauCeti.ComplexProjectiveSpace.mk 1 (swapComplexPair.unitSphereIsometryEquiv u)))
        fun c u ↦ by
          rw [show swapComplexPair.unitSphereIsometryEquiv (c • u) =
            c • swapComplexPair.unitSphereIsometryEquiv u from by ext i; simp,
            TauCeti.ComplexProjectiveSpace.mk_smul] := by rfl
/-- Evaluation of `productPhotonHomeomorph` on `TauCeti.ComplexProjectiveSpace.mk 1 u`. -/
@[simp] theorem productPhotonHomeomorph_mk
    (u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    productPhotonHomeomorph (TauCeti.ComplexProjectiveSpace.mk 1 u) =
      TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
        (TauCeti.ComplexProjectiveSpace.mk 1 (swapComplexPair.unitSphereIsometryEquiv u)) :=
  TauCeti.ComplexProjectiveSpace.lift_mk 1 _ _ u
/-- Stereographic projection of `u ⊗ v` factors through `productPhotonHomeomorph`. -/
theorem stereoProj_tensorVec_eq_productPhotonHomeomorph
    (u v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    stereoProj (tensorVec u.1 v.1) = coeComplexOnePoint
      (productPhotonHomeomorph (TauCeti.ComplexProjectiveSpace.mk 1 u)) := by
  rw [productPhotonHomeomorph_mk, stereoProj_tensorVec]
/-- Two unit product states have the same stereographic projection iff their first factors differ
by a unit-modulus phase. -/
theorem stereoProj_tensorVec_eq_iff
    (u₁ v₁ u₂ v₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    stereoProj (tensorVec u₁.1 v₁.1) = stereoProj (tensorVec u₂.1 v₂.1) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ u₂.1 = c • u₁.1 := by
  rw [stereoProj_tensorVec_eq_productPhotonHomeomorph u₁ v₁,
    stereoProj_tensorVec_eq_productPhotonHomeomorph u₂ v₂,
    injective_coeComplexOnePoint.eq_iff, productPhotonHomeomorph.injective.eq_iff,
    eq_comm, TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, mem_sphere_zero_iff_norm.mp c.2, congrArg Subtype.val hc.symm⟩,
    fun ⟨c, hc, hu⟩ ↦ ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, Subtype.ext hu.symm⟩⟩
/-- Image of `coeComplexOnePoint` under `invStereoProj` is the 2-sphere
`{y ∈ S⁴ | y₃ = 0 ∧ y₄ = 0}`. -/
theorem invStereoProj_range_coeComplexOnePoint :
    invStereoProj '' Set.range coeComplexOnePoint =
      {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 | y.1 3 = 0 ∧ y.1 4 = 0} := by
  rw [coeComplexOnePoint_def, invStereoProj_range_map_ofComplex]
/-- On $S^7$, `ψ` is a product state iff the last two $S^4$ coordinates of `stereoSphere4 ⟨ψ, hψ⟩`
vanish. -/
theorem isProductState_iff_stereoSphere4_eq_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    isProductState ψ ↔ (stereoSphere4 ⟨ψ, hψ⟩ : EuclideanSpace ℝ (Fin 5)) 3 = 0 ∧
      (stereoSphere4 ⟨ψ, hψ⟩ : EuclideanSpace ℝ (Fin 5)) 4 = 0 := by
  have hinj : Function.Injective invStereoProj := by
    rw [invStereoProj_def]; exact invStereoHomeomorph.injective
  rw [isProductState_iff_stereoProj_mem_complex, ← hinj.mem_set_image,
    ← stereoSphere4_apply ⟨ψ, hψ⟩, invStereoProj_range_coeComplexOnePoint]
  rfl

/-! ### Section 2: Complementarity-Sensitivity Subspaces on $\tilde{\mathbb{H}}$ -/

/-- Surjectivity of $\mathcal{P} : S^7 \to \tilde{\mathbb{H}}$. -/
theorem surjective_stereoProjSphere : Function.Surjective stereoProjSphere := fun Q ↦ by
  obtain ⟨ψ, hψ⟩ := surjective_stereoSphere4 (invStereoProj Q)
  exact ⟨ψ, invStereoHomeomorph.injective (by simpa [stereoSphere4_apply] using hψ)⟩
private lemma exists_unit_stereoProj_of (P : EuclideanSpace ℂ (Fin 2 × Fin 2) → Prop) {q : ℍ}
    (hP : ∀ {ψ}, ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 →
      stereoProj ψ = (q : OnePoint ℍ) → P ψ) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      P ψ ∧ stereoProj ψ = (q : OnePoint ℍ) := by
  obtain ⟨ψ, hψ⟩ := surjective_stereoProjSphere (q : OnePoint ℍ)
  rw [stereoProjSphere_apply] at hψ; exact ⟨ψ.1, ψ.2, hP ψ.2 hψ, hψ⟩
/-- Explicit formula $Q = \frac{1}{2|q_2|^2}(x_3\hat{e}_2 + x_4\hat{e}_3)$ for
$V = 0$ and $q_2 \neq 0$. -/
theorem stereoProj_of_visibility_eq_zero_ne_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hV : visibility ψ = 0) (hq2 : quaternify ψ 1 ≠ 0) :
    stereoProj ψ = (((2 * q2NormSq ψ)⁻¹ •
      (⟨0, 0, stereoCoord ψ 3, stereoCoord ψ 4⟩ : ℍ) : ℍ) : OnePoint ℍ) := by
  rw [stereoProj_eq_pi1_pi2_quatJ hq2, smul_pi1_pi2_eq, pi1_eq_zero_of_V_zero hV]
  congr 1; ext <;> simp [mul_inv_rev] <;> ring
/-- Explicit basis expansion $Q = \frac{1}{2|q_2|^2}(x_3\mathbf{j} + x_4\mathbf{k})$ for
$V = 0$ and $q_2 \neq 0$. -/
theorem stereoProj_of_visibility_eq_zero_ne_zero_basis {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hV : visibility ψ = 0) (hq2 : quaternify ψ 1 ≠ 0) :
    stereoProj ψ = (((2 * q2NormSq ψ)⁻¹ •
      (stereoCoord ψ 3 • Quaternion.quatJ + stereoCoord ψ 4 • Quaternion.quatK) : ℍ) :
        OnePoint ℍ) := by
  rw [stereoProj_of_visibility_eq_zero_ne_zero hV hq2]
  congr 2; ext <;> simp [Quaternion.quatJ_def, Quaternion.quatK_def]
/-- Zero visibility ($V = 0$) characterizes
$\{\infty\} \cup \{q : q_{\mathrm{re}} = q_{\mathbf{i}} = 0\}$. -/
theorem visibility_eq_zero_iff_stereoProj (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    visibility ψ = 0 ↔ stereoProj ψ = ∞ ∨
      ∃ q : ℍ, stereoProj ψ = (q : OnePoint ℍ) ∧ q.re = 0 ∧ q.imI = 0 := by
  refine ⟨fun hV ↦ ?_, fun h ↦ h.elim (fun hinf ↦ ?_) (fun ⟨q, hq, hre, himI⟩ ↦ ?_)⟩
  · by_cases hq2 : quaternify ψ 1 = 0
    · exact Or.inl (stereoProj_of_eq_zero hq2)
    · exact Or.inr ⟨(2 * q2NormSq ψ)⁻¹ • (⟨0, 0, stereoCoord ψ 3, stereoCoord ψ 4⟩ : ℍ),
        stereoProj_of_visibility_eq_zero_ne_zero hV hq2, by simp, by simp⟩
  · have hq2 := q2_sq_eq_zero_iff.mp ((stereoProj_eq_infty_iff ψ).mp hinf)
    rw [visibility_apply, (pi1_pi2_zero_of_qNormSq_zero (Or.inr hq2)).1, norm_zero, mul_zero]
  · rw [visibility_apply, (pi_zero_of_stereoProj_comp hq).1 ⟨hre, himI⟩, norm_zero, mul_zero]
/-- Converse realizability on $S^7$ for the zero-visibility subspace. -/
theorem exists_state_visibility_eq_zero_stereoProj {q : ℍ} (hre : q.re = 0) (himI : q.imI = 0) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      visibility ψ = 0 ∧ stereoProj ψ = (q : OnePoint ℍ) :=
  exists_unit_stereoProj_of _ fun _ h ↦ (visibility_eq_zero_iff_stereoProj _).mpr
    (Or.inr ⟨q, h, hre, himI⟩)
/-- Zero predictability ($D = 0$) on $S^7$ characterizes $S^3 \subseteq \tilde{\mathbb{H}}$. -/
theorem predictability_eq_zero_iff_stereoProj {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    predictability ψ = 0 ↔
      stereoProj ψ ∈ ((fun q : ℍ ↦ (q : OnePoint ℍ)) '' Metric.sphere (0 : ℍ) 1) := by
  have hsum := q1_add_q2_eq_one hψ; by_cases hq2 : quaternify ψ 1 = 0
  · have hD : predictability ψ = 1 := by
      rw [predictability_apply, q2_sq_eq_zero_iff.mp hq2,
        show q1NormSq ψ = 1 by have := q2_sq_eq_zero_iff.mp hq2; linarith]; norm_num
    rw [hD, stereoProj_of_eq_zero hq2]
    exact ⟨fun h ↦ by norm_num at h, fun ⟨q, _, hq⟩ ↦ absurd hq (OnePoint.coe_ne_infty q)⟩
  · have hq2_pos : 0 < q2NormSq ψ := norm_sq_quaternify_one ψ ▸ sq_pos_of_pos (norm_pos_iff.mpr hq2)
    rw [stereoProj_of_ne_zero hq2]; set q : ℍ := quaternify ψ 0 * (quaternify ψ 1)⁻¹
    have hnorm_sq : ‖q‖ ^ 2 = q1NormSq ψ / q2NormSq ψ := by
      rw [norm_mul, norm_inv, mul_pow, inv_pow, norm_sq_quaternify_zero, norm_sq_quaternify_one,
        div_eq_mul_inv]
    refine ⟨fun hD ↦ ⟨q, mem_sphere_zero_iff_norm.mpr (norm_of_sq_eq_one (by
      rw [predictability_apply, abs_eq_zero, sub_eq_zero] at hD
      rw [hnorm_sq, hD, div_self hq2_pos.ne'])), rfl⟩, fun ⟨q', hq', hqq'⟩ ↦ ?_⟩
    rw [OnePoint.coe_eq_coe] at hqq'
    have heq : q1NormSq ψ = q2NormSq ψ := (div_eq_one_iff_eq hq2_pos.ne').mp <|
      hnorm_sq.symm.trans (by rw [← hqq', mem_sphere_zero_iff_norm.mp hq', one_pow])
    rw [predictability_apply, heq, sub_self, abs_zero]
/-- Converse realizability on $S^7$ for the zero-predictability sphere $S^3$. -/
theorem exists_state_predictability_eq_zero_stereoProj {q : ℍ} (hq : q ∈ Metric.sphere (0 : ℍ) 1) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      predictability ψ = 0 ∧ stereoProj ψ = (q : OnePoint ℍ) :=
  exists_unit_stereoProj_of _ fun hψ h ↦ (predictability_eq_zero_iff_stereoProj hψ).mpr
    ⟨q, hq, h.symm⟩
private lemma exists_unit_quat_of_duality_subspace {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1)
    (hD : predictability ψ = 0) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ stereoProj ψ = (q : OnePoint ℍ) ∧
      (pi1 ψ = 0 → q.re = 0 ∧ q.imI = 0) ∧ (pi2 ψ = 0 → q.imJ = 0 ∧ q.imK = 0) := by
  obtain ⟨q, hq_sph, hq_eq⟩ := (predictability_eq_zero_iff_stereoProj hψ).mp hD
  have hq_val := (stereoProj_coe_inv_q2 hq_eq.symm).2
  exact ⟨q, mem_sphere_zero_iff_norm.mp hq_sph, hq_eq.symm,
    fun h1 ↦ by simp [hq_val, h1, -pi1_apply, -q2NormSq_apply],
    fun h2 ↦ by simp [hq_val, h2, -pi2_apply, -q2NormSq_apply]⟩
/-- Unit visibility ($V = 1$) on $S^7$ characterizes the unit circle in
$\mathrm{span}\{1, \mathbf{i}\}$. -/
theorem visibility_eq_one_iff_stereoProj {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    visibility ψ = 1 ↔ stereoProj ψ ∈ ((fun q : ℍ ↦ (q : OnePoint ℍ)) ''
      {q : ℍ | ‖q‖ = 1 ∧ q.imJ = 0 ∧ q.imK = 0}) := by
  have hsum := duality_sum_eq_one hψ; refine ⟨fun hV ↦ ?_, ?_⟩
  · rw [hV, one_pow] at hsum
    obtain ⟨q, hq_norm, hq_eq, _, hq2⟩ := exists_unit_quat_of_duality_subspace hψ
      (by nlinarith [sq_nonneg (predictability ψ), sq_nonneg (concurrence ψ)])
    have hC : concurrence ψ = 0 := by nlinarith [sq_nonneg (predictability ψ), concurrence_nonneg ψ]
    exact ⟨q, ⟨hq_norm, hq2 ((isProductState_iff_pi2_eq_zero ψ).mp
      ((isProductState_iff_concurrence_eq_zero ψ).mpr hC))⟩, hq_eq.symm⟩
  · rintro ⟨q, ⟨hq_norm, himJ, himK⟩, hq_eq⟩
    have hD := (predictability_eq_zero_iff_stereoProj hψ).mpr
      ⟨q, mem_sphere_zero_iff_norm.mpr hq_norm, hq_eq⟩
    have hC : concurrence ψ = 0 :=
      by rw [concurrence_eq, (pi_zero_of_stereoProj_comp hq_eq.symm).2 ⟨himJ, himK⟩]; simp
    nlinarith [visibility_nonneg ψ]
/-- Converse realizability on $S^7$ for the unit-visibility circle. -/
theorem exists_state_visibility_eq_one_stereoProj {q : ℍ} (hq : ‖q‖ = 1)
    (himJ : q.imJ = 0) (himK : q.imK = 0) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      visibility ψ = 1 ∧ stereoProj ψ = (q : OnePoint ℍ) :=
  exists_unit_stereoProj_of _ fun hψ h ↦
    (visibility_eq_one_iff_stereoProj hψ).mpr ⟨q, ⟨hq, himJ, himK⟩, h.symm⟩
/-- On $S^7$, `stereoProj ψ = (0 : ℍ)` implies `q1NormSq ψ = 0`. -/
theorem q1_eq_zero_of_stereoProj_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (h0 : stereoProj ψ = ((0 : ℍ) : OnePoint ℍ)) : q1NormSq ψ = 0 := by
  have hq2 := quaternify_one_ne_zero_of_coe h0
  rw [stereoProj_of_ne_zero hq2, OnePoint.coe_eq_coe] at h0
  have hmul := congrArg (· * quaternify ψ 1) h0
  rw [mul_assoc, inv_mul_cancel₀ hq2, mul_one, zero_mul] at hmul; exact q1_sq_eq_zero_iff.mp hmul
/-- On $S^7$, `q1NormSq ψ = 0` implies `stereoProj ψ = (0 : ℍ)`. -/
theorem stereoProj_zero_of_q1_eq_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1)
    (hq1 : q1NormSq ψ = 0) : stereoProj ψ = ((0 : ℍ) : OnePoint ℍ) := by
  have hsum := q1_add_q2_eq_one hψ
  have hq2 : quaternify ψ 1 ≠ 0 := fun h0 ↦ by have := q2_sq_eq_zero_iff.mp h0; linarith
  rw [stereoProj_of_ne_zero hq2, q1_sq_eq_zero_iff.mpr hq1, zero_mul]
/-- Unit predictability ($D = 1$) on $S^7$ characterizes `{0, ∞} ⊆ OnePoint ℍ`. -/
theorem predictability_eq_one_iff_stereoProj {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    predictability ψ = 1 ↔
      stereoProj ψ ∈ ({((0 : ℍ) : OnePoint ℍ), ∞} : Set (OnePoint ℍ)) := by
  have hsum := q1_add_q2_eq_one hψ
  have hD_iff : predictability ψ = 1 ↔ q1NormSq ψ = 0 ∨ q2NormSq ψ = 0 := by
    rw [predictability_apply]; refine ⟨fun h ↦ mul_eq_zero.mp (by
      have hsq : (q1NormSq ψ - q2NormSq ψ) ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
      nlinarith [sq_nonneg (q1NormSq ψ + q2NormSq ψ)]), ?_⟩
    rintro (h0 | h0) <;> [rw [h0, show q2NormSq ψ = 1 by linarith];
      rw [h0, show q1NormSq ψ = 1 by linarith]] <;> norm_num
  rw [hD_iff]; exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (stereoProj_zero_of_q1_eq_zero hψ h1))
    (fun h2 ↦ Or.inr (stereoProj_of_eq_zero (q2_sq_eq_zero_iff.mpr h2))),
    fun h ↦ h.elim (fun h0 ↦ Or.inl (q1_eq_zero_of_stereoProj_zero h0))
      (fun hinf ↦ Or.inr (q2_sq_eq_zero_iff.mp ((stereoProj_eq_infty_iff ψ).mp hinf)))⟩
/-- Converse realizability on $S^7$ for unit predictability ($D = 1$) at `0 ∈ OnePoint ℍ`. -/
theorem exists_state_predictability_eq_one_zero :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      predictability ψ = 1 ∧ stereoProj ψ = ((0 : ℍ) : OnePoint ℍ) :=
  exists_unit_stereoProj_of _ fun hψ h ↦
    (predictability_eq_one_iff_stereoProj hψ).mpr (Or.inl h)
/-- Converse realizability on $S^7$ for unit predictability ($D = 1$) at `∞ ∈ OnePoint ℍ`. -/
theorem exists_state_predictability_eq_one_infty :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      predictability ψ = 1 ∧ stereoProj ψ = ∞ := by
  obtain ⟨ψ, hψ⟩ := surjective_stereoProjSphere ∞
  rw [stereoProjSphere_apply] at hψ
  exact ⟨ψ.1, ψ.2, (predictability_eq_one_iff_stereoProj ψ.2).mpr (Or.inr hψ), hψ⟩
/-- Maximally entangled states ($C = 1$) on $S^7$ characterize the unit circle in
$\mathrm{span}\{\mathbf{j}, \mathbf{k}\}$. -/
theorem concurrence_eq_one_iff_stereoProj {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    concurrence ψ = 1 ↔ stereoProj ψ ∈ ((fun q : ℍ ↦ (q : OnePoint ℍ)) ''
      {q : ℍ | ‖q‖ = 1 ∧ q.re = 0 ∧ q.imI = 0}) := by
  have hsum := duality_sum_eq_one hψ; refine ⟨fun hC ↦ ?_, ?_⟩
  · rw [hC, one_pow] at hsum
    obtain ⟨q, hq_norm, hq_eq, hq1, _⟩ := exists_unit_quat_of_duality_subspace hψ
      (by nlinarith [sq_nonneg (visibility ψ), sq_nonneg (predictability ψ)])
    have hV : visibility ψ = 0 := by nlinarith [sq_nonneg (predictability ψ), visibility_nonneg ψ]
    exact ⟨q, ⟨hq_norm, hq1 (pi1_eq_zero_of_V_zero hV)⟩, hq_eq.symm⟩
  · rintro ⟨q, ⟨hq_norm, hre, himI⟩, hq_eq⟩
    have hD := (predictability_eq_zero_iff_stereoProj hψ).mpr
      ⟨q, mem_sphere_zero_iff_norm.mpr hq_norm, hq_eq⟩
    have hV := (visibility_eq_zero_iff_stereoProj ψ).mpr (Or.inr ⟨q, hq_eq.symm, hre, himI⟩)
    nlinarith [concurrence_nonneg ψ]
/-- No product state maps to a nonzero quaternion in $\mathrm{span}\{\mathbf{j}, \mathbf{k}\}$. -/
theorem not_isProductState_of_stereoProj_pureJK_ne_zero
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} {q : ℍ}
    (hq : stereoProj ψ = (q : OnePoint ℍ)) (hne : q ≠ 0) (hre : q.re = 0) (himI : q.imI = 0) :
    ¬ isProductState ψ := by
  intro hprod; rw [isProductState_iff_stereoProj_mem_complex] at hprod
  rcases hprod with ⟨w, hw⟩
  induction w using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty q (hq.symm.trans (hw.symm.trans coeComplexOnePoint_infty))
  | coe z =>
    rw [coeComplexOnePoint_coe, hq, OnePoint.coe_eq_coe] at hw
    have hz : z = 0 := Complex.ext
      (by simpa [Quaternion.coe_ofComplex, hre] using congrArg QuaternionAlgebra.re hw)
      (by simpa [Quaternion.coe_ofComplex, himI] using congrArg QuaternionAlgebra.imI hw)
    exact hne (by rw [← hw, hz, map_zero])
/-- No product state maps into the maximally entangled unit circle in
$\mathrm{span}\{\mathbf{j}, \mathbf{k}\}$. -/
theorem not_isProductState_of_stereoProj_mem_maxEntangled
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (h : stereoProj ψ ∈ ((fun q : ℍ ↦ (q : OnePoint ℍ)) ''
      {q : ℍ | ‖q‖ = 1 ∧ q.re = 0 ∧ q.imI = 0})) : ¬ isProductState ψ := by
  intro hprod; rw [isProductState_iff_stereoProj_mem_complex] at hprod
  rcases h with ⟨q, ⟨hq_norm, hre, himI⟩, hq_eq⟩; rcases hprod with ⟨w, hw⟩
  induction w using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty q (hq_eq.trans (hw.symm.trans coeComplexOnePoint_infty))
  | coe z =>
    rw [coeComplexOnePoint_coe, ← hq_eq, OnePoint.coe_eq_coe] at hw
    have hz : z = 0 := Complex.ext
      (by simpa [Quaternion.coe_ofComplex, hre] using congrArg QuaternionAlgebra.re hw)
      (by simpa [Quaternion.coe_ofComplex, himI] using congrArg QuaternionAlgebra.imI hw)
    rw [← hw, hz, map_zero, norm_zero] at hq_norm; norm_num at hq_norm
/-- Converse realizability on $S^7$ for the unit-concurrence circle. -/
theorem exists_state_concurrence_eq_one_stereoProj {q : ℍ} (hq : ‖q‖ = 1)
    (hre : q.re = 0) (himI : q.imI = 0) :
    ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
      concurrence ψ = 1 ∧ stereoProj ψ = (q : OnePoint ℍ) :=
  exists_unit_stereoProj_of _ fun hψ h ↦
    (concurrence_eq_one_iff_stereoProj hψ).mpr ⟨q, ⟨hq, hre, himI⟩, h.symm⟩

end Papers.arxiv_2106_06884
