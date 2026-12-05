module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.KernelSpectrum
public import Papers.arxiv_2102_10424.ProbConcentration

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.Distributions.GaussianSign
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Explicit Counterexamples to Source Discrepancies in ICML 2022 / `arXiv:2102.10424`

Concrete finite-graph witnesses satisfying all standing assumptions of `arXiv:2102.10424`
(`AggMatrixNonzeroMinEig`, `BalancedDegree`, `DataBounded`, `TransformedNonParallel`) and formal
counterexamples refuting five literal claims in
`example_paper.tex`.

## Main declarations
- **Reusable `K_3` witness**: `k3Graph`, `k3X`, `minEigenvalue_aggMatrix_k3Graph`,
  `aggSquaredL11_k3Graph`, `k3_standing_assumptions_hold`.
- **Erratum 1 (`example_paper.tex:1206`)**: `integral_hSub_eq_hInf`,
  `hInfWritten_ne_integral_hSub`.
- **Erratum 2 (`example_paper.tex:1212`)**:
  `minEigenvalue_gistKInf_lt_minEigenvalue_hInf_mul_minEigenvalue_aggMatrix`.
- **Erratum 3 (`example_paper.tex:1180-1186`)**: `dataBounded_not_implies_transformedNonParallel`.
- **Erratum 4 (`example_paper.tex:1538, 1248`)**: `gistGrad_norm_gt_sqrt_n_div_d1`.
- **Erratum 5 (Lemma 5, `example_paper.tex:1316-1323, 1601`)**: `lemma5CrossTerm`, `lemma5Iota`,
  `lemma5_crossTerm_integral_ne_zero`, `not_error_term_bound_literal`.

## Source correspondence & errata
Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Appendix C.2 (`1158-1186`): `k3_standing_assumptions_hold`,
  `dataBounded_not_implies_transformedNonParallel` (Erratum 3: `DataBounded` ⇏
  `TransformedNonParallel`).
- Appendix C.4 & C.6 (`1206, 1212, 1248, 1538`): `hInfWritten_ne_integral_hSub` (Erratum 1:
  spurious `1 / d_1` in `\mathbf{H}^\infty`),
  `minEigenvalue_gistKInf_lt_minEigenvalue_hInf_mul_minEigenvalue_aggMatrix` (Erratum 2: missing
  square on `\lambda_{\min}(\bar{\mathbf{A}})`), `gistGrad_norm_gt_sqrt_n_div_d1` (Erratum 4:
  dropped `\|\bar{\mathbf{A}}\| \le 2`).
- Appendix C.5 & C.6 (Lemma 5, `1313-1323, 1589-1636`): `lemma5CrossTerm`,
  `lemma5Iota`, `lemma5_crossTerm_integral_ne_zero`, `not_error_term_bound_literal` (Erratum 5:
  `\tau_1, \tau_2` depend on `\mathbf{a}`, refuting `\mathbb{E}_{\mathbf{a}}[\Delta] = 0` and
  Lemma 5; line 1320 has an `n` vs `m` typo).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal

/-! ### 1. Concrete Non-Degenerate Intended-Domain Witness (`K_3`) -/

section K3Witness

/-- Complete graph `K_3` on `Fin 3`, serving as a non-degenerate intended-domain witness. -/
abbrev k3Graph : SimpleGraph (Fin 3) := ⊤

/-- Definitional expansion of `k3Graph`. -/
theorem k3Graph_def : k3Graph = ⊤ := by rfl

/-- Orthonormal-direction node features `X_i = (1 / 4) e_i` on `Fin 3`. -/
def k3X : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ (1 / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ)

/-- Definitional expansion of `k3X`. -/
theorem k3X_def : k3X = fun i ↦ (1 / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Pointwise evaluation of `k3X`. -/
@[simp] theorem k3X_apply (i : Fin 3) :
    k3X i = (1 / 4 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by rfl

private lemma degree_k3Graph (u : Fin 3) : k3Graph.degree u = 2 := by fin_cases u <;> decide

private lemma aggMatrix_k3Graph_apply (u v : Fin 3) :
    aggMatrix k3Graph u v = if u = v then 1 else 1 / 2 := by
  rw [aggMatrix_apply, degree_k3Graph u, degree_k3Graph v]
  by_cases huv : u = v; · subst huv; simp
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simpa [huv, show k3Graph.Adj u v by simp [huv]] using hsq

private lemma row_sum_aggMatrix_k3Graph (i) : ∑ j : Fin 3, aggMatrix k3Graph i j = 2 := by
  simp only [Fin.sum_univ_three, aggMatrix_k3Graph_apply]; fin_cases i <;> norm_num

private lemma col_sum_aggMatrix_k3Graph (j) : ∑ i : Fin 3, aggMatrix k3Graph i j = 2 := by
  simp only [Fin.sum_univ_three, aggMatrix_k3Graph_apply]; fin_cases j <;> norm_num

private lemma k3Graph_dotProduct_aggMatrix (v : Fin 3 → ℝ) :
    v ⬝ᵥ (aggMatrix k3Graph *ᵥ v) = (1 / 2 : ℝ) * (v ⬝ᵥ v) + (1 / 2 : ℝ) * (∑ i, v i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, aggMatrix_k3Graph_apply]
  norm_num; ring

private lemma minEigenvalue_ge_of_dotProduct_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ x : V → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : c ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ V := hA.eigenvectorBasis i; have hle := hc u.ofLp
  have hu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← show inner ℝ u u = u.ofLp ⬝ᵥ u.ofLp by rw [EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm], real_inner_self_eq_norm_sq,
      hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rwa [show A *ᵥ u.ofLp = hA.minEigenvalue • u.ofLp from hi ▸ hA.mulVec_eigenvectorBasis i,
    dotProduct_smul, hu, smul_eq_mul, mul_one, mul_one] at hle

/-- Exact minimum eigenvalue of `aggMatrix k3Graph`: `λ_min(\bar{A}) = 1 / 2`. -/
theorem minEigenvalue_aggMatrix_k3Graph :
    (isHermitian_aggMatrix k3Graph).minEigenvalue = 1 / 2 := by
  refine le_antisymm ?_ (minEigenvalue_ge_of_dotProduct_le (isHermitian_aggMatrix k3Graph) fun x ↦
    by rw [k3Graph_dotProduct_aggMatrix]; linarith [sq_nonneg (∑ i : Fin 3, x i)])
  let w : Fin 3 → ℝ := ![1, -1, 0]
  have hw_dot : w ⬝ᵥ w = 2 := by simp only [w, dotProduct, Fin.sum_univ_three]; norm_num
  have hle := (isHermitian_aggMatrix k3Graph).minEigenvalue_mul_dotProduct_le w
  rw [k3Graph_dotProduct_aggMatrix, hw_dot,
    show ∑ i : Fin 3, w i = 0 by simp [w, Fin.sum_univ_three]] at hle; linarith

/-- Exact Frobenius-type squared entry sum `aggSquaredL11 k3Graph = 12`. -/
theorem aggSquaredL11_k3Graph : aggSquaredL11 k3Graph = 12 := by
  rw [aggSquaredL11_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, aggMatrix_k3Graph_apply]; norm_num

private lemma transformedFeature_k3X_apply (i k : Fin 3) :
    transformedFeature k3Graph k3X i k = if i = k then 1 / 4 else 1 / 8 := by
  rw [transformedFeature_apply, Fin.sum_univ_three]; simp only [PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, k3X_apply, PiLp.single_apply, aggMatrix_k3Graph_apply]
  fin_cases i <;> fin_cases k <;> norm_num

private lemma norm_sq_transformedFeature_k3X (i : Fin 3) :
    ‖transformedFeature k3Graph k3X i‖ ^ 2 = 3 / 32 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [transformedFeature_k3X_apply]; fin_cases i <;> norm_num

private lemma inner_transformedFeature_k3X_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪transformedFeature k3Graph k3X i, transformedFeature k3Graph k3X j⟫_ℝ = 5 / 64 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, transformedFeature_k3X_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

private lemma nonParallel_of_linearIndependent {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [Module ℝ E] {v : V → E} (hv : LinearIndependent ℝ v)
    (a b : V) (hab : a ≠ b) : NonParallel (v a) (v b) := by
  classical
  have := Fintype.ofFinite V
  have hne {x y : V} (hxy : x ≠ y) (c : ℝ) (heq : v x = c • v y) : False := by
    let g : V → ℝ := fun w ↦ if w = x then 1 else if w = y then -c else 0
    have hgx := (Fintype.linearIndependent_iff.mp hv) g (by
      rw [Finset.sum_eq_add x y hxy (fun w _ ⟨hx, hy⟩ ↦ by simp [g, hx, hy])
        (fun h ↦ absurd (Finset.mem_univ x) h) (fun h ↦ absurd (Finset.mem_univ y) h)]
      simp only [g, ↓reduceIte, hxy.symm, one_smul, neg_smul, heq, add_neg_cancel]) x
    simp [g] at hgx
  rw [nonParallel_iff]; exact fun c ↦ ⟨hne hab c, hne hab.symm c⟩

/-- Joint non-vacuity of all standing assumptions (`AggMatrixNonzeroMinEig`, `BalancedDegree`,
`DataBounded`, `TransformedNonParallel`, plus nonzero and unit-bounded transformed features) on
the `K_3` witness `(k3Graph, k3X)` with `ε = 1 / 2`, `p = 2`, `C = 1`, `y = 0`. -/
theorem k3_standing_assumptions_hold :
    AggMatrixNonzeroMinEig k3Graph ∧ (isHermitian_aggMatrix k3Graph).minEigenvalue = 1 / 2 ∧
      BalancedDegree k3Graph (1 / 2) 2 ∧
      DataBounded k3X (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) 1 ∧
      TransformedNonParallel k3Graph k3X ∧
      (∀ i : Fin 3, transformedFeature k3Graph k3X i ≠ 0) ∧
      (∀ i : Fin 3, ‖transformedFeature k3Graph k3X i‖ ≤ 1) := by
  have hagg : AggMatrixNonzeroMinEig k3Graph := by
    rw [aggMatrixNonzeroMinEig_iff, minEigenvalue_aggMatrix_k3Graph]; norm_num
  have hbal : BalancedDegree k3Graph (1 / 2) 2 := by
    rw [balancedDegree_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, fun v ↦ by rw [degree_k3Graph v]; norm_num⟩
  have hlin : LinearIndependent ℝ k3X := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hc
    simp only [Fin.sum_univ_three, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      k3X_apply, PiLp.single_apply, Fin.isValue] at h
    fin_cases i <;> norm_num at h ⊢ <;> linarith
  have hdata : DataBounded k3X (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) 1 := by
    rw [dataBounded_iff]; refine ⟨by norm_num, fun v ↦ le_of_pow_le_pow_left₀ two_ne_zero
      (by norm_num) (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
                        fin_cases v <;> simp [k3X_apply] <;> norm_num),
      fun v ↦ by simp, nonParallel_of_linearIndependent hlin⟩
  obtain ⟨hnp, hne⟩ := transformedNonParallel_of_linearIndependent k3Graph hagg hlin
  exact ⟨hagg, minEigenvalue_aggMatrix_k3Graph, hbal, hdata, hnp, hne,
    transformedFeature_norm_le_one k3Graph k3X 0 hbal hdata⟩

end K3Witness

/-! ### 2. Erratum 1 (`example_paper.tex:1206`): Spurious `1 / d_1` in `\mathbf{H}^\infty` -/

section Erratum1

private lemma integrable_hSub_term {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin m) (u v : V) (r : Fin d₁) :
    Integrable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ maskEntry (ω.2.2 t) j r *
        (if 0 ≤ ⟪transformedFeature G X u, ω.1 r⟫_ℝ ∧
            0 ≤ ⟪transformedFeature G X v, ω.1 r⟫_ℝ then (1 : ℝ) else 0))
      (gistMeasure d d₁ m T) := by
  have : NeZero m := ⟨hm.ne'⟩
  refine Integrable.of_bound (Measurable.mul
    (by simp_rw [maskEntry_def]; exact Measurable.ite ((measurableSet_singleton j).preimage
        ((measurable_pi_apply r).comp ((measurable_pi_apply t).comp
          (measurable_snd.comp measurable_snd)))) measurable_const measurable_const)
    (Measurable.ite ((measurableSet_le measurable_const ((innerSL ℝ _).continuous.measurable.comp
          ((measurable_pi_apply r).comp measurable_fst))).inter
        (measurableSet_le measurable_const ((innerSL ℝ _).continuous.measurable.comp
          ((measurable_pi_apply r).comp measurable_fst))))
      measurable_const measurable_const)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (by rw [maskEntry_def]; split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Exact unbiasedness of the repaired infinite-width NTK matrix `hInf`: for every `0 < d_1` and
`0 < m`, `E[hSub G X (ω.2.2 t) j ω.1 u v] = hInf G m X u v`. -/
theorem integral_hSub_eq_hInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin m) (u v : V) :
    ∫ ω, hSub G X (ω.2.2 t) j ω.1 u v ∂gistMeasure d d₁ m T = hInf G m X u v := by
  simp_rw [hSub_apply, mul_assoc, integral_const_mul]
  rw [integral_finsetSum _ fun r _ ↦ integrable_hSub_term G hm X t j u v r]
  simp_rw [integral_hSub_entry_eq_hInf G hm X t j _ u v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hInf_apply]; field_simp [Nat.cast_ne_zero.mpr hd₁.ne']

/-- **Erratum 1 (`example_paper.tex:1206`)**: on the `K_3` witness (`d_1 = 2`, `m = 2`, `T = 1`),
the literal definition `hInfWritten` (with its spurious `1 / d_1` factor) does not equal the
expectation of `hSub` under `gistMeasure`, whereas `hInf` equals that expectation. -/
theorem hInfWritten_ne_integral_hSub :
    hInfWritten k3Graph 2 2 k3X 0 0 ≠
        ∫ ω, hSub k3Graph k3X (ω.2.2 0) 0 ω.1 0 0 ∂gistMeasure 3 2 2 1 ∧
      hInf k3Graph 2 k3X 0 0 =
        ∫ ω, hSub k3Graph k3X (ω.2.2 0) 0 ω.1 0 0 ∂gistMeasure 3 2 2 1 := by
  have hint : ∫ ω, hSub k3Graph k3X (ω.2.2 0) 0 ω.1 0 0 ∂gistMeasure 3 2 2 1 =
      hInf k3Graph 2 k3X 0 0 :=
    integral_hSub_eq_hInf k3Graph (by norm_num) (by norm_num) _ 0 0 0 0
  have hdiag : hInf k3Graph 2 k3X 0 0 = 3 / 128 := by
    rw [hInf_diag_eq k3Graph 2 k3X (k3_standing_assumptions_hold.2.2.2.2.2.1 0),
      norm_sq_transformedFeature_k3X 0]; norm_num
  refine ⟨?_, hint.symm⟩
  rw [hint, hInfWritten_def, Matrix.smul_apply, smul_eq_mul, hdiag]; norm_num

end Erratum1

/-! ### 3. Erratum 2 (`example_paper.tex:1212`): Omitted Square in `\lambda_0` Lower Bound -/

section Erratum2

private lemma hInf_k3Graph_diag (i : Fin 3) : hInf k3Graph 2 k3X i i = 3 / 128 := by
  rw [hInf_diag_eq k3Graph 2 k3X (k3_standing_assumptions_hold.2.2.2.2.2.1 i),
    norm_sq_transformedFeature_k3X i]; norm_num

private lemma hInf_k3Graph_offdiag {i j : Fin 3} (hij : i ≠ j) :
    hInf k3Graph 2 k3X i j =
      (5 / 128 : ℝ) * (1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin (5 / 6)) := by
  have hne := k3_standing_assumptions_hold.2.2.2.2.2.1
  rw [hInf_apply, inner_transformedFeature_k3X_ne hij]
  let xi := transformedFeature k3Graph k3X i; let xj := transformedFeature k3Graph k3X j
  have hxi : xi ≠ 0 := hne i; have hxj : xj ≠ 0 := hne j
  have hae : (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      if 0 ≤ ⟪xi, θ⟫_ℝ ∧ 0 ≤ ⟪xj, θ⟫_ℝ then (1 : ℝ) else 0) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin 3))]
      fun θ ↦ (1 / 4 : ℝ) * (1 + Real.sign ⟪xi, θ⟫_ℝ + Real.sign ⟪xj, θ⟫_ℝ +
        Real.sign ⟪xi, θ⟫_ℝ * Real.sign ⟪xj, θ⟫_ℝ) := by
    filter_upwards [ae_inner_ne_zero_stdGaussian hxi, ae_inner_ne_zero_stdGaussian hxj]
      with θ hiθ hjθ
    rcases lt_or_gt_of_ne hiθ with hi | hi <;> rcases lt_or_gt_of_ne hjθ with hj | hj
    · simp [hi.not_ge, Real.sign_of_neg hi, Real.sign_of_neg hj]
    · simp [hi.not_ge, Real.sign_of_neg hi, Real.sign_of_pos hj]
    · simp [hj.not_ge, Real.sign_of_pos hi, Real.sign_of_neg hj]
    · simp [hi.le, hj.le, Real.sign_of_pos hi, Real.sign_of_pos hj]; norm_num
  have hi1 : Integrable (fun θ ↦ (1 : ℝ) + Real.sign ⟪xi, θ⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
    (integrable_const 1).add (integrable_sign_inner_stdGaussian xi)
  have hi12 : Integrable (fun θ ↦ 1 + Real.sign ⟪xi, θ⟫_ℝ + Real.sign ⟪xj, θ⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
    hi1.add (integrable_sign_inner_stdGaussian xj)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add hi12 (integrable_sign_inner_mul_sign_inner_stdGaussian xi xj),
    integral_add hi1 (integrable_sign_inner_stdGaussian xj),
    integral_add (integrable_const 1) (integrable_sign_inner_stdGaussian xi), integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_sign_inner_stdGaussian xi,
    integral_sign_inner_stdGaussian xj, integral_sign_inner_mul_sign_inner_stdGaussian hxi hxj,
    show ‖xi‖ * ‖xj‖ = 3 / 32 by rw [← Real.sqrt_sq (norm_nonneg xi),
      ← Real.sqrt_sq (norm_nonneg xj), norm_sq_transformedFeature_k3X i,
      norm_sq_transformedFeature_k3X j, Real.mul_self_sqrt (by norm_num)],
    inner_transformedFeature_k3X_ne hij]; norm_num; ring

/-- **Erratum 2 (`example_paper.tex:1212`)**: on `K_3` (`m = 2`), the literal missing-square bound
`\lambda_0 \ge \lambda_{\min}(\mathbf{H}^\infty) \lambda_{\min}(\bar{\mathbf{A}})` fails;
specifically, `(1, -1, 0)` is a joint eigenvector of `\bar{\mathbf{A}}` (eigenvalue `1 / 2`) and
`\mathbf{H}^\infty` (eigenvalue `\alpha - \beta = \lambda_{\min}(\mathbf{H}^\infty)`), yielding
`\lambda_0 \le (1 / 4)(\alpha - \beta) < (1 / 2)(\alpha - \beta)`. -/
theorem minEigenvalue_gistKInf_lt_minEigenvalue_hInf_mul_minEigenvalue_aggMatrix :
    (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue <
      (isHermitian_hInf k3Graph 2 k3X).minEigenvalue *
        (isHermitian_aggMatrix k3Graph).minEigenvalue := by
  let α : ℝ := 3 / 128
  let β : ℝ := (5 / 128 : ℝ) * (1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin (5 / 6))
  have hβ_nn : 0 ≤ β := by
    have := Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 5 / 6); have := Real.pi_pos.le
    dsimp only [β]; positivity
  have hH_quad (x : Fin 3 → ℝ) :
      x ⬝ᵥ (hInf k3Graph 2 k3X *ᵥ x) = (α - β) * (x ⬝ᵥ x) + β * (∑ i : Fin 3, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hInf_k3Graph_diag 0, hInf_k3Graph_diag 1, hInf_k3Graph_diag 2]
    repeat rw [hInf_k3Graph_offdiag (by decide)]
    ring
  have hH_min_ge : α - β ≤ (isHermitian_hInf k3Graph 2 k3X).minEigenvalue :=
    minEigenvalue_ge_of_dotProduct_le (isHermitian_hInf k3Graph 2 k3X) fun x ↦ by
      rw [hH_quad]; linarith [mul_nonneg hβ_nn (sq_nonneg (∑ i : Fin 3, x i))]
  have hH_pos := minEigenvalue_hInf_pos k3Graph (m := 2) (by norm_num) k3X
    k3_standing_assumptions_hold.2.2.2.2.1 k3_standing_assumptions_hold.2.2.2.2.2.1
  let w : Fin 3 → ℝ := ![1, -1, 0]
  have hw_dot : w ⬝ᵥ w = 2 := by simp only [w, dotProduct, Fin.sum_univ_three]; norm_num
  have hw_sum : ∑ i : Fin 3, w i = 0 := by simp [w, Fin.sum_univ_three]
  have hH_min_le : (isHermitian_hInf k3Graph 2 k3X).minEigenvalue ≤ α - β := by
    have h := (isHermitian_hInf k3Graph 2 k3X).minEigenvalue_mul_dotProduct_le w
    rw [hH_quad, hw_sum, hw_dot] at h; linarith
  have hAw : aggMatrix k3Graph *ᵥ w = (1 / 2 : ℝ) • w := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, aggMatrix_k3Graph_apply,
      Pi.smul_apply, smul_eq_mul, w]; fin_cases i <;> norm_num
  have hG_quad : w ⬝ᵥ (gistKInf k3Graph 2 k3X *ᵥ w) = (1 / 4 : ℝ) * (α - β) * (w ⬝ᵥ w) := by
    rw [gistKInf_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isHermitian_aggMatrix k3Graph).isSymm.eq, hAw, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, hH_quad, hw_sum, hw_dot]; ring
  have hG_min_le : (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue ≤
      (1 / 4 : ℝ) * (α - β) := by
    have h := (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue_mul_dotProduct_le w
    rw [hG_quad, hw_dot] at h; linarith
  rw [le_antisymm hH_min_le hH_min_ge] at hH_pos ⊢; rw [minEigenvalue_aggMatrix_k3Graph, mul_comm]
  exact lt_of_le_of_lt hG_min_le (mul_lt_mul_of_pos_right (by norm_num) hH_pos)

end Erratum2

/-! ### 4. Erratum 3 (`example_paper.tex:1180-1186`): `DataBounded` ⇏ `TransformedNonParallel` -/

section Erratum3

/-- **Erratum 3 (`example_paper.tex:1180-1186`)**: on `K_3` (`d = 2`), raw features `X 0 = (1/12,
0)`, `X 1 = (0, 1/12)`, `X 2 = (-1/8, -1/8)` satisfy `AggMatrixNonzeroMinEig`, `BalancedDegree`,
and `DataBounded` (`ε = 1 / 2`, `p = 2`, `C = 1`, `y = 0`), yet `transformedFeature k3Graph X 1 =
(-1) • transformedFeature k3Graph X 0`, refuting the implication to `TransformedNonParallel`. -/
theorem dataBounded_not_implies_transformedNonParallel :
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 12, 0], WithLp.toLp 2 ![0, 1 / 12], WithLp.toLp 2 ![-1 / 8, -1 / 8]]
    let y : EuclideanSpace ℝ (Fin 3) := 0
    AggMatrixNonzeroMinEig k3Graph ∧ BalancedDegree k3Graph (1 / 2) 2 ∧
      DataBounded X y (1 / 2) 1 ∧ ¬TransformedNonParallel k3Graph X := by
  let X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1 / 12, 0], WithLp.toLp 2 ![0, 1 / 12], WithLp.toLp 2 ![-1 / 8, -1 / 8]]
  have hnp_raw (u v : Fin 3) (huv : u ≠ v) : NonParallel (X u) (X v) := by
    have haux (c : ℝ) {x y : Fin 3} (hxy : x ≠ y) (h : X x = c • X y) : False := by
      have h0 := congrArg (·.ofLp 0) h; have h1 := congrArg (·.ofLp 1) h
      fin_cases x <;> fin_cases y <;> dsimp only [X] at h0 h1 <;> simp at h0 h1
      all_goals first | exact absurd rfl hxy | linarith
    rw [nonParallel_iff]; exact fun c ↦ ⟨haux c huv, haux c huv.symm⟩
  refine ⟨k3_standing_assumptions_hold.1, k3_standing_assumptions_hold.2.2.1, ?_, ?_⟩
  · rw [dataBounded_iff]; refine ⟨by norm_num, fun v ↦ le_of_pow_le_pow_left₀ two_ne_zero
      (by norm_num) (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
                        fin_cases v <;> simp <;> norm_num),
      fun v ↦ by simp, hnp_raw⟩
  · intro hnp
    have hpar : transformedFeature k3Graph X 1 = (-1 : ℝ) • transformedFeature k3Graph X 0 := by
      apply WithLp.ofLp_injective 2; ext k
      simp only [transformedFeature_apply, Fin.sum_univ_three, aggMatrix_k3Graph_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; fin_cases k <;> norm_num
    exact ((nonParallel_iff _ _).mp ((transformedNonParallel_iff k3Graph X).mp hnp 1 0
      (by decide)) (-1)).1 hpar

end Erratum3

/-! ### 5. Erratum 4 (`example_paper.tex:1538, 1248`): Dropped `\|\bar{\mathbf{A}}\|` Factor -/

section Erratum4

/-- **Erratum 4 (`example_paper.tex:1538, 1248`)**: an explicit `K_3` witness (`d = 3`, `d_1 = 1`,
`m = 1`, `ε = 1 / 100`, `p = 2`, `C = 10`) satisfying all standing assumptions
(`AggMatrixNonzeroMinEig`, `BalancedDegree`, `DataBounded`, `TransformedNonParallel`) for which
`‖gistGrad ...‖ > √(n / d_1) * ‖y - subGcnPred ...‖`, refuting the dropped `\|\bar{\mathbf{A}}\|`
factor in the proof's gradient bound. -/
theorem gistGrad_norm_gt_sqrt_n_div_d1 :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let X : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![(99 / 200 : ℝ) • e0, (99 / 200 : ℝ) • ((40 / 41 : ℝ) • e0 + (9 / 41 : ℝ) • e1),
        (99 / 200 : ℝ) • ((40 / 41 : ℝ) • e0 + (9 / 41 : ℝ) • e2)]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 10, 10]
    let a : Fin 1 → ℝ := fun _ ↦ 1; let m_t : Fin 1 → Fin 1 := fun _ ↦ 0
    let θ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (1 / 10 : ℝ) • e0
    AggMatrixNonzeroMinEig k3Graph ∧ BalancedDegree k3Graph (1 / 100) 2 ∧
      DataBounded X y (1 / 100) 10 ∧ TransformedNonParallel k3Graph X ∧
      (∀ i : Fin 3, transformedFeature k3Graph X i ≠ 0) ∧
      (∀ i : Fin 3, ‖transformedFeature k3Graph X i‖ ≤ 1) ∧ (∀ r : Fin 1, |a r| = 1) ∧
      Real.sqrt ((Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ)) *
          ‖y - subGcnPred k3Graph X a m_t 0 θ‖ <
        ‖gistGrad k3Graph X y a m_t 0 θ 0‖ := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let X : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![(99 / 200 : ℝ) • e0, (99 / 200 : ℝ) • ((40 / 41 : ℝ) • e0 + (9 / 41 : ℝ) • e1),
      (99 / 200 : ℝ) • ((40 / 41 : ℝ) • e0 + (9 / 41 : ℝ) • e2)]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 10, 10]
  let a : Fin 1 → ℝ := fun _ ↦ 1; let m_t : Fin 1 → Fin 1 := fun _ ↦ 0
  let θ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (1 / 10 : ℝ) • e0
  have hagg := k3_standing_assumptions_hold.1
  have hbal : BalancedDegree k3Graph (1 / 100) 2 := by
    rw [balancedDegree_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, fun v ↦ by rw [degree_k3Graph v]; norm_num⟩
  have hlin : LinearIndependent ℝ X := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hk k := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hc
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [Fin.sum_univ_three, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      X, e0, e1, e2, PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2; norm_num at h0 h1 h2; fin_cases i <;> norm_num <;> linarith
  have hdata : DataBounded X y (1 / 100) 10 := by
    rw [dataBounded_iff]; refine ⟨by norm_num, fun v ↦ le_of_pow_le_pow_left₀ two_ne_zero
      (by norm_num) (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
                        fin_cases v <;> simp [X, e0, e1, e2] <;> norm_num),
      fun v ↦ by fin_cases v <;> simp [y], nonParallel_of_linearIndependent hlin⟩
  obtain ⟨hnp, hne⟩ := transformedNonParallel_of_linearIndependent k3Graph hagg hlin
  have hx_bd (i' : Fin 3) : 9 / 10 ≤ transformedFeature k3Graph X i' 0 ∧
      transformedFeature k3Graph X i' 0 ≤ 1 := by
    simp only [transformedFeature_apply, Fin.sum_univ_three, aggMatrix_k3Graph_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, X, e0, e1, e2, PiLp.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases i' <;> constructor <;> norm_num
  have hinner (i' : Fin 3) : ⟪transformedFeature k3Graph X i', θ 0⟫_ℝ =
      (1 / 10 : ℝ) * transformedFeature k3Graph X i' 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [θ, e0]
  have hyi (i : Fin 3) : y i = 10 := by fin_cases i <;> simp [y]
  have hpred_bd (i : Fin 3) : 0 ≤ subGcnPred k3Graph X a m_t 0 θ i ∧
      subGcnPred k3Graph X a m_t 0 θ i ≤ 1 / 5 := by
    have heq : subGcnPred k3Graph X a m_t 0 θ i = ∑ i' : Fin 3,
        aggMatrix k3Graph i i' * ((1 / 10 : ℝ) * transformedFeature k3Graph X i' 0) := by
      simp only [subGcnPred_apply, Fin.sum_univ_one, maskEntry_def, a, m_t, ite_true,
        Nat.cast_one, Real.sqrt_one, inv_one, one_mul, mul_one]
      exact Finset.sum_congr rfl fun i' _ ↦
        by rw [hinner i', Real.relu_of_nonneg (by linarith [(hx_bd i').1])]
    rw [heq]; exact ⟨Finset.sum_nonneg fun i' _ ↦ mul_nonneg (aggMatrix_nonneg k3Graph i i')
      (by linarith [(hx_bd i').1]), (Finset.sum_le_sum (g := fun i' ↦ aggMatrix k3Graph i i' *
      (1 / 10 : ℝ)) fun i' _ ↦ mul_le_mul_of_nonneg_left (by linarith [(hx_bd i').2])
      (aggMatrix_nonneg k3Graph i i')).trans_eq (by
        rw [← Finset.sum_mul, row_sum_aggMatrix_k3Graph]; norm_num)⟩
  have hrhs_le : Real.sqrt ((Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ)) *
      ‖y - subGcnPred k3Graph X a m_t 0 θ‖ ≤ 30 := by
    have hsq : ‖y - subGcnPred k3Graph X a m_t 0 θ‖ ^ 2 ≤ 300 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_le_sum (g := fun _ : Fin 3 ↦ (10 : ℝ) ^ 2) fun i _ ↦ by
        change (y i - subGcnPred k3Graph X a m_t 0 θ i) ^ 2 ≤ 10 ^ 2
        rw [hyi i]; nlinarith [(hpred_bd i).1, (hpred_bd i).2]).trans_eq
        (by simp only [Fin.sum_univ_three]; norm_num)
    rw [show (Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ) = 3 by norm_num]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← Real.sqrt_mul (by norm_num), show (3 * 300 : ℝ) = 30 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hlhs_gt : (30 : ℝ) < ‖gistGrad k3Graph X y a m_t 0 θ 0‖ := by
    have hgrad0 : -gistGrad k3Graph X y a m_t 0 θ 0 0 = ∑ i : Fin 3, ∑ i' : Fin 3,
        (10 - subGcnPred k3Graph X a m_t 0 θ i) * aggMatrix k3Graph i i' *
          transformedFeature k3Graph X i' 0 := by
      rw [gistGrad_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, maskEntry_def, a, m_t, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
        mul_one, ite_true, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 0 ≤ ⟪θ 0,
          transformedFeature k3Graph X i'⟫_ℝ by
        rw [real_inner_comm, hinner i']; linarith [(hx_bd i').1]) h, hyi i]; ring
    have hge_val : (243 / 5 : ℝ) ≤ -gistGrad k3Graph X y a m_t 0 θ 0 0 := by
      rw [hgrad0, show (243 / 5 : ℝ) = ∑ i : Fin 3, ∑ i' : Fin 3,
          9 * aggMatrix k3Graph i i' * (9 / 10 : ℝ) by
        simp only [Fin.sum_univ_three, aggMatrix_k3Graph_apply]; norm_num]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith [(hpred_bd i).2])
          (aggMatrix_nonneg k3Graph i i')) (hx_bd i').1 (by norm_num)
        (mul_nonneg (by linarith [(hpred_bd i).2]) (aggMatrix_nonneg k3Graph i i'))
    linarith [(neg_le_abs _).trans (PiLp.norm_apply_le (gistGrad k3Graph X y a m_t 0 θ 0) 0)]
  exact ⟨hagg, hbal, hdata, hnp, hne, transformedFeature_norm_le_one k3Graph X y hbal hdata,
    fun r ↦ by simp, hrhs_le.trans_lt hlhs_gt⟩

end Erratum4

/-! ### 6. Erratum 5 (Lemma 5, `example_paper.tex:1316-1323, 1601`): Cross-Term Bias and
False Error Bound -/

section Erratum5

/-- Cross-term `\Delta_{i,t}^{(j,j')}` from Lemma 5 (`example_paper.tex:1589-1599`). -/
def lemma5CrossTerm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_t : Fin d₁ → Fin m)
    (θt : Fin d₁ → EuclideanSpace ℝ (Fin d)) (j j' : Fin m) (i : V) : ℝ :=
  let θ_end := fun j₀ r ↦ gistLocalTrajectory G X y a η m_t j₀ θt ζ r
  let σ₀ := fun i' r ↦ Real.relu ⟪θt r, transformedFeature G X i'⟫_ℝ
  let σ₁ := fun j₀ i' r ↦ Real.relu ⟪θ_end j₀ r, transformedFeature G X i'⟫_ℝ
  let τ₁ := fun i' r ↦
    maskEntry m_t j r * (σ₀ i' r + σ₁ j i' r) - maskEntry m_t j' r * (σ₀ i' r + σ₁ j' i' r)
  let τ₂ := fun i' r ↦
    maskEntry m_t j r * (σ₀ i' r - σ₁ j i' r) - maskEntry m_t j' r * (σ₀ i' r - σ₁ j' i' r)
  (d₁ : ℝ)⁻¹ * ∑ i₁ : V, ∑ i₂ : V, ∑ r : Fin d₁, ∑ r' : Fin d₁,
    if r' ≠ r then aggMatrix G i i₁ * aggMatrix G i i₂ * a r * a r' * τ₁ i₁ r * τ₂ i₂ r' else 0

/-- Definitional expansion of `lemma5CrossTerm`. -/
theorem lemma5CrossTerm_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_t : Fin d₁ → Fin m)
    (θt : Fin d₁ → EuclideanSpace ℝ (Fin d)) (j j' : Fin m) (i : V) :
    lemma5CrossTerm G X y a η ζ m_t θt j j' i =
      let θ_end := fun j₀ r ↦ gistLocalTrajectory G X y a η m_t j₀ θt ζ r
      let σ₀ := fun i' r ↦ Real.relu ⟪θt r, transformedFeature G X i'⟫_ℝ
      let σ₁ := fun j₀ i' r ↦ Real.relu ⟪θ_end j₀ r, transformedFeature G X i'⟫_ℝ
      let τ₁ := fun i' r ↦
        maskEntry m_t j r * (σ₀ i' r + σ₁ j i' r) - maskEntry m_t j' r * (σ₀ i' r + σ₁ j' i' r)
      let τ₂ := fun i' r ↦
        maskEntry m_t j r * (σ₀ i' r - σ₁ j i' r) - maskEntry m_t j' r * (σ₀ i' r - σ₁ j' i' r)
      (d₁ : ℝ)⁻¹ * ∑ i₁ : V, ∑ i₂ : V, ∑ r : Fin d₁, ∑ r' : Fin d₁, if r' ≠ r then
        aggMatrix G i i₁ * aggMatrix G i i₂ * a r * a r' * τ₁ i₁ r * τ₂ i₂ r' else 0 := by rfl

/-- Subnetwork-difference drift term `\iota_t` from `example_paper.tex:1313`. -/
def lemma5Iota {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ)
    (η : ℝ) (ζ : ℕ) (m_prev : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : ℝ :=
  let θt := gistGlobalIter G X y a η ζ m_prev θ₀ t
  ((m : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ j' : Fin m, if j' < j then ∫ m_t : Fin d₁ → Fin m,
    (‖subGcnPred G X a m_t j (gistLocalTrajectory G X y a η m_t j θt 0) -
        subGcnPred G X a m_t j' (gistLocalTrajectory G X y a η m_t j' θt 0)‖ ^ 2 -
      ‖subGcnPred G X a m_t j (gistLocalTrajectory G X y a η m_t j θt ζ) -
        subGcnPred G X a m_t j' (gistLocalTrajectory G X y a η m_t j' θt ζ)‖ ^ 2)
    ∂(Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) else 0

/-- Definitional expansion of `lemma5Iota`. -/
theorem lemma5Iota_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_prev : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    lemma5Iota G X y a η ζ m_prev θ₀ t =
      let θt := gistGlobalIter G X y a η ζ m_prev θ₀ t
      ((m : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ j' : Fin m, if j' < j then ∫ m_t : Fin d₁ → Fin m,
        (‖subGcnPred G X a m_t j (gistLocalTrajectory G X y a η m_t j θt 0) -
            subGcnPred G X a m_t j' (gistLocalTrajectory G X y a η m_t j' θt 0)‖ ^ 2 -
          ‖subGcnPred G X a m_t j (gistLocalTrajectory G X y a η m_t j θt ζ) -
            subGcnPred G X a m_t j' (gistLocalTrajectory G X y a η m_t j' θt ζ)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) else 0 := by rfl

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]

private lemma ae_abs_eq_one_initRademacherMeasure (d₁ : ℕ) :
    ∀ᵐ a ∂initRademacherMeasure d₁, ∀ r : Fin d₁, |a r| = 1 := by
  rw [Filter.eventually_all]; intro r
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (by rw [initRademacherMeasure_def]; exact (measurePreserving_eval _ r).map_eq)] with a ha
  rcases ha with h | h <;> simp [h]

private lemma minEigenvalue_gistKInf_k3Graph_bounds :
    0 < (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue ∧
      (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue ≤ 3 / 32 := by
  have htr_G : (gistKInf k3Graph 2 k3X).trace ≤ 9 / 32 :=
    (trace_gistKInf_le_four_mul_trace_hInf k3Graph 2 k3X).trans_eq <| by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hInf_k3Graph_diag]; norm_num
  have hmin_tr : 3 * (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue ≤
      (gistKInf k3Graph 2 k3X).trace := by
    rw [(isHermitian_gistKInf k3Graph 2 k3X).trace_eq_sum_eigenvalues]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue_le_eigenvalues i
  exact ⟨minEigenvalue_gistKInf_pos k3Graph (m := 2) (by norm_num) k3X
    k3_standing_assumptions_hold.1 k3_standing_assumptions_hold.2.2.2.2.1
    k3_standing_assumptions_hold.2.2.2.2.2.1, by linarith⟩

private def k3Theta0 (d₁ : ℕ) : Fin d₁ → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ (1 / 2 : ℝ) • WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ)

private lemma inner_transformedFeature_k3X_ones (i : Fin 3) :
    ⟪transformedFeature k3Graph k3X i, WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ)⟫_ℝ = 1 / 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, transformedFeature_k3X_apply]; fin_cases i <;> norm_num

private lemma sum_transformedFeature_k3X : ∑ i' : Fin 3, transformedFeature k3Graph k3X i' =
    (1 / 2 : ℝ) • WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ) := by
  ext k; rw [Fin.sum_univ_three]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    transformedFeature_k3X_apply]; fin_cases k <;> norm_num

private lemma norm_sq_constVec3 (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 3 ↦ c) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 3 * c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring

private lemma k3_relu_theta0 {d₁ : ℕ} (i' : Fin 3) (r : Fin d₁) :
    Real.relu ⟪k3Theta0 d₁ r, transformedFeature k3Graph k3X i'⟫_ℝ = 1 / 4 := by
  dsimp only [k3Theta0]; rw [real_inner_comm, real_inner_smul_right,
    inner_transformedFeature_k3X_ones i', Real.relu_of_nonneg (by norm_num)]; norm_num

private lemma subGcnPred_k3_of_relu_indep {d₁ : ℕ} (a : Fin d₁ → ℝ) (m₀ : Fin d₁ → Fin 2)
    (j : Fin 2) (θ : Fin d₁ → EuclideanSpace ℝ (Fin 3)) (g : Fin d₁ → ℝ)
    (hg : ∀ i' r, Real.relu ⟪transformedFeature k3Graph k3X i', θ r⟫_ℝ = g r) (i : Fin 3) :
    subGcnPred k3Graph k3X a m₀ j θ i =
      (2 / Real.sqrt d₁) * ∑ r : Fin d₁, maskEntry m₀ j r * a r * g r := by
  rw [subGcnPred_apply, Finset.sum_comm]; simp_rw [hg, mul_assoc, ← Finset.sum_mul,
    row_sum_aggMatrix_k3Graph, ← Finset.mul_sum]; ring

private lemma subGcnPred_k3_theta0 (d₁ : ℕ) (a : Fin d₁ → ℝ) (m₀ : Fin d₁ → Fin 2)
    (j : Fin 2) (i : Fin 3) : subGcnPred k3Graph k3X a m₀ j (k3Theta0 d₁) i =
      (2 * Real.sqrt d₁)⁻¹ * ∑ r : Fin d₁, maskEntry m₀ j r * a r := by
  rw [subGcnPred_k3_of_relu_indep a m₀ j _ (fun _ ↦ 1 / 4) fun i' r ↦ by
    rw [real_inner_comm]; exact k3_relu_theta0 i' r]; simp_rw [← Finset.sum_mul, mul_inv]; ring

private lemma gistGrad_k3_theta0 {d₁ : ℕ} (a : Fin d₁ → ℝ) (m₀ : Fin d₁ → Fin 2)
    (j : Fin 2) (r : Fin d₁) : gistGrad k3Graph k3X 0 a m₀ j (k3Theta0 d₁) r =
      (maskEntry m₀ j r * (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r / (2 * (d₁ : ℝ))) •
        WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ) := by
  rw [gistGrad_def]; let S : ℝ := ∑ r' : Fin d₁, maskEntry m₀ j r' * a r'
  have hinner (i' : Fin 3) : 0 ≤ ⟪k3Theta0 d₁ r, transformedFeature k3Graph k3X i'⟫_ℝ := by
    dsimp only [k3Theta0]; rw [real_inner_comm, real_inner_smul_right,
      inner_transformedFeature_k3X_ones i']; norm_num
  simp only [hinner, ↓reduceIte, mul_one, show ∀ i : Fin 3, subGcnPred k3Graph k3X a m₀ j
    (k3Theta0 d₁) i - (0 : EuclideanSpace ℝ (Fin 3)) i = (2 * Real.sqrt d₁)⁻¹ * S from
    fun i ↦ by rw [subGcnPred_k3_theta0]; simp [S]]
  rw [Finset.sum_comm]; simp_rw [show ∀ i i' : Fin 3, ((2 * Real.sqrt d₁)⁻¹ * S *
      aggMatrix k3Graph i i' * maskEntry m₀ j r * a r) • transformedFeature k3Graph k3X i' =
      (aggMatrix k3Graph i i' * ((2 * Real.sqrt d₁)⁻¹ * S * maskEntry m₀ j r * a r)) •
      transformedFeature k3Graph k3X i' from fun _ _ ↦ congrArg (· • _) (by ring),
    ← Finset.sum_smul, ← Finset.sum_mul, col_sum_aggMatrix_k3Graph, ← Finset.smul_sum,
    sum_transformedFeature_k3X, smul_smul]; congr 1
  rw [show (Real.sqrt d₁)⁻¹ * (2 * ((2 * Real.sqrt d₁)⁻¹ * S * maskEntry m₀ j r * a r) *
      (1 / 2 : ℝ)) = maskEntry m₀ j r * S * a r / (2 * (Real.sqrt d₁ * Real.sqrt d₁)) by ring,
    Real.mul_self_sqrt (Nat.cast_nonneg d₁)]

private lemma gistLocalTrajectory_k3_one {d₁ : ℕ} (a : Fin d₁ → ℝ) (η : ℝ)
    (m₀ : Fin d₁ → Fin 2) (j : Fin 2) (r : Fin d₁) :
    gistLocalTrajectory k3Graph k3X 0 a η m₀ j (k3Theta0 d₁) 1 r =
      (1 / 2 - η * maskEntry m₀ j r * (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r /
        (2 * (d₁ : ℝ))) • WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ) := by
  rw [gistLocalTrajectory_succ, gistLocalTrajectory_zero]; dsimp only
  rw [gistGrad_k3_theta0]; dsimp only [k3Theta0]; rw [smul_smul, ← sub_smul]; congr 1; ring

private lemma abs_step_div_le {d₁ : ℕ} (hd₁ : 0 < d₁) {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| = 1)
    {η c : ℝ} (hη : 0 ≤ η) (hc : 0 < c) (m₀ : Fin d₁ → Fin 2) (j : Fin 2) (r : Fin d₁) :
    |η * maskEntry m₀ j r * (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r /
        (c * (d₁ : ℝ))| ≤ η / c := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hsum_le : |∑ r' : Fin d₁, maskEntry m₀ j r' * a r'| ≤ (d₁ : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin d₁ ↦ (1 : ℝ))
      fun r' _ ↦ by rw [abs_mul, ha r', mul_one, abs_of_nonneg (maskEntry_nonneg _ _ _)]
                    exact maskEntry_le_one _ _ _).trans_eq (by simp))
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * (d₁ : ℝ)), abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hη, ha r, mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < c * d₁)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_of_nonneg (maskEntry_nonneg _ _ _)).trans_le
    (maskEntry_le_one _ _ _)) hη) hsum_le (abs_nonneg _) (mul_nonneg hη zero_le_one)).trans_eq
    (by field_simp)

private lemma relu_gistLocalTrajectory_k3_one {d₁ : ℕ} (hd₁ : 0 < d₁) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (m₀ : Fin d₁ → Fin 2) (j : Fin 2) (i' : Fin 3) (r : Fin d₁) :
    Real.relu ⟪transformedFeature k3Graph k3X i',
      gistLocalTrajectory k3Graph k3X 0 a η m₀ j (k3Theta0 d₁) 1 r⟫_ℝ =
      1 / 4 - η * maskEntry m₀ j r *
        (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r / (4 * (d₁ : ℝ)) := by
  rw [gistLocalTrajectory_k3_one, real_inner_smul_right, inner_transformedFeature_k3X_ones i']
  have hbd : |η * maskEntry m₀ j r * (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r /
      (4 * (d₁ : ℝ))| ≤ 1 / 4 :=
    (abs_step_div_le hd₁ ha hη0 (by norm_num : (0 : ℝ) < 4) m₀ j r).trans (by linarith)
  rw [show (1 / 2 - η * maskEntry m₀ j r * (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r /
      (2 * (d₁ : ℝ))) * (1 / 2 : ℝ) = 1 / 4 - η * maskEntry m₀ j r *
      (∑ r' : Fin d₁, maskEntry m₀ j r' * a r') * a r / (4 * (d₁ : ℝ)) by ring,
    Real.relu_of_nonneg (by linarith [(abs_le.mp hbd).2])]

private lemma k3_perturbation_bound {d₁ : ℕ} (hd₁ : 0 < d₁) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η R : ℝ} (hη : 0 ≤ η) (hηR : η ≤ R)
    (m_seq : ℕ → Fin d₁ → Fin 2) (j : Fin 2) (r : Fin d₁) :
    ‖gistLocalIter k3Graph k3X 0 a η 1 m_seq (k3Theta0 d₁) 0 1 j r - k3Theta0 d₁ r‖ ≤ R ∧
      ‖gistGlobalIter k3Graph k3X 0 a η 1 m_seq (k3Theta0 d₁) 1 r - k3Theta0 d₁ r‖ ≤ R := by
  have hloc (m₀ : Fin d₁ → Fin 2) (j₀ : Fin 2) :
      ‖gistLocalTrajectory k3Graph k3X 0 a η m₀ j₀ (k3Theta0 d₁) 1 r - k3Theta0 d₁ r‖ ≤ R := by
    rw [gistLocalTrajectory_k3_one]; dsimp only [k3Theta0]; rw [← sub_smul, norm_smul]
    have hcoeff : ‖(1 / 2 - η * maskEntry m₀ j₀ r * (∑ r' : Fin d₁, maskEntry m₀ j₀ r' * a r') *
        a r / (2 * (d₁ : ℝ))) - 1 / 2‖ ≤ η / 2 := by
      rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]
      exact abs_step_div_le hd₁ ha hη (by norm_num : (0 : ℝ) < 2) m₀ j₀ r
    have hones : ‖WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ)‖ ≤ 2 := le_of_pow_le_pow_left₀
      two_ne_zero (by norm_num) (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
                                    norm_num)
    exact (mul_le_mul hcoeff hones (norm_nonneg _) (by positivity)).trans (by linarith)
  exact ⟨by rw [gistLocalIter_def, gistGlobalIter_zero]; exact hloc (m_seq 0) j, by
    rw [gistGlobalIter_succ_eq_local, gistLocalIter_def, gistGlobalIter_zero]
    exact hloc (m_seq 0) (m_seq 0 r)⟩

private lemma k3_initWeightFrobSq_le {d₁ : ℕ} {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    initWeightFrobSq (k3Theta0 d₁) ≤
      (Real.sqrt (2 * (d₁ : ℝ) * 3) - Real.sqrt (d₁ : ℝ) * R) ^ 2 := by
  rw [show initWeightFrobSq (k3Theta0 d₁) = (d₁ : ℝ) * (3 / 4 : ℝ) by
    rw [initWeightFrobSq_def, Finset.sum_congr rfl fun r _ ↦ show ‖k3Theta0 d₁ r‖ ^ 2 = 3 / 4 by
      dsimp only [k3Theta0]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num]; simp,
    show (Real.sqrt (2 * (d₁ : ℝ) * 3) - Real.sqrt (d₁ : ℝ) * R) ^ 2 = (d₁ : ℝ) *
      (Real.sqrt 6 - R) ^ 2 by rw [show 2 * (d₁ : ℝ) * 3 = (d₁ : ℝ) * 6 by ring,
      Real.sqrt_mul (Nat.cast_nonneg _), ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [Real.le_sqrt_of_sq_le (by norm_num : (2 : ℝ) ^ 2 ≤ 6)]) (Nat.cast_nonneg d₁)

private lemma integrable_of_rademacher_prod_finite {d₁ : ℕ} {β : Type*} [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β) [IsFiniteMeasure ν]
    (f : (Fin d₁ → ℝ) × β → ℝ) : Integrable f ((initRademacherMeasure d₁).prod ν) := by
  classical
  have := Fintype.ofFinite β
  let φ : (Fin d₁ → Bool) → (Fin d₁ → ℝ) := fun b r ↦ if b r then 1 else -1
  have hmem (a : Fin d₁ → ℝ) (ha : ∀ r, |a r| = 1) : ∃ b, a = φ b := ⟨fun r ↦ decide (a r = 1),
    funext fun r ↦ by rcases eq_or_eq_neg_of_abs_eq (ha r) with h | h <;> simp [φ, h]⟩
  let g : (Fin d₁ → ℝ) × β → ℝ :=
    fun p ↦ ∑ b : Fin d₁ → Bool, if p.1 = φ b then f (φ b, p.2) else 0
  have hmeas : Measurable g := Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.ite (by
    rw [show {p : (Fin d₁ → ℝ) × β | p.1 = φ b} = Prod.fst ⁻¹' (Set.univ.pi fun r ↦ {φ b r}) by
      ext y; simp [funext_iff]]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _).preimage measurable_fst)
    ((measurable_of_finite fun q : β ↦ f (φ b, q)).comp measurable_snd) measurable_const
  have hg_eq (p : (Fin d₁ → ℝ) × β) (hp : ∀ r, |p.1 r| = 1) : g p = f p := by
    obtain ⟨b₀, hb₀⟩ := hmem p.1 hp; dsimp only [g]
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (funext fun r ↦ by
          have := congrFun (hb₀.symm.trans heq) r; cases h1 : b₀ r <;> cases h2 : b r <;>
            simp only [φ, h1, h2, ↓reduceIte] at this <;> first | rfl | norm_num at this).symm hb)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hb₀ h), ← hb₀]
  have hae : ∀ᵐ p ∂((initRademacherMeasure d₁).prod ν), ∀ r : Fin d₁, |p.1 r| = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_abs_eq_one_initRademacherMeasure d₁)
  refine (Integrable.of_bound hmeas.aestronglyMeasurable (Finset.univ.sup' Finset.univ_nonempty
      fun q : (Fin d₁ → Bool) × β ↦ |f (φ q.1, q.2)|) ?_).congr
    (hae.mono fun p hp ↦ hg_eq p hp)
  filter_upwards [hae] with p hp; obtain ⟨b₀, hb₀⟩ := hmem p.1 hp
  rw [Real.norm_eq_abs, hg_eq p hp, ← Prod.mk.eta (p := p), hb₀]
  exact Finset.le_sup' (fun q : (Fin d₁ → Bool) × β ↦ |f (φ q.1, q.2)|)
    (Finset.mem_univ (b₀, p.2))

private lemma integrable_of_initRademacherMeasure {d₁ : ℕ} (f : (Fin d₁ → ℝ) → ℝ) :
    Integrable f (initRademacherMeasure d₁) :=
  (integrable_of_rademacher_prod_finite (Measure.dirac ())
    (fun p : (Fin d₁ → ℝ) × Unit ↦ f p.1)).prod_left_ae.exists.choose_spec

private lemma integral_pi_finTwo {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : (Fin 2 → α) → ℝ)
    (hf : Integrable (fun p : α × α ↦ f ![p.1, p.2]) (μ.prod μ)) :
    ∫ x : Fin 2 → α, f x ∂(Measure.pi fun _ : Fin 2 ↦ μ) = ∫ u : α, ∫ v : α, f ![u, v] ∂μ ∂μ := by
  rw [show ∫ x, f x ∂(Measure.pi fun _ : Fin 2 ↦ μ) = ∫ x, (fun p : α × α ↦ f ![p.1, p.2])
      (MeasurableEquiv.finTwoArrow x) ∂(Measure.pi fun _ : Fin 2 ↦ μ) from integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ congrArg f (by ext i; fin_cases i <;> rfl)),
    integral_comp_measurePreserving (measurePreserving_finTwoArrow _) hf.aestronglyMeasurable,
    integral_prod _ hf]

private lemma integral_initRademacherMeasure_two (f : (Fin 2 → ℝ) → ℝ) :
    ∫ a : Fin 2 → ℝ, f a ∂initRademacherMeasure 2 =
      (1 / 4 : ℝ) * f ![-1, -1] + (1 / 4 : ℝ) * f ![-1, 1] +
        (1 / 4 : ℝ) * f ![1, -1] + (1 / 4 : ℝ) * f ![1, 1] := by
  rw [initRademacherMeasure_def, integral_pi_finTwo _ f
    (((measurePreserving_finTwoArrow TauCeti.Probability.rademacherMeasure).integrable_comp_emb
        MeasurableEquiv.finTwoArrow.measurableEmbedding).mp
      (by rw [← initRademacherMeasure_def]; exact integrable_of_initRademacherMeasure _))]
  simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]; ring

private lemma integral_mask_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∫ m₀ : Fin 2 → Fin 2, f m₀ ∂(Measure.pi fun _ : Fin 2 ↦ uniformMaskMeasure 2) =
      (1 / 4 : ℝ) * f ![0, 0] + (1 / 4 : ℝ) * f ![0, 1] +
        (1 / 4 : ℝ) * f ![1, 0] + (1 / 4 : ℝ) * f ![1, 1] := by
  rw [integral_pi_finTwo _ f Integrable.of_finite]
  simp_rw [show ∀ h : Fin 2 → ℝ, ∫ j : Fin 2, h j ∂uniformMaskMeasure 2 =
      (1 / 2 : ℝ) * h 0 + (1 / 2 : ℝ) * h 1 from fun h ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two,
      uniformMaskMeasure_real_singleton (by norm_num) 0,
      uniformMaskMeasure_real_singleton (by norm_num) 1]; simp only [smul_eq_mul]; norm_num]
  ring

/-- **Erratum 5, Part 1 (`example_paper.tex:1601`)**: on `K_3` (`d_1 = 2`, `m = 2`, `ζ = 1`,
`t = 0`), with `θ_0 r = (1 / 2, 1 / 2, 1 / 2)` and `η = λ_0 / 10^6`, all standing assumptions,
the initialization Frobenius bound, and the trajectory-ball condition
`‖θ_{0,1,r}^{(j)} - θ_{0,r}‖ ≤ R` hold, yet `\mathbb{E}_{\mathbf{a}}[\Delta_{0,0}^{(0,1)}] \neq 0`
both for fixed `m_0 = ![0, 0]` and when averaged over `gistMeasure 3 2 2 1`. -/
theorem lemma5_crossTerm_integral_ne_zero :
    let d₁ : ℕ := 2; let m : ℕ := 2; let ζ : ℕ := 1
    let y : EuclideanSpace ℝ (Fin 3) := 0
    let lam0 : ℝ := (isHermitian_gistKInf k3Graph m k3X).minEigenvalue
    let R : ℝ := lam0 / (96 * 3); let η : ℝ := lam0 / 10 ^ 6
    let θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ (1 / 2 : ℝ) • WithLp.toLp 2 (![1, 1, 1] : Fin 3 → ℝ)
    let m₀ : Fin d₁ → Fin m := fun _ ↦ 0
    AggMatrixNonzeroMinEig k3Graph ∧ BalancedDegree k3Graph (1 / 2) 2 ∧
      DataBounded k3X y (1 / 2) 1 ∧ TransformedNonParallel k3Graph k3X ∧
      0 < lam0 ∧ 0 < R ∧ 0 < η ∧
      initWeightFrobSq θ₀ ≤ (Real.sqrt (2 * (d₁ : ℝ) * 3) - Real.sqrt (d₁ : ℝ) * R) ^ 2 ∧
      (∀ (a : Fin d₁ → ℝ), (∀ r, |a r| = 1) →
        ∀ (m_seq : ℕ → Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁),
          ‖gistLocalIter k3Graph k3X y a η ζ m_seq θ₀ 0 1 j r - θ₀ r‖ ≤ R ∧
          ‖gistGlobalIter k3Graph k3X y a η ζ m_seq θ₀ 1 r - θ₀ r‖ ≤ R) ∧
      (∫ a : Fin d₁ → ℝ, lemma5CrossTerm k3Graph k3X y a η ζ m₀ θ₀ 0 1 0
          ∂initRademacherMeasure d₁ ≠ 0) ∧
      (∫ ω, lemma5CrossTerm k3Graph k3X y ω.2.1 η ζ (ω.2.2 0) θ₀ 0 1 0
          ∂gistMeasure 3 d₁ m 1 ≠ 0) := by
  let lam0 : ℝ := (isHermitian_gistKInf k3Graph 2 k3X).minEigenvalue
  let R : ℝ := lam0 / (96 * 3); let η : ℝ := lam0 / 10 ^ 6
  have hlam0 := minEigenvalue_gistKInf_k3Graph_bounds
  have hR_pos : 0 < R := div_pos hlam0.1 (by norm_num)
  have hη_pos : 0 < η := div_pos hlam0.1 (by norm_num)
  have hη_le_one : η ≤ 1 := by dsimp only [η]; linarith [hlam0.2]
  have hint_m0 (m_t : Fin 2 → Fin 2) :
      ∫ a : Fin 2 → ℝ, lemma5CrossTerm k3Graph k3X 0 a η 1 m_t (k3Theta0 2) 0 1 0
        ∂initRademacherMeasure 2 =
        if m_t = ![0, 0] ∨ m_t = ![1, 1] then (η / 4) * (1 - η / 2) else 0 := by
    have heval (a : Fin 2 → ℝ) (m_t : Fin 2 → Fin 2) (ha : ∀ r, |a r| = 1) :
        lemma5CrossTerm k3Graph k3X 0 a η 1 m_t (k3Theta0 2) 0 1 0 =
          let S := fun j₀ ↦ maskEntry m_t j₀ 0 * a 0 + maskEntry m_t j₀ 1 * a 1
          (2 : ℝ)⁻¹ * ∑ _i₁ : Fin 3, ∑ _i₂ : Fin 3, ∑ r : Fin 2, ∑ r' : Fin 2,
            if r' ≠ r then aggMatrix k3Graph 0 _i₁ * aggMatrix k3Graph 0 _i₂ * a r * a r' *
              (maskEntry m_t 0 r * (1 / 2 - η * maskEntry m_t 0 r * S 0 * a r / 8) -
                maskEntry m_t 1 r * (1 / 2 - η * maskEntry m_t 1 r * S 1 * a r / 8)) *
              (maskEntry m_t 0 r' * (η * maskEntry m_t 0 r' * S 0 * a r' / 8) -
                maskEntry m_t 1 r' * (η * maskEntry m_t 1 r' * S 1 * a r' / 8)) else 0 := by
      rw [lemma5CrossTerm_def]; dsimp only
      simp_rw [k3_relu_theta0, show ∀ (j₀ : Fin 2) (i' : Fin 3) (r : Fin 2), Real.relu
          ⟪gistLocalTrajectory k3Graph k3X 0 a η m_t j₀ (k3Theta0 2) 1 r,
            transformedFeature k3Graph k3X i'⟫_ℝ = 1 / 4 - η * maskEntry m_t j₀ r *
          (maskEntry m_t j₀ 0 * a 0 + maskEntry m_t j₀ 1 * a 1) * a r / 8 from fun j₀ i' r ↦ by
        rw [real_inner_comm, relu_gistLocalTrajectory_k3_one (by norm_num) ha hη_pos.le
          hη_le_one, Fin.sum_univ_two]; norm_num,
        show ∀ x : ℝ, (1 / 4 : ℝ) + (1 / 4 - x) = 1 / 2 - x from fun _ ↦ by ring,
        show ∀ x : ℝ, (1 / 4 : ℝ) - (1 / 4 - x) = x from fun _ ↦ by ring]; norm_num
    rw [integral_initRademacherMeasure_two]
    have ha_pm (x y : ℝ) (hx : |x| = 1) (hy : |y| = 1) (r : Fin 2) :
        |(![x, y] : Fin 2 → ℝ) r| = 1 := by fin_cases r <;> assumption
    rw [heval _ m_t (ha_pm (-1) (-1) (by norm_num) (by norm_num)),
      heval _ m_t (ha_pm (-1) 1 (by norm_num) abs_one),
      heval _ m_t (ha_pm 1 (-1) abs_one (by norm_num)),
      heval _ m_t (ha_pm 1 1 abs_one abs_one),
      show m_t = ![m_t 0, m_t 1] by ext i; fin_cases i <;> rfl]
    generalize m_t 0 = u; generalize m_t 1 = v
    fin_cases u <;> fin_cases v <;> (simp only [Fin.sum_univ_two, Fin.sum_univ_three,
      aggMatrix_k3Graph_apply, maskEntry_def]; norm_num; ring)
  have hint_fixed : ∫ a : Fin 2 → ℝ, lemma5CrossTerm k3Graph k3X 0 a η 1
      (fun _ : Fin 2 ↦ (0 : Fin 2)) (k3Theta0 2) 0 1 0 ∂initRademacherMeasure 2 ≠ 0 := by
    rw [hint_m0, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by ext i; fin_cases i <;> rfl)) h]
    nlinarith [hη_pos, hη_le_one]
  have hint_gist : ∫ ω, lemma5CrossTerm k3Graph k3X 0 ω.2.1 η 1 (ω.2.2 0) (k3Theta0 2) 0 1 0
      ∂gistMeasure 3 2 2 1 ≠ 0 := by
    let g : (Fin 2 → ℝ) × (Fin 2 → Fin 2) → ℝ := fun p ↦
      lemma5CrossTerm k3Graph k3X 0 p.1 η 1 p.2 (k3Theta0 2) 0 1 0
    have hg_int := integrable_of_rademacher_prod_finite
      (Measure.pi fun _ : Fin 2 ↦ uniformMaskMeasure 2) g
    change ∫ ω, g (ω.2.1, ω.2.2 0) ∂gistMeasure 3 2 2 1 ≠ 0
    rw [integral_comp_measurePreserving (by
      rw [gistMeasure_def, maskSeqMeasure_def]
      exact ((MeasurePreserving.id _).prod (measurePreserving_eval _ 0)).comp
        measurePreserving_snd) hg_int.aestronglyMeasurable,
      integral_prod_symm g hg_int]; simp_rw [g, hint_m0]; rw [integral_mask_two]
    have hd : (![0, 1] : Fin 2 → Fin 2) ≠ ![0, 0] ∧ (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] ∧
        (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 0] ∧ (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
    simp only [true_or, or_true, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, or_self, ↓reduceIte]
    nlinarith [hη_pos, hη_le_one]
  exact ⟨k3_standing_assumptions_hold.1, k3_standing_assumptions_hold.2.2.1,
    k3_standing_assumptions_hold.2.2.2.1, k3_standing_assumptions_hold.2.2.2.2.1, hlam0.1, hR_pos,
    hη_pos, k3_initWeightFrobSq_le hR_pos.le (show R ≤ 1 by dsimp only [R]; linarith [hlam0.2]),
    fun a ha m_seq j r ↦ k3_perturbation_bound (by norm_num) ha hη_pos.le
      (show η ≤ R by dsimp only [η, R]; linarith [hlam0.1]) m_seq j r, hint_fixed, hint_gist⟩

private lemma integral_rademacher_coord_mul' {d₁ : ℕ} (r₁ r₂ : Fin d₁) :
    ∫ a : Fin d₁ → ℝ, a r₁ * a r₂ ∂initRademacherMeasure d₁ = if r₁ = r₂ then 1 else 0 := by
  by_cases h : r₁ = r₂
  · subst h; simp only [↓reduceIte, ← sq]
    change ∫ a, (fun x : ℝ ↦ x ^ 2) (Function.eval r₁ a) ∂initRademacherMeasure d₁ = 1
    rw [integral_comp_measurePreserving
      (by rw [initRademacherMeasure_def]; exact measurePreserving_eval _ r₁)
      (continuous_pow 2).aestronglyMeasurable]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure]
  · simp only [h, ↓reduceIte]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) := continuous_fst.mul continuous_snd
    change ∫ a, (fun p : ℝ × ℝ ↦ p.1 * p.2) (a r₁, a r₂) ∂initRademacherMeasure d₁ = 0
    rw [integral_comp_measurePreserving
      (by rw [initRademacherMeasure_def]; exact TauCeti.measurePreserving_eval_pair _ h)
      hcont.aestronglyMeasurable, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x),
      TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]

private lemma integral_rademacher_lin_comb_sq {d₁ : ℕ} (m₀ : Fin d₁ → Fin 2) (α₀ α₁ : ℝ) :
    ∫ a : Fin d₁ → ℝ, (α₁ * (∑ r : Fin d₁, maskEntry m₀ 1 r * a r) -
          α₀ * (∑ r : Fin d₁, maskEntry m₀ 0 r * a r)) ^ 2 ∂initRademacherMeasure d₁ =
      α₁ ^ 2 * (∑ r : Fin d₁, maskEntry m₀ 1 r) + α₀ ^ 2 * (∑ r : Fin d₁, maskEntry m₀ 0 r) := by
  let S : Fin 2 → (Fin d₁ → ℝ) → ℝ := fun j a ↦ ∑ r : Fin d₁, maskEntry m₀ j r * a r
  have hint_prod (j j' : Fin 2) : ∫ a : Fin d₁ → ℝ, S j a * S j' a ∂initRademacherMeasure d₁ =
      if j = j' then ∑ r : Fin d₁, maskEntry m₀ j r else 0 := by
    simp_rw [S, Finset.sum_mul, Finset.mul_sum, show ∀ r r' : Fin d₁, ∀ a : Fin d₁ → ℝ,
      maskEntry m₀ j r * a r * (maskEntry m₀ j' r' * a r') =
      (maskEntry m₀ j r * maskEntry m₀ j' r') * (a r * a r') from fun _ _ _ ↦ by ring]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_of_initRademacherMeasure _]
    simp_rw [integral_finsetSum _ fun _ _ ↦ integrable_of_initRademacherMeasure _,
      integral_const_mul, integral_rademacher_coord_mul', mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hjj : j = j'
    · subst hjj; simp [maskEntry_mul_self]
    · simp [hjj, maskEntry_mul_ne_zero m₀ hjj]
  rw [show (fun a : Fin d₁ → ℝ ↦ (α₁ * S 1 a - α₀ * S 0 a) ^ 2) = fun a ↦ (α₁ ^ 2 *
        (S 1 a * S 1 a) - (2 * α₁ * α₀) * (S 1 a * S 0 a)) + α₀ ^ 2 * (S 0 a * S 0 a) from
      funext fun a ↦ by ring,
    integral_add (integrable_of_initRademacherMeasure _) (integrable_of_initRademacherMeasure _),
    integral_sub (integrable_of_initRademacherMeasure _) (integrable_of_initRademacherMeasure _),
    integral_const_mul, integral_const_mul, integral_const_mul, hint_prod 1 1,
    hint_prod 1 0, hint_prod 0 0]; simp

private lemma subGcnPred_k3_one_of_abs {d₁ : ℕ} (hd₁ : 0 < d₁) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (m₀ : Fin d₁ → Fin 2) (j : Fin 2) (i : Fin 3) :
    subGcnPred k3Graph k3X a m₀ j (gistLocalTrajectory k3Graph k3X 0 a η m₀ j (k3Theta0 d₁) 1) i =
      (1 - η * (∑ r : Fin d₁, maskEntry m₀ j r) / (d₁ : ℝ)) *
        ((2 * Real.sqrt d₁)⁻¹ * ∑ r : Fin d₁, maskEntry m₀ j r * a r) := by
  let S := ∑ r' : Fin d₁, maskEntry m₀ j r' * a r'
  rw [subGcnPred_k3_of_relu_indep a m₀ j _
    (fun r ↦ 1 / 4 - η * maskEntry m₀ j r * S * a r / (4 * (d₁ : ℝ)))
    fun i' r ↦ relu_gistLocalTrajectory_k3_one hd₁ ha hη0 hη1 m₀ j i' r]
  simp_rw [show ∀ r : Fin d₁, maskEntry m₀ j r * a r * (1 / 4 - η * maskEntry m₀ j r * S * a r /
      (4 * (d₁ : ℝ))) = (1 / 4 : ℝ) * (maskEntry m₀ j r * a r) -
      (η * S / (4 * (d₁ : ℝ))) * maskEntry m₀ j r from fun r ↦ by
    have ha_sq : a r * a r = 1 := by rw [← sq, ← sq_abs, ha r, one_pow]
    linear_combination (-(η * S / (4 * (d₁ : ℝ))) * maskEntry m₀ j r ^ 2) * ha_sq -
      (η * S / (4 * (d₁ : ℝ))) * maskEntry_mul_self m₀ j r,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mul_inv]
  change (2 * (Real.sqrt d₁)⁻¹) * ((1 / 4 : ℝ) * S - η * S / (4 * (d₁ : ℝ)) * _) = _; ring

/-- **Erratum 5, Part 2 (Lemma 5, `\label{error_term_bound}`, `example_paper.tex:1316-1323`)**:
refutation of the universally quantified Lemma 5 claim (even after fixing the `n` vs `m`
summation typo at line 1320 and fixing `\zeta = 1`, `\delta = 1/2`), witnessed on `K_3` (`d = 3`,
`d_1 = 1000000`, `m = 2`, `\gamma = 1 / 4`, `\theta_{0,r} = (1 / 2, 1 / 2, 1 / 2)`,
`\eta = \lambda_0 / 10^{10}`), where all standing assumptions, the initialization Frobenius bound,
and the uniform trajectory-ball condition hold, yet no zero-mean `initRademacherMeasure d_1`
random variable `ι'` satisfies the inequality. -/
theorem not_error_term_bound_literal :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ},
        0 < d → 0 < m → 0 < T →
        ∀ (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
          {ε : ℝ} {p : ℕ} {C η γ δ : ℝ},
          AggMatrixNonzeroMinEig G → BalancedDegree G ε p →
          DataBounded X y ε C → TransformedNonParallel G X →
          0 < δ → δ ≤ 1 → 0 < γ → γ < 1 → 0 < η →
          ∀ (m_prev : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)),
            let lam0 : ℝ := (isHermitian_gistKInf G m X).minEigenvalue
            let R : ℝ := lam0 / (96 * (Fintype.card V : ℝ))
            initWeightFrobSq θ₀ ≤
                (Real.sqrt (2 * (d₁ : ℝ) * (d : ℝ)) - Real.sqrt (d₁ : ℝ) * R) ^ 2 →
              (∀ (a : Fin d₁ → ℝ), (∀ r, |a r| = 1) →
                ∀ (m_seq : ℕ → Fin d₁ → Fin m) (t : Fin T) (k : ℕ), k ≤ 1 →
                  ∀ (j : Fin m) (r : Fin d₁),
                    ‖gistLocalIter G X y a η 1 m_seq θ₀ t.val k j r - θ₀ r‖ ≤ R ∧
                    ‖gistGlobalIter G X y a η 1 m_seq θ₀ (t.val + 1) r - θ₀ r‖ ≤ R) →
              ∀ t : Fin T,
                ∃ ι' : (Fin d₁ → ℝ) → ℝ,
                  Integrable ι' (initRademacherMeasure d₁) ∧
                  ∫ a, ι' a ∂initRademacherMeasure d₁ = 0 ∧
                  ∀ a : Fin d₁ → ℝ, (∀ r, |a r| = 1) →
                    lemma5Iota G X y a η 1 m_prev θ₀ t.val ≤
                      η * γ * lam0 / (2 * (m : ℝ)) * ∑ j : Fin m, ∑ k ∈ Finset.range 1,
                        ∫ m_t : Fin d₁ → Fin m, ‖y - subGcnPred G X a m_t j
                          (gistLocalTrajectory G X y a η m_t j
                            (gistGlobalIter G X y a η 1 m_prev θ₀ t.val) k)‖ ^ 2
                          ∂(Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) +
                      64 * η * ((m : ℝ) - 1) ^ 2 * (1 : ℝ) * aggSquaredL11 G *
                        (Fintype.card V : ℝ) * (d : ℝ) / (γ * (m : ℝ) ^ 2 * (d₁ : ℝ)) + ι' a) := by
  intro hall
  let d₁ : ℕ := 1000000; let m : ℕ := 2; let ζ : ℕ := 1; let γ : ℝ := 1 / 4
  let lam0 : ℝ := (isHermitian_gistKInf k3Graph m k3X).minEigenvalue
  let R : ℝ := lam0 / (96 * 3); let η : ℝ := lam0 / 10 ^ 10
  have hlam0 := minEigenvalue_gistKInf_k3Graph_bounds
  have hR_pos : 0 < R := div_pos hlam0.1 (by norm_num)
  have hη_pos : 0 < η := div_pos hlam0.1 (by norm_num)
  have hball_all : ∀ (a : Fin d₁ → ℝ), (∀ r, |a r| = 1) →
      ∀ (m_seq : ℕ → Fin d₁ → Fin m) (t : Fin 1) (k : ℕ) (_ : k ≤ 1)
        (j : Fin m) (r : Fin d₁),
        ‖gistLocalIter k3Graph k3X 0 a η 1 m_seq (k3Theta0 d₁) t.val k j r - k3Theta0 d₁ r‖ ≤
          R ∧
        ‖gistGlobalIter k3Graph k3X 0 a η 1 m_seq (k3Theta0 d₁) (t.val + 1) r - k3Theta0 d₁ r‖ ≤
          R := by
    intro a ha m_seq t k hk j r; fin_cases t
    have h1 := k3_perturbation_bound (by norm_num) ha hη_pos.le
      (show η ≤ R by dsimp only [η, R]; linarith [hlam0.1]) m_seq j r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · refine ⟨?_, h1.2⟩
      rw [gistLocalIter_zero, gistGlobalIter_zero, sub_self, norm_zero]
      exact hR_pos.le
    · exact h1
  obtain ⟨ι', _, hι', hbound⟩ := hall k3Graph (by norm_num) (by norm_num) (by norm_num)
    k3X 0 (γ := γ) (δ := 1 / 2) k3_standing_assumptions_hold.1
    k3_standing_assumptions_hold.2.2.1 k3_standing_assumptions_hold.2.2.2.1
    k3_standing_assumptions_hold.2.2.2.2.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hη_pos (fun _ _ ↦ 0) (k3Theta0 d₁)
    (k3_initWeightFrobSq_le hR_pos.le (show R ≤ 1 by dsimp only [R]; linarith [hlam0.2]))
    hball_all 0
  let ν : Measure (Fin d₁ → Fin 2) := Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure 2
  let N : (Fin d₁ → Fin 2) → Fin 2 → ℝ := fun m_t j ↦ ∑ r : Fin d₁, maskEntry m_t j r
  let S : (Fin d₁ → Fin 2) → Fin 2 → (Fin d₁ → ℝ) → ℝ :=
    fun m_t j a ↦ ∑ r : Fin d₁, maskEntry m_t j r * a r
  let c : ℝ := (2 * Real.sqrt d₁)⁻¹
  have hN_sum (m_t : Fin d₁ → Fin 2) : N m_t 0 + N m_t 1 = (d₁ : ℝ) := by
    dsimp only [N]; rw [← Finset.sum_add_distrib]
    simp [fun r : Fin d₁ ↦ by have h := sum_maskEntry m_t r; rwa [Fin.sum_univ_two] at h]
  have hN_nn (m_t j) : 0 ≤ N m_t j := Finset.sum_nonneg fun r _ ↦ maskEntry_nonneg m_t j r
  let F_lhs : (Fin d₁ → ℝ) → (Fin d₁ → Fin 2) → ℝ := fun a m_t ↦ 3 * ((c * S m_t 1 a -
    c * S m_t 0 a) ^ 2 - ((1 - η * N m_t 1 / (d₁ : ℝ)) * (c * S m_t 1 a) -
      (1 - η * N m_t 0 / (d₁ : ℝ)) * (c * S m_t 0 a)) ^ 2)
  let F_rhs : (Fin d₁ → ℝ) → (Fin d₁ → Fin 2) → ℝ :=
    fun a m_t ↦ 3 * (c * S m_t 1 a) ^ 2 + 3 * (c * S m_t 0 a) ^ 2
  have hsub0 (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin 2) (j : Fin 2) :
      subGcnPred k3Graph k3X a m_t j (k3Theta0 d₁) =
        WithLp.toLp 2 (fun _ : Fin 3 ↦ c * S m_t j a) :=
    WithLp.ofLp_injective 2 <| funext fun i ↦ subGcnPred_k3_theta0 d₁ a m_t j i
  have hF_lhs_eq (a : Fin d₁ → ℝ) (ha : ∀ r, |a r| = 1) :
      lemma5Iota k3Graph k3X 0 a η 1 (fun _ _ ↦ (0 : Fin 2)) (k3Theta0 d₁) 0 =
        (1 / 4 : ℝ) * ∫ m_t, F_lhs a m_t ∂ν := by
    rw [lemma5Iota_def]; dsimp only [m]; rw [gistGlobalIter_zero, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.isValue, (by decide : ¬((0 : Fin 2) < 0)),
      (by decide : ¬((1 : Fin 2) < 0)), (by decide : ((0 : Fin 2) < 1)),
      (by decide : ¬((1 : Fin 2) < 1)), ↓reduceIte, add_zero, zero_add,
      show (((2 : ℕ) : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) by norm_num]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun m_t ↦ ?_); dsimp only
    simp_rw [gistLocalTrajectory_zero, hsub0, show ∀ j : Fin 2, subGcnPred k3Graph k3X a m_t j
        (gistLocalTrajectory k3Graph k3X 0 a η m_t j (k3Theta0 d₁) 1) = WithLp.toLp 2
        (fun _ : Fin 3 ↦ (1 - η * N m_t j / (d₁ : ℝ)) * (c * S m_t j a)) from fun j ↦
        WithLp.ofLp_injective 2 <| funext fun i ↦ subGcnPred_k3_one_of_abs (by norm_num) ha
          hη_pos.le (by dsimp only [η]; linarith [hlam0.2]) m_t j i,
      show ∀ u v : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ u) -
        WithLp.toLp 2 (fun _ : Fin 3 ↦ v)‖ ^ 2 = 3 * (u - v) ^ 2 from
        fun u v ↦ norm_sq_constVec3 (u - v)]; dsimp only [F_lhs]; ring
  have hF_lhs_int := integrable_of_rademacher_prod_finite ν (Function.uncurry F_lhs)
  have hF_rhs_int := integrable_of_rademacher_prod_finite ν (Function.uncurry F_rhs)
  have hc_sq : c ^ 2 = (4 * (d₁ : ℝ))⁻¹ := by
    dsimp only [c]; rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlhs_lb : (3 / 16 : ℝ) * η - (3 / 16 : ℝ) * η ^ 2 ≤
      ∫ a : Fin d₁ → ℝ, lemma5Iota k3Graph k3X 0 a η 1 (fun _ _ ↦ (0 : Fin 2)) (k3Theta0 d₁) 0
        ∂initRademacherMeasure d₁ := by
    rw [integral_congr_ae ((ae_abs_eq_one_initRademacherMeasure d₁).mono hF_lhs_eq),
      integral_const_mul, integral_integral_swap hF_lhs_int]
    have hinner_lb (m_t : Fin d₁ → Fin 2) : (3 / 4 : ℝ) * η - (3 / 4 : ℝ) * η ^ 2 ≤
        ∫ a : Fin d₁ → ℝ, F_lhs a m_t ∂initRademacherMeasure d₁ := by
      dsimp only [F_lhs]; simp_rw [mul_sub (3 : ℝ)]
      rw [integral_sub (integrable_of_initRademacherMeasure _)
          (integrable_of_initRademacherMeasure _), integral_const_mul, integral_const_mul]
      dsimp only [S]; simp_rw [← mul_assoc]
      rw [integral_rademacher_lin_comb_sq m_t c c, integral_rademacher_lin_comb_sq m_t
        ((1 - η * N m_t 0 / (d₁ : ℝ)) * c) ((1 - η * N m_t 1 / (d₁ : ℝ)) * c),
        show 3 * (c ^ 2 * N m_t 1 + c ^ 2 * N m_t 0) - 3 * (((1 - η * N m_t 1 / (d₁ : ℝ)) *
            c) ^ 2 * N m_t 1 + ((1 - η * N m_t 0 / (d₁ : ℝ)) * c) ^ 2 * N m_t 0) =
          (3 * η / (2 * (d₁ : ℝ) ^ 2)) * (N m_t 0 ^ 2 + N m_t 1 ^ 2) -
            (3 * η ^ 2 / (4 * (d₁ : ℝ) ^ 3)) * (N m_t 0 ^ 3 + N m_t 1 ^ 3) by
          simp_rw [mul_pow, hc_sq]; field_simp; ring]
      linarith [mul_le_mul_of_nonneg_left (show (d₁ : ℝ) ^ 2 / 2 ≤ N m_t 0 ^ 2 + N m_t 1 ^ 2 by
          rw [← hN_sum m_t]; linarith [sq_nonneg (N m_t 0 - N m_t 1)])
        (by positivity : 0 ≤ 3 * η / (2 * (d₁ : ℝ) ^ 2)),
        mul_le_mul_of_nonneg_left (show N m_t 0 ^ 3 + N m_t 1 ^ 3 ≤ (d₁ : ℝ) ^ 3 by
          rw [← hN_sum m_t]
          nlinarith [mul_nonneg (hN_nn m_t 0) (hN_nn m_t 1), hN_nn m_t 0, hN_nn m_t 1])
        (by positivity : 0 ≤ 3 * η ^ 2 / (4 * (d₁ : ℝ) ^ 3))]
    have hint_ν := integral_mono (integrable_const _) hF_lhs_int.integral_prod_right hinner_lb
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      Function.uncurry_apply_pair] at hint_ν; linarith
  let rhs : (Fin d₁ → ℝ) → ℝ := fun a ↦ η * γ * lam0 / (2 * (m : ℝ)) * ∑ j : Fin m,
    ∑ k ∈ Finset.range ζ, ∫ m_t : Fin d₁ → Fin m, ‖(0 : EuclideanSpace ℝ (Fin 3)) -
      subGcnPred k3Graph k3X a m_t j (gistLocalTrajectory k3Graph k3X 0 a η m_t j
        (gistGlobalIter k3Graph k3X 0 a η ζ (fun _ _ ↦ (0 : Fin 2)) (k3Theta0 d₁) 0) k)‖ ^ 2 ∂ν +
      64 * η * ((m : ℝ) - 1) ^ 2 * (ζ : ℝ) * aggSquaredL11 k3Graph *
        (Fintype.card (Fin 3) : ℝ) * (3 : ℝ) / (γ * (m : ℝ) ^ 2 * (d₁ : ℝ))
  have hrhs_ub : ∫ a : Fin d₁ → ℝ, rhs a ∂initRademacherMeasure d₁ ≤
      ((9 / 2048 : ℝ) + 6912 / 1000000) * η := by
    rw [show rhs = fun a ↦ (η * γ * lam0 / (2 * (m : ℝ))) * ∫ m_t, F_rhs a m_t ∂ν +
        64 * η * ((m : ℝ) - 1) ^ 2 * (ζ : ℝ) * aggSquaredL11 k3Graph *
            (Fintype.card (Fin 3) : ℝ) * (3 : ℝ) / (γ * (m : ℝ) ^ 2 * (d₁ : ℝ)) from
      funext fun a ↦ by
        dsimp only [rhs]
        refine congrArg (· + _) (congrArg (fun z ↦ (η * γ * lam0 / (2 * (m : ℝ))) * z) ?_)
        simp only [ζ, Finset.range_one, Finset.sum_singleton, gistGlobalIter_zero,
          gistLocalTrajectory_zero, zero_sub, norm_neg, hsub0, norm_sq_constVec3, m,
          Fin.sum_univ_two, ← integral_add Integrable.of_finite Integrable.of_finite]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [F_rhs]; ring),
      integral_add (integrable_of_initRademacherMeasure _)
        (integrable_of_initRademacherMeasure _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_integral_swap hF_rhs_int]
    have hinner_rhs (m_t : Fin d₁ → Fin 2) :
        ∫ a : Fin d₁ → ℝ, F_rhs a m_t ∂initRademacherMeasure d₁ = 3 / 4 := by
      rw [show (fun a : Fin d₁ → ℝ ↦ F_rhs a m_t) = fun a ↦ 3 * (c * S m_t 1 a - 0 * S m_t 0 a) ^
          2 + 3 * (0 * S m_t 1 a - c * S m_t 0 a) ^ 2 by funext a; dsimp only [F_rhs]; ring,
        integral_add (integrable_of_initRademacherMeasure _)
          (integrable_of_initRademacherMeasure _), integral_const_mul, integral_const_mul]
      dsimp only [S]; rw [integral_rademacher_lin_comb_sq m_t 0 c,
        integral_rademacher_lin_comb_sq m_t c 0]
      simp only [zero_pow two_ne_zero, zero_mul, add_zero, zero_add, hc_sq]
      rw [show 3 * ((4 * (d₁ : ℝ))⁻¹ * ∑ r, maskEntry m_t 1 r) + 3 * ((4 * (d₁ : ℝ))⁻¹ *
          ∑ r, maskEntry m_t 0 r) = 3 * (4 * (d₁ : ℝ))⁻¹ * (N m_t 0 + N m_t 1) by
        dsimp only [N]; ring, hN_sum m_t]; norm_num [d₁]
    simp_rw [hinner_rhs, integral_const, probReal_univ, smul_eq_mul, one_mul,
      aggSquaredL11_k3Graph, show (Fintype.card (Fin 3) : ℝ) = 3 by simp]
    dsimp only [d₁, m, ζ, γ]; nlinarith [hlam0.2, hη_pos]
  have hbound' : ∀ a : Fin d₁ → ℝ, (∀ r, |a r| = 1) →
      lemma5Iota k3Graph k3X 0 a η 1 (fun _ _ ↦ (0 : Fin 2)) (k3Theta0 d₁) 0 ≤
        rhs a + ι' a :=
    fun a ha ↦ (hbound a ha).trans_eq (by dsimp only [rhs, ζ, lam0, ν, m]; simp)
  have h1 := integral_mono_ae (integrable_of_initRademacherMeasure _)
    (integrable_of_initRademacherMeasure _)
    ((ae_abs_eq_one_initRademacherMeasure d₁).mono hbound')
  rw [integral_add (integrable_of_initRademacherMeasure _)
    (integrable_of_initRademacherMeasure _), hι', add_zero] at h1
  nlinarith [hlhs_lb.trans (h1.trans hrhs_ub), show η < 1 / 10 by dsimp [η]; linarith [hlam0.2]]

end Erratum5

end Papers.arxiv_2102_10424

end
