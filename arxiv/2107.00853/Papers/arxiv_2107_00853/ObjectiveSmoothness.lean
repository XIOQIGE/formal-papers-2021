module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2107_00853.ParametricPrecoding

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness and Continuity of the Parametric Sum-SE Objective

Formalization of `ContDiff ℝ ⊤` smoothness of the matrix inverse, unnormalized and per-antenna
normalized parametric RZF precoders (`\eqref{Diff RZF}`), per-user and block-diagonal MMSE receive
detectors (`\eqref{MMSE_1}`), and the composite sum spectral efficiency objective `optObjective`
(together with global continuity on the positive orthant across antenna-power ties and reduced-SVD
specializations), following Section 2.3.3 (lines 841–855) of Bobrov, Chinyaev, Kuznetsov, Lu,
Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Matrix inverse and parametric RZF smoothness**:
  `Papers.arxiv_2107_00853.contDiffAt_matrix_inv_of_isUnit`,
  `Papers.arxiv_2107_00853.contDiffAt_paramUnnormRZF`,
  `Papers.arxiv_2107_00853.contDiffOn_paramUnnormRZF`,
  `Papers.arxiv_2107_00853.contDiffAt_paramRZF_of_unique_max`.
- **MMSE detector and sum-SE smoothness**:
  `Papers.arxiv_2107_00853.contDiff_userMMSEDetector`,
  `Papers.arxiv_2107_00853.contDiff_mmseDetector`,
  `Papers.arxiv_2107_00853.contDiffAt_sumSE_mmse`.
- **Composite sum-SE objective**:
  `Papers.arxiv_2107_00853.optObjective` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.contDiffAt_optObjective`,
  `Papers.arxiv_2107_00853.continuousOn_optObjective`,
  `Papers.arxiv_2107_00853.contDiffAt_optObjective_of_isUserReducedSVD`,
  `Papers.arxiv_2107_00853.continuousOn_optObjective_of_isUserReducedSVD`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.3.3 (lines 783–855):
- Composite sum-SE objective (`J^{SE}`, line 790): `optObjective`.
- Smoothness of the optimization pipeline (lines 850–855): `contDiffAt_matrix_inv_of_isUnit`,
  `contDiffAt_paramUnnormRZF`, `contDiffOn_paramUnnormRZF`, `contDiff_userMMSEDetector`,
  `contDiff_mmseDetector`, `contDiffAt_paramRZF_of_unique_max`, `contDiffAt_sumSE_mmse`,
  `contDiffAt_optObjective`, `continuousOn_optObjective`,
  `contDiffAt_optObjective_of_isUserReducedSVD`, and
  `continuousOn_optObjective_of_isUserReducedSVD`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Smoothness (`ContDiff ℝ ⊤`) of the Optimization Pipeline -/

section Smoothness

private noncomputable def matrixEntryCLM (m n : Type*) [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun A ↦ (one_mul (‖A‖)).symm ▸ Matrix.norm_apply_le_frobenius_norm A i j)

private def matrixSingleLM (m n : Type*) [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    ℂ →ₗ[ℝ] Matrix m n ℂ where
  toFun c := Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then c else 0
  map_add' a b := Matrix.ext fun i' j' ↦ by
    simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' r a := Matrix.ext fun i' j' ↦ by
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private lemma matrixSingleLM_apply (m n : Type*) [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (c : ℂ) (i' : m) (j' : n) :
    matrixSingleLM m n i j c i' j' = if i' = i ∧ j' = j then c else 0 := rfl

private noncomputable def matrixSingleCLM (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) : ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.mkContinuous (matrixSingleLM m n i j) 1
    (fun c ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp only [matrixSingleLM_apply]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hi'])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [Complex.normSq_eq_norm_sq])

private lemma matrixSingleCLM_apply (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (c : ℂ) (i' : m) (j' : n) :
    matrixSingleCLM m n i j c i' j' = if i' = i ∧ j' = j then c else 0 := rfl

private lemma matrix_eq_sum_singleCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    A = ∑ i : m, ∑ j : n, matrixSingleCLM m n i j (A i j) := by
  ext i' j'
  simp_rw [Matrix.sum_apply, matrixSingleCLM_apply]
  rw [Finset.sum_eq_single i' (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm])
    (fun hi' ↦ absurd (Finset.mem_univ i') hi'),
    Finset.sum_eq_single j' (fun j _ hj ↦ by simp [hj.symm])
    (fun hj' ↦ absurd (Finset.mem_univ j') hj')]
  simp

private lemma contDiffAt_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n] {k : WithTop ℕ∞} {M : E → Matrix m n ℂ} {x : E} :
    ContDiffAt ℝ k M x ↔ ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x := by
  constructor
  · intro hM i j; exact (matrixEntryCLM m n i j).contDiff.contDiffAt.comp x hM
  · intro hEntry; classical
    have hEq : M = fun y ↦ ∑ i : m, ∑ j : n, matrixSingleCLM m n i j (M y i j) :=
      funext fun y ↦ matrix_eq_sum_singleCLM (M y)
    rw [hEq]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (matrixSingleCLM m n i j).contDiff.contDiffAt.comp x (hEntry i j)

private lemma contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n] {k : WithTop ℕ∞} {M : E → Matrix m n ℂ} :
    ContDiff ℝ k M ↔ ∀ i j, ContDiff ℝ k (fun y ↦ M y i j) := by
  simp only [contDiff_iff_contDiffAt, contDiffAt_matrix_iff]
  exact ⟨fun h i j x ↦ h x i j, fun h x i j ↦ h i j x⟩

private lemma contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : WithTop ℕ∞}
    {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ} {x : E}
    (hA : ContDiffAt ℝ k A x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y ↦ A y * B y) x := by
  have hA' := contDiffAt_matrix_iff.mp hA; have hB' := contDiffAt_matrix_iff.mp hB
  rw [contDiffAt_matrix_iff]; intro i j; simp_rw [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ ↦ (hA' i r).mul (hB' r j)

private lemma contDiffAt_matrix_conjTranspose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n] {k : WithTop ℕ∞}
    {A : E → Matrix m n ℂ} {x : E} (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y)ᴴ) x := by
  have hA' := contDiffAt_matrix_iff.mp hA
  rw [contDiffAt_matrix_iff]; intro i j
  exact Complex.conjCLE.contDiff.contDiffAt.comp x (hA' j i)

private lemma contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {M : E → Matrix ι ι ℂ} {x : E}
    (hM : ContDiffAt ℝ k M x) : ContDiffAt ℝ k (fun y ↦ (M y).det) x := by
  have hEntry := contDiffAt_matrix_iff.mp hM
  simp_rw [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ ↦ ?_
  have hSign : (fun y : E ↦ Equiv.Perm.sign σ • ∏ i : ι, M y (σ i) i) =
      fun y : E ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M y (σ i) i := by
    ext y; simp [Units.smul_def]
  rw [hSign]
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hEntry (σ i) i)

private lemma contDiffAt_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {M : E → Matrix ι ι ℂ} {x : E}
    (hM : ContDiffAt ℝ k M x) : ContDiffAt ℝ k (fun y ↦ (M y).adjugate) x := by
  have hEntry := contDiffAt_matrix_iff.mp hM
  rw [contDiffAt_matrix_iff]; intro i j; simp_rw [Matrix.adjugate_apply]
  refine contDiffAt_matrix_det (contDiffAt_matrix_iff.mpr fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hr]; exact hEntry r c

/-- If `M : E → Matrix ι ι ℂ` is `ContDiffAt ℝ n` at `x` and `M x` is invertible (`IsUnit`),
then `fun y ↦ (M y)⁻¹` is `ContDiffAt ℝ n` at `x`. -/
theorem contDiffAt_matrix_inv_of_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞} {M : E → Matrix ι ι ℂ} {x : E}
    (hM : ContDiffAt ℝ n M x) (hx : IsUnit (M x)) : ContDiffAt ℝ n (fun y ↦ (M y)⁻¹) x := by
  have hDet : ContDiffAt ℝ n (fun y ↦ (M y).det) x := contDiffAt_matrix_det hM
  have hAdj := contDiffAt_matrix_iff.mp (contDiffAt_matrix_adjugate hM)
  have hInvDet := hDet.inv ((Matrix.isUnit_iff_isUnit_det (M x)).mp hx).ne_zero
  rw [contDiffAt_matrix_iff]; intro i j
  have hEntry : (fun y ↦ (M y)⁻¹ i j) = fun y ↦ ((M y).det)⁻¹ * (M y).adjugate i j := by
    ext y; rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  rw [hEntry]; exact hInvDet.mul (hAdj i j)

private lemma contDiff_paramRZFGram {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) :
    ContDiff ℝ ⊤ (fun r : ιL → ℝ ↦ V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ)) := by
  rw [contDiff_matrix_iff]; intro i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := ιL) (φ := fun _ ↦ ℝ) i).contDiff)
  · simp only [hij, ↓reduceIte, add_zero]; exact contDiff_const

/-- Unnormalized parametric RZF `paramUnnormRZF V` is `ContDiffAt ℝ ⊤` at any strictly positive
regularization vector `r₀` (`∀ l, 0 < r₀ l`). -/
theorem contDiffAt_paramUnnormRZF {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) {r₀ : ιL → ℝ} (hr₀ : ∀ l, 0 < r₀ l) :
    ContDiffAt ℝ ⊤ (paramUnnormRZF V) r₀ := by
  have hInv := contDiffAt_matrix_inv_of_isUnit (contDiff_paramRZFGram V).contDiffAt
    (isUnit_paramRZFGram V hr₀)
  change ContDiffAt ℝ ⊤
    (fun r : ιL → ℝ ↦ Vᴴ * (V * Vᴴ + Matrix.diagonal fun l ↦ (r l : ℂ))⁻¹) r₀
  exact contDiffAt_matrix_mul contDiffAt_const hInv

/-- Unnormalized parametric RZF `paramUnnormRZF V` is `ContDiffOn ℝ ⊤` on the positive orthant
`{r : ιL → ℝ | ∀ l, 0 < r l}`. -/
theorem contDiffOn_paramUnnormRZF {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (V : Matrix ιL (Fin T) ℂ) : ContDiffOn ℝ ⊤ (paramUnnormRZF V) {r : ιL → ℝ | ∀ l, 0 < r l} :=
  fun _ hr ↦ (contDiffAt_paramUnnormRZF V hr).contDiffWithinAt

/-- For `σ ≠ 0`, `userMMSEDetector` is `ContDiff ℝ ⊤` everywhere on pairs `(Hk, Wk)`. -/
theorem contDiff_userMMSEDetector {r l T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiff ℝ ⊤
      (fun p : Matrix (Fin r) (Fin T) ℂ × Matrix (Fin T) (Fin l) ℂ ↦
        userMMSEDetector p.1 p.2 σ) := by
  rw [contDiff_iff_contDiffAt]; intro p
  have hProd := contDiffAt_matrix_mul (k := ⊤)
    (ContinuousLinearMap.fst ℝ (Matrix (Fin r) (Fin T) ℂ)
      (Matrix (Fin T) (Fin l) ℂ)).contDiff.contDiffAt
    (ContinuousLinearMap.snd ℝ (Matrix (Fin r) (Fin T) ℂ)
      (Matrix (Fin T) (Fin l) ℂ)).contDiff.contDiffAt (x := p)
  have hAdj := contDiffAt_matrix_conjTranspose hProd
  have hGram := (contDiffAt_matrix_mul hProd hAdj).add
    (contDiffAt_const (c := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)))
  have hInv := contDiffAt_matrix_inv_of_isUnit hGram (isUnit_mmseGram p.1 p.2 hσ)
  change ContDiffAt ℝ ⊤ (fun q : Matrix (Fin r) (Fin T) ℂ × Matrix (Fin T) (Fin l) ℂ ↦
    (q.1 * q.2)ᴴ * (q.1 * q.2 * (q.1 * q.2)ᴴ +
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))⁻¹) p
  exact contDiffAt_matrix_mul hAdj hInv

/-- For `σ ≠ 0`, global `mmseDetector H · σ` is `ContDiff ℝ ⊤` everywhere as a function of the
precoding matrix `W`. -/
theorem contDiff_mmseDetector {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiff ℝ ⊤ (fun W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ ↦ mmseDetector H W σ) := by
  rw [contDiff_matrix_iff]; intro ⟨k₁, l₁⟩ ⟨k₂, r₂⟩
  obtain rfl | hk := eq_or_ne k₁ k₂
  · simp only [mmseDetector_apply_eq]
    have hExt : ContDiff ℝ ⊤
        (fun W : Matrix (Fin T) (Σ k, Fin (L k)) ℂ ↦ extractUserPrecoder W k₁) := by
      rw [contDiff_matrix_iff]; intro t l
      exact (matrixEntryCLM (Fin T) (Σ k, Fin (L k)) t ⟨k₁, l⟩).contDiff
    exact (matrixEntryCLM (Fin (L k₁)) (Fin (R k₁)) l₁ r₂).contDiff.comp
      ((contDiff_userMMSEDetector (r := R k₁) (l := L k₁) (T := T) hσ).comp
        (contDiff_const.prodMk hExt))
  · simp only [mmseDetector_apply_ne _ _ _ _ _ hk]; exact contDiff_const

private lemma ContDiffAt.complex_normSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y ↦ Complex.normSq (f y)) x := by
  have hEq : (fun y ↦ Complex.normSq (f y)) =
      fun y ↦ (Complex.reCLM (f y)) ^ 2 + (Complex.imCLM (f y)) ^ 2 := by
    ext y; simp [Complex.normSq_apply, sq]
  rw [hEq]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp x hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp x hf).pow 2)

private lemma contDiffAt_antennaPowerSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} {ιL : Type*} [Fintype ιL] {n : WithTop ℕ∞}
    {W : E → Matrix (Fin T) ιL ℂ} {x : E} (hW : ContDiffAt ℝ n W x) (t : Fin T) :
    ContDiffAt ℝ n (fun y ↦ antennaPowerSq (W y) t) x := by
  have hEntry := (contDiffAt_matrix_iff (k := n) (M := W) (x := x)).mp hW
  simp_rw [antennaPowerSq_apply]
  exact ContDiffAt.sum fun l _ ↦ ContDiffAt.complex_normSq (hEntry t l)

/-- Per-antenna normalized parametric RZF `paramRZF V · P` is `ContDiffAt ℝ ⊤` at `r₀` whenever
`∀ l, 0 < r₀ l`, `V ≠ 0`, and a unique transmit antenna `t₀ : Fin T` strictly maximizes
`antennaPowerSq (paramUnnormRZF V r₀)`. -/
theorem contDiffAt_paramRZF_of_unique_max {T : ℕ} [NeZero T] {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] (V : Matrix ιL (Fin T) ℂ) {r₀ : ιL → ℝ} (hr₀ : ∀ l, 0 < r₀ l)
    (hV : V ≠ 0) {t₀ : Fin T}
    (ht₀ : ∀ t : Fin T, t ≠ t₀ →
      antennaPowerSq (paramUnnormRZF V r₀) t < antennaPowerSq (paramUnnormRZF V r₀) t₀)
    (P : ℝ) : ContDiffAt ℝ ⊤ (fun r ↦ paramRZF V r P) r₀ := by
  have hW₀ := contDiffAt_paramUnnormRZF V hr₀
  have hPow : ∀ t : Fin T, ContDiffAt ℝ ⊤ (fun r ↦ antennaPowerSq (paramUnnormRZF V r) t) r₀ :=
    fun t ↦ contDiffAt_antennaPowerSq hW₀ t
  have hEvLe : ∀ᶠ r in nhds r₀, ∀ t : Fin T,
      antennaPowerSq (paramUnnormRZF V r) t ≤ antennaPowerSq (paramUnnormRZF V r) t₀ := by
    rw [Filter.eventually_all]; intro t; obtain rfl | hne := eq_or_ne t t₀
    · exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · exact ((hPow t).continuousAt.eventually_lt (hPow t₀).continuousAt (ht₀ t hne)).mono
        fun _ h ↦ h.le
  have hEvMax : ∀ᶠ r in nhds r₀,
      maxAntennaPowerSq (paramUnnormRZF V r) = antennaPowerSq (paramUnnormRZF V r) t₀ := by
    filter_upwards [hEvLe] with r hr; rw [maxAntennaPowerSq_def]
    exact le_antisymm (Finset.sup'_le _ _ fun t _ ↦ hr t) (Finset.le_sup' _ (Finset.mem_univ t₀))
  have ht₀_pos : 0 < antennaPowerSq (paramUnnormRZF V r₀) t₀ := by
    rw [← Filter.EventuallyEq.eq_of_nhds hEvMax]
    exact (maxAntennaPowerSq_pos_iff _).mpr ((paramUnnormRZF_ne_zero_iff V hr₀).mpr hV)
  have hScaleSmooth : ContDiffAt ℝ ⊤
      (fun r ↦ Real.sqrt (P / (T : ℝ)) / Real.sqrt (antennaPowerSq (paramUnnormRZF V r) t₀)) r₀ :=
    contDiffAt_const.div ((hPow t₀).sqrt ht₀_pos.ne') (Real.sqrt_pos.mpr ht₀_pos).ne'
  have hScaleEv : (fun r ↦ perAntennaScale (paramUnnormRZF V r) P) =ᶠ[nhds r₀]
      fun r ↦ Real.sqrt (P / (T : ℝ)) / Real.sqrt (antennaPowerSq (paramUnnormRZF V r) t₀) := by
    filter_upwards [hEvMax] with r hr
    rw [perAntennaScale_def, hr]
  have hScale : ContDiffAt ℝ ⊤ (fun r ↦ perAntennaScale (paramUnnormRZF V r) P) r₀ :=
    hScaleSmooth.congr_of_eventuallyEq hScaleEv
  have hW₀_entry := contDiffAt_matrix_iff.mp hW₀
  rw [contDiffAt_matrix_iff]; intro t l
  have hEntry : (fun r ↦ paramRZF V r P t l) =
      fun r ↦ Complex.ofRealCLM (perAntennaScale (paramUnnormRZF V r) P) *
        paramUnnormRZF V r t l := rfl
  rw [hEntry]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r₀ hScale).mul (hW₀_entry t l)

private lemma contDiffAt_symbolSINR_mmse {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) {W₀ : Matrix (Fin T) (Σ k, Fin (L k)) ℂ}
    {σ : ℝ} (hσ : σ ≠ 0) (k : Fin K) (l : Fin (L k))
    (hSig : H k *ᵥ (fun t ↦ W₀ t ⟨k, l⟩) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun W ↦ symbolSINR W (H k)
        (extractUserDetector (mmseDetector H W σ) k l) σ ⟨k, l⟩) W₀ ∧
      0 < symbolSINR W₀ (H k) (extractUserDetector (mmseDetector H W₀ σ) k l) σ ⟨k, l⟩ := by
  have hGEntry := contDiffAt_matrix_iff.mp ((contDiff_mmseDetector H hσ).contDiffAt (x := W₀))
  have hWEntry := contDiffAt_matrix_iff.mp (contDiffAt_id (𝕜 := ℝ) (n := ⊤) (x := W₀))
  have hDot : ∀ i : Σ k', Fin (L k'), ContDiffAt ℝ ⊤ (fun W ↦
      extractUserDetector (mmseDetector H W σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W t i)) W₀ := by
    intro i
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, extractUserDetector_apply]
    exact ContDiffAt.sum fun r _ ↦ (hGEntry ⟨k, l⟩ ⟨k, r⟩).mul
      (ContDiffAt.sum fun t _ ↦ contDiffAt_const.mul (hWEntry t i))
  have hNum := ContDiffAt.complex_normSq (hDot ⟨k, l⟩)
  have hDenom : ContDiffAt ℝ ⊤ (fun W ↦ (∑ i ∈ Finset.univ.erase ⟨k, l⟩, Complex.normSq
      (extractUserDetector (mmseDetector H W σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W t i))) +
      σ ^ 2 * ∑ j : Fin (R k), Complex.normSq (extractUserDetector (mmseDetector H W σ) k l j))
      W₀ := by
    refine (ContDiffAt.sum fun i _ ↦ ContDiffAt.complex_normSq (hDot i)).add ?_
    refine contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ ?_)
    exact ContDiffAt.complex_normSq (hGEntry ⟨k, l⟩ ⟨k, j⟩)
  have hSigDot_re : (0 : ℝ) <
      (extractUserDetector (mmseDetector H W₀ σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W₀ t ⟨k, l⟩)).re := by
    rw [extractUserDetector_mmseDetector]
    exact userMMSEDetector_signal_pos (H k) (extractUserPrecoder W₀ k) hσ l hSig
  have hSigDot_ne :
      extractUserDetector (mmseDetector H W₀ σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W₀ t ⟨k, l⟩) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hSigDot_re; exact lt_irrefl 0 hSigDot_re
  have hg_ne : extractUserDetector (mmseDetector H W₀ σ) k l ≠ 0 := by
    intro h0; apply hSigDot_ne; rw [h0, zero_dotProduct]
  have hNoise_pos : 0 < σ ^ 2 * ∑ j : Fin (R k),
      Complex.normSq (extractUserDetector (mmseDetector H W₀ σ) k l j) := by
    have hSum_pos : 0 < ∑ j : Fin (R k),
        Complex.normSq (extractUserDetector (mmseDetector H W₀ σ) k l j) := by
      by_contra hle; push Not at hle
      have h0 : (∑ j : Fin (R k),
          Complex.normSq (extractUserDetector (mmseDetector H W₀ σ) k l j)) = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at h0
      apply hg_ne; ext j; exact Complex.normSq_eq_zero.mp (h0 j (Finset.mem_univ j))
    exact mul_pos (sq_pos_of_ne_zero hσ) hSum_pos
  have hDenom_pos : 0 < (∑ i ∈ Finset.univ.erase ⟨k, l⟩, Complex.normSq
      (extractUserDetector (mmseDetector H W₀ σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W₀ t i))) +
      σ ^ 2 * ∑ j : Fin (R k), Complex.normSq (extractUserDetector (mmseDetector H W₀ σ) k l j) :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) hNoise_pos
  have hNum_pos : 0 < Complex.normSq
      (extractUserDetector (mmseDetector H W₀ σ) k l ⬝ᵥ (H k *ᵥ fun t ↦ W₀ t ⟨k, l⟩)) :=
    Complex.normSq_pos.mpr hSigDot_ne
  simp_rw [symbolSINR_apply]
  exact ⟨hNum.div hDenom hDenom_pos.ne', div_pos hNum_pos hDenom_pos⟩

/-- Under nonvanishing noise (`σ ≠ 0`) and nonvanishing per-stream received signal vectors
`H k *ᵥ (fun t ↦ W₀ t ⟨k, l⟩) ≠ 0`, the sum spectral efficiency under MMSE detection is
`ContDiffAt ℝ ⊤` at `W₀`. -/
theorem contDiffAt_sumSE_mmse {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) {W₀ : Matrix (Fin T) (Σ k, Fin (L k)) ℂ}
    {σ : ℝ} (hσ : σ ≠ 0) (hSig : ∀ k (l : Fin (L k)), H k *ᵥ (fun t ↦ W₀ t ⟨k, l⟩) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun W ↦ sumSE W H (extractUserDetector (mmseDetector H W σ)) σ) W₀ := by
  simp_rw [sumSE_apply, userSE_apply, shannonSE_apply, Real.logb, effSINR_apply]
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hStream := fun l : Fin (L k) ↦ contDiffAt_symbolSINR_mmse H hσ k l (hSig k l)
  have hProdSmooth : ContDiffAt ℝ ⊤ (fun W ↦ ∏ l : Fin (L k),
      symbolSINR W (H k) (extractUserDetector (mmseDetector H W σ) k l) σ ⟨k, l⟩) W₀ :=
    contDiffAt_prod fun l _ ↦ (hStream l).1
  have hProdPos : 0 < ∏ l : Fin (L k),
      symbolSINR W₀ (H k) (extractUserDetector (mmseDetector H W₀ σ) k l) σ ⟨k, l⟩ :=
    Finset.prod_pos fun l _ ↦ (hStream l).2
  have hEffSmooth : ContDiffAt ℝ ⊤ (fun W ↦ (∏ l : Fin (L k),
      symbolSINR W (H k) (extractUserDetector (mmseDetector H W σ) k l) σ ⟨k, l⟩) ^
        ((L k : ℝ)⁻¹)) W₀ := hProdSmooth.rpow_const_of_ne hProdPos.ne'
  have hOnePlusPos : 0 < 1 + (∏ l : Fin (L k),
      symbolSINR W₀ (H k) (extractUserDetector (mmseDetector H W₀ σ) k l) σ ⟨k, l⟩) ^
        ((L k : ℝ)⁻¹) := by
    have hNonneg := Real.rpow_nonneg hProdPos.le ((L k : ℝ)⁻¹)
    linarith
  have hLogSmooth : ContDiffAt ℝ ⊤ (fun W ↦ Real.log (1 + (∏ l : Fin (L k),
      symbolSINR W (H k) (extractUserDetector (mmseDetector H W σ) k l) σ ⟨k, l⟩) ^
        ((L k : ℝ)⁻¹))) W₀ := (contDiffAt_const.add hEffSmooth).log hOnePlusPos.ne'
  exact contDiffAt_const.mul (hLogSmooth.div_const (Real.log 2))

/-- Composite sum spectral efficiency objective
`J^{SE}(r) = sumSE (paramRZF V r P) H (mmseDetector H (paramRZF V r P) σ) σ`
for Algorithm 1. -/
noncomputable def optObjective {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ) (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (σ P : ℝ) (r : (Σ k, Fin (L k)) → ℝ) : ℝ :=
  sumSE (paramRZF V r P) H (extractUserDetector (mmseDetector H (paramRZF V r P) σ)) σ

/-- Definitional equality for `optObjective`. -/
theorem optObjective_def {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ) (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (σ P : ℝ) (r : (Σ k, Fin (L k)) → ℝ) : optObjective V H σ P r =
      sumSE (paramRZF V r P) H (extractUserDetector (mmseDetector H (paramRZF V r P) σ)) σ := rfl

/-- Evaluation of `optObjective`. -/
@[simp, grind =]
theorem optObjective_apply {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ) (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (σ P : ℝ) (r : (Σ k, Fin (L k)) → ℝ) : optObjective V H σ P r =
      sumSE (paramRZF V r P) H (extractUserDetector (mmseDetector H (paramRZF V r P) σ)) σ := rfl

/-- Composite smoothness of `optObjective V H σ P` at `r₀`: under `∀ kl, 0 < r₀ kl`, `V ≠ 0`,
a unique transmit antenna `t₀` strictly maximizing row power of `paramUnnormRZF V r₀`, `σ ≠ 0`,
and nonvanishing per-stream received signal vectors at `r₀`, `optObjective V H σ P` is
`ContDiffAt ℝ ⊤` at `r₀`. -/
theorem contDiffAt_optObjective {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ) (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (σ P : ℝ) {r₀ : (Σ k, Fin (L k)) → ℝ} (hr₀ : ∀ kl, 0 < r₀ kl) (hV : V ≠ 0) {t₀ : Fin T}
    (ht₀ : ∀ t : Fin T, t ≠ t₀ →
      antennaPowerSq (paramUnnormRZF V r₀) t < antennaPowerSq (paramUnnormRZF V r₀) t₀)
    (hσ : σ ≠ 0) (hSig : ∀ k (l : Fin (L k)), H k *ᵥ (fun t ↦ paramRZF V r₀ P t ⟨k, l⟩) ≠ 0) :
    ContDiffAt ℝ ⊤ (optObjective V H σ P) r₀ := by
  have hW := contDiffAt_paramRZF_of_unique_max V hr₀ hV ht₀ P
  have hSE := contDiffAt_sumSE_mmse H hσ hSig
  change ContDiffAt ℝ ⊤
    ((fun W ↦ sumSE W H (extractUserDetector (mmseDetector H W σ)) σ) ∘
      fun r ↦ paramRZF V r P) r₀
  exact hSE.comp r₀ hW

/-- When `V ≠ 0`, `σ ≠ 0`, and per-stream received signal vectors do not vanish on the positive
orthant `{r | ∀ kl, 0 < r kl}`, `optObjective V H σ P` is continuous on `{r | ∀ kl, 0 < r kl}`
(even across antenna-power ties). -/
theorem continuousOn_optObjective {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ) (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ)
    (σ P : ℝ) (hV : V ≠ 0) (hσ : σ ≠ 0) (hSig : ∀ r, (∀ kl, 0 < r kl) →
      ∀ k (l : Fin (L k)), H k *ᵥ (fun t ↦ paramRZF V r P t ⟨k, l⟩) ≠ 0) :
    ContinuousOn (optObjective V H σ P) {r : (Σ k, Fin (L k)) → ℝ | ∀ kl, 0 < r kl} := by
  let U : Set ((Σ k, Fin (L k)) → ℝ) := {r | ∀ kl, 0 < r kl}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ kl : Σ k, Fin (L k), {r : (Σ k, Fin (L k)) → ℝ | 0 < r kl} := by
      ext r; simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun kl ↦ isOpen_Ioi.preimage (continuous_apply kl)
  have hW₀ : ContinuousOn (paramUnnormRZF V) U := (contDiffOn_paramUnnormRZF V).continuousOn
  have hMaxCont : ContinuousOn (fun r ↦ maxAntennaPowerSq (paramUnnormRZF V r)) U := by
    have hSup : ContinuousOn (Finset.univ.sup' Finset.univ_nonempty
        fun t : Fin T ↦ fun r ↦ antennaPowerSq (paramUnnormRZF V r) t) U :=
      ContinuousOn.finset_sup' Finset.univ_nonempty fun t _ _ hr ↦
        (contDiffAt_antennaPowerSq (contDiffAt_paramUnnormRZF V hr)
          t).continuousAt.continuousWithinAt
    have hEq : (Finset.univ.sup' Finset.univ_nonempty
        fun t : Fin T ↦ fun r ↦ antennaPowerSq (paramUnnormRZF V r) t) =
        fun r ↦ maxAntennaPowerSq (paramUnnormRZF V r) := by
      ext r; rw [maxAntennaPowerSq_def]; simp only [Finset.sup'_apply]
    exact hEq ▸ hSup
  have hScaleCont : ContinuousOn (fun r ↦ perAntennaScale (paramUnnormRZF V r) P) U := by
    simp_rw [perAntennaScale_def]
    refine continuousOn_const.div (hMaxCont.sqrt) fun r hr ↦ ?_
    have hPos : 0 < maxAntennaPowerSq (paramUnnormRZF V r) :=
      (maxAntennaPowerSq_pos_iff _).mpr ((paramUnnormRZF_ne_zero_iff V hr).mpr hV)
    exact (Real.sqrt_pos.mpr hPos).ne'
  have hWCont : ContinuousOn (fun r ↦ paramRZF V r P) U := by
    rw [hU_open.continuousOn_iff]
    intro r hr
    have hScaleAt : ContinuousAt (fun r ↦ perAntennaScale (paramUnnormRZF V r) P) r :=
      hU_open.continuousOn_iff.mp hScaleCont hr
    have hW₀At : ContinuousAt (paramUnnormRZF V) r := hU_open.continuousOn_iff.mp hW₀ hr
    have hSmul : (fun x ↦ paramRZF V x P) =
        fun x ↦ (perAntennaScale (paramUnnormRZF V x) P : ℂ) • paramUnnormRZF V x := by
      ext x t kl; rfl
    rw [hSmul]
    exact (Complex.continuous_ofReal.continuousAt.comp hScaleAt).smul hW₀At
  intro r hr
  have hSE : ContinuousAt
      (fun W ↦ sumSE W H (extractUserDetector (mmseDetector H W σ)) σ) (paramRZF V r P) :=
    (contDiffAt_sumSE_mmse H hσ (hSig r hr)).continuousAt
  exact hSE.comp_continuousWithinAt (f := fun x ↦ paramRZF V x P) (hWCont r hr)

/-- Composite smoothness of `optObjective (truncRightSing V hLR) H σ P` at `r₀` directly from
per-user reduced SVD `IsUserReducedSVD`, `0 < totalAntennas L`, nonzero active singular values,
positive regularization `∀ kl, 0 < r₀ kl`, a unique max-power transmit antenna `t₀`, `σ ≠ 0`, and
`0 < P`. -/
theorem contDiffAt_optObjective_of_isUserReducedSVD {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : 0 < totalAntennas L)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0)
    {r₀ : (Σ k, Fin (L k)) → ℝ} (hr₀ : ∀ kl, 0 < r₀ kl) {t₀ : Fin T}
    (ht₀ : ∀ t : Fin T, t ≠ t₀ →
      antennaPowerSq (paramUnnormRZF (truncRightSing V hLR) r₀) t <
        antennaPowerSq (paramUnnormRZF (truncRightSing V hLR) r₀) t₀)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P) :
    ContDiffAt ℝ ⊤ (optObjective (truncRightSing V hLR) H σ P) r₀ := by
  have hNe : Nonempty (Σ k, Fin (L k)) :=
    Fintype.card_pos_iff.mp (by rw [card_sigma_fin]; exact hL)
  exact contDiffAt_optObjective (truncRightSing V hLR) H σ P hr₀
    (truncRightSing_ne_zero hLR hSVD hNe) ht₀ hσ
    (svd_channel_mulVec_paramRZF_ne_zero hLR hSVD hs hr₀ hP)

/-- Global continuity of `optObjective (truncRightSing V hLR) H σ P` on the positive orthant
`{r | ∀ kl, 0 < r kl}` directly from per-user reduced SVD `IsUserReducedSVD`,
`0 < totalAntennas L`, nonzero active singular values, `σ ≠ 0`, and `0 < P`. -/
theorem continuousOn_optObjective_of_isUserReducedSVD {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (hL : 0 < totalAntennas L)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P) :
    ContinuousOn (optObjective (truncRightSing V hLR) H σ P)
      {r : (Σ k, Fin (L k)) → ℝ | ∀ kl, 0 < r kl} := by
  have hNe : Nonempty (Σ k, Fin (L k)) :=
    Fintype.card_pos_iff.mp (by rw [card_sigma_fin]; exact hL)
  exact continuousOn_optObjective (truncRightSing V hLR) H σ P
    (truncRightSing_ne_zero hLR hSVD hNe) hσ
    fun _ hr ↦ svd_channel_mulVec_paramRZF_ne_zero hLR hSVD hs hr hP

end Smoothness

end Papers.arxiv_2107_00853
