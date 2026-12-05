module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12989.Lyapunov

/-!
# Running Averages and Feasibility Residual Bounds (`lemma:feasibility`, `(29)`–`(31)`)

Formalizes the weighted seminorm `‖a‖_M = √⟪a, M a⟫`, the running averages `\bar{y}(k)` and
`\bar{x}(k)`, convexity averages on `dom(h)`, and Lemma 4 (`lemma:feasibility`, `(29)`–`(31)`,
`nonseparable_JL08_arxiv.tex:657-666,1023-1053`) of Wu, Wang, and Lu (`arXiv:2102.12989`).

## Main declarations

- `Papers.«arxiv-2102.12989».quadNorm`,
  `Papers.«arxiv-2102.12989».quadNorm_add_le`,
  `Papers.«arxiv-2102.12989».quadNorm_sub_le`.
- `Papers.«arxiv-2102.12989».yBar`,
  `Papers.«arxiv-2102.12989».xBar`,
  `Papers.«arxiv-2102.12989».tBar`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.yBar_mem_liftDom`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.liftObjReal_yBar_le`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.liftG_yBar_le_div`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.kronOnesT_denseB_yBar_sub_denseC`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.norm_sparseB_yBar_sub_sparseC`.

## Source correspondence

- Running averages (`nonseparable_JL08_arxiv.tex:657,704`): `yBar`, `xBar`, `tBar`.
- `lemma:feasibility` `(29)`–`(31)` (`nonseparable_JL08_arxiv.tex:659-666,1023-1053`):
  `liftG_yBar_le_div`, `kronOnesT_denseB_yBar_sub_denseC`, `norm_sparseB_yBar_sub_sparseC`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Matrix Seminorm `‖a‖_M = √⟪a, M a⟫` and Triangle Inequality -/

section QuadNorm

/-- Weighted seminorm `‖a‖_M = √(quadNormSq M a) = √⟪a, M a⟫`. -/
noncomputable def quadNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : ℝ :=
  Real.sqrt (quadNormSq M a)

theorem quadNorm_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : quadNorm M a = Real.sqrt (quadNormSq M a) := by
  rw [quadNorm]

theorem quadNorm_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : 0 ≤ quadNorm M a :=
  Real.sqrt_nonneg _

theorem quadNorm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a : H) :
    quadNorm M a ^ 2 = quadNormSq M a :=
  Real.sq_sqrt (quadNormSq_nonneg hM a)

@[simp]
theorem quadNorm_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : quadNorm M (-a) = quadNorm M a := by
  simp [quadNorm]

theorem inner_sq_le_quadNormSq_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM_adj : M.adjoint = M)
    (hM_psd : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a b : H) :
    ⟪a, M b⟫_ℝ ^ 2 ≤ quadNormSq M a * quadNormSq M b := by
  have hsym : ⟪b, M a⟫_ℝ = ⟪a, M b⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hM_adj]
  have hquad : ∀ t : ℝ, 0 ≤ quadNormSq M a + 2 * t * ⟪a, M b⟫_ℝ + t ^ 2 * quadNormSq M b := by
    intro t
    have hnn := hM_psd (a + t • b)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym] at hnn
    simp only [quadNormSq_def]
    linarith only [hnn]
  rcases eq_or_lt_of_le (quadNormSq_nonneg hM_psd b) with hb0 | hb_pos
  · rw [← hb0, mul_zero]
    have hab0 : ⟪a, M b⟫_ℝ = 0 := by
      by_contra hne
      have ht := hquad (-(quadNormSq M a + 1) / (2 * ⟪a, M b⟫_ℝ))
      rw [← hb0, mul_zero, add_zero] at ht
      have hmul : 2 * (-(quadNormSq M a + 1) / (2 * ⟪a, M b⟫_ℝ)) * ⟪a, M b⟫_ℝ =
          -(quadNormSq M a + 1) := by
        field_simp [hne]
      linarith only [ht, hmul]
    rw [hab0, zero_pow (by decide)]
  · have ht := hquad (-⟪a, M b⟫_ℝ / quadNormSq M b)
    have hmul : quadNormSq M a + 2 * (-⟪a, M b⟫_ℝ / quadNormSq M b) * ⟪a, M b⟫_ℝ +
        (-⟪a, M b⟫_ℝ / quadNormSq M b) ^ 2 * quadNormSq M b =
        quadNormSq M a - ⟪a, M b⟫_ℝ ^ 2 / quadNormSq M b := by
      have hb_ne : quadNormSq M b ≠ 0 := hb_pos.ne'
      field_simp [hb_ne]
      ring
    rw [hmul, sub_nonneg, div_le_iff₀ hb_pos] at ht
    linarith only [ht]

theorem quadNorm_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM_adj : M.adjoint = M)
    (hM_psd : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a b : H) :
    quadNorm M (a + b) ≤ quadNorm M a + quadNorm M b := by
  have hcs : ⟪a, M b⟫_ℝ ≤ quadNorm M a * quadNorm M b := by
    have h1 := Real.le_sqrt_of_sq_le (inner_sq_le_quadNormSq_mul hM_adj hM_psd a b)
    rwa [Real.sqrt_mul (quadNormSq_nonneg hM_psd a), ← quadNorm_def, ← quadNorm_def] at h1
  have hsym : ⟪b, M a⟫_ℝ = ⟪a, M b⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hM_adj]
  have hsq : quadNormSq M (a + b) ≤ (quadNorm M a + quadNorm M b) ^ 2 := by
    rw [quadNormSq_def, map_add, inner_add_left, inner_add_right, inner_add_right, hsym,
      ← quadNormSq_def M a, ← quadNormSq_def M b, ← quadNorm_sq hM_psd a, ← quadNorm_sq hM_psd b]
    linarith only [hcs]
  rw [quadNorm_def]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (quadNorm_nonneg M a) (quadNorm_nonneg M b), hsq⟩

theorem quadNorm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM_adj : M.adjoint = M)
    (hM_psd : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a b : H) :
    quadNorm M (a - b) ≤ quadNorm M a + quadNorm M b := by
  rw [sub_eq_add_neg]
  simpa only [quadNorm_neg] using quadNorm_add_le hM_adj hM_psd a (-b)

end QuadNorm

/-! ### 2. Running Averages and Convexity on `dom(h)` -/

section RunningAverage

/-- Running average `\bar{y}(k) = (1/k) ∑_{ℓ=1}^k y(ℓ)` for `k ≥ 1`. -/
noncomputable def yBar {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) : YSpace V d pTilde :=
  (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, y ℓ

/-- Running average `\bar{x}(k) = (1/k) ∑_{ℓ=1}^k x(ℓ)` for `k ≥ 1`. -/
noncomputable def xBar {V : Type*} {d : V → ℕ}
    (x : ℕ → XSpace V d) (k : ℕ) : XSpace V d :=
  (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, x ℓ

/-- Running average `\bar{t}(k) = (1/k) ∑_{ℓ=1}^k t(ℓ)` for `k ≥ 1`. -/
noncomputable def tBar {V : Type*} {pTilde : ℕ}
    (t : ℕ → TSpace V pTilde) (k : ℕ) : TSpace V pTilde :=
  (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, t ℓ

theorem yBar_def {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) :
    yBar y k = (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, y ℓ := by
  rw [yBar]

theorem xBar_def {V : Type*} {d : V → ℕ}
    (x : ℕ → XSpace V d) (k : ℕ) :
    xBar x k = (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, x ℓ := by
  rw [xBar]

theorem tBar_def {V : Type*} {pTilde : ℕ}
    (t : ℕ → TSpace V pTilde) (k : ℕ) :
    tBar t k = (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, t ℓ := by
  rw [tBar]

theorem yBar_eq_range {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) :
    yBar y k = (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.range k, y (ℓ + 1) := by
  rw [yBar_def]
  congr 1
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem yToX_yBar {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) :
    yToX (yBar y k) = xBar (fun ℓ ↦ yToX (y ℓ)) k := by
  rw [yBar_def, xBar_def, map_smul, map_sum]

theorem yToT_yBar {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) :
    yToT (yBar y k) = tBar (fun ℓ ↦ yToT (y ℓ)) k := by
  rw [yBar_def, tBar_def, map_smul, map_sum]

private lemma yBar_eq_sum_smul {V : Type*} {d : V → ℕ} {pTilde : ℕ}
    (y : ℕ → YSpace V d pTilde) (k : ℕ) :
    yBar y k = ∑ ℓ ∈ Finset.Icc 1 k, ((k : ℝ)⁻¹) • y ℓ := by
  rw [yBar_def, Finset.smul_sum]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

private lemma sum_Icc_weight_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ _ ∈ Finset.Icc 1 k, ((k : ℝ)⁻¹) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
    mul_inv_cancel₀ hk0]

theorem SeparatedProblem.yBar_mem_liftDom (PA : P.ProbAssm) {y : ℕ → YSpace V d pTilde}
    (hy : ∀ ℓ, y ℓ ∈ P.liftDom) {k : ℕ} (hk : 1 ≤ k) :
    yBar y k ∈ P.liftDom := by
  rw [yBar_eq_sum_smul]
  exact (P.convex_liftDom PA).sum_mem (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_Icc_weight_eq_one hk) fun ℓ _ ↦ hy ℓ

theorem SeparatedProblem.liftObjReal_yBar_le (PA : P.ProbAssm) {y : ℕ → YSpace V d pTilde}
    (hy : ∀ ℓ, y ℓ ∈ P.liftDom) {k : ℕ} (hk : 1 ≤ k) :
    P.liftObjReal (yBar y k) ≤ (k : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 k, P.liftObjReal (y ℓ) := by
  rw [yBar_eq_sum_smul]
  have hle := (P.convexOn_liftObjReal PA).map_sum_le (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_Icc_weight_eq_one hk) fun ℓ _ ↦ hy ℓ
  simpa only [smul_eq_mul, Finset.mul_sum] using hle

theorem SeparatedProblem.liftG_yBar_le_avg (PA : P.ProbAssm) {y : ℕ → YSpace V d pTilde}
    (hy : ∀ ℓ, y ℓ ∈ P.liftDom) {k : ℕ} (hk : 1 ≤ k) :
    QSpace.le (P.liftG (yBar y k)) ((k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)) := by
  have hconv := P.liftG_convexOn_coord PA
  rw [yBar_eq_sum_smul, QSpace.le_iff]
  intro i
  refine ⟨coordLE_iff.2 fun j ↦ ?_, coordLE_iff.2 fun j ↦ ?_⟩
  · have hle := (hconv.1 i j).map_sum_le (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_Icc_weight_eq_one hk) fun ℓ _ ↦ hy ℓ
    have hfst_sum : ∀ (s : Finset ℕ) (f : ℕ → LocalQ P.V_in pTilde pS i),
        ((∑ ℓ ∈ s, f ℓ).fst).ofLp j = ∑ ℓ ∈ s, ((f ℓ).fst).ofLp j := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp [WithLp.zero_fst]
      | insert _ _ hmem ih => simp [Finset.sum_insert hmem, WithLp.add_fst, ih]
    have hrhs : (((k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)) i).fst.ofLp j =
        ∑ ℓ ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ * ((P.liftG (y ℓ) i).fst).ofLp j := by
      simp only [PiLp.smul_apply, WithLp.smul_fst, WithLp.ofLp_sum, Finset.sum_apply,
        hfst_sum, smul_eq_mul, Finset.mul_sum]
    rw [hrhs]
    simpa only [smul_eq_mul] using hle
  · have hle := (hconv.2 i j).map_sum_le (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_Icc_weight_eq_one hk) fun ℓ _ ↦ hy ℓ
    have hsnd_sum : ∀ (s : Finset ℕ) (f : ℕ → LocalQ P.V_in pTilde pS i),
        ((∑ ℓ ∈ s, f ℓ).snd).ofLp j = ∑ ℓ ∈ s, ((f ℓ).snd).ofLp j := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp [WithLp.zero_snd]
      | insert _ _ hmem ih => simp [Finset.sum_insert hmem, WithLp.add_snd, ih]
    have hrhs : (((k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)) i).snd.ofLp j =
        ∑ ℓ ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ * ((P.liftG (y ℓ) i).snd).ofLp j := by
      simp only [PiLp.smul_apply, WithLp.smul_snd, WithLp.ofLp_sum, Finset.sum_apply,
        hsnd_sum, smul_eq_mul, Finset.mul_sum]
    rw [hrhs]
    simpa only [smul_eq_mul] using hle

end RunningAverage

/-! ### 3. Lemma 4 (`lemma:feasibility`, `(29)`–`(31)`) -/

section LemmaFeasibility

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

omit [Fintype V] in
private lemma sum_Icc_liftG_eq_range {y : ℕ → YSpace V d pTilde} (k : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ) = ∑ ℓ ∈ Finset.range k, P.liftG (y (ℓ + 1)) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem SeparatedProblem.sum_Icc_liftG_le_q {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    QSpace.le (∑ ℓ ∈ Finset.Icc 1 k, P.liftG (y ℓ)) (q k) := by
  rw [sum_Icc_liftG_eq_range]
  have hstep : ∀ ℓ : ℕ, QSpace.le (P.liftG (y (ℓ + 1))) (q (ℓ + 1) - q ℓ) := fun ℓ ↦ by
    rw [QSpace.le_iff]
    intro i
    refine ⟨coordLE_iff.2 fun j ↦ ?_, coordLE_iff.2 fun j ↦ ?_⟩
    · have hmax := le_max_right (-(P.liftG (y (ℓ + 1)) i).fst.ofLp j)
        (((q ℓ + P.liftG (y (ℓ + 1))) i).fst.ofLp j)
      have hq_eq : (q (ℓ + 1) i).fst.ofLp j =
          max (-(P.liftG (y (ℓ + 1)) i).fst.ofLp j)
            (((q ℓ + P.liftG (y (ℓ + 1))) i).fst.ofLp j) := by
        rw [hseq.q_step ℓ]; simp
      simp only [PiLp.sub_apply, WithLp.sub_fst, PiLp.add_apply, WithLp.add_fst] at hmax hq_eq ⊢
      linarith only [hmax, hq_eq]
    · have hmax := le_max_right (-(P.liftG (y (ℓ + 1)) i).snd.ofLp j)
        (((q ℓ + P.liftG (y (ℓ + 1))) i).snd.ofLp j)
      have hq_eq : (q (ℓ + 1) i).snd.ofLp j =
          max (-(P.liftG (y (ℓ + 1)) i).snd.ofLp j)
            (((q ℓ + P.liftG (y (ℓ + 1))) i).snd.ofLp j) := by
        rw [hseq.q_step ℓ]; simp
      simp only [PiLp.sub_apply, WithLp.sub_snd, PiLp.add_apply, WithLp.add_snd] at hmax hq_eq ⊢
      linarith only [hmax, hq_eq]
  have hsum : QSpace.le (∑ ℓ ∈ Finset.range k, P.liftG (y (ℓ + 1))) (q k - q 0) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_self]
      exact QSpace.le_refl 0
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hadd := QSpace.le_add ih (hstep m)
      rwa [add_comm (q m - q 0), sub_add_sub_cancel] at hadd
  refine QSpace.le_trans hsum (QSpace.le_iff.2 fun i ↦ ?_)
  have hq0 := QSpace.le_iff.1 (hseq.q_nonneg 0) i
  refine ⟨coordLE_iff.2 fun j ↦ ?_, coordLE_iff.2 fun j ↦ ?_⟩
  · have h0 : 0 ≤ (q 0 i).fst.ofLp j := by simpa using coordLE_iff.1 hq0.1 j
    simp only [PiLp.sub_apply, WithLp.sub_fst]
    linarith only [h0]
  · have h0 : 0 ≤ (q 0 i).snd.ofLp j := by simpa using coordLE_iff.1 hq0.2 j
    simp only [PiLp.sub_apply, WithLp.sub_snd]
    linarith only [h0]

/-- Lemma 4, part 1 (`lemma:feasibility` `(29)` `eq:Gbaryklemma`, line 662):
`G(\bar{y}(k)) ≤ q(k) / k` for `k ≥ 1`. -/
theorem SeparatedProblem.liftG_yBar_le_div (PA : P.ProbAssm) {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q) {k : ℕ} (hk : 1 ≤ k) :
    QSpace.le (P.liftG (yBar y k)) ((k : ℝ)⁻¹ • q k) :=
  QSpace.le_trans (P.liftG_yBar_le_avg PA (SeparatedProblem.IsIpluxSeq.y_mem_liftDom P hseq) hk)
    (QSpace.le_smul (inv_nonneg.2 (Nat.cast_nonneg _)) (P.sum_Icc_liftG_le_q hseq k))

theorem SeparatedProblem.sum_Icc_kronOnesT_denseB_sub_denseC {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    kronOnesT V mTilde pTilde (∑ ℓ ∈ Finset.Icc 1 k, (P.denseB (y ℓ) - P.denseC)) =
      params.rho • kronOnesT V mTilde pTilde (u k - u 0) := by
  have hz0 : ∀ ℓ : ℕ, kronOnesT V mTilde pTilde (z ℓ) = 0 := fun ℓ ↦ by
    induction ℓ with
    | zero => rw [hseq.z0_eq, map_smul, WA.kronOnesT_HMat, smul_zero]
    | succ m ih => rw [hseq.z_step m, map_add, ih, map_smul, WA.kronOnesT_HMat, smul_zero, add_zero]
  have hstep : ∀ ℓ : ℕ, kronOnesT V mTilde pTilde (P.denseB (y (ℓ + 1)) - P.denseC) =
      params.rho • kronOnesT V mTilde pTilde (u (ℓ + 1) - u ℓ) := fun ℓ ↦ by
    have hu : u (ℓ + 1) - u ℓ =
        (WA.WMat mTilde pTilde (u ℓ) - u ℓ) +
          params.rho⁻¹ • (P.denseB (y (ℓ + 1)) - P.denseC - z ℓ) := by
      rw [hseq.u_step ℓ]; abel
    rw [hu]
    simp only [map_add, map_sub, map_smul, WA.kronOnesT_WMat, hz0 ℓ, sub_self, zero_add,
      sub_zero, smul_smul, mul_inv_cancel₀ params.rho_pos.ne', one_smul]
  have hsum : ∀ m : ℕ, kronOnesT V mTilde pTilde
      (∑ ℓ ∈ Finset.Icc 1 m, (P.denseB (y ℓ) - P.denseC)) =
      params.rho • kronOnesT V mTilde pTilde (u m - u 0) := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), map_add, ih, hstep n, ← smul_add, ← map_add]
      congr 2; abel
  exact hsum k

/-- Lemma 4, part 2 (`lemma:feasibility` `(30)` `eq:Bbaryklemma`, line 663):
`(1_n ⊗ I)^T (B \bar{y}(k) - c) = (ρ / k) (1_n ⊗ I)^T (u(k) - u(0))` for `k ≥ 1`. -/
theorem SeparatedProblem.kronOnesT_denseB_yBar_sub_denseC {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q) {k : ℕ} (hk : 1 ≤ k) :
    kronOnesT V mTilde pTilde (P.denseB (yBar y k) - P.denseC) =
      (params.rho / (k : ℝ)) • kronOnesT V mTilde pTilde (u k - u 0) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB : P.denseB (yBar y k) - P.denseC =
      (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, (P.denseB (y ℓ) - P.denseC) := by
    rw [yBar_def, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hk0, one_smul]
  rw [hB, map_smul, P.sum_Icc_kronOnesT_denseB_sub_denseC hseq k, smul_smul, div_eq_mul_inv,
    mul_comm]

/-- Lemma 4, part 3 (`lemma:feasibility` `(31)` `eq:Bsbaryklemma`, line 664):
`‖B^s \bar{y}(k) - c^s‖ = ‖v(k) - v(0)‖_{((B^s)^T B^s)†} / (γ k)` for `k ≥ 1`. -/
theorem SeparatedProblem.norm_sparseB_yBar_sub_sparseC {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q)
    {yStar : YSpace V d pTilde} (hyStar : P.IsLiftedFeasible yStar)
    {k : ℕ} (hk : 1 ≤ k) :
    let Ms := P.sparseB.adjoint.comp P.sparseB
    let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
    ‖P.sparseB (yBar y k) - P.sparseC‖ = quadNorm MsPin (v k - v 0) / (params.gamma * k) := by
  intro Ms MsPin
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hMs_adj : Ms.adjoint = Ms := by
    dsimp only [Ms]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hMs_psd : ∀ x : YSpace V d pTilde, 0 ≤ ⟪x, Ms x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, P.sparseB.adjoint (P.sparseB x)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hMsPin_psd := inner_moorePenrose_nonneg hMs_adj hMs_psd (isClosed_range_ySpace Ms)
  have hyS : P.sparseB yStar = P.sparseC :=
    sub_eq_zero.1 (P.isLiftedFeasible_iff.1 hyStar).2.2.2
  have hB_diff : P.sparseB (yBar y k) - P.sparseC = P.sparseB (yBar y k - yStar) := by
    rw [map_sub, hyS]
  have hnorm_sq : ‖P.sparseB (yBar y k) - P.sparseC‖ ^ 2 =
      quadNormSq MsPin (P.sparseB.adjoint (P.sparseB (yBar y k) - P.sparseC)) := by
    rw [hB_diff, ← real_inner_self_eq_norm_sq]
    have h1 : ⟪P.sparseB (yBar y k - yStar), P.sparseB (yBar y k - yStar)⟫_ℝ =
        ⟪Ms (yBar y k - yStar), yBar y k - yStar⟫_ℝ := by
      change ⟪P.sparseB (yBar y k - yStar), P.sparseB (yBar y k - yStar)⟫_ℝ =
        ⟪P.sparseB.adjoint (P.sparseB (yBar y k - yStar)), yBar y k - yStar⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left]
    have hmem : Ms (yBar y k - yStar) ∈ Ms.range := ⟨yBar y k - yStar, rfl⟩
    rw [h1, inner_eq_inner_moorePenrose_comp hMs_adj (isClosed_range_ySpace Ms) hmem,
      ← quadNormSq_def]
    congr 1
  have havg : P.sparseB.adjoint (P.sparseB (yBar y k) - P.sparseC) =
      (params.gamma * k)⁻¹ • (v k - v 0) := by
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hB : P.sparseB (yBar y k) - P.sparseC =
        (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc 1 k, (P.sparseB (y ℓ) - P.sparseC) := by
      rw [yBar_def, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hk0, one_smul]
    have hsum_v : ∀ m : ℕ, ∑ ℓ ∈ Finset.Icc 1 m, P.sparseB.adjoint (P.sparseB (y ℓ) - P.sparseC) =
        params.gamma⁻¹ • (v m - v 0) := fun m ↦ by
      have hstep : ∀ ℓ : ℕ, P.sparseB.adjoint (P.sparseB (y (ℓ + 1)) - P.sparseC) =
          params.gamma⁻¹ • (v (ℓ + 1) - v ℓ) := fun ℓ ↦ by
        rw [hseq.v_step ℓ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ params.gamma_pos.ne',
          one_smul]
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm
          simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
          exact hstep 0
        · rw [Finset.sum_Icc_succ_top (by omega), ih, hstep m, ← smul_add]
          congr 1; abel
    rw [hB, map_smul, map_sum, hsum_v k, smul_smul, mul_inv_rev]
  rw [havg, quadNormSq_smul] at hnorm_sq
  have hsqrt := congrArg Real.sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.2 (mul_nonneg params.gamma_pos.le hk_pos.le)),
    ← quadNorm_def, inv_mul_eq_div] at hsqrt
  exact hsqrt

end LemmaFeasibility

end Papers.arxiv_2102_12989
