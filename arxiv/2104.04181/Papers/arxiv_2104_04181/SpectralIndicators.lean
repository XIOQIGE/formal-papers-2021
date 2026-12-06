module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2104_04181.SystemModel

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Papers.arxiv_2104_04181.MatrixPrelims

/-!
# Spectral Quality Indicators, Channel Error Matrices, and Bellman Lower Bounds

Error and success probability matrices $\mathbf{E}(\mathbf{v})$ (`Eq. (15)`) and
$\tilde{\mathbf{E}}(\mathbf{v})$ (`Eq. (30)`), length-$L$ spectral quality indicators
$\lambda_L$ (`Eq. (17)`) and asymptotic indicator
$\lambda_\infty = \liminf_{L\to\infty}\lambda_L = \inf_{L\ge 1}\lambda_L$ (`Eq. (16)`),
uniform positive-step reachability (`Lemma 4`), and the finite-horizon Bellman
minimization operator used for necessity in Section 3 of `arXiv:2104.04181v3`.

## Main declarations

- `Papers.arxiv_2104_04181.errMatrix`, `Papers.arxiv_2104_04181.succMatrix`: channel
  error and success matrices $\mathbf{E}(\mathbf{v})$ and $\tilde{\mathbf{E}}(\mathbf{v})$.
- `Papers.arxiv_2104_04181.rowProjMat`, `Papers.arxiv_2104_04181.matSum`: coordinate
  diagonal projection $\mathbf{L}_m$ and total entry sum $\vartheta(\mathbf{A})$.
- `Papers.arxiv_2104_04181.wordProduct`, `Papers.arxiv_2104_04181.lambdaL`,
  `Papers.arxiv_2104_04181.lambdaInf`: spectral channel quality indicators $\lambda_L$ and
  $\lambda_\infty$.
- `Papers.arxiv_2104_04181.lambdaInf_eq_iInf`,
  `Papers.arxiv_2104_04181.lambdaInf_le_lambdaL`,
  `Papers.arxiv_2104_04181.exists_lambdaL_lt_of_lambdaInf_lt`: infimum characterization of
  $\lambda_\infty$ and finite-block approximants (`Remark 1`, `Eq. (56)`).
- `Papers.arxiv_2104_04181.lemma_nec_pos`: uniform multi-step reachability of a positive
  transmission probability (`Lemma 4`).
- `Papers.arxiv_2104_04181.bellmanOp`,
  `Papers.arxiv_2104_04181.exists_state_lambdaInf_pow_le_bellmanOp`: Bellman lower-bound
  recursion giving a state $i^\star$ with $(T_{\mathrm{bell}}^L \mathbf{1})_{i^\star} \ge
  \lambda_\infty^L$.

## Source correspondence

- `Eq. (15)`, `Eq. (30)`: `errMatrix`, `succMatrix`, `errMatrix_add_succMatrix`.
- `Eq. (17)`, `Eq. (16)`: `lambdaL`, `lambdaInf`, `lambdaInf_eq_iInf`.
- `Lemma 4`: `lemma_nec_pos`.
- `Lemma 5` (repaired necessity bridge): `perronRoot_le_sup'_matSum_rowProjMat`,
  `bellmanOp`, `bellmanOp_iterate_le_wordProduct_mulVec`,
  `exists_state_lambdaInf_pow_le_bellmanOp`.

## Formalization notes

See `README.md#formalization-notes`: `lem:tech` (`Lemma 5`) fails on permutation matrices;
this module provides the sound row-sum bound `perronRoot_le_sup'_matSum_rowProjMat` and the
Bellman lower-bound operator `bellmanOp` as the necessity bridge, and `lambdaInf_eq_iInf` records
$\lambda_\infty = \inf_{L \ge 1}\lambda_L$ consistently with `Remark 1`.
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix Finset

section ChannelErrorMatrices

/-- Entry sum operator $\vartheta(\mathbf{A}) = \sum_{i,j} [\mathbf{A}]_{i,j}$. -/
def matSum {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] (A : Matrix S₁ S₂ ℝ) : ℝ :=
  ∑ i : S₁, ∑ j : S₂, A i j

lemma matSum_def {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] (A : Matrix S₁ S₂ ℝ) :
    matSum A = ∑ i : S₁, ∑ j : S₂, A i j := by rfl

lemma matSum_nonneg {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] {A : Matrix S₁ S₂ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ matSum A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j

lemma matSum_mono {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] {A B : Matrix S₁ S₂ ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) : matSum A ≤ matSum B :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hAB i j

/-- Right-multiplication by a row-substochastic matrix does not increase $\vartheta(\cdot)$
(used in `Eq. (65)`). -/
theorem matSum_mul_le_of_isRowSubstochastic {S : Type*} [Fintype S] {A B : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : B.IsRowSubstochastic) : matSum (A * B) ≤ matSum A :=
  Finset.sum_le_sum fun i _ ↦ hB.rowSum_mul_le hA i

/-- Coordinate projection diagonal matrix $\mathbf{L}_m$ with a `1` at $(m,m)$ and `0` elsewhere. -/
def rowProjMat {S : Type*} [DecidableEq S] (m : S) : Matrix S S ℝ :=
  fun i j ↦ if i = m ∧ j = m then 1 else 0

@[simp]
lemma rowProjMat_apply {S : Type*} [DecidableEq S] (m i j : S) :
    rowProjMat m i j = if i = m ∧ j = m then 1 else 0 := by rfl

lemma rowProjMat_nonneg {S : Type*} [DecidableEq S] (m i j : S) : 0 ≤ rowProjMat m i j := by
  by_cases h : i = m ∧ j = m <;> simp [h]

lemma rowProjMat_mul_apply {S : Type*} [Fintype S] [DecidableEq S] (m : S) (A : Matrix S S ℝ)
    (i j : S) : (rowProjMat m * A) i j = if i = m then A m j else 0 := by
  rw [Matrix.mul_apply]
  by_cases him : i = m
  · subst him
    simp [rowProjMat_apply]
  · simp [rowProjMat_apply, him]

theorem matSum_rowProjMat_mul {S : Type*} [Fintype S] [DecidableEq S] (m : S)
    (A : Matrix S S ℝ) : matSum (rowProjMat m * A) = ∑ j : S, A m j := by
  rw [matSum_def, Finset.sum_eq_single m]
  · simp [rowProjMat_mul_apply]
  · intro i _ him
    simp [rowProjMat_mul_apply, him]
  · simp

/-- Packet error probability matrix $\mathbf{E}(\mathbf{v})$ (`Eq. (15)`, `v1 Theorem 3`). -/
def errMatrix {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  fun i j ↦ ch.transMat i j * ch.dropProb j (v i)

/-- Successful transmission probability matrix $\tilde{\mathbf{E}}(\mathbf{v})$ (`Eq. (30)`). -/
def succMatrix {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  fun i j ↦ ch.transMat i j * (1 - ch.dropProb j (v i))

@[simp]
lemma errMatrix_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    errMatrix ch v i j = ch.transMat i j * ch.dropProb j (v i) := by rfl

@[simp]
lemma succMatrix_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    succMatrix ch v i j = ch.transMat i j * (1 - ch.dropProb j (v i)) := by rfl

lemma errMatrix_ofBinary_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (v : S → Fin M) (i j : S) :
    errMatrix (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp) v i j =
      if isOn j (v i) then 0 else transMat i j := by
  by_cases h : isOn j (v i) <;> simp [h]

theorem errMatrix_add_succMatrix {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    errMatrix ch v + succMatrix ch v = ch.transMat := by
  ext i j
  simp only [Matrix.add_apply, errMatrix_apply ch, succMatrix_apply ch]
  ring

theorem errMatrix_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) : 0 ≤ errMatrix ch v i j :=
  mul_nonneg (ch.trans_stoch.nonneg i j) (ch.drop_mem_icc j (v i)).1

theorem succMatrix_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) : 0 ≤ succMatrix ch v i j :=
  mul_nonneg (ch.trans_stoch.nonneg i j) (sub_nonneg.mpr (ch.drop_mem_icc j (v i)).2)

theorem errMatrix_le_transMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    errMatrix ch v i j ≤ ch.transMat i j := by
  simpa using mul_le_of_le_one_right (ch.trans_stoch.nonneg i j) (ch.drop_mem_icc j (v i)).2

theorem errMatrix_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) : (errMatrix ch v).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨errMatrix_nonneg ch v, fun i ↦ ?_⟩
  calc ∑ j : S, errMatrix ch v i j
      ≤ ∑ j : S, ch.transMat i j := Finset.sum_le_sum fun j _ ↦ errMatrix_le_transMat ch v i j
    _ = 1 := ch.trans_stoch.row_sum i

theorem succMatrix_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) : (succMatrix ch v).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨succMatrix_nonneg ch v, fun i ↦ ?_⟩
  calc ∑ j : S, succMatrix ch v i j
      ≤ ∑ j : S, ch.transMat i j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : 1 - ch.dropProb j (v i) ≤ 1 := sub_le_self 1 (ch.drop_mem_icc j (v i)).1
          simpa using mul_le_of_le_one_right (ch.trans_stoch.nonneg i j) h1
    _ = 1 := ch.trans_stoch.row_sum i

end ChannelErrorMatrices

section SpectralIndicators

private lemma perronRoot_le_sup'_mulVec_one {S : Type*} [Fintype S] [Nonempty S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ 1) i) := by
  classical
  let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  refine (gelfandRadius_le_norm (A.map Complex.ofReal)).trans ?_
  rw [Matrix.linfty_opNorm_def]
  let supVal : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ 1) i)
  have hsup_nn : 0 ≤ supVal := by
    obtain ⟨i₀⟩ := ‹Nonempty S›
    have h0 : 0 ≤ (A *ᵥ 1) i₀ := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ hA i₀ j
    exact h0.trans (Finset.le_sup' (fun i ↦ (A *ᵥ 1) i) (Finset.mem_univ i₀))
  have hrow : ∀ i ∈ Finset.univ, ∑ j : S, ‖(A.map Complex.ofReal) i j‖₊ ≤ supVal.toNNReal := by
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal supVal hsup_nn]
    have hsum_eq : ∑ j : S, (‖(A.map Complex.ofReal) i j‖₊ : ℝ) = (A *ᵥ 1) i := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
    rw [hsum_eq]
    exact Finset.le_sup' (fun i' ↦ (A *ᵥ 1) i') (Finset.mem_univ i)
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le hrow)).trans_eq (Real.coe_toNNReal supVal hsup_nn)

/-- Row-sum spectral-radius bound in terms of coordinate projections (`Lemma 5` repaired):
$\rho(\mathbf{A}) \le \max_{i} \vartheta(\mathbf{L}_i \mathbf{A})$ for any nonnegative matrix
$\mathbf{A}$. -/
theorem perronRoot_le_sup'_matSum_rowProjMat {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot A ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : S ↦ matSum (rowProjMat i * A) := by
  simp_rw [matSum_rowProjMat_mul]
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
    perronRoot_le_sup'_mulVec_one hA

/-- Product $\mathbf{E}(\mathbf{v}_1)\mathbf{E}(\mathbf{v}_2)\cdots\mathbf{E}(\mathbf{v}_L)$
for a finite sequence of channel-selection rules. -/
def wordProduct {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) : Matrix S S ℝ :=
  (List.ofFn fun l : Fin L ↦ errMatrix ch (vSeq l)).prod

lemma wordProduct_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    wordProduct ch vSeq = (List.ofFn fun l : Fin L ↦ errMatrix ch (vSeq l)).prod := by rfl

@[simp]
lemma wordProduct_zero {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (vSeq : Fin 0 → (S → Fin M)) :
    wordProduct ch vSeq = 1 := by
  let _ := ch.transMat
  simp [wordProduct]

lemma wordProduct_snoc {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin (L + 1) → (S → Fin M)) :
    wordProduct ch vSeq =
      wordProduct ch (fun j : Fin L ↦ vSeq j.castSucc) * errMatrix ch (vSeq (Fin.last L)) := by
  rw [wordProduct_def ch, wordProduct_def ch]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

lemma wordProduct_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) (i j : S) :
    0 ≤ wordProduct ch vSeq i j := by
  dsimp only [wordProduct]
  revert vSeq
  induction L generalizing i j with
  | zero =>
    intro _
    simp only [List.ofFn_zero, List.prod_nil]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ L ih =>
    intro vSeq
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (errMatrix_nonneg ch (vSeq 0) i k)
      (ih k j (fun l ↦ vSeq l.succ))

theorem wordProduct_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    (wordProduct ch vSeq).IsRowSubstochastic := by
  dsimp only [wordProduct]
  revert vSeq
  induction L with
  | zero =>
    intro _
    simp only [List.ofFn_zero, List.prod_nil]
    exact Matrix.isRowSubstochastic_one
  | succ L ih =>
    intro vSeq
    rw [List.ofFn_succ, List.prod_cons]
    exact (errMatrix_isRowSubstochastic ch (vSeq 0)).mul (ih (fun l ↦ vSeq l.succ))

theorem perronRoot_wordProduct_le_one {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : ℕ} (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    Matrix.perronRoot (wordProduct ch vSeq) ≤ 1 := by
  have hle := perronRoot_le_sup'_mulVec_one (wordProduct_nonneg ch vSeq)
  refine hle.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  simpa [Matrix.mulVec, dotProduct] using (wordProduct_isRowSubstochastic ch vSeq).rowSum_le_one i

/-- Channel error spectral indicator $\lambda_L$ (`Eq. (17)`). -/
noncomputable def lambdaL {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun vSeq : Fin L → (S → Fin M) ↦ (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ))

lemma lambdaL_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) :
    lambdaL ch L = Finset.univ.inf' Finset.univ_nonempty
      fun vSeq : Fin L → (S → Fin M) ↦
        (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) := by rfl

/-- Asymptotic spectral quality indicator $\lambda_\infty = \liminf_{L\to\infty} \lambda_L$
(`Eq. (16)`). -/
noncomputable def lambdaInf {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) : ℝ :=
  Filter.liminf (lambdaL ch) Filter.atTop

lemma lambdaInf_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) :
    lambdaInf ch = Filter.liminf (lambdaL ch) Filter.atTop := by rfl

theorem lambdaL_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) : 0 ≤ lambdaL ch L := by
  rw [lambdaL_def ch, Finset.le_inf'_iff]
  intro vSeq _
  exact Real.rpow_nonneg (perronRoot_nonneg _) _

theorem lambdaL_le_one {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) : lambdaL ch L ≤ 1 := by
  obtain ⟨vSeq⟩ : Nonempty (Fin L → (S → Fin M)) := inferInstance
  refine (Finset.inf'_le _ (Finset.mem_univ vSeq)).trans ?_
  exact Real.rpow_le_one (perronRoot_nonneg _) (perronRoot_wordProduct_le_one ch vSeq)
    (by positivity)

theorem lambdaL_le_perronRoot_rpow {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    lambdaL ch L ≤ (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) := by
  rw [lambdaL_def ch]
  exact Finset.inf'_le _ (Finset.mem_univ vSeq)

theorem exists_wordProduct_eq_lambdaL {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) :
    ∃ vSeq : Fin L → (S → Fin M),
      (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) = lambdaL ch L := by
  obtain ⟨vSeq, _, hvSeq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun vSeq : Fin L → (S → Fin M) ↦ (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)))
  exact ⟨vSeq, hvSeq.symm⟩

private lemma wordProduct_periodic_pow {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (hL : 0 < L) (vSeq : Fin L → (S → Fin M)) (k : ℕ) :
    wordProduct ch (fun i : Fin (k * L) ↦ vSeq ⟨i.1 % L, Nat.mod_lt i.1 hL⟩) =
      (wordProduct ch vSeq) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul, wordProduct, List.ofFn_zero, List.prod_nil, pow_zero]
  | succ k ih =>
    let ffull : Fin ((k + 1) * L) → Matrix S S ℝ :=
      fun i ↦ errMatrix ch (vSeq ⟨i.1 % L, Nat.mod_lt i.1 hL⟩)
    let fhead : Fin L → Matrix S S ℝ := fun i ↦ errMatrix ch (vSeq i)
    let ftail : Fin (k * L) → Matrix S S ℝ :=
      fun i ↦ errMatrix ch (vSeq ⟨i.1 % L, Nat.mod_lt i.1 hL⟩)
    have hlist : List.ofFn ffull = List.ofFn fhead ++ List.ofFn ftail := by
      refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
      · simp [ffull, fhead, ftail]; ring
      · simp only [List.getElem_ofFn, ffull, fhead, ftail]
        by_cases hi : i < L
        · rw [List.getElem_append_left (by simpa using hi)]
          simp only [List.getElem_ofFn, Nat.mod_eq_of_lt hi]
        · rw [List.getElem_append_right (by simpa using le_of_not_gt hi)]
          simp only [List.getElem_ofFn, List.length_ofFn]
          have himod : i % L = (i - L) % L := by
            have hle : L ≤ i := le_of_not_gt hi
            calc i % L = ((i - L) + L) % L := by congr 1; omega
              _ = (i - L) % L := Nat.add_mod_right (i - L) L
          simp_rw [himod]
    change (List.ofFn ffull).prod = (wordProduct ch vSeq) ^ (k + 1)
    rw [hlist, List.prod_append]
    have hhead : (List.ofFn fhead).prod = wordProduct ch vSeq := rfl
    have htail : (List.ofFn ftail).prod = (wordProduct ch vSeq) ^ k := ih
    rw [hhead, htail, pow_succ']

theorem lambdaL_mul_le {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    lambdaL ch (k * L) ≤ lambdaL ch L := by
  obtain ⟨vSeq, hvSeq⟩ := exists_wordProduct_eq_lambdaL ch L
  let vRep : Fin (k * L) → (S → Fin M) := fun i ↦ vSeq ⟨i.1 % L, Nat.mod_lt i.1 hL⟩
  refine (lambdaL_le_perronRoot_rpow ch vRep).trans ?_
  rw [wordProduct_periodic_pow ch hL vSeq k, perronRoot_pow _ hk]
  rw [← Real.rpow_natCast (Matrix.perronRoot (wordProduct ch vSeq)) k,
    ← Real.rpow_mul (perronRoot_nonneg _)]
  have hmul : (k : ℝ) * (1 / ((k * L : ℕ) : ℝ)) = 1 / (L : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk0, hL0]
  rw [hmul, hvSeq]

/-- Infimum characterization of $\lambda_\infty$ (`Eq. (16)`, `Remark 1`):
$\lambda_\infty = \inf_{L \ge 1} \lambda_L$. -/
theorem lambdaInf_eq_iInf {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) :
    lambdaInf ch = ⨅ L : {L : ℕ // 1 ≤ L}, lambdaL ch L.1 := by
  have hbdd : BddBelow (Set.range fun L : {L : ℕ // 1 ≤ L} ↦ lambdaL ch L.1) :=
    ⟨0, by rintro _ ⟨(L : {L : ℕ // 1 ≤ L}), rfl⟩; exact lambdaL_nonneg ch L.1⟩
  rw [lambdaInf, Filter.liminf_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, Filter.eventually_atTop.mpr
        ⟨(1 : ℕ), fun (n : ℕ) _ ↦ lambdaL_nonneg ch n⟩⟩ ?_
    rintro b hb
    rcases Filter.eventually_atTop.mp hb with ⟨N₀, hN₀⟩
    refine le_ciInf fun L ↦ ?_
    let k : ℕ := max 1 N₀
    have hk1 : 1 ≤ k := le_max_left 1 N₀
    have hkN : N₀ ≤ k * L.1 := by
      have hk_ge : N₀ ≤ k := le_max_right 1 N₀
      calc N₀ ≤ k := hk_ge
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * L.1 := Nat.mul_le_mul_left k L.2
    exact (hN₀ (k * L.1) hkN).trans (lambdaL_mul_le ch hk1 L.2)
  · have hmem : (⨅ L : {L : ℕ // 1 ≤ L}, lambdaL ch L.1) ∈
        {a | ∀ᶠ n in Filter.atTop, a ≤ lambdaL ch n} := by
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
      exact ⟨1, fun n hn ↦ ciInf_le hbdd ⟨n, hn⟩⟩
    have hBddAbove : BddAbove {a | ∀ᶠ n in Filter.atTop, a ≤ lambdaL ch n} := by
      refine ⟨1, fun a ha ↦ ?_⟩
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ha
      exact (hN₀ N₀ le_rfl).trans (lambdaL_le_one ch N₀)
    exact le_csSup hBddAbove hmem

theorem lambdaInf_le_lambdaL {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) {L : ℕ} (hL : 1 ≤ L) :
    lambdaInf ch ≤ lambdaL ch L := by
  rw [lambdaInf_eq_iInf]
  refine ciInf_le (f := fun L' : {L : ℕ // 1 ≤ L} ↦ lambdaL ch L'.1)
    ⟨0, by rintro _ ⟨L', rfl⟩; exact lambdaL_nonneg ch L'.1⟩ ⟨L, hL⟩

theorem lambdaInf_nonneg {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) : 0 ≤ lambdaInf ch := by
  rw [lambdaInf_eq_iInf]
  exact le_ciInf fun L ↦ lambdaL_nonneg ch L.1

theorem lambdaInf_le_one {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) : lambdaInf ch ≤ 1 :=
  (lambdaInf_le_lambdaL ch (L := 1) le_rfl).trans (lambdaL_le_one ch 1)

/-- Finite-block approximation to $\lambda_\infty$ (`Eq. (56)`): if
$\lambda_\infty < \theta$, then there exist $L \ge 1$ and $\mathbf{v}_1,\dots,\mathbf{v}_L$
with $\rho(\mathbf{E}(\mathbf{v}_1)\cdots\mathbf{E}(\mathbf{v}_L)) < \theta^L$. -/
theorem exists_lambdaL_lt_of_lambdaInf_lt {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) {θ : ℝ} (hθ : lambdaInf ch < θ) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ vSeq : Fin L → (S → Fin M),
      Matrix.perronRoot (wordProduct ch vSeq) < θ ^ L := by
  rw [lambdaInf_eq_iInf] at hθ
  obtain ⟨⟨L, hL⟩, hLt⟩ := exists_lt_of_ciInf_lt hθ
  obtain ⟨vSeq, hvSeq⟩ := exists_wordProduct_eq_lambdaL ch L
  have hθ_pos : 0 < θ := lt_of_le_of_lt (lambdaL_nonneg ch L) hLt
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpow : (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) < θ := by
    rwa [hvSeq]
  refine ⟨L, hL, vSeq, ?_⟩
  have hlt_pow := Real.rpow_lt_rpow (Real.rpow_nonneg (perronRoot_nonneg _) _) hpow hL_pos
  rw [← Real.rpow_mul (perronRoot_nonneg _), one_div_mul_cancel hL_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hlt_pow
  exact hlt_pow

end SpectralIndicators

section NecessityReachabilityAndBellman

private lemma prod_transMat_prefix_eq_of_zero {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (m : S) {k : ℕ} (v : ℕ → (S → Fin M))
    (hzero : ∀ l < k, rowProjMat m * wordProduct ch (fun j : Fin l ↦ v j.1) *
      succMatrix ch (v l) = 0) :
    rowProjMat m * ch.transMat ^ k = rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1) := by
  induction k with
  | zero =>
    simp [wordProduct]
  | succ k ih =>
    have ih' := ih fun l hl ↦ hzero l (Nat.lt_succ_of_lt hl)
    have hsplit : ch.transMat = errMatrix ch (v k) + succMatrix ch (v k) :=
      (errMatrix_add_succMatrix ch (v k)).symm
    have hstep : rowProjMat m * ch.transMat ^ (k + 1) =
        rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1) * errMatrix ch (v k) := by
      calc rowProjMat m * ch.transMat ^ (k + 1)
          = (rowProjMat m * ch.transMat ^ k) * ch.transMat := by rw [pow_succ, Matrix.mul_assoc]
        _ = (rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1)) *
              (errMatrix ch (v k) + succMatrix ch (v k)) := by rw [ih', hsplit]
        _ = rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1) * errMatrix ch (v k) +
              rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1) * succMatrix ch (v k) := by
            rw [Matrix.mul_add]
        _ = rowProjMat m * wordProduct ch (fun j : Fin k ↦ v j.1) * errMatrix ch (v k) := by
            rw [hzero k (Nat.lt_succ_self k), add_zero]
    have hword : wordProduct ch (fun j : Fin (k + 1) ↦ v j.1) =
        wordProduct ch (fun j : Fin k ↦ v j.1) * errMatrix ch (v k) := by
      dsimp only [wordProduct]
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      rfl
    rw [hstep, hword, Matrix.mul_assoc]

private lemma matSum_ge_of_nonneg {S : Type*} [Fintype S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i₀ j₀ : S) : A i₀ j₀ ≤ matSum A :=
  (Finset.single_le_sum (fun j _ ↦ hA i₀ j) (Finset.mem_univ j₀)).trans
    (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j)
      (Finset.mem_univ i₀))

private def necStepVal {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (K₀ : ℕ) (vPref : Fin K₀ → (S → Fin M))
    (vLast : S → Fin M) (m : S) (l : Fin (K₀ + 1)) : ℝ :=
  let vNat : ℕ → (S → Fin M) := fun i ↦ if h : i < K₀ then vPref ⟨i, h⟩ else vLast
  matSum (rowProjMat m * wordProduct ch (fun j : Fin l.1 ↦ vNat j.1) *
    succMatrix ch (vNat l.1))

/-- Uniform positive multi-step transmission reachability (`Lemma 4`): if at least one
channel selection has nonzero success matrix $\tilde{\mathbf{E}}(\mathbf{v}) \neq \mathbf{0}$,
there exist $L \ge 1$ and $\xi > 0$ such that any length-$(L-1)$ selection followed by any
$\mathbf{v}_L$ with $\tilde{\mathbf{E}}(\mathbf{v}_L) \neq \mathbf{0}$ achieves success
probability $\ge \xi$ within $L$ steps from every starting channel state. -/
theorem lemma_nec_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (hne : ∃ v : S → Fin M, succMatrix ch v ≠ 0) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (vPref : Fin (L - 1) → (S → Fin M)) (vLast : S → Fin M),
        succMatrix ch vLast ≠ 0 → ∀ m : S, ∃ l : Fin L,
          let vExt : Fin L → (S → Fin M) :=
            fun idx ↦ if h : idx.1 < L - 1 then vPref ⟨idx.1, h⟩ else vLast
          ξ ≤ matSum (rowProjMat m * wordProduct ch (fun j : Fin l.1 ↦ vExt ⟨j.1, by omega⟩) *
            succMatrix ch (vExt l)) := by
  obtain ⟨K₀, _, hK₀⟩ := primitive_exists_pow_pos ch.trans_irr ch.trans_ap
  have hpos_each : ∀ (vPref : Fin K₀ → (S → Fin M)) (vLast : S → Fin M),
      succMatrix ch vLast ≠ 0 → ∀ m : S,
        0 < Finset.univ.sup' Finset.univ_nonempty (necStepVal ch K₀ vPref vLast m) := by
    intro vPref vLast hvLast m
    let vNat : ℕ → (S → Fin M) := fun i ↦ if h : i < K₀ then vPref ⟨i, h⟩ else vLast
    by_cases hex : ∃ l : Fin K₀,
        rowProjMat m * wordProduct ch (fun j : Fin l.1 ↦ vNat j.1) *
          succMatrix ch (vNat l.1) ≠ 0
    · obtain ⟨l, hl⟩ := hex
      have hmat_nn : ∀ i j, 0 ≤ (rowProjMat m * wordProduct ch (fun j' : Fin l.1 ↦ vNat j'.1) *
          succMatrix ch (vNat l.1)) i j := by
        intro i j
        rw [Matrix.mul_apply]
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (succMatrix_nonneg ch _ k j)
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ ↦
          mul_nonneg (rowProjMat_nonneg m i r) (wordProduct_nonneg ch _ r k)
      have hex_entry : ∃ i j, 0 < (rowProjMat m * wordProduct ch (fun j' : Fin l.1 ↦ vNat j'.1) *
          succMatrix ch (vNat l.1)) i j := by
        by_contra! hall
        apply hl
        ext i j
        exact le_antisymm (hall i j) (hmat_nn i j)
      obtain ⟨i₀, j₀, hij⟩ := hex_entry
      have hterm_pos : 0 < necStepVal ch K₀ vPref vLast m l.castSucc :=
        hij.trans_le (matSum_ge_of_nonneg hmat_nn i₀ j₀)
      exact hterm_pos.trans_le
        (Finset.le_sup' (necStepVal ch K₀ vPref vLast m) (Finset.mem_univ l.castSucc))
    · push Not at hex
      have hzero : ∀ l < K₀, rowProjMat m * wordProduct ch (fun j : Fin l ↦ vNat j.1) *
          succMatrix ch (vNat l) = 0 := fun l hl ↦ hex ⟨l, hl⟩
      have hprod_eq := prod_transMat_prefix_eq_of_zero ch m vNat hzero
      have hex_succ : ∃ i₀ j₀ : S, 0 < succMatrix ch vLast i₀ j₀ := by
        by_contra! hall
        apply hvLast
        ext i j
        exact le_antisymm (hall i j) (succMatrix_nonneg ch vLast i j)
      obtain ⟨i₀, j₀, hi₀j₀⟩ := hex_succ
      have hm_eq : (rowProjMat m * wordProduct ch (fun j : Fin K₀ ↦ vNat j.1) *
          succMatrix ch vLast) m j₀ =
          ∑ r : S, (ch.transMat ^ K₀) m r * succMatrix ch vLast r j₀ := by
        rw [← hprod_eq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [rowProjMat_mul_apply]
        simp
      have hm_pos : 0 < (rowProjMat m * wordProduct ch (fun j : Fin K₀ ↦ vNat j.1) *
          succMatrix ch vLast) m j₀ := by
        rw [hm_eq]
        have hsingle : 0 < (ch.transMat ^ K₀) m i₀ * succMatrix ch vLast i₀ j₀ :=
          mul_pos (hK₀ m i₀) hi₀j₀
        refine hsingle.trans_le (Finset.single_le_sum
          (f := fun r : S ↦ (ch.transMat ^ K₀) m r * succMatrix ch vLast r j₀)
          (fun r _ ↦ mul_nonneg (hK₀ m r).le (succMatrix_nonneg ch vLast r j₀))
          (Finset.mem_univ i₀))
      have hmat_nn : ∀ i j, 0 ≤ (rowProjMat m * wordProduct ch (fun j' : Fin K₀ ↦ vNat j'.1) *
          succMatrix ch vLast) i j := by
        intro i j
        rw [Matrix.mul_apply]
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (succMatrix_nonneg ch vLast k j)
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ ↦
          mul_nonneg (rowProjMat_nonneg m i r) (wordProduct_nonneg ch _ r k)
      have hlast_pos : 0 < necStepVal ch K₀ vPref vLast m (Fin.last K₀) := by
        have hv : vNat K₀ = vLast := by simp [vNat]
        change 0 < matSum (rowProjMat m * wordProduct ch (fun j : Fin K₀ ↦ vNat j.1) *
          succMatrix ch (vNat K₀))
        rw [hv]
        exact hm_pos.trans_le (matSum_ge_of_nonneg hmat_nn m j₀)
      exact hlast_pos.trans_le
        (Finset.le_sup' (necStepVal ch K₀ vPref vLast m) (Finset.mem_univ (Fin.last K₀)))
  let validTriples : Finset ((Fin K₀ → (S → Fin M)) × (S → Fin M) × S) :=
    Finset.univ.filter fun p ↦ succMatrix ch p.2.1 ≠ 0
  have hvalid_ne : validTriples.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨m₀⟩ := ‹Nonempty S›
    exact ⟨(fun _ ↦ v₀, v₀, m₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  let obj : (Fin K₀ → (S → Fin M)) × (S → Fin M) × S → ℝ :=
    fun p ↦ Finset.univ.sup' Finset.univ_nonempty (necStepVal ch K₀ p.1 p.2.1 p.2.2)
  let ξ : ℝ := validTriples.inf' hvalid_ne obj
  have hξ_pos : 0 < ξ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact hpos_each p.1 p.2.1 (Finset.mem_filter.mp hp).2 p.2.2
  refine ⟨K₀ + 1, Nat.succ_pos K₀, ξ, hξ_pos, fun vPref vLast hvLast m ↦ ?_⟩
  have hmem : (vPref, vLast, m) ∈ validTriples :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvLast⟩
  have hle : ξ ≤ obj (vPref, vLast, m) := Finset.inf'_le obj hmem
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (necStepVal ch K₀ vPref vLast m)
  refine ⟨l, ?_⟩
  have hle' : ξ ≤ necStepVal ch K₀ vPref vLast m l := hle.trans_eq hl
  refine hle'.trans_eq ?_
  dsimp only [necStepVal]
  have heq : ∀ j : Fin l.1, j.1 < K₀ := fun j ↦ by omega
  refine congr_arg matSum (congr_arg₂ (· * ·)
    (congr_arg (rowProjMat m * ·) (congr_arg (wordProduct ch) (funext fun j ↦ ?_)))
    (congr_arg (succMatrix ch) (by simp)))
  simp [heq j]

/-- One-step finite-horizon Bellman minimization operator for channel selection:
$(T_{\mathrm{bell}} u)_i = \min_{m \in \mathcal{M}} \sum_{j} [\mathbf{E}(m)]_{i,j} u_j$. -/
def bellmanOp {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (u : S → ℝ) : S → ℝ :=
  fun i ↦ Finset.univ.inf' Finset.univ_nonempty
    fun m : Fin M ↦ ∑ j : S, ch.transMat i j * ch.dropProb j m * u j

lemma bellmanOp_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (u : S → ℝ) (i : S) :
    bellmanOp ch u i = Finset.univ.inf' Finset.univ_nonempty
      fun m : Fin M ↦ ∑ j : S, ch.transMat i j * ch.dropProb j m * u j := by rfl

lemma bellmanOp_le_sum {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (u : S → ℝ) (i : S) (m : Fin M) :
    bellmanOp ch u i ≤ ∑ j : S, ch.transMat i j * ch.dropProb j m * u j := by
  rw [bellmanOp_apply ch]
  exact Finset.inf'_le _ (Finset.mem_univ m)

lemma bellmanOp_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {u : S → ℝ} (hu : ∀ i, 0 ≤ u i) (i : S) :
    0 ≤ bellmanOp ch u i := by
  rw [bellmanOp, Finset.le_inf'_iff]
  intro m _
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (ch.trans_stoch.nonneg i j) (ch.drop_mem_icc j m).1) (hu j)

lemma bellmanOp_mono {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {u₁ u₂ : S → ℝ} (h : ∀ i, u₁ i ≤ u₂ i) (i : S) :
    bellmanOp ch u₁ i ≤ bellmanOp ch u₂ i := by
  simp only [bellmanOp]
  rw [Finset.le_inf'_iff]
  intro m _
  refine (Finset.inf'_le _ (Finset.mem_univ m)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hwt : 0 ≤ ch.transMat i j * ch.dropProb j m :=
    mul_nonneg (ch.trans_stoch.nonneg i j) (ch.drop_mem_icc j m).1
  exact mul_le_mul_of_nonneg_left (h j) hwt

lemma bellmanOp_le_errMatrix_mulVec {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (u : S → ℝ) (i : S) :
    bellmanOp ch u i ≤ (errMatrix ch v *ᵥ u) i := by
  simp only [bellmanOp_apply ch, Matrix.mulVec, dotProduct, errMatrix_apply ch]
  exact Finset.inf'_le _ (Finset.mem_univ (v i))

lemma exists_errMatrix_mulVec_eq_bellmanOp {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) (u : S → ℝ) :
    ∃ v : S → Fin M, errMatrix ch v *ᵥ u = bellmanOp ch u := by
  have hex : ∀ i : S, ∃ m : Fin M,
      (∑ j : S, ch.transMat i j * ch.dropProb j m * u j) = bellmanOp ch u i := by
    intro i
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun m : Fin M ↦ ∑ j : S, ch.transMat i j * ch.dropProb j m * u j)
    exact ⟨m, hm.symm⟩
  choose v hv using hex
  refine ⟨v, funext fun i ↦ ?_⟩
  simpa [Matrix.mulVec, dotProduct, errMatrix_apply] using hv i

lemma wordProduct_succ_cons {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {k : ℕ} (v₀ : S → Fin M) (vTail : Fin k → (S → Fin M)) :
    wordProduct ch (Fin.cons v₀ vTail) = errMatrix ch v₀ * wordProduct ch vTail := by
  rw [wordProduct_def ch, wordProduct_def ch, List.ofFn_succ]
  simp [List.prod_cons]

/-- Realizability of finite-horizon Bellman iterates as word products:
for any $k$ and $u$, there exists $\mathbf{v}_1,\dots,\mathbf{v}_k$ with
$\mathbf{E}(\mathbf{v}_1)\cdots\mathbf{E}(\mathbf{v}_k)u = T_{\mathrm{bell}}^k u$. -/
theorem exists_wordProduct_mulVec_eq_bellmanOp {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) (k : ℕ) (u : S → ℝ) :
    ∃ vSeq : Fin k → (S → Fin M), wordProduct ch vSeq *ᵥ u = (bellmanOp ch)^[k] u := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [wordProduct]
  | succ k ih =>
    obtain ⟨vTail, hvTail⟩ := ih
    obtain ⟨v₀, hv₀⟩ := exists_errMatrix_mulVec_eq_bellmanOp ch ((bellmanOp ch)^[k] u)
    refine ⟨Fin.cons v₀ vTail, ?_⟩
    rw [wordProduct_succ_cons, ← Matrix.mulVec_mulVec, hvTail, hv₀,
      ← Function.iterate_succ_apply' (bellmanOp ch) k u]

/-- Universal lower bound on arbitrary matrix-product actions via `bellmanOp`:
$(T_{\mathrm{bell}}^k u)_i \le (\mathbf{E}(\mathbf{v}_1)\cdots\mathbf{E}(\mathbf{v}_k) u)_i$
for any $u$ and any policy sequence $\mathbf{v}_1,\dots,\mathbf{v}_k$. -/
theorem bellmanOp_iterate_le_wordProduct_mulVec {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    [NeZero M] (ch : MarkovFadingChannel S M) (k : ℕ) (vSeq : Fin k → (S → Fin M))
    (u : S → ℝ) (i : S) :
    (bellmanOp ch)^[k] u i ≤ (wordProduct ch vSeq *ᵥ u) i := by
  induction k generalizing i with
  | zero =>
    simp [wordProduct]
  | succ k ih =>
    let vTail : Fin k → (S → Fin M) := fun l ↦ vSeq l.succ
    have hcons : vSeq = Fin.cons (vSeq 0) vTail := by
      ext l
      refine Fin.cases rfl (fun j ↦ rfl) l
    have htail_le : ∀ j, (bellmanOp ch)^[k] u j ≤ (wordProduct ch vTail *ᵥ u) j :=
      fun j ↦ ih vTail j
    have hstep1 : (bellmanOp ch)^[k + 1] u i ≤
        bellmanOp ch (wordProduct ch vTail *ᵥ u) i := by
      rw [Function.iterate_succ_apply']
      exact bellmanOp_mono ch htail_le i
    have hstep2 : bellmanOp ch (wordProduct ch vTail *ᵥ u) i ≤
        (errMatrix ch (vSeq 0) *ᵥ (wordProduct ch vTail *ᵥ u)) i :=
      bellmanOp_le_errMatrix_mulVec ch (vSeq 0) (wordProduct ch vTail *ᵥ u) i
    calc (bellmanOp ch)^[k + 1] u i
        ≤ (errMatrix ch (vSeq 0) *ᵥ (wordProduct ch vTail *ᵥ u)) i := hstep1.trans hstep2
      _ = (wordProduct ch vSeq *ᵥ u) i := by
          nth_rw 2 [hcons]
          rw [wordProduct_succ_cons, Matrix.mulVec_mulVec]

/-- Core Bellman–spectral lower bound for necessity: for every $L \ge 1$, there exists a channel
state $i^\star$ satisfying $\lambda_\infty^L \le (T_{\mathrm{bell}}^L \mathbf{1})_{i^\star}$. -/
theorem exists_state_lambdaInf_pow_le_bellmanOp {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) {L : ℕ} (hL : 1 ≤ L) :
    ∃ iStar : S, lambdaInf ch ^ L ≤ (bellmanOp ch)^[L] (1 : S → ℝ) iStar := by
  obtain ⟨vSeq, hvSeq⟩ := exists_wordProduct_mulVec_eq_bellmanOp ch L (1 : S → ℝ)
  have hpr_le := perronRoot_le_sup'_mulVec_one (wordProduct_nonneg ch vSeq)
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : S ↦ (wordProduct ch vSeq *ᵥ (1 : S → ℝ)) i)
  refine ⟨iStar, ?_⟩
  have hinf_le : lambdaInf ch ≤ (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) :=
    (lambdaInf_le_lambdaL ch hL).trans (lambdaL_le_perronRoot_rpow ch vSeq)
  have hpow_le : lambdaInf ch ^ L ≤ Matrix.perronRoot (wordProduct ch vSeq) := by
    have hpow := pow_le_pow_left₀ (lambdaInf_nonneg ch) hinf_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    calc lambdaInf ch ^ L
        ≤ ((Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ))) ^ L := hpow
      _ = ((Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ))) ^ (L : ℝ) := by
          rw [Real.rpow_natCast]
      _ = Matrix.perronRoot (wordProduct ch vSeq) := by
          rw [← Real.rpow_mul (perronRoot_nonneg _), one_div_mul_cancel hL_pos.ne',
            Real.rpow_one]
  calc lambdaInf ch ^ L
      ≤ Matrix.perronRoot (wordProduct ch vSeq) := hpow_le
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (wordProduct ch vSeq *ᵥ (1 : S → ℝ)) i) :=
        hpr_le
    _ = (wordProduct ch vSeq *ᵥ (1 : S → ℝ)) iStar := hiStar
    _ = (bellmanOp ch)^[L] (1 : S → ℝ) iStar := congr_fun hvSeq iStar

end NecessityReachabilityAndBellman

attribute [nolint defsWithUnderscore]
  matSum rowProjMat errMatrix succMatrix wordProduct lambdaL lambdaInf bellmanOp

end Papers.arxiv_2104_04181

