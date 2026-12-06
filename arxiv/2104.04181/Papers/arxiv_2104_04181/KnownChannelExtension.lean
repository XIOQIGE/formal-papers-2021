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

public import Papers.arxiv_2104_04181.SpecialCases

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2104_04181.MatrixPrelims

/-!
# Known Current Channel State Extension (Theorem 2, Remarks 4 and 5)

Formalizes Section IV-A of the earlier `v1` preprint (omitted in `v3`; `v1 Assumption 3`,
`v1 Theorem 2`, `v1 Remark 4`): when the gateway knows $\mathbf{h}(t)$ prior to
scheduling at slot $t$, packet dropout probabilities are governed by $\mathbf{V}(\mathbf{v})$
(`v1 Section IV-A`) and $\tilde{\mathbf{V}}(\mathbf{v}) = \mathbf{I} - \mathbf{V}(\mathbf{v})$, with
error and success matrices $\mathbf{V}(\mathbf{v})\mathbf{M}$ and
$\tilde{\mathbf{V}}(\mathbf{v})\mathbf{M}$.

## Main declarations
- `Papers.arxiv_2104_04181.currDiagMat`, `currSuccDiagMat`, `currErrMatrix`, `currSuccMatrix`:
  matrices $\mathbf{V}(\mathbf{v})$, $\tilde{\mathbf{V}}(\mathbf{v})$,
  $\mathbf{V}(\mathbf{v})\mathbf{M}$, and $\tilde{\mathbf{V}}(\mathbf{v})\mathbf{M}$.
- `Papers.arxiv_2104_04181.currWordProduct`, `currLambdaL`, `currLambdaInf`, `currOptSel`:
  indicators $\lambda'_L$, $\lambda'_\infty = \lambda'_1$, and optimal selector $\mathbf{v}^\star$.
- `Papers.arxiv_2104_04181.currClosedLoopStepPMF`, `currClosedLoopKernel`, `currClosedLoopLaw`,
  `IsCurrStabilizable`: closed-loop Markov chain and stabilizability (`v1 Assumption 3`).
- `Papers.arxiv_2104_04181.theorem_2_necessity`, `theorem_2_sufficiency`, `theorem_2_iff`,
  `theorem_2_at_iff`: criterion $\rho_{\max}^2 \lambda'_\infty < 1$ (`v1 Theorem 2`).
- `Papers.arxiv_2104_04181.remark_4_currLambdaL_le_lambdaL`,
  `remark_4_currLambdaInf_le_lambdaInf`, `currLambdaInf_single_channel_eq_lambdaInf`,
  `remark_5_single_sensor_iff`: `v1` Remark 4 ( `v1` L962–979) and
  Remark 5 (`v1` L980–987).

## Source correspondence and notes
- Section IV-A (`v1` preprint, omitted in `v3`): `currDiagMat`, `currErrMatrix`,
  `currClosedLoopLaw`, `currLambdaL`, `currLambdaInf`, `currLambdaInf_eq_currLambdaL_one`,
  `theorem_2_iff`, `theorem_2_at_iff`.
- Remark 4 & Remark 5 (`v1` preprint, omitted in `v3`): proves
  $\mathbf{M}\mathbf{V}(\mathbf{v}^\star) \le \mathbf{E}(\mathbf{v})$
  (`transMat_mul_currDiagMat_opt_le_errMatrix`), $\lambda'_L \le \lambda_L$, and $\lambda'_\infty
  = \lambda_\infty$ with Theorem 1/2 equivalence at $N = M = 1$.
-/

public section

namespace Papers.arxiv_2104_04181
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S]

section KnownChannelMatricesAndIndicators
variable {M : ℕ}
/-- Diagonal packet dropout matrix $\mathbf{V}(\mathbf{v})$ (`v1 Section IV-A`) when the current
channel state is known prior to transmission. -/
def currDiagMat (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  Matrix.diagonal fun s ↦ ch.dropProb s (v s)
lemma currDiagMat_def (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    currDiagMat ch v = Matrix.diagonal fun s ↦ ch.dropProb s (v s) := by rfl
@[simp] lemma currDiagMat_apply (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currDiagMat ch v i j = if i = j then ch.dropProb i (v i) else 0 := by
  by_cases h : i = j <;> simp [currDiagMat_def ch, h]
lemma currDiagMat_nonneg (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    0 ≤ currDiagMat ch v i j := by
  by_cases h : i = j
  · subst h; simp [(ch.drop_mem_icc i (v i)).1]
  · simp [h]
/-- Diagonal packet success matrix $\tilde{\mathbf{V}}(\mathbf{v}) = \mathbf{I} -
\mathbf{V}(\mathbf{v})$ under known current channel state. -/
def currSuccDiagMat (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  Matrix.diagonal fun s ↦ 1 - ch.dropProb s (v s)
lemma currSuccDiagMat_def (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    currSuccDiagMat ch v = Matrix.diagonal fun s ↦ 1 - ch.dropProb s (v s) := by rfl
@[simp] lemma currSuccDiagMat_apply (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currSuccDiagMat ch v i j = if i = j then 1 - ch.dropProb i (v i) else 0 := by
  by_cases h : i = j <;> simp [currSuccDiagMat_def ch, h]
/-- Failed transmission transition matrix $\mathbf{V}(\mathbf{v})\mathbf{M}$ under known
current channel state. -/
def currErrMatrix (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  currDiagMat ch v * ch.transMat
lemma currErrMatrix_def (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    currErrMatrix ch v = currDiagMat ch v * ch.transMat := by rfl
@[simp] lemma currErrMatrix_apply (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currErrMatrix ch v i j = ch.dropProb i (v i) * ch.transMat i j := by
  rw [currErrMatrix_def ch, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · simp
/-- Successful transmission transition matrix $\tilde{\mathbf{V}}(\mathbf{v})\mathbf{M}$ under
known current channel state. -/
def currSuccMatrix (ch : MarkovFadingChannel S M) (v : S → Fin M) : Matrix S S ℝ :=
  currSuccDiagMat ch v * ch.transMat
lemma currSuccMatrix_def (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    currSuccMatrix ch v = currSuccDiagMat ch v * ch.transMat := by rfl
@[simp] lemma currSuccMatrix_apply (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currSuccMatrix ch v i j = (1 - ch.dropProb i (v i)) * ch.transMat i j := by
  rw [currSuccMatrix_def ch, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · simp
/-- Decomposition $\mathbf{V}(\mathbf{v})\mathbf{M} + \tilde{\mathbf{V}}(\mathbf{v})\mathbf{M}
= \mathbf{M}$. -/
theorem currErrMatrix_add_currSuccMatrix (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    currErrMatrix ch v + currSuccMatrix ch v = ch.transMat := by
  ext i j; simp only [Matrix.add_apply, currErrMatrix_apply ch, currSuccMatrix_apply ch]; ring
theorem currErrMatrix_nonneg (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    0 ≤ currErrMatrix ch v i j := by
  rw [currErrMatrix_apply]; exact mul_nonneg (ch.drop_mem_icc i (v i)).1 (ch.trans_stoch.nonneg i j)
theorem currSuccMatrix_nonneg (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    0 ≤ currSuccMatrix ch v i j := by
  rw [currSuccMatrix_apply]
  exact mul_nonneg (sub_nonneg.mpr (ch.drop_mem_icc i (v i)).2) (ch.trans_stoch.nonneg i j)
theorem currErrMatrix_le_transMat (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currErrMatrix ch v i j ≤ ch.transMat i j := by
  simpa using mul_le_of_le_one_left (ch.trans_stoch.nonneg i j) (ch.drop_mem_icc i (v i)).2
theorem currErrMatrix_isRowSubstochastic (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    (currErrMatrix ch v).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  exact ⟨currErrMatrix_nonneg ch v, fun i ↦
    (Finset.sum_le_sum fun j _ ↦ currErrMatrix_le_transMat ch v i j).trans_eq
      (ch.trans_stoch.row_sum i)⟩
theorem currSuccMatrix_isRowSubstochastic (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    (currSuccMatrix ch v).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]; refine ⟨currSuccMatrix_nonneg ch v, fun i ↦ ?_⟩
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (ch.trans_stoch.row_sum i)
  simpa using mul_le_of_le_one_left (ch.trans_stoch.nonneg i j)
    (sub_le_self 1 (ch.drop_mem_icc i (v i)).1)
/-- Product $\mathbf{V}(\mathbf{v}_1)\mathbf{M}\cdots\mathbf{V}(\mathbf{v}_L)\mathbf{M}$
for a finite sequence of current-state channel-selection rules. -/
def currWordProduct (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    Matrix S S ℝ := (List.ofFn fun l : Fin L ↦ currErrMatrix ch (vSeq l)).prod
lemma currWordProduct_def (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) :
    currWordProduct ch vSeq = (List.ofFn fun l : Fin L ↦ currErrMatrix ch (vSeq l)).prod := by rfl
@[simp] lemma currWordProduct_zero (ch : MarkovFadingChannel S M) (vSeq : Fin 0 → (S → Fin M)) :
    currWordProduct ch vSeq = 1 := by
  let _ := ch.transMat
  simp [currWordProduct]
lemma currWordProduct_succ_cons (ch : MarkovFadingChannel S M) {k : ℕ}
    (v₀ : S → Fin M) (vTail : Fin k → (S → Fin M)) :
    currWordProduct ch (Fin.cons v₀ vTail) = currErrMatrix ch v₀ * currWordProduct ch vTail := by
  rw [currWordProduct_def ch, currWordProduct_def ch, List.ofFn_succ]; simp [List.prod_cons]
theorem currWordProduct_isRowSubstochastic (ch : MarkovFadingChannel S M) {L : ℕ}
    (vSeq : Fin L → (S → Fin M)) : (currWordProduct ch vSeq).IsRowSubstochastic := by
  dsimp only [currWordProduct]; revert vSeq
  induction L with
  | zero => intro _; simp only [List.ofFn_zero, List.prod_nil]; exact Matrix.isRowSubstochastic_one
  | succ L ih =>
    intro vSeq; rw [List.ofFn_succ, List.prod_cons]
    exact (currErrMatrix_isRowSubstochastic ch (vSeq 0)).mul (ih (fun l ↦ vSeq l.succ))
lemma currWordProduct_nonneg (ch : MarkovFadingChannel S M) {L : ℕ}
    (vSeq : Fin L → (S → Fin M)) (i j : S) : 0 ≤ currWordProduct ch vSeq i j :=
  (currWordProduct_isRowSubstochastic ch vSeq).nonneg i j
private lemma perronRoot_le_sup'_mulVec_one' {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ 1) i) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]; refine (gelfandRadius_le_norm (A.map Complex.ofReal)).trans ?_
  rw [Matrix.linfty_opNorm_def]
  let supVal : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ 1) i)
  have hsup_nn : 0 ≤ supVal := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : 0 ≤ (A *ᵥ 1) i₀ := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun j _ ↦ hA i₀ j
    exact h0.trans (Finset.le_sup' (fun i ↦ (A *ᵥ 1) i) (Finset.mem_univ i₀))
  have hrow : ∀ i ∈ Finset.univ, ∑ j : ι, ‖(A.map Complex.ofReal) i j‖₊ ≤ supVal.toNNReal := by
    intro i _; rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal supVal hsup_nn]
    have hsum_eq : ∑ j : ι, (‖(A.map Complex.ofReal) i j‖₊ : ℝ) = (A *ᵥ 1) i := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
    rw [hsum_eq]; exact Finset.le_sup' (fun i' ↦ (A *ᵥ 1) i') (Finset.mem_univ i)
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le hrow)).trans_eq (Real.coe_toNNReal supVal hsup_nn)
theorem perronRoot_currWordProduct_le_one [Nonempty S] (ch : MarkovFadingChannel S M) {L : ℕ}
    (vSeq : Fin L → (S → Fin M)) : Matrix.perronRoot (currWordProduct ch vSeq) ≤ 1 := by
  have hsub := currWordProduct_isRowSubstochastic ch vSeq
  refine (perronRoot_le_sup'_mulVec_one' hsub.nonneg).trans ?_
  rw [Finset.sup'_le_iff]; intro i _; simpa [Matrix.mulVec, dotProduct] using hsub.rowSum_le_one i
/-- Length-$L$ spectral quality indicator $\lambda'_L$ under known current channel state
(`v1 Section IV-A`). -/
noncomputable def currLambdaL [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun vSeq : Fin L → (S → Fin M) ↦ (Matrix.perronRoot (currWordProduct ch vSeq)) ^ (1 / (L : ℝ))
lemma currLambdaL_def [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) :
    currLambdaL ch L = Finset.univ.inf' Finset.univ_nonempty fun vSeq : Fin L → (S → Fin M) ↦
    (Matrix.perronRoot (currWordProduct ch vSeq)) ^ (1 / (L : ℝ)) := by rfl
/-- Asymptotic spectral quality indicator $\lambda'_\infty = \liminf_{L\to\infty} \lambda'_L$
under known current channel state (`v1 Section IV-A`). -/
noncomputable def currLambdaInf [NeZero M] (ch : MarkovFadingChannel S M) : ℝ :=
  Filter.liminf (currLambdaL ch) Filter.atTop
lemma currLambdaInf_def [NeZero M] (ch : MarkovFadingChannel S M) :
    currLambdaInf ch = Filter.liminf (currLambdaL ch) Filter.atTop := by rfl
theorem currLambdaL_nonneg [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) :
    0 ≤ currLambdaL ch L := by
  rw [currLambdaL_def ch, Finset.le_inf'_iff]
  exact fun vSeq _ ↦ Real.rpow_nonneg (perronRoot_nonneg _) _
theorem currLambdaL_le_one [Nonempty S] [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) :
    currLambdaL ch L ≤ 1 := by
  obtain ⟨vSeq⟩ : Nonempty (Fin L → (S → Fin M)) := inferInstance
  exact (Finset.inf'_le _ (Finset.mem_univ vSeq)).trans
    (Real.rpow_le_one (perronRoot_nonneg _) (perronRoot_currWordProduct_le_one ch vSeq)
      (by positivity))
/-- Pointwise optimal channel selector $\mathbf{v}^\star(s) \in \arg\min_{m} d_{s, m}$ minimizing
the packet dropout probability at each current channel state $s$. -/
noncomputable def currOptSel [NeZero M] (ch : MarkovFadingChannel S M) (s : S) : Fin M :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin M ↦ ch.dropProb s m)).choose
theorem currOptSel_spec [NeZero M] (ch : MarkovFadingChannel S M) (s : S) :
    Finset.univ.inf' Finset.univ_nonempty (fun m : Fin M ↦ ch.dropProb s m) =
    ch.dropProb s (currOptSel ch s) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin M ↦ ch.dropProb s m)).choose_spec.2
theorem currOptSel_le [NeZero M] (ch : MarkovFadingChannel S M) (s : S) (m : Fin M) :
    ch.dropProb s (currOptSel ch s) ≤ ch.dropProb s m := by
  rw [← currOptSel_spec ch s]
  exact Finset.inf'_le (fun m' : Fin M ↦ ch.dropProb s m') (Finset.mem_univ m)
private noncomputable abbrev optErrMat [NeZero M] (ch : MarkovFadingChannel S M) : Matrix S S ℝ :=
  currErrMatrix ch (currOptSel ch)
/-- Entrywise minimality $\mathbf{V}(\mathbf{v}^\star)\mathbf{M} \le
\mathbf{V}(\mathbf{v})\mathbf{M}$ for every channel selection rule $\mathbf{v}$. -/
theorem currErrMatrix_opt_le [NeZero M] (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    currErrMatrix ch (currOptSel ch) i j ≤ currErrMatrix ch v i j := by
  simp only [currErrMatrix_apply]
  exact mul_le_mul_of_nonneg_right (currOptSel_le ch i (v i)) (ch.trans_stoch.nonneg i j)
private lemma currWordProduct_const_opt [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) :
    currWordProduct ch (fun _ : Fin L ↦ currOptSel ch) = (optErrMat ch) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hcons : (fun _ : Fin (L + 1) ↦ currOptSel ch) =
        Fin.cons (currOptSel ch) (fun _ : Fin L ↦ currOptSel ch) := by
      ext l; exact Fin.cases rfl (fun _ ↦ rfl) l
    rw [hcons, currWordProduct_succ_cons, ih, pow_succ']
theorem currWordProduct_opt_le [NeZero M] (ch : MarkovFadingChannel S M) {L : ℕ}
    (vSeq : Fin L → (S → Fin M)) (i j : S) :
    ((currErrMatrix ch (currOptSel ch)) ^ L) i j ≤ currWordProduct ch vSeq i j := by
  revert vSeq
  induction L generalizing i j with
  | zero => intro vSeq; simp
  | succ L ih =>
    intro vSeq; let vTail : Fin L → (S → Fin M) := fun l ↦ vSeq l.succ
    have hcons : vSeq = Fin.cons (vSeq 0) vTail := by
      ext l; exact Fin.cases rfl (fun _ ↦ rfl) l
    rw [pow_succ', hcons, currWordProduct_succ_cons, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul (currErrMatrix_opt_le ch (vSeq 0) i k)
      (ih k j vTail) (pow_apply_nonneg (currErrMatrix_nonneg ch (currOptSel ch)) L k j)
      (currErrMatrix_nonneg ch (vSeq 0) i k)
/-- Exact collapse $\lambda'_L = \rho(\mathbf{V}(\mathbf{v}^\star)\mathbf{M})$ for all
$L \ge 1$ (`v1 Section IV-A`). -/
theorem currLambdaL_eq [NeZero M] (ch : MarkovFadingChannel S M) {L : ℕ} (hL : 1 ≤ L) :
    currLambdaL ch L = Matrix.perronRoot (currErrMatrix ch (currOptSel ch)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL; refine le_antisymm ?_ ?_
  · refine (Finset.inf'_le _ (Finset.mem_univ (fun _ : Fin L ↦ currOptSel ch))).trans ?_
    rw [currWordProduct_const_opt, perronRoot_pow _ hL,
      ← Real.rpow_natCast (Matrix.perronRoot _) L, ← Real.rpow_mul (perronRoot_nonneg _),
      mul_one_div_cancel hL_pos.ne', Real.rpow_one]
  · rw [currLambdaL_def, Finset.le_inf'_iff]; intro vSeq _
    have hentry := perronRoot_le_of_entrywise_le
      (fun i j ↦ pow_apply_nonneg (currErrMatrix_nonneg ch (currOptSel ch)) L i j)
      (currWordProduct_opt_le ch vSeq)
    rw [perronRoot_pow _ hL, ← Real.rpow_natCast (Matrix.perronRoot _) L] at hentry
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (perronRoot_nonneg (optErrMat ch)) (L : ℝ)) hentry
      (by positivity : 0 ≤ 1 / (L : ℝ))
    rwa [← Real.rpow_mul (perronRoot_nonneg _), mul_one_div_cancel hL_pos.ne',
      Real.rpow_one] at hrpow
/-- Exact formula $\lambda'_\infty = \rho(\mathbf{V}(\mathbf{v}^\star)\mathbf{M})$. -/
theorem currLambdaInf_eq_perronRoot [NeZero M] (ch : MarkovFadingChannel S M) :
    currLambdaInf ch = Matrix.perronRoot (currErrMatrix ch (currOptSel ch)) := by
  rw [currLambdaInf_def]
  have hev : currLambdaL ch =ᶠ[Filter.atTop] fun _ : ℕ ↦ Matrix.perronRoot (optErrMat ch) :=
    Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ currLambdaL_eq ch hL⟩
  exact (tendsto_const_nhds.congr' hev.symm).liminf_eq
/-- Identity $\lambda'_\infty = \lambda'_1$ (`v1 Section IV-A`). -/
theorem currLambdaInf_eq_currLambdaL_one [NeZero M] (ch : MarkovFadingChannel S M) :
    currLambdaInf ch = currLambdaL ch 1 := by
  rw [currLambdaInf_eq_perronRoot, currLambdaL_eq ch le_rfl]
theorem currLambdaInf_nonneg [NeZero M] (ch : MarkovFadingChannel S M) : 0 ≤ currLambdaInf ch := by
  rw [currLambdaInf_eq_perronRoot ch]; exact perronRoot_nonneg _
theorem currLambdaInf_le_one [Nonempty S] [NeZero M] (ch : MarkovFadingChannel S M) :
    currLambdaInf ch ≤ 1 := by
  rw [currLambdaInf_eq_currLambdaL_one]; exact currLambdaL_le_one ch 1

end KnownChannelMatricesAndIndicators

section KnownChannelClosedLoop
/-- One-step closed-loop AoI-and-channel transition PMF under Assumption 3
(`v1 Assumption 3`): at slot $t$, current channel state `st.2 = h(t)` is known, packet
reception outcomes depend on `st.2` and `π st.1 st.2`, and `h(t+1)` transitions via
`ch.channelPMF st.2`. -/
noncomputable def currClosedLoopStepPMF {N M : ℕ} (ch : MarkovFadingChannel S M)
    (π : Policy N M S) (st : (Fin N → ℕ) × S) : PMF ((Fin N → ℕ) × S) :=
  (jointOutcomePMF ch st.2 (π st.1 st.2)).bind fun γ ↦
    (ch.channelPMF st.2).map fun s_next ↦ (fun n ↦ if γ n then 1 else st.1 n + 1, s_next)
lemma currClosedLoopStepPMF_def {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (st : (Fin N → ℕ) × S) :
    currClosedLoopStepPMF ch π st = (jointOutcomePMF ch st.2 (π st.1 st.2)).bind fun γ ↦
    (ch.channelPMF st.2).map fun s_next ↦ (fun n ↦ if γ n then 1 else st.1 n + 1, s_next) := by rfl
/-- Closed-loop Markov kernel under `v1` Assumption 3. -/
noncomputable def currClosedLoopKernel [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    Kernel ((Fin N → ℕ) × S) ((Fin N → ℕ) × S) := Kernel.ofPMF (currClosedLoopStepPMF ch π)
lemma currClosedLoopKernel_def [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    currClosedLoopKernel ch π = Kernel.ofPMF (currClosedLoopStepPMF ch π) := by rfl
instance instIsMarkovKernelCurrClosedLoopKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    IsMarkovKernel (currClosedLoopKernel ch π) := by
  dsimp only [currClosedLoopKernel]; infer_instance
/-- Closed-loop path probability measure started from `μ₀` under Assumption 3
(`TauCeti.Probability.markovChainLaw`). -/
noncomputable def currClosedLoopLaw [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    Measure (ℕ → (Fin N → ℕ) × S) :=
  TauCeti.Probability.markovChainLaw μ₀.toMeasure (currClosedLoopKernel ch π)
lemma currClosedLoopLaw_def [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    currClosedLoopLaw ch π μ₀ =
    TauCeti.Probability.markovChainLaw μ₀.toMeasure (currClosedLoopKernel ch π) := by rfl
instance instIsProbabilityMeasureCurrClosedLoopLaw [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsProbabilityMeasure (currClosedLoopLaw ch π μ₀) := by
  dsimp only [currClosedLoopLaw]; infer_instance
/-- Marginal distribution of the closed-loop AoI-and-channel state at time `t` under
Assumption 3. -/
noncomputable def currClosedLoopDist {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) : ℕ → PMF ((Fin N → ℕ) × S) :=
  iteratedPMF (currClosedLoopStepPMF ch π) μ₀
lemma currClosedLoopDist_def {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) :
    currClosedLoopDist ch π μ₀ = iteratedPMF (currClosedLoopStepPMF ch π) μ₀ := by rfl
@[simp] lemma currClosedLoopDist_zero {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) : currClosedLoopDist ch π μ₀ 0 = μ₀ := by
  rw [currClosedLoopDist_def ch, iteratedPMF_zero]
@[simp] lemma currClosedLoopDist_succ {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (t : ℕ) : currClosedLoopDist ch π μ₀ (t + 1) =
    (currClosedLoopDist ch π μ₀ t).bind (currClosedLoopStepPMF ch π) := by
  rw [currClosedLoopDist_def ch, iteratedPMF_succ, ← currClosedLoopDist_def ch]
theorem currClosedLoopDist_add {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (t k : ℕ) : currClosedLoopDist ch π μ₀ (t + k) =
    (currClosedLoopDist ch π μ₀ t).bind fun st ↦ currClosedLoopDist ch π (PMF.pure st) k := by
  simpa only [currClosedLoopDist_def] using iteratedPMF_add (currClosedLoopStepPMF ch π) μ₀ t k
theorem currClosedLoopDist_succ_pure {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (st : (Fin N → ℕ) × S) (k : ℕ) : currClosedLoopDist ch π (PMF.pure st) (k + 1) =
    (currClosedLoopStepPMF ch π st).bind fun st₁ ↦ currClosedLoopDist ch π (PMF.pure st₁) k := by
  simpa only [currClosedLoopDist_def] using iteratedPMF_succ_pure (currClosedLoopStepPMF ch π) st k
theorem currClosedLoopLaw_map_eval [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) (t : ℕ) :
    (currClosedLoopLaw ch π μ₀).map (fun ω ↦ ω t) = (currClosedLoopDist ch π μ₀ t).toMeasure :=
  markovChainLaw_map_eval_ofPMF (currClosedLoopStepPMF ch π) μ₀ t
/-- Expected trace estimation error at time `t` under Assumption 3. -/
noncomputable def currStepTraceMSE [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(currClosedLoopLaw ch π μ₀)
lemma currStepTraceMSE_def [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    currStepTraceMSE ch π μ₀ p n t =
    ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(currClosedLoopLaw ch π μ₀) := by rfl
theorem currStepTraceMSE_eq_lintegral_dist [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    currStepTraceMSE ch π μ₀ p n t =
    ∫⁻ st, ENNReal.ofReal (traceErr p (st.1 n)) ∂(currClosedLoopDist ch π μ₀ t).toMeasure :=
  lintegral_markovChainLaw_eval_ofPMF (currClosedLoopStepPMF ch π) μ₀
    (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n))) t
/-- Long-term average mean-square estimation error $J_n$ under Assumption 3. -/
noncomputable def currAvgMSE [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) : ℝ≥0∞ := Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞)) Filter.atTop
lemma currAvgMSE_def [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) :
    currAvgMSE ch π μ₀ p n = Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
    Filter.atTop := by rfl
theorem currAvgMSE_le_of_stepTraceMSE_le [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N) (B : ℝ) (t₀ : ℕ)
    (hfin : ∀ t < t₀, currStepTraceMSE ch π μ₀ p n t < ⊤)
    (hle : ∀ t, t₀ ≤ t → currStepTraceMSE ch π μ₀ p n t ≤ ENNReal.ofReal B) :
    currAvgMSE ch π μ₀ p n ≤ ENNReal.ofReal B := by
  rw [currAvgMSE_def]; let S₀ : ℝ≥0∞ := ∑ t ∈ Finset.range t₀, currStepTraceMSE ch π μ₀ p n t
  have hS₀ : S₀ ≠ ⊤ := ne_of_lt (ENNReal.sum_lt_top.mpr fun t ht ↦ hfin t (Finset.mem_range.mp ht))
  have hbound : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) ≤
        S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B := fun T hT ↦ by
    have hsplit : ∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t ≤
        S₀ + (T : ℝ≥0∞) * ENNReal.ofReal B := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T) (· < t₀)]
      exact add_le_add (Finset.sum_le_sum_of_subset fun t ht ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        ((Finset.sum_le_sum fun t ht ↦ hle t (not_lt.mp (Finset.mem_filter.mp ht).2)).trans
          ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq (by simp)))
    refine (ENNReal.div_le_div_right hsplit _).trans_eq ?_
    rw [ENNReal.add_div, mul_comm,
      ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top T)]
  have hlim : Filter.Tendsto (fun T : ℕ ↦ S₀ / (T : ℝ≥0∞) + ENNReal.ofReal B)
      Filter.atTop (nhds (0 + ENNReal.ofReal B)) :=
    Filter.Tendsto.add (by simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hS₀)) tendsto_const_nhds
  exact (Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hbound⟩)).trans_eq
    (by simpa using hlim.limsup_eq)
theorem currAvgMSE_eq_top_of_tendsto_atTop [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (p : DiscreteLTI l r) (n : Fin N)
    (hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ENNReal.ofReal C ≤ currStepTraceMSE ch π μ₀ p n t) :
    currAvgMSE ch π μ₀ p n = ⊤ := by
  rw [currAvgMSE_def, eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, _⟩ := exists_gt (a.toReal)
  have har : a < ENNReal.ofReal (max r 0 + 1) := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt ha)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left r 0])
  obtain ⟨t₀, ht₀⟩ := hdiv (2 * (max r 0 + 1))
  have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (max r 0 + 1) ≤
      (∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) := by
    rw [Filter.eventually_atTop]; refine ⟨2 * t₀ + 2, fun T hT ↦ ?_⟩
    have hsum_ge : ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (max r 0 + 1)) ≤
        ∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t :=
      calc ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (max r 0 + 1))
          = ∑ _t ∈ Finset.Ico t₀ T, ENNReal.ofReal (2 * (max r 0 + 1)) := by simp [Nat.card_Ico]
        _ ≤ ∑ t ∈ Finset.Ico t₀ T, currStepTraceMSE ch π μ₀ p n t :=
            Finset.sum_le_sum fun t ht ↦ ht₀ t (Finset.mem_Ico.mp ht).1
        _ ≤ ∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t :=
            Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    have hhalf : (T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1) ≤
        ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (max r 0 + 1)) := by
      have hreal : (T : ℝ) * (max r 0 + 1) ≤ ((T - t₀ : ℕ) : ℝ) * (2 * (max r 0 + 1)) := by
        have : (2 * t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 * t₀ ≤ T)
        rw [Nat.cast_sub (by omega)]; nlinarith [le_max_right r 0]
      rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_natCast (T - t₀),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg T), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc ENNReal.ofReal (max r 0 + 1)
        = ((T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1)) / (T : ℝ≥0∞) := by
          rw [mul_comm, ENNReal.mul_div_cancel_right
            (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top T)]
      _ ≤ (∑ t ∈ Finset.range T, currStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞) :=
          ENNReal.div_le_div_right (hhalf.trans hsum_ge) _
  exact har.trans_le (Filter.le_limsup_of_frequently_le hev.frequently)
/-- Average mean-square stability of policy `π` from initial state distribution `μ₀` under
`v1` Assumption 3. -/
def IsCurrStableUnder [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) : Prop :=
  (∑ n : Fin N, currAvgMSE ch π μ₀ (proc n) n) < ⊤
lemma isCurrStableUnder_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsCurrStableUnder ch proc π μ₀ ↔ (∑ n : Fin N, currAvgMSE ch π μ₀ (proc n) n) < ⊤ := by rfl
/-- Uniform mean-square stabilizability across all valid initial AoI and channel states under
`v1` Assumption 3 (`v1` Theorem 2). -/
def IsCurrStabilizable [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) : Prop :=
  ∃ π : Policy N M S, ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
    IsCurrStableUnder ch proc π (PMF.pure (φ₀, s₀))
lemma isCurrStabilizable_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsCurrStabilizable ch proc ↔
    ∃ π : Policy N M S, ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
    IsCurrStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl
/-- Stabilizability from a fixed initial AoI configuration `φ₀` and channel state `s₀` under
Assumption 3. -/
def IsCurrStabilizableAt [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) : Prop :=
  ∃ π : Policy N M S, IsCurrStableUnder ch proc π (PMF.pure (φ₀, s₀))
lemma isCurrStabilizableAt_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) : IsCurrStabilizableAt ch proc φ₀ s₀ ↔
    ∃ π : Policy N M S, IsCurrStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl
private lemma lintegral_toMeasure_finset_sum {α ι : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂p.toMeasure = ∑ i ∈ s, ∫⁻ x, f i x ∂p.toMeasure := by
  simp_rw [lintegral_toMeasure_eq_tsum, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
private lemma lintegral_currClosedLoopStepPMF
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (F : (Fin N → ℕ) × S → ℝ≥0∞) : ∫⁻ st', F st' ∂(currClosedLoopStepPMF ch π st).toMeasure =
    ∑ γ : Fin N → Bool, jointOutcomePMF ch st.2 (π st.1 st.2) γ *
    ∑ s_next : S, ch.channelPMF st.2 s_next *
    F (fun k ↦ if γ k then 1 else st.1 k + 1, s_next) := by
  rw [currClosedLoopStepPMF_def, lintegral_toMeasure_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; congr 1
  let stepFun : S → (Fin N → ℕ) × S := fun s_next ↦ (fun k ↦ if γ k then 1 else st.1 k + 1, s_next)
  rw [← PMF.toMeasure_map stepFun _ (measurable_of_countable stepFun),
    lintegral_map (measurable_of_countable F) (measurable_of_countable stepFun),
    lintegral_toMeasure_eq_sum]
/-- One-step expectation of a single-sensor observable `g (φ' n) s'` under
`currClosedLoopStepPMF`. -/
theorem lintegral_currClosedLoopStepPMF_sensor
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S)
    (n : Fin N) (g : ℕ → S → ℝ≥0∞) :
    ∫⁻ st', g (st'.1 n) st'.2 ∂(currClosedLoopStepPMF ch π st).toMeasure =
    sensorOutcomePMF ch st.2 ((π st.1 st.2).assign n) true *
    (∑ s_next : S, ch.channelPMF st.2 s_next * g 1 s_next) +
    sensorOutcomePMF ch st.2 ((π st.1 st.2).assign n) false *
    (∑ s_next : S, ch.channelPMF st.2 s_next * g (st.1 n + 1) s_next) := by
  rw [lintegral_currClosedLoopStepPMF]
  have hterm : ∀ γ : Fin N → Bool, jointOutcomePMF ch st.2 (π st.1 st.2) γ *
        (∑ s_next : S, ch.channelPMF st.2 s_next * g (if γ n then 1 else st.1 n + 1) s_next) =
      (if γ n = true then jointOutcomePMF ch st.2 (π st.1 st.2) γ else 0) *
        (∑ s_next : S, ch.channelPMF st.2 s_next * g 1 s_next) +
      (if γ n = false then jointOutcomePMF ch st.2 (π st.1 st.2) γ else 0) *
        (∑ s_next : S, ch.channelPMF st.2 s_next * g (st.1 n + 1) s_next) := fun γ ↦ by
    cases hγ : γ n <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, jointOutcomePMF_marginal_bool]

end KnownChannelClosedLoop

section Theorem2Necessity
private lemma sensorOutcomePMF_false_ge_opt {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (s : S) (o : Option (Fin M)) :
    ENNReal.ofReal (ch.dropProb s (currOptSel ch s)) ≤ sensorOutcomePMF ch s o false := by
  cases o with
  | none =>
    rw [sensorOutcomePMF_none, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ch.drop_mem_icc s (currOptSel ch s)).2
  | some m =>
    rw [sensorOutcomePMF_some_false]; exact ENNReal.ofReal_le_ofReal (currOptSel_le ch s m)
private lemma ofReal_dropProb_mul_channelPMF_sum {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (s : S) (v : S → ℝ) (hv : ∀ s₁, 0 ≤ v s₁) :
    ENNReal.ofReal (ch.dropProb s (currOptSel ch s)) *
      (∑ s₁ : S, ch.channelPMF s s₁ * ENNReal.ofReal (v s₁)) =
    ENNReal.ofReal (∑ s₁ : S, optErrMat ch s s₁ * v s₁) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun s₁ _ ↦
    mul_nonneg (currErrMatrix_nonneg ch (currOptSel ch) s s₁) (hv s₁), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [currErrMatrix_apply,
    ENNReal.ofReal_mul (mul_nonneg (ch.drop_mem_icc s (currOptSel ch s)).1
      (ch.trans_stoch.nonneg s s₁)),
    ENNReal.ofReal_mul (ch.drop_mem_icc s (currOptSel ch s)).1,
    MarkovFadingChannel.channelPMF_apply, mul_assoc]
private lemma currClosedLoopDist_aoi_ge_lower
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (n₀ : Fin N)
    (φ : Fin N → ℕ) (s : S) (m k : ℕ) (hm : m ≤ φ n₀) :
    ENNReal.ofReal (((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) s) ≤
    ∫⁻ st', (if m + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
    ∂(currClosedLoopDist ch π (PMF.pure (φ, s)) k).toMeasure := by
  induction k generalizing φ s m with
  | zero => rw [currClosedLoopDist_zero, PMF.toMeasure_pure, lintegral_dirac]; simp [hm]
  | succ k ih =>
    rw [currClosedLoopDist_succ_pure, lintegral_toMeasure_bind]
    have hstep_le : ∫⁻ st₁, (if m + 1 ≤ st₁.1 n₀ then
          ENNReal.ofReal (((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) st₁.2) else 0)
          ∂(currClosedLoopStepPMF ch π (φ, s)).toMeasure ≤
        ∑' st₁ : (Fin N → ℕ) × S, currClosedLoopStepPMF ch π (φ, s) st₁ *
          ∫⁻ st', (if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
            ∂(currClosedLoopDist ch π (PMF.pure st₁) k).toMeasure := by
      rw [lintegral_toMeasure_eq_tsum]
      refine tsum_le_tsum fun st₁ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hst₁ : m + 1 ≤ st₁.1 n₀
      · simp only [hst₁, ↓reduceIte]; rw [show m + (k + 1) = (m + 1) + k by omega]
        exact ih st₁.1 st₁.2 (m + 1) hst₁
      · simp [hst₁]
    refine le_trans ?_ hstep_le
    rw [lintegral_currClosedLoopStepPMF_sensor ch π (φ, s) n₀
      (fun a s_next ↦ if m + 1 ≤ a then
        ENNReal.ofReal (((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) s_next) else 0)]
    have hm1 : m + 1 ≤ φ n₀ + 1 := by omega
    simp only [hm1, ↓reduceIte]; refine le_trans ?_ le_add_self
    have hvec_nn : ∀ s_next : S, 0 ≤ ((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) s_next := fun s_next ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun r _ ↦
        pow_apply_nonneg (currErrMatrix_nonneg ch (currOptSel ch)) k s_next r
    calc ENNReal.ofReal (((optErrMat ch) ^ (k + 1) *ᵥ (1 : S → ℝ)) s)
        = ENNReal.ofReal (ch.dropProb s (currOptSel ch s)) * ∑ s_next : S, ch.channelPMF s s_next *
            ENNReal.ofReal (((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) s_next) := by
          rw [ofReal_dropProb_mul_channelPMF_sum ch s _ hvec_nn]; congr 1
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      _ ≤ sensorOutcomePMF ch s ((π φ s).assign n₀) false * ∑ s_next : S, ch.channelPMF s s_next *
            ENNReal.ofReal (((optErrMat ch) ^ k *ᵥ (1 : S → ℝ)) s_next) :=
          mul_le_mul_of_nonneg_right
            (sensorOutcomePMF_false_ge_opt ch s ((π φ s).assign n₀)) zero_le
private lemma currClosedLoopDist_snd_apply {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (φ₀ : Fin N → ℕ) (s₀ : S) (t : ℕ) (s' : S) :
    ∑' φ : Fin N → ℕ, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t (φ, s') =
    ENNReal.ofReal ((ch.transMat ^ t) s₀ s') := by
  induction t generalizing s' with
  | zero =>
    rw [currClosedLoopDist_zero, pow_zero]
    by_cases hs : s₀ = s'
    · subst hs; rw [Matrix.one_apply_eq, ENNReal.ofReal_one, tsum_eq_single φ₀]
      · simp
      · intro φ hφ; simp [hφ]
    · rw [Matrix.one_apply_ne hs, ENNReal.ofReal_zero]
      exact tsum_eq_zero_iff.mpr fun φ ↦ by simp [Ne.symm hs]
  | succ t ih =>
    rw [currClosedLoopDist_succ]
    simp_rw [fun φ : Fin N → ℕ ↦ (PMF.bind_apply _ _ (φ, s') :
      ((currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t).bind (currClosedLoopStepPMF ch π))
        (φ, s') = _)]
    rw [tsum_comm]
    have hstep_sum : ∀ st : (Fin N → ℕ) × S,
        (∑' φ : Fin N → ℕ, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t st *
          currClosedLoopStepPMF ch π st (φ, s')) =
        currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t st * ch.channelPMF st.2 s' := by
      intro st; rw [ENNReal.tsum_mul_left]; congr 1
      rw [currClosedLoopStepPMF_def]; simp only [PMF.bind_apply, PMF.map_apply]; rw [tsum_comm]
      have hγ_term : ∀ γ : Fin N → Bool,
          (∑' φ : Fin N → ℕ, jointOutcomePMF ch st.2 (π st.1 st.2) γ *
            ∑' a : S, if (φ, s') = (fun n ↦ if γ n then 1 else st.1 n + 1, a) then
              ch.channelPMF st.2 a else 0) =
          jointOutcomePMF ch st.2 (π st.1 st.2) γ * ch.channelPMF st.2 s' := by
        intro γ; rw [ENNReal.tsum_mul_left]; congr 1
        rw [tsum_eq_single (fun n ↦ if γ n then 1 else st.1 n + 1)]
        · rw [tsum_eq_single s']
          · simp
          · intro a ha; simp [Ne.symm ha]
        · intro φ hφ; exact tsum_eq_zero_iff.mpr fun a ↦ by
            have hne : (φ, s') ≠ (fun n ↦ if γ n then 1 else st.1 n + 1, a) := fun h ↦
              hφ (Prod.mk.inj h).1
            simp [hne]
      rw [tsum_congr fun γ ↦ by convert hγ_term γ]
      rw [ENNReal.tsum_mul_right, (jointOutcomePMF ch st.2 (π st.1 st.2)).tsum_coe, one_mul]
    simp_rw [hstep_sum]
    have hswap : (∑' p : (Fin N → ℕ) × S,
          currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t p * ch.channelPMF p.2 s') =
        ∑' r : S, (∑' φ : Fin N → ℕ, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t (φ, r)) *
          ch.channelPMF r s' := by
      rw [tsum_prod', tsum_comm]
      refine tsum_congr fun r ↦ ?_; dsimp only; rw [ENNReal.tsum_mul_right]
    rw [hswap, tsum_fintype, pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        mul_nonneg (pow_apply_nonneg ch.trans_stoch.nonneg t s₀ r) (ch.trans_stoch.nonneg r s')]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih r, MarkovFadingChannel.channelPMF_apply,
      ENNReal.ofReal_mul (pow_apply_nonneg ch.trans_stoch.nonneg t s₀ r)]
private lemma exists_pow_transMat_pos_uniform [Nonempty S]
    {M : ℕ} (ch : MarkovFadingChannel S M) (s₀ : S) :
    ∃ K₀ : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t : ℕ, K₀ ≤ t → ∀ s' : S, δ₀ ≤ (ch.transMat ^ t) s₀ s' := by
  obtain ⟨K₀, _, hK₀⟩ := primitive_exists_pow_pos ch.trans_irr ch.trans_ap
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S ↦ (ch.transMat ^ K₀) p.1 p.2)
  refine ⟨K₀, δ₀, (Finset.lt_inf'_iff _).mpr fun p _ ↦ hK₀ p.1 p.2, fun t ht s' ↦ ?_⟩
  rw [show t = (t - K₀) + K₀ by omega, pow_add, Matrix.mul_apply]
  calc δ₀ = (∑ r : S, (ch.transMat ^ (t - K₀)) s₀ r) * δ₀ := by
        rw [(ch.trans_stoch.pow (t - K₀)).row_sum s₀, one_mul]
    _ = ∑ r : S, (ch.transMat ^ (t - K₀)) s₀ r * δ₀ := Finset.sum_mul _ _ _
    _ ≤ ∑ r : S, (ch.transMat ^ (t - K₀)) s₀ r * (ch.transMat ^ K₀) r s' :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun p : S × S ↦ (ch.transMat ^ K₀) p.1 p.2) (Finset.mem_univ (r, s')))
          (pow_apply_nonneg ch.trans_stoch.nonneg (t - K₀) s₀ r)
private lemma exists_state_currLambdaInf_pow_le [Nonempty S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {m : ℕ} (hm : 1 ≤ m) :
    ∃ iStar : S, currLambdaInf ch ^ m ≤ (((optErrMat ch) ^ m) *ᵥ (1 : S → ℝ)) iStar := by
  let B : Matrix S S ℝ := (optErrMat ch) ^ m
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : S ↦ (B *ᵥ (1 : S → ℝ)) i)
  refine ⟨iStar, ?_⟩; rw [currLambdaInf_eq_perronRoot, ← perronRoot_pow _ hm]
  exact (perronRoot_le_sup'_mulVec_one'
    (pow_apply_nonneg (currErrMatrix_nonneg ch (currOptSel ch)) m)).trans_eq hiStar
private lemma sum_Icc_rpow_le_range {ρ : ℝ} (hρ : 0 ≤ ρ) (L a : ℕ) :
    (∑ m ∈ Finset.Icc 1 L, if m ≤ a then ρ ^ (2 * (m - 1)) else 0) ≤
    ∑ j ∈ Finset.range a, ρ ^ (2 * j) := by
  have hsub : (∑ m ∈ Finset.Icc 1 L, if m ≤ a then ρ ^ (2 * (m - 1)) else 0) =
      ∑ j ∈ Finset.range (min L a), ρ ^ (2 * j) := by
    rw [← Finset.sum_filter]; refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ _; rw [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        by omega⟩
    · intro _ _; rfl
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.min_le_right L a)) fun _ _ _ ↦ by positivity
/-- Necessity of `v1` Theorem 2: if a policy stabilizes all processes from an
initial state `(φ₀, s₀)` under `v1` Assumption 3, then
$\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_2_necessity [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : Policy N M S) (φ₀ : Fin N → ℕ) (s₀ : S)
    (hstab : IsCurrStableUnder ch proc π (PMF.pure (φ₀, s₀))) :
    rhoMax proc ^ 2 * currLambdaInf ch < 1 := by
  by_contra! hge
  obtain ⟨n₀, hn₀⟩ := exists_perronRoot_eq_rhoMax proc
  let ρ : ℝ := Matrix.perronRoot (proc n₀).matA; let lam : ℝ := currLambdaInf ch
  have hρ_nn : 0 ≤ ρ := perronRoot_nonneg _
  have hprod_ge : 1 ≤ ρ ^ 2 * lam := by dsimp only [ρ, lam]; rwa [hn₀]
  have hlam_pos : 0 < lam := by
    by_contra! h0; rw [le_antisymm h0 (currLambdaInf_nonneg ch), mul_zero] at hprod_ge; linarith
  obtain ⟨η, hη_pos, htrace_low⟩ := lemma_c_lower_sum (proc n₀)
  obtain ⟨K₀, δ₀, hδ₀_pos, htrans⟩ := exists_pow_transMat_pos_uniform ch s₀
  have hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t →
      ENNReal.ofReal C ≤ currStepTraceMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ t := by
    intro C; obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max C 0 / (η * δ₀ * lam))
    refine ⟨K₀ + L₀ + 1, fun t ht ↦ ?_⟩; let L : ℕ := t - K₀
    let pL := currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) (K₀ + L)
    let indM : ℕ → (Fin N → ℕ) × S → ℝ≥0∞ := fun m st' ↦ if m ≤ st'.1 n₀ then 1 else 0
    have hCL : C ≤ (η * δ₀ * lam) * (L : ℝ) := by
      have hcast : (L₀ : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : L₀ < L)
      have h1 := (div_lt_iff₀ (by positivity : 0 < η * δ₀ * lam)).mp (lt_trans hL₀ hcast)
      linarith [le_max_left C 0]
    rw [currStepTraceMSE_eq_lintegral_dist, show t = K₀ + L by omega]
    have hpoint : ∀ st' : (Fin N → ℕ) × S,
        ENNReal.ofReal η * (∑ m ∈ Finset.Icc 1 L, ENNReal.ofReal (ρ ^ (2 * (m - 1))) * indM m st') ≤
        ENNReal.ofReal (traceErr (proc n₀) (st'.1 n₀)) := fun st' ↦ by
      have hsum_eq : (∑ m ∈ Finset.Icc 1 L, ENNReal.ofReal (ρ ^ (2 * (m - 1))) * indM m st') =
          ENNReal.ofReal (∑ m ∈ Finset.Icc 1 L, if m ≤ st'.1 n₀ then ρ ^ (2 * (m - 1)) else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦
          if hm : m ≤ st'.1 n₀ then by simp only [hm, ↓reduceIte]; positivity
          else by simp only [hm, ↓reduceIte, le_rfl]]
        exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m ≤ st'.1 n₀ <;> simp [indM, hm]
      rw [hsum_eq, ← ENNReal.ofReal_mul hη_pos.le]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (sum_Icc_rpow_le_range hρ_nn L (st'.1 n₀))
          hη_pos.le).trans (htrace_low (st'.1 n₀)))
    have hlint : ENNReal.ofReal η * ∑ m ∈ Finset.Icc 1 L,
            ENNReal.ofReal (ρ ^ (2 * (m - 1))) * (∫⁻ st', indM m st' ∂pL.toMeasure) ≤
        ∫⁻ st', ENNReal.ofReal (traceErr (proc n₀) (st'.1 n₀)) ∂pL.toMeasure := by
      dsimp only [pL]; rw [Finset.mul_sum]
      simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← lintegral_toMeasure_finset_sum]
      exact lintegral_mono fun st' ↦ by rw [← Finset.mul_sum]; exact hpoint st'
    have htail_m : ∀ m ∈ Finset.Icc 1 L, ENNReal.ofReal δ₀ * ENNReal.ofReal (lam ^ m) ≤
        ∫⁻ st', indM m st' ∂pL.toMeasure := by
      intro m hm; rw [Finset.mem_Icc] at hm
      obtain ⟨iStar, hiStar⟩ := exists_state_currLambdaInf_pow_le ch hm.1
      let t₁ : ℕ := K₀ + (L - m); dsimp only [pL, indM]
      rw [show K₀ + L = t₁ + m by omega, currClosedLoopDist_add, lintegral_toMeasure_bind]
      calc ENNReal.ofReal δ₀ * ENNReal.ofReal (lam ^ m)
          ≤ ENNReal.ofReal ((ch.transMat ^ t₁) s₀ iStar) *
              ENNReal.ofReal (((optErrMat ch) ^ m *ᵥ (1 : S → ℝ)) iStar) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (htrans t₁ (by omega) iStar))
              (ENNReal.ofReal_le_ofReal hiStar) zero_le zero_le
        _ = ∑' φ : Fin N → ℕ, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t₁ (φ, iStar) *
              ENNReal.ofReal (((optErrMat ch) ^ m *ᵥ (1 : S → ℝ)) iStar) := by
            rw [← currClosedLoopDist_snd_apply ch π φ₀ s₀ t₁ iStar, ENNReal.tsum_mul_right]
        _ ≤ ∑' φ : Fin N → ℕ, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t₁ (φ, iStar) *
              ∫⁻ st', (if m ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
                ∂(currClosedLoopDist ch π (PMF.pure (φ, iStar)) m).toMeasure :=
            tsum_le_tsum fun φ ↦ mul_le_mul_of_nonneg_left
              (by simpa using currClosedLoopDist_aoi_ge_lower ch π n₀ φ iStar 0 m (Nat.zero_le _))
              zero_le
        _ ≤ ∑' st₁ : (Fin N → ℕ) × S, currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t₁ st₁ *
              ∫⁻ st', (if m ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
                ∂(currClosedLoopDist ch π (PMF.pure st₁) m).toMeasure := by
            rw [tsum_prod']; exact tsum_le_tsum fun φ ↦ le_tsum (f := fun b : S ↦
              currClosedLoopDist ch π (PMF.pure (φ₀, s₀)) t₁ (φ, b) *
                ∫⁻ st', (if m ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
                  ∂(currClosedLoopDist ch π (PMF.pure (φ, b)) m).toMeasure) iStar
    have hterm_m : ∀ m ∈ Finset.Icc 1 L, ENNReal.ofReal (δ₀ * lam) ≤
        ENNReal.ofReal (ρ ^ (2 * (m - 1))) * (∫⁻ st', indM m st' ∂pL.toMeasure) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1; have hm_eq : m = (m - 1) + 1 := by omega
      calc ENNReal.ofReal (δ₀ * lam)
          ≤ ENNReal.ofReal (ρ ^ (2 * (m - 1)) * (δ₀ * lam ^ m)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_eq : ρ ^ (2 * (m - 1)) * (δ₀ * lam ^ m) =
                (δ₀ * lam) * (ρ ^ 2 * lam) ^ (m - 1) := by
              calc ρ ^ (2 * (m - 1)) * (δ₀ * lam ^ m)
                  = ρ ^ (2 * (m - 1)) * (δ₀ * lam ^ ((m - 1) + 1)) := by rw [← hm_eq]
                _ = (δ₀ * lam) * (ρ ^ 2 * lam) ^ (m - 1) := by
                  rw [pow_succ', mul_pow, ← pow_mul]; ring
            rw [hpow_eq]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hprod_ge)
        _ = ENNReal.ofReal (ρ ^ (2 * (m - 1))) *
              (ENNReal.ofReal δ₀ * ENNReal.ofReal (lam ^ m)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hδ₀_pos.le]
        _ ≤ ENNReal.ofReal (ρ ^ (2 * (m - 1))) * (∫⁻ st', indM m st' ∂pL.toMeasure) :=
            mul_le_mul_of_nonneg_left (htail_m m hm) zero_le
    calc ENNReal.ofReal C
        ≤ ENNReal.ofReal (η * ((L : ℝ) * (δ₀ * lam))) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal η * ∑ _m ∈ Finset.Icc 1 L, ENNReal.ofReal (δ₀ * lam) := by
          rw [ENNReal.ofReal_mul hη_pos.le, ENNReal.ofReal_mul (Nat.cast_nonneg L),
            ENNReal.ofReal_natCast]; simp [Nat.card_Icc]
      _ ≤ ENNReal.ofReal η * ∑ m ∈ Finset.Icc 1 L, ENNReal.ofReal (ρ ^ (2 * (m - 1))) *
            (∫⁻ st', indM m st' ∂pL.toMeasure) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_m) zero_le
      _ ≤ ∫⁻ st', ENNReal.ofReal (traceErr (proc n₀) (st'.1 n₀)) ∂pL.toMeasure := hlint
  have havg_top := currAvgMSE_eq_top_of_tendsto_atTop ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ hdiv
  rw [isCurrStableUnder_iff] at hstab
  have hle_sum : currAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ ≤
      ∑ n : Fin N, currAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n :=
    Finset.single_le_sum (f := fun n ↦ currAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n)
      (fun _ _ ↦ zero_le) (Finset.mem_univ n₀)
  rw [havg_top] at hle_sum; exact not_lt_of_ge hle_sum hstab

end Theorem2Necessity

section Theorem2Sufficiency
/-- Sensor achieving the maximum current AoI in `φ : Fin N → ℕ`. -/
noncomputable def maxAoISensor {N : ℕ} [NeZero N] (φ : Fin N → ℕ) : Fin N :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty φ).choose
theorem maxAoISensor_spec {N : ℕ} [NeZero N] (φ : Fin N → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty φ = φ (maxAoISensor φ) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty φ).choose_spec.2
theorem le_maxAoISensor {N : ℕ} [NeZero N] (φ : Fin N → ℕ) (k : Fin N) :
    φ k ≤ φ (maxAoISensor φ) := by
  rw [← maxAoISensor_spec φ]; exact Finset.le_sup' φ (Finset.mem_univ k)
/-- Stabilizing stationary scheduling policy under `v1` Assumption 3:
persistently schedules a maximum-AoI sensor on the state-wise optimal channel `currOptSel ch s`. -/
noncomputable def currStabilizingPolicy {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) : Policy N M S :=
  fun φ s ↦ AdmissibleAction.single N M (maxAoISensor φ) (currOptSel ch s)
lemma currStabilizingPolicy_def {N M : ℕ} [NeZero N] [NeZero M] (ch : MarkovFadingChannel S M) :
    currStabilizingPolicy ch =
    fun φ s ↦ AdmissibleAction.single N M (maxAoISensor φ) (currOptSel ch s) := by rfl
private noncomputable abbrev optDist {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) (φ : Fin N → ℕ) (s : S) (K : ℕ) : PMF ((Fin N → ℕ) × S) :=
  currClosedLoopDist ch (currStabilizingPolicy ch) (PMF.pure (φ, s)) K
private def competitors {N : ℕ} (n₀ : Fin N) (φ : Fin N → ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ k ≠ n₀ ∧ φ n₀ ≤ φ k
private lemma competitors_card_le {N : ℕ} (n₀ : Fin N) (φ : Fin N → ℕ) :
    (competitors n₀ φ).card ≤ N - 1 := by
  have hsub : competitors n₀ φ ⊆ Finset.univ.erase n₀ := fun k hk ↦ by
    rw [competitors, Finset.mem_filter] at hk
    exact Finset.mem_erase.mpr ⟨hk.2.1, Finset.mem_univ k⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)
private noncomputable def currNoResetMat {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) : ℕ → ℕ → Matrix S S ℝ
  | _, 0 => 1
  | 0, K + 1 => optErrMat ch * currNoResetMat ch 0 K
  | c + 1, K + 1 =>
      optErrMat ch * currNoResetMat ch (c + 1) K + ch.transMat * currNoResetMat ch c K
private lemma currNoResetMat_zero_left {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) (K : ℕ) :
    currNoResetMat ch 0 K = (optErrMat ch) ^ K := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [currNoResetMat, ih, pow_succ']
private lemma currNoResetMat_nonneg {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (c K : ℕ) (i j : S) : 0 ≤ currNoResetMat ch c K i j := by
  induction K generalizing c i j with
  | zero => by_cases h : i = j <;> simp [currNoResetMat, Matrix.one_apply, h]
  | succ K ih =>
    cases c with
    | zero =>
      simp only [currNoResetMat, Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ ↦
        mul_nonneg (currErrMatrix_nonneg ch (currOptSel ch) i r) (ih 0 r j)
    | succ c =>
      simp only [currNoResetMat, Matrix.add_apply, Matrix.mul_apply]
      exact add_nonneg
        (Finset.sum_nonneg fun r _ ↦
          mul_nonneg (currErrMatrix_nonneg ch (currOptSel ch) i r) (ih (c + 1) r j))
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (ch.trans_stoch.nonneg i r) (ih c r j))
private lemma currNoResetMat_succ_succ_eq {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (c K : ℕ) : currNoResetMat ch (c + 1) (K + 1) =
    (optErrMat ch) ^ (K + 1) + ∑ j ∈ Finset.range (K + 1),
    (optErrMat ch) ^ (K - j) * (ch.transMat * currNoResetMat ch c j) := by
  induction K with
  | zero => simp [currNoResetMat]
  | succ K ih =>
    change optErrMat ch * currNoResetMat ch (c + 1) (K + 1) +
        ch.transMat * currNoResetMat ch c (K + 1) =
      (optErrMat ch) ^ (K + 2) + ∑ j ∈ Finset.range (K + 2),
          (optErrMat ch) ^ ((K + 1) - j) * (ch.transMat * currNoResetMat ch c j)
    have hpow : optErrMat ch * (optErrMat ch) ^ (K + 1) = (optErrMat ch) ^ (K + 2) :=
      (pow_succ' _ (K + 1)).symm
    have hsum : (∑ j ∈ Finset.range (K + 1),
          optErrMat ch * ((optErrMat ch) ^ (K - j) * (ch.transMat * currNoResetMat ch c j))) =
        ∑ j ∈ Finset.range (K + 1),
          (optErrMat ch) ^ ((K + 1) - j) * (ch.transMat * currNoResetMat ch c j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Matrix.mul_assoc, show (K + 1) - j = (K - j) + 1 by omega, pow_succ']
    conv_lhs => rw [ih, Matrix.mul_add, Matrix.mul_sum, hpow, hsum]
    rw [add_assoc, ← one_mul (ch.transMat * currNoResetMat ch c (K + 1)),
      ← pow_zero (optErrMat ch), ← Nat.sub_self (K + 1), ← Finset.sum_range_succ]
private lemma exists_currNoResetMat_bound {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {C q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (hpow : ∀ (k : ℕ) (i j : S), |((optErrMat ch) ^ k) i j| ≤ C * q ^ k) (c : ℕ) :
    ∃ C_c : ℝ, 0 < C_c ∧ ∀ (K : ℕ) (i j : S),
    currNoResetMat ch c K i j ≤ C_c * ((K + 1 : ℝ) ^ c) * q ^ K := by
  induction c with
  | zero =>
    refine ⟨C, hC, fun K i j ↦ ?_⟩
    rw [currNoResetMat_zero_left]; simpa using (le_abs_self _).trans (hpow K i j)
  | succ c ih =>
    obtain ⟨C_c, hCc_pos, hCc⟩ := ih
    let d : ℝ := (Fintype.card S : ℝ); let C' : ℝ := max 1 (C + d * C * C_c / q)
    refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun K i j ↦ ?_⟩
    cases K with
    | zero =>
      have h1 : currNoResetMat ch (c + 1) 0 i j ≤ 1 := by
        by_cases h : i = j <;> simp [currNoResetMat, Matrix.one_apply, h]
      calc currNoResetMat ch (c + 1) 0 i j ≤ 1 := h1
        _ ≤ C' := le_max_left _ _
        _ = C' * (((0 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ 0 := by simp
    | succ K =>
      rw [currNoResetMat_succ_succ_eq]; simp only [Matrix.add_apply, Matrix.sum_apply]
      have hK2_ge1 : (1 : ℝ) ≤ ((K + 1 : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 2)
      have hfirst : ((optErrMat ch) ^ (K + 1)) i j ≤
          C * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ (K + 1) := by
        have h1 : C ≤ C * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) := by
          simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hK2_ge1) hC.le
        exact ((le_abs_self _).trans (hpow (K + 1) i j)).trans
          (mul_le_mul_of_nonneg_right h1 (pow_nonneg hq.le _))
      have hterm : ∀ u ∈ Finset.range (K + 1),
          ((optErrMat ch) ^ (K - u) * (ch.transMat * currNoResetMat ch c u)) i j ≤
          (d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ c) * q ^ (K + 1) := fun u hu ↦ by
        have hu_le : u ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have htrans_b : ∀ r : S, (ch.transMat * currNoResetMat ch c u) r j ≤
            C_c * ((u + 1 : ℝ) ^ c) * q ^ u := fun r ↦ by
          rw [Matrix.mul_apply]; exact (Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (hCc u w j) (ch.trans_stoch.nonneg r w)).trans_eq
            (by rw [← Finset.sum_mul, ch.trans_stoch.row_sum r, one_mul])
        rw [Matrix.mul_apply]
        calc ∑ r : S, ((optErrMat ch) ^ (K - u)) i r * (ch.transMat * currNoResetMat ch c u) r j
            ≤ ∑ _r : S, (C * q ^ (K - u)) * (C_c * ((u + 1 : ℝ) ^ c) * q ^ u) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have htr_nn : 0 ≤ (ch.transMat * currNoResetMat ch c u) r j := by
                rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun w _ ↦
                  mul_nonneg (ch.trans_stoch.nonneg r w) (currNoResetMat_nonneg ch c u w j)
              exact mul_le_mul ((le_abs_self _).trans (hpow (K - u) i r))
                (htrans_b r) htr_nn (by positivity)
          _ = (d * C * C_c / q) * ((u + 1 : ℝ) ^ c) * (q ^ (K - u) * q ^ u * q) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]; field_simp [hq.ne']
          _ = (d * C * C_c / q) * ((u + 1 : ℝ) ^ c) * q ^ (K + 1) := by
              rw [← pow_add, Nat.sub_add_cancel hu_le, ← pow_succ]
          _ ≤ (d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ c) * q ^ (K + 1) := by
              have hu_cast : (u + 1 : ℝ) ≤ ((K + 1 : ℕ) + 1 : ℝ) := by
                exact_mod_cast (by omega : u + 1 ≤ K + 2)
              have hu_nn : 0 ≤ (u + 1 : ℝ) := by positivity
              gcongr
      have hsum_le : (∑ u ∈ Finset.range (K + 1),
            ((optErrMat ch) ^ (K - u) * (ch.transMat * currNoResetMat ch c u)) i j) ≤
          (d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ (K + 1) := by
        calc (∑ u ∈ Finset.range (K + 1),
              ((optErrMat ch) ^ (K - u) * (ch.transMat * currNoResetMat ch c u)) i j)
            ≤ (((K + 1 : ℕ) + 1 : ℝ)) *
                ((d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ c) * q ^ (K + 1)) := by
              refine (Finset.sum_le_sum hterm).trans ?_
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr; linarith
          _ = (d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ (K + 1) := by
              rw [pow_succ']; ring
      have hC'_ge : C + d * C * C_c / q ≤ C' := le_max_right _ _
      calc ((optErrMat ch) ^ (K + 1)) i j + ∑ u ∈ Finset.range (K + 1),
              ((optErrMat ch) ^ (K - u) * (ch.transMat * currNoResetMat ch c u)) i j
          ≤ (C + d * C * C_c / q) * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ (K + 1) := by linarith
        _ ≤ C' * (((K + 1 : ℕ) + 1 : ℝ) ^ (c + 1)) * q ^ (K + 1) := by gcongr
private lemma exists_outcome_of_currClosedLoopStepPMF_ne_zero {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (φ : Fin N → ℕ) (s : S) (st₁ : (Fin N → ℕ) × S)
    (hstep0 : currClosedLoopStepPMF ch π (φ, s) st₁ ≠ 0) : ∃ (γ : Fin N → Bool) (s_next : S),
    st₁ = (fun m ↦ if γ m then 1 else φ m + 1, s_next) := by
  rw [currClosedLoopStepPMF_def, PMF.bind_apply] at hstep0
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin N → Bool, jointOutcomePMF ch s (π φ s) γ *
        ((ch.channelPMF s).map fun s_next ↦
          (fun m ↦ if γ m then 1 else φ m + 1, s_next)) st₁ ≠ 0 := by
    by_contra! hall; exact hstep0 (tsum_eq_zero_iff.mpr hall)
  have hmap0 := right_ne_zero_of_mul hγ; rw [PMF.map_apply] at hmap0
  obtain ⟨s_next, hs_next⟩ : ∃ s_next : S,
      (if st₁ = (fun m ↦ if γ m then 1 else φ m + 1, s_next) then
        ch.channelPMF s s_next else 0) ≠ 0 := by
    by_contra! hall; exact hmap0 (tsum_eq_zero_iff.mpr fun s_next ↦ by simpa using hall s_next)
  refine ⟨γ, s_next, ?_⟩; by_contra hne; simp [hne] at hs_next
private lemma currClosedLoopDist_aoi_bounds {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (φ : Fin N → ℕ) (hφ : ∀ n, 1 ≤ φ n) (s : S) (k : ℕ) (st' : (Fin N → ℕ) × S)
    (hsupp : currClosedLoopDist ch π (PMF.pure (φ, s)) k st' ≠ 0) (n : Fin N) :
    1 ≤ st'.1 n ∧ st'.1 n ≤ φ n + k := by
  induction k generalizing φ s st' with
  | zero =>
    rw [currClosedLoopDist_zero, PMF.pure_apply] at hsupp
    have heq : st' = (φ, s) := by by_contra hne; simp [hne] at hsupp
    subst heq; exact ⟨hφ n, by simp⟩
  | succ k ih =>
    rw [currClosedLoopDist_succ_pure, PMF.bind_apply] at hsupp
    obtain ⟨st₁, hst₁⟩ : ∃ st₁ : (Fin N → ℕ) × S, currClosedLoopStepPMF ch π (φ, s) st₁ *
          currClosedLoopDist ch π (PMF.pure st₁) k st' ≠ 0 := by
      by_contra! hall; exact hsupp (tsum_eq_zero_iff.mpr hall)
    obtain ⟨γ, _, hst₁_eq⟩ := exists_outcome_of_currClosedLoopStepPMF_ne_zero ch π φ s st₁
      (left_ne_zero_of_mul hst₁)
    have hφ₁ : ∀ m, 1 ≤ st₁.1 m := fun m ↦ by cases hγ : γ m <;> simp [hst₁_eq, hγ]
    have h1_n : st₁.1 n ≤ φ n + 1 := by cases hγ : γ n <;> simp [hst₁_eq, hγ]
    obtain ⟨hlow, hhigh⟩ := ih st₁.1 hφ₁ st₁.2 st' (right_ne_zero_of_mul hst₁)
    exact ⟨hlow, by omega⟩
private lemma currClosedLoopDist_aoi_dichotomy {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (φ : Fin N → ℕ) (s : S) (K : ℕ) (st' : (Fin N → ℕ) × S)
    (hsupp : currClosedLoopDist ch π (PMF.pure (φ, s)) K st' ≠ 0) (n : Fin N) :
    st'.1 n = φ n + K ∨ st'.1 n ≤ K := by
  induction K generalizing φ s st' with
  | zero =>
    rw [currClosedLoopDist_zero, PMF.pure_apply] at hsupp
    have heq : st' = (φ, s) := by by_contra hne; simp [hne] at hsupp
    subst heq; exact Or.inl rfl
  | succ K ih =>
    rw [currClosedLoopDist_succ_pure, PMF.bind_apply] at hsupp
    obtain ⟨st₁, hst₁⟩ : ∃ st₁ : (Fin N → ℕ) × S, currClosedLoopStepPMF ch π (φ, s) st₁ *
          currClosedLoopDist ch π (PMF.pure st₁) K st' ≠ 0 := by
      by_contra! hall; exact hsupp (tsum_eq_zero_iff.mpr hall)
    obtain ⟨γ, _, hst₁_eq⟩ := exists_outcome_of_currClosedLoopStepPMF_ne_zero ch π φ s st₁
      (left_ne_zero_of_mul hst₁)
    rcases ih st₁.1 st₁.2 st' (right_ne_zero_of_mul hst₁) with hleft | hright
    · cases hγn : γ n
      · left; simp only [hst₁_eq, hγn, Bool.false_eq_true, ↓reduceIte] at hleft; omega
      · right; simp only [hst₁_eq, hγn, ↓reduceIte] at hleft; omega
    · right; omega
private lemma currClosedLoopDist_no_reset_le
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) (n₀ : Fin N) (φ : Fin N → ℕ) (hφ : ∀ n, 1 ≤ φ n)
    (s s' : S) (c K : ℕ) (hc : (competitors n₀ φ).card ≤ c) :
    (∫⁻ st', (if φ n₀ + K ≤ st'.1 n₀ ∧ st'.2 = s' then (1 : ℝ≥0∞) else 0)
    ∂(optDist ch φ s K).toMeasure) ≤ ENNReal.ofReal (currNoResetMat ch c K s s') := by
  induction K generalizing φ s c with
  | zero =>
    rw [optDist, currClosedLoopDist_zero, PMF.toMeasure_pure, lintegral_dirac]
    by_cases hs : s = s'
    · subst hs; simp [currNoResetMat]
    · simp [currNoResetMat, hs]
  | succ K ih =>
    rw [optDist, currClosedLoopDist_succ_pure, lintegral_toMeasure_bind,
      ← lintegral_toMeasure_eq_tsum, lintegral_currClosedLoopStepPMF]
    let m : Fin N := maxAoISensor φ; let a : AdmissibleAction N M := currStabilizingPolicy ch φ s
    let goalInt : (Fin N → ℕ) → S → ℝ≥0∞ := fun φ' s₁ ↦
      ∫⁻ st', (if φ n₀ + (K + 1) ≤ st'.1 n₀ ∧ st'.2 = s' then 1 else 0)
        ∂(optDist ch φ' s₁ K).toMeasure
    have hγ_true_zero : ∀ γ : Fin N → Bool, γ n₀ = true →
        (∑ s₁ : S, ch.channelPMF s s₁ * goalInt (fun k ↦ if γ k then 1 else φ k + 1) s₁) = 0 := by
      intro γ hγn; refine Finset.sum_eq_zero fun s₁ _ ↦ ?_; dsimp only [goalInt]
      rw [lintegral_toMeasure_eq_tsum]
      have htsum0 : (∑' st', optDist ch (fun k ↦ if γ k then 1 else φ k + 1) s₁ K st' *
            (if φ n₀ + (K + 1) ≤ st'.1 n₀ ∧ st'.2 = s' then (1 : ℝ≥0∞) else 0)) = 0 := by
        refine tsum_eq_zero_iff.mpr fun st' ↦ ?_
        by_cases hsupp : optDist ch (fun k ↦ if γ k then 1 else φ k + 1) s₁ K st' = 0
        · simp [hsupp]
        · have hφ₁ : ∀ k, 1 ≤ (if γ k then 1 else φ k + 1) := fun k ↦ by cases γ k <;> simp
          have hle := (currClosedLoopDist_aoi_bounds ch (currStabilizingPolicy ch)
            (fun k ↦ if γ k then 1 else φ k + 1) hφ₁ s₁ K st' hsupp n₀).2
          simp only [hγn, ↓reduceIte] at hle
          have hφn₀ := hφ n₀; have hnot : ¬ (φ n₀ + (K + 1) ≤ st'.1 n₀) := by omega
          simp [hnot]
      rw [htsum0, mul_zero]
    have hγ_false_step : ∀ (γ : Fin N → Bool) (c' : ℕ), γ n₀ = false →
        (competitors n₀ (fun k ↦ if γ k then 1 else φ k + 1)).card ≤ c' →
        (∑ s₁ : S, ch.channelPMF s s₁ * goalInt (fun k ↦ if γ k then 1 else φ k + 1) s₁) ≤
        ∑ s₁ : S, ch.channelPMF s s₁ * ENNReal.ofReal (currNoResetMat ch c' K s₁ s') := by
      intro γ c' hγn hc₁; refine Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
      let φ₁ : Fin N → ℕ := fun k ↦ if γ k then 1 else φ k + 1
      have hφ₁ : ∀ k, 1 ≤ φ₁ k := fun k ↦ by dsimp only [φ₁]; cases γ k <;> simp
      have hφ₁_n : φ₁ n₀ = φ n₀ + 1 := by simp [φ₁, hγn]
      dsimp only [goalInt]; rw [show φ n₀ + (K + 1) = φ₁ n₀ + K by omega]; exact ih φ₁ hφ₁ s₁ c' hc₁
    have hcomp_sub : ∀ γ : Fin N → Bool, γ n₀ = false →
        competitors n₀ (fun k ↦ if γ k then 1 else φ k + 1) ⊆ competitors n₀ φ := by
      intro γ hγn k hk; rw [competitors, Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, hk.2.1, ?_⟩
      have hk_le := hk.2.2; simp only [hγn, Bool.false_eq_true, ↓reduceIte] at hk_le
      cases hγk : γ k <;> simp [hγk] at hk_le <;> omega
    have herr_sum : ∀ c' : ℕ, ENNReal.ofReal (ch.dropProb s (currOptSel ch s)) *
          (∑ s₁ : S, ch.channelPMF s s₁ * ENNReal.ofReal (currNoResetMat ch c' K s₁ s')) =
        ENNReal.ofReal ((optErrMat ch * currNoResetMat ch c' K) s s') := fun c' ↦ by
      rw [Matrix.mul_apply]; exact ofReal_dropProb_mul_channelPMF_sum ch s _
        (fun s₁ ↦ currNoResetMat_nonneg ch c' K s₁ s')
    by_cases hmn : m = n₀
    · calc (∑ γ : Fin N → Bool, jointOutcomePMF ch s a γ *
              ∑ s₁ : S, ch.channelPMF s s₁ * goalInt (fun k ↦ if γ k then 1 else φ k + 1) s₁)
          ≤ ∑ γ : Fin N → Bool, (if γ n₀ = false then jointOutcomePMF ch s a γ else 0) *
              (∑ s₁ : S, ch.channelPMF s s₁ * ENNReal.ofReal (currNoResetMat ch c K s₁ s')) := by
            refine Finset.sum_le_sum fun γ _ ↦ ?_; cases hγn : γ n₀
            · simp only [↓reduceIte]; exact mul_le_mul_of_nonneg_left
                (hγ_false_step γ c hγn ((Finset.card_le_card (hcomp_sub γ hγn)).trans hc)) zero_le
            · rw [hγ_true_zero γ hγn, mul_zero]; simp
        _ = ENNReal.ofReal ((optErrMat ch * currNoResetMat ch c K) s s') := by
            have ha_n₀ : a.assign n₀ = some (currOptSel ch s) := by
              change (AdmissibleAction.single N M m (currOptSel ch s)).assign n₀ = _
              rw [hmn, AdmissibleAction.single_assign_self]
            rw [← Finset.sum_mul, jointOutcomePMF_marginal_bool, ha_n₀,
              sensorOutcomePMF_some_false, herr_sum]
        _ ≤ ENNReal.ofReal (currNoResetMat ch c (K + 1) s s') := by
            refine ENNReal.ofReal_le_ofReal ?_; cases c with
            | zero => simp [currNoResetMat]
            | succ c =>
              simp only [currNoResetMat, Matrix.add_apply]; refine le_add_of_nonneg_right ?_
              rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun s₁ _ ↦
                mul_nonneg (ch.trans_stoch.nonneg s s₁) (currNoResetMat_nonneg ch c K s₁ s')
    · have hm_mem : m ∈ competitors n₀ φ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmn, le_maxAoISensor φ n₀⟩
      have hc_pos : 1 ≤ c := (Finset.card_pos.mpr ⟨m, hm_mem⟩).trans_le hc
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have ha_m : a.assign m = some (currOptSel ch s) :=
        AdmissibleAction.single_assign_self N M m (currOptSel ch s)
      calc (∑ γ : Fin N → Bool, jointOutcomePMF ch s a γ *
              ∑ s₁ : S, ch.channelPMF s s₁ * goalInt (fun k ↦ if γ k then 1 else φ k + 1) s₁)
          ≤ ∑ γ : Fin N → Bool, ((if γ m = false then jointOutcomePMF ch s a γ else 0) *
                (∑ s₁ : S, ch.channelPMF s s₁ *
                  ENNReal.ofReal (currNoResetMat ch (c' + 1) K s₁ s')) +
               (if γ m = true then jointOutcomePMF ch s a γ else 0) *
                (∑ s₁ : S, ch.channelPMF s s₁ *
                  ENNReal.ofReal (currNoResetMat ch c' K s₁ s'))) := by
            refine Finset.sum_le_sum fun γ _ ↦ ?_; cases hγn : γ n₀
            · cases hγm : γ m
              · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero]
                exact mul_le_mul_of_nonneg_left (hγ_false_step γ (c' + 1) hγn
                  ((Finset.card_le_card (hcomp_sub γ hγn)).trans hc)) zero_le
              · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, zero_add]
                have hsub_e : competitors n₀ (fun k ↦ if γ k then 1 else φ k + 1) ⊆
                    (competitors n₀ φ).erase m := by
                  intro k hk; refine Finset.mem_erase.mpr ⟨?_, hcomp_sub γ hγn hk⟩
                  intro hEq; subst hEq; rw [competitors, Finset.mem_filter] at hk
                  have hk_le := hk.2.2; have hφn₀ := hφ n₀; simp [hγm, hγn] at hk_le; omega
                have hcard_e := Finset.card_erase_add_one hm_mem
                have hle_e := Finset.card_le_card hsub_e
                exact mul_le_mul_of_nonneg_left (hγ_false_step γ c' hγn (by omega)) zero_le
            · rw [hγ_true_zero γ hγn, mul_zero]; exact zero_le
        _ ≤ ENNReal.ofReal (currNoResetMat ch (c' + 1) (K + 1) s s') := by
            have hnn1 : 0 ≤ (optErrMat ch * currNoResetMat ch (c' + 1) K) s s' := by
              rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun s₁ _ ↦ mul_nonneg
                (currErrMatrix_nonneg ch (currOptSel ch) s s₁)
                (currNoResetMat_nonneg ch (c' + 1) K s₁ s')
            have hnn2 : 0 ≤ (ch.transMat * currNoResetMat ch c' K) s s' := by
              rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun s₁ _ ↦
                mul_nonneg (ch.trans_stoch.nonneg s s₁) (currNoResetMat_nonneg ch c' K s₁ s')
            change _ ≤ ENNReal.ofReal ((optErrMat ch * currNoResetMat ch (c' + 1) K) s s' +
              (ch.transMat * currNoResetMat ch c' K) s s')
            rw [ENNReal.ofReal_add hnn1 hnn2, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, jointOutcomePMF_marginal_bool, jointOutcomePMF_marginal_bool,
              ha_m, sensorOutcomePMF_some_false, sensorOutcomePMF_some_true, herr_sum]
            refine add_le_add le_rfl ?_
            rw [Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg fun s₁ _ ↦
              mul_nonneg (ch.trans_stoch.nonneg s s₁)
                (currNoResetMat_nonneg ch c' K s₁ s'), Finset.mul_sum]
            refine Finset.sum_le_sum fun s₁ _ ↦ ?_
            rw [MarkovFadingChannel.channelPMF_apply,
              ENNReal.ofReal_mul (ch.trans_stoch.nonneg s s₁)]
            have h1 : ENNReal.ofReal (1 - ch.dropProb s (currOptSel ch s)) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (sub_le_self 1 (ch.drop_mem_icc s (currOptSel ch s)).1)
            simpa using mul_le_mul_of_nonneg_right h1
              (zero_le : 0 ≤ ENNReal.ofReal (ch.transMat s s₁) *
                ENNReal.ofReal (currNoResetMat ch c' K s₁ s'))
private lemma currClosedLoopDist_no_reset_any_s'
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) (n₀ : Fin N) (φ : Fin N → ℕ) (hφ : ∀ n, 1 ≤ φ n)
    (s : S) (K : ℕ) {B : ℝ} (hmat : ∀ s' : S, currNoResetMat ch (N - 1) K s s' ≤ B) :
    (∫⁻ st', (if φ n₀ + K ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) ∂(optDist ch φ s K).toMeasure) ≤
    ENNReal.ofReal ((Fintype.card S : ℝ) * B) := by
  have hsplit : ∀ st' : (Fin N → ℕ) × S, (if φ n₀ + K ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) =
      ∑ s' : S, (if φ n₀ + K ≤ st'.1 n₀ ∧ st'.2 = s' then (1 : ℝ≥0∞) else 0) := fun st' ↦ by
    by_cases h : φ n₀ + K ≤ st'.1 n₀ <;> simp [h]
  simp_rw [hsplit]; rw [lintegral_toMeasure_finset_sum]
  exact ((Finset.sum_le_sum fun s' _ ↦ (currClosedLoopDist_no_reset_le ch n₀ φ hφ s s' (N - 1) K
      (competitors_card_le n₀ φ)).trans (ENNReal.ofReal_le_ofReal (hmat s'))).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]))
private lemma currClosedLoopDist_aoi_eq_succ_bound
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) (n₀ : Fin N) (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n)
    (s₀ : S) (t K : ℕ) (hKt : K < t) {B : ℝ}
    (hmat : ∀ s s' : S, currNoResetMat ch (N - 1) K s s' ≤ B) :
    (∫⁻ st', (if st'.1 n₀ = K + 1 then (1 : ℝ≥0∞) else 0) ∂(optDist ch φ₀ s₀ t).toMeasure) ≤
    ENNReal.ofReal ((Fintype.card S : ℝ) * B) := by
  let t₁ : ℕ := t - K
  rw [optDist, show t = t₁ + K by omega, currClosedLoopDist_add, lintegral_toMeasure_bind]
  calc (∑' st₁ : (Fin N → ℕ) × S, optDist ch φ₀ s₀ t₁ st₁ *
          ∫⁻ st', (if st'.1 n₀ = K + 1 then (1 : ℝ≥0∞) else 0)
            ∂(optDist ch st₁.1 st₁.2 K).toMeasure)
      ≤ ∑' st₁ : (Fin N → ℕ) × S,
          optDist ch φ₀ s₀ t₁ st₁ * ENNReal.ofReal ((Fintype.card S : ℝ) * B) := by
        refine tsum_le_tsum fun st₁ ↦ ?_
        by_cases hsupp : optDist ch φ₀ s₀ t₁ st₁ = 0
        · simp [hsupp]
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hst₁ := currClosedLoopDist_aoi_bounds ch (currStabilizingPolicy ch)
            φ₀ hφ₀ s₀ t₁ st₁ hsupp
          have hmono : (∫⁻ st', (if st'.1 n₀ = K + 1 then (1 : ℝ≥0∞) else 0)
                ∂(optDist ch st₁.1 st₁.2 K).toMeasure) ≤
              ∫⁻ st', (if st₁.1 n₀ + K ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
                ∂(optDist ch st₁.1 st₁.2 K).toMeasure := by
            rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
            refine tsum_le_tsum fun st' ↦ ?_
            by_cases hsupp' : optDist ch st₁.1 st₁.2 K st' = 0
            · simp [hsupp']
            · by_cases heq : st'.1 n₀ = K + 1
              · have hdich := currClosedLoopDist_aoi_dichotomy ch (currStabilizingPolicy ch)
                  st₁.1 st₁.2 K st' hsupp' n₀
                have h1 := (hst₁ n₀).1; have hle : st₁.1 n₀ + K ≤ st'.1 n₀ := by omega
                rw [heq] at hle; simp [heq, hle]
              · simp [heq]
          exact hmono.trans (currClosedLoopDist_no_reset_any_s' ch n₀ st₁.1
            (fun m ↦ (hst₁ m).1) st₁.2 K (hmat st₁.2))
    _ = ENNReal.ofReal ((Fintype.card S : ℝ) * B) := by
        rw [ENNReal.tsum_mul_right, (optDist ch φ₀ s₀ t₁).tsum_coe, one_mul]
private lemma currClosedLoopDist_aoi_gt_t_bound
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    (ch : MarkovFadingChannel S M) (n₀ : Fin N) (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n)
    (s₀ : S) (t : ℕ) {B : ℝ} (hmat : ∀ s' : S, currNoResetMat ch (N - 1) t s₀ s' ≤ B) :
    (∫⁻ st', (if t + 1 ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) ∂(optDist ch φ₀ s₀ t).toMeasure) ≤
    ENNReal.ofReal ((Fintype.card S : ℝ) * B) := by
  have hle : (∫⁻ st', (if t + 1 ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
        ∂(optDist ch φ₀ s₀ t).toMeasure) ≤ ∫⁻ st', (if φ₀ n₀ + t ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
        ∂(optDist ch φ₀ s₀ t).toMeasure := by
    rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]; refine tsum_le_tsum fun st' ↦ ?_
    by_cases hsupp : optDist ch φ₀ s₀ t st' = 0
    · simp [hsupp]
    · by_cases hgt : t + 1 ≤ st'.1 n₀
      · have hdich := currClosedLoopDist_aoi_dichotomy ch (currStabilizingPolicy ch)
          φ₀ s₀ t st' hsupp n₀
        have hno_reset : φ₀ n₀ + t ≤ st'.1 n₀ := by omega
        simp [hgt, hno_reset]
      · simp [hgt]
  exact hle.trans (currClosedLoopDist_no_reset_any_s' ch n₀ φ₀ hφ₀ s₀ t hmat)
private lemma summable_nat_add_one_pow_mul_geometric {d : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ d) * x ^ k) := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; exact hx1
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d * x ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ d * x ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one d hnorm)
  by_cases hx_zero : x = 0
  · subst hx_zero; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    refine (hshift.mul_right x⁻¹).congr fun k ↦ ?_; push_cast
    rw [pow_succ', mul_assoc, mul_assoc, mul_left_comm x, mul_inv_cancel₀ hx_pos.ne', mul_one]
private lemma currStepTraceMSE_opt_le
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Type*} [Fintype l] (ch : MarkovFadingChannel S M) (p : DiscreteLTI l r) (n : Fin N)
    (φ₀ : Fin N → ℕ) (hφ₀ : ∀ m, 1 ≤ φ₀ m) (s₀ : S)
    {C_c q κ rad : ℝ} (hCc : 0 < C_c) (hq : 0 ≤ q) (hκ : 0 < κ) (hrad1 : 1 ≤ rad)
    (hqr1 : q * rad < 1) (hmat : ∀ (K : ℕ) (s s' : S), currNoResetMat ch (N - 1) K s s' ≤
    C_c * ((K + 1 : ℝ) ^ (N - 1)) * q ^ K)
    (htrace : ∀ k : ℕ, traceErr p k ≤ κ * rad ^ k) (t : ℕ) :
    currStepTraceMSE ch (currStabilizingPolicy ch) (PMF.pure (φ₀, s₀)) p n t ≤
    ENNReal.ofReal ((κ * rad ^ (φ₀ n) + κ * rad) *
    ∑' K : ℕ, ((Fintype.card S : ℝ) * (C_c * ((K + 1 : ℝ) ^ (N - 1)) * q ^ K)) * rad ^ K) := by
  let P_b : ℕ → ℝ := fun K ↦ (Fintype.card S : ℝ) * (C_c * ((K + 1 : ℝ) ^ (N - 1)) * q ^ K)
  have hrad_pos : 0 < rad := lt_of_lt_of_le zero_lt_one hrad1
  have hP_nn : ∀ K, 0 ≤ P_b K := fun K ↦ by dsimp only [P_b]; positivity
  have hsum_Pr : Summable (fun K : ℕ ↦ P_b K * rad ^ K) := by
    refine ((summable_nat_add_one_pow_mul_geometric (d := N - 1) (by positivity) hqr1).mul_left
      ((Fintype.card S : ℝ) * C_c)).congr fun K ↦ ?_
    dsimp only [P_b]; rw [mul_pow]; ring
  let S_tot : ℝ := ∑' K : ℕ, P_b K * rad ^ K
  let indGt : (Fin N → ℕ) × S → ℝ≥0∞ := fun st' ↦ if t + 1 ≤ st'.1 n then 1 else 0
  let indEq : ℕ → (Fin N → ℕ) × S → ℝ≥0∞ := fun K st' ↦ if st'.1 n = K + 1 then 1 else 0
  rw [currStepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
  have hpoint : ∀ st' : (Fin N → ℕ) × S,
      optDist ch φ₀ s₀ t st' * ENNReal.ofReal (traceErr p (st'.1 n)) ≤
      optDist ch φ₀ s₀ t st' * (ENNReal.ofReal (κ * rad ^ (φ₀ n + t)) * indGt st' +
        ∑ K ∈ Finset.range t, ENNReal.ofReal (κ * rad ^ (K + 1)) * indEq K st') := fun st' ↦ by
    by_cases hsupp : optDist ch φ₀ s₀ t st' = 0
    · simp [hsupp]
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      obtain ⟨hge1, hle_add⟩ :=
        currClosedLoopDist_aoi_bounds ch (currStabilizingPolicy ch) φ₀ hφ₀ s₀ t st' hsupp n
      by_cases hgt : t + 1 ≤ st'.1 n
      · exact (ENNReal.ofReal_le_ofReal
          ((htrace (st'.1 n)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hrad1 hle_add) hκ.le))).trans (le_add_of_le_of_nonneg
            (by dsimp only [indGt]; simp only [hgt, ↓reduceIte, mul_one]; exact le_rfl) zero_le)
      · let K₀ : ℕ := st'.1 n - 1; have hK₀_eq : st'.1 n = K₀ + 1 := by omega
        calc ENNReal.ofReal (traceErr p (st'.1 n))
            ≤ ENNReal.ofReal (κ * rad ^ (K₀ + 1)) * indEq K₀ st' := by
              rw [← hK₀_eq]; dsimp only [indEq]; simp only [hK₀_eq, ↓reduceIte, mul_one]
              exact ENNReal.ofReal_le_ofReal (htrace (K₀ + 1))
          _ ≤ ∑ K ∈ Finset.range t, ENNReal.ofReal (κ * rad ^ (K + 1)) * indEq K st' :=
              Finset.single_le_sum (f := fun K ↦ ENNReal.ofReal (κ * rad ^ (K + 1)) * indEq K st')
                (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (by omega))
          _ ≤ ENNReal.ofReal (κ * rad ^ (φ₀ n + t)) * indGt st' +
                ∑ K ∈ Finset.range t, ENNReal.ofReal (κ * rad ^ (K + 1)) * indEq K st' :=
              le_add_of_nonneg_left zero_le
  have hgt_bound := currClosedLoopDist_aoi_gt_t_bound ch n φ₀ hφ₀ s₀ t (fun s' ↦ hmat t s₀ s')
  have heq_bound : ∀ K ∈ Finset.range t,
      (∫⁻ st', indEq K st' ∂(optDist ch φ₀ s₀ t).toMeasure) ≤ ENNReal.ofReal (P_b K) := fun K hK ↦
    currClosedLoopDist_aoi_eq_succ_bound ch n φ₀ hφ₀ s₀ t K
      (Finset.mem_range.mp hK) (fun s s' ↦ hmat K s s')
  have hterm_t : ENNReal.ofReal (κ * rad ^ (φ₀ n + t)) * ENNReal.ofReal (P_b t) ≤
      ENNReal.ofReal ((κ * rad ^ (φ₀ n)) * S_tot) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show (κ * rad ^ (φ₀ n + t)) * P_b t = (κ * rad ^ (φ₀ n)) * (P_b t * rad ^ t) by
      rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_left
      (hsum_Pr.le_tsum t fun K _ ↦ mul_nonneg (hP_nn K) (pow_nonneg hrad_pos.le K)) (by positivity)
  have hterm_sum : (∑ K ∈ Finset.range t,
        ENNReal.ofReal (κ * rad ^ (K + 1)) * ENNReal.ofReal (P_b K)) ≤
      ENNReal.ofReal ((κ * rad) * S_tot) := by
    have hrew : (∑ K ∈ Finset.range t,
          ENNReal.ofReal (κ * rad ^ (K + 1)) * ENNReal.ofReal (P_b K)) =
        ENNReal.ofReal ((κ * rad) * ∑ K ∈ Finset.range t, P_b K * rad ^ K) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun K _ ↦ mul_nonneg (hP_nn K) (pow_nonneg hrad_pos.le K),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        show κ * rad ^ (K + 1) * P_b K = (κ * rad) * (P_b K * rad ^ K) by rw [pow_succ']; ring,
        ENNReal.ofReal_mul (by positivity)]
    rw [hrew]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hsum_Pr.sum_le_tsum (Finset.range t)
        fun K _ ↦ mul_nonneg (hP_nn K) (pow_nonneg hrad_pos.le K)) (by positivity))
  have hmul_int : ∀ (f : (Fin N → ℕ) × S → ℝ≥0∞) (c : ℝ≥0∞),
      (∑' st' : (Fin N → ℕ) × S, optDist ch φ₀ s₀ t st' * (c * f st')) =
        c * ∫⁻ st', f st' ∂(optDist ch φ₀ s₀ t).toMeasure := fun f c ↦ by
    rw [lintegral_toMeasure_eq_tsum, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun st' ↦ mul_left_comm (optDist ch φ₀ s₀ t st') c (f st')
  calc (∑' st' : (Fin N → ℕ) × S, optDist ch φ₀ s₀ t st' * ENNReal.ofReal (traceErr p (st'.1 n)))
      ≤ ∑' st' : (Fin N → ℕ) × S, optDist ch φ₀ s₀ t st' *
          (ENNReal.ofReal (κ * rad ^ (φ₀ n + t)) * indGt st' +
            ∑ K ∈ Finset.range t, ENNReal.ofReal (κ * rad ^ (K + 1)) * indEq K st') :=
        tsum_le_tsum hpoint
    _ = ENNReal.ofReal (κ * rad ^ (φ₀ n + t)) *
          (∫⁻ st', indGt st' ∂(optDist ch φ₀ s₀ t).toMeasure) +
        ∑ K ∈ Finset.range t, ENNReal.ofReal (κ * rad ^ (K + 1)) *
          (∫⁻ st', indEq K st' ∂(optDist ch φ₀ s₀ t).toMeasure) := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [tsum_add, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, hmul_int]
        congr 1; exact Finset.sum_congr rfl fun K _ ↦ hmul_int (indEq K) _
    _ ≤ ENNReal.ofReal ((κ * rad ^ (φ₀ n) + κ * rad) * S_tot) := by
        have hS_nn : 0 ≤ S_tot :=
          tsum_nonneg fun K ↦ mul_nonneg (hP_nn K) (pow_nonneg hrad_pos.le K)
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (add_le_add (mul_le_mul_of_nonneg_left hgt_bound zero_le)
          (Finset.sum_le_sum fun K hK ↦ mul_le_mul_of_nonneg_left (heq_bound K hK) zero_le)).trans
          (add_le_add hterm_t hterm_sum)
private theorem theorem_2_sufficiency_policy
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hcond : rhoMax proc ^ 2 * currLambdaInf ch < 1) :
    ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
    IsCurrStableUnder ch proc (currStabilizingPolicy ch) (PMF.pure (φ₀, s₀)) := by
  intro φ₀ hφ₀ s₀; rw [isCurrStableUnder_iff]; refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
  by_cases hρ_lt1 : Matrix.perronRoot (proc n).matA < 1
  · obtain ⟨B, _, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one (proc n) hρ_lt1
    have hstep : ∀ t : ℕ,
        currStepTraceMSE ch (currStabilizingPolicy ch) (PMF.pure (φ₀, s₀)) (proc n) n t ≤
          ENNReal.ofReal B := fun t ↦ by
      rw [currStepTraceMSE_eq_lintegral_dist]
      exact (lintegral_mono fun st : (Fin N → ℕ) × S ↦
        ENNReal.ofReal_le_ofReal (hB (st.1 n))).trans_eq (by simp)
    exact (currAvgMSE_le_of_stepTraceMSE_le ch (currStabilizingPolicy ch) (PMF.pure (φ₀, s₀))
      (proc n) n B 0 (fun t ht ↦ absurd ht (Nat.not_lt_zero t))
      (fun t _ ↦ hstep t)).trans_lt ENNReal.ofReal_lt_top
  · push Not at hρ_lt1
    have hρmax_ge1 : 1 ≤ rhoMax proc := hρ_lt1.trans (perronRoot_le_rhoMax proc n)
    have hρmax_sq_pos : 0 < rhoMax proc ^ 2 := by positivity
    let A : Matrix S S ℝ := optErrMat ch
    have hperronA_eq : Matrix.perronRoot A = currLambdaInf ch :=
      (currLambdaInf_eq_perronRoot ch).symm
    let θ : ℝ := (Matrix.perronRoot A + 1 / rhoMax proc ^ 2) / 2
    have hlam_lt_inv : currLambdaInf ch < 1 / rhoMax proc ^ 2 :=
      (lt_div_iff₀' hρmax_sq_pos).mpr hcond
    have hθ_gt : Matrix.perronRoot A < θ := by dsimp only [θ]; linarith [hperronA_eq]
    have hθ_lt_inv : θ < 1 / rhoMax proc ^ 2 := by dsimp only [θ]; linarith [hperronA_eq]
    obtain ⟨C, hC_pos, q, ⟨hq_pos, hq_lt_θ⟩, hpowA⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt hθ_gt
    have hρmax_q_lt1 : rhoMax proc ^ 2 * q < 1 :=
      (lt_div_iff₀' hρmax_sq_pos).mp (lt_trans hq_lt_θ hθ_lt_inv)
    have hρn_sq_le : Matrix.perronRoot (proc n).matA ^ 2 ≤ rhoMax proc ^ 2 :=
      pow_le_pow_left₀ (perronRoot_nonneg _) (perronRoot_le_rhoMax proc n) 2
    have hρn_q_lt1 : Matrix.perronRoot (proc n).matA ^ 2 * q < 1 := by nlinarith
    let ε : ℝ := (1 - Matrix.perronRoot (proc n).matA ^ 2 * q) / (2 * q)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨κ, hκ_pos, htrace_up⟩ := lemma_c_upper_of_one_le_perronRoot (proc n) hρ_lt1 hε_pos
    let rad : ℝ := Matrix.perronRoot (proc n).matA ^ 2 + ε
    have hrad1 : 1 ≤ rad := by
      have h1 : 1 ≤ Matrix.perronRoot (proc n).matA ^ 2 := by nlinarith
      dsimp only [rad]; linarith
    have hqr1 : q * rad < 1 := by
      dsimp only [rad, ε]; have hq2 : 2 * q ≠ 0 := by positivity
      calc q * (Matrix.perronRoot (proc n).matA ^ 2 +
              (1 - Matrix.perronRoot (proc n).matA ^ 2 * q) / (2 * q))
          = (Matrix.perronRoot (proc n).matA ^ 2 * q + 1) / 2 := by field_simp [hq2]; ring
        _ < 1 := by linarith
    obtain ⟨C_c, hCc_pos, hmat_bound⟩ :=
      exists_currNoResetMat_bound ch hC_pos hq_pos hpowA (N - 1)
    let B_tot : ℝ := (κ * rad ^ (φ₀ n) + κ * rad) *
      ∑' K : ℕ, ((Fintype.card S : ℝ) * (C_c * ((K + 1 : ℝ) ^ (N - 1)) * q ^ K)) * rad ^ K
    have hstep_bound := currStepTraceMSE_opt_le ch (proc n) n φ₀ hφ₀ s₀
      hCc_pos hq_pos.le hκ_pos hrad1 hqr1 hmat_bound (fun k ↦ (htrace_up k).le)
    exact (currAvgMSE_le_of_stepTraceMSE_le ch (currStabilizingPolicy ch) (PMF.pure (φ₀, s₀))
      (proc n) n B_tot 0 (fun t ht ↦ absurd ht (Nat.not_lt_zero t))
      (fun t _ ↦ hstep_bound t)).trans_lt ENNReal.ofReal_lt_top
/-- Sufficiency of `v1` Theorem 2: if $\rho_{\max}^2 \lambda'_\infty < 1$, then
the persistent maximum-AoI policy `currStabilizingPolicy ch` stabilizes all processes from every
valid initial state under `v1` Assumption 3. -/
theorem theorem_2_sufficiency
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hcond : rhoMax proc ^ 2 * currLambdaInf ch < 1) : IsCurrStabilizable ch proc :=
  ⟨currStabilizingPolicy ch, theorem_2_sufficiency_policy ch proc hcond⟩
/-- Pointwise necessary and sufficient stability condition under Assumption 3
(`v1 Theorem 2`): from any valid initial state `(φ₀, s₀)`, stabilizability holds if and only
if $\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_2_at_iff [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) :
    IsCurrStabilizableAt ch proc φ₀ s₀ ↔ rhoMax proc ^ 2 * currLambdaInf ch < 1 :=
  ⟨fun ⟨π, hstab⟩ ↦ theorem_2_necessity ch proc π φ₀ s₀ hstab,
   fun hcond ↦ ⟨currStabilizingPolicy ch, theorem_2_sufficiency_policy ch proc hcond φ₀ hφ₀ s₀⟩⟩
/-- Uniform necessary and sufficient stability condition under `v1` Assumption 3 (`v1` Theorem 2):
the multi-sensor remote estimator is mean-square stabilizable if and only if
$\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_2_iff [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsCurrStabilizable ch proc ↔ rhoMax proc ^ 2 * currLambdaInf ch < 1 :=
  ⟨fun ⟨π, hstab⟩ ↦ let ⟨s₀⟩ := ‹Nonempty S›
     theorem_2_necessity ch proc π (fun _ ↦ 1) s₀ (hstab (fun _ ↦ 1) (fun _ ↦ le_rfl) s₀),
   theorem_2_sufficiency ch proc⟩
end Theorem2Sufficiency
section Remarks4And5
/-- Repaired entrywise comparison $\mathbf{M}\mathbf{V}(\mathbf{v}^\star) \le
\mathbf{E}(\mathbf{v})$ (`v1` Remark 4, L962–979). -/
theorem transMat_mul_currDiagMat_opt_le_errMatrix {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (i j : S) :
    (ch.transMat * currDiagMat ch (currOptSel ch)) i j ≤ errMatrix ch v i j := by
  rw [Matrix.mul_apply, errMatrix_apply, Finset.sum_eq_single j]
  · simp only [currDiagMat_apply, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (currOptSel_le ch j (v i)) (ch.trans_stoch.nonneg i j)
  · intro k _ hkj; simp [hkj]
  · simp
private lemma transMat_mul_currDiagMat_opt_nonneg {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (i j : S) :
    0 ≤ (ch.transMat * currDiagMat ch (currOptSel ch)) i j := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (ch.trans_stoch.nonneg i k) (currDiagMat_nonneg ch (currOptSel ch) k j)
private lemma pow_transMat_mul_currDiagMat_opt_le_wordProduct {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin M)) (i j : S) :
    ((ch.transMat * currDiagMat ch (currOptSel ch)) ^ L) i j ≤ wordProduct ch vSeq i j := by
  revert vSeq; induction L generalizing i j with
  | zero => intro vSeq; simp
  | succ L ih =>
    intro vSeq; let vTail : Fin L → (S → Fin M) := fun l ↦ vSeq l.succ
    have hcons : vSeq = Fin.cons (vSeq 0) vTail := by ext l; exact Fin.cases rfl (fun _ ↦ rfl) l
    rw [pow_succ', hcons, wordProduct_succ_cons, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (transMat_mul_currDiagMat_opt_le_errMatrix ch (vSeq 0) i k) (ih k j vTail)
      (pow_apply_nonneg (transMat_mul_currDiagMat_opt_nonneg ch) L k j)
      (errMatrix_nonneg ch (vSeq 0) i k)
/-- Comparison $\lambda'_L \le \lambda_L$ for all $L \ge 1$ (`v1` Remark 4, L962–979). -/
theorem remark_4_currLambdaL_le_lambdaL {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) {L : ℕ} (hL : 1 ≤ L) : currLambdaL ch L ≤ lambdaL ch L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [currLambdaL_eq ch hL, lambdaL_def, Finset.le_inf'_iff]; intro vSeq _
  have hentry := perronRoot_le_of_entrywise_le
    (fun i j ↦ pow_apply_nonneg (transMat_mul_currDiagMat_opt_nonneg ch) L i j)
    (pow_transMat_mul_currDiagMat_opt_le_wordProduct ch vSeq)
  rw [perronRoot_pow _ hL, perronRoot_mul_comm ch.transMat (currDiagMat ch (currOptSel ch)),
    ← currErrMatrix_def, ← Real.rpow_natCast (Matrix.perronRoot _) L] at hentry
  have hrpow := Real.rpow_le_rpow (z := 1 / (L : ℝ))
    (Real.rpow_nonneg (perronRoot_nonneg (optErrMat ch)) (L : ℝ)) hentry (by positivity)
  rwa [← Real.rpow_mul (perronRoot_nonneg _), mul_one_div_cancel hL_pos.ne', Real.rpow_one] at hrpow
/-- Asymptotic spectral comparison $\lambda'_\infty \le \lambda_\infty$
(`v1` Remark 4, L962–979). -/
theorem remark_4_currLambdaInf_le_lambdaInf [Nonempty S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) : currLambdaInf ch ≤ lambdaInf ch := by
  rw [currLambdaInf_eq_perronRoot, lambdaInf_eq_iInf]
  refine le_ciInf fun L ↦ ?_; rw [← currLambdaL_eq ch L.2]
  exact remark_4_currLambdaL_le_lambdaL ch L.2
/-- Any system satisfying $\rho_{\max}^2 \lambda_\infty < 1$ is stabilizable under Assumption 3. -/
theorem isCurrStabilizable_of_rhoMax_sq_mul_lambdaInf_lt_one [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (hcond : rhoMax proc ^ 2 * lambdaInf ch < 1) :
    IsCurrStabilizable ch proc :=
  theorem_2_sufficiency ch proc (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (remark_4_currLambdaInf_le_lambdaInf ch) (sq_nonneg _)) hcond)
/-- Single-channel identity $\lambda'_\infty = \lambda_\infty$ at $M = 1$. -/
theorem currLambdaInf_single_channel_eq_lambdaInf [Nonempty S] (ch : MarkovFadingChannel S 1) :
    currLambdaInf ch = lambdaInf ch := by
  have hsel : currOptSel ch = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  have hmul : ch.transMat * currDiagMat ch (fun _ ↦ 0) = errMatrix ch (fun _ ↦ 0) := by
    ext i j; simp [currDiagMat_def]
  rw [currLambdaInf_eq_perronRoot, hsel, currErrMatrix_def, perronRoot_mul_comm, hmul,
    ← lambdaInf_single_channel]
/-- Single-sensor, single-channel specialization (`v1` Remark 5, L980–987): Theorem 1
reduces to $\rho(\mathbf{A}_0)^2 \rho(\mathbf{E}(\mathbf{0})) < 1$, and known-current and
known-previous channel-state stabilizability coincide when $N = M = 1$. -/
theorem remark_5_single_sensor_iff [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {l r : Fin 1 → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (ch : MarkovFadingChannel S 1) (proc : (n : Fin 1) → DiscreteLTI (l n) (r n)) :
    (IsStabilizable ch proc ↔
      Matrix.perronRoot (proc 0).matA ^ 2 * Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) < 1) ∧
    (IsCurrStabilizable ch proc ↔ IsStabilizable ch proc) :=
  ⟨theorem_1_single_sensor_single_channel_iff ch proc, by
    rw [theorem_2_iff, currLambdaInf_single_channel_eq_lambdaInf, theorem_1_iff]⟩
end Remarks4And5
attribute [nolint defsWithUnderscore] currDiagMat currSuccDiagMat currErrMatrix currSuccMatrix
  currWordProduct currLambdaL currLambdaInf currOptSel currClosedLoopStepPMF currClosedLoopKernel
  currClosedLoopLaw currClosedLoopDist currStepTraceMSE currAvgMSE IsCurrStableUnder
  IsCurrStabilizable IsCurrStabilizableAt maxAoISensor currStabilizingPolicy
end Papers.arxiv_2104_04181
