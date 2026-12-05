module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_07247.HeterogeneousSubblockT0
import Mathlib.Tactic

/-!
# Recursive Column and Row Reduction of `T_0` (`T_j`, `R_j`, and Forward/Backward Elimination)

Formalizes the forward/backward matrix-reduction identities underlying Algorithm 3
(`HeteroSolver`): stage-`j` matrices `T_j` (Claim C1) and `R_j`, grouped-sum variables,
column-difference cancellation, coset reduction
of `R_j` to `T_0`, the `j = n - 1` scalar step, and M-matrix positivity from
Section IV-C and Appendix A of Javani, Zorgui, and Wang (`arXiv:2106.07247v1`).

## Main declarations

* `Papers.arxiv_2106_07247.heteroMatrixTj`, `Papers.arxiv_2106_07247.heteroMatrixRj`,
  `Papers.arxiv_2106_07247.heteroMatrixTj_pred_apply_refl`: stage-`j` matrices and terminal step.
* `Papers.arxiv_2106_07247.heteroForwardStep`, `Papers.arxiv_2106_07247.heteroStageVec`,
  `Papers.arxiv_2106_07247.heteroStageVec_pred_refl_eq_div`: forward grouped-sum sequence.
* `Papers.arxiv_2106_07247.heteroColumnReduction_tjDoublePrime_iff`,
  `Papers.arxiv_2106_07247.heteroColumnReduction_iff`,
  `Papers.arxiv_2106_07247.heteroMatrixRj_extendPrefix`: elimination equivalence (`1 \le j < n`)
  and coset identification of `R_j` with `T_0`.
* `Papers.arxiv_2106_07247.isUnit_det_heteroSubmatrixTj`,
  `Papers.arxiv_2106_07247.isUnit_det_heteroSubmatrixRj`: nonsingularity of `T_j` and `R_j`.

## Source correspondence

* Section IV-C, Algorithm 3 and Appendix A, Claim C1 and Lemma 5 proof
  (`\label{eq:T_j}`, `\label{eq:90}`-`\label{eq:92}`):
  `heteroMatrixTj`, `heteroMatrixRj`, `heteroForwardStep`, `heteroStageVec`, `heteroMatrixTjPrime`,
  `heteroMatrixTjDoublePrime`, `heteroColumnReduction_tjDoublePrime_iff`,
  `heteroColumnReduction_iff`, `heteroStageVec_pred_refl_eq_div`.
* Appendix A, Lemma 6 proof: `heteroBackwardStep_recover`, `heteroMatrixRj_eq_zero_of_suffix_ne`,
  `heteroMatrixRj_extendPrefix`, `isUnit_det_heteroSubmatrixTj`, `isUnit_det_heteroSubmatrixRj`.

## Formalization Notes
None.
-/
public section
open scoped BigOperators
namespace Papers.arxiv_2106_07247
/-! ### Stage-`j` Matrices `T_j`, `R_j`, and Terminal Scalar Step -/
/-- Stage-`j` forward-path reduced matrix `T_j` on `(j + 1)`-increasing permutation states. -/
def heteroMatrixTj (n j : ℕ) (lam mu : Fin n → ℝ) : Matrix (PermState n) (PermState n) ℝ :=
  fun q p ↦ (if q = p then (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), lam (q i)) +
      ∑ i : Fin n, mu (q i) else 0) + ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i p)), -lam (p i)
@[simp] theorem heteroMatrixTj_def (n j : ℕ) (lam mu : Fin n → ℝ) (q p : PermState n) :
    heteroMatrixTj n j lam mu q p = (if q = p then (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val), lam (q i)) + ∑ i : Fin n, mu (q i) else 0) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i p)),
        -lam (p i) := by unfold heteroMatrixTj; rfl
/-- Stage-`j` intermediate matrix `R_j` on `j`-increasing, non-`(j + 1)`-increasing states. -/
def heteroMatrixRj (n j : ℕ) (lam mu : Fin n → ℝ) : Matrix (PermState n) (PermState n) ℝ :=
  fun q p ↦ if q = p then (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), lam (q i)) +
      ∑ i : Fin n, mu (q i) else ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < n - 1 - j ∧ q = permH i p), -lam (p i)
@[simp] theorem heteroMatrixRj_def (n j : ℕ) (lam mu : Fin n → ℝ) (q p : PermState n) :
    heteroMatrixRj n j lam mu q p = if q = p then (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val), lam (q i)) + ∑ i : Fin n, mu (q i) else ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < n - 1 - j ∧ q = permH i p), -lam (p i) := by
  unfold heteroMatrixRj; rfl
/-- Base-stage identity `heteroMatrixTj n 0 lam mu = heteroMatrixT0 n lam (∑ i, mu i)`. -/
theorem heteroMatrixTj_zero_eq_heteroMatrixT0 (n : ℕ) (lam mu : Fin n → ℝ) :
    heteroMatrixTj n 0 lam mu = heteroMatrixT0 n lam (∑ i : Fin n, mu i) := by
  ext q p; rw [heteroMatrixTj_def, heteroMatrixT0_def]; simp only [Nat.zero_add, permIncr_one]
  split_ifs with hqp
  · subst hqp; have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ q = permH i q),
        -lam (q i)) = 0 := Finset.sum_eq_zero fun i hi ↦
      (permH_ne_self_of_pos (Finset.mem_filter.mp hi).2.1 q (Finset.mem_filter.mp hi).2.2.symm).elim
    rw [hz, add_zero, Equiv.sum_comp q mu]
  · rw [zero_add]
private theorem sum_filter_one_le_eq_sub_zero {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), f i) = (∑ i : Fin n, f i) - f 0 := by
  have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 1 ≤ i.val) f).symm
  have h0 : Finset.univ.filter (fun i : Fin n ↦ ¬ 1 ≤ i.val) = {0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero]; omega
  rw [h0, Finset.sum_singleton] at hsp; linarith
private theorem split_zero_filter_sum {n : ℕ} [NeZero n] (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → ℝ) : (∑ i ∈ Finset.univ.filter P, f i) = (if P 0 then f 0 else 0) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ P i), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P) (fun i : Fin n ↦ 1 ≤ i.val),
    add_comm, Finset.filter_filter, Finset.filter_filter]; congr 1
  · rw [Finset.sum_filter, show (∑ i : Fin n, if P i ∧ ¬ 1 ≤ i.val then f i else 0) =
        ∑ i : Fin n, if i = 0 then (if P 0 then f 0 else 0) else 0 from
      Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi]]; simp
  · exact Finset.sum_congr (by ext i; simp [and_comm]) fun _ _ ↦ rfl
/-- Unified column representation of `T_m(q, r)` for `(m + 1)`-increasing `r`. -/
theorem heteroMatrixTj_apply_of_isJIncreasing {n : ℕ} [NeZero n] (m : ℕ) (lam mu : Fin n → ℝ)
    (q : PermState n) {r : PermState n} (hr : IsJIncreasing n (m + 1) r) :
    heteroMatrixTj n m lam mu q r = (if q = r then (∑ i, lam i) + ∑ i, mu i else 0) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ q = permIncr n (m + 1) (permH i r)), lam (r i) := by
  rw [heteroMatrixTj_def, Finset.sum_neg_distrib, split_zero_filter_sum
    (fun i ↦ q = permIncr n (m + 1) (permH i r)), permH_zero, permIncr_eq_self_of_isJIncreasing hr]
  split_ifs with hqr
  · subst hqr; rw [sum_filter_one_le_eq_sub_zero (fun i ↦ lam (q i)), Equiv.sum_comp q lam,
      Equiv.sum_comp q mu]; ring
  · ring
private theorem apply_zero_of_eq_permIncr_permH {n j : ℕ} [NeZero n] (hjn : j + 2 ≤ n)
    {q p : PermState n} {i : Fin n} (hqi : q = permIncr n (j + 1) (permH i p)) : q 0 = p i := by
  have h0 := congrArg (· (0 : Fin n)) hqi
  rwa [permIncr_apply_of_lt _ (by change 0 < n - (j + 1); omega), permH_apply_zero] at h0
/-- Diagonal entry of `heteroMatrixTj` for `j + 2 \le n`. -/
theorem heteroMatrixTj_apply_self_of_lt {n j : ℕ} (hjn : j + 2 ≤ n) (lam mu : Fin n → ℝ)
    (q : PermState n) :
    heteroMatrixTj n j lam mu q q = (∑ i : Fin n, (lam i + mu i)) - lam (q ⟨0, by omega⟩) := by
  have : NeZero n := ⟨by omega⟩; rw [heteroMatrixTj_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hz : (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i q)), -lam (q i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨_, hqi⟩ := (Finset.mem_filter.mp hi).2
      have := congrArg Fin.val (q.injective (apply_zero_of_eq_permIncr_permH hjn hqi).symm)
      dsimp at this; have := (Finset.mem_filter.mp hi).2.1; omega
  rw [hz, add_zero, sum_filter_one_le_eq_sub_zero (fun i ↦ lam (q i)), Equiv.sum_comp q lam,
    Equiv.sum_comp q mu, Finset.sum_add_distrib]
  have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl; rw [h0]; ring
/-- Off-diagonal entry of `heteroMatrixTj` for `j + 2 \le n`. -/
theorem heteroMatrixTj_apply_of_ne {n j : ℕ} (hjn : j + 2 ≤ n) (lam mu : Fin n → ℝ)
    {q p : PermState n} (hne : q ≠ p) : heteroMatrixTj n j lam mu q p =
      if ∃ i : Fin n, 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i p) then -lam (q ⟨0, by omega⟩)
      else 0 := by
  have : NeZero n := ⟨by omega⟩; have h0eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  rw [heteroMatrixTj_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add, h0eq]
  by_cases hex : ∃ i : Fin n, 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i p)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]; obtain ⟨i₀, hi₀1, hqi₀⟩ := hex
    rw [show Finset.univ.filter
        (fun i : Fin n ↦ 1 ≤ i.val ∧ q = permIncr n (j + 1) (permH i p)) = {i₀} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, hqi⟩ ↦ p.injective ((apply_zero_of_eq_permIncr_permH hjn hqi).symm.trans
        (apply_zero_of_eq_permIncr_permH hjn hqi₀)), fun h ↦ h ▸ ⟨hi₀1, hqi₀⟩⟩,
      Finset.sum_singleton, apply_zero_of_eq_permIncr_permH hjn hqi₀]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
    exact Finset.sum_eq_zero fun i hi ↦ (hex ⟨i, (Finset.mem_filter.mp hi).2⟩).elim
/-- At `j = n - 1`, `T_{n-1}` on `Equiv.refl (Fin n)` reduces to `\sum_i \mu_i`. -/
theorem heteroMatrixTj_pred_apply_refl {n : ℕ} (hn : 1 ≤ n) (lam mu : Fin n → ℝ) :
    heteroMatrixTj n (n - 1) lam mu (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) = ∑ i, mu i := by
  rw [heteroMatrixTj_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, show Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val ∧
        Equiv.refl (Fin n) = permIncr n (n - 1 + 1) (permH i (Equiv.refl (Fin n)))) =
      Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]; intro _
    rw [Nat.sub_add_cancel hn, eq_comm, permIncr_eq_iff_of_isJIncreasing (isJIncreasing_refl n n)]
    intro a ha; omega, Finset.sum_neg_distrib]; simp only [Equiv.refl_apply]; ring
/-! ### Forward Grouped-Sum Variables -/
/-- Single forward-path grouping step `\sum_{k \ge n - 1 - j} v(g_{j,k}(q))`. -/
def heteroForwardStep (n j : ℕ) (v : PermState n → ℝ) (q : PermState n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j ≤ k.val), v (permG n j k q)
/-- Iterated forward-path grouped-sum variable sequence `\mathbf{v}^{(j)}`. -/
def heteroStageVec (n : ℕ) (v0 : PermState n → ℝ) : ℕ → PermState n → ℝ
  | 0 => v0 | j + 1 => heteroForwardStep n (j + 1) (heteroStageVec n v0 j)
@[simp] theorem heteroStageVec_zero (n : ℕ) (v0 : PermState n → ℝ) :
    heteroStageVec n v0 0 = v0 := by unfold heteroStageVec; rfl
@[simp] theorem heteroStageVec_succ (n : ℕ) (v0 : PermState n → ℝ) (j : ℕ) :
    heteroStageVec n v0 (j + 1) = heteroForwardStep n (j + 1) (heteroStageVec n v0 j) := by
  conv_lhs => unfold heteroStageVec
/-- Grouping `j`-increasing states into `g_{j,k}` cosets preserves total sums. -/
theorem sum_isJIncreasing_heteroForwardStep {n j : ℕ} (hjn : j + 1 ≤ n) (v : PermState n → ℝ) :
    (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)), heteroForwardStep n j v p) =
      ∑ q ∈ Finset.univ.filter (IsJIncreasing n j), v q := by
  unfold heteroForwardStep; rw [← Finset.sum_product' (Finset.univ.filter (IsJIncreasing n (j + 1)))
    (Finset.univ.filter (fun k : Fin n ↦ n - 1 - j ≤ k.val)) (fun p k ↦ v (permG n j k p))]
  refine Finset.sum_nbij (fun pk ↦ permG n j pk.2 pk.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro pk hpk; obtain ⟨hp, hk⟩ := Finset.mem_product.mp hpk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isJIncreasing_permG hjn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2⟩
  · intro ⟨p₁, k₁⟩ h₁ ⟨p₂, k₂⟩ h₂ heq; dsimp at heq
    obtain ⟨hp₁, hk₁⟩ := Finset.mem_product.mp h₁; obtain ⟨hp₂, hk₂⟩ := Finset.mem_product.mp h₂
    have hp_eq : p₁ = p₂ := by
      have := congrArg (permIncr n (j + 1)) heq
      rwa [permIncr_permG k₁ (Finset.mem_filter.mp hp₁).2,
        permIncr_permG k₂ (Finset.mem_filter.mp hp₂).2] at this
    subst hp_eq; exact congrArg (Prod.mk _) (permG_injective_left _
      (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 heq)
  · intro q hq; obtain ⟨⟨p, k⟩, hpk, _⟩ :=
      existsUnique_permG_of_isJIncreasing hjn (Finset.mem_filter.mp hq).2
    dsimp at hpk; obtain ⟨hp, hk, hgp⟩ := hpk
    exact ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, hgp⟩
/-- Closed-form prefix-coset formula for `\mathbf{v}^{(j)}_p` on `(j + 1)`-increasing `p`. -/
theorem heteroStageVec_eq_sum_prefix {n j : ℕ} (hjn : j + 1 ≤ n) (v0 : PermState n → ℝ)
    {p : PermState n} (hp : IsJIncreasing n (j + 1) p) : heteroStageVec n v0 j p =
      ∑ q ∈ Finset.univ.filter (fun q : PermState n ↦ ∀ a : Fin n, a.val < n - (j + 1) → q a = p a),
        v0 q := by
  induction j generalizing p with
  | zero => rw [heteroStageVec_zero, show Finset.univ.filter
      (fun q : PermState n ↦ ∀ a : Fin n, a.val < n - 1 → q a = p a) = {p} by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ← permIncr_eq_iff_of_isJIncreasing hp, Nat.zero_add, permIncr_one], Finset.sum_singleton]
  | succ j ih =>
    rw [heteroStageVec_succ]; unfold heteroForwardStep
    rw [Finset.sum_congr rfl fun k hk ↦ show heteroStageVec n v0 j (permG n (j + 1) k p) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ permIncr n (j + 1) q = permG n (j + 1) k p), v0 q by
      have hinc := isJIncreasing_permG hjn hp (Finset.mem_filter.mp hk).2; rw [ih (by omega) hinc]
      exact Finset.sum_congr (by ext q; simp [permIncr_eq_iff_of_isJIncreasing hinc])
        fun _ _ ↦ rfl, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        ← permIncr_eq_iff_of_isJIncreasing hp]; refine ⟨fun ⟨k, _, hqk⟩ ↦ ?_, fun hqp ↦ ?_⟩
      · rw [← permIncr_permIncr_of_le (Nat.le_succ (j + 1)) q, hqk, permIncr_permG k hp]
      · obtain ⟨⟨p', k⟩, hpk, _⟩ :=
          existsUnique_permG_of_isJIncreasing hjn (isJIncreasing_permIncr n (j + 1) q)
        dsimp at hpk; obtain ⟨hp', hk, hgp⟩ := hpk; have hp'eq : p' = p := by
          rw [← permIncr_permG k hp', hgp, permIncr_permIncr_of_le (Nat.le_succ (j + 1)), hqp]
        subst hp'eq; exact ⟨k, hk, hgp.symm⟩
    · intro k₁ hk₁ k₂ hk₂ hne; refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne <|
        permG_injective_left p (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
          ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
/-- Total sum conservation across forward stages (`\sum_{p \in Q} v^{(j)}_p = \sum_q v^{(0)}_q`). -/
theorem sum_isJIncreasing_heteroStageVec {n j : ℕ} (hjn : j + 1 ≤ n) (v0 : PermState n → ℝ) :
    (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)), heteroStageVec n v0 j p) =
      ∑ q : PermState n, v0 q := by
  induction j with
  | zero => rw [heteroStageVec_zero, show Finset.univ.filter (IsJIncreasing n 1) = Finset.univ by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact isJIncreasing_one n q]
  | succ j ih => rw [heteroStageVec_succ, sum_isJIncreasing_heteroForwardStep hjn, ih (by omega)]
private theorem filter_isJIncreasing_self (n : ℕ) :
    Finset.univ.filter (IsJIncreasing n n) = {Equiv.refl (Fin n)} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨eq_refl_of_isJIncreasing_self, fun h ↦ h ▸ isJIncreasing_refl n n⟩
/-- Terminal forward sum at `j = n - 1` equals `\sum_q v_{0, q}`. -/
theorem heteroStageVec_pred_refl {n : ℕ} (hn : 1 ≤ n) (v0 : PermState n → ℝ) :
    heteroStageVec n v0 (n - 1) (Equiv.refl (Fin n)) = ∑ q : PermState n, v0 q := by
  have h := sum_isJIncreasing_heteroStageVec (j := n - 1) (by omega) v0
  rwa [Nat.sub_add_cancel hn, filter_isJIncreasing_self, Finset.sum_singleton] at h

/-! ### Column/Row Operations and Forward/Backward Elimination Equivalence -/

/-- Column-operated stage-`j` matrix `T_j'`. -/
noncomputable def heteroMatrixTjPrime (n j : ℕ) (lam mu : Fin n → ℝ) :
    Matrix (PermState n) (PermState n) ℝ :=
  fun q r ↦ if IsJIncreasing n (j + 1) r then heteroMatrixTj n (j - 1) lam mu q r
    else heteroMatrixTj n (j - 1) lam mu q r -
      heteroMatrixTj n (j - 1) lam mu q (permIncr n (j + 1) r)
/-- Row-and-column-operated stage-`j` matrix `T_j''`. -/
noncomputable def heteroMatrixTjDoublePrime (n j : ℕ) (lam mu : Fin n → ℝ) :
    Matrix (PermState n) (PermState n) ℝ :=
  fun q r ↦ if IsJIncreasing n (j + 1) q then ∑ k ∈ Finset.univ.filter
      (fun k : Fin n ↦ n - 1 - j ≤ k.val), heteroMatrixTjPrime n j lam mu (permG n j k q) r
    else heteroMatrixTjPrime n j lam mu q r
/-- On `(j + 1)`-increasing columns `p`, `T_j'` coincides with `T_{j-1}`. -/
theorem heteroMatrixTjPrime_of_isJIncreasing {n j : ℕ} (lam mu : Fin n → ℝ) (q : PermState n)
    {p : PermState n} (hp : IsJIncreasing n (j + 1) p) :
    heteroMatrixTjPrime n j lam mu q p = heteroMatrixTj n (j - 1) lam mu q p := by
  unfold heteroMatrixTjPrime; exact ite_eq_left_iff.mpr fun h ↦ (h hp).elim
/-- On non-`(j + 1)`-increasing columns `g_{j,k}(p)` (`k > n - 1 - j`), `T_j'` subtracts column
`p` from column `g_{j,k}(p)` of `T_{j-1}`. -/
theorem heteroMatrixTjPrime_permG_eq_sub {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) (q : PermState n) {p : PermState n} (hp : IsJIncreasing n (j + 1) p)
    {k : Fin n} (hk : n - 1 - j < k.val) : heteroMatrixTjPrime n j lam mu q (permG n j k p) =
      heteroMatrixTj n (j - 1) lam mu q (permG n j k p) - heteroMatrixTj n (j - 1) lam mu q p := by
  have hnot : ¬ IsJIncreasing n (j + 1) (permG n j k p) := by
    rw [isJIncreasing_succ_permG_iff hj1 hjn hp (le_of_lt hk)]; omega
  unfold heteroMatrixTjPrime; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, permIncr_permG k hp]
private theorem isJIncreasing_succ_permH_of_lt {n j : ℕ} {i : Fin n} {p : PermState n}
    (hp : IsJIncreasing n (j + 1) p) (hi : i.val < n - 1 - j) :
    IsJIncreasing n (j + 1) (permH i p) := by
  rw [isJIncreasing_def] at hp ⊢; intro a b ha hab; have ha_gt : i.val < a.val := by omega
  rw [permH_apply_of_gt p ha_gt, permH_apply_of_gt p (lt_trans ha_gt hab)]; exact hp a b ha hab
private theorem exists_permG_of_not_succ {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    {r : PermState n} (hr : IsJIncreasing n j r) (hrn : ¬ IsJIncreasing n (j + 1) r) :
    ∃ p : PermState n, ∃ k : Fin n,
      IsJIncreasing n (j + 1) p ∧ n - 1 - j < k.val ∧ permG n j k p = r := by
  obtain ⟨⟨p, k⟩, hpk, _⟩ := existsUnique_permG_of_isJIncreasing hjn hr
  dsimp at hpk; obtain ⟨hp, hk, rfl⟩ := hpk; exact ⟨p, k, hp, lt_of_le_of_ne hk fun h ↦
    hrn ((isJIncreasing_succ_permG_iff hj1 hjn hp hk).mpr h.symm), rfl⟩
private theorem cycleIntervalSymm_permG_and_permH {n j : ℕ} (hjn : j + 1 ≤ n) {k : Fin n}
    (hk : n - 1 - j ≤ k.val) (p : PermState n) (i : Fin n) :
    let σ := (cycleIntervalPerm n (n - 1 - j) k).symm
    permG n j k p (σ i) = p i ∧ (n - 1 - j ≤ i.val →
      permIncr n j (permH (σ i) (permG n j k p)) = permIncr n j (permH i p)) := by
  intro σ; by_cases hik_eq : i = k
  · subst hik_eq; have hσ : σ i = ⟨n - 1 - j, Nat.lt_of_le_of_lt hk i.isLt⟩ := by
      ext; dsimp only; rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega
    exact ⟨by rw [permG_apply_base p hk (congrArg Fin.val hσ)],
      fun _ ↦ by rw [hσ, ← permIncr_permH_eq_permH_base_permG p hk]⟩
  · by_cases hlt : i.val < n - 1 - j
    · have hσ : σ i = i := Fin.ext (by rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega)
      exact ⟨by rw [hσ, permG_apply_of_lt p hlt], fun _ ↦ by omega⟩
    · by_cases hik : i.val < k.val
      · have hσ : σ i = ⟨i.val + 1, Nat.lt_of_le_of_lt hik k.isLt⟩ := by
          ext; dsimp only; rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega
        have hid := permIncr_permH_eq_permH_succ_permG p (not_lt.mp hlt) hik
        have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩; have h0 := congrArg (· (0 : Fin n)) hid
        rw [permIncr_apply_of_lt _ (by change 0 < n - j; omega),
          permIncr_apply_of_lt _ (by change 0 < n - j; omega),
          permH_apply_zero, permH_apply_zero] at h0
        exact ⟨by rw [hσ, ← h0], fun _ ↦ by rw [hσ, ← hid]⟩
      · have hgt : k.val < i.val := lt_of_le_of_ne (not_lt.mp hik) (Fin.val_ne_of_ne hik_eq).symm
        have hσ : σ i = i := Fin.ext (by rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega)
        exact ⟨by rw [hσ, permG_apply_of_gt p hgt],
          fun _ ↦ by rw [hσ, ← permIncr_permH_eq_permH_permG_of_gt p hk hgt]⟩
/-- Column-difference formula for `T_j'(q, g_{j,k}(p))` when `p` is `(j + 1)`-increasing and
`k > n - 1 - j`. -/
theorem heteroMatrixTjPrime_permG {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) (q : PermState n) {p : PermState n} (hp : IsJIncreasing n (j + 1) p)
    {k : Fin n} (hk : n - 1 - j < k.val) : heteroMatrixTjPrime n j lam mu q (permG n j k p) =
      (if q = permG n j k p then (∑ i : Fin n, lam i) + ∑ i : Fin n, mu i else 0) -
      (if q = p then (∑ i : Fin n, lam i) + ∑ i : Fin n, mu i else 0) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 - j ∧ q = permG n j k (permH i p)),
        lam (p i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 - j ∧ q = permH i p), lam (p i) := by
  have : NeZero n := ⟨by omega⟩; have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [heteroMatrixTjPrime_permG_eq_sub hj1 hjn lam mu q hp hk,
    heteroMatrixTj_apply_of_isJIncreasing (j - 1) lam mu q
      (hsub.symm ▸ isJIncreasing_permG hjn hp (le_of_lt hk)),
    heteroMatrixTj_apply_of_isJIncreasing (j - 1) lam mu q (hsub.symm ▸ hp.mono (Nat.le_succ j))]
  simp only [hsub, Finset.sum_filter]; let σ := (cycleIntervalPerm n (n - 1 - j) k).symm
  rw [← Equiv.sum_comp σ (fun i' ↦ if q = permIncr n j (permH i' (permG n j k p))
      then lam (permG n j k p i') else 0)]; have hpt : ∀ i : Fin n,
      (if q = permIncr n j (permH (σ i) (permG n j k p)) then lam (permG n j k p (σ i)) else 0) =
      (if q = permIncr n j (permH i p) then lam (p i) else 0) +
      (if i.val < n - 1 - j ∧ q = permG n j k (permH i p) then lam (p i) else 0) -
      if i.val < n - 1 - j ∧ q = permH i p then lam (p i) else 0 := fun i ↦ by
    obtain ⟨hgi, hhi⟩ := cycleIntervalSymm_permG_and_permH hjn (le_of_lt hk) p i; rw [hgi]
    by_cases hlt : i.val < n - 1 - j
    · have hσ : σ i = i := Fin.ext (by rw [cycleIntervalPerm_symm_apply_val]; split_ifs <;> omega)
      rw [hσ, permIncr_permH_permG_of_lt hp hlt hk, permIncr_permH_of_lt hp hlt]; simp [hlt]
    · rw [hhi (not_lt.mp hlt)]; simp [hlt]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
private theorem sum_permG_ite {n j : ℕ} (hjn : j + 1 ≤ n) {q : PermState n}
    (hq : IsJIncreasing n (j + 1) q) {r : PermState n} (hr : IsJIncreasing n j r) (c : ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j ≤ k.val),
        if permG n j k q = r then c else 0) = if q = permIncr n (j + 1) r then c else 0 := by
  by_cases hqr : q = permIncr n (j + 1) r
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hqr).elim]
    obtain ⟨⟨p', k₀⟩, hpk, _⟩ := existsUnique_permG_of_isJIncreasing hjn hr
    dsimp at hpk; obtain ⟨hp', hk₀, hgp'⟩ := hpk
    have hp'q : p' = q := by rw [hqr, ← hgp', permIncr_permG k₀ hp']
    subst hp'q; rw [← Finset.sum_filter, Finset.filter_filter, show Finset.univ.filter
        (fun k : Fin n ↦ n - 1 - j ≤ k.val ∧ permG n j k p' = r) = {k₀} by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hk, hgk⟩ ↦ permG_injective_left p' hk hk₀ (hgk.trans hgp'.symm),
        fun h ↦ h ▸ ⟨hk₀, hgp'⟩⟩, Finset.sum_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hqr h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hgk ↦ False.elim (hqr ?_)
    rw [← hgk, permIncr_permG k hq]
/-- Upper-left `(Q, Q)` block of `T_j''` coincides with `T_j` on `(j + 1)`-increasing states. -/
theorem heteroMatrixTjDoublePrime_eq_heteroMatrixTj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) {q p : PermState n} (hq : IsJIncreasing n (j + 1) q)
    (hp : IsJIncreasing n (j + 1) p) :
    heteroMatrixTjDoublePrime n j lam mu q p = heteroMatrixTj n j lam mu q p := by
  have : NeZero n := ⟨by omega⟩; have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hp_j : IsJIncreasing n (j - 1 + 1) p := hsub.symm ▸ hp.mono (Nat.le_succ j)
  unfold heteroMatrixTjDoublePrime; rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim,
    Finset.sum_congr rfl fun k _ ↦ show heteroMatrixTjPrime n j lam mu (permG n j k q) p =
      (if permG n j k q = p then (∑ i, lam i) + ∑ i, mu i else 0) -
        ∑ i, if permG n j k q = permIncr n j (permH i p) then lam (p i) else 0 by
      rw [heteroMatrixTjPrime_of_isJIncreasing lam mu _ hp,
        heteroMatrixTj_apply_of_isJIncreasing (j - 1) lam mu _ hp_j]
      simp only [hsub, Finset.sum_filter],
    Finset.sum_sub_distrib, sum_permG_ite hjn hq (hp.mono (Nat.le_succ j)),
    permIncr_eq_self_of_isJIncreasing hp, Finset.sum_comm,
    heteroMatrixTj_apply_of_isJIncreasing j lam mu q hp, Finset.sum_filter]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ by
    rw [sum_permG_ite hjn hq (isJIncreasing_permIncr n j (permH i p)),
      permIncr_permIncr_of_le (Nat.le_succ j)])
/-- Upper-right block `(Q, \overline{Q})` vanishing (`T_j''(q, g_{j,k}(p)) = 0`). -/
theorem heteroMatrixTjDoublePrime_permG_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) {q p : PermState n} (hq : IsJIncreasing n (j + 1) q)
    (hp : IsJIncreasing n (j + 1) p) {k : Fin n} (hk : n - 1 - j < k.val) :
    heteroMatrixTjDoublePrime n j lam mu q (permG n j k p) = 0 := by
  unfold heteroMatrixTjDoublePrime; rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
  let S := Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 - j)
  rw [Finset.sum_congr rfl fun k' _ ↦ show heteroMatrixTjPrime n j lam mu (permG n j k' q)
      (permG n j k p) = ((if permG n j k' q = permG n j k p then (∑ i, lam i) + ∑ i, mu i else 0) -
        (if permG n j k' q = p then (∑ i, lam i) + ∑ i, mu i else 0)) -
        ((∑ i ∈ S, if permG n j k' q = permG n j k (permH i p) then lam (p i) else 0) -
          ∑ i ∈ S, if permG n j k' q = permH i p then lam (p i) else 0) by
      dsimp [S]; rw [heteroMatrixTjPrime_permG hj1 hjn lam mu _ hp hk,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]; ring,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_permG_ite hjn hq (isJIncreasing_permG hjn hp (le_of_lt hk)), permIncr_permG k hp,
    sum_permG_ite hjn hq (hp.mono (Nat.le_succ j)), permIncr_eq_self_of_isJIncreasing hp,
    sub_self, zero_sub, Finset.sum_comm, Finset.sum_comm (t := S),
    Finset.sum_congr rfl fun i hi ↦ show (∑ y ∈ _,
        if permG n j y q = permG n j k (permH i p) then lam (p i) else 0) =
      ∑ y ∈ _, if permG n j y q = permH i p then lam (p i) else 0 by
      have hinc := isJIncreasing_succ_permH_of_lt hp (Finset.mem_filter.mp hi).2
      rw [sum_permG_ite hjn hq (isJIncreasing_permG hjn hinc (le_of_lt hk)), permIncr_permG k hinc,
        sum_permG_ite hjn hq (hinc.mono (Nat.le_succ j)), permIncr_eq_self_of_isJIncreasing hinc],
    sub_self, neg_zero]
/-- Upper-right block `(Q, \overline{Q})` vanishing directly on `\overline{Q}` states. -/
theorem heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) (lam mu : Fin n → ℝ) {q r : PermState n}
    (hq : IsJIncreasing n (j + 1) q) (hr : IsJIncreasing n j r)
    (hrn : ¬ IsJIncreasing n (j + 1) r) : heteroMatrixTjDoublePrime n j lam mu q r = 0 := by
  obtain ⟨p, k, hp, hk_gt, rfl⟩ := exists_permG_of_not_succ hj1 hjn hr hrn
  exact heteroMatrixTjDoublePrime_permG_eq_zero hj1 hjn lam mu hq hp hk_gt
/-- Lower-right block `(\overline{Q}, \overline{Q})` of `T_j''` coincides with `R_j` for
`j + 2 \le n`. -/
theorem heteroMatrixTjDoublePrime_eq_heteroMatrixRj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 2 ≤ n)
    (lam mu : Fin n → ℝ) {q r : PermState n} (hqn : ¬ IsJIncreasing n (j + 1) q)
    (hr : IsJIncreasing n j r) (hrn : ¬ IsJIncreasing n (j + 1) r) :
    heteroMatrixTjDoublePrime n j lam mu q r = heteroMatrixRj n j lam mu q r := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, k, hp, hk_gt, rfl⟩ := exists_permG_of_not_succ hj1 (by omega) hr hrn
  have hqp : q ≠ p := fun h ↦ hqn (h ▸ hp); have hz_p : (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ i.val < n - 1 - j ∧ q = permH i p), lam (p i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ False.elim <| hqn ((Finset.mem_filter.mp hi).2.2 ▸
      isJIncreasing_succ_permH_of_lt hp (Finset.mem_filter.mp hi).2.1)
  have h0lt : (0 : Fin n).val < n - 1 - j := by change 0 < n - 1 - j; omega
  unfold heteroMatrixTjDoublePrime; rw [ite_eq_right_iff.mpr fun h ↦ (hqn h).elim,
    heteroMatrixTjPrime_permG hj1 (by omega) lam mu q hp hk_gt, heteroMatrixRj_def,
    ite_eq_right_iff.mpr fun h ↦ (hqp h).elim, sub_zero, hz_p, add_zero,
    split_zero_filter_sum (fun i ↦ i.val < n - 1 - j ∧ q = permG n j k (permH i p))]
  simp only [h0lt, true_and, permH_zero]; by_cases hqg : q = permG n j k p
  · subst hqg; simp only [↓reduceIte]
    have hz_g : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧
        (i.val < n - 1 - j ∧ permG n j k p = permG n j k (permH i p))), lam (p i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by obtain ⟨hi1, hilt, heq⟩ := (Finset.mem_filter.mp hi).2
                                       rw [← permH_permG_comm_of_lt p hilt] at heq
                                       exact (permH_ne_self_of_pos hi1 _ heq.symm).elim
    rw [hz_g, add_zero, ← permG_apply_of_lt p h0lt, sum_filter_one_le_eq_sub_zero
      (fun i ↦ lam (permG n j k p i)), Equiv.sum_comp _ lam, Equiv.sum_comp _ mu]; ring
  · simp only [hqg, ↓reduceIte, zero_add, zero_sub, ← Finset.sum_neg_distrib]
    rw [show Finset.univ.filter
        (fun i : Fin n ↦ 1 ≤ i.val ∧ (i.val < n - 1 - j ∧ q = permG n j k (permH i p))) =
      Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < n - 1 - j ∧
        q = permH i (permG n j k p)) by
      apply Finset.ext; intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [permH_permG_comm_of_lt p h2]⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [← permH_permG_comm_of_lt p h2]⟩⟩]
    exact Finset.sum_congr rfl fun i hi ↦
      congrArg (fun x ↦ -lam x) (permG_apply_of_lt p (Finset.mem_filter.mp hi).2.2.1).symm
/-- At `j = n - 1` (`2 \le n`), `T_{n-1}''` on `\overline{Q} \times \overline{Q}` is diagonal. -/
theorem heteroMatrixTjDoublePrime_pred_eq_diag {n : ℕ} (hn : 2 ≤ n) (lam mu : Fin n → ℝ)
    {q r : PermState n} (hqn : ¬ IsJIncreasing n n q)
    (hr : IsJIncreasing n (n - 1) r) (hrn : ¬ IsJIncreasing n n r) :
    heteroMatrixTjDoublePrime n (n - 1) lam mu q r =
      if q = r then (∑ i : Fin n, lam i) + ∑ i : Fin n, mu i else 0 := by
  have hrn' : ¬ IsJIncreasing n (n - 1 + 1) r := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  obtain ⟨p, k, hp, hk_gt, rfl⟩ := exists_permG_of_not_succ (by omega) (by omega) hr hrn'
  have hp_n : IsJIncreasing n n p := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
  have hqn' : ¬ IsJIncreasing n (n - 1 + 1) q := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hqp : q ≠ p := fun h ↦ hqn (h ▸ hp_n); have hz1 : (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ i.val < n - 1 - (n - 1) ∧ q = permG n (n - 1) k (permH i p)),
        lam (p i)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2.1; omega
  have hz2 : (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ i.val < n - 1 - (n - 1) ∧ q = permH i p), lam (p i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2.1; omega
  unfold heteroMatrixTjDoublePrime; rw [ite_eq_right_iff.mpr fun h ↦ (hqn' h).elim,
    heteroMatrixTjPrime_permG (by omega) (by omega) lam mu q hp hk_gt,
    ite_eq_right_iff.mpr fun h ↦ (hqp h).elim, hz1, hz2]; ring
/-- Lower-left `(\overline{Q}, Q)` block of `T_j''` coincides with `T_{j-1}` on `(j + 1)`-increasing
columns. -/
theorem heteroMatrixTjDoublePrime_of_not_of_isJIncreasing (n j : ℕ) (lam mu : Fin n → ℝ)
    {q p : PermState n} (hqn : ¬ IsJIncreasing n (j + 1) q) (hp : IsJIncreasing n (j + 1) p) :
    heteroMatrixTjDoublePrime n j lam mu q p = heteroMatrixTj n (j - 1) lam mu q p := by
  unfold heteroMatrixTjDoublePrime
  rw [ite_eq_right_iff.mpr fun h ↦ (hqn h).elim, heteroMatrixTjPrime_of_isJIncreasing lam mu q hp]
/-- Transformed column-operation variable vector `(v^{(j)}(Q), v^{(j-1)}(\overline{Q}))`. -/
noncomputable def heteroColVar (n j : ℕ) (v : PermState n → ℝ) (r : PermState n) : ℝ :=
  if IsJIncreasing n (j + 1) r then heteroForwardStep n j v r else v r
theorem heteroColVar_def (n j : ℕ) (v : PermState n → ℝ) (r : PermState n) :
    heteroColVar n j v r = if IsJIncreasing n (j + 1) r then heteroForwardStep n j v r else v r :=
  by unfold heteroColVar; rfl
private theorem mul_add_sum_sub_mul {ι : Type*} (s : Finset ι) (a b : ℝ) (f g : ι → ℝ) :
    a * (b + ∑ k ∈ s, f k) + ∑ k ∈ s, (g k - a) * f k = a * b + ∑ k ∈ s, g k * f k := by
  rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (a * b + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Decomposition of `heteroForwardStep` into the `k = n - 1 - j` base term plus `k > n - 1 - j`. -/
theorem heteroForwardStep_eq_add_sum_gt {n j : ℕ} (hjn : j + 1 ≤ n)
    (f : PermState n → ℝ) (p : PermState n) : heteroForwardStep n j f p = f p +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val), f (permG n j k p) := by
  unfold heteroForwardStep; let base : Fin n := ⟨n - 1 - j, by omega⟩
  have hmem : base ∈ Finset.univ.filter (fun k : Fin n ↦ base.val ≤ k.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  change (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ base.val ≤ k.val), _) = _
  rw [← Finset.add_sum_erase _ _ hmem, permG_base_eq_self p rfl, show
    (Finset.univ.filter (fun k : Fin n ↦ base.val ≤ k.val)).erase base =
      Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val) by
    ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle fun h ↦ hne (Fin.ext h.symm),
      fun hlt ↦ ⟨fun h ↦ by subst h; dsimp [base] at hlt; omega, le_of_lt hlt⟩⟩]
/-- Column-operation invariance `T_{j-1} v = T_j' (\mathrm{heteroColVar}\ v)`. -/
theorem sum_mul_heteroMatrixTjPrime_heteroColVar {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) (v : PermState n → ℝ) (q : PermState n) :
    (∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
        heteroMatrixTjPrime n j lam mu q r * heteroColVar n j v r) =
      ∑ r ∈ Finset.univ.filter (IsJIncreasing n j), heteroMatrixTj n (j - 1) lam mu q r * v r := by
  rw [← sum_isJIncreasing_heteroForwardStep hjn
    (fun r ↦ heteroMatrixTjPrime n j lam mu q r * heteroColVar n j v r),
    ← sum_isJIncreasing_heteroForwardStep hjn (fun r ↦ heteroMatrixTj n (j - 1) lam mu q r * v r)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; have hp' := (Finset.mem_filter.mp hp).2
  rw [heteroForwardStep_eq_add_sum_gt hjn, heteroForwardStep_eq_add_sum_gt hjn,
    heteroMatrixTjPrime_of_isJIncreasing lam mu q hp', show heteroColVar n j v p = v p +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val), v (permG n j k p) by
      unfold heteroColVar; rw [ite_eq_left_iff.mpr fun h ↦ (h hp').elim,
        heteroForwardStep_eq_add_sum_gt hjn],
    Finset.sum_congr rfl fun k hk ↦ show heteroMatrixTjPrime n j lam mu q (permG n j k p) *
        heteroColVar n j v (permG n j k p) = (heteroMatrixTj n (j - 1) lam mu q (permG n j k p) -
          heteroMatrixTj n (j - 1) lam mu q p) * v (permG n j k p) by
      have hk_gt := (Finset.mem_filter.mp hk).2
      have hnot : ¬ IsJIncreasing n (j + 1) (permG n j k p) := by
        rw [isJIncreasing_succ_permG_iff hj1 hjn hp' (le_of_lt hk_gt)]; omega
      rw [heteroMatrixTjPrime_permG_eq_sub hj1 hjn lam mu q hp' hk_gt]
      unfold heteroColVar; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]]
  exact mul_add_sum_sub_mul _ _ _ _ _
/-- Backward variable recovery identity by subtracting `g_{j,k}(p)` terms from the grouped sum. -/
theorem heteroBackwardStep_recover {n j : ℕ} (hjn : j + 1 ≤ n) (v : PermState n → ℝ)
    (p : PermState n) : v p = heteroForwardStep n j v p -
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val), v (permG n j k p) := by
  linarith [heteroForwardStep_eq_add_sum_gt hjn v p]
private theorem filter_isJIncreasing_and_succ (n j : ℕ) :
    Finset.univ.filter (fun p ↦ IsJIncreasing n j p ∧ IsJIncreasing n (j + 1) p) =
      Finset.univ.filter (IsJIncreasing n (j + 1)) := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hp.mono (Nat.le_succ j), hp⟩⟩
private theorem sum_heteroMatrixTj_forwardStep {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) (v : PermState n → ℝ) {q : PermState n} (hq : IsJIncreasing n (j + 1) q) :
    (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)),
        heteroMatrixTj n j lam mu q p * heteroForwardStep n j v p) =
      heteroForwardStep n j (fun q' ↦ ∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
        heteroMatrixTj n (j - 1) lam mu q' r * v r) q := by
  trans ∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
    heteroMatrixTjDoublePrime n j lam mu q r * heteroColVar n j v r
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsJIncreasing n j))
      (IsJIncreasing n (j + 1)), Finset.filter_filter, Finset.filter_filter,
      filter_isJIncreasing_and_succ]; have hz : (∑ r ∈ Finset.univ.filter
        (fun r ↦ IsJIncreasing n j r ∧ ¬ IsJIncreasing n (j + 1) r),
          heteroMatrixTjDoublePrime n j lam mu q r * heteroColVar n j v r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by obtain ⟨hrj, hrn⟩ := (Finset.mem_filter.mp hr).2
                                       rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing
                                         hj1 hjn lam mu hq hrj hrn, zero_mul]
    rw [hz, add_zero]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := (Finset.mem_filter.mp hp).2; unfold heteroColVar
    rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj hj1 hjn lam mu hq hp',
      ite_eq_left_iff.mpr fun h ↦ (h hp').elim]
  · unfold heteroForwardStep; rw [Finset.sum_congr rfl fun r _ ↦
      show heteroMatrixTjDoublePrime n j lam mu q r * heteroColVar n j v r =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j ≤ k.val),
          heteroMatrixTjPrime n j lam mu (permG n j k q) r * heteroColVar n j v r by
        unfold heteroMatrixTjDoublePrime; rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim,
          Finset.sum_mul], Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
      sum_mul_heteroMatrixTjPrime_heteroColVar hj1 hjn lam mu v (permG n j k q)
/-- Forward/backward elimination equivalence across all stages `1 \le j \le n - 1` (`j + 1 \le n`),
expressed directly via `T_j''` on `(\overline{Q}, \overline{Q})`. -/
theorem heteroColumnReduction_tjDoublePrime_iff {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (lam mu : Fin n → ℝ) (v c : PermState n → ℝ) :
    (∀ q, IsJIncreasing n j q → (∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
      heteroMatrixTj n (j - 1) lam mu q r * v r) = c q) ↔
    (∀ q, IsJIncreasing n (j + 1) q → (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)),
      heteroMatrixTj n j lam mu q p * heteroForwardStep n j v p) = heteroForwardStep n j c q) ∧
    (∀ q, IsJIncreasing n j q → ¬ IsJIncreasing n (j + 1) q →
      (∑ r ∈ Finset.univ.filter (fun r ↦ IsJIncreasing n j r ∧ ¬ IsJIncreasing n (j + 1) r),
        heteroMatrixTjDoublePrime n j lam mu q r * v r) = c q - ∑ p ∈ Finset.univ.filter
          (IsJIncreasing n (j + 1)), heteroMatrixTjDoublePrime n j lam mu q p *
            heteroForwardStep n j v p) := by
  let lhs := fun q ↦ ∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
    heteroMatrixTj n (j - 1) lam mu q r * v r
  have hdprime_Qbar : ∀ q, IsJIncreasing n j q → ¬ IsJIncreasing n (j + 1) q →
      lhs q = (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)),
        heteroMatrixTjDoublePrime n j lam mu q p * heteroForwardStep n j v p) +
        ∑ r ∈ Finset.univ.filter (fun r ↦ IsJIncreasing n j r ∧ ¬ IsJIncreasing n (j + 1) r),
          heteroMatrixTjDoublePrime n j lam mu q r * v r := fun q _ hqn ↦ by
    dsimp [lhs]; rw [← sum_mul_heteroMatrixTjPrime_heteroColVar hj1 hjn lam mu v q,
      Finset.sum_congr rfl fun r _ ↦ show heteroMatrixTjPrime n j lam mu q r *
          heteroColVar n j v r = heteroMatrixTjDoublePrime n j lam mu q r * heteroColVar n j v r by
        unfold heteroMatrixTjDoublePrime; rw [ite_eq_right_iff.mpr fun h ↦ (hqn h).elim],
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsJIncreasing n j))
        (IsJIncreasing n (j + 1)), Finset.filter_filter, Finset.filter_filter,
      filter_isJIncreasing_and_succ]; congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_; unfold heteroColVar
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hp).2).elim]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_; unfold heteroColVar
      rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hr).2.2 h).elim]
  refine ⟨fun hsys ↦ ⟨fun q hq ↦ ?_, fun q hqj hqn ↦ ?_⟩, fun ⟨hQ, hQbar⟩ q hqj ↦ ?_⟩
  · rw [sum_heteroMatrixTj_forwardStep hj1 hjn lam mu v hq]; unfold heteroForwardStep
    exact Finset.sum_congr rfl fun k hk ↦
      hsys _ (isJIncreasing_permG hjn hq (Finset.mem_filter.mp hk).2)
  · have h1 : lhs q = c q := hsys q hqj; rw [hdprime_Qbar q hqj hqn] at h1; linarith
  · change lhs q = c q; by_cases hq_succ : IsJIncreasing n (j + 1) q
    · have hsum_eq : heteroForwardStep n j lhs q = heteroForwardStep n j c q := by
        rw [← sum_heteroMatrixTj_forwardStep hj1 hjn lam mu v hq_succ, hQ q hq_succ]
      have htail : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val),
          lhs (permG n j k q)) = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n - 1 - j < k.val),
            c (permG n j k q) := Finset.sum_congr rfl fun k hk ↦ by
        have hlt := (Finset.mem_filter.mp hk).2; have hgj := isJIncreasing_permG hjn hq_succ
          (le_of_lt hlt); have hgn : ¬ IsJIncreasing n (j + 1) (permG n j k q) := by
          rw [isJIncreasing_succ_permG_iff hj1 hjn hq_succ (le_of_lt hlt)]; omega
        rw [hdprime_Qbar _ hgj hgn, hQbar _ hgj hgn]; ring
      linarith [heteroBackwardStep_recover hjn lhs q, heteroBackwardStep_recover hjn c q]
    · rw [hdprime_Qbar q hqj hq_succ, hQbar q hqj hq_succ]; ring
/-- Forward/backward elimination equivalence in `R_j` form for `1 \le j` and `j + 2 \le n`. -/
theorem heteroColumnReduction_iff {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 2 ≤ n)
    (lam mu : Fin n → ℝ) (v c : PermState n → ℝ) :
    (∀ q, IsJIncreasing n j q → (∑ r ∈ Finset.univ.filter (IsJIncreasing n j),
      heteroMatrixTj n (j - 1) lam mu q r * v r) = c q) ↔
    (∀ q, IsJIncreasing n (j + 1) q → (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)),
      heteroMatrixTj n j lam mu q p * heteroForwardStep n j v p) = heteroForwardStep n j c q) ∧
    (∀ q, IsJIncreasing n j q → ¬ IsJIncreasing n (j + 1) q →
      (∑ r ∈ Finset.univ.filter (fun r ↦ IsJIncreasing n j r ∧ ¬ IsJIncreasing n (j + 1) r),
        heteroMatrixRj n j lam mu q r * v r) = c q - ∑ p ∈ Finset.univ.filter
          (IsJIncreasing n (j + 1)), heteroMatrixTjDoublePrime n j lam mu q p *
            heteroForwardStep n j v p) := by
  rw [heteroColumnReduction_tjDoublePrime_iff hj1 (by omega) lam mu v c]
  refine and_congr_right' (forall_congr' fun q ↦ imp_congr_right fun _ ↦ imp_congr_right fun hqn ↦
    eq_iff_eq_cancel_right.mpr (Finset.sum_congr rfl fun r hr ↦ ?_))
  obtain ⟨hrj, hrn⟩ := (Finset.mem_filter.mp hr).2
  rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj hj1 hjn lam mu hqn hrj hrn]
/-- Forward induction across stages `0 \le j \le n - 1`: `T_j v^{(j)} = c^{(j)}`. -/
theorem heteroStageVec_mul_heteroMatrixTj {n j : ℕ} (hjn : j + 1 ≤ n) {lam mu : Fin n → ℝ}
    {v0 c0 : PermState n → ℝ} (hv0 : Matrix.mulVec (heteroMatrixT0 n lam (∑ i, mu i)) v0 = c0) :
    ∀ q, IsJIncreasing n (j + 1) q → (∑ p ∈ Finset.univ.filter (IsJIncreasing n (j + 1)),
      heteroMatrixTj n j lam mu q p * heteroStageVec n v0 j p) = heteroStageVec n c0 j q := by
  induction j with
  | zero => intro q _; rw [show Finset.univ.filter (IsJIncreasing n (0 + 1)) = Finset.univ by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Nat.zero_add]
      exact isJIncreasing_one n p, heteroStageVec_zero, heteroStageVec_zero,
      heteroMatrixTj_zero_eq_heteroMatrixT0]; exact congrFun hv0 q
  | succ j ih => intro q hq; rw [heteroStageVec_succ, heteroStageVec_succ,
      sum_heteroMatrixTj_forwardStep (Nat.succ_pos j) hjn lam mu (heteroStageVec n v0 j) hq]
                 exact Finset.sum_congr rfl fun k hk ↦
                   ih (by omega) _ (isJIncreasing_permG hjn hq (Finset.mem_filter.mp hk).2)
/-- Terminal scalar quotient `v^{(n-1)}_{(1,\dots,n)} = (\sum_q c_{0, q}) / \sum_i \mu_i`. -/
theorem heteroStageVec_pred_refl_eq_div {n : ℕ} (hn : 1 ≤ n) {lam mu : Fin n → ℝ}
    {v0 c0 : PermState n → ℝ} (hv0 : Matrix.mulVec (heteroMatrixT0 n lam (∑ i, mu i)) v0 = c0)
    (hmu : (∑ i : Fin n, mu i) ≠ 0) : heteroStageVec n v0 (n - 1) (Equiv.refl (Fin n)) =
      (∑ q : PermState n, c0 q) / ∑ i : Fin n, mu i := by
  have hterm := heteroStageVec_mul_heteroMatrixTj (j := n - 1) (by omega) hv0
    (Equiv.refl (Fin n)) (isJIncreasing_refl n _)
  rw [Nat.sub_add_cancel hn, filter_isJIncreasing_self, Finset.sum_singleton,
    heteroMatrixTj_pred_apply_refl hn, heteroStageVec_pred_refl hn c0] at hterm
  exact eq_div_of_mul_eq hmu (by linarith)
/-! ### Coset Block Decomposition of `R_j` and Invertibility/Positivity of `T_j` and `R_j` -/
/-- Block-diagonal vanishing of `R_j` between distinct fixed-suffix cosets. -/
theorem heteroMatrixRj_eq_zero_of_suffix_ne (n j : ℕ) (lam mu : Fin n → ℝ)
    {q p : PermState n} (hsuf : ∃ m : Fin n, n - 1 - j ≤ m.val ∧ q m ≠ p m) :
    heteroMatrixRj n j lam mu q p = 0 := by
  obtain ⟨m, hm, hqm⟩ := hsuf; have hne : q ≠ p := fun h ↦ hqm (congrArg (· m) h)
  rw [heteroMatrixRj_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  refine Finset.sum_eq_zero fun i hi ↦ ?_; obtain ⟨_, hilt, hqp⟩ := (Finset.mem_filter.mp hi).2
  rw [hqp, permH_apply_of_gt p (lt_of_lt_of_le hilt hm)] at hqm; exact (hqm rfl).elim
/-- On each fixed-suffix coset `N`, `R_j(N, N)` equals `T_0` of size `(n - 1 - j)!`. -/
theorem heteroMatrixRj_extendPrefix {n j : ℕ} (hjn : j + 2 ≤ n) (lam mu : Fin n → ℝ)
    (p₀ : PermState n) (σ τ : PermState (n - 1 - j)) : let a : Fin n := ⟨n - 1 - j, by omega⟩
    heteroMatrixRj n j lam mu (extendPrefix a σ p₀) (extendPrefix a τ p₀) =
      heteroMatrixT0 (n - 1 - j) (fun r : Fin (n - 1 - j) ↦ lam (p₀ ⟨r.val, by omega⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) + ∑ l, mu l) σ τ := by
  intro a; have ha : 1 ≤ a.val := by change 1 ≤ n - 1 - j; omega
  have hrel : heteroMatrixRj n j lam mu (extendPrefix a σ p₀) (extendPrefix a τ p₀) =
      heteroLevelMatrix n lam 0 a (extendPrefix a σ p₀) (extendPrefix a τ p₀) +
        if σ = τ then ∑ l : Fin n, mu l else 0 := by
    rw [heteroMatrixRj_def, heteroLevelMatrix_apply_pos lam 0 ha]; by_cases hστ : σ = τ
    · subst hστ; simp [Equiv.sum_comp (extendPrefix a σ p₀) mu]
    · have hne : extendPrefix a σ p₀ ≠ extendPrefix a τ p₀ :=
        fun h ↦ hστ (extendPrefix_injective a p₀ h)
      simp only [hστ, hne, ↓reduceIte, add_zero]
      exact Finset.sum_congr (by ext i; simp [a, Fin.lt_def, and_assoc]) fun _ _ ↦ rfl
  rw [hrel, heteroLevelMatrix_extendPrefix n lam 0 a p₀ σ τ]
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, heteroMatrixT0_def]; split_ifs <;> ring
/-- Subtype of `j`-increasing permutation states. -/
abbrev JIncreasingPerm (n j : ℕ) : Type := {q : PermState n // IsJIncreasing n j q}
/-- Active submatrix of `T_j` on `(j+1)`-increasing states. -/
def heteroSubmatrixTj (n j : ℕ) (lam mu : Fin n → ℝ) :
    Matrix (JIncreasingPerm n (j + 1)) (JIncreasingPerm n (j + 1)) ℝ :=
  fun q p ↦ heteroMatrixTj n j lam mu q.1 p.1
/-- Subtype `\overline{Q}` of `j`-increasing, non-`(j+1)`-increasing permutation states. -/
abbrev NotSuccJIncreasingPerm (n j : ℕ) : Type :=
  {q : PermState n // IsJIncreasing n j q ∧ ¬ IsJIncreasing n (j + 1) q}
/-- Active submatrix of `R_j` on `\overline{Q} = \mathrm{NotSuccJIncreasingPerm}\ n\ j`. -/
def heteroSubmatrixRj (n j : ℕ) (lam mu : Fin n → ℝ) :
    Matrix (NotSuccJIncreasingPerm n j) (NotSuccJIncreasingPerm n j) ℝ :=
  fun q p ↦ heteroMatrixRj n j lam mu q.1 p.1
/-- Every column of `heteroSubmatrixTj n j lam mu` sums to `\sum_i \mu_i`. -/
theorem sum_col_heteroSubmatrixTj (n j : ℕ) (lam mu : Fin n → ℝ) (p : JIncreasingPerm n (j + 1)) :
    ∑ q : JIncreasingPerm n (j + 1), heteroSubmatrixTj n j lam mu q p = ∑ i : Fin n, mu i := by
  unfold heteroSubmatrixTj; simp only [heteroMatrixTj_def, Finset.sum_add_distrib,
    Subtype.ext_iff.symm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.sum_comp p.1 mu]
  have h2 : (∑ q : JIncreasingPerm n (j + 1), ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val ∧ q.1 = permIncr n (j + 1) (permH i p.1)), -lam (p.1 i)) =
      -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), lam (p.1 i) := by
    simp only [Finset.sum_filter, ite_and]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi1 : 1 ≤ i.val
    · let t : JIncreasingPerm n (j + 1) :=
        ⟨permIncr n (j + 1) (permH i p.1), isJIncreasing_permIncr n (j + 1) (permH i p.1)⟩
      have ht : ∀ q : JIncreasingPerm n (j + 1), (q.1 = permIncr n (j + 1) (permH i p.1)) ↔ q = t :=
        fun _ ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩; simp [hi1, ht]
    · simp [hi1]
  rw [h2]; ring
/-- Column sum of `heteroMatrixRj n j lam mu` on `PermState n`. -/
theorem sum_col_heteroMatrixRj (n j : ℕ) (lam mu : Fin n → ℝ) (p : PermState n) :
    ∑ q : PermState n, heteroMatrixRj n j lam mu q p = (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val ∧ n - 1 - j ≤ i.val), lam (p i)) + ∑ i : Fin n, mu i := by
  have heq : ∀ q : PermState n, heteroMatrixRj n j lam mu q p =
      (if q = p then (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), lam (q i)) +
        ∑ i, mu (q i) else 0) + ∑ i ∈ Finset.univ.filter
          (fun i : Fin n ↦ (1 ≤ i.val ∧ i.val < n - 1 - j) ∧ q = permH i p), -lam (p i) := by
    intro q; rw [heteroMatrixRj_def]; split_ifs with hqp
    · subst hqp; have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (1 ≤ i.val ∧
          i.val < n - 1 - j) ∧ q = permH i q), -lam (q i)) = 0 := Finset.sum_eq_zero fun i hi ↦
        (permH_ne_self_of_pos (Finset.mem_filter.mp hi).2.1.1 q
          (Finset.mem_filter.mp hi).2.2.symm).elim
      rw [hz, add_zero]
    · rw [zero_add]; exact Finset.sum_congr (by ext i; simp [and_assoc]) fun _ _ ↦ rfl
  simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Equiv.sum_comp p mu]; have h2 : (∑ q : PermState n, ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ (1 ≤ i.val ∧ i.val < n - 1 - j) ∧ q = permH i p), -lam (p i)) =
      -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < n - 1 - j), lam (p i) := by
    simp only [Finset.sum_filter, ite_and]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h1 : 1 ≤ i.val <;> by_cases h2 : i.val < n - 1 - j <;> simp [h1, h2]
  rw [h2, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val))
    (fun i : Fin n ↦ i.val < n - 1 - j), Finset.filter_filter, Finset.filter_filter,
    show Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ ¬ i.val < n - 1 - j) =
      Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ n - 1 - j ≤ i.val) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]; ring
private theorem isJIncreasing_permH_iff_of_lt {n m : ℕ} {i : Fin n} (r : PermState n)
    (hi : i.val < n - m) : IsJIncreasing n m (permH i r) ↔ IsJIncreasing n m r := by
  simp only [isJIncreasing_def]; refine ⟨fun h a b ha hab ↦ ?_, fun h a b ha hab ↦ ?_⟩ <;>
  · simpa [permH_apply_of_gt r (i := i) (m := a) (by omega),
      permH_apply_of_gt r (i := i) (m := b) (lt_trans (by omega) hab)] using h a b ha hab
/-- Column sum of `heteroSubmatrixRj` on `\overline{Q}`. -/
theorem sum_col_heteroSubmatrixRj (n j : ℕ) (lam mu : Fin n → ℝ) (p : NotSuccJIncreasingPerm n j) :
    ∑ q : NotSuccJIncreasingPerm n j, heteroSubmatrixRj n j lam mu q p = (∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ 1 ≤ i.val ∧ n - 1 - j ≤ i.val), lam (p.1 i)) + ∑ i : Fin n, mu i := by
  rw [← sum_col_heteroMatrixRj n j lam mu p.1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : PermState n ↦ IsJIncreasing n j q ∧ ¬ IsJIncreasing n (j + 1) q)]
  have hz : (∑ q ∈ Finset.univ.filter
      (fun q : PermState n ↦ ¬ (IsJIncreasing n j q ∧ ¬ IsJIncreasing n (j + 1) q)),
        heteroMatrixRj n j lam mu q p.1) = 0 := Finset.sum_eq_zero fun q hq ↦ by
    have hnot := (Finset.mem_filter.mp hq).2; have hne : q ≠ p.1 := fun h ↦ hnot (h ▸ p.2)
    rw [heteroMatrixRj_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    refine Finset.sum_eq_zero fun i hi ↦ False.elim (hnot ?_)
    obtain ⟨_, hilt, rfl⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨(isJIncreasing_permH_iff_of_lt p.1 (by omega)).mpr p.2.1,
      mt (isJIncreasing_permH_iff_of_lt p.1 (by omega)).mp p.2.2⟩
  rw [hz, add_zero]; exact Finset.sum_nbij Subtype.val
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private theorem offDiag_tj {n : ℕ} (j : ℕ) {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {q p : JIncreasingPerm n (j + 1)} (h : q ≠ p) : heteroSubmatrixTj n j lam mu q p ≤ 0 := by
  unfold heteroSubmatrixTj; rw [heteroMatrixTj_def,
    ite_eq_right_iff.mpr fun hc ↦ (h (Subtype.ext hc)).elim, zero_add]
  exact Finset.sum_nonpos fun i _ ↦ neg_nonpos.mpr (le_of_lt (hlam (p.1 i)))
private theorem offDiag_rj {n : ℕ} (j : ℕ) {lam mu : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {q p : NotSuccJIncreasingPerm n j} (h : q ≠ p) : heteroSubmatrixRj n j lam mu q p ≤ 0 := by
  unfold heteroSubmatrixRj; rw [heteroMatrixRj_def,
    ite_eq_right_iff.mpr fun hc ↦ (h (Subtype.ext hc)).elim]
  exact Finset.sum_nonpos fun i _ ↦ neg_nonpos.mpr (le_of_lt (hlam (p.1 i)))
section MMatrixProps
variable {n : ℕ} [NeZero n] (j : ℕ) {lam mu : Fin n → ℝ}
private theorem tj_col_pos (hmu : ∀ i, 0 < mu i) (p : JIncreasingPerm n (j + 1)) :
    0 < ∑ q, heteroSubmatrixTj n j lam mu q p := (sum_col_heteroSubmatrixTj n j lam mu p).symm ▸
  Finset.sum_pos (fun i _ ↦ hmu i) ⟨0, Finset.mem_univ 0⟩
private theorem rj_col_pos (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (p : NotSuccJIncreasingPerm n j) : 0 < ∑ q, heteroSubmatrixRj n j lam mu q p :=
  (sum_col_heteroSubmatrixRj n j lam mu p).symm ▸ add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ le_of_lt (hlam (p.1 i)))
    (Finset.sum_pos (fun i _ ↦ hmu i) ⟨0, Finset.mem_univ 0⟩)
/-- Nonsingularity of `heteroSubmatrixTj` on `(j + 1)`-increasing states. -/
theorem isUnit_det_heteroSubmatrixTj (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) :
    IsUnit (heteroSubmatrixTj n j lam mu).det :=
  mMatrix_isUnit_det (fun _ _ ↦ offDiag_tj j hlam) (tj_col_pos j hmu)
/-- M-matrix non-negativity of `heteroSubmatrixTj`. -/
theorem heteroSubmatrixTj_nonneg (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    {v : JIncreasingPerm n (j + 1) → ℝ} (hv : ∀ q, 0 ≤ (heteroSubmatrixTj n j lam mu).mulVec v q)
    (p : JIncreasingPerm n (j + 1)) : 0 ≤ v p :=
  mMatrix_nonneg_of_mulVec_nonneg (fun _ _ ↦ offDiag_tj j hlam) (tj_col_pos j hmu) hv p
/-- M-matrix strict positivity of `heteroSubmatrixTj`. -/
theorem heteroSubmatrixTj_pos (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    {v : JIncreasingPerm n (j + 1) → ℝ} (hv : ∀ q, 0 < (heteroSubmatrixTj n j lam mu).mulVec v q)
    (p : JIncreasingPerm n (j + 1)) : 0 < v p :=
  mMatrix_pos_of_mulVec_pos (fun _ _ ↦ offDiag_tj j hlam) (tj_col_pos j hmu) hv p
/-- Nonsingularity of `heteroSubmatrixRj` on `\overline{Q}`. -/
theorem isUnit_det_heteroSubmatrixRj (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) :
    IsUnit (heteroSubmatrixRj n j lam mu).det :=
  mMatrix_isUnit_det (fun _ _ ↦ offDiag_rj j hlam) (rj_col_pos j hlam hmu)
/-- M-matrix non-negativity of `heteroSubmatrixRj`. -/
theorem heteroSubmatrixRj_nonneg (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    {v : NotSuccJIncreasingPerm n j → ℝ} (hv : ∀ q, 0 ≤ (heteroSubmatrixRj n j lam mu).mulVec v q)
    (p : NotSuccJIncreasingPerm n j) : 0 ≤ v p :=
  mMatrix_nonneg_of_mulVec_nonneg (fun _ _ ↦ offDiag_rj j hlam) (rj_col_pos j hlam hmu) hv p
/-- M-matrix strict positivity of `heteroSubmatrixRj`. -/
theorem heteroSubmatrixRj_pos (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    {v : NotSuccJIncreasingPerm n j → ℝ} (hv : ∀ q, 0 < (heteroSubmatrixRj n j lam mu).mulVec v q)
    (p : NotSuccJIncreasingPerm n j) : 0 < v p :=
  mMatrix_pos_of_mulVec_pos (fun _ _ ↦ offDiag_rj j hlam) (rj_col_pos j hlam hmu) hv p
end MMatrixProps
end Papers.arxiv_2106_07247
end
