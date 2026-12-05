module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.NonSimplePole

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Finite-Dimensional Convex QP and Stabilization for Non-Simple Dominant Poles

Bridge equivalences, finite-horizon truncation stabilization (`prp_rep_posi_id_NUP`), and
$n = 2$ intended-domain non-vacuity for Section 7.1 of M. Khosravi and R. S. Smith,
*Regularized Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`,
proved under standard Lean axioms.

## Main declarations

- **Finite-dimensional QP bridge**: `nupQPObjective_eq_regObjective`, `isNUPQPFeasible_iff_trunc`.
- **Exact representer and horizon stabilization**: `prp_rep_posi_id_NUP`.
- **Joint $n = 2$ intended-domain non-vacuity**: `nup_two_joint_nonvacuity`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
Theorem `\label{prp:rep_posi_id_NUP}` and `\label{eqn:min_rho_x_finite_dim_NUP}`, lines 100--151).

## Formalization notes

1. Theorem `\label{prp:rep_posi_id_NUP}` (`sec_007_Extentions.tex`, line 101) cites
   `\label{ass:dom_pole_exciting}` (`DomPoleExciting D ρ`), which for $n \ge 2$ fails to constrain
   the unpenalized top coefficient $a$ when $L_{t_i}^u(f_{\rho, n - 1}) = 0$ for all $i$.
   `prp_rep_posi_id_NUP` assumes the sharp condition `TopPolyModeExciting D ρ n` (which reduces
   to `DomPoleExciting D ρ` at $n = 1$); see `README.md#formalization-notes`.
2. Line 145 references `\label{eqn:hm_rep}`, whose first summation upper limit is repaired to
   `Fin n_D` ($0, \dots, n_{\mathscr{D}} - 1$) in `reconstructH` and `reconstructSeq`; see
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-- Exact equality between `nupQPObjective` at $(a, \mathbf{a}, x)$ and `nupRegObjective` at
$(a, \mathbf{a}, \mathrm{reconstructH}\;H\;D\;t_{\min}\;m\;x)$. -/
theorem nupQPObjective_eq_regObjective {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D n : ℕ} (hn : 0 < n) (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (ρ lam eps : ℝ) (m : ℕ) (a : ℝ)
    (aVec : Fin (n - 1) → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    nupQPObjective K D ρ n lam eps m a aVec x =
      nupRegObjective D ρ n lam eps a aVec (reconstructH H D t_min m x) := by
  rw [nupQPObjective_def, nupRegObjective_def, nupEmpiricalLoss_def,
    reconstructH_norm_sq hKH D hu m x]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecY_apply, matB_NUP_mulVec_join hn D hu ρ a aVec i,
    reconstructH_causalReadout hKH D hu m x i]

/-- Equivalence between finite-dimensional QP feasibility `IsNUPQPFeasible` and membership of
`(a, aVec, reconstructH H D t_min m x)` in `nupTruncPositivitySet ρ n a_min m`. -/
theorem isNUPQPFeasible_iff_trunc {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {n_D n : ℕ} (hn : 0 < n) (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (ρ a_min : ℝ) (m : ℕ) (a : ℝ)
    (aVec : Fin (n - 1) → ℝ) (x : Fin (n_D + (m + 1)) → ℝ) :
    IsNUPQPFeasible K D.u D.t ρ n a_min m a aVec x ↔
      (a, aVec, reconstructH H D t_min m x) ∈ nupTruncPositivitySet ρ n a_min m := by
  rw [isNUPQPFeasible_iff, mem_nupTruncPositivitySet_iff]
  refine and_congr ⟨fun h t htm ↦ ?_, fun h s ↦ ?_⟩ Iff.rfl
  · have hs := h ⟨t, Nat.lt_succ_of_le htm⟩; dsimp only
    rwa [← reconstructH_eval_pos hKH D hu m x ⟨t, Nat.lt_succ_of_le htm⟩,
      matC_NUP_mulVec_join hn ρ a aVec ⟨t, Nat.lt_succ_of_le htm⟩] at hs
  · have hs := h s.1 (Nat.lt_succ_iff.mp s.2); dsimp only at hs
    rw [← reconstructH_eval_pos hKH D hu m x s, matC_NUP_mulVec_join hn ρ a aVec s]; exact hs

/-! ### 4. Representer Theorem, Finite-Horizon Stabilization, and Non-Vacuity -/

private lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_le_sqrt_of_sq_le {x B : ℝ} (hB : 0 ≤ B) (h : x ^ 2 ≤ B) :
    |x| ≤ Real.sqrt B := by
  rw [← Real.sq_sqrt hB] at h; exact abs_le_of_sq_le_sq h (Real.sqrt_nonneg B)

private lemma abs_apply_le_norm_mul_sqrt_pow {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hK_mercer : RKHS.IsMercerKernel K)
    (hKH : RKHS.IsSeqRKHS K H) {C ρ_d : ℝ} (hC_nn : 0 ≤ C) (hρd0 : 0 ≤ ρ_d)
    (hK_bd : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (h : H) (t : ℕ) :
    |h t| ≤ ‖h‖ * (Real.sqrt C * ρ_d ^ t) := by
  have hK_t : K t t ≤ C * (ρ_d ^ t) ^ 2 := by
    have := hK_bd t; rwa [abs_of_nonneg (hK_mercer.diag_nonneg t), mul_comm 2 t, pow_mul] at this
  have hsqrt_le : Real.sqrt (K t t) ≤ Real.sqrt C * ρ_d ^ t := by
    calc Real.sqrt (K t t) ≤ Real.sqrt (C * (ρ_d ^ t) ^ 2) := Real.sqrt_le_sqrt hK_t
      _ = Real.sqrt C * Real.sqrt ((ρ_d ^ t) ^ 2) := Real.sqrt_mul hC_nn _
      _ = Real.sqrt C * ρ_d ^ t := by rw [Real.sqrt_sq (pow_nonneg hρd0 t)]
  exact (RKHS.abs_apply_le_norm_mul_sqrt hKH h t).trans
    (mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _))

private lemma memℓp_one_of_kernelDominated_mercer {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hK_mercer : RKHS.IsMercerKernel K) (hKH : RKHS.IsSeqRKHS K H) {ρ : ℝ} (hρ1 : ρ < 1)
    (hdom : KernelDominated K ρ) (h : H) : Memℓp (h : ℕ → ℝ) 1 := by
  obtain ⟨C, hC_nn, ρ_d, hρd0, hρd_lt, hK_bd⟩ := kernelDominated_iff.mp hdom
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hgeom : Summable fun t : ℕ ↦ ‖h‖ * Real.sqrt C * ρ_d ^ t :=
    (summable_geometric_of_lt_one hρd0.le (hρd_lt.trans hρ1)).mul_left (‖h‖ * Real.sqrt C)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hgeom
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  simpa [mul_assoc] using abs_apply_le_norm_mul_sqrt_pow hK_mercer hKH hC_nn hρd0.le hK_bd h t

private lemma base_mem_nupTruncPositivitySet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {ρ a_min : ℝ} (hρ0 : 0 < ρ)
    (ha_min : 0 < a_min) (n m : ℕ) :
    ((a_min, (0 : Fin (n - 1) → ℝ), (0 : H))) ∈ nupTruncPositivitySet ρ n a_min m := by
  refine mem_nupTruncPositivitySet_iff.mpr ⟨fun t _ ↦ ?_, le_rfl⟩
  have h0 : (0 : H) t = 0 := by rw [← RKHS.inner_seqKerFun (0 : H) t, inner_zero_left]
  dsimp only; rw [h0, zero_add, nupDominantMode_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, polyMode_apply]
  exact mul_nonneg ha_min.le (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) _) (pow_nonneg hρ0.le t))

private lemma nup_strict_midpoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n : ℕ} (hn : 0 < n) (D : IdentificationData n_D)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) {ρ lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    (hexc : TopPolyModeExciting D ρ n) {v₁ v₂ : ℝ × (Fin (n - 1) → ℝ) × H}
    (hmid_le : nupRegObjective D ρ n lam eps ((v₁.1 + v₂.1) / 2)
        ((1 / 2 : ℝ) • v₁.2.1 + (1 / 2 : ℝ) • v₂.2.1)
        ((1 / 2 : ℝ) • v₁.2.2 + (1 / 2 : ℝ) • v₂.2.2) ≥
      (1 / 2 : ℝ) * nupRegObjective D ρ n lam eps v₁.1 v₁.2.1 v₁.2.2 +
        (1 / 2 : ℝ) * nupRegObjective D ρ n lam eps v₂.1 v₂.2.1 v₂.2.2) : v₁ = v₂ := by
  let pred (v : ℝ × (Fin (n - 1) → ℝ) × H) (i : Fin n_D) : ℝ :=
    PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n v.1 v.2.1) +
      PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2
  let v_mid : ℝ × (Fin (n - 1) → ℝ) × H :=
    ((v₁.1 + v₂.1) / 2, (1 / 2 : ℝ) • v₁.2.1 + (1 / 2 : ℝ) • v₂.2.1,
      (1 / 2 : ℝ) • v₁.2.2 + (1 / 2 : ℝ) • v₂.2.2)
  have hlin_readout : ∀ i : Fin n_D,
      pred v_mid i = (1 / 2 : ℝ) * pred v₁ i + (1 / 2 : ℝ) * pred v₂ i := fun i ↦ by
    dsimp only [pred, v_mid]
    rw [← inner_representerPhi D hu _ i, ← inner_representerPhi D hu v₁.2.2 i,
      ← inner_representerPhi D hu v₂.2.2 i, inner_add_left, inner_smul_left, inner_smul_left,
      ← matB_NUP_mulVec_join hn D hu, ← matB_NUP_mulVec_join hn D hu,
      ← matB_NUP_mulVec_join hn D hu]
    have hjoin : joinNUPParams ((1 / 2 : ℝ) • v₁.2.1 + (1 / 2 : ℝ) • v₂.2.1) ((v₁.1 + v₂.1) / 2) =
        (1 / 2 : ℝ) • joinNUPParams v₁.2.1 v₁.1 + (1 / 2 : ℝ) • joinNUPParams v₂.2.1 v₂.1 := by
      ext j; by_cases hj : j.1 < n - 1 <;> simp [joinNUPParams_apply, hj]; ring
    rw [hjoin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [conj_trivial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsum_loss : nupEmpiricalLoss D ρ n v_mid.1 v_mid.2.1 v_mid.2.2 =
      (1 / 2 : ℝ) * nupEmpiricalLoss D ρ n v₁.1 v₁.2.1 v₁.2.2 +
        (1 / 2 : ℝ) * nupEmpiricalLoss D ρ n v₂.1 v₂.2.1 v₂.2.2 -
        (1 / 4 : ℝ) * ∑ i : Fin n_D, (pred v₂ i - pred v₁ i) ^ 2 := by
    simp only [nupEmpiricalLoss_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpred_eq : ∀ v : ℝ × (Fin (n - 1) → ℝ) × H,
        D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n v.1 v.2.1) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2 = D.y i - pred v i :=
      fun _ ↦ sub_sub _ _ _
    rw [hpred_eq v_mid, hpred_eq v₁, hpred_eq v₂, hlin_readout i]; ring
  have hvec_id : (∑ j : Fin (n - 1), (v_mid.2.1 j) ^ 2) =
      (1 / 2 : ℝ) * (∑ j : Fin (n - 1), (v₁.2.1 j) ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin (n - 1), (v₂.2.1 j) ^ 2) -
        (1 / 4 : ℝ) * ∑ j : Fin (n - 1), (v₁.2.1 j - v₂.2.1 j) ^ 2 := by
    simp only [v_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_id := midpoint_norm_sq_H v₁.2.2 v₂.2.2
  change nupRegObjective D ρ n lam eps v_mid.1 v_mid.2.1 v_mid.2.2 ≥ _ at hmid_le
  change ‖v_mid.2.2‖ ^ 2 = _ at hnorm_id
  rw [nupRegObjective_apply, nupRegObjective_apply, nupRegObjective_apply,
    hsum_loss, hnorm_id, hvec_id] at hmid_le
  have hloss_nn : 0 ≤ ∑ i : Fin n_D, (pred v₂ i - pred v₁ i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hvec_nn : 0 ≤ ∑ j : Fin (n - 1), (v₁.2.1 j - v₂.2.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_nn : 0 ≤ ‖v₁.2.2 - v₂.2.2‖ ^ 2 := sq_nonneg _
  have hcomb : (1 / 4 : ℝ) * (∑ i : Fin n_D, (pred v₂ i - pred v₁ i) ^ 2) +
      (lam / 4) * ‖v₁.2.2 - v₂.2.2‖ ^ 2 +
      (eps / 4) * (∑ j : Fin (n - 1), (v₁.2.1 j - v₂.2.1 j) ^ 2) ≤ 0 := by linarith
  have hh_eq : v₁.2.2 = v₂.2.2 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
  have haVec_eq : v₁.2.1 = v₂.2.1 := by
    have hsum0 : (∑ j : Fin (n - 1), (v₁.2.1 j - v₂.2.1 j) ^ 2) = 0 := by nlinarith
    ext j; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)))
  have ha_eq : v₁.1 = v₂.1 := by
    obtain ⟨i₀, hi₀⟩ := topPolyModeExciting_iff.mp hexc
    have hsum0 : (∑ i : Fin n_D, (pred v₂ i - pred v₁ i) ^ 2) = 0 := by nlinarith
    have hi₀_eq := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i₀ (Finset.mem_univ i₀))
    dsimp only [pred] at hi₀_eq
    rw [hh_eq, haVec_eq, ← matB_NUP_mulVec_join hn D hu, ← matB_NUP_mulVec_join hn D hu] at hi₀_eq
    have hdiff : (matB_NUP D ρ n *ᵥ joinNUPParams v₂.2.1 v₂.1) i₀ -
        (matB_NUP D ρ n *ᵥ joinNUPParams v₂.2.1 v₁.1) i₀ = 0 := by linarith
    rw [Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct] at hdiff
    simp_rw [Matrix.row_apply, matB_NUP_apply] at hdiff
    rw [sum_joinNUPParams hn v₂.2.1 v₂.1
        (fun k ↦ PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ k)),
      sum_joinNUPParams hn v₂.2.1 v₁.1
        (fun k ↦ PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ k))] at hdiff
    have hmul : (v₂.1 - v₁.1) *
        PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ (n - 1)) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi₀)).symm
  rcases v₁ with ⟨a₁, av₁, h₁⟩; rcases v₂ with ⟨a₂, av₂, h₂⟩
  dsimp at ha_eq haVec_eq hh_eq; subst ha_eq haVec_eq hh_eq; rfl

/-- Deduplicated horizon-$m$ tail-feasibility helper: above `max 1 T₀`, any feasible minimizer of
`J_trunc_NUP` satisfies the full infinite-horizon positivity constraints `nupAllPositivitySet`. -/
private lemma nup_truncMin_mem_allPositivitySet {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    {n_D n : ℕ} {ρ a_min lam eps C ρ_d : ℝ} (hρ0 : 0 < ρ) (ha_min : 0 < a_min)
    (hlam : 0 < lam) (heps : 0 < eps) (hK_mercer : RKHS.IsMercerKernel K)
    (hKH : RKHS.IsSeqRKHS K H) (hC_nn : 0 ≤ C) (hρd0 : 0 < ρ_d)
    (hK_bd : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) {D : IdentificationData n_D} {T₀ m : ℕ}
    (hT₀ : ∀ t ≥ T₀,
      ((n - 1 : ℕ) : ℝ) *
          Real.sqrt ((|nupRegObjective D ρ n lam eps a_min 0 (0 : H)| + 1) / eps) * (t : ℝ)⁻¹ +
        Real.sqrt ((|nupRegObjective D ρ n lam eps a_min 0 (0 : H)| + 1) / lam) *
          Real.sqrt C * (ρ_d / ρ) ^ t < a_min)
    (hm : max 1 T₀ ≤ m) {a_w : ℝ} {aVec_w : Fin (n - 1) → ℝ} {h_w : H}
    (hfeas_w : (a_w, aVec_w, h_w) ∈ nupTruncPositivitySet ρ n a_min m)
    (hmin_w : IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a_w, aVec_w, h_w)) :
    (a_w, aVec_w, h_w) ∈ nupAllPositivitySet ρ n a_min := by
  let v₀ : ℝ × (Fin (n - 1) → ℝ) × H := (a_min, 0, 0)
  have hv₀_trunc : v₀ ∈ nupTruncPositivitySet ρ n a_min m :=
    base_mem_nupTruncPositivitySet hρ0 ha_min n m
  let M₀ : ℝ := nupRegObjective D ρ n lam eps a_min 0 (0 : H)
  let B_h : ℝ := Real.sqrt ((|M₀| + 1) / lam)
  let B_av : ℝ := Real.sqrt ((|M₀| + 1) / eps)
  have hobj_le_M₀ : nupRegObjective D ρ n lam eps a_w aVec_w h_w ≤ M₀ := by
    have h := isMinOn_iff.mp hmin_w v₀ (Set.mem_univ _)
    rwa [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hfeas_w,
      indicatorWithTop_of_mem hv₀_trunc, add_zero, add_zero, WithTop.coe_le_coe] at h
  have hM_lt : nupRegObjective D ρ n lam eps a_w aVec_w h_w ≤ |M₀| + 1 :=
    hobj_le_M₀.trans (by linarith [le_abs_self M₀])
  have hloss_nn : 0 ≤ nupEmpiricalLoss D ρ n a_w aVec_w h_w := by
    rw [nupEmpiricalLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hav_nn : 0 ≤ ∑ j : Fin (n - 1), (aVec_w j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_nn : 0 ≤ ‖h_w‖ ^ 2 := sq_nonneg _
  have hh_le : ‖h_w‖ ≤ B_h := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hlam).mpr ?_)
    rw [nupRegObjective_apply] at hM_lt; nlinarith
  have hav_le : ∀ j : Fin (n - 1), |aVec_w j| ≤ B_av := fun j ↦ by
    refine abs_le_sqrt_of_sq_le (by positivity) ((le_div_iff₀ heps).mpr ?_)
    have hj_le := Finset.single_le_sum (fun k _ ↦ sq_nonneg (aVec_w k)) (Finset.mem_univ j)
    rw [nupRegObjective_apply] at hM_lt; nlinarith
  rw [mem_nupTruncPositivitySet_iff] at hfeas_w
  rw [mem_nupAllPositivitySet_iff]
  refine ⟨fun t ↦ ?_, hfeas_w.2⟩
  rcases le_or_gt t m with htm | hmt
  · exact hfeas_w.1 t htm
  · have ht1 : 1 ≤ t := le_trans (le_max_left 1 T₀) (hm.trans hmt.le)
    have htT₀ : T₀ ≤ t := le_trans (le_max_right 1 T₀) (hm.trans hmt.le)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have htail_lt : ((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ +
        B_h * Real.sqrt C * (ρ_d / ρ) ^ t < a_min := hT₀ t htT₀
    have hh_t_bd : |h_w t| ≤ B_h * Real.sqrt C * ρ_d ^ t := by
      calc |h_w t| ≤ ‖h_w‖ * (Real.sqrt C * ρ_d ^ t) :=
            abs_apply_le_norm_mul_sqrt_pow hK_mercer hKH hC_nn hρd0.le hK_bd h_w t
        _ ≤ B_h * (Real.sqrt C * ρ_d ^ t) := mul_le_mul_of_nonneg_right hh_le (by positivity)
        _ = B_h * Real.sqrt C * ρ_d ^ t := by ring
    have hsub_bd : |∑ j : Fin (n - 1), aVec_w j * (t : ℝ) ^ j.1| ≤
        ((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ * (t : ℝ) ^ (n - 1) := by
      have hcard : (∑ _j : Fin (n - 1), B_av * ((t : ℝ)⁻¹ * (t : ℝ) ^ (n - 1))) =
          ((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ * (t : ℝ) ^ (n - 1) := by simp; ring
      rw [← hcard]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_pos (pow_pos ht_pos j.1)]
      refine mul_le_mul (hav_le j) ?_ (pow_nonneg ht_pos.le j.1) (by positivity)
      have hpow_le : (t : ℝ) ^ (j.1 + 1) ≤ (t : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr ht1) (by omega)
      rw [pow_succ] at hpow_le; exact (le_inv_mul_iff₀' ht_pos).mpr hpow_le
    have hpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ (n - 1) := one_le_pow₀ (Nat.one_le_cast.mpr ht1)
    have hh_scaled : B_h * Real.sqrt C * ρ_d ^ t ≤
        (B_h * Real.sqrt C * (ρ_d / ρ) ^ t) * ((t : ℝ) ^ (n - 1) * ρ ^ t) := by
      have hrw : (B_h * Real.sqrt C * (ρ_d / ρ) ^ t) * (1 * ρ ^ t) =
          B_h * Real.sqrt C * ρ_d ^ t := by
        rw [div_pow, one_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero t hρ0.ne')]
      rw [← hrw]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow_ge1 (pow_nonneg hρ0.le t)) (by positivity)
    have h1 : -((∑ j : Fin (n - 1), aVec_w j * (t : ℝ) ^ j.1) * ρ ^ t) ≤
        (((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ * (t : ℝ) ^ (n - 1)) * ρ ^ t := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hsub_bd) (pow_nonneg hρ0.le t)
    have h2 : -h_w t ≤ (B_h * Real.sqrt C * (ρ_d / ρ) ^ t) * ((t : ℝ) ^ (n - 1) * ρ ^ t) :=
      (neg_le_abs _).trans (hh_t_bd.trans hh_scaled)
    have h3 : (((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ +
        B_h * Real.sqrt C * (ρ_d / ρ) ^ t) * ((t : ℝ) ^ (n - 1) * ρ ^ t) ≤
        a_w * (t : ℝ) ^ (n - 1) * ρ ^ t := by
      calc (((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ +
            B_h * Real.sqrt C * (ρ_d / ρ) ^ t) * ((t : ℝ) ^ (n - 1) * ρ ^ t)
          ≤ a_w * ((t : ℝ) ^ (n - 1) * ρ ^ t) :=
            mul_le_mul_of_nonneg_right (htail_lt.le.trans hfeas_w.2) (by positivity)
        _ = a_w * (t : ℝ) ^ (n - 1) * ρ ^ t := (mul_assoc _ _ _).symm
    rw [nupDominantMode_apply]; simp only [polyMode_apply]
    have heq_alg : h_w t + (a_w * ((t : ℝ) ^ (n - 1) * ρ ^ t) +
        ∑ j : Fin (n - 1), aVec_w j * ((t : ℝ) ^ j.1 * ρ ^ t)) =
        (a_w * (t : ℝ) ^ (n - 1) +
          ∑ j : Fin (n - 1), aVec_w j * (t : ℝ) ^ j.1) * ρ ^ t + h_w t := by
      rw [add_mul, Finset.sum_mul]; simp_rw [mul_assoc]; ring
    rw [heq_alg]; linarith

private lemma nupTrunc_exists_unique_qp {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n : ℕ} (hn : 0 < n)
    {ρ a_min lam eps : ℝ} (hρ0 : 0 < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam) (heps : 0 < eps)
    (hKH : RKHS.IsSeqRKHS K H) {D : IdentificationData n_D} (hexc : TopPolyModeExciting D ρ n)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) (m : ℕ) :
    ∃ (a_m : ℝ) (aVec_m : Fin (n - 1) → ℝ) (h_m : H) (x_m : Fin (n_D + (m + 1)) → ℝ),
      (a_m, aVec_m, h_m) ∈ nupTruncPositivitySet ρ n a_min m ∧
      IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a_m, aVec_m, h_m) ∧
      (∀ v : ℝ × (Fin (n - 1) → ℝ) × H,
        IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ v → v = (a_m, aVec_m, h_m)) ∧
      h_m = reconstructH H D t_min m x_m ∧ ⇑h_m = reconstructSeq K D m x_m ∧
      IsNUPQPFeasible K D.u D.t ρ n a_min m a_m aVec_m x_m ∧
      IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
          nupQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
        {p | IsNUPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (a_m, aVec_m, x_m) ∧
      (∀ (a' : ℝ) (aVec' : Fin (n - 1) → ℝ) (x' : Fin (n_D + (m + 1)) → ℝ),
        IsNUPQPFeasible K D.u D.t ρ n a_min m a' aVec' x' →
        IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
            nupQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
          {p | IsNUPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (a', aVec', x') →
        a' = a_m ∧ aVec' = aVec_m ∧ reconstructH H D t_min m x' = h_m ∧
          reconstructSeq K D m x' = ⇑h_m) := by
  let v₀ : ℝ × (Fin (n - 1) → ℝ) × H := (a_min, 0, 0)
  have hv₀_trunc := base_mem_nupTruncPositivitySet (H := H) hρ0 ha_min n m
  let M₀ : ℝ := nupRegObjective D ρ n lam eps a_min 0 (0 : H)
  let W : Submodule ℝ H := LinearMap.range (reconstructLinMap H D t_min m)
  have : FiniteDimensional ℝ W := Module.Finite.range (reconstructLinMap H D t_min m)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : ProperSpace (ℝ × (Fin (n - 1) → ℝ) × W) := inferInstance
  let objW : ℝ × (Fin (n - 1) → ℝ) × W → ℝ :=
    fun p ↦ nupRegObjective D ρ n lam eps p.1 p.2.1 (p.2.2 : H)
  have hcont_objW : Continuous objW := by
    have h_eq : objW = fun p : ℝ × (Fin (n - 1) → ℝ) × W ↦
        (∑ i : Fin n_D, (D.y i -
            (p.1 * PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ (n - 1)) +
              ∑ j : Fin (n - 1), p.2.1 j *
                PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ j.1)) -
            PositiveSystem.causalReadoutSeq D.u (D.t i) (p.2.2 : H)) ^ 2) +
          lam * ‖(p.2.2 : H)‖ ^ 2 + eps * ∑ j : Fin (n - 1), (p.2.1 j) ^ 2 := by
      ext p; simp only [objW, nupRegObjective_apply, nupEmpiricalLoss_apply]; congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← matB_NUP_mulVec_join hn D hu, Matrix.mulVec_apply, dotProduct]
      simp_rw [Matrix.row_apply, matB_NUP_apply]
      rw [sum_joinNUPParams hn p.2.1 p.1
        (fun k ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ k))]
    rw [h_eq]; refine ((cont_finset_sum Finset.univ _ fun i _ ↦ ?_).add ?_).add ?_
    · refine ((continuous_const.sub ?_).sub ?_).pow 2
      · exact (continuous_fst.mul continuous_const).add
          (cont_finset_sum Finset.univ _ fun j _ ↦
            ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).mul continuous_const)
      · exact (continuous_causalReadout_H D hu i).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · exact continuous_const.mul ((continuous_norm.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).pow 2)
    · exact continuous_const.mul (cont_finset_sum Finset.univ _ fun j _ ↦
        (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).pow 2))
  let S_feas : Set (ℝ × (Fin (n - 1) → ℝ) × W) :=
    {p | (p.1, p.2.1, (p.2.2 : H)) ∈ nupTruncPositivitySet ρ n a_min m}
  let S_sub : Set (ℝ × (Fin (n - 1) → ℝ) × W) := S_feas ∩ {p | objW p ≤ M₀}
  let p₀ : ℝ × (Fin (n - 1) → ℝ) × W := (a_min, 0, 0)
  have hp₀_mem : p₀ ∈ S_sub := ⟨hv₀_trunc, show objW p₀ ≤ M₀ from le_rfl⟩
  have hS_closed : IsClosed S_sub := by
    have hfeas_eq : S_feas =
        (⋂ t ∈ Finset.range (m + 1),
          {p : ℝ × (Fin (n - 1) → ℝ) × W | 0 ≤ (p.2.2 : H) t + nupDominantMode ρ n p.1 p.2.1 t}) ∩
        {p | a_min ≤ p.1} := by
      ext p; simp only [S_feas, Set.mem_ofPred, mem_nupTruncPositivitySet_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    refine IsClosed.inter ?_ (isClosed_le hcont_objW continuous_const)
    rw [hfeas_eq]; refine IsClosed.inter (isClosed_biInter fun t _ ↦ ?_)
      (isClosed_le continuous_const continuous_fst)
    refine isClosed_le continuous_const (((continuous_eval_H t).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add ?_)
    simp_rw [nupDominantMode_apply]
    exact (continuous_fst.mul continuous_const).add (cont_finset_sum Finset.univ _ fun j _ ↦
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).mul continuous_const)
  have hS_bdd : Bornology.IsBounded S_sub := by
    obtain ⟨i₀, hi₀⟩ := topPolyModeExciting_iff.mp hexc
    let β₀ := PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ (n - 1))
    have hβ₀_pos : 0 < |β₀| := abs_pos.mpr hi₀
    let B_h := Real.sqrt ((|M₀| + 1) / lam); let B_av := Real.sqrt ((|M₀| + 1) / eps)
    let S_coeff := ∑ j : Fin (n - 1),
      |PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ j.1)|
    let B_a := (|D.y i₀| + Real.sqrt (|M₀| + 1) + B_av * S_coeff +
      B_h * ‖representerPhi H D t_min i₀‖) / |β₀|
    rw [Metric.isBounded_iff_subset_closedBall p₀]
    refine ⟨‖p₀‖ + (|B_a| + B_av + B_h), fun p ⟨_, hp_obj⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hM_lt : nupRegObjective D ρ n lam eps p.1 p.2.1 (p.2.2 : H) ≤ |M₀| + 1 :=
      hp_obj.trans (by linarith [le_abs_self M₀])
    have hloss_nn : 0 ≤ nupEmpiricalLoss D ρ n p.1 p.2.1 (p.2.2 : H) := by
      rw [nupEmpiricalLoss_apply]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hav_nn : 0 ≤ ∑ j : Fin (n - 1), (p.2.1 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_nn : 0 ≤ ‖(p.2.2 : H)‖ ^ 2 := sq_nonneg _
    rw [nupRegObjective_apply] at hM_lt
    have hh_le : ‖p.2.2‖ ≤ B_h := by
      change ‖(p.2.2 : H)‖ ≤ B_h
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hlam).mpr (by nlinarith))
    have hav_le : ∀ j : Fin (n - 1), |p.2.1 j| ≤ B_av := fun j ↦ by
      refine abs_le_sqrt_of_sq_le (by positivity) ((le_div_iff₀ heps).mpr ?_)
      have hj_le := Finset.single_le_sum (fun k _ ↦ sq_nonneg (p.2.1 k)) (Finset.mem_univ j)
      nlinarith
    have hav_norm : ‖p.2.1‖ ≤ B_av := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      exact fun j ↦ by simpa [Real.norm_eq_abs] using hav_le j
    have ha_le : |p.1| ≤ B_a := by
      let res₀ := D.y i₀ -
        PositiveSystem.causalReadoutSeq D.u (D.t i₀) (nupDominantMode ρ n p.1 p.2.1) -
        PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)
      have hi₀_sq : res₀ ^ 2 ≤ |M₀| + 1 := by
        have hle_sum : res₀ ^ 2 ≤ nupEmpiricalLoss D ρ n p.1 p.2.1 (p.2.2 : H) := by
          rw [nupEmpiricalLoss_apply]
          exact Finset.single_le_sum (f := fun i : Fin n_D ↦
              (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
                  (nupDominantMode ρ n p.1 p.2.1) -
                PositiveSystem.causalReadoutSeq D.u (D.t i) (p.2.2 : H)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        nlinarith
      have hi₀_abs := abs_le_sqrt_of_sq_le (by positivity) hi₀_sq
      have hexp : PositiveSystem.causalReadoutSeq D.u (D.t i₀) (nupDominantMode ρ n p.1 p.2.1) =
          p.1 * β₀ + ∑ j : Fin (n - 1), p.2.1 j *
            PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ j.1) := by
        rw [← matB_NUP_mulVec_join hn D hu, Matrix.mulVec_apply, dotProduct]
        simp_rw [Matrix.row_apply, matB_NUP_apply]
        exact sum_joinNUPParams hn p.2.1 p.1
          (fun k ↦ PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ k))
      have hsum_bd : |∑ j : Fin (n - 1), p.2.1 j *
          PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ j.1)| ≤ B_av * S_coeff := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hav_le j) (abs_nonneg _)
      have hh_read : |PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)| ≤
          B_h * ‖representerPhi H D t_min i₀‖ := by
        rw [← inner_representerPhi D hu _ i₀]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hh_le (norm_nonneg _))
      rw [le_div_iff₀ hβ₀_pos, ← abs_mul]
      let s₁ := ∑ j : Fin (n - 1),
        p.2.1 j * PositiveSystem.causalReadoutSeq D.u (D.t i₀) (polyMode ρ j.1)
      let s₂ := PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)
      have h_id : p.1 * β₀ = D.y i₀ - res₀ - s₁ - s₂ := by
        dsimp only [res₀, s₁, s₂]; rw [hexp]; ring
      have htri : |p.1 * β₀| ≤ |D.y i₀| + |res₀| + |s₁| + |s₂| := by
        rw [h_id]; linarith [abs_sub (D.y i₀ - res₀ - s₁) s₂,
          abs_sub (D.y i₀ - res₀) s₁, abs_sub (D.y i₀) res₀]
      linarith
    have hp_norm : ‖p‖ ≤ |B_a| + B_av + B_h := by
      have h1 : ‖p‖ = max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) := rfl
      rw [h1, Real.norm_eq_abs]
      refine max_le (ha_le.trans (le_trans (le_abs_self B_a) ?_))
        (max_le (hav_norm.trans ?_) (hh_le.trans ?_)) <;>
        linarith [abs_nonneg B_a, Real.sqrt_nonneg ((|M₀| + 1) / eps),
          Real.sqrt_nonneg ((|M₀| + 1) / lam)]
    exact (norm_sub_le p p₀).trans (by linarith)
  obtain ⟨p_star, hp_star_mem, hp_star_min⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩).exists_isMinOn
      ⟨p₀, hp₀_mem⟩ hcont_objW.continuousOn
  obtain ⟨x_m, hx_m⟩ := p_star.2.2.2; rw [reconstructLinMap_apply] at hx_m
  let a_m := p_star.1; let aVec_m := p_star.2.1; let h_m : H := p_star.2.2
  have hx_m_eq : h_m = reconstructH H D t_min m x_m := hx_m.symm
  have hx_m_seq : ⇑h_m = reconstructSeq K D m x_m :=
    funext fun t ↦ hx_m_eq ▸ reconstructH_apply hKH D hu m x_m t
  have hm_feas : (a_m, aVec_m, h_m) ∈ nupTruncPositivitySet ρ n a_min m := hp_star_mem.1
  have hmin_trunc : IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a_m, aVec_m, h_m) := by
    rw [isMinOn_iff]; intro v _
    by_cases hv : v ∈ nupTruncPositivitySet ρ n a_min m
    · rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hm_feas,
        indicatorWithTop_of_mem hv, add_zero, add_zero, WithTop.coe_le_coe]
      let h_projW : W := W.orthogonalProjectionOnto v.2.2
      have hproj_inner : ∀ w ∈ W, ⟪(h_projW : H), w⟫_ℝ = ⟪v.2.2, w⟫_ℝ := fun w hw ↦ by
        rw [Submodule.coe_orthogonalProjectionOnto_apply, W.inner_starProjection_left_eq_right,
          W.starProjection_eq_self_iff.mpr hw]
      have hproj_read : ∀ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (h_projW : H) =
          PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2 := fun i ↦ by
        rw [← inner_representerPhi D hu _ i, ← inner_representerPhi D hu v.2.2 i]
        exact hproj_inner _ (representerPhi_mem_range_reconstruct H D t_min m i)
      have hproj_eval : ∀ t ≤ m, (h_projW : H) t = v.2.2 t := fun t htm ↦ by
        rw [← RKHS.inner_seqKerFun _ t, ← RKHS.inner_seqKerFun v.2.2 t]
        exact hproj_inner _ (seqKerFun_mem_range_reconstruct H D t_min m ⟨t, Nat.lt_succ_of_le htm⟩)
      have hproj_feas : (v.1, v.2.1, (h_projW : H)) ∈ nupTruncPositivitySet ρ n a_min m := by
        rw [mem_nupTruncPositivitySet_iff] at hv ⊢
        exact ⟨fun t htm ↦ by rw [hproj_eval t htm]; exact hv.1 t htm, hv.2⟩
      have hproj_obj_le : objW (v.1, v.2.1, h_projW) ≤
          nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 := by
        dsimp only [objW]
        rw [nupRegObjective_apply, nupRegObjective_apply, nupEmpiricalLoss_apply,
          nupEmpiricalLoss_apply]
        have hloss_eq : (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
              (nupDominantMode ρ n v.1 v.2.1) -
            PositiveSystem.causalReadoutSeq D.u (D.t i) (h_projW : H)) ^ 2) =
            ∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
                (nupDominantMode ρ n v.1 v.2.1) -
              PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hproj_read i]
        have hnorm_le : ‖(h_projW : H)‖ ^ 2 ≤ ‖v.2.2‖ ^ 2 := by
          have hpyth := W.norm_sq_eq_add_norm_sq_starProjection v.2.2
          have hnn : 0 ≤ ‖Wᗮ.starProjection v.2.2‖ ^ 2 := sq_nonneg _
          rw [Submodule.coe_orthogonalProjectionOnto_apply]; linarith
        rw [hloss_eq]; nlinarith
      rcases le_or_gt (objW (v.1, v.2.1, h_projW)) M₀ with hle_M₀ | hgt_M₀
      · exact (hp_star_min ⟨hproj_feas, hle_M₀⟩).trans hproj_obj_le
      · exact hp_star_mem.2.trans (hgt_M₀.le.trans hproj_obj_le)
    · simp [J_trunc_NUP_def, hv]
  have huniq_trunc : ∀ v : ℝ × (Fin (n - 1) → ℝ) × H,
      IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ v → v = (a_m, aVec_m, h_m) := by
    intro v hv_min
    have hv_le := isMinOn_iff.mp hv_min (a_m, aVec_m, h_m) (Set.mem_univ _)
    have hm_le := isMinOn_iff.mp hmin_trunc v (Set.mem_univ _)
    have hv_feas : v ∈ nupTruncPositivitySet ρ n a_min m := by
      by_contra hnot
      rw [J_trunc_NUP_def, indicatorWithTop_of_notMem hnot, WithTop.add_top, J_trunc_NUP_def,
        indicatorWithTop_of_mem hm_feas, add_zero, top_le_iff] at hv_le
      exact WithTop.coe_ne_top hv_le
    rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hv_feas,
      indicatorWithTop_of_mem hm_feas, add_zero, add_zero, WithTop.coe_le_coe] at hv_le hm_le
    have heq_val : nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 =
        nupRegObjective D ρ n lam eps a_m aVec_m h_m := le_antisymm hv_le hm_le
    let v_mid : ℝ × (Fin (n - 1) → ℝ) × H :=
      ((v.1 + a_m) / 2, (1 / 2 : ℝ) • v.2.1 + (1 / 2 : ℝ) • aVec_m,
        (1 / 2 : ℝ) • v.2.2 + (1 / 2 : ℝ) • h_m)
    have hmid_feas : v_mid ∈ nupTruncPositivitySet ρ n a_min m := by
      have hv_f := mem_nupTruncPositivitySet_iff.mp hv_feas
      have hm_f := mem_nupTruncPositivitySet_iff.mp hm_feas
      rw [mem_nupTruncPositivitySet_iff]
      refine ⟨fun t htm ↦ ?_, by dsimp [v_mid]; linarith [hv_f.2, hm_f.2]⟩
      have h1 := hv_f.1 t htm; have h2 := hm_f.1 t htm
      have ht_eval : v_mid.2.2 t = (1 / 2 : ℝ) * v.2.2 t + (1 / 2 : ℝ) * h_m t := by
        dsimp [v_mid]
        rw [← RKHS.inner_seqKerFun _ t, inner_add_left, inner_smul_left, inner_smul_left,
          RKHS.inner_seqKerFun, RKHS.inner_seqKerFun]; simp
      have ht_dom : nupDominantMode ρ n v_mid.1 v_mid.2.1 t =
          (1 / 2 : ℝ) * nupDominantMode ρ n v.1 v.2.1 t +
            (1 / 2 : ℝ) * nupDominantMode ρ n a_m aVec_m t := by
        dsimp [v_mid]
        rw [nupDominantMode_apply, nupDominantMode_apply, nupDominantMode_apply, mul_add, mul_add,
          Finset.mul_sum, Finset.mul_sum]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc]; ring
      rw [ht_eval, ht_dom]; linarith
    have hmid_ge : nupRegObjective D ρ n lam eps a_m aVec_m h_m ≤
        nupRegObjective D ρ n lam eps v_mid.1 v_mid.2.1 v_mid.2.2 := by
      have h := isMinOn_iff.mp hmin_trunc v_mid (Set.mem_univ _)
      rwa [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hm_feas,
        indicatorWithTop_of_mem hmid_feas, add_zero, add_zero, WithTop.coe_le_coe] at h
    exact nup_strict_midpoint hn D hu hlam heps hexc (by linarith)
  have hqp_feas : IsNUPQPFeasible K D.u D.t ρ n a_min m a_m aVec_m x_m := by
    rw [isNUPQPFeasible_iff_trunc hKH hn D hu, ← hx_m_eq]; exact hm_feas
  have hqp_min : IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
        nupQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
      {p | IsNUPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (a_m, aVec_m, x_m) := by
    rw [isMinOn_iff]; intro p hp
    rw [nupQPObjective_eq_regObjective hKH hn D hu, nupQPObjective_eq_regObjective hKH hn D hu,
      ← hx_m_eq]
    have hp_trunc := (isNUPQPFeasible_iff_trunc hKH hn D hu ρ a_min m p.1 p.2.1 p.2.2).mp hp
    have h := isMinOn_iff.mp hmin_trunc (p.1, p.2.1, reconstructH H D t_min m p.2.2)
      (Set.mem_univ _)
    rwa [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hm_feas,
      indicatorWithTop_of_mem hp_trunc, add_zero, add_zero, WithTop.coe_le_coe] at h
  refine ⟨a_m, aVec_m, h_m, x_m, hm_feas, hmin_trunc, huniq_trunc, hx_m_eq, hx_m_seq,
    hqp_feas, hqp_min, fun a' aVec' x' hx'_feas hx'_min ↦ ?_⟩
  have hle1 := isMinOn_iff.mp hx'_min (a_m, aVec_m, x_m) hqp_feas
  have hx'_trunc := (isNUPQPFeasible_iff_trunc hKH hn D hu ρ a_min m a' aVec' x').mp hx'_feas
  have hmin_cand : IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ
      (a', aVec', reconstructH H D t_min m x') := by
    rw [isMinOn_iff]; intro w _
    refine le_trans ?_ (isMinOn_iff.mp hmin_trunc w (Set.mem_univ _))
    rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hx'_trunc,
      indicatorWithTop_of_mem hm_feas, add_zero, add_zero, WithTop.coe_le_coe]
    rwa [nupQPObjective_eq_regObjective hKH hn D hu, nupQPObjective_eq_regObjective hKH hn D hu,
      ← hx_m_eq] at hle1
  have heq := huniq_trunc (a', aVec', reconstructH H D t_min m x') hmin_cand
  have hh'_eq : reconstructH H D t_min m x' = h_m := congrArg (fun z ↦ z.2.2) heq
  exact ⟨congrArg Prod.fst heq, congrArg (fun z ↦ z.2.1) heq, hh'_eq,
    funext fun t ↦ (reconstructH_apply hKH D hu m x' t).symm.trans (by rw [hh'_eq])⟩

/-- Exact representer and finite-horizon stabilization theorem for non-simple unique dominant
poles: under kernel exponential dominance, top polynomial-mode excitation `TopPolyModeExciting`,
finite input past, and a finite-Hankel-rank kernel, every finite-horizon truncation $m$ admits a
unique minimizer $(a^{(m)}, \mathbf{a}^{(m)}, h^{(m)})$ computed via the convex quadratic program
`nupQPObjective` / `IsNUPQPFeasible` and `reconstructH` / `reconstructSeq`, and there exists $m^*$
above which $(a^{(m)}, \mathbf{a}^{(m)}, h^{(m)})$ stabilizes, solves `J_F_NUP` globally, and
synthesizes an internally positive impulse response in $\mathscr{P}_{\rho, n} \subseteq
\mathscr{P}$. -/
theorem prp_rep_posi_id_NUP {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n : ℕ}
    (hn : 0 < n) {ρ a_min lam eps : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha_min : 0 < a_min)
    (hlam : 0 < lam) (heps : 0 < eps) (hK_fhr : RKHS.IsFiniteHankelRankKernel K)
    (hKH : RKHS.IsSeqRKHS K H) (hdom : KernelDominated K ρ) {D : IdentificationData n_D}
    (hexc : TopPolyModeExciting D ρ n) {t_min : ℤ} (hu : VanishesBefore D.u t_min) :
    (∀ m : ℕ, ∃ (a_m : ℝ) (aVec_m : Fin (n - 1) → ℝ) (h_m : H)
        (x_m : Fin (n_D + (m + 1)) → ℝ),
      (a_m, aVec_m, h_m) ∈ nupTruncPositivitySet ρ n a_min m ∧
      IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a_m, aVec_m, h_m) ∧
      (∀ v : ℝ × (Fin (n - 1) → ℝ) × H,
        IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ v → v = (a_m, aVec_m, h_m)) ∧
      h_m = reconstructH H D t_min m x_m ∧ ⇑h_m = reconstructSeq K D m x_m ∧
      IsNUPQPFeasible K D.u D.t ρ n a_min m a_m aVec_m x_m ∧
      IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
          nupQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
        {p | IsNUPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (a_m, aVec_m, x_m) ∧
      (∀ (a' : ℝ) (aVec' : Fin (n - 1) → ℝ) (x' : Fin (n_D + (m + 1)) → ℝ),
        IsNUPQPFeasible K D.u D.t ρ n a_min m a' aVec' x' →
        IsMinOn (fun p : ℝ × (Fin (n - 1) → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
            nupQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
          {p | IsNUPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (a', aVec', x') →
        a' = a_m ∧ aVec' = aVec_m ∧ reconstructH H D t_min m x' = h_m ∧
          reconstructSeq K D m x' = ⇑h_m)) ∧
    (∃ m_star : ℕ, ∀ (m : ℕ), m_star ≤ m →
      ∀ (a_m : ℝ) (aVec_m : Fin (n - 1) → ℝ) (h_m : H),
        IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a_m, aVec_m, h_m) →
        IsMinOn (J_F_NUP D ρ n a_min lam eps) Set.univ (a_m, aVec_m, h_m) ∧
        (fun t : ℕ ↦ nupDominantMode ρ n a_m aVec_m t + h_m t) ∈ nupPosSet ρ n ∧
        (fun t : ℕ ↦ nupDominantMode ρ n a_m aVec_m t + h_m t) ∈ intPosSet ∧
        ∀ (m₂ : ℕ), m_star ≤ m₂ →
          ∀ (a₂ : ℝ) (aVec₂ : Fin (n - 1) → ℝ) (h₂ : H),
            IsMinOn (J_trunc_NUP D ρ n a_min lam eps m₂) Set.univ (a₂, aVec₂, h₂) →
            (a_m, aVec_m, h_m) = (a₂, aVec₂, h₂)) := by
  have htrunc_sol := nupTrunc_exists_unique_qp hn hρ0 ha_min hlam heps hKH hexc hu
  refine ⟨htrunc_sol, ?_⟩
  obtain ⟨C, hC_nn, ρ_d, hρd0, hρd_lt, hK_bd⟩ := kernelDominated_iff.mp hdom
  let M₀ : ℝ := nupRegObjective D ρ n lam eps a_min 0 (0 : H)
  let B_h := Real.sqrt ((|M₀| + 1) / lam); let B_av := Real.sqrt ((|M₀| + 1) / eps)
  have htail_tendsto : Filter.Tendsto
      (fun t : ℕ ↦ ((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹ + B_h * Real.sqrt C * (ρ_d / ρ) ^ t)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ ((n - 1 : ℕ) : ℝ) * B_av * (t : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (((n - 1 : ℕ) : ℝ) * B_av)
    have h2 : Filter.Tendsto (fun t : ℕ ↦ B_h * Real.sqrt C * (ρ_d / ρ) ^ t)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρd0.le hρ0.le)
        ((div_lt_one hρ0).mpr hρd_lt)).const_mul (B_h * Real.sqrt C)
    simpa using h1.add h2
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_tendsto).2 a_min ha_min)
  refine ⟨max 1 T₀, fun m hm a_m aVec_m h_m hmin_m ↦ ?_⟩
  obtain ⟨a_wit, aVec_wit, h_wit, x_wit, hfeas_wit, hmin_wit, huniq_wit, hx_wit, _, _, _, _⟩ :=
    htrunc_sol m
  have heq_wit := huniq_wit (a_m, aVec_m, h_m) hmin_m
  obtain ⟨rfl, rfl, rfl⟩ : a_m = a_wit ∧ aVec_m = aVec_wit ∧ h_m = h_wit :=
    ⟨congrArg Prod.fst heq_wit, congrArg (fun z ↦ z.2.1) heq_wit, congrArg (fun z ↦ z.2.2) heq_wit⟩
  have hall_feas := nup_truncMin_mem_allPositivitySet hρ0 ha_min hlam heps hK_fhr.isMercerKernel
    hKH hC_nn hρd0 hK_bd hT₀ hm hfeas_wit hmin_wit
  obtain ⟨hall_1, hall_2⟩ := mem_nupAllPositivitySet_iff.mp hall_feas
  have hh_fhr : h_m ∈ finiteRankSubspaceSet H := by
    rw [mem_finiteRankSubspaceSet_iff, hx_wit]
    exact hasFiniteHankelRank_reconstructH hK_fhr hKH D t_min m x_wit
  have hmin_J_F : IsMinOn (J_F_NUP D ρ n a_min lam eps) Set.univ (a_m, aVec_m, h_m) := by
    rw [isMinOn_iff]; intro w _
    by_cases hw : w ∈ nupAllPositivitySet ρ n a_min
    · have hw_f := mem_nupAllPositivitySet_iff.mp hw
      have hw_trunc : w ∈ nupTruncPositivitySet ρ n a_min m :=
        mem_nupTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hw_f.1 t, hw_f.2⟩
      have h := isMinOn_iff.mp hmin_wit w (Set.mem_univ _)
      rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hfeas_wit,
        indicatorWithTop_of_mem hw_trunc, add_zero, add_zero] at h
      rw [J_F_NUP_def, J_F_NUP_def, indicatorWithTop_of_mem hall_feas,
        indicatorWithTop_of_mem hh_fhr, indicatorWithTop_of_mem hw, add_zero, add_zero, add_zero]
      exact h.trans (le_add_of_nonneg_right (indicatorWithTop_nonneg _ _))
    · simp [J_F_NUP_def, hw]
  have hg_posSet : (fun t : ℕ ↦ nupDominantMode ρ n a_m aVec_m t + h_m t) ∈ nupPosSet ρ n := by
    have hf_mem := (mem_nupDomModeSet_iff_exists_params hn hρ0 hρ1).mpr
      ⟨a_m, aVec_m, ha_min.trans_le hall_2, rfl⟩
    have hh_l1 := memℓp_one_of_kernelDominated_mercer hK_fhr.isMercerKernel hKH hρ1 hdom h_m
    have hg_l1 : Memℓp (fun t : ℕ ↦ nupDominantMode ρ n a_m aVec_m t + h_m t) 1 :=
      (mem_nupDomModeSet_iff.mp hf_mem).1.add hh_l1
    have hg_nn : ∀ t : ℕ, 0 ≤ nupDominantMode ρ n a_m aVec_m t + h_m t :=
      fun t ↦ by linarith [hall_1 t]
    have hf_fhr := hasFiniteHankelRank_of_mem_nupDomModeSet hf_mem
    have hh_lim : Filter.Tendsto (fun t : ℕ ↦ h_m t / ρ ^ t) Filter.atTop (nhds 0) := by
      have hgeom : Filter.Tendsto (fun t : ℕ ↦ ‖h_m‖ * Real.sqrt C * (ρ_d / ρ) ^ t)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρd0.le hρ0.le)
          ((div_lt_one hρ0).mpr hρd_lt)).const_mul (‖h_m‖ * Real.sqrt C)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hgeom)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρ0 t), div_pow]
      calc |h_m t| / ρ ^ t ≤ (‖h_m‖ * (Real.sqrt C * ρ_d ^ t)) / ρ ^ t :=
            div_le_div_of_nonneg_right
              (abs_apply_le_norm_mul_sqrt_pow hK_fhr.isMercerKernel hKH hC_nn hρd0.le hK_bd h_m t)
              (pow_nonneg hρ0.le t)
        _ = ‖h_m‖ * Real.sqrt C * (ρ_d ^ t / ρ ^ t) := by ring
    exact mem_nupPosSet_iff.mpr
      ⟨mem_extPosFiniteRankSet_iff.mpr ⟨mem_extPosSet_iff_nonneg.mpr ⟨hg_l1, hg_nn⟩,
          hf_fhr.add (mem_finiteRankSubspaceSet_iff.mp hh_fhr)⟩,
        nupDominantMode ρ n a_m aVec_m, hf_mem, h_m, hh_l1, hh_lim, rfl⟩
  refine ⟨hmin_J_F, hg_posSet, nupPosSet_subset_intPosSet hn hρ0 hρ1 hg_posSet, ?_⟩
  intro m₂ hm₂ a₂ aVec₂ h₂ hmin₂
  obtain ⟨a₂_w, av₂_w, h₂_w, _, hfeas₂_w, hmin₂_w, huniq₂_w, _, _, _, _, _⟩ := htrunc_sol m₂
  have heq₂ := huniq₂_w (a₂, aVec₂, h₂) hmin₂
  have hall₂_feas := nup_truncMin_mem_allPositivitySet hρ0 ha_min hlam heps hK_fhr.isMercerKernel
    hKH hC_nn hρd0 hK_bd hT₀ hm₂ hfeas₂_w hmin₂_w
  obtain ⟨hall₂_1, hall₂_2⟩ := mem_nupAllPositivitySet_iff.mp hall₂_feas
  have hle_1to2 : nupRegObjective D ρ n lam eps a₂_w av₂_w h₂_w ≤
      nupRegObjective D ρ n lam eps a_m aVec_m h_m := by
    have hw1_m2 : (a_m, aVec_m, h_m) ∈ nupTruncPositivitySet ρ n a_min m₂ :=
      mem_nupTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hall_1 t, hall_2⟩
    have h := isMinOn_iff.mp hmin₂_w (a_m, aVec_m, h_m) (Set.mem_univ _)
    rwa [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hfeas₂_w,
      indicatorWithTop_of_mem hw1_m2, add_zero, add_zero, WithTop.coe_le_coe] at h
  have hmin_at_m : IsMinOn (J_trunc_NUP D ρ n a_min lam eps m) Set.univ (a₂_w, av₂_w, h₂_w) := by
    have hw2_m : (a₂_w, av₂_w, h₂_w) ∈ nupTruncPositivitySet ρ n a_min m :=
      mem_nupTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hall₂_1 t, hall₂_2⟩
    rw [isMinOn_iff]; intro w _
    refine le_trans ?_ (isMinOn_iff.mp hmin_wit w (Set.mem_univ _))
    rwa [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem hw2_m,
      indicatorWithTop_of_mem hfeas_wit, add_zero, add_zero, WithTop.coe_le_coe]
  rw [heq₂, huniq_wit (a₂_w, av₂_w, h₂_w) hmin_at_m]

/-- Joint intended-domain non-vacuity witness at multiplicity $n = 2 \ge 2$: for dominant pole
radius $\rho = 1/2$, tuned/correlated sequence kernel $K = \mathrm{tcKernel}(1/16)$ on its
canonical infinite-dimensional sequence RKHS `RKHS.SeqRKHS`, single sample time $t_0 = 1$ with unit
impulse input $u = \delta_0$ (so $L_{t_0}^u(f_{\rho, 1}) = 1 \cdot (1/2)^1 = 1/2 \ne 0$), all
hypotheses of `prp_rep_posi_id_NUP` hold jointly and synthesize a globally optimal internally
positive system in $\mathscr{P}_{1/2, 2} \subseteq \mathscr{P}$. -/
theorem nup_two_joint_nonvacuity :
    let K : ℕ → ℕ → ℝ := RKHS.tcKernel (1 / 16)
    let hMercer : RKHS.IsMercerKernel K :=
      RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hMercer.posSemidef
    let D : IdentificationData 1 :=
      { u := fun k ↦ if k = 0 then 1 else 0, t := fun _ ↦ 1, y := fun _ ↦ 1 }
    (2 : ℕ) ≥ 2 ∧ RKHS.IsFiniteHankelRankKernel K ∧ RKHS.IsStableKernel K ∧ RKHS.IsSeqRKHS K H ∧
      KernelDominated K (1 / 2) ∧ TopPolyModeExciting D (1 / 2) 2 ∧ VanishesBefore D.u 0 ∧
      ∃ (m_star : ℕ) (a_star : ℝ) (aVec_star : Fin (2 - 1) → ℝ) (h_star : H),
        (∀ m ≥ m_star,
          IsMinOn (J_trunc_NUP D (1 / 2) 2 (1 / 2) 1 1 m) Set.univ (a_star, aVec_star, h_star)) ∧
        IsMinOn (J_F_NUP D (1 / 2) 2 (1 / 2) 1 1) Set.univ (a_star, aVec_star, h_star) ∧
        (fun t : ℕ ↦ nupDominantMode (1 / 2) 2 a_star aVec_star t + h_star t) ∈
          nupPosSet (1 / 2) 2 ∧
        (fun t : ℕ ↦ nupDominantMode (1 / 2) 2 a_star aVec_star t + h_star t) ∈ intPosSet := by
  intro K hMercer H D
  have hK_fhr := RKHS.isFiniteHankelRankKernel_tcKernel (β := 1 / 16) (by norm_num) (by norm_num)
  have hK_stab := RKHS.isStableKernel_tcKernel (β := 1 / 16) (by norm_num) (by norm_num)
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hMercer.posSemidef
  have hdom : KernelDominated K (1 / 2) := by
    rw [kernelDominated_iff]
    refine ⟨1, by norm_num, 1 / 4, by norm_num, by norm_num, fun t ↦ ?_⟩
    change |RKHS.tcKernel (1 / 16) t t| ≤ 1 * (1 / 4 : ℝ) ^ (2 * t)
    rw [RKHS.tcKernel_self, one_mul, pow_mul, abs_of_nonneg (pow_nonneg (by norm_num) t)]; norm_num
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hexc : TopPolyModeExciting D (1 / 2) 2 := by
    rw [topPolyModeExciting_iff]; refine ⟨0, ?_⟩
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0)]
    change (∑ s ∈ Finset.range ((1 : ℤ) + 1 - 0).toNat,
        polyMode (1 / 2) 1 s * (if (1 : ℤ) - (s : ℤ) = 0 then (1 : ℝ) else 0)) ≠ 0
    norm_num [Finset.sum_range_succ, polyMode_apply]
  obtain ⟨htrunc, m_star, hstab⟩ := prp_rep_posi_id_NUP (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one hK_fhr hKH hdom hexc hu
  obtain ⟨a_s, av_s, h_s, _, _, hmin_s, _, _, _, _, _, _⟩ := htrunc m_star
  obtain ⟨hJF, hpos, hint, hstab_eq⟩ := hstab m_star le_rfl a_s av_s h_s hmin_s
  have htrunc_all : ∀ m ≥ m_star,
      IsMinOn (J_trunc_NUP D (1 / 2) 2 (1 / 2) 1 1 m) Set.univ (a_s, av_s, h_s) := fun m hm ↦ by
    obtain ⟨a_m, av_m, h_m, _, _, hmin_m, _, _, _, _, _, _⟩ := htrunc m
    rwa [hstab_eq m hm a_m av_m h_m hmin_m]
  exact ⟨le_rfl, hK_fhr, hK_stab, hKH, hdom, hexc, hu, m_star, a_s, av_s, h_s,
    htrunc_all, hJF, hpos, hint⟩

end Papers.arxiv_2111_00407
