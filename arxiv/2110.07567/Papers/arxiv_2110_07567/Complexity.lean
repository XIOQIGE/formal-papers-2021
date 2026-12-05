module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yuanshao Zhu, James J. Q. Yu,
   "Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and
   Analysis", arXiv:2110.07567, https://arxiv.org/abs/2110.07567. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_07567.Defs
public import Papers.arxiv_2110_07567.LBFGS
public import Papers.arxiv_2110_07567.StronglyConvex
public import Papers.arxiv_2110_07567.NonConvex
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis, Theorem 3, and Non-Degenerate Joint Witnesses (arXiv:2110.07567)

Formalizes **Assumption 7** and the block-diagonal Hessian-vector product decomposition
(`main.tex:526-537`), **Theorem 3** (`main.tex:540-547`) establishing per-iteration
communication complexity `O(d log τ + m²)` for `τ ≥ m² + m` (`m ≥ 1`), the asymptotic
comparison against FedAvg-type SGD `O(τ d)` (`main.tex:549`), the boundary sharpness of
Algorithm 1's `m > 0` requirement, and an unconditional non-degenerate intended-domain joint
witness (`d = 2`, `n = 3`, `b = 2`, `m = 2`, `τ = 6`, `λ = 1 < Λ = 2`, `N = 4 / 3 > 0`,
`H0 = diag(1, 2) ≠ I`) simultaneously satisfying all hypotheses of Lemmas 1–2 and Theorems 1–3.

## Main results

- `blockDiag_ggn_mulVec_eq_sum`, `diagonal_ggn_mulVec_eq_sum` (Assumption 7, `main.tex:526-537`)
- `theorem_3_communication_cost_explicit`, `theorem_3_communication_cost_isBigO`,
  `theorem_3_stage_composition_isBigO` (Theorem 3, `main.tex:540-547`)
- `fedAvg_communication_cost_le`, `fimLBFGS_isLittleO_fedAvg` (`main.tex:549`)
- `theorem_3_requires_m_pos` (boundary sharpness at `m = 0, τ = 1`)
- `joint_nonvacuity_witness` (concrete `d = 2, n = 3, b = 2, m = 2, τ = 6` witness)
-/

public section

namespace Papers.arxiv_2110_07567

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder NNReal Asymptotics

/-! ### 1. Assumption 7 & Block-Diagonal Hessian-Vector Product Identity (`main.tex:526-537`) -/

/-- Exact block-diagonal GGN / FIM Hessian-vector product decomposition (`main.tex:532-537`):
when the loss Hessian `H` over `τ` client blocks `Σ i : Fin τ, ι i` is block-diagonal
(vanishing across distinct blocks `i ≠ j`), the global Hessian-vector product `(Jᵀ H J) v`
decomposes as the sum of client-local Hessian-vector products `∑ i, (J_iᵀ H_i J_i) v`. -/
public theorem blockDiag_ggn_mulVec_eq_sum {τ d : ℕ} {ι : Fin τ → Type*}
    [∀ i, Fintype (ι i)]
    (J : Matrix (Σ i : Fin τ, ι i) (Fin d) ℝ)
    (H : Matrix (Σ i : Fin τ, ι i) (Σ i : Fin τ, ι i) ℝ)
    (hblock : ∀ (i j : Fin τ) (r : ι i) (s : ι j), i ≠ j → H ⟨i, r⟩ ⟨j, s⟩ = 0)
    (v : Fin d → ℝ) :
    (Jᵀ * H * J) *ᵥ v =
      ∑ i : Fin τ,
        ((Matrix.of fun (r : ι i) (c : Fin d) ↦ J ⟨i, r⟩ c)ᵀ *
          (Matrix.of fun (r s : ι i) ↦ H ⟨i, r⟩ ⟨i, s⟩) *
          (Matrix.of fun (r : ι i) (c : Fin d) ↦ J ⟨i, r⟩ c)) *ᵥ v := by
  ext c
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hblock i j r s hij]
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Assumption 7 corollary (`main.tex:526-537`)**: When the loss Hessian is diagonal
(`H = Matrix.diagonal diagVals`), the global Hessian-vector product decomposes exactly as
the sum of `τ` client-local diagonal Hessian-vector products. -/
public theorem diagonal_ggn_mulVec_eq_sum {τ d : ℕ} {ι : Fin τ → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (J : Matrix (Σ i : Fin τ, ι i) (Fin d) ℝ)
    (diagVals : (Σ i : Fin τ, ι i) → ℝ)
    (v : Fin d → ℝ) :
    (Jᵀ * Matrix.diagonal diagVals * J) *ᵥ v =
      ∑ i : Fin τ,
        ((Matrix.of fun (r : ι i) (c : Fin d) ↦ J ⟨i, r⟩ c)ᵀ *
          Matrix.diagonal (fun r : ι i ↦ diagVals ⟨i, r⟩) *
          (Matrix.of fun (r : ι i) (c : Fin d) ↦ J ⟨i, r⟩ c)) *ᵥ v := by
  have hblock : ∀ (i j : Fin τ) (r : ι i) (s : ι j), i ≠ j →
      Matrix.diagonal diagVals ⟨i, r⟩ ⟨j, s⟩ = 0 := by
    intro i j r s hij
    have hne : (⟨i, r⟩ : Σ k : Fin τ, ι k) ≠ ⟨j, s⟩ := fun h ↦ hij (congr_arg Sigma.fst h)
    exact Matrix.diagonal_apply_ne diagVals hne
  have h := blockDiag_ggn_mulVec_eq_sum J (Matrix.diagonal diagVals) hblock v
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : (⟨i, r⟩ : Σ k : Fin τ, ι k) ≠ ⟨i, s⟩ := by
      intro heq
      exact hrs (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    simp [Matrix.diagonal_apply_ne, hrs, hne]

/-! ### 2. Communication Cost Model & Theorem 3 (`main.tex:540-549`) -/

/-- Stage 1 communication cost: broadcasting `ω_t` (`d`) and tree-reducing local gradients
(`d log τ`) (`main.tex:546`). -/
public noncomputable def gradEvalCommCost (d τ : ℕ) : ℝ :=
  (d : ℝ) + (d : ℝ) * Real.log (τ : ℝ)

/-- Stage 2 communication cost (under Assumption 7): broadcasting `s_t` (`d`), tree-reducing
local Hessian-vector products `ℬ_k s_t` (`d log τ`), and broadcasting `y_t` (`d`)
(`main.tex:546`). -/
public noncomputable def hvpEvalCommCost (d τ : ℕ) : ℝ :=
  (d : ℝ) + (d : ℝ) * Real.log (τ : ℝ) + (d : ℝ)

/-- Stage 3 communication cost: uploading `m² + m` FIM dot-product entries and performing
line-search / curvature-pair update (`m + d`) (`main.tex:546`). -/
public noncomputable def lbfgsDotCommCost (d m : ℕ) : ℝ :=
  ((m : ℝ) ^ 2 + (m : ℝ)) + ((m : ℝ) + (d : ℝ))

/-- Total per-iteration communication cost of FIM-based L-BFGS (`main.tex:546`). -/
public noncomputable def fimLBFGSCommCost (d τ m : ℕ) : ℝ :=
  gradEvalCommCost d τ + hvpEvalCommCost d τ + lbfgsDotCommCost d m

/-- Total per-iteration communication cost of FedAvg-type SGD with `k` participating clients:
broadcasting `ω_t` (`d`) plus gathering `k` client gradients (`k d`) (`main.tex:549`). -/
public noncomputable def fedAvgCommCost (d k : ℕ) : ℝ :=
  (d : ℝ) + (k : ℝ) * (d : ℝ)

private lemma log_two_le_log_tau {τ m : ℕ} (hm : 1 ≤ m) (hτ : m ^ 2 + m ≤ τ) :
    Real.log 2 ≤ Real.log (τ : ℝ) := by
  have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by
    have hnat : 2 ≤ τ := by nlinarith
    exact_mod_cast hnat
  exact Real.log_le_log (by norm_num) hτ2

/-- **Theorem 3 (explicit uniform bound, `main.tex:540-547`)**: For all `d, τ, m : ℕ` with
`m ≥ 1` and `τ ≥ m² + m`, the per-iteration communication cost of FIM-based L-BFGS satisfies
`fimLBFGSCommCost d τ m ≤ C * (d log τ + m²)` with explicit universal constant
`C = 3 + 4 / log 2 > 0`. -/
public theorem theorem_3_communication_cost_explicit (d τ m : ℕ)
    (hm : 1 ≤ m) (hτ : m ^ 2 + m ≤ τ) :
    0 ≤ fimLBFGSCommCost d τ m ∧
      fimLBFGSCommCost d τ m ≤
        (3 + 4 / Real.log 2) * ((d : ℝ) * Real.log (τ : ℝ) + (m : ℝ) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogτ_ge : Real.log 2 ≤ Real.log (τ : ℝ) := log_two_le_log_tau hm hτ
  have hlogτ_nonneg : 0 ≤ Real.log (τ : ℝ) := le_trans (le_of_lt hlog2_pos) hlogτ_ge
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hd_le_log : (d : ℝ) ≤ (1 / Real.log 2) * ((d : ℝ) * Real.log (τ : ℝ)) := by
    have hmul : Real.log 2 * (d : ℝ) ≤ (d : ℝ) * Real.log (τ : ℝ) := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]
    linarith
  unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
  refine ⟨by positivity, ?_⟩
  have hsum :
      ((d : ℝ) + (d : ℝ) * Real.log (τ : ℝ)) +
        ((d : ℝ) + (d : ℝ) * Real.log (τ : ℝ) + (d : ℝ)) +
        (((m : ℝ) ^ 2 + (m : ℝ)) + ((m : ℝ) + (d : ℝ))) =
      4 * (d : ℝ) + 2 * ((d : ℝ) * Real.log (τ : ℝ)) + (m : ℝ) ^ 2 + 2 * (m : ℝ) := by ring
  rw [hsum]
  have h4d : 4 * (d : ℝ) ≤ (4 / Real.log 2) * ((d : ℝ) * Real.log (τ : ℝ)) := by
    calc 4 * (d : ℝ)
        ≤ 4 * ((1 / Real.log 2) * ((d : ℝ) * Real.log (τ : ℝ))) :=
          mul_le_mul_of_nonneg_left hd_le_log (by norm_num : (0 : ℝ) ≤ 4)
      _ = (4 / Real.log 2) * ((d : ℝ) * Real.log (τ : ℝ)) := by ring
  have h0_m : 0 ≤ (4 / Real.log 2) * (m : ℝ) ^ 2 := by positivity
  have h0_dl : 0 ≤ (d : ℝ) * Real.log (τ : ℝ) := mul_nonneg hd_nonneg hlogτ_nonneg
  nlinarith

/-- **Theorem 3 (`Asymptotics.IsBigO` formulation, `main.tex:540-547`)**: On all valid
parameter triples `p = (d, τ, m)` with `m ≥ 1` and `τ ≥ m² + m`, the per-iteration
communication cost is `O(d log τ + m²)`. -/
public theorem theorem_3_communication_cost_isBigO :
    (fun p : ValidCommParams ↦ fimLBFGSCommCost p.d p.τ p.m) =O[⊤]
      (fun p : ValidCommParams ↦ (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.m : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 4 / Real.log 2, ?_⟩
  rw [Filter.eventually_top]
  intro p
  have h := theorem_3_communication_cost_explicit p.d p.τ p.m p.hm p.hτ
  have hlogτ : 0 ≤ Real.log (p.τ : ℝ) :=
    le_trans (le_of_lt (Real.log_pos (by norm_num))) (log_two_le_log_tau p.hm p.hτ)
  have htarget_nonneg : 0 ≤ (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.m : ℝ) ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg htarget_nonneg]
  exact h.2

/-- **Theorem 3 general big-O stage composition (`main.tex:545-547`)**: For any filter `l` on
`ValidCommParams` and any three stage cost functions `c₁, c₂, c₃` matching the proof's three
stage complexities (`O(d + d log τ)`, `O(d + d log τ + d)`, and `O(m² + m + m + d)`), the
total per-iteration cost `c₁ + c₂ + c₃` is `O(d log τ + m²)`. -/
public theorem theorem_3_stage_composition_isBigO (l : Filter ValidCommParams)
    (c₁ c₂ c₃ : ValidCommParams → ℝ)
    (hc₁ : c₁ =O[l] fun p ↦ gradEvalCommCost p.d p.τ)
    (hc₂ : c₂ =O[l] fun p ↦ hvpEvalCommCost p.d p.τ)
    (hc₃ : c₃ =O[l] fun p ↦ lbfgsDotCommCost p.d p.m) :
    (fun p ↦ c₁ p + c₂ p + c₃ p) =O[l]
      (fun p ↦ (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.m : ℝ) ^ 2) := by
  have htot : (fun p : ValidCommParams ↦ fimLBFGSCommCost p.d p.τ p.m) =O[l]
      (fun p ↦ (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.m : ℝ) ^ 2) :=
    theorem_3_communication_cost_isBigO.mono le_top
  have hle₁ : (fun p : ValidCommParams ↦ gradEvalCommCost p.d p.τ) =O[l]
      (fun p ↦ fimLBFGSCommCost p.d p.τ p.m) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hlog : 0 ≤ Real.log (p.τ : ℝ) :=
      le_trans (le_of_lt (Real.log_pos (by norm_num))) (log_two_le_log_tau p.hm p.hτ)
    unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ (p.d : ℝ) + (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.d : ℝ)
      by positivity, show (0 : ℝ) ≤ ((p.m : ℝ) ^ 2 + (p.m : ℝ)) +
      ((p.m : ℝ) + (p.d : ℝ)) by positivity]
  have hle₂ : (fun p : ValidCommParams ↦ hvpEvalCommCost p.d p.τ) =O[l]
      (fun p ↦ fimLBFGSCommCost p.d p.τ p.m) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hlog : 0 ≤ Real.log (p.τ : ℝ) :=
      le_trans (le_of_lt (Real.log_pos (by norm_num))) (log_two_le_log_tau p.hm p.hτ)
    unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ (p.d : ℝ) + (p.d : ℝ) * Real.log (p.τ : ℝ) by positivity,
      show (0 : ℝ) ≤ ((p.m : ℝ) ^ 2 + (p.m : ℝ)) + ((p.m : ℝ) + (p.d : ℝ))
      by positivity]
  have hle₃ : (fun p : ValidCommParams ↦ lbfgsDotCommCost p.d p.m) =O[l]
      (fun p ↦ fimLBFGSCommCost p.d p.τ p.m) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hlog : 0 ≤ Real.log (p.τ : ℝ) :=
      le_trans (le_of_lt (Real.log_pos (by norm_num))) (log_two_le_log_tau p.hm p.hτ)
    unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ (p.d : ℝ) + (p.d : ℝ) * Real.log (p.τ : ℝ) by positivity,
      show (0 : ℝ) ≤ (p.d : ℝ) + (p.d : ℝ) * Real.log (p.τ : ℝ) + (p.d : ℝ)
      by positivity]
  exact ((hc₁.trans hle₁).add (hc₂.trans hle₂)).add (hc₃.trans hle₃) |>.trans htot

/-- **FedAvg-type SGD communication bound (`main.tex:549`)**: For `k ≥ 1` clients,
`fedAvgCommCost d k ≤ 2 (k d)`. -/
public theorem fedAvg_communication_cost_le (d k : ℕ) (hk : 1 ≤ k) :
    fedAvgCommCost d k ≤ 2 * ((k : ℝ) * (d : ℝ)) := by
  unfold fedAvgCommCost
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Asymptotic comparison with FedAvg-type SGD (`main.tex:549`)**: For fixed dimension
`d ≥ 1` and memory size `m ≥ 1`, as the number of clients `τ → ∞`,
`fimLBFGSCommCost d τ m = o(fedAvgCommCost d τ)`. -/
public theorem fimLBFGS_isLittleO_fedAvg {d m : ℕ} (hd : 1 ≤ d) :
    (fun τ : ℕ ↦ fimLBFGSCommCost d τ m) =o[Filter.atTop] (fun τ : ℕ ↦ fedAvgCommCost d τ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (fun τ : ℕ ↦ Real.log (τ : ℝ)) =o[Filter.atTop] (fun τ : ℕ ↦ (τ : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hconst : ∀ c : ℝ, (fun _ : ℕ ↦ c) =o[Filter.atTop] (fun τ : ℕ ↦ (τ : ℝ)) := fun c ↦
    (Asymptotics.isLittleO_const_id_atTop c).comp_tendsto tendsto_natCast_atTop_atTop
  have hnum : (fun τ : ℕ ↦ fimLBFGSCommCost d τ m) =o[Filter.atTop] (fun τ : ℕ ↦ (τ : ℝ)) := by
    have heq : (fun τ : ℕ ↦ fimLBFGSCommCost d τ m) =
        fun τ : ℕ ↦ (2 * (d : ℝ)) * Real.log (τ : ℝ) +
          (4 * (d : ℝ) + (m : ℝ) ^ 2 + 2 * (m : ℝ)) := by
      funext τ
      unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
      ring
    rw [heq]
    exact (hlog.const_mul_left (2 * (d : ℝ))).add (hconst _)
  have hden : (fun τ : ℕ ↦ (τ : ℝ)) =O[Filter.atTop] (fun τ : ℕ ↦ fedAvgCommCost d τ) := by
    refine Asymptotics.IsBigO.of_bound ((d : ℝ))⁻¹ (Filter.Eventually.of_forall fun τ ↦ ?_)
    unfold fedAvgCommCost
    have hτ_nonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
    rw [Real.norm_of_nonneg hτ_nonneg, Real.norm_of_nonneg (by positivity)]
    have h1 : (d : ℝ) * (τ : ℝ) ≤ (d : ℝ) + (τ : ℝ) * (d : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hd_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd_pos), one_mul] at h2
  exact hnum.trans_isBigO hden

/-- **Boundary sharpness for Algorithm 1's `m > 0` condition (`main.tex:321, 541`)**: If
`m = 0` and `τ = 1`, then `τ ≥ m² + m` holds, yet `d log 1 + 0² = 0` while
`fimLBFGSCommCost d 1 0 = 4 d > 0` for `d ≥ 1`. -/
public theorem theorem_3_requires_m_pos {d : ℕ} (hd : 1 ≤ d) :
    (0 : ℕ) ^ 2 + 0 ≤ 1 ∧
      (d : ℝ) * Real.log (1 : ℕ) + ((0 : ℕ) : ℝ) ^ 2 = 0 ∧
      0 < fimLBFGSCommCost d 1 0 := by
  unfold fimLBFGSCommCost gradEvalCommCost hvpEvalCommCost lbfgsDotCommCost
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by norm_num, by simp, ?_⟩
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  linarith

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Concrete 2D component objectives (`n = 3`, `d = 2`) with distinct optima and strictly
positive gradient heterogeneity `N = 4 / 3 > 0`:
`f₀(x, y) = (1/2) (x - 1)² + y²`, `f₁(x, y) = (1/2) (x + 1)² + y²`, `f₂(x, y) = (1/2) x² + y²`. -/
private noncomputable def witnessComp : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩, w => (1 / 2 : ℝ) * (w 0 - 1) ^ 2 + (w 1) ^ 2
  | ⟨1, _⟩, w => (1 / 2 : ℝ) * (w 0 + 1) ^ 2 + (w 1) ^ 2
  | ⟨2, _⟩, w => (1 / 2 : ℝ) * (w 0) ^ 2 + (w 1) ^ 2

private noncomputable def witnessShift : Fin 3 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private lemma witnessComp_eq (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    witnessComp i w = (1 / 2 : ℝ) * (w 0 + witnessShift i) ^ 2 + (w 1) ^ 2 := by
  fin_cases i <;> simp [witnessComp, witnessShift, sub_eq_add_neg]

private lemma witnessComp_hasGradientAt (i : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessComp i)
      (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then w 0 + witnessShift i else 2 * w 1)) w := by
  have hfun : witnessComp i = fun u : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (u 0 + witnessShift i) ^ 2 + (u 1) ^ 2 := by
    funext u; exact witnessComp_eq i u
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 + witnessShift i)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add_const (witnessShift i)
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq0 := (h0.pow 2).const_mul (1 / 2 : ℝ)
  have hsq1 := h1.pow 2
  have hsum := hsq0.add hsq1
  have hclm :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then w 0 + witnessShift i else 2 * w 1)) =
        (1 / 2 : ℝ) • (((2 : ℕ) • (w 0 + witnessShift i) ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          ((2 : ℕ) • (w 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    ring
  rw [hclm]
  exact hsum

private lemma witnessComp_isSmooth (i : Fin 3) : IsSmooth 2 (witnessComp i) := by
  rw [isSmooth_iff]
  refine ⟨fun w ↦ (witnessComp_hasGradientAt i w).differentiableAt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [(witnessComp_hasGradientAt i x).gradient, (witnessComp_hasGradientAt i y).gradient,
    dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self]
  have h0 : ((x 0 + witnessShift i) - (y 0 + witnessShift i)) ^ 2 = (x 0 - y 0) ^ 2 := by ring
  have h1 : (2 * x 1 - 2 * y 1) ^ 2 = 4 * (x 1 - y 1) ^ 2 := by ring
  rw [h0, h1]
  have hle : (x 0 - y 0) ^ 2 + 4 * (x 1 - y 1) ^ 2 ≤
      4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    nlinarith [sq_nonneg (x 0 - y 0)]
  calc √((x 0 - y 0) ^ 2 + 4 * (x 1 - y 1) ^ 2)
      ≤ √(4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := Real.sqrt_le_sqrt hle
    _ = √4 * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
        Real.sqrt_mul (by norm_num) _
    _ = 2 * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma witnessComp_convexOn (i : Fin 3) : ConvexOn ℝ Set.univ (witnessComp i) := by
  refine convexOn_of_forall_add_inner_le convex_univ
    (g := fun w ↦ gradient (witnessComp i) w) fun x _ y _ ↦ ?_
  rw [witnessComp_eq i x, witnessComp_eq i y, (witnessComp_hasGradientAt i x).gradient,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

private lemma witnessFull_apply (w : EuclideanSpace ℝ (Fin 2)) :
    fullObjective witnessComp w = (1 / 2 : ℝ) * (w 0) ^ 2 + (w 1) ^ 2 + 1 / 3 := by
  rw [fullObjective_apply, Fin.sum_univ_three]
  simp only [witnessComp]
  ring

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness** (`docs/CHECKLIST.md`):
Simultaneously inhabits all hypotheses of **Lemma 1**, **Repaired Lemma 2**, **Theorem 1**
(with non-isotropic curvature `λ = 1 < Λ = 2`, batch size `b = 2 < n = 3` giving
`β(2) = 1 / 4 > 0`, strictly positive gradient heterogeneity `N = 4 / 3 > 0`, non-identity
symmetric PD matrix `H0 = diag(1, 2)`), **Theorem 2** (with `γ = 1, η = 1`), and **Theorem 3**
(with `d = 2, m = 2, τ = 6 ≥ 2² + 2`). -/
public theorem joint_nonvacuity_witness :
    ∃ (f_i : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (wStar : EuclideanSpace ℝ (Fin 2))
      (H0 B0 : Matrix (Fin 2) (Fin 2) ℝ)
      (s0 : EuclideanSpace ℝ (Fin 2)),
      (∀ i, ConvexOn ℝ Set.univ (f_i i)) ∧
      (∀ i, IsSmooth 2 (f_i i)) ∧
      StrongConvexOn Set.univ 1 (fullObjective f_i) ∧
      (∀ w, fullObjective f_i wStar ≤ fullObjective f_i w) ∧
      0 < optGradNoise f_i wStar ∧
      SpectralBounds 1 2 H0 ∧
      H0 * B0 = 1 ∧
      H0 ≠ 1 ∧
      CurvaturePairCondition 1 2 s0 (Matrix.toEuclideanLin H0 s0) ∧
      (∀ w, pmfExpect (uniformBatchPMF (n := 3) (b := 2) (by omega))
          (fun S ↦ ‖batchGrad f_i S w‖ ^ 2) ≤
          (1 : ℝ) ^ 2 + 1 * ‖gradient (fullObjective f_i) w‖ ^ 2) ∧
      (∀ w, pmfExpectVec (uniformBatchPMF (n := 3) (b := 2) (by omega))
          (fun S ↦ batchGrad f_i S w) = gradient (fullObjective f_i) w) ∧
      (1 ≤ (2 : ℕ) ∧ (2 : ℕ) ^ 2 + 2 ≤ 6) := by
  let H0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
  let s0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hH0_herm : H0.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H0]
  have hH0_spec : SpectralBounds 1 2 H0 := by
    have h1_herm : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    have h2_herm : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    rw [spectralBounds_iff, Matrix.le_iff, Matrix.le_iff]
    refine ⟨hH0_herm, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH0_herm.sub h1_herm) fun v ↦ ?_
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        H0, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 1)]
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (h2_herm.sub hH0_herm) fun v ↦ ?_
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        H0, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0)]
  have hH0B0 : H0 * B0 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH0_ne : H0 ≠ 1 := by
    intro h
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [H0] at h11
  have hs0_ne : s0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [s0] at h0
  have hstrong : StrongConvexOn Set.univ 1 (fullObjective witnessComp) := by
    rw [strongConvexOn_iff_convex]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        fullObjective witnessComp x - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 + 1 / 3 := by
      funext x
      rw [witnessFull_apply x, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    refine convexOn_of_forall_add_inner_le convex_univ
      (g := fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 0 else x 1)) fun x _ y _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
    nlinarith [sq_nonneg (y 1 - x 1)]
  have hdiff : ∀ i, Differentiable ℝ (witnessComp i) :=
    fun i ↦ (isSmooth_iff.mp (witnessComp_isSmooth i)).1
  refine ⟨witnessComp, 0, H0, B0, s0, witnessComp_convexOn, witnessComp_isSmooth, hstrong,
    ?_, ?_, hH0_spec, hH0B0, hH0_ne,
    (curvaturePairCondition_of_spectralBounds (by norm_num) hH0_spec hs0_ne).1, ?_, ?_,
    by norm_num⟩
  · intro w
    rw [witnessFull_apply 0, witnessFull_apply w]
    simp only [PiLp.zero_apply]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · rw [optGradNoise_eq, Fin.sum_univ_three]
    have hg0 : ‖gradient (witnessComp 0) 0‖ ^ 2 = 1 := by
      rw [(witnessComp_hasGradientAt 0 0).gradient, EuclideanSpace.norm_sq_eq]
      simp [witnessShift]
    have hg1 : ‖gradient (witnessComp 1) 0‖ ^ 2 = 1 := by
      rw [(witnessComp_hasGradientAt 1 0).gradient, EuclideanSpace.norm_sq_eq]
      simp [witnessShift]
    have hg2 : ‖gradient (witnessComp 2) 0‖ ^ 2 = 0 := by
      rw [(witnessComp_hasGradientAt 2 0).gradient, EuclideanSpace.norm_sq_eq]
      simp [witnessShift]
    rw [hg0, hg1, hg2]
    norm_num
  · intro w
    have hbv := pmfExpect_norm_sq_linear_eq (uniformBatchPMF (n := 3) (b := 2) (by omega))
      LinearMap.id (fun S ↦ batchGrad witnessComp S w)
    have hunb := batchExpect_batchGrad_eq (n := 3) (b := 2) (by omega) (by omega)
      witnessComp hdiff w
    simp only [LinearMap.id_apply, hunb] at hbv
    rw [hbv]
    have hvar_id :
        pmfExpect (uniformBatchPMF (n := 3) (b := 2) (by omega))
          (fun S ↦ ‖batchGrad witnessComp S w - gradient (fullObjective witnessComp) w‖ ^ 2) =
        samplingFactor 3 2 *
          (((3 : ℝ))⁻¹ * ∑ i : Fin 3,
            ‖gradient (witnessComp i) w - gradient (fullObjective witnessComp) w‖ ^ 2) := by
      have hgrad_eq := gradient_fullObjective witnessComp hdiff w
      have h := batchExpect_norm_sq_sub_eq (n := 3) (b := 2) (by omega) (by omega) (by omega)
        (fun i ↦ gradient (witnessComp i) w)
      simp_rw [batchGrad_apply, hgrad_eq]
      exact h
    rw [hvar_id, samplingFactor_eq, Fin.sum_univ_three]
    have hgrad_full : gradient (fullObjective witnessComp) w =
        WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then w 0 else 2 * w 1) := by
      rw [gradient_fullObjective witnessComp hdiff w, Fin.sum_univ_three]
      ext j
      rw [(witnessComp_hasGradientAt 0 w).gradient, (witnessComp_hasGradientAt 1 w).gradient,
        (witnessComp_hasGradientAt 2 w).gradient]
      fin_cases j <;> simp [witnessShift] <;> ring
    have hd0 : ‖gradient (witnessComp 0) w - gradient (fullObjective witnessComp) w‖ ^ 2 = 1 := by
      rw [(witnessComp_hasGradientAt 0 w).gradient, hgrad_full, EuclideanSpace.norm_sq_eq]
      simp [witnessShift, Fin.sum_univ_two]
    have hd1 : ‖gradient (witnessComp 1) w - gradient (fullObjective witnessComp) w‖ ^ 2 = 1 := by
      rw [(witnessComp_hasGradientAt 1 w).gradient, hgrad_full, EuclideanSpace.norm_sq_eq]
      simp [witnessShift, Fin.sum_univ_two]
    have hd2 : ‖gradient (witnessComp 2) w - gradient (fullObjective witnessComp) w‖ ^ 2 = 0 := by
      rw [(witnessComp_hasGradientAt 2 w).gradient, hgrad_full, EuclideanSpace.norm_sq_eq]
      simp [witnessShift]
    rw [hd0, hd1, hd2]
    norm_num
    linarith
  · intro w
    exact batchExpect_batchGrad_eq (n := 3) (b := 2) (by omega) (by omega) witnessComp hdiff w

end Papers.arxiv_2110_07567
