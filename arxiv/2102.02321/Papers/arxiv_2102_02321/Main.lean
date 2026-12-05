module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_02321.Concentration
public import Papers.arxiv_2102_02321.Optimality

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Papers.arxiv_2102_02321.Deterministic

/-!
# Main Hamiltonicity Theorem for Graphs Perturbed by Random Geometric Graphs

This module combines the finite-sample concentration bounds for sparse and `{u, v}`-unlinked
hypergrid cells from `Concentration.lean` with the deterministic Hamiltonian cycle construction
from `Deterministic.lean` to establish the main Hamiltonicity theorem for `H ⊔ G^d(n, r)` when `H`
has linear minimum degree `α * n` (`α > 0`) and `r ≥ (C / n) ^ (1 / d)`. It also records the
deterministic Dirac regime (`α ≥ 1 / 2`) and an explicit intended-domain witness on a sequence of
non-Hamiltonian unbalanced complete bipartite graphs.

## Main declarations

- `Papers.arxiv_2102_02321.thm_main_uniform`: uniform finite-sample threshold
  form providing explicit `C > 0`, `N₀ : ℕ`, and `ε n → 0` (independent of `H` and `r`) such that
  every good embedding on `n ≥ N₀` vertices deterministically yields a Hamiltonian cycle and every
  graph `H` on `Fin n` with minimum degree at least `α * n` has `H ⊔ rggGraph d n r X` Hamiltonian
  with probability at least `1 - ε n`.
- `Papers.arxiv_2102_02321.thm_main`: asymptotic almost-sure Hamiltonicity of
  `H n ⊔ rggGraph d n (r n) X` for every `d ≥ 1` and `α > 0`, stated with neighborhood `Set.ncard`.
- `Papers.arxiv_2102_02321.thm_main_degree`: `SimpleGraph.degree` formulation of
  `thm_main` for graph families equipped with `[∀ n v, Fintype ((H n).neighborSet v)]`.
- `Papers.arxiv_2102_02321.hamiltonian_of_dirac_perturbation`: deterministic
  Hamiltonicity of `H` and `H ⊔ rggGraph d n r X` in the Dirac regime `3 ≤ n` and `1 / 2 ≤ α`.
- `Papers.arxiv_2102_02321.thm_main_intended_domain_witness`: non-vacuity witness
  for `d = 2`, `α = 1 / 4`, and `unbalancedCompleteBipartite n ⌈(1 / 4) * n⌉₊` showing that the
  base graphs eventually satisfy the minimum-degree bound, are eventually non-Hamiltonian, and
  become asymptotically almost surely Hamiltonian after random geometric perturbation.

## Source correspondence

- `main.tex` (arXiv:2102.02321):
  - ``: `thm_main_uniform`, `thm_main`, `thm_main_degree`,
    `thm_main_intended_domain_witness`.
  - Introduction (Dirac regime $\alpha \ge 1 / 2$) and ``:
    `hamiltonian_of_dirac_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02321

open MeasureTheory
open scoped Topology

/-! ### 1. Parameter Calibration and Deterministic Good-Embedding Budget -/

section ParameterCalibration

private lemma exp_poly_threshold {R : ℕ} (hR : 1 ≤ R) {K : ℝ}
    (hK : 2 * (2 ^ R * (R.factorial : ℝ)) ≤ K) :
    2 * K ^ (R - 1) * Real.exp (-K) ≤ Real.exp (-K / 2) := by
  have h2R_pos : (0 : ℝ) < 2 ^ R * (R.factorial : ℝ) := by positivity
  have hK_nn : 0 ≤ K := le_trans (by positivity) hK
  have hKR : K ^ R = K * K ^ (R - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ']
  have hstep : 2 * K ^ (R - 1) ≤ Real.exp (K / 2) := calc
    2 * K ^ (R - 1) ≤ (K / (2 ^ R * (R.factorial : ℝ))) * K ^ (R - 1) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ h2R_pos).mpr hK) (pow_nonneg hK_nn _)
    _ = (K / 2) ^ R / (R.factorial : ℝ) := by rw [div_pow, hKR]; ring
    _ ≤ Real.exp (K / 2) := Real.pow_div_factorial_le_exp (K / 2) (by positivity) R
  exact (mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma grid_params_of_large_n {d n : ℕ} (hd : 1 ≤ d) {C K₀ M₀ : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 1 ≤ M₀) (hC : C = (3 * Real.sqrt d) ^ d * K₀)
    (hn : C * M₀ ^ d ≤ (n : ℝ)) :
    let r : ℝ := (C / (n : ℝ)) ^ (1 / (d : ℝ))
    let m : ℕ := Nat.ceil (2 * Real.sqrt d / r)
    1 ≤ n ∧ 2 ≤ m ∧ 2 * M₀ ≤ (m : ℝ) ∧ 2 * Real.sqrt d / (m : ℝ) ≤ r ∧
      K₀ ≤ (n : ℝ) / ((m : ℝ) ^ d) ∧ (n : ℝ) / ((m : ℝ) ^ d) ≤ (3 / 2 : ℝ) ^ d * K₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hC_pos : 0 < C := by rw [hC]; positivity
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos hM₀
  have hn_geC : C ≤ (n : ℝ) := (le_mul_of_one_le_right hC_pos.le (one_le_pow₀ hM₀)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hC_pos hn_geC
  have hn_nat : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos
  have hr_pos : 0 < (C / (n : ℝ)) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hC_pos hn_pos) _
  have hinv_r : 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) =
      2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by
    have hprod : (C / (n : ℝ)) ^ (1 / (d : ℝ)) * ((n : ℝ) / C) ^ (1 / (d : ℝ)) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hC_pos.le hn_pos.le) (div_nonneg hn_pos.le hC_pos.le),
        show (C / (n : ℝ)) * ((n : ℝ) / C) = 1 by field_simp [hC_pos.ne', hn_pos.ne'],
        Real.one_rpow]
    rw [div_eq_mul_inv]; congr 1; exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hM₀_le_rpow : M₀ ≤ ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by
    have hdiv : M₀ ^ d ≤ (n : ℝ) / C := (le_div_iff₀ hC_pos).mpr (by linarith)
    have hle := Real.rpow_le_rpow (pow_nonneg hM₀_pos.le d) hdiv (by positivity : 0 ≤ 1 / (d : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hM₀_pos.le, mul_one_div_cancel hd_pos.ne',
      Real.rpow_one] at hle
  have hrpow_ge1 : 1 ≤ ((n : ℝ) / C) ^ (1 / (d : ℝ)) := hM₀.trans hM₀_le_rpow
  have hx_ge : 2 * M₀ ≤ 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) := by
    rw [hinv_r]; nlinarith
  let m : ℕ := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
  have hm_ge_x : 2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge_2M₀ : 2 * M₀ ≤ (m : ℝ) := hx_ge.trans hm_ge_x
  have hm_ge2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_r : 2 * Real.sqrt d / (m : ℝ) ≤ (C / (n : ℝ)) ^ (1 / (d : ℝ)) :=
    (div_le_iff₀ hm_pos).mpr ((by field_simp [hr_pos.ne'] : 2 * Real.sqrt d =
      (C / (n : ℝ)) ^ (1 / (d : ℝ)) * (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hm_ge_x hr_pos.le))
  have hpow_d : (((n : ℝ) / C) ^ (1 / (d : ℝ))) ^ d = (n : ℝ) / C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp [hd_pos.ne']
  have hm_lt : (m : ℝ) ≤ 3 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by
    have hceil : (m : ℝ) < 2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) + 1 := by
      dsimp only [m]; rw [← hinv_r]; exact Nat.ceil_lt_add_one (by linarith)
    have : 1 ≤ Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ)) := by nlinarith
    linarith
  have h3sq_pos : (0 : ℝ) < (3 * Real.sqrt d) ^ d := by positivity
  have hm_pow_le : (m : ℝ) ^ d ≤ (n : ℝ) / K₀ := (pow_le_pow_left₀ hm_pos.le hm_lt d).trans_eq
    (by rw [mul_pow (3 * Real.sqrt d), hpow_d, hC]; field_simp [hK₀.ne', h3sq_pos.ne'])
  have hK_lo : K₀ ≤ (n : ℝ) / ((m : ℝ) ^ d) := (le_div_iff₀ (pow_pos hm_pos d)).mpr
    ((mul_le_mul_of_nonneg_left hm_pow_le hK₀.le).trans_eq (by field_simp [hK₀.ne']))
  have hm_pow_ge : (2 * Real.sqrt d) ^ d * ((n : ℝ) / C) ≤ (m : ℝ) ^ d := by
    rw [hinv_r] at hm_ge_x
    exact (by rw [mul_pow (2 * Real.sqrt d), hpow_d] : (2 * Real.sqrt d) ^ d * ((n : ℝ) / C) =
      (2 * Real.sqrt d * ((n : ℝ) / C) ^ (1 / (d : ℝ))) ^ d).trans_le
      (pow_le_pow_left₀ (by positivity) hm_ge_x d)
  have hK_hi : (n : ℝ) / ((m : ℝ) ^ d) ≤ (3 / 2 : ℝ) ^ d * K₀ := by
    have hmul : (3 / 2 : ℝ) ^ d * (2 * Real.sqrt d) ^ d = (3 * Real.sqrt d) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [div_le_iff₀ (pow_pos hm_pos d)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm_pow_ge (by positivity))
    rw [hC, show ((3 / 2 : ℝ) ^ d * K₀) * ((2 * Real.sqrt d) ^ d * ((n : ℝ) /
        ((3 * Real.sqrt d) ^ d * K₀))) = ((3 / 2 : ℝ) ^ d * (2 * Real.sqrt d) ^ d) * K₀ *
        ((n : ℝ) / ((3 * Real.sqrt d) ^ d * K₀)) by ring, hmul]
    field_simp [hK₀.ne', h3sq_pos.ne']
  exact ⟨hn_nat, hm_ge2, hm_ge_2M₀, hm_le_r, hK_lo, hK_hi⟩

private lemma isHamiltonian_of_goodEmbedding_params {d m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn : 1 ≤ n) {α r K₀ K₁ K : ℝ} (hα : 0 < α) (hr : 2 * Real.sqrt d / (m : ℝ) ≤ r)
    (hK₀ : 0 < K₀) (hK₁ : K₁ = (3 / 2 : ℝ) ^ d * K₀) (hK : K = (n : ℝ) / ((m : ℝ) ^ d))
    (hK_lo : K₀ ≤ K) (hK_hi : K ≤ K₁)
    (hK₀_A : 8 * (6 * (3 / 2 : ℝ) ^ d * (2 + 3 * (2 ^ d : ℝ))) < K₀)
    (hK₀_B : 32 * (24 * (3 / 2 : ℝ) ^ d) / α ^ 2 < K₀)
    (hm_big : 36 * (3 / 2 : ℝ) ^ d < (m : ℝ))
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hgood : IsGoodEmbedding H d m α X) :
    (H ⊔ rggGraph d n r X).IsHamiltonian := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀ hK_lo
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le hK_pos hK_hi
  obtain ⟨hX_cube, hsp, hunl⟩ := (isGoodEmbedding_iff H d m α X).mp hgood
  let U : ℝ := 4 * Real.exp (-α * K / 4) * (n : ℝ)
  have hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U := fun u v ↦ by
    rw [unlinkedCellCount_eq_ncard]; dsimp only [U]; rw [hK]; exact hunl u v
  refine isHamiltonian_of_sparse_and_unlinked_bounds hd hm hn hr H X hX_cube hunlinked ?_
  have hterm1 : (2 + 3 * (2 ^ d : ℝ)) * sparseCellCount d m n X < (n : ℝ) / (6 * K₁) := by
    have hexp_lo : K₀ ^ 2 / 8 ≤ Real.exp (K₀ / 2) := by
      have h := Real.pow_div_factorial_le_exp (K₀ / 2) (by positivity) 2
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac] at h; linarith [show (K₀ / 2) ^ 2 / 2 = K₀ ^ 2 / 8 by ring]
    have hA_lt : 6 * K₁ * (2 + 3 * (2 ^ d : ℝ)) < Real.exp (K₀ / 2) := by
      have hmul : 6 * K₁ * (2 + 3 * (2 ^ d : ℝ)) < K₀ ^ 2 / 8 := by rw [hK₁]; nlinarith
      linarith
    have hcoef : (2 + 3 * (2 ^ d : ℝ)) * Real.exp (-K₀ / 2) < 1 / (6 * K₁) := by
      rw [show -K₀ / 2 = -(K₀ / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hsp' : sparseCellCount d m n X ≤ Real.exp (-K₀ / 2) * (n : ℝ) :=
      (hK ▸ hsp).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hn_pos.le)
    calc (2 + 3 * (2 ^ d : ℝ)) * sparseCellCount d m n X
        ≤ (2 + 3 * (2 ^ d : ℝ)) * (Real.exp (-K₀ / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsp' (by positivity)
      _ = ((2 + 3 * (2 ^ d : ℝ)) * Real.exp (-K₀ / 2)) * (n : ℝ) := by ring
      _ < (1 / (6 * K₁)) * (n : ℝ) := mul_lt_mul_of_pos_right hcoef hn_pos
      _ = (n : ℝ) / (6 * K₁) := by ring
  have hmd_eq : (m : ℝ) ^ d = (n : ℝ) / K := by
    rw [hK]; field_simp [(pow_pos hm_pos d).ne', hn_pos.ne']
  have hterm2 : 6 * (m : ℝ) ^ (d - 1) < (n : ℝ) / (6 * K₁) := by
    have hm_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hpred : 6 * (m : ℝ) ^ (d - 1) = 6 * (n : ℝ) / (K * (m : ℝ)) := by
      have hsub : (m : ℝ) ^ (d - 1) = (n : ℝ) / (K * (m : ℝ)) := by
        rw [eq_div_iff (mul_pos hK_pos hm_pos).ne']
        have hkn : (m : ℝ) ^ d * K = (n : ℝ) := by rw [hmd_eq]; field_simp [hK_pos.ne']
        nlinarith [hm_split]
      rw [hsub]; ring
    rw [hpred, div_lt_div_iff₀ (mul_pos hK_pos hm_pos) (by positivity)]
    have h36 : 36 * K₁ < K * (m : ℝ) := by rw [hK₁]; nlinarith
    nlinarith
  have hterm3 : U < (n : ℝ) / (6 * K₁) := by
    have hexp_lo : α ^ 2 * K₀ ^ 2 / 32 ≤ Real.exp (α * K₀ / 4) := by
      have h := Real.pow_div_factorial_le_exp (α * K₀ / 4) (by positivity) 2
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac] at h; linarith [show (α * K₀ / 4) ^ 2 / 2 = α ^ 2 * K₀ ^ 2 / 32 by ring]
    have hB_lt : 24 * K₁ < Real.exp (α * K₀ / 4) := by
      have hαsq : 0 < α ^ 2 := sq_pos_of_pos hα
      have hB_mul : 32 * (24 * (3 / 2 : ℝ) ^ d) < α ^ 2 * K₀ := (div_lt_iff₀' hαsq).mp hK₀_B
      have hmul : 24 * K₁ < α ^ 2 * K₀ ^ 2 / 32 := by rw [hK₁]; nlinarith
      linarith
    have hcoef : 4 * Real.exp (-α * K₀ / 4) < 1 / (6 * K₁) := by
      rw [show -α * K₀ / 4 = -(α * K₀ / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hexp_mono : Real.exp (-α * K / 4) ≤ Real.exp (-α * K₀ / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc U = 4 * Real.exp (-α * K / 4) * (n : ℝ) := rfl
      _ ≤ (4 * Real.exp (-α * K₀ / 4)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono (by norm_num)) hn_pos.le
      _ < (1 / (6 * K₁)) * (n : ℝ) := mul_lt_mul_of_pos_right hcoef hn_pos
      _ = (n : ℝ) / (6 * K₁) := by ring
  have hhalf : (n : ℝ) / (2 * K₁) ≤ ((m : ℝ) ^ d) / 2 := by
    rw [hmd_eq, div_div]
    exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
  have hsum : (n : ℝ) / (6 * K₁) + (n : ℝ) / (6 * K₁) + (n : ℝ) / (6 * K₁) =
      (n : ℝ) / (2 * K₁) := by ring
  linarith

private lemma tendsto_exp_neg_const_mul_nat {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) Filter.atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((show (fun n : ℕ ↦ -c * (n : ℝ)) = Neg.neg ∘
    (fun n : ℕ ↦ c * (n : ℝ)) by funext n; simp) ▸ Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))

private lemma tendsto_nat_sq_mul_exp_neg_const_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))) Filter.atTop (𝓝 0) := by
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ (c ^ 2)⁻¹ * ((c * (n : ℝ)) ^ 2 * Real.exp (-(c * (n : ℝ)))))
      Filter.atTop (𝓝 ((c ^ 2)⁻¹ * 0)) := tendsto_const_nhds.mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  rw [mul_zero] at hmul; refine hmul.congr fun n ↦ ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hc 2).ne', one_mul]; ring_nf

end ParameterCalibration

/-! ### 2. Main Hamiltonicity Theorems -/

section MainTheorems

/-- **Uniform finite-sample threshold form of Hamiltonicity for randomly perturbed graphs**:
for every integer `d ≥ 1` and real `α > 0`, there exist `C > 0`, a threshold `N₀ : ℕ`, and an error
sequence `ε : ℕ → ℝ` converging to `0` (all independent of `H` and `r`) such that:
1. Whenever `N₀ ≤ n`, `(C / n) ^ (1 / d) ≤ r`, and `X` satisfies
   `IsGoodEmbedding H d ⌈2 √d / (C / n) ^ (1 / d)⌉₊ α`, the union `H ⊔ rggGraph d n r X` is
   deterministically Hamiltonian.
2. For every `n : ℕ`, every `r : ℝ` with `1 ≤ n → (C / n) ^ (1 / d) ≤ r`, and every graph `H` on
   `Fin n` with minimum degree at least `α * n`, the union `H ⊔ rggGraph d n r X` is Hamiltonian
   with probability at least `1 - ε n`. -/
theorem thm_main_uniform {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ N₀ : ℕ, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
      (∀ n : ℕ, N₀ ≤ n → ∀ r : ℝ, (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ r →
        ∀ (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d)),
          IsGoodEmbedding H d
            (Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))) α X →
          (H ⊔ rggGraph d n r X).IsHamiltonian) ∧
      (∀ n : ℕ, ∀ r : ℝ, (1 ≤ n → (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ r) →
        ∀ (H : _root_.SimpleGraph (Fin n)) [∀ v, Fintype (H.neighborSet v)],
          (∀ v : Fin n, α * (n : ℝ) ≤ (H.degree v : ℝ)) →
          1 - ε n ≤
            (rggSampleMeasure d n).real {X | (H ⊔ rggGraph d n r X).IsHamiltonian}) := by
  let R : ℕ := 2 * 3 ^ d
  let A : ℝ := 6 * (3 / 2 : ℝ) ^ d * (2 + 3 * (2 ^ d : ℝ))
  let B : ℝ := 24 * (3 / 2 : ℝ) ^ d
  let K₀ : ℝ :=
    max (max (max (R : ℝ) (8 / α)) (2 * (2 ^ R * (R.factorial : ℝ))))
      (max (8 * A + 1) (32 * B / α ^ 2 + 1))
  have hR1 : 1 ≤ R := by
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide); dsimp only [R]; omega
  have hK₀_R : (R : ℝ) ≤ K₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK₀_α : 8 / α ≤ K₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK₀_fac : 2 * (2 ^ R * (R.factorial : ℝ)) ≤ K₀ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hK₀_A : 8 * A < K₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hK₀_B : 32 * B / α ^ 2 < K₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) hK₀_R
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  let C : ℝ := (3 * Real.sqrt d) ^ d * K₀
  have hC_pos : 0 < C := by positivity
  let K₁ : ℝ := (3 / 2 : ℝ) ^ d * K₀
  let M₀ : ℝ := 36 * (3 / 2 : ℝ) ^ d + 1
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hnn : (0 : ℝ) ≤ 36 * (3 / 2 : ℝ) ^ d := by positivity
    dsimp only [M₀]; linarith
  let N₀ : ℕ := Nat.ceil (max (max C (2 * (R : ℝ) * K₁)) (C * M₀ ^ d)) + 1
  let c₁ : ℝ := Real.exp (-K₁) / 8
  let c₂ : ℝ := Real.exp (-α * K₁ / 2) / 2
  let ε : ℕ → ℝ := fun n ↦
    if n < N₀ then 1 else
      Real.exp (-c₁ * (n : ℝ)) + 2 * (n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ))
  have hdet : ∀ n : ℕ, N₀ ≤ n → ∀ r : ℝ, (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ r →
      ∀ (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d)),
        IsGoodEmbedding H d
          (Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))) α X →
        (H ⊔ rggGraph d n r X).IsHamiltonian := by
    intro n hn_ge r hr H X hgood
    have hn_max : max (max C (2 * (R : ℝ) * K₁)) (C * M₀ ^ d) ≤ (n : ℝ) := by
      have hceil_le : Nat.ceil (max (max C (2 * (R : ℝ) * K₁)) (C * M₀ ^ d)) ≤ n := by
        dsimp only [N₀] at hn_ge; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    obtain ⟨hn1, hm2, hm_2M₀, hm_le_r₀, hK_lo, hK_hi⟩ :=
      grid_params_of_large_n hd hK₀_pos hM₀_ge1 rfl ((le_max_right _ _).trans hn_max)
    have hm_big : 36 * (3 / 2 : ℝ) ^ d <
        ((Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ))) : ℕ) : ℝ) := by
      dsimp only [M₀] at hm_2M₀; linarith
    exact isHamiltonian_of_goodEmbedding_params hd hm2 hn1 hα (hm_le_r₀.trans hr)
      hK₀_pos rfl rfl hK_lo hK_hi hK₀_A hK₀_B hm_big H X hgood
  refine ⟨C, hC_pos, N₀, ε, ?_, hdet, ?_⟩
  · have ht : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c₁ * (n : ℝ)) +
        (2 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ)))) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_exp_neg_const_mul_nat (by positivity : 0 < c₁)).add
          (tendsto_const_nhds.mul (tendsto_nat_sq_mul_exp_neg_const_mul (by positivity : 0 < c₂)))
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hnot : ¬ n < N₀ := not_lt.mpr hn
    simp only [ε, hnot, ↓reduceIte]; ring
  · intro n r hr_imp H _ hdeg
    by_cases hn_lt : n < N₀
    · simp only [ε, hn_lt, ↓reduceIte, sub_self]
      exact measureReal_nonneg
    · have hn_ge : N₀ ≤ n := not_lt.mp hn_lt
      have hn_max : max (max C (2 * (R : ℝ) * K₁)) (C * M₀ ^ d) ≤ (n : ℝ) := by
        have hceil_le : Nat.ceil (max (max C (2 * (R : ℝ) * K₁)) (C * M₀ ^ d)) ≤ n := by
          dsimp only [N₀] at hn_ge; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      obtain ⟨hn1, hm2, _, _, hK_lo, hK_hi⟩ :=
        grid_params_of_large_n hd hK₀_pos hM₀_ge1 rfl ((le_max_right _ _).trans hn_max)
      let m : ℕ := Nat.ceil (2 * Real.sqrt d / (C / (n : ℝ)) ^ (1 / (d : ℝ)))
      let K : ℝ := (n : ℝ) / ((m : ℝ) ^ d)
      have hKR : (2 * 3 ^ d : ℝ) ≤ K :=
        (by dsimp only [R]; push_cast; rfl : (2 * 3 ^ d : ℝ) = (R : ℝ)).trans_le (hK₀_R.trans hK_lo)
      have hαK : 8 ≤ α * K := (div_le_iff₀' hα).mp (hK₀_α.trans hK_lo)
      have hRn : 2 * (2 * 3 ^ d : ℝ) * K ≤ (n : ℝ) :=
        ((by dsimp only [R]; push_cast; rfl : 2 * (2 * 3 ^ d : ℝ) * K = 2 * (R : ℝ) * K).trans_le
          (by gcongr)).trans (((le_max_right _ _).trans (le_max_left _ _)).trans hn_max)
      have hbad := measureReal_not_isGoodEmbedding_le H hd (Nat.le_of_succ_le hm2) hn1 hα rfl
        hKR hαK hRn (exp_poly_threshold hR1 (hK₀_fac.trans hK_lo)) hdeg
      have hexp1 : Real.exp (-Real.exp (-K) * (n : ℝ) / 8) ≤ Real.exp (-c₁ * (n : ℝ)) := by
        have := Real.exp_le_exp.mpr (by linarith : -K₁ ≤ -K)
        exact Real.exp_le_exp.mpr (by dsimp only [c₁]; nlinarith)
      have hexp2 : 2 * (n : ℝ) ^ 2 * Real.exp (-Real.exp (-α * K / 2) * (n : ℝ) / 2) ≤
          2 * (n : ℝ) ^ 2 * Real.exp (-c₂ * (n : ℝ)) := by
        have := Real.exp_le_exp.mpr (by nlinarith : -α * K₁ / 2 ≤ -α * K / 2)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [c₂]; nlinarith))
          (by positivity)
      have hbad_le : (rggSampleMeasure d n).real {X | ¬ IsGoodEmbedding H d m α X} ≤ ε n := by
        simp only [ε, hn_lt, ↓reduceIte]
        exact hbad.trans (add_le_add hexp1 hexp2)
      have hcompl := probReal_compl_eq_one_sub (μ := rggSampleMeasure d n)
        (measurableSet_isGoodEmbedding H d m α)
      change (rggSampleMeasure d n).real {X | ¬ IsGoodEmbedding H d m α X} =
        1 - (rggSampleMeasure d n).real {X | IsGoodEmbedding H d m α X} at hcompl
      have hgood_sub : {X : Fin n → EuclideanSpace ℝ (Fin d) | IsGoodEmbedding H d m α X} ⊆
          {X | (H ⊔ rggGraph d n r X).IsHamiltonian} :=
        fun X hX ↦ hdet n hn_ge r (hr_imp hn1) H X hX
      exact (by linarith : 1 - ε n ≤ (rggSampleMeasure d n).real
        {X | IsGoodEmbedding H d m α X}).trans (measureReal_mono hgood_sub)

/-- **Hamiltonicity of graphs perturbed by a random geometric graph**: for every integer `d ≥ 1`
and real `α > 0`, there exists `C > 0` such that for any radius sequence `r : ℕ → ℝ` eventually
satisfying `(C / n) ^ (1 / d) ≤ r n` and any sequence of `n`-vertex graphs `H n` whose vertex
neighborhoods eventually all have `Set.ncard` at least `α * n`, the perturbed graph
`H n ⊔ rggGraph d n (r n) X` is asymptotically almost surely Hamiltonian. -/
theorem thm_main {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n : ℕ in Filter.atTop, (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ r n) →
        ∀ H : ∀ n : ℕ, _root_.SimpleGraph (Fin n),
          (∀ᶠ n : ℕ in Filter.atTop,
            ∀ v : Fin n, α * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ)) →
          Filter.Tendsto (fun n : ℕ ↦
            (rggSampleMeasure d n).real
              {X | ((H n) ⊔ rggGraph d n (r n) X).IsHamiltonian})
            Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, _, ε, hε0, _, hprob⟩ := thm_main_uniform hd hα
  refine ⟨C, hC, fun r hr H hdeg ↦ ?_⟩
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - ε n) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hε0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hr, hdeg] with n hrn hdn
  classical
  let _ : ∀ v, Fintype ((H n).neighborSet v) := fun _ ↦ Fintype.ofFinite _
  refine hprob n (r n) (fun _ ↦ hrn) (H n) fun v ↦ ?_
  simpa only [_root_.SimpleGraph.ncard_neighborSet] using hdn v

/-- Degree-binder formulation of `thm_main` for graph sequences equipped with
`[∀ n v, Fintype ((H n).neighborSet v)]`. -/
theorem thm_main_degree {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n : ℕ in Filter.atTop, (C / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ r n) →
        ∀ (H : ∀ n : ℕ, _root_.SimpleGraph (Fin n)) [∀ n v, Fintype ((H n).neighborSet v)],
          (∀ᶠ n : ℕ in Filter.atTop,
            ∀ v : Fin n, α * (n : ℝ) ≤ ((H n).degree v : ℝ)) →
          Filter.Tendsto (fun n : ℕ ↦
            (rggSampleMeasure d n).real
              {X | ((H n) ⊔ rggGraph d n (r n) X).IsHamiltonian})
            Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, hmain⟩ := thm_main hd hα
  refine ⟨C, hC, fun r hr H _ hdeg ↦ hmain r hr H ?_⟩
  filter_upwards [hdeg] with n hn v
  simpa only [_root_.SimpleGraph.ncard_neighborSet] using hn v

end MainTheorems

/-! ### 3. Deterministic Dirac Regime and Intended-Domain Non-Vacuity Witness -/

section DiracAndWitness

/-- **Dirac regime**: when `3 ≤ n`, `1 / 2 ≤ α`, and every vertex of `H : SimpleGraph (Fin n)` has
neighborhood cardinality at least `α * n`, Dirac's theorem guarantees that `H` is already
Hamiltonian, and hence `H ⊔ rggGraph d n r X` is deterministically Hamiltonian for every radius
`r : ℝ` and every point configuration `X`. -/
theorem hamiltonian_of_dirac_perturbation {d n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 1 / 2 ≤ α)
    (H : _root_.SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, α * (n : ℝ) ≤ ((H.neighborSet v).ncard : ℝ))
    (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    H.IsHamiltonian ∧ (H ⊔ rggGraph d n r X).IsHamiltonian := by
  classical
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hdirac : ∀ v : Fin n, Fintype.card (Fin n) ≤ 2 * H.degree v := fun v ↦ by
    have hv := hdeg v
    rw [_root_.SimpleGraph.ncard_neighborSet] at hv
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ α * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)
    have hnat : n ≤ 2 * H.degree v := by
      exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (H.degree v : ℝ))
    simpa only [Fintype.card_fin] using hnat
  have hH : H.IsHamiltonian :=
    _root_.SimpleGraph.isHamiltonian_of_dirac (by simpa only [Fintype.card_fin] using hn) hdirac
  exact ⟨hH, hH.mono le_sup_left⟩

/-- **Intended-domain non-vacuity witness** for `thm_main`: in dimension `d = 2` with `α = 1 / 4`,
the sequence `H n = unbalancedCompleteBipartite n ⌈(1 / 4) * n⌉₊` eventually satisfies the
minimum-degree bound `(1 / 4) * n`, is eventually non-Hamiltonian, and yet becomes asymptotically
almost surely Hamiltonian when perturbed by `G^2(n, (C / n) ^ (1 / 2))`. -/
theorem thm_main_intended_domain_witness :
    ∃ C > 0,
      let r : ℕ → ℝ := fun n ↦ (C / (n : ℝ)) ^ (1 / (2 : ℝ))
      let H : ∀ n : ℕ, _root_.SimpleGraph (Fin n) :=
        fun n ↦ unbalancedCompleteBipartite n ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊
      (∀ᶠ n : ℕ in Filter.atTop,
        ∀ v : Fin n, (1 / 4 : ℝ) * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ)) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ¬ (H n).IsHamiltonian) ∧
      Filter.Tendsto (fun n : ℕ ↦
        (rggSampleMeasure 2 n).real
          {X | ((H n) ⊔ rggGraph 2 n (r n) X).IsHamiltonian})
        Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, hmain⟩ := thm_main (d := 2) (by decide) (α := 1 / 4) (by norm_num)
  let r : ℕ → ℝ := fun n ↦ (C / (n : ℝ)) ^ (1 / (2 : ℝ))
  let H : ∀ n : ℕ, _root_.SimpleGraph (Fin n) :=
    fun n ↦ unbalancedCompleteBipartite n ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊
  have h2a_lt : ∀ n : ℕ, 5 ≤ n → 2 * ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊ < n := fun n hn ↦ by
    have hceil_lt : (⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊ : ℝ) < (1 / 4 : ℝ) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (by push_cast; linarith : ((2 * ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊ : ℕ) : ℝ) < (n : ℝ))
  have hdeg : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ v : Fin n, (1 / 4 : ℝ) * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 5] with n hn v
    have h2a_le : 2 * ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊ ≤ n := (h2a_lt n hn).le
    rw [_root_.SimpleGraph.ncard_neighborSet]
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_degree_unbalancedCompleteBipartite h2a_le v)
  have hnonHam : ∀ᶠ n : ℕ in Filter.atTop, ¬ (H n).IsHamiltonian := by
    filter_upwards [Filter.eventually_ge_atTop 5] with n hn
    let a : ℕ := ⌈(1 / 4 : ℝ) * (n : ℝ)⌉₊
    have h2a : 2 * a < n := h2a_lt n hn
    let A : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < a)
    let B : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ a ≤ v.val)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.lt_or_ge v.val a)
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hA_le : A.card ≤ a := by
      calc A.card = (A.image Fin.val).card :=
            (Finset.card_image_of_injective A Fin.val_injective).symm
        _ ≤ (Finset.range a).card := Finset.card_le_card fun k hk ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
        _ = a := Finset.card_range a
    have hnot := not_isHamiltonian_of_isolated_in_partB (n := n) (a := a) (by omega)
      (⊥ : _root_.SimpleGraph (Fin n)) B
      (fun v hv ↦ (Finset.mem_filter.mp hv).2) (fun _ _ _ _ ↦ by simp) (by omega)
    simpa only [H, a, sup_bot_eq] using hnot
  have hr_ev : ∀ᶠ n : ℕ in Filter.atTop, (C / (n : ℝ)) ^ (1 / ((2 : ℕ) : ℝ)) ≤ r n :=
    Filter.Eventually.of_forall fun n ↦ by simp [r]
  exact ⟨C, hC, hdeg, hnonHam, hmain r hr_ev H hdeg⟩

end DiracAndWitness

end Papers.arxiv_2102_02321
