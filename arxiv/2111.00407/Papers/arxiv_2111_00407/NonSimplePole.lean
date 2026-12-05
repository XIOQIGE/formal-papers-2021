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

public import Papers.arxiv_2111_00407.RepresenterBridge
public import PaperLib.Optimization.Control.PositiveSystem.ModalDominantPole

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Simple Unique Dominant Pole Identification

Definitions, modal parametrization, internal positivity cones, and convex QP setup for Section 7.1
(non-simple unique dominant pole extension) of M. Khosravi and R. S. Smith, *Regularized
Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`, proved under
standard Lean axioms (see `NonSimplePoleQP` for the representer and stabilization theorem).

## Main declarations

- **Polynomial-geometric modes and dominant-mode cone**: `polyMode`, `memℓp_polyMode`,
  `nupDominantMode`, `nupDominantMode_inj`, `nupDomModeSet`, `mem_nupDomModeSet_iff_exists_params`.
- **Non-simple dominant-pole positivity cones and $n = 1$ reduction**: `nupPosSet`,
  `unionNupPosSet`, `nupPosSet_subset_intPosSet`, `unionNupPosSet_subset_intPosSet`,
  `nupPosSet_one_eq_simpleDomPoleSet`.
- **Infinite-dimensional and truncated NUP identification objectives**: `nupEmpiricalLoss`,
  `nupRegObjective`, `nupAllPositivitySet`, `nupTruncPositivitySet`, `J_F_NUP`, `J_inf_NUP`,
  `J_trunc_NUP`.
- **Finite-dimensional NUP convex quadratic program setup and top-mode excitation**: `matB_NUP`,
  `matC_NUP`, `joinNUPParams`, `nupQPObjective`, `IsNUPQPFeasible`, `TopPolyModeExciting`,
  `topPolyModeExciting_one_iff`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
`\label{sec:extensions}`, lines 1--152):
- Equations `\label{eqn:G_NUP}`, `\label{eqn:Fscran}`, `\label{eqn:Pscran}` (lines 10--57):
  `polyMode`, `nupDominantMode`, `nupDominantMode_inj`, `nupDomModeSet`,
  `mem_nupDomModeSet_iff_exists_params`, `nupPosSet`, `unionNupPosSet`,
  `nupPosSet_subset_intPosSet`, `unionNupPosSet_subset_intPosSet`,
  `nupPosSet_one_eq_simpleDomPoleSet`.
- Equations `\label{eqn:E_an}`, `\label{eqn:opt_h_rank_UNP}`, `\label{eqn:mxBC}` (lines 58--99):
  `nupEmpiricalLoss`, `nupRegObjective`, `nupAllPositivitySet`, `nupTruncPositivitySet`,
  `J_F_NUP`, `J_inf_NUP`, `J_trunc_NUP`, `matB_NUP`, `matC_NUP`, `joinNUPParams`.
- Theorem `\label{prp:rep_posi_id_NUP}` and `\label{eqn:min_rho_x_finite_dim_NUP}`
  (lines 100--151): `nupQPObjective`, `IsNUPQPFeasible`, `TopPolyModeExciting`,
  `prp_rep_posi_id_NUP`, `nup_two_joint_nonvacuity`.

## Formalization notes

1. **Top polynomial-mode excitation for $n \ge 2$**: Theorem `\label{prp:rep_posi_id_NUP}`
   (`sec_007_Extentions.tex`, line 101) cites Assumption `\label{ass:dom_pole_exciting}`
   (`DomPoleExciting D ρ`, i.e., $L_{t_i}^u(f_{\rho, 0}) \ne 0$ for some $i$). When $n \ge 2$,
   the top polynomial-geometric mode coefficient $a$ in `\label{eqn:opt_h_rank_UNP}` and
   `\label{eqn:min_rho_x_finite_dim_NUP}` is not penalized by $\varepsilon \|\mathbf{a}\|_2^2$ and
   multiplies $f_{\rho, n - 1}(t) = t^{n - 1} \rho^t$ (which vanishes at $t = 0$). If the dataset
   samples only at $t_0 = 0$ with $u = \delta_0$, then $L_0^u(f_{\rho, 0}) = 1 \ne 0$ satisfies
   `DomPoleExciting`, whereas $L_0^u(f_{\rho, n - 1}) = 0$, leaving $a \ge a_{\min}$ invisible to
   the objective at horizon $m = 0$ so uniqueness and stabilization fail. The sharp condition
   `TopPolyModeExciting D ρ n` requires $L_{t_i}^u(f_{\rho, n - 1}) \ne 0$ at some sampled instant
   $t_i$ and reduces to `DomPoleExciting D ρ` when $n = 1$ (`topPolyModeExciting_one_iff`); see
   `README.md#formalization-notes`.
2. **Reconstruction summation upper index**: Theorem `\label{prp:rep_posi_id_NUP}` (line 145)
   defines $h^{(m)}$ via `\label{eqn:hm_rep}`, which prints $\sum_{i=0}^{n_{\mathscr{D}}}$ rather
   than $\sum_{i=0}^{n_{\mathscr{D}} - 1}$; as in `Defs.lean`, `reconstructH` and `reconstructSeq`
   use the repaired index range `Fin n_D` ($0, \dots, n_{\mathscr{D}} - 1$); see
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Polynomial-Geometric Modes and the Dominant-Mode Cone $\mathscr{F}_{\rho, n}$ -/

/-- Polynomial-geometric mode sequence $f_{\rho, j}(t) = t^j \rho^t$ for $t \in \mathbb{N}$. -/
def polyMode (ρ : ℝ) (j : ℕ) (t : ℕ) : ℝ := (t : ℝ) ^ j * ρ ^ t

theorem polyMode_def (ρ : ℝ) (j : ℕ) : polyMode ρ j = fun t : ℕ ↦ (t : ℝ) ^ j * ρ ^ t := by rfl

@[simp]
lemma polyMode_apply (ρ : ℝ) (j t : ℕ) : polyMode ρ j t = (t : ℝ) ^ j * ρ ^ t := by rfl

@[simp]
lemma polyMode_zero (ρ : ℝ) : polyMode ρ 0 = geomMode ρ := by
  ext t; simp [polyMode_apply, geomMode_apply]

/-- For $|\rho| < 1$ and $j \in \mathbb{N}$, `polyMode ρ j` belongs to $\ell^1(\mathbb{N})$. -/
theorem memℓp_polyMode {ρ : ℝ} (hρ : |ρ| < 1) (j : ℕ) : Memℓp (polyMode ρ j) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hρ_norm : ‖|ρ|‖ < 1 := by simpa [Real.norm_eq_abs] using hρ
  refine (summable_pow_mul_geometric_of_norm_lt_one j hρ_norm).congr fun t ↦ ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, polyMode_apply, abs_mul,
    abs_pow, Nat.abs_cast]

/-- Dominant polynomial-geometric impulse response
$f_t = a t^{n-1} \rho^t + \sum_{j=0}^{n-2} a_j t^j \rho^t$. -/
def nupDominantMode (ρ : ℝ) (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) (t : ℕ) : ℝ :=
  a * polyMode ρ (n - 1) t + ∑ j : Fin (n - 1), aVec j * polyMode ρ j.1 t

theorem nupDominantMode_def (ρ : ℝ) (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) :
    nupDominantMode ρ n a aVec =
      fun t : ℕ ↦ a * polyMode ρ (n - 1) t + ∑ j : Fin (n - 1), aVec j * polyMode ρ j.1 t := by
  rfl

@[simp]
lemma nupDominantMode_apply (ρ : ℝ) (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) (t : ℕ) :
    nupDominantMode ρ n a aVec t =
      a * polyMode ρ (n - 1) t + ∑ j : Fin (n - 1), aVec j * polyMode ρ j.1 t := by rfl

/-- Set $\mathscr{F}_{\rho, n}$ of $\ell^1$ dominant modes with unique real pole $\rho$ of
multiplicity $n$ and strictly positive leading asymptotic coefficient
$\lim_{t \to \infty} t^{-(n-1)} \rho^{-t} f_t > 0$. -/
def nupDomModeSet (ρ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {f | Memℓp f 1 ∧
    (∃ a : ℝ, 0 < a ∧
      Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1))⁻¹ * (f t / ρ ^ t))
        Filter.atTop (nhds a)) ∧
    ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
      ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) ^ n : PowerSeries ℝ) *
        PositiveSystem.generatingSeries f = (P : PowerSeries ℝ)}

theorem nupDomModeSet_def (ρ : ℝ) (n : ℕ) :
    nupDomModeSet ρ n =
      {f | Memℓp f 1 ∧
        (∃ a : ℝ, 0 < a ∧
          Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1))⁻¹ * (f t / ρ ^ t))
            Filter.atTop (nhds a)) ∧
        ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
          ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) ^ n : PowerSeries ℝ) *
            PositiveSystem.generatingSeries f = (P : PowerSeries ℝ)} := by rfl

@[simp]
lemma mem_nupDomModeSet_iff {ρ : ℝ} {n : ℕ} {f : ℕ → ℝ} :
    f ∈ nupDomModeSet ρ n ↔
      Memℓp f 1 ∧
        (∃ a : ℝ, 0 < a ∧
          Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1))⁻¹ * (f t / ρ ^ t))
            Filter.atTop (nhds a)) ∧
        ∃ P : Polynomial ℝ, (∀ k ≥ n, P.coeff k = 0) ∧
          ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) ^ n : PowerSeries ℝ) *
            PositiveSystem.generatingSeries f = (P : PowerSeries ℝ) := by rfl

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private noncomputable def nupPoly (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) : Polynomial ℝ :=
  Polynomial.C a * Polynomial.X ^ (n - 1) +
    ∑ j : Fin (n - 1), Polynomial.C (aVec j) * Polynomial.X ^ j.1

private lemma nupPoly_eval (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) (x : ℝ) :
    (nupPoly n a aVec).eval x = a * x ^ (n - 1) + ∑ j : Fin (n - 1), aVec j * x ^ j.1 := by
  simp [nupPoly, poly_eval_finset_sum]

private lemma nupDominantMode_eq_nupPoly_eval (ρ : ℝ) (n : ℕ) (a : ℝ)
    (aVec : Fin (n - 1) → ℝ) (t : ℕ) :
    nupDominantMode ρ n a aVec t = (nupPoly n a aVec).eval (t : ℝ) * ρ ^ t := by
  rw [nupDominantMode_apply, nupPoly_eval, add_mul, Finset.sum_mul]
  congr 1
  · simp [polyMode_apply, mul_assoc]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [polyMode_apply, mul_assoc]

private lemma nupPoly_coeff_top {n : ℕ} (a : ℝ) (aVec : Fin (n - 1) → ℝ) :
    (nupPoly n a aVec).coeff (n - 1) = a := by
  rw [nupPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, poly_coeff_finset_sum]
  suffices (∑ j : Fin (n - 1), (Polynomial.C (aVec j) * Polynomial.X ^ j.1).coeff (n - 1)) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : n - 1 ≠ j.1 := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj]

private lemma nupPoly_coeff_lt (n : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    (nupPoly n a aVec).coeff j.1 = aVec j := by
  have hne : j.1 ≠ n - 1 := by omega
  rw [nupPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, zero_add, poly_coeff_finset_sum,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hjk : j.1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem

private lemma nupPoly_coeff_ge {n : ℕ} (hn : 0 < n) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    {k : ℕ} (hk : n ≤ k) : (nupPoly n a aVec).coeff k = 0 := by
  have h1 : k ≠ n - 1 := by omega
  rw [nupPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h h1, mul_zero, zero_add, poly_coeff_finset_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : k ≠ j.1 := by omega
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj]

/-- Uniqueness of parameters $(a, \mathbf{a})$ in `nupDominantMode ρ n a aVec` whenever
$\rho \ne 0$. -/
theorem nupDominantMode_inj {ρ : ℝ} {n : ℕ} (hρ : ρ ≠ 0)
    {a₁ a₂ : ℝ} {aVec₁ aVec₂ : Fin (n - 1) → ℝ}
    (heq : nupDominantMode ρ n a₁ aVec₁ = nupDominantMode ρ n a₂ aVec₂) :
    a₁ = a₂ ∧ aVec₁ = aVec₂ := by
  have hpoly_eq : nupPoly n a₁ aVec₁ = nupPoly n a₂ aVec₂ := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem Nat.cast_injective fun t ↦ ?_
    have ht := congrFun heq t
    rw [nupDominantMode_eq_nupPoly_eval, nupDominantMode_eq_nupPoly_eval] at ht
    exact mul_right_cancel₀ (pow_ne_zero t hρ) ht
  refine ⟨by simpa [nupPoly_coeff_top] using congrArg (fun P ↦ P.coeff (n - 1)) hpoly_eq, ?_⟩
  ext j; simpa [nupPoly_coeff_lt] using congrArg (fun P ↦ P.coeff j.1) hpoly_eq

private def bwdDiffSeq (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | t + 1 => u (t + 1) - u t

private lemma mul_one_sub_generatingSeries_scaled (ρ : ℝ) (u : ℕ → ℝ) :
    ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (fun t ↦ u t * ρ ^ t) =
      PositiveSystem.generatingSeries (fun t ↦ bwdDiffSeq u t * ρ ^ t) := by
  ext t
  have hsub : ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
      1 - PowerSeries.C ρ * PowerSeries.X := by simp
  rw [hsub, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  cases t with
  | zero => simp [bwdDiffSeq]
  | succ t =>
    rw [PositiveSystem.coeff_generatingSeries, PowerSeries.coeff_succ_X_mul,
      PositiveSystem.coeff_generatingSeries, PositiveSystem.coeff_generatingSeries]
    simp [bwdDiffSeq, pow_succ]; ring

private lemma pow_mul_one_sub_generatingSeries_scaled (ρ : ℝ) (m : ℕ) (u : ℕ → ℝ) :
    ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) ^ m : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (fun t ↦ u t * ρ ^ t) =
      PositiveSystem.generatingSeries (fun t ↦ (bwdDiffSeq^[m] u) t * ρ ^ t) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, mul_one_sub_generatingSeries_scaled, ih (bwdDiffSeq u)]
    simp only [Function.iterate_succ_apply]

private lemma bwdDiffSeq_iterate_eq_fwdDiff (m : ℕ) (u : ℕ → ℝ) :
    ∀ t ≥ m, (bwdDiffSeq^[m] u) t = (((fwdDiff 1)^[m] u) (t - m)) := by
  induction m generalizing u with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht; obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply', bwdDiffSeq, ih u (s + 1) (by omega), ih u s (by omega),
      show s + 1 - m = (s - m) + 1 by omega, show s + 1 - (m + 1) = s - m by omega,
      Function.iterate_succ_apply']; simp [fwdDiff]

private noncomputable def fallingChoosePoly (m : ℕ) : Polynomial ℝ :=
  Polynomial.C ((m.factorial : ℝ)⁻¹) *
    ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (r : ℝ))

private lemma fallingChoosePoly_eval_nat (m t : ℕ) :
    (fallingChoosePoly m).eval (t : ℝ) = (t.choose m : ℝ) := by
  simp only [fallingChoosePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  rcases lt_or_ge t m with htm | hmt
  · rw [Nat.choose_eq_zero_of_lt htm, Nat.cast_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr htm) (sub_self _), mul_zero]
  · have hdesc : (t.descFactorial m : ℝ) = (m.factorial : ℝ) * (t.choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose t m
    have hprod : (∏ r ∈ Finset.range m, ((t : ℝ) - (r : ℝ))) = (t.descFactorial m : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun r hr ↦
        (Nat.cast_sub ((Finset.mem_range.mp hr).le.trans hmt)).symm
    rw [hprod, hdesc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

private lemma fallingChoosePoly_natDegree_le (m : ℕ) :
    (fallingChoosePoly m).natDegree ≤ m := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hsum : (∑ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (r : ℝ)).natDegree) = m := by
    trans ∑ _r ∈ Finset.range m, 1
    · exact Finset.sum_congr rfl fun r _ ↦ Polynomial.natDegree_X_sub_C (r : ℝ)
    · simp
  exact hsum.le

private lemma tendsto_nupDominantMode_div {ρ : ℝ} (hρ0 : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1))⁻¹ * (nupDominantMode ρ n a aVec t / ρ ^ t))
      Filter.atTop (nhds a) := by
  have hinv : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto
      (fun t : ℕ ↦ a + ∑ j : Fin (n - 1), aVec j * ((t : ℝ) ^ (n - 1 - j.1))⁻¹)
      Filter.atTop (nhds a) := by
    rw [show nhds a = nhds (a + ∑ _j : Fin (n - 1), (0 : ℝ)) by simp]
    refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun (j : Fin (n - 1)) _ ↦ ?_)
    have hpos_exp : 0 < n - 1 - j.1 := by omega
    have hp : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1 - j.1))⁻¹) Filter.atTop (nhds 0) := by
      simpa [inv_pow, zero_pow hpos_exp.ne'] using hinv.pow (n - 1 - j.1)
    simpa using hp.const_mul (aVec j)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
  rw [nupDominantMode_apply]
  have hdiv : (a * polyMode ρ (n - 1) t + ∑ j : Fin (n - 1), aVec j * polyMode ρ j.1 t) / ρ ^ t =
      a * (t : ℝ) ^ (n - 1) + ∑ j : Fin (n - 1), aVec j * (t : ℝ) ^ j.1 := by
    simp only [polyMode_apply, ← mul_assoc, ← Finset.sum_mul, ← add_mul,
      mul_div_cancel_right₀ _ hpow_ne]
  have ha_cancel : ((t : ℝ) ^ (n - 1))⁻¹ * (a * (t : ℝ) ^ (n - 1)) = a := by
    rw [mul_comm a, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), one_mul]
  rw [hdiv, mul_add, ha_cancel, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (t : ℝ) ^ j.1 * (t : ℝ) ^ (n - 1 - j.1) = (t : ℝ) ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [← hpow, mul_inv]
  calc aVec j * ((t : ℝ) ^ (n - 1 - j.1))⁻¹
      = (((t : ℝ) ^ j.1)⁻¹ * (t : ℝ) ^ j.1) * (aVec j * ((t : ℝ) ^ (n - 1 - j.1))⁻¹) := by
          rw [inv_mul_cancel₀ (pow_ne_zero j.1 ht_ne), one_mul]
    _ = ((t : ℝ) ^ j.1)⁻¹ * ((t : ℝ) ^ (n - 1 - j.1))⁻¹ * (aVec j * (t : ℝ) ^ j.1) := by ring

/-- Parametric characterization of $\mathscr{F}_{\rho, n}$: for $n \ge 1$ and $\rho \in (0, 1)$,
$f \in \mathscr{F}_{\rho, n}$ if and only if $f = \mathrm{nupDominantMode}\;\rho\;n\;a\;\mathbf{a}$
for some $a > 0$ and $\mathbf{a} \in \mathbb{R}^{n - 1}$. -/
theorem mem_nupDomModeSet_iff_exists_params {ρ : ℝ} {n : ℕ} (hn : 0 < n) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {f : ℕ → ℝ} :
    f ∈ nupDomModeSet ρ n ↔
      ∃ (a : ℝ) (aVec : Fin (n - 1) → ℝ), 0 < a ∧ f = nupDominantMode ρ n a aVec := by
  have hρ_abs : |ρ| < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  constructor
  · rintro ⟨_, ⟨a₀, ha₀, hlim⟩, P, hP_deg, hP_eq⟩
    let u : ℕ → ℝ := fun t ↦ f t / ρ ^ t
    have hf_eq : f = fun t ↦ u t * ρ ^ t :=
      funext fun t ↦ (div_mul_cancel₀ (f t) (pow_ne_zero t hρ_ne)).symm
    rw [hf_eq, pow_mul_one_sub_generatingSeries_scaled] at hP_eq
    have hbwd_zero : ∀ t ≥ n, (bwdDiffSeq^[n] u) t = 0 := fun t ht ↦ by
      have hc := congrArg (PowerSeries.coeff t) hP_eq
      rw [PositiveSystem.coeff_generatingSeries, Polynomial.coeff_coe, hP_deg t ht] at hc
      exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero t hρ_ne)
    have hfwd_zero : (fwdDiff 1)^[n] u = 0 := by
      ext k; have hk := hbwd_zero (k + n) (by omega)
      rw [bwdDiffSeq_iterate_eq_fwdDiff n u (k + n) (by omega)] at hk; simpa using hk
    have hfwd_ge_zero : ∀ m ≥ n, (((fwdDiff 1)^[m] u) 0) = 0 := fun m hm ↦ by
      rw [show m = (m - n) + n by omega, Function.iterate_add_apply, hfwd_zero]
      have hzero_iter : ∀ r : ℕ, (fwdDiff 1)^[r] (0 : ℕ → ℝ) = 0 := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih]; ext x; simp [fwdDiff]
      rw [hzero_iter]; rfl
    let Q : Polynomial ℝ :=
      ∑ m ∈ Finset.range n, Polynomial.C (((fwdDiff 1)^[m] u) 0) * fallingChoosePoly m
    have hQ_deg : ∀ k ≥ n, Q.coeff k = 0 := fun k hk ↦ by
      dsimp only [Q]; rw [poly_coeff_finset_sum]
      refine Finset.sum_eq_zero fun m hm ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc (Polynomial.C (((fwdDiff 1)^[m] u) 0) * fallingChoosePoly m).natDegree
          ≤ (fallingChoosePoly m).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ m := fallingChoosePoly_natDegree_le m
        _ < k := lt_of_lt_of_le (Finset.mem_range.mp hm) hk
    have hu_eval : ∀ t : ℕ, u t = Q.eval (t : ℝ) := fun t ↦ by
      have hgn := shift_eq_sum_fwdDiff_iter 1 u t 0
      simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at hgn
      rw [hgn]; dsimp only [Q]; rw [poly_eval_finset_sum]
      have hterm : ∀ m : ℕ,
          (Polynomial.C (((fwdDiff 1)^[m] u) 0) * fallingChoosePoly m).eval (t : ℝ) =
            (t.choose m : ℝ) * (((fwdDiff 1)^[m] u) 0) := fun m ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, fallingChoosePoly_eval_nat, mul_comm]
      simp_rw [hterm]
      rcases le_or_gt n (t + 1) with hnt | htn
      · refine (Finset.sum_subset (Finset.range_mono hnt) fun m _ hmn ↦ ?_).symm
        rw [hfwd_ge_zero m (not_lt.mp fun hlt ↦ hmn (Finset.mem_range.mpr hlt)), mul_zero]
      · refine Finset.sum_subset (Finset.range_mono htn.le) fun m _ hmt ↦ ?_
        have hgt : t < m := by have := not_lt.mp fun hlt ↦ hmt (Finset.mem_range.mpr hlt); omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
    let a : ℝ := Q.coeff (n - 1); let aVec : Fin (n - 1) → ℝ := fun j ↦ Q.coeff j.1
    have hQ_eq : Q = nupPoly n a aVec := by
      ext k; rcases lt_or_ge k (n - 1) with hlt | hge
      · rw [nupPoly_coeff_lt n a aVec ⟨k, hlt⟩]
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [nupPoly_coeff_top]
        · rw [hQ_deg k (by omega), nupPoly_coeff_ge hn a aVec (by omega)]
    have hf_mode : f = nupDominantMode ρ n a aVec :=
      funext fun t ↦ by rw [congrFun hf_eq t, hu_eval t, hQ_eq, nupDominantMode_eq_nupPoly_eval]
    have hlim_a : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ (n - 1))⁻¹ * (f t / ρ ^ t))
        Filter.atTop (nhds a) := hf_mode ▸ tendsto_nupDominantMode_div hρ0 hn a aVec
    exact ⟨a, aVec, tendsto_nhds_unique hlim_a hlim ▸ ha₀, hf_mode⟩
  · rintro ⟨a, aVec, ha, rfl⟩
    refine ⟨?_, ⟨a, ha, tendsto_nupDominantMode_div hρ0 hn a aVec⟩, ?_⟩
    · exact ((memℓp_polyMode hρ_abs (n - 1)).const_smul a).add
        (Memℓp.finsetSum Finset.univ fun j _ ↦ (memℓp_polyMode hρ_abs j.1).const_smul (aVec j))
    · let u : ℕ → ℝ := fun t ↦ (nupPoly n a aVec).eval (t : ℝ)
      have heq_f : nupDominantMode ρ n a aVec = fun t ↦ u t * ρ ^ t :=
        funext (nupDominantMode_eq_nupPoly_eval ρ n a aVec)
      rw [heq_f, pow_mul_one_sub_generatingSeries_scaled]
      have hdeg_lt : (nupPoly n a aVec).natDegree < n := by
        by_contra hnot
        have hc := nupPoly_coeff_ge hn a aVec (not_lt.mp hnot)
        have hne : nupPoly n a aVec ≠ 0 := fun h0 ↦ by
          have htop := nupPoly_coeff_top (n := n) a aVec
          rw [h0, Polynomial.coeff_zero] at htop; linarith
        exact Polynomial.leadingCoeff_ne_zero.mpr hne hc
      have hfwd_real := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg_lt
      have hfwd_u : ∀ (m k : ℕ), (((fwdDiff 1)^[m] u) k) =
          (((fwdDiff (1 : ℝ))^[m] (nupPoly n a aVec).eval) (k : ℝ)) := fun m ↦ by
        induction m with
        | zero => intro k; rfl
        | succ m ih =>
          intro k
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
            ih (k + 1), ih k]; push_cast; rw [add_comm]
      have hbwd_zero : ∀ t ≥ n, (bwdDiffSeq^[n] u) t = 0 := fun t ht ↦ by
        rw [bwdDiffSeq_iterate_eq_fwdDiff n u t ht, hfwd_u, hfwd_real, Pi.zero_apply]
      let P : Polynomial ℝ :=
        ∑ k ∈ Finset.range n, Polynomial.C ((bwdDiffSeq^[n] u) k * ρ ^ k) * Polynomial.X ^ k
      refine ⟨P, fun k hk ↦ ?_, ?_⟩
      · dsimp only [P]; rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hkm : k ≠ m := by have := Finset.mem_range.mp hm; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkm, mul_zero]
      · ext k; rw [PositiveSystem.coeff_generatingSeries, Polynomial.coeff_coe]
        dsimp only [P]; rw [poly_coeff_finset_sum]
        rcases lt_or_ge k n with hkn | hnk
        · rw [Finset.sum_eq_single k]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          · intro m _ hmk
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right_iff.mpr fun (h : k = m) ↦ absurd h.symm hmk, mul_zero]
          · exact fun hmem ↦ absurd (Finset.mem_range.mpr hkn) hmem
        · rw [hbwd_zero k hnk, zero_mul, Finset.sum_eq_zero]
          intro m hm; have hkm : k ≠ m := by have := Finset.mem_range.mp hm; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h hkm, mul_zero]

/-! ### 2. Non-Simple Dominant-Pole Positivity Cones and $n = 1$ Reduction -/

/-- Set $\mathscr{P}_{\rho, n}$ of finite-Hankel-rank externally positive impulse responses
$g = f + h \in \underline{\mathscr{P}}$ decomposing into $f \in \mathscr{F}_{\rho, n}$ and a
strictly faster decaying $\ell^1$ residual $h$ ($\lim_{t \to \infty} \rho^{-t} h_t = 0$). -/
def nupPosSet (ρ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {g | g ∈ extPosFiniteRankSet ∧
    ∃ f ∈ nupDomModeSet ρ n, ∃ h : ℕ → ℝ,
      Memℓp h 1 ∧ Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧ g = f + h}

theorem nupPosSet_def (ρ : ℝ) (n : ℕ) :
    nupPosSet ρ n =
      {g | g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ nupDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧ g = f + h} := by rfl

@[simp]
lemma mem_nupPosSet_iff {ρ : ℝ} {n : ℕ} {g : ℕ → ℝ} :
    g ∈ nupPosSet ρ n ↔
      g ∈ extPosFiniteRankSet ∧
        ∃ f ∈ nupDomModeSet ρ n, ∃ h : ℕ → ℝ,
          Memℓp h 1 ∧
          Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) ∧ g = f + h := by rfl

/-- Union $\mathscr{P}_{(0,1), n} = \bigcup_{\rho \in (0, 1)} \mathscr{P}_{\rho, n}$ over all
dominant pole radii $\rho \in (0, 1)$. -/
def unionNupPosSet (n : ℕ) : Set (ℕ → ℝ) := ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, nupPosSet ρ n

theorem unionNupPosSet_def (n : ℕ) :
    unionNupPosSet n = ⋃ ρ ∈ Set.Ioo (0 : ℝ) 1, nupPosSet ρ n := by rfl

@[simp]
lemma mem_unionNupPosSet_iff {n : ℕ} {g : ℕ → ℝ} :
    g ∈ unionNupPosSet n ↔ ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ g ∈ nupPosSet ρ n := by
  rw [unionNupPosSet_def, Set.mem_iUnion₂]; simp only [Set.mem_Ioo, exists_prop]

theorem hasFiniteHankelRank_of_mem_nupDomModeSet {ρ : ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : f ∈ nupDomModeSet ρ n) : PositiveSystem.HasFiniteHankelRank f := by
  obtain ⟨_, _, P, _, hP_eq⟩ := mem_nupDomModeSet_iff.mp hf
  rw [PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries,
    PositiveSystem.isRationalGeneratingSeries_iff]
  refine ⟨P, (1 - Polynomial.C ρ * Polynomial.X) ^ n, ?_, by simpa using hP_eq⟩
  rw [← Polynomial.constantCoeff_apply, map_pow]; simp

/-- Every impulse response in $\mathscr{P}_{\rho, n}$ ($n \ge 1$, $\rho \in (0, 1)$) is internally
positive ($\mathscr{P}_{\rho, n} \subseteq \mathscr{P}$). -/
theorem nupPosSet_subset_intPosSet {ρ : ℝ} {n : ℕ} (hn : 0 < n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    nupPosSet ρ n ⊆ intPosSet := by
  intro g hg
  rw [mem_nupPosSet_iff, mem_extPosFiniteRankSet_iff] at hg
  obtain ⟨⟨hg_ext, hg_fhr⟩, f, hf_mem, h, _, hh_lim, rfl⟩ := hg
  rw [mem_intPosSet_iff]
  have hgnonneg : ∀ t : ℕ, 0 ≤ (f + h) t := (mem_extPosSet_iff_nonneg.mp hg_ext).2
  have hf_fhr := hasFiniteHankelRank_of_mem_nupDomModeSet hf_mem
  have hh_fhr : PositiveSystem.HasFiniteHankelRank h := by
    rw [show h = (f + h) - f by ext t; simp]; exact hg_fhr.sub hf_fhr
  obtain ⟨a, aVec, ha, rfl⟩ := (mem_nupDomModeSet_iff_exists_params hn hρ0 hρ1).mp hf_mem
  obtain ⟨m, B, b, c, hB, hh_succ⟩ := exists_scaled_decay_realization hh_fhr hρ0 hh_lim
  let Q : Polynomial ℝ := nupPoly n a aVec
  have hQ_deg : Q.natDegree = n - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact fun k hk ↦ nupPoly_coeff_ge hn a aVec (by omega)
    · refine Polynomial.le_natDegree_of_ne_zero ?_; rw [nupPoly_coeff_top]; exact ha.ne'
  have hlead : 0 < Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ_deg, nupPoly_coeff_top]; exact ha
  refine PositiveSystem.isInternallyPositive_of_polyDominantPole hρ0 hρ1 Q hlead B b c hB
    hgnonneg fun t ↦ ?_
  change nupDominantMode ρ n a aVec (t + 1) + h (t + 1) = _
  rw [nupDominantMode_eq_nupPoly_eval, hh_succ t]

/-- Every impulse response in $\mathscr{P}_{(0,1), n}$ ($n \ge 1$) is internally positive. -/
theorem unionNupPosSet_subset_intPosSet {n : ℕ} (hn : 0 < n) :
    unionNupPosSet n ⊆ intPosSet := by
  intro g hg; obtain ⟨ρ, ⟨hρ0, hρ1⟩, hgρ⟩ := mem_unionNupPosSet_iff.mp hg
  exact nupPosSet_subset_intPosSet hn hρ0 hρ1 hgρ

/-- At multiplicity $n = 1$ and $\rho \in (0, 1)$, the non-simple dominant-pole cone
$\mathscr{P}_{\rho, 1}$ coincides with the simple dominant-pole cone $\mathscr{P}_\rho$. -/
theorem nupPosSet_one_eq_simpleDomPoleSet {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    nupPosSet ρ 1 = simpleDomPoleSet ρ := by
  ext g; rw [mem_nupPosSet_iff, mem_extPosFiniteRankSet_iff, mem_simpleDomPoleSet_iff]
  constructor
  · rintro ⟨⟨hg_ext, hg_fhr⟩, f, hf_mem, h, _, hh_lim, rfl⟩
    obtain ⟨hg_l1, hg_nn⟩ := mem_extPosSet_iff_nonneg.mp hg_ext
    obtain ⟨a, aVec, ha, rfl⟩ :=
      (mem_nupDomModeSet_iff_exists_params zero_lt_one hρ0 hρ1).mp hf_mem
    refine ⟨hg_l1, hg_nn, hg_fhr, a, ha, ?_⟩
    have hlim_add : Filter.Tendsto (fun t : ℕ ↦ a + h t / ρ ^ t) Filter.atTop (nhds (a + 0)) :=
      tendsto_const_nhds.add hh_lim
    rw [add_zero] at hlim_add; refine hlim_add.congr fun t ↦ ?_
    have hmode : nupDominantMode ρ 1 a aVec t = a * ρ ^ t := by simp [nupDominantMode_apply]
    change a + h t / ρ ^ t = (nupDominantMode ρ 1 a aVec t + h t) / ρ ^ t
    rw [hmode, add_div, mul_div_cancel_right₀ a (pow_ne_zero t hρ0.ne')]
  · rintro ⟨hg_l1, hg_nn, hg_fhr, a, ha, hg_lim⟩
    let f : ℕ → ℝ := nupDominantMode ρ 1 a 0
    have hf_mem : f ∈ nupDomModeSet ρ 1 :=
      (mem_nupDomModeSet_iff_exists_params zero_lt_one hρ0 hρ1).mpr ⟨a, 0, ha, rfl⟩
    let h : ℕ → ℝ := fun t ↦ g t - f t
    have hh_lim : Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t - a) Filter.atTop (nhds (a - a)) :=
        hg_lim.sub tendsto_const_nhds
      rw [sub_self] at hsub; refine hsub.congr fun t ↦ ?_
      have hf_t : f t = a * ρ ^ t := by simp [f, nupDominantMode_apply]
      dsimp only [h]; rw [hf_t, sub_div, mul_div_cancel_right₀ a (pow_ne_zero t hρ0.ne')]
    refine ⟨⟨mem_extPosSet_iff_nonneg.mpr ⟨hg_l1, hg_nn⟩, hg_fhr⟩, f, hf_mem, h,
      hg_l1.sub hf_mem.1, hh_lim, ?_⟩; ext t; simp [h]

/-! ### 3. Infinite-Dimensional and Finite-Dimensional NUP Optimization Programs -/

/-- Empirical squared-error loss $\mathcal{E}_{\rho, n}(a, \mathbf{a}, h)$ for non-simple unique
dominant pole identification. -/
noncomputable def nupEmpiricalLoss {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n_D,
    (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n a aVec) -
      PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2

theorem nupEmpiricalLoss_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : ℕ → ℝ) :
    nupEmpiricalLoss D ρ n a aVec h =
      ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n a aVec) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

@[simp]
lemma nupEmpiricalLoss_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : ℕ → ℝ) :
    nupEmpiricalLoss D ρ n a aVec h =
      ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n a aVec) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) h) ^ 2 := by rfl

/-- Regularized objective $\mathcal{E}_{\rho, n}(a, \mathbf{a}, h) + \lambda \|h\|_H^2 +
\varepsilon \|\mathbf{a}\|_2^2$ for non-simple unique dominant pole identification. -/
noncomputable def nupRegObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : H) : ℝ :=
  nupEmpiricalLoss D ρ n a aVec h + lam * ‖h‖ ^ 2 + eps * ∑ j : Fin (n - 1), (aVec j) ^ 2

theorem nupRegObjective_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : H) :
    nupRegObjective D ρ n lam eps a aVec h =
      nupEmpiricalLoss D ρ n a aVec h + lam * ‖h‖ ^ 2 +
        eps * ∑ j : Fin (n - 1), (aVec j) ^ 2 := by rfl

@[simp]
lemma nupRegObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (lam eps : ℝ)
    (a : ℝ) (aVec : Fin (n - 1) → ℝ) (h : H) :
    nupRegObjective D ρ n lam eps a aVec h =
      nupEmpiricalLoss D ρ n a aVec h + lam * ‖h‖ ^ 2 +
        eps * ∑ j : Fin (n - 1), (aVec j) ^ 2 := by rfl

/-- Infinite-horizon positivity constraint set for the NUP identification problem. -/
def nupAllPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) : Set (ℝ × (Fin (n - 1) → ℝ) × H) :=
  {v | (∀ t : ℕ, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1}

theorem nupAllPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) :
    nupAllPositivitySet (H := H) ρ n a_min =
      {v | (∀ t : ℕ, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1} := by rfl

@[simp]
lemma mem_nupAllPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ : ℝ} {n : ℕ} {a_min : ℝ} {v : ℝ × (Fin (n - 1) → ℝ) × H} :
    v ∈ nupAllPositivitySet ρ n a_min ↔
      (∀ t : ℕ, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1 := by rfl

/-- Truncated horizon-$m$ positivity constraint set for the NUP identification problem. -/
def nupTruncPositivitySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) (m : ℕ) :
    Set (ℝ × (Fin (n - 1) → ℝ) × H) :=
  {v | (∀ t ≤ m, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1}

theorem nupTruncPositivitySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (ρ : ℝ) (n : ℕ) (a_min : ℝ) (m : ℕ) :
    nupTruncPositivitySet (H := H) ρ n a_min m =
      {v | (∀ t ≤ m, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1} := by rfl

@[simp]
lemma mem_nupTruncPositivitySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {ρ : ℝ} {n : ℕ} {a_min : ℝ} {m : ℕ} {v : ℝ × (Fin (n - 1) → ℝ) × H} :
    v ∈ nupTruncPositivitySet ρ n a_min m ↔
      (∀ t ≤ m, 0 ≤ v.2.2 t + nupDominantMode ρ n v.1 v.2.1 t) ∧ a_min ≤ v.1 := by rfl

/-- Exact extended-real finite-Hankel-rank NUP identification objective. -/
noncomputable def J_F_NUP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (v : ℝ × (Fin (n - 1) → ℝ) × H) : WithTop ℝ :=
  (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (nupAllPositivitySet ρ n a_min) v +
    indicatorWithTop (finiteRankSubspaceSet H) v.2.2

theorem J_F_NUP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) (a_min lam eps : ℝ)
    (v : ℝ × (Fin (n - 1) → ℝ) × H) :
    J_F_NUP D ρ n a_min lam eps v =
      (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (nupAllPositivitySet ρ n a_min) v +
        indicatorWithTop (finiteRankSubspaceSet H) v.2.2 := by rfl

@[simp]
lemma J_F_NUP_lt_top_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} {D : IdentificationData n_D} {ρ : ℝ} {n : ℕ}
    {a_min lam eps : ℝ} {v : ℝ × (Fin (n - 1) → ℝ) × H} :
    J_F_NUP D ρ n a_min lam eps v < ⊤ ↔
      v ∈ nupAllPositivitySet ρ n a_min ∧ v.2.2 ∈ finiteRankSubspaceSet H := by
  rw [J_F_NUP_def, WithTop.add_lt_top, WithTop.add_lt_top]
  simp only [WithTop.coe_lt_top, true_and, indicatorWithTop_lt_top_iff]

/-- Relaxed infinite-horizon extended-real NUP objective dropping the Hankel-rank indicator. -/
noncomputable def J_inf_NUP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (v : ℝ × (Fin (n - 1) → ℝ) × H) : WithTop ℝ :=
  (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (nupAllPositivitySet ρ n a_min) v

theorem J_inf_NUP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (v : ℝ × (Fin (n - 1) → ℝ) × H) :
    J_inf_NUP D ρ n a_min lam eps v =
      (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (nupAllPositivitySet ρ n a_min) v := by rfl

@[simp]
lemma J_inf_NUP_lt_top_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} {D : IdentificationData n_D} {ρ : ℝ} {n : ℕ}
    {a_min lam eps : ℝ} {v : ℝ × (Fin (n - 1) → ℝ) × H} :
    J_inf_NUP D ρ n a_min lam eps v < ⊤ ↔ v ∈ nupAllPositivitySet ρ n a_min := by
  rw [J_inf_NUP_def, WithTop.add_lt_top]
  simp only [WithTop.coe_lt_top, true_and, indicatorWithTop_lt_top_iff]

/-- Truncated finite-horizon extended-real NUP objective at horizon $m \in \mathbb{N}$. -/
noncomputable def J_trunc_NUP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (m : ℕ) (v : ℝ × (Fin (n - 1) → ℝ) × H) : WithTop ℝ :=
  (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
    indicatorWithTop (nupTruncPositivitySet ρ n a_min m) v

theorem J_trunc_NUP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (a_min lam eps : ℝ) (m : ℕ) (v : ℝ × (Fin (n - 1) → ℝ) × H) :
    J_trunc_NUP D ρ n a_min lam eps m v =
      (nupRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 : WithTop ℝ) +
        indicatorWithTop (nupTruncPositivitySet ρ n a_min m) v := by rfl

@[simp]
lemma J_trunc_NUP_lt_top_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} {D : IdentificationData n_D} {ρ : ℝ} {n : ℕ}
    {a_min lam eps : ℝ} {m : ℕ} {v : ℝ × (Fin (n - 1) → ℝ) × H} :
    J_trunc_NUP D ρ n a_min lam eps m v < ⊤ ↔ v ∈ nupTruncPositivitySet ρ n a_min m := by
  rw [J_trunc_NUP_def, WithTop.add_lt_top]
  simp only [WithTop.coe_lt_top, true_and, indicatorWithTop_lt_top_iff]

/-- Causal polynomial-mode readout matrix $B \in \mathbb{R}^{n_{\mathscr{D}} \times n}$ with
entries $B_{i, j} = L_{t_i}^u(f_{\rho, j})$. -/
noncomputable def matB_NUP {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    Matrix (Fin n_D) (Fin n) ℝ :=
  Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ j.1)

theorem matB_NUP_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    matB_NUP D ρ n =
      Matrix.of fun i j ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ j.1) := by rfl

@[simp]
lemma matB_NUP_apply {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ)
    (i : Fin n_D) (j : Fin n) :
    matB_NUP D ρ n i j = PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ j.1) := by rfl

/-- Truncated polynomial-mode evaluation matrix $C \in \mathbb{R}^{(m + 1) \times n}$ with entries
$C_{i, j} = i^j \rho^i$ ($0 \le i \le m$, $0 \le j < n$). -/
def matC_NUP (ρ : ℝ) (m n : ℕ) : Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (i.1 : ℝ) ^ j.1 * ρ ^ i.1

theorem matC_NUP_def (ρ : ℝ) (m n : ℕ) :
    matC_NUP ρ m n = Matrix.of fun i j ↦ (i.1 : ℝ) ^ j.1 * ρ ^ i.1 := by rfl

@[simp]
lemma matC_NUP_apply (ρ : ℝ) (m n : ℕ) (i : Fin (m + 1)) (j : Fin n) :
    matC_NUP ρ m n i j = (i.1 : ℝ) ^ j.1 * ρ ^ i.1 := by rfl

/-- Stacked dominant-mode parameter vector $\begin{bmatrix} \mathbf{a} \\ a \end{bmatrix} \in
\mathbb{R}^n$ concatenating $\mathbf{a} \in \mathbb{R}^{n - 1}$ and $a \in \mathbb{R}$. -/
def joinNUPParams {n : ℕ} (aVec : Fin (n - 1) → ℝ) (a : ℝ) : Fin n → ℝ :=
  fun j ↦ if h : j.1 < n - 1 then aVec ⟨j.1, h⟩ else a

theorem joinNUPParams_def {n : ℕ} (aVec : Fin (n - 1) → ℝ) (a : ℝ) :
    joinNUPParams aVec a = fun j ↦ if h : j.1 < n - 1 then aVec ⟨j.1, h⟩ else a := by rfl

@[simp]
lemma joinNUPParams_apply {n : ℕ} (aVec : Fin (n - 1) → ℝ) (a : ℝ) (j : Fin n) :
    joinNUPParams aVec a j = if h : j.1 < n - 1 then aVec ⟨j.1, h⟩ else a := by rfl

theorem sum_joinNUPParams {n : ℕ} (hn : 0 < n) (aVec : Fin (n - 1) → ℝ) (a : ℝ)
    (g : ℕ → ℝ) :
    (∑ j : Fin n, g j.1 * joinNUPParams aVec a j) =
      a * g (n - 1) + ∑ j : Fin (n - 1), aVec j * g j.1 := by
  let jTop : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jTop)]
  congr 1
  · simp [jTop, mul_comm]
  · refine Finset.sum_bij (fun j hj ↦ (⟨j.1, ?_⟩ : Fin (n - 1))) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩) (fun j hj ↦ ?_)
    · have hne_val : j.1 ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv); omega
    · refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have hv := congrArg Fin.val h; dsimp [jTop] at hv; omega
    · have hlt : j.1 < n - 1 := by
        have hne_val : j.1 ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv); omega
      simp [hlt, mul_comm]

theorem matB_NUP_mulVec_join {n_D n : ℕ} (hn : 0 < n) (D : IdentificationData n_D)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) (ρ a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (i : Fin n_D) :
    (matB_NUP D ρ n *ᵥ joinNUPParams aVec a) i =
      PositiveSystem.causalReadoutSeq D.u (D.t i) (nupDominantMode ρ n a aVec) := by
  have hu2 := (vanishesBefore_iff.mp hu).2
  rw [Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply, matB_NUP_apply]
  rw [sum_joinNUPParams hn aVec a
    (fun k ↦ PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ k)),
    PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu2 (D.t i)]
  simp_rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu2 (D.t i), Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nupDominantMode_apply, add_mul, Finset.sum_mul]; ring_nf

theorem matC_NUP_mulVec_join {m n : ℕ} (hn : 0 < n) (ρ a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (s : Fin (m + 1)) :
    (matC_NUP ρ m n *ᵥ joinNUPParams aVec a) s = nupDominantMode ρ n a aVec s.1 := by
  rw [Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply, matC_NUP_apply]
  rw [sum_joinNUPParams hn aVec a (fun k ↦ (s.1 : ℝ) ^ k * ρ ^ s.1), nupDominantMode_apply]
  simp [polyMode_apply]

/-- Objective function $\|y - B [\mathbf{a}; a] - [O\ L] x\|_2^2 + \lambda x^\top
\begin{bmatrix} O & L \\ L^\top & K \end{bmatrix} x + \varepsilon \|\mathbf{a}\|_2^2$ of the
finite-dimensional NUP convex quadratic program. -/
noncomputable def nupQPObjective {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (ρ : ℝ) (n : ℕ) (lam eps : ℝ) (m : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) : ℝ :=
  (∑ i : Fin n_D,
      (vecY D i - (matB_NUP D ρ n *ᵥ joinNUPParams aVec a) i -
        (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
    lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
    eps * ∑ j : Fin (n - 1), (aVec j) ^ 2

theorem nupQPObjective_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D) (ρ : ℝ)
    (n : ℕ) (lam eps : ℝ) (m : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    nupQPObjective K D ρ n lam eps m a aVec x =
      (∑ i : Fin n_D,
          (vecY D i - (matB_NUP D ρ n *ᵥ joinNUPParams aVec a) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
        eps * ∑ j : Fin (n - 1), (aVec j) ^ 2 := by rfl

@[simp]
lemma nupQPObjective_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D) (ρ : ℝ)
    (n : ℕ) (lam eps : ℝ) (m : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    nupQPObjective K D ρ n lam eps m a aVec x =
      (∑ i : Fin n_D,
          (vecY D i - (matB_NUP D ρ n *ᵥ joinNUPParams aVec a) i -
            (qpPredMatrix K D.u D.t m *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t m *ᵥ x) +
        eps * ∑ j : Fin (n - 1), (aVec j) ^ 2 := by rfl

/-- Feasibility predicate $[L^\top\ K] x + C [\mathbf{a}; a] \ge 0$ and $a \ge a_{\min}$ of the
finite-dimensional NUP convex quadratic program. -/
def IsNUPQPFeasible {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (ρ : ℝ)
    (n : ℕ) (a_min : ℝ) (m : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) : Prop :=
  (∀ s : Fin (m + 1),
      0 ≤ (qpPosMatrix K u t m *ᵥ x) s + (matC_NUP ρ m n *ᵥ joinNUPParams aVec a) s) ∧
    a_min ≤ a

theorem isNUPQPFeasible_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (ρ : ℝ)
    (n : ℕ) (a_min : ℝ) (m : ℕ) (a : ℝ) (aVec : Fin (n - 1) → ℝ)
    (x : Fin (n_D + (m + 1)) → ℝ) :
    IsNUPQPFeasible K u t ρ n a_min m a aVec x =
      ((∀ s : Fin (m + 1),
          0 ≤ (qpPosMatrix K u t m *ᵥ x) s + (matC_NUP ρ m n *ᵥ joinNUPParams aVec a) s) ∧
        a_min ≤ a) := by rfl

@[simp]
lemma isNUPQPFeasible_iff {n_D : ℕ} {K : ℕ → ℕ → ℝ} {u : ℤ → ℝ} {t : Fin n_D → ℤ} {ρ : ℝ}
    {n : ℕ} {a_min : ℝ} {m : ℕ} {a : ℝ} {aVec : Fin (n - 1) → ℝ}
    {x : Fin (n_D + (m + 1)) → ℝ} :
    IsNUPQPFeasible K u t ρ n a_min m a aVec x ↔
      (∀ s : Fin (m + 1),
          0 ≤ (qpPosMatrix K u t m *ᵥ x) s + (matC_NUP ρ m n *ᵥ joinNUPParams aVec a) s) ∧
        a_min ≤ a := by rfl

/-- Repaired top polynomial-mode excitation condition requiring
$L_{t_i}^u(f_{\rho, n - 1}) \ne 0$ at some sampled instant $t_i$, ensuring coercivity and strict
convexity with respect to the unpenalized top coefficient $a$ for $n \ge 2$ and reducing to
`DomPoleExciting D ρ` when $n = 1$. -/
def TopPolyModeExciting {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) : Prop :=
  ∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ (n - 1)) ≠ 0

theorem topPolyModeExciting_def {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) (n : ℕ) :
    TopPolyModeExciting D ρ n =
      (∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ (n - 1)) ≠ 0) := by
  rfl

@[simp]
lemma topPolyModeExciting_iff {n_D : ℕ} {D : IdentificationData n_D} {ρ : ℝ} {n : ℕ} :
    TopPolyModeExciting D ρ n ↔
      ∃ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (polyMode ρ (n - 1)) ≠ 0 := by
  rfl

theorem topPolyModeExciting_one_iff {n_D : ℕ} (D : IdentificationData n_D) (ρ : ℝ) :
    TopPolyModeExciting D ρ 1 ↔ DomPoleExciting D ρ := by
  simp [topPolyModeExciting_iff, domPoleExciting_iff]

end Papers.arxiv_2111_00407
