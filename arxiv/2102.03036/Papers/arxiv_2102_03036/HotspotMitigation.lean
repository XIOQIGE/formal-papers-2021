module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin
   Huang, "Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation",
   arXiv:2102.03036 (v1), https://arxiv.org/abs/2102.03036. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2102_03036.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Hotspot Mitigation Case: Problem `(P4)`, Lemma 1, and Proposition 2

Hotspot-mitigation problem `(P4)`, continuous relaxation, one-sided optimal loads `J_n` and
`J_n'`, unimodality (`Lemma 1` / `\label{pro7}`), and Properties 1–4 + strict concavity on
`[0, J_n]` (`Proposition 2` / `\label{pro3}`) from Sec 4.1 & Appendix B of `arXiv:2102.03036v1`
under standard Lean axioms.

## Source correspondence
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 4.1
(`\eqref{eqn:multi1}`–`\eqref{eqn:multi4}`, `\label{pro3}`), App. B (`\label{pro7}`,
`\eqref{eqn:k1k2}`). Note `\eqref{eqn:multi1}` has a display typo `\sum_{n\in\mathcal{N}}`
while line 521 and `\eqref{eqn:multi4}`, `\eqref{eqn:multi2}`, `\eqref{eqn:k1k2}` sum over
`\mathcal{N}^+` (`Fin (N + 1)`).
-/

public section

namespace Papers.arxiv_2102_03036

open Finset

/-! ### 1. Problem `(P4)` and Its Continuous Relaxation -/

/-- Single-BS utility term `R_n(y_n) = y_n / (1/r_n + (1 + d_n)^(y_n - 1) / f_n) - λ y_n c_n`. -/
noncomputable def hotspotTerm (r f d lam c u : ℝ) : ℝ :=
  u / (1 / r + (1 + d) ^ (u - 1) / f) - lam * u * c
theorem hotspotTerm_def : hotspotTerm =
    fun r f d lam c u ↦ u / (1 / r + (1 + d) ^ (u - 1) / f) - lam * u * c := by rfl
@[simp, grind =] theorem hotspotTerm_apply (r f d lam c u : ℝ) :
    hotspotTerm r f d lam c u = u / (r⁻¹ + (1 + d) ^ (u - 1) / f) - lam * u * c := by
  simp [hotspotTerm]

/-- Sum utility objective `R(y)` of Problem `(P4)` over `Fin (N + 1)` (`𝒩⁺`). -/
noncomputable def hotspotObj {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y : Fin (N + 1) → ℝ) : ℝ :=
  ∑ n : Fin (N + 1), hotspotTerm (r n) (f n) (d n) lam (c n) (y n)
theorem hotspotObj_def {N : ℕ} : hotspotObj (N := N) =
    fun r f d lam c y ↦ ∑ n, hotspotTerm (r n) (f n) (d n) lam (c n) (y n) := by rfl
@[simp, grind =] theorem hotspotObj_apply {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y : Fin (N + 1) → ℝ) :
    hotspotObj r f d lam c y = ∑ n, hotspotTerm (r n) (f n) (d n) lam (c n) (y n) := by rfl

/-- Uniform hotspot reduction: `(P1)`'s objective equals `hotspotObj` at `y_n = ∑ k, x_{k,n}`. -/
theorem p1Obj_eq_hotspotObj {K N : ℕ} {ω : Fin K → ℝ} {r' f' : Fin K → Fin (N + 1) → ℝ}
    {r f d : Fin (N + 1) → ℝ} {lam : ℝ} {x0 : Fin K → Fin (N + 1) → ℝ}
    {c' : Fin K → Fin (N + 1) → Fin (N + 1) → ℝ} {c : Fin (N + 1) → ℝ}
    {x : Fin K → Fin (N + 1) → ℝ} (hω : ∀ k, ω k = 1) (hr : ∀ k n, r' k n = r n)
    (hf : ∀ k n, f' k n = f n) (hx0 : ∀ k j, x0 k j = if j = 0 then 1 else 0)
    (hc : ∀ k n, c' k 0 n = c n) :
    p1Obj ω r' f' d lam x0 c' x = hotspotObj r f d lam c (fun n ↦ ∑ k, x k n) := by
  rw [p1Obj_apply, hotspotObj_apply]
  have h1 : ∑ k : Fin K, ω k * ∑ n : Fin (N + 1),
        x k n * ((r' k n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f' k n)⁻¹ =
      ∑ n : Fin (N + 1), (∑ k, x k n) / ((r n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f n) := by
    calc _ = ∑ k : Fin K, ∑ n : Fin (N + 1),
          x k n * ((r n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f n)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hω k, one_mul]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hr k n, hf k n]
      _ = ∑ n : Fin (N + 1), ∑ k : Fin K,
          x k n * ((r n)⁻¹ + (1 + d n) ^ ((∑ k', x k' n) - 1) / f n)⁻¹ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have h2 : lam * ∑ k : Fin K, ∑ n : Fin (N + 1), ∑ j : Fin (N + 1), x0 k j * x k n * c' k j n =
      ∑ n : Fin (N + 1), lam * (∑ k, x k n) * c n := by
    have hj : ∀ k n, ∑ j : Fin (N + 1), x0 k j * x k n * c' k j n = x k n * c n := fun k n ↦ by
      have heq : (fun j : Fin (N + 1) ↦ x0 k j * x k n * c' k j n) =
          fun j ↦ if j = 0 then x k n * c n else 0 := by
        ext j; rw [hx0 k j]; split_ifs with h
        · subst h; simp [hc k n]
        · simp
      rw [heq, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ 0) h]
    simp_rw [hj]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul, mul_assoc]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [hotspotTerm_apply]

/-- Integer feasible set of Problem `(P4)`. -/
def hotspotIntFeasSet {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℕ) : Set (Fin (N + 1) → ℤ) :=
  {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ)}
theorem hotspotIntFeasSet_def {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℕ) : hotspotIntFeasSet M K =
    {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ)} := by rfl
@[simp, grind =] theorem mem_hotspotIntFeasSet_iff {N : ℕ} {M : Fin (N + 1) → ℕ} {K : ℕ}
    {y : Fin (N + 1) → ℤ} :
    y ∈ hotspotIntFeasSet M K ↔ (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℤ)) ∧ ∑ n, y n = (K : ℤ) := Iff.rfl

/-- Continuous-relaxation feasible set `𝒢` of Problem `(P4)`. -/
def hotspotRelaxedFeasSet {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) : Set (Fin (N + 1) → ℝ) :=
  {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℝ)) ∧ ∑ n, y n = K}
theorem hotspotRelaxedFeasSet_def {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) :
    hotspotRelaxedFeasSet M K = {y | (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℝ)) ∧ ∑ n, y n = K} := by rfl
@[simp, grind =] theorem mem_hotspotRelaxedFeasSet_iff {N : ℕ} {M : Fin (N + 1) → ℕ} {K : ℝ}
    {y : Fin (N + 1) → ℝ} :
    y ∈ hotspotRelaxedFeasSet M K ↔ (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℝ)) ∧ ∑ n, y n = K := Iff.rfl

theorem sum_col_mem_hotspotRelaxedFeasSet_of_isP1Feasible {K N : ℕ} {M : Fin (N + 1) → ℕ}
    {x : Fin K → Fin (N + 1) → ℝ} (hx : IsP1Feasible M x) :
    (fun n ↦ ∑ k, x k n) ∈ hotspotRelaxedFeasSet M (K : ℝ) := by
  rcases isP1Feasible_iff.mp hx with ⟨hrow, hcol, hbin⟩
  exact ⟨fun n ↦ ⟨Finset.sum_nonneg fun k _ ↦ by rcases hbin k n with h | h <;> linarith,
    hcol n⟩, by rw [Finset.sum_comm]; simp [hrow]⟩

theorem convex_hotspotRelaxedFeasSet {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) :
    Convex ℝ (hotspotRelaxedFeasSet M K) := by
  rintro y₁ ⟨hy₁, hs₁⟩ y₂ ⟨hy₂, hs₂⟩ a b ha hb hab
  refine ⟨fun n ↦ ⟨add_nonneg (mul_nonneg ha (hy₁ n).1) (mul_nonneg hb (hy₂ n).1), ?_⟩, ?_⟩
  · change a * y₁ n + b * y₂ n ≤ (M n : ℝ); nlinarith [(hy₁ n).2, (hy₂ n).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hs₁, hs₂]
    calc a * K + b * K = (a + b) * K := by ring
      _ = K := by rw [hab, one_mul]

theorem isClosed_hotspotRelaxedFeasSet {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) :
    IsClosed (hotspotRelaxedFeasSet M K) := by
  rw [show hotspotRelaxedFeasSet M K =
      (⋂ n : Fin (N + 1), {y : Fin (N + 1) → ℝ | 0 ≤ y n}) ∩
      (⋂ n : Fin (N + 1), {y : Fin (N + 1) → ℝ | y n ≤ (M n : ℝ)}) ∩
      {y : Fin (N + 1) → ℝ | ∑ n, y n = K} by
    ext y; simp only [mem_hotspotRelaxedFeasSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, forall_and]]
  exact ((isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_hotspotRelaxedFeasSet {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) :
    IsCompact (hotspotRelaxedFeasSet M K) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_hotspotRelaxedFeasSet M K) fun _ hy n _ ↦ hy.1 n

theorem hotspotRelaxedFeasSet_nonempty_iff {N : ℕ} (M : Fin (N + 1) → ℕ) (K : ℝ) :
    (hotspotRelaxedFeasSet M K).Nonempty ↔ 0 ≤ K ∧ K ≤ ∑ n, (M n : ℝ) := by
  refine ⟨fun ⟨y, hyb, hsum⟩ ↦ ⟨hsum ▸ Finset.sum_nonneg fun n _ ↦ (hyb n).1,
      hsum ▸ Finset.sum_le_sum fun n _ ↦ (hyb n).2⟩, fun ⟨hK0, hKM⟩ ↦ ?_⟩
  by_cases hS : ∑ n : Fin (N + 1), (M n : ℝ) = 0
  · exact ⟨0, fun n ↦ ⟨le_rfl, Nat.cast_nonneg _⟩, by simp [le_antisymm (hKM.trans hS.le) hK0]⟩
  · have hSpos : 0 < ∑ n : Fin (N + 1), (M n : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun n _ ↦ Nat.cast_nonneg _) (Ne.symm hS)
    let t := K / ∑ n, (M n : ℝ)
    refine ⟨fun n ↦ t * (M n : ℝ), fun n ↦ ⟨mul_nonneg (div_nonneg hK0 hSpos.le)
      (Nat.cast_nonneg _), ?_⟩, by rw [← Finset.mul_sum]; exact div_mul_cancel₀ K hSpos.ne'⟩
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hSpos).mpr hKM) (Nat.cast_nonneg (M n))

theorem continuous_hotspotTerm {r f d : ℝ} (lam c : ℝ) (hr : 0 < r) (hf : 0 < f) (hd : 0 < d) :
    Continuous (hotspotTerm r f d lam c) := by
  simp only [hotspotTerm_def]
  refine Continuous.sub (Continuous.div continuous_id (Continuous.add continuous_const
    (Continuous.div_const (Continuous.rpow continuous_const (by fun_prop) fun _ ↦
      Or.inl (by linarith)) f)) fun u ↦ ne_of_gt (add_pos
      (one_div_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf))) (by fun_prop)

theorem continuous_hotspotObj {N : ℕ} {r f d : Fin (N + 1) → ℝ} (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) :
    Continuous (hotspotObj r f d lam c) := by
  simp only [hotspotObj_def]
  have hterm : ∀ n : Fin (N + 1),
      Continuous fun y : Fin (N + 1) → ℝ ↦ hotspotTerm (r n) (f n) (d n) lam (c n) (y n) :=
    fun n ↦ (continuous_hotspotTerm lam (c n) (hr n) (hf n) (hd n)).comp (continuous_apply n)
  fun_prop

theorem exists_isMaxOn_hotspotRelaxed {N : ℕ} {r f d : Fin (N + 1) → ℝ} (lam : ℝ)
    (c : Fin (N + 1) → ℝ) {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hK0 : 0 ≤ K) (hKM : K ≤ ∑ n, (M n : ℝ)) :
    ∃ y ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) y :=
  (isCompact_hotspotRelaxedFeasSet M K).exists_isMaxOn
    ((hotspotRelaxedFeasSet_nonempty_iff M K).mpr ⟨hK0, hKM⟩)
    (continuous_hotspotObj lam c hr hf hd).continuousOn

/-- Optimal value `R(K)` of the continuous relaxation of `(P4)`. -/
noncomputable def hotspotOptVal {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) (K : ℝ) : ℝ :=
  sSup (hotspotObj r f d lam c '' hotspotRelaxedFeasSet M K)
theorem hotspotOptVal_def {N : ℕ} : hotspotOptVal (N := N) =
    fun r f d lam c M K ↦ sSup (hotspotObj r f d lam c '' hotspotRelaxedFeasSet M K) := by rfl
@[simp, grind =] theorem hotspotOptVal_apply {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) (K : ℝ) : hotspotOptVal r f d lam c M K =
      sSup (hotspotObj r f d lam c '' hotspotRelaxedFeasSet M K) := by rfl

theorem hotspotObj_eq_hotspotOptVal_of_isMaxOn {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} {y : Fin (N + 1) → ℝ}
    (hy : y ∈ hotspotRelaxedFeasSet M K)
    (hmax : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) y) :
    hotspotObj r f d lam c y = hotspotOptVal r f d lam c M K := by
  rw [hotspotOptVal_apply]
  exact le_antisymm (le_csSup ⟨hotspotObj r f d lam c y, fun _ ⟨_, hz, h⟩ ↦ h ▸ hmax hz⟩
    ⟨y, hy, rfl⟩) (csSup_le ⟨_, y, hy, rfl⟩ fun _ ⟨_, hz, h⟩ ↦ h ▸ hmax hz)

theorem hotspotObj_le_hotspotOptVal {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} {y : Fin (N + 1) → ℝ}
    (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n)
    (hy : y ∈ hotspotRelaxedFeasSet M K) :
    hotspotObj r f d lam c y ≤ hotspotOptVal r f d lam c M K :=
  le_csSup ((isCompact_hotspotRelaxedFeasSet M K).image
    (continuous_hotspotObj lam c hr hf hd)).bddAbove ⟨y, hy, rfl⟩

theorem exists_eq_hotspotOptVal {N : ℕ} {r f d : Fin (N + 1) → ℝ} (lam : ℝ)
    (c : Fin (N + 1) → ℝ) {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hK0 : 0 ≤ K) (hKM : K ≤ ∑ n, (M n : ℝ)) :
    ∃ y ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) y ∧
      hotspotObj r f d lam c y = hotspotOptVal r f d lam c M K :=
  let ⟨y, hy, hmax⟩ := exists_isMaxOn_hotspotRelaxed lam c hr hf hd hK0 hKM
  ⟨y, hy, hmax, hotspotObj_eq_hotspotOptVal_of_isMaxOn hy hmax⟩

/-! ### 2. Derivatives, Root `J_n'`, One-Sided Optimum `J_n`, and Lemma 1 (`\label{pro7}`) -/

/-- Denominator `D_n(u) = 1/r_n + (1 + d_n)^(u - 1) / f_n` of the offloading rate. -/
noncomputable def hotspotDenom (r f d u : ℝ) : ℝ := 1 / r + (1 + d) ^ (u - 1) / f
theorem hotspotDenom_def : hotspotDenom = fun r f d u ↦ 1 / r + (1 + d) ^ (u - 1) / f := by rfl
@[simp, grind =] theorem hotspotDenom_apply (r f d u : ℝ) :
    hotspotDenom r f d u = r⁻¹ + (1 + d) ^ (u - 1) / f := by simp [hotspotDenom]

theorem hotspotDenom_pos {r f d : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d) (u : ℝ) :
    0 < hotspotDenom r f d u := by
  rw [hotspotDenom_apply]
  exact add_pos (inv_pos.mpr hr) (div_pos (Real.rpow_pos_of_pos (by linarith) _) hf)

theorem hotspotDenom_zero (r f d : ℝ) : hotspotDenom r f d 0 = 1 / r + 1 / (f * (1 + d)) := by
  rw [hotspotDenom_apply, zero_sub, Real.rpow_neg_one, one_div, one_div, div_eq_mul_inv, mul_inv,
    mul_comm f⁻¹]

/-- Numerator function `g(u) = 1/r + ((1 + d)^(u - 1) / f) * (1 - u * log (1 + d))`. -/
noncomputable def hotspotNumDeriv (r f d u : ℝ) : ℝ :=
  1 / r + ((1 + d) ^ (u - 1) / f) * (1 - u * Real.log (1 + d))
theorem hotspotNumDeriv_def : hotspotNumDeriv =
    fun r f d u ↦ 1 / r + ((1 + d) ^ (u - 1) / f) * (1 - u * Real.log (1 + d)) := by rfl
@[simp, grind =] theorem hotspotNumDeriv_apply (r f d u : ℝ) :
    hotspotNumDeriv r f d u = r⁻¹ + (1 + d) ^ (u - 1) / f * (1 - u * Real.log (1 + d)) := by
  simp [hotspotNumDeriv]

theorem hotspotNumDeriv_zero (r f d : ℝ) : hotspotNumDeriv r f d 0 = hotspotDenom r f d 0 := by
  simp [hotspotNumDeriv_apply, hotspotDenom_apply]

/-- Critical slope `g(u) / D(u)^2` appearing in the first derivative of `hotspotTerm`. -/
noncomputable def hotspotCritSlope (r f d u : ℝ) : ℝ :=
  hotspotNumDeriv r f d u / (hotspotDenom r f d u) ^ 2
theorem hotspotCritSlope_def : hotspotCritSlope =
    fun r f d u ↦ hotspotNumDeriv r f d u / (hotspotDenom r f d u) ^ 2 := by rfl
@[simp, grind =] theorem hotspotCritSlope_apply (r f d u : ℝ) :
    hotspotCritSlope r f d u = hotspotNumDeriv r f d u / (hotspotDenom r f d u) ^ 2 := by rfl

theorem hotspotCritSlope_zero {r f d : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d) :
    hotspotCritSlope r f d 0 = 1 / (1 / r + 1 / (f * (1 + d))) := by
  have hD := (hotspotDenom_pos hr hf hd 0).ne'
  rw [hotspotCritSlope_apply, hotspotNumDeriv_zero, sq, div_mul_eq_div_div, div_self hD,
    hotspotDenom_zero]

private theorem hasDerivAt_rpow_sub_one {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 + d) ^ (v - 1)) ((1 + d) ^ (u - 1) * Real.log (1 + d)) u := by
  simpa using (hasDerivAt_const u (1 + d)).rpow ((hasDerivAt_id u).sub_const 1) (by linarith)

private theorem hasDerivAt_hotspotDenom {r f d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (hotspotDenom r f d) (((1 + d) ^ (u - 1) / f) * Real.log (1 + d)) u := by
  simp only [hotspotDenom_def]
  simpa [div_mul_eq_mul_div] using ((hasDerivAt_rpow_sub_one hd u).div_const f).const_add (1 / r)

theorem hasDerivAt_hotspotTerm {r f d : ℝ} (lam c u : ℝ) (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) : HasDerivAt (hotspotTerm r f d lam c)
      (hotspotNumDeriv r f d u / (hotspotDenom r f d u) ^ 2 - lam * c) u := by
  have hq := (hasDerivAt_id u).div (hasDerivAt_hotspotDenom (r := r) (f := f) hd u)
    (hotspotDenom_pos hr hf hd u).ne'
  dsimp only [id_eq] at hq
  rw [show 1 * hotspotDenom r f d u - u * (((1 + d) ^ (u - 1) / f) * Real.log (1 + d)) =
      hotspotNumDeriv r f d u by simp only [hotspotDenom_apply, hotspotNumDeriv_apply]; ring] at hq
  have hl : HasDerivAt (fun v ↦ lam * v * c) (lam * c) u := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id u).const_mul lam).mul_const c
  rw [show hotspotTerm r f d lam c = fun v ↦ v / hotspotDenom r f d v - lam * v * c by
    ext v; simp [hotspotTerm_apply, hotspotDenom_apply]]
  exact hq.sub hl

theorem hasDerivAt_hotspotNumDeriv (r f : ℝ) {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (hotspotNumDeriv r f d)
      (-u * ((1 + d) ^ (u - 1) / f) * (Real.log (1 + d)) ^ 2) u := by
  have h1 := (hasDerivAt_rpow_sub_one hd u).div_const f
  have h2 := ((hasDerivAt_id u).mul_const (Real.log (1 + d))).const_sub (1 : ℝ)
  convert (h1.mul h2).const_add (1 / r) using 1
  · ext v; simp [hotspotNumDeriv_apply]
  · dsimp; ring

theorem hasDerivAt_hotspotTermDeriv {r f d : ℝ} (lam c u : ℝ) (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) :
    HasDerivAt (fun v ↦ hotspotNumDeriv r f d v / (hotspotDenom r f d v) ^ 2 - lam * c)
      ((-2 * hotspotNumDeriv r f d u * (1 + d) ^ (u - 1) * Real.log (1 + d)) /
          (f * (hotspotDenom r f d u) ^ 3) +
        (-u * (1 + d) ^ (u - 1) * (Real.log (1 + d)) ^ 2) /
          (f * (hotspotDenom r f d u) ^ 2)) u := by
  have hD2 : HasDerivAt (fun v ↦ (hotspotDenom r f d v) ^ 2)
      (2 * hotspotDenom r f d u * (((1 + d) ^ (u - 1) / f) * Real.log (1 + d))) u := by
    convert (hasDerivAt_hotspotDenom (r := r) (f := f) hd u).pow 2 using 1; ring
  have hDpos := hotspotDenom_pos hr hf hd u
  have hq := ((hasDerivAt_hotspotNumDeriv r f hd u).div hD2
    (pow_ne_zero 2 hDpos.ne')).sub_const (lam * c)
  convert hq using 1
  have hDn := hDpos.ne'; have hfn := hf.ne'; field_simp; ring

private theorem continuous_hotspotNumDeriv (r f : ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (hotspotNumDeriv r f d) := by
  simp only [hotspotNumDeriv_def]
  exact Continuous.add continuous_const (Continuous.mul (Continuous.div_const
    (Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl (by linarith)) f)
    (by fun_prop))

theorem strictAntiOn_hotspotNumDeriv (r : ℝ) {f d : ℝ} (hf : 0 < f) (hd : 0 < d) :
    StrictAntiOn (hotspotNumDeriv r f d) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_hotspotNumDeriv r f hd).continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_hotspotNumDeriv r f hd u).deriv]
  have hpos := mul_pos (mul_pos hu (div_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d)
    (u - 1)) hf)) (sq_pos_of_pos (Real.log_pos (by linarith : 1 < 1 + d)))
  linarith

private theorem exists_hotspotNumDeriv_neg {r f d : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d) :
    ∃ u₁ : ℝ, 0 < u₁ ∧ hotspotNumDeriv r f d u₁ < 0 := by
  have hL : 0 < Real.log (1 + d) := Real.log_pos (by linarith)
  let u₁ := max 1 ((1 + f / r) / Real.log (1 + d) + 1)
  have hpow_ge : 1 ≤ (1 + d) ^ (u₁ - 1) :=
    Real.one_le_rpow (by linarith) (sub_nonneg.mpr (le_max_left _ _))
  have hdiv_pos := div_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) (u₁ - 1)) hf
  have hprod : 1 + f / r < u₁ * Real.log (1 + d) :=
    (div_lt_iff₀ hL).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hmul1 := mul_lt_mul_of_pos_left (show 1 - u₁ * Real.log (1 + d) < -(f / r) by linarith)
    hdiv_pos
  have hmul2 : ((1 + d) ^ (u₁ - 1) / f) * -(f / r) ≤ (1 / f) * -(f / r) := by
    nlinarith [div_le_div_of_nonneg_right hpow_ge hf.le, div_pos hf hr]
  have hcancel : (1 / f) * -(f / r) = -(1 / r) := by field_simp [hf.ne', hr.ne']
  refine ⟨u₁, by linarith [le_max_left (1 : ℝ) ((1 + f / r) / Real.log (1 + d) + 1)], ?_⟩
  rw [hotspotNumDeriv_apply, ← one_div]
  change 1 / r + ((1 + d) ^ (u₁ - 1) / f) * (1 - u₁ * Real.log (1 + d)) < 0; linarith

theorem existsUnique_hotspotNumDeriv_eq_zero {r f d : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d) :
    ∃! u₀ : ℝ, 0 ≤ u₀ ∧ hotspotNumDeriv r f d u₀ = 0 := by
  obtain ⟨u₁, hu₁_pos, hu₁_neg⟩ := exists_hotspotNumDeriv_neg hr hf hd
  have hg0 : 0 < hotspotNumDeriv r f d 0 := hotspotNumDeriv_zero r f d ▸ hotspotDenom_pos hr hf hd 0
  obtain ⟨u₀, hu₀, hgu₀⟩ := intermediate_value_Icc' hu₁_pos.le
    (continuous_hotspotNumDeriv r f hd).continuousOn ⟨hu₁_neg.le, hg0.le⟩
  exact ⟨u₀, ⟨hu₀.1, hgu₀⟩, fun v ⟨hv0, hgv⟩ ↦
    (strictAntiOn_hotspotNumDeriv r hf hd).injOn hv0 hu₀.1 (hgv.trans hgu₀.symm)⟩

theorem strictAntiOn_hotspotCritSlope_Icc {r f d u₀ : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hu₀ : 0 ≤ u₀) (hz : hotspotNumDeriv r f d u₀ = 0) :
    StrictAntiOn (hotspotCritSlope r f d) (Set.Icc 0 u₀) := by
  intro x hx y hy hxy
  have hgx := strictAntiOn_hotspotNumDeriv r hf hd hx.1 hy.1 hxy
  have hgy0 : 0 ≤ hotspotNumDeriv r f d y := by
    rcases hy.2.eq_or_lt with h | h
    · rw [h, hz]
    · exact (strictAntiOn_hotspotNumDeriv r hf hd hy.1 hu₀ h).le.trans' hz.ge
  have hDpos_x := hotspotDenom_pos hr hf hd x; have hDpos_y := hotspotDenom_pos hr hf hd y
  have hDlt : hotspotDenom r f d x < hotspotDenom r f d y := by
    simp only [hotspotDenom_apply]
    exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < 1 + d) (sub_lt_sub_right hxy 1)) hf)
  have hinv_lt := inv_strictAnti₀ (sq_pos_of_pos hDpos_x)
    (by nlinarith [hDpos_x, hDpos_y] : (hotspotDenom r f d x) ^ 2 < (hotspotDenom r f d y) ^ 2)
  simp only [hotspotCritSlope_apply, div_eq_mul_inv]
  calc hotspotNumDeriv r f d y * ((hotspotDenom r f d y) ^ 2)⁻¹
      ≤ hotspotNumDeriv r f d y * ((hotspotDenom r f d x) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_lt.le hgy0
    _ < hotspotNumDeriv r f d x * ((hotspotDenom r f d x) ^ 2)⁻¹ :=
        mul_lt_mul_of_pos_right hgx (inv_pos.mpr (sq_pos_of_pos hDpos_x))

theorem hotspotCritSlope_neg_of_gt {r f d u₀ u : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hu₀ : 0 ≤ u₀) (hz : hotspotNumDeriv r f d u₀ = 0) (hu : u₀ < u) :
    hotspotCritSlope r f d u < 0 :=
  div_neg_of_neg_of_pos (hz ▸ strictAntiOn_hotspotNumDeriv r hf hd hu₀ (hu₀.trans hu.le) hu)
    (sq_pos_of_pos (hotspotDenom_pos hr hf hd u))

theorem existsUnique_hotspotCritSlope_eq {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) (hlc1 : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d)))) :
    ∃! u : ℝ, 0 ≤ u ∧ hotspotCritSlope r f d u = lam * c := by
  obtain ⟨u₀, ⟨hu₀, hzu₀⟩, _⟩ := existsUnique_hotspotNumDeriv_eq_zero hr hf hd
  have hcont : Continuous (hotspotCritSlope r f d) := by
    simp only [hotspotCritSlope_def]
    refine Continuous.div (continuous_hotspotNumDeriv r f hd) ?_ fun u ↦
      pow_ne_zero 2 (hotspotDenom_pos hr hf hd u).ne'
    simp only [hotspotDenom_def]
    exact Continuous.pow (Continuous.add continuous_const (Continuous.div_const
      (Continuous.rpow continuous_const (by fun_prop) fun _ ↦ Or.inl (by linarith)) f)) 2
  have hc0 := hotspotCritSlope_zero hr hf hd
  have hcu₀ : hotspotCritSlope r f d u₀ = 0 := by rw [hotspotCritSlope_apply, hzu₀, zero_div]
  obtain ⟨u, huIcc, hcu⟩ := intermediate_value_Icc' hu₀ hcont.continuousOn
    (show lam * c ∈ Set.Icc (hotspotCritSlope r f d u₀) (hotspotCritSlope r f d 0) from
      ⟨by linarith, by linarith⟩)
  refine ⟨u, ⟨huIcc.1, hcu⟩, fun v ⟨hv0, hcv⟩ ↦ ?_⟩
  have hv_le : v ≤ u₀ := by
    by_contra hlt; push Not at hlt
    exact (hotspotCritSlope_neg_of_gt hr hf hd hu₀ hzu₀ hlt).not_ge (hcv.symm ▸ hlc0)
  exact (strictAntiOn_hotspotCritSlope_Icc hr hf hd hu₀ hzu₀).injOn ⟨hv0, hv_le⟩ huIcc
    (hcv.trans hcu.symm)

/-- Unconstrained one-sided optimal load `J_n'` (`\eqref{eqn:root}`). -/
noncomputable def hotspotRoot (r f d lam c : ℝ) : ℝ :=
  if h : 0 < r ∧ 0 < f ∧ 0 < d ∧ 0 ≤ lam * c ∧
      lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) then
    Classical.choose (existsUnique_hotspotCritSlope_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
  else 0
theorem hotspotRoot_def : hotspotRoot = fun r f d lam c ↦
    if h : 0 < r ∧ 0 < f ∧ 0 < d ∧ 0 ≤ lam * c ∧
        lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) then
      Classical.choose
        (existsUnique_hotspotCritSlope_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
    else 0 := by rfl

theorem hotspotRoot_nonneg (r f d lam c : ℝ) : 0 ≤ hotspotRoot r f d lam c := by
  rw [hotspotRoot_def]; dsimp only; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_hotspotCritSlope_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists).1
  · exact le_rfl

theorem hotspotRoot_critSlope {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hlc0 : 0 ≤ lam * c) (hlc1 : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d)))) :
    hotspotCritSlope r f d (hotspotRoot r f d lam c) = lam * c := by
  rw [hotspotRoot_def]; dsimp only; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_hotspotCritSlope_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists).2
  · exact absurd ⟨hr, hf, hd, hlc0, hlc1⟩ h

theorem hotspotRoot_spec {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hlc0 : 0 ≤ lam * c) (hlc1 : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d)))) :
    hotspotNumDeriv r f d (hotspotRoot r f d lam c) =
      lam * c * (hotspotDenom r f d (hotspotRoot r f d lam c)) ^ 2 := by
  have hslope := hotspotRoot_critSlope hr hf hd hlc0 hlc1
  rwa [hotspotCritSlope_apply,
    div_eq_iff (pow_ne_zero 2 (hotspotDenom_pos hr hf hd _).ne')] at hslope

theorem hotspotRoot_unique {r f d lam c u : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hlc0 : 0 ≤ lam * c) (hlc1 : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))))
    (hu0 : 0 ≤ u) (hu : hotspotCritSlope r f d u = lam * c) : u = hotspotRoot r f d lam c :=
  (existsUnique_hotspotCritSlope_eq hr hf hd hlc0 hlc1).unique ⟨hu0, hu⟩
    ⟨hotspotRoot_nonneg r f d lam c, hotspotRoot_critSlope hr hf hd hlc0 hlc1⟩

theorem hotspotRoot_pos_of_lt {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f) (hd : 0 < d)
    (hlc0 : 0 ≤ lam * c) (hlc1 : lam * c < 1 / (1 / r + 1 / (f * (1 + d)))) :
    0 < hotspotRoot r f d lam c := by
  refine lt_of_le_of_ne (hotspotRoot_nonneg r f d lam c) fun h0 ↦ ?_
  have hslope := hotspotRoot_critSlope hr hf hd hlc0 hlc1.le
  rw [← h0, hotspotCritSlope_zero hr hf hd] at hslope; linarith

theorem hotspotRoot_eq_zero_of_gt {r f d lam c : ℝ}
    (hlc1 : 1 / (1 / r + 1 / (f * (1 + d))) < lam * c) : hotspotRoot r f d lam c = 0 := by
  rw [hotspotRoot_def]; dsimp only; split_ifs with h
  · linarith [h.2.2.2.2]
  · rfl

theorem hotspotRoot_lt_of_hotspotNumDeriv_neg {r f d lam c u : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) (hu0 : 0 ≤ u) (hneg : hotspotNumDeriv r f d u < 0) :
    hotspotRoot r f d lam c < u := by
  have hg_root : 0 ≤ hotspotNumDeriv r f d (hotspotRoot r f d lam c) := by
    by_cases hle : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d)))
    · rw [hotspotRoot_spec hr hf hd hlc0 hle]; exact mul_nonneg hlc0 (sq_nonneg _)
    · rw [hotspotRoot_eq_zero_of_gt (lt_of_not_ge hle), hotspotNumDeriv_zero]
      exact (hotspotDenom_pos hr hf hd 0).le
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · linarith [heq ▸ hg_root]
  · linarith [strictAntiOn_hotspotNumDeriv r hf hd hu0 (hotspotRoot_nonneg r f d lam c) hlt]

/-- One-sided optimal load `J_n` (`\eqref{eqn:jn}`). -/
noncomputable def hotspotPeak (r f d lam c : ℝ) (M : ℕ) : ℝ :=
  if lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) then min (hotspotRoot r f d lam c) (M : ℝ) else 0
theorem hotspotPeak_def : hotspotPeak = fun r f d lam c (M : ℕ) ↦
    if lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) then
      min (hotspotRoot r f d lam c) (M : ℝ) else 0 := by rfl
@[simp, grind =] theorem hotspotPeak_apply (r f d lam c : ℝ) (M : ℕ) :
    hotspotPeak r f d lam c M = if lam * c ≤ (r⁻¹ + (f * (1 + d))⁻¹)⁻¹ then
      min (hotspotRoot r f d lam c) (M : ℝ) else 0 := by simp [hotspotPeak]

theorem hotspotPeak_nonneg (r f d lam c : ℝ) (M : ℕ) : 0 ≤ hotspotPeak r f d lam c M := by
  rw [hotspotPeak_def]; dsimp only; split_ifs
  · exact le_min (hotspotRoot_nonneg r f d lam c) (Nat.cast_nonneg M)
  · exact le_rfl

theorem hotspotPeak_le_cap (r f d lam c : ℝ) (M : ℕ) : hotspotPeak r f d lam c M ≤ (M : ℝ) := by
  rw [hotspotPeak_def]; dsimp only; split_ifs <;> [exact min_le_right _ _; exact Nat.cast_nonneg M]

theorem hotspotPeak_le_root (r f d lam c : ℝ) (M : ℕ) :
    hotspotPeak r f d lam c M ≤ hotspotRoot r f d lam c := by
  rw [hotspotPeak_def]; dsimp only; split_ifs
  · exact min_le_left _ _
  · exact hotspotRoot_nonneg r f d lam c

/-- **Lemma 1 (`\label{pro7}`, increasing half)**: `hotspotTerm` is strictly increasing on
`[0, J_n']`. -/
theorem strictMonoOn_hotspotTerm_Icc_root {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) :
    StrictMonoOn (hotspotTerm r f d lam c) (Set.Icc 0 (hotspotRoot r f d lam c)) := by
  let J' := hotspotRoot r f d lam c
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 J')
    (continuous_hotspotTerm lam c hr hf hd).continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hle : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) := by
    by_contra hgt; linarith [hotspotRoot_eq_zero_of_gt (lt_of_not_ge hgt), hu.1, hu.2]
  obtain ⟨u₀, ⟨hu₀, hzu₀⟩, _⟩ := existsUnique_hotspotNumDeriv_eq_zero hr hf hd
  have hJ'_le : J' ≤ u₀ := by
    by_contra hlt; push Not at hlt
    linarith [hotspotCritSlope_neg_of_gt hr hf hd hu₀ hzu₀ hlt,
      hotspotRoot_critSlope hr hf hd hlc0 hle]
  have hgt : lam * c < hotspotCritSlope r f d u := by
    rw [← hotspotRoot_critSlope hr hf hd hlc0 hle]
    exact strictAntiOn_hotspotCritSlope_Icc hr hf hd hu₀ hzu₀
      ⟨hu.1.le, hu.2.le.trans hJ'_le⟩ ⟨(lt_trans hu.1 hu.2).le, hJ'_le⟩ hu.2
  rw [(hasDerivAt_hotspotTerm lam c u hr hf hd).deriv]
  change 0 < hotspotCritSlope r f d u - lam * c; linarith

/-- **Lemma 1 (`\label{pro7}`, decreasing half)**: `hotspotTerm` is strictly decreasing on
`[J_n', ∞)`. -/
theorem strictAntiOn_hotspotTerm_Ici_root {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) :
    StrictAntiOn (hotspotTerm r f d lam c) (Set.Ici (hotspotRoot r f d lam c)) := by
  let J' := hotspotRoot r f d lam c
  refine strictAntiOn_of_deriv_neg (convex_Ici J')
    (continuous_hotspotTerm lam c hr hf hd).continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  obtain ⟨u₀, ⟨hu₀, hzu₀⟩, _⟩ := existsUnique_hotspotNumDeriv_eq_zero hr hf hd
  rw [(hasDerivAt_hotspotTerm lam c u hr hf hd).deriv]
  change hotspotCritSlope r f d u - lam * c < 0
  by_cases hu_gt : u₀ < u
  · linarith [hotspotCritSlope_neg_of_gt hr hf hd hu₀ hzu₀ hu_gt]
  · have hu_le : u ≤ u₀ := le_of_not_gt hu_gt
    have hslope_lt := strictAntiOn_hotspotCritSlope_Icc hr hf hd hu₀ hzu₀
      ⟨hotspotRoot_nonneg r f d lam c, hu.le.trans hu_le⟩
      ⟨(hotspotRoot_nonneg r f d lam c).trans hu.le, hu_le⟩ hu
    by_cases hle : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d)))
    · linarith [hotspotRoot_critSlope hr hf hd hlc0 hle]
    · rw [hotspotRoot_eq_zero_of_gt (lt_of_not_ge hle), hotspotCritSlope_zero hr hf hd] at hslope_lt
      linarith [lt_of_not_ge hle]

/-- **Lemma 1 (`\label{pro7}`)**: On `[0, M]`, `hotspotTerm` is strictly increasing on `[0, J_n]`
and strictly decreasing on `[J_n, M]`. -/
theorem lemma1_hotspot_unimodal {r f d lam c : ℝ} (M : ℕ) (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) :
    StrictMonoOn (hotspotTerm r f d lam c) (Set.Icc 0 (hotspotPeak r f d lam c M)) ∧
    StrictAntiOn (hotspotTerm r f d lam c) (Set.Icc (hotspotPeak r f d lam c M) (M : ℝ)) := by
  refine ⟨(strictMonoOn_hotspotTerm_Icc_root hr hf hd hlc0).mono fun u hu ↦
    ⟨hu.1, hu.2.trans (hotspotPeak_le_root r f d lam c M)⟩, ?_⟩
  rw [hotspotPeak_def]; dsimp only; split_ifs with hle
  · rcases le_total (hotspotRoot r f d lam c) (M : ℝ) with hJM | hMJ
    · rw [min_eq_left hJM]
      exact (strictAntiOn_hotspotTerm_Ici_root hr hf hd hlc0).mono fun u hu ↦ hu.1
    · rw [min_eq_right hMJ]
      exact fun x hx y hy hxy ↦ absurd hxy (not_lt_of_ge (hy.2.trans hx.1))
  · have h0 := hotspotRoot_eq_zero_of_gt (lt_of_not_ge hle)
    exact (strictAntiOn_hotspotTerm_Ici_root hr hf hd hlc0).mono fun u hu ↦ by rw [h0]; exact hu.1

theorem hotspotTerm_le_hotspotTerm_peak {r f d lam c : ℝ} {M : ℕ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ (M : ℝ)) :
    hotspotTerm r f d lam c u ≤ hotspotTerm r f d lam c (hotspotPeak r f d lam c M) := by
  have ⟨hmono, hanti⟩ := lemma1_hotspot_unimodal M hr hf hd hlc0
  rcases le_total u (hotspotPeak r f d lam c M) with huJ | hJu
  · exact hmono.monotoneOn ⟨hu0, huJ⟩ ⟨hotspotPeak_nonneg _ _ _ _ _ _, le_rfl⟩ huJ
  · exact hanti.antitoneOn ⟨le_rfl, hotspotPeak_le_cap _ _ _ _ _ _⟩ ⟨hJu, huM⟩ hJu

theorem hotspotTerm_lt_hotspotTerm_peak_of_ne {r f d lam c : ℝ} {M : ℕ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ (M : ℝ))
    (hne : u ≠ hotspotPeak r f d lam c M) :
    hotspotTerm r f d lam c u < hotspotTerm r f d lam c (hotspotPeak r f d lam c M) := by
  have ⟨hmono, hanti⟩ := lemma1_hotspot_unimodal M hr hf hd hlc0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hu0, hlt.le⟩ ⟨hotspotPeak_nonneg _ _ _ _ _ _, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, hotspotPeak_le_cap _ _ _ _ _ _⟩ ⟨hgt.le, huM⟩ hgt

/-- System capacity threshold `K^* = ∑ n, J_n`. -/
noncomputable def hotspotCapacityKStar {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) : ℝ :=
  ∑ n : Fin (N + 1), hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
theorem hotspotCapacityKStar_def {N : ℕ} : hotspotCapacityKStar (N := N) =
    fun r f d lam c M ↦ ∑ n, hotspotPeak (r n) (f n) (d n) lam (c n) (M n) := by rfl
@[simp, grind =] theorem hotspotCapacityKStar_apply {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) : hotspotCapacityKStar r f d lam c M =
      ∑ n, hotspotPeak (r n) (f n) (d n) lam (c n) (M n) := by rfl

theorem hotspotCapacityKStar_nonneg {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) : 0 ≤ hotspotCapacityKStar r f d lam c M :=
  Finset.sum_nonneg fun n _ ↦ hotspotPeak_nonneg (r n) (f n) (d n) lam (c n) (M n)

theorem hotspotCapacityKStar_le_sum_cap {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) :
    hotspotCapacityKStar r f d lam c M ≤ ∑ n, (M n : ℝ) :=
  Finset.sum_le_sum fun n _ ↦ hotspotPeak_le_cap (r n) (f n) (d n) lam (c n) (M n)

/-! ### 3. Proposition 2 (`\label{pro3}`): Properties 1–4 and Strict Concavity on `[0, J_n]` -/

private theorem hotspotObj_lt_peak_of_ne {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n) {y : Fin (N + 1) → ℝ}
    (hy : ∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℝ))
    (hne : y ≠ fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)) :
    hotspotObj r f d lam c y <
      hotspotObj r f d lam c (fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)) := by
  have ⟨n₀, hn₀⟩ : ∃ n₀, y n₀ ≠ hotspotPeak (r n₀) (f n₀) (d n₀) lam (c n₀) (M n₀) := by
    by_contra h; push Not at h; exact hne (funext h)
  simp only [hotspotObj_apply]
  exact Finset.sum_lt_sum (fun n _ ↦ hotspotTerm_le_hotspotTerm_peak (hr n) (hf n) (hd n)
      (mul_nonneg hlam (hc n)) (hy n).1 (hy n).2)
    ⟨n₀, Finset.mem_univ n₀, hotspotTerm_lt_hotspotTerm_peak_of_ne (hr n₀) (hf n₀) (hd n₀)
      (mul_nonneg hlam (hc n₀)) (hy n₀).1 (hy n₀).2 hn₀⟩

private theorem not_peak_straddle_of_isMaxOn {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    {yStar : Fin (N + 1) → ℝ} (hyStar : yStar ∈ hotspotRelaxedFeasSet M K)
    (hmax : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) yStar)
    {a b : Fin (N + 1)} (ha : hotspotPeak (r a) (f a) (d a) lam (c a) (M a) < yStar a)
    (hb : yStar b < hotspotPeak (r b) (f b) (d b) lam (c b) (M b)) : False := by
  classical
  let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
  have hab : a ≠ b := fun h ↦ by subst h; linarith
  let δ := min (yStar a - J a) (J b - yStar b)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  let y' : Fin (N + 1) → ℝ :=
    fun n ↦ if n = a then yStar a - δ else if n = b then yStar b + δ else yStar n
  have hy'_mem : y' ∈ hotspotRelaxedFeasSet M K := by
    refine ⟨fun n ↦ ?_, ?_⟩
    · dsimp only [y']; split_ifs with hna hnb
      · subst hna; exact ⟨(hotspotPeak_nonneg _ _ _ _ _ _).trans (by
            linarith [min_le_left (yStar n - J n) (J b - yStar b)]),
          (sub_le_self _ hδ.le).trans (hyStar.1 n).2⟩
      · subst hnb; exact ⟨(hyStar.1 n).1.trans (by linarith),
          (by linarith [min_le_right (yStar a - J a) (J n - yStar n)] : yStar n + δ ≤ J n).trans
            (hotspotPeak_le_cap _ _ _ _ _ _)⟩
      · exact hyStar.1 n
    · have heq : ∀ n, y' n = yStar n + (if n = a then -δ else 0) + (if n = b then δ else 0) :=
        fun n ↦ by dsimp only [y']; split_ifs with h1 h2 <;> simp_all; ring
      simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith [hyStar.2]
  have hy'a : y' a = yStar a - δ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hy'b : y' b = yStar b + δ := by simp [y', hab.symm]
  have ha_lt := (lemma1_hotspot_unimodal (M a) (hr a) (hf a) (hd a) (mul_nonneg hlam (hc a))).2
    ⟨by rw [hy'a]; linarith [min_le_left (yStar a - J a) (J b - yStar b)],
      (hy'a ▸ sub_le_self _ hδ.le).trans (hyStar.1 a).2⟩
    ⟨ha.le, (hyStar.1 a).2⟩ (by rw [hy'a]; linarith)
  have hy'b_mem : y' b ∈ Set.Icc 0 (J b) := ⟨(hyStar.1 b).1.trans (by rw [hy'b]; linarith),
    by rw [hy'b]; linarith [min_le_right (yStar a - J a) (J b - yStar b)]⟩
  have hb_lt := (lemma1_hotspot_unimodal (M b) (hr b) (hf b) (hd b) (mul_nonneg hlam (hc b))).1
    ⟨(hyStar.1 b).1, hb.le⟩ hy'b_mem (by rw [hy'b]; linarith)
  have hobj_lt : hotspotObj r f d lam c yStar < hotspotObj r f d lam c y' := by
    simp only [hotspotObj_apply]
    refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨a, Finset.mem_univ a, ha_lt⟩
    by_cases hna : n = a
    · subst hna; exact ha_lt.le
    · by_cases hnb : n = b
      · subst hnb; exact hb_lt.le
      · rw [show y' n = yStar n by simp [y', hna, hnb]]
  exact hobj_lt.not_ge (hmax hy'_mem)

/-- **Proposition 2 (`\label{pro3}`), Property 1**: When `K = K*`, `J` is the unique maximizer of
`hotspotObj` on `hotspotRelaxedFeasSet M K*` and `R(K*) = ∑ n, R_n(J_n)`. -/
theorem prop2_property1_eq_kStar {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n) :
    let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
    let KStar := hotspotCapacityKStar r f d lam c M
    J ∈ hotspotRelaxedFeasSet M KStar ∧
    IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M KStar) J ∧
    (∀ y ∈ hotspotRelaxedFeasSet M KStar,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M KStar) y → y = J) ∧
    hotspotOptVal r f d lam c M KStar = ∑ n, hotspotTerm (r n) (f n) (d n) lam (c n) (J n) := by
  intro J KStar
  have hJmem : J ∈ hotspotRelaxedFeasSet M KStar :=
    ⟨fun n ↦ ⟨hotspotPeak_nonneg _ _ _ _ _ _, hotspotPeak_le_cap _ _ _ _ _ _⟩, rfl⟩
  have hJmax : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M KStar) J := fun y hy ↦ by
    simp only [hotspotObj_apply]
    exact Finset.sum_le_sum fun n _ ↦ hotspotTerm_le_hotspotTerm_peak (hr n) (hf n) (hd n)
      (mul_nonneg hlam (hc n)) (hy.1 n).1 (hy.1 n).2
  refine ⟨hJmem, hJmax, fun y hy hymax ↦ ?_, ?_⟩
  · by_contra hne; exact (hotspotObj_lt_peak_of_ne hr hf hd hlam hc hy.1 hne).not_ge (hymax hJmem)
  · rw [← hotspotObj_eq_hotspotOptVal_of_isMaxOn hJmem hJmax, hotspotObj_apply]

/-- **Proposition 2 (`\label{pro3}`)**: Strict concavity of `hotspotTerm` on `[0, J_n']`. -/
theorem prop2_strictConcaveOn_Icc_root {r f d lam c : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) :
    StrictConcaveOn ℝ (Set.Icc 0 (hotspotRoot r f d lam c)) (hotspotTerm r f d lam c) := by
  let J' := hotspotRoot r f d lam c
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 J')
    (continuous_hotspotTerm lam c hr hf hd).continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hle : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) := by
    by_contra hgt; linarith [hotspotRoot_eq_zero_of_gt (lt_of_not_ge hgt), hu.1, hu.2]
  have hg_J' : 0 ≤ hotspotNumDeriv r f d J' := by
    change 0 ≤ hotspotNumDeriv r f d (hotspotRoot r f d lam c)
    rw [hotspotRoot_spec hr hf hd hlc0 hle]; exact mul_nonneg hlc0 (sq_nonneg _)
  have hg_u := lt_of_le_of_lt hg_J'
    (strictAntiOn_hotspotNumDeriv r hf hd hu.1.le (lt_trans hu.1 hu.2).le hu.2)
  have hderiv1 : deriv (hotspotTerm r f d lam c) =
      fun v ↦ hotspotNumDeriv r f d v / (hotspotDenom r f d v) ^ 2 - lam * c :=
    funext fun v ↦ (hasDerivAt_hotspotTerm lam c v hr hf hd).deriv
  change deriv (deriv (hotspotTerm r f d lam c)) u < 0
  rw [hderiv1, (hasDerivAt_hotspotTermDeriv lam c u hr hf hd).deriv]
  have hlog := Real.log_pos (by linarith : 1 < 1 + d)
  have hpow := Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) (u - 1)
  have hD := hotspotDenom_pos hr hf hd u
  have hA : (-2 * hotspotNumDeriv r f d u * (1 + d) ^ (u - 1) * Real.log (1 + d)) /
      (f * (hotspotDenom r f d u) ^ 3) < 0 := div_neg_of_neg_of_pos
    (by nlinarith [mul_pos (mul_pos hg_u hpow) hlog]) (mul_pos hf (pow_pos hD 3))
  have hB : (-u * (1 + d) ^ (u - 1) * (Real.log (1 + d)) ^ 2) /
      (f * (hotspotDenom r f d u) ^ 2) < 0 := div_neg_of_neg_of_pos
    (by nlinarith [mul_pos (mul_pos hu.1 hpow) (sq_pos_of_pos hlog)]) (mul_pos hf (pow_pos hD 2))
  linarith

theorem prop2_strictConcaveOn_Icc_peak {r f d lam c : ℝ} (M : ℕ) (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc0 : 0 ≤ lam * c) :
    StrictConcaveOn ℝ (Set.Icc 0 (hotspotPeak r f d lam c M)) (hotspotTerm r f d lam c) := by
  have hsc := prop2_strictConcaveOn_Icc_root hr hf hd hlc0
  refine ⟨convex_Icc 0 _, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hle := hotspotPeak_le_root r f d lam c M
  exact hsc.2 ⟨hx.1, hx.2.trans hle⟩ ⟨hy.1, hy.2.trans hle⟩ hxy ha hb hab

theorem strictConcaveOn_hotspotObj_box {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n) :
    StrictConcaveOn ℝ
      (Set.pi Set.univ fun n ↦ Set.Icc 0 (hotspotPeak (r n) (f n) (d n) lam (c n) (M n)))
      (hotspotObj r f d lam c) := by
  refine ⟨convex_pi fun _ _ ↦ convex_Icc 0 _, fun y₁ hy₁ y₂ hy₂ hne a b ha hb hab ↦ ?_⟩
  have ⟨n₀, hn₀⟩ : ∃ n₀, y₁ n₀ ≠ y₂ n₀ := by by_contra h; push Not at h; exact hne (funext h)
  have hsc := fun n ↦ prop2_strictConcaveOn_Icc_peak (M n) (hr n) (hf n) (hd n)
    (mul_nonneg hlam (hc n))
  simp only [smul_eq_mul, hotspotObj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun n _ ↦ (hsc n).concaveOn.2 (hy₁ n (Set.mem_univ n))
    (hy₂ n (Set.mem_univ n)) ha.le hb.le hab) ⟨n₀, Finset.mem_univ n₀,
    (hsc n₀).2 (hy₁ n₀ (Set.mem_univ n₀)) (hy₂ n₀ (Set.mem_univ n₀)) hn₀ ha hb hab⟩

theorem existsUnique_isMaxOn_hotspotSubproblem {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    (hK0 : 0 ≤ K) (hKK : K ≤ hotspotCapacityKStar r f d lam c M) :
    let S := hotspotRelaxedFeasSet M K ∩
      Set.pi Set.univ fun n ↦ Set.Icc 0 (hotspotPeak (r n) (f n) (d n) lam (c n) (M n))
    ∃! y' ∈ S, IsMaxOn (hotspotObj r f d lam c) S y' := by
  intro S; let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
  let KStar := hotspotCapacityKStar r f d lam c M
  have hS_ne : S.Nonempty := by
    by_cases hK0' : KStar = 0
    · exact ⟨0, ⟨fun n ↦ ⟨le_rfl, Nat.cast_nonneg _⟩,
          by simp [le_antisymm (hKK.trans hK0'.le) hK0]⟩,
        fun n _ ↦ ⟨le_rfl, hotspotPeak_nonneg _ _ _ _ _ _⟩⟩
    · have hKpos := lt_of_le_of_ne (hotspotCapacityKStar_nonneg r f d lam c M) (Ne.symm hK0')
      have ht0 : 0 ≤ K / KStar := div_nonneg hK0 hKpos.le
      have hJle : ∀ n, (K / KStar) * J n ≤ J n := fun n ↦ by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hKpos).mpr hKK)
          (show 0 ≤ J n from hotspotPeak_nonneg _ _ _ _ _ _)
      refine ⟨fun n ↦ (K / KStar) * J n, ⟨fun n ↦ ⟨mul_nonneg ht0 (hotspotPeak_nonneg _ _ _ _ _ _),
          (hJle n).trans (hotspotPeak_le_cap _ _ _ _ _ _)⟩,
          by rw [← Finset.mul_sum]; exact div_mul_cancel₀ K hKpos.ne'⟩,
        fun n _ ↦ ⟨mul_nonneg ht0 (hotspotPeak_nonneg _ _ _ _ _ _), hJle n⟩⟩
  have hS_compact : IsCompact S := (isCompact_hotspotRelaxedFeasSet M K).of_isClosed_subset
    ((isClosed_hotspotRelaxedFeasSet M K).inter (isClosed_set_pi fun _ _ ↦ isClosed_Icc))
    Set.inter_subset_left
  obtain ⟨y', hy', hmax'⟩ := hS_compact.exists_isMaxOn hS_ne
    (continuous_hotspotObj lam c hr hf hd).continuousOn
  refine ⟨y', ⟨hy', hmax'⟩, fun y ⟨hy, hmax⟩ ↦ ?_⟩; by_contra hne
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' ∈ S :=
    ((convex_hotspotRelaxedFeasSet M K).inter (convex_pi fun _ _ ↦ convex_Icc 0 _))
      hy hy' (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConcaveOn_hotspotObj_box (M := M) hr hf hd hlam hc).2
    hy.2 hy'.2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : hotspotObj r f d lam c ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y') ≤
      hotspotObj r f d lam c y' := hmax' hmid
  rw [smul_eq_mul, smul_eq_mul, le_antisymm (hmax' hy) (hmax hy')] at hlt; linarith

/-- **Proposition 2 (`\label{pro3}`), Property 2**: When `K < K*`, any maximizer `yStar` satisfies
`yStar_n ≤ J_n`, and `(P4)`'s relaxation has a unique maximizer solving `(42)`
(`\eqref{eqn:multi4}`). -/
theorem prop2_property2_lt_kStar {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    (hK : K < hotspotCapacityKStar r f d lam c M) :
    (∀ yStar ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) yStar →
      ∀ n, yStar n ≤ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)) ∧
    (0 ≤ K → ∃! yStar ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) yStar) := by
  let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
  have hbound : ∀ yStar ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) yStar → ∀ n, yStar n ≤ J n := by
    intro yStar hyStar hmax; by_contra hnot; push Not at hnot; obtain ⟨a, ha⟩ := hnot
    have ⟨b, hb⟩ : ∃ b, yStar b < J b := by
      by_contra h; push Not at h
      linarith [Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ h n, hyStar.2,
        show ∑ n, J n = hotspotCapacityKStar r f d lam c M from rfl]
    exact not_peak_straddle_of_isMaxOn hr hf hd hlam hc hyStar hmax ha hb
  refine ⟨hbound, fun hK0 ↦ ?_⟩
  obtain ⟨yStar, hyStar, hmax⟩ := exists_isMaxOn_hotspotRelaxed lam c hr hf hd hK0
    (hK.le.trans (hotspotCapacityKStar_le_sum_cap r f d lam c M))
  obtain ⟨_, _, hy'uniq⟩ := existsUnique_isMaxOn_hotspotSubproblem hr hf hd hlam hc hK0 hK.le
  refine ⟨yStar, ⟨hyStar, hmax⟩, fun y ⟨hy, hmax_y⟩ ↦ ?_⟩
  exact (hy'uniq y ⟨⟨hy, fun n _ ↦ ⟨(hy.1 n).1, hbound y hy hmax_y n⟩⟩,
      fun _ hz ↦ hmax_y hz.1⟩).trans
    (hy'uniq yStar ⟨⟨hyStar, fun n _ ↦ ⟨(hyStar.1 n).1, hbound yStar hyStar hmax n⟩⟩,
      fun _ hz ↦ hmax hz.1⟩).symm

/-- **Proposition 2 (`\label{pro3}`), Property 3**: When `K* < K`, any maximizer `yStar` satisfies
`J_n ≤ yStar_n` for all `n`. -/
theorem prop2_property3_gt_kStar {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℝ} (hr : ∀ n, 0 < r n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    (hK : hotspotCapacityKStar r f d lam c M < K) {yStar : Fin (N + 1) → ℝ}
    (hyStar : yStar ∈ hotspotRelaxedFeasSet M K)
    (hmax : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M K) yStar) :
    ∀ n, hotspotPeak (r n) (f n) (d n) lam (c n) (M n) ≤ yStar n := by
  let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
  by_contra hnot; push Not at hnot; obtain ⟨b, hb⟩ := hnot
  have ⟨a, ha⟩ : ∃ a, J a < yStar a := by
    by_contra h; push Not at h
    linarith [Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ h n, hyStar.2,
      show ∑ n, J n = hotspotCapacityKStar r f d lam c M from rfl]
  exact not_peak_straddle_of_isMaxOn hr hf hd hlam hc hyStar hmax ha hb

/-- **Proposition 2 (`\label{pro3}`), Property 4**: `R(K)` is strictly increasing on `[0, K*]`,
and `R(K) < R(K*)` for all `K* < K ≤ ∑ n, M_n` (and `hotspotObj y < R(K*)` for `y ≠ J`). -/
theorem prop2_property4_mono_and_upper {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n) :
    let KStar := hotspotCapacityKStar r f d lam c M
    StrictMonoOn (hotspotOptVal r f d lam c M) (Set.Icc 0 KStar) ∧
    (∀ K, KStar < K → K ≤ ∑ n, (M n : ℝ) →
      hotspotOptVal r f d lam c M K < hotspotOptVal r f d lam c M KStar) ∧
    (∀ y : Fin (N + 1) → ℝ, (∀ n, 0 ≤ y n ∧ y n ≤ (M n : ℝ)) →
      y ≠ (fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)) →
      hotspotObj r f d lam c y < hotspotOptVal r f d lam c M KStar) := by
  intro KStar; let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
  have hOptKStar : hotspotOptVal r f d lam c M KStar = hotspotObj r f d lam c J := by
    rw [(prop2_property1_eq_kStar (M := M) hr hf hd hlam hc).2.2.2, hotspotObj_apply]
  refine ⟨fun K₁ hK₁ K₂ hK₂ hlt ↦ ?_, fun K hKgt hKM ↦ ?_, fun y hy hne ↦ ?_⟩
  · have hK₁_lt : K₁ < KStar := lt_of_lt_of_le hlt hK₂.2
    obtain ⟨y₁, hy₁_mem, hy₁_max, hy₁_val⟩ := exists_eq_hotspotOptVal lam c hr hf hd hK₁.1
      (hK₁.2.trans (hotspotCapacityKStar_le_sum_cap r f d lam c M))
    have hy₁_le := (prop2_property2_lt_kStar hr hf hd hlam hc hK₁_lt).1 y₁ hy₁_mem hy₁_max
    have hden_pos : 0 < KStar - K₁ := sub_pos.mpr hK₁_lt
    let θ := (K₂ - K₁) / (KStar - K₁)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hlt) hden_pos
    have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hK₂.2 K₁)
    let y₂ : Fin (N + 1) → ℝ := fun n ↦ y₁ n + θ * (J n - y₁ n)
    have hy₂_le_J : ∀ n, y₁ n ≤ y₂ n ∧ y₂ n ≤ J n := fun n ↦ by
      have hdiff : 0 ≤ J n - y₁ n := sub_nonneg.mpr (hy₁_le n)
      exact ⟨le_add_of_nonneg_right (mul_nonneg hθ0.le hdiff),
        by nlinarith [mul_le_mul_of_nonneg_right hθ1 hdiff]⟩
    have hy₂_mem : y₂ ∈ hotspotRelaxedFeasSet M K₂ := by
      refine ⟨fun n ↦ ⟨(hy₁_mem.1 n).1.trans (hy₂_le_J n).1,
        (hy₂_le_J n).2.trans (hotspotPeak_le_cap _ _ _ _ _ _)⟩, ?_⟩
      have hsd : ∑ n, (J n - y₁ n) = KStar - K₁ := by rw [Finset.sum_sub_distrib, hy₁_mem.2]; rfl
      simp only [y₂, Finset.sum_add_distrib, ← Finset.mul_sum, hsd, hy₁_mem.2]
      rw [div_mul_cancel₀ _ hden_pos.ne']; ring
    have ⟨n₀, hn₀⟩ : ∃ n₀, y₁ n₀ < y₂ n₀ := by
      by_contra h; push Not at h
      linarith [Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ h n, hy₁_mem.2, hy₂_mem.2]
    have hobj_lt : hotspotObj r f d lam c y₁ < hotspotObj r f d lam c y₂ := by
      simp only [hotspotObj_apply]
      refine Finset.sum_lt_sum (fun n _ ↦ (lemma1_hotspot_unimodal (M n) (hr n) (hf n) (hd n)
          (mul_nonneg hlam (hc n))).1.monotoneOn ⟨(hy₁_mem.1 n).1, hy₁_le n⟩
          ⟨(hy₂_mem.1 n).1, (hy₂_le_J n).2⟩ (hy₂_le_J n).1)
        ⟨n₀, Finset.mem_univ n₀, (lemma1_hotspot_unimodal (M n₀) (hr n₀) (hf n₀) (hd n₀)
          (mul_nonneg hlam (hc n₀))).1 ⟨(hy₁_mem.1 n₀).1, hy₁_le n₀⟩
          ⟨(hy₂_mem.1 n₀).1, (hy₂_le_J n₀).2⟩ hn₀⟩
    exact hy₁_val.symm ▸ hobj_lt.trans_le (hotspotObj_le_hotspotOptVal hr hf hd hy₂_mem)
  · obtain ⟨y, hy_mem, _, hy_val⟩ := exists_eq_hotspotOptVal lam c hr hf hd
      ((hotspotCapacityKStar_nonneg r f d lam c M).trans hKgt.le) hKM
    have hne : y ≠ J := fun h ↦ hKgt.ne' (hy_mem.2.symm.trans (by rw [h]; rfl))
    rw [← hy_val, hOptKStar]; exact hotspotObj_lt_peak_of_ne hr hf hd hlam hc hy_mem.1 hne
  · rw [hOptKStar]; exact hotspotObj_lt_peak_of_ne hr hf hd hlam hc hy hne

/-! ### 4. Concrete `N = 1` (`Fin 2`) Non-Vacuity Witness -/

/-- Concrete `N = 1` (`Fin 2`) witness with `c 0 = 0`, `c 1 > 0`, `0 < J_0`, `0 < J_1`, `0 < K*`,
and joint verification of Properties 1–4 of Proposition 2 (`\label{pro3}`). -/
theorem sampleHotspot_nonvacuity :
    let r : Fin 2 → ℝ := fun _ ↦ 2
    let f : Fin 2 → ℝ := fun _ ↦ 2
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let lam : ℝ := 1
    let c : Fin 2 → ℝ := fun n ↦ if n = 0 then 0 else (1 / 2 : ℝ)
    let M : Fin 2 → ℕ := fun _ ↦ 3
    let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
    let KStar := hotspotCapacityKStar r f d lam c M
    c 0 = 0 ∧ 0 < c 1 ∧ 0 < J 0 ∧ 0 < J 1 ∧ 0 < KStar ∧ KStar < ∑ n, (M n : ℝ) ∧
      (∀ yStar ∈ hotspotRelaxedFeasSet M KStar,
        IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M KStar) yStar → yStar = J) ∧
      (∀ yStar ∈ hotspotRelaxedFeasSet M (KStar / 2),
        IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (KStar / 2)) yStar →
        ∀ n, yStar n ≤ J n) ∧
      (∀ yStar ∈ hotspotRelaxedFeasSet M ((KStar + 6) / 2),
        IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M ((KStar + 6) / 2)) yStar →
        ∀ n, J n ≤ yStar n) ∧
      hotspotOptVal r f d lam c M (KStar / 2) < hotspotOptVal r f d lam c M KStar ∧
      hotspotOptVal r f d lam c M ((KStar + 6) / 2) < hotspotOptVal r f d lam c M KStar := by
  intro r f d lam c M J KStar
  have hr : ∀ n, 0 < r n := fun _ ↦ by norm_num [r]
  have hf : ∀ n, 0 < f n := fun _ ↦ by norm_num [f]
  have hd : ∀ n, 0 < d n := fun _ ↦ by norm_num [d]
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hc : ∀ n, 0 ≤ c n := fun n ↦ by fin_cases n <;> norm_num [c]
  have hlt0 : lam * c 0 < 1 / (1 / r 0 + 1 / (f 0 * (1 + d 0))) := by norm_num [lam, c, r, f, d]
  have hlt1 : lam * c 1 < 1 / (1 / r 1 + 1 / (f 1 * (1 + d 1))) := by norm_num [lam, c, r, f, d]
  have hJ0_pos : 0 < J 0 := by
    simp only [J, hotspotPeak_def]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt0.le h]
    exact lt_min (hotspotRoot_pos_of_lt (hr 0) (hf 0) (hd 0) (by norm_num [lam, c]) hlt0)
      (by norm_num [M])
  have hJ1_pos : 0 < J 1 := by
    simp only [J, hotspotPeak_def]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1.le h]
    exact lt_min (hotspotRoot_pos_of_lt (hr 1) (hf 1) (hd 1) (by norm_num [lam, c]) hlt1)
      (by norm_num [M])
  have hlog2 := Real.log_two_gt_d9
  have hneg3 : ∀ n, hotspotNumDeriv (r n) (f n) (d n) 3 < 0 := fun n ↦ by
    simp only [hotspotNumDeriv_apply, r, f, d]
    have hpow : (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 := by norm_num
    rw [show (1 : ℝ) + 1 = 2 by norm_num, hpow]; nlinarith
  have hJ_lt3 : ∀ n, J n < 3 := fun n ↦ lt_of_le_of_lt (hotspotPeak_le_root _ _ _ _ _ _)
    (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr n) (hf n) (hd n) (mul_nonneg hlam (hc n))
      (by norm_num) (hneg3 n))
  have hKpos : 0 < KStar := by change 0 < ∑ n, J n; rw [Fin.sum_univ_two]; linarith
  have hsumM : ∑ n : Fin 2, (M n : ℝ) = 6 := by simp [M]; norm_num
  have hKlt6 : KStar < ∑ n, (M n : ℝ) := by
    rw [hsumM]; change ∑ n, J n < 6; rw [Fin.sum_univ_two]; linarith [hJ_lt3 0, hJ_lt3 1]
  have hP1 := prop2_property1_eq_kStar (M := M) hr hf hd hlam hc
  have hP2 := prop2_property2_lt_kStar (K := KStar / 2) hr hf hd hlam hc
    (by change KStar / 2 < KStar; linarith)
  have hP3 : ∀ yStar ∈ hotspotRelaxedFeasSet M ((KStar + 6) / 2),
      IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M ((KStar + 6) / 2)) yStar →
      ∀ n, J n ≤ yStar n := fun yStar hyStar hmax ↦ prop2_property3_gt_kStar hr hf hd hlam hc
    (by change KStar < (KStar + 6) / 2; linarith [hsumM ▸ hKlt6]) hyStar hmax
  have hP4 := prop2_property4_mono_and_upper (M := M) hr hf hd hlam hc
  refine ⟨by norm_num [c], by norm_num [c], hJ0_pos, hJ1_pos, hKpos, hKlt6,
    hP1.2.2.1, hP2.1, hP3, hP4.1 ⟨by linarith, by linarith⟩ ⟨hKpos.le, le_rfl⟩ (by linarith),
    hP4.2.1 ((KStar + 6) / 2) (by linarith [hsumM ▸ hKlt6])
      (by rw [hsumM]; linarith [hsumM ▸ hKlt6])⟩

end Papers.arxiv_2102_03036
