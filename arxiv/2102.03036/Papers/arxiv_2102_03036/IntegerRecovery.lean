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

public import PaperLib.Optimization.Combinatorial.Hungarian
public import PaperLib.Optimization.DiscreteAllocation.SeparableProximity
public import Papers.arxiv_2102_03036.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Recovery, LAP Equivalence, and Radio Resource Allocation

Fixed-load reduction `(P3)` and Linear Assignment Problem (LAP) equivalence + continuous-relaxation
integrality (`Theorem 3` / `\label{pro1}`), min-norm `L^q` / `L^∞` load rounding (`Proposition 1` /
`\label{pro10}`), `Algorithm 2` (`\label{alg:2}`), and the Section 3.5 radio resource allocation
(RRA) extension (`\eqref{eqn:bwob1}`–`\eqref{eqn:bwob5}`) including the repaired closed-form RB
dual maximizer `b*_{k,n}(ν_n)` and counterexample from `arXiv:2102.03036v1` under standard Lean
axioms.

## Source correspondence
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 3.4
(`\label{sec:stage4}`, `\label{pro1}`, `\eqref{eqn:ob5}`–`\eqref{eqn:st53}`, `\eqref{eqn:round}`,
`\label{pro10}`, `\label{alg:2}`), Appendix B (`\label{pro10}` proof), and Sec 3.5
(`\label{ssec:BA}`, `\eqref{eqn:bwob1}`–`\eqref{eqn:bwob5}`).

## Formalization notes
- Section 3.5 residual dual maximizer (`multicell_MEC.tex:492`): the closed-form formula omits
  `1 / η_{k,n}` inside `\sqrt{ω_k / ν_n}`, yielding `b = F [√(ω_k / ν_n) - 1/η_{k,n}]^+` instead of
  the true unique maximizer `F [√(ω_k / (ν_n η_{k,n})) - 1/η_{k,n}]^+` (`rraOptRBResidual_isMaxOn`,
  `rra_paper_b_nu_counterexample`).
- Notation notes: Proposition 1 Part a) writes `0 ≤ y_n ≤ K` in text while `𝒴` and Appendix B check
  `0 ≤ y_n ≤ M_n` (both hold and are proved); `\eqref{eqn:bwob3st2}`–`\eqref{eqn:bwob3st3}` swap
  summation indices vs `(P3)` (`\eqref{eqn:st51}`–`\eqref{eqn:st52}`).
-/

public section

namespace Papers.arxiv_2102_03036

open Finset

/-! ### 1. Theorem 3 (`\label{pro1}`): Fixed-Load `(P3)` and LAP Equivalence + Integrality -/

/-- Duplicated BS-slot vertex set `V(y) = ⨆ n, Fin (y n).toNat` used to reduce `(P3)` to a
balanced `K × K` linear assignment problem (`|U| = |V| = K`). -/
abbrev LapSlotType {N : ℕ} (y : Fin N → ℤ) : Type := Σ n : Fin N, Fin (y n).toNat

/-- Linear assignment edge weight `u_{k,n}(y_n)` on `(k : Fin K, s : LapSlotType y)`. -/
noncomputable def lapP3Weight {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) (y : Fin N → ℤ) (k : Fin K) (s : LapSlotType y) : ℝ :=
  p3Coeff ω r f d lam x0 c y k s.1
theorem lapP3Weight_def {K N : ℕ} : lapP3Weight (K := K) (N := N) =
    fun ω r f d lam x0 c y k s ↦ p3Coeff ω r f d lam x0 c y k s.1 := by rfl
@[simp, grind =] theorem lapP3Weight_apply {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (y : Fin N → ℤ) (k : Fin K) (s : LapSlotType y) :
    lapP3Weight ω r f d lam x0 c y k s = p3Coeff ω r f d lam x0 c y k s.1 := by rfl

/-- Collapsing a slot assignment matrix `Fin K → LapSlotType y → ℝ` to a user-BS matrix
`Fin K → Fin N → ℝ`. -/
def collapseSlotAssign {K N : ℕ} (y : Fin N → ℤ) (ρ : Fin K → LapSlotType y → ℝ)
    (k : Fin K) (n : Fin N) : ℝ :=
  ∑ j : Fin (y n).toNat, ρ k ⟨n, j⟩
theorem collapseSlotAssign_def {K N : ℕ} (y : Fin N → ℤ) :
    collapseSlotAssign (K := K) y = fun ρ k n ↦ ∑ j : Fin (y n).toNat, ρ k ⟨n, j⟩ := by rfl
@[simp, grind =] theorem collapseSlotAssign_apply {K N : ℕ} (y : Fin N → ℤ)
    (ρ : Fin K → LapSlotType y → ℝ) (k : Fin K) (n : Fin N) :
    collapseSlotAssign y ρ k n = ∑ j : Fin (y n).toNat, ρ k ⟨n, j⟩ := by rfl

private lemma card_lapSlotType {N K : ℕ} {y : Fin N → ℤ} (hy0 : ∀ n, 0 ≤ y n)
    (hysum : ∑ n, y n = (K : ℤ)) : Fintype.card (LapSlotType y) = K := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have hcast : ((∑ n, (y n).toNat : ℕ) : ℤ) = (K : ℤ) := by
    push_cast
    calc ∑ n, ((y n).toNat : ℤ) = ∑ n, y n :=
          Finset.sum_congr rfl fun n _ ↦ Int.toNat_of_nonneg (hy0 n)
      _ = (K : ℤ) := hysum
  exact Int.ofNat.inj hcast

private lemma sum_lapSlotType_collapse {K N : ℕ} {y : Fin N → ℤ} (w : Fin K → Fin N → ℝ)
    (σ : Fin K ↪ LapSlotType y) :
    ∑ k, ∑ n, collapseSlotAssign y (Optimization.assignmentMatrix σ) k n * w k n =
      ∑ k, w k (σ k).1 := by
  have hterm (k : Fin K) (n : Fin N) :
      collapseSlotAssign y (Optimization.assignmentMatrix σ) k n =
        if (σ k).1 = n then (1 : ℝ) else 0 := by
    rw [collapseSlotAssign_apply]
    by_cases hn : (σ k).1 = n
    · let j₀ : Fin (y n).toNat := hn ▸ (σ k).2
      have hσ : σ k = ⟨n, j₀⟩ := Sigma.ext hn (by cases hn; rfl)
      simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single j₀]
      · simp [hσ]
      · intro j _ hj
        exact Optimization.assignmentMatrix_of_ne σ fun heq ↦
          hj (eq_of_heq (Sigma.ext_iff.mp (hσ.symm.trans heq)).2).symm
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦
        Optimization.assignmentMatrix_of_ne σ fun heq ↦ hn (congrArg Sigma.fst heq)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [hterm]
  simp

private lemma isP3Feasible_of_embedding {K N : ℕ} {y : Fin N → ℤ} (hy0 : ∀ n, 0 ≤ y n)
    (hysum : ∑ n, y n = (K : ℤ)) (σ : Fin K ↪ LapSlotType y) :
    IsP3Feasible y (collapseSlotAssign y (Optimization.assignmentMatrix σ)) := by
  classical
  have hbij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr
      ⟨σ.injective, by rw [Fintype.card_fin, card_lapSlotType hy0 hysum]⟩
  have hfull := Optimization.isFullAssignment_assignmentMatrix σ
  have hcol_slot (s : LapSlotType y) : ∑ k : Fin K, Optimization.assignmentMatrix σ k s = 1 := by
    obtain ⟨k₀, hk₀⟩ := hbij.2 s
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hk
      exact Optimization.assignmentMatrix_of_ne σ fun h ↦ hk (σ.injective (h.trans hk₀.symm))
    · intro hm; exact False.elim (hm (Finset.mem_univ k₀))
  refine isP3Feasible_iff.mpr ⟨fun k ↦ ?_, fun n ↦ ?_, fun k n ↦ ?_⟩
  · simp_rw [collapseSlotAssign_apply, ← Fintype.sum_sigma']
    exact hfull.sum_row_eq_one k
  · rw [show (∑ k : Fin K, collapseSlotAssign y (Optimization.assignmentMatrix σ) k n) =
        ∑ j : Fin (y n).toNat, ∑ k : Fin K, Optimization.assignmentMatrix σ k ⟨n, j⟩ by
      simp_rw [collapseSlotAssign_apply]; exact Finset.sum_comm]
    simp_rw [hcol_slot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (Int.toNat_of_nonneg (hy0 n))
  · by_cases hn : (σ k).1 = n
    · right
      let j₀ : Fin (y n).toNat := hn ▸ (σ k).2
      have hσ : σ k = ⟨n, j₀⟩ := Sigma.ext hn (by cases hn; rfl)
      rw [collapseSlotAssign_apply, Finset.sum_eq_single j₀]
      · simp [hσ]
      · intro j _ hj
        exact Optimization.assignmentMatrix_of_ne σ fun heq ↦
          hj (eq_of_heq (Sigma.ext_iff.mp (hσ.symm.trans heq)).2).symm
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · left
      rw [collapseSlotAssign_apply]
      exact Finset.sum_eq_zero fun j _ ↦
        Optimization.assignmentMatrix_of_ne σ fun heq ↦ hn (congrArg Sigma.fst heq)

private lemma exists_embedding_of_isP3Feasible {K N : ℕ} {y : Fin N → ℤ} {x : Fin K → Fin N → ℝ}
    (hx : IsP3Feasible y x) :
    ∃ σ : Fin K ↪ LapSlotType y,
      collapseSlotAssign y (Optimization.assignmentMatrix σ) = x := by
  classical
  rcases isP3Feasible_iff.mp hx with ⟨hrow, hcol, hbin⟩
  have hx01 (k : Fin K) (n : Fin N) : 0 ≤ x k n :=
    (hbin k n).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have huniq (k : Fin K) : ∃! n : Fin N, x k n = 1 := by
    have hex : ∃ n : Fin N, x k n = 1 := by
      by_contra hn; push Not at hn
      have hz : ∀ n, x k n = 0 := fun n ↦ (hbin k n).resolve_right (hn n)
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun n _ ↦ hz n, hrow k]
    obtain ⟨n₀, hn₀⟩ := hex
    refine ⟨n₀, hn₀, fun n₁ hn₁ ↦ by_contra fun hne ↦ ?_⟩
    have hle := Finset.single_le_sum (fun n _ ↦ hx01 k n) (Finset.mem_univ n₀)
    have hadd := Finset.add_sum_erase Finset.univ (x k) (Finset.mem_univ n₁)
    have hle' := Finset.single_le_sum (fun n _ ↦ hx01 k n)
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ n₀⟩)
    linarith [hrow k]
  let bs : Fin K → Fin N := fun k ↦ Classical.choose (huniq k)
  have hbs_spec (k : Fin K) : x k (bs k) = 1 ∧ ∀ n, x k n = 1 → n = bs k :=
    Classical.choose_spec (huniq k)
  have hbs_iff (k : Fin K) (n : Fin N) : bs k = n ↔ x k n = 1 :=
    ⟨fun h ↦ h ▸ (hbs_spec k).1, fun h ↦ ((hbs_spec k).2 n h).symm⟩
  let fib : Fin N → Finset (Fin K) := fun n ↦ Finset.univ.filter fun k ↦ bs k = n
  have hcard (n : Fin N) : (fib n).card = (y n).toNat := by
    have hsum_eq : ((fib n).card : ℝ) = (y n : ℝ) := by
      rw [← hcol n, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · exact ((hbs_iff k n).mp hk).symm
      · exact ((hbin k n).resolve_right fun h1 ↦ hk ((hbs_iff k n).mpr h1)).symm
    have hcast : ((fib n).card : ℤ) = y n := by exact_mod_cast hsum_eq
    omega
  let eqv (n : Fin N) : fib n ≃ Fin (y n).toNat := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hcard n])
  let fMap : Fin K → LapSlotType y := fun k ↦ ⟨bs k, eqv (bs k) ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, rfl⟩⟩⟩
  have heqv_heq : ∀ {n₁ n₂ : Fin N} (hn : n₁ = n₂) {a₁ : fib n₁} {a₂ : fib n₂},
      HEq (eqv n₁ a₁) (eqv n₂ a₂) → (a₁ : Fin K) = (a₂ : Fin K) := by
    intro n₁ n₂ hn a₁ a₂ h; subst hn
    exact congrArg Subtype.val ((eqv n₁).injective (eq_of_heq h))
  have hf_inj : Function.Injective fMap := fun k₁ k₂ heq ↦
    heqv_heq (Sigma.ext_iff.mp heq).1 (Sigma.ext_iff.mp heq).2
  refine ⟨⟨fMap, hf_inj⟩, ?_⟩
  ext k n
  rw [collapseSlotAssign_apply]
  by_cases hn : bs k = n
  · have hk1 : x k n = 1 := (hbs_iff k n).mp hn
    let j₀ : Fin (y n).toNat := hn ▸ eqv (bs k) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
    have hσ : (⟨fMap, hf_inj⟩ : Fin K ↪ LapSlotType y) k = ⟨n, j₀⟩ :=
      Sigma.ext hn (by cases hn; rfl)
    rw [hk1, Finset.sum_eq_single j₀]
    · simp [hσ]
    · intro j _ hj
      exact Optimization.assignmentMatrix_of_ne ⟨fMap, hf_inj⟩ fun heq ↦
        hj (eq_of_heq (Sigma.ext_iff.mp (hσ.symm.trans heq)).2).symm
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hk0 : x k n = 0 := (hbin k n).resolve_right fun h1 ↦ hn ((hbs_iff k n).mpr h1)
    rw [hk0]
    exact Finset.sum_eq_zero fun j _ ↦
      Optimization.assignmentMatrix_of_ne ⟨fMap, hf_inj⟩ fun heq ↦
        hn (congrArg Sigma.fst heq)

private lemma exists_binary_isMaxOn_relaxed_colSum {K N : ℕ} {y : Fin N → ℤ}
    (w : Fin K → Fin N → ℝ) (hy0 : ∀ n, 0 ≤ y n) (hysum : ∑ n, y n = (K : ℤ)) :
    ∃ xStar : Fin K → Fin N → ℝ, IsP3Feasible y xStar ∧
      IsMaxOn (fun x ↦ ∑ k, ∑ n, x k n * w k n) {x | IsP3RelaxedFeasible y x} xStar := by
  classical
  have hcard : Fintype.card (Fin K) ≤ Fintype.card (LapSlotType y) := by
    rw [Fintype.card_fin, card_lapSlotType hy0 hysum]
  obtain ⟨σ, u, v, huv, heq⟩ :=
    Optimization.exists_optimal_bipartite_assignment (fun k (s : LapSlotType y) ↦ w k s.1) hcard
  let xStar := collapseSlotAssign y (Optimization.assignmentMatrix σ)
  refine ⟨xStar, isP3Feasible_of_embedding hy0 hysum σ, fun x hx ↦ ?_⟩
  rcases isP3RelaxedFeasible_iff.mp hx with ⟨hrow, hcol, h01⟩
  have hzero_y : ∀ n : Fin N, y n = 0 → ∀ k, x k n = 0 := fun n hyn k ↦ by
    have hsum0 : ∑ k' : Fin K, x k' n = 0 := by rw [hcol n, hyn, Int.cast_zero]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ (h01 k' n).1).mp hsum0 k
      (Finset.mem_univ k)
  let ρ : Fin K → LapSlotType y → ℝ := fun k s ↦ x k s.1 / (y s.1 : ℝ)
  have hρ_nn (k : Fin K) (s : LapSlotType y) : 0 ≤ ρ k s :=
    div_nonneg (h01 k s.1).1 (by exact_mod_cast hy0 s.1)
  have hρ_row (k : Fin K) : ∑ s : LapSlotType y, ρ k s = 1 := by
    rw [Fintype.sum_sigma, ← hrow k]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hyn : y n = 0
    · simp [hyn, hzero_y n hyn k]
    · have hyn_pos : 0 < y n := lt_of_le_of_ne (hy0 n) (Ne.symm hyn)
      have hy_cast : ((y n).toNat : ℝ) = (y n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hy0 n)
      rw [hy_cast, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hyn_pos.ne')]
  have hρ_col (s : LapSlotType y) : ∑ k : Fin K, ρ k s = 1 := by
    have hpos : 0 < (y s.1).toNat := Fin.pos s.2
    have hyn_pos : 0 < y s.1 := by omega
    simp only [ρ, div_eq_mul_inv, ← Finset.sum_mul, hcol s.1]
    exact mul_inv_cancel₀ (Int.cast_ne_zero.mpr hyn_pos.ne')
  have hobj_x : ∑ k, ∑ n, x k n * w k n = ∑ k, ∑ s : LapSlotType y, ρ k s * w k s.1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hyn : y n = 0
    · simp [hyn, hzero_y n hyn k]
    · have hy_cast : ((y n).toNat : ℝ) = (y n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hy0 n)
      have hyR : (y n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hyn
      rw [hy_cast, ← mul_assoc, mul_div_cancel₀ _ hyR]
  have hweak : ∑ k, ∑ s : LapSlotType y, ρ k s * w k s.1 ≤ ∑ k, u k + ∑ s : LapSlotType y, v s := by
    calc ∑ k, ∑ s : LapSlotType y, ρ k s * w k s.1
        ≤ ∑ k, ∑ s : LapSlotType y, ρ k s * (u k + v s) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (huv.2 k s) (hρ_nn k s)
      _ = (∑ k, (∑ s : LapSlotType y, ρ k s) * u k) +
            ∑ s : LapSlotType y, (∑ k, ρ k s) * v s := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [Finset.sum_comm (f := fun k s ↦ ρ k s * v s)]
          simp_rw [← Finset.sum_mul]
      _ = ∑ k, u k + ∑ s : LapSlotType y, v s := by
          simp_rw [hρ_row, one_mul, hρ_col, one_mul]
  change ∑ k, ∑ n, x k n * w k n ≤ ∑ k, ∑ n, xStar k n * w k n
  rw [hobj_x, show ∑ k, ∑ n, xStar k n * w k n = ∑ k, w k (σ k).1 from
    sum_lapSlotType_collapse w σ, heq]
  exact hweak

/-- **Theorem 3 (`\label{pro1}`, Part 1 — `(P1)` to `(P3)` and LAP equivalence)**:
For any `y ∈ intLoadFeasSet M K`, `(P1)` restricted to column sums `y` is equivalent to `(P3)`, and
feasible `(P3)` assignments correspond cleanly to injective slot assignments `Fin K ↪ LapSlotType y`
with equal linear objective value. -/
theorem theorem3_p1_to_p3_and_lap_equiv {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    {M : Fin N → ℕ} {y : Fin N → ℤ} (hy : y ∈ intLoadFeasSet M K) :
    (∀ x : Fin K → Fin N → ℝ,
      (x ∈ p1FeasibleSet M ∧ ∀ n, ∑ k, x k n = (y n : ℝ)) ↔ IsP3Feasible y x) ∧
    (∀ x : Fin K → Fin N → ℝ, IsP3Feasible y x → p1Obj ω r f d lam x0 c x =
      ∑ k, ∑ n, x k n * p3Coeff ω r f d lam x0 c y k n) ∧
    (∀ σ : Fin K ↪ LapSlotType y,
      let x := collapseSlotAssign y (Optimization.assignmentMatrix σ)
      IsP3Feasible y x ∧ ∑ k, ∑ n, x k n * p3Coeff ω r f d lam x0 c y k n =
        ∑ k, lapP3Weight ω r f d lam x0 c y k (σ k)) ∧
    (∀ x : Fin K → Fin N → ℝ, IsP3Feasible y x → ∃ σ : Fin K ↪ LapSlotType y,
      collapseSlotAssign y (Optimization.assignmentMatrix σ) = x ∧
      ∑ k, ∑ n, x k n * p3Coeff ω r f d lam x0 c y k n =
        ∑ k, lapP3Weight ω r f d lam x0 c y k (σ k)) := by
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ (mem_intLoadFeasSet_iff.mp hy).1 n |>.1
  have hysum : ∑ n, y n = (K : ℤ) := (mem_intLoadFeasSet_iff.mp hy).2
  refine ⟨fun x ↦ ⟨fun ⟨hxP1, hcol⟩ ↦ isP3Feasible_iff.mpr
      ⟨(isP1Feasible_iff.mp (mem_p1FeasibleSet_iff.mp hxP1)).1, hcol,
        (isP1Feasible_iff.mp (mem_p1FeasibleSet_iff.mp hxP1)).2.2⟩,
      fun hxP3 ↦ ⟨mem_p1FeasibleSet_iff.mpr (isP1Feasible_of_isP3Feasible hy hxP3),
        (isP3Feasible_iff.mp hxP3).2.1⟩⟩,
    fun _ hx ↦ p1Obj_eq_p3Obj_of_isP3Feasible ω r f d lam x0 c hx,
    fun σ ↦ ⟨isP3Feasible_of_embedding hy0 hysum σ,
      sum_lapSlotType_collapse (p3Coeff ω r f d lam x0 c y) σ⟩,
    fun x hx ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_embedding_of_isP3Feasible hx
  refine ⟨σ, hσ, ?_⟩
  rw [← hσ]
  exact sum_lapSlotType_collapse (p3Coeff ω r f d lam x0 c y) σ

/-- **Theorem 3 (`\label{pro1}`, Part 2 — continuous relaxation integrality)**:
For any `y ∈ intLoadFeasSet M K`, Hungarian duality produces a binary assignment `xStar`
satisfying `IsP3Feasible y xStar` (hence `IsP1Feasible M xStar`) that maximizes `(P3)` over the
entire continuous relaxation `{x | IsP3RelaxedFeasible y x}` (and hence over
`{x | IsP3Feasible y x}`). -/
theorem theorem3_p3_continuous_relaxation_integrality {K N : ℕ} (ω : Fin K → ℝ)
    (r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ)
    (c : Fin K → Fin N → Fin N → ℝ) {M : Fin N → ℕ} {y : Fin N → ℤ}
    (hy : y ∈ intLoadFeasSet M K) :
    ∃ xStar : Fin K → Fin N → ℝ, IsP3Feasible y xStar ∧ IsP1Feasible M xStar ∧
      IsMaxOn (fun x ↦ ∑ k, ∑ n, x k n * p3Coeff ω r f d lam x0 c y k n)
        {x | IsP3RelaxedFeasible y x} xStar ∧
      IsMaxOn (p1Obj ω r f d lam x0 c)
        {x ∈ p1FeasibleSet M | ∀ n, ∑ k, x k n = (y n : ℝ)} xStar := by
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ (mem_intLoadFeasSet_iff.mp hy).1 n |>.1
  have hysum : ∑ n, y n = (K : ℤ) := (mem_intLoadFeasSet_iff.mp hy).2
  obtain ⟨xStar, hxP3, hxMax⟩ :=
    exists_binary_isMaxOn_relaxed_colSum (p3Coeff ω r f d lam x0 c y) hy0 hysum
  refine ⟨xStar, hxP3, isP1Feasible_of_isP3Feasible hy hxP3, hxMax, fun x ⟨hxP1, hcol⟩ ↦ ?_⟩
  have hxP3' : IsP3Feasible y x := isP3Feasible_iff.mpr
    ⟨(isP1Feasible_iff.mp (mem_p1FeasibleSet_iff.mp hxP1)).1, hcol,
      (isP1Feasible_iff.mp (mem_p1FeasibleSet_iff.mp hxP1)).2.2⟩
  have hxRel : IsP3RelaxedFeasible y x := isP3RelaxedFeasible_iff.mpr
    ⟨(isP3Feasible_iff.mp hxP3').1, (isP3Feasible_iff.mp hxP3').2.1,
      fun k n ↦ ((isP3Feasible_iff.mp hxP3').2.2 k n).elim
        (fun h ↦ ⟨by linarith, by linarith⟩) (fun h ↦ ⟨by linarith, by linarith⟩)⟩
  change p1Obj ω r f d lam x0 c x ≤ p1Obj ω r f d lam x0 c xStar
  rw [p1Obj_eq_p3Obj_of_isP3Feasible ω r f d lam x0 c hxP3',
    p1Obj_eq_p3Obj_of_isP3Feasible ω r f d lam x0 c hxP3]
  exact hxMax hxRel

/-! ### 2. Proposition 1 (`\label{pro10}`) and Algorithm 2 (`\label{alg:2}`) -/

/-- Existence of a top-`s` fractional-part subset for `\eqref{eqn:round}` with `s ≤ N` (and
`s ≤ N - 1` when `0 < N`). -/
theorem exists_round_subset {N K : ℕ} {y' : Fin N → ℝ} (hysum : ∑ n, y' n = (K : ℝ)) :
    let s := (Optimization.roundingDeficit K y').toNat
    s ≤ N ∧ (0 < N → s ≤ N - 1) ∧
      ∃ S : Finset (Fin N), Optimization.IsTopFractionalSubset y' s S := by
  intro s
  have hs_le : s ≤ N := by
    simpa [s, Fintype.card_fin] using (Optimization.roundingDeficit_le_card hysum)
  have hs_lt (hN : 0 < N) : s ≤ N - 1 := by
    have hlt1 : ∀ n : Fin N, y' n - (⌊y' n⌋ : ℝ) < 1 := fun n ↦ by
      linarith [Int.lt_floor_add_one (y' n)]
    have hsum_lt : ∑ n : Fin N, (y' n - (⌊y' n⌋ : ℝ)) < (N : ℝ) := by
      simpa using Finset.sum_lt_sum_of_nonempty (⟨⟨0, hN⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin N)).Nonempty) fun n _ ↦ hlt1 n
    rw [Finset.sum_sub_distrib, hysum] at hsum_lt
    have hdef_lt : ((Optimization.roundingDeficit K y' : ℤ) : ℝ) < (N : ℝ) := by
      rw [Optimization.roundingDeficit_def]; push_cast; exact hsum_lt
    have hdef_int : Optimization.roundingDeficit K y' < (N : ℤ) := Int.cast_lt.mp hdef_lt
    omega
  exact ⟨hs_le, hs_lt, Optimization.exists_isTopFractionalSubset y'
    (by simpa [Fintype.card_fin] using hs_le)⟩

/-- **Proposition 1 (`\label{pro10}`), Parts a & b**: Rounding `y'` via `Optimization.simplexRound`
yields `yHat ∈ intLoadFeasSet M K` (satisfying both `0 ≤ yHat n ≤ M n` and `0 ≤ yHat n ≤ K`) that
simultaneously minimizes `‖y - y'‖_q` for all `q ≥ 1` and `‖y - y'‖_∞` over `intLoadFeasSet M K`. -/
theorem prop1_rounding_optimal {N K : ℕ} {M : Fin N → ℕ} {y' : Fin N → ℝ}
    {S : Finset (Fin N)} (hy'box : ∀ n, 0 ≤ y' n ∧ y' n ≤ (M n : ℝ))
    (hysum : ∑ n, y' n = (K : ℝ))
    (hS : Optimization.IsTopFractionalSubset y' (Optimization.roundingDeficit K y').toNat S) :
    let yHat := Optimization.simplexRound y' S
    yHat ∈ intLoadFeasSet M K ∧ (∀ n, 0 ≤ yHat n ∧ yHat n ≤ (K : ℤ)) ∧
      (∀ q : ℝ, 1 ≤ q → ∀ y ∈ intLoadFeasSet M K,
        ∑ n, |(yHat n : ℝ) - y' n| ^ q ≤ ∑ n, |(y n : ℝ) - y' n| ^ q) ∧
      (∀ hN : 0 < N, ∀ y ∈ intLoadFeasSet M K,
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ |(yHat n : ℝ) - y' n|) ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ |(y n : ℝ) - y' n|)) := by
  intro yHat
  have hmem := Optimization.simplexRound_mem_simplexIntegerSet hy'box hysum hS
  have hmem_int : yHat ∈ intLoadFeasSet M K := mem_intLoadFeasSet_iff.mpr
    (Optimization.mem_simplexIntegerSet_iff.mp hmem)
  refine ⟨hmem_int, fun n ↦ ⟨(mem_intLoadFeasSet_iff.mp hmem_int).1 n |>.1,
      Optimization.simplexRound_le_K S (fun j ↦ (hy'box j).1) hysum.le n⟩,
    fun q hq y hy ↦ Optimization.simplexRound_isMinOn_lq M K y' S hysum hS q hq y
      (Optimization.mem_simplexIntegerSet_iff.mpr (mem_intLoadFeasSet_iff.mp hy)),
    fun hN y hy ↦ ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Optimization.simplexRound_isMinOn_linf M K y' S hysum hS y
    (Optimization.mem_simplexIntegerSet_iff.mpr (mem_intLoadFeasSet_iff.mp hy))

/-- **Algorithm 2 (`\label{alg:2}`, Stage 2 Integer Recovery)**: given any relaxed `(x', y')` in
`relaxedFeasSet M` with `∑ n, y' n = K` (guaranteed for optimal solutions of `(P1')`), rounding `y'`
via Proposition 1 and solving `(P3)` via Theorem 3 recovers a `(P1)`-feasible binary assignment
`xHat` with integer loads `yHat ∈ intLoadFeasSet M K` achieving the optimal `(P1)` utility among all
assignments realizing `yHat`. -/
theorem alg2_integer_recovery {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    {M : Fin N → ℕ} {x' : Fin K → Fin N → ℝ} {y' : Fin N → ℝ}
    (hx'y' : (x', y') ∈ relaxedFeasSet M) (hysum : ∑ n, y' n = (K : ℝ)) :
    ∃ (yHat : Fin N → ℤ) (xHat : Fin K → Fin N → ℝ),
      yHat ∈ intLoadFeasSet M K ∧
      (∀ y ∈ intLoadFeasSet M K, ∑ n, |(yHat n : ℝ) - y' n| ≤ ∑ n, |(y n : ℝ) - y' n|) ∧
      xHat ∈ p1FeasibleSet M ∧ (∀ n, ∑ k, xHat k n = (yHat n : ℝ)) ∧
      IsMaxOn (p1Obj ω r f d lam x0 c)
        {x ∈ p1FeasibleSet M | ∀ n, ∑ k, x k n = (yHat n : ℝ)} xHat := by
  have hy'box : ∀ n, 0 ≤ y' n ∧ y' n ≤ (M n : ℝ) :=
    (isP1RelaxedFeasible_iff.mp (mem_relaxedFeasSet_iff.mp hx'y')).2.2.2
  obtain ⟨_, _, S, hS⟩ := exists_round_subset hysum
  have hP1 := prop1_rounding_optimal (M := M) hy'box hysum hS
  obtain ⟨xHat, hxHat_P3, hxHat_P1, _, hxHat_max⟩ :=
    theorem3_p3_continuous_relaxation_integrality ω r f d lam x0 c hP1.1
  refine ⟨Optimization.simplexRound y' S, xHat, hP1.1, fun y hy ↦ ?_,
    mem_p1FeasibleSet_iff.mpr hxHat_P1, (isP3Feasible_iff.mp hxHat_P3).2.1, hxHat_max⟩
  simpa using hP1.2.2.1 1 le_rfl y hy

/-! ### 3. Section 3.5: Radio Resource Allocation (RRA) Extension -/

/-- Offloading rate `R_{k,n}(b_{k,n})` under orthogonal RB allocation `\eqref{eqn:bwob1}`, honoring
the explicit `b_{k,n} = 0 ⇒ R_{k,n} = 0` convention (`multicell_MEC.tex:458`). -/
noncomputable def rraOffloadRate (η F b : ℝ) : ℝ :=
  if b = 0 then 0 else 1 / (1 / (b * η) + 1 / F)
theorem rraOffloadRate_def : rraOffloadRate =
    fun η F b ↦ if b = 0 then 0 else 1 / (1 / (b * η) + 1 / F) := by rfl

theorem rraOffloadRate_eq_mul_div {η F b : ℝ} (hη : 0 < η) (hF : 0 < F) (hb : 0 ≤ b) :
    rraOffloadRate η F b = (b * η * F) / (F + b * η) := by
  rw [rraOffloadRate_def]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · simp only [hbpos.ne', ↓reduceIte]
    have hden1 : b * η ≠ 0 := (mul_pos hbpos hη).ne'
    have hden2 : F + b * η ≠ 0 := (add_pos hF (mul_pos hbpos hη)).ne'
    field_simp [hden1, hF.ne', hden2]

/-- Objective of the coupled JMH + RRA problem `\eqref{eqn:bwob1}`. -/
noncomputable def rraObj {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (x b : Fin K → Fin N → ℝ) : ℝ :=
  ∑ k, ∑ n, x k n * ω k * rraOffloadRate (η k n)
      (f k n * (1 + d n) ^ (1 - ∑ k', x k' n)) (b k n) -
    lam * ∑ k, jmhUserCost x0 x c k

/-- Equivalence of `∑ k, x k n * b k n ≤ B n` and `∑ k, b k n ≤ B n` (`multicell_MEC.tex:458`)
for any binary `(P1)`-feasible `x` and `b ≥ 0`. -/
theorem rra_coupling_budget_equiv {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (B : Fin N → ℝ) {x b : Fin K → Fin N → ℝ} (hbin : ∀ k n, x k n = 0 ∨ x k n = 1)
    (hb : ∀ k n, 0 ≤ b k n) (hcap : ∀ n, ∑ k, x k n * b k n ≤ B n) :
    let b' : Fin K → Fin N → ℝ := fun k n ↦ x k n * b k n
    (∀ k n, 0 ≤ b' k n) ∧ (∀ n, ∑ k, b' k n ≤ B n) ∧
      rraObj ω η f d lam x0 c x b' = rraObj ω η f d lam x0 c x b := by
  intro b'
  refine ⟨fun k n ↦ mul_nonneg ((hbin k n).elim (· ▸ le_rfl) (· ▸ zero_le_one)) (hb k n),
    hcap, ?_⟩
  simp only [rraObj]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rcases hbin k n with h | h <;> simp [b', h]

/-- Guarded RB subtractive-cost term `α_{k,n} β_{k,n} / (b_{k,n} η_{k,n})` in
`\eqref{eqn:bwob2}`. -/
noncomputable def rraSubCostTerm (w η b : ℝ) : ℝ :=
  if w = 0 then 0 else w / (b * η)

/-- Closed-form optimal RB allocation `\eqref{eqn:bwob2}`+1 (`multicell_MEC.tex:473`) for the
continuous subtractive-form RRA subproblem at BS `n`. -/
noncomputable def rraOptRB {K N : ℕ} (α β η : Fin K → Fin N → ℝ) (B : Fin N → ℝ)
    (n : Fin N) (k : Fin K) : ℝ :=
  B n * Real.sqrt (α k n * β k n / η k n) / ∑ k', Real.sqrt (α k' n * β k' n / η k' n)
theorem rraOptRB_def {K N : ℕ} : rraOptRB (K := K) (N := N) = fun α β η B n k ↦
    B n * Real.sqrt (α k n * β k n / η k n) / ∑ k', Real.sqrt (α k' n * β k' n / η k' n) := by rfl

/-- Optimality of the closed-form RB allocation `\eqref{eqn:bwob2}`+1 over `0 < b`, `∑ b ≤ B n`
via Cauchy–Schwarz (also allowing zero weights `α_{k,n} β_{k,n} = 0`). -/
theorem rraOptRB_isMinOn {K N : ℕ} (α β η : Fin K → Fin N → ℝ) (B : Fin N → ℝ) (n : Fin N)
    (hB : 0 < B n) (hα : ∀ k, 0 ≤ α k n) (hβ : ∀ k, 0 ≤ β k n) (hη : ∀ k, 0 < η k n) :
    let bStar := rraOptRB α β η B n
    (∀ k, 0 ≤ bStar k) ∧ ∑ k, bStar k ≤ B n ∧
    ((∃ k, 0 < α k n * β k n) → ∑ k, bStar k = B n) ∧
    ∀ b : Fin K → ℝ, (∀ k, 0 < b k) → ∑ k, b k ≤ B n →
      ∑ k, rraSubCostTerm (α k n * β k n) (η k n) (bStar k) ≤
        ∑ k, rraSubCostTerm (α k n * β k n) (η k n) (b k) := by
  intro bStar
  let c : Fin K → ℝ := fun k ↦ Real.sqrt (α k n * β k n / η k n)
  let A : ℝ := ∑ k, c k
  have hc_nn (k : Fin K) : 0 ≤ c k := Real.sqrt_nonneg _
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ hc_nn k
  have hc_sq (k : Fin K) : c k ^ 2 = α k n * β k n / η k n :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (hα k) (hβ k)) (hη k).le)
  have hb_nn (k : Fin K) : 0 ≤ bStar k := div_nonneg (mul_nonneg hB.le (hc_nn k)) hA_nn
  have hsum_le : ∑ k, bStar k ≤ B n := by
    simp only [bStar, rraOptRB_def, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    change B n * A * A⁻¹ ≤ B n
    rw [← div_eq_mul_inv]
    by_cases hA0 : A = 0
    · simp [hA0, hB.le]
    · rw [mul_div_cancel_right₀ _ hA0]
  refine ⟨hb_nn, hsum_le, fun ⟨k₀, hk₀⟩ ↦ ?_, fun b hb_pos hB_le ↦ ?_⟩
  · have hc0 : 0 < c k₀ := Real.sqrt_pos.mpr (div_pos hk₀ (hη k₀))
    have hA_pos : 0 < A := lt_of_lt_of_le hc0
      (Finset.single_le_sum (fun k _ ↦ hc_nn k) (Finset.mem_univ k₀))
    simp only [bStar, rraOptRB_def, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    change B n * A * A⁻¹ = B n
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_right₀ _ hA_pos.ne'
  · by_cases hA0 : A = 0
    · have hc_zero (k : Fin K) : c k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hc_nn k').mp hA0 k (Finset.mem_univ k)
      have hw_zero (k : Fin K) : α k n * β k n = 0 := by
        have h := hc_sq k; rw [hc_zero k, zero_pow two_ne_zero] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right (hη k).ne'
      simp [rraSubCostTerm, hw_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hStar_val : ∑ k, rraSubCostTerm (α k n * β k n) (η k n) (bStar k) = A ^ 2 / B n := by
        calc ∑ k, rraSubCostTerm (α k n * β k n) (η k n) (bStar k)
            = ∑ k, c k * A / B n := Finset.sum_congr rfl fun k _ ↦ by
              rw [rraSubCostTerm]; split_ifs with hw
              · have hck : c k = 0 := by simp [c, hw]
                simp [hck]
              · have hcpos : 0 < c k := by
                  have hnn := mul_nonneg (hα k) (hβ k)
                  exact Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hnn (Ne.symm hw)) (hη k))
                have hdiv : α k n * β k n / (bStar k * η k n) =
                    (α k n * β k n / η k n) / bStar k := by
                  rw [div_div, mul_comm (η k n) (bStar k)]
                rw [hdiv, ← hc_sq k]
                dsimp only [bStar, rraOptRB]
                change c k ^ 2 / (B n * c k / A) = c k * A / B n
                field_simp [hB.ne', hA_pos.ne', hcpos.ne']
          _ = A ^ 2 / B n := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
              change A * A * (B n)⁻¹ = A ^ 2 * (B n)⁻¹; ring
      have hCS : 0 ≤ ∑ k, b k * (c k / b k - A / B n) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hb_pos k).le (sq_nonneg _)
      have hCS_exp : ∑ k, b k * (c k / b k - A / B n) ^ 2 =
          (∑ k, rraSubCostTerm (α k n * β k n) (η k n) (b k)) -
            2 * (A ^ 2 / B n) + (∑ k, b k) * (A / B n) ^ 2 := by
        have hterm (k : Fin K) : b k * (c k / b k - A / B n) ^ 2 =
            rraSubCostTerm (α k n * β k n) (η k n) (b k) -
              2 * (A / B n) * c k + b k * (A / B n) ^ 2 := by
          have hb0 := (hb_pos k).ne'; have hη0 := (hη k).ne'
          rw [rraSubCostTerm]; split_ifs with hw
          · have hck : c k = 0 := by simp [c, hw]
            rw [hck]; ring
          · have heq : α k n * β k n / (b k * η k n) = c k ^ 2 / b k := by
              rw [hc_sq k]; field_simp [hb0, hη0]
            rw [heq]; field_simp [hb0]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        change _ - 2 * (A / B n) * A + _ = _
        ring
      have hquad : (∑ k, b k) * (A / B n) ^ 2 ≤ A ^ 2 / B n := by
        calc (∑ k, b k) * (A / B n) ^ 2 ≤ B n * (A / B n) ^ 2 :=
              mul_le_mul_of_nonneg_right hB_le (sq_nonneg _)
          _ = A ^ 2 / B n := by field_simp [hB.ne']
      rw [hStar_val]; linarith

/-- Residual RRA utility `V_{k,n}(b_{k,n})` in `\eqref{eqn:bwob3}`. -/
noncomputable def rraResidualTerm {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (y : Fin N → ℤ) (k : Fin K) (n : Fin N) (b : ℝ) : ℝ :=
  ω k * rraOffloadRate (η k n) (f k n / (1 + d n) ^ ((y n : ℝ) - 1)) b -
    lam * ∑ j, x0 k j * c k j n

/-- Lagrangian relaxation objective `Z`-integrand for `(37)–(41)` (`\eqref{eqn:bwob4}`). -/
noncomputable def rraLagrangianObj {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (B : Fin N → ℝ) (y : Fin N → ℤ) (ν : Fin N → ℝ) (x b : Fin K → Fin N → ℝ) : ℝ :=
  ∑ k, ∑ n, x k n * (rraResidualTerm ω η f d lam x0 c y k n (b k n) - ν n * b k n) +
    ∑ n, ν n * B n

/-- Weak duality for the RRA residual problem `(37)–(41)`: any feasible `(x, b)` satisfies
`∑ k, ∑ n, x k n * V_{k,n}(b_{k,n}) ≤ rraLagrangianObj ... ν x b` for all `ν ≥ 0`. -/
theorem rra_residual_weak_duality {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (B : Fin N → ℝ) (y : Fin N → ℤ) {ν : Fin N → ℝ} {x b : Fin K → Fin N → ℝ}
    (hν : ∀ n, 0 ≤ ν n) (hcap : ∀ n, ∑ k, x k n * b k n ≤ B n) :
    ∑ k, ∑ n, x k n * rraResidualTerm ω η f d lam x0 c y k n (b k n) ≤
      rraLagrangianObj ω η f d lam x0 c B y ν x b := by
  rw [rraLagrangianObj]
  have hsum : ∑ k, ∑ n, x k n * (rraResidualTerm ω η f d lam x0 c y k n (b k n) - ν n * b k n) =
      (∑ k, ∑ n, x k n * rraResidualTerm ω η f d lam x0 c y k n (b k n)) -
        ∑ n, ν n * ∑ k, x k n * b k n := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hpen : ∑ n, ν n * ∑ k, x k n * b k n ≤ ∑ n, ν n * B n :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hcap n) (hν n)
  linarith

/-- Repaired closed-form optimal RB allocation `b*_{k,n}(ν_n)` maximizing `V_{k,n}(b) - ν_n b`
over `b ≥ 0`, including the missing `1 / η_{k,n}` inside `√(ω_k / (ν_n η_{k,n}))`. -/
noncomputable def rraOptRBResidual {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (y : Fin N → ℤ) (ν : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  (f k n / (1 + d n) ^ ((y n : ℝ) - 1)) *
    max 0 (Real.sqrt (ω k / (ν n * η k n)) - 1 / η k n)
theorem rraOptRBResidual_def {K N : ℕ} : rraOptRBResidual (K := K) (N := N) =
    fun ω η f d y ν k n ↦ (f k n / (1 + d n) ^ ((y n : ℝ) - 1)) *
      max 0 (Real.sqrt (ω k / (ν n * η k n)) - 1 / η k n) := by rfl

/-- Paper's un-scaled RB dual formula (`multicell_MEC.tex:492`), missing `/ η_{k,n}` inside `√`. -/
noncomputable def rraPaperRBResidual {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (y : Fin N → ℤ) (ν : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  (f k n / (1 + d n) ^ ((y n : ℝ) - 1)) *
    max 0 (Real.sqrt (ω k / ν n) - 1 / η k n)
theorem rraPaperRBResidual_def {K N : ℕ} : rraPaperRBResidual (K := K) (N := N) =
    fun ω η f d y ν k n ↦ (f k n / (1 + d n) ^ ((y n : ℝ) - 1)) *
      max 0 (Real.sqrt (ω k / ν n) - 1 / η k n) := by rfl

/-- Exact unique optimality of the repaired RB formula `rraOptRBResidual` over `b ≥ 0` for
every `ν_n > 0`, `η_{k,n} > 0`, `f_{k,n} > 0`, `d_n > 0`, `ω_k ≥ 0`. -/
theorem rraOptRBResidual_isMaxOn {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (y : Fin N → ℤ) (ν : Fin N → ℝ) (k : Fin K) (n : Fin N)
    (hω : 0 ≤ ω k) (hη : 0 < η k n) (hf : 0 < f k n) (hd : 0 < d n) (hν : 0 < ν n) :
    let bStar := rraOptRBResidual ω η f d y ν k n
    0 ≤ bStar ∧
      IsMaxOn (fun b ↦ rraResidualTerm ω η f d lam x0 c y k n b - ν n * b) (Set.Ici 0) bStar ∧
      ∀ b ≥ (0 : ℝ), b ≠ bStar →
        rraResidualTerm ω η f d lam x0 c y k n b - ν n * b <
          rraResidualTerm ω η f d lam x0 c y k n bStar - ν n * bStar := by
  intro bStar
  set F := f k n / (1 + d n) ^ ((y n : ℝ) - 1)
  have hF : 0 < F := div_pos hf (Real.rpow_pos_of_pos (by linarith) _)
  have hbStar_nn : 0 ≤ bStar := mul_nonneg hF.le (le_max_left _ _)
  have heval (b : ℝ) (hb : 0 ≤ b) :
      rraResidualTerm ω η f d lam x0 c y k n b - ν n * b =
        ω k * (b * η k n * F) / (F + b * η k n) - ν n * b - lam * ∑ j, x0 k j * c k j n := by
    rw [rraResidualTerm, rraOffloadRate_eq_mul_div hη hF hb]; ring
  have hdiff (b : ℝ) (hb : 0 ≤ b) :
      (rraResidualTerm ω η f d lam x0 c y k n bStar - ν n * bStar) -
        (rraResidualTerm ω η f d lam x0 c y k n b - ν n * b) =
      if Real.sqrt (ω k / (ν n * η k n)) ≤ 1 / η k n then
        b * ((ν n - ω k * η k n) * F + ν n * η k n * b) / (F + b * η k n)
      else (ν n * η k n / (F + b * η k n)) * (b - bStar) ^ 2 := by
    rw [heval bStar hbStar_nn, heval b hb]
    have hden_b : F + b * η k n ≠ 0 := (add_pos_of_pos_of_nonneg hF (mul_nonneg hb hη.le)).ne'
    split_ifs with hle
    · have hbStar0 : bStar = 0 := by
        dsimp only [bStar, rraOptRBResidual]; rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
      rw [hbStar0]; field_simp [hden_b]; ring
    · have hlt := lt_of_not_ge hle
      set s := Real.sqrt (ω k / (ν n * η k n))
      have hs_sq : s ^ 2 = ω k / (ν n * η k n) :=
        Real.sq_sqrt (div_nonneg hω (mul_pos hν hη).le)
      have hω_eq : ω k = ν n * η k n * s ^ 2 := by
        rw [hs_sq]; field_simp [(mul_pos hν hη).ne']
      have hbStar_eq : bStar = F * (s - 1 / η k n) := by
        dsimp only [bStar, rraOptRBResidual]; rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      have hden_star : F + bStar * η k n = F * η k n * s := by
        rw [hbStar_eq]; field_simp [hη.ne']; ring
      have hden_star_ne : F + bStar * η k n ≠ 0 := by
        rw [hden_star]; exact (mul_pos (mul_pos hF hη) (lt_trans (by positivity) hlt)).ne'
      rw [hω_eq, hden_star, hbStar_eq]
      field_simp [hden_b, hF.ne', hη.ne']; ring
  refine ⟨hbStar_nn, fun b hb ↦ sub_nonneg.mp ?_, fun b hb hne ↦ sub_pos.mp ?_⟩
  · rw [hdiff b hb]; split_ifs with hle
    · have h1 : Real.sqrt (ω k / (ν n * η k n)) ≤ Real.sqrt ((1 / η k n) ^ 2) := by
        rwa [Real.sqrt_sq (by positivity)]
      have h2 : ω k / (ν n * η k n) ≤ (1 / η k n) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (ω k / (ν n * η k n)),
          Real.sq_sqrt (div_nonneg hω (mul_pos hν hη).le), Real.sq_sqrt (sq_nonneg (1 / η k n))]
      have h3 : ω k * η k n ≤ ν n := by
        have hm := mul_le_mul_of_nonneg_right h2 (mul_pos hν (sq_pos_of_pos hη)).le
        have hl : ω k / (ν n * η k n) * (ν n * η k n ^ 2) = ω k * η k n := by
          field_simp [hν.ne', hη.ne']
        have hr : (1 / η k n) ^ 2 * (ν n * η k n ^ 2) = ν n := by field_simp [hη.ne']
        linarith
      exact div_nonneg (mul_nonneg hb (add_nonneg (mul_nonneg (sub_nonneg.mpr h3) hF.le)
        (mul_nonneg (mul_nonneg hν.le hη.le) hb)))
        (add_pos_of_pos_of_nonneg hF (mul_nonneg hb hη.le)).le
    · exact mul_nonneg
        (div_nonneg (mul_nonneg hν.le hη.le) (add_pos_of_pos_of_nonneg hF (mul_nonneg hb hη.le)).le)
        (sq_nonneg _)
  · rw [hdiff b hb]; split_ifs with hle
    · have hbStar0 : bStar = 0 := by
        dsimp only [bStar, rraOptRBResidual]; rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm (hbStar0 ▸ hne))
      have h1 : Real.sqrt (ω k / (ν n * η k n)) ≤ Real.sqrt ((1 / η k n) ^ 2) := by
        rwa [Real.sqrt_sq (by positivity)]
      have h2 : ω k / (ν n * η k n) ≤ (1 / η k n) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (ω k / (ν n * η k n)),
          Real.sq_sqrt (div_nonneg hω (mul_pos hν hη).le), Real.sq_sqrt (sq_nonneg (1 / η k n))]
      have h3 : ω k * η k n ≤ ν n := by
        have hm := mul_le_mul_of_nonneg_right h2 (mul_pos hν (sq_pos_of_pos hη)).le
        have hl : ω k / (ν n * η k n) * (ν n * η k n ^ 2) = ω k * η k n := by
          field_simp [hν.ne', hη.ne']
        have hr : (1 / η k n) ^ 2 * (ν n * η k n ^ 2) = ν n := by field_simp [hη.ne']
        linarith
      exact div_pos (mul_pos hb_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h3) hF.le)
        (mul_pos (mul_pos hν hη) hb_pos))) (add_pos_of_pos_of_nonneg hF (mul_nonneg hb hη.le))
    · exact mul_pos (div_pos (mul_pos hν hη) (add_pos_of_pos_of_nonneg hF (mul_nonneg hb hη.le)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- Concrete counterexample refuting the paper's un-scaled RB formula `rraPaperRBResidual`
(`multicell_MEC.tex:492`) at `η = 4, ν = 1, ω = 1, f = 1, d = 1, y = 1`. -/
theorem rra_paper_b_nu_counterexample :
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let η : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 4
    let f : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let x0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let c : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let y : Fin 1 → ℤ := fun _ ↦ 1
    let ν : Fin 1 → ℝ := fun _ ↦ 1
    let bPaper := rraPaperRBResidual ω η f d y ν 0 0
    let bOpt := rraOptRBResidual ω η f d y ν 0 0
    bPaper = 3 / 4 ∧ bOpt = 1 / 4 ∧
      rraResidualTerm ω η f d 0 x0 c y 0 0 bPaper - ν 0 * bPaper = 0 ∧
      rraResidualTerm ω η f d 0 x0 c y 0 0 bOpt - ν 0 * bOpt = 1 / 4 ∧
      bPaper ≠ bOpt ∧
      rraResidualTerm ω η f d 0 x0 c y 0 0 bPaper - ν 0 * bPaper <
        rraResidualTerm ω η f d 0 x0 c y 0 0 bOpt - ν 0 * bOpt := by
  intro ω η f d x0 c y ν bPaper bOpt
  have hP : bPaper = 3 / 4 := by
    simp [bPaper, rraPaperRBResidual, ω, η, f, d, y, ν]; norm_num
  have hO : bOpt = 1 / 4 := by
    simp only [bOpt, rraOptRBResidual, ω, η, f, d, y, ν]
    rw [show (1 / (1 * 4) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hvP : rraResidualTerm ω η f d 0 x0 c y 0 0 bPaper - ν 0 * bPaper = 0 := by
    rw [hP, rraResidualTerm, rraOffloadRate_eq_mul_div (by norm_num [η])
      (by norm_num [f, d, y]) (by norm_num)]
    simp [ω, η, f, d, y, ν]; norm_num
  have hvO : rraResidualTerm ω η f d 0 x0 c y 0 0 bOpt - ν 0 * bOpt = 1 / 4 := by
    rw [hO, rraResidualTerm, rraOffloadRate_eq_mul_div (by norm_num [η])
      (by norm_num [f, d, y]) (by norm_num)]
    simp [ω, η, f, d, y, ν]; norm_num
  refine ⟨hP, hO, hvP, hvO, by rw [hP, hO]; norm_num, by rw [hvP, hvO]; norm_num⟩

/-- Dual utility weight `U_{k,n}(ν_n) = V_{k,n}(b*_{k,n}(ν_n)) - ν_n b*_{k,n}(ν_n)` in
`\eqref{eqn:bwob5}`. -/
noncomputable def rraDualUtility {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (y : Fin N → ℤ) (ν : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  rraResidualTerm ω η f d lam x0 c y k n (rraOptRBResidual ω η f d y ν k n) -
    ν n * rraOptRBResidual ω η f d y ν k n

/-- **LAP reduction and continuous-relaxation optimality for `\eqref{eqn:bwob5}`**:
when `y ∈ intLoadFeasSet M K` and `ν > 0`, Hungarian duality returns a binary `(P3)`-feasible
assignment `xStar` maximizing `\eqref{eqn:bwob5}` over both binary and relaxed `(P3)` constraints
and achieving the dual bound `Z(ν)` against all `(x, b)` with `IsP3Feasible y x`, `b ≥ 0`. -/
theorem rra_dual_lap_optimal {K N : ℕ} (ω : Fin K → ℝ) (η f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (lam : ℝ) (x0 : Fin K → Fin N → ℝ) (c : Fin K → Fin N → Fin N → ℝ)
    (B : Fin N → ℝ) {M : Fin N → ℕ} {y : Fin N → ℤ} {ν : Fin N → ℝ}
    (hy : y ∈ intLoadFeasSet M K) (hω : ∀ k, 0 ≤ ω k) (hη : ∀ k n, 0 < η k n)
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hν : ∀ n, 0 < ν n) :
    let bStar := rraOptRBResidual ω η f d y ν
    ∃ xStar : Fin K → Fin N → ℝ, IsP3Feasible y xStar ∧ IsP1Feasible M xStar ∧
      IsMaxOn (fun x ↦ ∑ k, ∑ n, x k n * rraDualUtility ω η f d lam x0 c y ν k n +
        ∑ n, ν n * B n) {x | IsP3RelaxedFeasible y x} xStar ∧
      ∀ x b, IsP3Feasible y x → (∀ k n, 0 ≤ b k n) →
        rraLagrangianObj ω η f d lam x0 c B y ν x b ≤
          rraLagrangianObj ω η f d lam x0 c B y ν xStar bStar := by
  intro bStar
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ (mem_intLoadFeasSet_iff.mp hy).1 n |>.1
  have hysum : ∑ n, y n = (K : ℤ) := (mem_intLoadFeasSet_iff.mp hy).2
  obtain ⟨xStar, hxP3, hxMax⟩ :=
    exists_binary_isMaxOn_relaxed_colSum (rraDualUtility ω η f d lam x0 c y ν) hy0 hysum
  refine ⟨xStar, hxP3, isP1Feasible_of_isP3Feasible hy hxP3, fun x hx ↦
    add_le_add (hxMax hx) le_rfl, fun x b hxP3 hb ↦ ?_⟩
  rcases isP3Feasible_iff.mp hxP3 with ⟨hrow, hcol, hbin⟩
  have hterm (k : Fin K) (n : Fin N) :
      x k n * (rraResidualTerm ω η f d lam x0 c y k n (b k n) - ν n * b k n) ≤
        x k n * rraDualUtility ω η f d lam x0 c y ν k n := by
    have hx_nn : 0 ≤ x k n := (hbin k n).elim (· ▸ le_rfl) (· ▸ zero_le_one)
    exact mul_le_mul_of_nonneg_left
      ((rraOptRBResidual_isMaxOn ω η f d lam x0 c y ν k n (hω k) (hη k n) (hf k n)
        (hd n) (hν n)).2.1 (hb k n)) hx_nn
  have hxRel : IsP3RelaxedFeasible y x := isP3RelaxedFeasible_iff.mpr
    ⟨hrow, hcol, fun k n ↦ (hbin k n).elim
      (fun h ↦ ⟨by linarith, by linarith⟩) (fun h ↦ ⟨by linarith, by linarith⟩)⟩
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hterm k n
  have h2 := isMaxOn_iff.mp hxMax _ hxRel
  simp only [rraLagrangianObj, rraDualUtility] at *
  dsimp only [bStar]
  linarith

/-! ### 4. Concrete `K = 2, N = 2` Non-Vacuity Witness -/

/-- Concrete `K = 2, N = 2` witness jointly confirming
`theorem3_p3_continuous_relaxation_integrality`, `alg2_integer_recovery`, `rraOptRB_isMinOn`, and
`rraOptRBResidual_isMaxOn` on positive MEC parameters. -/
theorem sampleTwoCell_integerRecovery_nonvacuity :
    let ω : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let f : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let d : Fin 2 → ℝ := ![1, 1]
    let η : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let B : Fin 2 → ℝ := ![2, 2]
    let M : Fin 2 → ℕ := ![2, 2]
    let x0 : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 1 else 0
    let c : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ j n ↦ if j = n then 0 else 1
    let x' : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let y' : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℤ := ![1, 1]
    let α : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (x', y') ∈ relaxedFeasSet (K := 2) M ∧ ∑ n, y' n = (2 : ℝ) ∧
      (∃ (yHat : Fin 2 → ℤ) (xHat : Fin 2 → Fin 2 → ℝ),
        yHat ∈ intLoadFeasSet M 2 ∧ xHat ∈ p1FeasibleSet M ∧
        (∀ n, ∑ k, xHat k n = (yHat n : ℝ)) ∧
        IsMaxOn (p1Obj ω r f d 1 x0 c)
          {x ∈ p1FeasibleSet M | ∀ n, ∑ k, x k n = (yHat n : ℝ)} xHat) ∧
      (∀ n, ∑ k, rraOptRB α β η B n k = B n) ∧
      (∀ k n, IsMaxOn (fun b ↦ rraResidualTerm ω η f d 1 x0 c y k n b - ν n * b) (Set.Ici 0)
        (rraOptRBResidual ω η f d y ν k n)) ∧
      ∃ xStar : Fin 2 → Fin 2 → ℝ, IsP3Feasible y xStar ∧ IsP1Feasible M xStar := by
  intro ω r f d η B M x0 c x' y' y α β ν
  have hω : ∀ k, 0 ≤ ω k := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hη : ∀ k n, 0 < η k n := fun _ _ ↦ by norm_num [η]
  have hf : ∀ k n, 0 < f k n := fun _ _ ↦ by norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  have hν : ∀ n, 0 < ν n := fun n ↦ by fin_cases n <;> norm_num [ν]
  have hx'y' : (x', y') ∈ relaxedFeasSet (K := 2) M :=
    mem_relaxedFeasSet_iff.mpr (isP1RelaxedFeasible_iff.mpr
      ⟨fun _ ↦ by norm_num [x', Fin.sum_univ_two],
       fun n ↦ by fin_cases n <;> norm_num [x', y', Fin.sum_univ_two],
       fun _ _ ↦ by norm_num [x'],
       fun n ↦ by fin_cases n <;> norm_num [y', M]⟩)
  have hysum : ∑ n : Fin 2, y' n = (2 : ℝ) := by norm_num [y', Fin.sum_univ_two]
  obtain ⟨yHat, xHat, hyHat, _, hxHat_P1, hxHat_col, hxHat_max⟩ :=
    alg2_integer_recovery ω r f d 1 x0 c hx'y' hysum
  have hy_mem : y ∈ intLoadFeasSet M 2 := mem_intLoadFeasSet_iff.mpr
    ⟨fun n ↦ by fin_cases n <;> norm_num [y, M], by norm_num [y, Fin.sum_univ_two]⟩
  obtain ⟨xStar, hxStar_P3, hxStar_P1, _, _⟩ :=
    rra_dual_lap_optimal (ν := ν) ω η f d 1 x0 c B hy_mem hω hη hf hd hν
  refine ⟨hx'y', hysum, ⟨yHat, xHat, hyHat, hxHat_P1, hxHat_col, hxHat_max⟩, fun n ↦ ?_,
    fun k n ↦ (rraOptRBResidual_isMaxOn ω η f d 1 x0 c y ν k n
      (hω k) (hη k n) (hf k n) (hd n) (hν n)).2.1,
    ⟨xStar, hxStar_P3, hxStar_P1⟩⟩
  exact (rraOptRB_isMinOn α β η B n (by fin_cases n <;> norm_num [B])
    (fun _ ↦ by norm_num [α]) (fun _ ↦ by norm_num [β]) (fun _ ↦ by norm_num [η])).2.2.1
    ⟨0, by norm_num [α, β]⟩

end Papers.arxiv_2102_03036
