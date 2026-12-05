module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Kim Thang, Christoph Durr, "Online
   Primal-Dual Algorithms with Predictions for Packing Problems", arXiv:2110.00391,
   https://arxiv.org/abs/2110.00391. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_00391.Defs
public import Papers.arxiv_2110_00391.Submodular

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algorithm 1 (Continuous-Time Primal-Dual Packing) and Refutations of Section 2 Claims

Exact continuous-time ODE formulation of Algorithm 1 (`algo:packing`, `main.tex:458-494`) and
formal disproofs (under standard Lean axioms) of the refuted Section 2 claims in Nguyen Kim Thang
and Christoph Durr, *Online Primal-Dual Algorithms with Predictions for Packing Problems*
(`arXiv:2110.00391`):

* **Lemma 1** (`lem:bound-alpha`, `main.tex:522-536`): refuted by `refute_lemma_bound_alpha`.
* **Lemma 2** (`lem:packing-primal-feasible`, `main.tex:619-621`): packing feasibility refuted by
  `refute_lemma_packing_primal_feasible` (feasible prediction) and
  `refute_lemma_packing_primal_feasible_infeasible_pred` (infeasible prediction, unit weights);
  the sound configuration-distribution half is proved in `Defs.lean`
  (`isConfigPrimalFeasible_prodDist`).
* **Lemma 3** (unlabeled dual feasibility, `main.tex:688-690`): first dual constraint refuted by
  `refute_lemma_packing_dual_feasible` (`η = 1/2`, linear) and
  `refute_lemma_packing_dual_feasible_eta_one` (`η = 1`, non-submodular locally-smooth); the sound
  second dual constraint is proved in `algo1_dual_second_constraint`.
* **Theorem 1** (`thm:packing`, `main.tex:252-262`): universally refuted for every causal online
  algorithm and every `0 < η ≤ 1` by `refute_theorem_packing`.
* **Proposition 1** (`prop:max-submodular`, `main.tex:825-829`): universally refuted for every
  causal online algorithm, every `0 < η ≤ 1`, and every constant `c > 0` by
  `refute_proposition_max_submodular`.

## Main definitions

* `algo1BBar`, `algo1YTraj`, `algo1AlphaTraj`, `algo1StopTime`, `algo1State`, `algo1Run`,
  `algo1Gamma`, `algo1Beta`: exact continuous-time ODE formalization of Algorithm 1.

## Main results

* `hasDerivAt_algo1YTraj`, `hasDerivAt_algo1AlphaTraj`: exact differential equation verification.
* `algo1_dual_second_constraint`: sound second dual constraint (`main.tex:695-700`).
* `refute_lemma_bound_alpha`, `refute_lemma_packing_primal_feasible`,
  `refute_lemma_packing_primal_feasible_infeasible_pred`, `refute_lemma_packing_dual_feasible`,
  `refute_lemma_packing_dual_feasible_eta_one`, `refute_theorem_packing`,
  `refute_proposition_max_submodular`: formal disproofs under standard Lean axioms.
* `packing_standing_hypotheses_nonvacuous`: non-vacuity witness for standing hypotheses.
-/

public section

namespace Papers.arxiv_2110_00391

section Algorithm1

/-- Prefix prediction feasibility at arrival `e` (`main.tex:464, 486`). -/
def predPrefixFeasible {I : Type*} {n : ℕ} (inst : PackingInstance I n) (e : Fin n) : Prop :=
  ∀ i : I, ∑ e' : Fin n with e'.1 ≤ e.1, inst.b i e' * inst.predVec e' ≤ 1

/-- Modified constraint coefficients `b̄_{i,e}` in Algorithm 1 (`main.tex:464-467`):
`b̄_{i,e} = b_{i,e}` if `x^pred_e = 1` or the prediction is infeasible at `e`, and
`b_{i,e} / η` otherwise. -/
noncomputable def algo1BBar {I : Type*} {n : ℕ} (inst : PackingInstance I n) (η : ℝ)
    (i : I) (e : Fin n) : ℝ :=
  let _ := Classical.dec (predPrefixFeasible inst e)
  if inst.xPred e = true ∨ ¬ predPrefixFeasible inst e then inst.b i e else inst.b i e / η

/-- Continuous-time primal trajectory `y(τ)` during element `e`'s loop (`main.tex:474`):
`dy_e/dτ = 1 / (g * L)` where `g = ∇_e F(y)` and `L = ln(1 + d * ρ̄)`. -/
noncomputable def algo1YTraj {n : ℕ} (y : Fin n → ℝ) (e : Fin n) (g L τ : ℝ) : Fin n → ℝ :=
  Function.update y e (y e + τ / (g * L))

/-- Continuous-time dual trajectory `α(τ)` during element `e`'s loop (`main.tex:480, 558, 731`):
unique exact solution to `dα_i/dτ = (b̄_{i,e} * α_i) / g + 1 / (d * λ)` for `b̄_{i,e} > 0`, and
constant `α_i` for `b̄_{i,e} = 0`. -/
noncomputable def algo1AlphaTraj {I : Type*} {n : ℕ} (bBar : I → Fin n → ℝ)
    (α : I → ℝ) (e : Fin n) (g d lam τ : ℝ) (i : I) : ℝ :=
  if 0 < bBar i e then
    (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * τ) - g / (bBar i e * d * lam)
  else α i

/-- Exact ODE verification for `y_e(τ)`: `dy_e/dτ = 1 / (g * L)` (`main.tex:474`). -/
theorem hasDerivAt_algo1YTraj {n : ℕ} (y : Fin n → ℝ) (e : Fin n) (g L τ : ℝ) :
    HasDerivAt (fun s ↦ algo1YTraj y e g L s e) (1 / (g * L)) τ := by
  have heq : (fun s ↦ algo1YTraj y e g L s e) = fun s ↦ y e + s * (1 / (g * L)) := by
    ext s
    simp [algo1YTraj, div_eq_mul_inv]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 / (g * L))) (1 * (1 / (g * L))) τ :=
    (hasDerivAt_id τ).mul_const (1 / (g * L))
  have h := (hasDerivAt_const τ (y e)).fun_add h1
  convert h using 1
  ring

/-- Exact ODE verification for `α_i(τ)` when `b̄_{i,e} > 0` and `g ≠ 0`:
`dα_i/dτ = (b̄_{i,e} * α_i(τ)) / g + 1 / (d * λ)` (`main.tex:480, 558, 731`). -/
theorem hasDerivAt_algo1AlphaTraj {I : Type*} {n : ℕ} (bBar : I → Fin n → ℝ)
    (α : I → ℝ) (e : Fin n) {g d lam : ℝ} (hg : g ≠ 0) (τ : ℝ) {i : I}
    (hb : 0 < bBar i e) :
    HasDerivAt (fun s ↦ algo1AlphaTraj bBar α e g d lam s i)
      (bBar i e * algo1AlphaTraj bBar α e g d lam τ i / g + 1 / (d * lam)) τ := by
  have heq : (fun s ↦ algo1AlphaTraj bBar α e g d lam s i) =
      fun s ↦ (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * s) -
        g / (bBar i e * d * lam) := by
    ext s
    simp [algo1AlphaTraj, hb]
  rw [heq]
  have hexp : HasDerivAt (fun s ↦ Real.exp ((bBar i e / g) * s))
      (Real.exp ((bBar i e / g) * τ) * (bBar i e / g)) τ := by
    have hlin : HasDerivAt (fun s ↦ (bBar i e / g) * s) (bBar i e / g) τ := by
      simpa using (hasDerivAt_id τ).const_mul (bBar i e / g)
    exact hlin.exp
  have hfull := (hexp.const_mul (α i + g / (bBar i e * d * lam))).fun_sub
    (hasDerivAt_const τ (g / (bBar i e * d * lam)))
  convert hfull using 1
  simp only [algo1AlphaTraj, hb, ↓reduceIte]
  field_simp [hb.ne', hg]
  ring

theorem algo1YTraj_zero {n : ℕ} (y : Fin n → ℝ) (e : Fin n) (g L : ℝ) :
    algo1YTraj y e g L 0 = y := by
  ext e'
  by_cases h : e' = e
  · subst h; simp [algo1YTraj]
  · simp [algo1YTraj, h]

theorem algo1AlphaTraj_zero {I : Type*} {n : ℕ} (bBar : I → Fin n → ℝ)
    (α : I → ℝ) (e : Fin n) (g d lam : ℝ) :
    algo1AlphaTraj bBar α e g d lam 0 = α := by
  ext i
  by_cases h : 0 < bBar i e <;> simp [algo1AlphaTraj, h]

private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence and uniqueness of the while-loop stopping time `τ* > 0` where
`∑ i, b̄_{i,e} * α_i(τ*) = g / λ`. -/
theorem existsUnique_algo1StopTime {I : Type*} [Fintype I] {n : ℕ}
    (bBar : I → Fin n → ℝ) (α : I → ℝ) (e : Fin n) {g d lam : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hlam : 0 < lam)
    (hα : ∀ i, 0 ≤ α i) (hb_nn : ∀ i, 0 ≤ bBar i e)
    (hpos : ∃ i, 0 < bBar i e) (hstart : ∑ i, bBar i e * α i < g / lam) :
    ∃! τ : ℝ, 0 < τ ∧ ∑ i, bBar i e * algo1AlphaTraj bBar α e g d lam τ i = g / lam := by
  let Φ : ℝ → ℝ := fun τ ↦ ∑ i, bBar i e * algo1AlphaTraj bBar α e g d lam τ i
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sum_real Finset.univ _ fun i _ ↦ continuous_const.mul ?_
    by_cases h : 0 < bBar i e
    · simp only [algo1AlphaTraj, h, ↓reduceIte]
      have hexp : Continuous (fun s : ℝ ↦ Real.exp ((bBar i e / g) * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact (continuous_const.mul hexp).sub continuous_const
    · simp only [algo1AlphaTraj, h, ↓reduceIte]
      exact continuous_const
  have hΦ_strict : StrictMono Φ := by
    intro τ₁ τ₂ hlt
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
    · by_cases h : 0 < bBar i e
      · simp only [algo1AlphaTraj, h, ↓reduceIte]
        have hc : 0 < α i + g / (bBar i e * d * lam) := by
          have : 0 < g / (bBar i e * d * lam) := by positivity
          linarith [hα i]
        have hexp : Real.exp ((bBar i e / g) * τ₁) < Real.exp ((bBar i e / g) * τ₂) :=
          Real.exp_strictMono (mul_lt_mul_of_pos_left hlt (div_pos h hg))
        have hstep1 : (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * τ₁) <
            (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * τ₂) :=
          mul_lt_mul_of_pos_left hexp hc
        exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hstep1 _) h).le
      · simp only [algo1AlphaTraj, h, ↓reduceIte, le_refl]
    · obtain ⟨i₀, hi₀⟩ := hpos
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      simp only [algo1AlphaTraj, hi₀, ↓reduceIte]
      have hc : 0 < α i₀ + g / (bBar i₀ e * d * lam) := by
        have : 0 < g / (bBar i₀ e * d * lam) := by positivity
        linarith [hα i₀]
      have hexp : Real.exp ((bBar i₀ e / g) * τ₁) < Real.exp ((bBar i₀ e / g) * τ₂) :=
        Real.exp_strictMono (mul_lt_mul_of_pos_left hlt (div_pos hi₀ hg))
      have hstep1 : (α i₀ + g / (bBar i₀ e * d * lam)) * Real.exp ((bBar i₀ e / g) * τ₁) <
          (α i₀ + g / (bBar i₀ e * d * lam)) * Real.exp ((bBar i₀ e / g) * τ₂) :=
        mul_lt_mul_of_pos_left hexp hc
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hstep1 _) hi₀
  obtain ⟨i₀, hi₀⟩ := hpos
  let T : ℝ := (g / bBar i₀ e) * (d + 1)
  have hT_pos : 0 < T := by positivity
  have hΦ0 : Φ 0 < g / lam := by
    simpa [Φ, algo1AlphaTraj_zero] using hstart
  have hterm_nn : ∀ i, 0 ≤ bBar i e * algo1AlphaTraj bBar α e g d lam T i := by
    intro i
    by_cases h : 0 < bBar i e
    · simp only [algo1AlphaTraj, h, ↓reduceIte]
      have hexp1 : 1 ≤ Real.exp ((bBar i e / g) * T) :=
        Real.one_le_exp (by positivity)
      have hαi := hα i
      have hc : 0 < g / (bBar i e * d * lam) := by positivity
      have hdiff : 0 ≤ (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * T) -
          g / (bBar i e * d * lam) := by
        have : α i + g / (bBar i e * d * lam) ≤
            (α i + g / (bBar i e * d * lam)) * Real.exp ((bBar i e / g) * T) :=
          le_mul_of_one_le_right (by linarith) hexp1
        linarith
      exact mul_nonneg h.le hdiff
    · have h0 : bBar i e = 0 := le_antisymm (not_lt.mp h) (hb_nn i)
      simp [h0]
  have hΦT : g / lam ≤ Φ T := by
    have hsingle : bBar i₀ e * algo1AlphaTraj bBar α e g d lam T i₀ ≤ Φ T :=
      Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
    refine le_trans ?_ hsingle
    simp only [algo1AlphaTraj, hi₀, ↓reduceIte]
    have harg : (bBar i₀ e / g) * T = d + 1 := by
      simp only [T]
      field_simp [hi₀.ne', hg.ne']
    rw [harg]
    have hexp : d + 2 ≤ Real.exp (d + 1) := by
      have := Real.add_one_le_exp (d + 1)
      linarith
    have hα0 := hα i₀
    have hc : 0 < g / (bBar i₀ e * d * lam) := by positivity
    have h1 : (g / (bBar i₀ e * d * lam)) * (d + 1) ≤
        (α i₀ + g / (bBar i₀ e * d * lam)) * Real.exp (d + 1) -
          g / (bBar i₀ e * d * lam) := by
      have hm1 : (g / (bBar i₀ e * d * lam)) * (d + 2) ≤
          (α i₀ + g / (bBar i₀ e * d * lam)) * Real.exp (d + 1) := by
        calc (g / (bBar i₀ e * d * lam)) * (d + 2)
            ≤ (g / (bBar i₀ e * d * lam)) * Real.exp (d + 1) :=
              mul_le_mul_of_nonneg_left hexp hc.le
          _ ≤ (α i₀ + g / (bBar i₀ e * d * lam)) * Real.exp (d + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith
    have h2 : bBar i₀ e * ((g / (bBar i₀ e * d * lam)) * (d + 1)) =
        (g / lam) * ((d + 1) / d) := by
      field_simp [hi₀.ne', hd.ne', hlam.ne']
    have h3 : g / lam ≤ (g / lam) * ((d + 1) / d) := by
      have hratio : 1 ≤ (d + 1) / d := by
        rw [le_div_iff₀ hd]
        linarith
      exact le_mul_of_one_le_right (by positivity) hratio
    exact h3.trans (h2 ▸ mul_le_mul_of_nonneg_left h1 hi₀.le)
  have hmem : g / lam ∈ Set.Icc (Φ 0) (Φ T) := ⟨hΦ0.le, hΦT⟩
  obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc hT_pos.le hΦ_cont.continuousOn hmem
  have hτ_pos : 0 < τ := by
    rcases eq_or_lt_of_le hτ_icc.1 with h0 | hpos'
    · exfalso; rw [← h0] at hτ_eq; linarith
    · exact hpos'
  refine ⟨τ, ⟨hτ_pos, hτ_eq⟩, ?_⟩
  rintro τ' ⟨_, hτ'_eq⟩
  exact hΦ_strict.injective (hτ'_eq.trans hτ_eq.symm)

/-- Stopping time `τ*` of the while-loop in Algorithm 1 for element `e`. -/
noncomputable def algo1StopTime {I : Type*} [Fintype I] {n : ℕ}
    (bBar : I → Fin n → ℝ) (α : I → ℝ) (e : Fin n) (g d lam : ℝ) : ℝ :=
  let _ := Classical.dec
    (∃ τ : ℝ, 0 < τ ∧ ∑ i, bBar i e * algo1AlphaTraj bBar α e g d lam τ i = g / lam)
  if h : ∃ τ : ℝ, 0 < τ ∧ ∑ i, bBar i e * algo1AlphaTraj bBar α e g d lam τ i = g / lam
  then Classical.choose h
  else 0

/-- State of Algorithm 1 after processing a prefix of elements: internal primal `y`, output primal
`x`, and dual `α`. -/
structure Algo1State (I : Type*) (n : ℕ) where
  /-- Internal primal vector `y`. -/
  y : Fin n → ℝ
  /-- Output primal vector `x`. -/
  x : Fin n → ℝ
  /-- Dual vector `α`. -/
  α : I → ℝ

/-- One iteration of Algorithm 1 upon arrival of element `e` (`main.tex:463-490`). -/
noncomputable def algo1Step {I : Type*} [Fintype I] {n : ℕ}
    (inst : PackingInstance I n) (η lam : ℝ) (st : Algo1State I n) (e : Fin n) :
    Algo1State I n :=
  let bBar := algo1BBar inst η
  let d : ℝ := (rowSparsity inst.b : ℝ)
  let L : ℝ := Real.log (1 + d * rowDivergence bBar)
  let g : ℝ := partialDeriv (multilinearExt inst.f) st.y e
  let τ : ℝ := if 0 < g ∧ ∑ i, bBar i e * st.α i ≤ g / lam then
    algo1StopTime bBar st.α e g d lam else 0
  let y' : Fin n → ℝ := algo1YTraj st.y e g L τ
  let α' : I → ℝ := algo1AlphaTraj bBar st.α e g d lam τ
  let _ := Classical.dec (inst.xPred e = true ∧ predPrefixFeasible inst e)
  let xe : ℝ := if inst.xPred e = true ∧ predPrefixFeasible inst e then
    1 / (1 + η) else (1 / (1 + η)) * y' e
  ⟨y', Function.update st.x e xe, α'⟩

/-- State of Algorithm 1 after processing the first `k` elements (`0 ≤ k ≤ n`). -/
noncomputable def algo1State {I : Type*} [Fintype I] {n : ℕ}
    (inst : PackingInstance I n) (η lam : ℝ) : ℕ → Algo1State I n
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
    if hk : k < n then algo1Step inst η lam (algo1State inst η lam k) ⟨k, hk⟩
    else algo1State inst η lam k

/-- Final state of Algorithm 1 after all `n` elements have arrived. -/
noncomputable def algo1Run {I : Type*} [Fintype I] {n : ℕ}
    (inst : PackingInstance I n) (η lam : ℝ) : Algo1State I n :=
  algo1State inst η lam n

/-- Dual variable `γ = (μ / λ) * F(y)` defined in `main.tex:510`. -/
noncomputable def algo1Gamma {I : Type*} [Fintype I] {n : ℕ}
    (inst : PackingInstance I n) (η lam mu : ℝ) : ℝ :=
  (mu / lam) * multilinearExt inst.f (algo1Run inst η lam).y

/-- Dual variables `β_e = (1 / λ) * ∇_e F(y)` defined in `main.tex:511`. -/
noncomputable def algo1Beta {I : Type*} [Fintype I] {n : ℕ}
    (inst : PackingInstance I n) (η lam : ℝ) (e : Fin n) : ℝ :=
  (1 / lam) * partialDeriv (multilinearExt inst.f) (algo1Run inst η lam).y e

/-- Sound second half of Lemma 3 (`main.tex:695-700`): whenever `F` is `(λ, μ)`-locally-smooth
with `λ > 0` and `y ∈ [0, 1]^n`, the second dual constraint `γ + ∑_{e ∈ S} β_e ≥ f(1_S)` holds. -/
theorem algo1_dual_second_constraint {n : ℕ} {f : Finset (Fin n) → ℝ} {lam mu : ℝ}
    (hlam : 0 < lam) (hsmooth : IsLocallySmooth (multilinearExt f) lam mu)
    {y : Fin n → ℝ} (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1) (S : Finset (Fin n)) :
    f S ≤ (mu / lam) * multilinearExt f y +
      ∑ e ∈ S, (1 / lam) * partialDeriv (multilinearExt f) y e := by
  have hineq := hsmooth.smooth_ineq S y hy
  rw [multilinearExt_indicatorVec] at hineq
  rw [← Finset.mul_sum]
  have hmul : lam * ((mu / lam) * multilinearExt f y +
      (1 / lam) * ∑ e ∈ S, partialDeriv (multilinearExt f) y e) =
      mu * multilinearExt f y + ∑ e ∈ S, partialDeriv (multilinearExt f) y e := by
    field_simp [hlam.ne']
  nlinarith

/-- Closed-form stopping time for a single-resource instance (`I = Fin 1`). -/
private theorem algo1StopTime_fin1 {n : ℕ} (bBar : Fin 1 → Fin n → ℝ) (α : Fin 1 → ℝ)
    (e : Fin n) {g d lam : ℝ} (hg : 0 < g) (hd : 0 < d) (hlam : 0 < lam)
    (hα : 0 ≤ α 0) (hb : 0 < bBar 0 e) (hstart : bBar 0 e * α 0 < g / lam) :
    algo1StopTime bBar α e g d lam =
      (g / bBar 0 e) * Real.log ((g / lam + g / (d * lam)) /
        (bBar 0 e * α 0 + g / (d * lam))) := by
  let τ₀ : ℝ := (g / bBar 0 e) * Real.log ((g / lam + g / (d * lam)) /
    (bBar 0 e * α 0 + g / (d * lam)))
  have hden : 0 < bBar 0 e * α 0 + g / (d * lam) := by
    have : 0 < g / (d * lam) := by positivity
    nlinarith
  have hnum_gt : bBar 0 e * α 0 + g / (d * lam) < g / lam + g / (d * lam) := by linarith
  have hratio_gt : 1 < (g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam)) :=
    (one_lt_div hden).mpr hnum_gt
  have hτ₀_pos : 0 < τ₀ := mul_pos (div_pos hg hb) (Real.log_pos hratio_gt)
  have hτ₀_eq : ∑ i : Fin 1, bBar i e * algo1AlphaTraj bBar α e g d lam τ₀ i = g / lam := by
    rw [Fin.sum_univ_one]
    simp only [algo1AlphaTraj, hb, ↓reduceIte]
    have harg : (bBar 0 e / g) * τ₀ =
        Real.log ((g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam))) := by
      simp only [τ₀]
      field_simp [hb.ne', hg.ne']
    rw [harg, Real.exp_log (zero_lt_one.trans hratio_gt)]
    have hden_ne : bBar 0 e * α 0 + g / (d * lam) ≠ 0 := hden.ne'
    have h1 : bBar 0 e * (α 0 + g / (bBar 0 e * d * lam)) = bBar 0 e * α 0 + g / (d * lam) := by
      field_simp [hb.ne', hd.ne', hlam.ne']
    have h2 : bBar 0 e * (g / (bBar 0 e * d * lam)) = g / (d * lam) := by
      field_simp [hb.ne', hd.ne', hlam.ne']
    calc bBar 0 e * ((α 0 + g / (bBar 0 e * d * lam)) *
          ((g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam))) -
          g / (bBar 0 e * d * lam))
        = (bBar 0 e * (α 0 + g / (bBar 0 e * d * lam))) *
          ((g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam))) -
          bBar 0 e * (g / (bBar 0 e * d * lam)) := by ring
      _ = (g / lam + g / (d * lam)) - g / (d * lam) := by
          rw [h1, h2, mul_div_cancel₀ _ hden_ne]
      _ = g / lam := by ring
  have huniq := existsUnique_algo1StopTime bBar α e hg hd hlam (fun i ↦ by fin_cases i; exact hα)
    (fun i ↦ by fin_cases i; exact hb.le) ⟨0, hb⟩ (by simpa using hstart)
  have hex : ∃ τ : ℝ, 0 < τ ∧ ∑ i : Fin 1, bBar i e * algo1AlphaTraj bBar α e g d lam τ i =
      g / lam := ⟨τ₀, hτ₀_pos, hτ₀_eq⟩
  unfold algo1StopTime
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact huniq.unique (Classical.choose_spec hex) ⟨hτ₀_pos, hτ₀_eq⟩

private theorem algo1AlphaTraj_fin1_stop {n : ℕ} (bBar : Fin 1 → Fin n → ℝ) (α : Fin 1 → ℝ)
    (e : Fin n) {g d lam : ℝ} (hg : 0 < g) (hd : 0 < d) (hlam : 0 < lam)
    (hα : 0 ≤ α 0) (hb : 0 < bBar 0 e) (hstart : bBar 0 e * α 0 < g / lam) :
    algo1AlphaTraj bBar α e g d lam (algo1StopTime bBar α e g d lam) 0 = (g / lam) / bBar 0 e := by
  have hstop := algo1StopTime_fin1 bBar α e hg hd hlam hα hb hstart
  have hden : 0 < bBar 0 e * α 0 + g / (d * lam) := by
    have : 0 < g / (d * lam) := by positivity
    nlinarith
  have hratio_pos : 0 < (g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam)) := by
    apply div_pos _ hden
    positivity
  rw [hstop]
  simp only [algo1AlphaTraj, hb, ↓reduceIte]
  have harg : (bBar 0 e / g) * ((g / bBar 0 e) * Real.log ((g / lam + g / (d * lam)) /
      (bBar 0 e * α 0 + g / (d * lam)))) =
      Real.log ((g / lam + g / (d * lam)) / (bBar 0 e * α 0 + g / (d * lam))) := by
    field_simp [hb.ne', hg.ne']
  rw [harg, Real.exp_log hratio_pos]
  have hden_ne : bBar 0 e * α 0 + g / (d * lam) ≠ 0 := hden.ne'
  have h1 : α 0 + g / (bBar 0 e * d * lam) = (bBar 0 e * α 0 + g / (d * lam)) / bBar 0 e := by
    field_simp [hb.ne', hd.ne', hlam.ne']
  rw [h1, div_mul_div_comm, mul_comm (bBar 0 e * α 0 + g / (d * lam)),
    ← mul_div_mul_right _ _ hden_ne]
  field_simp [hb.ne', hd.ne', hlam.ne']
  ring

end Algorithm1

section Section2Refutations

private def mkLinearInstance {I : Type*} {n : ℕ}
    (b : I → Fin n → ℝ) (hb : ∀ i e, 0 ≤ b i e)
    (w : Fin n → ℝ) (hw : ∀ e, 0 ≤ w e) (xPred : Fin n → Bool) :
    PackingInstance I n where
  b := b
  b_nonneg := hb
  f := Cslib.Algorithms.Lean.Submodular.modularSum w
  f_nonneg _ := Finset.sum_nonneg fun e _ ↦ hw e
  f_mono := Cslib.Algorithms.Lean.Submodular.monotone_modularSum hw
  xPred := xPred

/-- **Refutation of Lemma 1** (`lem:bound-alpha`, `main.tex:522-536`): on a 1-resource, 2-element
strictly positive linear instance (`w = (1, 100)`, `b = (1, 1)`, `η = 1`, `λ = 1`, `μ = 1`,
feasible `x^pred = 0`), Inequality `(eq:inv_alpha)` fails at the start (`τ = 0`) of iteration
`e = 1`: `α_0 = 1 < 100 = RHS`. -/
theorem refute_lemma_bound_alpha :
    ∃ (inst : PackingInstance (Fin 1) 2),
      IsLocallySmooth (multilinearExt inst.f) 1 1 ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f ∧
      IsPackingFeasible inst.b inst.predVec ∧
      let st := algo1State inst 1 1 1
      let bBar := algo1BBar inst 1
      let d : ℝ := (rowSparsity inst.b : ℝ)
      let rhoBar : ℝ := rowDivergence bBar
      let bMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun e' : Fin 2 ↦ bBar 0 e')
      st.α 0 < (partialDeriv (multilinearExt inst.f) st.y 1 / (bMax * d * 1)) *
        (Real.exp (Real.log (1 + d * rhoBar) * ∑ e' : Fin 2, bBar 0 e' * st.y e') - 1) := by
  let w : Fin 2 → ℝ := fun e ↦ if e = 0 then 1 else 100
  have hw : ∀ e : Fin 2, 0 ≤ w e := fun e ↦ by fin_cases e <;> norm_num [w]
  let inst : PackingInstance (Fin 1) 2 :=
    mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w hw (fun _ ↦ false)
  refine ⟨inst, isLocallySmooth_modularSum hw,
    Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum w,
    PackingInstance.isPackingFeasible_predVec_of_false (fun _ ↦ rfl), ?_⟩
  have hbBar : algo1BBar inst 1 = fun _ _ ↦ (1 : ℝ) := by
    ext i e
    unfold algo1BBar
    split_ifs <;> simp [inst, mkLinearInstance]
  have hd : rowSparsity inst.b = 2 := by
    simpa [inst, mkLinearInstance] using
      rowSparsity_const_pos (I := Fin 1) (E := Fin 2) zero_lt_one
  have hrho1 : rowDivergence (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) = 1 :=
    rowDivergence_eq_one_of_const_pos zero_lt_one
  have hst1_α : (algo1State inst 1 1 1).α 0 = 1 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).α 0 = 1
    simp only [algo1Step, hbBar, hd, hrho1]
    have hg : partialDeriv (multilinearExt inst.f) (0 : Fin 2 → ℝ) 0 = 1 := by
      simpa [inst, mkLinearInstance, w] using
        partialDeriv_multilinearExt_modularSum w (0 : Fin 2 → ℝ) 0
    rw [hg]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, (1 : ℝ) * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by norm_num
    simp only [hcond, and_self, ↓reduceIte]
    have hα := algo1AlphaTraj_fin1_stop (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 0
      zero_lt_one (by norm_num : (0 : ℝ) < (2 : ℕ)) zero_lt_one le_rfl zero_lt_one (by norm_num)
    simpa using hα
  have hst1_y0 : (algo1State inst 1 1 1).y 0 = 1 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).y 0 = 1
    simp only [algo1Step, hbBar, hd, hrho1]
    have hg : partialDeriv (multilinearExt inst.f) (0 : Fin 2 → ℝ) 0 = 1 := by
      simpa [inst, mkLinearInstance, w] using
        partialDeriv_multilinearExt_modularSum w (0 : Fin 2 → ℝ) 0
    rw [hg]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, (1 : ℝ) * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by norm_num
    simp only [hcond, and_self, ↓reduceIte]
    simp only [algo1YTraj, Function.update_self, Pi.zero_apply, zero_add]
    have hstop := algo1StopTime_fin1 (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 0
      zero_lt_one (by norm_num : (0 : ℝ) < (2 : ℕ)) zero_lt_one le_rfl zero_lt_one (by norm_num)
    rw [hstop]
    have hrat : ((1 : ℝ) / 1 + 1 / (↑(2 : ℕ) * 1)) / (1 * (0 : Fin 1 → ℝ) 0 +
        1 / (↑(2 : ℕ) * 1)) = 3 := by norm_num
    have h3 : (1 : ℝ) + (↑(2 : ℕ) : ℝ) * 1 = 3 := by norm_num
    rw [hrat, h3]
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog3]
  have hst1_y1 : (algo1State inst 1 1 1).y 1 = 0 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).y 1 = 0
    simp [algo1Step, algo1YTraj]
  have hbMax : Finset.univ.sup' Finset.univ_nonempty (fun e' : Fin 2 ↦ algo1BBar inst 1 0 e') =
      1 := by
    rw [hbBar]
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (f := fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ 0))
  have hg1 : partialDeriv (multilinearExt inst.f) (algo1State inst 1 1 1).y 1 = 100 := by
    simpa [inst, mkLinearInstance, w] using
      partialDeriv_multilinearExt_modularSum w (algo1State inst 1 1 1).y 1
  dsimp only
  rw [hst1_α, hg1, hbMax, hd, hbBar, hrho1, Fin.sum_univ_two, hst1_y0, hst1_y1]
  have hsum : (1 : ℝ) * 1 + 1 * 0 = 1 := by norm_num
  have h3 : (1 : ℝ) + (↑(2 : ℕ) : ℝ) * 1 = 3 := by norm_num
  rw [hsum, h3, mul_one, mul_one, Real.exp_log (by norm_num)]
  norm_num

/-- **Refutation of Lemma 2** (`lem:packing-primal-feasible`, `main.tex:619-621`): on a 1-resource,
3-element strictly positive linear instance (`w = (1, 100, 10000)`, `b = (1, 1, 1)`, `η = 1`,
`λ = 1`, `μ = 1`, feasible `x^pred = 0`), the primal vector `x` constructed by Algorithm 1 violates
the packing constraint `∑ e, b_{0,e} x_e ≤ 1`. -/
theorem refute_lemma_packing_primal_feasible :
    ∃ (inst : PackingInstance (Fin 1) 3),
      IsLocallySmooth (multilinearExt inst.f) 1 1 ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f ∧
      IsPackingFeasible inst.b inst.predVec ∧
      ¬ IsPackingFeasible inst.b (algo1Run inst 1 1).x := by
  let w : Fin 3 → ℝ := fun e ↦ if e = 0 then 1 else if e = 1 then 100 else 10000
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = 100 := by simp [w]
  have hw2 : w 2 = 10000 := by simp [w]
  have hw : ∀ e : Fin 3, 0 ≤ w e := fun e ↦ by fin_cases e <;> norm_num [w]
  let inst : PackingInstance (Fin 1) 3 :=
    mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w hw (fun _ ↦ false)
  refine ⟨inst, isLocallySmooth_modularSum hw,
    Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum w,
    PackingInstance.isPackingFeasible_predVec_of_false (fun _ ↦ rfl), ?_⟩
  have hbBar : algo1BBar inst 1 = fun _ _ ↦ (1 : ℝ) := by
    ext i e
    unfold algo1BBar
    split_ifs <;> simp [inst, mkLinearInstance]
  have hd : rowSparsity inst.b = 3 := by
    simpa [inst, mkLinearInstance] using
      rowSparsity_const_pos (I := Fin 1) (E := Fin 3) zero_lt_one
  have hrho1 : rowDivergence (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ)) = 1 :=
    rowDivergence_eq_one_of_const_pos zero_lt_one
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_gt : Real.log 4 / 2 < Real.log (400 / 103 : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h4]
    have hlt : Real.log 2 < Real.log (400 / 103 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hstep_g : ∀ (y : Fin 3 → ℝ) (e : Fin 3),
      partialDeriv (multilinearExt inst.f) y e = w e := fun y e ↦ by
    simpa [inst, mkLinearInstance] using partialDeriv_multilinearExt_modularSum w y e
  -- Iteration 0: α: 0 → 1, y 0 = 1, x 0 = 1/2
  have hst1_α : (algo1State inst 1 1 1).α 0 = 1 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).α 0 = 1
    simp only [algo1Step, hbBar, hd, hrho1, hstep_g, hw0]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, (1 : ℝ) * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by norm_num
    simp only [hcond, and_self, ↓reduceIte]
    have hα := algo1AlphaTraj_fin1_stop (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ)) 0 0
      zero_lt_one (by norm_num : (0 : ℝ) < (3 : ℕ)) zero_lt_one le_rfl zero_lt_one (by norm_num)
    simpa using hα
  have hst1_x0 : (algo1State inst 1 1 1).x 0 = 1 / 2 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).x 0 = 1 / 2
    simp only [algo1Step, hbBar, hd, hrho1, hstep_g, hw0, Function.update_self]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, (1 : ℝ) * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by norm_num
    have hnotpred : ¬ (inst.xPred 0 = true ∧ predPrefixFeasible inst 0) := by
      simp [inst, mkLinearInstance]
    simp only [hnotpred, ↓reduceIte]
    simp only [hcond, and_self, ↓reduceIte]
    simp only [algo1YTraj, Function.update_self, Pi.zero_apply, zero_add]
    have hstop := algo1StopTime_fin1 (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ)) 0 0
      zero_lt_one (by norm_num : (0 : ℝ) < (3 : ℕ)) zero_lt_one le_rfl zero_lt_one (by norm_num)
    rw [hstop]
    have hrat : ((1 : ℝ) / 1 + 1 / ((3 : ℕ) * 1)) /
        (1 * (0 : Fin 1 → ℝ) 0 + 1 / ((3 : ℕ) * 1)) = 4 := by norm_num
    have h4 : (1 : ℝ) + (↑(3 : ℕ) : ℝ) * 1 = 4 := by norm_num
    rw [hrat, h4]
    field_simp [hlog4_pos.ne']
    ring
  have hst1_y1 : (algo1State inst 1 1 1).y 1 = 0 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).y 1 = 0
    simp [algo1Step, algo1YTraj]
  have hst1_y2 : (algo1State inst 1 1 1).y 2 = 0 := by
    change (algo1Step inst 1 1 ⟨0, 0, 0⟩ 0).y 2 = 0
    simp [algo1Step, algo1YTraj]
  -- Iteration 1: α: 1 → 100, y 1 = log(400/103)/log(4) > 1/2, x 1 > 1/4
  have hst2_α : (algo1State inst 1 1 2).α 0 = 100 := by
    change (algo1Step inst 1 1 (algo1State inst 1 1 1) 1).α 0 = 100
    simp only [algo1Step, hbBar, hd, hrho1, hstep_g, hw1]
    have hcond : (0 : ℝ) < 100 ∧
        ∑ i : Fin 1, (1 : ℝ) * (algo1State inst 1 1 1).α i ≤ 100 / 1 := by
      rw [Fin.sum_univ_one, hst1_α]; norm_num
    simp only [hcond, and_self, ↓reduceIte]
    have hα := algo1AlphaTraj_fin1_stop (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ))
      (algo1State inst 1 1 1).α 1 (g := 100)
      (by norm_num) (by norm_num : (0 : ℝ) < (3 : ℕ)) zero_lt_one (by linarith [hst1_α])
      zero_lt_one (by rw [hst1_α]; norm_num)
    simpa using hα
  have hst2_x1 : (1 / 4 : ℝ) < (algo1State inst 1 1 2).x 1 := by
    change (1 / 4 : ℝ) < (algo1Step inst 1 1 (algo1State inst 1 1 1) 1).x 1
    simp only [algo1Step, hbBar, hd, hrho1, hstep_g, hw1, Function.update_self]
    have hcond : (0 : ℝ) < 100 ∧
        ∑ i : Fin 1, (1 : ℝ) * (algo1State inst 1 1 1).α i ≤ 100 / 1 := by
      rw [Fin.sum_univ_one, hst1_α]; norm_num
    have hnotpred : ¬ (inst.xPred 1 = true ∧ predPrefixFeasible inst 1) := by
      simp [inst, mkLinearInstance]
    simp only [hnotpred, ↓reduceIte]
    simp only [hcond, and_self, ↓reduceIte, algo1YTraj, Function.update_self, hst1_y1, zero_add]
    have hstop := algo1StopTime_fin1 (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ))
      (algo1State inst 1 1 1).α 1 (g := 100)
      (by norm_num) (by norm_num : (0 : ℝ) < (3 : ℕ)) zero_lt_one (by linarith [hst1_α])
      zero_lt_one (by rw [hst1_α]; norm_num)
    rw [hstop]
    have hrat : ((100 : ℝ) / 1 + 100 / ((3 : ℕ) * 1)) /
        (1 * (algo1State inst 1 1 1).α 0 + 100 / ((3 : ℕ) * 1)) = 400 / 103 := by
      rw [hst1_α]; norm_num
    have h4 : (1 : ℝ) + (↑(3 : ℕ) : ℝ) * 1 = 4 := by norm_num
    rw [hrat, h4]
    have hval : (1 / (1 + (1 : ℝ))) *
        ((100 / 1 * Real.log (400 / 103)) / (100 * Real.log 4)) =
        Real.log (400 / 103) / (2 * Real.log 4) := by
      field_simp [hlog4_pos.ne']
      ring
    rw [hval, lt_div_iff₀ (by positivity)]
    linarith
  have hst2_x0 : (algo1State inst 1 1 2).x 0 = 1 / 2 := by
    change (algo1Step inst 1 1 (algo1State inst 1 1 1) 1).x 0 = 1 / 2
    simp only [algo1Step, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hst1_x0
  have hst2_y2 : (algo1State inst 1 1 2).y 2 = 0 := by
    change (algo1Step inst 1 1 (algo1State inst 1 1 1) 1).y 2 = 0
    simp only [algo1Step, algo1YTraj, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    exact hst1_y2
  -- Iteration 2: α: 100 → 10000, y 2 = log(400/103)/log(4) > 1/2, x 2 > 1/4
  have hst3_x2 : (1 / 4 : ℝ) < (algo1Run inst 1 1).x 2 := by
    change (1 / 4 : ℝ) < (algo1Step inst 1 1 (algo1State inst 1 1 2) 2).x 2
    simp only [algo1Step, hbBar, hd, hrho1, hstep_g, hw2, Function.update_self]
    have hcond : (0 : ℝ) < 10000 ∧
        ∑ i : Fin 1, (1 : ℝ) * (algo1State inst 1 1 2).α i ≤ 10000 / 1 := by
      rw [Fin.sum_univ_one, hst2_α]; norm_num
    have hnotpred : ¬ (inst.xPred 2 = true ∧ predPrefixFeasible inst 2) := by
      simp [inst, mkLinearInstance]
    simp only [hnotpred, ↓reduceIte]
    simp only [hcond, and_self, ↓reduceIte, algo1YTraj, Function.update_self, hst2_y2, zero_add]
    have hstop := algo1StopTime_fin1 (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ℝ))
      (algo1State inst 1 1 2).α 2 (g := 10000)
      (by norm_num) (by norm_num : (0 : ℝ) < (3 : ℕ)) zero_lt_one (by linarith [hst2_α])
      zero_lt_one (by rw [hst2_α]; norm_num)
    rw [hstop]
    have hrat : ((10000 : ℝ) / 1 + 10000 / ((3 : ℕ) * 1)) /
        (1 * (algo1State inst 1 1 2).α 0 + 10000 / ((3 : ℕ) * 1)) = 400 / 103 := by
      rw [hst2_α]; norm_num
    have h4 : (1 : ℝ) + (↑(3 : ℕ) : ℝ) * 1 = 4 := by norm_num
    rw [hrat, h4]
    have hval : (1 / (1 + (1 : ℝ))) *
        ((10000 / 1 * Real.log (400 / 103)) / (10000 * Real.log 4)) =
        Real.log (400 / 103) / (2 * Real.log 4) := by
      field_simp [hlog4_pos.ne']
      ring
    rw [hval, lt_div_iff₀ (by positivity)]
    linarith
  have hst3_x0 : (algo1Run inst 1 1).x 0 = 1 / 2 := by
    change (algo1Step inst 1 1 (algo1State inst 1 1 2) 2).x 0 = 1 / 2
    simp only [algo1Step, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    exact hst2_x0
  have hst3_x1 : (1 / 4 : ℝ) < (algo1Run inst 1 1).x 1 := by
    change (1 / 4 : ℝ) < (algo1Step inst 1 1 (algo1State inst 1 1 2) 2).x 1
    simp only [algo1Step, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    exact hst2_x1
  intro hfeas
  have hcap := hfeas.capacity 0
  rw [Fin.sum_univ_three] at hcap
  have hb0 : inst.b 0 0 = 1 := rfl
  have hb1 : inst.b 0 1 = 1 := rfl
  have hb2 : inst.b 0 2 = 1 := rfl
  rw [hb0, hb1, hb2] at hcap
  linarith

/-- Second refutation of **Lemma 2** (`lem:packing-primal-feasible`, `main.tex:619-621`),
isolating the `b̄_{i,e}` branch error under an infeasible prediction even for a **unit-weight**
linear objective (`w = (1, 1)`, `b = (1, 1/2)`, `η = 1/5`, `λ = 1`, `μ = 1`, `x^pred = (1, 1)`). -/
theorem refute_lemma_packing_primal_feasible_infeasible_pred :
    ∃ (inst : PackingInstance (Fin 1) 2),
      IsLocallySmooth (multilinearExt inst.f) 1 1 ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f ∧
      ¬ IsPackingFeasible inst.b (algo1Run inst (1 / 5) 1).x := by
  let b : Fin 1 → Fin 2 → ℝ := fun _ e ↦ if e = 0 then 1 else 1 / 2
  have hb0 : b 0 0 = 1 := by simp [b]
  have hb1 : b 0 1 = 1 / 2 := by simp [b]
  have hb : ∀ i e, 0 ≤ b i e := fun _ e ↦ by fin_cases e <;> norm_num [b]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hw : ∀ e, 0 ≤ w e := fun _ ↦ zero_le_one
  let inst : PackingInstance (Fin 1) 2 := mkLinearInstance b hb w hw (fun _ ↦ true)
  refine ⟨inst, isLocallySmooth_modularSum hw,
    Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum w, ?_⟩
  have hbBar : algo1BBar inst (1 / 5) = b := by
    ext i e
    simp [algo1BBar, inst, mkLinearInstance]
  have hd : rowSparsity inst.b = 2 := by
    refine rowSparsity_eq_of_forall_card fun i ↦ ?_
    have hsupp : rowSupport inst.b i = Finset.univ := by
      ext e
      rw [mem_rowSupport_iff]
      fin_cases i; fin_cases e <;> norm_num [inst, mkLinearInstance, b]
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  have hrho : rowDivergence b = 2 := by
    refine rowDivergence_eq_of_bounds ?_ ⟨0, 0, 1, by norm_num [b], by norm_num [b]⟩
    intro i e₁ e₂ _
    fin_cases i; fin_cases e₁ <;> fin_cases e₂ <;> norm_num [b]
  have hstep_g : ∀ (y : Fin 2 → ℝ) (e : Fin 2),
      partialDeriv (multilinearExt inst.f) y e = 1 := fun y e ↦ by
    simpa [inst, mkLinearInstance, w] using partialDeriv_multilinearExt_modularSum w y e
  have hpref0 : predPrefixFeasible inst 0 := by
    intro i; fin_cases i
    have hfilt : (Finset.univ.filter fun e' : Fin 2 ↦ e'.1 ≤ (0 : Fin 2).1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, PackingInstance.predVec_of_true rfl]
    norm_num [inst, mkLinearInstance, b]
  have hpref1 : ¬ predPrefixFeasible inst 1 := by
    intro h
    have h0 := h 0
    have hfilt : (Finset.univ.filter fun e' : Fin 2 ↦ e'.1 ≤ (1 : Fin 2).1) = Finset.univ := by
      decide
    rw [hfilt, Fin.sum_univ_two, PackingInstance.predVec_of_true rfl,
      PackingInstance.predVec_of_true rfl] at h0
    norm_num [inst, mkLinearInstance, b] at h0
  have hst1_α : (algo1State inst (1 / 5) 1 1).α 0 = 1 := by
    change (algo1Step inst (1 / 5) 1 ⟨0, 0, 0⟩ 0).α 0 = 1
    simp only [algo1Step, hbBar, hd, hrho, hstep_g]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, b i 0 * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by
      rw [Fin.sum_univ_one]; norm_num [b]
    simp only [hcond, and_self, ↓reduceIte]
    have hα := algo1AlphaTraj_fin1_stop b 0 0 zero_lt_one (by norm_num : (0 : ℝ) < (2 : ℕ))
      zero_lt_one le_rfl (by norm_num [b]) (by norm_num [b])
    simpa [b] using hα
  have hst1_x0 : (algo1State inst (1 / 5) 1 1).x 0 = 5 / 6 := by
    change (algo1Step inst (1 / 5) 1 ⟨0, 0, 0⟩ 0).x 0 = 5 / 6
    simp only [algo1Step, Function.update_self]
    have hcond : inst.xPred 0 = true ∧ predPrefixFeasible inst 0 := ⟨rfl, hpref0⟩
    simp only [hcond, and_self, ↓reduceIte]
    norm_num
  have hst1_y1 : (algo1State inst (1 / 5) 1 1).y 1 = 0 := by
    change (algo1Step inst (1 / 5) 1 ⟨0, 0, 0⟩ 0).y 1 = 0
    simp [algo1Step, algo1YTraj]
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog_ineq : Real.log 5 < 5 * Real.log (3 / 2 : ℝ) := by
    have hpow : 5 * Real.log (3 / 2 : ℝ) = Real.log ((3 / 2 : ℝ) ^ 5) := by
      rw [Real.log_pow]
      norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hst2_x0 : (algo1Run inst (1 / 5) 1).x 0 = 5 / 6 := by
    change (algo1Step inst (1 / 5) 1 (algo1State inst (1 / 5) 1 1) 1).x 0 = 5 / 6
    simp only [algo1Step, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact hst1_x0
  have hst2_x1 : (1 / 3 : ℝ) < (algo1Run inst (1 / 5) 1).x 1 := by
    change (1 / 3 : ℝ) < (algo1Step inst (1 / 5) 1 (algo1State inst (1 / 5) 1 1) 1).x 1
    simp only [algo1Step, hbBar, hd, hrho, hstep_g, Function.update_self]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, b i 1 * (algo1State inst (1 / 5) 1 1).α i ≤ 1 / 1 := by
      rw [Fin.sum_univ_one, hst1_α, hb1]; norm_num
    simp only [hpref1, and_false, hcond, and_self, ↓reduceIte, algo1YTraj,
      Function.update_self, hst1_y1, zero_add]
    have hstop := algo1StopTime_fin1 b (algo1State inst (1 / 5) 1 1).α 1 zero_lt_one
      (by norm_num : (0 : ℝ) < (2 : ℕ)) zero_lt_one (by linarith [hst1_α])
      (by norm_num [hb1]) (by rw [hst1_α, hb1]; norm_num)
    rw [hstop]
    have hrat : ((1 : ℝ) / 1 + 1 / ((2 : ℕ) * 1)) /
        (b 0 1 * (algo1State inst (1 / 5) 1 1).α 0 + 1 / ((2 : ℕ) * 1)) = 3 / 2 := by
      rw [hst1_α, hb1]; norm_num
    have h5 : (1 : ℝ) + (↑(2 : ℕ) : ℝ) * 2 = 5 := by norm_num
    rw [hrat, h5, hb1]
    have hval : (1 / (1 + (1 / 5 : ℝ))) *
        ((1 / (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ)) / (1 * Real.log 5)) =
        (5 / 3 : ℝ) * (Real.log (3 / 2 : ℝ) / Real.log 5) := by
      field_simp [hlog5_pos.ne']
      ring
    rw [hval]
    have hdiv : (1 / 5 : ℝ) < Real.log (3 / 2 : ℝ) / Real.log 5 := by
      rw [lt_div_iff₀ hlog5_pos]
      linarith
    linarith
  intro hfeas
  have hcap := hfeas.capacity 0
  rw [Fin.sum_univ_two] at hcap
  have hb0' : inst.b 0 0 = 1 := hb0
  have hb1' : inst.b 0 1 = 1 / 2 := hb1
  rw [hb0', hb1', hst2_x0] at hcap
  linarith

/-- **Refutation of Lemma 3** (unlabeled dual feasibility, `main.tex:688-690`): on a 1-resource,
1-element unit-weight linear instance (`b = (1)`, `w = (1)`, `η = 1/2`, `λ = 1`, `μ = 1`,
`x^pred = (0)`), the dual solution fails the first dual constraint `∑ i, b_{i,e} α_i ≥ β_e`
because `b̄_{0,0} = 2` stops the loop at `α_0 = 1/2 < 1 = β_0`. -/
theorem refute_lemma_packing_dual_feasible :
    ∃ (inst : PackingInstance (Fin 1) 1),
      IsLocallySmooth (multilinearExt inst.f) 1 1 ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f ∧
      IsPackingFeasible inst.b inst.predVec ∧
      ¬ IsConfigDualFeasible inst.b inst.f (algo1Run inst (1 / 2) 1).α
          (algo1Beta inst (1 / 2) 1) (algo1Gamma inst (1 / 2) 1 1) := by
  let w : Fin 1 → ℝ := fun _ ↦ 1
  have hw : ∀ e, 0 ≤ w e := fun _ ↦ zero_le_one
  let inst : PackingInstance (Fin 1) 1 :=
    mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w hw (fun _ ↦ false)
  refine ⟨inst, isLocallySmooth_modularSum hw,
    Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum w,
    PackingInstance.isPackingFeasible_predVec_of_false (fun _ ↦ rfl), ?_⟩
  have hpref0 : predPrefixFeasible inst 0 := by
    intro i
    have hzero : ∀ e' : Fin 1, inst.predVec e' = 0 := fun _ ↦
      PackingInstance.predVec_of_false rfl
    simp [hzero]
  have hbBar : algo1BBar inst (1 / 2) = fun _ _ ↦ (2 : ℝ) := by
    ext i e
    have hi0 : i = 0 := Subsingleton.elim i 0
    have he0 : e = 0 := Subsingleton.elim e 0
    subst hi0; subst he0
    unfold algo1BBar
    have hcond : ¬ (inst.xPred 0 = true ∨ ¬ predPrefixFeasible inst 0) :=
      not_or.mpr ⟨by simp [inst, mkLinearInstance], not_not.mpr hpref0⟩
    simp only [hcond, ↓reduceIte]
    have hb00 : inst.b 0 0 = 1 := rfl
    rw [hb00]; norm_num
  have hd : rowSparsity inst.b = 1 := by
    simpa [inst, mkLinearInstance] using
      rowSparsity_const_pos (I := Fin 1) (E := Fin 1) zero_lt_one
  have hrho2 : rowDivergence (fun (_ : Fin 1) (_ : Fin 1) ↦ (2 : ℝ)) = 1 :=
    rowDivergence_eq_one_of_const_pos (by norm_num)
  have hα0 : (algo1Run inst (1 / 2) 1).α 0 = 1 / 2 := by
    change (algo1Step inst (1 / 2) 1 ⟨0, 0, 0⟩ 0).α 0 = 1 / 2
    simp only [algo1Step, hbBar, hd, hrho2]
    have hg : partialDeriv (multilinearExt inst.f) (0 : Fin 1 → ℝ) 0 = 1 := by
      simpa [inst, mkLinearInstance, w] using
        partialDeriv_multilinearExt_modularSum w (0 : Fin 1 → ℝ) 0
    rw [hg]
    have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 1, (2 : ℝ) * (0 : Fin 1 → ℝ) i ≤ 1 / 1 := by norm_num
    simp only [hcond, and_self, ↓reduceIte]
    have hα := algo1AlphaTraj_fin1_stop (fun (_ : Fin 1) (_ : Fin 1) ↦ (2 : ℝ)) 0 0
      zero_lt_one (by norm_num : (0 : ℝ) < (1 : ℕ)) zero_lt_one le_rfl (by norm_num) (by norm_num)
    simpa using hα
  have hβ0 : algo1Beta inst (1 / 2) 1 0 = 1 := by
    unfold algo1Beta
    have hg : partialDeriv (multilinearExt inst.f) (algo1Run inst (1 / 2) 1).y 0 = 1 := by
      simpa [inst, mkLinearInstance, w] using
        partialDeriv_multilinearExt_modularSum w (algo1Run inst (1 / 2) 1).y 0
    rw [hg]
    norm_num
  intro hdual
  have h1 := hdual.dual_elem 0
  rw [Fin.sum_univ_one, hα0, hβ0] at h1
  norm_num [inst, mkLinearInstance] at h1

/-- Second refutation of **Lemma 3** (`main.tex:688-690`) even at `η = 1` (no predictions): for
a monotone `(1/5, 0)`-locally-smooth non-submodular function `f` (`f(∅)=0, f({0})=f({1})=1,
f({0,1})=10`) on `2` independent constraints, `∇_0 F(y)` increases from `1` to `9` during element
`1`'s iteration, violating `∑ i, b_{i,0} α_i ≥ β_0`. -/
theorem refute_lemma_packing_dual_feasible_eta_one :
    ∃ (inst : PackingInstance (Fin 2) 2),
      IsLocallySmooth (multilinearExt inst.f) (1 / 5) 0 ∧
      IsPackingFeasible inst.b inst.predVec ∧
      ¬ IsConfigDualFeasible inst.b inst.f (algo1Run inst 1 (1 / 5)).α
          (algo1Beta inst 1 (1 / 5)) (algo1Gamma inst 1 (1 / 5) 0) := by
  let b : Fin 2 → Fin 2 → ℝ := fun i e ↦ if i = e then 1 else 0
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S = ∅ then 0 else if S = Finset.univ then 10 else 1
  have hb_nn : ∀ i e, 0 ≤ b i e := fun i e ↦ by by_cases h : i = e <;> simp [b, h]
  have hf_nn : ∀ S, 0 ≤ f S := fun S ↦ by
    simp only [f]; split_ifs <;> norm_num
  have hf_mono : Monotone f := by
    intro A B hAB
    by_cases hA : A = ∅
    · simp only [f, hA, ↓reduceIte]; exact hf_nn B
    · by_cases hB : B = ∅
      · exact absurd (Finset.subset_empty.mp (hB ▸ hAB)) hA
      · by_cases hAu : A = Finset.univ
        · have hBu : B = Finset.univ :=
            Finset.eq_univ_of_forall fun x ↦ hAB (hAu ▸ Finset.mem_univ x)
          rw [hAu, hBu]
        · by_cases hBu : B = Finset.univ
          · have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
            simp only [f, hA, hAu, hBu, hne, ↓reduceIte]; norm_num
          · simp [f, hA, hB, hAu, hBu]
  let inst : PackingInstance (Fin 2) 2 := ⟨b, hb_nn, f, hf_nn, hf_mono, fun _ ↦ false⟩
  have hF_eval : ∀ x : Fin 2 → ℝ, multilinearExt f x = x 0 + x 1 + 8 * x 0 * x 1 := by
    intro x
    rw [multilinearExt_eq_sum]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
    rw [huniv]
    have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, Finset.univ} : Finset _) := by
      decide
    have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), Finset.univ} : Finset _) := by
      decide
    have h3 : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset (Finset (Fin 2))) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hf0 : f ∅ = 0 := by simp [f]
    have hf1 : f {0} = 1 := by
      have ha : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
      have hb' : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
      simp [f, ha, hb']
    have hf2 : f {1} = 1 := by
      have ha : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
      have hb' : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
      simp [f, ha, hb']
    have hf3 : f Finset.univ = 10 := by
      have ha : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
      simp [f, ha]
    rw [hf0, hf1, hf2, hf3]
    simp only [prodDist_eq_prod_ite, Fin.prod_univ_two, Finset.notMem_empty, Finset.mem_singleton,
      Finset.mem_univ, ↓reduceIte]
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne01, hne10, ↓reduceIte]
    ring
  have hpd0 : ∀ x : Fin 2 → ℝ, partialDeriv (multilinearExt f) x 0 = 1 + 8 * x 1 := by
    intro x
    rw [partialDeriv_multilinearExt, hF_eval, hF_eval]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hpd1 : ∀ x : Fin 2 → ℝ, partialDeriv (multilinearExt f) x 1 = 1 + 8 * x 0 := by
    intro x
    rw [partialDeriv_multilinearExt, hF_eval, hF_eval]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  refine ⟨inst, ?_, PackingInstance.isPackingFeasible_predVec_of_false (fun _ ↦ rfl), ?_⟩
  · refine ⟨by norm_num, le_rfl, differentiable_multilinearExt f,
      fun x hx ↦ multilinearExt_nonneg hf_nn hx, fun S x hx ↦ ?_⟩
    rw [multilinearExt_indicatorVec]
    have hx0 : 0 ≤ x 0 := (hx 0).1
    have hx1 : 0 ≤ x 1 := (hx 1).1
    have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
      have : S ∈ ({∅, {0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by
        have huniv : ({∅, {0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) = Finset.univ := by
          decide
        rw [huniv]; exact Finset.mem_univ S
      simpa using this
    rcases hcases with rfl | rfl | rfl | rfl
    · have hf0 : inst.f ∅ = 0 := by simp [inst, f]
      rw [hf0, Finset.sum_empty]
      norm_num
    · have ha : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
      have hb' : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
      have hf0 : inst.f {0} = 1 := by simp [inst, f, ha, hb']
      rw [hf0, Finset.sum_singleton]
      change (1 / 5 : ℝ) * 1 - 0 * multilinearExt f x ≤ partialDeriv (multilinearExt f) x 0
      rw [hpd0]
      linarith
    · have ha : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
      have hb' : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
      have hf1 : inst.f {1} = 1 := by simp [inst, f, ha, hb']
      rw [hf1, Finset.sum_singleton]
      change (1 / 5 : ℝ) * 1 - 0 * multilinearExt f x ≤ partialDeriv (multilinearExt f) x 1
      rw [hpd1]
      linarith
    · have hu : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
      have hfu : inst.f Finset.univ = 10 := by simp [inst, f, hu]
      rw [hfu, Fin.sum_univ_two]
      change (1 / 5 : ℝ) * 10 - 0 * multilinearExt f x ≤
        partialDeriv (multilinearExt f) x 0 + partialDeriv (multilinearExt f) x 1
      rw [hpd0, hpd1]
      linarith
  · have hbBar : algo1BBar inst 1 = b := by
      ext i e
      unfold algo1BBar
      split_ifs <;> simp [inst]
    have hd : rowSparsity inst.b = 1 := by
      refine rowSparsity_eq_of_forall_card fun i ↦ ?_
      have hsupp : rowSupport inst.b i = {i} := by
        ext e
        rw [mem_rowSupport_iff]
        fin_cases i <;> fin_cases e <;> simp [inst, b]
      rw [hsupp, Finset.card_singleton]
    have hrho : rowDivergence b = 1 := by
      refine rowDivergence_eq_of_bounds ?_ ⟨0, 0, 0, by simp [b], by simp [b]⟩
      intro i e₁ e₂ hpos
      fin_cases i <;> fin_cases e₁ <;> fin_cases e₂ <;> simp_all [b]
    -- Step 0: b_{0,0}=1, b_{1,0}=0, g = 1, stops at τ = log 2 with α_0 = 5, α_1 = 0, y_0 = 1
    have hstop0 : algo1StopTime b 0 0 1 1 (1 / 5) = Real.log 2 := by
      have hstart : ∑ i : Fin 2, b i 0 * (0 : Fin 2 → ℝ) i < 1 / (1 / 5 : ℝ) := by
        rw [Fin.sum_univ_two]; norm_num [b]
      have huniq := existsUnique_algo1StopTime b 0 0 zero_lt_one zero_lt_one (by norm_num)
        (fun _ ↦ le_rfl) (fun i ↦ hb_nn i 0) ⟨0, by simp [b]⟩ hstart
      have heq0 : ∑ i : Fin 2, b i 0 * algo1AlphaTraj b 0 0 1 1 (1 / 5) (Real.log 2) i =
          1 / (1 / 5 : ℝ) := by
        rw [Fin.sum_univ_two]
        have hb00 : b 0 0 = 1 := by simp [b]
        have hb10 : b 1 0 = 0 := by simp [b]
        rw [hb00, hb10, zero_mul, add_zero, one_mul]
        unfold algo1AlphaTraj
        rw [hb00]
        simp only [zero_lt_one, ↓reduceIte, Pi.zero_apply, zero_add]
        have : (1 : ℝ) / 1 * Real.log 2 = Real.log 2 := by ring
        rw [this, Real.exp_log (by norm_num)]
        norm_num
      have hex : ∃ τ : ℝ, 0 < τ ∧
          ∑ i : Fin 2, b i 0 * algo1AlphaTraj b 0 0 1 1 (1 / 5) τ i = 1 / (1 / 5 : ℝ) :=
        ⟨Real.log 2, Real.log_pos (by norm_num), heq0⟩
      unfold algo1StopTime
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact huniq.unique (Classical.choose_spec hex) ⟨Real.log_pos (by norm_num), heq0⟩
    have hst1_α0 : (algo1State inst 1 (1 / 5) 1).α 0 = 5 := by
      change (algo1Step inst 1 (1 / 5) ⟨0, 0, 0⟩ 0).α 0 = 5
      simp only [algo1Step, hbBar, hd]
      have hg : partialDeriv (multilinearExt inst.f) (0 : Fin 2 → ℝ) 0 = 1 := by
        simpa [inst] using hpd0 0
      rw [hg]
      have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 2, b i 0 * (0 : Fin 2 → ℝ) i ≤ 1 / (1 / 5 : ℝ) := by
        norm_num
      simp only [hcond, and_self, ↓reduceIte, Nat.cast_one, hstop0]
      unfold algo1AlphaTraj
      have hb00 : b 0 0 = 1 := by simp [b]
      rw [hb00]
      simp only [zero_lt_one, ↓reduceIte, Pi.zero_apply, zero_add]
      have : (1 : ℝ) / 1 * Real.log 2 = Real.log 2 := by ring
      rw [this, Real.exp_log (by norm_num)]
      norm_num
    have hst1_α1 : (algo1State inst 1 (1 / 5) 1).α 1 = 0 := by
      change (algo1Step inst 1 (1 / 5) ⟨0, 0, 0⟩ 0).α 1 = 0
      simp only [algo1Step, hbBar]
      unfold algo1AlphaTraj
      have hb10 : b 1 0 = 0 := by simp [b]
      rw [hb10]
      simp only [lt_self_iff_false, ↓reduceIte]
      rfl
    have hst1_y0 : (algo1State inst 1 (1 / 5) 1).y 0 = 1 := by
      change (algo1Step inst 1 (1 / 5) ⟨0, 0, 0⟩ 0).y 0 = 1
      simp only [algo1Step, hbBar, hd, hrho]
      have hg : partialDeriv (multilinearExt inst.f) (0 : Fin 2 → ℝ) 0 = 1 := by
        simpa [inst] using hpd0 0
      rw [hg]
      have hcond : (0 : ℝ) < 1 ∧ ∑ i : Fin 2, b i 0 * (0 : Fin 2 → ℝ) i ≤ 1 / (1 / 5 : ℝ) := by
        norm_num
      simp only [hcond, and_self, ↓reduceIte]
      simp only [Nat.cast_one, hstop0, algo1YTraj, Function.update_self, Pi.zero_apply, zero_add]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h2 : (1 : ℝ) + 1 * 1 = 2 := by norm_num
      rw [h2]
      field_simp [hlog2]
    have hst1_y1 : (algo1State inst 1 (1 / 5) 1).y 1 = 0 := by
      change (algo1Step inst 1 (1 / 5) ⟨0, 0, 0⟩ 0).y 1 = 0
      simp [algo1Step, algo1YTraj]
    -- Step 1: b_{0,1}=0 (so α_0 stays 5!), b_{1,1}=1, g = 9, τ = 9 * log 2, y_1 = 1
    have hstop1 : algo1StopTime b (algo1State inst 1 (1 / 5) 1).α 1 9 1 (1 / 5) =
        9 * Real.log 2 := by
      have hα_nn : ∀ i : Fin 2, 0 ≤ (algo1State inst 1 (1 / 5) 1).α i := fun i ↦ by
        fin_cases i
        · change 0 ≤ (algo1State inst 1 (1 / 5) 1).α 0; linarith [hst1_α0]
        · change 0 ≤ (algo1State inst 1 (1 / 5) 1).α 1; linarith [hst1_α1]
      have hstart : ∑ i : Fin 2, b i 1 * (algo1State inst 1 (1 / 5) 1).α i < 9 / (1 / 5 : ℝ) := by
        rw [Fin.sum_univ_two, hst1_α0, hst1_α1]; norm_num [b]
      have huniq := existsUnique_algo1StopTime b (algo1State inst 1 (1 / 5) 1).α 1
        (by norm_num) zero_lt_one (by norm_num) hα_nn (fun i ↦ hb_nn i 1) ⟨1, by simp [b]⟩ hstart
      have heq1 : ∑ i : Fin 2, b i 1 *
          algo1AlphaTraj b (algo1State inst 1 (1 / 5) 1).α 1 9 1 (1 / 5) (9 * Real.log 2) i =
          9 / (1 / 5 : ℝ) := by
        rw [Fin.sum_univ_two]
        have hb01 : b 0 1 = 0 := by simp [b]
        have hb11 : b 1 1 = 1 := by simp [b]
        rw [hb01, hb11, zero_mul, zero_add, one_mul]
        unfold algo1AlphaTraj
        rw [hb11]
        simp only [zero_lt_one, ↓reduceIte, hst1_α1, zero_add]
        have : (1 : ℝ) / 9 * (9 * Real.log 2) = Real.log 2 := by ring
        rw [this, Real.exp_log (by norm_num)]
        norm_num
      have hpos9 : 0 < 9 * Real.log 2 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      have hex : ∃ τ : ℝ, 0 < τ ∧
          ∑ i : Fin 2, b i 1 *
            algo1AlphaTraj b (algo1State inst 1 (1 / 5) 1).α 1 9 1 (1 / 5) τ i =
            9 / (1 / 5 : ℝ) := ⟨9 * Real.log 2, hpos9, heq1⟩
      unfold algo1StopTime
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact huniq.unique (Classical.choose_spec hex) ⟨hpos9, heq1⟩
    have hst2_α0 : (algo1Run inst 1 (1 / 5)).α 0 = 5 := by
      change (algo1Step inst 1 (1 / 5) (algo1State inst 1 (1 / 5) 1) 1).α 0 = 5
      simp only [algo1Step, hbBar]
      unfold algo1AlphaTraj
      have hb01 : b 0 1 = 0 := by simp [b]
      rw [hb01]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact hst1_α0
    have hst2_y1 : (algo1Run inst 1 (1 / 5)).y 1 = 1 := by
      change (algo1Step inst 1 (1 / 5) (algo1State inst 1 (1 / 5) 1) 1).y 1 = 1
      simp only [algo1Step, hbBar, hd, hrho]
      have hg : partialDeriv (multilinearExt inst.f) (algo1State inst 1 (1 / 5) 1).y 1 = 9 := by
        change partialDeriv (multilinearExt f) (algo1State inst 1 (1 / 5) 1).y 1 = 9
        rw [hpd1, hst1_y0]
        norm_num
      rw [hg]
      have hcond : (0 : ℝ) < 9 ∧
          ∑ i : Fin 2, b i 1 * (algo1State inst 1 (1 / 5) 1).α i ≤ 9 / (1 / 5 : ℝ) := by
        rw [Fin.sum_univ_two, hst1_α0, hst1_α1]; norm_num [b]
      simp only [hcond, and_self, ↓reduceIte, Nat.cast_one, hstop1, algo1YTraj,
        Function.update_self, hst1_y1, zero_add]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h2 : (1 : ℝ) + 1 * 1 = 2 := by norm_num
      rw [h2]
      field_simp [hlog2]
    intro hdual
    have h1 := hdual.dual_elem 0
    rw [Fin.sum_univ_two] at h1
    have hβ0 : algo1Beta inst 1 (1 / 5) 0 = 45 := by
      unfold algo1Beta
      have hg : partialDeriv (multilinearExt inst.f) (algo1Run inst 1 (1 / 5)).y 0 = 9 := by
        change partialDeriv (multilinearExt f) (algo1Run inst 1 (1 / 5)).y 0 = 9
        rw [hpd0, hst2_y1]
        norm_num
      rw [hg]; norm_num
    rw [hβ0] at h1
    have hb00 : inst.b 0 0 = 1 := by simp [inst, b]
    have hb10 : inst.b 1 0 = 0 := by simp [inst, b]
    rw [hb00, hb10, hst2_α0] at h1
    linarith

/-- Core adversary lower bound on online fractional knapsack with unit sizes (`b ≡ 1`, `ρ = 1`):
for any `N ≥ 1`, no causal online algorithm can achieve competitive ratio `R > 3 / (2 * N)` across
all strictly positive linear instances of length `N` with `m = 1`, `b ≡ 1`, and `x^pred ≡ 0`. -/
private theorem online_packing_adversary_bound {N : ℕ} (hN : 1 ≤ N)
    (A : OnlinePackingAlg) {R : ℝ}
    (hrob : ∀ (w : Fin N → ℝ) (hw : ∀ e, 0 < w e),
      let inst : PackingInstance (Fin 1) N :=
        mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w (fun e ↦ (hw e).le)
          (fun _ ↦ false)
      ∀ xOpt : Fin N → ℝ, IsPackingFeasible inst.b xOpt →
        R * multilinearExt inst.f xOpt ≤ multilinearExt inst.f (A.run inst)) :
    (N : ℝ) * R ≤ 3 / 2 := by
  let M : ℝ := 2 * (N : ℝ)
  have hM_ge : (2 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hM_pos : 0 < M := by linarith
  let w : ℕ → Fin N → ℝ := fun k j ↦ if j.1 < k then M ^ (j.1 + 1) else 1
  have hw_pos : ∀ k j, 0 < w k j := by
    intro k j
    simp only [w]
    split_ifs
    · positivity
    · exact zero_lt_one
  let J : ℕ → PackingInstance (Fin 1) N := fun k ↦
    mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (w k) (fun j ↦ (hw_pos k j).le)
      (fun _ ↦ false)
  let xN : Fin N → ℝ := A.run (J N)
  have hxN_feas : IsPackingFeasible (J N).b xN := A.feasible (J N)
  have hxN_sum : ∑ j : Fin N, xN j ≤ 1 := by
    simpa [J, mkLinearInstance] using hxN_feas.capacity 0
  have hagree : ∀ (k : Fin N) (j : Fin N), j.1 ≤ k.1 → A.run (J (k.1 + 1)) j = xN j := by
    intro k j hjk
    refine A.causal (J (k.1 + 1)) (J N) j ⟨?_, ?_, ?_⟩
    · intro _ _ _; rfl
    · intro _ _; rfl
    · intro S hS
      simp only [J, mkLinearInstance, Cslib.Algorithms.Lean.Submodular.modularSum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he1 : e.1 < k.1 + 1 := Nat.lt_succ_of_le ((hS e he).trans hjk)
      have he2 : e.1 < N := e.2
      simp [w, he1, he2]
  have hcoord : ∀ k : Fin N, R - 1 / M ≤ xN k := by
    intro k
    let inst := J (k.1 + 1)
    let xk : Fin N → ℝ := A.run inst
    have hxk_feas : IsPackingFeasible inst.b xk := A.feasible inst
    have hxk_sum : ∑ j : Fin N, xk j ≤ 1 := by
      simpa [inst, J, mkLinearInstance] using hxk_feas.capacity 0
    have hopt_feas : IsPackingFeasible inst.b (indicatorVec {k}) := by
      refine ⟨indicatorVec_mem_Icc {k}, fun i ↦ ?_⟩
      have hsum : ∑ e : Fin N, inst.b i e * indicatorVec {k} e = 1 := by
        rw [Finset.sum_eq_single k]
        · simp [inst, J, mkLinearInstance]
        · intro e _ hne
          have hnot : e ∉ ({k} : Finset (Fin N)) := by simpa using hne
          simp [indicatorVec_of_notMem hnot]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      exact hsum.le
    have hrob_k := hrob (w (k.1 + 1)) (hw_pos (k.1 + 1)) (indicatorVec {k}) hopt_feas
    rw [multilinearExt_indicatorVec] at hrob_k
    have hopt_val : inst.f {k} = M ^ (k.1 + 1) := by
      simp [inst, J, mkLinearInstance, Cslib.Algorithms.Lean.Submodular.modularSum, w]
    rw [hopt_val] at hrob_k
    have halg_val : multilinearExt inst.f xk = ∑ j : Fin N, w (k.1 + 1) j * xk j :=
      multilinearExt_modularSum (w (k.1 + 1)) xk
    rw [halg_val] at hrob_k
    have hsplit : ∑ j : Fin N, w (k.1 + 1) j * xk j =
        M ^ (k.1 + 1) * xk k + ∑ j ∈ Finset.univ.erase k, w (k.1 + 1) j * xk j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w (k.1 + 1) j * xk j) (Finset.mem_univ k)]
      simp [w]
    have hother : ∑ j ∈ Finset.univ.erase k, w (k.1 + 1) j * xk j ≤ M ^ k.1 := by
      have hterm : ∀ j ∈ Finset.univ.erase k, w (k.1 + 1) j * xk j ≤ M ^ k.1 * xk j := by
        intro j hj
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        have hxj0 : 0 ≤ xk j := (hxk_feas.mem_Icc j).1
        refine mul_le_mul_of_nonneg_right ?_ hxj0
        simp only [w]
        split_ifs with hlt
        · have hjle : j.1 + 1 ≤ k.1 := by
            have : j.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
            omega
          exact pow_le_pow_right₀ (by linarith) hjle
        · exact one_le_pow₀ (by linarith)
      calc ∑ j ∈ Finset.univ.erase k, w (k.1 + 1) j * xk j
          ≤ ∑ j ∈ Finset.univ.erase k, M ^ k.1 * xk j := Finset.sum_le_sum hterm
        _ = M ^ k.1 * ∑ j ∈ Finset.univ.erase k, xk j := (Finset.mul_sum _ _ _).symm
        _ ≤ M ^ k.1 * ∑ j : Fin N, xk j := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
              fun j _ _ ↦ (hxk_feas.mem_Icc j).1
        _ ≤ M ^ k.1 * 1 := mul_le_mul_of_nonneg_left hxk_sum (by positivity)
        _ = M ^ k.1 := mul_one _
    have hxkk : xk k = xN k := hagree k k le_rfl
    have hineq : R * M ^ (k.1 + 1) ≤ M ^ (k.1 + 1) * xN k + M ^ k.1 := by
      rw [← hxkk]
      linarith [hrob_k, hsplit, hother]
    have hpow_pos : 0 < M ^ (k.1 + 1) := by positivity
    have hdiv : M ^ k.1 / M ^ (k.1 + 1) = 1 / M := by
      rw [pow_succ]
      field_simp [hM_pos.ne']
    have hstep : R ≤ xN k + 1 / M := by
      rw [← hdiv]
      have : R * M ^ (k.1 + 1) ≤ (xN k + M ^ k.1 / M ^ (k.1 + 1)) * M ^ (k.1 + 1) := by
        rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne']
        linarith
      exact le_of_mul_le_mul_right this hpow_pos
    linarith
  have hsum_lb : ∑ k : Fin N, (R - 1 / M) ≤ ∑ k : Fin N, xN k :=
    Finset.sum_le_sum fun k _ ↦ hcoord k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lb
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNM : (N : ℝ) * (1 / M) = 1 / 2 := by
    simp only [M]
    field_simp [hN_pos.ne']
  linarith

/-- Elementary upper bound `Real.log x ≤ 2 * Real.sqrt x` for `x > 0`. -/
private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  linarith

/-- **Refutation of Theorem 1** (`thm:packing`, `main.tex:252-262`): for every `0 < η ≤ 1`, NO
causal online fractional packing algorithm satisfies the claimed robustness bound
`r(η) * (λ / (2 * ln(1 + d * ρ / η) + μ))` on all non-negative monotone `(λ, μ)`-locally-smooth
packing instances (even restricted to single-resource, unit-size, strictly positive linear
instances with feasible zero prediction). -/
theorem refute_theorem_packing {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ¬ ∃ (A : OnlinePackingAlg),
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ} [NeZero n]
        (inst : PackingInstance I n) (lam mu : ℝ),
        0 < lam → IsLocallySmooth (multilinearExt inst.f) lam mu →
        ∀ xOpt : Fin n → ℝ, IsPackingFeasible inst.b xOpt →
          scalingRatio (multilinearExt inst.f) η *
            (lam / (2 * Real.log (1 + (rowSparsity inst.b : ℝ) *
              rowDivergence inst.b / η) + mu)) *
            multilinearExt inst.f xOpt ≤
          multilinearExt inst.f (A.run inst) := by
  rintro ⟨A, hA⟩
  let N : ℕ := Nat.ceil (2000 / η) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : 2000 / η < (N : ℝ) := by
    have hceil : 2000 / η ≤ (Nat.ceil (2000 / η) : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = (Nat.ceil (2000 / η) : ℝ) + 1 := by simp [N]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hN_ne : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)⟩
  have hN_nonempty : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN1⟩⟩
  let R : ℝ := (1 / (1 + η)) * (1 / (2 * Real.log (1 + (N : ℝ) / η) + 1))
  have hbound : (N : ℝ) * R ≤ 3 / 2 := by
    refine online_packing_adversary_bound hN1 A fun w hw xOpt hOpt ↦ ?_
    let inst : PackingInstance (Fin 1) N :=
      mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w (fun e ↦ (hw e).le) (fun _ ↦ false)
    have hsmooth : IsLocallySmooth (multilinearExt inst.f) 1 1 :=
      isLocallySmooth_modularSum (fun e ↦ (hw e).le)
    have hinst := hA inst 1 1 zero_lt_one hsmooth xOpt hOpt
    have hd : rowSparsity inst.b = N := by
      simpa [inst, mkLinearInstance] using
        rowSparsity_const_pos (I := Fin 1) (E := Fin N) zero_lt_one
    have hrho : rowDivergence inst.b = 1 := by
      simpa [inst, mkLinearInstance] using
        rowDivergence_eq_one_of_const_pos (I := Fin 1) (E := Fin N) zero_lt_one
    have hr : scalingRatio (multilinearExt inst.f) η = 1 / (1 + η) := by
      refine scalingRatio_modularSum (fun e ↦ (hw e).le) ?_ hη0
      exact ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN1⟩, hw _⟩
    rw [hd, hrho, hr, mul_one] at hinst
    exact hinst
  have harg_pos : 0 < 1 + (N : ℝ) / η := by positivity
  let s : ℝ := Real.sqrt (1 + (N : ℝ) / η)
  have hs_ge : 1 ≤ s := by
    have : (1 : ℝ) ≤ 1 + (N : ℝ) / η := by linarith [div_pos hN_pos hη0]
    simpa [s] using Real.sqrt_le_sqrt this
  have hlog_le : Real.log (1 + (N : ℝ) / η) ≤ 2 * s := log_le_two_mul_sqrt harg_pos
  have hlog_pos : 0 < Real.log (1 + (N : ℝ) / η) :=
    Real.log_pos (by linarith [div_pos hN_pos hη0])
  have hden_pos : 0 < (1 + η) * (2 * Real.log (1 + (N : ℝ) / η) + 1) := by positivity
  have hden_le : (1 + η) * (2 * Real.log (1 + (N : ℝ) / η) + 1) ≤ 10 * s := by
    have h1 : 2 * Real.log (1 + (N : ℝ) / η) + 1 ≤ 5 * s := by linarith
    have h2 : 1 + η ≤ 2 := by linarith
    nlinarith
  have hN_div_ge : 1 ≤ (N : ℝ) / η := by
    have h2000 : 2000 ≤ 2000 / η := by rw [le_div_iff₀ hη0]; linarith
    have hN_le : (N : ℝ) ≤ (N : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith
    linarith
  have hs_sq : s ^ 2 = 1 + (N : ℝ) / η := Real.sq_sqrt harg_pos.le
  have h20s_lt : 20 * s < (N : ℝ) := by
    have hsq : (20 * s) ^ 2 < (N : ℝ) ^ 2 := by
      have h1 : (20 * s) ^ 2 = 400 * (1 + (N : ℝ) / η) := by rw [mul_pow, hs_sq]; ring
      have h2 : 400 * (1 + (N : ℝ) / η) ≤ 800 * ((N : ℝ) / η) := by linarith
      have h3 : 800 * ((N : ℝ) / η) < (N : ℝ) ^ 2 := by
        have hmul : 800 / η < (N : ℝ) := by
          have : 800 / η < 2000 / η := by
            rw [div_lt_div_iff_of_pos_right hη0]; norm_num
          linarith
        have : (800 / η) * (N : ℝ) < (N : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right hmul hN_pos
        have heq : 800 * ((N : ℝ) / η) = (800 / η) * (N : ℝ) := by ring
        rw [sq, heq]
        exact this
      linarith
    nlinarith [hs_ge, hN_pos]
  have hNR_gt : 2 < (N : ℝ) * R := by
    have hR_eq : (N : ℝ) * R =
        (N : ℝ) / ((1 + η) * (2 * Real.log (1 + (N : ℝ) / η) + 1)) := by
      simp only [R]
      have h1η : (1 + η) ≠ 0 := by linarith
      have h2l : (2 * Real.log (1 + (N : ℝ) / η) + 1) ≠ 0 := by linarith
      field_simp [h1η, h2l]
    rw [hR_eq, lt_div_iff₀ hden_pos]
    linarith
  linarith

/-- **Refutation of Proposition 1** (`prop:max-submodular`, `main.tex:825-829`): for every
`0 < η ≤ 1` and every constant `c > 0`, NO causal online fractional packing algorithm achieves
robustness `c / ln(1 + d * ρ / η)` on all non-negative monotone submodular packing instances. -/
theorem refute_proposition_max_submodular {η c : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) :
    ¬ ∃ (A : OnlinePackingAlg),
      ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ} [NeZero n]
        (inst : PackingInstance I n),
        Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f →
        ∀ xOpt : Fin n → ℝ, IsPackingFeasible inst.b xOpt →
          (c / Real.log (1 + (rowSparsity inst.b : ℝ) * rowDivergence inst.b / η)) *
            multilinearExt inst.f xOpt ≤
          multilinearExt inst.f (A.run inst) := by
  rintro ⟨A, hA⟩
  let B : ℝ := max (2 / η) (64 / (c ^ 2 * η))
  let N : ℕ := Nat.ceil B + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hB_lt : B < (N : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have : (N : ℝ) = (Nat.ceil B : ℝ) + 1 := by simp [N]
    linarith
  have hN_gt1 : 2 / η < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB_lt
  have hN_gt2 : 64 / (c ^ 2 * η) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt1
  have hN_ne : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)⟩
  have hN_nonempty : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN1⟩⟩
  let R : ℝ := c / Real.log (1 + (N : ℝ) / η)
  have hbound : (N : ℝ) * R ≤ 3 / 2 := by
    refine online_packing_adversary_bound hN1 A fun w hw xOpt hOpt ↦ ?_
    let inst : PackingInstance (Fin 1) N :=
      mkLinearInstance (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) w (fun e ↦ (hw e).le) (fun _ ↦ false)
    have hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f :=
      Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum w
    have hinst := hA inst hsub xOpt hOpt
    have hd : rowSparsity inst.b = N := by
      simpa [inst, mkLinearInstance] using
        rowSparsity_const_pos (I := Fin 1) (E := Fin N) zero_lt_one
    have hrho : rowDivergence inst.b = 1 := by
      simpa [inst, mkLinearInstance] using
        rowDivergence_eq_one_of_const_pos (I := Fin 1) (E := Fin N) zero_lt_one
    rw [hd, hrho, mul_one] at hinst
    exact hinst
  have harg_pos : 0 < 1 + (N : ℝ) / η := by positivity
  let s : ℝ := Real.sqrt (1 + (N : ℝ) / η)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  have hlog_pos : 0 < Real.log (1 + (N : ℝ) / η) :=
    Real.log_pos (by linarith [div_pos hN_pos hη0])
  have hlog_le : Real.log (1 + (N : ℝ) / η) ≤ 2 * s := log_le_two_mul_sqrt harg_pos
  have hN_div_ge : 1 ≤ (N : ℝ) / η := by
    have h2 : 2 ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    have hN_le : (N : ℝ) ≤ (N : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith
    linarith
  have hs_sq : s ^ 2 = 1 + (N : ℝ) / η := Real.sq_sqrt harg_pos.le
  have h4s_lt : 4 * s < (N : ℝ) * c := by
    have hsq : (4 * s) ^ 2 < ((N : ℝ) * c) ^ 2 := by
      have h1 : (4 * s) ^ 2 = 16 * (1 + (N : ℝ) / η) := by rw [mul_pow, hs_sq]; ring
      have h2 : 16 * (1 + (N : ℝ) / η) ≤ 32 * ((N : ℝ) / η) := by linarith
      have h3 : 32 * ((N : ℝ) / η) < ((N : ℝ) * c) ^ 2 := by
        have hmul : 64 / η < (N : ℝ) * c ^ 2 := by
          have := (div_lt_iff₀ (by positivity : 0 < c ^ 2 * η)).mp hN_gt2
          rw [div_lt_iff₀ hη0]
          linarith
        have h32 : 32 / η < (N : ℝ) * c ^ 2 := by
          have : 32 / η < 64 / η := by rw [div_lt_div_iff_of_pos_right hη0]; norm_num
          linarith
        have hprod := mul_lt_mul_of_pos_right h32 hN_pos
        have heq1 : 32 * ((N : ℝ) / η) = (32 / η) * (N : ℝ) := by ring
        have heq2 : ((N : ℝ) * c) ^ 2 = (N : ℝ) * c ^ 2 * (N : ℝ) := by ring
        rw [heq1, heq2]
        exact hprod
      linarith
    have hNc_pos : 0 < (N : ℝ) * c := mul_pos hN_pos hc
    nlinarith
  have hNR_gt : 2 < (N : ℝ) * R := by
    have hR_eq : (N : ℝ) * R = ((N : ℝ) * c) / Real.log (1 + (N : ℝ) / η) := by
      simp only [R]; ring
    rw [hR_eq, lt_div_iff₀ hlog_pos]
    linarith
  linarith

/-- Non-vacuity witness for the Section 1–2 standing hypotheses: exhibits a concrete non-degenerate
2-resource, 2-element non-linear monotone submodular weighted-coverage instance together with a
causal `OnlinePackingAlg` and a strictly positive feasible configuration LP solution. -/
theorem packing_standing_hypotheses_nonvacuous :
    ∃ (inst : PackingInstance (Fin 2) 2) (A : OnlinePackingAlg) (x : Fin 2 → ℝ),
      Cslib.Algorithms.Lean.Submodular.IsSubmodular inst.f ∧
      IsLocallySmooth (multilinearExt inst.f) 1 1 ∧
      IsPackingFeasible inst.b x ∧
      IsConfigPrimalFeasible inst.b x (prodDist x) ∧
      0 < multilinearExt inst.f x ∧
      1 / 2 ≤ scalingRatio (multilinearExt inst.f) (1 / 2) ∧
      IsPackingFeasible inst.b (A.run inst) := by
  let cover : Fin 2 → Finset (Fin 3) := fun e ↦ if e = 0 then {0, 1} else {1, 2}
  let wt : Fin 3 → ℝ := fun _ ↦ 1
  have hwt : ∀ u : Fin 3, 0 ≤ wt u := fun _ ↦ zero_le_one
  let f : Finset (Fin 2) → ℝ := Cslib.Algorithms.Lean.Submodular.weightedCoverage cover wt
  have hf_sub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f :=
    Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage cover hwt
  have hf_mono : Monotone f :=
    Cslib.Algorithms.Lean.Submodular.monotone_weightedCoverage cover hwt
  have hf_nn : ∀ S, 0 ≤ f S := fun S ↦
    Cslib.Algorithms.Lean.Submodular.nonneg_of_empty_nonneg_of_monotone
      (by simp [f, Cslib.Algorithms.Lean.Submodular.weightedCoverage_empty]) hf_mono S
  let b : Fin 2 → Fin 2 → ℝ := fun i e ↦ if i = e then 1 else 1 / 2
  have hb_nn : ∀ i e, 0 ≤ b i e := fun i e ↦ by by_cases h : i = e <;> norm_num [b, h]
  let inst : PackingInstance (Fin 2) 2 := ⟨b, hb_nn, f, hf_nn, hf_mono, fun e ↦ decide (e = 0)⟩
  let A : OnlinePackingAlg :=
    { run := fun _ ↦ 0
      feasible := fun ins ↦ ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩
      causal := fun _ _ _ _ ↦ rfl }
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hx_feas : IsPackingFeasible inst.b x := by
    refine ⟨fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩, fun i ↦ ?_⟩
    fin_cases i <;> (rw [Fin.sum_univ_two]; norm_num [inst, b, x])
  have hf_pos : 0 < f {0} := by
    simp only [f, Cslib.Algorithms.Lean.Submodular.weightedCoverage, cover, wt]
    have hbi : ({0} : Finset (Fin 2)).biUnion (fun e ↦ if e = 0 then ({0, 1} : Finset (Fin 3))
        else {1, 2}) = {0, 1} := by decide
    rw [hbi]
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    simp [hcard]
  have hFx_pos : 0 < multilinearExt f x := by
    rw [multilinearExt_eq_sum]
    have hmem : ({0} : Finset (Fin 2)) ∈ Finset.univ := Finset.mem_univ _
    have hterm_pos : 0 < prodDist x {0} * f {0} := by
      refine mul_pos ?_ hf_pos
      rw [prodDist_eq_prod_ite, Fin.prod_univ_two]
      norm_num [x]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun S _ ↦ mul_nonneg (prodDist_nonneg hx_feas.mem_Icc S) (hf_nn S)) hmem)
  have hr_ge : 1 / 2 ≤ scalingRatio (multilinearExt f) (1 / 2) := by
    have h := one_sub_le_scalingRatio_of_submodular hf_nn hf_mono hf_sub ⟨{0}, hf_pos⟩
      (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  exact ⟨inst, A, x, hf_sub, isLocallySmooth_of_monotone_submodular hf_nn hf_mono hf_sub,
    hx_feas, isConfigPrimalFeasible_prodDist hx_feas, hFx_pos, hr_ge, A.feasible inst⟩

end Section2Refutations

end Papers.arxiv_2110_00391
