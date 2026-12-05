module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.JetDyson

import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Formal Birkhoff Normal Form and Truncated Lie Conjugation

Inductive formal Birkhoff normalization on `MvPowerSeries (Fin 2) ℂ` up to arbitrary total
degree, reducing `H2 + HStar H` to a radial polynomial `H2 + S_diag` modulo `HasOrder (M + 1)`,
and exact congruence properties of truncated Lie exponentials `expAdTrunc`, proved under standard
Lean axioms for §2.6 of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`).

## Main declarations

- `Papers.arxiv_2112_15063.HasOrder`, `Papers.arxiv_2112_15063.expAdTrunc`
- `Papers.arxiv_2112_15063.exists_birkhoff_tower`
- `Papers.arxiv_2112_15063.adJet_expAdTrunc_eq_conj`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.6 (lines 576–645): formal Birkhoff normal form step and truncated conjugation.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Degree Order Filtration and Truncated Lie Exponential `expAdTrunc` -/

/-- Formal series `F` vanishes strictly below total degree `p` (`|α| < p → coeff α F = 0`). -/
def HasOrder (p : ℕ) (F : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∀ α : ℕ × ℕ, α.1 + α.2 < p → MvPowerSeries.coeff (toFinsupp α) F = 0

/-- `HasOrder 0 F` holds trivially. -/
theorem hasOrder_zero (F : MvPowerSeries (Fin 2) ℂ) : HasOrder 0 F :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- Order filtration is monotone downward. -/
theorem hasOrder_mono {p q : ℕ} (h : p ≤ q) {F : MvPowerSeries (Fin 2) ℂ}
    (hq : HasOrder q F) : HasOrder p F :=
  fun α hα ↦ hq α (lt_of_lt_of_le hα h)

/-- `HasOrder` is closed under addition. -/
theorem hasOrder_add {p : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (hG : HasOrder p G) : HasOrder p (F + G) := fun α hα ↦ by
  rw [map_add, hF α hα, hG α hα, add_zero]

/-- `HasOrder` is closed under subtraction. -/
theorem hasOrder_sub {p : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (hG : HasOrder p G) : HasOrder p (F - G) := fun α hα ↦ by
  rw [map_sub, hF α hα, hG α hα, sub_zero]

/-- `HasOrder` is closed under negation. -/
theorem hasOrder_neg {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) : HasOrder p (-F) := fun α hα ↦ by
  rw [map_neg, hF α hα, neg_zero]

/-- `HasOrder` is closed under scalar multiplication. -/
theorem hasOrder_smul {p : ℕ} (c : ℂ) {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) : HasOrder p (c • F) := fun α hα ↦ by
  rw [MvPowerSeries.coeff_smul, hF α hα, mul_zero]

/-- `HasOrder` is closed under finite sums. -/
theorem hasOrder_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin 2) ℂ)
    (hf : ∀ i ∈ s, HasOrder p (f i)) : HasOrder p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasOrder]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasOrder_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `mu α` has order `α.1 + α.2`. -/
theorem hasOrder_mu {α : ℕ × ℕ} : HasOrder (α.1 + α.2) (mu α) := by
  intro γ hγ
  rw [coeff_mu, ite_eq_right_iff.mpr fun h ↦ by subst h; lia]

/-- `HasOrder` characterization. -/
theorem hasOrder_iff {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ} :
    HasOrder p F ↔ ∀ α : ℕ × ℕ, α.1 + α.2 < p → MvPowerSeries.coeff (toFinsupp α) F = 0 := by
  unfold HasOrder
  rfl

/-- `HasOrder 2 F ↔ HasOrderTwo F`. -/
theorem hasOrder_two_iff (F : MvPowerSeries (Fin 2) ℂ) :
    HasOrder 2 F ↔ HasOrderTwo F := by
  rw [hasOrderTwo_iff]
  constructor
  · intro h α hα
    exact h α (by lia)
  · intro h α hα
    exact h α (by lia)

/-- `H2` has order `2`. -/
theorem hasOrder_H2 : HasOrder 2 H2 := (hasOrder_two_iff _).mpr hasOrderTwo_H2

/-- `HStar H` has order `3`. -/
theorem hasOrder_HStar (H : ℕ × ℕ → ℂ) : HasOrder 3 (HStar H) := fun α hα ↦ by
  rw [coeff_HStar, ite_eq_right_iff.mpr fun h ↦ by lia]

/-- `HasOrder` adds under multiplication. -/
theorem hasOrder_mul {p q : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (hG : HasOrder q G) : HasOrder (p + q) (F * G) := fun γ hγ ↦ by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hab_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have h0 := DFunLike.congr_fun hab_eq 0
  have h1 := DFunLike.congr_fun hab_eq 1
  simp only [Finsupp.add_apply, toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
  by_cases ha : ab.1 0 + ab.1 1 < p
  · rw [← toFinsupp_of_apply ab.1, hF _ ha, zero_mul]
  · rw [← toFinsupp_of_apply ab.2, hG _ (by lia), mul_zero]

/-- Powers of a series of order `p` have order `n * p`. -/
theorem hasOrder_pow {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ} (hF : HasOrder p F) (n : ℕ) :
    HasOrder (n * p) (F ^ n) := by
  induction n with
  | zero => simp [hasOrder_zero]
  | succ n ih =>
    rw [pow_succ, Nat.add_mul, one_mul]
    exact hasOrder_mul ih hF

private lemma hasOrder_pderiv {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (i : Fin 2) : HasOrder (p - 1) (MvPowerSeries.pderiv i F) := fun γ hγ ↦ by
  fin_cases i
  · change MvPowerSeries.coeff (toFinsupp γ) (MvPowerSeries.pderiv 0 F) = 0
    rw [MvPowerSeries.coeff_pderiv]
    have heq : toFinsupp γ + Finsupp.single 0 1 = toFinsupp (γ.1 + 1, γ.2) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [heq, hF (γ.1 + 1, γ.2) (by lia), zero_mul]
  · change MvPowerSeries.coeff (toFinsupp γ) (MvPowerSeries.pderiv 1 F) = 0
    rw [MvPowerSeries.coeff_pderiv]
    have heq : toFinsupp γ + Finsupp.single 1 1 = toFinsupp (γ.1, γ.2 + 1) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [heq, hF (γ.1, γ.2 + 1) (by lia), zero_mul]

/-- Poisson bracket order bound `{F, G}` has order `p + q - 2`. -/
theorem hasOrder_poissonBracket {p q : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (hG : HasOrder q G) :
    HasOrder (p + q - 2) (poissonBracket F G) := by
  rw [poissonBracket_def]
  refine hasOrder_smul _ (hasOrder_sub ?_ ?_)
  · exact hasOrder_mono (by lia) (hasOrder_mul (hasOrder_pderiv hF 1) (hasOrder_pderiv hG 0))
  · exact hasOrder_mono (by lia) (hasOrder_mul (hasOrder_pderiv hF 0) (hasOrder_pderiv hG 1))

/-- Iterating `adHam F` when `HasOrder 3 F` increases order by `1` per step. -/
theorem hasOrder_iterate_adHam {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) {q : ℕ} (hq : 1 ≤ q) (hG : HasOrder q G) (j : ℕ) :
    HasOrder (q + j) ((adHam F)^[j] G) := by
  induction j generalizing G q with
  | zero => simpa using hG
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 : HasOrder (q + 1) (adHam F G) := by
      rw [adHam_apply]
      exact hasOrder_mono (by lia) (hasOrder_poissonBracket hF hG)
    have hih := ih (by lia) h1
    have hadd : q + 1 + j = q + (j + 1) := by lia
    rwa [hadd] at hih

/-- Truncated Lie exponential `expAdTrunc m F G = ∑_{j=0}^m (1 / j!) (adHam F)^[j] G`. -/
noncomputable def expAdTrunc (m : ℕ) (F G : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • (adHam F)^[j] G

/-- Definitional equation for `expAdTrunc`. -/
theorem expAdTrunc_def (m : ℕ) (F G : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc m F G =
      ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • (adHam F)^[j] G := by
  unfold expAdTrunc
  rfl

/-- `expAdTrunc` preserves `HasOrder q` when `HasOrder 3 F` and `1 ≤ q`. -/
theorem hasOrder_expAdTrunc {m : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) {q : ℕ} (hq : 1 ≤ q) (hG : HasOrder q G) :
    HasOrder q (expAdTrunc m F G) :=
  hasOrder_sum _ _ fun j _ ↦
    hasOrder_smul _ (hasOrder_mono (Nat.le_add_right q j) (hasOrder_iterate_adHam hF hq hG j))

private lemma iterate_linearMap_add {M : Type*} [AddCommMonoid M] (L : M →+ M) (x y : M) :
    ∀ n : ℕ, L^[n] (x + y) = L^[n] x + L^[n] y
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_linearMap_add L x y n, map_add]

private lemma iterate_linearMap_sub {M : Type*} [AddCommGroup M] (L : M →+ M) (x y : M) :
    ∀ n : ℕ, L^[n] (x - y) = L^[n] x - L^[n] y
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_linearMap_sub L x y n, map_sub]

private lemma iterate_linearMap_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : M →ₗ[R] M) (c : R) (x : M) : ∀ n : ℕ, L^[n] (c • x) = c • L^[n] x
  | 0 => rfl
  | n + 1 => by
    simp only [Function.iterate_succ_apply', iterate_linearMap_smul L c x n, map_smul]

/-- Additivity of `expAdTrunc` in the second argument. -/
theorem expAdTrunc_add {m : ℕ} (F G₁ G₂ : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc m F (G₁ + G₂) = expAdTrunc m F G₁ + expAdTrunc m F G₂ := by
  simp only [expAdTrunc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := iterate_linearMap_add (adHam F).toAddMonoidHom G₁ G₂ j
  change ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] (G₁ + G₂)) =
    ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] G₁) +
      ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] G₂)
  rw [h, smul_add]

/-- Subtraction of `expAdTrunc` in the second argument. -/
theorem expAdTrunc_sub {m : ℕ} (F G₁ G₂ : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc m F (G₁ - G₂) = expAdTrunc m F G₁ - expAdTrunc m F G₂ := by
  simp only [expAdTrunc]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := iterate_linearMap_sub (adHam F).toAddMonoidHom G₁ G₂ j
  change ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] (G₁ - G₂)) =
    ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] G₁) -
      ((j.factorial : ℂ)⁻¹) • ((adHam F).toAddMonoidHom^[j] G₂)
  rw [h, smul_sub]

/-- Scalar homogeneity of `expAdTrunc` in the second argument. -/
theorem expAdTrunc_smul {m : ℕ} (c : ℂ) (F G : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc m F (c • G) = c • expAdTrunc m F G := by
  simp only [expAdTrunc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_linearMap_smul (adHam F) c G j, smul_comm]

/-- `expAdTrunc m F 1 = 1`. -/
@[simp]
theorem expAdTrunc_one {m : ℕ} (F : MvPowerSeries (Fin 2) ℂ) :
    expAdTrunc m F 1 = 1 := by
  rw [expAdTrunc, Finset.sum_range_succ']
  have hrest : ∀ j : ℕ, (adHam F)^[j + 1] 1 = 0 := fun j ↦ by
    induction j with
    | zero =>
      rw [Function.iterate_one, adHam_apply, poissonBracket_def]
      simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hzero : ∑ x ∈ Finset.range m, ((x + 1).factorial : ℂ)⁻¹ • (adHam F)^[x + 1] 1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hrest j, smul_zero]
  rw [hzero, zero_add, Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul]

/-- Congruence of `expAdTrunc` in the argument modulo `HasOrder (M + 1)`. -/
theorem expAdTrunc_congr_arg {M : ℕ} {F G₁ G₂ : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) (hG : HasOrder (M + 1) (G₁ - G₂)) :
    HasOrder (M + 1) (expAdTrunc M F G₁ - expAdTrunc M F G₂) := by
  rw [← expAdTrunc_sub]
  exact hasOrder_expAdTrunc hF (by lia) hG

private lemma iterate_adHam_mul (F G₁ G₂ : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    (adHam F)^[n] (G₁ * G₂) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adHam F)^[j] G₁ * (adHam F)^[n - j] G₂) := by
  have hleib : ∀ A B : MvPowerSeries (Fin 2) ℂ,
      adHam F (A * B) = A * adHam F B + B * adHam F A := fun A B ↦ by
    simp only [adHam_apply, poissonBracket_def, Derivation.leibniz, smul_eq_mul,
      MvPowerSeries.smul_eq_C_mul]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        adHam F ((n.choose j : ℂ) • ((adHam F)^[j] G₁ * (adHam F)^[n - j] G₂)) =
        (n.choose j : ℂ) • ((adHam F)^[j] G₁ * (adHam F)^[n + 1 - j] G₂) +
        (n.choose j : ℂ) • ((adHam F)^[j + 1] G₁ * (adHam F)^[n - j] G₂) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hs : n + 1 - j = (n - j) + 1 := by lia
      rw [map_smul, hleib, hs, Function.iterate_succ_apply', Function.iterate_succ_apply',
        mul_comm ((adHam F)^[n - j] G₂), smul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hr1 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adHam F)^[j] G₁ * (adHam F)^[n + 1 - j] G₂) =
        ∑ j ∈ Finset.range (n + 2),
          (n.choose j : ℂ) • ((adHam F)^[j] G₁ * (adHam F)^[n + 1 - j] G₂) := by
      rw [Finset.sum_range_succ (n := n + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul, add_zero]
    have hr2 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adHam F)^[j + 1] G₁ * (adHam F)^[n - j] G₂) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : ℂ) else (n.choose (j - 1) : ℂ)) •
            ((adHam F)^[j] G₁ * (adHam F)^[n + 1 - j] G₂) := by
      rw [Finset.sum_range_succ' (n := n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj0 : ¬ (j + 1 = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Nat.add_sub_cancel, Nat.succ_sub_succ]
    rw [hr1, hr2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    rcases j with _ | j
    · simp
    · simp [Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- `expAdTrunc M F` is multiplicative modulo `HasOrder (M + 1)`. -/
theorem expAdTrunc_mul_mod {M : ℕ} {F G₁ G₂ : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hG₁ : HasOrder q₁ G₁) (hG₂ : HasOrder q₂ G₂) :
    HasOrder (M + 1) (expAdTrunc M F (G₁ * G₂) - expAdTrunc M F G₁ * expAdTrunc M F G₂) := by
  have hexp1 : expAdTrunc M F (G₁ * G₂) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℂ)⁻¹ * ((n - j).factorial : ℂ)⁻¹) •
          ((adHam F)^[j] G₁ * (adHam F)^[n - j] G₂) := by
    rw [expAdTrunc]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iterate_adHam_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [smul_smul]
    congr 1
    have hdvd : j.factorial * (n - j).factorial ∣ n.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hjle
    have hcast : ((n.choose j : ℕ) : ℂ) =
        (n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) := by
      rw [Nat.choose_eq_factorial_div_factorial hjle, Nat.cast_div hdvd, Nat.cast_mul]
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))).ne'
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [hcast]
    field_simp [hnf, hjf, hnjf]
  let term : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ := fun ab ↦
    ((ab.1.factorial : ℂ)⁻¹ * (ab.2.factorial : ℂ)⁻¹) •
      ((adHam F)^[ab.1] G₁ * (adHam F)^[ab.2] G₂)
  have hprod : expAdTrunc M F G₁ * expAdTrunc M F G₂ =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), term (a, b) := by
    simp only [expAdTrunc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, term]
    rw [Finset.sum_comm]
  have hbox1 : ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), term (j, n - j) =
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ M),
        term ab := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by lia, by lia⟩, by lia⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hfst : p₁.2 = p₂.2 := congrArg Prod.fst h
      have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
      ext <;> lia
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨⟨ab.1 + ab.2, ab.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by lia),
        Finset.mem_range.mpr (by lia)⟩, ?_⟩
      ext <;> simp only [Nat.add_sub_cancel_left]
  have hbox2 : expAdTrunc M F G₁ * expAdTrunc M F G₂ =
      (∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ M),
        term ab) +
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ¬ ab.1 + ab.2 ≤ M),
        term ab := by
    rw [hprod, ← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not _ _ term).symm
  rw [hexp1, show (∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
      ((j.factorial : ℂ)⁻¹ * ((n - j).factorial : ℂ)⁻¹) •
        ((adHam F)^[j] G₁ * (adHam F)^[n - j] G₂)) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), term (j, n - j) from rfl,
    hbox1, hbox2, sub_add_cancel_left]
  refine hasOrder_neg (hasOrder_sum _ _ fun ab hab ↦ ?_)
  rw [Finset.mem_filter] at hab
  have h1 := hasOrder_iterate_adHam hF hq₁ hG₁ ab.1
  have h2 := hasOrder_iterate_adHam hF hq₂ hG₂ ab.2
  exact hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_mul h1 h2))

/-- `expAdTrunc M F` preserves powers modulo `HasOrder (M + 1)`. -/
theorem expAdTrunc_pow_mod {M : ℕ} {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) {q : ℕ} (hq : 1 ≤ q) (hG : HasOrder q G) (n : ℕ) :
    HasOrder (M + 1) (expAdTrunc M F (G ^ n) - (expAdTrunc M F G) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, expAdTrunc_one, sub_self]
    exact fun _ _ ↦ by simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hgn : HasOrder (n * q) (G ^ n) := hasOrder_pow hG n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero, one_mul, sub_self]
      exact fun _ _ ↦ by simp
    · have hnq1 : 1 ≤ n * q := mul_pos (Nat.pos_of_ne_zero hn0) hq
      have hm1 := expAdTrunc_mul_mod (M := M) hF hnq1 hq hgn hG
      have hmul1 : HasOrder (M + 1)
          (expAdTrunc M F (G ^ n) * expAdTrunc M F G -
            (expAdTrunc M F G) ^ n * expAdTrunc M F G) := by
        rw [← sub_mul]
        exact hasOrder_mono (by lia) (hasOrder_mul ih (hasOrder_expAdTrunc hF hq hG))
      have hsum := hasOrder_add hm1 hmul1
      have heq : (expAdTrunc M F (G ^ n * G) - expAdTrunc M F (G ^ n) * expAdTrunc M F G) +
          (expAdTrunc M F (G ^ n) * expAdTrunc M F G -
            (expAdTrunc M F G) ^ n * expAdTrunc M F G) =
          expAdTrunc M F (G ^ n * G) - (expAdTrunc M F G) ^ n * expAdTrunc M F G := by ring
      rwa [heq] at hsum

/-! ### 2. Inductive Birkhoff Normal Form -/

private noncomputable def homPart (m : ℕ) (R : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 = α.2),
    MvPowerSeries.coeff (toFinsupp α) R • mu α

private noncomputable def birkhoffStepGen (m : ℕ) (R : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
    (MvPowerSeries.coeff (toFinsupp α) R / eigenvalue α) • mu α

private lemma hasOrder_birkhoffStepGen (m : ℕ) (R : MvPowerSeries (Fin 2) ℂ) :
    HasOrder m (birkhoffStepGen m R) := by
  refine hasOrder_sum _ _ fun α hα ↦ ?_
  rw [Finset.mem_filter] at hα
  exact hasOrder_smul _ (hα.2.1 ▸ hasOrder_mu)

private lemma adHam_birkhoffStepGen_H2 (m : ℕ) (R : MvPowerSeries (Fin 2) ℂ) :
    adHam (birkhoffStepGen m R) H2 =
      -(∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
        MvPowerSeries.coeff (toFinsupp α) R • mu α) := by
  rw [birkhoffStepGen, adHam_apply]
  have hsum_pb : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
      poissonBracket (∑ α ∈ s, f α) H2 = ∑ α ∈ s, poissonBracket (f α) H2 := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [← zero_smul ℂ (0 : MvPowerSeries (Fin 2) ℂ), poissonBracket_smul_left, zero_smul]
      exact Eq.symm (smul_zero _)
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, poissonBracket_add_left, ih]
  rw [hsum_pb, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_filter] at hα
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have heig : eigenvalue α ≠ 0 := by
    rw [eigenvalue_apply]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) ?_
    intro h0
    apply hα.2.2
    exact Nat.cast_injective (sub_eq_zero.mp h0)
  rw [poissonBracket_smul_left, poissonBracket_skew, ← adHam_apply, adHam_H2_apply_mu,
    smul_neg, smul_smul, div_mul_cancel₀ _ heig]

private lemma coeff_eq_sum_hom_diag_off (m : ℕ) (R : MvPowerSeries (Fin 2) ℂ)
    (hR : HasOrder m R) :
    HasOrder (m + 1)
      (R - homPart m R -
        ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
          MvPowerSeries.coeff (toFinsupp α) R • mu α) := by
  intro γ hγ
  simp only [map_sub, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
  by_cases hm : γ.1 + γ.2 = m
  · have hmem : γ ∈ jetFinset m := mem_jetFinset_iff.mpr (by lia)
    by_cases hdiag : γ.1 = γ.2
    · have h1 : γ ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 = α.2) :=
        Finset.mem_filter.mpr ⟨hmem, hm, hdiag⟩
      rw [homPart, map_sum]
      simp_rw [MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single γ (fun α _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        fun hn ↦ absurd h1 hn]
      have h0 : ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
          (if γ = α then MvPowerSeries.coeff (toFinsupp α) R else 0) = 0 :=
        Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ by
          subst h; exact absurd hdiag (Finset.mem_filter.mp hα).2.2
      simp [h0]
    · have h0 : MvPowerSeries.coeff (toFinsupp γ) (homPart m R) = 0 := by
        rw [homPart, map_sum]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [MvPowerSeries.coeff_smul, coeff_mu]
        simp [show γ ≠ α from fun h ↦ hdiag (h ▸ (Finset.mem_filter.mp hα).2.2)]
      have h2 : γ ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2) :=
        Finset.mem_filter.mpr ⟨hmem, hm, hdiag⟩
      rw [h0, sub_zero, Finset.sum_eq_single γ
        (fun α _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        fun hn ↦ absurd h2 hn]
      simp
  · have hlt : γ.1 + γ.2 < m := by lia
    have h0R := hR γ hlt
    have h01 : MvPowerSeries.coeff (toFinsupp γ) (homPart m R) = 0 := by
      rw [homPart, map_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [MvPowerSeries.coeff_smul, coeff_mu]
      simp [show γ ≠ α from fun h ↦ hm (h ▸ (Finset.mem_filter.mp hα).2.1)]
    have h02 : ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
        (if γ = α then MvPowerSeries.coeff (toFinsupp α) R else 0) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (h ▸ (Finset.mem_filter.mp hα).2.1) hm
    rw [h0R, h01, h02, sub_zero, sub_zero]

private lemma birkhoff_step_preserve_diag (M m : ℕ) (hM : 1 ≤ M) (hm : 3 ≤ m)
    {S R : MvPowerSeries (Fin 2) ℂ} (hS : HasOrder 4 S) (hR : HasOrder m R) :
    let F := birkhoffStepGen m R
    HasOrder (m + 1) (expAdTrunc M F (H2 + S + R) - (H2 + (S + homPart m R))) := by
  intro F
  have hF : HasOrder m F := hasOrder_birkhoffStepGen m R
  have hF3 : HasOrder 3 F := hasOrder_mono hm hF
  have hR_step : HasOrder (m + 1) (expAdTrunc M F R - R) := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]; lia
    rw [expAdTrunc, hsplit, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, Function.iterate_zero_apply, add_sub_cancel_left]
    refine hasOrder_sum _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
    rw [Function.iterate_succ_apply]
    have h1 : HasOrder (m + 1) (adHam F R) := by
      rw [adHam_apply]
      exact hasOrder_mono (by lia) (hasOrder_poissonBracket hF hR)
    have h2 : HasOrder ((m + 1) + j') ((adHam F)^[j'] (adHam F R)) :=
      hasOrder_iterate_adHam hF3 (by lia) h1 j'
    exact hasOrder_smul _ (hasOrder_mono (by lia) h2)
  have hH2_step : HasOrder (m + 1) (expAdTrunc M F H2 - (H2 + adHam F H2)) := by
    have hsplit1 : Finset.range (M + 1) = {0, 1} ∪ Finset.Ico 2 (M + 1) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range,
        Finset.mem_Ico]
      lia
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (M + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; lia
    rw [expAdTrunc, hsplit1, Finset.sum_union hdisj,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      Function.iterate_zero_apply, Function.iterate_one, add_sub_cancel_left]
    refine hasOrder_sum _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by lia⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : HasOrder m (adHam F H2) := by
      rw [adHam_apply]
      exact hasOrder_mono (by lia) (hasOrder_poissonBracket hF hasOrder_H2)
    have h2 : HasOrder (m + m - 2) (adHam F (adHam F H2)) := by
      rw [adHam_apply]
      exact hasOrder_poissonBracket hF h1
    have h2' : HasOrder (m + 1) (adHam F (adHam F H2)) := hasOrder_mono (by lia) h2
    have h3 : HasOrder ((m + 1) + j') ((adHam F)^[j'] (adHam F (adHam F H2))) :=
      hasOrder_iterate_adHam hF3 (by lia) h2' j'
    exact hasOrder_smul _ (hasOrder_mono (by lia) h3)
  have hS_step : HasOrder (m + 1) (expAdTrunc M F S - S) := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]; lia
    rw [expAdTrunc, hsplit, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, Function.iterate_zero_apply, add_sub_cancel_left]
    refine hasOrder_sum _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
    rw [Function.iterate_succ_apply]
    have h1 : HasOrder (m + 1) (adHam F S) := by
      rw [adHam_apply]
      exact hasOrder_mono (by lia) (hasOrder_poissonBracket hF hS)
    have h2 : HasOrder ((m + 1) + j') ((adHam F)^[j'] (adHam F S)) :=
      hasOrder_iterate_adHam hF3 (by lia) h1 j'
    exact hasOrder_smul _ (hasOrder_mono (by lia) h2)
  have heq : expAdTrunc M F (H2 + S + R) - (H2 + (S + homPart m R)) =
      (expAdTrunc M F H2 - (H2 + adHam F H2)) + (expAdTrunc M F R - R) +
        (R - homPart m R - ∑ α ∈ (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 ≠ α.2),
          MvPowerSeries.coeff (toFinsupp α) R • mu α) + (expAdTrunc M F S - S) := by
    rw [expAdTrunc_add, expAdTrunc_add, adHam_birkhoffStepGen_H2]
    abel
  rw [heq]
  exact hasOrder_add
    (hasOrder_add (hasOrder_add hH2_step hR_step) (coeff_eq_sum_hom_diag_off m R hR))
    hS_step

/-- Inductive Birkhoff construction up to degree `M`: produces generators `gens` with
`HasOrder 3 F` and diagonal series `S_diag` supported on `{(d + 1, d + 1) | 1 ≤ d}` such that
composing `expAdTrunc (M + 2) F` over `gens` sends `H2 + HStar H` to `H2 + S_diag + rem`. -/
theorem exists_birkhoff_tower (M : ℕ) (H : ℕ × ℕ → ℂ) :
    ∀ k : ℕ, k ≤ M →
      ∃ (gens : List (MvPowerSeries (Fin 2) ℂ)) (S_diag rem : MvPowerSeries (Fin 2) ℂ),
        (∀ F ∈ gens, HasOrder 3 F) ∧
        HasOrder 4 S_diag ∧
        (∀ α : ℕ × ℕ, α.1 ≠ α.2 → MvPowerSeries.coeff (toFinsupp α) S_diag = 0) ∧
        (∀ α : ℕ × ℕ, k + 2 < α.1 + α.2 → MvPowerSeries.coeff (toFinsupp α) S_diag = 0) ∧
        HasOrder (k + 3) rem ∧
        HasOrder (M + 3)
          (gens.foldr (fun F acc ↦ expAdTrunc (M + 2) F acc) (H2 + HStar H) -
            (H2 + S_diag + rem)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], 0, HStar H, fun _ h ↦ by simp at h, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, hasOrder_HStar H, ?_⟩
    simp only [List.foldr_nil, add_zero, sub_self]
    exact fun _ _ ↦ by simp
  | succ k ih =>
    intro hk
    obtain ⟨gens, S_diag, rem, hgens, hS4, hSdiag, hSdeg, hrem, heq⟩ := ih (Nat.le_of_succ_le hk)
    let m : ℕ := k + 3
    let F := birkhoffStepGen m rem
    let S' := S_diag + homPart m rem
    let R_cur := gens.foldr (fun G acc ↦ expAdTrunc (M + 2) G acc) (H2 + HStar H)
    have hF : HasOrder 3 F := hasOrder_mono (by lia) (hasOrder_birkhoffStepGen m rem)
    have hstep := birkhoff_step_preserve_diag (M + 2) m (by lia) (by lia) hS4 hrem
    let rem' := expAdTrunc (M + 2) F R_cur - (H2 + S')
    refine ⟨F :: gens, S', rem', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G hG
      simp only [List.mem_cons] at hG
      rcases hG with rfl | hG'
      · exact hF
      · exact hgens G hG'
    · exact hasOrder_add hS4 (by
        by_cases heven : m % 2 = 0
        · refine hasOrder_sum _ _ fun α hα ↦ ?_
          rw [Finset.mem_filter] at hα
          exact hasOrder_smul _ (hasOrder_mono (by lia) hasOrder_mu)
        · have hemp : (jetFinset m).filter (fun α ↦ α.1 + α.2 = m ∧ α.1 = α.2) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro α hα; rw [Finset.mem_filter] at hα; lia
          rw [homPart, hemp, Finset.sum_empty]
          exact fun _ _ ↦ by simp)
    · intro α hne
      rw [map_add, hSdiag α hne, zero_add, homPart, map_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [MvPowerSeries.coeff_smul, coeff_mu]
      simp [show α ≠ β from fun h ↦ hne (h ▸ (Finset.mem_filter.mp hβ).2.2)]
    · intro α hα
      rw [map_add, hSdeg α (by lia), zero_add, homPart, map_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [MvPowerSeries.coeff_smul, coeff_mu]
      have hβm : β.1 + β.2 = m := (Finset.mem_filter.mp hβ).2.1
      have hne : α ≠ β := by
        intro h; subst h
        have hm_le : m ≤ k + 1 + 2 := by dsimp [m]; lia
        lia
      simp [hne]
    · have hcongr := expAdTrunc_congr_arg (M := M + 2) hF heq
      have hdiff :
          rem' = (expAdTrunc (M + 2) F R_cur - expAdTrunc (M + 2) F (H2 + S_diag + rem)) +
            (expAdTrunc (M + 2) F (H2 + S_diag + rem) - (H2 + S')) := by
        dsimp only [rem']; ring
      have hord : HasOrder (m + 1) rem' := by
        rw [hdiff]
        have hm1 : m + 1 ≤ M + 2 + 1 := by dsimp [m]; lia
        exact hasOrder_add (hasOrder_mono hm1 hcongr) hstep
      simpa [m, Nat.add_assoc] using hord
    · simp only [List.foldr_cons, R_cur, rem', S']
      ring_nf
      exact fun _ _ ↦ by simp

/-! ### 3. Nilpotent Matrix-Exponential Conjugation on `JetIdx N` -/

private lemma adJet_expAdTrunc_step (N M : ℕ) (hNM : 2 * N ≤ M)
    {F A : MvPowerSeries (Fin 2) ℂ} (hF : HasOrder 3 F) (hA : HasOrder 2 A) :
    adJet N (expAdTrunc M F A) =
      NormedSpace.exp (adJet N F) * adJet N A * NormedSpace.exp (-adJet N F) := by
  have hF2 : HasOrderTwo F := (hasOrder_two_iff _).mp (hasOrder_mono (by lia) hF)
  have hdegF : IsDegreeShifting 1 (adJet N F) :=
    isDegreeShifting_adJet_of_order_three N fun α hα ↦ hF α (by lia)
  have hpowF : (adJet N F) ^ (N + 1) = 0 := pow_succ_eq_zero_of_isDegreeShifting hdegF
  have had_iter : ∀ (j : ℕ) (G : MvPowerSeries (Fin 2) ℂ), HasOrder 2 G →
      adJet N ((adHam F)^[j] G) =
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)) := fun j ↦ by
    induction j with
    | zero =>
      intro G _
      simp
    | succ j ih =>
      intro G hG
      rw [Function.iterate_succ_apply']
      have hGj : HasOrder 2 ((adHam F)^[j] G) :=
        hasOrder_mono (by lia) (hasOrder_iterate_adHam hF (by lia) hG j)
      have hGj2 : HasOrderTwo ((adHam F)^[j] G) := (hasOrder_two_iff _).mp hGj
      rw [adHam_apply, ← adJet_comm_eq N hF2 hGj2, ih G hG]
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_smul_comm, smul_mul_assoc]
      have hsplit : (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          (adJet N F * ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)))) -
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
            (((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j - i)) * adJet N F)) =
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ (i + 1) * adJet N G * (adJet N F) ^ (j - i))) +
          (∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i))) := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, ← pow_succ']
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hsub : j + 1 - i = (j - i) + 1 := by lia
          rw [hsub, pow_succ', pow_succ, mul_assoc ((adJet N F) ^ i * adJet N G),
            ← neg_smul]
          congr 1; ring
      rw [hsplit]
      have hr1 : ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ (i + 1) * adJet N G * (adJet N F) ^ (j - i)) =
          ∑ i ∈ Finset.range (j + 2),
            (if i = 0 then (0 : ℂ) else (-1 : ℂ) ^ (j + 1 - i) * (j.choose (i - 1) : ℂ)) •
              ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) := by
        rw [Finset.sum_range_succ' (n := j + 1)]
        simp only [↓reduceIte, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi0 : ¬ (i + 1 = 0) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), Nat.add_sub_cancel, Nat.succ_sub_succ]
      have hr2 : ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) =
          ∑ i ∈ Finset.range (j + 2), ((-1 : ℂ) ^ (j + 1 - i) * (j.choose i : ℂ)) •
            ((adJet N F) ^ i * adJet N G * (adJet N F) ^ (j + 1 - i)) := by
        rw [Finset.sum_range_succ (n := j + 1),
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero, mul_zero, zero_smul,
          add_zero]
      rw [hr1, hr2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]
      rcases i with _ | i
      · simp
      · simp [Nat.choose_succ_succ, Nat.cast_add]; ring_nf
  have htrunc : adJet N (expAdTrunc M F A) =
      ∑ j ∈ Finset.range (2 * N + 1),
        ((j.factorial : ℂ)⁻¹) • adJet N ((adHam F)^[j] A) := by
    have had_zero : ∀ j : ℕ, 2 * N + 1 ≤ j → adJet N ((adHam F)^[j] A) = 0 := fun j hj ↦ by
      rw [had_iter j A hA]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rcases le_or_gt (N + 1) i with hiN | hlt
      · obtain ⟨d, rfl⟩ : ∃ d, i = N + 1 + d := ⟨i - (N + 1), by lia⟩
        rw [pow_add, hpowF, zero_mul, zero_mul, zero_mul, smul_zero]
      · obtain ⟨d, hd⟩ : ∃ d, j - i = N + 1 + d := ⟨(j - i) - (N + 1), by lia⟩
        rw [hd, pow_add (adJet N F) (N + 1) d, hpowF, zero_mul, mul_zero, smul_zero]
    rw [expAdTrunc, adJet_sum]
    simp_rw [adJet_smul]
    have hsub : Finset.range (M + 1) =
        Finset.range (2 * N + 1) ∪ Finset.Ico (2 * N + 1) (M + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; lia
    have hdisj : Disjoint (Finset.range (2 * N + 1)) (Finset.Ico (2 * N + 1) (M + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; lia
    rw [hsub, Finset.sum_union hdisj, add_eq_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [had_zero j (by lia), smul_zero]
  rw [htrunc]
  simp_rw [had_iter _ A hA]
  have hexp_pos : NormedSpace.exp (adJet N F) =
      ∑ i ∈ Finset.range (N + 1), ((i.factorial : ℂ)⁻¹) • (adJet N F) ^ i := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    obtain ⟨d, rfl⟩ : ∃ d, i = N + 1 + d := ⟨i - (N + 1), by lia⟩
    rw [pow_add, hpowF, zero_mul, smul_zero]
  have hexp_neg : NormedSpace.exp (-adJet N F) =
      ∑ j ∈ Finset.range (N + 1), ((j.factorial : ℂ)⁻¹) • (-adJet N F) ^ j := by
    have hpow_neg : (-adJet N F) ^ (N + 1) = 0 := by rw [neg_pow, hpowF, mul_zero]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    obtain ⟨d, rfl⟩ : ∃ d, j = N + 1 + d := ⟨j - (N + 1), by lia⟩
    rw [pow_add, hpow_neg, zero_mul, smul_zero]
  rw [hexp_pos, hexp_neg]
  have hprod_smul :
      ((∑ x ∈ Finset.range (N + 1), ((x.factorial : ℂ)⁻¹) • (adJet N F) ^ x) * adJet N A) *
          ∑ j ∈ Finset.range (N + 1), ((j.factorial : ℂ)⁻¹) • (-adJet N F) ^ j =
      ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        ((x.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) •
          ((adJet N F) ^ x * adJet N A * (-adJet N F) ^ j) := by
    rw [Finset.sum_mul (Finset.range (N + 1))
      (fun x ↦ ((x.factorial : ℂ)⁻¹) • (adJet N F) ^ x) (adJet N A), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_smul_comm]
  rw [hprod_smul]
  have h_reidx :
      (∑ j ∈ Finset.range (2 * N + 1), (j.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N A * (adJet N F) ^ (j - i))) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
          ((adJet N F) ^ p.1 * adJet N A * (adJet N F) ^ p.2) := by
    let term : ℕ × ℕ → Matrix (JetIdx N) (JetIdx N) ℂ := fun p ↦
      ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
        ((adJet N F) ^ p.1 * adJet N A * (adJet N F) ^ p.2)
    have hterm_zero : ∀ p : ℕ × ℕ, N < p.1 ∨ N < p.2 → term p = 0 := fun p hp ↦ by
      dsimp only [term]
      rcases hp with hp1 | hp2
      · obtain ⟨d, hd⟩ : ∃ d, p.1 = N + 1 + d := ⟨p.1 - (N + 1), by lia⟩
        rw [hd, pow_add, hpowF, zero_mul, zero_mul, zero_mul, smul_zero]
      · obtain ⟨d, hd⟩ : ∃ d, p.2 = N + 1 + d := ⟨p.2 - (N + 1), by lia⟩
        rw [hd, pow_add (adJet N F) (N + 1) d, hpowF, zero_mul, mul_zero, smul_zero]
    have hlhs : (∑ j ∈ Finset.range (2 * N + 1), (j.factorial : ℂ)⁻¹ •
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - i) * (j.choose i : ℂ)) •
          ((adJet N F) ^ i * adJet N A * (adJet N F) ^ (j - i))) =
        ∑ j ∈ Finset.range (2 * N + 1), ∑ i ∈ Finset.range (j + 1), term (i, j - i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [smul_smul]
      congr 1
      have hdvd : i.factorial * (j - i).factorial ∣ j.factorial :=
        Nat.factorial_mul_factorial_dvd_factorial hij
      have hcast : ((j.choose i : ℕ) : ℂ) =
          (j.factorial : ℂ) / ((i.factorial : ℂ) * ((j - i).factorial : ℂ)) := by
        rw [Nat.choose_eq_factorial_div_factorial hij, Nat.cast_div hdvd, Nat.cast_mul]
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (j - i))).ne'
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hjif : ((j - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - i))
      rw [hcast]
      field_simp [hjf, hif, hjif]
    rw [hlhs, Finset.sum_sigma']
    let tri := (Finset.range (2 * N + 1)).sigma fun j ↦ Finset.range (j + 1)
    have htri : ∑ p ∈ tri, term (p.2, p.1 - p.2) =
        ∑ p ∈ (Finset.range (2 * N + 1) ×ˢ Finset.range (2 * N + 1)).filter
          (fun p ↦ p.1 + p.2 ≤ 2 * N), term p := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by lia, by lia⟩, by lia⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.2 = p₂.2 := congrArg Prod.fst h
        have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
        ext <;> lia
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        refine ⟨⟨ab.1 + ab.2, ab.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by lia),
          Finset.mem_range.mpr (by lia)⟩, ?_⟩
        ext <;> simp only [Nat.add_sub_cancel_left]
    rw [htri]
    let sq := Finset.range (2 * N + 1) ×ˢ Finset.range (2 * N + 1)
    have h1 : ∑ p ∈ sq.filter (fun p ↦ p.1 + p.2 ≤ 2 * N), term p = ∑ p ∈ sq, term p := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun ab hab ↦ ?_)
        fun _ _ ↦ rfl
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hab
      have hgt : 2 * N < ab.1 + ab.2 := hab.2 hab.1
      exact hterm_zero ab (by lia)
    have h2 : ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), term p = ∑ p ∈ sq, term p := by
      refine Finset.sum_subset_zero_on_sdiff (fun ab hab ↦ ?_) (fun ab hab ↦ ?_) fun _ _ ↦ rfl
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab ⊢
        exact ⟨by lia, by lia⟩
      · rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
        have hab1 : ab.1 < 2 * N + 1 ∧ ab.2 < 2 * N + 1 := hab.1
        refine hterm_zero ab ?_
        by_contra hle
        simp only [not_or, not_lt] at hle
        exact hab.2 (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by lia),
          Finset.mem_range.mpr (by lia)⟩)
    exact h1.trans h2.symm
  rw [h_reidx, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hneg : (-adJet N F) ^ p.2 = ((-1 : ℂ) ^ p.2) • (adJet N F) ^ p.2 := by
    rw [← neg_one_smul ℂ (adJet N F), smul_pow]
  rw [hneg, mul_smul_comm, smul_smul]

private lemma exp_conj_matrix {N : ℕ} (P A : Matrix (JetIdx N) (JetIdx N) ℂ) :
    NormedSpace.exp (NormedSpace.exp P * A * NormedSpace.exp (-P)) =
      NormedSpace.exp P * NormedSpace.exp A * NormedSpace.exp (-P) := by
  rw [Matrix.exp_neg, Matrix.exp_conj (NormedSpace.exp P) A (Matrix.isUnit_exp P)]

/-- Conjugation by a list of generators `gens` preserves `NormedSpace.exp (adJet N ·) = 1`. -/
theorem exp_adJet_foldr_eq_one (N M : ℕ) (hNM : 2 * N ≤ M)
    (gens : List (MvPowerSeries (Fin 2) ℂ)) (hgens : ∀ F ∈ gens, HasOrder 3 F) :
    NormedSpace.exp (adJet N (gens.foldr (fun F acc ↦ expAdTrunc M F acc) H2)) = 1 := by
  have hconj : ∀ (ls : List (MvPowerSeries (Fin 2) ℂ)), (∀ F ∈ ls, HasOrder 3 F) →
      HasOrder 2 (ls.foldr (fun F acc ↦ expAdTrunc M F acc) H2) ∧
        NormedSpace.exp (adJet N (ls.foldr (fun F acc ↦ expAdTrunc M F acc) H2)) = 1 := by
    intro ls hls
    induction ls with
    | nil =>
      exact ⟨hasOrder_H2, exp_adJet_H2_eq_one N⟩
    | cons F ts ih =>
      have hts : ∀ G ∈ ts, HasOrder 3 G := fun G hG ↦ hls G (List.mem_cons_of_mem F hG)
      have hF : HasOrder 3 F := hls F List.mem_cons_self
      obtain ⟨ih2, ihexp⟩ := ih hts
      refine ⟨hasOrder_expAdTrunc hF (by lia) ih2, ?_⟩
      simp only [List.foldr_cons]
      rw [adJet_expAdTrunc_step N M hNM hF ih2, exp_conj_matrix, ihexp, mul_one]
      have hc : Commute (adJet N F) (-adJet N F) := (Commute.refl _).neg_right
      rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
  exact (hconj gens hgens).2

end Papers.arxiv_2112_15063
