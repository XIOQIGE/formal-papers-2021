module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_33.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Space T_{1/2} Spectral Gap and Noise Escape

This module proves an unconditional, dimension-free 99%-regime direct product testing theorem over
arbitrary finite product probability spaces `(∀ i : ι, D i, PMF.pi μ)`:

1. **Product-space `T_{1/2}` spectral gap** (`noiseQuad_le_half_sq_add_half_mean_sq`,
   `noise_escape_set`): proved cleanly by induction on `|ι|` via the two-variable ANOVA identity,
   with zero dependence on alphabet sizes or minimum atom probabilities.
2. **Coordinatewise plurality decoder** (`dpPlurality`): for each coordinate `i` and value
   `a : D i`, selects the maximum-weight output value of `φ(a, x_{-i})_i` over `x_{-i} ~ μ_{-i}`.
3. **99%-regime Direct Product Testing** (`directProduct_testing_99`):
   `probDist μ φ (fun x i ↦ dpPlurality μ φ i (x i)) ≤ 10000 * dpTestRejectProb μ φ`.
   Proved via the prefix-bootstrapping quadratic self-improvement argument
   (`δ_m ≤ 44 α + 18 δ_m^2` and `δ_{m+1} ≤ δ_m + 8 α`).
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section NoiseSpectralGap

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type v} [∀ i, Fintype (D i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] in
/-- Sum of `(ν a).toReal` over all `a` equals `1`. -/
theorem sum_pmf_toReal_dp {α : Type*} [Fintype α] (ν : PMF α) :
    (∑ a : α, (ν a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ a)]
  have h1 : (∑ a : α, ν a) = 1 := by simpa [tsum_fintype] using ν.tsum_coe
  rw [h1, ENNReal.toReal_one]

/-- Sum of `(PMF.pi μ x).toReal` over all `x` equals `1`. -/
theorem sum_pi_toReal_dp (μ : ∀ i, PMF (D i)) :
    (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal) = 1 :=
  sum_pmf_toReal_dp (Cslib.Probability.PMF.pi μ)

omit [Fintype ι] [∀ i, Fintype (D i)] in
/-- Splitting `(∀ i, D i)` into `D i₀ × (∀ j : {i // i ≠ i₀}, D j.1)`. -/
def splitAtEquiv (i₀ : ι) :
    (∀ i, D i) ≃ D i₀ × (∀ j : {i : ι // i ≠ i₀}, D j.1) where
  toFun x := (x i₀, fun j ↦ x j.1)
  invFun p i := if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem splitAtEquiv_symm_self (i₀ : ι) (a : D i₀)
    (y : ∀ j : {i : ι // i ≠ i₀}, D j.1) :
    (splitAtEquiv i₀).symm (a, y) i₀ = a := by
  simp [splitAtEquiv]

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem splitAtEquiv_symm_ne (i₀ : ι) (a : D i₀)
    (y : ∀ j : {i : ι // i ≠ i₀}, D j.1) {i : ι} (hi : i ≠ i₀) :
    (splitAtEquiv i₀).symm (a, y) i = y ⟨i, hi⟩ := by
  simp [splitAtEquiv, hi]

omit [∀ i, Fintype (D i)] in
/-- Factorization of `PMF.pi μ` across `splitAtEquiv i₀`. -/
theorem pi_splitAt_toReal [∀ i, Finite (D i)] (μ : ∀ i, PMF (D i)) (i₀ : ι)
    (a : D i₀) (y : ∀ j : {i : ι // i ≠ i₀}, D j.1) :
    (Cslib.Probability.PMF.pi μ ((splitAtEquiv i₀).symm (a, y))).toReal =
      (μ i₀ a).toReal *
        (Cslib.Probability.PMF.pi (fun j : {i : ι // i ≠ i₀} ↦ μ j.1) y).toReal := by
  rw [← ENNReal.toReal_mul]
  congr 1
  simp only [Cslib.Probability.PMF.pi_apply]
  rw [← Finset.mul_prod_erase univ (fun i ↦ μ i ((splitAtEquiv i₀).symm (a, y) i)) (mem_univ i₀)]
  congr 1
  · simp [splitAtEquiv]
  · refine Finset.prod_bij (fun i hi ↦ ⟨i, (mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ _; exact ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, rfl⟩
    · intro i hi; simp [splitAtEquiv, (mem_erase.mp hi).1]

/-- Noise quadratic form `Q(f) = E_{σ, x, w}[f(x) * f(mixBool σ x w)]` for `T_{1/2}` on a finite
product probability space `(∀ i, D i, PMF.pi μ)`. -/
noncomputable def noiseQuad (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → ℝ) : ℝ :=
  (1 / (Fintype.card (ι → Bool) : ℝ)) *
    ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
        f x * f (mixBool σ x w)

/-- **Product-space `T_{1/2}` spectral gap**: for every finite product probability space `(D, μ)`
and every real-valued function `f : (∀ i, D i) → ℝ`,
`E_{σ, x, w}[f(x) f(mixBool σ x w)] ≤ (1/2) E[f^2] + (1/2) (E[f])^2`. -/
theorem noiseQuad_le_half_sq_add_half_mean_sq (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → ℝ) :
    noiseQuad μ f ≤
      (1 / 2 : ℝ) * (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * (f x) ^ 2) +
      (1 / 2 : ℝ) * (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * f x) ^ 2 := by
  -- Strong induction on `n = Fintype.card ι`.
  have hmain : ∀ (n : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (_hn : Fintype.card ι = n)
      (D : ι → Type v) [∀ i, Fintype (D i)] (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → ℝ),
      noiseQuad μ f ≤
        (1 / 2 : ℝ) * (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * (f x) ^ 2) +
        (1 / 2 : ℝ) * (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * f x) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ι _ _ hn D _ μ f
      by_cases hemp : IsEmpty ι
      · -- Base case `|ι| = 0`: the product space is a singleton, so `f` is constant.
        let x0 : ∀ i, D i := fun i ↦ (hemp.false i).elim
        have huniq : ∀ x : ∀ i, D i, x = x0 := fun x ↦ funext fun i ↦ (hemp.false i).elim
        have hpi0 : (Cslib.Probability.PMF.pi μ x0).toReal = 1 := by
          have h := sum_pi_toReal_dp μ
          rw [Finset.sum_eq_single x0] at h
          · exact h
          · intro x _ hne; exact absurd (huniq x) hne
          · intro hmem; exact absurd (mem_univ x0) hmem
        have hcard1 : Fintype.card (ι → Bool) = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨fun i ↦ (hemp.false i).elim, fun σ ↦ funext fun i ↦ (hemp.false i).elim⟩
        have hQ : noiseQuad μ f = (f x0) ^ 2 := by
          unfold noiseQuad
          rw [hcard1]
          simp only [Nat.cast_one, div_one, one_mul]
          let σ0 : ι → Bool := fun i ↦ (hemp.false i).elim
          rw [Finset.sum_eq_single σ0]
          · rw [Finset.sum_eq_single x0]
            · rw [Finset.sum_eq_single x0]
              · rw [huniq (mixBool σ0 x0 x0), hpi0]; ring
              · intro w _ hne; exact absurd (huniq w) hne
              · intro hmem; exact absurd (mem_univ x0) hmem
            · intro x _ hne; exact absurd (huniq x) hne
            · intro hmem; exact absurd (mem_univ x0) hmem
          · intro σ _ hne; exact absurd (funext fun i ↦ (hemp.false i).elim) hne
          · intro hmem; exact absurd (mem_univ σ0) hmem
        have hsq : (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * (f x) ^ 2) =
            (f x0) ^ 2 := by
          rw [Finset.sum_eq_single x0]
          · rw [hpi0, one_mul]
          · intro x _ hne; exact absurd (huniq x) hne
          · intro hmem; exact absurd (mem_univ x0) hmem
        have hmean : (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * f x) = f x0 := by
          rw [Finset.sum_eq_single x0]
          · rw [hpi0, one_mul]
          · intro x _ hne; exact absurd (huniq x) hne
          · intro hmem; exact absurd (mem_univ x0) hmem
        rw [hQ, hsq, hmean]
        linarith
      · -- Inductive step `|ι| ≥ 1`: peel off one coordinate `i₀ : ι`.
        have hne_ι : Nonempty ι := not_isEmpty_iff.mp hemp
        let i₀ : ι := Classical.arbitrary ι
        let J := {i : ι // i ≠ i₀}
        let DJ : J → Type _ := fun j ↦ D j.1
        let μJ : ∀ j : J, PMF (DJ j) := fun j ↦ μ j.1
        have hcardJ : Fintype.card J < n := by
          rw [← hn]
          have h1 : Fintype.card J = (univ.erase i₀).card := by
            rw [Fintype.card_subtype]
            congr 1; ext i; simp [Finset.mem_erase]
          rw [h1, Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ]
          exact Nat.sub_lt Fintype.card_pos Nat.one_pos
        let eX := splitAtEquiv (D := D) i₀
        let eσ := splitAtEquiv (D := fun _ : ι ↦ Bool) i₀
        have hcardσ : (Fintype.card (ι → Bool) : ℝ) = 2 * (Fintype.card (J → Bool) : ℝ) := by
          have h1 := Fintype.card_congr eσ
          rw [Fintype.card_prod, Fintype.card_bool] at h1
          exact_mod_cast h1
        have hmix_split : ∀ (b : Bool) (τ : J → Bool) (a a' : D i₀)
            (xJ wJ : ∀ j : J, DJ j),
            mixBool (eσ.symm (b, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ)) =
              eX.symm (if b then a else a', mixBool τ xJ wJ) := by
          intro b τ a a' xJ wJ
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_self]
          · simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_ne _ _ _ hi]
        -- Define fiber functions `fa a xJ`, marginal `fbar xJ`, fiber means `m a`, and mean `M`.
        let fa : D i₀ → (∀ j : J, DJ j) → ℝ := fun a xJ ↦ f (eX.symm (a, xJ))
        let fbar : (∀ j : J, DJ j) → ℝ := fun xJ ↦
          ∑ a : D i₀, (μ i₀ a).toReal * fa a xJ
        let m : D i₀ → ℝ := fun a ↦
          ∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * fa a xJ
        let M : ℝ := ∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * f x
        let E2 : ℝ := ∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * (f x) ^ 2
        have hsum_i0 : (∑ a : D i₀, (μ i₀ a).toReal) = 1 := sum_pmf_toReal_dp (μ i₀)
        have hsum_J : (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal) = 1 :=
          sum_pi_toReal_dp μJ
        have hM_eq1 : M = ∑ a : D i₀, (μ i₀ a).toReal * m a := by
          dsimp only [M, m]
          rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xJ _ ↦ ?_
          rw [pi_splitAt_toReal μ i₀ a xJ]
          ring
        have hM_eq2 :
            M = ∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * fbar xJ := by
          dsimp only [M, fbar]
          rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun xJ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [pi_splitAt_toReal μ i₀ a xJ]
          ring
        have hE2_eq : E2 = ∑ a : D i₀, (μ i₀ a).toReal *
            (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ) ^ 2) := by
          dsimp only [E2]
          rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xJ _ ↦ ?_
          rw [pi_splitAt_toReal μ i₀ a xJ]
          ring
        -- Decompose `noiseQuad μ f = (1/2) * E_a[noiseQuad μJ (fa a)] + (1/2) * noiseQuad μJ fbar`.
        have hQ_split : noiseQuad μ f =
            (1 / 2 : ℝ) * (∑ a : D i₀, (μ i₀ a).toReal * noiseQuad μJ (fa a)) +
            (1 / 2 : ℝ) * noiseQuad μJ fbar := by
          unfold noiseQuad
          rw [← Equiv.sum_comp eσ.symm, Fintype.sum_prod_type, Fintype.sum_bool]
          have htrue :
              (∑ τ : J → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
                  f x * f (mixBool (eσ.symm (true, τ)) x w)) =
              ∑ a : D i₀, (μ i₀ a).toReal *
                (∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                  (Cslib.Probability.PMF.pi μJ xJ).toReal *
                    (Cslib.Probability.PMF.pi μJ wJ).toReal *
                    fa a xJ * fa a (mixBool τ xJ wJ)) := by
            have h1 : ∀ τ : J → Bool,
                (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
                  (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
                    f x * f (mixBool (eσ.symm (true, τ)) x w)) =
                ∑ a : D i₀, (μ i₀ a).toReal *
                  (∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                    (Cslib.Probability.PMF.pi μJ xJ).toReal *
                      (Cslib.Probability.PMF.pi μJ wJ).toReal *
                      fa a xJ * fa a (mixBool τ xJ wJ)) := by
              intro τ
              rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun xJ _ ↦ ?_
              rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.mul_sum]
              have hinner :
                  (∑ a' : D i₀, ∑ wJ : ∀ j : J, DJ j,
                    (Cslib.Probability.PMF.pi μ (eX.symm (a, xJ))).toReal *
                      (Cslib.Probability.PMF.pi μ (eX.symm (a', wJ))).toReal *
                      f (eX.symm (a, xJ)) *
                      f (mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ)))) =
                  (∑ a' : D i₀, (μ i₀ a').toReal) *
                    ((μ i₀ a).toReal * ∑ wJ : ∀ j : J, DJ j,
                      (Cslib.Probability.PMF.pi μJ xJ).toReal *
                        (Cslib.Probability.PMF.pi μJ wJ).toReal *
                        fa a xJ * fa a (mixBool τ xJ wJ)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun wJ _ ↦ ?_
                rw [pi_splitAt_toReal μ i₀ a xJ, pi_splitAt_toReal μ i₀ a' wJ,
                  hmix_split true τ a a' xJ wJ]
                simp only [↓reduceIte, fa]
                ring
              rw [hinner, hsum_i0, one_mul, Finset.mul_sum]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
          have hfalse :
              (∑ τ : J → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
                  f x * f (mixBool (eσ.symm (false, τ)) x w)) =
              ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal *
                  fbar xJ * fbar (mixBool τ xJ wJ) := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun xJ _ ↦ ?_
            have h1 : ∀ a : D i₀,
                (∑ w : ∀ i, D i,
                  (Cslib.Probability.PMF.pi μ (eX.symm (a, xJ))).toReal *
                    (Cslib.Probability.PMF.pi μ w).toReal *
                    f (eX.symm (a, xJ)) *
                    f (mixBool (eσ.symm (false, τ)) (eX.symm (a, xJ)) w)) =
                ∑ wJ : ∀ j : J, DJ j,
                  ((μ i₀ a).toReal * fa a xJ) *
                    ((Cslib.Probability.PMF.pi μJ xJ).toReal *
                      (Cslib.Probability.PMF.pi μJ wJ).toReal *
                      fbar (mixBool τ xJ wJ)) := by
              intro a
              rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun wJ _ ↦ ?_
              dsimp only [fbar]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [pi_splitAt_toReal μ i₀ a xJ, pi_splitAt_toReal μ i₀ a' wJ,
                hmix_split false τ a a' xJ wJ]
              simp only [Bool.false_eq_true, ↓reduceIte, fa]
              ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun wJ _ ↦ ?_
            rw [← Finset.sum_mul]
            dsimp only [fbar]
            ring
          rw [htrue, hfalse, hcardσ, mul_add]
          congr 1
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
          · ring
        -- Apply IH to each `fa a` and to `fbar`.
        have hIH_a : ∀ a : D i₀,
            noiseQuad μJ (fa a) ≤
              (1 / 2 : ℝ) * (∑ xJ : ∀ j : J, DJ j,
                (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ) ^ 2) +
              (1 / 2 : ℝ) * (m a) ^ 2 :=
          fun a ↦ ih (Fintype.card J) hcardJ J rfl DJ μJ (fa a)
        have hIH_bar :
            noiseQuad μJ fbar ≤
              (1 / 2 : ℝ) * (∑ xJ : ∀ j : J, DJ j,
                (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) +
              (1 / 2 : ℝ) * M ^ 2 := by
          have h := ih (Fintype.card J) hcardJ J rfl DJ μJ fbar
          rwa [← hM_eq2] at h
        have hsum_IH_a :
            (∑ a : D i₀, (μ i₀ a).toReal * noiseQuad μJ (fa a)) ≤
              (1 / 2 : ℝ) * E2 + (1 / 2 : ℝ) * (∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2) := by
          calc (∑ a : D i₀, (μ i₀ a).toReal * noiseQuad μJ (fa a))
              ≤ ∑ a : D i₀, (μ i₀ a).toReal *
                  ((1 / 2 : ℝ) * (∑ xJ : ∀ j : J, DJ j,
                    (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ) ^ 2) +
                  (1 / 2 : ℝ) * (m a) ^ 2) :=
                Finset.sum_le_sum fun a _ ↦
                  mul_le_mul_of_nonneg_left (hIH_a a) ENNReal.toReal_nonneg
            _ = (1 / 2 : ℝ) * E2 + (1 / 2 : ℝ) * (∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2) := by
                rw [hE2_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ ↦ by ring
        -- Two-variable ANOVA inequality: `E_a[m(a)^2] + E_J[fbar(xJ)^2] ≤ E2 + M^2`.
        have hanova :
            (∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2) +
              (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) ≤
            E2 + M ^ 2 := by
          have hnn : 0 ≤ ∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
              (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal *
                (fa a xJ - m a - fbar xJ + M) ^ 2 :=
            Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun xJ _ ↦ by positivity
          have hexp :
              (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (fa a xJ - m a - fbar xJ + M) ^ 2) =
              E2 - (∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2) -
                (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) +
                M ^ 2 := by
            have h1 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ) ^ 2) =
                E2 := by
              rw [hE2_eq]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun xJ _ ↦ by ring
            have h2 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a) ^ 2) =
                ∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have : (∑ xJ : ∀ j : J, DJ j,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a) ^ 2) =
                  ((μ i₀ a).toReal * (m a) ^ 2) *
                    ∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, hsum_J, mul_one]
            have h3 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) =
                ∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xJ _ ↦ ?_
              have : (∑ a : D i₀,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) =
                  ((Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2) *
                    ∑ a : D i₀, (μ i₀ a).toReal := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, hsum_i0, mul_one]
            have h4 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * M ^ 2) = M ^ 2 := by
              have : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * M ^ 2) =
                  (∑ a : D i₀, (μ i₀ a).toReal) *
                    ((∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal) * M ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, hsum_i0, hsum_J, one_mul, one_mul]
            have h12 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * m a)) =
                ∑ a : D i₀, (μ i₀ a).toReal * (m a) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have : (∑ xJ : ∀ j : J, DJ j,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * m a)) =
                  (μ i₀ a).toReal * m a *
                    (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * fa a xJ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this]; dsimp only [m]; ring
            have h13 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * fbar xJ)) =
                ∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xJ _ ↦ ?_
              have : (∑ a : D i₀,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * fbar xJ)) =
                  (Cslib.Probability.PMF.pi μJ xJ).toReal * fbar xJ *
                    (∑ a : D i₀, (μ i₀ a).toReal * fa a xJ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this]; dsimp only [fbar]; ring
            have h14 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * M)) =
                M ^ 2 := by
              have hfac : ∀ c : ℝ,
                  (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                    (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * c)) =
                  (∑ a : D i₀, (μ i₀ a).toReal *
                    (∑ xJ : ∀ j : J, DJ j,
                      (Cslib.Probability.PMF.pi μJ xJ).toReal * fa a xJ)) * c := by
                intro c
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hfac M]; change (∑ a : D i₀, (μ i₀ a).toReal * m a) * M = M ^ 2
              rw [← hM_eq1]; ring
            have h23 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a * fbar xJ)) =
                M ^ 2 := by
              have : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                  (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a * fbar xJ)) =
                  (∑ a : D i₀, (μ i₀ a).toReal * m a) *
                    (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * fbar xJ) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [this, ← hM_eq1, ← hM_eq2]; ring
            have h24 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a * M)) = M ^ 2 := by
              have hfac : ∀ (u : D i₀ → ℝ) (c : ℝ),
                  (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                    (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (u a * c)) =
                  (∑ a : D i₀, (μ i₀ a).toReal * u a) *
                    ((∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal) * c) := by
                intro u c
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [← mul_assoc, mul_comm ((μ i₀ a).toReal * u a), mul_assoc, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hfac m M, ← hM_eq1, hsum_J, one_mul]; ring
            have h34 : (∑ a : D i₀, ∑ xJ : ∀ j : J, DJ j,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ * M)) =
                M ^ 2 := by
              rw [Finset.sum_comm]
              have hfac : ∀ (v : (∀ j : J, DJ j) → ℝ) (c : ℝ),
                  (∑ xJ : ∀ j : J, DJ j, ∑ a : D i₀,
                    (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (v xJ * c)) =
                  (∑ xJ : ∀ j : J, DJ j, (Cslib.Probability.PMF.pi μJ xJ).toReal * v xJ) *
                    ((∑ a : D i₀, (μ i₀ a).toReal) * c) := by
                intro v c
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun xJ _ ↦ ?_
                rw [← mul_assoc, mul_comm ((Cslib.Probability.PMF.pi μJ xJ).toReal * v xJ),
                  mul_assoc, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hfac fbar M, ← hM_eq2, hsum_i0, one_mul]; ring
            have hpoly : ∀ a xJ,
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (fa a xJ - m a - fbar xJ + M) ^ 2 =
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ) ^ 2 +
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a) ^ 2 +
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ) ^ 2 +
                (μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * M ^ 2 -
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * m a)) -
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (fa a xJ * fbar xJ)) +
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fa a xJ * M)) +
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a * fbar xJ)) -
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (m a * M)) -
                2 * ((μ i₀ a).toReal * (Cslib.Probability.PMF.pi μJ xJ).toReal * (fbar xJ * M)) :=
              fun _ _ ↦ by ring
            simp only [hpoly, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [h1, h2, h3, h4, h12, h13, h14, h23, h24, h34]
            ring
          linarith
        linarith
  exact hmain (Fintype.card ι) ι rfl D μ f

/-- **Escape probability for `T_{1/2}` on a product space**: for any event `P` of probability `p`,
`Pr_{σ, x, w}[P x ∧ ¬ P (mixBool σ x w)] ≥ p * (1 - p) / 2`. -/
theorem noise_escape_set (μ : ∀ i, PMF (D i)) (P : (∀ i, D i) → Prop) [DecidablePred P] :
    let p : ℝ := ∑ x : ∀ i, D i, if P x then (Cslib.Probability.PMF.pi μ x).toReal else 0
    p * (1 - p) / 2 ≤
      (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if P x ∧ ¬ P (mixBool σ x w) then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0 := by
  intro p
  let f : (∀ i, D i) → ℝ := fun x ↦ if P x then 1 else 0
  have hQ := noiseQuad_le_half_sq_add_half_mean_sq μ f
  have hmean : (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * f x) = p := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f]; split_ifs <;> ring
  have hsq : (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * (f x) ^ 2) = p := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [f]; split_ifs <;> ring
  have hadd :
      noiseQuad μ f +
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            (if P x ∧ ¬ P (mixBool σ x w) then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0) = p := by
    unfold noiseQuad
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hinner : ∀ σ : ι → Bool,
        (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
            f x * f (mixBool σ x w)) +
        (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if P x ∧ ¬ P (mixBool σ x w) then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) = p := by
      intro σ
      rw [← Finset.sum_add_distrib]
      have h1 :
          (∑ x : ∀ i, D i,
            ((∑ w : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
                f x * f (mixBool σ x w)) +
            (∑ w : ∀ i, D i,
              if P x ∧ ¬ P (mixBool σ x w) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0))) =
          ∑ x : ∀ i, D i,
            (if P x then (Cslib.Probability.PMF.pi μ x).toReal else 0) *
              (∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp only [f]
        by_cases h1 : P x <;> by_cases h2 : P (mixBool σ x w) <;> simp [h1, h2]
      rw [h1]
      simp_rw [sum_pi_toReal_dp μ, mul_one]
      rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hmean, hsq] at hQ
  linarith


end NoiseSpectralGap

end Papers.lipics_icalp_2021_33
