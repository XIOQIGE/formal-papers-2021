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

public import Papers.lipics_icalp_2021_33.NoiseSpectralGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 99%-Regime Direct Product Testing over General Product Spaces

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

section DirectProductTesting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]


/-- Rejection probability of the 2-query direct-product test with uniform random mask `σ`:
`Pr_{σ, x, w}[∃ i, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i]`. -/
noncomputable def dpTestRejectProb {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) : ℝ :=
  (1 / (Fintype.card (ι → Bool) : ℝ)) *
    ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
      if ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
      else 0

theorem dpTestRejectProb_eq {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) :
    dpTestRejectProb μ φ =
      (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0 := by
  unfold dpTestRejectProb
  rfl

theorem dpTestRejectProb_nonneg {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) :
    0 ≤ dpTestRejectProb μ φ := by
  unfold dpTestRejectProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> positivity

/-- Conditional probability that `φ(a, x_{-i})_i = v` over `x_{-i} ~ μ_{-i}`. -/
private noncomputable def dpCoordWeight {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) (i : ι) (a : D i) (v : G) : ℝ :=
  ∑ y : ∀ j : {j : ι // j ≠ i}, D j.1,
    if φ ((splitAtEquiv i).symm (a, y)) i = v then
      (Cslib.Probability.PMF.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1) y).toReal
    else 0

/-- Coordinatewise plurality decoder for `φ : (∀ i, D i) → ι → G`:
for each `i : ι` and `a : D i`, selects a value `v : G` maximizing
`Pr_{x_{-i} ~ μ_{-i}}[φ(a, x_{-i})_i = v]`. -/
noncomputable def dpPlurality {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) (i : ι) (a : D i) : G :=
  let vals : Finset G := univ.image fun y : ∀ j : {j : ι // j ≠ i}, D j.1 ↦
    φ ((splitAtEquiv i).symm (a, y)) i
  if hne : vals.Nonempty then
    Classical.choose (Finset.exists_max_image vals (dpCoordWeight μ φ i a) hne)
  else
    φ (fun j ↦ (Classical.choice (by
      have hsum := sum_pi_toReal_dp μ
      by_contra h
      have hemp : IsEmpty (∀ l, D l) := not_nonempty_iff.mp h
      rw [Finset.sum_eq_zero (fun x _ ↦ (hemp.false x).elim)] at hsum
      norm_num at hsum) : ∀ l, D l) j) i

/-- Every value `v ≠ dpPlurality μ φ i a` has conditional weight at most `1 / 2`. -/
private theorem dpCoordWeight_le_half {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) (i : ι) (a : D i) (v : G)
    (hne : v ≠ dpPlurality μ φ i a) :
    dpCoordWeight μ φ i a v ≤ 1 / 2 := by
  have hdom_ne : Nonempty (∀ l, D l) := by
    have hsum := sum_pi_toReal_dp μ
    by_contra h
    have hemp : IsEmpty (∀ l, D l) := not_nonempty_iff.mp h
    rw [Finset.sum_eq_zero (fun x _ ↦ (hemp.false x).elim)] at hsum
    norm_num at hsum
  let x0 : ∀ l, D l := Classical.arbitrary _
  let y0 : ∀ j : {j : ι // j ≠ i}, D j.1 := fun j ↦ x0 j.1
  let vals : Finset G := univ.image fun y : ∀ j : {j : ι // j ≠ i}, D j.1 ↦
    φ ((splitAtEquiv i).symm (a, y)) i
  have hvals_ne : vals.Nonempty := ⟨φ ((splitAtEquiv i).symm (a, y0)) i,
    mem_image_of_mem _ (mem_univ y0)⟩
  have hg_eq : dpPlurality μ φ i a =
      Classical.choose (Finset.exists_max_image vals (dpCoordWeight μ φ i a) hvals_ne) := by
    unfold dpPlurality
    dsimp only
    split_ifs
    · rfl
    · contradiction
  have hmax : dpCoordWeight μ φ i a v ≤ dpCoordWeight μ φ i a (dpPlurality μ φ i a) := by
    by_cases hv : v ∈ vals
    · rw [hg_eq]
      exact (Classical.choose_spec
        (Finset.exists_max_image vals (dpCoordWeight μ φ i a) hvals_ne)).2 v hv
    · have hzero : dpCoordWeight μ φ i a v = 0 := by
        unfold dpCoordWeight
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hneq : φ ((splitAtEquiv i).symm (a, y)) i ≠ v := fun heq ↦
          hv (mem_image.mpr ⟨y, mem_univ y, heq⟩)
        simp [hneq]
      rw [hzero]
      unfold dpCoordWeight
      refine Finset.sum_nonneg fun _ _ ↦ ?_
      split_ifs <;> positivity
  have hsum_le : dpCoordWeight μ φ i a v + dpCoordWeight μ φ i a (dpPlurality μ φ i a) ≤ 1 := by
    unfold dpCoordWeight
    rw [← Finset.sum_add_distrib]
    have h1 :
        (∑ y : ∀ j : {j : ι // j ≠ i}, D j.1,
          ((if φ ((splitAtEquiv i).symm (a, y)) i = v then
              (Cslib.Probability.PMF.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1) y).toReal else 0) +
           (if φ ((splitAtEquiv i).symm (a, y)) i = dpPlurality μ φ i a then
              (Cslib.Probability.PMF.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1) y).toReal else 0))) ≤
        ∑ y : ∀ j : {j : ι // j ≠ i}, D j.1,
          (Cslib.Probability.PMF.pi (fun j : {j : ι // j ≠ i} ↦ μ j.1) y).toReal := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · linarith
      · linarith
      · rw [add_zero]; exact ENNReal.toReal_nonneg
    exact h1.trans_eq (sum_pi_toReal_dp (fun j : {j : ι // j ≠ i} ↦ μ j.1))
  linarith

/-- **99%-Regime Direct Product Testing Theorem**: over any finite product probability space
`(∀ i : ι, D i, PMF.pi μ)` and arbitrary codomain `G`, the coordinatewise plurality decoder
`g i a := dpPlurality μ φ i a` satisfies
`probDist μ φ (fun x i ↦ g i (x i)) ≤ 10000 * dpTestRejectProb μ φ`. -/
theorem directProduct_testing_99 {G : Type*} [DecidableEq G] (μ : ∀ i, PMF (D i))
    (φ : (∀ i, D i) → ι → G) :
    probDist μ φ (fun x i ↦ dpPlurality μ φ i (x i)) ≤
      10000 * dpTestRejectProb μ φ := by
  classical
  let g : ∀ i, D i → G := dpPlurality μ φ
  let α : ℝ := dpTestRejectProb μ φ
  by_cases hbig : (1 / 10000 : ℝ) < α
  · have h1 : probDist μ φ (fun x i ↦ g i (x i)) ≤ 1 := probDist_le_one μ _ _
    linarith
  push Not at hbig
  -- Enumerate `ι ≃ Fin n` and analyze the prefix bad sets `W m x`.
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let W : ℕ → (∀ i, D i) → Finset ι := fun m x ↦
    univ.filter fun i : ι ↦ (e i).1 < m ∧ φ x i ≠ g i (x i)
  let δ : ℕ → ℝ := fun m ↦
    ∑ x : ∀ i, D i, if (W m x).Nonempty then (Cslib.Probability.PMF.pi μ x).toReal else 0
  let δ1 : ℕ → ℝ := fun m ↦
    ∑ x : ∀ i, D i, if (W m x).card = 1 then (Cslib.Probability.PMF.pi μ x).toReal else 0
  let δ2 : ℕ → ℝ := fun m ↦
    ∑ x : ∀ i, D i, if 2 ≤ (W m x).card then (Cslib.Probability.PMF.pi μ x).toReal else 0
  -- Helper: marginal of `mixBool σ x w` is `μ`.
  have hmix_sum : ∀ (σ : ι → Bool) (F : (∀ i, D i) → ℝ),
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
          F (mixBool σ x w)) =
      ∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal * F u := by
    intro σ F
    let eSw : ((∀ i, D i) × (∀ i, D i)) ≃ ((∀ i, D i) × (∀ i, D i)) :=
      { toFun := fun p ↦ (mixBool σ p.1 p.2, mixBool σ p.2 p.1)
        invFun := fun p ↦ (mixBool σ p.1 p.2, mixBool σ p.2 p.1)
        left_inv := fun ⟨x, w⟩ ↦ Prod.ext
          (funext fun i ↦ by cases h : σ i <;> simp [h])
          (funext fun i ↦ by cases h : σ i <;> simp [h])
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext
          (funext fun i ↦ by cases h : σ i <;> simp [h])
          (funext fun i ↦ by cases h : σ i <;> simp [h]) }
    have hpi_sw : ∀ x w : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal =
        (Cslib.Probability.PMF.pi μ (mixBool σ x w)).toReal *
          (Cslib.Probability.PMF.pi μ (mixBool σ w x)).toReal := by
      intro x w
      rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
      congr 1
      simp only [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases h : σ i <;> simp [h, mul_comm]
    rw [← Fintype.sum_prod_type']
    have h1 :
        (∑ p : (∀ i, D i) × (∀ i, D i),
          (Cslib.Probability.PMF.pi μ p.1).toReal * (Cslib.Probability.PMF.pi μ p.2).toReal *
            F (mixBool σ p.1 p.2)) =
        ∑ p : (∀ i, D i) × (∀ i, D i),
          (Cslib.Probability.PMF.pi μ (eSw p).1).toReal *
            (Cslib.Probability.PMF.pi μ (eSw p).2).toReal * F (eSw p).1 := by
      refine Finset.sum_congr rfl fun ⟨x, w⟩ _ ↦ ?_
      rw [hpi_sw x w]; rfl
    rw [h1]
    rw [Fintype.sum_equiv eSw _ (fun p : (∀ i, D i) × (∀ i, D i) ↦
      (Cslib.Probability.PMF.pi μ p.1).toReal *
        (Cslib.Probability.PMF.pi μ p.2).toReal * F p.1) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have : (∑ v : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal * F u) =
        (Cslib.Probability.PMF.pi μ u).toReal * F u *
          ∑ v : ∀ i, D i, (Cslib.Probability.PMF.pi μ v).toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, sum_pi_toReal_dp μ, mul_one]
  -- (1) Decomposition `δ m = δ1 m + δ2 m`.
  have hδ_split : ∀ m, δ m = δ1 m + δ2 m := by
    intro m
    dsimp only [δ, δ1, δ2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hc := (W m x).card_pos
    by_cases h0 : (W m x).card = 0
    · have hne : ¬ (W m x).Nonempty :=
        Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      simp [hne, h0]
    · have hne : (W m x).Nonempty := hc.mp (Nat.pos_of_ne_zero h0)
      by_cases h1 : (W m x).card = 1
      · simp [hne, h1]
      · have h2 : 2 ≤ (W m x).card := by omega
        simp [hne, h1, h2]
  -- (2) `δ2 m ≤ 4 * α + 2 * (δ m)^2` via independent `(u, v) = (mixBool σ x w, mixBool (!σ) x z)`.
  have hδ2_le : ∀ m, δ2 m ≤ 4 * α + 2 * (δ m) ^ 2 := by
    intro m
    -- For every `x` with `2 ≤ (W m x).card`, at least half of `σ` split `W m x`.
    have hsplit_half : ∀ x : ∀ i, D i, 2 ≤ (W m x).card →
        (Fintype.card (ι → Bool) : ℝ) / 2 ≤
          ((univ.filter fun σ : ι → Bool ↦
            (∃ i ∈ W m x, σ i = true) ∧ (∃ j ∈ W m x, σ j = false)).card : ℝ) := by
      intro x hx
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hx)
      let Sgood := univ.filter fun σ : ι → Bool ↦ σ i₁ ≠ σ i₂
      let Sbad := univ.filter fun σ : ι → Bool ↦ ¬ (σ i₁ ≠ σ i₂)
      let tog : (ι → Bool) ≃ (ι → Bool) :=
        { toFun := fun σ ↦ Function.update σ i₁ (!(σ i₁))
          invFun := fun σ ↦ Function.update σ i₁ (!(σ i₁))
          left_inv := fun σ ↦ by funext i; by_cases h : i = i₁ <;> simp [h]
          right_inv := fun σ ↦ by funext i; by_cases h : i = i₁ <;> simp [h] }
      have hbij : Sgood.card = Sbad.card := by
        refine Finset.card_bij (fun σ _ ↦ tog σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Sgood, Sbad, mem_filter, mem_univ, true_and, not_not, tog,
            Equiv.coe_fn_mk] at hσ ⊢
          rw [Function.update_self, Function.update_of_ne hne12.symm]
          cases h1 : σ i₁ <;> cases h2 : σ i₂ <;> simp_all
        · intro σ₁ _ σ₂ _ h; exact tog.injective h
        · intro σ hσ
          refine ⟨tog σ, ?_, tog.right_inv σ⟩
          simp only [Sgood, Sbad, mem_filter, mem_univ, true_and, not_not, tog,
            Equiv.coe_fn_mk] at hσ ⊢
          rw [Function.update_self, Function.update_of_ne hne12.symm]
          cases h1 : σ i₁ <;> cases h2 : σ i₂ <;> simp_all
      have htot : Sgood.card + Sbad.card = Fintype.card (ι → Bool) := by
        simpa [Sgood, Sbad] using
          Finset.card_filter_add_card_filter_not (s := (univ : Finset (ι → Bool)))
            (fun σ : ι → Bool ↦ σ i₁ ≠ σ i₂)
      have hsub : Sgood ⊆ univ.filter fun σ : ι → Bool ↦
          (∃ i ∈ W m x, σ i = true) ∧ (∃ j ∈ W m x, σ j = false) := by
        intro σ hσ
        simp only [Sgood, mem_filter, mem_univ, true_and] at hσ ⊢
        cases h1 : σ i₁ <;> cases h2 : σ i₂
        · exact absurd (h1.trans h2.symm) hσ
        · exact ⟨⟨i₂, hi₂, h2⟩, ⟨i₁, hi₁, h1⟩⟩
        · exact ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩
        · exact absurd (h1.trans h2.symm) hσ
      have hle_nat : Sgood.card ≤ (univ.filter fun σ : ι → Bool ↦
          (∃ i ∈ W m x, σ i = true) ∧ (∃ j ∈ W m x, σ j = false)).card :=
        Finset.card_le_card hsub
      have hcast : (Fintype.card (ι → Bool) : ℝ) ≤ 2 * (Sgood.card : ℝ) := by
        have : Fintype.card (ι → Bool) ≤ 2 * Sgood.card := by omega
        exact_mod_cast this
      have hle_r : (Sgood.card : ℝ) ≤ _ := Nat.cast_le.mpr hle_nat
      linarith
    -- LHS lower bound: `(1/2) * δ2 m ≤ Pr_{σ, x, w, z}[split W m x]`.
    let Esplit : (ι → Bool) → (∀ i, D i) → Prop := fun σ x ↦
      (∃ i ∈ W m x, σ i = true) ∧ (∃ j ∈ W m x, σ j = false)
    have hLHS : (1 / 2 : ℝ) * δ2 m ≤
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
            if Esplit σ x then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ w).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0 := by
      have hsimp :
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
              (if Esplit σ x then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) =
          ∑ x : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ x).toReal *
              (((univ.filter fun σ : ι → Bool ↦ Esplit σ x).card : ℝ) /
                (Fintype.card (ι → Bool) : ℝ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : ∀ σ : ι → Bool,
            (∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
              if Esplit σ x then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) =
            if Esplit σ x then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
          intro σ
          by_cases hE : Esplit σ x
          · simp only [hE, ↓reduceIte]
            have : (∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal) =
                (Cslib.Probability.PMF.pi μ x).toReal *
                  ((∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) *
                   (∑ z : ∀ i, D i, (Cslib.Probability.PMF.pi μ z).toReal)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [this, sum_pi_toReal_dp μ, mul_one, mul_one]
          · simp [hE]
        simp_rw [h1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsimp]
      dsimp only [δ2]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with h2
      · have hpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
        have hhalf : (1 / 2 : ℝ) ≤
            ((univ.filter fun σ : ι → Bool ↦ Esplit σ x).card : ℝ) /
              (Fintype.card (ι → Bool) : ℝ) := by
          rw [le_div_iff₀ hpos]
          linarith [hsplit_half x h2]
        have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal := ENNReal.toReal_nonneg
        nlinarith
      · rw [mul_zero]; positivity
    -- Pointwise union bound for `(σ, x, w, z)` with `u = mixBool σ x w`, `v = mixBool (!σ) x z`.
    have hRHS :
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
            (if Esplit σ x then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ w).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) ≤
        2 * α + (δ m) ^ 2 := by
      let T1 : ℝ := (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
          if ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0
      let T2 : ℝ := (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
          if ∃ i : ι, (!σ i) = true ∧ φ x i ≠ φ (mixBool (fun j ↦ !σ j) x z) i then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0
      let T3 : ℝ := (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
          if (W m (mixBool σ x w)).Nonempty ∧
              (W m (mixBool (fun j ↦ !σ j) x z)).Nonempty then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0
      have hle_sum :
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
              (if Esplit σ x then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) ≤ T1 + T2 + T3 := by
        dsimp only [T1, T2, T3]
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal := by positivity
        by_cases hE : Esplit σ x
        · simp only [hE, ↓reduceIte]
          by_cases h1 : ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i
          · simp only [h1, ↓reduceIte]
            split_ifs <;> linarith
          · by_cases h2 : ∃ i : ι, (!σ i) = true ∧ φ x i ≠ φ (mixBool (fun j ↦ !σ j) x z) i
            · simp only [h1, h2, ↓reduceIte]
              split_ifs <;> linarith
            · have h3 : (W m (mixBool σ x w)).Nonempty ∧
                  (W m (mixBool (fun j ↦ !σ j) x z)).Nonempty := by
                have h1' := h1; have h2' := h2
                push Not at h1' h2'
                rcases hE with ⟨⟨i, hiW, hσi⟩, ⟨j, hjW, hσj⟩⟩
                have hi1 := (mem_filter.mp hiW).2
                have hj1 := (mem_filter.mp hjW).2
                have hu_eq : φ (mixBool σ x w) i = φ x i := (h1' i hσi).symm
                have hv_eq : φ (mixBool (fun l ↦ !σ l) x z) j = φ x j :=
                  (h2' j (by simp [hσj])).symm
                refine ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi1.1, ?_⟩⟩,
                  ⟨j, mem_filter.mpr ⟨mem_univ j, hj1.1, ?_⟩⟩⟩
                · simp only [mixBool_apply, hσi, ↓reduceIte, hu_eq]; exact hi1.2
                · simp only [mixBool_apply, hσj, Bool.not_false, ↓reduceIte, hv_eq]; exact hj1.2
              simp only [h1, h2, h3, and_self, ↓reduceIte]
              linarith only [hnn]
        · simp only [hE, ↓reduceIte]
          split_ifs <;> linarith
      have hT1 : T1 = α := by
        dsimp only [T1, α, dpTestRejectProb]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h : ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i
        · simp only [h, ↓reduceIte]
          rw [← Finset.mul_sum, sum_pi_toReal_dp μ, mul_one]
        · simp [h]
      have hT2 : T2 = α := by
        dsimp only [T2, α, dpTestRejectProb]
        congr 1
        let flip : (ι → Bool) ≃ (ι → Bool) :=
          { toFun := fun σ j ↦ !(σ j)
            invFun := fun σ j ↦ !(σ j)
            left_inv := fun σ ↦ funext fun j ↦ by simp
            right_inv := fun σ ↦ funext fun j ↦ by simp }
        rw [← Equiv.sum_comp flip]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [flip, Equiv.coe_fn_mk, Bool.not_not]
        by_cases h : ∃ i : ι, σ i = true ∧ φ x i ≠ φ (mixBool σ x z) i
        · simp only [h, ↓reduceIte]
          have : (∑ w : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ w).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal) =
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ z).toReal) *
                ∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, sum_pi_toReal_dp μ, mul_one]
        · simp [h]
      have hT3 : T3 = (δ m) ^ 2 := by
        dsimp only [T3]
        have hinner : ∀ σ : ι → Bool,
            (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
              if (W m (mixBool σ x w)).Nonempty ∧
                  (W m (mixBool (fun j ↦ !σ j) x z)).Nonempty then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) = (δ m) ^ 2 := by
          intro σ
          -- Measure-preserving bijection `(x, w, z) ↦ (mix σ x w, mix (!σ) x z, mix σ w z)`.
          let e3 : ((∀ i, D i) × (∀ i, D i) × (∀ i, D i)) ≃
              ((∀ i, D i) × (∀ i, D i) × (∀ i, D i)) :=
            { toFun := fun t ↦ (mixBool σ t.1 t.2.1, mixBool (fun j ↦ !σ j) t.1 t.2.2,
                mixBool σ t.2.1 t.2.2)
              invFun := fun t ↦ (mixBool σ t.1 t.2.1, mixBool σ t.2.2 t.1,
                mixBool σ t.2.1 t.2.2)
              left_inv := fun ⟨x, w, z⟩ ↦ Prod.ext
                (funext fun i ↦ by cases h : σ i <;> simp [h])
                (Prod.ext
                  (funext fun i ↦ by cases h : σ i <;> simp [h])
                  (funext fun i ↦ by cases h : σ i <;> simp [h]))
              right_inv := fun ⟨u, v, y⟩ ↦ Prod.ext
                (funext fun i ↦ by cases h : σ i <;> simp [h])
                (Prod.ext
                  (funext fun i ↦ by cases h : σ i <;> simp [h])
                  (funext fun i ↦ by cases h : σ i <;> simp [h])) }
          have hpi3 : ∀ x w z : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ w).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal =
              (Cslib.Probability.PMF.pi μ (e3 (x, w, z)).1).toReal *
                (Cslib.Probability.PMF.pi μ (e3 (x, w, z)).2.1).toReal *
                (Cslib.Probability.PMF.pi μ (e3 (x, w, z)).2.2).toReal := by
            intro x w z
            rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
              ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
            congr 1
            simp only [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib, e3]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            cases h : σ i <;> simp [h] <;> ring
          have hsum3 :
              (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
                if (W m (mixBool σ x w)).Nonempty ∧
                    (W m (mixBool (fun j ↦ !σ j) x z)).Nonempty then
                  (Cslib.Probability.PMF.pi μ x).toReal *
                    (Cslib.Probability.PMF.pi μ w).toReal *
                    (Cslib.Probability.PMF.pi μ z).toReal
                else 0) =
              ∑ t : (∀ i, D i) × (∀ i, D i) × (∀ i, D i),
                if (W m (e3 t).1).Nonempty ∧ (W m (e3 t).2.1).Nonempty then
                  (Cslib.Probability.PMF.pi μ (e3 t).1).toReal *
                    (Cslib.Probability.PMF.pi μ (e3 t).2.1).toReal *
                    (Cslib.Probability.PMF.pi μ (e3 t).2.2).toReal
                else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            dsimp only [e3]
            rw [hpi3 x w z]
            rfl
          rw [hsum3]
          rw [Fintype.sum_equiv e3 _ (fun t : (∀ i, D i) × (∀ i, D i) × (∀ i, D i) ↦
            if (W m t.1).Nonempty ∧ (W m t.2.1).Nonempty then
              (Cslib.Probability.PMF.pi μ t.1).toReal *
                (Cslib.Probability.PMF.pi μ t.2.1).toReal *
                (Cslib.Probability.PMF.pi μ t.2.2).toReal
            else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
          have hfact :
              (∑ u : ∀ i, D i, ∑ p : (∀ i, D i) × (∀ i, D i),
                if (W m u).Nonempty ∧ (W m p.1).Nonempty then
                  (Cslib.Probability.PMF.pi μ u).toReal *
                    (Cslib.Probability.PMF.pi μ p.1).toReal *
                    (Cslib.Probability.PMF.pi μ p.2).toReal
                else 0) =
              (∑ u : ∀ i, D i, if (W m u).Nonempty then
                  (Cslib.Probability.PMF.pi μ u).toReal else 0) *
                (∑ v : ∀ i, D i, if (W m v).Nonempty then
                  (Cslib.Probability.PMF.pi μ v).toReal else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hu : (W m u).Nonempty <;> by_cases hv : (W m v).Nonempty
            · simp only [hu, hv, and_self, ↓reduceIte, ← Finset.mul_sum,
                sum_pi_toReal_dp μ, mul_one]
            · simp [hu, hv]
            · simp [hu, hv]
            · simp [hu, hv]
          rw [hfact]
          dsimp only [δ]
          ring
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    linarith
  -- (3) `δ1 m ≤ 8 * α + 8 * δ2 m` via `noise_escape_set` on each singleton fiber `A(i, a, v)`.
  have hδ1_le : ∀ m, δ1 m ≤ 8 * α + 8 * δ2 m := by
    intro m
    let Im : Finset ι := univ.filter fun i : ι ↦ (e i).1 < m
    have hlow : (1 / 8 : ℝ) * δ1 m ≤
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            if ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
                ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0 := by
      -- Since `W m x = {i}` is disjoint over `i ∈ Im`, swap the sum over `i ∈ Im` outside.
      have hdisj :
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
              (if ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
                  ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) =
          ∑ i ∈ Im, (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
              if σ i = true ∧ W m x = {i} ∧
                  ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        symm
        by_cases hex : ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
            ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i)
        · rcases hex with ⟨i₀, hi₀, hσ0, hW0, hnot0⟩
          have hex' : ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
              ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) :=
            ⟨i₀, hi₀, hσ0, hW0, hnot0⟩
          simp only [hex', ↓reduceIte]
          rw [Finset.sum_eq_single i₀]
          · simp [hσ0, hW0, hnot0]
          · intro i _ hnei
            have hneW : W m x ≠ {i} := by
              rw [hW0]; intro h; exact hnei (Finset.singleton_injective h).symm
            simp [hneW]
          · intro h; exact absurd hi₀ h
        · simp only [hex, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬ (σ i = true ∧ W m x = {i} ∧
              ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i)) :=
            fun h ↦ hex ⟨i, hi, h⟩
          simp only [hnot, ↓reduceIte]
      rw [hdisj]
      -- Also decompose `δ1 m = ∑ i ∈ Im, Pr_x[W m x = {i}]`.
      have hδ1_decomp : δ1 m =
          ∑ i ∈ Im, ∑ x : ∀ i, D i,
            if W m x = {i} then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
        dsimp only [δ1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h1 : (W m x).card = 1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hi₀_mem : i₀ ∈ Im := by
            have : i₀ ∈ W m x := by rw [hi₀]; exact mem_singleton_self i₀
            exact mem_filter.mpr ⟨mem_univ i₀, (mem_filter.mp this).2.1⟩
          simp only [h1, ↓reduceIte]; rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hnei
            have hneW : W m x ≠ {i} := by
              rw [hi₀]; intro h; exact hnei (Finset.singleton_injective h).symm
            simp [hneW]
          · intro h; exact absurd hi₀_mem h
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hneW : W m x ≠ {i} := fun h ↦ h1 (by rw [h, Finset.card_singleton])
          simp [hneW]
      rw [hδ1_decomp, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      -- For fixed `i ∈ Im`, split off coordinate `i` and apply `noise_escape_set` on each `(a, v)`.
      let J := {j : ι // j ≠ i}
      let DJ : J → Type _ := fun j ↦ D j.1
      let μJ : ∀ j : J, PMF (DJ j) := fun j ↦ μ j.1
      let eX := splitAtEquiv (D := D) i
      let eσ := splitAtEquiv (D := fun _ : ι ↦ Bool) i
      have hcardσ : (Fintype.card (ι → Bool) : ℝ) = 2 * (Fintype.card (J → Bool) : ℝ) := by
        have h1 := Fintype.card_congr eσ
        rw [Fintype.card_prod, Fintype.card_bool] at h1
        exact_mod_cast h1
      have hmix_true : ∀ (τ : J → Bool) (a a' : D i) (xJ wJ : ∀ j : J, DJ j),
          mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ)) =
            eX.symm (a, mixBool τ xJ wJ) := by
        intro τ a a' xJ wJ
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_self, ↓reduceIte]
        · simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_ne _ _ _ hj]
      have hsum_i : (∑ a' : D i, (μ i a').toReal) = 1 := sum_pmf_toReal_dp (μ i)
      -- Simplify the LHS and RHS for fixed `i`.
      have hLHS_i :
          (∑ x : ∀ l, D l, if W m x = {i} then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
          ∑ a : D i, (μ i a).toReal *
            ∑ xJ : ∀ j : J, DJ j,
              if W m (eX.symm (a, xJ)) = {i} then
                (Cslib.Probability.PMF.pi μJ xJ).toReal
              else 0 := by
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xJ _ ↦ ?_
        rw [pi_splitAt_toReal μ i a xJ]
        split_ifs <;> ring
      have hRHS_i :
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              (if σ i = true ∧ W m x = {i} ∧
                  ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) =
          (1 / 2 : ℝ) * ∑ a : D i, (μ i a).toReal *
            ((1 / (Fintype.card (J → Bool) : ℝ)) *
              ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                if W m (eX.symm (a, xJ)) = {i} ∧
                    ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                       φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                  (Cslib.Probability.PMF.pi μJ xJ).toReal *
                    (Cslib.Probability.PMF.pi μJ wJ).toReal
                else 0) := by
        rw [← Equiv.sum_comp eσ.symm, Fintype.sum_prod_type, Fintype.sum_bool]
        have hfalse0 :
            (∑ τ : J → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              if eσ.symm (false, τ) i = true ∧ W m x = {i} ∧
                  ¬ (W m (mixBool (eσ.symm (false, τ)) x w) = {i} ∧
                     φ (mixBool (eσ.symm (false, τ)) x w) i = φ x i) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun x _ ↦
            Finset.sum_eq_zero fun w _ ↦ ?_
          simp only [eσ, splitAtEquiv_symm_self, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [hfalse0, add_zero]
        have htrue :
            (∑ τ : J → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              if eσ.symm (true, τ) i = true ∧ W m x = {i} ∧
                  ¬ (W m (mixBool (eσ.symm (true, τ)) x w) = {i} ∧
                     φ (mixBool (eσ.symm (true, τ)) x w) i = φ x i) then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) =
            ∑ a : D i, (μ i a).toReal *
              ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                if W m (eX.symm (a, xJ)) = {i} ∧
                    ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                       φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                  (Cslib.Probability.PMF.pi μJ xJ).toReal *
                    (Cslib.Probability.PMF.pi μJ wJ).toReal
                else 0 := by
          have h1 : ∀ τ : J → Bool,
              (∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
                if eσ.symm (true, τ) i = true ∧ W m x = {i} ∧
                    ¬ (W m (mixBool (eσ.symm (true, τ)) x w) = {i} ∧
                       φ (mixBool (eσ.symm (true, τ)) x w) i = φ x i) then
                  (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
                else 0) =
              ∑ a : D i, (μ i a).toReal *
                ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                  if W m (eX.symm (a, xJ)) = {i} ∧
                      ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                         φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                    (Cslib.Probability.PMF.pi μJ xJ).toReal *
                      (Cslib.Probability.PMF.pi μJ wJ).toReal
                  else 0 := by
            intro τ
            have hσi : eσ.symm (true, τ) i = true := by simp only [eσ, splitAtEquiv_symm_self]
            rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xJ _ ↦ ?_
            rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
            have hinner :
                (∑ a' : D i, ∑ wJ : ∀ j : J, DJ j,
                  if eσ.symm (true, τ) i = true ∧ W m (eX.symm (a, xJ)) = {i} ∧
                      ¬ (W m (mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ))
                          (eX.symm (a', wJ))) = {i} ∧
                         φ (mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ))) i =
                           φ (eX.symm (a, xJ)) i) then
                    (Cslib.Probability.PMF.pi μ (eX.symm (a, xJ))).toReal *
                      (Cslib.Probability.PMF.pi μ (eX.symm (a', wJ))).toReal
                  else 0) =
                (∑ a' : D i, (μ i a').toReal) *
                  ((μ i a).toReal * ∑ wJ : ∀ j : J, DJ j,
                    if W m (eX.symm (a, xJ)) = {i} ∧
                        ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                           φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                      (Cslib.Probability.PMF.pi μJ xJ).toReal *
                        (Cslib.Probability.PMF.pi μJ wJ).toReal
                    else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun wJ _ ↦ ?_
              rw [pi_splitAt_toReal μ i a xJ, pi_splitAt_toReal μ i a' wJ,
                hmix_true τ a a' xJ wJ]
              simp only [hσi, true_and]
              split_ifs <;> ring
            rw [hinner, hsum_i, one_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [htrue, hcardσ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hLHS_i, hRHS_i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      -- Partition `xJ` with `W m (a, xJ) = {i}` by the value `v = φ(a, xJ)_i ≠ g i a`.
      let vals : Finset G :=
        (univ.image fun xJ : ∀ j : J, DJ j ↦ φ (eX.symm (a, xJ)) i).erase (g i a)
      have hpart_L :
          (∑ xJ : ∀ j : J, DJ j,
            if W m (eX.symm (a, xJ)) = {i} then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0) =
          ∑ v ∈ vals, ∑ xJ : ∀ j : J, DJ j,
            if W m (eX.symm (a, xJ)) = {i} ∧ φ (eX.symm (a, xJ)) i = v then
              (Cslib.Probability.PMF.pi μJ xJ).toReal
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xJ _ ↦ ?_
        by_cases hW : W m (eX.symm (a, xJ)) = {i}
        · have hi_mem : i ∈ W m (eX.symm (a, xJ)) := by rw [hW]; exact mem_singleton_self i
          have hne_g : φ (eX.symm (a, xJ)) i ≠ g i a := by
            have := (mem_filter.mp hi_mem).2.2
            simpa only [eX, splitAtEquiv_symm_self] using this
          have hv_mem : φ (eX.symm (a, xJ)) i ∈ vals :=
            mem_erase.mpr ⟨hne_g, mem_image_of_mem _ (mem_univ xJ)⟩
          simp only [hW, ↓reduceIte]; rw [Finset.sum_eq_single (φ (eX.symm (a, xJ)) i)]
          · simp only [and_self, ↓reduceIte]
          · intro v _ hnev; simp [hnev.symm]
          · intro h; exact absurd hv_mem h
        · simp only [hW, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun v _ ↦ by simp only [false_and, ↓reduceIte]
      have hpart_R :
          ((1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if W m (eX.symm (a, xJ)) = {i} ∧
                  ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                     φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0) =
          ∑ v ∈ vals, (1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if (W m (eX.symm (a, xJ)) = {i} ∧ φ (eX.symm (a, xJ)) i = v) ∧
                  ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                     φ (eX.symm (a, mixBool τ xJ wJ)) i = v) then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xJ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun wJ _ ↦ ?_
        symm
        by_cases hW : W m (eX.symm (a, xJ)) = {i}
        · have hi_mem : i ∈ W m (eX.symm (a, xJ)) := by rw [hW]; exact mem_singleton_self i
          have hne_g : φ (eX.symm (a, xJ)) i ≠ g i a := by
            have := (mem_filter.mp hi_mem).2.2
            simpa only [eX, splitAtEquiv_symm_self] using this
          have hv_mem : φ (eX.symm (a, xJ)) i ∈ vals :=
            mem_erase.mpr ⟨hne_g, mem_image_of_mem _ (mem_univ xJ)⟩
          rw [Finset.sum_eq_single (φ (eX.symm (a, xJ)) i)]
          · simp only [hW, and_self, true_and]
          · intro v _ hnev; simp [hnev.symm]
          · intro h; exact absurd hv_mem h
        · simp only [hW, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hbound_a :
          (1 / 4 : ℝ) * (∑ xJ : ∀ j : J, DJ j,
            if W m (eX.symm (a, xJ)) = {i} then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0) ≤
          (1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if W m (eX.symm (a, xJ)) = {i} ∧
                  ¬ (W m (eX.symm (a, mixBool τ xJ wJ)) = {i} ∧
                     φ (eX.symm (a, mixBool τ xJ wJ)) i = φ (eX.symm (a, xJ)) i) then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0 := by
        rw [hpart_L, hpart_R, Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hv_ne : v ≠ g i a := (mem_erase.mp hv).1
        let Pv : (∀ j : J, DJ j) → Prop := fun xJ ↦
          W m (eX.symm (a, xJ)) = {i} ∧ φ (eX.symm (a, xJ)) i = v
        have hesc := noise_escape_set μJ Pv
        dsimp only at hesc
        let pv : ℝ := ∑ xJ : ∀ j : J, DJ j,
          if Pv xJ then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0
        have hpv_le : pv ≤ 1 / 2 := by
          have h1 : pv ≤ dpCoordWeight μ φ i a v := by
            dsimp only [pv, Pv]
            unfold dpCoordWeight
            refine Finset.sum_le_sum fun xJ _ ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.2 h2
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
          exact h1.trans (dpCoordWeight_le_half μ φ i a v hv_ne)
        have hpv_nn : 0 ≤ pv := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        have hq : (1 / 4 : ℝ) * pv ≤ pv * (1 - pv) / 2 := by nlinarith only [hpv_le, hpv_nn]
        exact hq.trans hesc
      have hnn_a : 0 ≤ (μ i a).toReal := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hbound_a hnn_a
      linarith only [hmul]
    -- Upper bound the escape event by `α + δ2 m`.
    have hhigh :
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            (if ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
                ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i) then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0) ≤ α + δ2 m := by
      have hδ2_eq : δ2 m =
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
              if 2 ≤ (W m (mixBool σ x w)).card then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0 := by
        have h1 : ∀ σ : ι → Bool,
            (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
              if 2 ≤ (W m (mixBool σ x w)).card then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) = δ2 m := by
          intro σ
          have := hmix_sum σ (fun u ↦ if 2 ≤ (W m u).card then (1 : ℝ) else 0)
          have hL :
              (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
                  (if 2 ≤ (W m (mixBool σ x w)).card then (1 : ℝ) else 0)) =
              ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
                if 2 ≤ (W m (mixBool σ x w)).card then
                  (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
                else 0 :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w _ ↦ by
              split_ifs <;> ring
          have hR :
              (∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal *
                (if 2 ≤ (W m u).card then (1 : ℝ) else 0)) = δ2 m :=
            Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
          rw [← hL, this, hR]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hδ2_eq]
      dsimp only [α, dpTestRejectProb]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ w).toReal := by positivity
      by_cases hE : ∃ i ∈ Im, σ i = true ∧ W m x = {i} ∧
          ¬ (W m (mixBool σ x w) = {i} ∧ φ (mixBool σ x w) i = φ x i)
      · simp only [hE, ↓reduceIte]
        rcases hE with ⟨i, hiIm, hσi, hWx, hnot⟩
        by_cases hneφ : φ x i ≠ φ (mixBool σ x w) i
        · have h1 : ∃ j : ι, σ j = true ∧ φ x j ≠ φ (mixBool σ x w) j := ⟨i, hσi, hneφ⟩
          simp only [h1, ↓reduceIte]
          split_ifs <;> linarith
        · push Not at hneφ
          have hi_W : i ∈ W m (mixBool σ x w) := by
            have hi_Wx : i ∈ W m x := by rw [hWx]; exact mem_singleton_self i
            have hi_cond := (mem_filter.mp hi_Wx).2
            refine mem_filter.mpr ⟨mem_univ i, hi_cond.1, ?_⟩
            simp only [mixBool_apply, hσi, ↓reduceIte, ← hneφ]
            exact hi_cond.2
          have hne_sing : W m (mixBool σ x w) ≠ {i} := fun h ↦ hnot ⟨h, hneφ.symm⟩
          have h2 : 2 ≤ (W m (mixBool σ x w)).card := by
            have hpos := Finset.card_pos.mpr ⟨i, hi_W⟩
            by_contra hlt
            have hc1 : (W m (mixBool σ x w)).card = 1 := by omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
            have hij : i = j := mem_singleton.mp (hj ▸ hi_W)
            exact hne_sing (hj.trans (by rw [hij]))
          simp only [h2, ↓reduceIte]
          split_ifs <;> linarith
      · simp only [hE, ↓reduceIte]
        split_ifs <;> linarith only [hnn]
    linarith only [hlow, hhigh]
  -- (4) Combined quadratic inequality `δ m ≤ 44 * α + 18 * (δ m)^2`.
  have hquad : ∀ m, δ m ≤ 44 * α + 18 * (δ m) ^ 2 := by
    intro m
    have h1 := hδ_split m
    have h2 := hδ1_le m
    have h3 := hδ2_le m
    linarith only [h1, h2, h3]
  -- (5) Single-coordinate error bound `Pr_x[φ x i ≠ g i (x i)] ≤ 8 * α`.
  have hsingle : ∀ i : ι,
      (∑ x : ∀ l, D l, if φ x i ≠ g i (x i) then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        8 * α := by
    intro i
    let J := {j : ι // j ≠ i}
    let DJ : J → Type _ := fun j ↦ D j.1
    let μJ : ∀ j : J, PMF (DJ j) := fun j ↦ μ j.1
    let eX := splitAtEquiv (D := D) i
    let eσ := splitAtEquiv (D := fun _ : ι ↦ Bool) i
    have hcardσ : (Fintype.card (ι → Bool) : ℝ) = 2 * (Fintype.card (J → Bool) : ℝ) := by
      have h1 := Fintype.card_congr eσ
      rw [Fintype.card_prod, Fintype.card_bool] at h1
      exact_mod_cast h1
    have hmix_true : ∀ (τ : J → Bool) (a a' : D i) (xJ wJ : ∀ j : J, DJ j),
        mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ)) =
          eX.symm (a, mixBool τ xJ wJ) := by
      intro τ a a' xJ wJ
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_self, ↓reduceIte]
      · simp only [mixBool_apply, eσ, eX, splitAtEquiv_symm_ne _ _ _ hj]
    have hsum_i : (∑ a' : D i, (μ i a').toReal) = 1 := sum_pmf_toReal_dp (μ i)
    have hlow :
        (1 / 8 : ℝ) * (∑ x : ∀ l, D l,
          if φ x i ≠ g i (x i) then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
            if σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0 := by
      have hL :
          (∑ x : ∀ l, D l, if φ x i ≠ g i (x i) then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
          ∑ a : D i, (μ i a).toReal *
            ∑ xJ : ∀ j : J, DJ j,
              if φ (eX.symm (a, xJ)) i ≠ g i a then
                (Cslib.Probability.PMF.pi μJ xJ).toReal
              else 0 := by
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xJ _ ↦ ?_
        rw [pi_splitAt_toReal μ i a xJ]
        have hx : eX.symm (a, xJ) i = a := by simp only [eX, splitAtEquiv_symm_self]
        rw [hx]; split_ifs <;> ring
      have hR :
          (1 / (Fintype.card (ι → Bool) : ℝ)) *
            ∑ σ : ι → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              (if σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) =
          (1 / 2 : ℝ) * ∑ a : D i, (μ i a).toReal *
            ((1 / (Fintype.card (J → Bool) : ℝ)) *
              ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                  (Cslib.Probability.PMF.pi μJ xJ).toReal *
                    (Cslib.Probability.PMF.pi μJ wJ).toReal
                else 0) := by
        rw [← Equiv.sum_comp eσ.symm, Fintype.sum_prod_type, Fintype.sum_bool]
        have hf0 :
            (∑ τ : J → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              if eσ.symm (false, τ) i = true ∧ φ x i ≠ φ (mixBool (eσ.symm (false, τ)) x w) i then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by
              simp only [eσ, splitAtEquiv_symm_self, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [hf0, add_zero]
        have ht :
            (∑ τ : J → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
              if eσ.symm (true, τ) i = true ∧ φ x i ≠ φ (mixBool (eσ.symm (true, τ)) x w) i then
                (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
              else 0) =
            ∑ a : D i, (μ i a).toReal *
              ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                  (Cslib.Probability.PMF.pi μJ xJ).toReal *
                    (Cslib.Probability.PMF.pi μJ wJ).toReal
                else 0 := by
          have h1 : ∀ τ : J → Bool,
              (∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
                if eσ.symm (true, τ) i = true ∧ φ x i ≠ φ (mixBool (eσ.symm (true, τ)) x w) i then
                  (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
                else 0) =
              ∑ a : D i, (μ i a).toReal *
                ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
                  if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                    (Cslib.Probability.PMF.pi μJ xJ).toReal *
                      (Cslib.Probability.PMF.pi μJ wJ).toReal
                  else 0 := by
            intro τ
            have hσi : eσ.symm (true, τ) i = true := by simp only [eσ, splitAtEquiv_symm_self]
            rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xJ _ ↦ ?_
            rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
            have hinner :
                (∑ a' : D i, ∑ wJ : ∀ j : J, DJ j,
                  if eσ.symm (true, τ) i = true ∧
                      φ (eX.symm (a, xJ)) i ≠
                        φ (mixBool (eσ.symm (true, τ)) (eX.symm (a, xJ)) (eX.symm (a', wJ))) i then
                    (Cslib.Probability.PMF.pi μ (eX.symm (a, xJ))).toReal *
                      (Cslib.Probability.PMF.pi μ (eX.symm (a', wJ))).toReal
                  else 0) =
                (∑ a' : D i, (μ i a').toReal) *
                  ((μ i a).toReal * ∑ wJ : ∀ j : J, DJ j,
                    if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                      (Cslib.Probability.PMF.pi μJ xJ).toReal *
                        (Cslib.Probability.PMF.pi μJ wJ).toReal
                    else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun wJ _ ↦ ?_
              rw [pi_splitAt_toReal μ i a xJ, pi_splitAt_toReal μ i a' wJ,
                hmix_true τ a a' xJ wJ]
              simp only [hσi, true_and]
              split_ifs <;> ring
            rw [hinner, hsum_i, one_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [ht, hcardσ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      let vals : Finset G :=
        (univ.image fun xJ : ∀ j : J, DJ j ↦ φ (eX.symm (a, xJ)) i).erase (g i a)
      have hpL :
          (∑ xJ : ∀ j : J, DJ j,
            if φ (eX.symm (a, xJ)) i ≠ g i a then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0) =
          ∑ v ∈ vals, ∑ xJ : ∀ j : J, DJ j,
            if φ (eX.symm (a, xJ)) i = v then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xJ _ ↦ ?_
        by_cases hne : φ (eX.symm (a, xJ)) i ≠ g i a
        · have hv : φ (eX.symm (a, xJ)) i ∈ vals :=
            mem_erase.mpr ⟨hne, mem_image_of_mem _ (mem_univ xJ)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
          rw [Finset.sum_eq_single (φ (eX.symm (a, xJ)) i)]
          · simp
          · intro v _ hnev; simp [hnev.symm]
          · intro h; exact absurd hv h
        · simp only [hne, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have h1 : φ (eX.symm (a, xJ)) i = g i a := not_ne_iff.mp hne
          rw [h1]; simp [(mem_erase.mp hv).1.symm]
      have hpR :
          (∑ v ∈ vals, (1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if φ (eX.symm (a, xJ)) i = v ∧ φ (eX.symm (a, mixBool τ xJ wJ)) i ≠ v then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0) ≤
          (1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun xJ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun wJ _ ↦ ?_
        by_cases hv : φ (eX.symm (a, xJ)) i ∈ vals
        · rw [Finset.sum_eq_single (φ (eX.symm (a, xJ)) i)]
          · simp only [true_and, ne_comm]
            exact le_rfl
          · intro v _ hnev; simp [hnev.symm]
          · intro h; exact absurd hv h
        · have hzero : (∑ v ∈ vals,
              if φ (eX.symm (a, xJ)) i = v ∧ φ (eX.symm (a, mixBool τ xJ wJ)) i ≠ v then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0) = 0 :=
            Finset.sum_eq_zero fun v hvm ↦ by
              have hne : φ (eX.symm (a, xJ)) i ≠ v := fun h ↦ hv (h ▸ hvm)
              simp [hne]
          rw [hzero]; split_ifs <;> positivity
      have hba :
          (1 / 4 : ℝ) * (∑ xJ : ∀ j : J, DJ j,
            if φ (eX.symm (a, xJ)) i ≠ g i a then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0) ≤
          (1 / (Fintype.card (J → Bool) : ℝ)) *
            ∑ τ : J → Bool, ∑ xJ : ∀ j : J, DJ j, ∑ wJ : ∀ j : J, DJ j,
              if φ (eX.symm (a, xJ)) i ≠ φ (eX.symm (a, mixBool τ xJ wJ)) i then
                (Cslib.Probability.PMF.pi μJ xJ).toReal *
                  (Cslib.Probability.PMF.pi μJ wJ).toReal
              else 0 := by
        rw [hpL, Finset.mul_sum]
        refine (Finset.sum_le_sum fun v hv ↦ ?_).trans hpR
        have hv_ne : v ≠ g i a := (mem_erase.mp hv).1
        have hesc := noise_escape_set μJ (fun xJ ↦ φ (eX.symm (a, xJ)) i = v)
        dsimp only at hesc
        have hle : dpCoordWeight μ φ i a v ≤ 1 / 2 := dpCoordWeight_le_half μ φ i a v hv_ne
        have hnn : 0 ≤ dpCoordWeight μ φ i a v := by
          unfold dpCoordWeight; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        have heq : (∑ xJ : ∀ j : J, DJ j,
            if φ (eX.symm (a, xJ)) i = v then (Cslib.Probability.PMF.pi μJ xJ).toReal else 0) =
            dpCoordWeight μ φ i a v := by
          unfold dpCoordWeight; rfl
        rw [heq] at hesc ⊢
        have hq : (1 / 4 : ℝ) * dpCoordWeight μ φ i a v ≤
            dpCoordWeight μ φ i a v * (1 - dpCoordWeight μ φ i a v) / 2 := by
          nlinarith only [hle, hnn]
        exact hq.trans hesc
      have hnn_a : 0 ≤ (μ i a).toReal := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hba hnn_a
      linarith only [hmul]
    have hhi :
        (1 / (Fintype.card (ι → Bool) : ℝ)) *
          ∑ σ : ι → Bool, ∑ x : ∀ l, D l, ∑ w : ∀ l, D l,
            (if σ i = true ∧ φ x i ≠ φ (mixBool σ x w) i then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0) ≤ α := by
      dsimp only [α, dpTestRejectProb]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨i, h1⟩ h2
      · positivity
      · exact le_rfl
    linarith only [hlow, hhi]
  -- (6) Prefix step `δ (m + 1) ≤ δ m + 8 * α` for `m < n`.
  have hstep : ∀ m < n, δ (m + 1) ≤ δ m + 8 * α := by
    intro m hm
    let im : ι := e.symm ⟨m, hm⟩
    have hle : δ (m + 1) ≤ δ m +
        ∑ x : ∀ l, D l,
          if φ x im ≠ g im (x im) then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
      dsimp only [δ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal := ENNReal.toReal_nonneg
      by_cases h1 : (W (m + 1) x).Nonempty
      · simp only [h1, ↓reduceIte]
        rcases h1 with ⟨j, hj⟩
        have hjc := (mem_filter.mp hj).2
        by_cases hlt : (e j).1 < m
        · have h0 : (W m x).Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, hlt, hjc.2⟩⟩
          simp only [h0, ↓reduceIte]; split_ifs <;> linarith only [hnn]
        · have heq_m : (e j).1 = m := by omega
          have hji : j = im := by
            dsimp only [im]
            apply e.injective
            rw [e.apply_symm_apply]
            exact Fin.ext heq_m
          subst hji
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjc.2)]
          split_ifs <;> linarith only [hnn]
      · simp only [h1, ↓reduceIte]; split_ifs <;> linarith only [hnn]
    linarith only [hle, hsingle im]
  -- (7) Induction on `m ≤ n`: `δ m ≤ 88 * α`.
  have hind : ∀ m ≤ n, δ m ≤ 88 * α := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : δ 0 = 0 := by
        dsimp only [δ]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hemp : ¬ (W 0 x).Nonempty := by
          rintro ⟨i, hi⟩; exact Nat.not_lt_zero _ (mem_filter.mp hi).2.1
        simp [hemp]
      rw [h0]
      have hα0 : 0 ≤ α := dpTestRejectProb_nonneg μ φ
      linarith only [hα0]
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      have hst := hstep m (Nat.lt_of_succ_le hm)
      have hsmall : δ (m + 1) ≤ 1 / 36 := by linarith only [hprev, hst, hbig]
      have hnn : 0 ≤ δ (m + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hq := hquad (m + 1)
      nlinarith only [hsmall, hnn, hq]
  have hdn : probDist μ φ (fun x i ↦ g i (x i)) = δ n := by
    rw [probDist_eq]
    dsimp only [δ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : φ x ≠ (fun i ↦ g i (x i)) ↔ (W n x).Nonempty := by
      constructor
      · intro hne
        have hex : ∃ i : ι, φ x i ≠ g i (x i) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        exact ⟨i, mem_filter.mpr ⟨mem_univ i, (e i).isLt, hi⟩⟩
      · rintro ⟨i, hi⟩ heq
        exact (mem_filter.mp hi).2.2 (congrFun heq i)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  rw [hdn]
  have hα0 : 0 ≤ α := dpTestRejectProb_nonneg μ φ
  linarith only [hind n le_rfl, hα0]

end DirectProductTesting

end Papers.lipics_icalp_2021_33
