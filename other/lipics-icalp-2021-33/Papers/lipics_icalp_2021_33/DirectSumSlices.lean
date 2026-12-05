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
public import Papers.lipics_icalp_2021_33.DirectProductTesting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Reduction Lemmas for General-Domain Direct Sum Testing

This module proves the three slice-reduction steps feeding into **Theorem 1** (`DirectSum.lean`):
1. `fixed_mask_diffOpBool_le_two_mul`: every deterministic mask `σ` satisfies
   `Pr_{u, v ~ μ}[diffOpBool f σ u v ≠ 0] ≤ 2 * directSumRejectProb μ f`.
2. `avg_boolRejectProb_slice_le_four_mul`: the Boolean hypercube slices
   `boolSlice f x y b := f (mixBool b x y)` satisfy
   `E_{x, y ~ μ}[boolRejectProb (boolSlice f x y)] ≤ 4 * directSumRejectProb μ f`.
3. `slice_slope_dpTest_le`: for any family of Boolean affine approximations
   `h x y b = c x y + ∑_{b i = true} d x y i` with average distance `ε` to `boolSlice f x y`,
   `E_{y ~ μ}[dpTestRejectProb μ (fun x ↦ d x y)] ≤ 8 * ε + 16 * directSumRejectProb μ f`.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section DirectSumSlices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {G : Type*} [AddCommGroup G]

omit [DecidableEq ι] [∀ i, Fintype (D i)] in
/-- Product-measure invariance under `(x, y) ↦ (mixBool σ x y, mixBool σ y x)`. -/
theorem pi_mixBool_swap_toReal [∀ i, Finite (D i)] (μ : ∀ i, PMF (D i)) (σ : ι → Bool)
    (x y : ∀ i, D i) :
    (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal =
      (Cslib.Probability.PMF.pi μ (mixBool σ x y)).toReal *
        (Cslib.Probability.PMF.pi μ (mixBool σ y x)).toReal := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  congr 1
  simp only [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases h : σ i <;> simp [h, mul_comm]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] in
/-- Involution `(x, y) ↦ (mixBool σ x y, mixBool σ y x)` on pairs of product-domain points. -/
def mixPairEquiv (σ : ι → Bool) :
    ((∀ i, D i) × (∀ i, D i)) ≃ ((∀ i, D i) × (∀ i, D i)) where
  toFun p := (mixBool σ p.1 p.2, mixBool σ p.2 p.1)
  invFun p := (mixBool σ p.1 p.2, mixBool σ p.2 p.1)
  left_inv p := Prod.ext
    (funext fun i ↦ by cases h : σ i <;> simp [h])
    (funext fun i ↦ by cases h : σ i <;> simp [h])
  right_inv p := Prod.ext
    (funext fun i ↦ by cases h : σ i <;> simp [h])
    (funext fun i ↦ by cases h : σ i <;> simp [h])

/-- Marginal of `mixBool σ x y` under `(x, y) ~ μ × μ` is `μ`. -/
theorem sum_mixBool_marginal (μ : ∀ i, PMF (D i)) (σ : ι → Bool)
    (F : (∀ i, D i) → ℝ) :
    (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        F (mixBool σ x y)) =
    ∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal * F u := by
  rw [← Fintype.sum_prod_type']
  have h1 :
      (∑ p : (∀ i, D i) × (∀ i, D i),
        (Cslib.Probability.PMF.pi μ p.1).toReal * (Cslib.Probability.PMF.pi μ p.2).toReal *
          F (mixBool σ p.1 p.2)) =
      ∑ p : (∀ i, D i) × (∀ i, D i),
        (Cslib.Probability.PMF.pi μ (mixPairEquiv σ p).1).toReal *
          (Cslib.Probability.PMF.pi μ (mixPairEquiv σ p).2).toReal *
          F (mixPairEquiv σ p).1 := by
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
    rw [pi_mixBool_swap_toReal μ σ x y]; rfl
  rw [h1]
  rw [Fintype.sum_equiv (mixPairEquiv σ) _ (fun p : (∀ i, D i) × (∀ i, D i) ↦
    (Cslib.Probability.PMF.pi μ p.1).toReal *
      (Cslib.Probability.PMF.pi μ p.2).toReal * F p.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfac : (∑ v : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal * F u) =
      (Cslib.Probability.PMF.pi μ u).toReal * F u *
        ∑ v : ∀ i, D i, (Cslib.Probability.PMF.pi μ v).toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, sum_pi_toReal_dp μ, mul_one]

/-- **Step 1**: For every deterministic mask `σ : ι → Bool`,
`Pr_{u, v ~ μ}[diffOpBool f σ u v ≠ 0] ≤ 2 * directSumRejectProb μ f`. -/
theorem fixed_mask_diffOpBool_le_two_mul [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (σ : ι → Bool) :
    (∑ u : ∀ i, D i, ∑ v : ∀ i, D i,
      if diffOpBool f σ u v ≠ 0 then
        (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal
      else 0) ≤
    2 * directSumRejectProb μ f := by
  have hid : ∀ (τ : ι → Bool) (x y : ∀ i, D i),
      diffOpBool f σ (mixBool τ x y) (mixBool τ y x) =
        diffOpBool f (fun i ↦ (τ i == σ i)) x y - diffOpBool f τ x y := by
    intro τ x y
    have h1 : mixBool σ (mixBool τ x y) (mixBool τ y x) =
        mixBool (fun i ↦ (τ i == σ i)) x y := by
      funext i; cases hτ : τ i <;> cases hσ : σ i <;> simp [hτ, hσ]
    have h2 : mixBool σ (mixBool τ y x) (mixBool τ x y) =
        mixBool (fun i ↦ (τ i == σ i)) y x := by
      funext i; cases hτ : τ i <;> cases hσ : σ i <;> simp [hτ, hσ]
    simp only [diffOpBool_eq, h1, h2]
    abel
  have hper_τ : ∀ τ : ι → Bool,
      (∑ u : ∀ i, D i, ∑ v : ∀ i, D i,
        if diffOpBool f σ u v ≠ 0 then
          (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal
        else 0) ≤
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if diffOpBool f (fun i ↦ (τ i == σ i)) x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) +
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if diffOpBool f τ x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) := by
    intro τ
    have hrew :
        (∑ u : ∀ i, D i, ∑ v : ∀ i, D i,
          if diffOpBool f σ u v ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal
          else 0) =
        ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if diffOpBool f σ (mixBool τ x y) (mixBool τ y x) ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_equiv (mixPairEquiv τ) _ _ fun ⟨x, y⟩ ↦ ?_
      dsimp only [mixPairEquiv, Equiv.coe_fn_mk]
      rw [pi_mixBool_swap_toReal μ τ x y]; rfl
    rw [hrew, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
        (Cslib.Probability.PMF.pi μ y).toReal := by positivity
    rw [hid τ x y]
    by_cases h1 : diffOpBool f (fun i ↦ (τ i == σ i)) x y ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      split_ifs <;> linarith only [hnn]
    · by_cases h2 : diffOpBool f τ x y ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        split_ifs <;> linarith only [hnn]
      · have hz : diffOpBool f (fun i ↦ (τ i == σ i)) x y - diffOpBool f τ x y = 0 := by
          rw [not_ne_iff.mp h1, not_ne_iff.mp h2, sub_self]
        simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs <;> linarith only [hnn]
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (univ : Finset (ι → Bool))) ↦ hper_τ τ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  let eqv : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun τ i ↦ (τ i == σ i)
      invFun := fun τ i ↦ (τ i == σ i)
      left_inv := fun τ ↦ funext fun i ↦ by cases hτ : τ i <;> cases hσ : σ i <;> simp [hτ, hσ]
      right_inv := fun τ ↦ funext fun i ↦ by cases hτ : τ i <;> cases hσ : σ i <;> simp [hτ, hσ] }
  have hshift :
      (∑ τ : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if diffOpBool f (fun i ↦ (τ i == σ i)) x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) =
      ∑ τ : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if diffOpBool f τ x y ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0 :=
    Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
  rw [hshift] at hsum
  have hpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
  rw [directSumRejectProb_eq]
  have hmul := mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (ι → Bool) : ℝ))
  have hL : (1 / (Fintype.card (ι → Bool) : ℝ)) *
      ((Fintype.card (ι → Bool) : ℝ) * ∑ u : ∀ i, D i, ∑ v : ∀ i, D i,
        if diffOpBool f σ u v ≠ 0 then
          (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal
        else 0) =
      ∑ u : ∀ i, D i, ∑ v : ∀ i, D i,
        if diffOpBool f σ u v ≠ 0 then
          (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ v).toReal
        else 0 := by
    field_simp
  linarith only [hmul, hL]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [AddCommGroup G] in
/-- Boolean hypercube slice `b ↦ f (mixBool b x y)` of `f` determined by `(x, y)`. -/
def boolSlice (f : (∀ i, D i) → G) (x y : ∀ i, D i) : (ι → Bool) → G :=
  fun b ↦ f (mixBool b x y)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [AddCommGroup G] in
theorem boolSlice_apply (f : (∀ i, D i) → G) (x y : ∀ i, D i) (b : ι → Bool) :
    boolSlice f x y b = f (mixBool b x y) := by
  unfold boolSlice
  rfl

/-- **Step 2**: The average direct-sum rejection probability over random Boolean slices
`b ↦ f (mixBool b x y)` is at most `4 * directSumRejectProb μ f`. -/
theorem avg_boolRejectProb_slice_le_four_mul (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) :
    (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        boolRejectProb (boolSlice f x y)) ≤
    4 * directSumRejectProb μ f := by
  classical
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : N ≠ 0 := ne_of_gt hNpos
  let maskEquiv (a b : ι → Bool) :
      ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
    { toFun := fun p ↦
        (fun i ↦ if a i ≠ b i then !(p.1 i) else p.2 i,
         fun i ↦ if a i ≠ b i then p.2 i else p.1 i)
      invFun := fun q ↦
        (fun i ↦ if a i ≠ b i then !(q.1 i) else q.2 i,
         fun i ↦ if a i ≠ b i then q.2 i else q.1 i)
      left_inv := fun ⟨π, w⟩ ↦ Prod.ext
        (funext fun i ↦ by by_cases h : a i ≠ b i <;> simp [h])
        (funext fun i ↦ by by_cases h : a i ≠ b i <;> simp [h])
      right_inv := fun ⟨r, w'⟩ ↦ Prod.ext
        (funext fun i ↦ by by_cases h : a i ≠ b i <;> simp [h])
        (funext fun i ↦ by by_cases h : a i ≠ b i <;> simp [h]) }
  have hterm_eq :
      ∀ (c : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool)),
        (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
            ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              (if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
                  (mixBool (c π a b) x y) z ≠ 0 then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ y).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) =
        directSumRejectProb μ f := by
    intro c
    have hxy : ∀ (a b π w : ι → Bool),
        (∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
              (mixBool (c π a b) x y) z ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
        ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i) u z ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
          else 0 := by
      intro a b π w
      let R : ι → Bool := fun i ↦ if a i ≠ b i then !(π i) else w i
      let F : (∀ i, D i) → ℝ := fun u ↦
        ∑ z : ∀ i, D i,
          if diffOpBool f R u z ≠ 0 then (Cslib.Probability.PMF.pi μ z).toReal else 0
      have hL :
          (∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f R (mixBool (c π a b) x y) z ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) =
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
              F (mixBool (c π a b) x y) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> ring
      have hR :
          (∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal * F u) =
          ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f R u z ≠ 0 then
              (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
            else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> ring
      rw [hL, sum_mixBool_marginal μ (c π a b) F, hR]
    simp_rw [hxy]
    have hπw : ∀ (a b : ι → Bool),
        (∑ π : ι → Bool, ∑ w : ι → Bool, ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i) u z ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
        N * ∑ R : ι → Bool, ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f R u z ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
          else 0 := by
      intro a b
      rw [← Fintype.sum_prod_type']
      have heq :
          (∑ p : (ι → Bool) × (ι → Bool), ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f (fun i ↦ if a i ≠ b i then !(p.1 i) else p.2 i) u z ≠ 0 then
              (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
            else 0) =
          ∑ q : (ι → Bool) × (ι → Bool), ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f q.1 u z ≠ 0 then
              (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
            else 0 :=
        Fintype.sum_equiv (maskEquiv a b) _ _ fun _ ↦ rfl
      rw [heq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      trans (∑ _ : ι → Bool, ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f R u z ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
          else 0)
      · exact Finset.sum_congr rfl fun _ _ ↦ rfl
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hπw]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [directSumRejectProb_eq]
    dsimp only [N]
    field_simp
  have h4id : ∀ (a b π w : ι → Bool) (x y z : ∀ i, D i),
      let R : ι → Bool := fun i ↦ if a i ≠ b i then !(π i) else w i
      let P1 := mixBool a x y
      let P2 := mixBool b x y
      let P3 := mixBool (mixBool π a b) x y
      let P4 := mixBool (mixBool π b a) x y
      diffOpBool (boolSlice f x y) π a b =
        diffOpBool f R P1 z + diffOpBool f R P2 z -
        diffOpBool f R P3 z - diffOpBool f R P4 z := by
    intro a b π w x y z R P1 P2 P3 P4
    have h14 : mixBool R P1 z = mixBool R P4 z := by
      funext i; dsimp only [R, P1, P4]
      cases ha : a i <;> cases hb : b i <;> cases hπ : π i <;> cases hw : w i <;>
        simp [ha, hb, hπ, hw]
    have h23 : mixBool R P2 z = mixBool R P3 z := by
      funext i; dsimp only [R, P2, P3]
      cases ha : a i <;> cases hb : b i <;> cases hπ : π i <;> cases hw : w i <;>
        simp [ha, hb, hπ, hw]
    have hz13 : mixBool R z P1 = mixBool R z P3 := by
      funext i; dsimp only [R, P1, P3]
      cases ha : a i <;> cases hb : b i <;> cases hπ : π i <;> cases hw : w i <;>
        simp [ha, hb, hπ, hw]
    have hz24 : mixBool R z P2 = mixBool R z P4 := by
      funext i; dsimp only [R, P2, P4]
      cases ha : a i <;> cases hb : b i <;> cases hπ : π i <;> cases hw : w i <;>
        simp [ha, hb, hπ, hw]
    simp only [diffOpBool_eq, boolSlice, h14, h23, hz13, hz24]
    dsimp only [P1, P2, P3, P4]
    abel
  have hLHS :
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
          boolRejectProb (boolSlice f x y)) =
      (1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool (boolSlice f x y) π a b ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0 := by
    have hslice : ∀ x y : ∀ i, D i,
        boolRejectProb (boolSlice f x y) =
          (1 / N ^ 3) * ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
            if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0 := by
      intro x y
      rw [boolRejectProb_eq]
      have hcard :
          ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
            diffOpBool (boolSlice f x y) t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) =
          ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
            if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      rw [hcard, div_eq_mul_inv, mul_comm, one_div]
    simp_rw [hslice]
    have hinner : ∀ (a b π : ι → Bool) (x y : ∀ i, D i),
        (∑ w : ι → Bool, ∑ z : ∀ i, D i,
          if diffOpBool (boolSlice f x y) π a b ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
        N * ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
          if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0) := by
      intro a b π x y
      by_cases h : diffOpBool (boolSlice f x y) π a b ≠ 0
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hz : (∑ z : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal) =
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
          rw [← Finset.mul_sum, sum_pi_toReal_dp μ, mul_one]
        simp_rw [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]
      · simp [h]
    have hrhs :
        (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
            ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              (if diffOpBool (boolSlice f x y) π a b ≠ 0 then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ y).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) =
        ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            ((1 / N ^ 3) * ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
              if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0) := by
      have hswap : ∀ (a b π : ι → Bool),
          (∑ w : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool (boolSlice f x y) π a b ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) =
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
            N * ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
              if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0) := by
        intro a b π
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ hinner a b π x y
      simp_rw [hswap]
      symm
      calc (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                ((1 / N ^ 3) * ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
                  if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0))
          = (1 / N ^ 4) * ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
              ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
                N * ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                  if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            field_simp
        _ = (1 / N ^ 4) * ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
              ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                N * ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
                  if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0) := by
            congr 1
            let F5 : ((∀ i, D i) × (∀ i, D i)) →
                ((ι → Bool) × (ι → Bool) × (ι → Bool)) → ℝ := fun p q ↦
              N * ((Cslib.Probability.PMF.pi μ p.1).toReal *
                (Cslib.Probability.PMF.pi μ p.2).toReal *
                if diffOpBool (boolSlice f p.1 p.2) q.2.2 q.1 q.2.1 ≠ 0 then (1 : ℝ) else 0)
            have hL5 :
                (∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool,
                  N * ((Cslib.Probability.PMF.pi μ x).toReal *
                    (Cslib.Probability.PMF.pi μ y).toReal *
                    if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0)) =
                ∑ p, ∑ q, F5 p q := by simp only [Fintype.sum_prod_type, F5]
            have hR5 :
                (∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
                  N * ((Cslib.Probability.PMF.pi μ x).toReal *
                    (Cslib.Probability.PMF.pi μ y).toReal *
                    if diffOpBool (boolSlice f x y) π a b ≠ 0 then (1 : ℝ) else 0)) =
                ∑ q, ∑ p, F5 p q := by simp only [Fintype.sum_prod_type, F5]
            rw [hL5, hR5, Finset.sum_comm]
    exact hrhs.symm
  let c1 : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) := fun _ a _ ↦ a
  let c2 : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) := fun _ _ b ↦ b
  let c3 : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) := fun π a b ↦ mixBool π a b
  let c4 : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) := fun π a b ↦ mixBool π b a
  have hbound :
      (1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            (if diffOpBool (boolSlice f x y) π a b ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) ≤
      ((1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
                (mixBool (c1 π a b) x y) z ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) +
      ((1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
                (mixBool (c2 π a b) x y) z ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) +
      ((1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
                (mixBool (c3 π a b) x y) z ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) +
      ((1 / N ^ 4) *
        ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ π : ι → Bool, ∑ w : ι → Bool,
          ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
                (mixBool (c4 π a b) x y) z ≠ 0 then
              (Cslib.Probability.PMF.pi μ x).toReal *
                (Cslib.Probability.PMF.pi μ y).toReal *
                (Cslib.Probability.PMF.pi μ z).toReal
            else 0) := by
    simp only [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun w _ ↦
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            Finset.sum_le_sum fun z _ ↦ ?_)
      (by positivity)
    have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
        (Cslib.Probability.PMF.pi μ y).toReal *
        (Cslib.Probability.PMF.pi μ z).toReal := by positivity
    have hid := h4id a b π w x y z
    dsimp only [c1, c2, c3, c4] at hid ⊢
    by_cases h0 : diffOpBool (boolSlice f x y) π a b ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      by_contra hlt
      push Not at hlt
      have hfail : ∀ (P : Prop) [Decidable P],
          (if P then (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal else 0) <
            (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal → ¬ P := fun P _ hltP hP ↦ by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hltP; exact lt_irrefl _ hltP
      set p := (Cslib.Probability.PMF.pi μ x).toReal *
        (Cslib.Probability.PMF.pi μ y).toReal *
        (Cslib.Probability.PMF.pi μ z).toReal
      have h1 : 0 ≤ if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool a x y) z ≠ 0 then p else 0 := by split_ifs <;> linarith only [hnn]
      have h2 : 0 ≤ if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool b x y) z ≠ 0 then p else 0 := by split_ifs <;> linarith only [hnn]
      have h3 : 0 ≤ if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool (mixBool π a b) x y) z ≠ 0 then p else 0 := by split_ifs <;> linarith only [hnn]
      have h4 : 0 ≤ if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool (mixBool π b a) x y) z ≠ 0 then p else 0 := by split_ifs <;> linarith only [hnn]
      have hlt1 : (if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool a x y) z ≠ 0 then p else 0) < p := by linarith only [hlt, h2, h3, h4]
      have hlt2 : (if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool b x y) z ≠ 0 then p else 0) < p := by linarith only [hlt, h1, h3, h4]
      have hlt3 : (if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool (mixBool π a b) x y) z ≠ 0 then p else 0) < p := by
        linarith only [hlt, h1, h2, h4]
      have hlt4 : (if diffOpBool f (fun i ↦ if a i ≠ b i then !(π i) else w i)
          (mixBool (mixBool π b a) x y) z ≠ 0 then p else 0) < p := by
        linarith only [hlt, h1, h2, h3]
      have hz1 := not_ne_iff.mp (hfail _ hlt1)
      have hz2 := not_ne_iff.mp (hfail _ hlt2)
      have hz3 := not_ne_iff.mp (hfail _ hlt3)
      have hz4 := not_ne_iff.mp (hfail _ hlt4)
      rw [hz1, hz2, hz3, hz4] at hid
      simp only [add_zero, sub_zero] at hid
      exact h0 hid
    · simp only [h0, ↓reduceIte]
      split_ifs <;> linarith only [hnn]
  rw [hLHS]
  have ht1 := hterm_eq c1
  have ht2 := hterm_eq c2
  have ht3 := hterm_eq c3
  have ht4 := hterm_eq c4
  rw [ht1, ht2, ht3, ht4] at hbound
  linarith only [hbound]

omit [∀ i, Fintype (D i)] in
/-- Toggle-involution lower bound: whenever `σ i = true` and `d x y i ≠ d (mixBool σ x w) y i`,
at least half of `(a, a', b, c')` witness a nonzero 4-point affine difference. -/
private theorem slice_slope_half_witness [DecidableEq G]
    (c : (∀ i, D i) → (∀ i, D i) → G) (d : (∀ i, D i) → (∀ i, D i) → ι → G)
    (σ : ι → Bool) (x w y : ∀ i, D i)
    (hex : ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i) :
    let h : (∀ i, D i) → (∀ i, D i) → (ι → Bool) → G :=
      fun x y b ↦ c x y + ∑ i : ι, if b i = true then d x y i else 0
    (Fintype.card (ι → Bool) : ℝ) ^ 4 / 2 ≤
      ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
        if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
            h (mixBool σ x w) y (mixBool σ a' c') -
            h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0 := by
  intro h
  rcases hex with ⟨i₀, hσ0, hne0⟩
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  let u := mixBool σ x w
  have hh_diff : ∀ (a a' b c' : ι → Bool),
      h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
        h u y (mixBool σ a' c') - h u y (mixBool σ a c') =
      ∑ i : ι, if σ i = true then
        ((if a i = true then d x y i - d u y i else 0) -
         (if a' i = true then d x y i - d u y i else 0))
      else 0 := by
    intro a a' b c'
    dsimp only [h]
    have h1 : (c x y + ∑ i : ι, if (mixBool σ a b) i = true then d x y i else 0) -
        (c x y + ∑ i : ι, if (mixBool σ a' b) i = true then d x y i else 0) +
        (c u y + ∑ i : ι, if (mixBool σ a' c') i = true then d u y i else 0) -
        (c u y + ∑ i : ι, if (mixBool σ a c') i = true then d u y i else 0) =
        ∑ i : ι, ((if (mixBool σ a b) i = true then d x y i else 0) -
          (if (mixBool σ a' b) i = true then d x y i else 0) +
          (if (mixBool σ a' c') i = true then d u y i else 0) -
          (if (mixBool σ a c') i = true then d u y i else 0)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hσ : σ i <;> cases ha : a i <;> cases ha' : a' i <;> cases hb : b i <;>
      cases hc' : c' i <;> simp [hσ, ha, ha', hb, hc'] <;> abel
  let tog : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun a ↦ Function.update a i₀ (!(a i₀))
      invFun := fun a ↦ Function.update a i₀ (!(a i₀))
      left_inv := fun a ↦ funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
      right_inv := fun a ↦ funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi] }
  have hpair : ∀ (a a' b c' : ι → Bool),
      (1 : ℝ) ≤
        (if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0) +
        (if h x y (mixBool σ (tog a) b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ (tog a) c') ≠ 0 then (1 : ℝ) else 0) := by
    intro a a' b c'
    by_cases h1 : h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
        h u y (mixBool σ a' c') - h u y (mixBool σ a c') ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; split_ifs <;> linarith
    · have h2 : h x y (mixBool σ (tog a) b) - h x y (mixBool σ a' b) +
          h u y (mixBool σ a' c') - h u y (mixBool σ (tog a) c') ≠ 0 := by
        intro heq2
        have hdiff : (h x y (mixBool σ (tog a) b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ (tog a) c')) -
            (h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ a c')) = 0 := by
          rw [heq2, not_ne_iff.mp h1, sub_self]
        rw [hh_diff (tog a) a' b c', hh_diff a a' b c', ← Finset.sum_sub_distrib] at hdiff
        have hsing :
            (∑ i : ι,
              ((if σ i = true then
                  (if tog a i = true then d x y i - d u y i else 0) -
                  (if a' i = true then d x y i - d u y i else 0)
                else 0) -
               (if σ i = true then
                  (if a i = true then d x y i - d u y i else 0) -
                  (if a' i = true then d x y i - d u y i else 0)
                else 0))) =
            (if !(a i₀) = true then d x y i₀ - d u y i₀ else 0) -
            (if a i₀ = true then d x y i₀ - d u y i₀ else 0) := by
          rw [Finset.sum_eq_single i₀]
          · simp only [hσ0, ↓reduceIte]
            change ((if Function.update a i₀ (!(a i₀)) i₀ = true then d x y i₀ - d u y i₀ else 0) -
                (if a' i₀ = true then d x y i₀ - d u y i₀ else 0)) -
              ((if a i₀ = true then d x y i₀ - d u y i₀ else 0) -
                (if a' i₀ = true then d x y i₀ - d u y i₀ else 0)) =
              (if !(a i₀) = true then d x y i₀ - d u y i₀ else 0) -
                (if a i₀ = true then d x y i₀ - d u y i₀ else 0)
            rw [Function.update_self]
            cases a i₀
            · simp
            · simp; abel
          · intro i _ hnei
            change ((if σ i = true then
                  (if Function.update a i₀ (!(a i₀)) i = true then d x y i - d u y i else 0) -
                  (if a' i = true then d x y i - d u y i else 0)
                else 0) -
               (if σ i = true then
                  (if a i = true then d x y i - d u y i else 0) -
                  (if a' i = true then d x y i - d u y i else 0)
                else 0)) = 0
            rw [Function.update_of_ne hnei, sub_self]
          · intro hmem; exact absurd (mem_univ i₀) hmem
        rw [hsing] at hdiff
        cases ha0 : a i₀
        · have hz : d x y i₀ - d u y i₀ = 0 := by simpa [ha0] using hdiff
          exact hne0 (sub_eq_zero.mp hz)
        · have hz : -(d x y i₀ - d u y i₀) = 0 := by simpa [ha0] using hdiff
          exact hne0 (sub_eq_zero.mp (neg_eq_zero.mp hz))
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      simp only [h1, ↓reduceIte]
      linarith
  have hsum_pair :
      N ^ 4 ≤
      (∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
        if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0) +
      (∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
        if h x y (mixBool σ (tog a) b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ (tog a) c') ≠ 0 then (1 : ℝ) else 0) := by
    have hconst : (∑ _ : ι → Bool, ∑ _ : ι → Bool, ∑ _ : ι → Bool, ∑ _ : ι → Bool, (1 : ℝ)) =
        N ^ 4 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]; ring
    rw [← hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a' _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c' _ ↦ hpair a a' b c'
  have htog_eq :
      (∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
        if h x y (mixBool σ (tog a) b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ (tog a) c') ≠ 0 then (1 : ℝ) else 0) =
      ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
        if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
            h u y (mixBool σ a' c') - h u y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv tog _ _ fun _ ↦ rfl
  rw [htog_eq] at hsum_pair
  dsimp only [N] at hsum_pair
  linarith only [hsum_pair]

omit [AddCommGroup G] in
/-- Slice-error marginal on `(x, y)` with mixed mask `mixBool σ a b`. -/
private theorem slice_slope_err_xy [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (h : (∀ i, D i) → (∀ i, D i) → (ι → Bool) → G) (σ : ι → Bool) :
    (1 / (Fintype.card (ι → Bool) : ℝ) ^ 4) *
      ∑ a : ι → Bool, ∑ _a' : ι → Bool, ∑ b : ι → Bool, ∑ _c' : ι → Bool,
        ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          (if boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b) then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
    ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        boolDist (boolSlice f x y) (h x y) := by
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNne : N ≠ 0 := by positivity
  have h1 : ∀ (a b : ι → Bool),
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b) then
          (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0) =
      ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b) then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0 := by
    intro a b
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hm : boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b)
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      have hfac : (∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal) =
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            ((∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) *
             (∑ z : ∀ i, D i, (Cslib.Probability.PMF.pi μ z).toReal)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, sum_pi_toReal_dp μ, mul_one, mul_one]
    · simp [hm]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hab :
      (∑ a : ι → Bool, ∑ b : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b) then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) =
      N * ∑ m : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if boolSlice f x y m ≠ h x y m then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0 := by
    rw [← Fintype.sum_prod_type']
    let eB := mixPairEquiv (D := fun _ : ι ↦ Bool) σ
    have heq :
        (∑ p : (ι → Bool) × (ι → Bool), ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if boolSlice f x y (mixBool σ p.1 p.2) ≠ h x y (mixBool σ p.1 p.2) then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0) =
        ∑ q : (ι → Bool) × (ι → Bool), ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if boolSlice f x y q.1 ≠ h x y q.1 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 :=
      Fintype.sum_equiv eB _ _ fun _ ↦ rfl
    rw [heq, Fintype.sum_prod_type]
    have hconst : ∀ q1 : ι → Bool,
        (∑ _q2 : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if boolSlice f x y q1 ≠ h x y q1 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0) =
        N * ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if boolSlice f x y q1 ≠ h x y q1 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := fun _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
  have hε_eq :
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
          boolDist (boolSlice f x y) (h x y)) =
      (1 / N) * ∑ m : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if boolSlice f x y m ≠ h x y m then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0 := by
    have hbd : ∀ x y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
          boolDist (boolSlice f x y) (h x y) =
        (1 / N) * ∑ m : ι → Bool,
          if boolSlice f x y m ≠ h x y m then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
      intro x y
      rw [boolDist_eq, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_eq_mul_inv]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [N]
      split_ifs <;> ring
    simp_rw [hbd, ← Finset.mul_sum]
    congr 1
    let F3 : ((∀ i, D i) × (∀ i, D i)) → (ι → Bool) → ℝ := fun p m ↦
      if boolSlice f p.1 p.2 m ≠ h p.1 p.2 m then
        (Cslib.Probability.PMF.pi μ p.1).toReal * (Cslib.Probability.PMF.pi μ p.2).toReal
      else 0
    have hL3 : (∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ m : ι → Bool,
        if boolSlice f x y m ≠ h x y m then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) = ∑ p, ∑ m, F3 p m := by simp only [Fintype.sum_prod_type, F3]
    have hR3 : (∑ m : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if boolSlice f x y m ≠ h x y m then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) = ∑ m, ∑ p, F3 p m := by simp only [Fintype.sum_prod_type, F3]
    rw [hL3, hR3, Finset.sum_comm]
  rw [hab, hε_eq]
  dsimp only [N]
  field_simp

omit [AddCommGroup G] in
/-- Slice-error marginal on `(mixBool σ x w, y)` with mixed mask `mixBool σ a c'`. -/
private theorem slice_slope_err_uy [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (h : (∀ i, D i) → (∀ i, D i) → (ι → Bool) → G) (σ : ι → Bool) :
    (1 / (Fintype.card (ι → Bool) : ℝ) ^ 4) *
      ∑ a : ι → Bool, ∑ _a' : ι → Bool, ∑ _b : ι → Bool, ∑ c' : ι → Bool,
        ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          (if boolSlice f (mixBool σ x w) y (mixBool σ a c') ≠
              h (mixBool σ x w) y (mixBool σ a c') then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
    ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        boolDist (boolSlice f x y) (h x y) := by
  have hre : ∀ (a c' : ι → Bool),
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if boolSlice f (mixBool σ x w) y (mixBool σ a c') ≠
            h (mixBool σ x w) y (mixBool σ a c') then
          (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0) =
      ∑ u : ∀ i, D i, ∑ v : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if boolSlice f u y (mixBool σ a c') ≠ h u y (mixBool σ a c') then
          (Cslib.Probability.PMF.pi μ u).toReal *
            (Cslib.Probability.PMF.pi μ v).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0 := by
    intro a c'
    rw [← Fintype.sum_prod_type']
    symm; rw [← Fintype.sum_prod_type']; symm
    refine Fintype.sum_equiv (mixPairEquiv σ) _ _ fun ⟨x, w⟩ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have hp := pi_mixBool_swap_toReal μ σ x w
    have hm1 : (mixPairEquiv σ (x, w)).1 = mixBool σ x w := rfl
    have hm2 : (mixPairEquiv σ (x, w)).2 = mixBool σ w x := rfl
    rw [← hm1]
    split_ifs
    · rw [hp, ← hm1, ← hm2]
    · rfl
  simp_rw [hre]
  have hsw :
      (∑ a : ι → Bool, ∑ _a' : ι → Bool, ∑ _b : ι → Bool, ∑ c' : ι → Bool,
        ∑ u : ∀ i, D i, ∑ v : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          if boolSlice f u y (mixBool σ a c') ≠ h u y (mixBool σ a c') then
            (Cslib.Probability.PMF.pi μ u).toReal *
              (Cslib.Probability.PMF.pi μ v).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
      ∑ a : ι → Bool, ∑ _a' : ι → Bool, ∑ b : ι → Bool, ∑ _c' : ι → Bool,
        ∑ u : ∀ i, D i, ∑ v : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          if boolSlice f u y (mixBool σ a b) ≠ h u y (mixBool σ a b) then
            (Cslib.Probability.PMF.pi μ u).toReal *
              (Cslib.Probability.PMF.pi μ v).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsw]
  exact slice_slope_err_xy μ f h σ

/-- Fixed-mask `diffOpBool` bound on `mixBool m x y` and independent `z`. -/
private theorem slice_slope_diff_xy [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (σ m : ι → Bool) :
    (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
      if diffOpBool f σ (mixBool m x y) z ≠ 0 then
        (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ w).toReal *
          (Cslib.Probability.PMF.pi μ y).toReal *
          (Cslib.Probability.PMF.pi μ z).toReal
      else 0) ≤ 2 * directSumRejectProb μ f := by
  have h1 :
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if diffOpBool f σ (mixBool m x y) z ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0) =
      ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
        if diffOpBool f σ u z ≠ 0 then
          (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
        else 0 := by
    let F : (∀ i, D i) → ℝ := fun u ↦
      ∑ z : ∀ i, D i, if diffOpBool f σ u z ≠ 0 then (Cslib.Probability.PMF.pi μ z).toReal else 0
    have hL :
        (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f σ (mixBool m x y) z ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
        ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            F (mixBool m x y) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [F]
      have hfac : (∑ w : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f σ (mixBool m x y) z ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal *
              (Cslib.Probability.PMF.pi μ w).toReal *
              (Cslib.Probability.PMF.pi μ y).toReal *
              (Cslib.Probability.PMF.pi μ z).toReal
          else 0) =
          (∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) *
            ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
              ∑ z : ∀ i, D i, if diffOpBool f σ (mixBool m x y) z ≠ 0 then
                (Cslib.Probability.PMF.pi μ z).toReal else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> ring
      rw [hfac, sum_pi_toReal_dp μ, one_mul]
    have hR : (∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal * F u) =
        ∑ u : ∀ i, D i, ∑ z : ∀ i, D i,
          if diffOpBool f σ u z ≠ 0 then
            (Cslib.Probability.PMF.pi μ u).toReal * (Cslib.Probability.PMF.pi μ z).toReal
          else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [F]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_; split_ifs <;> ring
    rw [hL, sum_mixBool_marginal μ m F, hR]
  rw [h1]
  exact fixed_mask_diffOpBool_le_two_mul μ f σ

/-- Fixed-mask `diffOpBool` bound on `mixBool m (mixBool σ x w) y` and independent `z`. -/
private theorem slice_slope_diff_uy [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (σ m : ι → Bool) :
    (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
      if diffOpBool f σ (mixBool m (mixBool σ x w) y) z ≠ 0 then
        (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ w).toReal *
          (Cslib.Probability.PMF.pi μ y).toReal *
          (Cslib.Probability.PMF.pi μ z).toReal
      else 0) ≤ 2 * directSumRejectProb μ f := by
  have hre :
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if diffOpBool f σ (mixBool m (mixBool σ x w) y) z ≠ 0 then
          (Cslib.Probability.PMF.pi μ x).toReal *
            (Cslib.Probability.PMF.pi μ w).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0) =
      ∑ u : ∀ i, D i, ∑ v : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
        if diffOpBool f σ (mixBool m u y) z ≠ 0 then
          (Cslib.Probability.PMF.pi μ u).toReal *
            (Cslib.Probability.PMF.pi μ v).toReal *
            (Cslib.Probability.PMF.pi μ y).toReal *
            (Cslib.Probability.PMF.pi μ z).toReal
        else 0 := by
    rw [← Fintype.sum_prod_type']
    symm; rw [← Fintype.sum_prod_type']; symm
    refine Fintype.sum_equiv (mixPairEquiv σ) _ _ fun ⟨x, w⟩ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have hp := pi_mixBool_swap_toReal μ σ x w
    have hm1 : (mixPairEquiv σ (x, w)).1 = mixBool σ x w := rfl
    have hm2 : (mixPairEquiv σ (x, w)).2 = mixBool σ w x := rfl
    rw [← hm1]
    split_ifs
    · rw [hp, ← hm1, ← hm2]
    · rfl
  rw [hre]
  exact slice_slope_diff_xy μ f σ m

/-- **Step 3**: Four-point coupling bounding the average direct-product test rejection probability
of the slice slopes `x ↦ d x y` in terms of the average slice approximation error `ε` and `ρ`. -/
theorem slice_slope_dpTest_le [DecidableEq G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) (c : (∀ i, D i) → (∀ i, D i) → G)
    (d : (∀ i, D i) → (∀ i, D i) → ι → G) :
    let h : (∀ i, D i) → (∀ i, D i) → (ι → Bool) → G :=
      fun x y b ↦ c x y + ∑ i : ι, if b i = true then d x y i else 0
    let ε : ℝ := ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
        boolDist (boolSlice f x y) (h x y)
    (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal *
      dpTestRejectProb μ (fun x ↦ d x y)) ≤
    8 * ε + 16 * directSumRejectProb μ f := by
  intro h ε
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hf4 : ∀ (σ a a' b c' : ι → Bool) (x w y z : ∀ i, D i),
      let u := mixBool σ x w
      let q1 := mixBool (mixBool σ a b) x y
      let q2 := mixBool (mixBool σ a c') u y
      let q3 := mixBool (mixBool σ a' b) x y
      let q4 := mixBool (mixBool σ a' c') u y
      f q1 - f q3 + f q4 - f q2 =
        diffOpBool f σ q1 z + diffOpBool f σ q4 z -
        diffOpBool f σ q2 z - diffOpBool f σ q3 z := by
    intro σ a a' b c' x w y z u q1 q2 q3 q4
    have h12 : mixBool σ q1 z = mixBool σ q2 z := by
      funext i; dsimp only [q1, q2, u]
      cases hσ : σ i <;> cases ha : a i <;> simp [hσ, ha]
    have h43 : mixBool σ q4 z = mixBool σ q3 z := by
      funext i; dsimp only [q4, q3, u]
      cases hσ : σ i <;> cases ha' : a' i <;> simp [hσ, ha']
    have hz13 : mixBool σ z q1 = mixBool σ z q3 := by
      funext i; dsimp only [q1, q3]
      cases hσ : σ i <;> cases hb : b i <;> simp [hσ, hb]
    have hz42 : mixBool σ z q4 = mixBool σ z q2 := by
      funext i; dsimp only [q4, q2]
      cases hσ : σ i <;> cases hc' : c' i <;> simp [hσ, hc']
    simp only [diffOpBool_eq, h12, h43, hz13, hz42]
    abel
  have hper_σ : ∀ σ : ι → Bool,
      (1 / 2 : ℝ) *
        (∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
            (Cslib.Probability.PMF.pi μ y).toReal *
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
          else 0) ≤
      4 * ε + 8 * directSumRejectProb μ f := by
    intro σ
    have hlow :
        (1 / 2 : ℝ) *
          (∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
              (Cslib.Probability.PMF.pi μ y).toReal *
                ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
            else 0) ≤
        (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
            ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ y).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0 := by
      have hrw :
          (1 / N ^ 4) *
            ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
              ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
                (if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                    h (mixBool σ x w) y (mixBool σ a' c') -
                    h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then
                  (Cslib.Probability.PMF.pi μ x).toReal *
                    (Cslib.Probability.PMF.pi μ w).toReal *
                    (Cslib.Probability.PMF.pi μ y).toReal *
                    (Cslib.Probability.PMF.pi μ z).toReal
                else 0) =
          ∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            (Cslib.Probability.PMF.pi μ y).toReal *
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal) *
              ((1 / N ^ 4) *
                ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
                  if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                      h (mixBool σ x w) y (mixBool σ a' c') -
                      h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0) := by
        have hz_col : ∀ (a a' b c' : ι → Bool) (x w y : ∀ i, D i),
            (∑ z : ∀ i, D i,
              if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ y).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) =
            (Cslib.Probability.PMF.pi μ y).toReal *
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal) *
              if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0 := by
          intro a a' b c' x w y
          split_ifs
          · rw [← Finset.mul_sum, sum_pi_toReal_dp μ]; ring
          · simp
        simp_rw [hz_col]
        let F4 : ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) →
            ((∀ i, D i) × (∀ i, D i) × (∀ i, D i)) → ℝ := fun m t ↦
          (Cslib.Probability.PMF.pi μ t.2.2).toReal *
            ((Cslib.Probability.PMF.pi μ t.1).toReal *
              (Cslib.Probability.PMF.pi μ t.2.1).toReal) *
            if h t.1 t.2.2 (mixBool σ m.1 m.2.2.1) - h t.1 t.2.2 (mixBool σ m.2.1 m.2.2.1) +
                h (mixBool σ t.1 t.2.1) t.2.2 (mixBool σ m.2.1 m.2.2.2) -
                h (mixBool σ t.1 t.2.1) t.2.2 (mixBool σ m.1 m.2.2.2) ≠ 0
            then (1 : ℝ) else 0
        have hLHS_eq :
            (∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
              ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i,
                (Cslib.Probability.PMF.pi μ y).toReal *
                  ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal) *
                  if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                      h (mixBool σ x w) y (mixBool σ a' c') -
                      h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0) =
            ∑ m, ∑ t, F4 m t := by simp only [Fintype.sum_prod_type, F4]
        have hRHS_eq :
            (∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
              (Cslib.Probability.PMF.pi μ y).toReal *
                ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal) *
                ((1 / N ^ 4) *
                  ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
                    if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                        h (mixBool σ x w) y (mixBool σ a' c') -
                        h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0)) =
            (1 / N ^ 4) * ∑ t, ∑ m, F4 m t := by
          simp only [Fintype.sum_prod_type, F4]
          rw [Finset.mul_sum]
          have hsw1 : ∀ (x : ∀ i, D i),
              (∑ w : ∀ i, D i, ∑ y : ∀ i, D i,
                ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
                  (Cslib.Probability.PMF.pi μ y).toReal *
                    ((Cslib.Probability.PMF.pi μ x).toReal *
                      (Cslib.Probability.PMF.pi μ w).toReal) *
                    if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                        h (mixBool σ x w) y (mixBool σ a' c') -
                        h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0) =
              ∑ y : ∀ i, D i, ∑ w : ∀ i, D i,
                ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
                  (Cslib.Probability.PMF.pi μ y).toReal *
                    ((Cslib.Probability.PMF.pi μ x).toReal *
                      (Cslib.Probability.PMF.pi μ w).toReal) *
                    if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                        h (mixBool σ x w) y (mixBool σ a' c') -
                        h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0 :=
            fun _ ↦ Finset.sum_comm
          simp_rw [hsw1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          ring
        rw [hLHS_eq, hRHS_eq, Finset.sum_comm]
      rw [hrw, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ y).toReal *
          ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal) := by
        positivity
      split_ifs with hex
      · have hhalf := slice_slope_half_witness c d σ x w y hex
        have hdiv : (1 / 2 : ℝ) ≤ (1 / N ^ 4) *
            ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
              if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then (1 : ℝ) else 0 := by
          have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 1 / N ^ 4)
          have h12 : (1 / N ^ 4) * (N ^ 4 / 2) = (1 / 2 : ℝ) := by field_simp
          dsimp only [N] at hmul h12 ⊢
          linarith only [hmul, h12]
        have hmul := mul_le_mul_of_nonneg_left hdiv hnn
        linarith only [hmul]
      · rw [mul_zero]
        refine mul_nonneg hnn (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    have hhigh :
        (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
            ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              (if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then
                (Cslib.Probability.PMF.pi μ x).toReal *
                  (Cslib.Probability.PMF.pi μ w).toReal *
                  (Cslib.Probability.PMF.pi μ y).toReal *
                  (Cslib.Probability.PMF.pi μ z).toReal
              else 0) ≤
        4 * ε + 8 * directSumRejectProb μ f := by
      let W4 (x w y z : ∀ i, D i) : ℝ :=
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
          (Cslib.Probability.PMF.pi μ y).toReal * (Cslib.Probability.PMF.pi μ z).toReal
      let Ssum (F : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) →
          (∀ i, D i) → (∀ i, D i) → (∀ i, D i) → (∀ i, D i) → ℝ) : ℝ :=
        (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
            ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              F a a' b c' x w y z
      have hSsum_add : ∀ F1 F2, Ssum F1 + Ssum F2 =
          Ssum (fun a a' b c' x w y z ↦ F1 a a' b c' x w y z + F2 a a' b c' x w y z) := by
        intro F1 F2
        dsimp only [Ssum]
        rw [← mul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_add_distrib]
      have hSsum_le : ∀ F1 F2,
          (∀ a a' b c' x w y z, F1 a a' b c' x w y z ≤ F2 a a' b c' x w y z) →
          Ssum F1 ≤ Ssum F2 := by
        intro F1 F2 hle
        dsimp only [Ssum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦
            Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c' _ ↦
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun w _ ↦
                Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ hle a a' b c' x w y z)
          (by positivity)
      let ind8 (P : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) →
          (∀ i, D i) → (∀ i, D i) → (∀ i, D i) → (∀ i, D i) → Prop)
          [∀ a a' b c' x w y z, Decidable (P a a' b c' x w y z)] :=
        fun a a' b c' x w y z ↦ if P a a' b c' x w y z then W4 x w y z else 0
      let E1 := Ssum (ind8 (fun a _ b _ x _ y _ ↦
        boolSlice f x y (mixBool σ a b) ≠ h x y (mixBool σ a b)))
      let E2 := Ssum (ind8 (fun _ a' b _ x _ y _ ↦
        boolSlice f x y (mixBool σ a' b) ≠ h x y (mixBool σ a' b)))
      let E3 := Ssum (ind8 (fun a _ _ c' x w y _ ↦
        boolSlice f (mixBool σ x w) y (mixBool σ a c') ≠ h (mixBool σ x w) y (mixBool σ a c')))
      let E4 := Ssum (ind8 (fun _ a' _ c' x w y _ ↦
        boolSlice f (mixBool σ x w) y (mixBool σ a' c') ≠ h (mixBool σ x w) y (mixBool σ a' c')))
      let D1 := Ssum (ind8 (fun a _ b _ x _ y z ↦
        diffOpBool f σ (mixBool (mixBool σ a b) x y) z ≠ 0))
      let D2 := Ssum (ind8 (fun a _ _ c' x w y z ↦
        diffOpBool f σ (mixBool (mixBool σ a c') (mixBool σ x w) y) z ≠ 0))
      let D3 := Ssum (ind8 (fun _ a' b _ x _ y z ↦
        diffOpBool f σ (mixBool (mixBool σ a' b) x y) z ≠ 0))
      let D4 := Ssum (ind8 (fun _ a' _ c' x w y z ↦
        diffOpBool f σ (mixBool (mixBool σ a' c') (mixBool σ x w) y) z ≠ 0))
      have hunion :
          Ssum (ind8 (fun a a' b c' x w y _ ↦
            h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
              h (mixBool σ x w) y (mixBool σ a' c') -
              h (mixBool σ x w) y (mixBool σ a c') ≠ 0)) ≤
          E1 + E2 + E3 + E4 + D1 + D2 + D3 + D4 := by
        dsimp only [E1, E2, E3, E4, D1, D2, D3, D4]
        rw [hSsum_add, hSsum_add, hSsum_add, hSsum_add, hSsum_add, hSsum_add, hSsum_add]
        refine hSsum_le _ _ fun a a' b c' x w y z ↦ ?_
        have hnn : 0 ≤ W4 x w y z := by dsimp only [W4]; positivity
        have hpt : ∀ (P0 P1 P2 P3 P4 P5 P6 P7 P8 : Prop)
            [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
            [Decidable P5] [Decidable P6] [Decidable P7] [Decidable P8],
            (¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → ¬ P8 → ¬ P0) →
            (if P0 then W4 x w y z else 0) ≤
              (if P1 then W4 x w y z else 0) + (if P2 then W4 x w y z else 0) +
              (if P3 then W4 x w y z else 0) + (if P4 then W4 x w y z else 0) +
              (if P5 then W4 x w y z else 0) + (if P6 then W4 x w y z else 0) +
              (if P7 then W4 x w y z else 0) + (if P8 then W4 x w y z else 0) := by
          intro P0 P1 P2 P3 P4 P5 P6 P7 P8 _ _ _ _ _ _ _ _ _ himp
          by_cases h0 : P0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
            have h1 : 0 ≤ if P1 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h2 : 0 ≤ if P2 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h3 : 0 ≤ if P3 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h4 : 0 ≤ if P4 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h5 : 0 ≤ if P5 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h6 : 0 ≤ if P6 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h7 : 0 ≤ if P7 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h8 : 0 ≤ if P8 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            by_cases hp1 : P1
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp1)]
              linarith only [h2, h3, h4, h5, h6, h7, h8]
            by_cases hp2 : P2
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp2)]
              linarith only [h1, h3, h4, h5, h6, h7, h8]
            by_cases hp3 : P3
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp3)]
              linarith only [h1, h2, h4, h5, h6, h7, h8]
            by_cases hp4 : P4
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp4)]
              linarith only [h1, h2, h3, h5, h6, h7, h8]
            by_cases hp5 : P5
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp5)]
              linarith only [h1, h2, h3, h4, h6, h7, h8]
            by_cases hp6 : P6
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp6)]
              linarith only [h1, h2, h3, h4, h5, h7, h8]
            by_cases hp7 : P7
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp7)]
              linarith only [h1, h2, h3, h4, h5, h6, h8]
            by_cases hp8 : P8
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hp8)]
              linarith only [h1, h2, h3, h4, h5, h6, h7]
            exact absurd h0 (himp hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8)
          · simp only [h0, ↓reduceIte]
            have h1 : 0 ≤ if P1 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h2 : 0 ≤ if P2 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h3 : 0 ≤ if P3 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h4 : 0 ≤ if P4 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h5 : 0 ≤ if P5 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h6 : 0 ≤ if P6 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h7 : 0 ≤ if P7 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            have h8 : 0 ≤ if P8 then W4 x w y z else 0 := by split_ifs <;> linarith only [hnn]
            linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
        dsimp only [ind8]
        refine hpt _ _ _ _ _ _ _ _ _ fun he1 he2 he3 he4 hd1 hd2 hd3 hd4 h0 ↦ ?_
        have hid := hf4 σ a a' b c' x w y z
        dsimp only at hid
        rw [not_ne_iff.mp hd1, not_ne_iff.mp hd2, not_ne_iff.mp hd3, not_ne_iff.mp hd4] at hid
        simp only [add_zero, sub_zero] at hid
        have e1 := not_ne_iff.mp he1
        have e2 := not_ne_iff.mp he2
        have e3 := not_ne_iff.mp he3
        have e4 := not_ne_iff.mp he4
        dsimp only [boolSlice] at e1 e2 e3 e4
        rw [← e1, ← e2, ← e3, ← e4] at h0
        exact h0 hid
      have hE1 : E1 = ε := slice_slope_err_xy μ f h σ
      have hE2 : E2 = ε := by
        dsimp only [E2, Ssum, ind8, W4]; rw [Finset.sum_comm]; exact slice_slope_err_xy μ f h σ
      have hE3 : E3 = ε := slice_slope_err_uy μ f h σ
      have hE4 : E4 = ε := by
        dsimp only [E4, Ssum, ind8, W4]; rw [Finset.sum_comm]; exact slice_slope_err_uy μ f h σ
      have hD_avg : ∀ (F : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) → ℝ),
          (∀ a a' b c', F a a' b c' ≤ 2 * directSumRejectProb μ f) →
          (1 / N ^ 4) *
            ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
              F a a' b c' ≤ 2 * directSumRejectProb μ f := by
        intro F hF
        have hle := Finset.sum_le_sum fun a (_ : a ∈ univ) ↦
          Finset.sum_le_sum fun a' (_ : a' ∈ univ) ↦
            Finset.sum_le_sum fun b (_ : b ∈ univ) ↦
              Finset.sum_le_sum fun c' (_ : c' ∈ univ) ↦ hF a a' b c'
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / N ^ 4)
        have h1 : (1 / N ^ 4) * (N * (N * (N * (N * (2 * directSumRejectProb μ f))))) =
            2 * directSumRejectProb μ f := by field_simp
        dsimp only [N] at hmul h1 ⊢
        linarith only [hmul, h1]
      have hD1 : D1 ≤ 2 * directSumRejectProb μ f := by
        refine hD_avg (fun a a' b c' ↦
          ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            ind8 (fun a _ b _ x _ y z ↦
              diffOpBool f σ (mixBool (mixBool σ a b) x y) z ≠ 0) a a' b c' x w y z)
          fun a _ b _ ↦ slice_slope_diff_xy μ f σ (mixBool σ a b)
      have hD2 : D2 ≤ 2 * directSumRejectProb μ f := by
        refine hD_avg (fun a a' b c' ↦
          ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            ind8 (fun a _ _ c' x w y z ↦
              diffOpBool f σ (mixBool (mixBool σ a c') (mixBool σ x w) y) z ≠ 0)
              a a' b c' x w y z)
          fun a _ _ c' ↦ slice_slope_diff_uy μ f σ (mixBool σ a c')
      have hD3 : D3 ≤ 2 * directSumRejectProb μ f := by
        refine hD_avg (fun a a' b c' ↦
          ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            ind8 (fun _ a' b _ x _ y z ↦
              diffOpBool f σ (mixBool (mixBool σ a' b) x y) z ≠ 0) a a' b c' x w y z)
          fun _ a' b _ ↦ slice_slope_diff_xy μ f σ (mixBool σ a' b)
      have hD4 : D4 ≤ 2 * directSumRejectProb μ f := by
        refine hD_avg (fun a a' b c' ↦
          ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
            ind8 (fun _ a' _ c' x w y z ↦
              diffOpBool f σ (mixBool (mixBool σ a' c') (mixBool σ x w) y) z ≠ 0)
              a a' b c' x w y z)
          fun _ a' _ c' ↦ slice_slope_diff_uy μ f σ (mixBool σ a' c')
      have hunion' : (1 / N ^ 4) *
          ∑ a : ι → Bool, ∑ a' : ι → Bool, ∑ b : ι → Bool, ∑ c' : ι → Bool,
            ∑ x : ∀ i, D i, ∑ w : ∀ i, D i, ∑ y : ∀ i, D i, ∑ z : ∀ i, D i,
              (if h x y (mixBool σ a b) - h x y (mixBool σ a' b) +
                  h (mixBool σ x w) y (mixBool σ a' c') -
                  h (mixBool σ x w) y (mixBool σ a c') ≠ 0 then W4 x w y z else 0) ≤
          4 * ε + 8 * directSumRejectProb μ f := by
        dsimp only [Ssum, ind8] at hunion
        linarith only [hunion, hE1, hE2, hE3, hE4, hD1, hD2, hD3, hD4]
      exact hunion'
    linarith only [hlow, hhigh]
  have havg := Finset.sum_le_sum fun σ (_ : σ ∈ (univ : Finset (ι → Bool))) ↦ hper_σ σ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
  have hLHS_dp :
      (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal *
        dpTestRejectProb μ (fun x ↦ d x y)) =
      (1 / N) * ∑ σ : ι → Bool, ∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
        if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
          (Cslib.Probability.PMF.pi μ y).toReal *
            ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
        else 0 := by
    simp_rw [dpTestRejectProb_eq]
    have h1 : ∀ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ y).toReal *
          ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
            (Cslib.Probability.PMF.pi μ y).toReal *
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
          else 0 := by
      intro y
      rw [← mul_assoc, mul_comm ((Cslib.Probability.PMF.pi μ y).toReal), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    dsimp only [N] at h1 ⊢
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hLHS_dp]
  rw [← Finset.mul_sum] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 2 / N)
  have hL : (2 / N) * ((1 / 2 : ℝ) * ∑ σ : ι → Bool, ∑ y : ∀ i, D i, ∑ x : ∀ i, D i,
      ∑ w : ∀ i, D i,
        if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
          (Cslib.Probability.PMF.pi μ y).toReal *
            ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
        else 0) =
      (1 / N) * ∑ σ : ι → Bool, ∑ y : ∀ i, D i, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
        if ∃ i : ι, σ i = true ∧ d x y i ≠ d (mixBool σ x w) y i then
          (Cslib.Probability.PMF.pi μ y).toReal *
            ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal)
        else 0 := by ring
  have hR : (2 / N) * (N * (4 * ε + 8 * directSumRejectProb μ f)) =
      8 * ε + 16 * directSumRejectProb μ f := by field_simp; ring
  linarith only [hmul, hL, hR]

end DirectSumSlices

end Papers.lipics_icalp_2021_33
