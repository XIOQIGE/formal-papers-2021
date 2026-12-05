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
public import Papers.lipics_icalp_2021_33.BooleanDirectSum
public import Papers.lipics_icalp_2021_33.DirectProductTesting
public import Papers.lipics_icalp_2021_33.DirectSumSlices
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum Testing over General Product Domains

This module proves **Theorem 1** of Bogdanov–Prakriya (ICALP 2021): for any finite index type `ι`,
finite domains `D : ι → Type*`, product distribution `PMF.pi μ`, arbitrary abelian group `G`, and
function `f : (∀ i, D i) → G`, the four-query direct sum test (`Algorithm 1`) has universal linear
soundness:
`directSumSoundnessConst * directSumDist μ f ≤ directSumRejectProb μ f`,
where `directSumSoundnessConst := boolSoundnessEta / (8 * 10 ^ 6) > 0`.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section DirectSumSoundness

variable {ι : Type*} [Fintype ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {G : Type*} [AddCommGroup G]

/-- Universal linear soundness constant for **Theorem 1** (`theorem1_direct_sum`). -/
noncomputable def directSumSoundnessConst : ℝ := boolSoundnessEta / (8 * 10 ^ 6 : ℝ)

theorem directSumSoundnessConst_pos : 0 < directSumSoundnessConst := by
  unfold directSumSoundnessConst
  have hη : 0 < boolSoundnessEta := boolSoundnessEta_pos
  positivity

/-- Any direct sum `φ : (ι → Bool) → G` has an explicit affine representation
`φ b = c₀ + ∑ i, if b i = true then d₀ i else 0`. -/
private theorem isDirectSum_bool_repr {φ : (ι → Bool) → G} (hφ : IsDirectSum φ) :
    ∃ (c₀ : G) (d₀ : ι → G),
      ∀ b : ι → Bool, φ b = c₀ + ∑ i : ι, if b i = true then d₀ i else 0 := by
  classical
  let z0 : ι → Bool := fun _ ↦ false
  let c₀ : G := φ z0
  let d₀ : ι → G := fun i ↦ φ (Function.update z0 i true) - c₀
  refine ⟨c₀, d₀, fun b ↦ ?_⟩
  have hmain : ∀ (k : ℕ) (b : ι → Bool),
      (univ.filter fun i : ι ↦ b i = true).card = k →
      φ b = c₀ + ∑ i : ι, if b i = true then d₀ i else 0 := by
    intro k
    induction k with
    | zero =>
      intro b hk
      have hb : b = z0 := by
        funext i
        have hnot : i ∉ univ.filter fun j : ι ↦ b j = true := by
          rw [Finset.card_eq_zero.mp hk]; exact notMem_empty i
        simp only [mem_filter, mem_univ, true_and] at hnot
        cases h : b i
        · rfl
        · exact absurd h hnot
      subst hb
      simp [c₀, z0]
    | succ k ih =>
      intro b hk
      have hne : (univ.filter fun i : ι ↦ b i = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have hbi0 : b i₀ = true := (mem_filter.mp hi₀).2
      let b' : ι → Bool := Function.update b i₀ false
      have hcard' : (univ.filter fun i : ι ↦ b' i = true).card = k := by
        have hsub : (univ.filter fun i : ι ↦ b' i = true) =
            (univ.filter fun i : ι ↦ b i = true).erase i₀ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_erase, b']
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        rw [hsub, Finset.card_erase_of_mem hi₀, hk]; omega
      have hih := ih b' hcard'
      let σ : ι → Bool := fun i ↦ decide (i = i₀)
      have hzero := diffOpBool_eq_zero_of_isDirectSum hφ σ b z0
      have hm1 : mixBool σ b z0 = Function.update z0 i₀ true := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [σ, hbi0]
        · simp [σ, hi]
      have hm2 : mixBool σ z0 b = b' := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [σ, z0, b']
        · simp [σ, hi, b']
      rw [diffOpBool_eq, hm1, hm2] at hzero
      have hφb : φ b = φ b' + d₀ i₀ := by
        dsimp only [d₀, c₀]
        have h1 : φ b - (φ b' + (φ (Function.update z0 i₀ true) - φ z0)) = 0 := by
          convert hzero using 1; abel
        exact sub_eq_zero.mp h1
      rw [hφb, hih]
      have hsum :
          (∑ i : ι, if b' i = true then d₀ i else 0) + d₀ i₀ =
          ∑ i : ι, if b i = true then d₀ i else 0 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), ← Finset.add_sum_erase _ _ (mem_univ i₀)]
        simp only [b', Function.update_self, Bool.false_eq_true, ↓reduceIte, hbi0, zero_add]
        have hrest :
            (∑ i ∈ univ.erase i₀, if Function.update b i₀ false i = true then d₀ i else 0) =
            ∑ i ∈ univ.erase i₀, if b i = true then d₀ i else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]; abel
      rw [add_assoc, hsum]
  exact hmain _ b rfl

omit [∀ i, Fintype (D i)] in
/-- Any function of the form `x ↦ c + ∑ i, g i (x i)` is a direct sum (`IsDirectSum`). -/
private theorem isDirectSum_const_add_sum (c : G) (g : ∀ i, D i → G) :
    IsDirectSum (fun x : ∀ i, D i ↦ c + ∑ i : ι, g i (x i)) := by
  rw [isDirectSum_iff_diffOpBool_eq_zero]
  intro σ x y
  rw [diffOpBool_eq]
  have hsum :
      (∑ i : ι, g i (x i)) + (∑ i : ι, g i (y i)) -
      (∑ i : ι, g i (mixBool σ x y i)) - (∑ i : ι, g i (mixBool σ y x i)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases hσ : σ i <;> simp [hσ]
  have hrew :
      (c + ∑ i : ι, g i (x i)) + (c + ∑ i : ι, g i (y i)) -
      (c + ∑ i : ι, g i (mixBool σ x y i)) - (c + ∑ i : ι, g i (mixBool σ y x i)) =
      (∑ i : ι, g i (x i)) + (∑ i : ι, g i (y i)) -
      (∑ i : ι, g i (mixBool σ x y i)) - (∑ i : ι, g i (mixBool σ y x i)) := by abel
  rw [hrew, hsum]

/-- **Theorem 1** (Bogdanov–Prakriya, ICALP 2021): Over any finite product probability space
`(∀ i, D i, PMF.pi μ)` and arbitrary abelian group `G`, the four-query direct sum test
(`Algorithm 1`) has universal linear soundness:
`directSumSoundnessConst * directSumDist μ f ≤ directSumRejectProb μ f`. -/
theorem theorem1_direct_sum (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) :
    directSumSoundnessConst * directSumDist μ f ≤ directSumRejectProb μ f := by
  classical
  let ρ : ℝ := directSumRejectProb μ f
  let η : ℝ := boolSoundnessEta
  have hη_pos : 0 < η := boolSoundnessEta_pos
  have hη_le1 : η ≤ 1 := boolSoundnessEta_le_one
  let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : N ≠ 0 := ne_of_gt hNpos
  -- Step 2b: Optimal Boolean affine approximation `h x y` on every slice `boolSlice f x y`.
  have hex_aff : ∀ x y : ∀ i, D i, ∃ (c₀ : G) (d₀ : ι → G),
      boolDist (boolSlice f x y) (fun b ↦ c₀ + ∑ i : ι, if b i = true then d₀ i else 0) =
        boolDirectSumDist (boolSlice f x y) := by
    intro x y
    obtain ⟨φ, hφ_ds, hφ_dist⟩ :=
      exists_isDirectSum_probDist_eq (fun _ : ι ↦ uniformBoolPMF) (boolSlice f x y)
    rw [← boolDist_eq_probDist_uniform, ← boolDirectSumDist_eq_directSumDist_uniform] at hφ_dist
    obtain ⟨c₀, d₀, hφ_eq⟩ := isDirectSum_bool_repr hφ_ds
    refine ⟨c₀, d₀, ?_⟩
    have hfun : φ = fun b ↦ c₀ + ∑ i : ι, if b i = true then d₀ i else 0 := funext hφ_eq
    rwa [← hfun]
  let c : (∀ i, D i) → (∀ i, D i) → G := fun x y ↦ Classical.choose (hex_aff x y)
  let d : (∀ i, D i) → (∀ i, D i) → ι → G := fun x y ↦
    Classical.choose (Classical.choose_spec (hex_aff x y))
  let h : (∀ i, D i) → (∀ i, D i) → (ι → Bool) → G :=
    fun x y b ↦ c x y + ∑ i : ι, if b i = true then d x y i else 0
  have hh_dist : ∀ x y : ∀ i, D i,
      boolDist (boolSlice f x y) (h x y) = boolDirectSumDist (boolSlice f x y) :=
    fun x y ↦ Classical.choose_spec (Classical.choose_spec (hex_aff x y))
  -- Pointwise Proposition 5 bound: `boolDist (boolSlice f x y) (h x y) ≤ (4 / η) * boolRejectProb`.
  have hslice_le : ∀ x y : ∀ i, D i,
      boolDist (boolSlice f x y) (h x y) ≤
        (4 / η) * boolRejectProb (boolSlice f x y) := by
    intro x y
    rw [hh_dist x y]
    have hp5 := proposition5_bool_soundness (boolSlice f x y)
    have hd1 : boolDirectSumDist (boolSlice f x y) ≤ 1 := by
      rw [boolDirectSumDist_eq_directSumDist_uniform]
      exact directSumDist_le_one _ _
    have hr_nn : 0 ≤ boolRejectProb (boolSlice f x y) := boolRejectProb_nonneg _
    rcases le_total (boolDirectSumDist (boolSlice f x y) / 4) η with hle | hge
    · rw [min_eq_left hle] at hp5
      have h4le : (4 : ℝ) ≤ 4 / η := by
        rw [le_div_iff₀ hη_pos]; linarith only [hη_le1]
      have hmul := mul_le_mul_of_nonneg_right h4le hr_nn
      linarith only [hp5, hmul]
    · rw [min_eq_right hge] at hp5
      have hmul := mul_le_mul_of_nonneg_left hp5 (by positivity : (0 : ℝ) ≤ 4 / η)
      have h4 : (4 / η) * η = 4 := by field_simp
      linarith only [hd1, hmul, h4]
  -- Average slice error `ε ≤ (16 / η) * ρ`.
  let ε : ℝ := ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
    (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
      boolDist (boolSlice f x y) (h x y)
  have hε_le : ε ≤ (16 / η) * ρ := by
    have h1 : ε ≤ (4 / η) *
        ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal *
            boolRejectProb (boolSlice f x y) := by
      dsimp only [ε]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ y).toReal := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hslice_le x y) hnn
      linarith only [hmul]
    have h2 := avg_boolRejectProb_slice_le_four_mul μ f
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / η)
    have h16 : (4 / η) * (4 * directSumRejectProb μ f) = (16 / η) * directSumRejectProb μ f := by
      ring
    dsimp only [ρ]
    linarith only [h1, hmul, h16]
  -- Step 3: Average DP test rejection probability of slopes `x ↦ d x y`.
  have hdp_avg := slice_slope_dpTest_le μ f c d
  -- Step 4: Pick `yStar` minimizing `6 * e1 y + 50000 * e2 y + e3 y`.
  let e1 : (∀ i, D i) → ℝ := fun y ↦
    ∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal * boolDist (boolSlice f x y) (h x y)
  let e2 : (∀ i, D i) → ℝ := fun y ↦ dpTestRejectProb μ (fun x ↦ d x y)
  let e3 : (∀ i, D i) → ℝ := fun y ↦
    (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
      if diffOpBool f σ x y ≠ 0 then (Cslib.Probability.PMF.pi μ x).toReal else 0
  have he1_avg : (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * e1 y) = ε := by
    dsimp only [e1, ε]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have he3_avg : (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * e3 y) = ρ := by
    dsimp only [e3, ρ]
    rw [directSumRejectProb_eq]
    have h1 : ∀ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ y).toReal *
          ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
            if diffOpBool f σ x y ≠ 0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if diffOpBool f σ x y ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
      intro y
      rw [← mul_assoc, mul_comm ((Cslib.Probability.PMF.pi μ y).toReal), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    dsimp only [N] at h1 ⊢
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
  let obj : (∀ i, D i) → ℝ := fun y ↦ 6 * e1 y + 50000 * e2 y + e3 y
  have hobj_avg :
      (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * obj y) ≤
        400006 * ε + 800001 * ρ := by
    have hlin : (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * obj y) =
        6 * (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * e1 y) +
        50000 * (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * e2 y) +
        (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * e3 y) := by
      dsimp only [obj]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hlin, he1_avg, he3_avg]
    dsimp only [e2, ρ] at hdp_avg ⊢
    linarith only [hdp_avg]
  have hex_y : ∃ yStar : ∀ i, D i, obj yStar ≤ 400006 * ε + 800001 * ρ := by
    by_contra hall
    push Not at hall
    have hgt : 400006 * ε + 800001 * ρ <
        ∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal * obj y := by
      have h1 : (400006 * ε + 800001 * ρ) *
          (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal) =
          400006 * ε + 800001 * ρ := by rw [sum_pi_toReal_dp μ, mul_one]
      rw [← h1, Finset.mul_sum]
      have hpos_ex : ∃ y0 : ∀ i, D i, 0 < (Cslib.Probability.PMF.pi μ y0).toReal := by
        by_contra hnone
        push Not at hnone
        have hz : (∑ y : ∀ i, D i, (Cslib.Probability.PMF.pi μ y).toReal) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ le_antisymm (hnone y) ENNReal.toReal_nonneg
        rw [sum_pi_toReal_dp μ] at hz; norm_num at hz
      rcases hpos_ex with ⟨y0, hy0⟩
      refine Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨y0, mem_univ y0, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_left (hall y).le
          (ENNReal.toReal_nonneg : 0 ≤ (Cslib.Probability.PMF.pi μ y).toReal)
        linarith only [hmul]
      · have hmul := mul_lt_mul_of_pos_left (hall y0) hy0
        linarith only [hmul]
    linarith only [hobj_avg, hgt]
  obtain ⟨yStar, hyStar⟩ := hex_y
  -- Apply 99%-regime Direct Product Testing to `x ↦ d x yStar`.
  let g : ∀ i, D i → G := dpPlurality μ (fun x ↦ d x yStar)
  let pg : ℝ := probDist μ (fun x ↦ d x yStar) (fun x i ↦ g i (x i))
  have hpg_le : pg ≤ 10000 * e2 yStar := directProduct_testing_99 μ (fun x ↦ d x yStar)
  have he1_eq : e1 yStar =
      (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
        if boolSlice f x yStar σ ≠ h x yStar σ then
          (Cslib.Probability.PMF.pi μ x).toReal
        else 0 := by
    dsimp only [e1]
    have h1 : ∀ x : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * boolDist (boolSlice f x yStar) (h x yStar) =
        (1 / N) * ∑ σ : ι → Bool,
          if boolSlice f x yStar σ ≠ h x yStar σ then
            (Cslib.Probability.PMF.pi μ x).toReal
          else 0 := by
      intro x
      rw [boolDist_eq, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_eq_mul_inv]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [N]
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  -- Step 4a: Concentration of `c x yStar` under `mixBool σ x w`.
  have hc_mix :
      (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
        (if c x yStar ≠ c (mixBool σ x w) yStar then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
        else 0) ≤ 2 * e1 yStar + 2 * pg := by
    let B (σ : ι → Bool) (x : ∀ i, D i) : Prop :=
      boolSlice f x yStar σ ≠ h x yStar σ ∨ d x yStar ≠ fun i ↦ g i (x i)
    have hB_le :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          (if B σ x then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤ e1 yStar + pg := by
      rw [he1_eq]
      have hpg_avg : pg =
          (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
            if d x yStar ≠ (fun i ↦ g i (x i)) then
              (Cslib.Probability.PMF.pi μ x).toReal
            else 0 := by
        dsimp only [pg]
        rw [probDist_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [N]; field_simp
      rw [hpg_avg, ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal := ENNReal.toReal_nonneg
      by_cases h1 : boolSlice f x yStar σ = h x yStar σ
      · dsimp only [B]
        simp only [h1, ne_eq, not_true_eq_false, false_or, ↓reduceIte, zero_add]
        exact le_rfl
      · have hB1 : B σ x := Or.inl h1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hB1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        split_ifs <;> linarith only [hnn]
    have hgood : ∀ (σ : ι → Bool) (x w : ∀ i, D i),
        ¬ B σ x → ¬ B σ (mixBool σ x w) → c x yStar = c (mixBool σ x w) yStar := by
      intro σ x w hx hu
      dsimp only [B] at hx hu
      push Not at hx hu
      have hmx : mixBool σ (mixBool σ x w) yStar = mixBool σ x yStar := by
        funext i; cases hσ : σ i <;> simp [hσ]
      have hsum_eq :
          (∑ i : ι, if σ i = true then d x yStar i else 0) =
          ∑ i : ι, if σ i = true then d (mixBool σ x w) yStar i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [congrFun hx.2 i, congrFun hu.2 i]
        cases hσ : σ i <;> simp [hσ]
      have h1 := hx.1
      have h2 := hu.1
      dsimp only [h] at h1 h2
      rw [boolSlice_apply] at h1 h2
      rw [hmx, h1, hsum_eq] at h2
      exact add_right_cancel h2
    have hunion :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (if c x yStar ≠ c (mixBool σ x w) yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) ≤
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if B σ x then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if B σ (mixBool σ x w) then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ w).toReal := by positivity
      by_cases h1 : B σ x <;> by_cases h2 : B σ (mixBool σ x w)
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith only [hnn]
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith only [hnn]
      · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith only [hnn]
      · have heq := hgood σ x w h1 h2
        simp only [heq, ne_eq, not_true_eq_false, h1, h2, ↓reduceIte, add_zero, le_rfl]
    have hT1 :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (if B σ x then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if B σ x then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · rw [← Finset.mul_sum, sum_pi_toReal_dp μ, mul_one]
      · simp
    have hT2 :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (if B σ (mixBool σ x w) then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ u : ∀ i, D i,
          if B σ u then (Cslib.Probability.PMF.pi μ u).toReal else 0 := by
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hmar := sum_mixBool_marginal μ σ (fun u ↦ if B σ u then (1 : ℝ) else 0)
      have hL : (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal *
            if B σ (mixBool σ x w) then (1 : ℝ) else 0) =
          ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
            if B σ (mixBool σ x w) then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
            else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      have hR : (∑ u : ∀ i, D i, (Cslib.Probability.PMF.pi μ u).toReal *
          if B σ u then (1 : ℝ) else 0) =
          ∑ u : ∀ i, D i, if B σ u then (Cslib.Probability.PMF.pi μ u).toReal else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [← hL, hmar, hR]
    linarith only [hunion, hT1, hT2, hB_le]
  -- Step 4b: Chain `x → mixBool σ x w = mixBool (!σ) w x ← w`.
  have hc_pair :
      (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
        if c x yStar ≠ c w yStar then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
        else 0) ≤ 4 * e1 yStar + 4 * pg := by
    have hL :
        (∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c x yStar ≠ c w yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c x yStar ≠ c w yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; field_simp
    have htri :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (if c x yStar ≠ c w yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) ≤
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c x yStar ≠ c (mixBool σ x w) yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c w yStar ≠ c (mixBool (fun i ↦ !(σ i)) w x) yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ w).toReal := by positivity
      have hnot : mixBool (fun i ↦ !(σ i)) w x = mixBool σ x w := mixBool_not σ w x
      rw [hnot]
      by_cases h1 : c x yStar ≠ c (mixBool σ x w) yStar
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        split_ifs <;> linarith only [hnn]
      · by_cases h2 : c w yStar ≠ c (mixBool σ x w) yStar
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
          split_ifs <;> linarith only [hnn]
        · have heq : c x yStar = c w yStar :=
            (not_ne_iff.mp h1).trans (not_ne_iff.mp h2).symm
          simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs <;> linarith only [hnn]
    have hsym :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          (if c w yStar ≠ c (mixBool (fun i ↦ !(σ i)) w x) yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c x yStar ≠ c (mixBool σ x w) yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0 := by
      congr 1
      let flip : (ι → Bool) ≃ (ι → Bool) :=
        { toFun := fun σ i ↦ !(σ i)
          invFun := fun σ i ↦ !(σ i)
          left_inv := fun σ ↦ funext fun i ↦ by simp
          right_inv := fun σ ↦ funext fun i ↦ by simp }
      refine Fintype.sum_equiv flip _ _ fun σ ↦ ?_
      dsimp only [flip, Equiv.coe_fn_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    linarith only [hL, htri, hsym, hc_mix]
  -- Pick `c0 = c w0 yStar` attaining `Pr_x[c x yStar ≠ c0] ≤ 4 * e1 yStar + 4 * pg`.
  have hex_c0 : ∃ c0 : G,
      (∑ x : ∀ i, D i, if c x yStar ≠ c0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        4 * e1 yStar + 4 * pg := by
    by_contra hall
    push Not at hall
    have hgt : 4 * e1 yStar + 4 * pg <
        ∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal *
          (∑ x : ∀ i, D i,
            if c x yStar ≠ c w yStar then (Cslib.Probability.PMF.pi μ x).toReal else 0) := by
      have h1 : (4 * e1 yStar + 4 * pg) *
          (∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) =
          4 * e1 yStar + 4 * pg := by rw [sum_pi_toReal_dp μ, mul_one]
      rw [← h1, Finset.mul_sum]
      have hpos_ex : ∃ w0 : ∀ i, D i, 0 < (Cslib.Probability.PMF.pi μ w0).toReal := by
        by_contra hnone
        push Not at hnone
        have hz : (∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal) = 0 :=
          Finset.sum_eq_zero fun w _ ↦ le_antisymm (hnone w) ENNReal.toReal_nonneg
        rw [sum_pi_toReal_dp μ] at hz; norm_num at hz
      rcases hpos_ex with ⟨w0, hw0⟩
      refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨w0, mem_univ w0, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_left (hall (c w yStar)).le
          (ENNReal.toReal_nonneg : 0 ≤ (Cslib.Probability.PMF.pi μ w).toReal)
        linarith only [hmul]
      · have hmul := mul_lt_mul_of_pos_left (hall (c w0 yStar)) hw0
        linarith only [hmul]
    have hsw :
        (∑ w : ∀ i, D i, (Cslib.Probability.PMF.pi μ w).toReal *
          (∑ x : ∀ i, D i,
            if c x yStar ≠ c w yStar then (Cslib.Probability.PMF.pi μ x).toReal else 0)) =
        ∑ x : ∀ i, D i, ∑ w : ∀ i, D i,
          if c x yStar ≠ c w yStar then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ w).toReal
          else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    linarith only [hgt, hsw, hc_pair]
  obtain ⟨c0, hc0⟩ := hex_c0
  -- Step 5: Construct the direct sum `Gstar x := (c0 + c0 - f yStar) + ∑ i, g i (x i)`.
  let Gstar : (∀ i, D i) → G := fun x ↦ (c0 + c0 - f yStar) + ∑ i : ι, g i (x i)
  have hGstar_ds : IsDirectSum Gstar := isDirectSum_const_add_sum (c0 + c0 - f yStar) g
  have hdist_Gstar : probDist μ f Gstar ≤ 6 * e1 yStar + 5 * pg + e3 yStar := by
    rw [probDist_eq]
    have hL :
        (∑ x : ∀ i, D i, if f x ≠ Gstar x then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if f x ≠ Gstar x then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; field_simp
    have hgood : ∀ (σ : ι → Bool) (x : ∀ i, D i),
        diffOpBool f σ x yStar = 0 →
        boolSlice f x yStar σ = h x yStar σ →
        boolSlice f x yStar (fun i ↦ !(σ i)) = h x yStar (fun i ↦ !(σ i)) →
        d x yStar = (fun i ↦ g i (x i)) →
        c x yStar = c0 →
        f x = Gstar x := by
      intro σ x hdiff h1 h2 hd hc_eq
      have hdiff' : f x + f yStar =
          f (mixBool σ x yStar) + f (mixBool (fun i ↦ !(σ i)) x yStar) := by
        have hnot : mixBool σ yStar x = mixBool (fun i ↦ !(σ i)) x yStar := by
          funext i; cases hσ : σ i <;> simp [hσ]
        rw [diffOpBool_eq, hnot] at hdiff
        have hsub : f x + f yStar - (f (mixBool σ x yStar) +
            f (mixBool (fun i ↦ !(σ i)) x yStar)) = 0 := by
          convert hdiff using 1; abel
        exact sub_eq_zero.mp hsub
      dsimp only [h] at h1 h2
      rw [boolSlice_apply] at h1 h2
      rw [h1, h2] at hdiff'
      have hsum :
          (∑ i : ι, if σ i = true then d x yStar i else 0) +
          (∑ i : ι, if !(σ i) = true then d x yStar i else 0) =
          ∑ i : ι, g i (x i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [congrFun hd i]
        cases σ i <;> simp
      have hfx_eq : f x + f yStar = (c0 + c0) + ∑ i : ι, g i (x i) := by
        calc f x + f yStar
            = (c x yStar + ∑ i : ι, if σ i = true then d x yStar i else 0) +
              (c x yStar + ∑ i : ι, if !(σ i) = true then d x yStar i else 0) := hdiff'
          _ = (c x yStar + c x yStar) +
              ((∑ i : ι, if σ i = true then d x yStar i else 0) +
               (∑ i : ι, if !(σ i) = true then d x yStar i else 0)) := by abel
          _ = (c0 + c0) + ∑ i : ι, g i (x i) := by rw [hc_eq, hsum]
      dsimp only [Gstar]
      have hsub : f x = (f x + f yStar) - f yStar := by abel
      rw [hsub, hfx_eq]; abel
    have hunion :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          (if f x ≠ Gstar x then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if diffOpBool f σ x yStar ≠ 0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if boolSlice f x yStar σ ≠ h x yStar σ then
            (Cslib.Probability.PMF.pi μ x).toReal else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if boolSlice f x yStar (fun i ↦ !(σ i)) ≠ h x yStar (fun i ↦ !(σ i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if d x yStar ≠ (fun i ↦ g i (x i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0) +
        ((1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          if c x yStar ≠ c0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) := by
      simp only [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal := ENNReal.toReal_nonneg
      by_cases hf : f x ≠ Gstar x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
        by_contra hlt
        push Not at hlt
        have hfail : ∀ (P : Prop) [Decidable P],
            (if P then (Cslib.Probability.PMF.pi μ x).toReal else 0) <
              (Cslib.Probability.PMF.pi μ x).toReal → ¬ P := fun P _ hltP hP ↦ by
          rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hltP; exact lt_irrefl _ hltP
        have h1 : 0 ≤ if diffOpBool f σ x yStar ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h2 : 0 ≤ if boolSlice f x yStar σ ≠ h x yStar σ then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h3 : 0 ≤ if boolSlice f x yStar (fun i ↦ !(σ i)) ≠ h x yStar (fun i ↦ !(σ i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h4 : 0 ≤ if d x yStar ≠ (fun i ↦ g i (x i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h5 : 0 ≤ if c x yStar ≠ c0 then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        exact hf (hgood σ x
          (not_ne_iff.mp (hfail _ (by linarith only [hlt, h2, h3, h4, h5])))
          (not_ne_iff.mp (hfail _ (by linarith only [hlt, h1, h3, h4, h5])))
          (not_ne_iff.mp (hfail _ (by linarith only [hlt, h1, h2, h4, h5])))
          (not_ne_iff.mp (hfail _ (by linarith only [hlt, h1, h2, h3, h5])))
          (not_ne_iff.mp (hfail _ (by linarith only [hlt, h1, h2, h3, h4]))))
      · simp only [hf, ↓reduceIte]
        have h1 : 0 ≤ if diffOpBool f σ x yStar ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h2 : 0 ≤ if boolSlice f x yStar σ ≠ h x yStar σ then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h3 : 0 ≤ if boolSlice f x yStar (fun i ↦ !(σ i)) ≠ h x yStar (fun i ↦ !(σ i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h4 : 0 ≤ if d x yStar ≠ (fun i ↦ g i (x i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        have h5 : 0 ≤ if c x yStar ≠ c0 then
            (Cslib.Probability.PMF.pi μ x).toReal else 0 := by split_ifs <;> linarith only [hnn]
        linarith only [h1, h2, h3, h4, h5]
    have hT3 :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          (if boolSlice f x yStar (fun i ↦ !(σ i)) ≠ h x yStar (fun i ↦ !(σ i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0) = e1 yStar := by
      rw [he1_eq]
      congr 1
      let flip : (ι → Bool) ≃ (ι → Bool) :=
        { toFun := fun σ i ↦ !(σ i)
          invFun := fun σ i ↦ !(σ i)
          left_inv := fun σ ↦ funext fun i ↦ by simp
          right_inv := fun σ ↦ funext fun i ↦ by simp }
      exact Fintype.sum_equiv flip _ _ fun _ ↦ rfl
    have hT4 :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          (if d x yStar ≠ (fun i ↦ g i (x i)) then
            (Cslib.Probability.PMF.pi μ x).toReal else 0) = pg := by
      dsimp only [pg]; rw [probDist_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; field_simp
    have hT5 :
        (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
          (if c x yStar ≠ c0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
        ∑ x : ∀ i, D i, if c x yStar ≠ c0 then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [N]; field_simp
    have hT1 : (1 / N) * ∑ σ : ι → Bool, ∑ x : ∀ i, D i,
        (if diffOpBool f σ x yStar ≠ 0 then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
        e3 yStar := rfl
    linarith only [hL, hunion, hT1, he1_eq, hT3, hT4, hT5, hc0]
  have hdist_le : directSumDist μ f ≤ probDist μ f Gstar :=
    directSumDist_le_of_isDirectSum μ f Gstar hGstar_ds
  have hρ0 : 0 ≤ ρ := directSumRejectProb_nonneg μ f
  have hfinal : directSumDist μ f ≤ (8 * 10 ^ 6 / η) * ρ := by
    dsimp only [obj] at hyStar
    have hstep1 : directSumDist μ f ≤ 400006 * ε + 800001 * ρ := by
      linarith only [hdist_le, hdist_Gstar, hpg_le, hyStar]
    have hstep2 : 400006 * ε + 800001 * ρ ≤ 400006 * ((16 / η) * ρ) + 800001 * ρ := by
      linarith only [hε_le]
    have hcoef : (400006 * (16 / η) + 800001 : ℝ) ≤ 8 * 10 ^ 6 / η := by
      have h1 : (800001 : ℝ) ≤ 800001 / η := by
        rw [le_div_iff₀ hη_pos]; linarith only [hη_le1]
      have h2 : (400006 * (16 / η) + 800001 / η : ℝ) = 7200097 / η := by ring
      have h3 : (7200097 / η : ℝ) ≤ 8 * 10 ^ 6 / η :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hη_pos)
      linarith only [h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_right hcoef hρ0
    linarith only [hstep1, hstep2, hmul]
  unfold directSumSoundnessConst
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity : (0 : ℝ) ≤ η / (8 * 10 ^ 6 : ℝ))
  have hcancel : (η / (8 * 10 ^ 6 : ℝ)) * ((8 * 10 ^ 6 / η) * ρ) = ρ := by
    field_simp
  dsimp only [ρ, η] at hmul hcancel ⊢
  linarith only [hmul, hcancel]

end DirectSumSoundness

end Papers.lipics_icalp_2021_33
