module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.BiasedAnalysis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kalai's Sharp Threshold Theorem and Threshold Minors (Section 3)

Proves:
- **Theorem 12** (`theorem12_kalai`): Kalai's sharp threshold theorem for monotone Boolean
  functions with small Shapley values, proved unconditionally from the `p`-biased Talagrand
  inequality (`talagrand_bernoulli`) and the integral representation of Shapley values.
- **Lemma 13** (`lemma13_threshold_minor`): every non-constant monotone Boolean function with
  sufficiently small Shapley values contains a threshold function `Thr_{L', τ}` (`L' ∈ {L, L + 1}`)
  as a minor.
- `lowShapley_iff_threshold_polymorphisms`: equivalence between having polymorphisms with
  arbitrarily small maximum Shapley value and having arbitrarily large threshold polymorphisms.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString MeasureTheory
open scoped BigOperators

public section

/-! ### Helper identities for single-coordinate restrictions -/

/-- For monotone `f`, `pivotalProb f i p = P_p(f^{i ↦ 1}) - P_p(f^{i ↦ 0})`. -/
private theorem pivotalProb_eq_sub_biasedProb {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : Monotone f) (i : Fin n) (p : ℝ) :
    pivotalProb f i p =
      biasedProb (fun x => f (Function.update x i true)) p -
        biasedProb (fun x => f (Function.update x i false)) p := by
  rw [pivotalProb_eq_bernoulliAverage, biasedProb_eq_bernoulliAverage,
    biasedProb_eq_bernoulliAverage]
  rw [← bernoulliAverage_sub]
  congr 1; funext x
  have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
    hf (Function.update_mono (by decide))
  cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
  · simp
  · simp
  · rw [h0, h1] at hle; exact absurd hle (by decide)
  · simp

private theorem sum_update_pair {n : ℕ} (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, (F (Function.update x i false) + F (Function.update x i true)) =
      2 * ∑ x : Fin n → Bool, F x := by
  rw [sum_add_distrib]
  have hsplit : ∀ b : Bool, ∑ x : Fin n → Bool, F (Function.update x i b) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), F x := fun b => by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun x : Fin n → Bool => x i = b) (f := fun x => F (Function.update x i b))).symm
    rw [hpart]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b),
        F (Function.update x i b) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), F x :=
      sum_congr rfl fun x hx => by
        rw [Function.update_eq_self_iff.2 (mem_filter.1 hx).2.symm]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬x i = b),
        F (Function.update x i b) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b), F x := by
      refine Finset.sum_bij (fun x _ => Function.update x i b) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x₁ hx₁ x₂ hx₂ heq
        funext j
        by_cases hj : j = i
        · subst hj
          have h1' : x₁ j ≠ b := (mem_filter.1 hx₁).2
          have h2' : x₂ j ≠ b := (mem_filter.1 hx₂).2
          cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> cases b <;> simp_all
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro y hy
        refine ⟨Function.update y i (!b), mem_filter.2 ⟨mem_univ _, by simp⟩, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp [(mem_filter.1 hy).2]
        · simp [Function.update_of_ne hj]
      · intro _ _; rfl
    rw [h1, h2]; ring
  rw [hsplit false, hsplit true, ← mul_add]
  congr 1
  have hcompl : (Finset.univ.filter (fun x : Fin n → Bool => x i = true)) =
      Finset.univ.filter (fun x : Fin n → Bool => ¬x i = false) := by
    ext x; cases x i <;> simp
  rw [hcompl, Finset.sum_filter_add_sum_filter_not]

/-- Conditioning `biasedProb f p` on coordinate `i`:
`P_p(f) = (1 - p) P_p(f^{i ↦ 0}) + p P_p(f^{i ↦ 1})`. -/
private theorem biasedProb_eq_cond {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (p : ℝ) :
    biasedProb f p =
      (1 - p) * biasedProb (fun x => f (Function.update x i false)) p +
        p * biasedProb (fun x => f (Function.update x i true)) p := by
  simp only [biasedProb_eq_bernoulliAverage]
  unfold bernoulliAverage
  let g : (Fin n → Bool) → ℝ := fun x => bitVal ℝ (f x)
  have hsum := sum_update_pair i fun x => bernoulliWeight p x * g x
  have hsum0 := sum_update_pair i fun x =>
    bernoulliWeight p x * g (Function.update x i false)
  have hsum1 := sum_update_pair i fun x =>
    bernoulliWeight p x * g (Function.update x i true)
  have hw (x : Fin n → Bool) :
      bernoulliWeight p (Function.update x i false) =
        (1 - p) * ∏ j ∈ univ.erase i, (if x j then p else 1 - p) ∧
      bernoulliWeight p (Function.update x i true) =
        p * ∏ j ∈ univ.erase i, (if x j then p else 1 - p) := by
    constructor
    · rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
      simp only [Bool.false_eq_true, ite_false]
      congr 1; exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    · rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
      simp only [ite_true]
      congr 1; exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hpt : ∀ x : Fin n → Bool,
      bernoulliWeight p (Function.update x i false) * g (Function.update x i false) +
        bernoulliWeight p (Function.update x i true) * g (Function.update x i true) =
      (1 - p) * (bernoulliWeight p (Function.update x i false) *
          g (Function.update (Function.update x i false) i false) +
        bernoulliWeight p (Function.update x i true) *
          g (Function.update (Function.update x i true) i false)) +
      p * (bernoulliWeight p (Function.update x i false) *
          g (Function.update (Function.update x i false) i true) +
        bernoulliWeight p (Function.update x i true) *
          g (Function.update (Function.update x i true) i true)) := fun x => by
    rw [(hw x).1, (hw x).2]
    simp only [Function.update_idem]
    ring
  have hcomb : ∑ x : Fin n → Bool,
      (bernoulliWeight p (Function.update x i false) * g (Function.update x i false) +
        bernoulliWeight p (Function.update x i true) * g (Function.update x i true)) =
      (1 - p) * ∑ x : Fin n → Bool,
        (bernoulliWeight p (Function.update x i false) *
            g (Function.update (Function.update x i false) i false) +
          bernoulliWeight p (Function.update x i true) *
            g (Function.update (Function.update x i true) i false)) +
      p * ∑ x : Fin n → Bool,
        (bernoulliWeight p (Function.update x i false) *
            g (Function.update (Function.update x i false) i true) +
          bernoulliWeight p (Function.update x i true) *
            g (Function.update (Function.update x i true) i true)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => hpt x
  rw [hsum, hsum0, hsum1] at hcomb
  simp only [g] at hcomb
  linarith

/-- Pointwise monotonicity of `biasedProb` in the Boolean function. -/
private theorem biasedProb_le_biasedProb {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hfg : ∀ x, f x ≤ g x) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    biasedProb f p ≤ biasedProb g p := by
  simp only [biasedProb_eq_bernoulliAverage]
  refine bernoulliAverage_mono hp0 hp1 fun x => ?_
  have h := hfg x
  cases hf : f x <;> cases hg : g x
  · simp
  · simp
  · rw [hf, hg] at h; exact absurd h (by decide)
  · simp

/-- `pivotalProb f i p` is continuous in `p`. -/
private theorem pivotalProb_continuous {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    Continuous (pivotalProb f i) := by
  have hEq : pivotalProb f i = fun p =>
      ∑ S ∈ boundary f i, p ^ S.card * (1 - p) ^ (n - 1 - S.card) :=
    funext fun p => pivotalProb_eq_sum_boundary f i p
  rw [hEq]
  fun_prop

/-- `pivotalProb f i p ≥ 0` for `p ∈ [0, 1]`. -/
private theorem pivotalProb_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ pivotalProb f i p := by
  rw [pivotalProb_eq_bernoulliAverage]
  simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0 hp1
    (f := fun _ => (0 : ℝ)) fun _ => by split_ifs <;> norm_num

/-! ### Theorem 12: Kalai's sharp threshold theorem -/

/-- **Theorem 12 (Kalai's sharp threshold theorem, Section 3).**
For any `a > 0`, `ε ∈ (0, 1 / 2)`, and `γ > 0`, there exists `δ > 0` such that every non-constant
monotone Boolean function `f : (Fin n → Bool) → Bool` with `a ≤ p_c(f) ≤ 1 - a` and
`Φ_f(i) ≤ δ` for all `i` satisfies `T_ε(f) ≤ γ`. -/
theorem theorem12_kalai {a ε γ : ℝ} (ha : 0 < a) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hγ : 0 < γ) :
    ∃ δ > 0, ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      Monotone f → (∃ x y, f x ≠ f y) →
      a ≤ criticalProb f → criticalProb f ≤ 1 - a →
      (∀ i : Fin n, shapleyValue f i ≤ δ) →
      thresholdInterval f ε ≤ γ := by
  -- Choose universal constants `c_min`, `η`, `M`, `δ` depending only on `a`, `ε`, `γ`.
  let c_min : ℝ := min γ (a / 2)
  have hc_min_pos : 0 < c_min := lt_min hγ (by linarith)
  let B : ℝ := 4 * c_min * ε * (1 - ε)
  have hB_pos : 0 < B := by
    have : 0 < 1 - ε := by linarith
    positivity
  let K : ℝ := 4 * Real.log (32 / a) + 1
  -- Note `K > 0` whenever `a ≤ 1 / 2` (and if `a > 1 / 2`, hypothesis `a ≤ pc ≤ 1 - a` is vacuous).
  by_cases ha_half : a ≤ 1 / 2
  · have h32a : 1 < 32 / a := by
      rw [one_lt_div ha]; linarith
    have hlog32a_pos : 0 < Real.log (32 / a) := Real.log_pos h32a
    have hK_pos : 0 < K := by dsimp only [K]; linarith
    let η : ℝ := min (1 / 2) (min ((B / 4) ^ 4) (Real.exp (-(2 * K / B))))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (Real.exp_pos _))
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη_lt1 : η < 1 := hη_le_half.trans_lt (by norm_num)
    have hη_le_B4 : η ≤ (B / 4) ^ 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_exp : η ≤ Real.exp (-(2 * K / B)) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / (a * η))
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < 4 / (a * η) := by positivity
      exact_mod_cast this.trans hM
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
    let δ : ℝ := (c_min / (M : ℝ)) * (a * η / 4) / 2
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun {n} f hf hnc hpc_lo hpc_hi hShap => ?_⟩
    by_contra hT
    push Not at hT
    set p1 := invBiasedProb f ε
    set p2 := invBiasedProb f (1 - ε)
    set pc := criticalProb f
    have hp1_spec := invBiasedProb_spec hf hnc (show ε ∈ Set.Icc 0 1 by constructor <;> linarith)
    have hp2_spec := invBiasedProb_spec hf hnc
      (show 1 - ε ∈ Set.Icc 0 1 by constructor <;> linarith)
    have hpc_spec := invBiasedProb_spec hf hnc (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    have hp1_lt_pc : p1 < pc := by
      by_contra h
      have hge := (biasedProb_monoOn hf) hpc_spec.1 hp1_spec.1 (not_lt.1 h)
      rw [hp1_spec.2, hpc_spec.2] at hge; linarith
    have hpc_lt_p2 : pc < p2 := by
      by_contra h
      have hge := (biasedProb_monoOn hf) hp2_spec.1 hpc_spec.1 (not_lt.1 h)
      rw [hp2_spec.2, hpc_spec.2] at hge; linarith
    -- Restrict `[p1, p2]` to `[u0, v0] = [max p1 (a/2), min p2 (1 - a/2)]`.
    let u0 : ℝ := max p1 (a / 2)
    let v0 : ℝ := min p2 (1 - a / 2)
    have hLI_ge : c_min ≤ v0 - u0 := by
      have hu_le_pc : u0 ≤ pc := max_le hp1_lt_pc.le (by linarith)
      have hpc_le_v : pc ≤ v0 := le_min hpc_lt_p2.le (by linarith)
      by_cases h1 : p1 ≤ a / 2
      · have : u0 = a / 2 := max_eq_right h1
        have : a / 2 ≤ v0 - u0 := by linarith
        exact (min_le_right γ (a / 2)).trans this
      · by_cases h2 : 1 - a / 2 ≤ p2
        · have : v0 = 1 - a / 2 := min_eq_right h2
          have : a / 2 ≤ v0 - u0 := by linarith
          exact (min_le_right γ (a / 2)).trans this
        · have hu : u0 = p1 := max_eq_left (not_le.1 h1).le
          have hv : v0 = p2 := min_eq_left (not_le.1 h2).le
          have hgap : γ < p2 - p1 := hT
          have : γ ≤ v0 - u0 := by rw [hu, hv]; exact hgap.le
          exact (min_le_left γ (a / 2)).trans this
    set LI := v0 - u0
    have hLI_pos : 0 < LI := hc_min_pos.trans_le hLI_ge
    have hu0_lo : a / 2 ≤ u0 := le_max_right _ _
    have hv0_hi : v0 ≤ 1 - a / 2 := min_le_right _ _
    have hu0_ge_p1 : p1 ≤ u0 := le_max_left _ _
    have hv0_le_p2 : v0 ≤ p2 := min_le_left _ _
    have hu0_nn : 0 ≤ u0 := by linarith
    have hv0_le1 : v0 ≤ 1 := by linarith
    -- Partition `[u0, v0]` into `M` subintervals of length `LI / M`; find one with jump `≤ 1 / M`.
    let t : ℕ → ℝ := fun k => u0 + (k : ℝ) * (LI / (M : ℝ))
    have ht_tele : ∑ k ∈ range M, (biasedProb f (t (k + 1)) - biasedProb f (t k)) =
        biasedProb f v0 - biasedProb f u0 := by
      have hgen : ∀ m : ℕ, ∑ k ∈ range m, (biasedProb f (t (k + 1)) - biasedProb f (t k)) =
          biasedProb f (t m) - biasedProb f (t 0) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, ih]; ring
      rw [hgen M]
      have ht0 : t 0 = u0 := by simp [t]
      have htM : t M = v0 := by simp only [t]; field_simp [hM_posR.ne']; ring
      rw [ht0, htM]
    have hjmp_tot : biasedProb f v0 - biasedProb f u0 ≤ 1 := by
      have h1 := biasedProb_mem_Icc f (by linarith) hv0_le1
      have h2 := biasedProb_mem_Icc f hu0_nn (by linarith)
      linarith [h1.2, h2.1]
    have hex_k : ∃ k ∈ range M, biasedProb f (t (k + 1)) - biasedProb f (t k) ≤ 1 / (M : ℝ) := by
      by_contra h
      push Not at h
      have hgt : ∑ k ∈ range M, (1 / (M : ℝ)) <
          ∑ k ∈ range M, (biasedProb f (t (k + 1)) - biasedProb f (t k)) :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.2 hM_pos.ne') h
      rw [sum_const, card_range, nsmul_eq_mul, ht_tele,
        mul_one_div_cancel hM_posR.ne'] at hgt
      linarith
    obtain ⟨k, hk_mem, hk_jump⟩ := hex_k
    have hk_lt : k < M := mem_range.1 hk_mem
    set u := t k
    set v := t (k + 1)
    have huv_len : v - u = LI / (M : ℝ) := by
      simp only [u, v, t, Nat.cast_add, Nat.cast_one]; ring
    have huv_lt : u < v := by
      have : 0 < LI / (M : ℝ) := div_pos hLI_pos hM_posR
      linarith
    have hu_ge_u0 : u0 ≤ u := by
      simp only [u, t]
      have : 0 ≤ (k : ℝ) * (LI / (M : ℝ)) := by positivity
      linarith
    have hv_le_v0 : v ≤ v0 := by
      simp only [v, t]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt
      have : ((k + 1 : ℕ) : ℝ) * (LI / (M : ℝ)) ≤ (M : ℝ) * (LI / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hk1 (div_pos hLI_pos hM_posR).le
      rw [mul_div_cancel₀ _ hM_posR.ne'] at this
      linarith
    -- Key step: every coordinate has `pivotalProb f i q ≤ η` throughout `[u, v]`.
    have hpiv_small : ∀ q ∈ Set.Icc u v, ∀ i : Fin n, pivotalProb f i q ≤ η := by
      intro q hq i
      by_contra hbig
      push Not at hbig
      -- Show `pivotalProb f i r ≥ a * η / 4` for ALL `r ∈ [u, v]`.
      have hlow_all : ∀ r ∈ Set.Icc u v, a * η / 4 ≤ pivotalProb f i r := fun r hr => by
        let h0 : (Fin n → Bool) → Bool := fun x => f (Function.update x i false)
        let h1 : (Fin n → Bool) → Bool := fun x => f (Function.update x i true)
        have hh0_mono : Monotone h0 := fun x y hxy => hf fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hxy j]
        have hh1_mono : Monotone h1 := fun x y hxy => hf fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, hxy j]
        have hh0_le_f : ∀ x, h0 x ≤ f x := fun x => hf fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hf_le_h1 : ∀ x, f x ≤ h1 x := fun x => hf fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        have hqIcc : q ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
        have hrIcc : r ∈ Set.Icc 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have h1M_le : 1 / (M : ℝ) ≤ a * η / 4 := by
          have : 4 / (a * η) < (M : ℝ) := hM
          rw [div_lt_iff₀ (by positivity)] at this
          rw [div_le_div_iff₀ hM_posR (by norm_num)]
          linarith
        have hcond_q : biasedProb f q = (1 - q) * biasedProb h0 q + q * biasedProb h1 q :=
          biasedProb_eq_cond f i q
        have hpiv_q : pivotalProb f i q = biasedProb h1 q - biasedProb h0 q :=
          pivotalProb_eq_sub_biasedProb hf i q
        have hpiv_r : pivotalProb f i r = biasedProb h1 r - biasedProb h0 r :=
          pivotalProb_eq_sub_biasedProb hf i r
        rcases le_or_gt q r with hqr | hrq
        · have hh1_ge : biasedProb h1 q ≤ biasedProb h1 r :=
            biasedProb_monoOn hh1_mono hqIcc hrIcc hqr
          have hh0_le : biasedProb h0 r ≤ biasedProb f r :=
            biasedProb_le_biasedProb hh0_le_f hrIcc.1 hrIcc.2
          have hdiff_le : biasedProb f r - biasedProb f q ≤ 1 / (M : ℝ) := by
            have ha' := biasedProb_monoOn hf ⟨by linarith, by linarith⟩ hqIcc hq.1
            have hb' := biasedProb_monoOn hf hrIcc ⟨by linarith, by linarith⟩ hr.2
            linarith
          have h1mq : a / 2 ≤ 1 - q := by linarith [hq.2]
          have hq_id : biasedProb h1 q = biasedProb f q + (1 - q) * pivotalProb f i q := by
            linear_combination -hcond_q - (1 - q) * hpiv_q
          have hprod : a * η / 2 ≤ (1 - q) * pivotalProb f i q := by
            calc a * η / 2 = (a / 2) * η := by ring
              _ ≤ (1 - q) * pivotalProb f i q :=
                mul_le_mul h1mq hbig.le hη_pos.le (by linarith)
          linarith
        · have hh0_le : biasedProb h0 r ≤ biasedProb h0 q :=
            biasedProb_monoOn hh0_mono hrIcc hqIcc hrq.le
          have hh1_ge : biasedProb f r ≤ biasedProb h1 r :=
            biasedProb_le_biasedProb hf_le_h1 hrIcc.1 hrIcc.2
          have hdiff_le : biasedProb f q - biasedProb f r ≤ 1 / (M : ℝ) := by
            have ha' := biasedProb_monoOn hf ⟨by linarith, by linarith⟩ hrIcc hr.1
            have hb' := biasedProb_monoOn hf hqIcc ⟨by linarith, by linarith⟩ hq.2
            linarith
          have hq_lo : a / 2 ≤ q := by linarith [hq.1]
          have hq_id : biasedProb h0 q = biasedProb f q - q * pivotalProb f i q := by
            linear_combination -hcond_q + q * hpiv_q
          have hprod : a * η / 2 ≤ q * pivotalProb f i q := by
            calc a * η / 2 = (a / 2) * η := by ring
              _ ≤ q * pivotalProb f i q :=
                mul_le_mul hq_lo hbig.le hη_pos.le (by linarith)
          linarith
      -- Integrate `pivotalProb f i` over `[u, v] ⊆ [0, 1]` to contradict `shapleyValue f i ≤ δ`.
      have hShap_eq := shapleyValue_eq_integral_pivotal f i
      have hcont := pivotalProb_continuous f i
      have hint_0u : IntervalIntegrable (pivotalProb f i) volume 0 u := hcont.intervalIntegrable 0 u
      have hint_uv : IntervalIntegrable (pivotalProb f i) volume u v := hcont.intervalIntegrable u v
      have hint_v1 : IntervalIntegrable (pivotalProb f i) volume v 1 := hcont.intervalIntegrable v 1
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hint_0u hint_uv).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 v) hint_v1).symm
      have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..u, pivotalProb f i x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx =>
          pivotalProb_nonneg f i hx.1 (hx.2.trans (by linarith))
      have hnn2 : 0 ≤ ∫ x in v..(1 : ℝ), pivotalProb f i x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx =>
          pivotalProb_nonneg f i ((by linarith : 0 ≤ v).trans hx.1) hx.2
      have hmid : (v - u) * (a * η / 4) ≤ ∫ x in u..v, pivotalProb f i x := by
        have hconst_int : ∫ _x in u..v, (a * η / 4) = (v - u) * (a * η / 4) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst_int]
        exact intervalIntegral.integral_mono_on huv_lt.le
          (intervalIntegrable_const) hint_uv hlow_all
      have hge_2δ : 2 * δ ≤ shapleyValue f i := by
        have h1 : (c_min / (M : ℝ)) * (a * η / 4) ≤ (v - u) * (a * η / 4) := by
          rw [huv_len]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hLI_ge hM_posR.le) (by positivity)
        have h2 : 2 * δ = (c_min / (M : ℝ)) * (a * η / 4) := by simp only [δ]; ring
        linarith [hShap_eq, hsplit1, hsplit2, hnn1, hnn2, hmid]
      linarith [hShap i]
    -- Apply Mean Value Theorem on `[u, v]` and `talagrand_bernoulli` at the intermediate point `q`.
    obtain ⟨q, hq_Ioo, hq_slope⟩ := exists_hasDerivAt_eq_slope (biasedProb f)
      (fun p => ∑ i : Fin n, pivotalProb f i p) huv_lt
      (biasedProb_continuous f).continuousOn
      (fun p _ => biasedProb_hasDerivAt hf p)
    have hq_Icc : q ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hq_Ioo
    have hq_lo : a / 2 ≤ q := by linarith [hq_Icc.1]
    have hq_hi : q ≤ 1 - a / 2 := by linarith [hq_Icc.2]
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have htal := talagrand_bernoulli hf hq0 hq1 hη_pos hη_lt1 (hpiv_small q hq_Icc)
    dsimp only at htal
    -- Lower bound LHS: `P_q(f)(1 - P_q(f)) ≥ ε(1 - ε)`.
    have hPq_lo : ε ≤ biasedProb f q := by
      have h1 := biasedProb_monoOn hf hp1_spec.1 ⟨hq0.le, hq1.le⟩ (by linarith [hq_Icc.1])
      rwa [hp1_spec.2] at h1
    have hPq_hi : biasedProb f q ≤ 1 - ε := by
      have h1 := biasedProb_monoOn hf ⟨hq0.le, hq1.le⟩ hp2_spec.1 (by linarith [hq_Icc.2])
      rwa [hp2_spec.2] at h1
    have hvar_lo : ε * (1 - ε) ≤ biasedProb f q * (1 - biasedProb f q) := by
      nlinarith only [hPq_lo, hPq_hi]
    -- Upper bound coefficient in `talagrand_bernoulli` by `B / 4 = c_min * ε * (1 - ε)`.
    set ρ := Real.sqrt (Real.sqrt (q * (1 - q))) / 4
    have hqprod_lo : a ^ 2 / 4 ≤ q * (1 - q) := by nlinarith only [hq_lo, hq_hi, ha]
    have hqprod_hi : q * (1 - q) ≤ 1 / 4 := by nlinarith only [sq_nonneg (q - 1 / 2)]
    have hρ2_ge : a / 32 ≤ ρ ^ 2 := by
      have hs1 : a / 2 ≤ Real.sqrt (q * (1 - q)) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ a / 2 by linarith)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsq : ρ ^ 2 = Real.sqrt (q * (1 - q)) / 16 := by
        simp only [ρ, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
      rw [hsq]; linarith
    have hρ2_pos : 0 < ρ ^ 2 := by positivity
    have hinv_ρ2 : 1 / ρ ^ 2 ≤ 32 / a := by
      rw [div_le_div_iff₀ hρ2_pos ha]; linarith
    have hlog_ρ : Real.log (1 / ρ ^ 2) ≤ Real.log (32 / a) :=
      Real.log_le_log (by positivity) hinv_ρ2
    have hlog_η_ge : 2 * K / B ≤ Real.log (1 / η) := by
      have h1 : Real.log η ≤ -(2 * K / B) := by
        have := Real.log_le_log hη_pos hη_le_exp
        rwa [Real.log_exp] at this
      rw [one_div, Real.log_inv]; linarith
    have hlog_η_pos : 0 < Real.log (1 / η) := lt_of_lt_of_le (by positivity) hlog_η_ge
    have hterm1_lt : 4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) < B / 2 := by
      have hnum : 4 * Real.log (1 / ρ ^ 2) < K := by dsimp only [K]; linarith
      rw [div_lt_iff₀ hlog_η_pos]
      have : K ≤ (B / 2) * Real.log (1 / η) := by
        have := mul_le_mul_of_nonneg_left hlog_η_ge (show 0 ≤ B / 2 by positivity)
        have heq : B / 2 * (2 * K / B) = K := by field_simp [hB_pos.ne']
        linarith
      linarith
    have hterm2_lt : Real.sqrt (Real.sqrt η) < B / 2 := by
      have h1 : Real.sqrt η ≤ (B / 4) ^ 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (B / 4) ^ 2)]
        exact Real.sqrt_le_sqrt (by linarith [hη_le_B4])
      have h2 : Real.sqrt (Real.sqrt η) ≤ B / 4 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ B / 4)]
        exact Real.sqrt_le_sqrt h1
      linarith
    have hcoef_lt : q * (1 - q) *
        (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) <
        c_min * ε * (1 - ε) := by
      have hsum_lt : 4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η) < B := by
        linarith
      have hsum_pos :
          0 < 4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η) := by
        have hρ_lt1 : ρ < 1 := by
          have hs1 : Real.sqrt (q * (1 - q)) ≤ 1 :=
            Real.sqrt_le_one.2 (by linarith only [hqprod_hi])
          have hs2 : Real.sqrt (Real.sqrt (q * (1 - q))) ≤ 1 := Real.sqrt_le_one.2 hs1
          dsimp only [ρ]; linarith only [hs2]
        have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
        have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith only [hρ_nn, hρ_lt1]
        have h1 : 0 < Real.log (1 / ρ ^ 2) := Real.log_pos (one_lt_one_div hρ2_pos hρ2_lt1)
        exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) h1) hlog_η_pos)
          (Real.sqrt_nonneg _)
      have hprod_lt : q * (1 - q) *
          (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) <
          (1 / 4) * B := by
        calc q * (1 - q) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η))
            ≤ (1 / 4) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) :=
              mul_le_mul_of_nonneg_right hqprod_hi hsum_pos.le
          _ < (1 / 4) * B := mul_lt_mul_of_pos_left hsum_lt (by norm_num)
      have hB4 : (1 / 4) * B = c_min * ε * (1 - ε) := by dsimp only [B]; ring
      linarith only [hprod_lt, hB4]
    -- Deduce `∑ i, pivotalProb f i q > 1 / c_min ≥ 1 / LI`, contradicting `hk_jump`.
    have hsum_piv_nn : 0 ≤ ∑ i : Fin n, pivotalProb f i q :=
      sum_nonneg fun i _ => pivotalProb_nonneg f i hq0.le hq1.le
    have hεpos : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith only [hεhalf])
    have hsum_piv_pos : 0 < ∑ i : Fin n, pivotalProb f i q := by
      by_contra h0
      have heq0 : ∑ i : Fin n, pivotalProb f i q = 0 := le_antisymm (not_lt.1 h0) hsum_piv_nn
      rw [heq0, mul_zero] at htal
      linarith only [hεpos, htal, hvar_lo]
    have h1 : ε * (1 - ε) < c_min * ε * (1 - ε) * ∑ i : Fin n, pivotalProb f i q := by
      have hmul := mul_lt_mul_of_pos_right hcoef_lt hsum_piv_pos
      linarith only [htal, hmul, hvar_lo]
    have h2 : 1 < c_min * ∑ i : Fin n, pivotalProb f i q := by
      have h1' : 1 * (ε * (1 - ε)) < (c_min * ∑ i : Fin n, pivotalProb f i q) * (ε * (1 - ε)) := by
        linarith only [h1]
      exact lt_of_mul_lt_mul_right h1' hεpos.le
    have hslope_gt : 1 / LI < ∑ i : Fin n, pivotalProb f i q := by
      rw [div_lt_iff₀ hLI_pos]
      have hle := mul_le_mul_of_nonneg_right hLI_ge hsum_piv_nn
      linarith only [h2, hle]
    rw [hq_slope, huv_len, div_div_eq_mul_div, lt_div_iff₀ hLI_pos] at hslope_gt
    have h3 : (1 / LI) * LI < (biasedProb f v - biasedProb f u) * (M : ℝ) := by
      simpa only [mul_comm] using hslope_gt
    rw [one_div_mul_cancel hLI_pos.ne'] at h3
    have h4 : (biasedProb f v - biasedProb f u) * (M : ℝ) ≤ 1 := by
      rw [le_div_iff₀ hM_posR] at hk_jump
      exact hk_jump
    linarith only [h3, h4]
  · -- Vacuous case `a > 1 / 2`: `a ≤ criticalProb f ≤ 1 - a` is impossible.
    refine ⟨1, one_pos, fun f _ _ hlo hhi _ => ?_⟩
    linarith

/-! ### Random minor averaging and Lemma 13 -/

/-- For any Boolean function `f : (Fin n → Bool) → Bool` and any `x : Fin L' → Bool` of Hamming
weight `k`, the uniform average of `f (x ∘ π)` over all maps `π : Fin n → Fin L'` equals
`biasedProb f (k / L')`. -/
private theorem avg_minorOf_eq_biasedProb {n L' : ℕ} (hL' : 0 < L')
    (f : (Fin n → Bool) → Bool) (x : Fin L' → Bool) :
    (∑ π : Fin n → Fin L', bitVal ℝ (f (x ∘ π))) / ((L' : ℝ) ^ n) =
      biasedProb f (((Finset.univ.filter fun j : Fin L' => x j = true).card : ℝ) / (L' : ℝ)) := by
  set k := (Finset.univ.filter fun j : Fin L' => x j = true).card
  set p : ℝ := (k : ℝ) / (L' : ℝ)
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 hL'
  have hfalse : (Finset.univ.filter fun j : Fin L' => x j = false).card = L' - k := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin L' => x j = true)
        (Finset.univ.filter fun j : Fin L' => x j = false) := by
      rw [disjoint_left]; intro j h1 h2
      rw [mem_filter] at h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
    have hunion : (Finset.univ.filter fun j : Fin L' => x j = true) ∪
        (Finset.univ.filter fun j : Fin L' => x j = false) = Finset.univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases x j <;> simp
    have hc := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin] at hc
    omega
  have h1mp : 1 - p = ((L' - k : ℕ) : ℝ) / (L' : ℝ) := by
    have hk_le : k ≤ L' := by
      have := card_filter_le (Finset.univ : Finset (Fin L')) (fun j => x j = true)
      simpa using this
    rw [Nat.cast_sub hk_le, sub_div, div_self hL'_pos.ne']
  -- Partition `π : Fin n → Fin L'` by the induced vector `y = x ∘ π : Fin n → Bool`.
  have hfib : ∑ π : Fin n → Fin L', bitVal ℝ (f (x ∘ π)) =
      ∑ y : Fin n → Bool,
        ((Finset.univ.filter fun π : Fin n → Fin L' => x ∘ π = y).card : ℝ) *
          bitVal ℝ (f y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π => x ∘ π) (t := Finset.univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun π hπ => by rw [(mem_filter.1 hπ).2], sum_const, nsmul_eq_mul]
  -- Count `|{π | x ∘ π = y}| = ∏ i, |{j | x j = y i}|`.
  have hcount : ∀ y : Fin n → Bool,
      ((Finset.univ.filter fun π : Fin n → Fin L' => x ∘ π = y).card : ℝ) =
        (L' : ℝ) ^ n * bernoulliWeight p y := fun y => by
    let F (i : Fin n) : Finset (Fin L') := Finset.univ.filter fun j => x j = y i
    have hEq : (Finset.univ.filter fun π : Fin n → Fin L' => x ∘ π = y) =
        Fintype.piFinset F := by
      ext π
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, F, funext_iff,
        Function.comp_apply]
    rw [hEq, Fintype.card_piFinset, Nat.cast_prod]
    have hprod_L : (L' : ℝ) ^ n = ∏ _i : Fin n, (L' : ℝ) := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [hprod_L, bernoulliWeight, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hyi : y i
    · simp only [F, hyi, Bool.false_eq_true, ite_false, hfalse, h1mp]
      field_simp [hL'_pos.ne']
    · simp only [F, hyi, ite_true, p]
      field_simp [hL'_pos.ne']
      rfl
  rw [hfib]
  simp_rw [hcount, mul_assoc, ← mul_sum]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n hL'_pos.ne')]
  rfl

/-- Boolean dual `f†(x) = !(f (fun i => !(x i)))`. -/
private def boolDual {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => !(f fun i => !(x i))

private theorem monotone_boolDual {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Monotone (boolDual f) := fun x y hxy => by
  have hneg : (fun i => !(y i)) ≤ (fun i => !(x i)) := fun i => by
    have := hxy i; cases hx : x i <;> cases hy : y i <;> simp_all
  have hle := hf hneg
  simp only [boolDual]
  cases h1 : f (fun i => !(y i)) <;> cases h2 : f (fun i => !(x i)) <;> simp_all

private theorem biasedProb_boolDual {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :
    biasedProb (boolDual f) p = 1 - biasedProb f (1 - p) := by
  simp only [biasedProb_eq_bernoulliAverage]
  have h1 := bernoulliAverage_one_sub p (fun x : Fin n → Bool => bitVal ℝ (f x))
  rw [h1]
  have hpt : (fun x : Fin n → Bool => bitVal ℝ (boolDual f x)) =
      fun x => 1 - bitVal ℝ (f fun i => !(x i)) := by
    funext x; simp only [boolDual]; cases f (fun i => !(x i)) <;> simp
  rw [hpt, bernoulliAverage_sub, bernoulliAverage_const]

/-- Case 1 of Lemma 13: if `p_c(f) < 1 / L^3` (for `L ≥ 2`), then `thresholdFn L 1` (the `L`-ary
OR function) is a minor of `f`. -/
private theorem threshold_one_minor_of_small_pc {n L : ℕ} (hL : 2 ≤ L)
    {f : (Fin n → Bool) → Bool} (hf : Monotone f) (hnc : ∃ x y, f x ≠ f y)
    (hpc : criticalProb f < 1 / (L : ℝ) ^ 3) :
    IsMinor f (thresholdFn L 1) := by
  have hL_pos : 0 < L := by omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
  have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let ν : ℝ := 1 / (2 * (L : ℝ))
  have hν0 : 0 < ν := by positivity
  have hνhalf : ν ≤ 1 / 2 := by
    dsimp only [ν]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpc_le : criticalProb f ≤ 1 / 2 := by
    have hL3 : (2 : ℝ) ≤ (L : ℝ) ^ 3 := by
      have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith
    have : 1 / (L : ℝ) ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hp1_lt_invL : criticalProb f / (2 * ν) ^ 2 < 1 / (L : ℝ) := by
    have heq : (2 * ν) ^ 2 = 1 / (L : ℝ) ^ 2 := by
      dsimp only [ν]; field_simp
    rw [heq, div_div_eq_mul_div, div_one]
    have : criticalProb f * (L : ℝ) ^ 2 < (1 / (L : ℝ) ^ 3) * (L : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hpc (by positivity)
    have hsimp : (1 / (L : ℝ) ^ 3) * (L : ℝ) ^ 2 = 1 / (L : ℝ) := by field_simp
    linarith
  have hp1_le_half : criticalProb f / (2 * ν) ^ 2 ≤ 1 / 2 := by
    have : 1 / (L : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hL_posR (by norm_num)]; linarith
    linarith
  have hL10 := lemma10 hf hnc hν0 hνhalf hpc_le hp1_le_half
  have hP_invL : 1 - ν ≤ biasedProb f (1 / (L : ℝ)) := by
    have hpc_nn : 0 ≤ criticalProb f :=
      (invBiasedProb_spec hf hnc (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)).1.1
    have hp1_Icc : criticalProb f / (2 * ν) ^ 2 ∈ Set.Icc 0 1 :=
      ⟨div_nonneg hpc_nn (sq_nonneg _), hp1_le_half.trans (by norm_num)⟩
    have hinvL_Icc : 1 / (L : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by positivity, by rw [div_le_one hL_posR]; linarith⟩
    exact hL10.trans (biasedProb_monoOn hf hp1_Icc hinvL_Icc hp1_lt_invL.le)
  -- Define unit vectors `e_j : Fin L → Bool` of weight `1`.
  let e : Fin L → (Fin L → Bool) := fun j k => decide (k = j)
  have hbad_avg : (∑ π : Fin n → Fin L,
      ∑ j : Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0) / ((L : ℝ) ^ n) ≤ 1 / 2 := by
    rw [Finset.sum_comm, sum_div]
    have hterm : ∀ j : Fin L,
        (∑ π : Fin n → Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0) / ((L : ℝ) ^ n) ≤ ν := by
      intro j
      have hwt : (Finset.univ.filter fun k : Fin L => e j k = true).card = 1 := by
        have hEq : (Finset.univ.filter fun k : Fin L => e j k = true) = {j} := by
          ext k; simp [e]
        rw [hEq, card_singleton]
      have havg := avg_minorOf_eq_biasedProb hL_pos f (e j)
      rw [hwt, Nat.cast_one] at havg
      have hcomp : (∑ π : Fin n → Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0) =
          (L : ℝ) ^ n - ∑ π : Fin n → Fin L, bitVal ℝ (f (e j ∘ π)) := by
        have hsum_add : (∑ π : Fin n → Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0) +
            ∑ π : Fin n → Fin L, bitVal ℝ (f (e j ∘ π)) = (L : ℝ) ^ n := by
          rw [← sum_add_distrib]
          have h1 : ∀ π : Fin n → Fin L,
              (if f (e j ∘ π) = false then (1 : ℝ) else 0) +
                bitVal ℝ (f (e j ∘ π)) = 1 := fun π => by
            cases f (e j ∘ π) <;> simp
          rw [sum_congr rfl fun π _ => h1 π, sum_const, card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
        linarith
      rw [hcomp, sub_div, div_self (pow_ne_zero n hL_posR.ne'), havg]
      linarith
    calc ∑ j : Fin L, (∑ π : Fin n → Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0) /
            ((L : ℝ) ^ n)
        ≤ ∑ _j : Fin L, ν := sum_le_sum fun j _ => hterm j
      _ = (L : ℝ) * ν := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 2 := by dsimp only [ν]; field_simp [hL_posR.ne']
  -- By averaging, there exists `π : Fin n → Fin L` with 0 failures on all `e_j`.
  have hex_π : ∃ π : Fin n → Fin L, ∀ j : Fin L, f (e j ∘ π) = true := by
    by_contra h
    push Not at h
    have hge1 : ∀ π : Fin n → Fin L,
        (1 : ℝ) ≤ ∑ j : Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0 := fun π => by
      obtain ⟨j, hj⟩ := h π
      have hfj : f (e j ∘ π) = false := Bool.eq_false_of_not_eq_true hj
      calc (1 : ℝ) = if f (e j ∘ π) = false then (1 : ℝ) else 0 := by simp [hfj]
        _ ≤ ∑ j' : Fin L, if f (e j' ∘ π) = false then (1 : ℝ) else 0 :=
            single_le_sum (f := fun j' : Fin L => if f (e j' ∘ π) = false then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (mem_univ j)
    have hsum_ge : (L : ℝ) ^ n ≤ ∑ π : Fin n → Fin L,
        ∑ j : Fin L, if f (e j ∘ π) = false then (1 : ℝ) else 0 := by
      calc (L : ℝ) ^ n = ∑ _π : Fin n → Fin L, (1 : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_pow]
        _ ≤ _ := sum_le_sum fun π _ => hge1 π
    rw [div_le_iff₀ (pow_pos hL_posR n)] at hbad_avg
    linarith [pow_pos hL_posR n]
  obtain ⟨π, hπ⟩ := hex_π
  refine ⟨π, ?_⟩
  funext x
  rw [minorOf_apply, thresholdFn_apply]
  by_cases hx : ∃ j : Fin L, x j = true
  · obtain ⟨j, hj⟩ := hx
    have hcount_ge : 1 ≤ (Finset.univ.filter fun k : Fin L => x k = true).card :=
      card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
    rw [decide_eq_true hcount_ge]
    have hle : e j ∘ π ≤ x ∘ π := fun i => by
      simp only [Function.comp_apply, e]
      by_cases h1 : π i = j
      · subst h1; simp [hj]
      · simp [h1]
    have hf_ge := hf hle
    rw [hπ j] at hf_ge
    cases hval : f (x ∘ π)
    · rw [hval] at hf_ge; exact absurd hf_ge (by decide)
    · rfl
  · push Not at hx
    have hall : x = fun _ => false := funext fun j => Bool.eq_false_of_not_eq_true (hx j)
    subst hall
    have h0 : ¬(1 ≤ (Finset.univ.filter fun k : Fin L => (false : Bool) = true).card) := by simp
    rw [decide_eq_false h0]
    have hf0 := (eval_const_of_monotone_nonconst hf hnc).1
    simpa [Function.comp_def] using hf0.symm

/-- **Lemma 13 (Threshold minor from low Shapley values, Section 3).**
For every `L ≥ 2`, there exists `δ > 0` such that any non-constant monotone Boolean function
`f : (Fin n → Bool) → Bool` with `Φ_f(i) ≤ δ` for all `i` has a threshold minor `Thr_{L', τ}`
with `L' ∈ {L, L + 1}` and `1 ≤ τ ≤ L'`. -/
theorem lemma13_threshold_minor {L : ℕ} (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      Monotone f → (∃ x y, f x ≠ f y) →
      (∀ i : Fin n, shapleyValue f i ≤ δ) →
      ∃ L' τ : ℕ, (L' = L ∨ L' = L + 1) ∧ 1 ≤ τ ∧ τ ≤ L' ∧
        IsMinor f (thresholdFn L' τ) := by
  have hL_pos : 0 < L := by omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
  have hL2R : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let a : ℝ := 1 / (L : ℝ) ^ 3
  let ε : ℝ := 1 / (2 : ℝ) ^ (L + 2)
  let γ : ℝ := 1 / (2 * (L : ℝ) * ((L : ℝ) + 1))
  have ha : 0 < a := by positivity
  have hε0 : 0 < ε := by positivity
  have hεhalf : ε < 1 / 2 := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (L + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hγ : 0 < γ := by positivity
  obtain ⟨δ, hδ_pos, hKalai⟩ := theorem12_kalai ha hε0 hεhalf hγ
  refine ⟨δ, hδ_pos, fun {n} f hf hnc hShap => ?_⟩
  by_cases hcase1 : criticalProb f < a
  · exact ⟨L, 1, Or.inl rfl, le_rfl, by omega, threshold_one_minor_of_small_pc hL hf hnc hcase1⟩
  · by_cases hcase2 : 1 - a < criticalProb f
    · -- Apply Case 1 to the Boolean dual `boolDual f`.
      let g := boolDual f
      have hg_mono : Monotone g := monotone_boolDual hf
      have hg_nc : ∃ x y, g x ≠ g y := by
        obtain ⟨x, y, hxy⟩ := hnc
        refine ⟨fun i => !(x i), fun i => !(y i), ?_⟩
        simp only [g, boolDual, Bool.not_not]
        intro h; exact hxy (by simpa using congrArg Bool.not h)
      have hpc_g : criticalProb g = 1 - criticalProb f := by
        have hpc_spec := invBiasedProb_spec hf hnc (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
        rw [criticalProb_eq_invBiasedProb, criticalProb_eq_invBiasedProb]
        refine invBiasedProb_eq_of_biasedProb_eq hg_mono hg_nc
          ⟨by linarith [hpc_spec.1.2], by linarith [hpc_spec.1.1]⟩ ?_
        rw [biasedProb_boolDual, sub_sub_cancel, hpc_spec.2]
        norm_num
      have hpc_g_lt : criticalProb g < a := by rw [hpc_g]; linarith
      obtain ⟨π, hπ⟩ := threshold_one_minor_of_small_pc hL hg_mono hg_nc hpc_g_lt
      refine ⟨L, L, Or.inl rfl, by omega, le_rfl, π, ?_⟩
      funext x
      have hx := congrFun hπ (fun j => !(x j))
      rw [minorOf_apply, thresholdFn_apply] at hx ⊢
      simp only [g, boolDual, Function.comp_def, Bool.not_not] at hx
      have hnot : f (fun i => x (π i)) =
          !(decide (1 ≤ (Finset.univ.filter fun j : Fin L => (!x j) = true).card)) := by
        have := congrArg Bool.not hx
        simpa only [Bool.not_not] using this.symm
      change decide (L ≤ (Finset.univ.filter fun j : Fin L => x j = true).card) =
        f (fun i => x (π i))
      rw [hnot]
      by_cases hall : ∀ j : Fin L, x j = true
      · have h1 : ¬(1 ≤ (Finset.univ.filter fun j : Fin L => (!x j) = true).card) := by
          simp [hall]
        have h2 : L ≤ (Finset.univ.filter fun j : Fin L => x j = true).card := by
          simp [hall]
        rw [decide_eq_false h1, decide_eq_true h2]; rfl
      · push Not at hall
        obtain ⟨j0, hj0⟩ := hall
        have hj0f : x j0 = false := Bool.eq_false_of_not_eq_true hj0
        have h1 : 1 ≤ (Finset.univ.filter fun j : Fin L => (!x j) = true).card :=
          card_pos.2 ⟨j0, mem_filter.2 ⟨mem_univ j0, by simp [hj0f]⟩⟩
        have h2 : (Finset.univ.filter fun j : Fin L => x j = true).card < L := by
          have hsub : (Finset.univ.filter fun j : Fin L => x j = true) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨subset_univ _, fun heq => ?_⟩
            have : j0 ∈ Finset.univ.filter fun j : Fin L => x j = true := by
              rw [heq]; exact mem_univ j0
            exact hj0 (mem_filter.1 this).2
          simpa using card_lt_card hsub
        rw [decide_eq_true h1, decide_eq_false (not_le.2 h2)]; rfl
    · -- Case 3: `a ≤ criticalProb f ≤ 1 - a`. Apply Theorem 12.
      have hT : thresholdInterval f ε ≤ γ :=
        hKalai f hf hnc (not_lt.1 hcase1) (not_lt.1 hcase2) hShap
      set p1 := invBiasedProb f ε
      set p2 := invBiasedProb f (1 - ε)
      have hp1_spec := invBiasedProb_spec hf hnc (show ε ∈ Set.Icc 0 1 by constructor <;> linarith)
      have hp2_spec := invBiasedProb_spec hf hnc
        (show 1 - ε ∈ Set.Icc 0 1 by constructor <;> linarith)
      have hp1_lt_p2 : p1 < p2 := by
        by_contra h
        have := biasedProb_monoOn hf hp2_spec.1 hp1_spec.1 (not_lt.1 h)
        rw [hp1_spec.2, hp2_spec.2] at this; linarith
      have hp1_lt1 : p1 < 1 := hp1_lt_p2.trans_le hp2_spec.1.2
      -- Find `L' ∈ {L, L + 1}` and `τ ∈ {1, ..., L'}` with `(τ - 1)/L' ≤ p1` and `p2 ≤ τ/L'`.
      have hex_pair : ∃ L' τ : ℕ, (L' = L ∨ L' = L + 1) ∧ 1 ≤ τ ∧ τ ≤ L' ∧
          ((τ - 1 : ℕ) : ℝ) / (L' : ℝ) ≤ p1 ∧ p2 ≤ (τ : ℝ) / (L' : ℝ) := by
        let k : ℕ := Nat.floor (p1 * (L : ℝ))
        have hk_le : (k : ℝ) ≤ p1 * (L : ℝ) := Nat.floor_le (mul_nonneg hp1_spec.1.1 hL_posR.le)
        have hk_lt : p1 * (L : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_lt_L : k < L := by
          have : (k : ℝ) < (L : ℝ) := hk_le.trans_lt (by nlinarith)
          exact_mod_cast this
        by_cases hfit : p2 ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ)
        · refine ⟨L, k + 1, Or.inl rfl, by omega, by omega, ?_, hfit⟩
          simp only [Nat.add_sub_cancel]
          rwa [div_le_iff₀ hL_posR]
        · push Not at hfit
          have hk1_lt_L : k + 1 < L := by
            have : ((k + 1 : ℕ) : ℝ) / (L : ℝ) < 1 := hfit.trans_le hp2_spec.1.2
            rw [div_lt_one hL_posR] at this
            exact_mod_cast this
          have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
          refine ⟨L + 1, k + 2, Or.inr rfl, by omega, by omega, ?_, ?_⟩
          · -- `(k + 1) / (L + 1) ≤ p1`.
            have hT' : p2 - p1 ≤ γ := hT
            have h1 : ((k + 1 : ℕ) : ℝ) / (L : ℝ) - γ < p1 := by linarith
            have h2 : ((k + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
                ((k + 1 : ℕ) : ℝ) / (L : ℝ) - γ := by
              dsimp only [γ]
              rw [le_sub_iff_add_le, show ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 by push_cast; rfl]
              have hdiff : ((k + 1 : ℕ) : ℝ) / (L : ℝ) - ((k + 1 : ℕ) : ℝ) / ((L : ℝ) + 1) =
                  ((k + 1 : ℕ) : ℝ) / ((L : ℝ) * ((L : ℝ) + 1)) := by
                field_simp; ring
              have hge : 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) ≤
                  ((k + 1 : ℕ) : ℝ) / ((L : ℝ) * ((L : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 1 ≤ k + 1)
                have hprod : (0 : ℝ) < (L : ℝ) * ((L : ℝ) + 1) := by positivity
                nlinarith
              linarith
            have hsub : k + 2 - 1 = k + 1 := by omega
            rw [hsub]; linarith
          · -- `p2 ≤ (k + 2) / (L + 1)`.
            have hT' : p2 - p1 ≤ γ := hT
            have h1 : p2 ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ) + γ := by
              have hp1_lt_k1 : p1 < ((k + 1 : ℕ) : ℝ) / (L : ℝ) := by
                rw [lt_div_iff₀ hL_posR]; push_cast; linarith
              linarith
            have h2 : ((k + 1 : ℕ) : ℝ) / (L : ℝ) + γ ≤
                ((k + 2 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) := by
              dsimp only [γ]
              rw [show ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 by push_cast; rfl]
              have hdiff : ((k + 2 : ℕ) : ℝ) / ((L : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) / (L : ℝ) =
                  ((L : ℝ) - ((k + 1 : ℕ) : ℝ)) / ((L : ℝ) * ((L : ℝ) + 1)) := by
                push_cast; field_simp; ring
              have hLk : (1 : ℝ) ≤ (L : ℝ) - ((k + 1 : ℕ) : ℝ) := by
                have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk1_lt_L
                linarith
              have hge : 1 / (2 * (L : ℝ) * ((L : ℝ) + 1)) ≤
                  ((L : ℝ) - ((k + 1 : ℕ) : ℝ)) / ((L : ℝ) * ((L : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hprod : (0 : ℝ) < (L : ℝ) * ((L : ℝ) + 1) := by positivity
                nlinarith
              linarith
            linarith
      obtain ⟨L', τ, hL'_or, hτ1, hτL', hlo, hhi⟩ := hex_pair
      have hL'_pos : 0 < L' := by rcases hL'_or with rfl | rfl <;> omega
      have hL'_posR : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 hL'_pos
      -- Union bound over all `2^{L'}` Boolean inputs `x : Fin L' → Bool`.
      have hbad_avg : (∑ π : Fin n → Fin L',
          ∑ x : Fin L' → Bool, if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) /
          ((L' : ℝ) ^ n) ≤ 1 / 2 := by
        rw [Finset.sum_comm, sum_div]
        have hterm : ∀ x : Fin L' → Bool,
            (∑ π : Fin n → Fin L', if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) /
              ((L' : ℝ) ^ n) ≤ ε := fun x => by
          set w := (Finset.univ.filter fun j : Fin L' => x j = true).card
          have hw_le : w ≤ L' := by
            have := card_filter_le (Finset.univ : Finset (Fin L')) (fun j => x j = true)
            simpa using this
          have havg := avg_minorOf_eq_biasedProb hL'_pos f x
          have hqIcc : (w : ℝ) / (L' : ℝ) ∈ Set.Icc 0 1 :=
            ⟨by positivity, by rw [div_le_one hL'_posR]; exact_mod_cast hw_le⟩
          by_cases hw : τ ≤ w
          · have hthr : thresholdFn L' τ x = true := by
              rw [thresholdFn_apply]
              exact decide_eq_true hw
            have hcomp : (∑ π : Fin n → Fin L',
                  if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) =
                (L' : ℝ) ^ n - ∑ π : Fin n → Fin L', bitVal ℝ (f (x ∘ π)) := by
              have hadd : (∑ π : Fin n → Fin L',
                    if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) +
                  ∑ π : Fin n → Fin L', bitVal ℝ (f (x ∘ π)) = (L' : ℝ) ^ n := by
                rw [← sum_add_distrib]
                have hpt : ∀ π : Fin n → Fin L',
                    (if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) +
                      bitVal ℝ (f (x ∘ π)) = 1 := fun π => by
                  rw [hthr]; cases f (x ∘ π) <;> simp
                rw [sum_congr rfl fun π _ => hpt π, sum_const, card_univ, Fintype.card_fun,
                  Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
              linarith
            rw [hcomp, sub_div, div_self (pow_ne_zero n hL'_posR.ne'), havg]
            have hge_p2 : p2 ≤ (w : ℝ) / (L' : ℝ) :=
              hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hw) hL'_posR.le)
            have hP := biasedProb_monoOn hf hp2_spec.1 hqIcc hge_p2
            rw [hp2_spec.2] at hP
            linarith
          · have hthr : thresholdFn L' τ x = false := by
              rw [thresholdFn_apply]
              exact decide_eq_false hw
            have hcomp : (∑ π : Fin n → Fin L',
                  if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) =
                ∑ π : Fin n → Fin L', bitVal ℝ (f (x ∘ π)) := by
              refine sum_congr rfl fun π _ => ?_
              rw [hthr]; cases f (x ∘ π) <;> simp
            rw [hcomp, havg]
            have hw_le_sub : w ≤ τ - 1 := by omega
            have hle_p1 : (w : ℝ) / (L' : ℝ) ≤ p1 :=
              (div_le_div_of_nonneg_right (by exact_mod_cast hw_le_sub) hL'_posR.le).trans hlo
            have hP := biasedProb_monoOn hf hqIcc hp1_spec.1 hle_p1
            rwa [hp1_spec.2] at hP
        have hcard_x : ((Finset.univ : Finset (Fin L' → Bool)).card : ℝ) = (2 : ℝ) ^ L' := by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]
        calc ∑ x : Fin L' → Bool,
              (∑ π : Fin n → Fin L', if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0) /
                ((L' : ℝ) ^ n)
            ≤ ∑ _x : Fin L' → Bool, ε := sum_le_sum fun x _ => hterm x
          _ = (2 : ℝ) ^ L' * ε := by rw [sum_const, nsmul_eq_mul, hcard_x]
          _ ≤ (2 : ℝ) ^ (L + 1) * ε := by
              have hL'_le : L' ≤ L + 1 := by rcases hL'_or with rfl | rfl <;> omega
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL'_le) hε0.le
          _ = 1 / 2 := by
              dsimp only [ε]
              have hpow : (2 : ℝ) ^ (L + 2) = (2 : ℝ) ^ (L + 1) * 2 := by
                rw [show L + 2 = (L + 1) + 1 by omega, pow_succ]
              rw [hpow]
              field_simp
      -- Conclude existence of `π` with 0 disagreements.
      have hex_π : ∃ π : Fin n → Fin L', ∀ x : Fin L' → Bool, f (x ∘ π) = thresholdFn L' τ x := by
        by_contra h
        push Not at h
        have hge1 : ∀ π : Fin n → Fin L',
            (1 : ℝ) ≤ ∑ x : Fin L' → Bool,
              if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0 := fun π => by
          obtain ⟨x, hx⟩ := h π
          calc (1 : ℝ) = if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0 := by simp [hx]
            _ ≤ ∑ x' : Fin L' → Bool, if f (x' ∘ π) ≠ thresholdFn L' τ x' then (1 : ℝ) else 0 :=
                single_le_sum (f := fun x' : Fin L' → Bool =>
                    if f (x' ∘ π) ≠ thresholdFn L' τ x' then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (mem_univ x)
        have hsum_ge : (L' : ℝ) ^ n ≤ ∑ π : Fin n → Fin L',
            ∑ x : Fin L' → Bool, if f (x ∘ π) ≠ thresholdFn L' τ x then (1 : ℝ) else 0 := by
          calc (L' : ℝ) ^ n = ∑ _π : Fin n → Fin L', (1 : ℝ) := by
                rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, Nat.cast_pow]
            _ ≤ _ := sum_le_sum fun π _ => hge1 π
        rw [div_le_iff₀ (pow_pos hL'_posR n)] at hbad_avg
        linarith [pow_pos hL'_posR n]
      obtain ⟨π, hπ⟩ := hex_π
      exact ⟨L', τ, hL'_or, hτ1, hτL', π, funext fun x => (hπ x).symm⟩

/-! ### Equivalence between arbitrarily low Shapley polymorphisms and threshold polymorphisms -/

/-- A Boolean ordered PCSP template `Γ` has polymorphisms with arbitrarily small maximum Shapley
value iff it has threshold polymorphisms `Thr_{L, τ}` (with `0 ≤ τ ≤ L + 1`, where `τ = 0` is
constant `true` and `τ = L + 1` is constant `false`) of arbitrarily large arity `L`. -/
theorem lowShapley_iff_threshold_polymorphisms {Rel : Type} {Γ : BooleanPCSPTemplate Rel}
    (hord : Γ.IsOrdered) :
    (∀ ε > 0, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      Γ.IsPolymorphism f ∧ ∀ i : Fin n, shapleyValue f i ≤ ε) ↔
    (∀ L₀ : ℕ, ∃ L τ : ℕ, L₀ ≤ L ∧ τ ≤ L + 1 ∧
      Γ.IsPolymorphism (thresholdFn L τ)) := by
  constructor
  · intro hlow L₀
    let L := max L₀ 2
    have hL2 : 2 ≤ L := le_max_right L₀ 2
    obtain ⟨δ, hδ_pos, hL13⟩ := lemma13_threshold_minor hL2
    obtain ⟨n, f, hf_poly, hf_shap⟩ := hlow δ hδ_pos
    have hf_mono : Monotone f := Γ.monotone_of_isPolymorphism hord hf_poly
    by_cases hnc : ∃ x y, f x ≠ f y
    · obtain ⟨L', τ, hL'_or, _, hτL', π, hπ⟩ := hL13 f hf_mono hnc hf_shap
      refine ⟨L', τ, ?_, by omega, hπ ▸ Γ.isPolymorphism_minorOf hf_poly π⟩
      rcases hL'_or with rfl | rfl <;> omega
    · push Not at hnc
      -- Constant polymorphism `f`: `f` has `thresholdFn L 0` (if `true`) or `thresholdFn L (L + 1)`
      -- (if `false`) as a minor via any map `π : Fin n → Fin L`.
      let π : Fin n → Fin L := fun _ => ⟨0, by omega⟩
      cases hc : f (fun _ => false)
      · refine ⟨L, L + 1, le_max_left L₀ 2, le_rfl, ?_⟩
        have heq : thresholdFn L (L + 1) = minorOf f π := by
          funext x
          rw [minorOf_apply, thresholdFn_apply]
          have hcard_le : (Finset.univ.filter fun j : Fin L => x j = true).card ≤ L := by
            have := card_filter_le (Finset.univ : Finset (Fin L)) (fun j => x j = true)
            simpa using this
          rw [decide_eq_false (by omega), hnc (x ∘ π) (fun _ => false), hc]
        exact heq ▸ Γ.isPolymorphism_minorOf hf_poly π
      · refine ⟨L, 0, le_max_left L₀ 2, Nat.zero_le _, ?_⟩
        have heq : thresholdFn L 0 = minorOf f π := by
          funext x
          rw [minorOf_apply, thresholdFn_apply]
          simp only [Nat.zero_le, decide_true]
          rw [hnc (x ∘ π) (fun _ => false), hc]
        exact heq ▸ Γ.isPolymorphism_minorOf hf_poly π
  · intro hthr ε hε
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
    have hL_pos : 0 < L := by
      have : (0 : ℝ) < 1 / ε := by positivity
      exact_mod_cast this.trans hL
    obtain ⟨L', τ, hLL', _, hpoly⟩ := hthr L
    have hL'_pos : 0 < L' := lt_of_lt_of_le hL_pos hLL'
    refine ⟨L', thresholdFn L' τ, hpoly, fun i => ?_⟩
    have hle := shapleyValue_thresholdFn_le L' τ i
    have hL'_gt : 1 / ε < (L' : ℝ) := hL.trans_le (by exact_mod_cast hLL')
    have hinv_le : 1 / (L' : ℝ) ≤ ε := by
      rw [div_le_iff₀ (Nat.cast_pos.2 hL'_pos)]
      rw [div_lt_iff₀ hε] at hL'_gt
      linarith
    exact hle.trans hinv_le

end

end Papers.lipics_icalp_2021_37
