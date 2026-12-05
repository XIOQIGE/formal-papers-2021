module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_10976.CantorSet
public import Papers.arxiv_2104_10976.GammaDensity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Relative Areas and Gamma-Integral Bounds for Cantor Sets

This module formalizes the relative-area machinery and Gamma-density integral bounds for Helge
Knutsen, "Daubechies' time-frequency localization operator on Cantor type sets II"
(`arXiv:2104.10976`), entirely under standard Lean axioms:

1. Relative areas $\mathcal{A}_{k, M, A}(s, T)$ and the canonical zero-order relative area
   $\mathcal{A}_\theta(T) = (1 - e^{-\theta T}) / (1 - e^{-T})$, together with monotonicity in
   both $\theta$ and $T$.
2. Monotonicity of canonical relative areas in the order $k$ and comparison against arbitrary
   alphabets for $s \ge k$.
3. Exact recursions, radius monotonicity, shifted-iterate inequalities, weak-subadditivity tail
   and reflection estimates, and the factor-2 Gamma-integral bound for both fixed and nested
   indexed generalized Cantor sets.
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Relative Area Definitions and Basic Identities -/

/-- The relative area `A_{k, M, A}(s, T)` measuring the local effect of one Cantor refinement
step on the `k`-th Gamma density integral over `[s, s + T]`. -/
noncomputable def relativeArea (k M : ℕ) (A : Finset ℕ) (s T : ℝ) : ℝ :=
  (∑ a ∈ A, ∫ r in (s + (a : ℝ) * T / (M : ℝ))..(s + ((a : ℝ) + 1) * T / (M : ℝ)),
      gammaDensity k r) /
    (∫ r in s..(s + T), gammaDensity k r)

theorem relativeArea_def :
    relativeArea = fun (k M : ℕ) (A : Finset ℕ) (s T : ℝ) ↦
      (∑ a ∈ A, ∫ r in (s + (a : ℝ) * T / (M : ℝ))..(s + ((a : ℝ) + 1) * T / (M : ℝ)),
          gammaDensity k r) /
        (∫ r in s..(s + T), gammaDensity k r) := by rfl

@[simp]
theorem relativeArea_apply (k M : ℕ) (A : Finset ℕ) (s T : ℝ) :
    relativeArea k M A s T =
      (∑ a ∈ A, ∫ r in (s + (a : ℝ) * T / (M : ℝ))..(s + ((a : ℝ) + 1) * T / (M : ℝ)),
          gammaDensity k r) /
        (∫ r in s..(s + T), gammaDensity k r) := by rfl

/-- The canonical zero-order relative area `A_θ(T) = (1 - exp (-θ * T)) / (1 - exp (-T))`. -/
noncomputable def relativeAreaCanonicalZero (θ T : ℝ) : ℝ :=
  (1 - Real.exp (-θ * T)) / (1 - Real.exp (-T))

theorem relativeAreaCanonicalZero_def :
    relativeAreaCanonicalZero = fun θ T ↦ (1 - Real.exp (-θ * T)) / (1 - Real.exp (-T)) := by rfl

@[simp]
theorem relativeAreaCanonicalZero_apply (θ T : ℝ) :
    relativeAreaCanonicalZero θ T = (1 - Real.exp (-θ * T)) / (1 - Real.exp (-T)) := by rfl

private lemma intervalIntegral_gammaDensity_zero (a b : ℝ) :
    ∫ r in a..b, gammaDensity 0 r = Real.exp (-a) - Real.exp (-b) := by
  have hd : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (gammaDensity 0 r) r := fun r _ ↦ by
    rw [gammaDensity_zero]; simpa using (hasDerivAt_neg r).exp.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_gammaDensity 0).intervalIntegrable a b)]; ring

private lemma intervalIntegral_gammaDensity_pos (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ r in a..b, gammaDensity k r :=
  intervalIntegral.integral_pos hab (continuous_gammaDensity k).continuousOn
    (fun _ hr ↦ gammaDensity_nonneg k (le_trans ha hr.1.le))
    ⟨b, ⟨hab.le, le_rfl⟩, gammaDensity_pos k (lt_of_le_of_lt ha hab)⟩

private lemma intervalIntegral_gammaDensity_nonneg (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ r in a..b, gammaDensity k r :=
  intervalIntegral.integral_nonneg hab fun _ hr ↦ gammaDensity_nonneg k (le_trans ha hr.1)

theorem relativeArea_zero_eq (M : ℕ) (A : Finset ℕ) (s T : ℝ) :
    relativeArea 0 M A s T =
      ((1 - Real.exp (-(T / (M : ℝ)))) / (1 - Real.exp (-T))) *
        ∑ a ∈ A, Real.exp (-(a : ℝ) * T / (M : ℝ)) := by
  have hnum : ∀ a : ℕ, ∫ r in (s + (a : ℝ) * T / (M : ℝ))..(s + ((a : ℝ) + 1) * T / (M : ℝ)),
      gammaDensity 0 r = Real.exp (-s) * (1 - Real.exp (-(T / (M : ℝ)))) *
        Real.exp (-(a : ℝ) * T / (M : ℝ)) := fun a ↦ by
    rw [intervalIntegral_gammaDensity_zero,
      show -(s + (a : ℝ) * T / (M : ℝ)) = -s + -(a : ℝ) * T / (M : ℝ) by ring,
      show -(s + ((a : ℝ) + 1) * T / (M : ℝ)) = -s + (-(a : ℝ) * T / (M : ℝ) + -(T / (M : ℝ)))
        by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hden : ∫ r in s..(s + T), gammaDensity 0 r = Real.exp (-s) * (1 - Real.exp (-T)) := by
    rw [intervalIntegral_gammaDensity_zero, show -(s + T) = -s + -T by ring, Real.exp_add]; ring
  simp only [relativeArea_apply, hnum, hden, ← Finset.mul_sum]
  rw [mul_assoc (Real.exp (-s)), mul_div_mul_left _ _ (Real.exp_ne_zero (-s)), mul_div_right_comm]

theorem relativeArea_canonical_eq (k M kA : ℕ) (s T : ℝ) :
    relativeArea k M (canonicalAlphabet kA) s T =
      (∫ r in s..(s + (kA : ℝ) * T / (M : ℝ)), gammaDensity k r) /
        (∫ r in s..(s + T), gammaDensity k r) := by
  rw [relativeArea_apply, canonicalAlphabet_def]; congr 1
  induction kA with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gammaDensity k).intervalIntegrable _ _)
      ((continuous_gammaDensity k).intervalIntegrable _ _)]

theorem relativeArea_zero_canonical_eq (M kA : ℕ) (s T : ℝ) :
    relativeArea 0 M (canonicalAlphabet kA) s T =
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) T := by
  rw [relativeArea_canonical_eq, relativeAreaCanonicalZero_apply,
    intervalIntegral_gammaDensity_zero, intervalIntegral_gammaDensity_zero,
    show -(s + (kA : ℝ) * T / (M : ℝ)) = -s + -((kA : ℝ) / (M : ℝ)) * T by ring,
    show -(s + T) = -s + -T by ring, Real.exp_add, Real.exp_add,
    ← mul_one_sub, ← mul_one_sub, mul_div_mul_left _ _ (Real.exp_ne_zero (-s))]

/-! ### 2. Properties of the Canonical Zero-Order Relative Area -/

theorem relativeAreaCanonicalZero_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    0 < relativeAreaCanonicalZero θ T :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem relativeAreaCanonicalZero_nonneg {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 0 < T) :
    0 ≤ relativeAreaCanonicalZero θ T :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le

theorem relativeAreaCanonicalZero_lt_one {θ T : ℝ} (hθ : θ < 1) (hT : 0 < T) :
    relativeAreaCanonicalZero θ T < 1 :=
  (div_lt_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).mpr
    (by linarith [Real.exp_lt_exp.mpr (show -T < -θ * T by nlinarith)])

theorem relativeAreaCanonicalZero_le_one {θ T : ℝ} (hθ : θ ≤ 1) (hT : 0 < T) :
    relativeAreaCanonicalZero θ T ≤ 1 :=
  (div_le_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).mpr
    (by linarith [Real.exp_le_exp.mpr (show -T ≤ -θ * T by nlinarith)])

theorem relativeAreaCanonicalZero_ge_one_sub_exp {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 0 < T) :
    1 - Real.exp (-θ * T) ≤ relativeAreaCanonicalZero θ T :=
  (le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (by linarith [Real.exp_pos (-T)]))

theorem relativeAreaCanonicalZero_mono_param {θ₁ θ₂ T : ℝ} (hθ : θ₁ ≤ θ₂) (hT : 0 < T) :
    relativeAreaCanonicalZero θ₁ T ≤ relativeAreaCanonicalZero θ₂ T :=
  div_le_div_of_nonneg_right
    (by linarith [Real.exp_le_exp.mpr (show -θ₂ * T ≤ -θ₁ * T by nlinarith)])
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le

/-- For `0 < θ < 1`, the zeroth canonical relative area `(1 - exp(-θ T)) / (1 - exp(-T))` is
strictly increasing in `T > 0`. -/
theorem strictMonoOn_relativeAreaCanonicalZero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictMonoOn (relativeAreaCanonicalZero θ) (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun T ↦ θ * Real.exp ((1 - θ) * T) + (1 - θ) * Real.exp (-θ * T) - 1
  have hh_deriv : ∀ T : ℝ,
      HasDerivAt h (θ * (1 - θ) * Real.exp (-θ * T) * (Real.exp T - 1)) T := fun T ↦ by
    refine (((((hasDerivAt_id T).const_mul (1 - θ)).exp.const_mul θ).add
      (((hasDerivAt_id T).const_mul (-θ)).exp.const_mul (1 - θ))).sub
      (hasDerivAt_const T (1 : ℝ))).congr_deriv ?_
    dsimp; rw [show Real.exp ((1 - θ) * T) = Real.exp (-θ * T) * Real.exp T by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hh_pos : ∀ T : ℝ, 0 < T → 0 < h T := by
    have hh_mono : StrictMonoOn h (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop : Continuous h).continuousOn fun T hT ↦
        by rw [interior_Ici] at hT; rw [(hh_deriv T).deriv]
           have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
           have h2 : 0 < Real.exp T - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hT); positivity
    exact fun T hT ↦ by simpa [h] using hh_mono le_rfl hT.le hT
  have hden_pos : ∀ T ∈ Set.Ioi (0 : ℝ), 0 < 1 - Real.exp (-T) := fun _ hT ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hT]))
  have hderiv : ∀ T ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (relativeAreaCanonicalZero θ)
        (Real.exp (-T) * h T / (1 - Real.exp (-T)) ^ 2) T := fun T hT ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-θ * x)) (θ * Real.exp (-θ * T)) T :=
      ((hasDerivAt_const T (1 : ℝ)).sub (((hasDerivAt_id T).const_mul (-θ)).exp)).congr_deriv
        (by dsimp; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-T)) T :=
      ((hasDerivAt_const T (1 : ℝ)).sub ((hasDerivAt_neg T).exp)).congr_deriv (by ring)
    rw [relativeAreaCanonicalZero_def]
    refine (hd1.div hd2 (hden_pos T hT).ne').congr_deriv ?_
    have hexp1 : Real.exp (-T) * Real.exp ((1 - θ) * T) = Real.exp (-θ * T) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [h]; congr 1; linear_combination -θ * hexp1
  have hcont : ContinuousOn (relativeAreaCanonicalZero θ) (Set.Ioi 0) := by
    rw [relativeAreaCanonicalZero_def]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun T hT ↦ (hden_pos T hT).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun T hT ↦ ?_
  rw [interior_Ioi] at hT; rw [(hderiv T hT).deriv]
  have hpos := hh_pos T hT; have hden := sq_pos_of_pos (hden_pos T hT); positivity

theorem monotoneOn_relativeAreaCanonicalZero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    MonotoneOn (relativeAreaCanonicalZero θ) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · intro x _ y _ _; simp
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
    · intro x hx y hy _
      have hne : ∀ u ∈ Set.Ioi (0 : ℝ), 1 - Real.exp (-u) ≠ 0 := fun u hu ↦
        ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])))
      simp [hne x hx, hne y hy]
    · exact (strictMonoOn_relativeAreaCanonicalZero hθ0' hθ1').monotoneOn

/-! ### 3. Ordering of Relative Areas in `k` and Alphabet Comparison -/

/-- Canonical relative areas are monotonically decreasing in the index `k` on `[0, ∞)` for any
interval length `T > 0`. -/
theorem relativeArea_canonical_antitone_k (k : ℕ) {M kA : ℕ} (hM : 0 < M) (hkA : kA ≤ M)
    {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    relativeArea (k + 1) M (canonicalAlphabet kA) s T ≤
      relativeArea k M (canonicalAlphabet kA) s T := by
  rw [relativeArea_canonical_eq, relativeArea_canonical_eq]
  set t : ℝ := (kA : ℝ) * T / (M : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have htT : t ≤ T := (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkA) hT.le).trans_eq (mul_comm _ _))
  rw [div_le_div_iff₀ (intervalIntegral_gammaDensity_pos (k + 1) hs (by linarith))
    (intervalIntegral_gammaDensity_pos k hs (by linarith))]
  have hsplit : ∀ m : ℕ, ∫ r in s..(s + T), gammaDensity m r =
      (∫ x in s..(s + t), gammaDensity m x) + (∫ y in (s + t)..(s + T), gammaDensity m y) :=
    fun m ↦ (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gammaDensity m).intervalIntegrable _ _)
      ((continuous_gammaDensity m).intervalIntegrable _ _)).symm
  rw [hsplit k, hsplit (k + 1)]
  set I₂k := ∫ y in (s + t)..(s + T), gammaDensity k y
  set I₂k1 := ∫ y in (s + t)..(s + T), gammaDensity (k + 1) y
  have hinner : ∀ x : ℝ,
      ∫ y in (s + t)..(s + T),
        (gammaDensity k x * gammaDensity (k + 1) y - gammaDensity k y * gammaDensity (k + 1) x) =
        gammaDensity k x * I₂k1 - gammaDensity (k + 1) x * I₂k := fun x ↦ by
    rw [intervalIntegral.integral_sub
        (((continuous_gammaDensity (k + 1)).const_mul _).intervalIntegrable _ _)
        (((continuous_gammaDensity k).mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; ring
  have hnn : 0 ≤ (∫ x in s..(s + t), gammaDensity k x) * I₂k1 -
      (∫ x in s..(s + t), gammaDensity (k + 1) x) * I₂k := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub
        (((continuous_gammaDensity k).mul_const _).intervalIntegrable _ _)
        (((continuous_gammaDensity (k + 1)).mul_const _).intervalIntegrable _ _)]
    simp_rw [← hinner]
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
      intervalIntegral.integral_nonneg (by linarith) fun y hy ↦ ?_
    rw [show gammaDensity k x * gammaDensity (k + 1) y - gammaDensity k y * gammaDensity (k + 1) x =
        (x ^ k * y ^ k * (y - x) * Real.exp (-(x + y))) /
          ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) by
      simp only [gammaDensity_apply]; rw [show -(x + y) = -x + -y by ring, Real.exp_add]; ring]
    have hx0 : 0 ≤ x := le_trans hs hx.1
    have hy0 : 0 ≤ y := le_trans hs (hx.1.trans (hx.2.trans hy.1))
    have hyx : 0 ≤ y - x := sub_nonneg.mpr (hx.2.trans hy.1); positivity
  linarith

theorem relativeArea_canonical_le_zero (k : ℕ) {M kA : ℕ} (hM : 0 < M) (hkA : kA ≤ M)
    {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    relativeArea k M (canonicalAlphabet kA) s T ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) T := by
  induction k with
  | zero => rw [relativeArea_zero_canonical_eq]
  | succ k ih => exact (relativeArea_canonical_antitone_k k hM hkA hs hT).trans ih

private lemma sum_le_sum_range_card_of_antitone {A : Finset ℕ} {g : ℕ → ℝ} (hg : Antitone g) :
    ∑ a ∈ A, g a ≤ ∑ b ∈ Finset.range A.card, g b := by
  let e : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl
  have hmap : (Finset.univ : Finset (Fin A.card)).map e.toEmbedding = A := by
    ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨by rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem A rfl i,
      fun ha ↦ by change a ∈ Set.range e; rw [Finset.range_orderEmbOfFin]; exact ha⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map, (Fin.sum_univ_eq_sum_range g A.card).symm]
  refine Finset.sum_le_sum fun i _ ↦ hg (Nat.rec
    (motive := fun m ↦ ∀ hm : m < A.card, m ≤ e ⟨m, hm⟩) (fun _ ↦ Nat.zero_le _)
    (fun m ih hm ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))) i.1 i.2)

/-- On any interval `[s, s + T]` with `s ≥ k`, the relative area of an arbitrary alphabet `A` is
bounded above by that of the canonical alphabet of the same cardinality. -/
theorem relativeArea_le_canonical_of_le (k M : ℕ) (A : Finset ℕ) {s T : ℝ}
    (hs : (k : ℝ) ≤ s) (hT : 0 ≤ T) :
    relativeArea k M A s T ≤ relativeArea k M (canonicalAlphabet A.card) s T := by
  rw [relativeArea_apply, relativeArea_apply, canonicalAlphabet_def]
  refine div_le_div_of_nonneg_right ?_
    (intervalIntegral_gammaDensity_nonneg k (le_trans (Nat.cast_nonneg k) hs) (by linarith))
  set h : ℝ := T / (M : ℝ); have hh : 0 ≤ h := by positivity
  let g : ℕ → ℝ := fun a ↦ ∫ r in (s + (a : ℝ) * h)..(s + ((a : ℝ) + 1) * h), gammaDensity k r
  have hg : Antitone g := fun a b hab ↦ by
    have hshift : ∀ n : ℕ, g n = ∫ u in (0 : ℝ)..h, gammaDensity k (u + (s + (n : ℝ) * h)) :=
      fun n ↦ by simp only [g]; rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> ring
    rw [hshift a, hshift b]
    refine intervalIntegral.integral_mono_on hh
      (((continuous_gammaDensity k).comp (by fun_prop)).intervalIntegrable _ _)
      (((continuous_gammaDensity k).comp (by fun_prop)).intervalIntegrable _ _)
      fun u hu ↦ antitoneOn_gammaDensity_Ici k
        (le_trans hs (by linarith [hu.1, mul_nonneg (Nat.cast_nonneg a) hh]))
        (le_trans hs (by linarith [hu.1, mul_nonneg (Nat.cast_nonneg b) hh]))
        (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh])
  simpa only [g, h, mul_div_assoc] using sum_le_sum_range_card_of_antitone hg

/-- On any interval `[s, s + T]` with `s ≥ k` and `T > 0`, the relative area of any alphabet
`A ⊆ {0, …, M - 1}` is bounded above by the zeroth canonical relative area
`relativeAreaCanonicalZero (|A| / M) T`. -/
theorem relativeArea_le_canonical_zero_of_le (k : ℕ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) {s T : ℝ} (hs : (k : ℝ) ≤ s) (hT : 0 < T) :
    relativeArea k M A s T ≤ relativeAreaCanonicalZero ((A.card : ℝ) / (M : ℝ)) T :=
  (relativeArea_le_canonical_of_le k M A hs hT.le).trans
    (relativeArea_canonical_le_zero k hM (by simpa using Finset.card_le_card hA)
      (le_trans (Nat.cast_nonneg k) hs) hT)

/-! ### 4. Integral Recursions and Shifted Cantor Set Inequalities -/

private lemma canonical_subset_of_subset {M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    canonicalAlphabet A.card ⊆ Finset.range M :=
  canonicalAlphabet_subset_range (by simpa using Finset.card_le_card hA)

private lemma prod_cast_pos {n : ℕ} {M : ℕ → ℕ} (hM : ∀ j < n, 0 < M j) :
    0 < ∏ j ∈ Finset.range n, (M j : ℝ) :=
  Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr (hM j (Finset.mem_range.mp hj))

private lemma measurePreserving_subLeft (c : ℝ) :
    MeasurePreserving (MeasurableEquiv.subLeft c) volume volume := by
  have hm : Measurable (fun x : ℝ ↦ (-1 : ℝ) * x) := measurable_const.mul measurable_id
  have h1 : MeasurePreserving (fun x : ℝ ↦ (-1 : ℝ) * x) volume volume :=
    ⟨hm, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hm hs,
        show (fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' s = (-1 : ℝ) • s by ext x; simp, Measure.addHaar_smul]
      simp⟩
  rw [show ⇑(MeasurableEquiv.subLeft c) = (fun x : ℝ ↦ c + x) ∘ (fun x : ℝ ↦ (-1 : ℝ) * x) by
    ext x; change c - x = c + (-1 : ℝ) * x; ring]
  exact (measurePreserving_add_left volume c).comp h1

private lemma setIntegral_image_add_right (S : Set ℝ) (s : ℝ) (f : ℝ → ℝ) :
    ∫ r in (fun x ↦ x + s) '' S, f r = ∫ x in S, f (x + s) := by
  have hmp : Measure.map (MeasurableEquiv.addRight s) volume = volume :=
    (measurePreserving_add_right volume s).map_eq
  conv_lhs => rw [← hmp]
  rw [setIntegral_map_equiv (MeasurableEquiv.addRight s) f,
    show ⇑(MeasurableEquiv.addRight s) ⁻¹' ((fun x ↦ x + s) '' S) = S from
      Set.preimage_image_eq S (add_left_injective s)]; rfl

private lemma setIntegral_image_sub_left (S : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :
    ∫ r in (fun x ↦ c - x) '' S, f r = ∫ x in S, f (c - x) := by
  conv_lhs => rw [← (measurePreserving_subLeft c).map_eq]
  rw [setIntegral_map_equiv (MeasurableEquiv.subLeft c) f,
    show ⇑(MeasurableEquiv.subLeft c) ⁻¹' ((fun x ↦ c - x) '' S) = S from
      Set.preimage_image_eq S sub_right_injective]; rfl

private lemma volume_image_add_right (s : ℝ) (S : Set ℝ) :
    volume ((fun x ↦ x + s) '' S) = volume S := by
  rw [show (fun x ↦ x + s) '' S = (fun r ↦ r + (-s)) ⁻¹' S by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨y + (-s), hy, by ring⟩⟩]
  exact measure_preimage_add_right volume (-s) S

private lemma volume_image_sub_left (c : ℝ) (S : Set ℝ) :
    volume ((fun x ↦ c - x) '' S) = volume S := by
  rw [show (fun x ↦ c - x) '' S = (MeasurableEquiv.subLeft c) ⁻¹' S by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; change c - (c - x) ∈ S; simpa using hx,
      fun hy ↦ ⟨c - y, hy, by ring⟩⟩]
  exact (measurePreserving_subLeft c).measure_preimage_emb
    (MeasurableEquiv.subLeft c).measurableEmbedding S

private lemma setIntegral_gammaDensity_Icc_le (k : ℕ) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) :
    ∫ r in Set.Icc s (s + L), gammaDensity k r ≤ 1 - Real.exp (-L) := by
  have hvol : volume.real (Set.Icc s (s + L)) = L := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL]
  have h := setIntegral_gammaDensity_le_ball k (S := Set.Icc s (s + L)) measurableSet_Icc
    (fun _ hr ↦ le_trans hs hr.1) measure_Icc_lt_top.ne
  rwa [hvol] at h

private lemma setIntegral_shift_indexedCantorSet_eq_sum (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (s : ℝ) (k : ℕ) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet n L M A, gammaDensity k r =
      ∑ x ∈ indexedDiscreteCantorSet n M A,
        ∫ r in (s + (x : ℝ) * (L * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))..
          (s + ((x : ℝ) + 1) * (L * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹)), gammaDensity k r := by
  rw [setIntegral_image_add_right, setIntegral_indexedCantorSet_eq_sum n hL M A (by
    rw [indexedCantorSet_def]; exact integrableOn_finset_iUnion.mpr fun _ _ ↦
      ((continuous_gammaDensity k).comp (continuous_id.add continuous_const)).integrableOn_Icc)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> ring

private lemma setIntegral_shift_indexedCantorSet_succ_eq (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n + 1, 0 < M j)
    (hAn : A n ⊆ Finset.range (M n)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet (n + 1) L M A, gammaDensity k r =
      ∑ x ∈ indexedDiscreteCantorSet n M A,
        relativeArea k (M n) (A n) (s + (x : ℝ) * (L / ∏ j ∈ Finset.range n, (M j : ℝ)))
          (L / ∏ j ∈ Finset.range n, (M j : ℝ)) *
          ∫ r in (s + (x : ℝ) * (L / ∏ j ∈ Finset.range n, (M j : ℝ)))..
            (s + ((x : ℝ) + 1) * (L / ∏ j ∈ Finset.range n, (M j : ℝ))), gammaDensity k r := by
  set P : ℝ := ∏ j ∈ Finset.range n, (M j : ℝ)
  have hPpos : 0 < P := prod_cast_pos fun j hj ↦ hM j (Nat.lt_succ_of_lt hj)
  have hMnpos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n (Nat.lt_succ_self n))
  set T : ℝ := L / P; have hTpos : 0 < T := div_pos hL hPpos
  have hstep : L * (∏ j ∈ Finset.range (n + 1), (M j : ℝ))⁻¹ = T / (M n : ℝ) := by
    rw [Finset.prod_range_succ]; simp only [T, P]; field_simp [hPpos.ne', hMnpos.ne']
  rw [setIntegral_shift_indexedCantorSet_eq_sum (n + 1) hL.le M A s k,
    sum_indexedDiscreteCantorSet_succ n hAn]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [relativeArea_apply, show s + ((x : ℝ) + 1) * T = (s + (x : ℝ) * T) + T by ring,
    div_mul_cancel₀ _ (intervalIntegral_gammaDensity_pos k (by positivity) (by linarith)).ne']
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [hstep]; congr 1 <;> (push_cast; field_simp [hMnpos.ne']; ring)

private lemma setIntegral_shift_indexedCantorSet_succ_le_of_bound (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n + 1, 0 < M j)
    (hAn : A n ⊆ Finset.range (M n)) {s c : ℝ} (hs : 0 ≤ s) (k : ℕ)
    (hbound : ∀ x ∈ indexedDiscreteCantorSet n M A,
      relativeArea k (M n) (A n) (s + (x : ℝ) * (L / ∏ j ∈ Finset.range n, (M j : ℝ)))
        (L / ∏ j ∈ Finset.range n, (M j : ℝ)) ≤ c) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet (n + 1) L M A, gammaDensity k r ≤
      c * ∫ r in (fun x ↦ x + s) '' indexedCantorSet n L M A, gammaDensity k r := by
  have hTpos : 0 < L / ∏ j ∈ Finset.range n, (M j : ℝ) :=
    div_pos hL (prod_cast_pos fun j hj ↦ hM j (Nat.lt_succ_of_lt hj))
  rw [setIntegral_shift_indexedCantorSet_succ_eq n hL hM hAn hs k]
  refine (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hbound x hx)
    (intervalIntegral_gammaDensity_nonneg k (by positivity) (by nlinarith))).trans_eq ?_
  rw [← Finset.mul_sum, setIntegral_shift_indexedCantorSet_eq_sum n hL.le M A s k]
  simp only [div_eq_mul_inv]

private lemma setIntegral_indexedCantorSet_zero_Icc {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    ∫ r in indexedCantorSet 0 L M A, gammaDensity 0 r = 1 - Real.exp (-L) := by
  rw [indexedCantorSet_zero, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral_gammaDensity_zero]; simp

private lemma setIntegral_indexedCantorSet_zero_length (n : ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) (f : ℝ → ℝ) :
    ∫ r in indexedCantorSet n 0 M A, f r = 0 := by
  have hsub : indexedCantorSet n 0 M A ⊆ ({0} : Set ℝ) := by
    simpa using indexedCantorSet_subset_Icc n le_rfl hA
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null hsub (by simp)), integral_zero_measure]

theorem setIntegral_indexedCantorSet_succ_zero (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n + 1, 0 < M j)
    (hAn : A n ⊆ Finset.range (M n)) :
    ∫ r in indexedCantorSet (n + 1) L M A, gammaDensity 0 r =
      relativeArea 0 (M n) (A n) 0 (L / (∏ j ∈ Finset.range n, (M j : ℝ))) *
        ∫ r in indexedCantorSet n L M A, gammaDensity 0 r := by
  have hsh : ∀ m, (fun x : ℝ ↦ x + 0) '' indexedCantorSet m L M A = indexedCantorSet m L M A :=
    fun _ ↦ by simp
  rw [← hsh (n + 1), setIntegral_shift_indexedCantorSet_succ_eq n hL hM hAn le_rfl 0]
  have hc : ∀ s' : ℝ, relativeArea 0 (M n) (A n) s' (L / ∏ j ∈ Finset.range n, (M j : ℝ)) =
      relativeArea 0 (M n) (A n) 0 (L / ∏ j ∈ Finset.range n, (M j : ℝ)) := fun _ ↦ by
    rw [relativeArea_zero_eq, relativeArea_zero_eq]
  simp_rw [hc, ← Finset.mul_sum]; rw [← hsh n, setIntegral_shift_indexedCantorSet_eq_sum n hL.le]
  simp only [div_eq_mul_inv]

theorem setIntegral_cantorSet_succ_zero (n : ℕ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    ∫ r in cantorSet (n + 1) L M A, gammaDensity 0 r =
      relativeArea 0 M A 0 (L / ((M : ℝ) ^ n)) * ∫ r in cantorSet n L M A, gammaDensity 0 r := by
  simpa only [indexedCantorSet_const, Finset.prod_const, Finset.card_range] using
    setIntegral_indexedCantorSet_succ_zero n hL (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) hA

theorem setIntegral_indexedCantorSet_zero_eq_prod (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r =
      (1 - Real.exp (-L)) * ∏ j ∈ Finset.range n,
        relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
          (L / (∏ l ∈ Finset.range j, (M l : ℝ))) := by
  induction n with
  | zero => rw [setIntegral_indexedCantorSet_zero_Icc hL.le]; simp
  | succ n ih =>
    rw [setIntegral_indexedCantorSet_succ_zero n hL hM
        (canonical_subset_of_subset (hA n (Nat.lt_succ_self n))), relativeArea_zero_canonical_eq,
      ih (fun j hj ↦ hM j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)),
      Finset.prod_range_succ]; ring

theorem setIntegral_cantorSet_zero_eq_prod (n : ℕ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    ∫ r in cantorSet n L M (canonicalAlphabet A.card), gammaDensity 0 r =
      (1 - Real.exp (-L)) * ∏ j ∈ Finset.range n,
        relativeAreaCanonicalZero ((A.card : ℝ) / (M : ℝ)) (L / ((M : ℝ) ^ j)) := by
  simpa only [indexedCantorSet_const, Finset.prod_const, Finset.card_range] using
    setIntegral_indexedCantorSet_zero_eq_prod n hL (M := fun _ ↦ M) (A := fun _ ↦ A)
      (fun _ _ ↦ hM) (fun _ _ ↦ hA)

theorem setIntegral_indexedCantorSet_canonical_mono_radius (n : ℕ) {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : ∀ j < n, 0 < M j) (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    ∫ r in indexedCantorSet n L₁ M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r ≤
      ∫ r in indexedCantorSet n L₂ M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r := by
  have hB : ∀ j < n, canonicalAlphabet (A j).card ⊆ Finset.range (M j) := fun j hj ↦
    canonical_subset_of_subset (hA j hj)
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁pos
  · rw [setIntegral_indexedCantorSet_zero_length n M _ hB]
    exact setIntegral_nonneg (measurableSet_indexedCantorSet _ _ _ _)
      fun _ hr ↦ gammaDensity_nonneg 0 (indexedCantorSet_subset_Icc n hL hB hr).1
  · have hL₂pos : 0 < L₂ := lt_of_lt_of_le hL₁pos hL
    have hPpos : ∀ j ∈ Finset.range n, 0 < ∏ l ∈ Finset.range j, (M l : ℝ) := fun j hj ↦
      prod_cast_pos fun l hl ↦ hM l (lt_trans hl (Finset.mem_range.mp hj))
    rw [setIntegral_indexedCantorSet_zero_eq_prod n hL₁pos hM hA,
      setIntegral_indexedCantorSet_zero_eq_prod n hL₂pos hM hA]
    refine mul_le_mul (by linarith [Real.exp_le_exp.mpr (neg_le_neg hL)])
      (Finset.prod_le_prod₀ (fun j hj ↦ relativeAreaCanonicalZero_nonneg (by positivity)
        (div_pos hL₁pos (hPpos j hj))) fun j hj ↦ monotoneOn_relativeAreaCanonicalZero
        (by positivity) ((div_le_one (Nat.cast_pos.mpr (hM j (Finset.mem_range.mp hj)))).mpr
          (Nat.cast_le.mpr (by simpa using Finset.card_le_card (hA j (Finset.mem_range.mp hj)))))
        (Set.mem_Ioi.mpr (div_pos hL₁pos (hPpos j hj)))
        (Set.mem_Ioi.mpr (div_pos hL₂pos (hPpos j hj)))
        (div_le_div_of_nonneg_right hL (hPpos j hj).le))
      (Finset.prod_nonneg fun j hj ↦ relativeAreaCanonicalZero_nonneg (by positivity)
        (div_pos hL₁pos (hPpos j hj)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

theorem setIntegral_cantorSet_canonical_mono_radius (n : ℕ) {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    ∫ r in cantorSet n L₁ M (canonicalAlphabet A.card), gammaDensity 0 r ≤
      ∫ r in cantorSet n L₂ M (canonicalAlphabet A.card), gammaDensity 0 r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_canonical_mono_radius n
    hL₁ hL (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA)

theorem setIntegral_indexedCantorSet_canonical_le_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) (k : ℕ) :
    ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity k r ≤
      ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r := by
  let B : ℕ → Finset ℕ := fun j ↦ canonicalAlphabet (A j).card
  have hB : ∀ j < n, B j ⊆ Finset.range (M j) := fun j hj ↦ canonical_subset_of_subset (hA j hj)
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · rw [setIntegral_indexedCantorSet_zero_length n M B hB,
      setIntegral_indexedCantorSet_zero_length n M B hB]
  · induction n with
    | zero =>
      rw [setIntegral_indexedCantorSet_zero_Icc hLpos.le, indexedCantorSet_zero]
      simpa using setIntegral_gammaDensity_Icc_le k le_rfl hLpos.le
    | succ n ih =>
      have hM' : ∀ j < n, 0 < M j := fun j hj ↦ hM j (Nat.lt_succ_of_lt hj)
      have hTpos : 0 < L / ∏ j ∈ Finset.range n, (M j : ℝ) := div_pos hLpos (prod_cast_pos hM')
      have hstep : ∫ r in indexedCantorSet (n + 1) L M B, gammaDensity k r ≤
          relativeAreaCanonicalZero (((A n).card : ℝ) / (M n : ℝ))
            (L / ∏ j ∈ Finset.range n, (M j : ℝ)) *
            ∫ r in indexedCantorSet n L M B, gammaDensity k r := by
        simpa using setIntegral_shift_indexedCantorSet_succ_le_of_bound n hLpos hM
          (hB n (Nat.lt_succ_self n)) le_rfl k fun _ _ ↦
            relativeArea_canonical_le_zero k (hM n (Nat.lt_succ_self n))
              (by simpa using Finset.card_le_card (hA n (Nat.lt_succ_self n))) (by positivity) hTpos
      rw [setIntegral_indexedCantorSet_succ_zero n hLpos hM (hB n (Nat.lt_succ_self n)),
        show B n = canonicalAlphabet (A n).card from rfl, relativeArea_zero_canonical_eq]
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (ih hM' (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)))
        (relativeAreaCanonicalZero_nonneg (by positivity) hTpos))

theorem setIntegral_cantorSet_canonical_le_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) (k : ℕ) :
    ∫ r in cantorSet n L M (canonicalAlphabet A.card), gammaDensity k r ≤
      ∫ r in cantorSet n L M (canonicalAlphabet A.card), gammaDensity 0 r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_canonical_le_zero n hL
    (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) k

theorem setIntegral_indexedCantorSet_shift_succ_le (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n + 1, 0 < M j)
    (hAn : A n ⊆ Finset.range (M n)) {k : ℕ} {s : ℝ} (hs : (k : ℝ) ≤ s) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet (n + 1) L M A, gammaDensity k r ≤
      relativeAreaCanonicalZero (((A n).card : ℝ) / (M n : ℝ))
        (L / (∏ j ∈ Finset.range n, (M j : ℝ))) *
        ∫ r in (fun x ↦ x + s) '' indexedCantorSet n L M A, gammaDensity k r := by
  have hTpos : 0 < L / ∏ j ∈ Finset.range n, (M j : ℝ) :=
    div_pos hL (prod_cast_pos fun j hj ↦ hM j (Nat.lt_succ_of_lt hj))
  exact setIntegral_shift_indexedCantorSet_succ_le_of_bound n hL hM hAn
    (le_trans (Nat.cast_nonneg k) hs) k fun x _ ↦
      relativeArea_le_canonical_zero_of_le k (hM n (Nat.lt_succ_self n)) hAn
        (le_trans hs (by linarith [mul_nonneg (Nat.cast_nonneg x) hTpos.le])) hTpos

theorem setIntegral_cantorSet_shift_succ_le (n : ℕ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) {k : ℕ} {s : ℝ} (hs : (k : ℝ) ≤ s) :
    ∫ r in (fun x ↦ x + s) '' cantorSet (n + 1) L M A, gammaDensity k r ≤
      relativeAreaCanonicalZero ((A.card : ℝ) / (M : ℝ)) (L / ((M : ℝ) ^ n)) *
        ∫ r in (fun x ↦ x + s) '' cantorSet n L M A, gammaDensity k r := by
  simpa only [indexedCantorSet_const, Finset.prod_const, Finset.card_range] using
    setIntegral_indexedCantorSet_shift_succ_le n hL (M := fun _ ↦ M) (A := fun _ ↦ A)
      (fun _ _ ↦ hM) hA hs

theorem setIntegral_indexedCantorSet_shift_le_prod (n : ℕ) {L : ℝ} (hL : 0 < L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) {k : ℕ} {s : ℝ} (hs : (k : ℝ) ≤ s) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet n L M A, gammaDensity k r ≤
      (∫ r in Set.Icc s (s + L), gammaDensity k r) * ∏ j ∈ Finset.range n,
        relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
          (L / (∏ l ∈ Finset.range j, (M l : ℝ))) := by
  induction n with
  | zero =>
    have hIcc : (fun x : ℝ ↦ x + s) '' Set.Icc 0 L = Set.Icc s (s + L) := by
      ext r; exact ⟨by rintro ⟨_, ⟨_, _⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨r - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
    simp [indexedCantorSet_zero, hIcc]
  | succ n ih =>
    have hM' : ∀ j < n, 0 < M j := fun j hj ↦ hM j (Nat.lt_succ_of_lt hj)
    refine (setIntegral_indexedCantorSet_shift_succ_le n hL hM
      (hA n (Nat.lt_succ_self n)) hs).trans ((mul_le_mul_of_nonneg_left
      (ih hM' (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)))
      (relativeAreaCanonicalZero_nonneg (by positivity) (div_pos hL (prod_cast_pos hM')))).trans_eq
      (by rw [Finset.prod_range_succ]; ring))

theorem setIntegral_indexedCantorSet_shift_le_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) {k : ℕ} {s : ℝ} (hs : (k : ℝ) ≤ s) :
    ∫ r in (fun x ↦ x + s) '' indexedCantorSet n L M A, gammaDensity k r ≤
      ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · rw [setIntegral_image_add_right, setIntegral_indexedCantorSet_zero_length n M A hA,
      setIntegral_indexedCantorSet_zero_length n M _
        (fun j hj ↦ canonical_subset_of_subset (hA j hj))]
  · rw [setIntegral_indexedCantorSet_zero_eq_prod n hLpos hM hA]
    exact (setIntegral_indexedCantorSet_shift_le_prod n hLpos hM hA hs).trans
      (mul_le_mul_of_nonneg_right
        (setIntegral_gammaDensity_Icc_le k (le_trans (Nat.cast_nonneg k) hs) hLpos.le)
        (Finset.prod_nonneg fun j hj ↦ relativeAreaCanonicalZero_nonneg (by positivity)
          (div_pos hLpos (prod_cast_pos fun l hl ↦ hM l (lt_trans hl (Finset.mem_range.mp hj))))))

theorem setIntegral_cantorSet_shift_le_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) {k : ℕ} {s : ℝ} (hs : (k : ℝ) ≤ s) :
    ∫ r in (fun x ↦ x + s) '' cantorSet n L M A, gammaDensity k r ≤
      ∫ r in cantorSet n L M (canonicalAlphabet A.card), gammaDensity 0 r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_shift_le_zero n hL
    (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) hs

/-! ### 5. Weak-Subadditivity Tail and Reflection Estimates and Factor-2 Bound -/

private lemma setIntegral_gammaDensity_shift_le_of_measure_Icc_le {L c : ℝ} {k : ℕ}
    (hkc : (k : ℝ) ≤ c) {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hsub₁ : S₁ ⊆ Set.Icc 0 L) (hsub₂ : S₂ ⊆ Set.Icc 0 L)
    (hmeas : ∀ t ∈ Set.Icc 0 L, volume.real (S₁ ∩ Set.Icc 0 t) ≤ volume.real (S₂ ∩ Set.Icc 0 t)) :
    ∫ t in S₁, gammaDensity k (t + c) ≤ ∫ t in S₂, gammaDensity k (t + c) :=
  setIntegral_le_of_antitone_of_measure_Icc_le (g := fun t ↦ gammaDensity k (t + c))
    hS₁ hS₂ hsub₁ hsub₂
    ((continuous_gammaDensity k).comp (continuous_id.add continuous_const)).continuousOn
    (fun _ ha _ hb hab ↦ antitoneOn_gammaDensity_Ici k (Set.mem_Ici.mpr (by linarith [ha.1]))
      (Set.mem_Ici.mpr (by linarith [hb.1])) (by linarith))
    (fun _ ht ↦ gammaDensity_nonneg k (le_trans (Nat.cast_nonneg k) (by linarith [ht.1]))) hmeas

theorem setIntegral_indexedCantorSet_shift_inter_Ici_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) {k : ℕ} {s c : ℝ}
    (hkc : (k : ℝ) ≤ c) (hsc : s ≤ c) :
    ∫ r in ((fun x ↦ x + s) '' indexedCantorSet n L M A) ∩ Set.Ici c, gammaDensity k r ≤
      ∫ r in (fun x ↦ x + c) '' indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card),
        gammaDensity k r := by
  let C := indexedCantorSet n L M A
  let S₁ : Set ℝ := (fun r ↦ r + (-c)) '' (((fun x ↦ x + s) '' C) ∩ Set.Ici c)
  have hS₁eq : (fun t ↦ t + c) '' S₁ = ((fun x ↦ x + s) '' C) ∩ Set.Ici c := by
    ext r; exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hr ↦ ⟨r + (-c), ⟨r, hr, rfl⟩, by ring⟩⟩
  rw [← hS₁eq, setIntegral_image_add_right S₁,
    setIntegral_image_add_right (indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card))]
  refine setIntegral_gammaDensity_shift_le_of_measure_Icc_le hkc
    ((MeasurableEquiv.addRight (-c)).measurableSet_image.mpr
      (((MeasurableEquiv.addRight s).measurableSet_image.mpr
        (measurableSet_indexedCantorSet n L M A)).inter measurableSet_Ici))
    (measurableSet_indexedCantorSet n L M _)
    (by rintro _ ⟨_, ⟨⟨_, hxC, rfl⟩, hrc⟩, rfl⟩
        have hx := indexedCantorSet_subset_Icc n hL hA hxC
        have hrc' : c ≤ _ := hrc; exact ⟨by dsimp; linarith, by dsimp; linarith [hx.2]⟩)
    (indexedCantorSet_subset_Icc n hL fun j hj ↦ canonical_subset_of_subset (hA j hj))
    fun t ht ↦ ?_
  have hshift : S₁ ∩ Set.Icc 0 t = (fun x ↦ x + (s - c)) '' (C ∩ Set.Icc (c - s) (c - s + t)) := by
    ext u; simp only [S₁, Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_Ici]
    exact ⟨by rintro ⟨⟨_, ⟨⟨x, hxC, rfl⟩, _⟩, rfl⟩, _, _⟩
              exact ⟨x, ⟨hxC, by linarith, by linarith⟩, by ring⟩,
      by rintro ⟨x, ⟨hxC, _, _⟩, rfl⟩
         exact ⟨⟨x + s, ⟨⟨x, hxC, rfl⟩, by linarith⟩, by ring⟩, by linarith, by linarith⟩⟩
  rw [hshift, Measure.real, volume_image_add_right, ← Measure.real]
  simpa [sub_sub_cancel_left] using indexedCantorSet_measure_Icc_le_canonical n hL hM hA
    (x := c - s) (y := c - s + t) (by linarith [ht.1])

theorem setIntegral_cantorSet_shift_inter_Ici_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) {k : ℕ} {s c : ℝ}
    (hkc : (k : ℝ) ≤ c) (hsc : s ≤ c) :
    ∫ r in ((fun x ↦ x + s) '' cantorSet n L M A) ∩ Set.Ici c, gammaDensity k r ≤
      ∫ r in (fun x ↦ x + c) '' cantorSet n L M (canonicalAlphabet A.card), gammaDensity k r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_shift_inter_Ici_le_shift n
    hL (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) hkc hsc

theorem setIntegral_indexedCantorSet_inter_Ici_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) (k : ℕ) :
    ∫ r in indexedCantorSet n L M A ∩ Set.Ici (k : ℝ), gammaDensity k r ≤
      ∫ r in (fun x ↦ x + (k : ℝ)) ''
        indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity k r := by
  simpa using setIntegral_indexedCantorSet_shift_inter_Ici_le_shift n hL hM hA
    (k := k) (s := 0) (c := (k : ℝ)) le_rfl (Nat.cast_nonneg k)

/-- Upper-tail non-shifted weak subadditivity bound: the integral of `gammaDensity k` over
`cantorSet n L M A ∩ [k, ∞)` is bounded above by its integral over the `k`-shifted canonical
Cantor set. -/
theorem setIntegral_cantorSet_inter_Ici_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) (k : ℕ) :
    ∫ r in cantorSet n L M A ∩ Set.Ici (k : ℝ), gammaDensity k r ≤
      ∫ r in (fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet A.card),
        gammaDensity k r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_inter_Ici_le_shift n hL
    (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) k

theorem setIntegral_indexedCantorSet_inter_Icc_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) (k : ℕ) :
    ∫ r in indexedCantorSet n L M A ∩ Set.Icc 0 (k : ℝ), gammaDensity k r ≤
      ∫ r in (fun x ↦ x + (k : ℝ)) ''
        indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity k r := by
  let C := indexedCantorSet n L M A
  let S₁ : Set ℝ := (fun r ↦ (k : ℝ) - r) '' (C ∩ Set.Icc 0 (k : ℝ))
  have hS₁eq : (fun t ↦ (k : ℝ) - t) '' S₁ = C ∩ Set.Icc 0 (k : ℝ) := by
    ext r; exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hr ↦ ⟨(k : ℝ) - r, ⟨r, hr, rfl⟩, by ring⟩⟩
  have hS₁meas : MeasurableSet S₁ := (MeasurableEquiv.subLeft (k : ℝ)).measurableSet_image.mpr
    ((measurableSet_indexedCantorSet n L M A).inter measurableSet_Icc)
  have hS₁sub : S₁ ⊆ Set.Icc 0 (max L (k : ℝ)) := by
    rintro _ ⟨_, ⟨_, _, _⟩, rfl⟩; exact ⟨by linarith, le_trans (by linarith) (le_max_right L _)⟩
  have hS₁_le : ∫ t in S₁, gammaDensity k ((k : ℝ) - t) ≤
      ∫ t in S₁, gammaDensity k (t + (k : ℝ)) :=
    setIntegral_mono_on
      (((continuous_gammaDensity k).comp (continuous_const.sub continuous_id)).integrableOn_Icc
        |>.mono_set hS₁sub)
      (((continuous_gammaDensity k).comp (continuous_id.add continuous_const)).integrableOn_Icc
        |>.mono_set hS₁sub)
      hS₁meas fun _ ⟨r, ⟨_, _, _⟩, ht⟩ ↦ by
        subst ht; simpa [add_comm] using
          gammaDensity_sub_le_add k (t := (k : ℝ) - r) (by linarith) (by linarith)
  rw [← hS₁eq, setIntegral_image_sub_left, setIntegral_image_add_right]
  refine hS₁_le.trans (setIntegral_gammaDensity_shift_le_of_measure_Icc_le le_rfl hS₁meas
    (measurableSet_indexedCantorSet n L M _) hS₁sub
    ((indexedCantorSet_subset_Icc n hL fun j hj ↦ canonical_subset_of_subset (hA j hj)).trans
      (Set.Icc_subset_Icc_right (le_max_left L (k : ℝ)))) fun t ht ↦ ?_)
  have hrefl : S₁ ∩ Set.Icc 0 t = (fun r ↦ (k : ℝ) - r) '' (C ∩ Set.Icc ((k : ℝ) - t) (k : ℝ)) := by
    ext u; simp only [S₁, Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨⟨r, ⟨hrC, _, hrk⟩, rfl⟩, _, _⟩; exact ⟨r, ⟨hrC, by linarith, hrk⟩, rfl⟩,
      by rintro ⟨r, ⟨hrC, _, h2⟩, rfl⟩
         exact ⟨⟨r, ⟨hrC, (indexedCantorSet_subset_Icc n hL hA hrC).1, h2⟩, rfl⟩,
           by linarith, by linarith⟩⟩
  rw [hrefl, Measure.real, volume_image_sub_left, ← Measure.real]
  simpa using indexedCantorSet_measure_Icc_le_canonical n hL hM hA
    (x := (k : ℝ) - t) (y := (k : ℝ)) (by linarith [ht.1])

/-- Lower-interval non-shifted weak subadditivity bound: the integral of `gammaDensity k` over
`cantorSet n L M A ∩ [0, k]` is bounded above by its integral over the `k`-shifted canonical
Cantor set. -/
theorem setIntegral_cantorSet_inter_Icc_le_shift (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) (k : ℕ) :
    ∫ r in cantorSet n L M A ∩ Set.Icc 0 (k : ℝ), gammaDensity k r ≤
      ∫ r in (fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet A.card),
        gammaDensity k r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_inter_Icc_le_shift n hL
    (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) k

theorem setIntegral_indexedCantorSet_le_two_mul_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) (k : ℕ) :
    ∫ r in indexedCantorSet n L M A, gammaDensity k r ≤
      2 * ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card),
        gammaDensity 0 r := by
  let C := indexedCantorSet n L M A
  have hCsub : C ⊆ Set.Icc 0 L := indexedCantorSet_subset_Icc n hL hA
  have hCmeas : MeasurableSet C := measurableSet_indexedCantorSet n L M A
  have hint : IntegrableOn (gammaDensity k) C volume :=
    (continuous_gammaDensity k).integrableOn_Icc.mono_set hCsub
  have hsplit : C = (C ∩ Set.Ico 0 (k : ℝ)) ∪ (C ∩ Set.Ici (k : ℝ)) := by
    ext r; exact ⟨fun hr ↦ (lt_or_ge r (k : ℝ)).elim
      (fun hlt ↦ Or.inl ⟨hr, (hCsub hr).1, hlt⟩) (fun hge ↦ Or.inr ⟨hr, hge⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hsum : ∫ r in C, gammaDensity k r = (∫ r in C ∩ Set.Ico 0 (k : ℝ), gammaDensity k r) +
      (∫ r in C ∩ Set.Ici (k : ℝ), gammaDensity k r) := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        by have := h1.2.2; have : (k : ℝ) ≤ _ := h2.2; linarith)
      (hCmeas.inter measurableSet_Ici)
      (hint.mono_set Set.inter_subset_left) (hint.mono_set Set.inter_subset_left)
  have hIco : ∫ r in C ∩ Set.Ico 0 (k : ℝ), gammaDensity k r ≤
      ∫ r in C ∩ Set.Icc 0 (k : ℝ), gammaDensity k r :=
    setIntegral_mono_set (hint.mono_set Set.inter_subset_left)
      (ae_restrict_of_forall_mem (hCmeas.inter measurableSet_Icc)
        fun _ hr ↦ gammaDensity_nonneg k hr.2.1)
      (Set.inter_subset_inter_right C Set.Ico_subset_Icc_self).eventuallySubset
  have hA_b := setIntegral_indexedCantorSet_inter_Ici_le_shift n hL hM hA k
  have hB_b := setIntegral_indexedCantorSet_inter_Icc_le_shift n hL hM hA k
  have hsh : ∫ r in (fun x ↦ x + (k : ℝ)) ''
        indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity k r ≤
      ∫ r in indexedCantorSet n L M (fun j ↦ canonicalAlphabet (A j).card), gammaDensity 0 r := by
    simpa [card_canonicalAlphabet] using setIntegral_indexedCantorSet_shift_le_zero n hL hM
      (fun j hj ↦ canonical_subset_of_subset (hA j hj)) (k := k) (s := (k : ℝ)) le_rfl
  linarith

theorem setIntegral_cantorSet_le_two_mul_zero (n : ℕ) {L : ℝ} (hL : 0 ≤ L) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) (k : ℕ) :
    ∫ r in cantorSet n L M A, gammaDensity k r ≤
      2 * ∫ r in cantorSet n L M (canonicalAlphabet A.card), gammaDensity 0 r := by
  simpa only [indexedCantorSet_const] using setIntegral_indexedCantorSet_le_two_mul_zero n hL
    (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hM) (fun _ _ ↦ hA) k

end

end Papers.arxiv_2104_10976
