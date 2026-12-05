module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.Defs
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # 1D Ring Entropy Production, Hurst Scaling, and Coarse Graining (`main.tex:310-360`,
`supp.tex:253-280`) -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter TauCeti.Probability
open scoped BigOperators Topology Asymptotics
namespace Papers.arxiv_2109_05288
private lemma nz (M : ℕ) [NeZero M] : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)

/-! ### 1. Exact 1D ring steady state, Derrida formula, and Erratum #1 -/
section DerridaSteadyState
private def derridaTerm {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) (ℓ : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 (ℓ + 1), wBwd (n + (j : ZMod N) - 1) / wFwd (n + (j : ZMod N))
private lemma derridaTerm_succ {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) (ℓ : ℕ) :
    (wBwd n / wFwd (n + 1)) * derridaTerm wFwd wBwd (n + 1) ℓ =
      derridaTerm wFwd wBwd n (ℓ + 1) := by
  induction ℓ with | zero => simp [derridaTerm] | succ ℓ ih =>
    simp only [derridaTerm] at ih ⊢; rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ ℓ + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ ℓ + 2), ← mul_assoc, ih]; push_cast; ring_nf
/-- Strict positivity of Derrida's unnormalized weights $r_n$. -/
theorem derridaR_pos {N : ℕ} {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) (n : ZMod N) : 0 < derridaR wFwd wBwd n := by
  rw [derridaR_apply]; exact mul_pos (inv_pos.mpr (hf n)) (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ div_nonneg (hb _) (hf _).le))
section
variable {N : ℕ} [NeZero N]
private lemma prod_range_zmod (f : ZMod N → ℝ) :
    ∏ k ∈ Finset.range N, f (k : ZMod N) = ∏ m : ZMod N, f m := Finset.prod_nbij' (↑) ZMod.val
  (fun _ _ ↦ Finset.mem_univ _) (fun z _ ↦ Finset.mem_range.mpr (ZMod.val_lt z))
  (fun _ h ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp h)) (fun _ _ ↦ ZMod.natCast_zmod_val _)
  fun _ _ ↦ rfl
private lemma prod_Ico_zmod (f : ZMod N → ℝ) (a : ZMod N) :
    ∏ j ∈ Finset.Ico 1 (N + 1), f (a + (j : ZMod N)) = ∏ m : ZMod N, f m := by
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]; simpa [Nat.cast_add] using
    (prod_range_zmod fun x ↦ f (a + (1 + x))).trans (Fintype.prod_equiv (Equiv.addLeft (a + 1))
      _ f fun _ ↦ congrArg f (add_assoc _ _ _).symm)
private lemma zmod_prop_of_succ (P : ZMod N → Prop) {m : ZMod N} (hm : P m)
    (hstep : ∀ k, P k → P (k + 1)) (n : ZMod N) : P n := by
  simpa [show m + ((n - m).val : ZMod N) = n by rw [ZMod.natCast_zmod_val]; ring] using Nat.rec
    (motive := fun s ↦ P (m + (s : ZMod N))) (by simpa using hm)
    (fun s ih ↦ by simpa [Nat.cast_add, add_assoc] using hstep _ ih) (n - m).val
/-- Strict positivity of the Derrida normalization $\sum_k r_k$. -/
theorem sum_derridaR_pos {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) : 0 < ∑ k : ZMod N, derridaR wFwd wBwd k :=
  Finset.sum_pos (fun k _ ↦ derridaR_pos hf hb k) Finset.univ_nonempty
/-- Strict positivity of Derrida steady-state probabilities $\pi_n = r_n / \sum_k r_k$. -/
theorem derridaSteadyState_pos {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) (n : ZMod N) : 0 < derridaSteadyState wFwd wBwd n :=
  derridaSteadyState_apply wFwd wBwd n ▸ div_pos (derridaR_pos hf hb n) (sum_derridaR_pos hf hb)
/-- Normalization $\sum_{n \in \mathbb{Z}/N\mathbb{Z}} \pi_n = 1$ of the Derrida steady state. -/
theorem sum_derridaSteadyState {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) : ∑ n : ZMod N, derridaSteadyState wFwd wBwd n = 1 := by
  simpa [← Finset.sum_div] using div_self (sum_derridaR_pos hf hb).ne'
/-- Singleton mass of `derridaSteadyMeasure`. -/
@[simp] theorem derridaSteadyMeasure_apply_singleton (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) :
    derridaSteadyMeasure wFwd wBwd {n} = ENNReal.ofReal (derridaSteadyState wFwd wBwd n) := by
  rw [derridaSteadyMeasure_def, Measure.sum_smul_dirac_singleton]
/-- Real-valued singleton mass of `derridaSteadyMeasure`. -/
theorem derridaSteadyMeasure_real_singleton {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) (n : ZMod N) : (derridaSteadyMeasure wFwd wBwd).real {n} =
      derridaSteadyState wFwd wBwd n := by
  rw [Measure.real_def, derridaSteadyMeasure_apply_singleton,
    ENNReal.toReal_ofReal (derridaSteadyState_pos hf hb n).le]
/-- `derridaSteadyMeasure` is a probability measure for `0 < wFwd` and `0 ≤ wBwd`. -/
theorem derridaSteadyMeasure_isProbabilityMeasure {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) : IsProbabilityMeasure (derridaSteadyMeasure wFwd wBwd) := ⟨by
  rw [derridaSteadyMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg
    (fun n _ ↦ (derridaSteadyState_pos hf hb n).le), sum_derridaSteadyState hf hb,
    ENNReal.ofReal_one]⟩
/-- Derrida's telescoping recurrence for $r_n$. -/
theorem derridaR_recurrence {wFwd : ZMod N → ℝ} (hf : ∀ m, wFwd m ≠ 0) (wBwd : ZMod N → ℝ)
    (n : ZMod N) : wFwd n * derridaR wFwd wBwd n - wBwd n * derridaR wFwd wBwd (n + 1) =
      1 - ∏ m : ZMod N, wBwd m / wFwd m := by
  have hd (k) : derridaR wFwd wBwd k = (wFwd k)⁻¹ * ∑ ℓ ∈ Finset.range N,
      derridaTerm wFwd wBwd k ℓ := by
    rw [derridaR_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos N)]
    simp [derridaTerm]
  rw [hd, hd, ← mul_assoc, mul_inv_cancel₀ (hf n), one_mul, ← mul_assoc, ← div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_congr rfl (fun ℓ _ ↦ derridaTerm_succ _ _ _ _),
    ← Finset.sum_sub_distrib, Finset.sum_range_sub' _ N]; simp only [derridaTerm,
    Finset.prod_div_distrib, prod_Ico_zmod wFwd n, Finset.Ico_self, Finset.prod_empty, div_one]
  rw [(Finset.prod_congr rfl fun j _ ↦ by congr 1; ring).trans (prod_Ico_zmod wBwd (n - 1)),
    ← Finset.prod_div_distrib]
/-- Constant bond net probability current $J_{n, n+1} = J$ in Derrida's steady state. -/
theorem ringBondCurrent_derridaSteadyState {wFwd : ZMod N → ℝ} (hf : ∀ m, wFwd m ≠ 0)
    (wBwd : ZMod N → ℝ) (n : ZMod N) :
    ringBondCurrent wFwd wBwd (derridaSteadyState wFwd wBwd) n = derridaCurrent wFwd wBwd := by
  simp only [ringBondCurrent_apply, derridaSteadyState_apply, derridaCurrent_def, mul_div_assoc',
    ← sub_div, derridaR_recurrence hf wBwd n]
private lemma sum_mul_ringJumpRate_generator (wFwd wBwd pmf g : ZMod N → ℝ) :
    ∑ x : ZMod N, pmf x * jumpGenerator (ringJumpRate wFwd wBwd) g x =
      ∑ x : ZMod N, ringBondCurrent wFwd wBwd pmf x * (g (x + 1) - g x) := by
  have hgen (x y : ZMod N) : ringJumpRate wFwd wBwd x y * (g y - g x) = (if y = x + 1 then
      wFwd x * (g y - g x) else 0) + (if y = x - 1 then wBwd y * (g y - g x) else 0) := by
    have hx : (x = y + 1) ↔ (y = x - 1) :=
      ⟨fun e ↦ by linear_combination -e, fun e ↦ by linear_combination -e⟩
    rw [ringJumpRate_apply]
    by_cases h0 : x = y
    · subst h0; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]
      have hdist : ((if y = x + 1 then wFwd x else 0) +
          if x = y + 1 then wBwd y else 0) * (g y - g x) =
          (if y = x + 1 then wFwd x * (g y - g x) else 0) +
          (if x = y + 1 then wBwd y * (g y - g x) else 0) := by split_ifs <;> ring
      rw [hdist]
      congr 1
      simp only [hx]
  simp_rw [jumpGenerator_apply, hgen, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_add, Finset.sum_add_distrib]
  rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) (fun x ↦ pmf (x + 1) * (wBwd x * (g x -
      g (x + 1)))) (fun x ↦ pmf x * (wBwd (x - 1) * (g (x - 1) - g x))) (fun _ ↦ by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ringBondCurrent_apply]; ring
/-- `derridaSteadyMeasure` is jump-invariant for `ringJumpRate`. -/
theorem derridaSteadyMeasure_isJumpInvariant {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m)
    (hb : ∀ m, 0 ≤ wBwd m) :
    IsJumpInvariant (derridaSteadyMeasure wFwd wBwd) (ringJumpRate wFwd wBwd) := by
  have := derridaSteadyMeasure_isProbabilityMeasure hf hb; rw [isJumpInvariant_iff_sum]; intro g
  simp_rw [derridaSteadyMeasure_real_singleton hf hb, sum_mul_ringJumpRate_generator,
    ringBondCurrent_derridaSteadyState (fun m ↦ (hf m).ne') wBwd, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) (fun x ↦ g (x + 1)) g
      (fun _ ↦ rfl), sub_self, mul_zero]
/-- Any finite jump-invariant measure for `ringJumpRate` has constant bond current. -/
theorem ringBondCurrent_const_of_isJumpInvariant {μ : Measure (ZMod N)} [IsFiniteMeasure μ]
    {wFwd wBwd : ZMod N → ℝ} (hμ : IsJumpInvariant μ (ringJumpRate wFwd wBwd)) (m n : ZMod N) :
    ringBondCurrent wFwd wBwd (fun z ↦ μ.real {z}) m =
      ringBondCurrent wFwd wBwd (fun z ↦ μ.real {z}) n := by
  refine zmod_prop_of_succ (fun k ↦ ringBondCurrent wFwd wBwd (fun z ↦ μ.real {z}) m =
    ringBondCurrent wFwd wBwd (fun z ↦ μ.real {z}) k) rfl (fun k hk ↦ hk.trans ?_) n
  have h0 := (isJumpInvariant_iff_sum.mp hμ) (fun z ↦ if z = k + 1 then 1 else 0)
  rw [sum_mul_ringJumpRate_generator] at h0; simp only [mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  linarith
private lemma zmod_tele_sum {wFwd wBwd φ : ZMod N → ℝ} (hf : ∀ m, wFwd m ≠ 0) {K : ℝ}
    (hK : ∀ k, wFwd k * φ k - wBwd k * φ (k + 1) = K) :
    (1 - ∏ k : ZMod N, wBwd k / wFwd k) * φ 0 = K * ∑ k ∈ Finset.range N,
      (∏ j ∈ Finset.range k, wBwd (j : ZMod N) / wFwd (j : ZMod N)) / wFwd (k : ZMod N) := by
  let c : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, wBwd (j : ZMod N) / wFwd (j : ZMod N)
  have hs := Finset.sum_congr (s₁ := Finset.range N) rfl fun k _ ↦ show c k * φ (k : ZMod N) -
      c (k + 1) * φ ((k + 1 : ℕ) : ZMod N) = K * (c k / wFwd (k : ZMod N)) by
    have h1 := congrArg (c k * ·) (hK (k : ZMod N)); rw [Nat.cast_add, Nat.cast_one]
    dsimp only [c] at h1 ⊢; rw [Finset.prod_range_succ]; field_simp [hf _] at h1 ⊢; linarith
  rw [Finset.sum_range_sub' (fun k ↦ c k * φ (k : ZMod N)) N, ← Finset.mul_sum] at hs
  simpa [c, prod_range_zmod, sub_mul] using hs
/-- Uniqueness of invariant steady-state proportions $\pi_n r_m = \pi_m r_n$. -/
theorem measureReal_mul_derridaR_eq_of_isJumpInvariant {μ : Measure (ZMod N)} [IsFiniteMeasure μ]
    {wFwd wBwd : ZMod N → ℝ} (hf : ∀ m, 0 < wFwd m) (hb : ∀ m, 0 < wBwd m)
    (hμ : IsJumpInvariant μ (ringJumpRate wFwd wBwd)) (n m : ZMod N) :
    μ.real {n} * derridaR wFwd wBwd m = μ.real {m} * derridaR wFwd wBwd n := by
  let pmf : ZMod N → ℝ := fun z ↦ μ.real {z}; let J := ringBondCurrent wFwd wBwd pmf 0
  let R := derridaR wFwd wBwd; let P := 1 - ∏ z : ZMod N, wBwd z / wFwd z
  have hJ (k) : wFwd k * pmf k - wBwd k * pmf (k + 1) = J :=
    (ringBondCurrent_apply _ _ _ _).symm.trans (ringBondCurrent_const_of_isJumpInvariant hμ k 0)
  have hR (k) := derridaR_recurrence (fun z ↦ (hf z).ne') wBwd k
  have ht1 := zmod_tele_sum (fun z ↦ (hf z).ne') hJ
  have hrel : R 0 * J = pmf 0 * P := by
    by_cases hP : P = 0
    · have hP' : 1 - ∏ k : ZMod N, wBwd k / wFwd k = 0 := hP
      rw [hP', zero_mul] at ht1
      have hJ0 : J = 0 := (mul_eq_zero.mp ht1.symm).resolve_right (Finset.sum_pos (fun _ _ ↦
        div_pos (Finset.prod_pos fun _ _ ↦ div_pos (hb _) (hf _)) (hf _))
        (Finset.nonempty_range_iff.mpr (NeZero.ne N))).ne'
      simp [hP, hJ0]
    · linear_combination -ht1 + J * mul_left_cancel₀ hP (zmod_tele_sum (fun z ↦ (hf z).ne') hR)
  have hdz := zmod_prop_of_succ (fun k ↦ R 0 * pmf k - pmf 0 * R k = 0) (by ring) fun k hk ↦
    (mul_eq_zero.mp (show wBwd k * (R 0 * pmf (k + 1) - pmf 0 * R (k + 1)) = 0 by
      linear_combination wFwd k * hk - R 0 * hJ k + pmf 0 * hR k - hrel)).resolve_left (hb k).ne'
  exact mul_left_cancel₀ (derridaR_pos hf (fun z ↦ (hb z).le) 0).ne'
    (by linear_combination R m * hdz n - R n * hdz m)
/-- Ratio uniqueness $\pi_n / \pi_m = r_n / r_m$ for any nonzero finite invariant measure. -/
theorem derridaSteadyState_ratio_of_isJumpInvariant {μ : Measure (ZMod N)} [IsFiniteMeasure μ]
    {wFwd wBwd : ZMod N → ℝ} (hf : ∀ k, 0 < wFwd k) (hb : ∀ k, 0 < wBwd k)
    (hμ : IsJumpInvariant μ (ringJumpRate wFwd wBwd)) {m : ZMod N} (hm : 0 < μ.real {m})
    (n : ZMod N) : μ.real {n} / μ.real {m} = derridaR wFwd wBwd n / derridaR wFwd wBwd m := by
  rw [div_eq_div_iff hm.ne' (derridaR_pos hf (fun k ↦ (hb k).le) m).ne']
  linarith [measureReal_mul_derridaR_eq_of_isJumpInvariant hf hb hμ n m]
/-- Every invariant probability measure for `ringJumpRate` is `derridaSteadyMeasure`. -/
theorem derridaSteadyMeasure_eq_of_isJumpInvariant {μ : Measure (ZMod N)} [IsProbabilityMeasure μ]
    {wFwd wBwd : ZMod N → ℝ} (hf : ∀ k, 0 < wFwd k) (hb : ∀ k, 0 < wBwd k)
    (hμ : IsJumpInvariant μ (ringJumpRate wFwd wBwd)) : μ = derridaSteadyMeasure wFwd wBwd := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hsum : ∑ m : ZMod N, μ.real {m} = 1 := by
    simpa [integral_fintype, Measure.real_def] using
      (integral_const (1 : ℝ) (μ := μ)).trans (by simp)
  have hx : μ.real {x} = derridaSteadyState wFwd wBwd x := by
    rw [derridaSteadyState_apply, eq_div_iff (sum_derridaR_pos hf (fun k ↦ (hb k).le)).ne',
      ← mul_one (derridaR wFwd wBwd x), ← hsum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (measureReal_mul_derridaR_eq_of_isJumpInvariant hf hb hμ
      x m).trans (mul_comm _ _)
  rw [derridaSteadyMeasure_apply_singleton, ← hx, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {x})]
end
/-- **v1 typo witness (`eq:derrida_v`, fixed in v2 at `supp.tex:253`, Eq. (S1))**: keeping a free
index `n` inside the product fails on `ZMod 3`. -/
theorem erratum_derrida_product_counterexample :
    let wFwd : ZMod 3 → ℝ := ![2, 1, 1]; let wBwd : ZMod 3 → ℝ := fun _ ↦ 1
    let literalCurrent : ZMod 3 → ℝ := fun n ↦
      (1 - ∏ _m : ZMod 3, wBwd n / wFwd n) / ∑ k : ZMod 3, derridaR wFwd wBwd k
    (∀ n : ZMod 3, 0 < wFwd n ∧ 0 < wBwd n) ∧ derridaCurrent wFwd wBwd = 1 / 12 ∧
      0 < derridaCurrent wFwd wBwd ∧ literalCurrent 1 = 0 ∧ literalCurrent 0 ≠ literalCurrent 1 ∧
      ∀ n : ZMod 3, literalCurrent n ≠ derridaCurrent wFwd wBwd := by
  intro wFwd wBwd literalCurrent
  have hU3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hr (k : ZMod 3) : derridaR wFwd wBwd k = (wFwd k)⁻¹ * (1 + (wFwd (k + 1))⁻¹ +
      (wFwd (k + 1))⁻¹ * (wFwd (k + 2))⁻¹) := by
    rw [derridaR_apply, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
      show Finset.Ico 1 2 = {1} by decide, show Finset.Ico 1 (2 + 1) = {1, 2} by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide)]
    push_cast; simp only [wBwd]; ring
  have hsum : ∑ k : ZMod 3, derridaR wFwd wBwd k = 6 := by
    rw [hU3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp only [hr,
      show (0 : ZMod 3) + 1 = 1 ∧ (0 : ZMod 3) + 2 = 2 ∧ (1 : ZMod 3) + 1 = 2 ∧
        (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) + 2 = 1 by decide]
    norm_num [wFwd]
  have hcurr : derridaCurrent wFwd wBwd = 1 / 12 := by
    rw [derridaCurrent_def, hsum, hU3, Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]; simp [wFwd, wBwd]; norm_num
  have hlit0 : literalCurrent 0 = 7 / 48 := by simp [literalCurrent, hsum, wBwd, wFwd]; norm_num
  have hlit1 : literalCurrent 1 = 0 := by simp [literalCurrent, wBwd, wFwd]
  have hlit2 : literalCurrent 2 = 0 := by simp [literalCurrent, wBwd, wFwd]
  refine ⟨fun n ↦ ⟨?_, one_pos⟩, hcurr, by linarith, hlit1, by norm_num [hlit0, hlit1],
    fun n ↦ ?_⟩
  · rcases (by decide +revert : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [wFwd]
  · rcases (by decide +revert : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      norm_num [hlit0, hlit1, hlit2, hcurr]
end DerridaSteadyState

/-! ### 2. Schnakenberg identity, zero-disorder vanishing, and weak-disorder expansions -/
section WeakDisorder
private lemma one_ne_zero_zmod {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)); omega
private lemma two_ne_zero_zmod {N : ℕ} (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h)); omega
private lemma sum_zmod_eq_adj {M : ℕ} [NeZero M] (hM : 3 ≤ M) (x : ZMod M) (f : ZMod M → ℝ)
    (hf : ∀ y, y ≠ x + 1 → y ≠ x - 1 → f y = 0) : ∑ y : ZMod M, f y = f (x + 1) + f (x - 1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x + 1)), Finset.sum_eq_single (x - 1)
    (fun y hy hne ↦ hf y (Finset.mem_erase.mp hy).1 hne) fun h ↦ absurd (Finset.mem_erase.mpr
      ⟨fun e ↦ two_ne_zero_zmod hM (by linear_combination -e), Finset.mem_univ _⟩) h]
private lemma ringJumpRate_succ {N : ℕ} (hN : 3 ≤ N) (wFwd wBwd : ZMod N → ℝ) (x : ZMod N) :
    ringJumpRate wFwd wBwd x (x + 1) = wFwd x := by
  have h1 : x ≠ x + 1 := fun h ↦ one_ne_zero_zmod (N := N) (by omega) (by linear_combination -h)
  have h2 : x ≠ x + 1 + 1 := fun h ↦ two_ne_zero_zmod hN (by linear_combination -h)
  rw [ringJumpRate_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h), add_zero]
private lemma ringJumpRate_succ_symm {N : ℕ} (hN : 3 ≤ N) (wFwd wBwd : ZMod N → ℝ) (x : ZMod N) :
    ringJumpRate wFwd wBwd (x + 1) x = wBwd x := by
  have h1 : x + 1 ≠ x := fun h ↦ one_ne_zero_zmod (N := N) (by omega) (by linear_combination h)
  have h2 : x ≠ x + 1 + 1 := fun h ↦ two_ne_zero_zmod hN (by linear_combination -h)
  rw [ringJumpRate_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_add]
private lemma ringJumpRate_of_ne_adj {N : ℕ} (wFwd wBwd : ZMod N → ℝ) {x y : ZMod N}
    (h0 : y ≠ x) (h1 : y ≠ x + 1) (h2 : y ≠ x - 1) : ringJumpRate wFwd wBwd x y = 0 := by
  rw [ringJumpRate_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (h0.symm h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (h2 (by linear_combination -h)), add_zero]
private lemma ringJumpRate_adj_of_ne {N : ℕ} (wFwd wBwd : ZMod N → ℝ) {x y : ZMod N}
    (hne : x ≠ y) (h : ringJumpRate wFwd wBwd x y ≠ 0) : y = x + 1 ∨ x = y + 1 := by
  rw [ringJumpRate_apply, ite_eq_right_iff.mpr fun hc ↦ False.elim (hne hc)] at h
  by_cases h1 : y = x + 1
  · exact .inl h1
  · by_cases h2 : x = y + 1
    · exact .inr h2
    · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h1 hc),
        ite_eq_right_iff.mpr fun hc ↦ False.elim (h2 hc), add_zero] at h
      exact absurd rfl h
/-- Directed edge list of the fundamental ring cycle `ringCycle N`. -/
theorem cycleEdges_ringCycle (N : ℕ) [NeZero N] : cycleEdges (ringCycle N) =
    (List.range N).map fun k : ℕ ↦ ((k : ZMod N), (k : ZMod N) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [ringCycle_def, List.range_succ_eq_map, List.map_cons, cycleEdges_def]
  simp only [Nat.cast_zero, List.map_map, Function.comp_def]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_; have hi' : i < m + 1 := by simpa using hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with him | rfl
  · rcases i with _ | j <;> simp [List.getElem_append_left, him]
  · rcases i with _ | j
    · simp [Subsingleton.elim (1 : ZMod 1) 0]
    · simp only [List.getElem_zip, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
      refine Prod.ext (by push_cast; ring) ?_
      rw [show ((j + 1 : ℕ) : ZMod (j + 2)) + 1 = ((j + 2 : ℕ) : ZMod (j + 2)) by push_cast; ring,
        ZMod.natCast_self]
private lemma cdLin (a b : ℝ) : ContDiffAt ℝ (2 : ℕ) (fun ε : ℝ ↦ a + ε * b) 0 :=
  contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
private lemma derridaR_contDiffAt {N : ℕ} {h : ℝ} (hh : h ≠ 0) (ηFwd ηBwd : ZMod N → ℝ)
    (n : ZMod N) : ContDiffAt ℝ (2 : ℕ)
      (fun ε : ℝ ↦ derridaR (fun k ↦ h + ε * ηFwd k) (fun k ↦ h + ε * ηBwd k) n) 0 := by
  simp_rw [derridaR_def]; exact ((cdLin h _).inv (by simp [hh])).mul (contDiffAt_const.add
    (ContDiffAt.sum fun _ _ ↦ contDiffAt_prod fun _ _ ↦ (cdLin h _).div (cdLin h _)
      (by simp [hh])))
private lemma contDiffAt_two_sub_deriv_isBigO {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f 0) (hf0 : f 0 = 0) (hfd : HasDerivAt f c 0) :
    (fun ε : ℝ ↦ f ε - ε * c) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  obtain ⟨u, hu, hfu⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (by simp)).mp hf
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (by simpa [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] using hu)
  let B := Metric.ball (0 : ℝ) r; have hBn : B ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have htay := (taylor_isLittleO (convex_ball 0 r) (Metric.mem_ball_self hr)
    (hfu.mono hsub)).isBigO
  rw [nhdsWithin_eq_nhds.mpr hBn] at htay
  have hev : taylorWithinEval f 2 B 0 =
      fun ε ↦ ε * c + (2⁻¹ * iteratedDerivWithin 2 f B 0) * ε ^ 2 := by
    ext ε; simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one,
      sub_zero, inv_one, mul_one, one_mul, smul_eq_mul, iteratedDerivWithin_zero,
      iteratedDerivWithin_one, hf0, derivWithin_of_mem_nhds hBn, hfd.deriv]; norm_num; ring
  exact ((hev ▸ htay).add ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ (ε - 0) ^ 2)
    (𝓝 0)).const_mul_left (2⁻¹ * iteratedDerivWithin 2 f B 0))).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring)
private lemma mul_isBigO_cube {f g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : (fun ε ↦ f ε - ε * c₁) =O[𝓝 0] (fun ε ↦ ε ^ 2))
    (hg : (fun ε ↦ g ε - ε * c₂) =O[𝓝 0] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ f ε * g ε - ε ^ 2 * (c₁ * c₂)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  have h1 (c : ℝ) : (fun ε : ℝ ↦ ε * c) =O[𝓝 0] (fun ε : ℝ ↦ ε) :=
    ((Asymptotics.isBigO_refl _ _).const_mul_left c).congr'
      (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
  exact (((((h1 c₁).mul hg).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)).add
    ((hf.mul (h1 c₂)).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring))).add
    (((hf.mul hg).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)).trans
      (Asymptotics.isLittleO_pow_pow (by norm_num : 3 < 4)).isBigO)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
section
variable {N : ℕ} [NeZero N]
/-- Cycle affinity of the fundamental $N$-site ring cycle (`main.tex:289, 320`). -/
theorem cycleAffinity_ringJumpRate_ringCycle (hN : 3 ≤ N) (wFwd wBwd : ZMod N → ℝ) :
    cycleAffinity (ringJumpRate wFwd wBwd) (ringCycle N) =
      Real.log ((∏ n : ZMod N, wFwd n) / ∏ n : ZMod N, wBwd n) := by
  have hl (f : ZMod N → ℝ) : ((List.range N).map fun k : ℕ ↦ f (k : ZMod N)).prod =
      ∏ n : ZMod N, f n := by
    rw [← prod_range_zmod]; suffices ∀ m, ((List.range m).map fun k : ℕ ↦ f (k : ZMod N)).prod =
        ∏ k ∈ Finset.range m, f (k : ZMod N) from this N
    intro m; induction m with | zero => simp | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp
  rw [cycleAffinity_def, cycleEdges_ringCycle, List.map_map, List.map_map, ← hl wFwd, ← hl wBwd]
  congr 2 <;> exact congrArg List.prod (List.map_congr_left fun k _ ↦ by
    first | exact ringJumpRate_succ hN _ _ _ | exact ringJumpRate_succ_symm hN _ _ _)
/-- Additive log-ratio form $A = \sum_n \log(w_{n, n+1} / w_{n+1, n})$ of ring cycle affinity. -/
theorem cycleAffinity_ringJumpRate_eq_sum_log (hN : 3 ≤ N) {wFwd wBwd : ZMod N → ℝ}
    (hf : ∀ n, 0 < wFwd n) (hb : ∀ n, 0 < wBwd n) :
    cycleAffinity (ringJumpRate wFwd wBwd) (ringCycle N) =
      ∑ n : ZMod N, Real.log (wFwd n / wBwd n) := by
  rw [cycleAffinity_ringJumpRate_ringCycle hN, Real.log_div (Finset.prod_pos fun n _ ↦ hf n).ne'
    (Finset.prod_pos fun n _ ↦ hb n).ne', Real.log_prod (fun n _ ↦ (hf n).ne'),
    Real.log_prod (fun n _ ↦ (hb n).ne'), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ (Real.log_div (hf n).ne' (hb n).ne').symm
/-- **1D Schnakenberg identity** (`main.tex:319`): $\dot{S}_i = J \cdot A$. -/
theorem ring_markovEntropyProduction_eq_current_mul_affinity (hN : 3 ≤ N)
    {wFwd wBwd : ZMod N → ℝ} (hf : ∀ n, 0 < wFwd n) (hb : ∀ n, 0 < wBwd n) :
    markovEntropyProduction (derridaSteadyMeasure wFwd wBwd) (ringJumpRate wFwd wBwd) =
      derridaCurrent wFwd wBwd * cycleAffinity (ringJumpRate wFwd wBwd) (ringCycle N) := by
  have := derridaSteadyMeasure_isProbabilityMeasure hf fun n ↦ (hb n).le
  let μ := derridaSteadyMeasure wFwd wBwd; let q := ringJumpRate wFwd wBwd
  let J := derridaCurrent wFwd wBwd
  have hr1 (u : ZMod N) : q u (u + 1) = wFwd u := ringJumpRate_succ hN wFwd wBwd u
  have hr2 (u : ZMod N) : q (u + 1) u = wBwd u := ringJumpRate_succ_symm hN wFwd wBwd u
  have hπ (z) := derridaSteadyMeasure_real_singleton hf (fun n ↦ (hb n).le) z
  have hsym : ∀ ⦃x y : ZMod N⦄, x ≠ y → (0 < q x y ↔ 0 < q y x) := by
    suffices ∀ u v : ZMod N, u ≠ v → 0 < q u v → 0 < q v u from
      fun x y h ↦ ⟨this x y h, this y x h.symm⟩
    intro u v huv hp; rcases ringJumpRate_adj_of_ne wFwd wBwd huv hp.ne' with rfl | rfl
    exacts [hr2 u ▸ hb u, hr1 v ▸ hf v]
  have hq := ringJumpRate_hasNonnegOffDiag (fun n ↦ (hf n).le) fun n ↦ (hb n).le
  have hinv := derridaSteadyMeasure_isJumpInvariant hf fun n ↦ (hb n).le
  change markovEntropyProduction μ q = J * cycleAffinity q (ringCycle N)
  rw [hinv.markovEntropyProduction_eq_sum_log_rate_div hq
    (fun x ↦ hπ x ▸ derridaSteadyState_pos hf (fun n ↦ (hb n).le) x) hsym]
  have hnet (x) : netCurrent μ q x (x + 1) = J := by
    rw [netCurrent_apply, edgeCurrent_apply, edgeCurrent_apply, hπ, hπ, hr1, hr2,
      mul_comm _ (wFwd x), mul_comm _ (wBwd x), ← ringBondCurrent_apply]
    exact ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne') wBwd x
  have hrow (x) : (∑ y : ZMod N, netCurrent μ q x y * Real.log (q x y / q y x)) =
      J * Real.log (wFwd x / wBwd x) + J * Real.log (wFwd (x - 1) / wBwd (x - 1)) := by
    rw [sum_zmod_eq_adj hN x _ fun y h1 h2 ↦ by
      rcases eq_or_ne y x with rfl | hy0
      · rw [netCurrent_self, zero_mul]
      · have hq0 : q x y = 0 := ringJumpRate_of_ne_adj wFwd wBwd hy0 h1 h2
        rw [hq0, zero_div, Real.log_zero, mul_zero]]
    have hnet' := hnet (x - 1); have hr1' := hr1 (x - 1); have hr2' := hr2 (x - 1)
    rw [sub_add_cancel] at hnet' hr1' hr2'
    rw [hnet, netCurrent_antisymm, hnet', hr1, hr2, hr1', hr2',
      ← inv_div (wFwd (x - 1)) (wBwd (x - 1)), Real.log_inv]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight (1 : ZMod N))
      (fun x ↦ Real.log (wFwd (x - 1) / wBwd (x - 1))) (fun x ↦ Real.log (wFwd x / wBwd x))
      (fun _ ↦ rfl)]
  dsimp only [q]; rw [cycleAffinity_ringJumpRate_eq_sum_log hN hf hb]; ring
/-- Uniform unnormalized Derrida weights $r_n = N / h$ at zero disorder. -/
theorem derridaR_const {h : ℝ} (hh : h ≠ 0) (n : ZMod N) :
    derridaR (fun _ ↦ h) (fun _ ↦ h) n = (N : ℝ) / h := by
  rw [derridaR_apply]; simp [div_self hh, show (1 : ℝ) + ((N - 1 : ℕ) : ℝ) = (N : ℝ) by
    rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]; ring, div_eq_inv_mul]
/-- Zero-disorder vanishing of the Derrida current: $J = 0$ for uniform rates. -/
theorem derridaCurrent_const (h : ℝ) :
    derridaCurrent (fun _ : ZMod N ↦ h) (fun _ : ZMod N ↦ h) = 0 := by
  rw [derridaCurrent_def]; by_cases hh : h = 0 <;> simp [hh, div_self]
/-- Uniform steady-state probabilities $\pi_n = 1 / N$ at zero disorder (`h ≠ 0`). -/
theorem derridaSteadyState_const {h : ℝ} (hh : h ≠ 0) (n : ZMod N) :
    derridaSteadyState (fun _ ↦ h) (fun _ ↦ h) n = 1 / (N : ℝ) := by
  rw [derridaSteadyState_apply, derridaR_const hh n]; simp_rw [derridaR_const hh,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hh, nz N]
/-- Zero-disorder vanishing of microscopic entropy production (`0 < h`, `3 ≤ N`). -/
theorem ring_markovEntropyProduction_const (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h) :
    markovEntropyProduction (derridaSteadyMeasure (fun _ : ZMod N ↦ h) (fun _ : ZMod N ↦ h))
      (ringJumpRate (fun _ : ZMod N ↦ h) (fun _ : ZMod N ↦ h)) = 0 := by
  rw [ring_markovEntropyProduction_eq_current_mul_affinity hN (fun _ ↦ hh) (fun _ ↦ hh),
    derridaCurrent_const, zero_mul]
private lemma weak_rates_eventually_pos {h : ℝ} (hh : 0 < h) (ηFwd ηBwd : ZMod N → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ n : ZMod N, 0 < h + ε * ηFwd n ∧ 0 < h + ε * ηBwd n :=
  eventually_all.mpr fun n ↦
    have ht (c : ℝ) : Tendsto (fun ε : ℝ ↦ h + ε * c) (𝓝 0) (𝓝 h) := by
      simpa using (tendsto_const_nhds (x := h)).add
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mul_const c)
    ((ht _).eventually (Ioi_mem_nhds hh)).and ((ht _).eventually (Ioi_mem_nhds hh))
/-- Explicit weak-disorder bound for the ring cycle affinity around uniform rate `h > 0`. -/
theorem affinity_weakDisorder_bound (hN : 3 ≤ N) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {ηFwd ηBwd : ZMod N → ℝ} (hη : ∀ n, |ηFwd n| ≤ M ∧ |ηBwd n| ≤ M)
    {ε : ℝ} (hε : |ε| ≤ h / (8 * (M + 1))) :
    |cycleAffinity (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringCycle N) - (ε / h) * ∑ n : ZMod N, (ηFwd n - ηBwd n)| ≤
      (N : ℝ) * (36 * M ^ 2 / h ^ 2) * ε ^ 2 := by
  have hεM : |ε| * M ≤ h / 2 := (mul_le_mul hε (by linarith : M ≤ 4 * (M + 1)) hM
    (by positivity)).trans_eq (by field_simp; ring)
  have hh2 : 4 * M / h * |ε| ≤ 1 / 2 := ((mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq
    (show 4 * M / h * (h / (8 * (M + 1))) = M / (2 * (M + 1)) by field_simp; ring)).trans
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hb1 {c : ℝ} (hc : |c| ≤ M) : h / 2 ≤ h + ε * c := by
    linarith [(abs_le.mp ((abs_mul ε c).symm ▸ (mul_le_mul_of_nonneg_left hc
      (abs_nonneg ε)).trans hεM)).1]
  rw [cycleAffinity_ringJumpRate_eq_sum_log hN (fun n ↦ by linarith [hb1 (hη n).1])
    (fun n ↦ by linarith [hb1 (hη n).2]), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
    (show (∑ _n : ZMod N, 36 * M ^ 2 / h ^ 2 * ε ^ 2) = (N : ℝ) * (36 * M ^ 2 / h ^ 2) * ε ^ 2
      by simp [ZMod.card]; ring))
  have hblo := hb1 (hη n).2; have hbp : 0 < h + ε * ηBwd n := by linarith
  have hd : |ηFwd n - ηBwd n| ≤ 2 * M := (abs_sub _ _).trans (by linarith [(hη n).1, (hη n).2])
  let u := ε * (ηFwd n - ηBwd n) / (h + ε * ηBwd n)
  have hdiv : |u| ≤ 4 * M / h * |ε| := by
    rw [abs_div, abs_mul, abs_of_pos hbp]; exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (by linarith) hblo).trans_eq (by ring)
  have hlog_u : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    have hup : 0 < 1 + u := by linarith [(abs_le.mp (hdiv.trans hh2)).1]
    have hdiff' : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by field_simp [hup.ne']; ring
    have hdiv' : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hup]; nlinarith [sq_nonneg u, (abs_le.mp (hdiv.trans hh2)).1]
    exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hup],
      by linarith [Real.log_le_sub_one_of_pos hup, sq_nonneg u]⟩
  have hrem : |u - (ε / h) * (ηFwd n - ηBwd n)| ≤ 4 * M ^ 2 / h ^ 2 * ε ^ 2 := by
    rw [show u - (ε / h) * (ηFwd n - ηBwd n) = -(ε ^ 2 * ηBwd n * (ηFwd n - ηBwd n) /
      (h * (h + ε * ηBwd n))) by dsimp only [u]; field_simp [hh.ne', hbp.ne']; ring,
      abs_neg, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (mul_pos hh hbp)]
    exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hη n).2
      (sq_nonneg _)) hd (abs_nonneg _) (by positivity)) (by positivity)
      (mul_le_mul_of_nonneg_left hblo hh.le)).trans_eq (by rw [sq_abs]; ring)
  have hu_sq : 2 * u ^ 2 ≤ 32 * M ^ 2 / h ^ 2 * ε ^ 2 := by
    rw [← sq_abs u]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiv 2)
      (by norm_num)).trans_eq (by rw [mul_pow, sq_abs]; ring)
  rw [show (h + ε * ηFwd n) / (h + ε * ηBwd n) = 1 + u by
      dsimp only [u]; field_simp [hbp.ne']; ring,
    show Real.log (1 + u) - (ε / h) * (ηFwd n - ηBwd n) =
      (Real.log (1 + u) - u) + (u - (ε / h) * (ηFwd n - ηBwd n)) by ring]
  exact (abs_add_le _ _).trans <| (add_le_add (hlog_u.trans hu_sq) hrem).trans_eq (by ring)
/-- Weak-disorder expansion of `cycleAffinity` around uniform rate `h > 0`. -/
theorem affinity_weakDisorder_isBigO (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h) (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ cycleAffinity (ringJumpRate (fun n ↦ h + ε * ηFwd n)
      (fun n ↦ h + ε * ηBwd n)) (ringCycle N) - (ε / h) * ∑ n : ZMod N, (ηFwd n - ηBwd n))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let M := ∑ n : ZMod N, (|ηFwd n| + |ηBwd n|)
  have hle (n) := Finset.single_le_sum (f := fun k ↦ |ηFwd k| + |ηBwd k|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ n)
  rw [Asymptotics.isBigO_iff]; refine ⟨(N : ℝ) * (36 * M ^ 2 / h ^ 2),
    Metric.eventually_nhds_iff.mpr ⟨h / (8 * (M + 1)), by positivity, fun ε hε ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]; rw [Real.dist_eq, sub_zero] at hε
  exact affinity_weakDisorder_bound hN hh (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun n ↦ ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hle n),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hle n)⟩) hε.le
private lemma derridaCurrent_contDiffAt_and_hasDerivAt {h : ℝ} (hh : 0 < h)
    (ηFwd ηBwd : ZMod N → ℝ) : ContDiffAt ℝ (2 : ℕ)
      (fun ε : ℝ ↦ derridaCurrent (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n)) 0 ∧
      HasDerivAt (fun ε : ℝ ↦ derridaCurrent (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        ((∑ n : ZMod N, (ηFwd n - ηBwd n)) / (N : ℝ) ^ 2) 0 := by
  let S := ∑ n : ZMod N, (ηFwd n - ηBwd n); let wF : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηFwd n
  let wB : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηBwd n
  let Den : ℝ → ℝ := fun ε ↦ ∑ n : ZMod N, derridaR (wF ε) (wB ε) n
  have hDen0 : Den 0 = (N : ℝ) ^ 2 / h := by
    simp only [Den, wF, wB, zero_mul, add_zero, derridaR_const hh.ne', Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  have hDen0_ne : Den 0 ≠ 0 := hDen0 ▸ div_ne_zero (pow_ne_zero 2 (nz N)) hh.ne'
  have hDen_cd : ContDiffAt ℝ (2 : ℕ) Den 0 :=
    ContDiffAt.sum fun n _ ↦ derridaR_contDiffAt hh.ne' ηFwd ηBwd n
  have hq (m) : HasDerivAt (fun ε ↦ wB ε m / wF ε m) ((ηBwd m - ηFwd m) / h) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (ηBwd m)).const_add h |>.div
      (((hasDerivAt_id (0 : ℝ)).mul_const (ηFwd m)).const_add h) (by simp [hh.ne'])).congr_deriv
      (by simp; field_simp [hh.ne'])
  have hP : HasDerivAt (fun ε ↦ ∏ m : ZMod N, wB ε m / wF ε m) (-(S / h)) 0 := by
    refine (HasDerivAt.fun_finsetProd fun m _ ↦ hq m).congr_deriv ?_
    simp only [wF, wB, zero_mul, add_zero, div_self hh.ne', Finset.prod_const_one, one_smul, S,
      ← Finset.sum_div, ← neg_div, ← Finset.sum_neg_distrib]
    exact congrArg (· / h) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [derridaCurrent_def]
  refine ⟨(contDiffAt_const.sub (contDiffAt_prod fun _ _ ↦ (cdLin h _).div (cdLin h _)
      (by simp [hh.ne']))).div hDen_cd hDen0_ne, (((hasDerivAt_const 0 (1 : ℝ)).sub hP).div
    (hDen_cd.differentiableAt (by norm_num)).hasDerivAt hDen0_ne).congr_deriv ?_⟩
  rw [zero_sub, show ((fun _ : ℝ ↦ (1 : ℝ)) - fun ε ↦ ∏ m : ZMod N, wB ε m / wF ε m) 0 = 0 by
    simp [wF, wB, div_self (pow_ne_zero N hh.ne')], zero_mul, sub_zero, hDen0]
  dsimp only [S]; field_simp [hh.ne', nz N]
/-- Weak-disorder asymptotic expansion (`eq:st_st_flux1d`, Eq. (S3), `supp.tex:264`). -/
theorem derridaCurrent_weakDisorder_isBigO {h : ℝ} (hh : 0 < h) (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ derridaCurrent (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n) -
      (ε / (N : ℝ) ^ 2) * ∑ n : ZMod N, (ηFwd n - ηBwd n)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  obtain ⟨hcd, hd⟩ := derridaCurrent_contDiffAt_and_hasDerivAt hh ηFwd ηBwd
  exact (contDiffAt_two_sub_deriv_isBigO hcd (by simp [derridaCurrent_const h]) hd).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
/-- Linear-response relation $J(\varepsilon) = (h / N^2) A(\varepsilon) + O(\varepsilon^2)$. -/
theorem derridaCurrent_weakDisorder_affinity_isBigO (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h)
    (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ derridaCurrent (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n) -
      (h / (N : ℝ) ^ 2) * cycleAffinity
        (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n)) (ringCycle N))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  refine ((derridaCurrent_weakDisorder_isBigO hh ηFwd ηBwd).sub
    ((affinity_weakDisorder_isBigO hN hh ηFwd ηBwd).const_mul_left (h / (N : ℝ) ^ 2))).congr'
    (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl; field_simp [hh.ne', nz N]; ring
/-- Weak-disorder entropy production expansion (`eq:st_st_etrprd1d`, Eq. (8) at `main.tex:332`,
Eq. (S4) at `supp.tex:269`). -/
theorem ring_entropyProduction_weakDisorder_isBigO (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h)
    (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ markovEntropyProduction
        (derridaSteadyMeasure (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n)) -
      (ε ^ 2 / (h * (N : ℝ) ^ 2)) * (∑ n : ZMod N, (ηFwd n - ηBwd n)) ^ 2) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
  let S := ∑ n : ZMod N, (ηFwd n - ηBwd n); let wF : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηFwd n
  let wB : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηBwd n
  have hJ : (fun ε ↦ derridaCurrent (wF ε) (wB ε) - ε * (S / (N : ℝ) ^ 2)) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := (derridaCurrent_weakDisorder_isBigO hh ηFwd ηBwd).congr'
    (Eventually.of_forall fun _ ↦ by simp only [wF, wB, S]; ring) EventuallyEq.rfl
  have hA : (fun ε ↦ cycleAffinity (ringJumpRate (wF ε) (wB ε)) (ringCycle N) -
      ε * (S / h)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := (affinity_weakDisorder_isBigO hN hh ηFwd
    ηBwd).congr' (Eventually.of_forall fun _ ↦ by simp only [wF, wB, S]; ring) EventuallyEq.rfl
  have hprod : (fun ε ↦ derridaCurrent (wF ε) (wB ε) * cycleAffinity (ringJumpRate (wF ε) (wB ε))
      (ringCycle N) - (ε ^ 2 / (h * (N : ℝ) ^ 2)) * S ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (mul_isBigO_cube hJ hA).congr' (Eventually.of_forall fun _ ↦ by
      field_simp [hh.ne', nz N]) EventuallyEq.rfl
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [weak_rates_eventually_pos hh ηFwd ηBwd] with ε hε
  rw [ring_markovEntropyProduction_eq_current_mul_affinity hN
    (fun n ↦ (hε n).1) (fun n ↦ (hε n).2)]
end
end WeakDisorder

/-! ### 3. Hurst scaling and chi-squared law -/
section HurstAndChiSquared
/-- Leading-order weak-disorder 1D ring entropy production. -/
def leadingRingEntropyProd {Ω : Type*} {N : ℕ} [NeZero N] (h : ℝ) (ζFwd ζBwd : ZMod N → Ω → ℝ)
    (ω : Ω) : ℝ := (h * (N : ℝ) ^ 2)⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2
/-- Definitional expansion of `leadingRingEntropyProd`. -/
theorem leadingRingEntropyProd_def {Ω : Type*} {N : ℕ} [NeZero N] (h : ℝ)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (ω : Ω) : leadingRingEntropyProd h ζFwd ζBwd ω =
      (h * (N : ℝ) ^ 2)⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2 := by rfl
/-- Pointwise evaluation of `leadingRingEntropyProd`. -/
@[simp, grind =] theorem leadingRingEntropyProd_apply {Ω : Type*} {N : ℕ} [NeZero N] (h : ℝ)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (ω : Ω) : leadingRingEntropyProd h ζFwd ζBwd ω =
      (h * (N : ℝ) ^ 2)⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2 := by rfl
/-- For $H \in (0, 1)$, $-2 < 2H - 2 < 0$ and the Hurst scaling vanishes as $N \to \infty$. -/
theorem hurst_exponent_bounds_and_tendsto {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (c : ℝ) :
    -2 < 2 * H - 2 ∧ 2 * H - 2 < 0 ∧
      Tendsto (fun N : ℕ ↦ c * (N : ℝ) ^ (2 * H - 2)) atTop (𝓝 0) :=
  ⟨by linarith, by linarith, by
    simpa [mul_zero] using tendsto_const_nhds.mul (((tendsto_rpow_neg_atTop
      (by linarith : (0 : ℝ) < 2 - 2 * H)).comp tendsto_natCast_atTop_atTop).congr fun _ ↦
      by dsimp; ring_nf)⟩
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- **Hurst scaling law** (`eq:hurst_scaling`, Eq. (S5), `supp.tex:280`). -/
theorem integral_leadingRingEntropyProd_eq_hurst {N : ℕ} [NeZero N] {h σ H : ℝ} (hh : h ≠ 0)
    (ζFwd ζBwd : ZMod N → Ω → ℝ)
    (hvar : ∫ ω, (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2 ∂P = σ ^ 2 * (N : ℝ) ^ (2 * H)) :
    ∫ ω, leadingRingEntropyProd h ζFwd ζBwd ω ∂P = (σ ^ 2 / h) * (N : ℝ) ^ (2 * H - 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  simp_rw [leadingRingEntropyProd_apply, integral_const_mul, hvar, Real.rpow_sub hNpos,
    (by norm_cast : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ))]; field_simp [hh, hNpos.ne']
private lemma integral_sum_sq_eq_card_mul_of_uncorrelated [IsProbabilityMeasure P] {N : ℕ}
    [NeZero N] {ν : ZMod N → Ω → ℝ} {v : ℝ} (h2 : ∀ n, MemLp (ν n) 2 P) (hmean : ∀ n, P[ν n] = 0)
    (hvar : ∀ n, Var[ν n; P] = v) (hcov : ∀ m n, m ≠ n → cov[ν m, ν n; P] = 0) :
    ∫ ω, (∑ n : ZMod N, ν n ω) ^ 2 ∂P = (N : ℝ) * v := by
  have hint0 : P[fun ω ↦ ∑ n : ZMod N, ν n ω] = 0 := (integral_finsetSum _ fun n _ ↦
    (h2 n).integrable one_le_two).trans (Finset.sum_eq_zero fun n _ ↦ hmean n)
  rw [← variance_of_integral_eq_zero (memLp_finsetSum _ fun n _ ↦ h2 n).aemeasurable hint0,
    variance_fun_sum h2, Finset.sum_congr rfl fun m _ ↦ Finset.sum_eq_single (M := ℝ) m
      (fun n _ hnm ↦ hcov m n hnm.symm) fun hm ↦ absurd (Finset.mem_univ m) hm]
  simp [covariance_self (h2 _).aemeasurable, hvar, ZMod.card]
/-- Uncorrelated increment specialization ($H = 1/2$, $\delta = -1$) of Hurst scaling. -/
theorem integral_leadingRingEntropyProd_uncorrelated [IsProbabilityMeasure P] {N : ℕ} [NeZero N]
    {h v : ℝ} (hh : h ≠ 0) (ζFwd ζBwd : ZMod N → Ω → ℝ)
    (h2 : ∀ n, MemLp (fun ω ↦ ζFwd n ω - ζBwd n ω) 2 P)
    (hmean : ∀ n, P[fun ω ↦ ζFwd n ω - ζBwd n ω] = 0)
    (hvar : ∀ n, Var[fun ω ↦ ζFwd n ω - ζBwd n ω; P] = v) (hcov : ∀ m n, m ≠ n →
      cov[fun ω ↦ ζFwd m ω - ζBwd m ω, fun ω ↦ ζFwd n ω - ζBwd n ω; P] = 0) :
    ∫ ω, leadingRingEntropyProd h ζFwd ζBwd ω ∂P = v / (h * (N : ℝ)) := by
  simp_rw [leadingRingEntropyProd_apply, integral_const_mul,
    integral_sum_sq_eq_card_mul_of_uncorrelated h2 hmean hvar hcov]; field_simp [hh, nz N]
/-- Uncorrelated edge-perturbation expectation ($2 \lambda / (h N)$). -/
theorem integral_leadingRingEntropyProd_edge_uncorrelated [IsProbabilityMeasure P] {N : ℕ}
    [NeZero N] {h lam : ℝ} (hh : h ≠ 0) (ζFwd ζBwd : ZMod N → Ω → ℝ)
    (hf2 : ∀ n, MemLp (ζFwd n) 2 P) (hb2 : ∀ n, MemLp (ζBwd n) 2 P) (hfmean : ∀ n, P[ζFwd n] = 0)
    (hbmean : ∀ n, P[ζBwd n] = 0) (hfvar : ∀ n, Var[ζFwd n; P] = lam)
    (hbvar : ∀ n, Var[ζBwd n; P] = lam) (hff : ∀ m n, m ≠ n → cov[ζFwd m, ζFwd n; P] = 0)
    (hbb : ∀ m n, m ≠ n → cov[ζBwd m, ζBwd n; P] = 0) (hfb : ∀ m n, cov[ζFwd m, ζBwd n; P] = 0) :
    ∫ ω, leadingRingEntropyProd h ζFwd ζBwd ω ∂P = 2 * lam / (h * (N : ℝ)) := by
  have hsq := integral_sum_sq_eq_card_mul_of_uncorrelated (ν := fun n ω ↦ ζFwd n ω - ζBwd n ω)
    (v := 2 * lam) (fun n ↦ (hf2 n).sub (hb2 n)) (fun n ↦ by
      rw [integral_sub ((hf2 n).integrable one_le_two) ((hb2 n).integrable one_le_two),
        hfmean, hbmean, sub_zero])
    (fun n ↦ by rw [variance_fun_sub (hf2 n) (hb2 n), hfvar, hbvar, hfb]; ring) fun m n hmn ↦ by
      rw [covariance_fun_sub_fun_sub (hf2 m) (hb2 m) (hf2 n) (hb2 n), hff m n hmn, hfb m n,
        covariance_comm (ζBwd m) (ζFwd n), hfb n m, hbb m n hmn]; ring
  simp_rw [leadingRingEntropyProd_apply, integral_const_mul, hsq]; field_simp [hh, nz N]
/-- **Chi-squared law** (`supp.tex`): $(h N^2 / v) \dot{S}_i^{(2)} \sim \chi^2_1$. -/
theorem hasLaw_leadingRingEntropyProd_chiSquared {N : ℕ} [NeZero N] {h v : ℝ} (hh : 0 < h)
    (hv : 0 < v) (ζFwd ζBwd : ZMod N → Ω → ℝ)
    (hS : HasLaw (fun ω ↦ ∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) (gaussianReal 0 ⟨v, hv.le⟩) P) :
    HasLaw (fun ω ↦ (h * (N : ℝ) ^ 2 / v) * leadingRingEntropyProd h ζFwd ζBwd ω)
      (chiSquaredMeasure 1) P := by
  have hv_eq : NNReal.mk ((√v)⁻¹ ^ 2) (sq_nonneg _) * ⟨v, hv.le⟩ = 1 := Subtype.ext <| by
    change (√v)⁻¹ ^ 2 * v = 1; rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have hunit : HasLaw (fun ω ↦ (√v)⁻¹ * ∑ n : ZMod N, (ζFwd n ω - ζBwd n ω))
      (gaussianReal 0 1) P := by
    have h2 := gaussianReal_const_mul hS (√v)⁻¹; rwa [mul_zero, hv_eq] at h2
  refine (HasLaw.fun_comp ⟨by fun_prop, gaussianReal_map_sq⟩ hunit).congr (Eventually.of_forall
    fun ω ↦ ?_); dsimp only; rw [leadingRingEntropyProd_apply, mul_pow, inv_pow,
    Real.sq_sqrt hv.le]; field_simp [hh.ne', nz N, hv.ne']
end
end HurstAndChiSquared

/-! ### 4. 1D block coarse graining, L-independence, and Erratum #2 -/
section CoarseGraining1D
/-- Upper boundary microstate index `(α.val + 1) * L - 1` of block `α : ZMod K` in `ZMod N`. -/
def ringBlockBoundary (N L K : ℕ) (α : ZMod K) : ZMod N := (((α.val + 1) * L - 1 : ℕ) : ZMod N)
/-- Definitional expansion of `ringBlockBoundary`. -/
theorem ringBlockBoundary_def (N L K : ℕ) (α : ZMod K) :
    ringBlockBoundary N L K α = (((α.val + 1) * L - 1 : ℕ) : ZMod N) := by rfl
/-- Pointwise evaluation of `ringBlockBoundary`. -/
@[simp, grind =] theorem ringBlockBoundary_apply (N L K : ℕ) (α : ZMod K) :
    ringBlockBoundary N L K α = (((α.val + 1) * L - 1 : ℕ) : ZMod N) := by rfl
private lemma ringBlockPartition_succ {N L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hN : N = L * K)
    (n : ZMod N) : ringBlockPartition N L K (n + 1) = if n.val % L + 1 < L then
      ringBlockPartition N L K n else ringBlockPartition N L K n + 1 := by
  have : NeZero N := ⟨by nlinarith⟩; have : NeZero K := ⟨by omega⟩
  have hdm := Nat.div_add_mod n.val L
  have hqlt : n.val / L < K := Nat.div_lt_of_lt_mul ((ZMod.val_lt n).trans_eq hN)
  rw [ringBlockPartition_apply, ringBlockPartition_apply, show n + 1 = ((n.val + 1 : ℕ) : ZMod N)
    by nth_rw 1 [← ZMod.natCast_zmod_val n]; push_cast; ring]; split_ifs with hr
  · rw [ZMod.val_natCast_of_lt (by nlinarith), show (n.val + 1) / L = n.val / L by
      rw [show n.val + 1 = L * (n.val / L) + (n.val % L + 1) by linarith, Nat.mul_add_div hL,
        Nat.div_eq_of_lt hr, add_zero]]
  · have hsum : n.val + 1 = (n.val / L + 1) * L := by have := Nat.mod_lt n.val hL; nlinarith
    by_cases htop : n.val / L + 1 < K
    · rw [ZMod.val_natCast_of_lt (Nat.lt_of_lt_of_eq (by nlinarith) hN.symm), hsum,
        Nat.mul_div_left _ hL]; push_cast; rfl
    · rw [show ((n.val + 1 : ℕ) : ZMod N) = 0 by rw [hsum, show n.val / L + 1 = K by omega,
        mul_comm K L, ← hN, ZMod.natCast_self], ZMod.val_zero, Nat.zero_div, Nat.cast_zero,
        show (((n.val / L : ℕ) : ZMod K) + 1) = ((K : ℕ) : ZMod K) by
          rw [← Nat.cast_one, ← Nat.cast_add, show n.val / L + 1 = K by omega], ZMod.natCast_self]
/-- Uniqueness of the boundary transition edge exiting block `α` to block `α + 1`. -/
theorem ringBlockPartition_boundary {N L K : ℕ} (hL : 1 ≤ L) (hK : 2 ≤ K) (hN : N = L * K)
    (α : ZMod K) (n : ZMod N) : (ringBlockPartition N L K n = α ∧
      ringBlockPartition N L K (n + 1) = α + 1) ↔ n = ringBlockBoundary N L K α := by
  have : NeZero N := ⟨by nlinarith⟩; have : NeZero K := ⟨by omega⟩; constructor
  · rintro ⟨hn1, hn2⟩
    have hq : n.val / L = α.val := by
      rw [ringBlockPartition_apply] at hn1
      simpa [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul ((ZMod.val_lt n).trans_eq hN))] using
        congrArg ZMod.val hn1
    have hr : n.val % L = L - 1 := by
      have hs := ringBlockPartition_succ hL (by omega) hN n; rw [hn1, hn2] at hs
      split_ifs at hs with h
      · exact False.elim (one_ne_zero_zmod hK (by linear_combination hs))
      · have := Nat.mod_lt n.val hL; omega
    rw [ringBlockBoundary_apply, ← ZMod.natCast_zmod_val n]; congr 1
    have hdm := Nat.div_add_mod n.val L; rw [hq, hr] at hdm
    nlinarith [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos α.val) hL), Nat.sub_add_cancel hL]
  · rintro rfl
    have hblt : (α.val + 1) * L - 1 < N := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos
      (Nat.succ_pos _) hL) Nat.one_pos) <| by
      rw [hN, mul_comm L K]; exact Nat.mul_le_mul_right L (ZMod.val_lt α)
    have hval : (ringBlockBoundary N L K α).val = α.val * L + (L - 1) := by
      rw [ringBlockBoundary_apply, ZMod.val_natCast_of_lt hblt, add_mul, one_mul,
        Nat.add_sub_assoc hL]
    have hp1 : ringBlockPartition N L K (ringBlockBoundary N L K α) = α := by
      rw [ringBlockPartition_apply, hval, mul_comm α.val L, Nat.mul_add_div hL,
        Nat.div_eq_of_lt (by omega : L - 1 < L), add_zero, ZMod.natCast_zmod_val]
    refine ⟨hp1, ?_⟩
    rw [ringBlockPartition_succ hL (by omega) hN, ite_eq_right_iff.mpr fun h ↦ ?_, hp1]
    rw [hval, mul_comm α.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : L - 1 < L)] at h
    omega
/-- Exact 1D block coarse-grained currents for `ringBlockPartition N L K` (`3 ≤ K`). -/
theorem coarseGrainedCurrent_ringBlockPartition {N L K : ℕ} [NeZero N] (hL : 1 ≤ L) (hK : 3 ≤ K)
    (hN : N = L * K) (μ : Measure (ZMod N)) (wFwd wBwd : ZMod N → ℝ) :
    (∀ {α β : ZMod K}, α ≠ β → β ≠ α + 1 → β ≠ α - 1 →
        coarseGrainedCurrent μ (ringJumpRate wFwd wBwd) (ringBlockPartition N L K) α β = 0) ∧
      ∀ α : ZMod K, let b := ringBlockBoundary N L K α
        coarseGrainedCurrent μ (ringJumpRate wFwd wBwd) (ringBlockPartition N L K) α (α + 1) =
            μ.real {b} * wFwd b ∧
          coarseGrainedCurrent μ (ringJumpRate wFwd wBwd) (ringBlockPartition N L K) (α + 1) α =
            μ.real {b + 1} * wBwd b := by
  have h10K := one_ne_zero_zmod (N := K) (by omega); have hN3 : 3 ≤ N := by nlinarith
  let p := ringBlockPartition N L K; let q := ringJumpRate wFwd wBwd
  have hstep {u v : ZMod N} (huv : v = u + 1) : p v = p u ∨ p v = p u + 1 := by
    rw [huv]; dsimp only [p]; rw [ringBlockPartition_succ hL (by omega) hN u]; split_ifs <;> simp
  refine ⟨fun {α β} h0 h1 h2 ↦ ?_, fun α ↦ ?_⟩
  · rw [coarseGrainedCurrent_def]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    have hpx := (Finset.mem_filter.mp hx).2; have hpy := (Finset.mem_filter.mp hy).2
    rw [edgeCurrent_apply, ringJumpRate_of_ne_adj _ _ (fun e : y = x ↦ h0 (hpx.symm.trans
        (e ▸ hpy))) (fun e ↦ (hstep e).elim (fun h ↦ h0 (hpx.symm.trans (h.symm.trans hpy)))
        (fun h ↦ h1 (hpy.symm.trans (h.trans (congrArg (· + 1) hpx)))))
      (fun e ↦ (hstep (show x = y + 1 by rw [e]; ring)).elim (fun h ↦ h0 (hpx.symm.trans
        (h.trans hpy))) (fun h ↦ h2 (eq_sub_of_add_eq (hpx.symm.trans (h.trans (congrArg (· + 1)
        hpy))).symm))), mul_zero]
  · intro b
    have hpair (x y : ZMod N) (hx : p x = α) (hy : p y = α + 1) (hnz : q x y ≠ 0 ∨ q y x ≠ 0) :
        x = b ∧ y = b + 1 := by
      have hne : x ≠ y := fun e ↦ h10K (add_left_cancel (by
        rw [hy.symm.trans (e ▸ hx), add_zero]))
      rcases hnz.elim (ringJumpRate_adj_of_ne _ _ hne)
        (fun h ↦ (ringJumpRate_adj_of_ne _ _ hne.symm h).symm) with rfl | rfl
      · have hxb := (ringBlockPartition_boundary hL (by omega) hN α x).mp ⟨hx, hy⟩
        exact ⟨hxb, hxb ▸ rfl⟩
      · exfalso; rcases hstep rfl with hs | hs
        · exact h10K (by linear_combination (by rw [← hy, ← hs, hx] : α + 1 = α))
        · exact two_ne_zero_zmod hK (by
            linear_combination (by rw [← hy, ← hs, hx] : α + 1 + 1 = α))
    have hbm := (ringBlockPartition_boundary hL (by omega) hN α b).mpr rfl
    have hsingle (F : ZMod N → ZMod N → ℝ)
        (huv : ∀ x y, p x = α → p y = α + 1 → F x y ≠ 0 → x = b ∧ y = b + 1) :
        (∑ x ∈ Finset.univ.filter (p · = α), ∑ y ∈ Finset.univ.filter (p · = α + 1), F x y) =
          F b (b + 1) := by
      rw [Finset.sum_eq_single b (fun x hx hne ↦ Finset.sum_eq_zero fun y hy ↦ by_contra fun hnz ↦
          hne (huv x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hnz).1)
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbm.1⟩) hm)]
      exact Finset.sum_eq_single (b + 1) (fun y hy hne ↦ by_contra fun hnz ↦
          hne (huv b y hbm.1 (Finset.mem_filter.mp hy).2 hnz).2)
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (b + 1), hbm.2⟩) hm)
    refine ⟨?_, ?_⟩
    · rw [coarseGrainedCurrent_def, hsingle (edgeCurrent μ q) fun x y hx hy hnz ↦ hpair x y hx hy
        (Or.inl fun hq0 ↦ hnz (by rw [edgeCurrent_apply, hq0, mul_zero])), edgeCurrent_apply,
        show q b (b + 1) = wFwd b from ringJumpRate_succ hN3 _ _ _]
    · rw [coarseGrainedCurrent_def, Finset.sum_comm, hsingle (fun y x ↦ edgeCurrent μ q x y)
        fun y x hy hx hnz ↦ hpair y x hy hx (Or.inr fun hq0 ↦ hnz (by
          rw [edgeCurrent_apply, hq0, mul_zero])), edgeCurrent_apply,
        show q (b + 1) b = wBwd b from ringJumpRate_succ_symm hN3 _ _ _]
/-- Exact 1D block coarse-grained entropy production (Eqs. (9)–(10), `main.tex:346-352`, `K ≥ 3`).
-/
theorem coarseGrainedEntropyProduction_ringBlockPartition_eq {N L K : ℕ} [NeZero N] [NeZero K]
    (hL : 1 ≤ L) (hK : 3 ≤ K) (hN : N = L * K) {wFwd wBwd : ZMod N → ℝ}
    (hf : ∀ n, 0 < wFwd n) (hb : ∀ n, 0 < wBwd n) :
    coarseGrainedEntropyProduction (derridaSteadyMeasure wFwd wBwd)
        (ringJumpRate wFwd wBwd) (ringBlockPartition N L K) =
      derridaCurrent wFwd wBwd * ∑ k : ZMod K, Real.log
        ((derridaSteadyState wFwd wBwd (ringBlockBoundary N L K k) * wFwd
          (ringBlockBoundary N L K k)) / (derridaSteadyState wFwd wBwd
          (ringBlockBoundary N L K k + 1) * wBwd (ringBlockBoundary N L K k))) := by
  let μ := derridaSteadyMeasure wFwd wBwd
  let j := coarseGrainedCurrent μ (ringJumpRate wFwd wBwd) (ringBlockPartition N L K)
  obtain ⟨hzero, hadj⟩ := coarseGrainedCurrent_ringBlockPartition hL hK hN μ wFwd wBwd
  have hinner (α : ZMod K) : (∑ β : ZMod K, fluxEntropyTerm (j α β) (j β α)) =
      fluxEntropyTerm (j α (α + 1)) (j (α + 1) α) +
        fluxEntropyTerm (j α (α - 1)) (j (α - 1) α) :=
    sum_zmod_eq_adj hK α _ fun β h1 h2 ↦ by
      rcases eq_or_ne β α with rfl | h0
      · exact fluxEntropyTerm_self _
      · dsimp only [j]; rw [hzero h0.symm h1 h2, hzero h0 (fun e ↦ h2 (by linear_combination -e))
          (fun e ↦ h1 (by linear_combination -e)), fluxEntropyTerm_self]
  rw [coarseGrainedEntropyProduction_def]
  change (1 / 2 : ℝ) * ∑ α : ZMod K, ∑ β : ZMod K, fluxEntropyTerm (j α β) (j β α) = _
  simp_rw [hinner, Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.subRight (1 : ZMod K)) _
    (fun k ↦ fluxEntropyTerm (j k (k + 1)) (j (k + 1) k)) (fun α ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]; exact fluxEntropyTerm_symm _ _),
    ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; obtain ⟨hj1, hj2⟩ := hadj k; dsimp only [j]
  rw [hj1, hj2, derridaSteadyMeasure_real_singleton hf (fun n ↦ (hb n).le),
    derridaSteadyMeasure_real_singleton hf (fun n ↦ (hb n).le), fluxEntropyTerm_apply,
    mul_comm (derridaSteadyState wFwd wBwd _) (wFwd _),
    mul_comm (derridaSteadyState wFwd wBwd _) (wBwd _), ← ringBondCurrent_apply,
    ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne')]
/-- Shift equivariance of `derridaR`. -/
theorem derridaR_shift {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (s n : ZMod N) :
    derridaR (fun k ↦ wFwd (k + s)) (fun k ↦ wBwd (k + s)) n = derridaR wFwd wBwd (n + s) := by
  simp only [derridaR_apply]; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl
    fun j _ ↦ by rw [show n + (j : ZMod N) - 1 + s = n + s + (j : ZMod N) - 1 by ring,
      add_right_comm n _ s]
/-- Shift invariance of `derridaCurrent`. -/
theorem derridaCurrent_shift {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) (s : ZMod N) :
    derridaCurrent (fun k ↦ wFwd (k + s)) (fun k ↦ wBwd (k + s)) = derridaCurrent wFwd wBwd := by
  rw [derridaCurrent_def, derridaCurrent_def, Fintype.prod_equiv (Equiv.addRight s)
    (fun k ↦ wBwd (k + s) / wFwd (k + s)) (fun m ↦ wBwd m / wFwd m) fun _ ↦ rfl]
  simp_rw [derridaR_shift]
  rw [Fintype.sum_equiv (Equiv.addRight s) (fun k ↦ derridaR wFwd wBwd (k + s)) _ fun _ ↦ rfl]
/-- Shift equivariance of `derridaSteadyState`. -/
theorem derridaSteadyState_shift {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) (s n : ZMod N) :
    derridaSteadyState (fun k ↦ wFwd (k + s)) (fun k ↦ wBwd (k + s)) n =
      derridaSteadyState wFwd wBwd (n + s) := by
  rw [derridaSteadyState_apply, derridaSteadyState_apply, derridaR_shift]
  simp_rw [derridaR_shift]
  rw [Fintype.sum_equiv (Equiv.addRight s) (fun k ↦ derridaR wFwd wBwd (k + s)) _ fun _ ↦ rfl]
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- **Mean coarse-grained entropy production (`main.tex:346-352`)**. -/
theorem integral_coarseGrainedEntropyProduction_ringBlockPartition_eq {N L K : ℕ} [NeZero N]
    [NeZero K] (hL : 1 ≤ L) (hK : 3 ≤ K) (hN : N = L * K) (wFwd wBwd : Ω → ZMod N → ℝ)
    (hf : ∀ ω n, 0 < wFwd ω n) (hb : ∀ ω n, 0 < wBwd ω n) (T : ZMod N → Ω → Ω)
    (hT : ∀ s, MeasurePreserving (T s) P P) (hwF : ∀ s ω n, wFwd (T s ω) n = wFwd ω (n + s))
    (hwB : ∀ s ω n, wBwd (T s ω) n = wBwd ω (n + s))
    (hint : Integrable (fun ω ↦ derridaCurrent (wFwd ω) (wBwd ω) * Real.log
      ((derridaSteadyState (wFwd ω) (wBwd ω) 0 * wFwd ω 0) /
        (derridaSteadyState (wFwd ω) (wBwd ω) 1 * wBwd ω 0))) P) :
    (∫ ω, coarseGrainedEntropyProduction (derridaSteadyMeasure (wFwd ω) (wBwd ω))
      (ringJumpRate (wFwd ω) (wBwd ω)) (ringBlockPartition N L K) ∂P) = (K : ℝ) * ∫ ω,
      derridaCurrent (wFwd ω) (wBwd ω) * Real.log ((derridaSteadyState (wFwd ω) (wBwd ω) 0 *
        wFwd ω 0) / (derridaSteadyState (wFwd ω) (wBwd ω) 1 * wBwd ω 0)) ∂P := by
  let f0 := fun ω ↦ derridaCurrent (wFwd ω) (wBwd ω) * Real.log
    ((derridaSteadyState (wFwd ω) (wBwd ω) 0 * wFwd ω 0) /
      (derridaSteadyState (wFwd ω) (wBwd ω) 1 * wBwd ω 0))
  have hterm (k : ZMod K) : Integrable (fun ω ↦ f0 (T (ringBlockBoundary N L K k) ω)) P ∧
      (∫ ω, f0 (T (ringBlockBoundary N L K k) ω) ∂P) = ∫ ω, f0 ω ∂P :=
    ⟨memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hint).comp_measurePreserving
      (hT _)), by rw [← integral_map (hT _).measurable.aemeasurable
        ((hT _).map_eq.symm ▸ hint.aestronglyMeasurable), (hT _).map_eq]⟩
  have hrew (ω : Ω) : coarseGrainedEntropyProduction (derridaSteadyMeasure (wFwd ω) (wBwd ω))
      (ringJumpRate (wFwd ω) (wBwd ω)) (ringBlockPartition N L K) =
      ∑ k : ZMod K, f0 (T (ringBlockBoundary N L K k) ω) := by
    rw [coarseGrainedEntropyProduction_ringBlockPartition_eq hL hK hN (hf ω) (hb ω),
      Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    set s := ringBlockBoundary N L K k
    simp only [f0, show wFwd (T s ω) = fun n ↦ wFwd ω (n + s) from funext (hwF s ω),
      show wBwd (T s ω) = fun n ↦ wBwd ω (n + s) from funext (hwB s ω), derridaCurrent_shift,
      derridaSteadyState_shift, zero_add]; rw [add_comm 1 s]
  simp_rw [hrew]; rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]
  simp_rw [fun k ↦ (hterm k).2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; rfl
/-- Exact `L`-independence of mean mesoscopic entropy per mesostate (`main.tex:355-359`). -/
theorem integral_mesoEntropyPerState_ringBlockPartition_eq_indep_L {N L₁ K₁ L₂ K₂ : ℕ} [NeZero N]
    [NeZero K₁] [NeZero K₂] (hL₁ : 1 ≤ L₁) (hK₁ : 3 ≤ K₁) (hN₁ : N = L₁ * K₁) (hL₂ : 1 ≤ L₂)
    (hK₂ : 3 ≤ K₂) (hN₂ : N = L₂ * K₂) (wFwd wBwd : Ω → ZMod N → ℝ) (hf : ∀ ω n, 0 < wFwd ω n)
    (hb : ∀ ω n, 0 < wBwd ω n) (T : ZMod N → Ω → Ω) (hT : ∀ s, MeasurePreserving (T s) P P)
    (hwF : ∀ s ω n, wFwd (T s ω) n = wFwd ω (n + s))
    (hwB : ∀ s ω n, wBwd (T s ω) n = wBwd ω (n + s))
    (hint : Integrable (fun ω ↦ derridaCurrent (wFwd ω) (wBwd ω) * Real.log
      ((derridaSteadyState (wFwd ω) (wBwd ω) 0 * wFwd ω 0) /
        (derridaSteadyState (wFwd ω) (wBwd ω) 1 * wBwd ω 0))) P) :
    (∫ ω, mesoEntropyPerState (derridaSteadyMeasure (wFwd ω) (wBwd ω))
        (ringJumpRate (wFwd ω) (wBwd ω)) (ringBlockPartition N L₁ K₁) ∂P) =
      ∫ ω, mesoEntropyPerState (derridaSteadyMeasure (wFwd ω) (wBwd ω))
        (ringJumpRate (wFwd ω) (wBwd ω)) (ringBlockPartition N L₂ K₂) ∂P := by
  simp_rw [mesoEntropyPerState_apply, ZMod.card, integral_div]
  rw [integral_coarseGrainedEntropyProduction_ringBlockPartition_eq hL₁ hK₁ hN₁ wFwd wBwd hf hb T
    hT hwF hwB hint, integral_coarseGrainedEntropyProduction_ringBlockPartition_eq hL₂ hK₂ hN₂
    wFwd wBwd hf hb T hT hwF hwB hint, mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]
end
/-- Weak-disorder expansion of 1D block coarse-grained entropy production (`main.tex:352-355`). -/
theorem coarseGrainedEntropyProduction_weakDisorder_isBigO {N L K : ℕ} [NeZero N] [NeZero K]
    (hL : 1 ≤ L) (hK : 3 ≤ K) (hN : N = L * K) {h : ℝ} (hh : 0 < h) (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ coarseGrainedEntropyProduction
        (derridaSteadyMeasure (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringBlockPartition N L K) -
      (ε ^ 2 / (h * (N : ℝ) ^ 2 * (L : ℝ))) * (∑ n : ZMod N, (ηFwd n - ηBwd n)) ^ 2) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
  let S := ∑ n : ZMod N, (ηFwd n - ηBwd n); let wF : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηFwd n
  let wB : ℝ → ZMod N → ℝ := fun ε n ↦ h + ε * ηBwd n
  let J : ℝ → ℝ := fun ε ↦ derridaCurrent (wF ε) (wB ε)
  let piVec : ℝ → ZMod N → ℝ := fun ε m ↦ derridaSteadyState (wF ε) (wB ε) m
  let b := ringBlockBoundary N L K; let r : ZMod K → ℝ → ℝ := fun k ε ↦
    (piVec ε (b k) * wF ε (b k)) / (piVec ε (b k + 1) * wB ε (b k))
  obtain ⟨hJ_cd, hJ_d⟩ := derridaCurrent_contDiffAt_and_hasDerivAt hh ηFwd ηBwd
  have hJ : (fun ε ↦ J ε - ε * (S / (N : ℝ) ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
    (derridaCurrent_weakDisorder_isBigO hh ηFwd ηBwd).congr'
      (Eventually.of_forall fun _ ↦ by simp only [J, S, wF, wB]; ring) EventuallyEq.rfl
  have hpi_cd (m : ZMod N) : ContDiffAt ℝ (2 : ℕ) (fun ε ↦ piVec ε m) 0 := by
    simp_rw [piVec, derridaSteadyState_def]; refine (derridaR_contDiffAt hh.ne' ηFwd ηBwd m).div
      (ContDiffAt.sum fun n _ ↦ derridaR_contDiffAt hh.ne' ηFwd ηBwd n) ?_
    simp only [wF, wB, zero_mul, add_zero, derridaR_const hh.ne', Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_ne_zero (nz N) (div_ne_zero (nz N) hh.ne')
  have hlog_term (k : ZMod K) : (fun ε ↦ Real.log (r k ε) - ε * (S / (h * (N : ℝ)))) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
    let D := fun ε ↦ wB ε (b k) * piVec ε (b k + 1); let g := fun ε ↦ Real.log (1 + J ε / D ε)
    have hD0 : D 0 = h / (N : ℝ) := by
      simp only [D, piVec, wF, wB, zero_mul, add_zero, derridaSteadyState_const hh.ne']; ring
    have hD0p : 0 < D 0 := hD0 ▸ div_pos hh (Nat.cast_pos.mpr (NeZero.pos N))
    have hD_cd : ContDiffAt ℝ (2 : ℕ) D 0 := (cdLin h _).mul (hpi_cd (b k + 1))
    have hg_cd : ContDiffAt ℝ (2 : ℕ) g 0 := (Real.contDiffAt_log.2
      (by simp [J, wF, wB, derridaCurrent_const h])).comp 0
      (contDiffAt_const.add (hJ_cd.div hD_cd hD0p.ne'))
    have hg_d : HasDerivAt g (S / (h * (N : ℝ))) 0 := (((hasDerivAt_const 0 (1 : ℝ)).add
      (hJ_d.div (hD_cd.differentiableAt (by norm_num)).hasDerivAt hD0p.ne')).log
      (by simp [derridaCurrent_const h])).congr_deriv (by
        simp only [Pi.add_apply, Pi.div_apply, zero_mul, add_zero, derridaCurrent_const h,
          sub_zero, zero_add, zero_div, div_one, hD0]; dsimp only [S]; field_simp [hh.ne', nz N])
    have hratio : (fun ε ↦ Real.log (r k ε)) =ᶠ[𝓝 0] g := by
      filter_upwards [weak_rates_eventually_pos hh ηFwd ηBwd,
        hD_cd.continuousAt.tendsto.eventually (Ioi_mem_nhds hD0p)] with ε hε hDε
      have hJeq := ringBondCurrent_derridaSteadyState (fun n ↦ (hε n).1.ne') (wB ε) (b k)
      dsimp only [g, r]; congr 1; rw [mul_comm (piVec ε (b k + 1))]
      change _ / D ε = 1 + J ε / D ε; field_simp [hDε.ne']
      dsimp only [D, J, piVec, wF, wB]; rw [ringBondCurrent_apply] at hJeq
      dsimp only [wB] at hJeq; linarith
    exact (contDiffAt_two_sub_deriv_isBigO hg_cd (by simp [g, J, wF, wB, derridaCurrent_const h])
      hg_d).congr' (hratio.mono fun _ h ↦ by simp [h]) EventuallyEq.rfl
  have hL_err : (fun ε ↦ (∑ k : ZMod K, Real.log (r k ε)) - ε * ((K : ℝ) * (S / (h * (N : ℝ)))))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := (Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun k _ ↦
    hlog_term k).congr' (Eventually.of_forall fun _ ↦ by simp [Finset.sum_sub_distrib]; ring)
    EventuallyEq.rfl
  have hprod : (fun ε : ℝ ↦ J ε * ∑ k : ZMod K, Real.log (r k ε) -
      (ε ^ 2 / (h * (N : ℝ) ^ 2 * (L : ℝ))) * S ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (mul_isBigO_cube hJ hL_err).congr' (Eventually.of_forall fun _ ↦ by
      field_simp [hh.ne', nz N, (by positivity : (L : ℝ) ≠ 0), nz K]
      rw [(by exact_mod_cast hN : (N : ℝ) = L * K)]; ring) EventuallyEq.rfl
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [weak_rates_eventually_pos hh ηFwd ηBwd] with ε hε
  rw [coarseGrainedEntropyProduction_ringBlockPartition_eq hL hK hN (fun n ↦ (hε n).1)
    (fun n ↦ (hε n).2)]
/-- Weak-disorder expansion of mesoscopic entropy production per mesostate (`main.tex:352-359`). -/
theorem mesoEntropyPerState_weakDisorder_isBigO {N L K : ℕ} [NeZero N] [NeZero K] (hL : 1 ≤ L)
    (hK : 3 ≤ K) (hN : N = L * K) {h : ℝ} (hh : 0 < h) (ηFwd ηBwd : ZMod N → ℝ) :
    (fun ε : ℝ ↦ mesoEntropyPerState
        (derridaSteadyMeasure (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
        (ringBlockPartition N L K) -
      (ε ^ 2 / (h * (N : ℝ) ^ 3)) * (∑ n : ZMod N, (ηFwd n - ηBwd n)) ^ 2) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
  refine ((coarseGrainedEntropyProduction_weakDisorder_isBigO hL hK hN hh ηFwd
    ηBwd).const_mul_left (K : ℝ)⁻¹).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  simp_rw [mesoEntropyPerState_apply, ZMod.card, div_eq_inv_mul, mul_sub]; congr 1
  field_simp [hh.ne', nz K, (by positivity : (L : ℝ) ≠ 0), nz N]
  rw [(by exact_mod_cast hN : (N : ℝ) = L * K)]; ring
/-- Leading-order weak-disorder mesoscopic entropy production. -/
def leadingMesoRingEntropyProd {Ω : Type*} (N L : ℕ) [NeZero N] (h : ℝ)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (ω : Ω) : ℝ :=
  (h * (N : ℝ) ^ 2 * (L : ℝ))⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2
/-- Definitional expansion of `leadingMesoRingEntropyProd`. -/
theorem leadingMesoRingEntropyProd_def {Ω : Type*} (N L : ℕ) [NeZero N] (h : ℝ)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (ω : Ω) : leadingMesoRingEntropyProd N L h ζFwd ζBwd ω =
      (h * (N : ℝ) ^ 2 * (L : ℝ))⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2 := by rfl
/-- Pointwise evaluation of `leadingMesoRingEntropyProd`. -/
@[simp, grind =] theorem leadingMesoRingEntropyProd_apply {Ω : Type*} (N L : ℕ) [NeZero N] (h : ℝ)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (ω : Ω) : leadingMesoRingEntropyProd N L h ζFwd ζBwd ω =
      (h * (N : ℝ) ^ 2 * (L : ℝ))⁻¹ * (∑ n : ZMod N, (ζFwd n ω - ζBwd n ω)) ^ 2 := by rfl
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- Uncorrelated edge-perturbation expectation (`main.tex:352-355`). -/
theorem integral_leadingMesoRingEntropyProd_edge [IsProbabilityMeasure P] {N L K : ℕ} [NeZero N]
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hN : N = L * K) {h lam : ℝ} (hh : h ≠ 0)
    (ζFwd ζBwd : ZMod N → Ω → ℝ) (hf2 : ∀ n, MemLp (ζFwd n) 2 P) (hb2 : ∀ n, MemLp (ζBwd n) 2 P)
    (hfmean : ∀ n, P[ζFwd n] = 0) (hbmean : ∀ n, P[ζBwd n] = 0) (hfvar : ∀ n, Var[ζFwd n; P] = lam)
    (hbvar : ∀ n, Var[ζBwd n; P] = lam) (hff : ∀ m n, m ≠ n → cov[ζFwd m, ζFwd n; P] = 0)
    (hbb : ∀ m n, m ≠ n → cov[ζBwd m, ζBwd n; P] = 0) (hfb : ∀ m n, cov[ζFwd m, ζBwd n; P] = 0) :
    (∫ ω, leadingMesoRingEntropyProd N L h ζFwd ζBwd ω ∂P) = 2 * lam / ((N : ℝ) * h * (L : ℝ)) ∧
      (∫ ω, leadingMesoRingEntropyProd N L h ζFwd ζBwd ω / (K : ℝ) ∂P) =
        2 * lam / ((N : ℝ) ^ 2 * h) := by
  have hLR : (L : ℝ) ≠ 0 := by positivity
  suffices h1 : (∫ ω, leadingMesoRingEntropyProd N L h ζFwd ζBwd ω ∂P) =
      2 * lam / ((N : ℝ) * h * (L : ℝ)) from ⟨h1, by
    rw [integral_div, h1, (by exact_mod_cast hN : (N : ℝ) = L * K)]
    field_simp [hh, hLR, (by positivity : (K : ℝ) ≠ 0)]⟩
  rw [show (fun ω ↦ leadingMesoRingEntropyProd N L h ζFwd ζBwd ω) = fun ω ↦ (L : ℝ)⁻¹ *
      leadingRingEntropyProd h ζFwd ζBwd ω from funext fun ω ↦ by simp; ring, integral_const_mul,
    integral_leadingRingEntropyProd_edge_uncorrelated hh ζFwd ζBwd hf2 hb2 hfmean hbmean hfvar
      hbvar hff hbb hfb]; field_simp [hh, nz N, hLR]
/-- Antisymmetric site-disorder expectation (`eq:antsymm_assmp`). -/
theorem integral_leadingMesoRingEntropyProd_antisymm [IsProbabilityMeasure P] {N L K : ℕ}
    [NeZero N] (hL : 1 ≤ L) (hK : 1 ≤ K) (hN : N = L * K) {h lam : ℝ} (hh : h ≠ 0)
    (ζ : ZMod N → Ω → ℝ) (h2 : ∀ n, MemLp (ζ n) 2 P) (hmean : ∀ n, P[ζ n] = 0)
    (hvar : ∀ n, Var[ζ n; P] = lam) (hcov : ∀ m n, m ≠ n → cov[ζ m, ζ n; P] = 0) :
    (∫ ω, leadingMesoRingEntropyProd N L h ζ (fun n ω ↦ -ζ (n + 1) ω) ω ∂P) =
        4 * lam / ((N : ℝ) * h * (L : ℝ)) ∧
      (∫ ω, leadingMesoRingEntropyProd N L h ζ (fun n ω ↦ -ζ (n + 1) ω) ω / (K : ℝ) ∂P) =
        4 * lam / ((N : ℝ) ^ 2 * h) := by
  have hLR : (L : ℝ) ≠ 0 := by positivity
  have hsum_eq (ω : Ω) : (∑ n : ZMod N, (ζ n ω - -ζ (n + 1) ω)) ^ 2 =
      4 * (∑ n : ZMod N, ζ n ω) ^ 2 := by
    simp_rw [sub_neg_eq_add, Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight
      (1 : ZMod N)) (fun n ↦ ζ (n + 1) ω) (fun n ↦ ζ n ω) (fun _ ↦ rfl), ← two_mul]; ring
  suffices h1 : (∫ ω, leadingMesoRingEntropyProd N L h ζ (fun n ω ↦ -ζ (n + 1) ω) ω ∂P) =
      4 * lam / ((N : ℝ) * h * (L : ℝ)) from ⟨h1, by
    rw [integral_div, h1, (by exact_mod_cast hN : (N : ℝ) = L * K)]
    field_simp [hh, hLR, (by positivity : (K : ℝ) ≠ 0)]⟩
  simp_rw [leadingMesoRingEntropyProd_apply, hsum_eq, mul_left_comm _ (4 : ℝ), integral_const_mul,
    integral_sum_sq_eq_card_mul_of_uncorrelated h2 hmean hvar hcov]; field_simp [hh, nz N, hLR]
end
/-- **1D two-block collapse (Eqs. (9)–(10), `main.tex:346-352`)**: vanishing coarse-graining at
`K = 2`. -/
theorem erratum_1d_two_block_vanishes :
    let wFwd : ZMod 4 → ℝ := ![2, 1, 1, 1]; let wBwd : ZMod 4 → ℝ := fun _ ↦ 1
    let μ := derridaSteadyMeasure wFwd wBwd; let q := ringJumpRate wFwd wBwd
    (∀ n : ZMod 4, 0 < wFwd n ∧ 0 < wBwd n) ∧ 0 < derridaCurrent wFwd wBwd ∧
      0 < markovEntropyProduction μ q ∧ 0 < derridaCurrent wFwd wBwd * ∑ k : ZMod 2, Real.log
        ((derridaSteadyState wFwd wBwd (ringBlockBoundary 4 2 2 k) *
          wFwd (ringBlockBoundary 4 2 2 k)) / (derridaSteadyState wFwd wBwd
          (ringBlockBoundary 4 2 2 k + 1) * wBwd (ringBlockBoundary 4 2 2 k))) ∧
      coarseGrainedEntropyProduction μ q (ringBlockPartition 4 2 2) = 0 := by
  intro wFwd wBwd μ q
  have hw : wFwd 0 = 2 ∧ wFwd 1 = 1 ∧ wFwd 2 = 1 ∧ wFwd 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hpos (n : ZMod 4) : 0 < wFwd n ∧ 0 < wBwd n := by
    refine ⟨?_, one_pos⟩
    rcases (by decide +revert : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  have hf (n) := (hpos n).1; have hb (n) := (hpos n).2
  have hP4 (f : ZMod 4 → ℝ) : ∏ n : ZMod 4, f n = f 0 * f 1 * f 2 * f 3 := by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, Finset.prod_insert
      (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
  have hJ : 0 < derridaCurrent wFwd wBwd := by
    rw [derridaCurrent_def, hP4, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]; simp only [wBwd]
    exact div_pos (by norm_num) (sum_derridaR_pos hf fun n ↦ (hb n).le)
  have hSi : 0 < markovEntropyProduction μ q := by
    rw [ring_markovEntropyProduction_eq_current_mul_affinity (by norm_num) hf hb,
      cycleAffinity_ringJumpRate_ringCycle (by norm_num), hP4, hP4, hw.1, hw.2.1, hw.2.2.1,
      hw.2.2.2]; simp only [wBwd, mul_one, div_one]; exact mul_pos hJ (Real.log_pos one_lt_two)
  let p := ringBlockPartition 4 2 2; let j := coarseGrainedCurrent μ q p
  let pi := derridaSteadyState wFwd wBwd; let bb := ringBlockBoundary 4 2 2
  have hlog (k : ZMod 2) : 0 < Real.log ((pi (bb k) * wFwd (bb k)) /
      (pi (bb k + 1) * wBwd (bb k))) := by
    have hbc := ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne') wBwd (bb k)
    rw [ringBondCurrent_apply] at hbc; exact Real.log_pos ((one_lt_div (mul_pos
      (derridaSteadyState_pos hf (fun n ↦ (hb n).le) (bb k + 1)) (hb (bb k)))).mpr (by linarith))
  have hrn {x y : ZMod 4} (h : y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x - 1) : q x y = 0 :=
    ringJumpRate_of_ne_adj _ _ h.1 h.2.1 h.2.2
  have hrs {x y : ZMod 4} (h : y = x + 1) : q x y = wFwd x :=
    h ▸ ringJumpRate_succ (by decide) _ _ _
  have hrb {x y : ZMod 4} (h : x = y + 1) : q x y = wBwd y :=
    h ▸ ringJumpRate_succ_symm (by decide) _ _ _
  have hj_eq : j 0 1 = j 1 0 := by
    have h1 := ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne') wBwd 1
    have h3 := ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne') wBwd 3
    rw [ringBondCurrent_apply, show (1 : ZMod 4) + 1 = 2 by decide] at h1
    rw [ringBondCurrent_apply, show (3 : ZMod 4) + 1 = 0 by decide] at h3
    have hfib0 : Finset.univ.filter (p · = (0 : ZMod 2)) = {0, 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases (by decide +revert : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [p] <;> rw [ringBlockPartition_apply] <;> decide
    have hfib1 : Finset.univ.filter (p · = (1 : ZMod 2)) = {2, 3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases (by decide +revert : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [p] <;> rw [ringBlockPartition_apply] <;> decide
    simp only [j, μ, coarseGrainedCurrent_def, hfib0, hfib1,
      Finset.sum_pair (by decide : (0 : ZMod 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : ZMod 4) ≠ 3), edgeCurrent_apply,
      derridaSteadyMeasure_real_singleton hf fun n ↦ (hb n).le]
    rw [hrn (by decide), hrb (by decide), hrs (by decide), hrn (by decide), hrn (by decide),
      hrb (by decide), hrs (by decide), hrn (by decide)]; linarith
  refine ⟨hpos, hJ, hSi, mul_pos hJ (Finset.sum_pos (fun k _ ↦ hlog k) Finset.univ_nonempty), ?_⟩
  rw [coarseGrainedEntropyProduction_def, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  change (1 / 2 : ℝ) * (fluxEntropyTerm (j 0 0) (j 0 0) + fluxEntropyTerm (j 0 1) (j 1 0) +
    (fluxEntropyTerm (j 1 0) (j 0 1) + fluxEntropyTerm (j 1 1) (j 1 1))) = 0
  rw [fluxEntropyTerm_self, fluxEntropyTerm_self, hj_eq, fluxEntropyTerm_self]; ring
end CoarseGraining1D
end Papers.arxiv_2109_05288
end
