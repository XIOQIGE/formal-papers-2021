module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hyperbolic Level-Set Volumes and Limiting Weak-Type Weights

This file formalizes Lemma 2.1 and the $\lambda \to 0^+$ asymptotic limit lemmas for the
hyperbolic level sets from Qin–Wu–Xue (`arXiv:2104.03497`, v1) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_03497

open MeasureTheory Filter Topology

/-- The hyperbolic level set `{x : Fin n → ℝ | (∀ k, R < x k) ∧ ∏ k, (x k + r) < c}`. -/
def hyperbolicSet (n : ℕ) (R r c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ k, R < x k) ∧ ∏ k, (x k + r) < c}

theorem hyperbolicSet_def (n : ℕ) (R r c : ℝ) :
    hyperbolicSet n R r c = {x | (∀ k, R < x k) ∧ ∏ k, (x k + r) < c} := by rw [hyperbolicSet]

@[simp]
theorem mem_hyperbolicSet {n : ℕ} {R r c : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperbolicSet n R r c ↔ (∀ k, R < x k) ∧ ∏ k, (x k + r) < c := by
  rw [hyperbolicSet]; rfl

/-- Explicit coefficient `B_{n,k}` (with `a = R + r`) in the logarithmic expansion of the
volume of `hyperbolicSet n R r c` for `k ∈ Finset.Icc 1 n`. -/
noncomputable def hyperbolicCoeff (n k : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (n - k) n,
    (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) *
      ((j.choose (n - k) : ℝ) * (-(n : ℝ) * Real.log a) ^ (j - (n - k)))

theorem hyperbolicCoeff_def (n k : ℕ) (a : ℝ) :
    hyperbolicCoeff n k a =
      ∑ j ∈ Finset.Ico (n - k) n,
        (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) *
          ((j.choose (n - k) : ℝ) * (-(n : ℝ) * Real.log a) ^ (j - (n - k))) := by
  rw [hyperbolicCoeff]

theorem hyperbolicCoeff_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    hyperbolicCoeff n 1 a = 1 / ((n - 1).factorial : ℝ) := by
  have hIco : Finset.Ico (n - 1) n = {n - 1} := by rw [← Nat.succ_pred_eq_of_pos hn]; simp
  rw [hyperbolicCoeff, hIco, Finset.sum_singleton]; simp

private def shiftedHyperbolicSet (n : ℕ) (a c : ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ k, a < u k) ∧ ∏ k, u k < c}

private lemma pow_lt_prod_of_lt {a : ℝ} (ha : 0 < a) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {u : Fin n → ℝ}, (∀ k, a < u k) → a ^ n < ∏ k, u k
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, u, hu => by simpa [Fin.prod_univ_one] using hu 0
  | n + 2, _, u, hu => by
    rw [pow_succ', Fin.prod_univ_succ]
    exact mul_lt_mul (hu 0) (pow_lt_prod_of_lt ha (by omega) fun j ↦ hu j.succ).le
      (pow_pos ha (n + 1)) (lt_trans ha (hu 0)).le

private lemma isOpen_shiftedHyperbolicSet (n : ℕ) (a c : ℝ) :
    IsOpen (shiftedHyperbolicSet n a c) := by
  have h1 : IsOpen {u : Fin n → ℝ | ∀ k, a < u k} := by
    rw [show {u : Fin n → ℝ | ∀ k, a < u k} = ⋂ k : Fin n, (fun u ↦ u k) ⁻¹' Set.Ioi a by
      ext u; simp]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (continuous_apply k)
  exact h1.inter (isOpen_Iio.preimage (by fun_prop : Continuous fun u : Fin n → ℝ ↦ ∏ k, u k))

private lemma isOpen_hyperbolicSet (n : ℕ) (R r c : ℝ) : IsOpen (hyperbolicSet n R r c) := by
  rw [show hyperbolicSet n R r c = (fun x k ↦ x k + r) ⁻¹' shiftedHyperbolicSet n (R + r) c by
    ext x; simp [shiftedHyperbolicSet]]
  exact (isOpen_shiftedHyperbolicSet n (R + r) c).preimage
    (continuous_pi fun k ↦ (continuous_apply k).add continuous_const)

private lemma volume_hyperbolicSet_eq_shifted (n : ℕ) (R r c : ℝ) :
    volume (hyperbolicSet n R r c) = volume (shiftedHyperbolicSet n (R + r) c) := by
  rw [show hyperbolicSet n R r c =
      (fun x : Fin n → ℝ ↦ x + fun _ ↦ r) ⁻¹' shiftedHyperbolicSet n (R + r) c by
    ext x; simp [shiftedHyperbolicSet]]
  exact (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun _ ↦ r)).measure_preimage
    (isOpen_shiftedHyperbolicSet n (R + r) c).measurableSet.nullMeasurableSet

private noncomputable def shiftedVolumeVal (n : ℕ) (a c : ℝ) : ℝ :=
  c * ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) * (Real.log (c / a ^ n)) ^ j +
    (-1 : ℝ) ^ n * a ^ n

private lemma shiftedVolumeVal_pow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≠ 0) :
    shiftedVolumeVal n a (a ^ n) = 0 := by
  rw [shiftedVolumeVal, div_self (pow_ne_zero n ha), Real.log_one]
  have hsum : ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) * (0 : ℝ) ^ j = (-1 : ℝ) ^ (n - 1) := by
    rw [Finset.sum_eq_single 0] <;> simp_all; omega
  rw [hsum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [pow_succ]; ring

private lemma continuousOn_shiftedVolumeVal_div (n : ℕ) {a c l u : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) :
    ContinuousOn (fun t ↦ shiftedVolumeVal n a (c / t)) (Set.Icc l u) := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le hl ht.1
  have hdiv : c / t / a ^ n ≠ 0 := by positivity
  have hlog : ContinuousAt (fun x ↦ Real.log (c / x / a ^ n)) t :=
    ContinuousAt.log ((continuousAt_const.div continuousAt_id htpos.ne').div_const _) hdiv
  have hsum : ∀ m : ℕ, ContinuousAt (fun x ↦ ∑ j ∈ Finset.range m,
      (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) * (Real.log (c / x / a ^ n)) ^ j) t := by
    intro m; induction m with
    | zero => simp [continuousAt_const]
    | succ m ih =>
      simp only [Finset.sum_range_succ]; exact ih.add (continuousAt_const.mul (hlog.pow m))
  exact ContinuousAt.continuousWithinAt (by
    simp only [shiftedVolumeVal]
    exact ((continuousAt_const.div continuousAt_id htpos.ne').mul (hsum n)).add
      continuousAt_const)

private noncomputable def shiftedVolumePrim (n : ℕ) (a c t : ℝ) : ℝ :=
  -c * ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j) / ((j + 1).factorial : ℝ) *
        (Real.log (c / (a ^ n * t))) ^ (j + 1) + (-1 : ℝ) ^ n * a ^ n * t

private lemma hasDerivAt_shiftedVolumePrim (n : ℕ) {a c t : ℝ}
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (shiftedVolumePrim n a c) (shiftedVolumeVal n a (c / t)) t := by
  have hlog : HasDerivAt (fun x ↦ Real.log (c / (a ^ n * x))) (-t⁻¹) t := by
    have h1 := (hasDerivAt_inv ht.ne').const_mul (c / a ^ n)
    have hne : (c / a ^ n) * t⁻¹ ≠ 0 := by positivity
    rw [show (fun x ↦ Real.log (c / (a ^ n * x))) = fun x ↦ Real.log ((c / a ^ n) * x⁻¹) by
      funext x; ring_nf]
    exact (h1.log hne).congr_deriv (by field_simp)
  have hsum : HasDerivAt (fun x ↦ ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) /
      ((j + 1).factorial : ℝ) * (Real.log (c / (a ^ n * x))) ^ (j + 1))
      (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) / ((j + 1).factorial : ℝ) *
        (((j + 1 : ℕ) : ℝ) * (Real.log (c / (a ^ n * t))) ^ j * (-t⁻¹))) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hlog.pow (j + 1)).const_mul _
  refine ((hsum.const_mul (-c)).add
    ((hasDerivAt_id t).const_mul ((-1 : ℝ) ^ n * a ^ n))).congr_deriv ?_
  simp only [shiftedVolumeVal, mul_one, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [hfac, show c / (a ^ n * t) = (c / t) / a ^ n by ring]; field_simp

private lemma shiftedVolumePrim_sub (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    shiftedVolumePrim n a c (c / a ^ n) - shiftedVolumePrim n a c a =
      shiftedVolumeVal (n + 1) a c := by
  have han : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  have hprim1 : shiftedVolumePrim n a c (c / a ^ n) = (-1 : ℝ) ^ n * c := by
    simp only [shiftedVolumePrim, show c / (a ^ n * (c / a ^ n)) = 1 by field_simp, Real.log_one]
    have hz : ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (n - 1 - j) / ((j + 1).factorial : ℝ) * (0 : ℝ) ^ (j + 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hz, mul_zero, zero_add]; field_simp
  have hprim2 : shiftedVolumePrim n a c a = -c * ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j) / ((j + 1).factorial : ℝ) *
        (Real.log (c / a ^ (n + 1))) ^ (j + 1) + (-1 : ℝ) ^ n * a ^ (n + 1) := by
    simp only [shiftedVolumePrim, show c / (a ^ n * a) = c / a ^ (n + 1) by rw [pow_succ]]
    rw [mul_assoc ((-1 : ℝ) ^ n) (a ^ n) a, ← pow_succ]
  have hcongr : ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - (j + 1)) / ((j + 1).factorial : ℝ) *
      (Real.log (c / a ^ (n + 1))) ^ (j + 1) = ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) /
      ((j + 1).factorial : ℝ) * (Real.log (c / a ^ (n + 1))) ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show n - (j + 1) = n - 1 - j by omega]
  rw [hprim1, hprim2, shiftedVolumeVal, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, Nat.sub_zero,
    Nat.add_sub_cancel, pow_succ ((-1 : ℝ)) n, hcongr]
  ring

private lemma volume_shiftedHyperbolicSet_one {a c : ℝ} (hc : a < c) :
    volume (shiftedHyperbolicSet 1 a c) = ENNReal.ofReal (shiftedVolumeVal 1 a c) ∧
      0 ≤ shiftedVolumeVal 1 a c := by
  have hset : shiftedHyperbolicSet 1 a c =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo a c := by
    ext u; simp [shiftedHyperbolicSet, Fin.forall_fin_one]
  have hvol : volume (shiftedHyperbolicSet 1 a c) = ENNReal.ofReal (c - a) := by
    rw [hset]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      measurableSet_Ioo.nullMeasurableSet).trans Real.volume_Ioo
  rw [show shiftedVolumeVal 1 a c = c - a by simp [shiftedVolumeVal]; ring]
  exact ⟨hvol, sub_nonneg.mpr hc.le⟩

private lemma piFinSuccAbove_zero_symm_eq {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (t, v) =
      Fin.cons t v := by
  ext k; induction k using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma volume_shiftedHyperbolicSet_succ {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (ih : ∀ {c' : ℝ}, a ^ n < c' →
      volume (shiftedHyperbolicSet n a c') = ENNReal.ofReal (shiftedVolumeVal n a c') ∧
        0 ≤ shiftedVolumeVal n a c')
    {c : ℝ} (hc : a ^ (n + 1) < c) :
    volume (shiftedHyperbolicSet (n + 1) a c) = ENNReal.ofReal (shiftedVolumeVal (n + 1) a c) ∧
      0 ≤ shiftedVolumeVal (n + 1) a c := by
  have han : 0 < a ^ n := pow_pos ha n
  have hb : a < c / a ^ n := (lt_div_iff₀ han).mpr (by rwa [← pow_succ'])
  have hcpos : 0 < c := lt_trans (pow_pos ha (n + 1)) hc
  set b : ℝ := c / a ^ n
  have hnn : ∀ t ∈ Set.Icc a b, 0 ≤ shiftedVolumeVal n a (c / t) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (ih ((lt_div_iff₀ (lt_of_lt_of_le ha ht.1)).mpr
        (by rw [mul_comm]; exact (lt_div_iff₀ han).mp htb))).2
    · rw [show c / b = a ^ n by dsimp [b]; field_simp, shiftedVolumeVal_pow hn ha.ne']
  have hcont : ContinuousOn (fun t ↦ shiftedVolumeVal n a (c / t)) (Set.Icc a b) :=
    continuousOn_shiftedVolumeVal_div n ha hcpos ha
  have hint : IntervalIntegrable (fun t ↦ shiftedVolumeVal n a (c / t)) volume a b := by
    rw [← Set.uIcc_of_le hb.le] at hcont; exact hcont.intervalIntegrable
  have hint_eq : ∫ t in a..b, shiftedVolumeVal n a (c / t) = shiftedVolumeVal (n + 1) a c := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (shiftedVolumePrim n a c) (shiftedVolumeVal n a (c / t)) t := fun t ht ↦
      hasDerivAt_shiftedVolumePrim n ha hcpos (lt_of_lt_of_le ha (Set.uIcc_of_le hb.le ▸ ht).1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      shiftedVolumePrim_sub n ha hcpos]
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ shiftedHyperbolicSet n a (c / p.1)}
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ⁻¹'
      shiftedHyperbolicSet (n + 1) a c = S := by
    ext ⟨t, v⟩
    simp only [Set.mem_preimage, shiftedHyperbolicSet, Set.mem_ofPred_eq,
      piFinSuccAbove_zero_symm_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.prod_cons, S, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hat, hv⟩, hprod⟩
      have htpos := lt_trans ha hat
      exact ⟨⟨hat, (lt_div_iff₀ han).mpr
        (lt_trans (mul_lt_mul_of_pos_left (pow_lt_prod_of_lt ha hn hv) htpos) hprod)⟩,
        hv, (lt_div_iff₀ htpos).mpr (by simpa [mul_comm] using hprod)⟩
    · rintro ⟨⟨hat, _⟩, hv, hdiv⟩
      exact ⟨⟨hat, hv⟩, by simpa [mul_comm] using (lt_div_iff₀ (lt_trans ha hat)).mp hdiv⟩
  have hS_meas : MeasurableSet S :=
    hpre ▸ ((isOpen_shiftedHyperbolicSet (n + 1) a c).measurableSet.preimage
      (MeasurableEquiv.measurable _))
  have hvol : volume (shiftedHyperbolicSet (n + 1) a c) =
      ENNReal.ofReal (shiftedVolumeVal (n + 1) a c) := by
    rw [← he.measure_preimage
        (isOpen_shiftedHyperbolicSet (n + 1) a c).measurableSet.nullMeasurableSet,
      hpre, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    have hfib : (fun t ↦ volume (Prod.mk t ⁻¹' S)) =
        (Set.Ioo a b).indicator fun t ↦ ENNReal.ofReal (shiftedVolumeVal n a (c / t)) := by
      ext t; by_cases ht : t ∈ Set.Ioo a b
      · have hpre_t : Prod.mk t ⁻¹' S = shiftedHyperbolicSet n a (c / t) := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]; exact and_iff_right ht
        have hct : a ^ n < c / t := (lt_div_iff₀ (lt_trans ha ht.1)).mpr
          (by rw [mul_comm]; exact (lt_div_iff₀ han).mp ht.2)
        rw [Set.indicator_of_mem ht, hpre_t, (ih hct).1]
      · have hpre_t : Prod.mk t ⁻¹' S = ∅ := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, S]; rintro ⟨h, _⟩; exact ht h
        rw [Set.indicator_of_notMem ht, hpre_t, measure_empty]
    rw [hfib, lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint)
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun t ht ↦ hnn t (Set.Ioc_subset_Icc_self ht)),
      ← intervalIntegral.integral_of_le hb.le, hint_eq]
  exact ⟨hvol, hint_eq ▸ intervalIntegral.integral_nonneg hb.le hnn⟩

private lemma volume_shiftedHyperbolicSet {n : ℕ} (hn : 1 ≤ n) {a c : ℝ}
    (ha : 0 < a) (hc : a ^ n < c) :
    volume (shiftedHyperbolicSet n a c) = ENNReal.ofReal (shiftedVolumeVal n a c) ∧
      0 ≤ shiftedVolumeVal n a c := by
  induction n, hn using Nat.le_induction generalizing c with
  | base => exact volume_shiftedHyperbolicSet_one (by simpa using hc)
  | succ k hk ih => exact volume_shiftedHyperbolicSet_succ hk ha ih hc

private lemma shiftedVolumeVal_eq_coeff_sum {n : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    shiftedVolumeVal n a c =
      ∑ k ∈ Finset.Icc 1 n,
        hyperbolicCoeff n k a * c * (Real.log c) ^ (n - k) +
      (-1 : ℝ) ^ n * a ^ n := by
  rw [shiftedVolumeVal]; congr 1
  rw [show Real.log (c / a ^ n) = Real.log c + (-(n : ℝ) * Real.log a) by
    rw [Real.log_div hc.ne' (pow_ne_zero n ha.ne'), Real.log_pow]; ring]
  have hexp : ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) * (Real.log c + (-(n : ℝ) * Real.log a)) ^ j =
      ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (j + 1), ((-1 : ℝ) ^ (n - 1 - j) /
        (j.factorial : ℝ) * ((j.choose m : ℝ) * (-(n : ℝ) * Real.log a) ^ (j - m))) *
        (Real.log c) ^ m := Finset.sum_congr rfl fun j _ ↦ by
    rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hswap : ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range (j + 1), ((-1 : ℝ) ^ (n - 1 - j) /
        (j.factorial : ℝ) * ((j.choose m : ℝ) * (-(n : ℝ) * Real.log a) ^ (j - m))) *
        (Real.log c) ^ m = ∑ m ∈ Finset.range n, (∑ j ∈ Finset.Ico m n,
        (-1 : ℝ) ^ (n - 1 - j) / (j.factorial : ℝ) * ((j.choose m : ℝ) *
          (-(n : ℝ) * Real.log a) ^ (j - m))) * (Real.log c) ^ m := by
    rw [Finset.sum_sigma']; simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨j, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
    · rintro ⟨j₁, m₁⟩ _ ⟨j₂, m₂⟩ _ h; cases h; rfl
    · rintro ⟨m, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      exact ⟨⟨j, m⟩, by simp [hp.2.2, Nat.lt_succ_iff.mpr hp.2.1], rfl⟩
  rw [hexp, hswap, Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm; rw [Finset.mem_range] at hm
    rw [hyperbolicCoeff, show n - (n - m) = m by omega]; ring

/-- **Lemma 2.1**: Explicit formula for the Lebesgue volume of `hyperbolicSet n R r c`
for `1 ≤ n`, `0 < R`, `0 < r`, and `(R + r) ^ n < c`. -/
theorem lemma_2_1 {n : ℕ} (hn : 1 ≤ n) {R r c : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hc : (R + r) ^ n < c) :
    volume (hyperbolicSet n R r c) = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 n,
      hyperbolicCoeff n k (R + r) * c * (Real.log c) ^ (n - k) +
        (-1 : ℝ) ^ n * (R + r) ^ n) := by
  have ha : 0 < R + r := add_pos hR hr
  rw [volume_hyperbolicSet_eq_shifted, (volume_shiftedHyperbolicSet hn ha hc).1,
    shiftedVolumeVal_eq_coeff_sum ha (lt_trans (pow_pos ha n) hc)]

/-- Sign-reflection invariance of the Lebesgue volume of `hyperbolicSet n R r c`. -/
theorem volume_hyperbolicSet_eq_volume_sign {n : ℕ} {R r c : ℝ} {σ : Fin n → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    volume {x : Fin n → ℝ | (∀ k, R < σ k * x k) ∧ ∏ k, (σ k * x k + r) < c} =
      volume (hyperbolicSet n R r c) := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦ σ k * x k
  have hmap_k : ∀ k : Fin n, Measure.map (fun t : ℝ ↦ σ k * t) volume = volume := fun k ↦ by
    rcases hσ k with hk | hk
    · rw [show (fun t : ℝ ↦ σ k * t) = id by ext t; simp [hk], Measure.map_id]
    · have hne : σ k ≠ 0 := by rw [hk]; norm_num
      rw [Real.map_volume_mul_left hne, hk]; simp
  have hsigma : ∀ k : Fin n, SigmaFinite (Measure.map (fun t : ℝ ↦ σ k * t) volume) := fun k ↦ by
    rw [hmap_k k]; infer_instance
  have hmap : Measure.map f (volume : Measure (Fin n → ℝ)) = volume := by
    rw [volume_pi, Measure.pi_map_pi]
    · congr 1; funext k; exact hmap_k k
    · exact fun k ↦ (measurable_const.mul measurable_id).aemeasurable
  have hmp : MeasurePreserving f volume volume :=
    ⟨measurable_pi_iff.mpr fun k ↦ measurable_const.mul (continuous_apply k).measurable, hmap⟩
  rw [show {x : Fin n → ℝ | (∀ k, R < σ k * x k) ∧ ∏ k, (σ k * x k + r) < c} =
      f ⁻¹' hyperbolicSet n R r c by ext x; simp [f, hyperbolicSet]]
  exact hmp.measure_preimage (isOpen_hyperbolicSet n R r c).measurableSet.nullMeasurableSet

/-- Finiteness of the Lebesgue volume of `hyperbolicSet n R r c` for `0 < R` and `0 < r`. -/
theorem volume_hyperbolicSet_ne_top {n : ℕ} {R r c : ℝ} (hR : 0 < R) (hr : 0 < r) :
    volume (hyperbolicSet n R r c) ≠ ⊤ := by
  by_cases hn : n = 0
  · subst hn
    have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    exact ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top)
      (measure_mono (Set.subset_univ _))
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    by_cases hc : (R + r) ^ n < c
    · rw [lemma_2_1 hn1 hR hr hc]; exact ENNReal.ofReal_ne_top
    · have hempty : hyperbolicSet n R r c = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx; rw [mem_hyperbolicSet] at hx
        exact hc (lt_trans (pow_lt_prod_of_lt (add_pos hR hr) hn1
          fun k ↦ by linarith [hx.1 k]) hx.2)
      rw [hempty, measure_empty]; exact ENNReal.zero_ne_top

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun lam : ℝ ↦ Real.log (1 / lam)) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun x ↦ by rw [one_div]; rfl

private lemma tendsto_add_pow_div_one_add_pow {m d : ℕ} (hm : m ≤ d) (hd : 1 ≤ d) (b : ℝ) :
    Tendsto (fun L : ℝ ↦ (L + b) ^ m / (1 + L ^ d)) atTop (𝓝 (if m = d then 1 else 0)) := by
  have hpow_num : Tendsto (fun L : ℝ ↦ (1 + b / L) ^ m) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := b)).div_atTop
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))).pow m
  have hden : Tendsto (fun L : ℝ ↦ 1 / L ^ d + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.ne_of_gt hd))).add tendsto_const_nhds
  have hnum : Tendsto (fun L : ℝ ↦ (1 + b / L) ^ m / L ^ (d - m)) atTop
      (𝓝 (if m = d then 1 else 0)) := by
    by_cases hmd : m = d
    · subst hmd; simpa using hpow_num
    · have hdm : 1 ≤ d - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hm hmd)
      simp only [hmd, ↓reduceIte]
      simpa using hpow_num.div_atTop (tendsto_pow_atTop (Nat.ne_of_gt hdm))
  have hdiv : Tendsto (fun L : ℝ ↦ ((1 + b / L) ^ m / L ^ (d - m)) / (1 / L ^ d + 1)) atTop
      (𝓝 (if m = d then 1 else 0)) := by
    have h01 : (if m = d then (1 : ℝ) else 0) / (0 + 1) = if m = d then 1 else 0 := by simp
    exact h01 ▸ hnum.div hden (by norm_num)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hLne : L ≠ 0 := hL.ne'
  have hpow_eq : L ^ m * L ^ (d - m) = L ^ d := by rw [← pow_add, Nat.add_sub_of_le hm]
  rw [show (1 + b / L) ^ m = (L + b) ^ m / L ^ m by rw [← div_pow]; congr 1; field_simp]
  field_simp; rw [mul_assoc, hpow_eq]

/-- The weak-weight multiplied by a constant vanishes as `λ → 0+`. -/
theorem tendsto_weakWeight_mul_const {n : ℕ} (hn : 1 ≤ n) (C : ℝ) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) * C)
      (𝓝[>] 0) (𝓝 0) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    simp only [Nat.add_sub_cancel]; rw [tendsto_zero_iff_abs_tendsto_zero]
    have hbound : Tendsto (fun lam : ℝ ↦ lam * |C|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const |C|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam0 : 0 < lam := hlam
    have hden : 1 ≤ 1 + (max (Real.log (1 / lam)) 0) ^ m := by
      have : 0 ≤ (max (Real.log (1 / lam)) 0) ^ m := pow_nonneg (le_max_right _ _) _; linarith
    simp only [Function.comp_apply]
    rw [abs_mul, abs_div, abs_of_pos hlam0, abs_of_pos (lt_of_lt_of_le zero_lt_one hden)]
    exact mul_le_mul_of_nonneg_right (div_le_self hlam0.le hden) (abs_nonneg C)

/-- Ratio of shifted to unshifted weak-type weights tends to `1` as `λ → 0+`. -/
theorem tendsto_weakWeight_ratio_const {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ (1 + (max (Real.log (1 / (c * lam))) 0) ^ (n - 1)) /
        (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) (𝓝[>] 0) (𝓝 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hd : 1 ≤ n - 1 := by omega
    have hnum1 : Tendsto (fun L : ℝ ↦ 1 / (1 + L ^ (n - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (Nat.ne_of_gt hd)))
    have hnum2 := tendsto_add_pow_div_one_add_pow le_rfl hd (-Real.log c)
    simp only [↓reduceIte] at hnum2
    have hrat : Tendsto (fun L : ℝ ↦ 1 / (1 + L ^ (n - 1)) +
        (L + (-Real.log c)) ^ (n - 1) / (1 + L ^ (n - 1))) atTop (𝓝 1) := by
      simpa using hnum1.add hnum2
    refine (hrat.comp tendsto_log_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
      Ioo_mem_nhdsGT (one_div_pos.mpr hc)] with lam (hlam0 : 0 < lam) hlt1 hlt2
    have hlog1 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr hlt1.2.le)
    have hlog2 : 0 ≤ Real.log (1 / (c * lam)) :=
      Real.log_nonneg ((one_le_div (mul_pos hc hlam0)).mpr ((lt_div_iff₀' hc).mp hlt2.2).le)
    have hlogeq : Real.log (1 / (c * lam)) = Real.log (1 / lam) + (-Real.log c) := by
      rw [show 1 / (c * lam) = (1 / lam) / c by ring,
        Real.log_div (one_div_pos.mpr hlam0).ne' hc.ne']; ring
    simp only [Function.comp_apply]
    rw [max_eq_left hlog1, max_eq_left hlog2, hlogeq, ← add_div]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {l : ι → ℝ} {F : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_weakWeight_mul_hyperbolic_general {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {R r K α : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) (hn2 : 2 ≤ n) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume (hyperbolicSet m R r (K / (α * lam)))).toReal) (𝓝[>] 0)
      (𝓝 (if m = n then K / (α * ((n - 1).factorial : ℝ)) else 0)) := by
  have hd : 1 ≤ n - 1 := by omega
  set c : ℝ := K / α; have hcpos : 0 < c := div_pos hK hα
  have hterm : ∀ k ∈ Finset.Icc 1 m, Tendsto (fun lam : ℝ ↦ hyperbolicCoeff m k (R + r) * c *
      ((Real.log (1 / lam) + Real.log c) ^ (m - k) / (1 + (Real.log (1 / lam)) ^ (n - 1))))
      (𝓝[>] 0) (𝓝 (if m = n ∧ k = 1 then K / (α * ((n - 1).factorial : ℝ)) else 0)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hmul := ((tendsto_add_pow_div_one_add_pow (by omega : m - k ≤ n - 1) hd
      (Real.log c)).comp tendsto_log_inv_nhdsGT_zero).const_mul (hyperbolicCoeff m k (R + r) * c)
    by_cases hcond : m = n ∧ k = 1
    · rcases hcond with ⟨rfl, rfl⟩
      have hval : hyperbolicCoeff m 1 (R + r) * c = K / (α * ((m - 1).factorial : ℝ)) := by
        rw [hyperbolicCoeff_one hm]; dsimp [c]; ring
      simpa [hval] using hmul
    · have hneq : m - k ≠ n - 1 := by omega
      simpa [hcond, hneq] using hmul
  have hsum := (tendsto_finset_sum_nhds (Finset.Icc 1 m) hterm).add
    (@tendsto_weakWeight_mul_const n (by omega) ((-1 : ℝ) ^ m * (R + r) ^ m))
  have hlimval : (∑ k ∈ Finset.Icc 1 m,
      (if m = n ∧ k = 1 then K / (α * ((n - 1).factorial : ℝ)) else 0) + 0) =
      if m = n then K / (α * ((n - 1).factorial : ℝ)) else 0 := by
    rw [add_zero]; by_cases hmn_eq : m = n
    · subst hmn_eq; simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single 1 (fun k _ hk1 ↦ by simp [hk1])
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) h1)]; simp
    · simp [hmn_eq]
  rw [hlimval] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT (by positivity : 0 < K / (α * (R + r) ^ m))] with
    lam (hlam0 : 0 < lam) hlt1 hlt2
  have hlog1 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr hlt1.2.le)
  have hlt_pow : (R + r) ^ m < K / (α * lam) := by
    rw [lt_div_iff₀ (mul_pos hα hlam0)]
    linarith [(lt_div_iff₀ (mul_pos hα (pow_pos (add_pos hR hr) m))).mp hlt2.2]
  have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 m, hyperbolicCoeff m k (R + r) * (K / (α * lam)) *
      (Real.log (K / (α * lam))) ^ (m - k) + (-1 : ℝ) ^ m * (R + r) ^ m := by
    rw [← shiftedVolumeVal_eq_coeff_sum (add_pos hR hr) (div_pos hK (mul_pos hα hlam0))]
    exact (volume_shiftedHyperbolicSet hm (add_pos hR hr) hlt_pow).2
  rw [lemma_2_1 hm hR hr hlt_pow, ENNReal.toReal_ofReal hnn, max_eq_left hlog1, mul_add,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : K / (α * lam) = c / lam := by dsimp [c]; ring
  have hlog_eq : Real.log (c / lam) = Real.log (1 / lam) + Real.log c := by
    rw [Real.log_div hcpos.ne' hlam0.ne', Real.log_div one_ne_zero hlam0.ne', Real.log_one]; ring
  have hden_ne : 1 + (Real.log (1 / lam)) ^ (n - 1) ≠ 0 := by linarith [pow_nonneg hlog1 (n - 1)]
  rw [harg, hlog_eq]; field_simp

/-- Asymptotic limit of the weighted volume of `hyperbolicSet n R r (M / (α * λ))` (`n ≥ 2`). -/
theorem tendsto_weakWeight_mul_hyperbolic_dim_ge_two {n : ℕ} (hn : 2 ≤ n) {R r M α : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume (hyperbolicSet n R r (M / (α * lam)))).toReal)
      (𝓝[>] 0) (𝓝 (M / (α * ((n - 1).factorial : ℝ)))) := by
  simpa using tendsto_weakWeight_mul_hyperbolic_general (n := n) (m := n)
    (by omega) le_rfl hR hr hM hα hn

/-- Lower-dimensional hyperbolic sets vanish under the `n`-dimensional weak-type weight. -/
theorem tendsto_weakWeight_mul_lowerDim_hyperbolic {n i : ℕ} (hn : 2 ≤ n) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ n - 1) {R r K α : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 < K) (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume (hyperbolicSet (n - i) R r (K / (α * lam)))).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hne : n - i ≠ n := by omega
  simpa [hne] using tendsto_weakWeight_mul_hyperbolic_general (n := n) (m := n - i)
    (by omega) (by omega) hR hr hK hα hn

/-- One-dimensional asymptotic limit for `hyperbolicSet 1 R r (M / (α * λ))` as `λ → 0+`. -/
theorem tendsto_weakWeight_dim_one_mul_hyperbolic {R r M α : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ 0)) *
        (volume (hyperbolicSet 1 R r (M / (α * lam)))).toReal) (𝓝[>] 0) (𝓝 (M / (2 * α))) := by
  have hlin : Tendsto (fun lam : ℝ ↦ M / (2 * α) - lam * (R + r) / 2) (𝓝[>] 0)
      (𝓝 (M / (2 * α))) := by
    simpa using tendsto_const_nhds.sub (((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const (R + r)).div_const 2)
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by positivity : 0 < M / (α * (R + r)))] with lam (hlam0 : 0 < lam) hlt
  have hlt1 : (R + r) ^ 1 < M / (α * lam) := by
    rw [pow_one, lt_div_iff₀ (mul_pos hα hlam0)]
    linarith [(lt_div_iff₀ (mul_pos hα (add_pos hR hr))).mp hlt.2]
  have hval : ∑ k ∈ Finset.Icc 1 1, hyperbolicCoeff 1 k (R + r) * (M / (α * lam)) *
      (Real.log (M / (α * lam))) ^ (1 - k) + (-1 : ℝ) ^ 1 * (R + r) ^ 1 =
      M / (α * lam) - (R + r) := by
    rw [Finset.Icc_self, Finset.sum_singleton, hyperbolicCoeff_one le_rfl]; simp; ring
  have hnn : 0 ≤ M / (α * lam) - (R + r) := sub_nonneg.mpr (by simpa using hlt1.le)
  rw [lemma_2_1 le_rfl hR hr hlt1, hval, ENNReal.toReal_ofReal hnn]
  simp only [pow_zero]; field_simp; ring

end Papers.arxiv_2104_03497
