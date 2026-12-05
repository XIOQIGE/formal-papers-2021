module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08917.Preliminaries
public import PaperLib.FieldTheory.RatFunc.InftyComplex
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Data.EReal.Basic
import Mathlib.FieldTheory.Separable

/-!
# Counterexamples to Positive-Characteristic and Small-Target Claims

This module provides formal disproofs of the two mathematical discrepancies documented in
`README.md#formalization-notes` on genuine complete algebraically closed non-Archimedean
fields:

1. **Positive-characteristic counterexamples** over `RatFunc.InftyComplex (ZMod 2)`:
   using five distinct roots of `X ^ 8 - X` together with `coord` and its Frobenius powers
   `coord ^ 8` and `coord ^ 4`, we disprove the unamended statements when `[CharZero K]` is
   omitted:
   * Theorem 5: `counterexample_char2_second_fundamental_theorem`
   * Lemma 2: `counterexample_char2_lemma1`
   * Theorem 1: `counterexample_char2_theorem1`
   * Lemma 3: `counterexample_char2_lemma2`
   * Theorem 2: `counterexample_char2_theorem2`
   * Theorem 3: `counterexample_char2_theorem3`
   * Corollary 1: `counterexample_char2_corollary1`
   * Lemma 4: `counterexample_char2_lemma3`
2. **Characteristic-zero small-`q` counterexample** over `PadicComplex 2` (`ℂ_[2]`):
   taking `q = 1`, `k = 2`, `f = coord ^ 3`, and `a₀ = 0`, we disprove Lemma 4 in
   characteristic zero when `5 ≤ q` is omitted (`counterexample_lemma3_small_q`).
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics ENNReal PowerSeries

section CoordinatePowerValences

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

private theorem not_isConst_coord_pow {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((coord K) ^ m).IsConst := by
  rw [isConst_def]
  rintro ⟨c, hc⟩
  let r : ℝ := Real.exp (Real.posLog ‖c‖ + 1)
  have hnn : 0 ≤ Real.posLog ‖c‖ := Real.posLog_nonneg
  have hr1 : 1 ≤ r := Real.one_le_exp (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hlhs : characteristic ((coord K) ^ m) r = (m : ℝ) * (Real.posLog ‖c‖ + 1) := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1, Real.log_exp]
  have hrhs : characteristic (algebraMap K (MeromorphicFun K) c) r = Real.posLog ‖c‖ :=
    characteristic_algebraMap c hr0
  rw [hc, hrhs] at hlhs
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private theorem coord_ne_coord_pow_eight :
    coord K ≠ (coord K) ^ 8 := by
  intro h
  have hr1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hc := congrArg (fun f ↦ characteristic f (Real.exp 1)) h
  rw [characteristic_coord hr1, characteristic_pow _ _ hr1, characteristic_coord hr1,
    Real.log_exp] at hc
  norm_num at hc

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
private theorem taylor_X_sub_C (d z : K) :
    PowerSeries.taylor z ((PowerSeries.X : K⟦X⟧) - PowerSeries.C d) =
      (PowerSeries.X : K⟦X⟧) + PowerSeries.C (z - d) := by
  ext j
  rw [PowerSeries.coeff_taylor]
  cases j with
  | zero =>
    simp
  | succ j =>
    cases j with
    | zero =>
      have hd1 : PowerSeries.hasseDeriv 1 ((PowerSeries.X : K⟦X⟧) - PowerSeries.C d) = 1 := by
        ext k
        rw [PowerSeries.coeff_hasseDeriv]
        cases k with
        | zero => simp
        | succ k => simp [PowerSeries.coeff_X]
      rw [hd1]
      simp
    | succ j =>
      have hdj :
          PowerSeries.hasseDeriv (j + 2) ((PowerSeries.X : K⟦X⟧) - PowerSeries.C d) = 0 := by
        ext k
        rw [PowerSeries.coeff_hasseDeriv]
        have hne1 : k + (j + 2) ≠ 1 := by omega
        simp [PowerSeries.coeff_X, PowerSeries.coeff_C, hne1]
      rw [hdj]
      simp [PowerSeries.coeff_X]

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem poleOrder_coord_sub_pow_inv_self (d : K) (m : ℕ) :
    poleOrder (((coord K - algebraMap K (MeromorphicFun K) d) ^ m)⁻¹) d = m := by
  let hd : PowerSeries.IsEntire.subring K :=
    ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ -
      ⟨PowerSeries.C d, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C d)⟩
  have hhd_coe : (hd : K⟦X⟧) = (PowerSeries.X : K⟦X⟧) - PowerSeries.C d := rfl
  have hhd_ne : hd ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun u : PowerSeries.IsEntire.subring K ↦ PowerSeries.coeff 1 (u : K⟦X⟧))
      h0
    simp [hhd_coe] at hc1
  have hcoord_sub : coord K - algebraMap K (MeromorphicFun K) d = ofEntire K hd := by
    rw [coord_def, algebraMap_eq_ofEntire, ← map_sub]
  have hent_ord : entireOrder hd d = 1 := by
    rw [entireOrder_def, hhd_coe, taylor_X_sub_C, sub_self, map_zero, add_zero,
      PowerSeries.order_X]
    rfl
  rw [poleOrder_def, divOrder_inv, neg_neg, divOrder_pow, hcoord_sub, divOrder_ofEntire hhd_ne,
    hent_ord]
  simp

omit [IsUltrametricDist K] [IsAlgClosed K] in
private theorem poleOrder_coord_sub_pow_inv_of_ne {d z : K} (m : ℕ) (hzd : z ≠ d) :
    poleOrder (((coord K - algebraMap K (MeromorphicFun K) d) ^ m)⁻¹) z = 0 := by
  let hd : PowerSeries.IsEntire.subring K :=
    ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ -
      ⟨PowerSeries.C d, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C d)⟩
  have hhd_coe : (hd : K⟦X⟧) = (PowerSeries.X : K⟦X⟧) - PowerSeries.C d := rfl
  have hhd_ne : hd ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun u : PowerSeries.IsEntire.subring K ↦ PowerSeries.coeff 1 (u : K⟦X⟧))
      h0
    simp [hhd_coe] at hc1
  have hcoord_sub : coord K - algebraMap K (MeromorphicFun K) d = ofEntire K hd := by
    rw [coord_def, algebraMap_eq_ofEntire, ← map_sub]
  have hent_ord : entireOrder hd z = 0 := by
    rw [entireOrder_eq_zero_iff hhd_ne z, hhd_coe]
    simp [sub_eq_zero, hzd]
  rw [poleOrder_def, divOrder_inv, neg_neg, divOrder_pow, hcoord_sub, divOrder_ofEntire hhd_ne,
    hent_ord]
  simp

private theorem weightedValence_coord_sub_pow_inv {w : ℕ → ℕ} (hw0 : w 0 = 0) (d : K)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr1 : 1 ≤ r) (hrd : ‖d‖ ≤ r) :
    weightedValence w (((coord K - algebraMap K (MeromorphicFun K) d) ^ m)⁻¹) r =
      (w m : ℝ) * Real.log r - (w m : ℝ) * Real.log ‖d‖ := by
  classical
  set u := ((coord K - algebraMap K (MeromorphicFun K) d) ^ m)⁻¹
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  rw [weightedValence_eq_sum hw0 u hr0]
  by_cases hd0 : d = 0
  · subst hd0
    have hp0 : poleOrder u 0 = m := poleOrder_coord_sub_pow_inv_self 0 m
    have hfilt : (poleFinset u r).filter (fun z ↦ 0 < ‖z‖) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
        mem_poleFinset_iff u hr0]
      rintro ⟨_, hpz⟩ hnz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hnz
      rw [poleOrder_coord_sub_pow_inv_of_ne m hz0] at hpz
      exact lt_irrefl 0 hpz
    rw [hp0, hfilt, Finset.sum_empty, add_zero, norm_zero, Real.log_zero, mul_zero, sub_zero]
  · have hp0 : poleOrder u 0 = 0 := poleOrder_coord_sub_pow_inv_of_ne m (Ne.symm hd0)
    have hfilt : (poleFinset u r).filter (fun z ↦ 0 < ‖z‖) = {d} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_poleFinset_iff u hr0]
      constructor
      · rintro ⟨⟨_, hpz⟩, _⟩
        by_contra hzd
        rw [poleOrder_coord_sub_pow_inv_of_ne m hzd] at hpz
        exact lt_irrefl 0 hpz
      · rintro rfl
        refine ⟨⟨hrd, ?_⟩, norm_pos_iff.mpr hd0⟩
        rw [poleOrder_coord_sub_pow_inv_self z m]
        omega
    have hpd : poleOrder u d = m := poleOrder_coord_sub_pow_inv_self d m
    rw [hp0, hw0, Nat.cast_zero, zero_mul, zero_add, hfilt, Finset.sum_singleton, hpd,
      Real.log_div hr0.ne' (norm_ne_zero_iff.mpr hd0)]
    ring

end CoordinatePowerValences

section CharTwoSetup

private abbrev K₂ := RatFunc.InftyComplex (ZMod 2)

private theorem sub_sq_char_two {R : Type*} [CommRing R] [CharP R 2] (u v : R) :
    (u - v) ^ 2 = u ^ 2 - v ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (u - v) ^ 2 = u ^ 2 - 2 * (u * v) + (2 * v ^ 2 - v ^ 2) := by ring
    _ = u ^ 2 - v ^ 2 := by rw [h2]; ring

private theorem sub_pow_four_char_two {R : Type*} [CommRing R] [CharP R 2] (u v : R) :
    (u - v) ^ 4 = u ^ 4 - v ^ 4 := by
  calc (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 := by ring
    _ = (u ^ 2 - v ^ 2) ^ 2 := by rw [sub_sq_char_two]
    _ = u ^ 4 - v ^ 4 := by rw [sub_sq_char_two]; ring

private theorem sub_pow_eight_char_two {R : Type*} [CommRing R] [CharP R 2] (u v : R) :
    (u - v) ^ 8 = u ^ 8 - v ^ 8 := by
  calc (u - v) ^ 8 = ((u - v) ^ 4) ^ 2 := by ring
    _ = (u ^ 4 - v ^ 4) ^ 2 := by rw [sub_pow_four_char_two]
    _ = u ^ 8 - v ^ 8 := by rw [sub_sq_char_two]; ring

private noncomputable def f8Poly : Polynomial K₂ :=
  Polynomial.X ^ 8 - Polynomial.X

private theorem f8Poly_natDegree : f8Poly.natDegree = 8 := by
  rw [f8Poly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp

private theorem f8Poly_ne_zero : f8Poly ≠ 0 := by
  intro h0
  have hd := f8Poly_natDegree
  simp [h0] at hd

private theorem f8Poly_separable : f8Poly.Separable := by
  have h2 : (2 : Polynomial K₂) = 0 := CharP.cast_eq_zero (Polynomial K₂) 2
  have hderiv : Polynomial.derivative f8Poly = -1 := by
    rw [f8Poly, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    calc (8 : Polynomial K₂) * Polynomial.X ^ (8 - 1) - 1
        = 2 * (4 * Polynomial.X ^ 7) - 1 := by ring
      _ = -1 := by rw [h2]; ring
  exact ⟨0, -1, by rw [hderiv]; ring⟩

private noncomputable def f8RootEquiv : Fin 8 ≃ { x : K₂ // Polynomial.IsRoot f8Poly x } := by
  classical
  have hcard : Fintype.card f8Poly.roots.toFinset = 8 := by
    rw [Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots f8Poly_separable),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits f8Poly), f8Poly_natDegree]
  refine (Fintype.equivFinOfCardEq hcard).symm.trans (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots f8Poly_ne_zero]

private noncomputable def char2Root (j : Fin 5) : K₂ :=
  (f8RootEquiv ⟨j.1, by omega⟩).1

private theorem char2Root_injective : Function.Injective char2Root := by
  intro i j hij
  have heq : f8RootEquiv ⟨i.1, by omega⟩ = f8RootEquiv ⟨j.1, by omega⟩ := Subtype.ext hij
  exact Fin.ext (Fin.mk.inj (f8RootEquiv.injective heq))

private theorem char2Root_pow_eight (j : Fin 5) : (char2Root j) ^ 8 = char2Root j := by
  have hroot : Polynomial.IsRoot f8Poly (char2Root j) := (f8RootEquiv ⟨j.1, by omega⟩).2
  rw [Polynomial.IsRoot.def, f8Poly, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X] at hroot
  exact sub_eq_zero.mp hroot

private noncomputable def char2Target (j : Fin 5) : WithTop (MeromorphicFun K₂) :=
  (algebraMap K₂ (MeromorphicFun K₂) (char2Root j) : MeromorphicFun K₂)

private theorem char2Target_injective : Function.Injective char2Target := fun _ _ hij ↦
  char2Root_injective (algebraMap_injective (WithTop.coe_injective hij))

private theorem coord_pow_eight_sub_char2Root (j : Fin 5) :
    (coord K₂) ^ 8 - algebraMap K₂ (MeromorphicFun K₂) (char2Root j) =
      (coord K₂ - algebraMap K₂ (MeromorphicFun K₂) (char2Root j)) ^ 8 := by
  rw [sub_pow_eight_char_two, ← map_pow, char2Root_pow_eight]

private theorem targetZeroSet_coord_eq_coord_pow_eight (j : Fin 5) :
    targetZeroSet (coord K₂) (char2Target j) ⊤ =
      targetZeroSet ((coord K₂) ^ 8) (char2Target j) ⊤ := by
  ext z
  rw [mem_targetZeroSet_top_iff, mem_targetZeroSet_top_iff]
  simp only [char2Target, targetRecip_coe, coord_pow_eight_sub_char2Root]
  have h1 : coord K₂ - algebraMap K₂ (MeromorphicFun K₂) (char2Root j) =
      (coord K₂ - algebraMap K₂ (MeromorphicFun K₂) (char2Root j)) ^ 1 := (pow_one _).symm
  nth_rw 1 [h1]
  by_cases hzc : z = char2Root j
  · subst hzc
    rw [poleOrder_coord_sub_pow_inv_self (char2Root j) 1,
      poleOrder_coord_sub_pow_inv_self (char2Root j) 8]
    simp
  · rw [poleOrder_coord_sub_pow_inv_of_ne 1 hzc, poleOrder_coord_sub_pow_inv_of_ne 8 hzc]

private noncomputable def char2RadiusBound : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 5 ↦ max 1 ‖char2Root j‖)

private theorem one_le_char2RadiusBound : 1 ≤ char2RadiusBound :=
  (le_max_left 1 ‖char2Root 0‖).trans
    (Finset.le_sup' (fun j : Fin 5 ↦ max 1 ‖char2Root j‖) (Finset.mem_univ 0))

private theorem norm_char2Root_le_bound (j : Fin 5) : ‖char2Root j‖ ≤ char2RadiusBound :=
  (le_max_right 1 ‖char2Root j‖).trans
    (Finset.le_sup' (fun i : Fin 5 ↦ max 1 ‖char2Root i‖) (Finset.mem_univ j))

private noncomputable def char2Shift (c : K₂) : ℝ :=
  Real.log ‖c‖

private theorem reducedValence_coord_pow_eight_sub_inv (j : Fin 5) {r : ℝ}
    (hr : char2RadiusBound ≤ r) :
    reducedValence ((coord K₂) ^ 8 - algebraMap K₂ (MeromorphicFun K₂) (char2Root j))⁻¹ r =
      Real.log r - char2Shift (char2Root j) := by
  have hr1 : 1 ≤ r := one_le_char2RadiusBound.trans hr
  have hrd : ‖char2Root j‖ ≤ r := (norm_char2Root_le_bound j).trans hr
  rw [reducedValence_def, coord_pow_eight_sub_char2Root,
    weightedValence_coord_sub_pow_inv rfl (char2Root j) (by omega) hr1 hrd]
  simp [char2Shift]

private theorem sum_reducedValence_coord_pow_eight {r : ℝ} (hr : char2RadiusBound ≤ r) :
    (∑ j : Fin 5,
        reducedValence ((coord K₂) ^ 8 - algebraMap K₂ (MeromorphicFun K₂) (char2Root j))⁻¹ r) =
      5 * Real.log r - ∑ j : Fin 5, char2Shift (char2Root j) := by
  have hcongr :
      (∑ j : Fin 5,
          reducedValence ((coord K₂) ^ 8 - algebraMap K₂ (MeromorphicFun K₂) (char2Root j))⁻¹ r) =
        ∑ j : Fin 5, (Real.log r - char2Shift (char2Root j)) :=
    Finset.sum_congr rfl fun j _ ↦ reducedValence_coord_pow_eight_sub_inv j hr
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

end CharTwoSetup

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
Second Fundamental Theorem for distinct constant targets fails when the characteristic-zero
hypothesis is omitted. -/
theorem counterexample_char2_second_fundamental_theorem :
    ¬ (∀ {q : ℕ} (a : Fin q → RatFunc.InftyComplex (ZMod 2)),
        Function.Injective a →
        ∀ {f : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))}, ¬ f.IsConst →
          ∃ E : ℝ → ℝ, E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
            ∀ᶠ r in atTop,
              ((q : ℝ) - 2) * characteristic f r ≤
                (∑ j : Fin q, reducedValence (f - algebraMap _ _ (a j))⁻¹ r) -
                  Real.log r + E r) := by
  intro hsm
  let g : MeromorphicFun K₂ := (coord K₂) ^ 8
  have hg : ¬ g.IsConst := not_isConst_coord_pow (by omega)
  obtain ⟨E, hEO, hev⟩ := hsm char2Root char2Root_injective hg
  let C : ℝ := -(∑ j : Fin 5, char2Shift (char2Root j))
  have hSE : IsSmallError g (fun r ↦ C + E r) :=
    (isSmallError_const hg C).add (isSmallError_of_isBigO_one hg hEO)
  refine false_of_mul_characteristic_le_isSmallError hg (by norm_num : (0 : ℝ) < 5 / 2) hSE ?_
  filter_upwards [hev, Filter.eventually_ge_atTop char2RadiusBound] with r hr hrb
  have hr1 : 1 ≤ r := one_le_char2RadiusBound.trans hrb
  have hchar : characteristic g r = 8 * Real.log r := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1]
    norm_num
  have hsum := sum_reducedValence_coord_pow_eight hrb
  change ((5 : ℝ) - 2) * characteristic g r ≤ _ at hr
  rw [hsum, hchar] at hr
  rw [hchar]
  dsimp only [C]
  linarith

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
five-small-function Second Main Theorem fails when the characteristic-zero hypothesis is
omitted. -/
theorem counterexample_char2_lemma1 :
    ¬ (∀ {f : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))}, ¬ f.IsConst →
        ∀ (a : Fin 5 → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a → (∀ i : Fin 5, IsSmallFun f (a i)) →
          ∃ S : ℝ → ℝ, IsSmallError f S ∧
            ∀ᶠ r in atTop,
              2 * characteristic f r ≤
                (∑ i : Fin 5, targetReducedValence f (a i) r) + S r) := by
  intro hlm1
  let g : MeromorphicFun K₂ := (coord K₂) ^ 8
  have hg : ¬ g.IsConst := not_isConst_coord_pow (by omega)
  have hsmall : ∀ i : Fin 5, IsSmallFun g (char2Target i) := fun i ↦
    isSmallFun_algebraMap hg (char2Root i)
  obtain ⟨S, hS, hev⟩ := hlm1 hg char2Target char2Target_injective hsmall
  let C : ℝ := -(∑ j : Fin 5, char2Shift (char2Root j))
  have hSC : IsSmallError g (fun r ↦ C + S r) := (isSmallError_const hg C).add hS
  refine false_of_mul_characteristic_le_isSmallError hg (by norm_num : (0 : ℝ) < 11 / 8) hSC ?_
  filter_upwards [hev, Filter.eventually_ge_atTop char2RadiusBound] with r hr hrb
  have hr1 : 1 ≤ r := one_le_char2RadiusBound.trans hrb
  have hchar : characteristic g r = 8 * Real.log r := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1]
    norm_num
  have hsum :
      (∑ i : Fin 5, targetReducedValence g (char2Target i) r) =
        5 * Real.log r - ∑ j : Fin 5, char2Shift (char2Root j) := by
    simp only [char2Target, targetReducedValence_coe]
    exact sum_reducedValence_coord_pow_eight hrb
  rw [hsum, hchar] at hr
  rw [hchar]
  dsimp only [C]
  linarith

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
`q`-small-function Second Main Theorem fails when the characteristic-zero hypothesis is
omitted. -/
theorem counterexample_char2_theorem1 :
    ¬ (∀ {q : ℕ}, 5 ≤ q →
        ∀ {f : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))}, ¬ f.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a → (∀ i : Fin q, IsSmallFun f (a i)) →
          ∃ S : ℝ → ℝ, IsSmallError f S ∧
            ∀ᶠ r in atTop,
              (2 * (q : ℝ) / 5) * characteristic f r ≤
                (∑ i : Fin q, targetReducedValence f (a i) r) + S r) := by
  intro hth1
  refine counterexample_char2_lemma1 fun {f} hf a hinj hsmall ↦ ?_
  obtain ⟨S, hS, hev⟩ := hth1 (le_refl 5) hf a hinj hsmall
  refine ⟨S, hS, ?_⟩
  filter_upwards [hev] with r hr
  linarith

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
four-subset truncated counting bound for two distinct meromorphic functions sharing small targets
fails when the characteristic-zero hypothesis is omitted. -/
theorem counterexample_char2_lemma2 :
    ¬ (∀ {q : ℕ} {f g : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))},
        ¬ f.IsConst → ¬ g.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a →
          (∀ j : Fin q, IsSmallFun f (a j)) → (∀ j : Fin q, IsSmallFun g (a j)) →
        ∀ (k : Fin q → ℕ∞), (∀ j : Fin q, 1 ≤ k j) →
          (∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j)) →
          f ≠ g →
        ∀ (I : Finset (Fin q)), I.card = 4 →
          ∃ S₁ S₂ : ℝ → ℝ, IsSmallError f S₁ ∧ IsSmallError g S₂ ∧
            ∀ᶠ r in atTop,
              (∑ j ∈ Finset.univ \ I, targetReducedValenceLE f (a j) (k j) r) ≤
                (∑ s ∈ I,
                  (targetReducedValenceGT f (a s) (k s) r +
                    targetReducedValenceGT g (a s) (k s) r)) +
                  S₁ r + S₂ r) := by
  intro hlm2
  let f : MeromorphicFun K₂ := coord K₂
  let g : MeromorphicFun K₂ := (coord K₂) ^ 8
  have hf : ¬ f.IsConst := not_isConst_coord
  have hg : ¬ g.IsConst := not_isConst_coord_pow (by omega)
  have hfg : f ≠ g := coord_ne_coord_pow_eight
  have hsmall_f : ∀ j : Fin 5, IsSmallFun f (char2Target j) := fun j ↦
    isSmallFun_algebraMap hf (char2Root j)
  have hsmall_g : ∀ j : Fin 5, IsSmallFun g (char2Target j) := fun j ↦
    isSmallFun_algebraMap hg (char2Root j)
  let I : Finset (Fin 5) := {0, 1, 2, 3}
  have hI_card : I.card = 4 := by decide
  have hI_compl : (Finset.univ \ I : Finset (Fin 5)) = {4} := by decide
  obtain ⟨S₁, S₂, hS₁, hS₂, hev⟩ := hlm2 hf hg char2Target char2Target_injective
    hsmall_f hsmall_g (fun _ ↦ ⊤) (fun _ ↦ le_top) targetZeroSet_coord_eq_coord_pow_eight hfg
    I hI_card
  let d₄ : ℝ := char2Shift (char2Root 4)
  have hS₁' : IsSmallError f (fun r ↦ S₁ r + d₄) := hS₁.add (isSmallError_const hf d₄)
  refine false_of_mul_add_characteristic_le_isSmallError hf hg (by norm_num : (0 : ℝ) < 1 / 9)
    hS₁' hS₂ ?_
  filter_upwards [hev, Filter.eventually_ge_atTop char2RadiusBound] with r hr hrb
  have hr1 : 1 ≤ r := one_le_char2RadiusBound.trans hrb
  have hrd4 : ‖char2Root 4‖ ≤ r := (norm_char2Root_le_bound 4).trans hrb
  rw [hI_compl, Finset.sum_singleton, targetReducedValenceLE_top] at hr
  simp only [targetReducedValenceGT_top, add_zero, Finset.sum_const_zero, zero_add] at hr
  have hlhs : targetReducedValence f (char2Target 4) r = Real.log r - d₄ := by
    rw [char2Target, targetReducedValence_coe, reducedValence_def]
    have hpow1 : f - algebraMap K₂ (MeromorphicFun K₂) (char2Root 4) =
        (coord K₂ - algebraMap K₂ (MeromorphicFun K₂) (char2Root 4)) ^ 1 := (pow_one _).symm
    rw [hpow1, weightedValence_coord_sub_pow_inv rfl (char2Root 4) (by omega) hr1 hrd4]
    simp [d₄, char2Shift]
  have hcf : characteristic f r = Real.log r := characteristic_coord hr1
  have hcg : characteristic g r = 8 * Real.log r := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1]
    norm_num
  rw [hlhs] at hr
  rw [hcf, hcg]
  linarith

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
five-small-function uniqueness corollary ignoring multiplicities fails when the characteristic-zero
hypothesis is omitted. -/
theorem counterexample_char2_corollary1 :
    ¬ (∀ {f g : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))},
        ¬ f.IsConst → ¬ g.IsConst →
        ∀ (a : Fin 5 → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a →
          (∀ j : Fin 5, IsSmallFun f (a j)) → (∀ j : Fin 5, IsSmallFun g (a j)) →
          (∀ j : Fin 5, targetZeroSet f (a j) ⊤ = targetZeroSet g (a j) ⊤) →
          f = g) := by
  intro hcor1
  let f : MeromorphicFun K₂ := coord K₂
  let g : MeromorphicFun K₂ := (coord K₂) ^ 8
  have hf : ¬ f.IsConst := not_isConst_coord
  have hg : ¬ g.IsConst := not_isConst_coord_pow (by omega)
  have hsmall_f : ∀ j : Fin 5, IsSmallFun f (char2Target j) := fun j ↦
    isSmallFun_algebraMap hf (char2Root j)
  have hsmall_g : ∀ j : Fin 5, IsSmallFun g (char2Target j) := fun j ↦
    isSmallFun_algebraMap hg (char2Root j)
  exact coord_ne_coord_pow_eight (hcor1 hf hg char2Target char2Target_injective
    hsmall_f hsmall_g targetZeroSet_coord_eq_coord_pow_eight)

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
uniqueness theorem with general truncation levels fails when the characteristic-zero hypothesis is
omitted. -/
theorem counterexample_char2_theorem2 :
    ¬ (∀ {q : ℕ}, 5 ≤ q →
        ∀ {f g : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))},
          ¬ f.IsConst → ¬ g.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a →
          (∀ j : Fin q, IsSmallFun f (a j)) → (∀ j : Fin q, IsSmallFun g (a j)) →
        ∀ (k : Fin q → ℕ∞), (∀ j : Fin q, 1 ≤ k j) →
          (∑ j : Fin q, (((k j : ℝ≥0∞) + 1)⁻¹).toReal) <
            (2 * (q : ℝ) * ((q : ℝ) - 4)) / (5 * ((q : ℝ) + 4)) →
          (∀ j : Fin q, targetZeroSet f (a j) (k j) = targetZeroSet g (a j) (k j)) →
          f = g) := by
  intro hth2
  refine counterexample_char2_corollary1 fun hf hg a hinj hsf hsg hshare ↦ ?_
  have hsum_lt :
      (∑ _ : Fin 5, (((((⊤ : ℕ∞) : ℝ≥0∞) + 1)⁻¹).toReal)) <
        (2 * (5 : ℝ) * ((5 : ℝ) - 4)) / (5 * ((5 : ℝ) + 4)) := by
    simp
    norm_num
  exact hth2 (le_refl 5) hf hg a hinj hsf hsg (fun _ ↦ ⊤) (fun _ ↦ le_top) hsum_lt hshare

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
uniqueness theorem with a uniform truncation level fails when the characteristic-zero hypothesis is
omitted. -/
theorem counterexample_char2_theorem3 :
    ¬ (∀ {q : ℕ}, 5 ≤ q →
        ∀ {f g : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))},
          ¬ f.IsConst → ¬ g.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a →
          (∀ j : Fin q, IsSmallFun f (a j)) → (∀ j : Fin q, IsSmallFun g (a j)) →
        ∀ {k : ℕ∞}, 1 ≤ k →
          ((3 * ((q : ℝ) + 4)) / (2 * ((q : ℝ) - 4)) : EReal) < (k : EReal) →
          (∀ j : Fin q, targetZeroSet f (a j) k = targetZeroSet g (a j) k) →
          f = g) := by
  intro hth3
  refine counterexample_char2_corollary1 fun hf hg a hinj hsf hsg hshare ↦ ?_
  have hk_gt : ((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : EReal) < ((⊤ : ℕ∞) : EReal) := by
    change (((3 * ((5 : ℝ) + 4)) / (2 * ((5 : ℝ) - 4)) : ℝ) : EReal) < ⊤
    exact EReal.coe_lt_top _
  exact hth3 (le_refl 5) hf hg a hinj hsf hsg le_top hk_gt hshare

/-- Positive-characteristic counterexample over `RatFunc.InftyComplex (ZMod 2)` showing that the
high-multiplicity reduced counting upper bound fails (even for `q = 5`) when the
characteristic-zero hypothesis is omitted. -/
theorem counterexample_char2_lemma3 :
    ¬ (∀ {q : ℕ}, 5 ≤ q →
        ∀ {f : MeromorphicFun (RatFunc.InftyComplex (ZMod 2))}, ¬ f.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (RatFunc.InftyComplex (ZMod 2)))),
          Function.Injective a → (∀ i : Fin q, IsSmallFun f (a i)) →
        ∀ {k : ℕ∞}, 1 ≤ k →
          ∃ S : ℝ → ℝ, IsSmallError f S ∧
            ∀ᶠ r in atTop,
              (∑ i : Fin q, targetReducedValenceGT f (a i) k r) ≤
                (3 * (q : ℝ) / 5) * ((k : ℝ≥0∞)⁻¹).toReal * characteristic f r + S r) := by
  intro hlm3
  let g₄ : MeromorphicFun K₂ := (coord K₂) ^ 4
  have hg₄ : ¬ g₄.IsConst := not_isConst_coord_pow (by omega)
  let c₄ : Fin 5 → K₂ := fun j ↦ (char2Root j) ^ 4
  have hc₄_inj : Function.Injective c₄ := by
    intro i j hij
    apply char2Root_injective
    calc char2Root i = (char2Root i) ^ 8 := (char2Root_pow_eight i).symm
      _ = (c₄ i) ^ 2 := by dsimp [c₄]; ring
      _ = (c₄ j) ^ 2 := by rw [hij]
      _ = (char2Root j) ^ 8 := by dsimp [c₄]; ring
      _ = char2Root j := char2Root_pow_eight j
  let a₄ : Fin 5 → WithTop (MeromorphicFun K₂) := fun j ↦
    (algebraMap K₂ (MeromorphicFun K₂) (c₄ j) : MeromorphicFun K₂)
  have ha₄_inj : Function.Injective a₄ := fun _ _ hij ↦
    hc₄_inj (algebraMap_injective (WithTop.coe_injective hij))
  have hsmall : ∀ i : Fin 5, IsSmallFun g₄ (a₄ i) := fun i ↦
    isSmallFun_algebraMap hg₄ (c₄ i)
  have hk1 : (1 : ℕ∞) ≤ (3 : ℕ) := by norm_cast
  obtain ⟨S, hS, hev⟩ := hlm3 (le_refl 5) hg₄ a₄ ha₄_inj hsmall hk1
  let C : ℝ := ∑ j : Fin 5, char2Shift (char2Root j)
  have hSC : IsSmallError g₄ (fun r ↦ S r + C) := hS.add (isSmallError_const hg₄ C)
  refine false_of_mul_characteristic_le_isSmallError hg₄ (by norm_num : (0 : ℝ) < 1 / 4) hSC ?_
  filter_upwards [hev, Filter.eventually_ge_atTop char2RadiusBound] with r hr hrb
  have hr1 : 1 ≤ r := one_le_char2RadiusBound.trans hrb
  have hchar : characteristic g₄ r = 4 * Real.log r := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1]
    norm_num
  have hterm : ∀ i : Fin 5,
      targetReducedValenceGT g₄ (a₄ i) (3 : ℕ) r =
        Real.log r - char2Shift (char2Root i) := by
    intro i
    have hrd : ‖char2Root i‖ ≤ r := (norm_char2Root_le_bound i).trans hrb
    have hdiff : g₄ - algebraMap K₂ (MeromorphicFun K₂) (c₄ i) =
        (coord K₂ - algebraMap K₂ (MeromorphicFun K₂) (char2Root i)) ^ 4 := by
      dsimp only [g₄, c₄]
      rw [map_pow, sub_pow_four_char_two]
    rw [targetReducedValenceGT_def, targetRecip_coe, hdiff,
      weightedValence_coord_sub_pow_inv (truncGTWeight_zero _) (char2Root i) (by omega) hr1 hrd]
    have hw4 : truncGTWeight (3 : ℕ) 4 = 1 := by
      rw [truncGTWeight_def]
      norm_cast
    rw [hw4]
    simp [char2Shift]
  have hsum :
      (∑ i : Fin 5, targetReducedValenceGT g₄ (a₄ i) (3 : ℕ) r) =
        5 * Real.log r - C := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [C]
    norm_num
  have hk_inv : (((((3 : ℕ) : ℕ∞) : ℝ≥0∞)⁻¹).toReal) = (1 : ℝ) / 3 := by
    norm_num
  rw [hsum, hk_inv, hchar] at hr
  rw [hchar]
  linarith

/-- Characteristic-zero counterexample over `PadicComplex 2` (`ℂ_[2]`) showing that the
high-multiplicity reduced counting upper bound fails for `q = 1` and `k = 2` when the hypothesis
`5 ≤ q` is omitted. -/
theorem counterexample_lemma3_small_q :
    ¬ (∀ {q : ℕ} {f : MeromorphicFun (PadicComplex 2)}, ¬ f.IsConst →
        ∀ (a : Fin q → WithTop (MeromorphicFun (PadicComplex 2))),
          Function.Injective a → (∀ i : Fin q, IsSmallFun f (a i)) →
        ∀ {k : ℕ∞}, 1 ≤ k →
          ∃ S : ℝ → ℝ, IsSmallError f S ∧
            ∀ᶠ r in atTop,
              (∑ i : Fin q, targetReducedValenceGT f (a i) k r) ≤
                (3 * (q : ℝ) / 5) * ((k : ℝ≥0∞)⁻¹).toReal * characteristic f r + S r) := by
  intro hlm3
  let f : MeromorphicFun (PadicComplex 2) := (coord (PadicComplex 2)) ^ 3
  have hf : ¬ f.IsConst := not_isConst_coord_pow (by omega)
  let a : Fin 1 → WithTop (MeromorphicFun (PadicComplex 2)) := fun _ ↦ 0
  have hainj : Function.Injective a := fun i j _ ↦ Subsingleton.elim i j
  have hasmall : ∀ i : Fin 1, IsSmallFun f (a i) := fun _ ↦ isSmallFun_zero f
  have hk1 : (1 : ℕ∞) ≤ (2 : ℕ) := by norm_cast
  obtain ⟨S, hS, hev⟩ := hlm3 hf a hainj hasmall hk1
  refine false_of_mul_characteristic_le_isSmallError hf (by norm_num : (0 : ℝ) < 1 / 30) hS ?_
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with r hr hr1
  have hchar : characteristic f r = 3 * Real.log r := by
    rw [characteristic_pow _ _ hr1, characteristic_coord hr1]
    norm_num
  have hsum : (∑ i : Fin 1, targetReducedValenceGT f (a i) (2 : ℕ) r) = Real.log r := by
    have ha0 : a 0 =
        ((algebraMap (PadicComplex 2) (MeromorphicFun (PadicComplex 2)) 0 :
          MeromorphicFun (PadicComplex 2)) : WithTop _) := by
      simp [a]
    rw [Fin.sum_univ_one, ha0, targetReducedValenceGT_def, targetRecip_coe]
    have hdiff : f - algebraMap (PadicComplex 2) (MeromorphicFun (PadicComplex 2)) 0 =
        (coord (PadicComplex 2) -
          algebraMap (PadicComplex 2) (MeromorphicFun (PadicComplex 2)) 0) ^ 3 := by
      simp [f]
    rw [hdiff,
      weightedValence_coord_sub_pow_inv (truncGTWeight_zero _) 0 (by omega) hr1
        (by rw [norm_zero]; exact zero_le_one.trans hr1)]
    have hw3 : truncGTWeight (2 : ℕ) 3 = 1 := by
      rw [truncGTWeight_def]
      norm_cast
    rw [hw3]
    simp
  have hk_inv : (((((2 : ℕ) : ℕ∞) : ℝ≥0∞)⁻¹).toReal) = (1 : ℝ) / 2 := by
    norm_num
  rw [hsum, hk_inv, hchar] at hr
  rw [hchar]
  linarith

end Papers.arxiv_2111_08917
