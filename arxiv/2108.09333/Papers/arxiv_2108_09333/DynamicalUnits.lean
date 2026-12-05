module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2108_09333.CyclotomicNecklace
public import Papers.arxiv_2108_09333.MainTheorem

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Fixed-Point Dynatomic Evaluation and Universal Dynamical Units

Formalization of Proposition 3.4, §1.1, and §3.2 (Example 3.7–Corollary 3.10) of
Doyle–Fili–Hyde (`arXiv:2108.09333v1`) under standard Lean axioms:
- **Proposition 3.4 (``)**: `eval_dynatomicPoly_fixedPoint`,
  `eval_dynatomicPoly_fixedPoint_eq_one_of_deriv_eq_zero`, `eval_dynatomicPoly_fixedPoint_eq_one`,
  and `counterexample_prop_dynatomic_cyclotomic_n_eq_one` ($n = 1$).
- **Universal Dynamical Units (§1.1, §3.2)**: `universal_dynamical_unit_prod`,
  `universal_dynamical_unit_prod_numberField`, `isIntegral_and_isUnit_sub_of_genDynatomicPoly_dvd`,
  `isIntegral_and_isUnit_sub_numberField`, `example_strictly_preperiodic_unit` (Example 3.7),
  `dynatomicPoly_dvd_sub_one_of_prime_modEq_one` (Corollary 3.8, ``),
  `resultant_genDynatomicPoly_one_one_dynatomicPoly`,
  `prod_genDynatomicPoly_one_one_roots_eq_one` (Proposition 3.9),
  `quadratic_dynamical_unit_prod`, and `cubic_x_cube_add_one_dynamical_unit_prod` (Corollary 3.10).

## Formalization notes
- Proposition 3.4 requires $n \ge 2$ when $\lambda = f'(\alpha)$ is a primitive $n$-th root of
  unity: at $n = 1$, $\gcd(1, d) = 1$ and $(x - 1) \mid M_d(x)$ hold for all $d \ge 2$, yet
  $\Phi_{f,d}(\alpha) = \Phi_d(1) \ne 1$ (e.g., $f(x) = x^2 - x + 1$, $\alpha = 1$, $d = 2$ gives
  $\Phi_{f,2}(1) = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial
open Polynomial
open ArithmeticFunction (moebius)

/-! ### Shared arithmetic and polynomial helpers -/

section Helpers

private lemma moebius_cases (e : ℕ) : moebius e = 0 ∨ moebius e = 1 ∨ moebius e = -1 := by
  have h := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := e))
  rcases Int.natAbs_eq (moebius e) with h' | h' <;> omega

private lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ e ∈ n.divisors, moebius e = 0 := by
  have hmul := ArithmeticFunction.ext_iff.mp ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ite_eq_right_iff.mpr (by omega),
    Nat.sum_divisorsAntidiagonal
      (fun d m ↦ moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) m)] at hmul
  refine (Finset.sum_congr rfl fun e he ↦ ?_).trans hmul
  have he_dvd := Nat.dvd_of_mem_divisors he
  have hdiv_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd)
    (Nat.pos_of_mem_divisors he)
  simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']

lemma one_lt_div_of_dvd_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a ∣ b) (hlt : a < b) :
    1 < b / a := by
  have hm := Nat.div_mul_cancel hab; rcases Nat.eq_zero_or_pos (b / a) with h0 | hpos
  · rw [h0, zero_mul] at hm; omega
  · by_cases h1 : b / a = 1 <;> [rw [h1, one_mul] at hm; skip] <;> omega

lemma mul_left_cancel_of_monic {R : Type*} [CommRing R] {p a b : R[X]}
    (hp : p.Monic) (h : p * a = p * b) : a = b := by
  by_contra hne
  have hlc := leadingCoeff_mul' (p := p) (q := a - b)
    (by rw [hp.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne))
  rw [show p * (a - b) = 0 by rw [mul_sub, sub_eq_zero]; exact h, leadingCoeff_zero,
    hp.leadingCoeff, one_mul] at hlc
  exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne) hlc.symm

lemma monic_isUnit_lc {S : Type*} [Semiring S] {p : S[X]} (hp : p.Monic) :
    IsUnit p.leadingCoeff := hp.leadingCoeff ▸ isUnit_one

private lemma natDegree_X_pow_add_of_degree_lt {S : Type*} [Semiring S] [Nontrivial S] {k : ℕ}
    {q : S[X]} (hq : q.degree < k) : (X ^ k + q).natDegree = k := by
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private lemma isUnit_lc_of_natDegree_ge_two {F : Type*} [Field F] {f : F[X]}
    (hf_deg : 2 ≤ f.natDegree) : IsUnit f.leadingCoeff :=
  Ne.isUnit (leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega)

lemma dynatomicPoly_one {R : Type*} [CommRing R] {f : R[X]} (hf_deg : 2 ≤ f.natDegree)
    (hf_lc : IsUnit f.leadingCoeff) : dynatomicPoly f 1 = f - X := by
  simpa [polyIterate_one] using prod_dynatomicPoly hf_deg hf_lc le_rfl

lemma eval_eq_one_of_dvd_sub_one {S : Type*} [CommRing S] {P Q : S[X]} (hdvd : P ∣ Q - 1)
    {α : S} (hα : P.eval α = 0) : Q.eval α = 1 := by
  obtain ⟨U, hU⟩ := hdvd; have hev := congr_arg (eval α) hU
  rwa [eval_sub, eval_one, eval_mul, hα, zero_mul, sub_eq_zero] at hev

private lemma necklacePoly_eq_inv_mul (d : ℕ) (hd : 1 ≤ d) :
    necklacePoly d = C ((d : ℚ)⁻¹) * ∑ e ∈ d.divisors, C (moebius e : ℚ) * X ^ (d / e) := by
  rw [← C_mul_necklacePoly hd, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), C_1, one_mul]

end Helpers

/-! ### Proposition 3.4: Evaluation of dynatomic polynomials at fixed points -/

section FixedPointEval

private lemma poly_fixedPoint_taylor_two {K : Type*} [Field K] (h : K[X]) (α : K)
    (hfix : h.eval α = α) : ∃ v : K[X],
      h = C α + C (h.derivative.eval α) * (X - C α) + (X - C α) ^ 2 * v := by
  set d := h.derivative.eval α; obtain ⟨u, hu⟩ : X - C α ∣ h - C α :=
    dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_sub, eval_C, hfix, sub_self])
  have huα : u.eval α = d := by
    have hd := congr_arg (eval α ∘ derivative) hu; dsimp only [Function.comp_apply] at hd
    simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  obtain ⟨v, hv⟩ : X - C α ∣ u - C d :=
    dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_sub, eval_C, huα, sub_self])
  exact ⟨v, by rw [← sub_add_cancel h (C α), hu, eq_add_of_sub_eq hv]; ring⟩

private lemma polyIterate_sub_X_fixedPoint_linear {K : Type*} [Field K] (h : K[X]) (α : K)
    (hfix : h.eval α = α) : ∀ j : ℕ, ∃ w : K[X], h.polyIterate j - X =
        C ((h.derivative.eval α) ^ j - 1) * (X - C α) + (X - C α) ^ 2 * w := by
  set lam := h.derivative.eval α; set L := X - C α
  obtain ⟨v, hv⟩ := poly_fixedPoint_taylor_two h α hfix
  have hh_form : h - X = C (lam - 1) * L + L ^ 2 * v := by rw [hv, map_sub, map_one]; ring
  intro j; induction j with | zero => exact ⟨0, by simp⟩ | succ j ih =>
    obtain ⟨wj, hwj⟩ := ih
    have hj_sub_α : h.polyIterate j - C α = L * (C (lam ^ j) + L * wj) := by
      rw [← sub_add_cancel (h.polyIterate j) X, hwj, map_sub, map_one]; dsimp only [L]; ring
    have hstep : h.polyIterate (j + 1) - h.polyIterate j = (h - X).comp (h.polyIterate j) := by
      rw [polyIterate_succ, sub_comp, X_comp]
    rw [← sub_add_sub_cancel (h.polyIterate (j + 1)) (h.polyIterate j) X, hstep, hh_form,
      add_comp, mul_comp, mul_comp, pow_comp, C_comp,
      show L.comp (h.polyIterate j) = h.polyIterate j - C α by dsimp only [L]; simp, hj_sub_α, hwj]
    refine ⟨C (lam - 1) * wj + (C (lam ^ j) + L * wj) ^ 2 * (v.comp (h.polyIterate j)) + wj, ?_⟩
    rw [pow_succ lam j]; simp only [map_sub, map_one, map_mul]; ring

private lemma mem_sigma_divisors_iff {d e m : ℕ} (hd : 0 < d) :
    ⟨e, m⟩ ∈ d.divisors.sigma (fun e ↦ (d / e).divisors) ↔ e * m ∣ d := by
  rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors]
  refine ⟨fun ⟨⟨hed, _⟩, ⟨hm, _⟩⟩ ↦ Nat.mul_div_cancel' hed ▸ mul_dvd_mul_left e hm, fun hem ↦ ?_⟩
  have hed := dvd_of_mul_right_dvd hem; have he0 := Nat.pos_of_dvd_of_pos hed hd
  exact ⟨⟨hed, by omega⟩, ⟨(Nat.mul_dvd_mul_iff_left he0).mp (by rwa [Nat.mul_div_cancel' hed]),
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hd hed) he0)⟩⟩

private lemma cyclotomic_mul_neg_eq_pos (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    (∏ e ∈ d.divisors with moebius e = -1, (X ^ (d / e) - 1 : R[X])) * cyclotomic d R =
      ∏ e ∈ d.divisors with moebius e = 1, (X ^ (d / e) - 1 : R[X]) := by
  classical
  have hsplit : ∀ (w : ℤ → ℕ) (p : ℤ → Prop) [DecidablePred p]
      (hw : ∀ x : ℤ, x.natAbs ≤ 1 → w x = if p x then 1 else 0),
      (∏ e ∈ d.divisors with p (moebius e), (X ^ (d / e) - 1 : R[X])) =
      ∏ e ∈ d.divisors, (∏ m ∈ (d / e).divisors, cyclotomic m R) ^ w (moebius e) :=
    fun w p _ hw ↦ by
      rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [prod_cyclotomic_eq_X_pow_sub_one (Nat.div_pos (Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)) R,
        hw _ (by rcases moebius_cases e with h | h | h <;> simp [h])]; split_ifs <;> simp
  rw [hsplit (fun x ↦ (-x).toNat) (· = -1)
        (fun x _ ↦ by split_ifs <;> rcases Int.natAbs_eq x with h | h <;> omega),
      hsplit Int.toNat (· = 1)
        (fun x _ ↦ by split_ifs <;> rcases Int.natAbs_eq x with h | h <;> omega)]
  have hswap : ∀ w : ℤ → ℕ,
      (∏ e ∈ d.divisors, (∏ m ∈ (d / e).divisors, cyclotomic m R) ^ w (moebius e)) =
      ∏ m ∈ d.divisors, cyclotomic m R ^ ∑ e ∈ (d / m).divisors, w (moebius e) := fun w ↦ by
    simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum, Finset.prod_sigma']
    refine Finset.prod_nbij' (fun x : Σ _ : ℕ, ℕ ↦ (⟨x.2, x.1⟩ : Σ _ : ℕ, ℕ))
      (fun x : Σ _ : ℕ, ℕ ↦ (⟨x.2, x.1⟩ : Σ _ : ℕ, ℕ))
      (fun ⟨e, m⟩ hx ↦ (mem_sigma_divisors_iff (by omega)).mpr
        (mul_comm e m ▸ (mem_sigma_divisors_iff (by omega)).mp hx))
      (fun ⟨m, e⟩ hx ↦ (mem_sigma_divisors_iff (by omega)).mpr
        (mul_comm m e ▸ (mem_sigma_divisors_iff (by omega)).mp hx))
      (fun ⟨_, _⟩ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ rfl)
  rw [hswap (fun x ↦ (-x).toNat), hswap Int.toNat]
  have hd_mem := Nat.mem_divisors.mpr ⟨dvd_refl d, (by omega : d ≠ 0)⟩
  rw [← Finset.mul_prod_erase d.divisors _ hd_mem, ← Finset.mul_prod_erase d.divisors _ hd_mem]
  simp only [Nat.div_self (by omega : 0 < d), Nat.divisors_one, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, show (-1 : ℤ).toNat = 0 by rfl,
    show (1 : ℤ).toNat = 1 by rfl, pow_zero, one_mul, pow_one, mul_comm]
  congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_; rw [Finset.mem_erase, Nat.mem_divisors] at hm
  have hdiff_eq : (∑ e ∈ (d / m).divisors, (moebius e : ℤ)) =
      (∑ e ∈ (d / m).divisors, ((moebius e).toNat : ℤ)) -
        ∑ e ∈ (d / m).divisors, ((-moebius e).toNat : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases moebius_cases e with h | h | h <;> simp [h]
  rw [sum_moebius_divisors_eq_zero (one_lt_div_of_dvd_of_lt (Nat.pos_of_dvd_of_pos hm.2.1
    (by omega)) hm.2.1 (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm.2.1) hm.1)),
    eq_comm, sub_eq_zero] at hdiff_eq
  congr 1; exact_mod_cast hdiff_eq.symm

private lemma filter_moebius_card_eq {d : ℕ} (hd : 2 ≤ d) :
    (d.divisors.filter fun e ↦ moebius e = 1).card =
      (d.divisors.filter fun e ↦ moebius e = -1).card := by
  have hdecomp : ∑ e ∈ d.divisors, moebius e = ((d.divisors.filter fun e ↦ moebius e = 1).card : ℤ)
      - ((d.divisors.filter fun e ↦ moebius e = -1).card : ℤ) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rcases moebius_cases e with h | h | h <;> simp [h]
  rw [sum_moebius_divisors_eq_zero hd, eq_comm, sub_eq_zero] at hdecomp; exact_mod_cast hdecomp

private lemma natDegree_C_add_C_mul_X_sub_C_le {S : Type*} [CommRing S] (a b c : S) :
    (C a + C b * (X - C c)).natDegree ≤ 1 :=
  le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le (a := b)
    (f := X - C c)) (le_trans (natDegree_sub_le _ _) (max_le natDegree_X_le (by simp)))))

/-- Proposition 3.4 (``, first part): for any field `K`, any
polynomial `f ∈ K[X]` of degree at least `2` with fixed point `α ∈ K`, and any `d ≥ 2`,
`Φ_{f,d}(α) = Φ_d(f'(α))`. -/
theorem eval_dynatomicPoly_fixedPoint {K : Type*} [Field K] {f : K[X]}
    (hf_deg : 2 ≤ f.natDegree) {α : K} (hfix : f.eval α = α) {d : ℕ} (hd : 2 ≤ d) :
    eval α (dynatomicPoly f d) = eval (f.derivative.eval α) (cyclotomic d K) := by
  obtain ⟨v, hv⟩ := poly_fixedPoint_taylor_two f α hfix; let A := K[X]; let E := RatFunc K
  let αA : A := C α; let LA : A[X] := X - C αA; let F : A[X] := C αA + C X * LA + LA ^ 2 * v.map C
  let evLam : A →+* K := evalRingHom (f.derivative.eval α); have hF_evLam : F.map evLam = f := by
    have hv_map : (v.map C).map evLam = v := by
      ext i; rw [coeff_map, coeff_map, coe_evalRingHom, eval_C]
    dsimp only [F, LA, αA]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hv_map]
    rw [show evLam (C α) = α by dsimp only [evLam]; rw [coe_evalRingHom, eval_C],
      show evLam X = f.derivative.eval α by dsimp only [evLam]; rw [coe_evalRingHom, eval_X], ← hv]
  have hsub_deg : ((X - C α) ^ 2 * v).natDegree = f.natDegree := by
    rw [show (X - C α) ^ 2 * v = f - (C α + C (f.derivative.eval α) * (X - C α)) by
        conv_rhs => lhs; rw [hv]
        ring, natDegree_sub_eq_left_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_C_add_C_mul_X_sub_C_le _ _ _) (by omega))]
  have hv0 : v ≠ 0 := fun hv0 ↦ by rw [hv0, mul_zero, natDegree_zero] at hsub_deg; omega
  have hdeg_vC : (v.map C).natDegree = f.natDegree - 2 := by
    rw [Monic.natDegree_mul' (Monic.pow (monic_X_sub_C α) 2) hv0, natDegree_pow,
      natDegree_X_sub_C] at hsub_deg
    rw [natDegree_map_eq_of_injective C_injective]; omega
  have hLA_monic : (LA ^ 2).Monic := Monic.pow (monic_X_sub_C αA) 2
  have hvC0 : v.map C ≠ 0 := map_ne_zero hv0
  have hlin_lt_A : (C αA + C X * LA).natDegree < (LA ^ 2 * v.map C).natDegree := by
    rw [Monic.natDegree_mul' hLA_monic hvC0, natDegree_pow, natDegree_X_sub_C, hdeg_vC]
    exact lt_of_le_of_lt (natDegree_C_add_C_mul_X_sub_C_le _ _ _) (by omega)
  have hF_deg : F.natDegree = f.natDegree := by
    dsimp only [F]; rw [add_comm (C αA + _), natDegree_add_eq_left_of_natDegree_lt hlin_lt_A,
      Monic.natDegree_mul' hLA_monic hvC0, natDegree_pow, natDegree_X_sub_C, hdeg_vC]; omega
  have hF_lc : IsUnit F.leadingCoeff := by
    have hF_lc_eq : F.leadingCoeff = C v.leadingCoeff := by
      dsimp only [F]; rw [add_comm (C αA + _), leadingCoeff,
        natDegree_add_eq_left_of_natDegree_lt hlin_lt_A, coeff_add,
        coeff_eq_zero_of_natDegree_lt hlin_lt_A, add_zero, ← leadingCoeff, leadingCoeff_mul,
        hLA_monic.leadingCoeff, one_mul, leadingCoeff_map_of_injective C_injective]
    have hlc_map : evLam F.leadingCoeff = f.leadingCoeff := by
      have h1 : (F.map evLam).coeff f.natDegree = evLam (F.coeff f.natDegree) :=
        coeff_map evLam f.natDegree
      rwa [hF_evLam, ← leadingCoeff, ← hF_deg, ← leadingCoeff, eq_comm] at h1
    rw [hF_lc_eq, show v.leadingCoeff = f.leadingCoeff from by
      have h1 := congr_arg evLam hF_lc_eq
      rw [hlc_map, coe_evalRingHom, eval_C] at h1; exact h1.symm, isUnit_C]
    exact isUnit_lc_of_natDegree_ge_two hf_deg
  let ι : A →+* E := algebraMap A E; let FE : E[X] := F.map ι; let αE : E := ι αA
  have hιX : (algebraMap A E) X = RatFunc.X := RatFunc.algebraMap_X
  have hFE_deg : FE.natDegree = f.natDegree :=
    (natDegree_map_eq_of_injective (IsFractionRing.injective A E) F).trans hF_deg
  have hFE_fix : FE.eval αE = αE := by dsimp only [FE, αE, F, LA, αA]; simp [eval_map]
  have hFE_deriv : FE.derivative.eval αE = RatFunc.X := by
    dsimp only [FE, αE, F, LA, αA, ι]; rw [derivative_map]
    simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_sub,
      derivative_X, sub_zero, mul_one, zero_mul, derivative_pow, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, eval_map, eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_pow,
      sub_self, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), hιX, add_zero]
  choose w hw using polyIterate_sub_X_fixedPoint_linear FE αE hFE_fix
  let Q : ℕ → E[X] := fun j ↦ C (RatFunc.X ^ j - 1) + (X - C αE) * w j
  have hfac_j : ∀ j : ℕ, FE.polyIterate j - X = (X - C αE) * Q j :=
    fun j ↦ by rw [hw j, hFE_deriv]; dsimp only [Q]; ring
  have hQ_eval : ∀ j : ℕ, (Q j).eval αE = RatFunc.X ^ j - 1 := fun j ↦ by dsimp only [Q]; simp
  let negSet := d.divisors.filter fun e ↦ moebius e = -1
  have hmul_FE := dynatomicNegProd_mul_dynatomicPoly (by rw [hFE_deg]; exact hf_deg)
    (isUnit_lc_of_natDegree_ge_two (by rw [hFE_deg]; exact hf_deg)) (by omega : 1 ≤ d)
  have hprod_fac : ∀ c : ℤ, (∏ e ∈ d.divisors with moebius e = c, (FE.polyIterate (d / e) - X)) =
      (X - C αE) ^ (d.divisors.filter fun e ↦ moebius e = c).card *
        ∏ e ∈ d.divisors with moebius e = c, Q (d / e) := fun c ↦ by
    simp_rw [hfac_j]; rw [Finset.prod_mul_distrib, Finset.prod_const]
  change (∏ e ∈ negSet, (FE.polyIterate (d / e) - X)) * dynatomicPoly FE d =
    ∏ e ∈ d.divisors with moebius e = 1, (FE.polyIterate (d / e) - X) at hmul_FE
  rw [hprod_fac (-1), hprod_fac 1, filter_moebius_card_eq hd] at hmul_FE
  have hev_FE := congr_arg (eval αE) (mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero αE))
    (by linear_combination hmul_FE : (X - C αE) ^ negSet.card *
      ((∏ e ∈ negSet, Q (d / e)) * dynatomicPoly FE d) =
      (X - C αE) ^ negSet.card * ∏ e ∈ d.divisors with moebius e = 1, Q (d / e)))
  simp only [eval_mul, eval_prod, hQ_eval] at hev_FE
  have hcyc_E := congr_arg (eval (RatFunc.X : E)) (cyclotomic_mul_neg_eq_pos E (by omega : 1 ≤ d))
  simp only [eval_mul, eval_prod, eval_sub, eval_X_pow, eval_one] at hcyc_E
  have hneg_prod_ne : (∏ e ∈ negSet, ((RatFunc.X : E) ^ (d / e) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he h0 ↦ by
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      have hpos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1)
        (Nat.pos_of_dvd_of_pos he.1.1 (by omega))
      have hdeg0 : (X ^ (d / e) - 1 : A).natDegree = 0 := by
        rw [(IsFractionRing.injective A E) ((by dsimp only [ι]; rw [map_sub, map_pow, map_one,
          hιX] : ι (X ^ (d / e) - 1) = (RatFunc.X : E) ^ (d / e) - 1).trans
          (h0.trans (map_zero ι).symm)), natDegree_zero]
      rw [natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_one, natDegree_X_pow]; exact hpos), natDegree_X_pow] at hdeg0; omega
  have hev_eq_E := mul_left_cancel₀ hneg_prod_ne (hev_FE.trans hcyc_E.symm)
  have hA_eq : (dynatomicPoly F d).eval αA = (cyclotomic d A).eval X :=
    IsFractionRing.injective A E (by
      rw [show ι ((dynatomicPoly F d).eval αA) = (dynatomicPoly FE d).eval αE by
            dsimp only [FE, αE]; rw [← eval_map_apply,
              dynatomicPoly_map ι (by rw [hF_deg]; exact hf_deg) hF_lc d],
          show ι ((cyclotomic d A).eval X) = (cyclotomic d E).eval (RatFunc.X : E) by
            rw [← eval_map_apply, map_cyclotomic d ι]; rfl, hev_eq_E])
  have hspec := congr_arg evLam hA_eq
  rwa [show evLam ((dynatomicPoly F d).eval αA) = (dynatomicPoly f d).eval α by
        rw [← eval_map_apply, dynatomicPoly_map evLam (by rw [hF_deg]; exact hf_deg) hF_lc d,
          hF_evLam]; change eval (eval _ (C α)) _ = _; rw [eval_C],
      show evLam ((cyclotomic d A).eval X) = (cyclotomic d K).eval (f.derivative.eval α) by
        rw [← eval_map_apply, map_cyclotomic d evLam]; change eval (eval _ X) _ = _; rw [eval_X]]
    at hspec

/-- Proposition 3.4 (superattracting case `f'(α) = 0`): if `α` is a fixed point of `f` with
`f'(α) = 0` and `d ≥ 2`, then `Φ_{f,d}(α) = 1`. -/
theorem eval_dynatomicPoly_fixedPoint_eq_one_of_deriv_eq_zero {K : Type*} [Field K]
    {f : K[X]} (hf_deg : 2 ≤ f.natDegree) {α : K} (hfix : f.eval α = α)
    (hderiv : f.derivative.eval α = 0) {d : ℕ} (hd : 2 ≤ d) :
    eval α (dynatomicPoly f d) = 1 := by
  rw [eval_dynatomicPoly_fixedPoint hf_deg hfix hd, hderiv, ← coeff_zero_eq_eval_zero]
  exact cyclotomic_coeff_zero K (by omega)

/-- Proposition 3.4 (root-of-unity multiplier case, with `2 ≤ n`): if `d ≥ 2`, `n ≥ 2`,
`f'(α)` is a primitive `n`-th root of unity, `Nat.Coprime n d`, and `x^n - 1 ∣ M_d(x)` in `ℚ[x]`,
then `Φ_{f,d}(α) = 1`. -/
theorem eval_dynatomicPoly_fixedPoint_eq_one {K : Type*} [Field K] {f : K[X]}
    (hf_deg : 2 ≤ f.natDegree) {α : K} (hfix : f.eval α = α) {d n : ℕ}
    (hd : 2 ≤ d) (hn : 2 ≤ n) (hprim : IsPrimitiveRoot (f.derivative.eval α) n)
    (hcop : Nat.Coprime n d) (hdvd : (X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    eval α (dynatomicPoly f d) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  rw [eval_dynatomicPoly_fixedPoint hf_deg hfix hd]; set lam := f.derivative.eval α
  have hrel := necklaceOp_groupRing_eq_zero_of_X_pow_sub_one_dvd (by omega) (by omega) hcop hdvd
  have hunit_ne : ∀ u : (ZMod n)ˣ, lam ^ u.val.val - 1 ≠ 0 := fun u h0 ↦ by
    have hpos : 0 < u.val.val :=
      Nat.pos_of_ne_zero fun h0' ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0')
    exact hprim.pow_ne_one_of_pos_of_lt (by omega) u.val.val_lt (sub_eq_zero.mp h0)
  let g : (ZMod n)ˣ → Kˣ := fun u ↦ Units.mk0 (lam ^ u.val.val - 1) (hunit_ne u)
  let φ : MonoidAlgebra ℤ (ZMod n)ˣ → Kˣ := fun w ↦ ∏ u ∈ w.coeff.support, (g u) ^ (w.coeff u)
  have hφ_add : ∀ w₁ w₂ : MonoidAlgebra ℤ (ZMod n)ˣ, φ (w₁ + w₂) = φ w₁ * φ w₂ := by
    classical
    intro w₁ w₂; let S := w₁.coeff.support ∪ w₂.coeff.support
    have hS : ∀ (w : MonoidAlgebra ℤ (ZMod n)ˣ), w.coeff.support ⊆ S →
        φ w = ∏ u ∈ S, (g u) ^ (w.coeff u) := fun w hw ↦
      Finset.prod_subset hw fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.mp hu]
    rw [hS (w₁ + w₂) (fun u hu ↦ by
        rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hu
        rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        by_contra hnot; push Not at hnot; exact hu (by simp [hnot.1, hnot.2])),
      hS w₁ Finset.subset_union_left, hS w₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, zpow_add]
  have hφ_sum : ∀ {ι : Type} (s : Finset ι) (t : ι → MonoidAlgebra ℤ (ZMod n)ˣ),
      φ (∑ e ∈ s, t e) = ∏ e ∈ s, φ (t e) := by
    classical
    intro ι s t; induction s using Finset.induction_on with
    | empty => simp [φ]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hφ_add, ih]
  have hφ_single : ∀ (u : (ZMod n)ˣ) (c : ℤ), φ (MonoidAlgebra.single u c) = (g u) ^ c :=
    fun u c ↦ by
      by_cases hc : c = 0
      · subst hc; simp [φ]
      · simp [φ, MonoidAlgebra.coeff_single, Finsupp.support_single u hc]
  have hφ0 : φ (∑ e ∈ d.divisors.attach, (moebius e.1 : ℤ) • MonoidAlgebra.single
      (ZMod.unitOfCoprime (d / e.1) (hcop.symm.coprime_dvd_left
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2)))) (1 : ℤ)) = 1 := by
    rw [hrel]; simp [φ]
  rw [hφ_sum] at hφ0
  have hprod_units : (∏ e ∈ d.divisors.attach, (g (ZMod.unitOfCoprime (d / e.1)
      (hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2))))) ^
      (moebius e.1)) = 1 := by
    rw [← hφ0]; refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [MonoidAlgebra.smul_single, zsmul_eq_mul, mul_one, hφ_single]; rfl
  have hprod_K : (∏ e ∈ d.divisors, (lam ^ (d / e) - 1) ^ (moebius e)) = 1 := by
    rw [← Finset.prod_attach d.divisors fun e ↦ (lam ^ (d / e) - 1) ^ (moebius e)]
    have hval := congr_arg (Units.coeHom K) hprod_units; rw [map_one, map_prod] at hval
    refine Eq.trans ?_ hval; refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]; congr 1; dsimp only [g]
    rw [Units.val_mk0, ZMod.coe_unitOfCoprime, ZMod.val_natCast, sub_left_inj]; conv_lhs =>
      rw [← Nat.mod_add_div (d / e.1) n, pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  have hsplit_K : (∏ e ∈ d.divisors, (lam ^ (d / e) - 1) ^ (moebius e)) =
      (∏ e ∈ d.divisors with moebius e = 1, (lam ^ (d / e) - 1)) *
        (∏ e ∈ d.divisors with moebius e = -1, (lam ^ (d / e) - 1))⁻¹ := by
    rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_; rcases moebius_cases e with h | h | h <;> simp [h]
  rw [hsplit_K] at hprod_K
  have hneg_ne : (∏ e ∈ d.divisors with moebius e = -1, (lam ^ (d / e) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he h0 ↦ by
      have hn1 : n = 1 := (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1))).eq_one_of_dvd
        (hprim.dvd_of_pow_eq_one (d / e) (sub_eq_zero.mp h0)); omega
  have hcyc_eval := congr_arg (eval lam) (cyclotomic_mul_neg_eq_pos K (by omega : 1 ≤ d))
  simp only [eval_mul, eval_prod, eval_sub, eval_X_pow, eval_one] at hcyc_eval
  rw [(mul_inv_eq_one₀ hneg_ne).mp hprod_K] at hcyc_eval
  exact mul_left_cancel₀ hneg_ne (hcyc_eval.trans (mul_one _).symm)

/-- Counterexample showing that `2 ≤ n` is necessary in Proposition 3.4: for
`f(x) = x^2 - x + 1 ∈ ℚ[x]`, `α = 1`, `n = 1`, and `d = 2`, we have `f(1) = 1`,
`f'(1) = 1` (a primitive `1`-st root of unity), `Nat.Coprime 1 2`, and `x^1 - 1 ∣ M_2(x)`, yet
`Φ_{f,2}(1) = 2 ≠ 1`. -/
theorem counterexample_prop_dynatomic_cyclotomic_n_eq_one : let f : ℚ[X] := X ^ 2 - X + 1
    f.eval 1 = 1 ∧ IsPrimitiveRoot (f.derivative.eval 1) 1 ∧ Nat.Coprime 1 2 ∧
      ((X ^ 1 - 1 : ℚ[X]) ∣ necklacePoly 2) ∧
      eval 1 (dynatomicPoly f 2) = 2 ∧ eval 1 (dynatomicPoly f 2) ≠ 1 := by
  dsimp only; set f : ℚ[X] := X ^ 2 - X + 1
  have hf_fix : f.eval 1 = 1 := by dsimp only [f]; norm_num
  have hf_deriv : f.derivative.eval 1 = 1 := by
    rw [show f.derivative = 2 * X - 1 by dsimp only [f]; rw [derivative_add, derivative_sub,
      derivative_X_pow, derivative_X, derivative_one]; norm_num; rw [map_ofNat]]; norm_num
  have hf_deg : 2 ≤ f.natDegree := by
    rw [show f = X ^ 2 + (1 - X) by dsimp only [f]; ring, natDegree_add_eq_left_of_natDegree_lt
      (lt_of_le_of_lt (le_trans (natDegree_sub_le (1 : ℚ[X]) X) (max_le (by simp) natDegree_X_le))
        (by rw [natDegree_X_pow]; omega)), natDegree_X_pow]
  have hdvd_M2 : (X ^ 1 - 1 : ℚ[X]) ∣ necklacePoly 2 := by
    refine ⟨C (1 / 2 : ℚ) * X, ?_⟩
    rw [necklacePoly_eq_inv_mul 2 (by decide), show (2 : ℕ).divisors = {1, 2} by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num; ring
  have heval2 : eval 1 (dynatomicPoly f 2) = 2 := by
    rw [eval_dynatomicPoly_fixedPoint hf_deg hf_fix (by decide), hf_deriv, cyclotomic_two]; norm_num
  exact ⟨hf_fix, by rw [hf_deriv]; exact IsPrimitiveRoot.one, by decide,
    hdvd_M2, heval2, by norm_num [heval2]⟩

end FixedPointEval

/-! ### Section 1.1 & Section 3.2: Universal dynamical units -/

section DynamicalUnitsSection

private lemma map_genDynatomicPoly_integralClosure {R L : Type*}
    [CommRing R] [Field L] [Algebra R L] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) (m n : ℕ) :
    (genDynatomicPoly (f.map (algebraMap R (integralClosure R L))) m n).map
      (Subalgebra.val (integralClosure R L)).toRingHom =
    (genDynatomicPoly f m n).map (algebraMap R L) := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R L)
  have : Nontrivial (integralClosure R L) :=
    RingHom.domain_nontrivial (Subalgebra.val (integralClosure R L)).toRingHom
  rw [genDynatomicPoly_map (Subalgebra.val (integralClosure R L)).toRingHom
      ((hf_monic.natDegree_map (algebraMap R (integralClosure R L))).symm ▸ hf_deg)
      (monic_isUnit_lc (hf_monic.map (algebraMap R (integralClosure R L)))) m n,
    map_map, show (Subalgebra.val (integralClosure R L)).toRingHom.comp
      (algebraMap R (integralClosure R L)) = algebraMap R L from RingHom.ext fun _ ↦ rfl,
    ← genDynatomicPoly_map (algebraMap R L) hf_deg (monic_isUnit_lc hf_monic) m n]

private lemma X_sub_C_dvd_genDynatomicPoly_integralClosure {R L : Type*}
    [CommRing R] [Field L] [Algebra R L] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {m n : ℕ} {α : L} (hα_int : IsIntegral R α)
    (hα : α ∈ ((genDynatomicPoly f m n).map (algebraMap R L)).roots) :
    X - C (⟨α, (mem_integralClosure_iff (R := R) (A := L)).mpr hα_int⟩ : integralClosure R L) ∣
      genDynatomicPoly (f.map (algebraMap R (integralClosure R L))) m n :=
  dvd_iff_isRoot.mpr (Subtype.val_injective (by
    change (Subalgebra.val (integralClosure R L)).toRingHom ((genDynatomicPoly _ m n).eval _) = 0
    rw [← eval_map_apply, map_genDynatomicPoly_integralClosure hf_deg hf_monic m n]
    exact isRoot_of_mem_roots hα))

/-- Equation (1.1) / Equation (3.2): if `f ∈ R[X]` is monic of degree at least `2` and
`Φ_{f,m,n}(x) ∣ Φ_{f,c,d}(x) - 1`, then for any field `L` over `R` in which `Φ_{f,c,d}(x)` splits
and any root `α ∈ L` of `Φ_{f,m,n}(x)`, `∏_β (α - β) = 1`. -/
theorem universal_dynamical_unit_prod {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {m n c d : ℕ} (hd : 1 ≤ d)
    (hdvd : genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1)
    (hsplits : ((genDynatomicPoly f c d).map (algebraMap R L)).Splits)
    {α : L} (hα : α ∈ ((genDynatomicPoly f m n).map (algebraMap R L)).roots) :
    (((genDynatomicPoly f c d).map (algebraMap R L)).roots.map fun β ↦ α - β).prod = 1 := by
  let ι := algebraMap R L; let P : L[X] := (genDynatomicPoly f c d).map ι
  have hP_monic : P.Monic := Monic.map ι (monic_genDynatomicPoly hf_deg hf_monic c hd)
  have hP_eq : P = (P.roots.map fun β ↦ X - C β).prod := by
    have h := hsplits.eq_prod_roots; rwa [hP_monic.leadingCoeff, C_1, one_mul] at h
  have hP_eval : P.eval α = (P.roots.map fun β ↦ α - β).prod := by
    conv_lhs => rw [hP_eq]
    induction P.roots using Multiset.induction_on with
    | empty => simp | cons b s ih => simp [eval_mul, eval_sub, ih]
  exact hP_eval.symm.trans (eval_eq_one_of_dvd_sub_one
    (by simpa [P] using Polynomial.map_dvd (algebraMap R L) hdvd) (isRoot_of_mem_roots hα))

/-- Specialization of `universal_dynamical_unit_prod` to `R = 𝓞 K` and `L = AlgebraicClosure K`
for a field `K`. -/
theorem universal_dynamical_unit_prod_numberField {K : Type*} [Field K]
    {f : (NumberField.RingOfIntegers K)[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic)
    {m n c d : ℕ} (hd : 1 ≤ d) (hdvd : genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1)
    {α : AlgebraicClosure K} (hα : α ∈ ((genDynatomicPoly f m n).map
      (algebraMap (NumberField.RingOfIntegers K) (AlgebraicClosure K))).roots) :
    (((genDynatomicPoly f c d).map
      (algebraMap (NumberField.RingOfIntegers K) (AlgebraicClosure K))).roots.map
      fun β ↦ α - β).prod = 1 :=
  universal_dynamical_unit_prod hf_deg hf_monic hd hdvd (IsAlgClosed.splits _) hα

/-- Universal dynamical units (§1.1, §3.2): if `f ∈ R[X]` is monic of degree at least `2` and
`Φ_{f,m,n}(x) ∣ Φ_{f,c,d}(x) - 1` (`1 ≤ n`, `1 ≤ d`), then for every root `α ∈ L` of `Φ_{f,m,n}`
and every root `β ∈ L` of `Φ_{f,c,d}`, `α - β` is integral over `R` and is a unit in
`integralClosure R L`. -/
theorem isIntegral_and_isUnit_sub_of_genDynatomicPoly_dvd {R L : Type*}
    [CommRing R] [Field L] [Algebra R L] {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic)
    {m n c d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdvd : genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1) {α β : L}
    (hα : α ∈ ((genDynatomicPoly f m n).map (algebraMap R L)).roots)
    (hβ : β ∈ ((genDynatomicPoly f c d).map (algebraMap R L)).roots) :
    ∃ h : IsIntegral R (α - β), IsUnit (⟨α - β, h⟩ : integralClosure R L) := by
  have hα_int : IsIntegral R α := ⟨genDynatomicPoly f m n,
    monic_genDynatomicPoly hf_deg hf_monic m hn, by simpa [eval_map] using isRoot_of_mem_roots hα⟩
  have hβ_int : IsIntegral R β := ⟨genDynatomicPoly f c d,
    monic_genDynatomicPoly hf_deg hf_monic c hd, by simpa [eval_map] using isRoot_of_mem_roots hβ⟩
  refine ⟨hα_int.sub hβ_int, ?_⟩
  let fO : (integralClosure R L)[X] := f.map (algebraMap R (integralClosure R L))
  let αO : integralClosure R L := ⟨α, (mem_integralClosure_iff (R := R) (A := L)).mpr hα_int⟩
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_genDynatomicPoly_integralClosure hf_deg hf_monic hβ_int hβ
  have hαO_val : (genDynatomicPoly fO c d).eval αO = 1 := Subtype.val_injective (by
    change (Subalgebra.val (integralClosure R L)).toRingHom ((genDynatomicPoly fO c d).eval αO) = 1
    rw [← eval_map_apply, map_genDynatomicPoly_integralClosure hf_deg hf_monic c d]
    exact eval_eq_one_of_dvd_sub_one
      (by simpa using Polynomial.map_dvd (algebraMap R L) hdvd) (isRoot_of_mem_roots hα))
  have hmul := congr_arg (eval αO) hQ; rw [hαO_val, eval_mul, eval_sub, eval_X, eval_C] at hmul
  exact isUnit_iff_exists_inv.mpr ⟨Q.eval αO, hmul.symm⟩

/-- Specialization of `isIntegral_and_isUnit_sub_of_genDynatomicPoly_dvd` to `R = 𝓞 K` and
`L = AlgebraicClosure K`. -/
theorem isIntegral_and_isUnit_sub_numberField {K : Type*} [Field K]
    {f : (NumberField.RingOfIntegers K)[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic)
    {m n c d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdvd : genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1) {α β : AlgebraicClosure K}
    (hα : α ∈ ((genDynatomicPoly f m n).map
      (algebraMap (NumberField.RingOfIntegers K) (AlgebraicClosure K))).roots)
    (hβ : β ∈ ((genDynatomicPoly f c d).map
      (algebraMap (NumberField.RingOfIntegers K) (AlgebraicClosure K))).roots) :
    ∃ h : IsIntegral (NumberField.RingOfIntegers K) (α - β), IsUnit (⟨α - β, h⟩ :
        integralClosure (NumberField.RingOfIntegers K) (AlgebraicClosure K)) :=
  isIntegral_and_isUnit_sub_of_genDynatomicPoly_dvd hf_deg hf_monic hn hd hdvd hα hβ

/-- Example 3.7: for `(m, n, c, d) = (1, 2, 1, 3)` and any monic `f ∈ R[X]` of degree at least `2`,
`Φ_{f,1,2}(x) ∣ Φ_{f,1,3}(x) - 1`, and for any roots `α, β ∈ L` of `Φ_{f,1,2}` and `Φ_{f,1,3}`,
`α - β` is a unit in `integralClosure R L`. -/
theorem example_strictly_preperiodic_unit {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) :
    (genDynatomicPoly f 1 2 ∣ genDynatomicPoly f 1 3 - 1) ∧ ∀ {α β : L},
        α ∈ ((genDynatomicPoly f 1 2).map (algebraMap R L)).roots →
        β ∈ ((genDynatomicPoly f 1 3).map (algebraMap R L)).roots →
        ∃ h : IsIntegral R (α - β), IsUnit (⟨α - β, h⟩ : integralClosure R L) := by
  have hcore3 : core 3 = 3 := dvd_antisymm (core_dvd 3)
    ((UniqueFactorizationMonoid.dvd_radical_iff Nat.prime_three.squarefree.isRadical
      (by decide)).mpr (dvd_refl 3))
  have hdvd_M3 : (X ^ 2 - 1 : ℚ[X]) ∣ necklacePoly 3 := by
    refine ⟨C (1 / 3 : ℚ) * X, ?_⟩
    rw [necklacePoly_eq_inv_mul 3 (by decide), show (3 : ℕ).divisors = {1, 3} by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]; norm_num; ring
  have hdvd : genDynatomicPoly f 1 2 ∣ genDynatomicPoly f 1 3 - 1 :=
    genDynatomicPoly_dvd_genDynatomicPoly_sub_one hf_deg (monic_isUnit_lc hf_monic)
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (Or.inr (by decide))
      (by change 1 - (1 - 1) ≤ 3 / core 3; rw [hcore3]) hdvd_M3
  exact ⟨hdvd, fun hα hβ ↦ isIntegral_and_isUnit_sub_of_genDynatomicPoly_dvd
    hf_deg hf_monic (by decide) (by decide) hdvd hα hβ⟩

/-- Corollary 3.8 (``): if `1 < d`, `1 ≤ n`, `¬ (n ∣ d)`, and `d` has a prime
factor `p ≡ 1 [MOD n]`, then `Φ_{f,n}(x) ∣ Φ_{f,d}(x) - 1`. -/
theorem dynatomicPoly_dvd_sub_one_of_prime_modEq_one {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff)
    {d n : ℕ} (hd : 1 < d) (hn : 1 ≤ n) (hndvd : ¬ (n ∣ d))
    (hprime : ∃ p ∈ d.primeFactors, p ≡ 1 [MOD n]) :
    dynatomicPoly f n ∣ dynatomicPoly f d - 1 := by
  obtain ⟨p, hp_mem, hp_mod⟩ := hprime; have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  set k := d.factorization p
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  have hneck_pk : necklaceOp (p ^ k) =
      MonoidAlgebra.single (p ^ k) 1 - MonoidAlgebra.single (p ^ (k - 1)) 1 := by
    let g : ℕ → NecklaceRing ℤ := fun t ↦ MonoidAlgebra.single (p ^ k / p ^ t) (moebius (p ^ t))
    have hdiv1 : p ^ k / p ^ 1 = p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, pow_one]
      exact Nat.mul_div_cancel _ hp.pos
    have hpk_sum : necklaceOp (p ^ k) = ∑ t ∈ Finset.range (k + 1), g t := by
      rw [necklaceOp_def, Nat.divisors_prime_pow hp, Finset.sum_map]; rfl
    rw [hpk_sum, Finset.sum_range_eq_add_Ico g (by omega : 0 < k + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), ← add_assoc,
      Finset.sum_eq_zero fun t ht ↦ by
        have ht2 := (Finset.mem_Ico.mp ht).1; dsimp only [g]
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
          ite_eq_right_iff.mpr (by omega), MonoidAlgebra.single_zero],
      add_zero]
    dsimp only [g]; rw [pow_zero, Nat.div_one, ArithmeticFunction.moebius_apply_one, hdiv1,
      pow_one, ArithmeticFunction.moebius_apply_prime hp, MonoidAlgebra.single_neg, sub_eq_add_neg]
  have hquot_pk : toQuotNecklaceRing ℤ 0 n (necklaceOp (p ^ k)) = 0 := by
    rw [hneck_pk, map_sub]; change MonoidAlgebra.mapDomain (toQuotNecklaceMonoid 0 n)
      (MonoidAlgebra.single (p ^ k) 1) - MonoidAlgebra.mapDomain (toQuotNecklaceMonoid 0 n)
      (MonoidAlgebra.single (p ^ (k - 1)) 1) = 0
    simp only [MonoidAlgebra.mapDomain_single]; rw [sub_eq_zero]; congr 1
    apply (cyclicTailMulCon 0 n).eq.mpr; refine Or.inr ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    simpa [mul_one] using hp_mod.mul_left (p ^ (k - 1))
  rw [← genDynatomicPoly_zero f n, ← genDynatomicPoly_zero f d]
  exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one hf_deg hf_lc (by omega) hn
    (Or.inr hndvd) (by simp)
    ((toQuotNecklaceRing_zero_eq_zero_iff_dvd_necklacePoly hn (by omega)).mp (by
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd d p),
        necklaceOp_mul_of_coprime (Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp (by omega))),
        map_mul, hquot_pk, zero_mul]))

section ResultantSection

private lemma X_sub_one_dvd_necklacePoly {d : ℕ} (hd : 2 ≤ d) :
    (X ^ 1 - 1 : ℚ[X]) ∣ necklacePoly d := by
  rw [pow_one, ← C_1, dvd_iff_isRoot, IsRoot.def, necklacePoly_eq_inv_mul d (by omega),
    eval_mul, eval_C, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [show (∑ e ∈ d.divisors, (moebius e : ℚ)) = 0 by
    exact_mod_cast sum_moebius_divisors_eq_zero hd, mul_zero]

private lemma resultant_monic_splits_eq_prod_eval {E : Type*} [Field E] {P Q : E[X]}
    (hP_monic : P.Monic) (hP_splits : P.Splits) :
    resultant P Q P.natDegree Q.natDegree = (P.roots.map fun α ↦ Q.eval α).prod := by
  have hP_eq : P = (P.roots.map fun α ↦ X - C α).prod := by
    have h := hP_splits.eq_prod_roots; rwa [hP_monic.leadingCoeff, C_1, one_mul] at h
  generalize P.roots = s at hP_eq ⊢; induction s using Multiset.induction_on generalizing P with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero] at hP_eq ⊢; subst hP_eq
    rw [natDegree_one, resultant_one_left]; simp
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hP_eq ⊢
    let P' : E[X] := (s.map fun β ↦ X - C β).prod
    have hP'_monic : P'.Monic := monic_multiset_prod_of_monic _ _ fun β _ ↦ monic_X_sub_C β
    have hhm := resultant_mul_left (X - C α) P' Q Q.natDegree le_rfl
    have hdeg : P.natDegree = (X - C α).natDegree + P'.natDegree := by
      rw [hP_eq, Monic.natDegree_mul (monic_X_sub_C α) hP'_monic]
    rw [← hdeg, ← hP_eq, natDegree_X_sub_C, resultant_X_sub_C_left Q Q.natDegree α le_rfl,
      ih hP'_monic (hP_splits.of_dvd hP_monic.ne_zero ⟨X - C α, by rw [mul_comm, hP_eq]⟩) rfl]
      at hhm
    exact hhm

private lemma map_resultant_genDynatomic_one_one {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) {f : R[X]} (hf_deg : 2 ≤ f.natDegree)
    (hf_monic : f.Monic) {d : ℕ} (hd : 1 ≤ d) :
    φ (resultant (genDynatomicPoly f 1 1) (dynatomicPoly f d)
      (genDynatomicPoly f 1 1).natDegree (dynatomicPoly f d).natDegree) =
    resultant (genDynatomicPoly (f.map φ) 1 1) (dynatomicPoly (f.map φ) d)
      (genDynatomicPoly (f.map φ) 1 1).natDegree (dynatomicPoly (f.map φ) d).natDegree := by
  rw [← resultant_map_map _ _ _ _ φ,
    ← (monic_genDynatomicPoly hf_deg hf_monic 1 le_rfl).natDegree_map φ,
    ← (monic_dynatomicPoly hf_deg hf_monic hd).natDegree_map φ,
    genDynatomicPoly_map φ hf_deg (monic_isUnit_lc hf_monic) 1 1,
    dynatomicPoly_map φ hf_deg (monic_isUnit_lc hf_monic) d]

private lemma resultant_genDynatomicPoly_one_one_field {F : Type*} [Field F]
    {f : F[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {d : ℕ} (hd : 2 ≤ d) :
    resultant (genDynatomicPoly f 1 1) (dynatomicPoly f d)
      (genDynatomicPoly f 1 1).natDegree (dynatomicPoly f d).natDegree = 1 := by
  classical
  let E := AlgebraicClosure F; let ι := algebraMap F E; apply ι.injective
  rw [map_one, map_resultant_genDynatomic_one_one ι hf_deg hf_monic (by omega : 1 ≤ d)]
  have hfE_deg := hf_monic.natDegree_map ι; have hfE_monic := hf_monic.map ι
  rw [resultant_monic_splits_eq_prod_eval
    (monic_genDynatomicPoly (by rw [hfE_deg]; exact hf_deg) hfE_monic 1 le_rfl)
    (IsAlgClosed.splits _)]
  have hdvd : genDynatomicPoly (f.map ι) 1 1 ∣ dynatomicPoly (f.map ι) d - 1 := by
    rw [← genDynatomicPoly_zero (f.map ι) d]
    exact genDynatomicPoly_dvd_genDynatomicPoly_sub_one (by rw [hfE_deg]; exact hf_deg)
      (monic_isUnit_lc hfE_monic) (by omega) le_rfl (Or.inl (by omega))
      (by have := cocore_pos (by omega : 1 ≤ d); omega) (X_sub_one_dvd_necklacePoly hd)
  have hroots_one : ∀ α ∈ (genDynatomicPoly (f.map ι) 1 1).roots,
      (dynatomicPoly (f.map ι) d).eval α = 1 :=
    fun α hα ↦ eval_eq_one_of_dvd_sub_one hdvd (isRoot_of_mem_roots hα)
  have hmap_one : ((genDynatomicPoly (f.map ι) 1 1).roots.map
      fun α ↦ (dynatomicPoly (f.map ι) d).eval α) =
      Multiset.replicate (genDynatomicPoly (f.map ι) 1 1).roots.card 1 := by
    refine Multiset.ext.mpr fun x ↦ ?_; by_cases hx : x = 1
    · subst hx; rw [Multiset.count_replicate_self, Multiset.count_map,
        Multiset.filter_eq_self.mpr fun α hα ↦ (hroots_one α hα).symm]
    · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx), Multiset.count_map,
        Multiset.card_eq_zero, Multiset.filter_eq_nil]
      exact fun α hα hxeq ↦ hx (hxeq.trans (hroots_one α hα))
  rw [hmap_one, Multiset.prod_replicate, one_pow]

/-- Proposition 3.9 (``, resultant identity): for any
commutative ring `R`, any monic polynomial `f ∈ R[X]` of degree at least `2`, and any `d ≥ 2`,
`Res(Φ_{f,1,1}, Φ_{f,d}) = 1`. -/
theorem resultant_genDynatomicPoly_one_one_dynatomicPoly {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {d : ℕ} (hd : 2 ≤ d) :
    resultant (genDynatomicPoly f 1 1) (dynatomicPoly f d)
      (genDynatomicPoly f 1 1).natDegree (dynatomicPoly f d).natDegree = 1 := by
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0,
    leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega⟩⟩
  let k := f.natDegree; let U := MvPolynomial (Fin k) ℤ; let K := FractionRing U
  let funiv : U[X] := X ^ k + ∑ i : Fin k, C (MvPolynomial.X i) * X ^ i.val
  have hq_lt : (∑ i : Fin k, C (MvPolynomial.X i) * X ^ i.val : U[X]).degree < k :=
    lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ ↦
      lt_of_le_of_lt (degree_C_mul_X_pow_le i.val (MvPolynomial.X i))
        (WithBot.coe_lt_coe.mpr i.isLt))
  have hfuniv_monic : funiv.Monic := monic_X_pow_add hq_lt
  have hfuniv_deg_ge : 2 ≤ funiv.natDegree := by
    rw [natDegree_X_pow_add_of_degree_lt hq_lt]; exact hf_deg
  let ι := algebraMap U K
  have hU_res : resultant (genDynatomicPoly funiv 1 1) (dynatomicPoly funiv d)
      (genDynatomicPoly funiv 1 1).natDegree (dynatomicPoly funiv d).natDegree = 1 := by
    apply FaithfulSMul.algebraMap_injective U K; change ι _ = _
    rw [map_one, map_resultant_genDynatomic_one_one ι hfuniv_deg_ge hfuniv_monic (by omega : 1 ≤ d)]
    exact resultant_genDynatomicPoly_one_one_field
      (by rw [hfuniv_monic.natDegree_map ι]; exact hfuniv_deg_ge) (hfuniv_monic.map ι) hd
  let ev : U →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Fin k ↦ f.coeff i.val
  have hfuniv_ev : funiv.map ev = f := by
    dsimp only [funiv]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]; ext j
    simp only [coeff_add, coeff_X_pow, finsetSum_coeff, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, coeff_C_mul_X_pow]
    by_cases hj : j < k
    · rw [ite_eq_right_iff.mpr (by omega), zero_add, Finset.sum_eq_single ⟨j, hj⟩
        (fun i _ hne ↦ ite_eq_right (Ne.symm (fun h ↦ hne (Fin.ext h))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      rw [ite_eq_left rfl]; dsimp only [ev]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (by omega), add_zero]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact hf_monic.coeff_natDegree.symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hres := congr_arg ev hU_res
  rwa [map_one, map_resultant_genDynatomic_one_one ev hfuniv_deg_ge hfuniv_monic (by omega : 1 ≤ d),
    hfuniv_ev] at hres

/-- Proposition 3.9 (``): for any commutative ring `R`, any
monic `f ∈ R[X]` of degree at least `2`, any field `L` over `R` in which `Φ_{f,d}(x)` splits
(`d ≥ 2`), `∏_{Φ_{f,d}(β) = 0} Φ_{f,1,1}(β) = 1` and each `Φ_{f,1,1}(β)` is a unit in
`integralClosure R L`. -/
theorem prod_genDynatomicPoly_one_one_roots_eq_one {R L : Type*}
    [CommRing R] [Field L] [Algebra R L]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {d : ℕ} (hd : 2 ≤ d)
    (hsplits : ((dynatomicPoly f d).map (algebraMap R L)).Splits) :
    (((dynatomicPoly f d).map (algebraMap R L)).roots.map
      fun β ↦ eval β ((genDynatomicPoly f 1 1).map (algebraMap R L))).prod = 1 ∧
    ∀ {β : L}, β ∈ ((dynatomicPoly f d).map (algebraMap R L)).roots →
      ∃ h : IsIntegral R (eval β ((genDynatomicPoly f 1 1).map (algebraMap R L))),
        IsUnit (⟨eval β ((genDynatomicPoly f 1 1).map (algebraMap R L)), h⟩ :
          integralClosure R L) := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R L)
  let ι := algebraMap R L; let fL : L[X] := f.map ι
  have hfL_monic := hf_monic.map ι
  have hfL_deg : fL.natDegree = f.natDegree := hf_monic.natDegree_map ι
  have hfL_deg_ge : 2 ≤ fL.natDegree := hfL_deg.symm ▸ hf_deg
  let P : L[X] := (genDynatomicPoly f 1 1).map ι; let Q : L[X] := (dynatomicPoly f d).map ι
  have h11_mon := monic_genDynatomicPoly hf_deg hf_monic 1 le_rfl
  have hd_mon := monic_dynatomicPoly hf_deg hf_monic (by omega : 1 ≤ d)
  have hP_monic := h11_mon.map ι; have hQ_monic := hd_mon.map ι
  have hresL : resultant P Q P.natDegree Q.natDegree = 1 := by
    have h1 := congr_arg ι (resultant_genDynatomicPoly_one_one_dynatomicPoly hf_deg hf_monic hd)
    rwa [map_one, ← resultant_map_map (genDynatomicPoly f 1 1) (dynatomicPoly f d) _ _ ι,
      ← h11_mon.natDegree_map ι, ← hd_mon.natDegree_map ι] at h1
  rw [resultant_comm, resultant_monic_splits_eq_prod_eval hQ_monic hsplits] at hresL
  have hP_deg : P.natDegree = f.natDegree * (f.natDegree - 1) := by
    have hmul := mul_genDynatomicPoly_succ hfL_deg_ge (monic_isUnit_lc hfL_monic) 0 le_rfl
    rw [polyIterate_zero, comp_X, polyIterate_one,
      dynatomicPoly_one hfL_deg_ge (monic_isUnit_lc hfL_monic),
      ← genDynatomicPoly_map ι hf_deg (monic_isUnit_lc hf_monic) 1 1] at hmul
    have hfx_deg : (fL - X).natDegree = fL.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    have hfx_monic : (fL - X).Monic := Monic.sub_of_left hfL_monic (by
      rw [degree_X, Polynomial.degree_eq_natDegree hfL_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr (by omega : 1 < fL.natDegree))
    have hdeg_lhs := congr_arg natDegree hmul
    rw [Monic.natDegree_mul' hfx_monic hP_monic.ne_zero, natDegree_comp, hfx_deg, hfL_deg]
      at hdeg_lhs
    change f.natDegree + P.natDegree = f.natDegree * f.natDegree at hdeg_lhs
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  have hP_even : Even P.natDegree := hP_deg ▸ Nat.even_mul_pred_self f.natDegree
  rw [(hP_even.mul_right Q.natDegree).neg_one_pow, one_mul] at hresL
  refine ⟨hresL, fun {β} hβ ↦ ?_⟩
  have hβ_int : IsIntegral R β :=
    ⟨dynatomicPoly f d, hd_mon, by simpa [eval_map] using isRoot_of_mem_roots hβ⟩
  have hev_int : IsIntegral R (eval β ((genDynatomicPoly f 1 1).map ι)) := by
    rw [eval_map, eval₂_eq_sum_range]
    exact IsIntegral.sum _ fun i _ ↦ isIntegral_algebraMap.mul (hβ_int.pow i)
  refine ⟨hev_int, ?_⟩
  let fO : (integralClosure R L)[X] := f.map (algebraMap R (integralClosure R L))
  have hfO_monic := hf_monic.map (algebraMap R (integralClosure R L))
  have hfO_deg := hf_monic.natDegree_map (algebraMap R (integralClosure R L))
  let βO : integralClosure R L := ⟨β, (mem_integralClosure_iff (R := R) (A := L)).mpr hβ_int⟩
  obtain ⟨R_O, hR_O0⟩ := X_sub_C_dvd_genDynatomicPoly_integralClosure hf_deg hf_monic hβ_int
    (by rwa [genDynatomicPoly_zero] : β ∈ ((genDynatomicPoly f 0 d).map ι).roots)
  rw [genDynatomicPoly_zero] at hR_O0
  have hresO := resultant_genDynatomicPoly_one_one_dynatomicPoly
    (by rw [hfO_deg]; exact hf_deg) hfO_monic hd
  have hR0_mon : R_O.Monic := (monic_X_sub_C βO).of_mul_monic_left
    (hR_O0 ▸ monic_dynatomicPoly (by rw [hfO_deg]; exact hf_deg) hfO_monic (by omega : 1 ≤ d))
  have hdegO : (dynatomicPoly fO d).natDegree = (X - C βO).natDegree + R_O.natDegree := by
    rw [hR_O0, Monic.natDegree_mul' (monic_X_sub_C βO) hR0_mon.ne_zero]
  have hmul_resO := resultant_mul_left (X - C βO) R_O (genDynatomicPoly fO 1 1)
    (genDynatomicPoly fO 1 1).natDegree le_rfl
  rw [← hdegO, ← hR_O0, natDegree_X_sub_C,
    resultant_X_sub_C_left (genDynatomicPoly fO 1 1) (genDynatomicPoly fO 1 1).natDegree βO le_rfl]
    at hmul_resO
  have h11O_mon := monic_genDynatomicPoly (by rw [hfO_deg]; exact hf_deg) hfO_monic 1 le_rfl
  have h11O_deg : (genDynatomicPoly fO 1 1).natDegree = f.natDegree * (f.natDegree - 1) := by
    rw [← h11O_mon.natDegree_map (Subalgebra.val (integralClosure R L)).toRingHom,
      map_genDynatomicPoly_integralClosure hf_deg hf_monic 1 1]; exact hP_deg
  have hev_βO : (genDynatomicPoly fO 1 1).eval βO =
      ⟨eval β ((genDynatomicPoly f 1 1).map ι),
        (mem_integralClosure_iff (R := R) (A := L)).mpr hev_int⟩ := Subtype.val_injective (by
    change (Subalgebra.val (integralClosure R L)).toRingHom ((genDynatomicPoly fO 1 1).eval βO) = _
    rw [← eval_map_apply, map_genDynatomicPoly_integralClosure hf_deg hf_monic 1 1]; rfl)
  have h11O_even : Even (genDynatomicPoly fO 1 1).natDegree :=
    h11O_deg ▸ Nat.even_mul_pred_self f.natDegree
  rw [resultant_comm, hmul_resO, (h11O_even.mul_right (dynatomicPoly fO d).natDegree).neg_one_pow,
    one_mul, hev_βO] at hresO
  exact isUnit_iff_exists_inv.mpr ⟨_, hresO⟩

private lemma genDynatomicPoly_one_one_eq_of_mul {R : Type*} [CommRing R] {f P : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) (hmul_eq : (f - X) * P = (f - X).comp f) :
    genDynatomicPoly f 1 1 = P := by
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0,
    leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega⟩⟩
  have hmul := mul_genDynatomicPoly_succ hf_deg (monic_isUnit_lc hf_monic) 0 le_rfl
  rw [polyIterate_zero, comp_X, polyIterate_one,
    dynatomicPoly_one hf_deg (monic_isUnit_lc hf_monic)] at hmul
  have hfx_deg : (f - X).natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
  have hfx_monic : (f - X).Monic := by
    rw [Monic, leadingCoeff, hfx_deg, coeff_sub, coeff_X_of_ne_one (by omega), sub_zero]
    exact hf_monic.leadingCoeff
  exact mul_left_cancel_of_monic hfx_monic (hmul.trans hmul_eq.symm)

/-- Corollary 3.10 (quadratic case): for `f(x) = x^2 + b₁ x + b₀ ∈ R[x]` and `d ≥ 2`,
`∏_{Φ_{f,d}(α) = 0} (f(α) + α + b₁) = 1` and each `f(α) + α + b₁` is a unit in
`integralClosure R L`. -/
theorem quadratic_dynamical_unit_prod {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (b₁ b₀ : R) {d : ℕ} (hd : 2 ≤ d)
    (hsplits : ((dynatomicPoly (X ^ 2 + C b₁ * X + C b₀) d).map (algebraMap R L)).Splits) :
    let f : R[X] := X ^ 2 + C b₁ * X + C b₀; let fL : L[X] := f.map (algebraMap R L)
    (((dynatomicPoly f d).map (algebraMap R L)).roots.map
      fun α ↦ fL.eval α + α + algebraMap R L b₁).prod = 1 ∧
    ∀ {α : L}, α ∈ ((dynatomicPoly f d).map (algebraMap R L)).roots →
      ∃ h : IsIntegral R (fL.eval α + α + algebraMap R L b₁),
        IsUnit (⟨fL.eval α + α + algebraMap R L b₁, h⟩ : integralClosure R L) := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R L)
  dsimp only; set f : R[X] := X ^ 2 + C b₁ * X + C b₀; set fL : L[X] := f.map (algebraMap R L)
  have hq_lt : (C b₁ * X + C b₀ : R[X]).degree < (2 : ℕ) := lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_C_mul_X_le b₁) (WithBot.coe_lt_coe.mpr (by omega : 1 < 2)))
        (lt_of_le_of_lt (degree_C_le (a := b₀)) (WithBot.coe_lt_coe.mpr (by omega : 0 < 2))))
  have hf_monic : f.Monic := by dsimp only [f]; rw [add_assoc]; exact monic_X_pow_add hq_lt
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]; rw [add_assoc]; exact natDegree_X_pow_add_of_degree_lt hq_lt
  have h11 : genDynatomicPoly f 1 1 = X ^ 2 + C (b₁ + 1) * X + C (b₀ + b₁) :=
    genDynatomicPoly_one_one_eq_of_mul (by rw [hf_deg]) hf_monic (by
      dsimp only [f]; simp only [sub_comp, add_comp, mul_comp, X_pow_comp, C_comp, X_comp,
        map_add, map_one]; ring)
  obtain ⟨hprod, hunit⟩ :=
    prod_genDynatomicPoly_one_one_roots_eq_one (by rw [hf_deg]) hf_monic hd hsplits
  have heval_eq : ∀ α : L, eval α ((genDynatomicPoly f 1 1).map (algebraMap R L)) =
      fL.eval α + α + algebraMap R L b₁ := fun α ↦ by
    rw [h11]; dsimp only [f, fL]; simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring
  exact ⟨by simpa only [heval_eq] using hprod, fun hα ↦ by simpa only [heval_eq] using hunit hα⟩

/-- Corollary 3.10 (`f(x) = x^3 + 1 ∈ ℤ[x]`): for `d ≥ 2`,
`∏_{Φ_{f,d}(α) = 0} (1 + α + α^2 + 2 α^3 + α^4 + α^6) = 1` and each factor is a unit in
`integralClosure ℤ L`. -/
theorem cubic_x_cube_add_one_dynamical_unit_prod {L : Type*} [Field L] {d : ℕ} (hd : 2 ≤ d)
    (hsplits : ((dynatomicPoly (X ^ 3 + 1 : ℤ[X]) d).map (algebraMap ℤ L)).Splits) :
    (((dynatomicPoly (X ^ 3 + 1 : ℤ[X]) d).map (algebraMap ℤ L)).roots.map
      fun α ↦ 1 + α + α ^ 2 + 2 * α ^ 3 + α ^ 4 + α ^ 6).prod = 1 ∧
    ∀ {α : L}, α ∈ ((dynatomicPoly (X ^ 3 + 1 : ℤ[X]) d).map (algebraMap ℤ L)).roots →
      ∃ h : IsIntegral ℤ (1 + α + α ^ 2 + 2 * α ^ 3 + α ^ 4 + α ^ 6),
        IsUnit (⟨1 + α + α ^ 2 + 2 * α ^ 3 + α ^ 4 + α ^ 6, h⟩ : integralClosure ℤ L) := by
  set f : ℤ[X] := X ^ 3 + 1; have h1_lt : (1 : ℤ[X]).degree < (3 : ℕ) := by
    rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by omega : 0 < 3)
  have hf_monic : f.Monic := monic_X_pow_add h1_lt
  have hf_deg : f.natDegree = 3 := natDegree_X_pow_add_of_degree_lt h1_lt
  have h11 : genDynatomicPoly f 1 1 = 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6 :=
    genDynatomicPoly_one_one_eq_of_mul (by rw [hf_deg]; decide) hf_monic
      (by dsimp only [f]; simp only [sub_comp, add_comp, X_pow_comp, one_comp, X_comp]; ring)
  obtain ⟨hprod, hunit⟩ :=
    prod_genDynatomicPoly_one_one_roots_eq_one (by rw [hf_deg]; decide) hf_monic hd hsplits
  dsimp only [f] at hprod hunit
  have heval_eq : ∀ α : L, eval α ((genDynatomicPoly (X ^ 3 + 1 : ℤ[X]) 1 1).map
      (algebraMap ℤ L)) = 1 + α + α ^ 2 + 2 * α ^ 3 + α ^ 4 + α ^ 6 := fun α ↦ by
    change eval α ((genDynatomicPoly f 1 1).map (algebraMap ℤ L)) = _; rw [h11]; simp
  exact ⟨by simpa only [heval_eq] using hprod, fun hα ↦ by simpa only [heval_eq] using hunit hα⟩

end ResultantSection
end DynamicalUnitsSection


end Papers.arxiv_2108_09333
