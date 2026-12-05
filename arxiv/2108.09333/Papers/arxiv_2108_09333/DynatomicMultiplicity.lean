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

public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Positive and Negative Dynatomic Products and Root-Multiplicity Bounds

This module defines the positive and negative Möbius products $\Phi_{f,n}^+(x)$ and
$\Phi_{f,n}^-(x)$, establishes leading-coefficient unitness and base-change compatibility, and
proves non-negativity of the Möbius root-multiplicity sum at every point over any field $K$.

## Main declarations
- `Papers.arxiv_2108_09333.dynatomicPosProd`,
  `Papers.arxiv_2108_09333.dynatomicNegProd`: the positive and negative Möbius products
  $\Phi_{f,n}^+(x)$ and $\Phi_{f,n}^-(x)$.
- `Papers.arxiv_2108_09333.isUnit_leadingCoeff_polyIterate_sub_X`,
  `Papers.arxiv_2108_09333.isUnit_leadingCoeff_dynatomicPosProd`,
  `Papers.arxiv_2108_09333.isUnit_leadingCoeff_dynatomicNegProd`: leading-coefficient and degree
  lemmas for iterate differences and Möbius products.
- `Papers.arxiv_2108_09333.moebius_sum_rootMultiplicity_nonneg`: non-negativity of the Möbius
  root-multiplicity sum $\sum_{e \mid n} \mu(e) \mathrm{ord}_\alpha(f^{n/e}(x) - x) \ge 0$
  over any field $K$.

## Source correspondence
- Section 2.4 (`\eqref{eqn dynamic factor}`): `dynatomicPosProd`, `dynatomicNegProd`,
  `moebius_sum_rootMultiplicity_nonneg`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

private lemma polyIterate_map_aux {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : R[X]) (n : ℕ) :
    (f.map φ).polyIterate n = (f.polyIterate n).map φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.polyIterate_succ, Polynomial.polyIterate_succ, ih, Polynomial.map_comp]

private lemma sub_dvd_comp_sub_comp_aux {R : Type*} [CommRing R] (P A B : R[X]) :
    A - B ∣ P.comp A - P.comp B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow A B n) _

private lemma polyIterate_sub_dvd_aux {R : Type*} [CommRing R] (f : R[X]) {a b : ℕ}
    (hab : a ∣ b) :
    f.polyIterate a - Polynomial.X ∣ f.polyIterate b - Polynomial.X := by
  obtain ⟨t, rfl⟩ := hab
  have hstep : ∀ (P : R[X]) (r : ℕ), P - Polynomial.X ∣ P.polyIterate r - Polynomial.X := by
    intro P r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Polynomial.polyIterate_succ]
      have hsplit : P.comp (P.polyIterate r) - Polynomial.X =
          (P.comp (P.polyIterate r) - P.comp Polynomial.X) + (P - Polynomial.X) := by
        rw [Polynomial.comp_X]
        ring
      rw [hsplit]
      exact dvd_add (dvd_trans ih (sub_dvd_comp_sub_comp_aux P _ _)) (dvd_refl _)
  rw [Polynomial.polyIterate_mul]
  exact hstep (f.polyIterate a) t

/-! ### Positive and negative Möbius products `Φ_{f,n}^+` and `Φ_{f,n}^-` -/

/-- The positive-Möbius product `Φ_{f,n}^+(x) = ∏_{e ∣ n, μ(e) = 1} (f^{n/e}(x) - x)`. -/
@[expose]
noncomputable def dynatomicPosProd {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) : R[X] :=
  ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1, (f.polyIterate (n / e) - Polynomial.X)

/-- The negative-Möbius product `Φ_{f,n}^-(x) = ∏_{e ∣ n, μ(e) = -1} (f^{n/e}(x) - x)`. -/
@[expose]
noncomputable def dynatomicNegProd {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) : R[X] :=
  ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1, (f.polyIterate (n / e) - Polynomial.X)

lemma dynatomicPosProd_eq_prod {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    dynatomicPosProd f n =
      ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
        (f.polyIterate (n / e) - Polynomial.X) :=
  rfl

lemma dynatomicNegProd_eq_prod {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    dynatomicNegProd f n =
      ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
        (f.polyIterate (n / e) - Polynomial.X) :=
  rfl

lemma dynatomicPosProd_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R[X]) (n : ℕ) :
    (dynatomicPosProd f n).map φ = dynatomicPosProd (f.map φ) n := by
  simp only [dynatomicPosProd, Polynomial.map_prod, Polynomial.map_sub, polyIterate_map_aux,
    Polynomial.map_X]

lemma dynatomicNegProd_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R[X]) (n : ℕ) :
    (dynatomicNegProd f n).map φ = dynatomicNegProd (f.map φ) n := by
  simp only [dynatomicNegProd, Polynomial.map_prod, Polynomial.map_sub, polyIterate_map_aux,
    Polynomial.map_X]

lemma isUnit_leadingCoeff_polyIterate_sub_X {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {d : ℕ} (hd : 1 ≤ d) :
    IsUnit (f.polyIterate d - Polynomial.X).leadingCoeff ∧
      (f.polyIterate d - Polynomial.X).natDegree = f.natDegree ^ d := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hf0⟩⟩
  have h_it : ∀ k : ℕ,
      IsUnit (f.polyIterate k).leadingCoeff ∧ (f.polyIterate k).natDegree = f.natDegree ^ k := by
    intro k
    induction k with
    | zero =>
      simp [isUnit_one]
    | succ k ih =>
      rw [Polynomial.polyIterate_succ]
      have hdeg_pos : 0 < (f.polyIterate k).natDegree := by
        rw [ih.2]
        exact Nat.pow_pos (by omega)
      have hmul_unit :
          IsUnit (f.leadingCoeff * (f.polyIterate k).leadingCoeff ^ f.natDegree) :=
        hf_lc.mul (ih.1.pow f.natDegree)
      have hdeg_comp : (f.comp (f.polyIterate k)).natDegree =
          f.natDegree * (f.polyIterate k).natDegree :=
        Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul_unit.ne_zero
      refine ⟨?_, by rw [hdeg_comp, ih.2, pow_succ']⟩
      rw [Polynomial.leadingCoeff, hdeg_comp,
        Polynomial.coeff_comp_degree_mul_degree
          (R := R) (p := f) (q := f.polyIterate k) hdeg_pos.ne']
      exact hmul_unit
  obtain ⟨hlc_it, hdeg_it⟩ := h_it d
  have hlt : (Polynomial.X (R := R)).natDegree < (f.polyIterate d).natDegree := by
    rw [Polynomial.natDegree_X, hdeg_it]
    have : 2 ≤ f.natDegree ^ d := le_trans hf_deg (Nat.le_self_pow (by omega) f.natDegree)
    omega
  have hdeg_sub : (f.polyIterate d - Polynomial.X).natDegree = (f.polyIterate d).natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  have hlc_sub :
      (f.polyIterate d - Polynomial.X).leadingCoeff = (f.polyIterate d).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg_sub, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero, ← Polynomial.leadingCoeff]
  exact ⟨hlc_sub.symm ▸ hlc_it, hdeg_sub.trans hdeg_it⟩

lemma isUnit_leadingCoeff_dynatomicPosProd {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (dynatomicPosProd f n).leadingCoeff := by
  classical
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hf0⟩⟩
  dsimp only [dynatomicPosProd]
  have hprod_unit : IsUnit (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
      (f.polyIterate (n / e) - Polynomial.X).leadingCoeff) := by
    refine Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one ?_
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1) he_pos
    exact (isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos).1
  have hlc_prod : (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
      (f.polyIterate (n / e) - Polynomial.X)).leadingCoeff =
      ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
        (f.polyIterate (n / e) - Polynomial.X).leadingCoeff :=
    Polynomial.leadingCoeff_prod' _ _ hprod_unit.ne_zero
  rwa [hlc_prod]

lemma isUnit_leadingCoeff_dynatomicNegProd {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (dynatomicNegProd f n).leadingCoeff := by
  classical
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hf0⟩⟩
  dsimp only [dynatomicNegProd]
  have hprod_unit : IsUnit (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
      (f.polyIterate (n / e) - Polynomial.X).leadingCoeff) := by
    refine Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one ?_
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1) he_pos
    exact (isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos).1
  have hlc_prod : (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
      (f.polyIterate (n / e) - Polynomial.X)).leadingCoeff =
      ∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
        (f.polyIterate (n / e) - Polynomial.X).leadingCoeff :=
    Polynomial.leadingCoeff_prod' _ _ hprod_unit.ne_zero
  rwa [hlc_prod]

/-! ### Root-multiplicity analysis over fields -/

section RootMultiplicity

private lemma sum_moebius_divisors_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℤ) = 0 := by
  have hmul := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ite_eq_right_iff.mpr (by omega)] at hmul
  have hzeta : ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℤ) * (ArithmeticFunction.zeta x.2 : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      simp [ArithmeticFunction.zeta_apply, right_ne_zero_of_mul (hx'.1.trans_ne hx'.2)]
  have hmul' : ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℤ) * (ArithmeticFunction.zeta x.2 : ℤ) = 0 := hmul
  rw [hzeta,
    Nat.sum_divisorsAntidiagonal (fun d _ ↦ (ArithmeticFunction.moebius d : ℤ))] at hmul'
  exact hmul'

private lemma moebius_inversion_divisors (b : ℕ → ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (∑ e ∈ d.divisors, b e) =
      b q := by
  have hswap : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) *
      ∑ e ∈ d.divisors, b e =
      ∑ e ∈ q.divisors, b e *
        ∑ d ∈ q.divisors with e ∣ d, (ArithmeticFunction.moebius (q / d) : ℤ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hde
      rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors] at hde
      rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨dvd_trans hde.2.1 hde.1.1, hde.1.2⟩, ⟨hde.1.1, hde.1.2⟩, hde.2.1⟩
    · intro ⟨d₁, e₁⟩ _ ⟨d₂, e₂⟩ _ h
      injection h with h1 h2
      exact Sigma.ext h2 (heq_of_eq h1)
    · intro ⟨e, d⟩ hed
      rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors] at hed
      refine ⟨⟨d, e⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨hed.2.1, ⟨hed.2.2, (Nat.pos_of_dvd_of_pos hed.2.1.1 (by omega)).ne'⟩⟩
    · intro ⟨d, e⟩ _
      exact mul_comm _ _
  rw [hswap]
  refine (Finset.sum_eq_single q ?_ ?_).trans ?_
  · intro e he heq
    have hed : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hdiv_gt : 1 < q / e := by
      have hm := Nat.div_mul_cancel hed
      have he_lt : e < q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hed) heq
      have hpos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos
      by_cases h1 : q / e = 1
      · rw [h1, one_mul] at hm
        omega
      · omega
    have hfilter_eq : (∑ d ∈ q.divisors with e ∣ d, (ArithmeticFunction.moebius (q / d) : ℤ)) =
        ∑ k ∈ (q / e).divisors, (ArithmeticFunction.moebius k : ℤ) := by
      refine Finset.sum_bij (fun d _ ↦ q / d) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Nat.mem_divisors]
        refine ⟨⟨d / e, ?_⟩, (Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos).ne'⟩
        have hq1 : e * ((q / d) * (d / e)) = q := by
          calc e * ((q / d) * (d / e)) = (e * (d / e)) * (q / d) := by ring
            _ = d * (q / d) := by rw [Nat.mul_div_cancel' hd.2]
            _ = q := Nat.mul_div_cancel' hd.1.1
        exact Nat.eq_of_mul_eq_mul_left he_pos ((Nat.mul_div_cancel' hed).trans hq1.symm)
      · intro d₁ hd₁ d₂ hd₂ hdiv
        rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.1.1
        have h2 := Nat.mul_div_cancel' hd₂.1.1
        rw [hdiv] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (by omega) hd₂.1.1)
          (Nat.pos_of_dvd_of_pos hd₂.1.1 (by omega))) (h1.trans h2.symm)
      · intro k hk
        rw [Nat.mem_divisors] at hk
        obtain ⟨c, hc⟩ := hk.1
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1 (by omega)
        have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ (by omega : 0 < q / e))
        have hq_eq : q = k * (e * c) := by
          calc q = (q / e) * e := (Nat.div_mul_cancel hed).symm
            _ = k * c * e := by rw [hc]
            _ = k * (e * c) := by ring
        have hqk_eq : q / k = e * c := by
          rw [hq_eq, Nat.mul_div_cancel_left _ hk_pos]
        refine ⟨q / k, ?_, ?_⟩
        · rw [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨k, by rw [hqk_eq, mul_comm]; exact hq_eq⟩, by omega⟩, ⟨c, hqk_eq⟩⟩
        · rw [hqk_eq, hq_eq, mul_comm k (e * c),
            Nat.mul_div_cancel_left _ (Nat.mul_pos he_pos hc_pos)]
      · intro d _
        rfl
    rw [hfilter_eq, sum_moebius_divisors_eq_zero hdiv_gt, mul_zero]
  · intro hnot
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩) hnot
  · have hfilter_q : (∑ d ∈ q.divisors with q ∣ d, (ArithmeticFunction.moebius (q / d) : ℤ)) =
        1 := by
      rw [Finset.sum_eq_single q]
      · simp [Nat.div_self (by omega : 0 < q)]
      · intro d hd hdq
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        exact absurd (dvd_antisymm hd.1.1 hd.2) hdq
      · intro hnot
        rw [Finset.mem_filter, Nat.mem_divisors] at hnot
        exact absurd ⟨⟨dvd_refl q, by omega⟩, dvd_refl q⟩ hnot
    rw [hfilter_q, mul_one]

private lemma polyIterate_sub_C_eq_mul_linear {K : Type*} [Field K] (h : K[X]) (α : K)
    (hfix : h.eval α = α) :
    ∃ u : K[X], h - Polynomial.C α = (Polynomial.X - Polynomial.C α) * u ∧
      u.eval α = h.derivative.eval α := by
  have hdvd : Polynomial.X - Polynomial.C α ∣ h - Polynomial.C α := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hfix, sub_self]
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, hu, ?_⟩
  have hderiv := congr_arg Polynomial.derivative hu
  rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul] at hderiv
  have heval := congr_arg (Polynomial.eval α) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at heval
  exact heval.symm

private lemma polyIterate_sub_X_linear_term {K : Type*} [Field K] (h : K[X]) (α : K)
    (hfix : h.eval α = α) :
    ∀ j : ℕ, ∃ w : K[X],
      h.polyIterate j - Polynomial.X =
        Polynomial.C ((h.derivative.eval α) ^ j - 1) * (Polynomial.X - Polynomial.C α) +
          (Polynomial.X - Polynomial.C α) ^ 2 * w := by
  obtain ⟨u, hu, huα⟩ := polyIterate_sub_C_eq_mul_linear h α hfix
  obtain ⟨v, hv⟩ : Polynomial.X - Polynomial.C α ∣ u - Polynomial.C (h.derivative.eval α) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, huα, sub_self]
  have hh_form : h - Polynomial.X =
      Polynomial.C (h.derivative.eval α - 1) * (Polynomial.X - Polynomial.C α) +
        (Polynomial.X - Polynomial.C α) ^ 2 * v := by
    have hu' : u = Polynomial.C (h.derivative.eval α) + (Polynomial.X - Polynomial.C α) * v := by
      rw [sub_eq_iff_eq_add.mp hv]
      ring
    calc h - Polynomial.X
        = (h - Polynomial.C α) - (Polynomial.X - Polynomial.C α) := by ring
      _ = (Polynomial.X - Polynomial.C α) * u - (Polynomial.X - Polynomial.C α) := by rw [hu]
      _ = Polynomial.C (h.derivative.eval α - 1) * (Polynomial.X - Polynomial.C α) +
            (Polynomial.X - Polynomial.C α) ^ 2 * v := by
          rw [hu', map_sub, Polynomial.C_1]
          ring
  intro j
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨wj, hwj⟩ := ih
    have hj_eq : h.polyIterate j =
        Polynomial.X + Polynomial.C ((h.derivative.eval α) ^ j - 1) *
          (Polynomial.X - Polynomial.C α) + (Polynomial.X - Polynomial.C α) ^ 2 * wj := by
      rw [sub_eq_iff_eq_add.mp hwj]
      ring
    have hj_sub_α : h.polyIterate j - Polynomial.C α =
        (Polynomial.X - Polynomial.C α) *
          (Polynomial.C ((h.derivative.eval α) ^ j) + (Polynomial.X - Polynomial.C α) * wj) := by
      rw [hj_eq, map_sub, map_one]
      ring
    have hcomp_lin : (Polynomial.X - Polynomial.C α).comp (h.polyIterate j) =
        h.polyIterate j - Polynomial.C α := by
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hstep : h.polyIterate (j + 1) - h.polyIterate j =
        (h - Polynomial.X).comp (h.polyIterate j) := by
      rw [Polynomial.polyIterate_succ, Polynomial.sub_comp, Polynomial.X_comp]
    rw [← sub_add_sub_cancel (h.polyIterate (j + 1)) (h.polyIterate j) Polynomial.X,
      hstep, hh_form, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, hcomp_lin, hj_sub_α, hwj]
    set lam := h.derivative.eval α
    set L := Polynomial.X - Polynomial.C α
    refine ⟨Polynomial.C (lam - 1) * wj +
      (Polynomial.C (lam ^ j) + L * wj) ^ 2 * (v.comp (h.polyIterate j)) + wj, ?_⟩
    simp only [pow_succ, map_sub, map_mul, Polynomial.C_1]
    ring

private lemma polyIterate_sub_X_higher_term {K : Type*} [Field K] (H : K[X]) (α : K)
    {v : ℕ} (hv : 2 ≤ v) {c : K} (w : K[X])
    (hH : H - Polynomial.X = Polynomial.C c * (Polynomial.X - Polynomial.C α) ^ v +
      (Polynomial.X - Polynomial.C α) ^ (v + 1) * w) :
    ∀ t : ℕ, ∃ wt : K[X],
      H.polyIterate t - Polynomial.X =
        Polynomial.C ((t : K) * c) * (Polynomial.X - Polynomial.C α) ^ v +
          (Polynomial.X - Polynomial.C α) ^ (v + 1) * wt := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ t ih =>
    obtain ⟨wt, hwt⟩ := ih
    set L := Polynomial.X - Polynomial.C α
    let R0 : K[X] := Polynomial.C ((t : K) * c) * L ^ (v - 2) + L ^ (v - 1) * wt
    have ht_sub_α : H.polyIterate t - Polynomial.C α = L * (1 + L * R0) := by
      have h1 : H.polyIterate t = Polynomial.X +
          Polynomial.C ((t : K) * c) * L ^ v + L ^ (v + 1) * wt := by
        rw [sub_eq_iff_eq_add.mp hwt]
        ring
      have hLv : L ^ v = L * (L * L ^ (v - 2)) := by
        conv_lhs => rw [show v = (v - 2) + 2 by omega]
        ring
      have hLv1 : L ^ (v + 1) = L * (L * L ^ (v - 1)) := by
        conv_lhs => rw [show v + 1 = (v - 1) + 2 by omega]
        ring
      dsimp only [R0]
      calc H.polyIterate t - Polynomial.C α
          = L + Polynomial.C ((t : K) * c) * L ^ v + L ^ (v + 1) * wt := by
              dsimp only [L]
              rw [h1]
              ring
        _ = L + Polynomial.C ((t : K) * c) * (L * (L * L ^ (v - 2))) +
              L * (L * L ^ (v - 1)) * wt := by
              rw [hLv, hLv1]
        _ = L * (1 + L * (Polynomial.C ((t : K) * c) * L ^ (v - 2) + L ^ (v - 1) * wt)) := by
              ring
    have hcomp_L : L.comp (H.polyIterate t) = H.polyIterate t - Polynomial.C α := by
      dsimp only [L]
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hpow_expand : ∀ k : ℕ, ∃ Rk : K[X], (1 + L * R0) ^ k = 1 + L * Rk := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        obtain ⟨Rk, hRk⟩ := ihk
        refine ⟨Rk + R0 + L * Rk * R0, ?_⟩
        rw [pow_succ, hRk]
        ring
    obtain ⟨Rv, hRv⟩ := hpow_expand v
    have hstep : H.polyIterate (t + 1) - H.polyIterate t =
        (H - Polynomial.X).comp (H.polyIterate t) := by
      rw [Polynomial.polyIterate_succ, Polynomial.sub_comp, Polynomial.X_comp]
    rw [← sub_add_sub_cancel (H.polyIterate (t + 1)) (H.polyIterate t) Polynomial.X,
      hstep, hH, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.C_comp, hcomp_L, ht_sub_α, hwt]
    refine ⟨Polynomial.C c * Rv + (1 + L * R0) ^ (v + 1) * (w.comp (H.polyIterate t)) + wt, ?_⟩
    have hmul_pow : (L * (1 + L * R0)) ^ v = L ^ v * (1 + L * R0) ^ v := mul_pow _ _ _
    have hmul_pow1 : (L * (1 + L * R0)) ^ (v + 1) = L ^ (v + 1) * (1 + L * R0) ^ (v + 1) :=
      mul_pow _ _ _
    rw [hmul_pow, hmul_pow1, hRv]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, Polynomial.C_1]
    ring

private lemma rootMultiplicity_eq_of_taylor {K : Type*} [Field K] {P w : K[X]} {α c : K}
    {v : ℕ} (hc : c ≠ 0)
    (hP : P = Polynomial.C c * (Polynomial.X - Polynomial.C α) ^ v +
      (Polynomial.X - Polynomial.C α) ^ (v + 1) * w) :
    P.rootMultiplicity α = v := by
  have hfact : P = (Polynomial.X - Polynomial.C α) ^ v *
      (Polynomial.C c + (Polynomial.X - Polynomial.C α) * w) := by
    rw [hP, pow_succ]
    ring
  have hq0 : Polynomial.C c + (Polynomial.X - Polynomial.C α) * w ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval α) h0
    simp [hc] at hev
  rw [hfact, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0]
  have hnot_root : ¬ (Polynomial.C c + (Polynomial.X - Polynomial.C α) * w).IsRoot α := by
    rw [Polynomial.IsRoot.def]
    simp [hc]
  rw [Polynomial.rootMultiplicity_eq_zero hnot_root, zero_add]

private lemma rootMultiplicity_polyIterate_mul_eq {K : Type*} [Field K] (G : K[X]) (α : K)
    {d t : ℕ} (hG_deg : 2 ≤ G.natDegree) (hd : 1 ≤ d)
    (hv_ge2 : 2 ≤ (G.polyIterate d - Polynomial.X).rootMultiplicity α)
    (ht0 : (t : K) ≠ 0) :
    (G.polyIterate (d * t) - Polynomial.X).rootMultiplicity α =
      (G.polyIterate d - Polynomial.X).rootMultiplicity α := by
  set Gd := G.polyIterate d
  set v := (Gd - Polynomial.X).rootMultiplicity α
  have hGd0 : Gd - Polynomial.X ≠ 0 := by
    intro h0
    have hdeg := (isUnit_leadingCoeff_polyIterate_sub_X
      hG_deg (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
        intro hg0; rw [hg0, Polynomial.natDegree_zero] at hG_deg; omega))) hd).2
    rw [h0, Polynomial.natDegree_zero] at hdeg
    have : 0 < G.natDegree ^ d := Nat.pow_pos (by omega)
    omega
  obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd (Gd - Polynomial.X) α
  have hQα : Q.eval α ≠ 0 := by
    intro hq0
    obtain ⟨Q1, rfl⟩ : Polynomial.X - Polynomial.C α ∣ Q := Polynomial.dvd_iff_isRoot.mpr hq0
    have hdvd_v1 : (Polynomial.X - Polynomial.C α) ^ (v + 1) ∣ Gd - Polynomial.X := by
      refine ⟨Q1, ?_⟩
      rw [hQ, pow_succ]
      ring
    exact (Polynomial.rootMultiplicity_le_iff hGd0 α v).mp le_rfl hdvd_v1
  obtain ⟨w1, hw1⟩ : Polynomial.X - Polynomial.C α ∣ Q - Polynomial.C (Q.eval α) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_self]
  have hGd_form : Gd - Polynomial.X =
      Polynomial.C (Q.eval α) * (Polynomial.X - Polynomial.C α) ^ v +
        (Polynomial.X - Polynomial.C α) ^ (v + 1) * w1 := by
    have hQ' : Q = Polynomial.C (Q.eval α) + (Polynomial.X - Polynomial.C α) * w1 := by
      linear_combination hw1
    calc Gd - Polynomial.X
        = (Polynomial.X - Polynomial.C α) ^ v * Q := hQ
      _ = Polynomial.C (Q.eval α) * (Polynomial.X - Polynomial.C α) ^ v +
            (Polynomial.X - Polynomial.C α) ^ (v + 1) * w1 := by
          conv_lhs => rw [hQ']
          rw [pow_succ]
          ring
  obtain ⟨wt, hwt⟩ := polyIterate_sub_X_higher_term Gd α hv_ge2 w1 hGd_form t
  rw [Polynomial.polyIterate_mul]
  exact rootMultiplicity_eq_of_taylor (mul_ne_zero ht0 hQα) hwt

private lemma moebius_sum_fixed_point_charZero
    (a : ℕ → ℕ) {s q : ℕ} (hq : 1 ≤ q) (hs1 : 1 ≤ s) (ha_s2 : 2 ≤ a s)
    (ha_not_dvd : ∀ j ≥ 1, ¬ s ∣ j → a j = 1)
    (ha_dvd_s : ∀ j ≥ 1, s ∣ j → a j = a s) :
    0 ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) := by
  let b : ℕ → ℤ := fun d ↦
    if d = 1 then (if s = 1 then (a 1 : ℤ) else 1)
    else if d = s then (a s : ℤ) - 1 else 0
  have ha_sum_b : ∀ j ≥ 1, (a j : ℤ) = ∑ d ∈ j.divisors, b d := by
    intro j hj
    by_cases hsd : s ∣ j
    · rw [ha_dvd_s j hj hsd]
      by_cases hs_eq1 : s = 1
      · have hsum : ∑ d ∈ j.divisors, b d = b 1 := by
          refine Finset.sum_eq_single 1 ?_ ?_
          · intro d _ hd1
            dsimp only [b]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
              ite_eq_right_iff.mpr (fun h ↦ absurd (h.trans hs_eq1) hd1)]
          · intro hnot
            exact absurd (Nat.one_mem_divisors.mpr (by omega)) hnot
        rw [hsum]
        dsimp only [b]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hs_eq1 h), hs_eq1]
      · have hsum : ∑ d ∈ j.divisors, b d = b 1 + b s := by
          rw [← Finset.sum_pair (Ne.symm hs_eq1)]
          refine (Finset.sum_subset ?_ ?_).symm
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Nat.one_mem_divisors.mpr (by omega)
            · rw [Finset.mem_singleton.mp hx']
              exact Nat.mem_divisors.mpr ⟨hsd, by omega⟩
          · intro d _ hd_not
            have hd1 : d ≠ 1 := fun h ↦ hd_not (Finset.mem_insert.mpr (Or.inl h))
            have hds : d ≠ s := fun h ↦
              hd_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
            dsimp only [b]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hds)]
        rw [hsum]
        dsimp only [b]
        split_ifs <;> omega
    · rw [ha_not_dvd j hj hsd]
      have hs_ne1 : s ≠ 1 := fun h1 ↦ hsd (h1 ▸ one_dvd j)
      have hsum : ∑ d ∈ j.divisors, b d = b 1 := by
        refine Finset.sum_eq_single 1 ?_ ?_
        · intro d hd hd1
          have hds : d ≠ s := fun hds ↦ hsd (hds ▸ Nat.dvd_of_mem_divisors hd)
          dsimp only [b]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hds)]
        · intro hnot
          exact absurd (Nat.one_mem_divisors.mpr (by omega)) hnot
      rw [hsum]
      dsimp only [b]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs_ne1), Nat.cast_one]
  have hmoeb_eq : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) = b q := by
    have hlin : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * ∑ e ∈ d.divisors, b e := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [ha_sum_b d (Nat.pos_of_mem_divisors hd)]
    rw [hlin, moebius_inversion_divisors b hq]
  rw [hmoeb_eq]
  dsimp only [b]
  split_ifs <;> omega

private lemma moebius_sum_fixed_point_charP {K : Type*} [Field K]
    (h : K[X]) (hh_deg : 2 ≤ h.natDegree) (α : K) (a : ℕ → ℕ)
    (ha_eq : ∀ j : ℕ, a j = (h.polyIterate j - Polynomial.X).rootMultiplicity α)
    {s q : ℕ} (hq : 1 ≤ q) (hs1 : 1 ≤ s) (hp0 : ringChar K ≠ 0)
    (ha_s2 : 2 ≤ a s) (ha_mono : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ∣ j → a i ≤ a j)
    (ha_not_dvd : ∀ j ≥ 1, ¬ s ∣ j → a j = 1) :
    0 ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) := by
  classical
  have hp_prime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp0
  have : Fact (ringChar K).Prime := ⟨hp_prime⟩
  set p := ringChar K
  have ha_p_pow : ∀ (b u : ℕ), 1 ≤ u → ¬ p ∣ u → a (s * (p ^ b * u)) = a (s * p ^ b) := by
    intro b u hu hpu
    have hsb_pos : 1 ≤ s * p ^ b := Nat.mul_pos (by omega) (Nat.pow_pos hp_prime.pos)
    have hsb_ge2 : 2 ≤ (h.polyIterate (s * p ^ b) - Polynomial.X).rootMultiplicity α := by
      rw [← ha_eq]
      exact le_trans ha_s2 (ha_mono s (s * p ^ b) hs1 hsb_pos (dvd_mul_right s _))
    have huK : (u : K) ≠ 0 := by
      intro h0
      exact hpu ((CharP.cast_eq_zero_iff K p u).mp h0)
    rw [← mul_assoc, ha_eq, ha_eq]
    exact rootMultiplicity_polyIterate_mul_eq h α hh_deg hsb_pos hsb_ge2 huK
  let bfun : ℕ → ℤ := fun d ↦
    if d = 1 then (if s = 1 then (a 1 : ℤ) else 1)
    else if d = s then (a s : ℤ) - 1
    else if ∃ k : ℕ, d = s * p ^ (k + 1) then
      (a (s * p ^ (Nat.factorization d p - Nat.factorization s p)) : ℤ) -
        (a (s * p ^ (Nat.factorization d p - Nat.factorization s p - 1)) : ℤ)
    else 0
  have ha_sum_bfun : ∀ j ≥ 1, (a j : ℤ) = ∑ d ∈ j.divisors, bfun d := by
    intro j hj
    by_cases hsd : s ∣ j
    · obtain ⟨m, rfl⟩ := hsd
      have hm_pos : 1 ≤ m := Nat.pos_of_mul_pos_left hj
      let B := m.factorization p
      let u := m / p ^ B
      have hpB_dvd : p ^ B ∣ m := Nat.ordProj_dvd m p
      have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hpB_dvd)
        (Nat.pow_pos hp_prime.pos)
      have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp_prime (by omega)
      have hm_eq : m = p ^ B * u := (Nat.mul_div_cancel' hpB_dvd).symm
      have ha_val : a (s * m) = a (s * p ^ B) := by
        rw [hm_eq]
        exact ha_p_pow B u hu_pos hpu
      rw [ha_val]
      have hsum_split : ∑ d ∈ (s * m).divisors, bfun d =
          (if s = 1 then 0 else bfun 1) +
            ∑ k ∈ Finset.range (B + 1), bfun (s * p ^ k) := by
        have hInj : Set.InjOn (fun k ↦ s * p ^ k) ↑(Finset.range (B + 1)) := by
          intro k₁ _ k₂ _ heq
          have hpow_eq : p ^ k₁ = p ^ k₂ := Nat.eq_of_mul_eq_mul_left (by omega) heq
          exact Nat.pow_right_injective hp_prime.two_le hpow_eq
        have hsub_range : Finset.image (fun k ↦ s * p ^ k) (Finset.range (B + 1)) ⊆
            (s * m).divisors := by
          intro d hd
          rw [Finset.mem_image] at hd
          obtain ⟨k, hk, rfl⟩ := hd
          rw [Finset.mem_range] at hk
          rw [Nat.mem_divisors]
          refine ⟨Nat.mul_dvd_mul_left s (dvd_trans (pow_dvd_pow p (by omega)) hpB_dvd),
            by omega⟩
        by_cases hs_eq1 : s = 1
        · simp only [hs_eq1, ↓reduceIte, zero_add, one_mul] at hInj hsub_range ⊢
          rw [← Finset.sum_image hInj]
          refine (Finset.sum_subset hsub_range ?_).symm
          intro d hd hd_not
          rw [Finset.mem_image] at hd_not
          have hd1 : d ≠ 1 := fun h1 ↦
            hd_not ⟨0, Finset.mem_range.mpr (by omega), by simp [h1]⟩
          dsimp only [bfun]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : d ≠ s))]
          split_ifs with hex
          · obtain ⟨k, rfl⟩ := hex
            exfalso
            refine hd_not ⟨k + 1, Finset.mem_range.mpr ?_, by simp [hs_eq1]⟩
            have hdvd_m : p ^ (k + 1) ∣ m := by
              have := Nat.dvd_of_mem_divisors hd
              simpa [hs_eq1] using this
            have hle_B : k + 1 ≤ B :=
              (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hdvd_m
            omega
          · rfl
        · have h1_not : (1 : ℕ) ∉ Finset.image (fun k ↦ s * p ^ k) (Finset.range (B + 1)) := by
            rw [Finset.mem_image]
            rintro ⟨k, _, hk1⟩
            have hs_dvd1 : s ∣ 1 := ⟨p ^ k, hk1.symm⟩
            exact hs_eq1 (Nat.dvd_one.mp hs_dvd1)
          have hsub_all : insert 1 (Finset.image (fun k ↦ s * p ^ k) (Finset.range (B + 1))) ⊆
              (s * m).divisors := by
            rw [Finset.insert_subset_iff]
            exact ⟨Nat.one_mem_divisors.mpr (by omega), hsub_range⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs_eq1), ← Finset.sum_image hInj,
            ← Finset.sum_insert h1_not]
          refine (Finset.sum_subset hsub_all ?_).symm
          intro d hd hd_not
          rw [Finset.mem_insert, Finset.mem_image, not_or] at hd_not
          have hds : d ≠ s := fun hds ↦
            hd_not.2 ⟨0, Finset.mem_range.mpr (by omega), by simp [hds]⟩
          dsimp only [bfun]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd_not.1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hds)]
          split_ifs with hex
          · obtain ⟨k, rfl⟩ := hex
            exfalso
            refine hd_not.2 ⟨k + 1, Finset.mem_range.mpr ?_, rfl⟩
            have hdvd_m : p ^ (k + 1) ∣ m :=
              Nat.dvd_of_mul_dvd_mul_left (by omega) (Nat.dvd_of_mem_divisors hd)
            have hle_B : k + 1 ≤ B :=
              (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hdvd_m
            omega
          · rfl
      rw [hsum_split]
      have htele : ∀ K_idx : ℕ,
          (if s = 1 then 0 else bfun 1) +
            ∑ k ∈ Finset.range (K_idx + 1), bfun (s * p ^ k) = (a (s * p ^ K_idx) : ℤ) := by
        intro K_idx
        induction K_idx with
        | zero =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
          by_cases hs_eq1 : s = 1
          · simp [bfun, hs_eq1]
          · simp [bfun, hs_eq1]
        | succ K_idx ihK =>
          rw [Finset.sum_range_succ, ← add_assoc, ihK]
          have hne1 : s * p ^ (K_idx + 1) ≠ 1 := by
            have : 2 ≤ p ^ (K_idx + 1) :=
              le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
            nlinarith
          have hnes : s * p ^ (K_idx + 1) ≠ s := by
            have : 2 ≤ p ^ (K_idx + 1) :=
              le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
            nlinarith
          have hex : ∃ k : ℕ, s * p ^ (K_idx + 1) = s * p ^ (k + 1) := ⟨K_idx, rfl⟩
          have hfact_diff : (s * p ^ (K_idx + 1)).factorization p - s.factorization p =
              K_idx + 1 := by
            rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hp_prime.ne_zero),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
              hp_prime.factorization_self, smul_eq_mul, mul_one]
            omega
          dsimp only [bfun]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnes),
            ite_eq_left_iff.mpr (fun h ↦ absurd hex h), hfact_diff, Nat.add_sub_cancel]
          ring
      exact (htele B).symm
    · rw [ha_not_dvd j hj hsd]
      have hs_ne1 : s ≠ 1 := fun h1 ↦ hsd (h1 ▸ one_dvd j)
      have hsum : ∑ d ∈ j.divisors, bfun d = bfun 1 := by
        refine Finset.sum_eq_single 1 ?_ ?_
        · intro d hd hd1
          have hds : d ≠ s := fun hds ↦ hsd (hds ▸ Nat.dvd_of_mem_divisors hd)
          dsimp only [bfun]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hds)]
          split_ifs with hex
          · obtain ⟨k, rfl⟩ := hex
            exact absurd (dvd_trans (dvd_mul_right s _) (Nat.dvd_of_mem_divisors hd)) hsd
          · rfl
        · intro hnot
          exact absurd (Nat.one_mem_divisors.mpr (by omega)) hnot
      rw [hsum]
      simp [bfun, hs_ne1]
  have hmoeb_eq : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) =
      bfun q := by
    have hlin : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) =
        ∑ d ∈ q.divisors,
          (ArithmeticFunction.moebius (q / d) : ℤ) * ∑ e ∈ d.divisors, bfun e := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [ha_sum_bfun d (Nat.pos_of_mem_divisors hd)]
    rw [hlin, moebius_inversion_divisors bfun hq]
  rw [hmoeb_eq]
  dsimp only [bfun]
  split_ifs with h1 hs hex
  · omega
  · omega
  · omega
  · set idx := q.factorization p - s.factorization p
    have hle_idx : idx - 1 ≤ idx := Nat.sub_le idx 1
    have hdvd_idx : s * p ^ (idx - 1) ∣ s * p ^ idx :=
      Nat.mul_dvd_mul_left s (pow_dvd_pow p hle_idx)
    have hpos_idx : 1 ≤ s * p ^ (idx - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos hp_prime.pos)
    have hpos_idx' : 1 ≤ s * p ^ idx :=
      Nat.mul_pos (by omega) (Nat.pow_pos hp_prime.pos)
    have hmono := ha_mono (s * p ^ (idx - 1)) (s * p ^ idx) hpos_idx hpos_idx' hdvd_idx
    omega
  · exact le_rfl

private lemma moebius_sum_fixed_point_nonneg {K : Type*} [Field K] (h : K[X])
    (hh_deg : 2 ≤ h.natDegree) (α : K) (hfix : h.eval α = α) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) *
      ((h.polyIterate (q / e) - Polynomial.X).rootMultiplicity α : ℤ) := by
  classical
  have hfix' : Function.IsFixedPt (fun x ↦ h.eval x) α := hfix
  let a : ℕ → ℕ := fun j ↦ (h.polyIterate j - Polynomial.X).rootMultiplicity α
  have ha_mono : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ∣ j → a i ≤ a j := by
    intro i j _ hj hij
    dsimp only [a]
    refine Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd ?_
      (polyIterate_sub_dvd_aux h hij) α
    intro h0
    have hdeg := (isUnit_leadingCoeff_polyIterate_sub_X
      hh_deg (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
        intro hh0; rw [hh0, Polynomial.natDegree_zero] at hh_deg; omega))) hj).2
    rw [h0, Polynomial.natDegree_zero] at hdeg
    have : 0 < h.natDegree ^ j := Nat.pow_pos (by omega)
    omega
  set lam := h.derivative.eval α
  have hsum_eq_div : ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) * (a (q / e) : ℤ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) := by
    refine Finset.sum_bij (fun e _ ↦ q / e) ?_ ?_ ?_ ?_
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), by omega⟩
    · intro e₁ he₁ e₂ he₂ hdiv
      have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he₁)
      have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he₂)
      rw [hdiv] at h1
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he₂))
        (Nat.pos_of_mem_divisors he₂)) (h1.trans h2.symm)
    · intro d hd
      refine ⟨q / d, Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
    · intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (by omega)]
  rw [hsum_eq_div]
  by_cases hlam_pow : ∃ j ≥ 1, lam ^ j = 1
  · let s := Nat.find hlam_pow
    have hs_spec : 1 ≤ s ∧ lam ^ s = 1 := Nat.find_spec hlam_pow
    have hs_min : ∀ j, 1 ≤ j → lam ^ j = 1 → s ≤ j := fun j hj hlj ↦
      Nat.find_min' hlam_pow ⟨hj, hlj⟩
    have hs_dvd_iff : ∀ j ≥ 1, lam ^ j = 1 ↔ s ∣ j := by
      intro j hj
      constructor
      · intro hlj
        have hrem : lam ^ (j % s) = 1 := by
          have hdiv := Nat.div_add_mod j s
          have hpow : lam ^ j = (lam ^ s) ^ (j / s) * lam ^ (j % s) := by
            rw [← pow_mul, ← pow_add, hdiv]
          rw [hlj, hs_spec.2, one_pow, one_mul] at hpow
          exact hpow.symm
        by_contra hnot
        have hlt : j % s < s := Nat.mod_lt j (by omega)
        have hpos : 1 ≤ j % s := Nat.one_le_iff_ne_zero.mpr (Nat.dvd_iff_mod_eq_zero.not.mp hnot)
        exact Nat.not_le_of_gt hlt (hs_min (j % s) hpos hrem)
      · rintro ⟨t, rfl⟩
        rw [pow_mul, hs_spec.2, one_pow]
    have ha_not_dvd : ∀ j ≥ 1, ¬ s ∣ j → a j = 1 := by
      intro j hj hnot
      obtain ⟨wj, hwj⟩ := polyIterate_sub_X_linear_term h α hfix j
      have hne1 : lam ^ j - 1 ≠ 0 := sub_ne_zero.mpr ((hs_dvd_iff j hj).not.mpr hnot)
      have hrewrite : h.polyIterate j - Polynomial.X =
          Polynomial.C (lam ^ j - 1) * (Polynomial.X - Polynomial.C α) ^ 1 +
            (Polynomial.X - Polynomial.C α) ^ (1 + 1) * wj := by
        simpa only [pow_one] using hwj
      exact rootMultiplicity_eq_of_taylor hne1 hrewrite
    have ha_s_ge_two : 2 ≤ a s := by
      obtain ⟨ws, hws⟩ := polyIterate_sub_X_linear_term h α hfix s
      rw [hs_spec.2, sub_self, map_zero, zero_mul, zero_add] at hws
      have hH0 : h.polyIterate s - Polynomial.X ≠ 0 := by
        intro h0
        have hdeg := (isUnit_leadingCoeff_polyIterate_sub_X
          hh_deg (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
            intro hh0; rw [hh0, Polynomial.natDegree_zero] at hh_deg; omega))) hs_spec.1).2
        rw [h0, Polynomial.natDegree_zero] at hdeg
        have : 0 < h.natDegree ^ s := Nat.pow_pos (by omega)
        omega
      have hdvd2 : (Polynomial.X - Polynomial.C α) ^ 2 ∣ h.polyIterate s - Polynomial.X :=
        ⟨ws, hws⟩
      by_contra hlt2
      dsimp only [a] at hlt2
      have hle1 : (h.polyIterate s - Polynomial.X).rootMultiplicity α ≤ 1 := by omega
      exact (Polynomial.rootMultiplicity_le_iff hH0 α 1).mp hle1 hdvd2
    by_cases hp0 : ringChar K = 0
    · have ha_dvd_s : ∀ j ≥ 1, s ∣ j → a j = a s := by
        rintro j hj ⟨t, rfl⟩
        have ht : 1 ≤ t := Nat.pos_of_mul_pos_left hj
        have htK : (t : K) ≠ 0 := by
          intro h0
          have hdvd := (ringChar.spec K t).mp h0
          rw [hp0] at hdvd
          exact absurd (zero_dvd_iff.mp hdvd) (by omega)
        exact rootMultiplicity_polyIterate_mul_eq h α hh_deg hs_spec.1 ha_s_ge_two htK
      exact moebius_sum_fixed_point_charZero a hq hs_spec.1 ha_s_ge_two ha_not_dvd ha_dvd_s
    · exact moebius_sum_fixed_point_charP h hh_deg α a (fun _ ↦ rfl) hq hs_spec.1 hp0
        ha_s_ge_two ha_mono ha_not_dvd
  · have ha_all_one : ∀ j ≥ 1, a j = 1 := by
      intro j hj
      obtain ⟨wj, hwj⟩ := polyIterate_sub_X_linear_term h α hfix j
      have hne1 : lam ^ j - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hlam_pow ⟨j, hj, h1⟩
      have hrewrite : h.polyIterate j - Polynomial.X =
          Polynomial.C (lam ^ j - 1) * (Polynomial.X - Polynomial.C α) ^ 1 +
            (Polynomial.X - Polynomial.C α) ^ (1 + 1) * wj := by
        simpa only [pow_one] using hwj
      exact rootMultiplicity_eq_of_taylor hne1 hrewrite
    have hsum_one : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℤ) * (a d : ℤ) =
        ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) := by
      rw [← hsum_eq_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hqe_pos : 1 ≤ q / e :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)) he_pos
      rw [ha_all_one (q / e) hqe_pos, Nat.cast_one, mul_one]
    rw [hsum_one]
    by_cases hq1 : q = 1
    · subst hq1
      simp
    · rw [sum_moebius_divisors_eq_zero (by omega : 1 < q)]

/-- Non-negativity of the Möbius root-multiplicity sum
`∑_{e ∣ n} μ(e) * ord_α(g^{n/e}(x) - x) ≥ 0` over any field `K`. -/
lemma moebius_sum_rootMultiplicity_nonneg {K : Type*} [Field K] (g : K[X])
    (hg_deg : 2 ≤ g.natDegree) (α : K) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℤ) *
      ((g.polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) := by
  classical
  by_cases hper : ∃ d ≥ 1, g.eval^[d] α = α
  · let r := Nat.find hper
    have hr_spec : 1 ≤ r ∧ g.eval^[r] α = α := Nat.find_spec hper
    have hr_min : ∀ d, 1 ≤ d → g.eval^[d] α = α → r ≤ d := fun d hd hfd ↦
      Nat.find_min' hper ⟨hd, hfd⟩
    have hr_dvd_iff : ∀ d ≥ 1, g.eval^[d] α = α ↔ r ∣ d := by
      intro d hd
      constructor
      · intro hfd
        have hrem : g.eval^[d % r] α = α := by
          have hdiv := Nat.div_add_mod d r
          have hiter : g.eval^[d] α = g.eval^[d % r] ((g.eval^[r])^[d / r] α) := by
            rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.add_comm, hdiv]
          have hfix_pow : (g.eval^[r])^[d / r] α = α :=
            Function.IsFixedPt.iterate hr_spec.2 (d / r)
          rw [hfix_pow] at hiter
          exact hiter.symm.trans hfd
        by_contra hnot
        have hlt : d % r < r := Nat.mod_lt d (by omega)
        have hpos : 1 ≤ d % r := Nat.one_le_iff_ne_zero.mpr (Nat.dvd_iff_mod_eq_zero.not.mp hnot)
        exact Nat.not_le_of_gt hlt (hr_min (d % r) hpos hrem)
      · rintro ⟨q, rfl⟩
        rw [Function.iterate_mul]
        exact Function.IsFixedPt.iterate hr_spec.2 q
    by_cases hrn : r ∣ n
    · obtain ⟨q, rfl⟩ := hrn
      have hq_pos : 1 ≤ q := Nat.pos_of_mul_pos_left hn
      let h := g.polyIterate r
      have hh_deg : 2 ≤ h.natDegree := by
        dsimp only [h]
        rw [Polynomial.natDegree_polyIterate]
        exact le_trans hg_deg (Nat.le_self_pow (by omega) g.natDegree)
      have hh_fix : h.eval α = α := by
        dsimp only [h]
        rw [Polynomial.eval_polyIterate]
        exact hr_spec.2
      have hzero_not_dvd : ∀ e ∈ (r * q).divisors, ¬ e ∣ q →
          (g.polyIterate (r * q / e) - Polynomial.X).rootMultiplicity α = 0 := by
        intro e he hnot
        have hed : e ∣ r * q := Nat.dvd_of_mem_divisors he
        have he_pos : 0 < e := Nat.pos_of_mem_divisors he
        have hq_div_pos : 1 ≤ r * q / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos
        refine Polynomial.rootMultiplicity_eq_zero ?_
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_polyIterate, sub_eq_zero, hr_dvd_iff _ hq_div_pos]
        intro hrdvd
        apply hnot
        obtain ⟨c, hc⟩ := hrdvd
        have hmul : r * q = e * (r * c) := by
          calc r * q = (r * q / e) * e := (Nat.div_mul_cancel hed).symm
            _ = (r * c) * e := by rw [hc]
            _ = e * (r * c) := by ring
        have hmul' : r * q = r * (e * c) := by
          rw [hmul]
          ring
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (by omega) hmul'⟩
      have hsum_restrict : ∑ e ∈ (r * q).divisors, (ArithmeticFunction.moebius e : ℤ) *
          ((g.polyIterate (r * q / e) - Polynomial.X).rootMultiplicity α : ℤ) =
          ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) *
            ((h.polyIterate (q / e) - Polynomial.X).rootMultiplicity α : ℤ) := by
        rw [← Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left q r))]
        · refine Finset.sum_congr rfl fun e he ↦ ?_
          have hed : e ∣ q := Nat.dvd_of_mem_divisors he
          have hdiv_eq : r * q / e = r * (q / e) := Nat.mul_div_assoc r hed
          dsimp only [h]
          rw [hdiv_eq, Polynomial.polyIterate_mul]
        · intro e he hnot
          have hnot_dvd : ¬ e ∣ q := fun hdvd ↦
            hnot (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩)
          rw [hzero_not_dvd e he hnot_dvd, Nat.cast_zero, mul_zero]
      rw [hsum_restrict]
      exact moebius_sum_fixed_point_nonneg h hh_deg α hh_fix hq_pos
    · have hall_zero : ∀ e ∈ n.divisors,
          (g.polyIterate (n / e) - Polynomial.X).rootMultiplicity α = 0 := by
        intro e he
        have hed : e ∣ n := Nat.dvd_of_mem_divisors he
        have he_pos : 0 < e := Nat.pos_of_mem_divisors he
        have hne_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos
        refine Polynomial.rootMultiplicity_eq_zero ?_
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_polyIterate, sub_eq_zero, hr_dvd_iff _ hne_pos]
        intro hrd
        exact hrn (dvd_trans hrd (Nat.div_dvd_of_dvd hed))
      have hsum0 : ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℤ) *
          ((g.polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [hall_zero e he, Nat.cast_zero, mul_zero]
      rw [hsum0]
  · have hall_zero : ∀ e ∈ n.divisors,
        (g.polyIterate (n / e) - Polynomial.X).rootMultiplicity α = 0 := by
      intro e he
      have hed : e ∣ n := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hne_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos
      refine Polynomial.rootMultiplicity_eq_zero ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_polyIterate, sub_eq_zero]
      intro hfix
      exact hper ⟨n / e, hne_pos, hfix⟩
    have hsum0 : ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℤ) *
        ((g.polyIterate (n / e) - Polynomial.X).rootMultiplicity α : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [hall_zero e he, Nat.cast_zero, mul_zero]
    rw [hsum0]

end RootMultiplicity

end Papers.arxiv_2108_09333
