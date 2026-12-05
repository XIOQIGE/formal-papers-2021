module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Papers.arxiv_2111_04660.Combination
public import Papers.arxiv_2111_04660.PrincipalIntersection

/-!
# Divisibility of Prescribed Principal Ideals by First-Degree Prime Combinations

Formalization of the affine shift involution `ϕ(x) = -x - d⁻¹ e` on `ZMod p`, the exceptional-case
criterion, the bottom-up and top-down divisibility theorems between `(e + d(α + β)) ℤ[α + β]` and
the subring ideals `(χ_α) ℤ[α]` and `(χ_β) ℤ[β]`, and the biquadratic exceptional-case
characterization from Section 4 of Giordano Santilli and Daniele Taufer, *First-degree prime ideals
of composite extensions* (`arXiv:2111.04660v3`, `main.tex`,
lines 634–674 and 709–740), proved under standard Lean axioms.

Because arbitrary monogenic orders `ℤ[θ]` need not be integrally closed (so multiplicative ideal
divisibility `P ∣ J` in `Ideal ℤ[θ]` is strictly stronger than ideal containment `J ≤ P` at
singular primes dividing the conductor; see `ExceptionalDivisibility.lean`), we establish both:
1. the general order-ideal containment theorems (`J ≤ P`, i.e., congruence divisibility modulo
   `P = ker ev_{θ ↦ r}`) valid for all monogenic orders without regularity assumptions, and
2. the exact multiplicative ideal divisibility theorems (`P ∣ J`) over Dedekind monogenic orders
   via `Ideal.dvd_iff_le`.

## Main declarations

* `shiftMap`, `shiftMap_def`, `shiftMap_apply`, `shiftMap_shiftMap`, `shiftMap_eq_iff`,
  `aeval_chiPoly_zmod_eq_mul_aeval_shiftMap`, `intCast_zmod_ne_zero_of_aeval_chiPoly_eq_zero`.
* `IsExceptionalDivisibilityPair`, `isExceptionalDivisibilityPair_def`,
  `isExceptionalDivisibilityPair_X_sq_sub_C_iff`.
* `span_linearGen_le_combination_of_not_exceptional`,
  `combination_dvd_span_linearGen_of_not_exceptional`.
* `span_subringGen_le_of_span_linearGen_le_combination`,
  `dvd_span_subringGen_left_of_combination_dvd_span_linearGen`,
  `dvd_span_subringGen_right_of_combination_dvd_span_linearGen`.

## Source correspondence

* `main.tex` (lines 634–674, 709–740):
  * Affine morphism `ϕ : 𝔽_p → 𝔽_p` (`main.tex:644–647`): `shiftMap`.
  * Theorem 4.3 and exceptional-case definition (`main.tex:649–674`):
    `IsExceptionalDivisibilityPair`, `span_linearGen_le_combination_of_not_exceptional`,
    `combination_dvd_span_linearGen_of_not_exceptional`.
  * Remark 4.5 (biquadratic exceptional-case remark, `main.tex:709–719`):
    `isExceptionalDivisibilityPair_X_sq_sub_C_iff`.
  * Theorem 4.6 (`main.tex:723–738`):
    `span_subringGen_le_of_span_linearGen_le_combination`,
    `dvd_span_subringGen_left_of_combination_dvd_span_linearGen`,
    `dvd_span_subringGen_right_of_combination_dvd_span_linearGen` (proved without requiring
    `IsCoprime e d` or `ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯`, strictly generalizing Theorem 4.6).

## Formalization Notes

* `main.tex`, line 651 (Theorem 4.3): minor clerical
  slip writing "`(s, p)` be a first-degree prime of `ℤ[α]` dividing `I_β`" for "`ℤ[β]`".
* Multiplicative ideal divisibility `P ∣ I` in `Ideal ℤ[α + β]` versus containment `I ≤ P` on
  non-maximal monogenic orders `ℤ[α + β]`: documented with counterexample in
  `Papers/arxiv_2111_04660/ExceptionalDivisibility.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial
open scoped IntermediateField

/-! ### Affine Shift Involution `ϕ(x) = -x - d⁻¹ e` on `ZMod p` -/

section ShiftMap

/-- The affine involution `ϕ : ZMod p → ZMod p` defined by `ϕ(x) = -x - d⁻¹ e`. When `p` is prime
and `p ∤ d`, `(d : ZMod p)⁻¹` is the genuine multiplicative inverse of `d mod p`. -/
def shiftMap (e d : ℤ) (p : ℕ) (x : ZMod p) : ZMod p :=
  -x - (d : ZMod p)⁻¹ * (e : ZMod p)

/-- Unfolding formula for `shiftMap`. -/
theorem shiftMap_def (e d : ℤ) (p : ℕ) :
    shiftMap e d p = fun x : ZMod p ↦ -x - (d : ZMod p)⁻¹ * (e : ZMod p) := by
  ext x; rw [shiftMap]

@[simp, grind =]
theorem shiftMap_apply (e d : ℤ) (p : ℕ) (x : ZMod p) :
    shiftMap e d p x = -x - (d : ZMod p)⁻¹ * (e : ZMod p) := by
  rw [shiftMap]

/-- `shiftMap e d p` is an involution on `ZMod p`. -/
theorem shiftMap_shiftMap (e d : ℤ) (p : ℕ) (x : ZMod p) :
    shiftMap e d p (shiftMap e d p x) = x := by
  simp only [shiftMap_apply]; ring

/-- Symmetry of the relation `shiftMap e d p x = y`. -/
theorem shiftMap_eq_comm (e d : ℤ) (p : ℕ) (x y : ZMod p) :
    shiftMap e d p x = y ↔ shiftMap e d p y = x :=
  ⟨fun h ↦ by rw [← h, shiftMap_shiftMap], fun h ↦ by rw [← h, shiftMap_shiftMap]⟩

/-- Characterization of `shiftMap e d p x = y` as `x + y + d⁻¹ e = 0` in `ZMod p`. -/
theorem shiftMap_eq_iff (e d : ℤ) (p : ℕ) (x y : ZMod p) :
    shiftMap e d p x = y ↔ x + y + (d : ZMod p)⁻¹ * (e : ZMod p) = 0 := by
  rw [shiftMap_apply]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- When `p` is prime and `(d : ZMod p) ≠ 0`, `(-d) * shiftMap e d p x = e + d * x` in `ZMod p`. -/
theorem neg_mul_shiftMap (e : ℤ) {d : ℤ} {p : ℕ} (hp : p.Prime) (hd : (d : ZMod p) ≠ 0)
    (x : ZMod p) :
    (-d : ZMod p) * shiftMap e d p x = (e : ZMod p) + (d : ZMod p) * x := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [shiftMap_apply]
  calc
    (-d : ZMod p) * (-x - (d : ZMod p)⁻¹ * (e : ZMod p))
      = (d : ZMod p) * (d : ZMod p)⁻¹ * (e : ZMod p) + (d : ZMod p) * x := by ring
    _ = (e : ZMod p) + (d : ZMod p) * x := by rw [mul_inv_cancel₀ hd, one_mul]

/-- When `p` is prime and `(d : ZMod p) ≠ 0`, evaluating `chiPoly g e d` at `x : ZMod p` equals
`(-d) ^ g.natDegree * aeval (shiftMap e d p x) g`. -/
theorem aeval_chiPoly_zmod_eq_mul_aeval_shiftMap (g : ℤ[X]) {e d : ℤ} {p : ℕ} (hp : p.Prime)
    (hd : (d : ZMod p) ≠ 0) (x : ZMod p) :
    aeval x (chiPoly g e d) = (-d : ZMod p) ^ g.natDegree * aeval (shiftMap e d p x) g :=
  aeval_chiPoly_of_neg_mul_eq g e d (neg_mul_shiftMap e hp hd x)

/-- If `e` and `d` are coprime integers, `p` is prime, `g : ℤ[X]` is monic of positive degree, and
`aeval r (chiPoly g e d) = 0` in `ZMod p`, then `(d : ZMod p) ≠ 0`. -/
theorem intCast_zmod_ne_zero_of_aeval_chiPoly_eq_zero {g : ℤ[X]} (hg_mon : g.Monic)
    (hg_pos : 0 < g.natDegree) {e d : ℤ} (hcop : IsCoprime e d) {p : ℕ} (hp : p.Prime)
    {r : ZMod p} (hr : aeval r (chiPoly g e d) = 0) :
    (d : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd0
  rw [aeval_chiPoly, Finset.sum_eq_single 0
    (fun i _ hi0 ↦ by rw [hd0, neg_zero, zero_pow hi0, zero_mul, zero_mul])
    (by simp)] at hr
  have hlead : g.coeff g.natDegree = 1 := hg_mon.leadingCoeff
  rw [Nat.sub_zero, pow_zero, one_mul, hlead, Int.cast_one, mul_one, hd0, zero_mul,
    add_zero] at hr
  have he0 : (e : ZMod p) = 0 := pow_eq_zero_iff hg_pos.ne' |>.mp hr
  have hp_e : (p : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he0
  have hp_d : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0
  obtain ⟨u, v, huv⟩ := hcop
  have hp_one : (p : ℤ) ∣ 1 := huv ▸ dvd_add (hp_e.mul_left u) (hp_d.mul_left v)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hp_one)

end ShiftMap

/-! ### Exceptional Divisibility Case and Bottom-Up Divisibility (Theorem 4.3) -/

section ExceptionalAndBottomUp

/-- The *exceptional case* of Theorem 4.3: `ϕ(r)` is a root of `g mod p` distinct from
`s`, and simultaneously `ϕ(s)` is a root of `f mod p` distinct from `r`. -/
def IsExceptionalDivisibilityPair (f g : ℤ[X]) (e d : ℤ) (p : ℕ) (r s : ZMod p) : Prop :=
  aeval (shiftMap e d p r) g = 0 ∧ shiftMap e d p r ≠ s ∧
    aeval (shiftMap e d p s) f = 0 ∧ shiftMap e d p s ≠ r

/-- Unfolding characterization of `IsExceptionalDivisibilityPair`. -/
theorem isExceptionalDivisibilityPair_def (f g : ℤ[X]) (e d : ℤ) (p : ℕ) (r s : ZMod p) :
    IsExceptionalDivisibilityPair f g e d p r s ↔
      aeval (shiftMap e d p r) g = 0 ∧ shiftMap e d p r ≠ s ∧
        aeval (shiftMap e d p s) f = 0 ∧ shiftMap e d p s ≠ r := by
  rw [IsExceptionalDivisibilityPair]

/-- Bottom-up divisibility (Theorem 4.3, order-ideal containment form): if `(p, α - r)`
is a first-degree prime ideal of `ℤ[α]` containing `I_α = (χ_α) ℤ[α]` and `(p, β - s)` is a
first-degree prime ideal of `ℤ[β]` containing `I_β = (χ_β) ℤ[β]`, then `(d : ZMod p) ≠ 0`, and
unless `(r, s)` is an exceptional pair, `(p, (α + β) - (r + s))` is a first-degree prime ideal of
`ℤ[α + β]` containing `I = (e + d(α + β)) ℤ[α + β]`. -/
theorem span_linearGen_le_combination_of_not_exceptional {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    {e d : ℤ} (hcop : IsCoprime e d) {p : ℕ} (hp : p.Prime) {r s : ZMod p}
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s))
    (hIα : Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p r)
    (hIβ : Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p s)
    (hnot_exc : ¬ IsExceptionalDivisibilityPair (minpoly ℤ α) (minpoly ℤ β) e d p r s) :
    (d : ZMod p) ≠ 0 ∧
      IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p (r + s)) ∧
      Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p (r + s) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := minpoly ℤ α; let g := minpoly ℤ β
  have hg_pos : 0 < g.natDegree := by
    dsimp [g]; rw [← (minpoly.monic hβ).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ]
    exact minpoly.natDegree_pos (hβ.tower_top (A := ℚ))
  have hr_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mp hr
  have hs_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp s).mp hs
  have hχ_α_mem : subringGen α g e d ∈ firstDegreePrimeIdeal α p r :=
    hIα (Ideal.mem_span_singleton_self _)
  have hχ_β_mem : subringGen β f e d ∈ firstDegreePrimeIdeal β p s :=
    hIβ (Ideal.mem_span_singleton_self _)
  rw [subringGen_eq_aeval_chiPoly, aeval_mem_firstDegreePrimeIdeal_iff hα hp hr_root] at hχ_α_mem
  rw [subringGen_eq_aeval_chiPoly, aeval_mem_firstDegreePrimeIdeal_iff hβ hp hs_root] at hχ_β_mem
  have hd_ne : (d : ZMod p) ≠ 0 :=
    intCast_zmod_ne_zero_of_aeval_chiPoly_eq_zero (minpoly.monic hβ) hg_pos hcop hp hχ_α_mem
  have hneg_d_ne : (-d : ZMod p) ≠ 0 := neg_ne_zero.mpr hd_ne
  have hφr_root : aeval (shiftMap e d p r) g = 0 := by
    rw [aeval_chiPoly_zmod_eq_mul_aeval_shiftMap g hp hd_ne r] at hχ_α_mem
    exact (mul_eq_zero.mp hχ_α_mem).resolve_left (pow_ne_zero _ hneg_d_ne)
  have hφs_root : aeval (shiftMap e d p s) f = 0 := by
    rw [aeval_chiPoly_zmod_eq_mul_aeval_shiftMap f hp hd_ne s] at hχ_β_mem
    exact (mul_eq_zero.mp hχ_β_mem).resolve_left (pow_ne_zero _ hneg_d_ne)
  have hφ_eq : shiftMap e d p r = s := by
    by_contra hne_rs
    have hne_sr : shiftMap e d p s ≠ r := fun hsr ↦
      hne_rs ((shiftMap_eq_comm e d p r s).mpr hsr)
    exact hnot_exc ⟨hφr_root, hne_rs, hφs_root, hne_sr⟩
  have hcomb := isFirstDegreePrime_combination hα hβ hdisj hp hr hs
  have hrs_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp (r + s)).mp hcomb
  refine ⟨hd_ne, hcomb, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
  rw [linearGen_eq_aeval, aeval_mem_firstDegreePrimeIdeal_iff (hα.add hβ) hp hrs_root,
    map_add, map_mul, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast]
  have hlin := neg_mul_shiftMap e hp hd_ne r
  rw [hφ_eq] at hlin
  linear_combination -hlin

/-- Bottom-up multiplicative ideal divisibility (Theorem 4.3 over a Dedekind compositum
order `ℤ[α + β]`): if `(p, α - r) ∣ (χ_α) ℤ[α]` and `(p, β - s) ∣ (χ_β) ℤ[β]`, and `(r, s)` is not
an exceptional pair, then `(p, (α + β) - (r + s)) ∣ (e + d(α + β)) ℤ[α + β]`. -/
theorem combination_dvd_span_linearGen_of_not_exceptional {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (hdisj : ℚ⟮α⟯.LinearDisjoint ℚ⟮β⟯)
    [IsDedekindDomain ↥(Algebra.adjoin ℤ ({α + β} : Set E))]
    {e d : ℤ} (hcop : IsCoprime e d) {p : ℕ} (hp : p.Prime) {r s : ZMod p}
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s))
    (hIα : firstDegreePrimeIdeal α p r ∣ Ideal.span {subringGen α (minpoly ℤ β) e d})
    (hIβ : firstDegreePrimeIdeal β p s ∣ Ideal.span {subringGen β (minpoly ℤ α) e d})
    (hnot_exc : ¬ IsExceptionalDivisibilityPair (minpoly ℤ α) (minpoly ℤ β) e d p r s) :
    IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p (r + s)) ∧
      firstDegreePrimeIdeal (α + β) p (r + s) ∣ Ideal.span {linearGen (α + β) e d} := by
  obtain ⟨-, hcomb, hle⟩ := span_linearGen_le_combination_of_not_exceptional hα hβ hdisj hcop hp
    hr hs (Ideal.le_of_dvd hIα) (Ideal.le_of_dvd hIβ) hnot_exc
  exact ⟨hcomb, Ideal.dvd_iff_le.mpr hle⟩

/-- Biquadratic characterization of the exceptional case: for `f = X ^ 2 - C a` and
`g = X ^ 2 - C b` at a prime `p` with `(d : ZMod p) ≠ 0` and modular roots `r, s : ZMod p` of `f`
and `g`, `(r, s)` is an exceptional pair if and only if `p ≠ 2`, `(e : ZMod p) = 0`, `r = s`, and
`r + s ≠ 0`. -/
theorem isExceptionalDivisibilityPair_X_sq_sub_C_iff {a b e d : ℤ} {p : ℕ} (hp : p.Prime)
    (hd : (d : ZMod p) ≠ 0) {r s : ZMod p}
    (hr : aeval r (X ^ 2 - C a : ℤ[X]) = 0) (hs : aeval s (X ^ 2 - C b : ℤ[X]) = 0) :
    IsExceptionalDivisibilityPair (X ^ 2 - C a) (X ^ 2 - C b) e d p r s ↔
      p ≠ 2 ∧ (e : ZMod p) = 0 ∧ r = s ∧ r + s ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr_sq : r ^ 2 = (a : ZMod p) := sub_eq_zero.mp (by simpa using hr)
  have hs_sq : s ^ 2 = (b : ZMod p) := sub_eq_zero.mp (by simpa using hs)
  refine ⟨fun ⟨hφr, hne_s, hφs, hne_r⟩ ↦ ?_, fun ⟨hp2, he0, hrs_eq, hsum_ne⟩ ↦ ?_⟩
  · have hφr_sq : shiftMap e d p r ^ 2 = s ^ 2 :=
      (sub_eq_zero.mp (by simpa using hφr)).trans hs_sq.symm
    have hφs_sq : shiftMap e d p s ^ 2 = r ^ 2 :=
      (sub_eq_zero.mp (by simpa using hφs)).trans hr_sq.symm
    have hφr_neg : shiftMap e d p r = -s :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp hφr_sq).resolve_left hne_s
    have hφs_neg : shiftMap e d p s = -r :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp hφs_sq).resolve_left hne_r
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      exact hne_s (hφr_neg.trans (by linear_combination -h20 * s))
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    have eq1 := neg_mul_shiftMap e hp hd r
    have eq2 := neg_mul_shiftMap e hp hd s
    rw [hφr_neg] at eq1
    rw [hφs_neg] at eq2
    have h2e : (2 : ZMod p) * (e : ZMod p) = 0 := by linear_combination -eq1 - eq2
    have he0 : (e : ZMod p) = 0 := (mul_eq_zero.mp h2e).resolve_left h2_ne
    have hdrs : (d : ZMod p) * (r - s) = 0 := by
      linear_combination -eq1 - he0
    have hrs_eq : r = s := sub_eq_zero.mp ((mul_eq_zero.mp hdrs).resolve_left hd)
    refine ⟨hp2, he0, hrs_eq, ?_⟩
    rw [hrs_eq]
    intro hss
    have hs0 : s = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * s = 0 by
      linear_combination hss)).resolve_left h2_ne
    exact hne_s (by rw [hφr_neg, hs0, neg_zero])
  · subst hrs_eq
    have hφr_eq : shiftMap e d p r = -r := by simp [shiftMap_apply, he0]
    have hneg_ne : -r ≠ r := fun hneg ↦ hsum_ne (by linear_combination -hneg)
    refine ⟨?_, hφr_eq ▸ hneg_ne, ?_, hφr_eq ▸ hneg_ne⟩
    · rw [hφr_eq]; simp [hs_sq]
    · rw [hφr_eq]; simp [hr_sq]

end ExceptionalAndBottomUp

/-! ### Top-Down Divisibility (Theorem 4.6) -/

section TopDown

/-- Top-down divisibility (Theorem 4.6, order-ideal containment form): if
`(p, (α + β) - t)` is a first-degree prime ideal of `ℤ[α + β]` containing
`I = (e + d(α + β)) ℤ[α + β]`, and `(p, α - r) ⊆ ℤ[α]` and `(p, β - s) ⊆ ℤ[β]` are
first-degree prime ideals with `r + s = t`, then `(p, α - r)` contains `(χ_α) ℤ[α]` and
`(p, β - s)` contains `(χ_β) ℤ[β]`. -/
theorem span_subringGen_le_of_span_linearGen_le_combination {E : Type*} [Field E] [CharZero E]
    {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β) (e d : ℤ) {p : ℕ} (hp : p.Prime)
    {r s t : ZMod p}
    (ht : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t))
    (hI : Ideal.span {linearGen (α + β) e d} ≤ firstDegreePrimeIdeal (α + β) p t)
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s))
    (hsum : r + s = t) :
    Ideal.span {subringGen α (minpoly ℤ β) e d} ≤ firstDegreePrimeIdeal α p r ∧
      Ideal.span {subringGen β (minpoly ℤ α) e d} ≤ firstDegreePrimeIdeal β p s := by
  have ht_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff (hα.add hβ) hp t).mp ht
  have hr_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hα hp r).mp hr
  have hs_root := (isFirstDegreePrime_firstDegreePrimeIdeal_iff hβ hp s).mp hs
  have hξ_mem : linearGen (α + β) e d ∈ firstDegreePrimeIdeal (α + β) p t :=
    hI (Ideal.mem_span_singleton_self _)
  rw [linearGen_eq_aeval, aeval_mem_firstDegreePrimeIdeal_iff (hα.add hβ) hp ht_root,
    map_add, map_mul, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast, ← hsum] at hξ_mem
  have hrs_rel : (-d : ZMod p) * s = (e : ZMod p) + (d : ZMod p) * r := by
    linear_combination -hξ_mem
  have hsr_rel : (-d : ZMod p) * r = (e : ZMod p) + (d : ZMod p) * s := by
    linear_combination -hξ_mem
  refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr ?_, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
  · rw [subringGen_eq_aeval_chiPoly, aeval_mem_firstDegreePrimeIdeal_iff hα hp hr_root,
      aeval_chiPoly_of_neg_mul_eq (minpoly ℤ β) e d hrs_rel, hs_root, mul_zero]
  · rw [subringGen_eq_aeval_chiPoly, aeval_mem_firstDegreePrimeIdeal_iff hβ hp hs_root,
      aeval_chiPoly_of_neg_mul_eq (minpoly ℤ α) e d hsr_rel, hr_root, mul_zero]

/-- Top-down multiplicative ideal divisibility on the first factor (Theorem 4.6 when
`ℤ[α]` is a Dedekind domain): if `(p, (α + β) - t) ∣ (e + d(α + β)) ℤ[α + β]` and `(p, α - r)` and
`(p, β - s)` are first-degree prime ideals of `ℤ[α]` and `ℤ[β]` with `r + s = t`, then
`(p, α - r) ∣ (χ_α) ℤ[α]`. -/
theorem dvd_span_subringGen_left_of_combination_dvd_span_linearGen {E : Type*} [Field E]
    [CharZero E] {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    [IsDedekindDomain ↥(Algebra.adjoin ℤ ({α} : Set E))]
    (e d : ℤ) {p : ℕ} (hp : p.Prime) {r s t : ZMod p}
    (ht : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t))
    (hI : firstDegreePrimeIdeal (α + β) p t ∣ Ideal.span {linearGen (α + β) e d})
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s))
    (hsum : r + s = t) :
    firstDegreePrimeIdeal α p r ∣ Ideal.span {subringGen α (minpoly ℤ β) e d} :=
  Ideal.dvd_iff_le.mpr
    (span_subringGen_le_of_span_linearGen_le_combination hα hβ e d hp ht
      (Ideal.le_of_dvd hI) hr hs hsum).1

/-- Top-down multiplicative ideal divisibility on the second factor (Theorem 4.6 when
`ℤ[β]` is a Dedekind domain): if `(p, (α + β) - t) ∣ (e + d(α + β)) ℤ[α + β]` and `(p, α - r)` and
`(p, β - s)` are first-degree prime ideals of `ℤ[α]` and `ℤ[β]` with `r + s = t`, then
`(p, β - s) ∣ (χ_β) ℤ[β]`. -/
theorem dvd_span_subringGen_right_of_combination_dvd_span_linearGen {E : Type*} [Field E]
    [CharZero E] {α β : E} (hα : IsIntegral ℤ α) (hβ : IsIntegral ℤ β)
    [IsDedekindDomain ↥(Algebra.adjoin ℤ ({β} : Set E))]
    (e d : ℤ) {p : ℕ} (hp : p.Prime) {r s t : ZMod p}
    (ht : IsFirstDegreePrime (firstDegreePrimeIdeal (α + β) p t))
    (hI : firstDegreePrimeIdeal (α + β) p t ∣ Ideal.span {linearGen (α + β) e d})
    (hr : IsFirstDegreePrime (firstDegreePrimeIdeal α p r))
    (hs : IsFirstDegreePrime (firstDegreePrimeIdeal β p s))
    (hsum : r + s = t) :
    firstDegreePrimeIdeal β p s ∣ Ideal.span {subringGen β (minpoly ℤ α) e d} :=
  Ideal.dvd_iff_le.mpr
    (span_subringGen_le_of_span_linearGen_le_combination hα hβ e d hp ht
      (Ideal.le_of_dvd hI) hr hs hsum).2

end TopDown

end Papers.arxiv_2111_04660

end
