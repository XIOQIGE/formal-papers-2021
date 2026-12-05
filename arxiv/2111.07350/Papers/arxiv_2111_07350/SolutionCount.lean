module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Defs

import TauCeti.Data.ZMod.Count

/-!
# Elliptic Modular Equality Solution Counts (arXiv:2111.07350)

This module formalizes the modular polynomial $F(m)$ appearing in the necessary condition
$F(m) \equiv 0 \pmod{q + 1}$ for an $m$-ovoid of an elliptic quadric $\mathcal{Q}^-(2r+1, q)$,
the exact prime-power solution counts modulo $q + 1$ over $0 \le m \le q$ via the Chinese Remainder
Theorem, and the resulting counts of admissible parameters $m$ up to the generator point count
$\frac{q^r - 1}{q - 1}$.

## Main declarations

- `Papers.arxiv_2111_07350.ellipticModularPoly`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_def`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_of_odd`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_of_even_of_even`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_of_even_of_odd`: the modular quadratic $F(m)$
  and its three parity cases.
- `Papers.arxiv_2111_07350.ellipticModularPoly_zero`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_zero_modEq`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_modEq_of_modEq`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_add_modEq`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_add_mul_modEq`: vanishing at $m = 0$ and
  $(q + 1)$-periodicity modulo $q + 1$.
- `Papers.arxiv_2111_07350.pos_of_even_factorization`,
  `Papers.arxiv_2111_07350.prime_zero_eq_two_of_even_factorization`,
  `Papers.arxiv_2111_07350.two_dvd_add_one_of_mod_four_eq_one`,
  `Papers.arxiv_2111_07350.two_dvd_add_one_of_intModEq_one`: index positivity and
  `p ⟨0, ht⟩ = 2` for strictly increasing prime factorizations of even integers `q + 1`.
- `Papers.arxiv_2111_07350.card_Icc_mod_sq_sub_self_eq_primeFactors`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_eq_primeFactors`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_three`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_primeFactors_of_intModEq_neg_one`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_one`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_primeFactors_of_intModEq_one`:
  canonical `(q + 1).primeFactors` solution counts over $0 \le m \le q$.
- `Papers.arxiv_2111_07350.card_Icc_mod_sq_sub_self_eq`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_eq`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_mod_four_eq_three`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_intModEq_neg_one`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_mod_four_eq_one`,
  `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_intModEq_one`:
  indexed prime-factorization solution counts over $0 \le m \le q$.
- `Papers.arxiv_2111_07350.generatorPointCard`,
  `Papers.arxiv_2111_07350.generatorPointCard_def`,
  `Papers.arxiv_2111_07350.mul_generatorPointCard`,
  `Papers.arxiv_2111_07350.generatorPointCard_eq_sum_range`,
  `Papers.arxiv_2111_07350.generatorPointCard_of_odd`,
  `Papers.arxiv_2111_07350.generatorPointCard_of_even`,
  `Papers.arxiv_2111_07350.generatorPointCard_pos`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_generatorPointCard_modEq`,
  `Papers.arxiv_2111_07350.ellipticModularPoly_geomSum_modEq`: the point count
  $\frac{q^r - 1}{q - 1}$ of a generator, its geometric-sum decompositions by parity of $r$, and
  vanishing of `ellipticModularPoly` modulo $q + 1$ at the all-points ovoid value.
- `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_def`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_eq_of_odd`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_ne_one`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_eq_one`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_eq_of_even_of_not_intModEq_one`,
  `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount_eq_of_even_of_intModEq_one`,
  `Papers.arxiv_2111_07350.one_le_paperDisplayedAdmissibleCount`: the three-branch displayed
  count of admissible values and its indexed prime-factorization forms.
- `Papers.arxiv_2111_07350.card_Ico_ellipticModularPoly_modEq_zero`,
  `Papers.arxiv_2111_07350.card_Icc_ellipticModularPoly_modEq_zero`,
  `Papers.arxiv_2111_07350.card_Ico_one_ellipticModularPoly_modEq_zero`,
  `Papers.arxiv_2111_07350.admissible_count_discrepancy_q2_r3`,
  `Papers.arxiv_2111_07350.admissible_count_discrepancy_q3_r2`: exact admissible-$m$ counts on
  the half-open, closed, and non-trivial ranges, together with concrete witnesses for the endpoint
  discrepancy.

## Source correspondence

- `text12.tex` (`arXiv:2111.07350v1`):
  - Eq. `\eqref{eq:main}` (lines 34–46): `Papers.arxiv_2111_07350.ellipticModularPoly`.
  - Lemma `\label{lm:val}` (lines 899–923):
    `Papers.arxiv_2111_07350.card_Icc_mod_sq_sub_self_eq`,
    `Papers.arxiv_2111_07350.card_Icc_mod_sq_eq`,
    `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_intModEq_neg_one`,
    `Papers.arxiv_2111_07350.card_Icc_mod_sq_add_half_eq_of_intModEq_one`, and their `q % 4`
    and `primeFactors` counterparts.
  - Admissible-$m$ count display (lines 925–930):
    `Papers.arxiv_2111_07350.paperDisplayedAdmissibleCount`,
    `Papers.arxiv_2111_07350.card_Ico_ellipticModularPoly_modEq_zero`,
    `Papers.arxiv_2111_07350.card_Icc_ellipticModularPoly_modEq_zero`,
    `Papers.arxiv_2111_07350.card_Ico_one_ellipticModularPoly_modEq_zero`.

## Formalization Notes

In `text12.tex` (`arXiv:2111.07350v1`), lines 925–930 state that
the number of admissible values of $m$ for an $m$-ovoid of $\mathcal{Q}^-(2r+1, q)$ equals
`paperDisplayedAdmissibleCount q r`. Because a trivial ovoid has $m = 0$ (empty) or
$m = (q^r - 1)/(q - 1)$ (all points), and both trivial values satisfy the modular congruence
$F(m) \equiv 0 \pmod{q + 1}$ (`ellipticModularPoly_zero_modEq` and
`ellipticModularPoly_generatorPointCard_modEq`), the expression `paperDisplayedAdmissibleCount q r`
actually counts solutions in the half-open interval $0 \le m < (q^r - 1)/(q - 1)$
(`card_Ico_ellipticModularPoly_modEq_zero`), omitting the upper endpoint $m = (q^r - 1)/(q - 1)$:
- Over all admissible values $0 \le m \le (q^r - 1)/(q - 1)$, the count is
  `paperDisplayedAdmissibleCount q r + 1` (`card_Icc_ellipticModularPoly_modEq_zero`).
- Over non-trivial values $1 \le m < (q^r - 1)/(q - 1)$, the count is
  `paperDisplayedAdmissibleCount q r - 1` (`card_Ico_one_ellipticModularPoly_modEq_zero`).
Explicit counterexamples are verified in `admissible_count_discrepancy_q2_r3` ($(q, r) = (2, 3)$:
displayed count $5$, closed-interval count $6$, non-trivial count $4$) and
`admissible_count_discrepancy_q3_r2` ($(q, r) = (3, 2)$: displayed count $2$, closed-interval
count $3$, non-trivial count $1$).
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Finset
open scoped Function

/-! ### The modular polynomial `ellipticModularPoly` -/

/-- The modular quadratic polynomial $F(m)$ appearing in the congruence $F(m) \equiv 0 \pmod{q+1}$
for an $m$-ovoid of an elliptic quadric $\mathcal{Q}^-(2r+1, q)$: $m^2 - m$ when $r$ is odd,
$m^2$ when $r$ and $q$ are even, and $m^2 + \frac{q+1}{2} m$ when $r$ is even and $q$ is odd. -/
def ellipticModularPoly (r q : ℕ) (m : ℤ) : ℤ :=
  if Odd r then m ^ 2 - m
  else if Even q then m ^ 2
  else m ^ 2 + (((q : ℤ) + 1) / 2) * m

/-- Definitional unfolding lemma for `ellipticModularPoly`. -/
theorem ellipticModularPoly_def (r q : ℕ) (m : ℤ) :
    ellipticModularPoly r q m =
      if Odd r then m ^ 2 - m
      else if Even q then m ^ 2
      else m ^ 2 + (((q : ℤ) + 1) / 2) * m :=
  rfl

/-- Evaluation of `ellipticModularPoly` when `r` is odd. -/
@[simp, grind =]
theorem ellipticModularPoly_of_odd {r q : ℕ} (hr : Odd r) (m : ℤ) :
    ellipticModularPoly r q m = m ^ 2 - m := by
  simp [ellipticModularPoly, hr]

/-- Evaluation of `ellipticModularPoly` when both `r` and `q` are even. -/
@[simp, grind =]
theorem ellipticModularPoly_of_even_of_even {r q : ℕ} (hr : Even r) (hq : Even q) (m : ℤ) :
    ellipticModularPoly r q m = m ^ 2 := by
  simp [ellipticModularPoly, Nat.not_odd_iff_even.mpr hr, hq]

/-- Evaluation of `ellipticModularPoly` when `r` is even and `q` is odd. -/
@[simp, grind =]
theorem ellipticModularPoly_of_even_of_odd {r q : ℕ} (hr : Even r) (hq : Odd q) (m : ℤ) :
    ellipticModularPoly r q m = m ^ 2 + (((q : ℤ) + 1) / 2) * m := by
  simp [ellipticModularPoly, Nat.not_odd_iff_even.mpr hr, Nat.not_even_iff_odd.mpr hq]

/-- `ellipticModularPoly` vanishes at `m = 0`. -/
@[simp, grind =]
theorem ellipticModularPoly_zero (r q : ℕ) : ellipticModularPoly r q 0 = 0 := by
  by_cases hr : Odd r
  · simp [hr]
  · by_cases hq : Even q <;>
      simp [Nat.not_odd_iff_even.mp hr, hq, Nat.not_even_iff_odd.mp]

/-- The trivial empty ovoid value `m = 0` satisfies the modular equality modulo `q + 1`. -/
theorem ellipticModularPoly_zero_modEq (r q : ℕ) :
    ellipticModularPoly r q 0 ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
  rw [ellipticModularPoly_zero]

/-- `ellipticModularPoly` respects congruence modulo `q + 1`. -/
theorem ellipticModularPoly_modEq_of_modEq {r q : ℕ} {m n : ℤ}
    (hmn : m ≡ n [ZMOD ((q : ℤ) + 1)]) :
    ellipticModularPoly r q m ≡ ellipticModularPoly r q n [ZMOD ((q : ℤ) + 1)] := by
  by_cases hr : Odd r
  · simp only [ellipticModularPoly_of_odd hr]
    exact (hmn.pow 2).sub hmn
  · have hre : Even r := Nat.not_odd_iff_even.mp hr
    by_cases hq : Even q
    · simp only [ellipticModularPoly_of_even_of_even hre hq]
      exact hmn.pow 2
    · simp only [ellipticModularPoly_of_even_of_odd hre (Nat.not_even_iff_odd.mp hq)]
      exact (hmn.pow 2).add (Int.ModEq.mul_left _ hmn)

/-- Periodicity of `ellipticModularPoly` under shifting `m` by `q + 1`. -/
theorem ellipticModularPoly_add_modEq (r q : ℕ) (m : ℤ) :
    ellipticModularPoly r q (m + ((q : ℤ) + 1)) ≡
      ellipticModularPoly r q m [ZMOD ((q : ℤ) + 1)] :=
  ellipticModularPoly_modEq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

/-- Periodicity of `ellipticModularPoly` under shifting `m` by any integer multiple of `q + 1`. -/
theorem ellipticModularPoly_add_mul_modEq (r q : ℕ) (m k : ℤ) :
    ellipticModularPoly r q (m + k * ((q : ℤ) + 1)) ≡
      ellipticModularPoly r q m [ZMOD ((q : ℤ) + 1)] :=
  ellipticModularPoly_modEq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)

/-! ### Prime-power solution counts and Chinese Remainder Theorem -/

private theorem card_Icc_zero_filter_eq_zmod (q : ℕ) (P : ZMod (q + 1) → Prop) [DecidablePred P] :
    ((Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ P (m : ZMod (q + 1))).card =
      #{z : ZMod (q + 1) | P z} := by
  refine Finset.card_bij (fun (m : ℤ) _ ↦ (m : ZMod (q + 1))) ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
  · intro m₁ hm₁ m₂ hm₂ hEq
    have hm₁_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
    have hm₂_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1
    lift m₁ to ℕ using hm₁_mem.1
    lift m₂ to ℕ using hm₂_mem.1
    have hlt₁ : m₁ < q + 1 := by omega
    have hlt₂ : m₂ < q + 1 := by omega
    have hv := congrArg ZMod.val hEq
    simp only [Int.cast_natCast, ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    exact_mod_cast hv
  · intro z hz
    have hPz := (Finset.mem_filter.mp hz).2
    have hlt := z.val_lt
    refine ⟨(z.val : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hPz
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem modEq_zero_iff_zmod_succ_eq_zero {q : ℕ} (x : ℤ) :
    x ≡ 0 [ZMOD ((q : ℤ) + 1)] ↔ (x : ZMod (q + 1)) = 0 := by
  have hcast : ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.modEq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem card_zmod_quad_eq_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) [∀ i, NeZero (a i)] {N : ℕ} [NeZero N]
    (hN : N = ∏ i, a i) (c : ℤ) :
    #{x : ZMod N | x ^ 2 + (c : ZMod N) * x = 0} =
      ∏ i, #{y : ZMod (a i) | y ^ 2 + (c : ZMod (a i)) * y = 0} := by
  classical
  let e : ZMod N ≃+* Π i, ZMod (a i) :=
    (ZMod.ringEquivCongr hN).trans (ZMod.prodEquivPi a hcop)
  have he (x : ZMod N) (i : ι) :
      e (x ^ 2 + (c : ZMod N) * x) i = (e x i) ^ 2 + (c : ZMod (a i)) * (e x i) := by
    rw [map_add, map_pow, map_mul, map_intCast]; rfl
  have eSub : {x : ZMod N // x ^ 2 + (c : ZMod N) * x = 0} ≃
      ∀ i, {y : ZMod (a i) // y ^ 2 + (c : ZMod (a i)) * y = 0} :=
    (e.toEquiv.subtypeEquiv fun x ↦ by
      rw [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_eq_zero_iff e e.injective,
        funext_iff]
      simp only [he, Pi.zero_apply]).trans Equiv.subtypePiEquivPi
  simpa only [Fintype.card_subtype, Fintype.card_pi] using Fintype.card_congr eSub

private theorem card_zmod_sq_sub_self_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    [NeZero (p ^ k)] :
    #{y : ZMod (p ^ k) | y ^ 2 - y = 0} = 2 := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  have h01 : (0 : ZMod (p ^ k)) ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.zero_ne_one hv
  have hset : ({y : ZMod (p ^ k) | y ^ 2 - y = 0} : Finset (ZMod (p ^ k))) = {0, 1} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      have hmul : y * (y - 1) = 0 := by
        calc y * (y - 1) = y ^ 2 - y := by ring
          _ = 0 := hy
      have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (y.val : ℤ) * ((y.val : ℤ) - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hmul
      by_cases hpy : p ∣ y.val
      · rcases Nat.eq_zero_or_pos y.val with hy0 | hypos
        · exact Or.inl ((ZMod.val_eq_zero y).mp hy0)
        · have hnot : ¬p ∣ (y.val - 1) := fun h1 ↦ by
            have hsub := Nat.dvd_sub hpy h1
            rw [Nat.sub_sub_self hypos] at hsub
            exact hp.not_dvd_one hsub
          have hcop : Nat.Coprime (p ^ k) (y.val - 1) :=
            (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
          have hdvdNat : p ^ k ∣ y.val * (y.val - 1) :=
            Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_sub hypos] using hdvd)
          exact Or.inl ((ZMod.val_eq_zero y).mp
            (Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvdNat) y.val_lt))
      · have hcopZ : IsCoprime ((p ^ k : ℕ) : ℤ) (y.val : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr hpy).pow_left k)
        have hpk : ((p ^ k : ℕ) : ℤ) ∣ (y.val : ℤ) - 1 := hcopZ.dvd_of_dvd_mul_left hdvd
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpk
        push_cast at hpk
        rw [ZMod.natCast_zmod_val] at hpk
        exact Or.inr (sub_eq_zero.mp hpk)
    · rintro (rfl | rfl) <;> ring
  rw [hset, Finset.card_pair h01]

private theorem prime_pow_dvd_sq_iff {p k a : ℕ} (hp : p.Prime) :
    p ^ k ∣ a ^ 2 ↔ p ^ ((k + 1) / 2) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [zero_pow (by norm_num : 2 ≠ 0)]
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 ha),
    hp.pow_dvd_iff_le_factorization ha, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem card_zmod_sq_prime_pow {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)] :
    #{y : ZMod (p ^ k) | y ^ 2 = 0} = p ^ (k / 2) := by
  set d := p ^ ((k + 1) / 2)
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd_dvd : d ∣ p ^ k := pow_dvd_pow p (by omega)
  have hfilt : #{y : ZMod (p ^ k) | y ^ 2 = 0} = #{y : ZMod (p ^ k) | (y.val : ZMod d) = 0} := by
    refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have lhs_iff : y ^ 2 = 0 ↔ p ^ k ∣ y.val ^ 2 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rw [lhs_iff, ZMod.natCast_eq_zero_iff]
    exact prime_pow_dvd_sq_iff hp
  rw [hfilt]
  have hmul := ZMod.mul_card_filter_natCast_val hd_dvd (fun z : ZMod d ↦ z = 0)
  have hcard1 : #{z : ZMod d | z = 0} = 1 := by
    have hset : Finset.filter (fun z : ZMod d ↦ z = 0) Finset.univ = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact congrArg Finset.card hset
  rw [hcard1, mul_one] at hmul
  rw [Nat.eq_div_of_mul_eq_right (NeZero.ne d) hmul]
  have hsub : k = (k + 1) / 2 + k / 2 := by omega
  conv_lhs => rw [hsub, pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

private theorem primeFactors_eq_image {n t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hprod : n = ∏ i : Fin t, p i ^ k i) :
    n.primeFactors = Finset.univ.image p := by
  have hn0 : n ≠ 0 :=
    hprod ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (k i) (hp i).ne_zero
  ext r
  simp only [Nat.mem_primeFactors, ne_eq, hn0, not_false_eq_true, and_true, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hrdvd⟩
    rw [hprod] at hrdvd
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hr) _).mp hrdvd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hr (hp i)).mp (hr.dvd_of_dvd_pow hi)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨hp i, hprod ▸ dvd_trans (dvd_pow_self (p i) (hk i).ne')
      (Finset.dvd_prod_of_mem (fun j ↦ p j ^ k j) (Finset.mem_univ i))⟩

private theorem card_primeFactors_eq_of_strictMono {n t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : n = ∏ i : Fin t, p i ^ k i) :
    n.primeFactors.card = t := by
  rw [primeFactors_eq_image hp hk hprod,
    Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin]

private theorem factorization_apply_eq_of_strictMono {n t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hstrict : StrictMono p)
    (hprod : n = ∏ i : Fin t, p i ^ k i) (i : Fin t) :
    n.factorization (p i) = k i := by
  rw [hprod, Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero (k j) (hp j).ne_zero,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, (hp i).factorization_self, smul_eq_mul, mul_one]
  · intro j _ hji
    have hndvd : ¬p i ∣ p j := fun h ↦
      hstrict.injective.ne hji ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h).symm
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, smul_eq_mul, mul_zero]

/-- If `n` is even and factored as `∏ i : Fin t, p i ^ k i`, then `0 < t`. -/
theorem pos_of_even_factorization {n t : ℕ} {p k : Fin t → ℕ}
    (h2 : 2 ∣ n) (hprod : n = ∏ i : Fin t, p i ^ k i) : 0 < t := by
  by_contra ht
  obtain rfl : t = 0 := by omega
  simp only [Finset.univ_eq_empty, Finset.prod_empty] at hprod
  exact absurd (hprod ▸ h2) (by decide)

/-- In a strictly increasing prime factorization of an even integer `n`, the smallest prime factor
`p ⟨0, ht⟩` is `2`. -/
theorem prime_zero_eq_two_of_even_factorization {n t : ℕ} {p k : Fin t → ℕ}
    (h2 : 2 ∣ n) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : n = ∏ i : Fin t, p i ^ k i) :
    p ⟨0, pos_of_even_factorization h2 hprod⟩ = 2 := by
  have hn0 : n ≠ 0 :=
    hprod ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (k i) (hp i).ne_zero
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [primeFactors_eq_image hp hk hprod, Finset.mem_image] at h2mem
  obtain ⟨i, _, hi⟩ := h2mem
  let i0 : Fin t := ⟨0, pos_of_even_factorization h2 hprod⟩
  exact le_antisymm (hi ▸ hstrict.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))) (hp i0).two_le

private theorem prod_primeFactors_half_eq_indexed {n t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : n = ∏ i : Fin t, p i ^ k i) :
    ∏ r ∈ n.primeFactors, r ^ (n.factorization r / 2) = ∏ i : Fin t, p i ^ (k i / 2) := by
  rw [primeFactors_eq_image hp hk hprod,
    Finset.prod_image fun a _ b _ hab ↦ hstrict.injective hab]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [factorization_apply_eq_of_strictMono hp hstrict hprod i]

private theorem prod_primeFactors_erase_two_eq_indexed {n t : ℕ} {p k : Fin t → ℕ}
    (h2 : 2 ∣ n) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : n = ∏ i : Fin t, p i ^ k i) :
    ∏ r ∈ n.primeFactors.erase 2, r ^ (n.factorization r / 2) =
      ∏ i ∈ Finset.univ.erase ⟨0, pos_of_even_factorization h2 hprod⟩, p i ^ (k i / 2) := by
  have hp0 := prime_zero_eq_two_of_even_factorization h2 hp hk hstrict hprod
  have herase : n.primeFactors.erase 2 =
      Finset.image p (Finset.univ.erase ⟨0, pos_of_even_factorization h2 hprod⟩) := by
    rw [primeFactors_eq_image hp hk hprod, ← hp0, Finset.image_erase hstrict.injective]
  rw [herase, Finset.prod_image fun a _ b _ hab ↦ hstrict.injective hab]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [factorization_apply_eq_of_strictMono hp hstrict hprod i]

/-- **Canonical `primeFactors` form of the `m^2 - m ≡ 0 (mod q + 1)` count**:
there are `2 ^ (q + 1).primeFactors.card` integers `m ∈ [0, q]` solving `m^2 - m ≡ 0 [ZMOD q + 1]`.
-/
theorem card_Icc_mod_sq_sub_self_eq_primeFactors (q : ℕ) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 - m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 ^ (q + 1).primeFactors.card := by
  let Pz : ZMod (q + 1) → Prop := fun z ↦ z ^ 2 + ((-1 : ℤ) : ZMod (q + 1)) * z = 0
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ m ^ 2 - m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ Pz (m : ZMod (q + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff, Pz]
    intro _
    rw [modEq_zero_iff_zmod_succ_eq_zero]
    push_cast; ring_nf
  rw [hfilt, card_Icc_zero_filter_eq_zmod q Pz]
  have hprod := Nat.prod_primeFactors_coe_pow_factorization (n := q + 1) (Nat.succ_ne_zero q)
  have hcop := Nat.pairwise_coprime_pow_primeFactors_factorization (n := q + 1)
  have : ∀ p : (q + 1).primeFactors, NeZero ((p : ℕ) ^ (q + 1).factorization p) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  dsimp [Pz]
  rw [card_zmod_quad_eq_prod _ hcop hprod (-1)]
  have hterm (p : (q + 1).primeFactors) :
      #{y : ZMod ((p : ℕ) ^ (q + 1).factorization p) |
        y ^ 2 + ((-1 : ℤ) : ZMod ((p : ℕ) ^ (q + 1).factorization p)) * y = 0} = 2 := by
    have hsub :
        #{y : ZMod ((p : ℕ) ^ (q + 1).factorization p) |
          y ^ 2 + ((-1 : ℤ) : ZMod ((p : ℕ) ^ (q + 1).factorization p)) * y = 0} =
          #{y : ZMod ((p : ℕ) ^ (q + 1).factorization p) | y ^ 2 - y = 0} :=
      congrArg Finset.card (Finset.ext fun y ↦ by simp [sub_eq_add_neg])
    rw [hsub]
    exact card_zmod_sq_sub_self_prime_pow (Nat.prime_of_mem_primeFactors p.2)
      ((Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd (Nat.succ_ne_zero q)
        (Nat.dvd_of_mem_primeFactors p.2))
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **Indexed prime-factorization form of the `m^2 - m ≡ 0 (mod q + 1)` count**:
if `q + 1 = ∏ i : Fin t, p i ^ k i` with strictly increasing primes `p i` and `0 < k i`, then there
are `2 ^ t` integers `m ∈ [0, q]` solving `m^2 - m ≡ 0 [ZMOD q + 1]`. -/
theorem card_Icc_mod_sq_sub_self_eq {q t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 - m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card = 2 ^ t := by
  rw [card_Icc_mod_sq_sub_self_eq_primeFactors,
    card_primeFactors_eq_of_strictMono hp hk hstrict hprod]

private theorem card_zmod_sq_eq_primeFactors (N : ℕ) [NeZero N] :
    #{z : ZMod N | z ^ 2 = 0} = ∏ r ∈ N.primeFactors, r ^ (N.factorization r / 2) := by
  have h0 : #{z : ZMod N | z ^ 2 = 0} = #{z : ZMod N | z ^ 2 + ((0 : ℤ) : ZMod N) * z = 0} :=
    congrArg Finset.card (Finset.ext fun z ↦ by simp)
  rw [h0]
  have hprod := Nat.prod_primeFactors_coe_pow_factorization (n := N) (NeZero.ne N)
  have hcop := Nat.pairwise_coprime_pow_primeFactors_factorization (n := N)
  have : ∀ p : N.primeFactors, NeZero ((p : ℕ) ^ N.factorization p) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [card_zmod_quad_eq_prod _ hcop hprod 0]
  have hterm (p : N.primeFactors) :
      #{y : ZMod ((p : ℕ) ^ N.factorization p) |
        y ^ 2 + ((0 : ℤ) : ZMod ((p : ℕ) ^ N.factorization p)) * y = 0} =
          (p : ℕ) ^ (N.factorization p / 2) := by
    have hsub :
        #{y : ZMod ((p : ℕ) ^ N.factorization p) |
          y ^ 2 + ((0 : ℤ) : ZMod ((p : ℕ) ^ N.factorization p)) * y = 0} =
          #{y : ZMod ((p : ℕ) ^ N.factorization p) | y ^ 2 = 0} :=
      congrArg Finset.card (Finset.ext fun y ↦ by simp)
    rw [hsub]
    exact card_zmod_sq_prime_pow (Nat.prime_of_mem_primeFactors p.2)
  simp_rw [hterm]
  exact Finset.prod_coe_sort N.primeFactors fun r ↦ r ^ (N.factorization r / 2)

/-- **Canonical `primeFactors` form of the `m^2 ≡ 0 (mod q + 1)` count**:
for every `q : ℕ` (without parity assumptions), there are
`∏ r ∈ (q + 1).primeFactors, r ^ ((q + 1).factorization r / 2)` integers `m ∈ [0, q]` solving
`m^2 ≡ 0 [ZMOD q + 1]`. -/
theorem card_Icc_mod_sq_eq_primeFactors (q : ℕ) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ r ∈ (q + 1).primeFactors, r ^ ((q + 1).factorization r / 2) := by
  let Pz : ZMod (q + 1) → Prop := fun z ↦ z ^ 2 = 0
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ Pz (m : ZMod (q + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff, Pz]
    intro _
    rw [modEq_zero_iff_zmod_succ_eq_zero]
    push_cast; rfl
  rw [hfilt, card_Icc_zero_filter_eq_zmod q Pz]
  exact card_zmod_sq_eq_primeFactors (q + 1)

/-- **Indexed prime-factorization form of the `m^2 ≡ 0 (mod q + 1)` count**:
holds for all `q : ℕ` (in particular when `q` is even). -/
theorem card_Icc_mod_sq_eq {q t : ℕ} {p k : Fin t → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i) (hstrict : StrictMono p)
    (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ i : Fin t, p i ^ (k i / 2) := by
  rw [card_Icc_mod_sq_eq_primeFactors, prod_primeFactors_half_eq_indexed hp hk hstrict hprod]

private theorem mod_four_eq_three_iff_intModEq (q : ℕ) :
    q % 4 = 3 ↔ (q : ℤ) ≡ -1 [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]; omega

private theorem mod_four_eq_one_iff_intModEq (q : ℕ) :
    q % 4 = 1 ↔ (q : ℤ) ≡ 1 [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]; omega

private theorem sq_add_half_modEq_iff_sq_modEq_of_mod_four_eq_three {q : ℕ}
    (hq : q % 4 = 3) (m : ℤ) :
    m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)] ↔
      m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
  rw [Int.modEq_zero_iff_dvd, Int.modEq_zero_iff_dvd]
  have h4 : (4 : ℤ) ∣ (q : ℤ) + 1 := ⟨((q + 1) / 4 : ℕ), by omega⟩
  have ha : 2 * (((q : ℤ) + 1) / 2) = (q : ℤ) + 1 := by omega
  have h2a : (2 : ℤ) ∣ (((q : ℤ) + 1) / 2) := by omega
  have h2q : (2 : ℤ) ∣ (q : ℤ) + 1 := dvd_trans (by norm_num) h4
  have h2_mul_dvd (hm : (2 : ℤ) ∣ m) : (q : ℤ) + 1 ∣ (((q : ℤ) + 1) / 2) * m := by
    obtain ⟨u, rfl⟩ := hm
    refine ⟨u, ?_⟩
    calc (((q : ℤ) + 1) / 2) * (2 * u) = (2 * (((q : ℤ) + 1) / 2)) * u := by ring
      _ = ((q : ℤ) + 1) * u := by rw [ha]
  constructor
  · intro hsum
    have h2sq : (2 : ℤ) ∣ m ^ 2 :=
      (dvd_add_left (dvd_mul_of_dvd_left h2a m)).mp (dvd_trans h2q hsum)
    exact (dvd_add_left (h2_mul_dvd (Int.prime_two.dvd_of_dvd_pow h2sq))).mp hsum
  · intro hsq
    exact dvd_add hsq (h2_mul_dvd (Int.prime_two.dvd_of_dvd_pow (dvd_trans h2q hsq)))

/-- **Canonical `primeFactors` form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`q % 4 = 3`**: the count equals `∏ r ∈ (q + 1).primeFactors, r ^ ((q + 1).factorization r / 2)`. -/
theorem card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ r ∈ (q + 1).primeFactors, r ^ ((q + 1).factorization r / 2) := by
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m ↦
        m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
    exact fun _ ↦ sq_add_half_modEq_iff_sq_modEq_of_mod_four_eq_three hq m
  rw [hfilt, card_Icc_mod_sq_eq_primeFactors]

/-- **Canonical `primeFactors` form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`(q : ℤ) ≡ -1 [ZMOD 4]`**. -/
theorem card_Icc_mod_sq_add_half_eq_primeFactors_of_intModEq_neg_one {q : ℕ}
    (hq : (q : ℤ) ≡ -1 [ZMOD 4]) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ r ∈ (q + 1).primeFactors, r ^ ((q + 1).factorization r / 2) :=
  card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_three
    ((mod_four_eq_three_iff_intModEq q).mpr hq)

/-- **Indexed prime-factorization form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`q % 4 = 3`**: the count equals `∏ i : Fin t, p i ^ (k i / 2)`. -/
theorem card_Icc_mod_sq_add_half_eq_of_mod_four_eq_three {q t : ℕ} {p k : Fin t → ℕ}
    (hq : q % 4 = 3) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ i : Fin t, p i ^ (k i / 2) := by
  rw [card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_three hq,
    prod_primeFactors_half_eq_indexed hp hk hstrict hprod]

/-- **Indexed prime-factorization form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`(q : ℤ) ≡ -1 [ZMOD 4]`**. -/
theorem card_Icc_mod_sq_add_half_eq_of_intModEq_neg_one {q t : ℕ} {p k : Fin t → ℕ}
    (hq : (q : ℤ) ≡ -1 [ZMOD 4]) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ i : Fin t, p i ^ (k i / 2) :=
  card_Icc_mod_sq_add_half_eq_of_mod_four_eq_three
    ((mod_four_eq_three_iff_intModEq q).mpr hq) hp hk hstrict hprod

private theorem card_zmod_two_sq_add_self : #{y : ZMod 2 | y ^ 2 + y = 0} = 2 := by decide

/-- **Canonical `primeFactors` form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`q % 4 = 1`**: the count equals
`2 * ∏ r ∈ (q + 1).primeFactors.erase 2, r ^ ((q + 1).factorization r / 2)`. -/
theorem card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 * ∏ r ∈ (q + 1).primeFactors.erase 2, r ^ ((q + 1).factorization r / 2) := by
  set a : ℕ := (q + 1) / 2
  have ha_pos : 0 < a := by omega
  have h2a : q + 1 = 2 * a := by omega
  have ha_odd : ¬2 ∣ a := by omega
  have hcop : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr ha_odd
  have hca_eq : (((q : ℤ) + 1) / 2) = (a : ℤ) := by omega
  let Pz : ZMod (q + 1) → Prop := fun z ↦ z ^ 2 + ((a : ℤ) : ZMod (q + 1)) * z = 0
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦
        m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ Pz (m : ZMod (q + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff, Pz]
    intro _
    rw [hca_eq, modEq_zero_iff_zmod_succ_eq_zero]
    push_cast; rfl
  rw [hfilt, card_Icc_zero_filter_eq_zmod q Pz]
  let f : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 2 else a
  have hf_cop : Pairwise (Nat.Coprime on f) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hcop
    · exact hcop.symm
    · contradiction
  have hf_prod : q + 1 = ∏ i : Fin 2, f i := by rw [Fin.prod_univ_two]; exact h2a
  have : ∀ i : Fin 2, NeZero (f i) := fun i ↦ ⟨by
    change (if i.val = 0 then 2 else a) ≠ 0
    by_cases hi : i.val = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]; exact Nat.succ_ne_zero 1
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]; exact ha_pos.ne'⟩
  have : NeZero a := ⟨ha_pos.ne'⟩
  dsimp [Pz]
  rw [card_zmod_quad_eq_prod f hf_cop hf_prod (a : ℤ), Fin.prod_univ_two]
  have h0 : #{y : ZMod 2 | y ^ 2 + ((a : ℤ) : ZMod 2) * y = 0} = 2 := by
    have ha_zmod2 : ((a : ℤ) : ZMod 2) = 1 := by
      have : a % 2 = 1 := by omega
      rw [Int.cast_natCast, ← ZMod.natCast_mod a 2, this]; norm_num
    have hsub : #{y : ZMod 2 | y ^ 2 + ((a : ℤ) : ZMod 2) * y = 0} =
        #{y : ZMod 2 | y ^ 2 + y = 0} := by
      refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ha_zmod2, one_mul]
    rw [hsub]
    exact card_zmod_two_sq_add_self
  have h1 : #{y : ZMod a | y ^ 2 + ((a : ℤ) : ZMod a) * y = 0} =
      ∏ r ∈ a.primeFactors, r ^ (a.factorization r / 2) := by
    have ha_zmoda : ((a : ℤ) : ZMod a) = 0 := by simp
    have hsub : #{y : ZMod a | y ^ 2 + ((a : ℤ) : ZMod a) * y = 0} = #{y : ZMod a | y ^ 2 = 0} := by
      refine congrArg Finset.card (Finset.ext fun y ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ha_zmoda, zero_mul, add_zero]
    rw [hsub]
    exact card_zmod_sq_eq_primeFactors a
  have hprod2 :
      #{y : ZMod (f 0) | y ^ 2 + ((a : ℤ) : ZMod (f 0)) * y = 0} *
        #{y : ZMod (f 1) | y ^ 2 + ((a : ℤ) : ZMod (f 1)) * y = 0} =
      #{y : ZMod 2 | y ^ 2 + ((a : ℤ) : ZMod 2) * y = 0} *
        #{y : ZMod a | y ^ 2 + ((a : ℤ) : ZMod a) * y = 0} := rfl
  rw [hprod2, h0, h1]
  congr 1
  have hpf : (q + 1).primeFactors.erase 2 = a.primeFactors := by
    rw [h2a, Nat.Coprime.primeFactors_mul hcop, Nat.prime_two.primeFactors,
      Finset.singleton_union, Finset.erase_insert]
    exact fun hmem ↦ ha_odd (Nat.dvd_of_mem_primeFactors hmem)
  rw [hpf]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr2 : r ≠ 2 := fun h ↦ ha_odd (h ▸ Nat.dvd_of_mem_primeFactors hr)
  rw [h2a, Nat.factorization_mul (by norm_num) ha_pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ (hr2 h.symm).elim, zero_add]

/-- **Canonical `primeFactors` form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`(q : ℤ) ≡ 1 [ZMOD 4]`**. -/
theorem card_Icc_mod_sq_add_half_eq_primeFactors_of_intModEq_one {q : ℕ}
    (hq : (q : ℤ) ≡ 1 [ZMOD 4]) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 * ∏ r ∈ (q + 1).primeFactors.erase 2, r ^ ((q + 1).factorization r / 2) :=
  card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_one
    ((mod_four_eq_one_iff_intModEq q).mpr hq)

/-- If `q % 4 = 1`, then `2 ∣ q + 1`. -/
theorem two_dvd_add_one_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) : 2 ∣ q + 1 := by omega

/-- If `(q : ℤ) ≡ 1 [ZMOD 4]`, then `2 ∣ q + 1`. -/
theorem two_dvd_add_one_of_intModEq_one {q : ℕ} (hq : (q : ℤ) ≡ 1 [ZMOD 4]) : 2 ∣ q + 1 :=
  two_dvd_add_one_of_mod_four_eq_one ((mod_four_eq_one_iff_intModEq q).mpr hq)

/-- **Indexed prime-factorization form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`q % 4 = 1`**: since `2 ∣ q + 1`, `0 < t` and `p ⟨0, ht⟩ = 2`, and the count equals
`2 * ∏ i ∈ Finset.univ.erase ⟨0, ht⟩, p i ^ (k i / 2)`. -/
theorem card_Icc_mod_sq_add_half_eq_of_mod_four_eq_one {q t : ℕ} {p k : Fin t → ℕ}
    (hq : q % 4 = 1) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 * ∏ i ∈ Finset.univ.erase
        ⟨0, pos_of_even_factorization (two_dvd_add_one_of_mod_four_eq_one hq) hprod⟩,
        p i ^ (k i / 2) := by
  rw [card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_one hq,
    prod_primeFactors_erase_two_eq_indexed (two_dvd_add_one_of_mod_four_eq_one hq)
      hp hk hstrict hprod]

/-- **Indexed prime-factorization form for `m^2 + ((q + 1) / 2) * m ≡ 0 (mod q + 1)` when
`(q : ℤ) ≡ 1 [ZMOD 4]`**. -/
theorem card_Icc_mod_sq_add_half_eq_of_intModEq_one {q t : ℕ} {p k : Fin t → ℕ}
    (hq : (q : ℤ) ≡ 1 [ZMOD 4]) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 * ∏ i ∈ Finset.univ.erase
        ⟨0, pos_of_even_factorization (two_dvd_add_one_of_intModEq_one hq) hprod⟩,
        p i ^ (k i / 2) :=
  card_Icc_mod_sq_add_half_eq_of_mod_four_eq_one
    ((mod_four_eq_one_iff_intModEq q).mpr hq) hp hk hstrict hprod

/-! ### Generator point count, displayed admissible count, and endpoint discrepancy -/

/-- The number of projective points `(q ^ r - 1) / (q - 1)` in a generator of
$\mathcal{Q}^-(2r+1, q)$. -/
def generatorPointCard (q r : ℕ) : ℕ :=
  (q ^ r - 1) / (q - 1)

/-- Definitional unfolding lemma for `generatorPointCard`. -/
theorem generatorPointCard_def (q r : ℕ) :
    generatorPointCard q r = (q ^ r - 1) / (q - 1) :=
  rfl

/-- Multiplication identity `(q - 1) * generatorPointCard q r = q ^ r - 1` for `2 ≤ q`. -/
theorem mul_generatorPointCard {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    (q - 1) * generatorPointCard q r = q ^ r - 1 := by
  have hsum : (q - 1) * (∑ i ∈ Finset.range r, q ^ i) = q ^ r - 1 := by
    rw [mul_comm]
    exact geom_sum_mul_of_one_le (by omega) r
  rw [generatorPointCard, Nat.mul_div_cancel']
  exact ⟨∑ i ∈ Finset.range r, q ^ i, hsum.symm⟩

/-- Geometric-sum formula for `generatorPointCard` when `2 ≤ q`. -/
theorem generatorPointCard_eq_sum_range {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    generatorPointCard q r = ∑ i ∈ Finset.range r, q ^ i := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
  rw [mul_generatorPointCard hq, mul_comm]
  exact (geom_sum_mul_of_one_le (by omega) r).symm

/-- Geometric-sum decomposition of `generatorPointCard` when `r` is odd and `2 ≤ q`:
`(q ^ r - 1) / (q - 1) = (q + 1) * (q ^ (r - 2) + ... + q) + 1`. -/
theorem generatorPointCard_of_odd {q r : ℕ} (hq : 2 ≤ q) (hr : Odd r) :
    generatorPointCard q r =
      (q + 1) * (∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)) + 1 := by
  rw [generatorPointCard_eq_sum_range hq]
  obtain ⟨k, rfl⟩ := hr
  suffices h : ∀ m : ℕ,
      ∑ i ∈ Finset.range (2 * m + 1), q ^ i =
        (q + 1) * (∑ j ∈ Finset.range m, q ^ (2 * j + 1)) + 1 by
    have hk : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hk]; exact h k
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Geometric-sum decomposition of `generatorPointCard` when `r` is even and `2 ≤ q`:
`(q ^ r - 1) / (q - 1) = (q + 1) * (q ^ (r - 2) + ... + q ^ 2 + 1)`. -/
theorem generatorPointCard_of_even {q r : ℕ} (hq : 2 ≤ q) (hr : Even r) :
    generatorPointCard q r = (q + 1) * ∑ j ∈ Finset.range (r / 2), q ^ (2 * j) := by
  rw [generatorPointCard_eq_sum_range hq]
  obtain ⟨k, rfl⟩ := hr
  suffices h : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + m), q ^ i = (q + 1) * ∑ j ∈ Finset.range m, q ^ (2 * j) by
    have hk : (k + k) / 2 = k := by omega
    rw [hk]; exact h k
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1) + (m + 1) = (m + m) + 2 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Positivity of `generatorPointCard q r` for `2 ≤ q` and `1 ≤ r`. -/
theorem generatorPointCard_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    0 < generatorPointCard q r := by
  rw [generatorPointCard_eq_sum_range hq]
  exact lt_of_lt_of_le (by norm_num : 0 < q ^ 0)
    (Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hr))

/-- The trivial all-points ovoid value `m = generatorPointCard q r` satisfies the modular equality
modulo `q + 1` for all `2 ≤ q`. -/
theorem ellipticModularPoly_generatorPointCard_modEq {q r : ℕ} (hq : 2 ≤ q) :
    ellipticModularPoly r q (generatorPointCard q r) ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
  by_cases hro : Odd r
  · have hcong : ((generatorPointCard q r : ℕ) : ℤ) ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
      rw [generatorPointCard_of_odd hq hro, Int.modEq_iff_dvd]
      push_cast
      exact ⟨-(∑ j ∈ Finset.range ((r - 1) / 2), (q : ℤ) ^ (2 * j + 1)), by ring⟩
    calc ellipticModularPoly r q (generatorPointCard q r)
        ≡ ellipticModularPoly r q 1 [ZMOD ((q : ℤ) + 1)] :=
          ellipticModularPoly_modEq_of_modEq hcong
      _ = 0 := by simp [ellipticModularPoly_of_odd hro]
  · have hre : Even r := Nat.not_odd_iff_even.mp hro
    have hcong : ((generatorPointCard q r : ℕ) : ℤ) ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
      rw [generatorPointCard_of_even hq hre, Int.modEq_iff_dvd]
      push_cast
      exact ⟨-(∑ j ∈ Finset.range (r / 2), (q : ℤ) ^ (2 * j)), by ring⟩
    calc ellipticModularPoly r q (generatorPointCard q r)
        ≡ ellipticModularPoly r q 0 [ZMOD ((q : ℤ) + 1)] :=
          ellipticModularPoly_modEq_of_modEq hcong
      _ = 0 := ellipticModularPoly_zero r q

/-- Explicit `(q ^ r - 1) / (q - 1)` form of `ellipticModularPoly_generatorPointCard_modEq`. -/
theorem ellipticModularPoly_geomSum_modEq {q r : ℕ} (hq : 2 ≤ q) :
    ellipticModularPoly r q (((q ^ r - 1) / (q - 1) : ℕ) : ℤ) ≡ 0 [ZMOD ((q : ℤ) + 1)] :=
  ellipticModularPoly_generatorPointCard_modEq hq

/-- The three-branch expression displayed in the source paper for the number of admissible
values of `m` for an `m`-ovoid of $\mathcal{Q}^-(2r+1, q)$. -/
def paperDisplayedAdmissibleCount (q r : ℕ) : ℕ :=
  if Odd r then
    2 ^ (q + 1).primeFactors.card * (∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)) + 1
  else if q % 4 ≠ 1 then
    (∏ p ∈ (q + 1).primeFactors, p ^ ((q + 1).factorization p / 2)) *
      (∑ j ∈ Finset.range (r / 2), q ^ (2 * j))
  else
    (2 * ∏ p ∈ (q + 1).primeFactors.erase 2, p ^ ((q + 1).factorization p / 2)) *
      (∑ j ∈ Finset.range (r / 2), q ^ (2 * j))

/-- Definitional unfolding lemma for `paperDisplayedAdmissibleCount`. -/
theorem paperDisplayedAdmissibleCount_def (q r : ℕ) :
    paperDisplayedAdmissibleCount q r =
      if Odd r then
        2 ^ (q + 1).primeFactors.card * (∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)) + 1
      else if q % 4 ≠ 1 then
        (∏ p ∈ (q + 1).primeFactors, p ^ ((q + 1).factorization p / 2)) *
          (∑ j ∈ Finset.range (r / 2), q ^ (2 * j))
      else
        (2 * ∏ p ∈ (q + 1).primeFactors.erase 2, p ^ ((q + 1).factorization p / 2)) *
          (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) :=
  rfl

/-- Evaluation of `paperDisplayedAdmissibleCount` when `r` is odd. -/
@[simp, grind =]
theorem paperDisplayedAdmissibleCount_of_odd {q r : ℕ} (hr : Odd r) :
    paperDisplayedAdmissibleCount q r =
      2 ^ (q + 1).primeFactors.card * (∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)) + 1 := by
  simp [paperDisplayedAdmissibleCount, hr]

/-- Evaluation of `paperDisplayedAdmissibleCount` when `r` is even and `q % 4 ≠ 1`. -/
@[simp, grind =]
theorem paperDisplayedAdmissibleCount_of_even_of_mod_four_ne_one {q r : ℕ}
    (hr : Even r) (hq : q % 4 ≠ 1) :
    paperDisplayedAdmissibleCount q r =
      (∏ p ∈ (q + 1).primeFactors, p ^ ((q + 1).factorization p / 2)) *
        (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) := by
  simp [paperDisplayedAdmissibleCount, Nat.not_odd_iff_even.mpr hr, hq]

/-- Evaluation of `paperDisplayedAdmissibleCount` when `r` is even and `q % 4 = 1`. -/
@[simp, grind =]
theorem paperDisplayedAdmissibleCount_of_even_of_mod_four_eq_one {q r : ℕ}
    (hr : Even r) (hq : q % 4 = 1) :
    paperDisplayedAdmissibleCount q r =
      (2 * ∏ p ∈ (q + 1).primeFactors.erase 2, p ^ ((q + 1).factorization p / 2)) *
        (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) := by
  simp [paperDisplayedAdmissibleCount, Nat.not_odd_iff_even.mpr hr, hq]

/-- Indexed prime-factorization form of `paperDisplayedAdmissibleCount` when `r` is odd. -/
theorem paperDisplayedAdmissibleCount_eq_of_odd {q r t : ℕ} {p k : Fin t → ℕ}
    (hr : Odd r) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    paperDisplayedAdmissibleCount q r =
      2 ^ t * (∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)) + 1 := by
  rw [paperDisplayedAdmissibleCount_of_odd hr,
    card_primeFactors_eq_of_strictMono hp hk hstrict hprod]

/-- Indexed prime-factorization form of `paperDisplayedAdmissibleCount` when `r` is even and
`q % 4 ≠ 1`. -/
theorem paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_ne_one {q r t : ℕ} {p k : Fin t → ℕ}
    (hr : Even r) (hq : q % 4 ≠ 1) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    paperDisplayedAdmissibleCount q r =
      (∏ i : Fin t, p i ^ (k i / 2)) * (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) := by
  rw [paperDisplayedAdmissibleCount_of_even_of_mod_four_ne_one hr hq,
    prod_primeFactors_half_eq_indexed hp hk hstrict hprod]

/-- Indexed prime-factorization form of `paperDisplayedAdmissibleCount` when `r` is even and
`q % 4 = 1`. -/
theorem paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_eq_one {q r t : ℕ} {p k : Fin t → ℕ}
    (hr : Even r) (hq : q % 4 = 1) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    paperDisplayedAdmissibleCount q r =
      (2 * ∏ i ∈ Finset.univ.erase
        ⟨0, pos_of_even_factorization (two_dvd_add_one_of_mod_four_eq_one hq) hprod⟩,
        p i ^ (k i / 2)) * (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) := by
  rw [paperDisplayedAdmissibleCount_of_even_of_mod_four_eq_one hr hq,
    prod_primeFactors_erase_two_eq_indexed (two_dvd_add_one_of_mod_four_eq_one hq)
      hp hk hstrict hprod]

/-- Indexed prime-factorization form of `paperDisplayedAdmissibleCount` when `r` is even and
`¬(q : ℤ) ≡ 1 [ZMOD 4]`. -/
theorem paperDisplayedAdmissibleCount_eq_of_even_of_not_intModEq_one {q r t : ℕ} {p k : Fin t → ℕ}
    (hr : Even r) (hq : ¬(q : ℤ) ≡ 1 [ZMOD 4]) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    paperDisplayedAdmissibleCount q r =
      (∏ i : Fin t, p i ^ (k i / 2)) * (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) :=
  paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_ne_one hr
    (fun h ↦ hq ((mod_four_eq_one_iff_intModEq q).mp h)) hp hk hstrict hprod

/-- Indexed prime-factorization form of `paperDisplayedAdmissibleCount` when `r` is even and
`(q : ℤ) ≡ 1 [ZMOD 4]`. -/
theorem paperDisplayedAdmissibleCount_eq_of_even_of_intModEq_one {q r t : ℕ} {p k : Fin t → ℕ}
    (hr : Even r) (hq : (q : ℤ) ≡ 1 [ZMOD 4]) (hp : ∀ i, Nat.Prime (p i)) (hk : ∀ i, 0 < k i)
    (hstrict : StrictMono p) (hprod : q + 1 = ∏ i : Fin t, p i ^ k i) :
    paperDisplayedAdmissibleCount q r =
      (2 * ∏ i ∈ Finset.univ.erase
        ⟨0, pos_of_even_factorization (two_dvd_add_one_of_intModEq_one hq) hprod⟩,
        p i ^ (k i / 2)) * (∑ j ∈ Finset.range (r / 2), q ^ (2 * j)) :=
  paperDisplayedAdmissibleCount_eq_of_even_of_mod_four_eq_one hr
    ((mod_four_eq_one_iff_intModEq q).mpr hq) hp hk hstrict hprod

/-- Lower bound `1 ≤ paperDisplayedAdmissibleCount q r` for `1 ≤ r` (preventing `ℕ`-truncation
in `paperDisplayedAdmissibleCount q r - 1`). -/
theorem one_le_paperDisplayedAdmissibleCount {q r : ℕ} (hr : 1 ≤ r) :
    1 ≤ paperDisplayedAdmissibleCount q r := by
  by_cases hro : Odd r
  · rw [paperDisplayedAdmissibleCount_of_odd hro]; omega
  · obtain ⟨k, rfl⟩ : Even r := Nat.not_odd_iff_even.mp hro
    have hsum : 1 ≤ ∑ j ∈ Finset.range ((k + k) / 2), q ^ (2 * j) :=
      le_trans (by simp : 1 ≤ q ^ (2 * 0))
        (Finset.single_le_sum (f := fun j ↦ q ^ (2 * j)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega)))
    have hprod_ge (s : Finset ℕ) (hs : s ⊆ (q + 1).primeFactors) :
        1 ≤ ∏ r ∈ s, r ^ ((q + 1).factorization r / 2) :=
      Finset.one_le_prod fun r hr_mem ↦
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hs hr_mem)).pos
    by_cases hq : q % 4 = 1
    · rw [paperDisplayedAdmissibleCount_of_even_of_mod_four_eq_one ⟨k, rfl⟩ hq]
      have h1 := hprod_ge ((q + 1).primeFactors.erase 2) (Finset.erase_subset _ _)
      nlinarith
    · rw [paperDisplayedAdmissibleCount_of_even_of_mod_four_ne_one ⟨k, rfl⟩ hq]
      have h1 := hprod_ge (q + 1).primeFactors Finset.Subset.rfl
      nlinarith

private theorem card_Ico_mul_periodic (r q B : ℕ) :
    ((Finset.Ico (0 : ℤ) (((q + 1) * B : ℕ) : ℤ)).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      B * ((Finset.Icc (0 : ℤ) q).filter fun m ↦
        ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card := by
  classical
  let P : ℤ → Prop := fun m ↦ ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]
  have hsum := ZMod.sum_Ico_mul (n := q + 1) 0 (B : ℤ) (fun m ↦ if P m then (1 : ℕ) else 0)
  have hrhs :
      ∑ k ∈ Finset.Ico ((↑(q + 1) : ℤ) * 0) ((↑(q + 1) : ℤ) * (B : ℤ)),
        (if P k then (1 : ℕ) else 0) =
        ((Finset.Ico (0 : ℤ) (((q + 1) * B : ℕ) : ℤ)).filter P).card := by
    have hcast : ((↑(q + 1) : ℤ) * (B : ℤ)) = (((q + 1) * B : ℕ) : ℤ) := by push_cast; ring
    rw [mul_zero, hcast, Finset.sum_boole, Nat.cast_id]
  have hper (a : ZMod (q + 1)) (z : ℤ) :
      P ((a.val : ℤ) + ((q + 1 : ℕ) : ℤ) * z) ↔ P (a.val : ℤ) := by
    have hmod := ellipticModularPoly_add_mul_modEq r q (a.val : ℤ) z
    have hshift : (a.val : ℤ) + ((q + 1 : ℕ) : ℤ) * z = (a.val : ℤ) + z * ((q : ℤ) + 1) := by
      push_cast; ring
    change ellipticModularPoly r q ((a.val : ℤ) + ((q + 1 : ℕ) : ℤ) * z) ≡ 0 [ZMOD ((q : ℤ) + 1)] ↔
      ellipticModularPoly r q (a.val : ℤ) ≡ 0 [ZMOD ((q : ℤ) + 1)]
    rw [hshift]
    exact ⟨fun h ↦ hmod.symm.trans h, fun h ↦ hmod.trans h⟩
  have hzmod_card :
      ∑ a : ZMod (q + 1), (if P (a.val : ℤ) then (1 : ℕ) else 0) =
        ((Finset.Icc (0 : ℤ) q).filter P).card := by
    let Q : ZMod (q + 1) → Prop := fun z ↦ P (z.val : ℤ)
    have hQ : ((Finset.Icc (0 : ℤ) q).filter P).card =
        ((Finset.Icc (0 : ℤ) q).filter fun m : ℤ ↦ Q (m : ZMod (q + 1))).card := by
      refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff, Q]
      intro hm
      lift m to ℕ using hm.1
      have hm_lt : m < q + 1 := by omega
      have hval : (((m : ℤ) : ZMod (q + 1)).val : ℤ) = (m : ℤ) := by
        rw [Int.cast_natCast, ZMod.val_natCast_of_lt hm_lt]
      rw [hval]
    rw [hQ, card_Icc_zero_filter_eq_zmod q Q, Finset.card_filter]
  rw [hrhs] at hsum
  rw [← hsum]
  have hinner :
      ∀ z ∈ Finset.Ico (0 : ℤ) (B : ℤ),
        ∑ a : ZMod (q + 1), (if P ((a.val : ℤ) + ((q + 1 : ℕ) : ℤ) * z) then (1 : ℕ) else 0) =
          ((Finset.Icc (0 : ℤ) q).filter P).card := fun z _ ↦ by
    simp_rw [hper _ z]; exact hzmod_card
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Int.card_Ico, sub_zero,
    Int.toNat_natCast, smul_eq_mul]

private theorem card_Icc_zero_ellipticModularPoly_eq_of_odd {q r : ℕ} (hr : Odd r) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 ^ (q + 1).primeFactors.card := by
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m ↦
        ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 - m ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
    ext m; simp [ellipticModularPoly_of_odd hr]
  rw [hfilt, card_Icc_mod_sq_sub_self_eq_primeFactors]

private theorem card_Icc_zero_ellipticModularPoly_eq_of_even_of_mod_four_ne_one {q r : ℕ}
    (hr : Even r) (hq : q % 4 ≠ 1) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      ∏ p ∈ (q + 1).primeFactors, p ^ ((q + 1).factorization p / 2) := by
  by_cases hqe : Even q
  · have hfilt :
        ((Finset.Icc (0 : ℤ) q).filter fun m ↦
          ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
          (Finset.Icc (0 : ℤ) q).filter fun m ↦ m ^ 2 ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
      ext m; simp [ellipticModularPoly_of_even_of_even hr hqe]
    rw [hfilt, card_Icc_mod_sq_eq_primeFactors]
  · have hqo : Odd q := Nat.not_even_iff_odd.mp hqe
    have hq3 : q % 4 = 3 := by have := Nat.odd_iff.mp hqo; omega
    have hfilt :
        ((Finset.Icc (0 : ℤ) q).filter fun m ↦
          ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
          (Finset.Icc (0 : ℤ) q).filter fun m ↦
            m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
      ext m; simp [ellipticModularPoly_of_even_of_odd hr hqo]
    rw [hfilt, card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_three hq3]

private theorem card_Icc_zero_ellipticModularPoly_eq_of_even_of_mod_four_eq_one {q r : ℕ}
    (hr : Even r) (hq : q % 4 = 1) :
    ((Finset.Icc (0 : ℤ) q).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      2 * ∏ p ∈ (q + 1).primeFactors.erase 2, p ^ ((q + 1).factorization p / 2) := by
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have hfilt :
      ((Finset.Icc (0 : ℤ) q).filter fun m ↦
        ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]) =
        (Finset.Icc (0 : ℤ) q).filter fun m ↦
          m ^ 2 + (((q : ℤ) + 1) / 2) * m ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
    ext m; simp [ellipticModularPoly_of_even_of_odd hr hqo]
  rw [hfilt, card_Icc_mod_sq_add_half_eq_primeFactors_of_mod_four_eq_one hq]

/-- **Half-open interval admissible-$m$ count**: for `2 ≤ q`, the number of integers
`m` in `[0, generatorPointCard q r)` satisfying `ellipticModularPoly r q m ≡ 0 [ZMOD q + 1]` equals
`paperDisplayedAdmissibleCount q r`. -/
theorem card_Ico_ellipticModularPoly_modEq_zero {q r : ℕ} (hq : 2 ≤ q) :
    ((Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      paperDisplayedAdmissibleCount q r := by
  classical
  let P : ℤ → Prop := fun m ↦ ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]
  by_cases hro : Odd r
  · set B : ℕ := ∑ j ∈ Finset.range ((r - 1) / 2), q ^ (2 * j + 1)
    have hG : (generatorPointCard q r : ℤ) = (((q + 1) * B : ℕ) : ℤ) + 1 := by
      exact_mod_cast generatorPointCard_of_odd hq hro
    have hsat : P (((q + 1) * B : ℕ) : ℤ) := by
      have hcong : (((q + 1) * B : ℕ) : ℤ) ≡ 0 [ZMOD ((q : ℤ) + 1)] := by
        rw [Int.modEq_zero_iff_dvd]; push_cast; exact ⟨B, by ring⟩
      exact (ellipticModularPoly_modEq_of_modEq hcong).trans (ellipticModularPoly_zero_modEq r q)
    have hset : (Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter P =
        insert (((q + 1) * B : ℕ) : ℤ)
          ((Finset.Ico (0 : ℤ) (((q + 1) * B : ℕ) : ℤ)).filter P) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      exact ⟨fun ⟨⟨hx0, hxb⟩, hPx⟩ ↦ by
        rcases eq_or_lt_of_le (by omega : x ≤ (((q + 1) * B : ℕ) : ℤ)) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hx0, hlt⟩, hPx⟩,
        by rintro (rfl | ⟨⟨hx0, hlt⟩, hPx⟩)
           · exact ⟨⟨by omega, by omega⟩, hsat⟩
           · exact ⟨⟨hx0, by omega⟩, hPx⟩⟩
    have hnot : (((q + 1) * B : ℕ) : ℤ) ∉
        (Finset.Ico (0 : ℤ) (((q + 1) * B : ℕ) : ℤ)).filter P := fun h ↦ by
      have := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1; omega
    rw [hset, Finset.card_insert_of_notMem hnot, card_Ico_mul_periodic,
      card_Icc_zero_ellipticModularPoly_eq_of_odd hro, paperDisplayedAdmissibleCount_of_odd hro]
    ring
  · have hre : Even r := Nat.not_odd_iff_even.mp hro
    set B : ℕ := ∑ j ∈ Finset.range (r / 2), q ^ (2 * j)
    have hG : (generatorPointCard q r : ℤ) = (((q + 1) * B : ℕ) : ℤ) := by
      exact_mod_cast generatorPointCard_of_even hq hre
    rw [hG, card_Ico_mul_periodic]
    by_cases hq4 : q % 4 = 1
    · rw [card_Icc_zero_ellipticModularPoly_eq_of_even_of_mod_four_eq_one hre hq4,
        paperDisplayedAdmissibleCount_of_even_of_mod_four_eq_one hre hq4, mul_comm]
    · rw [card_Icc_zero_ellipticModularPoly_eq_of_even_of_mod_four_ne_one hre hq4,
        paperDisplayedAdmissibleCount_of_even_of_mod_four_ne_one hre hq4, mul_comm]

/-- **Closed interval admissible-$m$ count**: for `2 ≤ q`, the number of integers
`m` in `[0, generatorPointCard q r]` (including both trivial ovoid values `m = 0` and
`m = generatorPointCard q r`) satisfying `ellipticModularPoly r q m ≡ 0 [ZMOD q + 1]` equals
`paperDisplayedAdmissibleCount q r + 1`. -/
theorem card_Icc_ellipticModularPoly_modEq_zero {q r : ℕ} (hq : 2 ≤ q) :
    ((Finset.Icc (0 : ℤ) (generatorPointCard q r)).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      paperDisplayedAdmissibleCount q r + 1 := by
  classical
  let P : ℤ → Prop := fun m ↦ ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]
  have hsat : P (generatorPointCard q r : ℤ) := ellipticModularPoly_generatorPointCard_modEq hq
  have hset : (Finset.Icc (0 : ℤ) (generatorPointCard q r)).filter P =
      insert (generatorPointCard q r : ℤ)
        ((Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter P) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    exact ⟨fun ⟨⟨hx0, hxb⟩, hPx⟩ ↦ by
      rcases eq_or_lt_of_le hxb with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hx0, hlt⟩, hPx⟩,
      by rintro (rfl | ⟨⟨hx0, hlt⟩, hPx⟩)
         · exact ⟨⟨by omega, le_rfl⟩, hsat⟩
         · exact ⟨⟨hx0, hlt.le⟩, hPx⟩⟩
  have hnot : (generatorPointCard q r : ℤ) ∉
      (Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter P := fun h ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1; omega
  rw [hset, Finset.card_insert_of_notMem hnot, card_Ico_ellipticModularPoly_modEq_zero hq]

/-- **Non-trivial admissible-$m$ count**: for `2 ≤ q` and `1 ≤ r`, the number of integers `m` in
`[1, generatorPointCard q r)` satisfying `ellipticModularPoly r q m ≡ 0 [ZMOD q + 1]` equals
`paperDisplayedAdmissibleCount q r - 1`. -/
theorem card_Ico_one_ellipticModularPoly_modEq_zero {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ((Finset.Ico (1 : ℤ) (generatorPointCard q r)).filter fun m ↦
      ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]).card =
      paperDisplayedAdmissibleCount q r - 1 := by
  classical
  let P : ℤ → Prop := fun m ↦ ellipticModularPoly r q m ≡ 0 [ZMOD ((q : ℤ) + 1)]
  have hpos : (0 : ℤ) < (generatorPointCard q r : ℤ) := by
    exact_mod_cast generatorPointCard_pos hq hr
  have hsat : P 0 := ellipticModularPoly_zero_modEq r q
  have hset : (Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter P =
      insert (0 : ℤ) ((Finset.Ico (1 : ℤ) (generatorPointCard q r)).filter P) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    exact ⟨fun ⟨⟨hx0, hxb⟩, hPx⟩ ↦ by
      rcases eq_or_lt_of_le hx0 with h0 | hlt
      · exact Or.inl h0.symm
      · exact Or.inr ⟨⟨by omega, hxb⟩, hPx⟩,
      by rintro (rfl | ⟨⟨hx1, hlt⟩, hPx⟩)
         · exact ⟨⟨le_rfl, hpos⟩, hsat⟩
         · exact ⟨⟨by omega, hlt⟩, hPx⟩⟩
  have hnot : (0 : ℤ) ∉ (Finset.Ico (1 : ℤ) (generatorPointCard q r)).filter P := fun h ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1; omega
  have hcard : ((Finset.Ico (0 : ℤ) (generatorPointCard q r)).filter P).card =
      paperDisplayedAdmissibleCount q r :=
    card_Ico_ellipticModularPoly_modEq_zero hq
  rw [hset, Finset.card_insert_of_notMem hnot] at hcard
  exact Nat.eq_sub_of_add_eq hcard

/-- Concrete endpoint discrepancy witness for $\mathcal{Q}^-(7, 2)$ (`q = 2, r = 3`):
`generatorPointCard 2 3 = 7` and `paperDisplayedAdmissibleCount 2 3 = 5`, whereas the closed range
`0 ≤ m ≤ 7` contains `6` solutions and the non-trivial range `1 ≤ m < 7` contains `4` solutions. -/
theorem admissible_count_discrepancy_q2_r3 :
    generatorPointCard 2 3 = 7 ∧
    paperDisplayedAdmissibleCount 2 3 = 5 ∧
    ((Finset.Icc (0 : ℤ) 7).filter fun m ↦
      ellipticModularPoly 3 2 m ≡ 0 [ZMOD 3]).card = 6 ∧
    ((Finset.Ico (1 : ℤ) 7).filter fun m ↦
      ellipticModularPoly 3 2 m ≡ 0 [ZMOD 3]).card = 4 := by
  have hG : generatorPointCard 2 3 = 7 := by decide
  have hdisp : paperDisplayedAdmissibleCount 2 3 = 5 := by
    rw [paperDisplayedAdmissibleCount_of_odd (by decide : Odd 3)]
    have hpf : (2 + 1 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
    simp [hpf]
  have hIcc := card_Icc_ellipticModularPoly_modEq_zero (q := 2) (r := 3) (by decide)
  have hIco := card_Ico_one_ellipticModularPoly_modEq_zero (q := 2) (r := 3) (by decide) (by decide)
  rw [hG, hdisp] at hIcc hIco
  exact ⟨hG, hdisp, hIcc, hIco⟩

/-- Concrete endpoint discrepancy witness for $\mathcal{Q}^-(5, 3)$ (`q = 3, r = 2`):
`generatorPointCard 3 2 = 4` and `paperDisplayedAdmissibleCount 3 2 = 2`, whereas the closed range
`0 ≤ m ≤ 4` contains `3` solutions and the non-trivial range `1 ≤ m < 4` contains `1` solution. -/
theorem admissible_count_discrepancy_q3_r2 :
    generatorPointCard 3 2 = 4 ∧
    paperDisplayedAdmissibleCount 3 2 = 2 ∧
    ((Finset.Icc (0 : ℤ) 4).filter fun m ↦
      ellipticModularPoly 2 3 m ≡ 0 [ZMOD 4]).card = 3 ∧
    ((Finset.Ico (1 : ℤ) 4).filter fun m ↦
      ellipticModularPoly 2 3 m ≡ 0 [ZMOD 4]).card = 1 := by
  have hG : generatorPointCard 3 2 = 4 := by decide
  have hdisp : paperDisplayedAdmissibleCount 3 2 = 2 := by
    rw [paperDisplayedAdmissibleCount_of_even_of_mod_four_ne_one (by decide : Even 2) (by decide)]
    have h4 : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
    have hpf : (3 + 1 : ℕ).primeFactors = {2} := by
      rw [h4]; exact Nat.primeFactors_prime_pow (by decide) Nat.prime_two
    have hfac : (3 + 1 : ℕ).factorization 2 = 2 := by
      rw [h4, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
        smul_eq_mul, mul_one]
    simp [hpf, hfac]
  have hIcc := card_Icc_ellipticModularPoly_modEq_zero (q := 3) (r := 2) (by decide)
  have hIco := card_Ico_one_ellipticModularPoly_modEq_zero (q := 3) (r := 2) (by decide) (by decide)
  rw [hG, hdisp] at hIcc hIco
  exact ⟨hG, hdisp, hIcc, hIco⟩

end Papers.arxiv_2111_07350
