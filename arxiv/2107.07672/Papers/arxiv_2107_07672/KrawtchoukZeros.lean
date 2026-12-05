module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Andrii Riazanov,
   "Linear Programming Bounds for Almost-Balanced Binary Codes", arXiv:2107.07672 (v1),
   https://arxiv.org/abs/2107.07672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07672.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Roots of Binary Krawtchouk Polynomials and Samorodnitsky's Sum Bound

This module develops the real root theory of binary Krawtchouk polynomials $K_d(x)$ and
establishes the polynomial inequality required in Section 4 (`lem:bal_Samor` and `thm:bal_Samor`)
of Venkatesan Guruswami and Andrii Riazanov, *"Linear Programming Bounds for Almost-Balanced
Binary Codes"* (`arXiv:2107.07672v1`):

1. **Discrete binomial inner product**:
   - `krawtchoukInner n p q = ∑ x=0^n \binom{n}{x} p(x) q(x)` and orthogonality of
     `krawtchoukPoly n s`.
2. **Simple real zeros in $(0, n)$ and strict interlacing**:
   - `exists_strictMono_interlacing_roots_krawtchoukPoly`: for $1 \le d \le n$, $K_d(x)$ has $d$
     simple real roots $0 < r_0 < r_1 < \dots < r_{d-1} < n$ that strictly interlace the $d - 1$
     real roots of $K_{d-1}(x)$.
3. **Smallest root $x_d$ and non-asymptotic MRRW lower bound**:
   - `krawtchoukSmallestRoot n d` ($x_d$), positivity of $K_d(x)$ for $x < x_d$, upper bound
     $x_d < n / 2$ for $2 \le d \le n$, and non-asymptotic lower bound
     $x_d \ge \frac{n}{2} - \sqrt{(d - 1)(n - d + 2)}$ for $2 \le d \le n / 2$.
4. **Pascal identities and Samorodnitsky's polynomial inequality**:
   - Strict monotonicity $x_d^{(n)} < x_d^{(n+1)}$ and the polynomial bound
     $2 \varepsilon \left(\sum_{k=0}^{d-1} K_k(s) - d K_d(s)\right) \le 1$ for even $d$ with
     $2 \le d \le n / 2$ and all $0 \le s \le n$.

## Main declarations

- `krawtchoukInner`, `krawtchoukInner_krawtchoukPoly_eq`
- `exists_strictMono_interlacing_roots_krawtchoukPoly`
- `krawtchoukSmallestRoot`, `krawtchoukSmallestRoot_pos`, `krawtchoukSmallestRoot_lt_n`,
  `eval_krawtchoukSmallestRoot`, `krawtchoukSmallestRoot_le_of_eval_eq_zero`,
  `krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot`, `krawtchoukSmallestRoot_lt_half`,
  `krawtchoukSmallestRoot_ge_mrrw_lower`
- `krawtchoukPoly_succ_n_succ`, `krawtchoukPoly_succ_n_succ_eval_add_one`,
  `krawtchoukSmallestRoot_lt_succ_n`, `samorodnitskyEps`, `samorodnitsky_krawtchouk_sum_bound`
-/

@[expose] public section

namespace Papers.arxiv_2107_07672

open Finset Filter Polynomial Set TauCeti
open scoped Topology

/-! ### 1. Discrete Binomial Inner Product and Orthogonality -/

section DiscreteInnerProduct

/-- The discrete binomial inner product
$\langle p, q \rangle_n = \sum_{x=0}^n \binom{n}{x} p(x) q(x)$ on univariate real polynomials. -/
noncomputable def krawtchoukInner (n : ℕ) (p q : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p.eval (x : ℝ) * q.eval (x : ℝ)

/-- Definitional expansion of `krawtchoukInner`. -/
theorem krawtchoukInner_def (n : ℕ) (p q : ℝ[X]) :
    krawtchoukInner n p q =
      ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p.eval (x : ℝ) * q.eval (x : ℝ) :=
  rfl

/-- Symmetry of `krawtchoukInner`. -/
theorem krawtchoukInner_comm (n : ℕ) (p q : ℝ[X]) :
    krawtchoukInner n p q = krawtchoukInner n q p := by
  rw [krawtchoukInner_def, krawtchoukInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Discrete orthogonality of `krawtchoukPoly n s` with respect to `krawtchoukInner n`:
for `s, t ≤ n`, $\langle K_s, K_t \rangle_n = \delta_{st} 2^n \binom{n}{s}$. -/
theorem krawtchoukInner_krawtchoukPoly_eq {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    krawtchoukInner n (krawtchoukPoly n s) (krawtchoukPoly n t) =
      if s = t then (2 : ℝ) ^ n * (n.choose s : ℝ) else 0 := by
  rw [krawtchoukInner_def]
  have h := sum_binom_mul_krawtchouk_eq hs ht
  have hmul :
      (∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * (krawtchoukPoly n s).eval (x : ℝ) *
          (krawtchoukPoly n t).eval (x : ℝ)) =
      (2 : ℝ) ^ n *
        ∑ x ∈ Finset.range (n + 1),
          ((n.choose x : ℝ) / (2 : ℝ) ^ n) *
            (TauCeti.krawtchouk 2 n s x : ℝ) * (TauCeti.krawtchouk 2 n t x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [eval_krawtchoukPoly_nat n s hxn, eval_krawtchoukPoly_nat n t hxn]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  rw [hmul, h]
  split_ifs <;> ring

end DiscreteInnerProduct

/-! ### 2. Simple Real Zeros of $K_d(x)$ in $(0, n)$ and Strict Interlacing -/

section KrawtchoukRoots

/-- Evaluation of `krawtchoukPoly n d` at `0` is positive for `d ≤ n`. -/
theorem krawtchoukPoly_eval_zero_pos {n d : ℕ} (hd : d ≤ n) :
    0 < (krawtchoukPoly n d).eval 0 := by
  have h := eval_krawtchoukPoly_nat n d (Nat.zero_le n)
  simp only [Nat.cast_zero] at h
  rw [h]
  have h0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n d)
  push_cast at h0
  rw [h0]
  exact Nat.cast_pos.mpr (Nat.choose_pos hd)

/-- Evaluation of `krawtchoukPoly n d` at `n` equals `(-1)^d * \binom{n}{d}` for `d ≤ n`. -/
theorem krawtchoukPoly_eval_n_eq {n d : ℕ} (hd : d ≤ n) :
    (krawtchoukPoly n d).eval (n : ℝ) = (-1 : ℝ) ^ d * (n.choose d : ℝ) := by
  have h := krawtchoukPoly_eval_sub hd (n : ℝ)
  have h0 := eval_krawtchoukPoly_nat n d (Nat.zero_le n)
  simp only [Nat.cast_zero] at h0
  have hz := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n d)
  push_cast at hz
  rw [sub_self, h0, hz] at h
  have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (krawtchoukPoly n d).eval (n : ℝ)
      = 1 * (krawtchoukPoly n d).eval (n : ℝ) := by ring
    _ = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (krawtchoukPoly n d).eval (n : ℝ) := by rw [hsq]
    _ = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * (krawtchoukPoly n d).eval (n : ℝ)) := by ring
    _ = (-1 : ℝ) ^ d * (n.choose d : ℝ) := by rw [← h]

/-- Sign of the leading coefficient of `krawtchoukPoly n d` is `(-1)^d`. -/
private lemma leadingCoeff_krawtchoukPoly_sign (n d : ℕ) :
    0 < (-1 : ℝ) ^ d * (krawtchoukPoly n d).leadingCoeff := by
  rw [leadingCoeff_krawtchoukPoly]
  have hpow : (-1 : ℝ) ^ d * (-2 : ℝ) ^ d = (2 : ℝ) ^ d := by
    rw [← mul_pow]
    ring
  calc
    (-1 : ℝ) ^ d * ((-2 : ℝ) ^ d / (d.factorial : ℝ))
      = ((-1 : ℝ) ^ d * (-2 : ℝ) ^ d) / (d.factorial : ℝ) := by ring
    _ = (2 : ℝ) ^ d / (d.factorial : ℝ) := by rw [hpow]
    _ > 0 := by positivity

/-- Factorization of a polynomial of degree `d` from `d` strictly increasing roots
`r : Fin d → ℝ`. -/
private lemma eq_C_mul_prod_of_strictMono_roots {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    {r : Fin d → ℝ} (hmono : StrictMono r) (hroots : ∀ i, P.eval (r i) = 0) :
    P = C P.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [eq_C_of_natDegree_eq_zero hdeg]
    simp
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hdvd : (∏ i : Fin d, (X - C (r i))) ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ dvd_iff_isRoot.mpr (hroots i)
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (hmono.injective.ne hij)))
  obtain ⟨Q, hQ⟩ := hdvd
  have hprod_monic : (∏ i : Fin d, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hprod_deg : (∏ i : Fin d, (X - C (r i))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]
    simp
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hP0 hQ
  have hQdeg : Q.natDegree = 0 := by
    have h1 := congrArg natDegree hQ
    rw [hdeg, natDegree_mul hprod_monic.ne_zero hQ0, hprod_deg] at h1
    omega
  rw [eq_C_of_natDegree_eq_zero hQdeg] at hQ
  have hlc := congrArg leadingCoeff hQ
  rw [leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  conv_lhs => rw [hQ, ← hlc, mul_comm]

/-- Sign of `P.eval x` when `P` has degree `d`, leading coefficient of sign `(-1)^d`, and `d`
strictly increasing roots `r : Fin d → ℝ`, at a point `x` lying strictly after `j` of the roots
and strictly before the remaining `d - j` roots. -/
private lemma sign_eval_of_roots_split {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    (hlc : 0 < (-1 : ℝ) ^ d * P.leadingCoeff) {r : Fin d → ℝ} (hmono : StrictMono r)
    (hroots : ∀ i, P.eval (r i) = 0) {j : ℕ} (hj : j ≤ d) {x : ℝ}
    (hlo : ∀ i : Fin d, i.1 < j → r i < x) (hhi : ∀ i : Fin d, j ≤ i.1 → x < r i) :
    0 < (-1 : ℝ) ^ j * P.eval x := by
  have hfac := eq_C_mul_prod_of_strictMono_roots hdeg hmono hroots
  rw [hfac, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hprod_sign : 0 < (-1 : ℝ) ^ (d - j) * ∏ i : Fin d, (x - r i) := by
    have hrew :
        (-1 : ℝ) ^ (d - j) * ∏ i : Fin d, (x - r i) =
          ∏ i : Fin d, (if i.1 < j then (x - r i) else (r i - x)) := by
      let S := Finset.univ.filter fun i : Fin d ↦ ¬i.1 < j
      have hcard : S.card = d - j := by
        have hbij : S.card = (Finset.univ : Finset (Fin (d - j))).card := by
          refine Finset.card_bij
            (fun (i : Fin d) (hi : i ∈ S) ↦
              (⟨i.1 - j, by
                have hi1 : i.1 < d := i.2
                have hi2 : j ≤ i.1 := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
                omega⟩ : Fin (d - j)))
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb heq
            have ha' : j ≤ a.1 := Nat.not_lt.mp (Finset.mem_filter.mp ha).2
            have hb' : j ≤ b.1 := Nat.not_lt.mp (Finset.mem_filter.mp hb).2
            have hval : a.1 - j = b.1 - j := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro m _
            have hm : m.1 < d - j := m.2
            refine ⟨⟨j + m.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
            exact Fin.ext (by dsimp; omega)
        rw [hbij, Finset.card_fin]
      have hsplit1 := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin d ↦ i.1 < j) (fun i : Fin d ↦ x - r i)
      have hsplit2 := Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin d ↦ i.1 < j) (fun i : Fin d ↦ if i.1 < j then x - r i else r i - x)
      have hp1 :
          (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < j),
            if i.1 < j then x - r i else r i - x) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < j), (x - r i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
      have hp2 :
          (∏ i ∈ S, if i.1 < j then x - r i else r i - x) =
            ∏ i ∈ S, (r i - x) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
      have hneg :
          (∏ i ∈ S, (r i - x)) = (-1 : ℝ) ^ (d - j) * ∏ i ∈ S, (x - r i) := by
        calc
          (∏ i ∈ S, (r i - x)) = ∏ i ∈ S, ((-1 : ℝ) * (x - r i)) :=
              Finset.prod_congr rfl fun i _ ↦ by ring
          _ = (∏ _i ∈ S, (-1 : ℝ)) * (∏ i ∈ S, (x - r i)) := Finset.prod_mul_distrib
          _ = (-1 : ℝ) ^ (d - j) * (∏ i ∈ S, (x - r i)) := by
              rw [Finset.prod_const, hcard]
      rw [← hsplit1, ← hsplit2, hp1, hp2, hneg]
      ring
    rw [hrew]
    refine Finset.prod_pos fun i _ ↦ ?_
    by_cases hij : i.1 < j
    · simp only [hij, ↓reduceIte]
      exact sub_pos.mpr (hlo i hij)
    · simp only [hij, ↓reduceIte]
      exact sub_pos.mpr (hhi i (Nat.not_lt.mp hij))
  have hpow : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j)) = 1 := by
    rw [← pow_add, ← pow_add, show j + (d + (d - j)) = 2 * d by omega, pow_mul]
    norm_num
  have hd2 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hdj2 : (-1 : ℝ) ^ (d - j) * (-1 : ℝ) ^ (d - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hmul :
      0 < ((-1 : ℝ) ^ j * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j))) *
        (((-1 : ℝ) ^ d * P.leadingCoeff) * ((-1 : ℝ) ^ (d - j) * ∏ i : Fin d, (x - r i))) :=
    mul_pos (by rw [hpow]; exact zero_lt_one) (mul_pos hlc hprod_sign)
  have hid :
      ((-1 : ℝ) ^ j * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j))) *
        (((-1 : ℝ) ^ d * P.leadingCoeff) * ((-1 : ℝ) ^ (d - j) * ∏ i : Fin d, (x - r i))) =
      (-1 : ℝ) ^ j * (P.leadingCoeff * ∏ i : Fin d, (x - r i)) := by
    calc
      _ = ((-1 : ℝ) ^ j * (P.leadingCoeff * ∏ i : Fin d, (x - r i))) *
            ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * ((-1 : ℝ) ^ (d - j) * (-1 : ℝ) ^ (d - j)) := by ring
      _ = (-1 : ℝ) ^ j * (P.leadingCoeff * ∏ i : Fin d, (x - r i)) := by
            rw [hd2, hdj2, mul_one, mul_one]
  linarith

/-- **Simple real zeros and strict interlacing of binary Krawtchouk polynomials**:
for every `n` and every `1 ≤ d ≤ n`, `krawtchoukPoly n d` has `d` strictly increasing real roots
`r : Fin d → ℝ` in `(0, n)` that strictly interlace the `d - 1` roots of `krawtchoukPoly n (d - 1)`.
-/
theorem exists_strictMono_interlacing_roots_krawtchoukPoly (n : ℕ) :
    ∀ {d : ℕ}, 1 ≤ d → d ≤ n →
      ∃ r : Fin d → ℝ,
        StrictMono r ∧
        (∀ i : Fin d, 0 < r i ∧ r i < n) ∧
        (∀ i : Fin d, (krawtchoukPoly n d).eval (r i) = 0) ∧
        (∀ hd2 : 2 ≤ d, ∃ s : Fin (d - 1) → ℝ,
          StrictMono s ∧
          (∀ j : Fin (d - 1), 0 < s j ∧ s j < n) ∧
          (∀ j : Fin (d - 1), (krawtchoukPoly n (d - 1)).eval (s j) = 0) ∧
          (∀ j : Fin (d - 1), r ⟨j.1, by omega⟩ < s j ∧ s j < r ⟨j.1 + 1, by omega⟩))
  | 0, hd1, _ => by omega
  | 1, _, hdn => by
      have hn1 : 1 ≤ n := hdn
      refine ⟨fun _ ↦ (n : ℝ) / 2, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
        fun _ ↦ ⟨by positivity, by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
          linarith⟩,
        fun _ ↦ ?_, fun hd2 ↦ by omega⟩
      rw [krawtchoukPoly_one]
      simp only [eval_sub, eval_C, eval_mul, eval_ofNat, eval_X]
      ring
  | d + 2, _, hdn => by
      obtain ⟨r, hr_mono, hr_bnd, hr_root, hr_inter⟩ :=
        exists_strictMono_interlacing_roots_krawtchoukPoly n (d := d + 1) (by omega) (by omega)
      have hk_sign : ∀ j : Fin (d + 1),
          0 < (-1 : ℝ) ^ (j.1 + 1) * (krawtchoukPoly n (d + 2)).eval (r j) := by
        intro j
        have hrec := congrArg (fun P : ℝ[X] ↦ P.eval (r j))
          (krawtchoukPoly_three_term (n := n) (q := d + 1) (by omega) (by omega))
        simp only [eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, hr_root j, mul_zero, zero_sub,
          Nat.add_sub_cancel] at hrec
        have hprev : 0 < (-1 : ℝ) ^ j.1 * (krawtchoukPoly n d).eval (r j) := by
          rcases Nat.eq_zero_or_pos d with rfl | hd1
          · simp [krawtchoukPoly_zero]
          · obtain ⟨s, hs_mono, _, hs_root, hs_inter⟩ := hr_inter (by omega)
            refine sign_eval_of_roots_split (natDegree_krawtchoukPoly n d)
              (leadingCoeff_krawtchoukPoly_sign n d) hs_mono hs_root (by omega) ?_ ?_
            · intro i hij
              have hi2 := i.2
              have hlt : i.1 + 1 ≤ j.1 := hij
              have hstep := (hs_inter i).2
              rcases eq_or_lt_of_le hlt with heq | hlt'
              · convert hstep using 2
                exact Fin.ext heq.symm
              · exact hstep.trans (hr_mono hlt')
            · intro i hij
              have hstep := (hs_inter i).1
              rcases eq_or_lt_of_le hij with heq | hlt'
              · convert hstep using 2
                exact Fin.ext (by omega)
              · exact (hr_mono hlt').trans hstep
        have hd2_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
        have hnd_pos : (0 : ℝ) < (n : ℝ) - ((d + 1 : ℕ) : ℝ) + 1 := by
          have : d + 1 ≤ n := by omega
          have : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hrel :
            (((d + 1 : ℕ) : ℝ) + 1) *
              ((-1 : ℝ) ^ (j.1 + 1) * (krawtchoukPoly n (d + 2)).eval (r j)) =
              ((n : ℝ) - ((d + 1 : ℕ) : ℝ) + 1) *
                ((-1 : ℝ) ^ j.1 * (krawtchoukPoly n d).eval (r j)) := by
          calc
            (((d + 1 : ℕ) : ℝ) + 1) *
                ((-1 : ℝ) ^ (j.1 + 1) * (krawtchoukPoly n (d + 2)).eval (r j))
              = (-1 : ℝ) ^ (j.1 + 1) *
                  ((((d + 1 : ℕ) : ℝ) + 1) * (krawtchoukPoly n (d + 2)).eval (r j)) := by ring
            _ = (-1 : ℝ) ^ (j.1 + 1) * (-(((n : ℝ) - ((d + 1 : ℕ) : ℝ) + 1) *
                  (krawtchoukPoly n d).eval (r j))) := by rw [hrec]
            _ = ((n : ℝ) - ((d + 1 : ℕ) : ℝ) + 1) *
                  ((-1 : ℝ) ^ j.1 * (krawtchoukPoly n d).eval (r j)) := by
                  rw [pow_succ]
                  ring
        have hpos_prod := mul_pos hnd_pos hprev
        rw [← hrel] at hpos_prod
        exact pos_of_mul_pos_right hpos_prod hd2_pos.le
      have hcont : Continuous fun x : ℝ ↦ (krawtchoukPoly n (d + 2)).eval x :=
        (krawtchoukPoly n (d + 2)).continuous
      -- Root 0 in (0, r 0)
      have hex0 : ∃ x ∈ Set.Ioo (0 : ℝ) (r ⟨0, Nat.zero_lt_succ d⟩),
          (krawtchoukPoly n (d + 2)).eval x = 0 := by
        have h0_pos : 0 < (krawtchoukPoly n (d + 2)).eval 0 := krawtchoukPoly_eval_zero_pos hdn
        have hr0_neg : (krawtchoukPoly n (d + 2)).eval (r ⟨0, Nat.zero_lt_succ d⟩) < 0 := by
          have hs0 := hk_sign ⟨0, Nat.zero_lt_succ d⟩
          simp only [zero_add, pow_one, neg_one_mul, neg_pos] at hs0
          exact hs0
        have hiv := intermediate_value_Ioo' (hr_bnd ⟨0, Nat.zero_lt_succ d⟩).1.le hcont.continuousOn
        exact hiv ⟨hr0_neg, h0_pos⟩
      -- Middle roots m + 1 in (r m, r (m + 1)) for m < d
      have hex_mid : ∀ m : Fin d, ∃ x ∈ Set.Ioo (r ⟨m.1, by omega⟩) (r ⟨m.1 + 1, by omega⟩),
          (krawtchoukPoly n (d + 2)).eval x = 0 := by
        intro m
        have hlt_r : r ⟨m.1, by omega⟩ < r ⟨m.1 + 1, by omega⟩ :=
          hr_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.1))
        have hs1 := hk_sign ⟨m.1, by omega⟩
        have hs2 := hk_sign ⟨m.1 + 1, by omega⟩
        by_cases hpar : Even (m.1 + 1)
        · have hv1 : 0 < (krawtchoukPoly n (d + 2)).eval (r ⟨m.1, by omega⟩) := by
            rwa [hpar.neg_one_pow, one_mul] at hs1
          have hv2 : (krawtchoukPoly n (d + 2)).eval (r ⟨m.1 + 1, by omega⟩) < 0 := by
            rw [pow_succ, hpar.neg_one_pow] at hs2
            linarith
          exact intermediate_value_Ioo' hlt_r.le hcont.continuousOn ⟨hv2, hv1⟩
        · have hodd : Odd (m.1 + 1) := Nat.not_even_iff_odd.mp hpar
          have hv1 : (krawtchoukPoly n (d + 2)).eval (r ⟨m.1, by omega⟩) < 0 := by
            rw [hodd.neg_one_pow] at hs1
            linarith
          have hv2 : 0 < (krawtchoukPoly n (d + 2)).eval (r ⟨m.1 + 1, by omega⟩) := by
            rw [pow_succ, hodd.neg_one_pow] at hs2
            linarith
          exact intermediate_value_Ioo hlt_r.le hcont.continuousOn ⟨hv1, hv2⟩
      -- Last root d + 1 in (r d, n)
      have hex_last : ∃ x ∈ Set.Ioo (r ⟨d, Nat.lt_succ_self d⟩) (n : ℝ),
          (krawtchoukPoly n (d + 2)).eval x = 0 := by
        have hlt_n : r ⟨d, Nat.lt_succ_self d⟩ < (n : ℝ) := (hr_bnd ⟨d, Nat.lt_succ_self d⟩).2
        have hslast := hk_sign ⟨d, Nat.lt_succ_self d⟩
        have hval_n := krawtchoukPoly_eval_n_eq hdn
        have hch_pos : (0 : ℝ) < (n.choose (d + 2) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hdn)
        by_cases hpar : Even (d + 1)
        · have hv1 : 0 < (krawtchoukPoly n (d + 2)).eval (r ⟨d, Nat.lt_succ_self d⟩) := by
            rwa [hpar.neg_one_pow, one_mul] at hslast
          have hv2 : (krawtchoukPoly n (d + 2)).eval (n : ℝ) < 0 := by
            rw [hval_n, pow_succ, hpar.neg_one_pow]
            nlinarith
          exact intermediate_value_Ioo' hlt_n.le hcont.continuousOn ⟨hv2, hv1⟩
        · have hodd : Odd (d + 1) := Nat.not_even_iff_odd.mp hpar
          have hv1 : (krawtchoukPoly n (d + 2)).eval (r ⟨d, Nat.lt_succ_self d⟩) < 0 := by
            rw [hodd.neg_one_pow] at hslast
            linarith
          have hv2 : 0 < (krawtchoukPoly n (d + 2)).eval (n : ℝ) := by
            rw [hval_n, pow_succ, hodd.neg_one_pow]
            nlinarith
          exact intermediate_value_Ioo hlt_n.le hcont.continuousOn ⟨hv1, hv2⟩
      choose x0 hx0_mem hx0_root using hex0
      choose xmid hxmid_mem hxmid_root using hex_mid
      choose xlast hxlast_mem hxlast_root using hex_last
      let r' : Fin (d + 2) → ℝ := fun k ↦
        if hk0 : k.1 = 0 then x0
        else if hkl : k.1 = d + 1 then xlast
        else xmid ⟨k.1 - 1, by omega⟩
      have hr'_zero : r' ⟨0, by omega⟩ = x0 := by
        simp [r']
      have hr'_last : r' ⟨d + 1, by omega⟩ = xlast := by
        simp [r']
      have hr'_mid : ∀ m : ℕ, (hm : m < d) → r' ⟨m + 1, by omega⟩ = xmid ⟨m, hm⟩ := by
        intro m hm
        simp [r', show m ≠ d by omega]
      have hr'_inter : ∀ j : Fin (d + 1),
          r' ⟨j.1, by omega⟩ < r j ∧ r j < r' ⟨j.1 + 1, by omega⟩ := by
        intro j
        refine ⟨?_, ?_⟩
        · by_cases hj0 : j.1 = 0
          · have hidx : (⟨j.1, by omega⟩ : Fin (d + 2)) = ⟨0, by omega⟩ := Fin.ext hj0
            have hidx_r : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hj0
            rw [hidx, hidx_r, hr'_zero]
            exact hx0_mem.2
          · obtain ⟨m, hm⟩ : ∃ m, j.1 = m + 1 := ⟨j.1 - 1, by omega⟩
            have hidx : (⟨j.1, by omega⟩ : Fin (d + 2)) = ⟨m + 1, by omega⟩ := Fin.ext hm
            rw [hidx, hr'_mid m (by omega)]
            have hmid := (hxmid_mem ⟨m, by omega⟩).2
            convert hmid using 2
            exact Fin.ext hm
        · by_cases hjd : j.1 = d
          · have hidx : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) = ⟨d + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hr'_last]
            have hlast := hxlast_mem.1
            convert hlast using 2
            exact Fin.ext hjd
          · rw [hr'_mid j.1 (by omega)]
            exact (hxmid_mem ⟨j.1, by omega⟩).1
      have hr'_mono : StrictMono r' := by
        have hstep : ∀ k : ℕ, (hk : k + 1 < d + 2) →
            r' ⟨k, by omega⟩ < r' ⟨k + 1, hk⟩ := by
          intro k hk
          exact (hr'_inter ⟨k, by omega⟩).1.trans (hr'_inter ⟨k, by omega⟩).2
        intro a b hab
        have hdiff : ∀ m : ℕ, ∀ k : ℕ, (hk : k + m + 1 < d + 2) →
            r' ⟨k, by omega⟩ < r' ⟨k + m + 1, hk⟩ := by
          intro m
          induction m with
          | zero => intro k hk; exact hstep k hk
          | succ m ihm =>
              intro k hk
              exact (ihm k (by omega)).trans (hstep (k + m + 1) hk)
        obtain ⟨m, hm⟩ : ∃ m, b.1 = a.1 + m + 1 := ⟨b.1 - a.1 - 1, by omega⟩
        have hb_eq : b = ⟨a.1 + m + 1, by omega⟩ := Fin.ext hm
        rw [hb_eq]
        exact hdiff m a.1 (by omega)
      refine ⟨r', hr'_mono, fun k ↦ ?_, fun k ↦ ?_,
        fun _ ↦ ⟨r, hr_mono, hr_bnd, hr_root, hr'_inter⟩⟩
      · refine ⟨?_, ?_⟩
        · by_cases hk0 : k.1 = 0
          · have hidx : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hidx, hr'_zero]
            exact hx0_mem.1
          · have hlt_r0 : r' ⟨0, by omega⟩ < r' k :=
              hr'_mono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hk0))
            rw [hr'_zero] at hlt_r0
            exact hx0_mem.1.trans hlt_r0
        · by_cases hkd : k.1 = d + 1
          · have hidx : k = ⟨d + 1, by omega⟩ := Fin.ext hkd
            rw [hidx, hr'_last]
            exact hxlast_mem.2
          · have hlt_rl : r' k < r' ⟨d + 1, by omega⟩ :=
              hr'_mono (Fin.mk_lt_mk.mpr (by omega))
            rw [hr'_last] at hlt_rl
            exact hlt_rl.trans hxlast_mem.2
      · dsimp [r']
        split_ifs with hk0 hkl
        · exact hx0_root
        · exact hxlast_root
        · exact hxmid_root _

end KrawtchoukRoots

/-! ### 3. Smallest Root $x_d$ and Non-Asymptotic MRRW Lower Bound -/

section SmallestRoot

/-- The first (smallest) real root $x_d$ of the binary Krawtchouk polynomial $K_d(x)$, defined as
the minimum of its real root set (and `0` if empty). -/
noncomputable def krawtchoukSmallestRoot (n d : ℕ) : ℝ :=
  if h : ((krawtchoukPoly n d).roots.toFinset).Nonempty then
    ((krawtchoukPoly n d).roots.toFinset).min' h
  else 0

/-- Definitional expansion of `krawtchoukSmallestRoot`. -/
theorem krawtchoukSmallestRoot_def (n d : ℕ) :
    krawtchoukSmallestRoot n d =
      if h : ((krawtchoukPoly n d).roots.toFinset).Nonempty then
        ((krawtchoukPoly n d).roots.toFinset).min' h
      else 0 :=
  rfl

/-- Characterization of `(krawtchoukPoly n d).roots.toFinset` for `1 ≤ d ≤ n`: it equals the image
of the `d` strictly increasing roots in `(0, n)`. -/
private lemma roots_toFinset_krawtchoukPoly_eq {n d : ℕ} (hdn : d ≤ n)
    {r : Fin d → ℝ} (hmono : StrictMono r) (hroots : ∀ i, (krawtchoukPoly n d).eval (r i) = 0) :
    (krawtchoukPoly n d).roots.toFinset = Finset.univ.image r := by
  have hP0 : krawtchoukPoly n d ≠ 0 := by
    intro h0
    have hpos := krawtchoukPoly_eval_zero_pos hdn
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsub : Finset.univ.image r ⊆ (krawtchoukPoly n d).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact hroots i
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hcard_img : (Finset.univ.image r).card = d := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  rw [hcard_img]
  exact (Multiset.toFinset_card_le _).trans
    ((card_roots' (krawtchoukPoly n d)).trans (natDegree_krawtchoukPoly n d).le)

/-- For `1 ≤ d ≤ n`, `krawtchoukSmallestRoot n d` is a root of `krawtchoukPoly n d`. -/
theorem eval_krawtchoukSmallestRoot {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (krawtchoukPoly n d).eval (krawtchoukSmallestRoot n d) = 0 := by
  obtain ⟨r, hmono, _, hroots, _⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n hd1 hdn
  have hP0 : krawtchoukPoly n d ≠ 0 := by
    intro h0
    have hpos := krawtchoukPoly_eval_zero_pos hdn
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hne : ((krawtchoukPoly n d).roots.toFinset).Nonempty := by
    refine ⟨r ⟨0, hd1⟩, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact hroots _
  rw [krawtchoukSmallestRoot_def]
  split_ifs
  have hmem := Finset.min'_mem ((krawtchoukPoly n d).roots.toFinset) hne
  rw [Multiset.mem_toFinset, mem_roots hP0] at hmem
  exact hmem

/-- For `d ≤ n`, `krawtchoukSmallestRoot n d` is at most every real root of `krawtchoukPoly n d`. -/
theorem krawtchoukSmallestRoot_le_of_eval_eq_zero {n d : ℕ} (hdn : d ≤ n)
    {y : ℝ} (hy : (krawtchoukPoly n d).eval y = 0) :
    krawtchoukSmallestRoot n d ≤ y := by
  have hP0 : krawtchoukPoly n d ≠ 0 := by
    intro h0
    have hpos := krawtchoukPoly_eval_zero_pos hdn
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hymem : y ∈ (krawtchoukPoly n d).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact hy
  have hne : ((krawtchoukPoly n d).roots.toFinset).Nonempty := ⟨y, hymem⟩
  rw [krawtchoukSmallestRoot_def]
  split_ifs
  exact Finset.min'_le _ y hymem

/-- For `1 ≤ d ≤ n`, `krawtchoukSmallestRoot n d` lies strictly in `(0, n)`. -/
theorem krawtchoukSmallestRoot_pos {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    0 < krawtchoukSmallestRoot n d := by
  obtain ⟨r, hmono, hbnd, hroots, _⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n hd1 hdn
  have hP0 : krawtchoukPoly n d ≠ 0 := by
    intro h0
    have hpos := krawtchoukPoly_eval_zero_pos hdn
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hne : ((krawtchoukPoly n d).roots.toFinset).Nonempty := by
    refine ⟨r ⟨0, hd1⟩, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact hroots _
  rw [krawtchoukSmallestRoot_def]
  split_ifs
  rw [Finset.lt_min'_iff]
  intro y hy
  rw [roots_toFinset_krawtchoukPoly_eq hdn hmono hroots, Finset.mem_image] at hy
  obtain ⟨i, _, rfl⟩ := hy
  exact (hbnd i).1

/-- For `1 ≤ d ≤ n`, `krawtchoukSmallestRoot n d < n`. -/
theorem krawtchoukSmallestRoot_lt_n {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    krawtchoukSmallestRoot n d < n := by
  obtain ⟨r, _, hbnd, hroots, _⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n hd1 hdn
  exact (krawtchoukSmallestRoot_le_of_eval_eq_zero hdn (hroots ⟨0, hd1⟩)).trans_lt
    (hbnd ⟨0, hd1⟩).2

/-- `krawtchoukPoly n d` is strictly positive on `(-∞, krawtchoukSmallestRoot n d)`. -/
theorem krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {x : ℝ} (hx : x < krawtchoukSmallestRoot n d) :
    0 < (krawtchoukPoly n d).eval x := by
  by_contra hle
  push Not at hle
  have h0_pos : 0 < (krawtchoukPoly n d).eval 0 := krawtchoukPoly_eval_zero_pos hdn
  have hcont : Continuous fun y : ℝ ↦ (krawtchoukPoly n d).eval y :=
    (krawtchoukPoly n d).continuous
  by_cases hx0 : x ≤ 0
  · obtain ⟨z, hz_mem, hz_root⟩ := intermediate_value_Icc hx0 hcont.continuousOn ⟨hle, h0_pos.le⟩
    have hle_z := krawtchoukSmallestRoot_le_of_eval_eq_zero hdn hz_root
    have hz_le0 : z ≤ 0 := hz_mem.2
    linarith [krawtchoukSmallestRoot_pos hd1 hdn]
  · push Not at hx0
    obtain ⟨z, hz_mem, hz_root⟩ :=
      intermediate_value_Icc' hx0.le hcont.continuousOn ⟨hle, h0_pos.le⟩
    have hle_z := krawtchoukSmallestRoot_le_of_eval_eq_zero hdn hz_root
    have hz_lex : z ≤ x := hz_mem.2
    linarith

/-- For `2 ≤ d ≤ n`, `krawtchoukSmallestRoot n d < n / 2`. -/
theorem krawtchoukSmallestRoot_lt_half {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    krawtchoukSmallestRoot n d < (n : ℝ) / 2 := by
  obtain ⟨r, hmono, _, hroots, _⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n (by omega) hdn
  let r0 := r ⟨0, by omega⟩
  let r1 := r ⟨1, by omega⟩
  have hr01 : r0 < r1 := hmono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hsym_root : (krawtchoukPoly n d).eval ((n : ℝ) - r1) = 0 := by
    rw [krawtchoukPoly_eval_sub hdn r1, hroots ⟨1, by omega⟩, mul_zero]
  have hle_r0 : krawtchoukSmallestRoot n d ≤ r0 :=
    krawtchoukSmallestRoot_le_of_eval_eq_zero hdn (hroots ⟨0, by omega⟩)
  have hle_sym : krawtchoukSmallestRoot n d ≤ (n : ℝ) - r1 :=
    krawtchoukSmallestRoot_le_of_eval_eq_zero hdn hsym_root
  linarith

/-- **Non-asymptotic MRRW lower bound on the smallest Krawtchouk root**:
for `2 ≤ d` and `2 * d ≤ n`,
$$\frac{n}{2} - \sqrt{(d - 1)(n - d + 2)} \le x_d.$$ -/
theorem krawtchoukSmallestRoot_ge_mrrw_lower {n d : ℕ} (hd2 : 2 ≤ d) (hdn : 2 * d ≤ n) :
    (n : ℝ) / 2 - Real.sqrt (((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ)) ≤
      krawtchoukSmallestRoot n d := by
  by_contra hlt
  push Not at hlt
  set x := krawtchoukSmallestRoot n d
  have hroot : (krawtchoukPoly n d).eval x = 0 := eval_krawtchoukSmallestRoot (by omega) (by omega)
  have hsqrt_pos : 0 < Real.sqrt (((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ)) := by
    refine Real.sqrt_pos.mpr ?_
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hnd2 : (0 : ℝ) < ((n - d + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - d + 2 by omega)
    exact mul_pos hd1 hnd2
  have hn2x_gt : 2 * Real.sqrt (((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ)) < (n : ℝ) - 2 * x := by
    linarith
  have hn2x_pos : 0 < (n : ℝ) - 2 * x := by linarith
  have hsq :
      4 * (((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ)) < ((n : ℝ) - 2 * x) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hn2x_gt (by positivity) (by decide : 2 ≠ 0)
    have hsq_r := Real.sq_sqrt (show (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ) by
      positivity)
    nlinarith
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      0 < (krawtchoukPoly n k).eval x ∧
        ((n : ℝ) - 2 * x) / 2 * (krawtchoukPoly n (k - 1)).eval x <
          (k : ℝ) * (krawtchoukPoly n k).eval x := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have h0 : (krawtchoukPoly n 0).eval x = 1 := by simp [krawtchoukPoly_zero]
          have h1 : (krawtchoukPoly n 1).eval x = (n : ℝ) - 2 * x := by
            rw [krawtchoukPoly_one]
            simp only [eval_sub, eval_C, eval_mul, eval_ofNat, eval_X]
          simp only [Nat.sub_self, h0, h1, mul_one]
          exact ⟨hn2x_pos, by linarith⟩
        · obtain ⟨hm_pos, hm_ratio⟩ := ih (by omega) (by omega)
          have hrec := congrArg (fun P : ℝ[X] ↦ P.eval x)
            (krawtchoukPoly_three_term (n := n) (q := m) (by omega) (by omega))
          simp only [eval_mul, eval_sub, eval_C, eval_X, eval_ofNat] at hrec
          have hcoeff_le :
              ((m : ℝ) * ((n : ℝ) - (m : ℝ) + 1)) ≤
                (((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ)) := by
            have hm_le : m ≤ d - 1 := by omega
            have hnat : m * (n - m + 1) ≤ (d - 1) * (n - d + 2) := by
              have h1 : m * (n - m + 1) + (d - 1 - m) * (n - m + 1) = (d - 1) * (n - m + 1) := by
                rw [← Nat.add_mul, Nat.add_sub_of_le hm_le]
              have h2 : (d - 1) * (n - d + 2) + (d - 1) * (d - 1 - m) = (d - 1) * (n - m + 1) := by
                rw [← Nat.mul_add]
                congr 1
                omega
              have h3 : (d - 1) * (d - 1 - m) ≤ (d - 1 - m) * (n - m + 1) := by
                rw [Nat.mul_comm (d - 1)]
                exact Nat.mul_le_mul_left _ (by omega)
              omega
            have hreal : ((m * (n - m + 1) : ℕ) : ℝ) ≤ (((d - 1) * (n - d + 2) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            have hcast_lhs : ((m * (n - m + 1) : ℕ) : ℝ) = (m : ℝ) * ((n : ℝ) - (m : ℝ) + 1) := by
              push_cast [show m ≤ n by omega]
              ring
            have hcast_rhs :
                (((d - 1) * (n - d + 2) : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) * ((n - d + 2 : ℕ) : ℝ) := by
              rw [Nat.cast_mul]
            linarith
          have hprev_lt :
              (krawtchoukPoly n (m - 1)).eval x <
                2 * (m : ℝ) / ((n : ℝ) - 2 * x) * (krawtchoukPoly n m).eval x := by
            have hmul2 := mul_lt_mul_of_pos_left hm_ratio (by norm_num : (0 : ℝ) < 2)
            rw [div_mul_eq_mul_div, lt_div_iff₀ hn2x_pos]
            linarith
          have hnm1_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) + 1 := by
            have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
            linarith
          have hstep_gt :
              ((n : ℝ) - 2 * x) / 2 * (krawtchoukPoly n m).eval x <
                ((m : ℝ) + 1) * (krawtchoukPoly n (m + 1)).eval x := by
            rw [hrec]
            have hsub_lt :
                ((n : ℝ) - (m : ℝ) + 1) * (krawtchoukPoly n (m - 1)).eval x <
                  ((n : ℝ) - (m : ℝ) + 1) *
                    (2 * (m : ℝ) / ((n : ℝ) - 2 * x) * (krawtchoukPoly n m).eval x) :=
              mul_lt_mul_of_pos_left hprev_lt hnm1_pos
            have halg :
                ((n : ℝ) - 2 * x) / 2 * (krawtchoukPoly n m).eval x <
                  (((n : ℝ) - 2 * x) -
                    ((n : ℝ) - (m : ℝ) + 1) * (2 * (m : ℝ) / ((n : ℝ) - 2 * x))) *
                    (krawtchoukPoly n m).eval x := by
              refine mul_lt_mul_of_pos_right ?_ hm_pos
              have hmul_nx :
                  (((n : ℝ) - 2 * x) / 2) * ((n : ℝ) - 2 * x) <
                    (((n : ℝ) - 2 * x) -
                      ((n : ℝ) - (m : ℝ) + 1) * (2 * (m : ℝ) / ((n : ℝ) - 2 * x))) *
                      ((n : ℝ) - 2 * x) := by
                have hrew :
                    (((n : ℝ) - 2 * x) -
                      ((n : ℝ) - (m : ℝ) + 1) * (2 * (m : ℝ) / ((n : ℝ) - 2 * x))) *
                      ((n : ℝ) - 2 * x) =
                      ((n : ℝ) - 2 * x) ^ 2 - 2 * ((m : ℝ) * ((n : ℝ) - (m : ℝ) + 1)) := by
                  field_simp [hn2x_pos.ne']
                rw [hrew]
                nlinarith
              exact lt_of_mul_lt_mul_right hmul_nx hn2x_pos.le
            linarith
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hsucc_pos : 0 < (krawtchoukPoly n (m + 1)).eval x := by
            have hpos_lhs : 0 < ((n : ℝ) - 2 * x) / 2 * (krawtchoukPoly n m).eval x := by
              positivity
            exact pos_of_mul_pos_right (hpos_lhs.trans hstep_gt) hm1_pos.le
          refine ⟨hsucc_pos, ?_⟩
          simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hstep_gt
  have hd_pos := (hind d (by omega) le_rfl).1
  linarith

end SmallestRoot

/-! ### 4. Pascal Identities, Root Monotonicity in $n$, and Samorodnitsky's Sum Bound -/

section SamorodnitskyBound

/-- For `1 ≤ d ≤ n` and any strictly increasing enumeration `r : Fin d → ℝ` of roots of
`krawtchoukPoly n d`, `krawtchoukSmallestRoot n d = r ⟨0, hd1⟩`. -/
private lemma krawtchoukSmallestRoot_eq_first {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {r : Fin d → ℝ} (hmono : StrictMono r) (hroots : ∀ i, (krawtchoukPoly n d).eval (r i) = 0) :
    krawtchoukSmallestRoot n d = r ⟨0, hd1⟩ := by
  have hle : krawtchoukSmallestRoot n d ≤ r ⟨0, hd1⟩ :=
    krawtchoukSmallestRoot_le_of_eval_eq_zero hdn (hroots ⟨0, hd1⟩)
  have hP0 : krawtchoukPoly n d ≠ 0 := by
    intro h0
    have hpos := krawtchoukPoly_eval_zero_pos hdn
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hmem : krawtchoukSmallestRoot n d ∈ (krawtchoukPoly n d).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0]
    exact eval_krawtchoukSmallestRoot hd1 hdn
  rw [roots_toFinset_krawtchoukPoly_eq hdn hmono hroots] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  have : NeZero d := ⟨by omega⟩
  have hge : r ⟨0, hd1⟩ ≤ krawtchoukSmallestRoot n d := by
    rw [← hi]
    exact hmono.monotone (Fin.zero_le i)
  linarith

/-- Pascal recurrence for `krawtchoukPoly`: for `k < n`,
$K_{k+1}^{(n+1)}(X) = K_{k+1}^{(n)}(X) + K_k^{(n)}(X)$. -/
theorem krawtchoukPoly_succ_n_succ {n k : ℕ} (hk : k < n) :
    krawtchoukPoly (n + 1) (k + 1) = krawtchoukPoly n (k + 1) + krawtchoukPoly n k := by
  refine eq_of_natDegree_le_of_eval_nat_eq (n := n) ?_ ?_ fun i hi ↦ ?_
  · exact (natDegree_krawtchoukPoly (n + 1) (k + 1)).le.trans (by omega)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_krawtchoukPoly n (k + 1)).le.trans (by omega)
    · exact (natDegree_krawtchoukPoly n k).le.trans (by omega)
  · have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [eval_add, eval_krawtchoukPoly_nat (n + 1) (k + 1) (by omega),
      eval_krawtchoukPoly_nat n (k + 1) hin, eval_krawtchoukPoly_nat n k hin]
    have hZ := congrArg (Int.cast (R := ℝ))
      (Krawtchouk.tauCeti_two_succ_n (n := n) (j := k) (i := i) hin)
    push_cast at hZ
    exact hZ

/-- Shifted Pascal identity for `krawtchoukPoly`: for `k < n` and any `x : ℝ`,
$K_{k+1}^{(n+1)}(x + 1) = K_{k+1}^{(n)}(x) - K_k^{(n)}(x)$. -/
theorem krawtchoukPoly_succ_n_succ_eval_add_one {n k : ℕ} (hk : k < n) (x : ℝ) :
    (krawtchoukPoly (n + 1) (k + 1)).eval (x + 1) =
      (krawtchoukPoly n (k + 1)).eval x - (krawtchoukPoly n k).eval x := by
  have h1 := congrArg (fun P : ℝ[X] ↦ P.eval ((n : ℝ) - x)) (krawtchoukPoly_succ_n_succ hk)
  rw [eval_add] at h1
  have hL := krawtchoukPoly_eval_sub (n := n + 1) (s := k + 1) (by omega) (x + 1)
  have hsub : ((n + 1 : ℕ) : ℝ) - (x + 1) = (n : ℝ) - x := by
    push_cast
    ring
  rw [hsub] at hL
  rw [hL, krawtchoukPoly_eval_sub (n := n) (s := k + 1) (by omega) x,
    krawtchoukPoly_eval_sub (n := n) (s := k) (by omega) x, pow_succ] at h1
  have hsign : (-1 : ℝ) ^ k * -1 ≠ 0 := by
    have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    intro h0
    nlinarith
  have h1' : ((-1 : ℝ) ^ k * -1) * (krawtchoukPoly (n + 1) (k + 1)).eval (x + 1) =
      ((-1 : ℝ) ^ k * -1) * ((krawtchoukPoly n (k + 1)).eval x - (krawtchoukPoly n k).eval x) := by
    linarith
  exact mul_left_cancel₀ hsign h1'

/-- Strict monotonicity of the smallest Krawtchouk root with respect to `n`:
for `2 ≤ d ≤ n`, $x_d^{(n)} < x_d^{(n+1)}$. -/
theorem krawtchoukSmallestRoot_lt_succ_n {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    krawtchoukSmallestRoot n d < krawtchoukSmallestRoot (n + 1) d := by
  by_contra hle
  push Not at hle
  have hroot : (krawtchoukPoly (n + 1) d).eval (krawtchoukSmallestRoot (n + 1) d) = 0 :=
    eval_krawtchoukSmallestRoot (by omega) (by omega)
  have hpas := congrArg (fun P : ℝ[X] ↦ P.eval (krawtchoukSmallestRoot (n + 1) d))
    (krawtchoukPoly_succ_n_succ (n := n) (k := d - 1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d), eval_add, hroot] at hpas
  have hKd_nn : 0 ≤ (krawtchoukPoly n d).eval (krawtchoukSmallestRoot (n + 1) d) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, eval_krawtchoukSmallestRoot (by omega) hdn]
    · exact (krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot (by omega) hdn hlt).le
  obtain ⟨r, hr_mono, _, hroots, hinter⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n (by omega) hdn
  obtain ⟨s, hs_mono, _, hs_roots, hs_inter⟩ := hinter hd2
  have hxd_eq_r0 : krawtchoukSmallestRoot n d = r ⟨0, by omega⟩ :=
    krawtchoukSmallestRoot_eq_first (by omega) hdn hr_mono hroots
  have hr0_lt_s0 : r ⟨0, by omega⟩ < s ⟨0, by omega⟩ := (hs_inter ⟨0, by omega⟩).1
  have hs0_eq : krawtchoukSmallestRoot n (d - 1) = s ⟨0, by omega⟩ :=
    krawtchoukSmallestRoot_eq_first (by omega) (by omega) hs_mono hs_roots
  have hlt_xd1 : krawtchoukSmallestRoot (n + 1) d < krawtchoukSmallestRoot n (d - 1) := by
    linarith
  have hKd1_pos : 0 < (krawtchoukPoly n (d - 1)).eval (krawtchoukSmallestRoot (n + 1) d) :=
    krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot (by omega) (by omega) hlt_xd1
  linarith

/-- One-step monotonicity of `krawtchoukSmallestRoot` in degree: for `1 ≤ j` and `j + 1 ≤ n`,
$x_{j+1}^{(n)} \le x_j^{(n)}$. -/
private lemma krawtchoukSmallestRoot_succ_le {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) :
    krawtchoukSmallestRoot n (j + 1) ≤ krawtchoukSmallestRoot n j := by
  obtain ⟨r, hr_mono, _, hroots, hinter⟩ :=
    exists_strictMono_interlacing_roots_krawtchoukPoly n (by omega) hjn
  obtain ⟨s, hs_mono, _, hs_roots, hs_inter⟩ := hinter (by omega)
  have h1 : krawtchoukSmallestRoot n (j + 1) = r ⟨0, by omega⟩ :=
    krawtchoukSmallestRoot_eq_first (by omega) hjn hr_mono hroots
  have h2 : r ⟨0, by omega⟩ < s ⟨0, by omega⟩ := (hs_inter ⟨0, by omega⟩).1
  have h3 : krawtchoukSmallestRoot n j = s ⟨0, by omega⟩ :=
    krawtchoukSmallestRoot_eq_first hj1 (by omega) hs_mono hs_roots
  linarith

/-- Monotonicity of `krawtchoukSmallestRoot` in the degree `d`: for `1 ≤ k ≤ d ≤ n`,
$x_d^{(n)} \le x_k^{(n)}$. -/
theorem krawtchoukSmallestRoot_anti_degree {n k d : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (hdn : d ≤ n) :
    krawtchoukSmallestRoot n d ≤ krawtchoukSmallestRoot n k := by
  have hdiff :
      ∀ m : ℕ, k + m ≤ n → krawtchoukSmallestRoot n (k + m) ≤ krawtchoukSmallestRoot n k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
        intro hkm
        have hk1' : 1 ≤ k + m := Nat.le_add_right_of_le hk1
        have hkm' : k + m ≤ n := by omega
        exact (krawtchoukSmallestRoot_succ_le hk1' hkm).trans (ihm hkm')
  have h := hdiff (d - k) (show k + (d - k) ≤ n by omega)
  rwa [Nat.add_sub_of_le hkd] at h

/-- Samorodnitsky's scaling parameter
$\varepsilon = \frac{1}{4n} \sqrt{\frac{\binom{n}{\lfloor x_d \rfloor}}{2^n \binom{n}{d}}}$. -/
noncomputable def samorodnitskyEps (n d : ℕ) : ℝ :=
  (1 / (4 * (n : ℝ))) *
    Real.sqrt ((n.choose ⌊krawtchoukSmallestRoot n d⌋₊ : ℝ) /
      ((2 : ℝ) ^ n * (n.choose d : ℝ)))

/-- Definitional expansion of `samorodnitskyEps`. -/
theorem samorodnitskyEps_def (n d : ℕ) :
    samorodnitskyEps n d =
      (1 / (4 * (n : ℝ))) *
        Real.sqrt ((n.choose ⌊krawtchoukSmallestRoot n d⌋₊ : ℝ) /
          ((2 : ℝ) ^ n * (n.choose d : ℝ))) :=
  rfl

/-- `samorodnitskyEps n d` is always nonnegative. -/
theorem samorodnitskyEps_nonneg (n d : ℕ) : 0 ≤ samorodnitskyEps n d := by
  rw [samorodnitskyEps_def]
  positivity

/-- Monotonicity of binomial coefficients on the lower half: for `k ≤ m ≤ n / 2`,
`n.choose k ≤ n.choose m`. -/
theorem choose_le_choose_of_le_half {n k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n / 2) :
    n.choose k ≤ n.choose m := by
  have hstep : ∀ j : ℕ, j < n / 2 → n.choose j ≤ n.choose (j + 1) := by
    intro j hj
    have hrec := Nat.choose_succ_right_eq n j
    have hle : n.choose j * (j + 1) ≤ n.choose j * (n - j) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hrec] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  have hdiff : ∀ t : ℕ, k + t ≤ n / 2 → n.choose k ≤ n.choose (k + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
        intro hkt
        exact (iht (by omega)).trans (hstep (k + t) (by omega))
  have h := hdiff (m - k) (show k + (m - k) ≤ n / 2 by omega)
  rwa [Nat.add_sub_of_le hkm] at h

/-- Binomial unimodality in the central band: if `y ≤ n / 2` and `y ≤ s ≤ n - y`, then
`n.choose y ≤ n.choose s`. -/
private lemma choose_le_choose_central {n y s : ℕ} (hy : y ≤ n / 2) (hys : y ≤ s)
    (hsn : s ≤ n - y) : n.choose y ≤ n.choose s := by
  by_cases hs_half : s ≤ n / 2
  · exact choose_le_choose_of_le_half hys hs_half
  · have hns_le : n - s ≤ n / 2 := by omega
    have hy_le_ns : y ≤ n - s := by omega
    rw [← Nat.choose_symm (by omega : s ≤ n)]
    exact choose_le_choose_of_le_half hy_le_ns hns_le

/-- **Samorodnitsky's Krawtchouk polynomial inequality (Section 4)**: for even `d` with
`2 ≤ d` and `2 * d ≤ n`, and every `s ≤ n`,
$$2 \varepsilon \left(\sum_{k=0}^{d-1} K_k(s) - d K_d(s)\right) \le 1.$$ -/
theorem samorodnitsky_krawtchouk_sum_bound {n d s : ℕ} (hd_even : Even d) (hd2 : 2 ≤ d)
    (hdn : 2 * d ≤ n) (hs : s ≤ n) :
    2 * samorodnitskyEps n d *
      ((∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s : ℝ)) -
        (d : ℝ) * (TauCeti.krawtchouk 2 n d s : ℝ)) ≤ 1 := by
  have heps_nn : 0 ≤ samorodnitskyEps n d := samorodnitskyEps_nonneg n d
  set x := krawtchoukSmallestRoot n d
  set y0 := ⌊x⌋₊
  have hx_pos : 0 < x := krawtchoukSmallestRoot_pos (by omega) (by omega)
  have hx_half : x < (n : ℝ) / 2 := krawtchoukSmallestRoot_lt_half hd2 (by omega)
  have hy0_le_x : (y0 : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hy0_half : y0 ≤ n / 2 := by
    have : (y0 : ℝ) < (n : ℝ) / 2 := hy0_le_x.trans_lt hx_half
    have h2 : 2 * y0 < n := by
      have : (2 * y0 : ℕ) < n := by exact_mod_cast (show ((2 * y0 : ℕ) : ℝ) < (n : ℝ) by
        push_cast; linarith)
      exact this
    omega
  -- Helper for `s < y0` (including `s = 0` and `1 ≤ s < y0`)
  have hlow : ∀ t : ℕ, t < y0 →
      (∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k t : ℝ)) -
        (d : ℝ) * (TauCeti.krawtchouk 2 n d t : ℝ) ≤ 0 := by
    intro t ht
    have ht_le_n : t ≤ n := by omega
    have hstep_k : ∀ j : ℕ, j < d →
        (TauCeti.krawtchouk 2 n j t : ℝ) ≤ (TauCeti.krawtchouk 2 n (j + 1) t : ℝ) := by
      intro j hjd
      rw [← eval_krawtchoukPoly_nat n j ht_le_n, ← eval_krawtchoukPoly_nat n (j + 1) ht_le_n]
      have hstep := krawtchoukPoly_succ_n_succ_eval_add_one (n := n) (k := j) (by omega) (t : ℝ)
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast (show t + 1 ≤ y0 by omega)
      have hxd_lt : krawtchoukSmallestRoot n d < krawtchoukSmallestRoot (n + 1) d :=
        krawtchoukSmallestRoot_lt_succ_n hd2 (by omega)
      have hxd_le_j1 : krawtchoukSmallestRoot (n + 1) d ≤
          krawtchoukSmallestRoot (n + 1) (j + 1) :=
        krawtchoukSmallestRoot_anti_degree (by omega) (by omega) (by omega)
      have ht1_lt : (t : ℝ) + 1 < krawtchoukSmallestRoot (n + 1) (j + 1) := by
        push_cast at ht1_le
        linarith
      have hpos := krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot (n := n + 1)
        (d := j + 1) (by omega) (by omega) ht1_lt
      linarith
    have hmono_k : ∀ k : ℕ, k ≤ d →
        (TauCeti.krawtchouk 2 n k t : ℝ) ≤ (TauCeti.krawtchouk 2 n d t : ℝ) := by
      intro k hkd
      have hdiff : ∀ m : ℕ, k + m ≤ d →
          (TauCeti.krawtchouk 2 n k t : ℝ) ≤ (TauCeti.krawtchouk 2 n (k + m) t : ℝ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
            intro hkm
            exact (ihm (by omega)).trans (hstep_k (k + m) (by omega))
      have h := hdiff (d - k) (by omega)
      rwa [Nat.add_sub_of_le hkd] at h
    have hsum_le :
        (∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k t : ℝ)) ≤
          ∑ _k ∈ Finset.range d, (TauCeti.krawtchouk 2 n d t : ℝ) :=
      Finset.sum_le_sum fun k hk ↦ hmono_k k (Finset.mem_range.mp hk).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    linarith
  by_cases hs_lo : s < y0
  · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hlow s hs_lo)
    linarith
  · push Not at hs_lo
    by_cases hs_hi : n - y0 < s
    · -- Reflection `t = n - s < y0` using evenness of `d`
      have ht_lt : n - s < y0 := by omega
      have hKd_eq : (TauCeti.krawtchouk 2 n d s : ℝ) = (TauCeti.krawtchouk 2 n d (n - s) : ℝ) := by
        have h := krawtchoukPoly_eval_sub (n := n) (s := d) (by omega) (s : ℝ)
        rw [eval_krawtchoukPoly_nat n d hs, ← Nat.cast_sub hs,
          eval_krawtchoukPoly_nat n d (Nat.sub_le n s), hd_even.neg_one_pow, one_mul] at h
        exact h.symm
      have hKk_le : ∀ k ∈ Finset.range d,
          (TauCeti.krawtchouk 2 n k s : ℝ) ≤ (TauCeti.krawtchouk 2 n k (n - s) : ℝ) := by
        intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        have h := krawtchoukPoly_eval_sub (n := n) (s := k) (by omega) ((n - s : ℕ) : ℝ)
        rw [eval_krawtchoukPoly_nat n k (Nat.sub_le n s), ← Nat.cast_sub (Nat.sub_le n s),
          Nat.sub_sub_self hs, eval_krawtchoukPoly_nat n k hs] at h
        have hpos_ns : 0 ≤ (TauCeti.krawtchouk 2 n k (n - s) : ℝ) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · have h0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_zero n (n - s))
            push_cast at h0
            linarith
          · rw [← eval_krawtchoukPoly_nat n k (Nat.sub_le n s)]
            have hns_lt : ((n - s : ℕ) : ℝ) < krawtchoukSmallestRoot n k := by
              have h1 : ((n - s : ℕ) : ℝ) < (y0 : ℝ) := by exact_mod_cast ht_lt
              have h2 : krawtchoukSmallestRoot n d ≤ krawtchoukSmallestRoot n k :=
                krawtchoukSmallestRoot_anti_degree hk1 hkd.le (by omega)
              linarith
            exact (krawtchoukPoly_pos_of_lt_krawtchoukSmallestRoot hk1 (by omega) hns_lt).le
        have hneg1 : (-1 : ℝ) ^ k ≤ 1 := by
          rcases k.even_or_odd with he | ho
          · rw [he.neg_one_pow]
          · rw [ho.neg_one_pow]
            norm_num
        have hmul := mul_le_mul_of_nonneg_right hneg1 hpos_ns
        linarith
      have hsum_refl :
          (∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s : ℝ)) -
            (d : ℝ) * (TauCeti.krawtchouk 2 n d s : ℝ) ≤
          (∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k (n - s) : ℝ)) -
            (d : ℝ) * (TauCeti.krawtchouk 2 n d (n - s) : ℝ) := by
        rw [hKd_eq]
        linarith [Finset.sum_le_sum hKk_le]
      have hnonpos :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hsum_refl.trans (hlow (n - s) ht_lt))
      linarith
    · -- Central band `y0 ≤ s ≤ n - y0`: orthogonality bound
      push Not at hs_hi
      have hch_y0_le_s : (n.choose y0 : ℝ) ≤ (n.choose s : ℝ) := by
        exact_mod_cast choose_le_choose_central hy0_half hs_lo hs_hi
      have hch_y0_pos : (0 : ℝ) < (n.choose y0 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hch_d_pos : (0 : ℝ) < (n.choose d : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hK_abs : ∀ k : ℕ, k ≤ d →
          2 * samorodnitskyEps n d * |(TauCeti.krawtchouk 2 n k s : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
        intro k hkd
        have horth := sum_binom_mul_krawtchouk_eq (n := n) (s := k) (t := k) (by omega) (by omega)
        simp only [↓reduceIte] at horth
        have hterm_le := Finset.single_le_sum
          (f := fun j : ℕ ↦ ((n.choose j : ℝ) / (2 : ℝ) ^ n) *
            (TauCeti.krawtchouk 2 n k j : ℝ) * (TauCeti.krawtchouk 2 n k j : ℝ))
          (fun j _ ↦ by
            rw [mul_assoc, ← sq]
            positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
        rw [horth] at hterm_le
        have hch_k_le_d : (n.choose k : ℝ) ≤ (n.choose d : ℝ) := by
          exact_mod_cast choose_le_choose_of_le_half hkd (by omega)
        have hsq_le :
            ((n.choose y0 : ℝ) / (2 : ℝ) ^ n) * (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2 ≤
              (n.choose d : ℝ) := by
          calc
            ((n.choose y0 : ℝ) / (2 : ℝ) ^ n) * (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2
              ≤ ((n.choose s : ℝ) / (2 : ℝ) ^ n) * (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hch_y0_le_s (by positivity)) (sq_nonneg _)
            _ = ((n.choose s : ℝ) / (2 : ℝ) ^ n) *
                  (TauCeti.krawtchouk 2 n k s : ℝ) * (TauCeti.krawtchouk 2 n k s : ℝ) := by
                  rw [sq, mul_assoc]
            _ ≤ (n.choose k : ℝ) := hterm_le
            _ ≤ (n.choose d : ℝ) := hch_k_le_d
        have hsq_div :
            (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2 ≤
              ((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ) := by
          rw [le_div_iff₀ hch_y0_pos]
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          have hsimp :
              (2 : ℝ) ^ n * (((n.choose y0 : ℝ) / (2 : ℝ) ^ n) *
                (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2) =
                (TauCeti.krawtchouk 2 n k s : ℝ) ^ 2 * (n.choose y0 : ℝ) := by
            field_simp [h2]
          linarith
        have habs_le :
            |(TauCeti.krawtchouk 2 n k s : ℝ)| ≤
              Real.sqrt (((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ)) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsq_div
        rw [samorodnitskyEps_def]
        have hprod := mul_le_mul_of_nonneg_left habs_le
          (by positivity : (0 : ℝ) ≤ 2 * ((1 / (4 * (n : ℝ))) *
            Real.sqrt ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ)))))
        have hsqrt_cancel :
            Real.sqrt ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ))) *
              Real.sqrt (((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ)) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have h1 :
              ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ))) *
                (((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ)) = 1 := by
            field_simp [hch_y0_pos.ne', hch_d_pos.ne']
          rw [h1, Real.sqrt_one]
        calc
          2 * ((1 / (4 * (n : ℝ))) *
              Real.sqrt ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ)))) *
            |(TauCeti.krawtchouk 2 n k s : ℝ)|
            ≤ 2 * ((1 / (4 * (n : ℝ))) *
                Real.sqrt ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ)))) *
              Real.sqrt (((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ)) := hprod
          _ = (2 * (1 / (4 * (n : ℝ)))) *
                (Real.sqrt ((n.choose y0 : ℝ) / ((2 : ℝ) ^ n * (n.choose d : ℝ))) *
                  Real.sqrt (((2 : ℝ) ^ n * (n.choose d : ℝ)) / (n.choose y0 : ℝ))) := by ring
          _ = 1 / (2 * (n : ℝ)) := by
                rw [hsqrt_cancel]
                field_simp [hn_pos.ne']
                ring
      have htri :
          (∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s : ℝ)) -
            (d : ℝ) * (TauCeti.krawtchouk 2 n d s : ℝ) ≤
          (∑ k ∈ Finset.range d, |(TauCeti.krawtchouk 2 n k s : ℝ)|) +
            (d : ℝ) * |(TauCeti.krawtchouk 2 n d s : ℝ)| := by
        have h1 : ∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s : ℝ) ≤
            ∑ k ∈ Finset.range d, |(TauCeti.krawtchouk 2 n k s : ℝ)| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
        have h2 : -(TauCeti.krawtchouk 2 n d s : ℝ) ≤ |(TauCeti.krawtchouk 2 n d s : ℝ)| :=
          neg_le_abs _
        have h3 : (d : ℝ) * (-(TauCeti.krawtchouk 2 n d s : ℝ)) ≤
            (d : ℝ) * |(TauCeti.krawtchouk 2 n d s : ℝ)| :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
        linarith
      calc
        2 * samorodnitskyEps n d *
            ((∑ k ∈ Finset.range d, (TauCeti.krawtchouk 2 n k s : ℝ)) -
              (d : ℝ) * (TauCeti.krawtchouk 2 n d s : ℝ))
          ≤ 2 * samorodnitskyEps n d *
              ((∑ k ∈ Finset.range d, |(TauCeti.krawtchouk 2 n k s : ℝ)|) +
                (d : ℝ) * |(TauCeti.krawtchouk 2 n d s : ℝ)|) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (∑ k ∈ Finset.range d,
              2 * samorodnitskyEps n d * |(TauCeti.krawtchouk 2 n k s : ℝ)|) +
            (d : ℝ) * (2 * samorodnitskyEps n d * |(TauCeti.krawtchouk 2 n d s : ℝ)|) := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              ring
        _ ≤ (∑ _k ∈ Finset.range d, 1 / (2 * (n : ℝ))) + (d : ℝ) * (1 / (2 * (n : ℝ))) := by
              refine add_le_add
                (Finset.sum_le_sum fun k hk ↦ hK_abs k (Finset.mem_range.mp hk).le) ?_
              exact mul_le_mul_of_nonneg_left (hK_abs d le_rfl) (Nat.cast_nonneg d)
        _ = (d : ℝ) / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hn_pos.ne']
              ring
        _ ≤ 1 := by
              rw [div_le_one hn_pos]
              exact_mod_cast (show d ≤ n by omega)

end SamorodnitskyBound

end Papers.arxiv_2107_07672
