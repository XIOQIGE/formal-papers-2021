module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2110_00237.Examples

/-!
# Example 2.7 at $s = 1/2$: Range Bound and Exact Minimality

This module completes the formalization of Example 2.7 (`main.tex` lines
223–233) of Prapanpong Pongsriiam, *"Sums of divisors on arithmetic progressions"*,
`arXiv:2110.00237v1` (`main.tex`, 2021-10-01), at exponent $s = 1/2$:
* For every integer $1 \le n < 2338703$, $\sigma_{1/2}(30n + 1) < \sigma_{1/2}(30n)$.
* In particular, $\sigma_{1/2}(30n + 1) < \sigma_{1/2}(30n)$ for all $1 \le n \le 10^6$.
* Combining the strict bound for $1 \le n < 2338703$ with the explicit reversal witness
  `sigmaReal_half_thirty_mul_2338703_gt` establishes that $m = 2338703$ is the smallest positive
  integer with $\sigma_{1/2}(30m + 1) > \sigma_{1/2}(30m)$.

The proof avoids exhaustive enumeration over $2.3 \times 10^6$ integers by running a small
kernel-verified prime-power branch-and-bound over the 21 primes $7 \le p < 97$ (with a uniform
geometric tail bound for primes $p \ge 97$): every integer $m = 30n + 1 \le 70{,}161{,}089$ either
satisfies $\sigma_{-1/2}(m) < 3.89680 < \sigma_{-1/2}(30)\sqrt{17016/17017}$ or satisfies
$\sigma_{-1/2}(m) \le 4.08$ with $n$ divisible by $2$, $5$, $59$, or $167$ (so
$\sigma_{-1/2}(30n) > 4.19$).

## Main declarations

* `Papers.arxiv_2110_00237.sigmaReal_half_thirty_add_one_lt_thirty_of_lt`:
  $\sigma_{1/2}(30n + 1) < \sigma_{1/2}(30n)$ for all $1 \le n < 2338703$.
* `Papers.arxiv_2110_00237.sigmaReal_half_thirty_add_one_lt_thirty_le_1e6`:
  $\sigma_{1/2}(30n + 1) < \sigma_{1/2}(30n)$ for all $1 \le n \le 10^6$.
* `Papers.arxiv_2110_00237.isLeast_sigmaReal_half_thirty_reversal`:
  `IsLeast {m : ℕ | 1 ≤ m ∧ sigmaReal (1 / 2) (30 * m + 1) > sigmaReal (1 / 2) (30 * m)} 2338703`.

## Source correspondence

`main.tex` (`arXiv:2110.00237v1`, 2021-10-01), Example 2.7 (lines 223–233):
* Line 226 ($s = 1/2$, $n \le 10^6$): `sigmaReal_half_thirty_add_one_lt_thirty_le_1e6`.
* Line 232 (minimality of $m = 2338703$): `sigmaReal_half_thirty_add_one_lt_thirty_of_lt`,
  `isLeast_sigmaReal_half_thirty_reversal`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

section HalfBranchAndBound

private abbrev scale : ℕ := 100000
private abbrev nmaxHalf : ℕ := 70161089
private abbrev threshHalf : ℕ := 389680
private abbrev cutoffP : ℕ := 97
private abbrev rCutoff : ℕ := 10154
private abbrev gCutoff : ℕ := 111302

private def mulCeil (a b : ℕ) : ℕ := (a * b + scale - 1) / scale

private def powBoundAux (rp : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale, scale)
  | e + 1 =>
    let p := powBoundAux rp e
    let term' := mulCeil p.2 rp
    (p.1 + term', term')

private def powBound (rp e : ℕ) : ℕ := (powBoundAux rp e).1

private def primeTable : List (ℕ × ℕ × ℕ) :=
  [ (7, 37797, 160764),
    (11, 30152, 143169),
    (13, 27736, 138382),
    (17, 24254, 132021),
    (19, 22942, 129773),
    (23, 20852, 126346),
    (29, 18570, 122805),
    (31, 17961, 121894),
    (37, 16440, 119675),
    (41, 15618, 118509),
    (43, 15250, 117995),
    (47, 14587, 117079),
    (53, 13737, 115925),
    (59, 13019, 114968),
    (61, 12804, 114685),
    (67, 12217, 113918),
    (71, 11868, 113467),
    (73, 11705, 113257),
    (79, 11251, 112678),
    (83, 10977, 112331),
    (89, 10600, 111857) ]

private def tailBoundBig : ℕ → ℕ → ℕ
  | 0, _ => scale
  | fuel + 1, rem =>
    if rem < cutoffP then scale
    else mulCeil gCutoff (tailBoundBig fuel (rem / cutoffP))

private def tailBound : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], rem => tailBoundBig 10 rem
  | (p, _, gp) :: rest, rem =>
    if rem < p then scale
    else mulCeil gp (tailBound rest (rem / p))

private def leafOk (curM curU : ℕ) : Bool :=
  decide (nmaxHalf / curM < cutoffP) &&
    (decide (curM % 30 ≠ 1) ||
      (decide (curU ≤ 408000) &&
        let n := (curM - 1) / 30
        decide (n % 2 = 0 ∨ n % 5 = 0 ∨ n % 59 = 0 ∨ n % 167 = 0)))

private def dfsPowLoop (p rp : ℕ) (dfsRest : ℕ → ℕ → Bool)
    (curM curU : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, e =>
    let nextM := curM * pe
    if nmaxHalf < nextM then true
    else
      let nextU := mulCeil curU (powBound rp e)
      dfsRest nextM nextU && dfsPowLoop p rp dfsRest curM curU fuel (pe * p) (e + 1)

private def dfsCheck : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], curM, curU =>
    if mulCeil curU (tailBound [] (nmaxHalf / curM)) < threshHalf then true
    else leafOk curM curU
  | (p, rp, gp) :: rest, curM, curU =>
    if mulCeil curU (tailBound ((p, rp, gp) :: rest) (nmaxHalf / curM)) < threshHalf then true
    else
      dfsCheck rest curM curU &&
        dfsPowLoop p rp (dfsCheck rest) curM curU 12 p 1

private def tableEntryValid (t : ℕ × ℕ × ℕ) : Bool :=
  let (p, rp, gp) := t
  decide (7 ≤ p ∧ p < cutoffP ∧ p.Prime ∧ rp < scale ∧
    scale ^ 2 ≤ p * rp ^ 2 ∧ scale ^ 2 ≤ gp * (scale - rp) ∧ scale ≤ gp)

private def tableSorted : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (p₁, _, _) :: (p₂, rp₂, gp₂) :: rest =>
    decide (p₁ < p₂) && tableSorted ((p₂, rp₂, gp₂) :: rest)

private lemma primeTable_valid : primeTable.all tableEntryValid = true := by decide

private lemma primeTable_sorted : tableSorted primeTable = true := by decide

private lemma primeTable_complete :
    ∀ p : ℕ, 7 ≤ p → p < cutoffP → p.Prime → p ∈ primeTable.map Prod.fst := by
  intro p hp7 hp97 hp
  have hdiv : p = 7 ∨ (7 ≤ p ∧ p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0) := by
    by_cases h7 : p = 7
    · exact Or.inl h7
    · right
      refine ⟨hp7, ?_, ?_, ?_, ?_⟩ <;> intro hmod
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hmod)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hmod)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hmod)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hmod)
        omega
  have hcheck : (List.range 97).all (fun k =>
      !(decide (k = 7 ∨ (7 ≤ k ∧ k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0 ∧ k % 7 ≠ 0))) ||
        decide (k ∈ primeTable.map Prod.fst)) = true := by decide
  have hp_mem : p ∈ List.range 97 := List.mem_range.mpr hp97
  have hres := List.all_eq_true.mp hcheck p hp_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hres
  exact hres.resolve_left (not_not.mpr hdiv)

private lemma tailBound_17016 : tailBound primeTable 17016 = 318508 := by decide

private lemma dfsCheck_root : dfsCheck primeTable 1 scale = true := by decide

private lemma mul_div_scale_le_mulCeil (a b : ℕ) :
    ((a : ℝ) / scale) * ((b : ℝ) / scale) ≤ (mulCeil a b : ℝ) / scale := by
  have hnat : a * b ≤ mulCeil a b * scale := by
    unfold mulCeil
    have h := Nat.lt_div_mul_add (a := a * b + scale - 1) (b := scale) (by decide)
    omega
  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeil a b : ℝ) * (scale : ℝ) := by
    exact_mod_cast hnat
  have hs : (0 : ℝ) < (scale : ℝ) := by positivity
  calc
    ((a : ℝ) / scale) * ((b : ℝ) / scale) = ((a : ℝ) * (b : ℝ)) / ((scale : ℝ) * (scale : ℝ)) := by
      ring
    _ ≤ ((mulCeil a b : ℝ) * (scale : ℝ)) / ((scale : ℝ) * (scale : ℝ)) := by gcongr
    _ = (mulCeil a b : ℝ) / scale := by field_simp

private lemma rpow_neg_half_eq_inv_sqrt (n : ℕ) :
    (n : ℝ) ^ (-1 / 2 : ℝ) = (√(n : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.sqrt_eq_rpow]

private lemma rpow_neg_half_le_div {p a b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (h : b ^ 2 ≤ p * a ^ 2) :
    (p : ℝ) ^ (-1 / 2 : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [rpow_neg_half_eq_inv_sqrt]
  have hp_pos : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [inv_eq_one_div, div_le_div_iff₀ hp_pos hb_pos, one_mul]
  have hsq : ((b : ℝ) ^ 2) ≤ ((a : ℝ) * √(p : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have h' : ((b : ℝ) ^ 2) ≤ (p : ℝ) * (a : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  have hrhs_nn : 0 ≤ (a : ℝ) * √(p : ℝ) := by positivity
  nlinarith [sq_nonneg ((b : ℝ) - (a : ℝ) * √(p : ℝ))]

private lemma div_lt_rpow_neg_half {p a b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (h : p * a ^ 2 < b ^ 2) :
    (a : ℝ) / (b : ℝ) < (p : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [rpow_neg_half_eq_inv_sqrt]
  have hp_pos : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [inv_eq_one_div, div_lt_div_iff₀ hb_pos hp_pos, one_mul]
  have hsq : ((a : ℝ) * √(p : ℝ)) ^ 2 < (b : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have h' : (p : ℝ) * (a : ℝ) ^ 2 < (b : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  nlinarith

private lemma sigmaReal_neg_half_prime_pow_le {p rp : ℕ} (hp : p.Prime)
    (hr : (p : ℝ) ^ (-1 / 2 : ℝ) ≤ (rp : ℝ) / scale) (e : ℕ) :
    sigmaReal (-1 / 2) (p ^ e) ≤ (powBound rp e : ℝ) / scale := by
  have haux : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1), ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ i ≤
          ((powBoundAux rp k).1 : ℝ) / scale) ∧
      (((p : ℝ) ^ (-1 / 2 : ℝ)) ^ k ≤ ((powBoundAux rp k).2 : ℝ) / scale) := by
    intro k
    induction k with
    | zero =>
      simp [powBoundAux]
    | succ k ih =>
      have hterm : ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ (k + 1) ≤
          ((mulCeil (powBoundAux rp k).2 rp : ℕ) : ℝ) / scale := by
        calc
          ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ (k + 1)
              = ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ k * (p : ℝ) ^ (-1 / 2 : ℝ) := by rw [pow_succ]
          _ ≤ (((powBoundAux rp k).2 : ℝ) / scale) * ((rp : ℝ) / scale) := by
              gcongr
              exact ih.2
          _ ≤ (mulCeil (powBoundAux rp k).2 rp : ℝ) / scale :=
              mul_div_scale_le_mulCeil _ _
      refine ⟨?_, hterm⟩
      rw [Finset.sum_range_succ, powBoundAux]
      push_cast
      rw [add_div]
      exact add_le_add ih.1 hterm
  rw [sigmaReal_prime_pow_eq_geom_sum (-1 / 2) hp e]
  exact (haux e).1

private lemma sigmaReal_neg_half_prime_pow_le_geom {b rb gb q : ℕ} (hq : q.Prime) (hb : b ≤ q)
    (hbpos : 0 < b) (hrlt : rb < scale) (hr : scale ^ 2 ≤ b * rb ^ 2)
    (hg : scale ^ 2 ≤ gb * (scale - rb)) (e : ℕ) :
    sigmaReal (-1 / 2) (q ^ e) ≤ (gb : ℝ) / scale := by
  have hx_nn : 0 ≤ (q : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hx_le_b : (q : ℝ) ^ (-1 / 2 : ℝ) ≤ (b : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [rpow_neg_half_eq_inv_sqrt, rpow_neg_half_eq_inv_sqrt]
    refine inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hbpos)) ?_
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hb)
  have hx_le_r : (q : ℝ) ^ (-1 / 2 : ℝ) ≤ (rb : ℝ) / scale :=
    hx_le_b.trans (rpow_neg_half_le_div hbpos (by decide) hr)
  have hr_lt_one : (rb : ℝ) / scale < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hrlt
  have h1sub_pos : (0 : ℝ) < 1 - (rb : ℝ) / scale := by linarith
  have hgeom : sigmaReal (-1 / 2) (q ^ e) ≤ (1 - (rb : ℝ) / scale)⁻¹ := by
    rw [sigmaReal_prime_pow_eq_geom_sum (-1 / 2) hq e]
    calc
      ∑ i ∈ Finset.range (e + 1), ((q : ℝ) ^ (-1 / 2 : ℝ)) ^ i
          ≤ ∑ i ∈ Finset.range (e + 1), ((rb : ℝ) / scale) ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ hx_nn hx_le_r i
      _ = (1 - ((rb : ℝ) / scale) ^ (e + 1)) / (1 - (rb : ℝ) / scale) := by
            rw [geom_sum_eq (ne_of_lt hr_lt_one), ← neg_div_neg_eq]
            congr 1 <;> ring
      _ ≤ 1 / (1 - (rb : ℝ) / scale) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt h1sub_pos)
            have : (0 : ℝ) ≤ ((rb : ℝ) / scale) ^ (e + 1) := by positivity
            linarith
      _ = (1 - (rb : ℝ) / scale)⁻¹ := one_div _
  refine hgeom.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ h1sub_pos (by positivity), one_mul]
  have hg_real : (scale : ℝ) ^ 2 ≤ (gb : ℝ) * ((scale : ℝ) - (rb : ℝ)) := by
    have h' : (scale ^ 2 : ℝ) ≤ (gb * (scale - rb) : ℕ) := by exact_mod_cast hg
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hrlt)] at h'
    exact h'
  have hs : (0 : ℝ) < (scale : ℝ) := by positivity
  have hrew : (gb : ℝ) * (1 - (rb : ℝ) / scale) =
      (gb : ℝ) * ((scale : ℝ) - (rb : ℝ)) / scale := by
    field_simp
  rw [hrew, le_div_iff₀ hs]
  nlinarith

private lemma scale_le_mulCeil {a b : ℕ} (ha : scale ≤ a) (hb : scale ≤ b) :
    scale ≤ mulCeil a b := by
  unfold mulCeil
  have h1 : scale * scale ≤ a * b := Nat.mul_le_mul ha hb
  have h2 : scale * scale ≤ a * b + scale - 1 := by
    have hs : 1 ≤ scale := by decide
    omega
  exact (Nat.le_div_iff_mul_le (by decide)).mpr h2

private lemma scale_le_tailBoundBig (fuel rem : ℕ) : scale ≤ tailBoundBig fuel rem := by
  induction fuel generalizing rem with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold tailBoundBig
    split_ifs
    · exact le_rfl
    · exact scale_le_mulCeil (by decide) (ih _)

private lemma scale_le_tailBound (L : List (ℕ × ℕ × ℕ)) (hL : L.all tableEntryValid = true)
    (rem : ℕ) : scale ≤ tailBound L rem := by
  induction L generalizing rem with
  | nil => exact scale_le_tailBoundBig 10 rem
  | cons hd rest ih =>
    rcases hd with ⟨p, rp, gp⟩
    simp only [List.all_cons, Bool.and_eq_true] at hL
    have hgp : scale ≤ gp := by
      have hv := hL.1
      unfold tableEntryValid at hv
      simp only [decide_eq_true_eq] at hv
      exact hv.2.2.2.2.2.2
    unfold tailBound
    split_ifs
    · exact le_rfl
    · exact scale_le_mulCeil hgp (ih hL.2 _)

private lemma tailBoundBig_sound :
    ∀ fuel rem r : ℕ, 1 ≤ r → r ≤ rem → rem < cutoffP ^ (fuel + 1) →
      (∀ q : ℕ, q.Prime → q ∣ r → cutoffP ≤ q) →
      sigmaReal (-1 / 2) r ≤ (tailBoundBig fuel rem : ℝ) / scale := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem r hr1 hrem hlt hpf
    have hrc : r < cutoffP := by
      rw [zero_add, pow_one] at hlt
      omega
    have hr_eq : r = 1 := by
      by_contra hne
      have hq := Nat.minFac_prime hne
      have hge := hpf r.minFac hq (Nat.minFac_dvd r)
      have hle : r.minFac ≤ r := Nat.minFac_le (by omega)
      omega
    subst hr_eq
    simp [tailBoundBig]
  | succ fuel ih =>
    intro rem r hr1 hrem hlt hpf
    unfold tailBoundBig
    split_ifs with hltc
    · have hr_eq : r = 1 := by
        by_contra hne
        have hq := Nat.minFac_prime hne
        have hge := hpf r.minFac hq (Nat.minFac_dvd r)
        have hle : r.minFac ≤ r := Nat.minFac_le (by omega)
        omega
      subst hr_eq
      simp
    · push Not at hltc
      rcases eq_or_lt_of_le hr1 with rfl | hrgt
      · rw [sigmaReal_one]
        have hge : scale ≤ mulCeil gCutoff (tailBoundBig fuel (rem / cutoffP)) :=
          scale_le_mulCeil (by decide) (scale_le_tailBoundBig _ _)
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast hge
      · set q := r.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hq_ge : cutoffP ≤ q := hpf q hq (Nat.minFac_dvd r)
        set e := r.factorization q
        have he_pos : 1 ≤ e :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hq, Nat.minFac_dvd r⟩))
        set r' := r / q ^ e
        have hsplit : q ^ e * r' = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r q)
        have hcop : Nat.Coprime (q ^ e) r' :=
          (Nat.coprime_ordCompl hq (Nat.ne_of_gt hr1)).pow_left e
        have hr'_pos : 1 ≤ r' := by
          by_contra h0
          have hz : r' = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hsplit
          omega
        have hq_le_qe : cutoffP ≤ q ^ e :=
          hq_ge.trans (Nat.le_self_pow (by omega) q)
        have hr'_le : r' ≤ rem / cutoffP :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by
            calc r' * cutoffP = cutoffP * r' := mul_comm _ _
              _ ≤ q ^ e * r' := Nat.mul_le_mul_right r' hq_le_qe
              _ = r := hsplit
              _ ≤ rem := hrem)
        have hrem_div_lt : rem / cutoffP < cutoffP ^ (fuel + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
          exact hlt
        have hpf' : ∀ p : ℕ, p.Prime → p ∣ r' → cutoffP ≤ p :=
          fun p hp hpd ↦ hpf p hp (hpd.trans ⟨q ^ e, by rw [mul_comm, hsplit]⟩)
        have h1 : sigmaReal (-1 / 2) (q ^ e) ≤ (gCutoff : ℝ) / scale :=
          sigmaReal_neg_half_prime_pow_le_geom (rb := rCutoff) hq hq_ge (by decide) (by decide)
            (by decide) (by decide) e
        have h2 : sigmaReal (-1 / 2) r' ≤ (tailBoundBig fuel (rem / cutoffP) : ℝ) / scale :=
          ih (rem / cutoffP) r' hr'_pos hr'_le hrem_div_lt hpf'
        calc
          sigmaReal (-1 / 2) r = sigmaReal (-1 / 2) (q ^ e) * sigmaReal (-1 / 2) r' := by
            rw [← hsplit, sigmaReal_mul_of_coprime (-1 / 2) hcop]
          _ ≤ ((gCutoff : ℝ) / scale) * ((tailBoundBig fuel (rem / cutoffP) : ℝ) / scale) := by
            gcongr
            exact sigmaReal_nonneg _ _
          _ ≤ (mulCeil gCutoff (tailBoundBig fuel (rem / cutoffP)) : ℝ) / scale :=
            mul_div_scale_le_mulCeil _ _

private lemma list_sorted_gt {p rp gp : ℕ} {rest : List (ℕ × ℕ × ℕ)}
    (hs : tableSorted ((p, rp, gp) :: rest) = true) :
    (∀ q ∈ rest.map Prod.fst, p < q) ∧ tableSorted rest = true := by
  induction rest generalizing p rp gp with
  | nil => simp [tableSorted]
  | cons hd tl ih =>
    rcases hd with ⟨p₂, rp₂, gp₂⟩
    simp only [tableSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ⟨hgt, hst⟩ := ih hs.2
    refine ⟨?_, hs.2⟩
    intro q hq
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hs.1
    · exact hs.1.trans (hgt q hq)

private lemma tailBound_sound (L : List (ℕ × ℕ × ℕ)) (hval : L.all tableEntryValid = true)
    (hsort : tableSorted L = true) (rem r : ℕ) (hr1 : 1 ≤ r) (hrem : r ≤ rem)
    (hrem_lt : rem < cutoffP ^ 11)
    (hpf : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ L.map Prod.fst ∨ cutoffP ≤ q) :
    sigmaReal (-1 / 2) r ≤ (tailBound L rem : ℝ) / scale := by
  induction L generalizing rem r with
  | nil =>
    apply tailBoundBig_sound 10 rem r hr1 hrem hrem_lt
    intro q hq hqd
    rcases hpf q hq hqd with hmem | hge
    · simp at hmem
    · exact hge
  | cons hd rest ih =>
    rcases hd with ⟨p, rp, gp⟩
    simp only [List.all_cons, Bool.and_eq_true] at hval
    have hv := hval.1
    unfold tableEntryValid at hv
    simp only [decide_eq_true_eq] at hv
    rcases hv with ⟨hp7, hp_lt, hp_pr, hrp_lt, hr_sq, hg_sq, hgp_ge⟩
    have ⟨hrest_gt, hrest_sort⟩ := list_sorted_gt hsort
    have hpf_ge_p : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q := by
      intro q hq hqd
      rcases hpf q hq hqd with hmem | hge
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact le_rfl
        · exact le_of_lt (hrest_gt q hmem)
      · omega
    unfold tailBound
    split_ifs with hltp
    · have hr_eq : r = 1 := by
        by_contra hne
        have hq := Nat.minFac_prime hne
        have hge := hpf_ge_p r.minFac hq (Nat.minFac_dvd r)
        have hle : r.minFac ≤ r := Nat.minFac_le (by omega)
        omega
      subst hr_eq
      simp
    · push Not at hltp
      rcases eq_or_lt_of_le hr1 with rfl | hrgt
      · rw [sigmaReal_one]
        have hge : scale ≤ mulCeil gp (tailBound rest (rem / p)) :=
          scale_le_mulCeil hgp_ge (scale_le_tailBound rest hval.2 _)
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast hge
      · set q := r.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hp_le_q : p ≤ q := hpf_ge_p q hq (Nat.minFac_dvd r)
        set e := r.factorization q
        have he_pos : 1 ≤ e :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hq, Nat.minFac_dvd r⟩))
        set r' := r / q ^ e
        have hsplit : q ^ e * r' = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r q)
        have hcop : Nat.Coprime (q ^ e) r' :=
          (Nat.coprime_ordCompl hq (Nat.ne_of_gt hr1)).pow_left e
        have hr'_pos : 1 ≤ r' := by
          by_contra h0
          have hz : r' = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hsplit
          omega
        have hp_le_qe : p ≤ q ^ e := hp_le_q.trans (Nat.le_self_pow (by omega) q)
        have hr'_le : r' ≤ rem / p :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by
            calc r' * p = p * r' := mul_comm _ _
              _ ≤ q ^ e * r' := Nat.mul_le_mul_right r' hp_le_qe
              _ = r := hsplit
              _ ≤ rem := hrem)
        have hrem_div_lt : rem / p < cutoffP ^ 11 :=
          (Nat.div_le_self rem p).trans_lt hrem_lt
        have hpf' : ∀ q' : ℕ, q'.Prime → q' ∣ r' → q' ∈ rest.map Prod.fst ∨ cutoffP ≤ q' := by
          intro q' hq' hq'd
          have hq'r : q' ∣ r := hq'd.trans ⟨q ^ e, by rw [mul_comm, hsplit]⟩
          have hq_le_q' : q ≤ q' := Nat.minFac_le_of_dvd hq'.two_le hq'r
          have hnot_q : ¬ q ∣ r' := Nat.not_dvd_ordCompl hq (Nat.ne_of_gt hr1)
          have hq_ne : q' ≠ q := fun h ↦ hnot_q (h ▸ hq'd)
          have hp_lt_q' : p < q' := lt_of_le_of_lt hp_le_q (lt_of_le_of_ne hq_le_q' (Ne.symm hq_ne))
          rcases hpf q' hq' hq'r with hmem | hge
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · omega
            · exact Or.inl hmem
          · exact Or.inr hge
        have h1 : sigmaReal (-1 / 2) (q ^ e) ≤ (gp : ℝ) / scale :=
          sigmaReal_neg_half_prime_pow_le_geom hq hp_le_q (by omega) hrp_lt hr_sq hg_sq e
        have h2 : sigmaReal (-1 / 2) r' ≤ (tailBound rest (rem / p) : ℝ) / scale :=
          ih hval.2 hrest_sort (rem / p) r' hr'_pos hr'_le hrem_div_lt hpf'
        calc
          sigmaReal (-1 / 2) r = sigmaReal (-1 / 2) (q ^ e) * sigmaReal (-1 / 2) r' := by
            rw [← hsplit, sigmaReal_mul_of_coprime (-1 / 2) hcop]
          _ ≤ ((gp : ℝ) / scale) * ((tailBound rest (rem / p) : ℝ) / scale) := by
            gcongr
            exact sigmaReal_nonneg _ _
          _ ≤ (mulCeil gp (tailBound rest (rem / p)) : ℝ) / scale :=
            mul_div_scale_le_mulCeil _ _

private lemma dfsPowLoop_extract (p rp : ℕ) (hp_pos : 0 < p) (dfsRest : ℕ → ℕ → Bool)
    (curM curU : ℕ) :
    ∀ fuel pe e targetE : ℕ,
      dfsPowLoop p rp dfsRest curM curU fuel pe e = true →
      pe = p ^ e →
      e ≤ targetE →
      curM * p ^ targetE ≤ nmaxHalf →
      dfsRest (curM * p ^ targetE) (mulCeil curU (powBound rp targetE)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro pe e targetE hok
    simp [dfsPowLoop] at hok
  | succ fuel ih =>
    intro pe e targetE hok hpe hle hbound
    unfold dfsPowLoop at hok
    dsimp only at hok
    split_ifs at hok with hgt
    · subst hpe
      have hmono : curM * p ^ e ≤ curM * p ^ targetE :=
        Nat.mul_le_mul_left curM (Nat.pow_le_pow_right hp_pos hle)
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with rfl | hlt
      · subst hpe
        exact hok.1
      · apply ih (pe * p) (e + 1) targetE hok.2 ?_ hlt hbound
        rw [hpe, pow_succ]

private def SurvivesBound (m : ℕ) : Prop :=
  sigmaReal (-1 / 2) m < (threshHalf : ℝ) / scale ∨
    m % 30 ≠ 1 ∨
    (sigmaReal (-1 / 2) m ≤ (408000 : ℝ) / scale ∧
      let n := (m - 1) / 30
      2 ∣ n ∨ 5 ∣ n ∨ 59 ∣ n ∨ 167 ∣ n)

private lemma dfsCheck_sound (L : List (ℕ × ℕ × ℕ)) (hval : L.all tableEntryValid = true)
    (hsort : tableSorted L = true) (curM curU r : ℕ)
    (hcurM : 1 ≤ curM) (hr1 : 1 ≤ r) (hbound : curM * r ≤ nmaxHalf)
    (hcop : Nat.Coprime curM r)
    (hcurU : sigmaReal (-1 / 2) curM ≤ (curU : ℝ) / scale)
    (hpf : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ L.map Prod.fst ∨ cutoffP ≤ q)
    (hok : dfsCheck L curM curU = true) :
    SurvivesBound (curM * r) := by
  induction L generalizing curM curU r with
  | nil =>
    unfold dfsCheck at hok
    split_ifs at hok with hprune
    · left
      have hr_le : r ≤ nmaxHalf / curM :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
      have hrem_lt : nmaxHalf / curM < cutoffP ^ 11 :=
        (Nat.div_le_self _ _).trans_lt (by decide)
      have ht := tailBound_sound [] hval hsort (nmaxHalf / curM) r hr1 hr_le hrem_lt hpf
      calc
        sigmaReal (-1 / 2) (curM * r) = sigmaReal (-1 / 2) curM * sigmaReal (-1 / 2) r :=
          sigmaReal_mul_of_coprime (-1 / 2) hcop
        _ ≤ ((curU : ℝ) / scale) * ((tailBound [] (nmaxHalf / curM) : ℝ) / scale) := by
          gcongr
          exact sigmaReal_nonneg _ _
        _ ≤ (mulCeil curU (tailBound [] (nmaxHalf / curM)) : ℝ) / scale :=
          mul_div_scale_le_mulCeil _ _
        _ < (threshHalf : ℝ) / scale := by
          gcongr
    · unfold leafOk at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      have hr_le : r ≤ nmaxHalf / curM :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
      have hr_lt : r < cutoffP := lt_of_le_of_lt hr_le hok.1
      have hr_eq : r = 1 := by
        by_contra hne
        have hq := Nat.minFac_prime hne
        rcases hpf r.minFac hq (Nat.minFac_dvd r) with hmem | hge
        · simp at hmem
        · have hle : r.minFac ≤ r := Nat.minFac_le (by omega)
          omega
      subst hr_eq
      rw [mul_one]
      rcases hok.2 with hmod | ⟨hu, hdvd⟩
      · exact Or.inr (Or.inl hmod)
      · right; right
        have hu_real : (curU : ℝ) ≤ (408000 : ℝ) := by exact_mod_cast hu
        refine ⟨hcurU.trans (div_le_div_of_nonneg_right hu_real (by positivity)), ?_⟩
        rcases hdvd with h2 | h5 | h59 | h167
        · exact Or.inl (Nat.dvd_of_mod_eq_zero h2)
        · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h5))
        · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h59)))
        · exact Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h167)))
  | cons hd rest ih =>
    rcases hd with ⟨p, rp, gp⟩
    unfold dfsCheck at hok
    split_ifs at hok with hprune
    · left
      have hr_le : r ≤ nmaxHalf / curM :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
      have hrem_lt : nmaxHalf / curM < cutoffP ^ 11 :=
        (Nat.div_le_self _ _).trans_lt (by decide)
      have ht := tailBound_sound ((p, rp, gp) :: rest) hval hsort (nmaxHalf / curM) r hr1 hr_le
        hrem_lt hpf
      calc
        sigmaReal (-1 / 2) (curM * r) = sigmaReal (-1 / 2) curM * sigmaReal (-1 / 2) r :=
          sigmaReal_mul_of_coprime (-1 / 2) hcop
        _ ≤ ((curU : ℝ) / scale) *
              ((tailBound ((p, rp, gp) :: rest) (nmaxHalf / curM) : ℝ) / scale) := by
          gcongr
          exact sigmaReal_nonneg _ _
        _ ≤ (mulCeil curU (tailBound ((p, rp, gp) :: rest) (nmaxHalf / curM)) : ℝ) / scale :=
          mul_div_scale_le_mulCeil _ _
        _ < (threshHalf : ℝ) / scale := by
          gcongr
    · simp only [Bool.and_eq_true] at hok
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have hv := hval.1
      unfold tableEntryValid at hv
      simp only [decide_eq_true_eq] at hv
      rcases hv with ⟨hp7, hp_lt, hp_pr, hrp_lt, hr_sq, hg_sq, hgp_ge⟩
      have ⟨_, hrest_sort⟩ := list_sorted_gt hsort
      set e := r.factorization p
      rcases Nat.eq_zero_or_pos e with he0 | he_pos
      · have hnotp : ¬ p ∣ r := by
          intro hdvd
          have hmem : p ∈ r.primeFactors :=
            (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hp_pr, hdvd⟩
          have hne0 : e ≠ 0 := Finsupp.mem_support_iff.mp hmem
          omega
        have hpf' : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ rest.map Prod.fst ∨ cutoffP ≤ q := by
          intro q hq hqd
          rcases hpf q hq hqd with hmem | hge
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact False.elim (hnotp hqd)
            · exact Or.inl hmem
          · exact Or.inr hge
        exact ih hval.2 hrest_sort curM curU r hcurM hr1 hbound hcop hcurU hpf' hok.1
      · set r' := r / p ^ e
        have hsplit : p ^ e * r' = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
        have hcop_pe_r' : Nat.Coprime (p ^ e) r' :=
          (Nat.coprime_ordCompl hp_pr (Nat.ne_of_gt hr1)).pow_left e
        have hcop_curM_pe : Nat.Coprime curM (p ^ e) :=
          hcop.coprime_dvd_right (Nat.ordProj_dvd r p)
        have hcop_curM_r' : Nat.Coprime curM r' :=
          hcop.coprime_dvd_right ⟨p ^ e, by rw [mul_comm, hsplit]⟩
        have hcop_new : Nat.Coprime (curM * p ^ e) r' := hcop_curM_r'.mul_left hcop_pe_r'
        have hr'_pos : 1 ≤ r' := by
          by_contra h0
          have hz : r' = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hsplit
          omega
        have hcurM_new_pos : 1 ≤ curM * p ^ e :=
          Nat.mul_pos (by omega) (Nat.pow_pos hp_pr.pos)
        have hbound_new : curM * p ^ e * r' ≤ nmaxHalf := by
          rwa [mul_assoc, hsplit]
        have hbound_pe : curM * p ^ e ≤ nmaxHalf :=
          (Nat.le_mul_of_pos_right _ hr'_pos).trans hbound_new
        have hcurU_new : sigmaReal (-1 / 2) (curM * p ^ e) ≤
            (mulCeil curU (powBound rp e) : ℝ) / scale := by
          have hpe_le : sigmaReal (-1 / 2) (p ^ e) ≤ (powBound rp e : ℝ) / scale :=
            sigmaReal_neg_half_prime_pow_le hp_pr
              (rpow_neg_half_le_div hp_pr.pos (by decide) hr_sq) e
          calc
            sigmaReal (-1 / 2) (curM * p ^ e) =
                sigmaReal (-1 / 2) curM * sigmaReal (-1 / 2) (p ^ e) :=
              sigmaReal_mul_of_coprime (-1 / 2) hcop_curM_pe
            _ ≤ ((curU : ℝ) / scale) * ((powBound rp e : ℝ) / scale) := by
              gcongr
              exact sigmaReal_nonneg _ _
            _ ≤ (mulCeil curU (powBound rp e) : ℝ) / scale :=
              mul_div_scale_le_mulCeil _ _
        have hnotp' : ¬ p ∣ r' := Nat.not_dvd_ordCompl hp_pr (Nat.ne_of_gt hr1)
        have hpf' : ∀ q : ℕ, q.Prime → q ∣ r' → q ∈ rest.map Prod.fst ∨ cutoffP ≤ q := by
          intro q hq hqd
          have hqr : q ∣ r := hqd.trans ⟨p ^ e, by rw [mul_comm, hsplit]⟩
          rcases hpf q hq hqr with hmem | hge
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact False.elim (hnotp' hqd)
            · exact Or.inl hmem
          · exact Or.inr hge
        have hok_branch :
            dfsCheck rest (curM * p ^ e) (mulCeil curU (powBound rp e)) = true :=
          dfsPowLoop_extract p rp hp_pr.pos (dfsCheck rest) curM curU 12 p 1 e hok.2
            (pow_one p).symm he_pos hbound_pe
        have hres := ih hval.2 hrest_sort (curM * p ^ e) (mulCeil curU (powBound rp e)) r'
          hcurM_new_pos hr'_pos hbound_new hcop_new hcurU_new hpf' hok_branch
        rwa [mul_assoc, hsplit] at hres

private lemma sigmaReal_neg_half_mono_dvd {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m) :
    sigmaReal (-1 / 2) d ≤ sigmaReal (-1 / 2) m := by
  have hsub : d.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm hd
  rw [sigmaReal_def, sigmaReal_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma sigmaReal_neg_half_prime_pow_two (p : ℕ) (hp : p.Prime) :
    sigmaReal (-1 / 2) (p ^ 2) = 1 + (p : ℝ) ^ (-1 / 2 : ℝ) + (p : ℝ)⁻¹ := by
  rw [sigmaReal_prime_pow_eq_geom_sum (-1 / 2) hp 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  rw [rpow_neg_half_eq_inv_sqrt, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    ← rpow_neg_half_eq_inv_sqrt, add_assoc]

private lemma sigmaReal_neg_half_30_gt :
    (3896919 : ℝ) / 1000000 < sigmaReal (-1 / 2) 30 := by
  have h2 : (7071067 : ℝ) / 10000000 < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 2) (a := 7071067) (b := 10000000)
      (by decide) (by decide) (by decide)
  have h3 : (5773502 : ℝ) / 10000000 < (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 3) (a := 5773502) (b := 10000000)
      (by decide) (by decide) (by decide)
  have h5 : (4472135 : ℝ) / 10000000 < (5 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 5) (a := 4472135) (b := 10000000)
      (by decide) (by decide) (by decide)
  have h30 : sigmaReal (-1 / 2) 30 =
      (1 + (2 : ℝ) ^ (-1 / 2 : ℝ)) * (1 + (3 : ℝ) ^ (-1 / 2 : ℝ)) *
        (1 + (5 : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by decide,
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide)]
    norm_num
  have hlow : ((1 + 7071067 / 10000000) * (1 + 5773502 / 10000000) *
      (1 + 4472135 / 10000000) : ℝ) < sigmaReal (-1 / 2) 30 := by
    rw [h30]
    gcongr
  linarith

private lemma sigmaReal_neg_half_60_gt :
    (419 : ℝ) / 100 < sigmaReal (-1 / 2) 60 := by
  have h2 : (707 : ℝ) / 1000 < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 2) (a := 707) (b := 1000)
      (by decide) (by decide) (by decide)
  have h3 : (577 : ℝ) / 1000 < (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 3) (a := 577) (b := 1000)
      (by decide) (by decide) (by decide)
  have h5 : (447 : ℝ) / 1000 < (5 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 5) (a := 447) (b := 1000)
      (by decide) (by decide) (by decide)
  have h60 : sigmaReal (-1 / 2) 60 =
      (1 + (2 : ℝ) ^ (-1 / 2 : ℝ) + (2 : ℝ)⁻¹) * (1 + (3 : ℝ) ^ (-1 / 2 : ℝ)) *
        (1 + (5 : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by decide,
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_neg_half_prime_pow_two 2 (by decide),
      sigmaReal_prime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide)]
    norm_num
  have hlow : ((1 + 707 / 1000 + 2⁻¹) * (1 + 577 / 1000) * (1 + 447 / 1000) : ℝ) <
      sigmaReal (-1 / 2) 60 := by
    rw [h60]
    gcongr
  linarith

private lemma sigmaReal_neg_half_150_gt :
    (419 : ℝ) / 100 < sigmaReal (-1 / 2) 150 := by
  have h2 : (707 : ℝ) / 1000 < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 2) (a := 707) (b := 1000)
      (by decide) (by decide) (by decide)
  have h3 : (577 : ℝ) / 1000 < (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 3) (a := 577) (b := 1000)
      (by decide) (by decide) (by decide)
  have h5 : (447 : ℝ) / 1000 < (5 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 5) (a := 447) (b := 1000)
      (by decide) (by decide) (by decide)
  have h150 : sigmaReal (-1 / 2) 150 =
      (1 + (2 : ℝ) ^ (-1 / 2 : ℝ)) * (1 + (3 : ℝ) ^ (-1 / 2 : ℝ)) *
        (1 + (5 : ℝ) ^ (-1 / 2 : ℝ) + (5 : ℝ)⁻¹) := by
    rw [show (150 : ℕ) = 2 * 3 * 5 ^ 2 by decide,
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (by decide),
      sigmaReal_neg_half_prime_pow_two 5 (by decide)]
    norm_num
  have hlow : ((1 + 707 / 1000) * (1 + 577 / 1000) * (1 + 447 / 1000 + 5⁻¹) : ℝ) <
      sigmaReal (-1 / 2) 150 := by
    rw [h150]
    gcongr
  linarith

private lemma sigmaReal_neg_half_1770_gt :
    (419 : ℝ) / 100 < sigmaReal (-1 / 2) 1770 := by
  have h59 : (13 : ℝ) / 100 < (59 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 59) (a := 13) (b := 100)
      (by decide) (by decide) (by decide)
  have h1770 : sigmaReal (-1 / 2) 1770 =
      sigmaReal (-1 / 2) 30 * (1 + (59 : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [show (1770 : ℕ) = 30 * 59 by decide,
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (p := 59) (by norm_num)]
    norm_num
  have h30 := sigmaReal_neg_half_30_gt
  have hlow : ((3896919 / 1000000) * (1 + 13 / 100) : ℝ) < sigmaReal (-1 / 2) 1770 := by
    rw [h1770]
    gcongr
  linarith

private lemma sigmaReal_neg_half_5010_gt :
    (419 : ℝ) / 100 < sigmaReal (-1 / 2) 5010 := by
  have h167 : (77 : ℝ) / 1000 < (167 : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa using div_lt_rpow_neg_half (p := 167) (a := 77) (b := 1000)
      (by decide) (by decide) (by decide)
  have h5010 : sigmaReal (-1 / 2) 5010 =
      sigmaReal (-1 / 2) 30 * (1 + (167 : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [show (5010 : ℕ) = 30 * 167 by decide,
      sigmaReal_mul_of_coprime (-1 / 2) (by decide),
      sigmaReal_prime (-1 / 2) (p := 167) (by norm_num)]
    norm_num
  have h30 := sigmaReal_neg_half_30_gt
  have hlow : ((3896919 / 1000000) * (1 + 77 / 1000) : ℝ) < sigmaReal (-1 / 2) 5010 := by
    rw [h5010]
    gcongr
  linarith

private lemma sigmaReal_half_lt_of_neg_half_ratio {a b : ℕ} {c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsqrt : (a : ℝ) < (b : ℝ) * c ^ 2)
    (hratio : sigmaReal (-1 / 2) a * c ≤ sigmaReal (-1 / 2) b) :
    sigmaReal (1 / 2) a < sigmaReal (1 / 2) b := by
  have ha_eq : sigmaReal (1 / 2) a = sigmaReal (-1 / 2) a * √(a : ℝ) := by
    have h := sigmaReal_neg (1 / 2) (Nat.ne_of_gt ha)
    rw [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow] at h
    have hpos : (0 : ℝ) < √(a : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)
    exact ((eq_div_iff (ne_of_gt hpos)).mp h).symm
  have hb_eq : sigmaReal (1 / 2) b = sigmaReal (-1 / 2) b * √(b : ℝ) := by
    have h := sigmaReal_neg (1 / 2) (Nat.ne_of_gt hb)
    rw [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow] at h
    have hpos : (0 : ℝ) < √(b : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
    exact ((eq_div_iff (ne_of_gt hpos)).mp h).symm
  have hrt : √(a : ℝ) < c * √(b : ℝ) := by
    have hsq : (√(a : ℝ)) ^ 2 < (c * √(b : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a), Real.sq_sqrt (Nat.cast_nonneg b)]
      linarith
    have hrhs_nn : 0 ≤ c * √(b : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (a : ℝ)]
  have hpos_sa : 0 < sigmaReal (-1 / 2) a := sigmaReal_pos (-1 / 2) (Nat.ne_of_gt ha)
  have hpos_sb : 0 < √(b : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
  rw [ha_eq, hb_eq]
  calc
    sigmaReal (-1 / 2) a * √(a : ℝ) < sigmaReal (-1 / 2) a * (c * √(b : ℝ)) := by gcongr
    _ = (sigmaReal (-1 / 2) a * c) * √(b : ℝ) := by ring
    _ ≤ sigmaReal (-1 / 2) b * √(b : ℝ) := by gcongr

end HalfBranchAndBound

/-! ### Main Results for Example 2.7 at $s = 1 / 2$ -/

/-- For every integer `1 ≤ n < 2338703`,
`sigmaReal (1 / 2) (30 * n + 1) < sigmaReal (1 / 2) (30 * n)`. -/
theorem sigmaReal_half_thirty_add_one_lt_thirty_of_lt :
    ∀ n : ℕ, 1 ≤ n → n < 2338703 →
      sigmaReal (1 / 2) (30 * n + 1) < sigmaReal (1 / 2) (30 * n) := by
  intro n hn1 hn2
  set m := 30 * n + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ nmaxHalf := by change 30 * n + 1 ≤ 70161089; omega
  have hpf : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ primeTable.map Prod.fst ∨ cutoffP ≤ q := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hq3 : q ≠ 3 := by rintro rfl; omega
    have hq5 : q ≠ 5 := by rintro rfl; omega
    have hq7 : 7 ≤ q := by
      have h2 := hq.two_le
      have hne4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
      have hne6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
      omega
    rcases lt_or_ge q cutoffP with hlt | hge
    · exact Or.inl (primeTable_complete q hq7 hlt hq)
    · exact Or.inr hge
  rcases lt_or_ge m 17017 with hsmall | hlarge
  · have hsig_m : sigmaReal (-1 / 2) m ≤ (318508 : ℝ) / scale := by
      have h := tailBound_sound primeTable primeTable_valid primeTable_sorted 17016 m
        hm_pos (by omega) (by decide) hpf
      rwa [tailBound_17016] at h
    have hsig_30n : (3896919 : ℝ) / 1000000 < sigmaReal (-1 / 2) (30 * n) :=
      sigmaReal_neg_half_30_gt.trans_le
        (sigmaReal_neg_half_mono_dvd (by omega) (dvd_mul_right 30 n))
    refine sigmaReal_half_lt_of_neg_half_ratio (c := (1017 : ℝ) / 1000)
      (by omega) (by omega) (by positivity) ?_ ?_
    · have hnat : (30 * n + 1) * 1000 ^ 2 < (30 * n) * 1017 ^ 2 := by omega
      have hreal : ((30 * n + 1 : ℕ) : ℝ) * (1000 : ℝ) ^ 2 <
          ((30 * n : ℕ) : ℝ) * (1017 : ℝ) ^ 2 := by exact_mod_cast hnat
      rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]
      exact hreal
    · linarith
  · have hsqrt_bound : ((m : ℕ) : ℝ) < ((30 * n : ℕ) : ℝ) * ((100003 : ℝ) / 100000) ^ 2 := by
      have hnat : m * 100000 ^ 2 < (30 * n) * 100003 ^ 2 := by omega
      have hreal : (m : ℝ) * (100000 : ℝ) ^ 2 <
          ((30 * n : ℕ) : ℝ) * (100003 : ℝ) ^ 2 := by exact_mod_cast hnat
      rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]
      exact hreal
    have hsurv : SurvivesBound m := by
      have h := dfsCheck_sound primeTable primeTable_valid primeTable_sorted 1 scale m
        le_rfl hm_pos (by omega) (Nat.coprime_one_left m) (by simp) hpf dfsCheck_root
      rwa [one_mul] at h
    rcases hsurv with hlt | hmod | ⟨hub, hdvd⟩
    · have hsig_30n : (3896919 : ℝ) / 1000000 < sigmaReal (-1 / 2) (30 * n) :=
        sigmaReal_neg_half_30_gt.trans_le
          (sigmaReal_neg_half_mono_dvd (by omega) (dvd_mul_right 30 n))
      refine sigmaReal_half_lt_of_neg_half_ratio (c := (100003 : ℝ) / 100000)
        (by omega) (by omega) (by positivity) hsqrt_bound ?_
      linarith
    · exfalso
      exact hmod (by omega)
    · have hn_eq : (m - 1) / 30 = n := by omega
      have hsig_30n : (419 : ℝ) / 100 < sigmaReal (-1 / 2) (30 * n) := by
        rw [hn_eq] at hdvd
        rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
        · exact sigmaReal_neg_half_60_gt.trans_le
            (sigmaReal_neg_half_mono_dvd (by omega) ⟨k, by omega⟩)
        · exact sigmaReal_neg_half_150_gt.trans_le
            (sigmaReal_neg_half_mono_dvd (by omega) ⟨k, by omega⟩)
        · exact sigmaReal_neg_half_1770_gt.trans_le
            (sigmaReal_neg_half_mono_dvd (by omega) ⟨k, by omega⟩)
        · exact sigmaReal_neg_half_5010_gt.trans_le
            (sigmaReal_neg_half_mono_dvd (by omega) ⟨k, by omega⟩)
      refine sigmaReal_half_lt_of_neg_half_ratio (c := (100003 : ℝ) / 100000)
        (by omega) (by omega) (by positivity) hsqrt_bound ?_
      linarith

/-- For every integer `1 ≤ n ≤ 10^6`,
`sigmaReal (1 / 2) (30 * n + 1) < sigmaReal (1 / 2) (30 * n)`. -/
theorem sigmaReal_half_thirty_add_one_lt_thirty_le_1e6 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 1000000 →
      sigmaReal (1 / 2) (30 * n + 1) < sigmaReal (1 / 2) (30 * n) :=
  fun n hn1 hn2 ↦ sigmaReal_half_thirty_add_one_lt_thirty_of_lt n hn1 (by omega)

/-- `m = 2338703` is the smallest positive integer such that
`sigmaReal (1 / 2) (30 * m + 1) > sigmaReal (1 / 2) (30 * m)`. -/
theorem isLeast_sigmaReal_half_thirty_reversal :
    IsLeast {m : ℕ | 1 ≤ m ∧ sigmaReal (1 / 2) (30 * m + 1) > sigmaReal (1 / 2) (30 * m)}
      2338703 := by
  refine ⟨⟨by decide, sigmaReal_half_thirty_mul_2338703_gt.2.2⟩, ?_⟩
  intro m hm
  by_contra hlt
  push Not at hlt
  have hlt_sig := sigmaReal_half_thirty_add_one_lt_thirty_of_lt m hm.1 hlt
  linarith [hm.2]

end Papers.arxiv_2110_00237
