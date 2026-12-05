module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2110_00237.ExampleA4

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Low-Exponent Switching Indices for Example 2.18

This module formalizes the remaining seven exact switching indices $h(k)$ for
$k \in \{2, 3, 4, 5, 7, 8, 9\}$ from Example 2.18 (`main.tex` lines 488–494) of
Prapanpong Pongsriiam, *"Sums of divisors on arithmetic progressions"*, `arXiv:2110.00237v1`
(`main.tex`, 2021-10-01), completing the characterization of `ie2SwitchSet k` for all integer
exponents $k \ge 2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_nine`: $h(9) = 9997$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_eight`: $h(8) = 9991$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_seven`: $h(7) = 9981$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_five`: $h(5) = 9883$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_four`: $h(4) = 9691$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_three`: $h(3) = 9115$.
* `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_two`: $h(2) = 7207$.

## Source correspondence

`main.tex` (`arXiv:2110.00237v1`, 2021-10-01):
* Example 2.18 (lines 488–494):
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_nine`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_eight`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_seven`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_five`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_four`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_three`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_two`.

## Formalization notes

The printed discrepancy $h(6) = 9955 \ne 9995$ is treated in `Papers.arxiv_2110_00237.ExampleA4`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

/-! ### Integral-Test and Exact Zeta Upper Bounds -/

section ZetaBounds

private lemma sum_add_rpow_neg_le_div {x₀ s : ℝ} (hx₀ : 1 ≤ x₀) (hs : 1 < s) (N : ℕ) :
    ∑ i ∈ Finset.range N, (x₀ + ↑(i + 1)) ^ (-s) ≤ x₀ ^ (1 - s) / (s - 1) := by
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Set.Icc x₀ (x₀ + N)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hx₀_pos.trans_le hx.1) hxy (by linarith)
  have hzero_notMem : (0 : ℝ) ∉ Set.uIcc x₀ (x₀ + N) := by
    rw [Set.uIcc_of_le (by simp)]
    intro h0
    linarith [h0.1]
  have hint_eq : ∫ x in x₀..(x₀ + N), x ^ (-s) =
      (x₀ ^ (1 - s) - (x₀ + N) ^ (1 - s)) / (s - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero_notMem⟩)]
    have h1s : -s + 1 = -(s - 1) := by ring
    have h1s' : 1 - s = -(s - 1) := by ring
    rw [h1s, h1s', div_neg]
    ring
  have hterm_nonneg : 0 ≤ (x₀ + N) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
  have hs_sub_pos : 0 < s - 1 := sub_pos.mpr hs
  calc ∑ i ∈ Finset.range N, (x₀ + ↑(i + 1)) ^ (-s)
      ≤ ∫ x in x₀..(x₀ + N), x ^ (-s) := hanti.sum_le_integral
    _ = (x₀ ^ (1 - s) - (x₀ + N) ^ (1 - s)) / (s - 1) := hint_eq
    _ ≤ x₀ ^ (1 - s) / (s - 1) := by
        gcongr
        linarith

private lemma re_riemannZeta_le_sum_range_add {s : ℝ} (hs : 1 < s) {K : ℕ} (hK : 1 ≤ K) :
    (riemannZeta (s : ℂ)).re ≤
      (∑ i ∈ Finset.range K, ((i : ℝ) + 1) ^ (-s)) + (K : ℝ) ^ (1 - s) / (s - 1) := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have htend := hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat K)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsplit : ∑ i ∈ Finset.range (N + K), ((i : ℝ) + 1) ^ (-s) =
      (∑ i ∈ Finset.range K, ((i : ℝ) + 1) ^ (-s)) +
        ∑ i ∈ Finset.range N, ((K : ℝ) + ↑(i + 1)) ^ (-s) := by
    rw [show N + K = K + N by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hbound := sum_add_rpow_neg_le_div (by exact_mod_cast hK : (1 : ℝ) ≤ (K : ℝ)) hs N
  linarith

private lemma re_riemannZeta_nat_le_sum_range_add {k K : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K) :
    (riemannZeta ((k : ℝ) : ℂ)).re ≤
      (∑ i ∈ Finset.range K, (((i + 1 : ℕ) : ℝ) ^ k)⁻¹) +
        (((K : ℝ) ^ (k - 1))⁻¹) / ((k : ℝ) - 1) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have h := re_riemannZeta_le_sum_range_add hk1 hK
  have hsum_eq : ∑ i ∈ Finset.range K, ((i : ℝ) + 1) ^ (-(k : ℝ)) =
      ∑ i ∈ Finset.range K, (((i + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    push_cast
    rfl
  have htail_eq : (K : ℝ) ^ (1 - (k : ℝ)) = ((K : ℝ) ^ (k - 1))⁻¹ := by
    rw [show (1 - (k : ℝ)) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; ring,
      Real.rpow_neg (Nat.cast_nonneg K), Real.rpow_natCast]
  rwa [hsum_eq, htail_eq] at h

private lemma re_riemannZeta_two_le :
    (riemannZeta ((2 : ℝ) : ℂ)).re ≤ (3141593 / 1000000 : ℝ) ^ 2 / 6 := by
  have hζ2_eq : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, riemannZeta_two]
    norm_cast
  have hπ_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  have hpow : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hπ_lt.le 2
  rw [hζ2_eq]
  linarith

private lemma re_riemannZeta_four_le :
    (riemannZeta ((4 : ℝ) : ℂ)).re ≤ (3141593 / 1000000 : ℝ) ^ 4 / 90 := by
  have hζ4_eq : riemannZeta ((4 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 4 / 90 := by
    have h := riemannZeta_two_mul_nat (k := 2) (by decide)
    rw [show (2 * ((2 : ℕ) : ℂ)) = ((4 : ℝ) : ℂ) by norm_num] at h
    rw [h, show 2 * 2 = 4 by decide, bernoulli_eq_bernoulli'_of_ne_one (by decide),
      bernoulli'_four]
    norm_num [Nat.factorial]
    ring
  have hre : (riemannZeta ((4 : ℝ) : ℂ)).re = Real.pi ^ 4 / 90 := by
    rw [hζ4_eq]
    norm_cast
  have hπ_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num] using Real.pi_lt_d6
  have hpow : Real.pi ^ 4 ≤ (3141593 / 1000000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ Real.pi_pos.le hπ_lt.le 4
  rw [hre]
  linarith

end ZetaBounds

/-! ### Prime-Power Euler-Factor Exclusion Bound -/

section PrimePowerExclusion

private lemma list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β]
    (L : List α) (g : α → β) :
    (L.map g).prod = ∏ i : Fin L.length, g L[i] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    rw [ih]
    rfl

private lemma sigmaReal_neg_le_prod_one_sub_mul_re_riemannZeta
    {s : ℝ} (hs : 1 < s) (m : ℕ)
    (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (hL : ∀ pa ∈ L, pa.1.Prime ∧ 1 ≤ pa.2 ∧ ¬ pa.1 ^ pa.2 ∣ m) :
    sigmaReal (-s) m ≤
      (L.map fun pa ↦ 1 - ((pa.1 : ℝ) ^ pa.2) ^ (-s)).prod * (riemannZeta (s : ℂ)).re := by
  let r : Fin L.length → ℝ := fun i ↦ ((L[i].1 : ℝ) ^ L[i].2) ^ (-s)
  have hprime : ∀ i : Fin L.length, L[i].1.Prime := fun i ↦ (hL L[i] (List.getElem_mem _)).1
  have hexp : ∀ i : Fin L.length, 1 ≤ L[i].2 := fun i ↦ (hL L[i] (List.getElem_mem _)).2.1
  have hndvd : ∀ i : Fin L.length, ¬ L[i].1 ^ L[i].2 ∣ m :=
    fun i ↦ (hL L[i] (List.getElem_mem _)).2.2
  have hprime_inj : ∀ i j : Fin L.length, L[i].1 = L[j].1 → i = j := by
    intro i j hij
    have hi : i.1 < (L.map Prod.fst).length := by simp
    have hj : j.1 < (L.map Prod.fst).length := by simp
    exact Fin.ext ((hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp (by simpa using hij))
  have hstep : ∀ N : ℕ,
      sigmaReal (-s) m * ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j ≤
        (riemannZeta (s : ℂ)).re := by
    intro N
    let φ : ℕ × (Fin L.length → Fin N) → ℕ :=
      fun x ↦ x.1 * ∏ i : Fin L.length, (L[i].1 ^ L[i].2) ^ (x.2 i : ℕ)
    let S : Finset (ℕ × (Fin L.length → Fin N)) := m.divisors ×ˢ Finset.univ
    have hprod_ne : ∀ f : Fin L.length → Fin N,
        (∏ i : Fin L.length, (L[i].1 ^ L[i].2) ^ (f i : ℕ)) ≠ 0 := fun f ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (pow_ne_zero _ (hprime i).ne_zero)
    have hfac_φ : ∀ d ∈ m.divisors, ∀ (f : Fin L.length → Fin N) (i : Fin L.length),
        (φ (d, f)).factorization L[i].1 = d.factorization L[i].1 + L[i].2 * (f i : ℕ) := by
      intro d hd f i
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hterm0 : ∀ j ∈ (Finset.univ : Finset (Fin L.length)),
          (L[j].1 ^ L[j].2) ^ (f j : ℕ) ≠ 0 := fun j _ ↦
        pow_ne_zero _ (pow_ne_zero _ (hprime j).ne_zero)
      change (d * ∏ j : Fin L.length, (L[j].1 ^ L[j].2) ^ (f j : ℕ)).factorization L[i].1 = _
      rw [Nat.factorization_mul hd0 (hprod_ne f), Nat.factorization_prod hterm0,
        Finsupp.add_apply]
      congr 1
      change (Finsupp.applyAddHom L[i].1)
        (∑ j : Fin L.length, ((L[j].1 ^ L[j].2) ^ (f j : ℕ)).factorization) = _
      rw [map_sum, Finset.sum_eq_single i]
      · change ((L[i].1 ^ L[i].2) ^ (f i : ℕ)).factorization L[i].1 = _
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, (hprime i).factorization,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        change ((L[j].1 ^ L[j].2) ^ (f j : ℕ)).factorization L[i].1 = 0
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, (hprime j).factorization,
          Finsupp.single_eq_of_ne (fun hEq ↦ hji (hprime_inj j i hEq.symm)), smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hfac_lt : ∀ d ∈ m.divisors, ∀ i : Fin L.length, d.factorization L[i].1 < L[i].2 := by
      intro d hd i
      by_contra! hge
      have hdvd1 : L[i].1 ^ L[i].2 ∣ d :=
        (Nat.pow_dvd_pow L[i].1 hge).trans (Nat.ordProj_dvd d L[i].1)
      exact hndvd i (hdvd1.trans (Nat.dvd_of_mem_divisors hd))
    have hinj : Set.InjOn φ S := by
      rintro ⟨d₁, f₁⟩ hx₁ ⟨d₂, f₂⟩ hx₂ hEq
      have hd₁ : d₁ ∈ m.divisors := (Finset.mem_product.mp hx₁).1
      have hd₂ : d₂ ∈ m.divisors := (Finset.mem_product.mp hx₂).1
      have hf : f₁ = f₂ := by
        funext i
        apply Fin.ext
        have hval : d₁.factorization L[i].1 + L[i].2 * (f₁ i : ℕ) =
            d₂.factorization L[i].1 + L[i].2 * (f₂ i : ℕ) := by
          rw [← hfac_φ d₁ hd₁ f₁ i, ← hfac_φ d₂ hd₂ f₂ i, hEq]
        have ha : 0 < L[i].2 := by have := hexp i; omega
        have hq₁ : (d₁.factorization L[i].1 + L[i].2 * (f₁ i : ℕ)) / L[i].2 = (f₁ i : ℕ) := by
          rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (hfac_lt d₁ hd₁ i), zero_add]
        have hq₂ : (d₂.factorization L[i].1 + L[i].2 * (f₂ i : ℕ)) / L[i].2 = (f₂ i : ℕ) := by
          rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (hfac_lt d₂ hd₂ i), zero_add]
        rw [← hq₁, hval, hq₂]
      subst hf
      have hd_eq : d₁ = d₂ := mul_right_cancel₀ (hprod_ne f₁) hEq
      subst hd_eq
      rfl
    have hsum_eq :
        sigmaReal (-s) m * ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j =
          ∑ x ∈ S, ((φ x : ℕ) : ℝ) ^ (-s) := by
      have hgeom : ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j =
          ∑ f : Fin L.length → Fin N, ∏ i : Fin L.length, (r i) ^ (f i : ℕ) := by
        calc ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j
            = ∏ i : Fin L.length, ∑ j : Fin N, (r i) ^ (j : ℕ) :=
              Finset.prod_congr rfl fun i _ ↦
                (Fin.sum_univ_eq_sum_range (fun j ↦ (r i) ^ j) N).symm
          _ = ∑ f : Fin L.length → Fin N, ∏ i : Fin L.length, (r i) ^ (f i : ℕ) :=
              Fintype.prod_sum fun i (j : Fin N) ↦ (r i) ^ (j : ℕ)
      rw [sigmaReal_def, hgeom, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (x.1 : ℝ) ^ (-s) * ∏ i : Fin L.length, (r i) ^ (x.2 i : ℕ) =
        ((x.1 * ∏ i : Fin L.length, (L[i].1 ^ L[i].2) ^ (x.2 i : ℕ) : ℕ) : ℝ) ^ (-s)
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      congr 1
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun i _ ↦ Nat.cast_nonneg _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast ((L[i].1 : ℝ) ^ L[i].2),
        ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity),
        Real.rpow_natCast]
    have hsum_zeta := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs
    calc sigmaReal (-s) m * ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j
        = ∑ x ∈ S, ((φ x : ℕ) : ℝ) ^ (-s) := hsum_eq
      _ = ∑ k ∈ S.image φ, (k : ℝ) ^ (-s) :=
          (Finset.sum_image (f := fun k : ℕ ↦ (k : ℝ) ^ (-s))
            (fun _ hx _ hy h ↦ hinj hx hy h)).symm
      _ ≤ ∑' k : ℕ, (k : ℝ) ^ (-s) :=
          hsum_zeta.summable.sum_le_tsum (S.image φ) fun _ _ ↦ by positivity
      _ = (riemannZeta (s : ℂ)).re := hsum_zeta.tsum_eq
  have hr_nonneg : ∀ i : Fin L.length, 0 ≤ r i := fun i ↦ by positivity
  have hr_lt_one : ∀ i : Fin L.length, r i < 1 := by
    intro i
    have hbase : (1 : ℝ) < (L[i].1 : ℝ) ^ L[i].2 := by
      have hp2 : (2 : ℕ) ≤ L[i].1 ^ L[i].2 :=
        (hprime i).two_le.trans (Nat.le_self_pow (by have := hexp i; omega) _)
      have : (2 : ℝ) ≤ ((L[i].1 ^ L[i].2 : ℕ) : ℝ) := by exact_mod_cast hp2
      push_cast at this
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hbase (by linarith)
  have htend_prod :
      Filter.Tendsto (fun N ↦ ∏ i : Fin L.length, ∑ j ∈ Finset.range N, (r i) ^ j)
        Filter.atTop (nhds (∏ i : Fin L.length, (1 - r i)⁻¹)) := by
    induction (Finset.univ : Finset (Fin L.length)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.prod_cons]
      exact ((hasSum_geometric_of_lt_one (hr_nonneg a) (hr_lt_one a)).tendsto_sum_nat).mul ih
  have hlim : sigmaReal (-s) m * ∏ i : Fin L.length, (1 - r i)⁻¹ ≤ (riemannZeta (s : ℂ)).re :=
    le_of_tendsto (htend_prod.const_mul (sigmaReal (-s) m)) (Filter.Eventually.of_forall hstep)
  have hpos_prod : 0 < ∏ i : Fin L.length, (1 - r i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hr_lt_one i)
  rw [Finset.prod_inv_distrib] at hlim
  have hbound : sigmaReal (-s) m ≤ (∏ i : Fin L.length, (1 - r i)) * (riemannZeta (s : ℂ)).re := by
    have hmul := mul_le_mul_of_nonneg_left hlim hpos_prod.le
    have hne : (∏ i : Fin L.length, (1 - r i)) ≠ 0 := hpos_prod.ne'
    calc sigmaReal (-s) m
        = (∏ i : Fin L.length, (1 - r i)) *
            (sigmaReal (-s) m * (∏ i : Fin L.length, (1 - r i))⁻¹) := by field_simp
      _ ≤ (∏ i : Fin L.length, (1 - r i)) * (riemannZeta (s : ℂ)).re := hmul
  rw [list_map_prod_eq_fin_prod L fun pa ↦ 1 - ((pa.1 : ℝ) ^ pa.2) ^ (-s)]
  exact hbound

private lemma sigmaReal_lt_of_excl {k : ℕ} (hk : 2 ≤ k) {n nMax : ℕ} (hnle : n ≤ nMax)
    {B : ℝ} (hB_ge : (riemannZeta ((k : ℝ) : ℂ)).re ≤ B)
    (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (hL : ∀ pa ∈ L, pa.1.Prime ∧ 1 ≤ pa.2 ∧ ¬ pa.1 ^ pa.2 ∣ 5 * n + 1)
    (hnum : (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
      (((5 * nMax + 1 : ℕ) : ℝ) / ((2 * nMax + 29999 : ℕ) : ℝ)) ^ k < 1) :
    sigmaReal (k : ℝ) (5 * n + 1) < sigmaReal (k : ℝ) (2 * n + 29999) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hx_pos : (0 : ℝ) < ((5 * n + 1 : ℕ) : ℝ) := by positivity
  have hy_pos : (0 : ℝ) < ((2 * n + 29999 : ℕ) : ℝ) := by positivity
  have hyM_pos : (0 : ℝ) < ((2 * nMax + 29999 : ℕ) : ℝ) := by positivity
  have hratio_le : ((5 * n + 1 : ℕ) : ℝ) / ((2 * n + 29999 : ℕ) : ℝ) ≤
      ((5 * nMax + 1 : ℕ) : ℝ) / ((2 * nMax + 29999 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hy_pos hyM_pos]
    exact_mod_cast (by nlinarith only [hnle] :
      (5 * n + 1) * (2 * nMax + 29999) ≤ (5 * nMax + 1) * (2 * n + 29999))
  have hpow_le : (((5 * n + 1 : ℕ) : ℝ) / ((2 * n + 29999 : ℕ) : ℝ)) ^ k ≤
      (((5 * nMax + 1 : ℕ) : ℝ) / ((2 * nMax + 29999 : ℕ) : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) hratio_le k
  have hmap_eq : (L.map fun pa ↦ 1 - ((pa.1 : ℝ) ^ pa.2) ^ (-(k : ℝ))) =
      L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹ :=
    List.map_congr_left fun pa _ ↦ by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← pow_mul]
  have hP_nonneg : 0 ≤ (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod := by
    refine List.prod_nonneg fun y hy ↦ ?_
    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hy
    have hp1 : (1 : ℝ) ≤ (pa.1 : ℝ) := by exact_mod_cast (hL pa hpa).1.one_le
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hp1 (n := pa.2 * k))]
  have hB_nonneg : 0 ≤ B := (zero_lt_one.trans (Real.one_lt_re_riemannZeta hk1)).le.trans hB_ge
  have hneg_le : sigmaReal (-(k : ℝ)) (5 * n + 1) ≤
      (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B := by
    have h1 := sigmaReal_neg_le_prod_one_sub_mul_re_riemannZeta hk1 (5 * n + 1) L hnd hL
    rw [hmap_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hB_ge hP_nonneg)
  have hσx : sigmaReal (k : ℝ) (5 * n + 1) ≤
      (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
        ((5 * n + 1 : ℕ) : ℝ) ^ k := by
    have hdiv := sigmaReal_div_rpow_eq_sigmaReal_neg (k : ℝ) (n := 5 * n + 1) (by omega)
    rw [Real.rpow_natCast] at hdiv
    rw [← hdiv] at hneg_le
    exact (div_le_iff₀ (pow_pos hx_pos k)).mp hneg_le
  have hσy : ((2 * n + 29999 : ℕ) : ℝ) ^ k ≤ sigmaReal (k : ℝ) (2 * n + 29999) := by
    have h1 := one_le_sigmaReal_div_rpow (k : ℝ) (n := 2 * n + 29999) (by omega)
    rw [Real.rpow_natCast] at h1
    rwa [le_div_iff₀ (pow_pos hy_pos k), one_mul] at h1
  have hy_pow_pos : 0 < ((2 * n + 29999 : ℕ) : ℝ) ^ k := pow_pos hy_pos k
  calc sigmaReal (k : ℝ) (5 * n + 1)
      ≤ (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
          ((5 * n + 1 : ℕ) : ℝ) ^ k := hσx
    _ = ((L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
          (((5 * n + 1 : ℕ) : ℝ) / ((2 * n + 29999 : ℕ) : ℝ)) ^ k) *
          ((2 * n + 29999 : ℕ) : ℝ) ^ k := by
        rw [div_pow]
        field_simp
    _ ≤ ((L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
          (((5 * nMax + 1 : ℕ) : ℝ) / ((2 * nMax + 29999 : ℕ) : ℝ)) ^ k) *
          ((2 * n + 29999 : ℕ) : ℝ) ^ k := by gcongr
    _ < 1 * ((2 * n + 29999 : ℕ) : ℝ) ^ k := mul_lt_mul_of_pos_right hnum hy_pow_pos
    _ = ((2 * n + 29999 : ℕ) : ℝ) ^ k := one_mul _
    _ ≤ sigmaReal (k : ℝ) (2 * n + 29999) := hσy

private lemma false_of_excl {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : n ∈ ie2SwitchSet (k : ℝ))
    (nMax : ℕ) (hnle : n ≤ nMax) {B : ℝ} (hB_ge : (riemannZeta ((k : ℝ) : ℂ)).re ≤ B)
    (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (hL : ∀ pa ∈ L, pa.1.Prime ∧ 1 ≤ pa.2 ∧ ¬ pa.1 ^ pa.2 ∣ 5 * n + 1)
    (hnum : (L.map fun pa ↦ (1 : ℝ) - ((pa.1 : ℝ) ^ (pa.2 * k))⁻¹).prod * B *
      (((5 * nMax + 1 : ℕ) : ℝ) / ((2 * nMax + 29999 : ℕ) : ℝ)) ^ k < 1) :
    False := by
  rw [mem_ie2SwitchSet_iff] at hn
  exact absurd hn.2 (sigmaReal_lt_of_excl hk hnle hB_ge L hnd hL hnum).not_gt

end PrimePowerExclusion

/-! ### Primality Certificates and Switching Witnesses -/

section PrimalityAndWitnesses

private lemma prime_of_not_dvd_Icc {p M : ℕ} (hp2 : 2 ≤ p) (hM : p < (M + 1) ^ 2)
    (hdvd : ∀ d ∈ Finset.Icc 2 M, ¬ d ∣ p) : p.Prime := by
  by_contra hnp
  have hmin_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_le : p.minFac ≤ M := by
    have hsq : p.minFac ^ 2 ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    by_contra! hgt
    have hge_sq : (M + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
    omega
  exact hdvd p.minFac (Finset.mem_Icc.mpr ⟨hmin_ge, hmin_le⟩) (Nat.minFac_dvd p)

private lemma not_dvd_Icc_of_two_chunks {n a b c : ℕ}
    (h1 : ∀ d ∈ Finset.Icc a b, ¬ d ∣ n)
    (h2 : ∀ d ∈ Finset.Icc (b + 1) c, ¬ d ∣ n) :
    ∀ d ∈ Finset.Icc a c, ¬ d ∣ n := by
  intro d hd
  rw [Finset.mem_Icc] at hd
  rcases le_or_gt d b with hdb | hdb
  · exact h1 d (Finset.mem_Icc.mpr ⟨hd.1, hdb⟩)
  · exact h2 d (Finset.mem_Icc.mpr ⟨hdb, hd.2⟩)

private lemma sigmaReal_nat_prime (k p : ℕ) (hp : p.Prime) :
    sigmaReal (k : ℝ) p = 1 + (p : ℝ) ^ k := by
  rw [sigmaReal_prime _ hp, Real.rpow_natCast]

private lemma sigmaReal_nat_prime_pow (k p a : ℕ) (hp : p.Prime) :
    sigmaReal (k : ℝ) (p ^ a) = ∑ i ∈ Finset.range (a + 1), ((p : ℝ) ^ k) ^ i := by
  rw [sigmaReal_prime_pow_eq_geom_sum _ hp, Real.rpow_natCast]

private lemma prime_2777 : (2777 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 52) (by decide) (by decide) (by decide)

private lemma prime_49993 : (49993 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 223) (by decide) (by decide)
    (not_dvd_Icc_of_two_chunks (b := 112) (by decide) (by decide))

private lemma prime_181 : (181 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 13) (by decide) (by decide) (by decide)

private lemma prime_151 : (151 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 12) (by decide) (by decide) (by decide)

private lemma prime_331 : (331 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 18) (by decide) (by decide) (by decide)

private lemma prime_24953 : (24953 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 157) (by decide) (by decide)
    (not_dvd_Icc_of_two_chunks (b := 80) (by decide) (by decide))

private lemma prime_1063 : (1063 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 32) (by decide) (by decide) (by decide)

private lemma prime_269 : (269 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 16) (by decide) (by decide) (by decide)

private lemma prime_673 : (673 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 25) (by decide) (by decide) (by decide)

private lemma prime_211 : (211 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 14) (by decide) (by decide) (by decide)

private lemma prime_2837 : (2837 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 53) (by decide) (by decide) (by decide)

private lemma prime_1931 : (1931 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 43) (by decide) (by decide) (by decide)

private lemma mem_ie2SwitchSet_nine_9997 : 9997 ∈ ie2SwitchSet 9 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
    show 5 * 9997 + 1 = 2 * 3 ^ 2 * 2777 by decide,
    show 2 * 9997 + 29999 = 49993 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime_pow _ _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_2777, sigmaReal_nat_prime _ _ prime_49993]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma mem_ie2SwitchSet_eight_9991 : 9991 ∈ ie2SwitchSet 8 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
    show 5 * 9991 + 1 = 2 ^ 2 * 3 * 23 * 181 by decide,
    show 2 * 9991 + 29999 = 151 * 331 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime_pow _ _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ prime_181,
    sigmaReal_nat_prime _ _ prime_151, sigmaReal_nat_prime _ _ prime_331]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma mem_ie2SwitchSet_seven_9981 : 9981 ∈ ie2SwitchSet 7 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
    show 5 * 9981 + 1 = 2 * 24953 by decide,
    show 2 * 9981 + 29999 = 47 * 1063 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ prime_24953,
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ prime_1063]
  norm_num

private lemma mem_ie2SwitchSet_five_9883 : 9883 ∈ ie2SwitchSet 5 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    show 5 * 9883 + 1 = 2 ^ 3 * 3 * 29 * 71 by decide,
    show 2 * 9883 + 29999 = 5 * 37 * 269 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime_pow _ _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_269]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma mem_ie2SwitchSet_four_9691 : 9691 ∈ ie2SwitchSet 4 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    show 5 * 9691 + 1 = 2 ^ 3 * 3 ^ 2 * 673 by decide,
    show 2 * 9691 + 29999 = 19 * 23 * 113 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime_pow _ _ _ (by decide), sigmaReal_nat_prime_pow _ _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_673, sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma mem_ie2SwitchSet_three_9115 : 9115 ∈ ie2SwitchSet 3 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show 5 * 9115 + 1 = 2 ^ 3 * 3 ^ 3 * 211 by decide,
    show 2 * 9115 + 29999 = 17 * 2837 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime_pow _ _ _ (by decide), sigmaReal_nat_prime_pow _ _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_211, sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_2837]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma mem_ie2SwitchSet_two_7207 : 7207 ∈ ie2SwitchSet 2 := by
  rw [mem_ie2SwitchSet_iff]
  refine ⟨by decide, ?_⟩
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show 5 * 7207 + 1 = 2 ^ 2 * 3 ^ 2 * 7 * 11 * 13 by decide,
    show 2 * 7207 + 29999 = 23 * 1931 by decide,
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide), sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_nat_prime_pow _ _ _ (by decide), sigmaReal_nat_prime_pow _ _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ (by decide), sigmaReal_nat_prime _ _ (by decide),
    sigmaReal_nat_prime _ _ prime_1931]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end PrimalityAndWitnesses

/-! ### Exact Switching Indices for `k ∈ {2, 3, 4, 5, 7, 8, 9}` -/

section SwitchingIndices

/-- Exact switching index at `s = 9`: the least positive integer `n` satisfying
`sigmaReal 9 (5 * n + 1) > sigmaReal 9 (2 * n + 29999)` is `9997`. -/
theorem isLeast_ie2SwitchSet_nine : IsLeast (ie2SwitchSet 9) 9997 := by
  refine ⟨mem_ie2SwitchSet_nine_9997, fun n hn ↦ ?_⟩
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have hζ : (riemannZeta ((9 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 9)⁻¹ + ((3 : ℝ) ^ 9)⁻¹ + ((3 : ℝ) ^ 8)⁻¹ / 8 := by
    have h := re_riemannZeta_nat_le_sum_range_add (k := 9) (K := 3) (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    linarith
  rcases le_or_gt n 9995 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9995 hn_le hζ [] (by decide) (by simp) (by norm_num)
  · have hn_eq : n = 9996 := by omega
    subst hn_eq
    exact false_of_excl (by decide) hn 9996 le_rfl hζ [(2, 1)] (by decide) (by decide)
      (by norm_num)

/-- Exact switching index at `s = 8`: the least positive integer `n` satisfying
`sigmaReal 8 (5 * n + 1) > sigmaReal 8 (2 * n + 29999)` is `9991`. -/
theorem isLeast_ie2SwitchSet_eight : IsLeast (ie2SwitchSet 8) 9991 := by
  refine ⟨mem_ie2SwitchSet_eight_9991, fun n hn ↦ ?_⟩
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have hζ : (riemannZeta ((8 : ℝ) : ℂ)).re ≤ 1 + ((2 : ℝ) ^ 8)⁻¹ + ((2 : ℝ) ^ 7)⁻¹ / 7 := by
    have h := re_riemannZeta_nat_le_sum_range_add (k := 8) (K := 2) (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    linarith
  rcases le_or_gt n 9988 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9988 hn_le hζ [] (by decide) (by simp) (by norm_num)
  · rcases (by omega : n = 9989 ∨ n = 9990) with rfl | rfl
    · exact false_of_excl (by decide) hn 9989 le_rfl hζ [(3, 1)] (by decide) (by decide)
        (by norm_num)
    · exact false_of_excl (by decide) hn 9990 le_rfl hζ [(2, 1)] (by decide) (by decide)
        (by norm_num)

/-- Exact switching index at `s = 7`: the least positive integer `n` satisfying
`sigmaReal 7 (5 * n + 1) > sigmaReal 7 (2 * n + 29999)` is `9981`. -/
theorem isLeast_ie2SwitchSet_seven : IsLeast (ie2SwitchSet 7) 9981 := by
  refine ⟨mem_ie2SwitchSet_seven_9981, fun n hn ↦ ?_⟩
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have hζ : (riemannZeta ((7 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 7)⁻¹ + ((3 : ℝ) ^ 7)⁻¹ + ((3 : ℝ) ^ 6)⁻¹ / 6 := by
    have h := re_riemannZeta_nat_le_sum_range_add (k := 7) (K := 3) (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    linarith
  rcases le_or_gt n 9979 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9979 hn_le hζ [] (by decide) (by simp) (by norm_num)
  · have hn_eq : n = 9980 := by omega
    subst hn_eq
    exact false_of_excl (by decide) hn 9980 le_rfl hζ [(2, 1)] (by decide) (by decide)
      (by norm_num)

/-- Exact switching index at `s = 5`: the least positive integer `n` satisfying
`sigmaReal 5 (5 * n + 1) > sigmaReal 5 (2 * n + 29999)` is `9883`. -/
theorem isLeast_ie2SwitchSet_five : IsLeast (ie2SwitchSet 5) 9883 := by
  refine ⟨mem_ie2SwitchSet_five_9883, fun n hn ↦ ?_⟩
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have hζ : (riemannZeta ((5 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 5)⁻¹ + ((3 : ℝ) ^ 5)⁻¹ + ((4 : ℝ) ^ 5)⁻¹ + ((4 : ℝ) ^ 4)⁻¹ / 4 := by
    have h := re_riemannZeta_nat_le_sum_range_add (k := 5) (K := 4) (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    linarith
  have h5 : ¬ 5 ∣ 5 * n + 1 := by omega
  rcases le_or_gt n 9879 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9879 hn_le hζ [(5, 1)] (by decide)
      (by simp [Nat.prime_five, h5]) (by norm_num)
  · have h4 : ¬ 4 ∣ 5 * n + 1 := by omega
    exact false_of_excl (by decide) hn 9882 (by omega) hζ [(2, 2), (5, 1)] (by decide)
      (by simp [Nat.prime_two, Nat.prime_five, h4, h5]) (by norm_num)

/-- Exact switching index at `s = 4`: the least positive integer `n` satisfying
`sigmaReal 4 (5 * n + 1) > sigmaReal 4 (2 * n + 29999)` is `9691`. -/
theorem isLeast_ie2SwitchSet_four : IsLeast (ie2SwitchSet 4) 9691 := by
  refine ⟨mem_ie2SwitchSet_four_9691, fun n hn ↦ ?_⟩
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have h5 : ¬ 5 ∣ 5 * n + 1 := by omega
  rcases le_or_gt n 9683 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9683 hn_le re_riemannZeta_four_le [(5, 1)] (by decide)
      (by simp [Nat.prime_five, h5]) (by norm_num)
  · by_cases h3 : 3 ∣ 5 * n + 1
    · have h4 : ¬ 4 ∣ 5 * n + 1 := by
        rcases h3 with ⟨q, hq⟩
        omega
      exact false_of_excl (by decide) hn 9690 (by omega) re_riemannZeta_four_le [(2, 2), (5, 1)]
        (by decide) (by simp [Nat.prime_two, Nat.prime_five, h4, h5]) (by norm_num)
    · exact false_of_excl (by decide) hn 9690 (by omega) re_riemannZeta_four_le [(3, 1)]
        (by decide) (by simp [Nat.prime_three, h3]) (by norm_num)

/-- Exact switching index at `s = 3`: the least positive integer `n` satisfying
`sigmaReal 3 (5 * n + 1) > sigmaReal 3 (2 * n + 29999)` is `9115`. -/
theorem isLeast_ie2SwitchSet_three : IsLeast (ie2SwitchSet 3) 9115 := by
  refine ⟨mem_ie2SwitchSet_three_9115, fun n hn ↦ ?_⟩
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have hζ : (riemannZeta ((3 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 3)⁻¹ + ((3 : ℝ) ^ 3)⁻¹ + ((4 : ℝ) ^ 3)⁻¹ + ((5 : ℝ) ^ 3)⁻¹ +
        ((6 : ℝ) ^ 3)⁻¹ + ((7 : ℝ) ^ 3)⁻¹ + ((8 : ℝ) ^ 3)⁻¹ + ((8 : ℝ) ^ 2)⁻¹ / 2 := by
    have h := re_riemannZeta_nat_le_sum_range_add (k := 3) (K := 8) (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    linarith
  have h5 : ¬ 5 ∣ 5 * n + 1 := by omega
  rcases le_or_gt n 9080 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 9080 hn_le hζ [(5, 1)] (by decide)
      (by simp [Nat.prime_five, h5]) (by norm_num)
  · by_cases h3 : 3 ∣ 5 * n + 1
    · by_cases h4 : 4 ∣ 5 * n + 1
      · obtain ⟨q, hq⟩ : 12 ∣ 5 * n + 1 :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h4
        rcases (by clear h3 h4 h5; omega : n = 9091 ∨ n = 9103) with rfl | rfl
        · exact false_of_excl (by decide) hn 9091 le_rfl hζ [(5, 1), (7, 1)] (by decide)
            (by decide) (by norm_num)
        · exact false_of_excl (by decide) hn 9103 le_rfl hζ [(2, 3), (3, 2), (5, 1), (7, 1)]
            (by decide) (by decide) (by norm_num)
      · exact false_of_excl (by decide) hn 9114 (by omega) hζ [(2, 2), (5, 1)] (by decide)
          (by simp [Nat.prime_two, Nat.prime_five, h4, h5]) (by norm_num)
    · exact false_of_excl (by decide) hn 9114 (by omega) hζ [(3, 1)] (by decide)
        (by simp [Nat.prime_three, h3]) (by norm_num)

/-- Exact switching index at `s = 2`: the least positive integer `n` satisfying
`sigmaReal 2 (5 * n + 1) > sigmaReal 2 (2 * n + 29999)` is `7207`. -/
theorem isLeast_ie2SwitchSet_two : IsLeast (ie2SwitchSet 2) 7207 := by
  refine ⟨mem_ie2SwitchSet_two_7207, fun n hn ↦ ?_⟩
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at hn
  by_contra! hlt
  have h5 : ¬ 5 ∣ 5 * n + 1 := by omega
  rcases le_or_gt n 7003 with hn_le | hn_gt
  · exact false_of_excl (by decide) hn 7003 hn_le re_riemannZeta_two_le [(5, 1)] (by decide)
      (by simp [Nat.prime_five, h5]) (by norm_num)
  · by_cases h3 : 3 ∣ 5 * n + 1
    · by_cases h4 : 4 ∣ 5 * n + 1
      · have h12 : 12 ∣ 5 * n + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h4
        rcases le_or_gt n 7176 with hn_mid | hn_hi
        · by_cases h9 : 9 ∣ 5 * n + 1
          · obtain ⟨q, hq⟩ : 36 ∣ 5 * n + 1 :=
              Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h9
            have hcases : n = 7027 ∨ n = 7063 ∨ n = 7099 ∨ n = 7135 ∨ n = 7171 := by
              clear h3 h4 h5 h9 h12
              omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl
            · exact false_of_excl (by decide) hn 7027 le_rfl re_riemannZeta_two_le
                [(5, 1), (7, 1)] (by decide) (by decide) (by norm_num)
            · exact false_of_excl (by decide) hn 7063 le_rfl re_riemannZeta_two_le
                [(5, 1), (7, 1)] (by decide) (by decide) (by norm_num)
            · exact false_of_excl (by decide) hn 7099 le_rfl re_riemannZeta_two_le
                [(5, 1), (7, 1)] (by decide) (by decide) (by norm_num)
            · exact false_of_excl (by decide) hn 7135 le_rfl re_riemannZeta_two_le
                [(5, 1), (7, 1), (2, 3)] (by decide) (by decide) (by norm_num)
            · exact false_of_excl (by decide) hn 7171 le_rfl re_riemannZeta_two_le
                [(5, 1), (7, 1), (11, 1), (13, 1)] (by decide) (by decide) (by norm_num)
          · by_cases h7 : 7 ∣ 5 * n + 1
            · obtain ⟨q, hq⟩ : 84 ∣ 5 * n + 1 :=
                Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h12 h7
              rcases (by clear h3 h4 h5 h9 h7 h12; omega : n = 7039 ∨ n = 7123) with rfl | rfl
              · exact false_of_excl (by decide) hn 7039 le_rfl re_riemannZeta_two_le
                  [(5, 1), (2, 3)] (by decide) (by decide) (by norm_num)
              · exact false_of_excl (by decide) hn 7123 le_rfl re_riemannZeta_two_le
                  [(5, 1), (3, 2), (11, 1), (13, 1)] (by decide) (by decide) (by norm_num)
            · exact false_of_excl (by decide) hn 7176 hn_mid re_riemannZeta_two_le
                [(3, 2), (5, 1), (7, 1)] (by decide)
                (by simp [Nat.prime_three, Nat.prime_five, (by decide : (7 : ℕ).Prime), h9, h5, h7])
                (by norm_num)
        · obtain ⟨q, hq⟩ := h12
          rcases (by clear h3 h4 h5; omega : n = 7183 ∨ n = 7195) with rfl | rfl
          · exact false_of_excl (by decide) hn 7183 le_rfl re_riemannZeta_two_le
              [(5, 1), (7, 1), (2, 3)] (by decide) (by decide) (by norm_num)
          · exact false_of_excl (by decide) hn 7195 le_rfl re_riemannZeta_two_le
              [(5, 1), (7, 1), (3, 2), (11, 1)] (by decide) (by decide) (by norm_num)
      · exact false_of_excl (by decide) hn 7206 (by omega) re_riemannZeta_two_le [(2, 2), (5, 1)]
          (by decide) (by simp [Nat.prime_two, Nat.prime_five, h4, h5]) (by norm_num)
    · exact false_of_excl (by decide) hn 7206 (by omega) re_riemannZeta_two_le [(3, 1)]
        (by decide) (by simp [Nat.prime_three, h3]) (by norm_num)

end SwitchingIndices

end Papers.arxiv_2110_00237
