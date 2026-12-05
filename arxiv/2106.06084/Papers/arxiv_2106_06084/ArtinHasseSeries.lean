module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Papers.arxiv_2106_06084.Defs

/-!
# Section 1: Artin–Hasse Exponential Series, $p$-Integrality, and Cartier Operator

This module formalizes under standard Lean axioms the Section 1 power-series foundations,
$p$-integrality results, Kanesaka–Sekiguchi coefficient recurrence, and Cartier-twisted operator
from Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients*
(`arXiv:2106.06084v1`).

## Main declarations

* `Papers.arxiv_2106_06084.artinHasseExp_eq_dworkSeries`,
  `Papers.arxiv_2106_06084.artinHasseU_eq_dworkCoeff`: identification of the formal exponential
  series $E(X)$ and its coefficients $u_n$ with `Dwork.artinHasseSeries` and
  `Dwork.artinHasseCoeff`.
* `Papers.arxiv_2106_06084.norm_artinHasseU_padic_le_one`,
  `Papers.arxiv_2106_06084.artinHasseU_mem_locSubring`,
  `Papers.arxiv_2106_06084.artinHasseSeriesLoc`,
  `Papers.arxiv_2106_06084.artinHasseSeriesPadic`: $p$-adic norm bound $\|u_n\|_p \le 1$,
  membership $u_n \in \mathbb{Z}_{(p)} = \mathbb{Z}_p \cap \mathbb{Q}$, and integral lifts of
  $E(X)$ to $\mathbb{Z}_{(p)}\llbracket X \rrbracket$ and $\mathbb{Z}_p\llbracket X \rrbracket$.
* `Papers.arxiv_2106_06084.artinHasseU_rec_finset`,
  `Papers.arxiv_2106_06084.artinHasseU_rec_tsum`: finite and infinite sum forms of the
  recursive formula $u_n = \frac{1}{n} \sum_{i=0}^{\infty} u_{n - p^i}$.
* `Papers.arxiv_2106_06084.cartierUp`, `Papers.arxiv_2106_06084.artinHassePhi`,
  `Papers.arxiv_2106_06084.artinHassePhiMatrix`,
  `Papers.arxiv_2106_06084.det_transpose_artinHassePhiMatrix_succ`: the Cartier operator
  $U_p$, the twisted operator $\phi(f) = U_p(E \cdot f)$ on $\mathbb{Z}_p\llbracket X \rrbracket$,
  and the $(\ell + 1) \times (\ell + 1)$ leading principal minor of its transpose.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06084

open scoped Finset

/-! ### 1. Power-series substitution and comparison with Dwork's series -/

/-- `artinHasseLog p` satisfies `PowerSeries.HasSubst` for every `p : ℕ`. -/
theorem hasSubst_artinHasseLog (p : ℕ) : PowerSeries.HasSubst (artinHasseLog p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_artinHasseLog p)

/-- For `1 < p`, the `p ^ k`-th coefficient of `artinHasseLog p` is `1 / p ^ k`. -/
theorem coeff_artinHasseLog_pow {p : ℕ} (hp : 1 < p) (k : ℕ) :
    PowerSeries.coeff (p ^ k) (artinHasseLog p) = 1 / (p : ℚ) ^ k := by
  rw [coeff_artinHasseLog]
  have hne : p ^ k ≠ 0 := (Nat.pow_pos (by omega)).ne'
  rw [ite_eq_left ⟨hp, hne, by rw [Nat.log_pow hp]⟩, Nat.cast_pow, one_div]

/-- When `n` is not of the form `p ^ k`, the `n`-th coefficient of `artinHasseLog p` vanishes. -/
theorem coeff_artinHasseLog_of_forall_ne_pow {p n : ℕ} (hn : ∀ k : ℕ, n ≠ p ^ k) :
    PowerSeries.coeff n (artinHasseLog p) = 0 := by
  rw [coeff_artinHasseLog]
  exact ite_eq_right fun ⟨_, _, hpow⟩ ↦ hn (Nat.log p n) hpow.symm

/-- The constant term of `artinHasseExp p` is `1`. -/
@[simp]
theorem constantCoeff_artinHasseExp (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseExp p) = 1 := by
  rw [artinHasseExp_def, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℚ) (constantCoeff_artinHasseLog p) 0]
  simp

/-- The initial Artin–Hasse coefficient satisfies $u_0 = 1$ for every `p : ℕ`. -/
@[simp]
theorem artinHasseU_zero (p : ℕ) : artinHasseU p 0 = 1 := by
  rw [artinHasseU_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_artinHasseExp]

/-- At `0 : ℤ`, `artinHasseUInt p 0 = 1`. -/
@[simp]
theorem artinHasseUInt_zero (p : ℕ) : artinHasseUInt p 0 = 1 := by
  simpa using artinHasseUInt_natCast p 0

private lemma X_mul_derivative_artinHasseLog {p : ℕ} (hp : 1 < p) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLog p) =
      Dwork.primePowIndicator p := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      Dwork.constantCoeff_primePowIndicator]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_artinHasseLog,
      Dwork.coeff_primePowIndicator]
    by_cases hpow : p ^ Nat.log p (k + 1) = k + 1
    · rw [ite_eq_left ⟨hp, Nat.succ_ne_zero k, hpow⟩, ite_eq_left ⟨Nat.succ_ne_zero k, hpow⟩]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      exact inv_mul_cancel₀ hne
    · rw [ite_eq_right (fun h ↦ hpow h.2.2), ite_eq_right (fun h ↦ hpow h.2), zero_mul]

/-- For `1 < p`, the exponential substitution `artinHasseExp p` coincides with
`Dwork.artinHasseSeries p`. -/
theorem artinHasseExp_eq_dworkSeries {p : ℕ} (hp : 1 < p) :
    artinHasseExp p = Dwork.artinHasseSeries p := by
  apply Dwork.eq_of_X_mul_derivative_eq (A := Dwork.primePowIndicator p)
  · exact Dwork.constantCoeff_primePowIndicator p
  · rw [artinHasseExp_def, PowerSeries.derivative_subst (hasSubst_artinHasseLog p),
      PowerSeries.derivative_exp]
    calc
      (PowerSeries.X : PowerSeries ℚ) *
          ((PowerSeries.exp ℚ).subst (artinHasseLog p) *
            PowerSeries.derivative (artinHasseLog p)) =
        ((PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLog p)) *
          (PowerSeries.exp ℚ).subst (artinHasseLog p) := by ring
      _ = Dwork.primePowIndicator p * (PowerSeries.exp ℚ).subst (artinHasseLog p) := by
        rw [X_mul_derivative_artinHasseLog hp]
  · exact Dwork.X_mul_derivative_artinHasseSeries hp
  · rw [constantCoeff_artinHasseExp, Dwork.constantCoeff_artinHasseSeries]

/-- For `1 < p`, `artinHasseU p n` equals `Dwork.artinHasseCoeff p n` for every `n : ℕ`. -/
theorem artinHasseU_eq_dworkCoeff {p : ℕ} (hp : 1 < p) (n : ℕ) :
    artinHasseU p n = Dwork.artinHasseCoeff p n := by
  rw [artinHasseU_def, artinHasseExp_eq_dworkSeries hp, Dwork.coeff_artinHasseSeries]

/-! ### 2. $p$-Integrality and lifts to $\mathbb{Z}_{(p)}\llbracket X \rrbracket$ and
$\mathbb{Z}_p\llbracket X \rrbracket$ -/

/-- Every Artin–Hasse coefficient $u_n$ has $p$-adic norm at most $1$ in $\mathbb{Q}_p$. -/
theorem norm_artinHasseU_padic_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(artinHasseU p n : ℚ_[p])‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  rw [artinHasseU_eq_dworkCoeff hp.one_lt, ← Dwork.norm_ratCast_padicComplex (p := p)]
  exact Dwork.norm_artinHasseCoeff_le_one n

/-- For every prime `p` and `n : ℕ`, the Artin–Hasse coefficient `artinHasseU p n` belongs to the
$p$-local subring $\mathbb{Z}_{(p)} = \mathbb{Z}_p \cap \mathbb{Q}$ (`Rat.locSubring p`). -/
theorem artinHasseU_mem_locSubring {p : ℕ} (hp : p.Prime) (n : ℕ) :
    artinHasseU p n ∈ Rat.locSubring p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnorm : ‖(artinHasseU p n : ℚ_[p])‖ ≤ 1 := norm_artinHasseU_padic_le_one n
  rw [Rat.mem_locSubring_iff_not_dvd hp]
  intro hdvd
  set q := artinHasseU p n
  have hcop_ndvd : ¬ p ∣ q.num.natAbs := fun hnum ↦
    hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum hdvd)
  have hnum_norm : ‖(q.num : ℚ_[p])‖ = 1 := by
    have habs : ‖(q.num : ℚ_[p])‖ = ‖(q.num.natAbs : ℚ_[p])‖ := by
      rcases Int.natAbs_eq q.num with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    rw [habs, Padic.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr hcop_ndvd
  have hden_lt : ‖(q.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hdvd
  have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
  have hgt : 1 < ‖(q : ℚ_[p])‖ := by
    conv_rhs => rw [← Rat.num_div_den q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div, hnum_norm]
    exact one_lt_one_div hden_pos hden_lt
  exact not_lt.mpr hnorm hgt

/-- The Artin–Hasse exponential series lifted to $\mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
def artinHasseSeriesLoc (p : ℕ) (hp : p.Prime) : PowerSeries (Rat.locSubring p) :=
  PowerSeries.mk fun n ↦ ⟨artinHasseU p n, artinHasseU_mem_locSubring hp n⟩

/-- Unfolding lemma for `artinHasseSeriesLoc`. -/
theorem artinHasseSeriesLoc_def (p : ℕ) (hp : p.Prime) :
    artinHasseSeriesLoc p hp =
      PowerSeries.mk fun n ↦ ⟨artinHasseU p n, artinHasseU_mem_locSubring hp n⟩ := by
  rw [artinHasseSeriesLoc]

/-- Coefficient extraction on `artinHasseSeriesLoc`. -/
@[simp, grind =]
theorem coeff_artinHasseSeriesLoc (p : ℕ) (hp : p.Prime) (n : ℕ) :
    PowerSeries.coeff n (artinHasseSeriesLoc p hp) =
      ⟨artinHasseU p n, artinHasseU_mem_locSubring hp n⟩ := by
  rw [artinHasseSeriesLoc_def, PowerSeries.coeff_mk]

/-- Mapping `artinHasseSeriesLoc p hp` along `(Rat.locSubring p).subtype` recovers
`artinHasseExp p`. -/
theorem map_subtype_artinHasseSeriesLoc (p : ℕ) (hp : p.Prime) :
    PowerSeries.map (Rat.locSubring p).subtype (artinHasseSeriesLoc p hp) = artinHasseExp p := by
  ext n
  simp [PowerSeries.coeff_map]

/-- The $p$-adic integer lift $u_n \in \mathbb{Z}_p$ of `artinHasseU p n`. -/
def artinHasseUPadic (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  ⟨(artinHasseU p n : ℚ_[p]), norm_artinHasseU_padic_le_one n⟩

/-- Unfolding lemma for `artinHasseUPadic`. -/
theorem artinHasseUPadic_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    artinHasseUPadic p n = ⟨(artinHasseU p n : ℚ_[p]), norm_artinHasseU_padic_le_one n⟩ := by
  rw [artinHasseUPadic]

/-- Coercion of `artinHasseUPadic p n` to `ℚ_[p]` recovers `(artinHasseU p n : ℚ_[p])`. -/
@[simp]
theorem coe_artinHasseUPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((artinHasseUPadic p n : ℤ_[p]) : ℚ_[p]) = (artinHasseU p n : ℚ_[p]) := by
  rw [artinHasseUPadic]

/-- At `n = 0`, `artinHasseUPadic p 0 = 1`. -/
@[simp]
theorem artinHasseUPadic_zero (p : ℕ) [Fact p.Prime] : artinHasseUPadic p 0 = 1 := by ext; simp

/-- Integer-indexed $p$-adic Artin–Hasse coefficient $u_n \in \mathbb{Z}_p$, with $u_n = 0$ for
$n < 0$. -/
def artinHasseUIntPadic (p : ℕ) [Fact p.Prime] (n : ℤ) : ℤ_[p] :=
  if n < 0 then 0 else artinHasseUPadic p n.toNat

/-- Unfolding lemma for `artinHasseUIntPadic`. -/
theorem artinHasseUIntPadic_def (p : ℕ) [Fact p.Prime] (n : ℤ) :
    artinHasseUIntPadic p n = if n < 0 then 0 else artinHasseUPadic p n.toNat := by
  rw [artinHasseUIntPadic]

/-- Coercion of `artinHasseUIntPadic p n` to `ℚ_[p]` recovers `(artinHasseUInt p n : ℚ_[p])`. -/
@[simp]
theorem coe_artinHasseUIntPadic (p : ℕ) [Fact p.Prime] (n : ℤ) :
    ((artinHasseUIntPadic p n : ℤ_[p]) : ℚ_[p]) = (artinHasseUInt p n : ℚ_[p]) := by
  rw [artinHasseUIntPadic_def, artinHasseUInt_def]; split_ifs <;> simp

/-- On nonnegative integer casts, `artinHasseUIntPadic` agrees with `artinHasseUPadic`. -/
@[simp, grind =]
theorem artinHasseUIntPadic_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    artinHasseUIntPadic p n = artinHasseUPadic p n := by rw [artinHasseUIntPadic_def]; simp

/-- At `0 : ℤ`, `artinHasseUIntPadic p 0 = 1`. -/
@[simp]
theorem artinHasseUIntPadic_zero (p : ℕ) [Fact p.Prime] : artinHasseUIntPadic p 0 = 1 := by
  simpa using artinHasseUIntPadic_natCast p 0

/-- For `n < 0`, `artinHasseUIntPadic p n = 0`. -/
theorem artinHasseUIntPadic_of_neg {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : n < 0) :
    artinHasseUIntPadic p n = 0 := by rw [artinHasseUIntPadic_def, ite_eq_left hn]

/-- The $p$-adic integral Artin–Hasse power series $E(X) = \sum_{n=0}^{\infty} u_n X^n \in
\mathbb{Z}_p\llbracket X \rrbracket$. -/
def artinHasseSeriesPadic (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  PowerSeries.mk (artinHasseUPadic p)

/-- Unfolding lemma for `artinHasseSeriesPadic`. -/
theorem artinHasseSeriesPadic_def (p : ℕ) [Fact p.Prime] :
    artinHasseSeriesPadic p = PowerSeries.mk (artinHasseUPadic p) := by rw [artinHasseSeriesPadic]

/-- Coefficient extraction on `artinHasseSeriesPadic`. -/
@[simp, grind =]
theorem coeff_artinHasseSeriesPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.coeff n (artinHasseSeriesPadic p) = artinHasseUPadic p n := by
  rw [artinHasseSeriesPadic_def, PowerSeries.coeff_mk]

/-- The constant term of `artinHasseSeriesPadic p` is `1`. -/
@[simp]
theorem constantCoeff_artinHasseSeriesPadic (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasseSeriesPadic p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_artinHasseSeriesPadic,
    artinHasseUPadic_zero]

/-- Mapping `artinHasseSeriesPadic p` to `ℚ_[p]` coefficientwise yields the cast of
`artinHasseU p n`. -/
theorem coeff_map_coe_artinHasseSeriesPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map PadicInt.Coe.ringHom (artinHasseSeriesPadic p)) =
      (artinHasseU p n : ℚ_[p]) := by simp

/-! ### 3. Kanesaka–Sekiguchi recursive formula -/

/-- Finite-sum recursive formula for the Artin–Hasse coefficients: for `1 < p` and `1 ≤ n`,
$u_n = \frac{1}{n} \sum_{i=0}^{\lfloor \log_p n \rfloor} u_{n - p^i}$. -/
theorem artinHasseU_rec_finset {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    artinHasseU p n =
      (1 / (n : ℚ)) * ∑ i ∈ Finset.range (Nat.log p n + 1), artinHasseU p (n - p ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [artinHasseU_eq_dworkCoeff hp (k + 1), Dwork.artinHasseCoeff_succ hp k]
  have hsum :
      (∑ m ∈ Finset.range (k + 2),
        if p ^ m ≤ k + 1 then Dwork.artinHasseCoeff p (k + 1 - p ^ m) else 0) =
      ∑ i ∈ Finset.range (Nat.log p (k + 1) + 1), artinHasseU p (k + 1 - p ^ i) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (k + 2)).filter (fun m ↦ p ^ m ≤ k + 1) =
        Finset.range (Nat.log p (k + 1) + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [← Nat.le_log_iff_pow_le hp (by omega)]
      have hlt : Nat.log p (k + 1) < p ^ Nat.log p (k + 1) := Nat.lt_pow_self hp
      have hle : p ^ Nat.log p (k + 1) ≤ k + 1 := Nat.pow_log_le_self p (by omega)
      omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun i _ ↦ (artinHasseU_eq_dworkCoeff hp _).symm
  rw [hsum, Nat.cast_add, Nat.cast_one]; ring

/-- For `1 < p` and any `n : ℕ`, the shifted sequence `i ↦ artinHasseUInt p (n - p ^ i)` has
finite support and is therefore summable. -/
theorem summable_artinHasseUInt_sub_pow {p : ℕ} (hp : 1 < p) (n : ℕ) :
    Summable (fun i : ℕ ↦ artinHasseUInt p ((n : ℤ) - (p : ℤ) ^ i)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  apply artinHasseUInt_of_neg
  have hlt : n < p ^ i := lt_trans (by omega : n < i) (Nat.lt_pow_self hp)
  have hcast : (n : ℤ) < (p : ℤ) ^ i := by exact_mod_cast hlt
  linarith

/-- Infinite-sum recursive formula for the Artin–Hasse coefficients: for `1 < p` and `1 ≤ n`,
$u_n = \frac{1}{n} \sum_{i=0}^{\infty} u_{n - p^i}$ with $u_m = 0$ for $m < 0$. -/
theorem artinHasseU_rec_tsum {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    artinHasseU p n = (1 / (n : ℚ)) * ∑' i : ℕ, artinHasseUInt p ((n : ℤ) - (p : ℤ) ^ i) := by
  rw [artinHasseU_rec_finset hp hn]
  congr 1; symm
  rw [tsum_eq_sum (s := Finset.range (Nat.log p n + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_log_iff_pow_le hp (by omega)] at hi
    have hsub : (n : ℤ) - (p : ℤ) ^ i = ((n - p ^ i : ℕ) : ℤ) := by
      rw [Nat.cast_sub hi, Nat.cast_pow]
    rw [hsub, artinHasseUInt_natCast]
  · intro i hi
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hi
    apply artinHasseUInt_of_neg
    have hcast : (n : ℤ) < (p : ℤ) ^ i := by exact_mod_cast Nat.lt_pow_of_log_lt hp hi
    linarith

/-! ### 4. Cartier operator motivation and principal minors -/

/-- The Cartier operator $U_p : \mathbb{Z}_p\llbracket X \rrbracket \to
\mathbb{Z}_p\llbracket X \rrbracket$ extracting coefficients at multiples of $p$. -/
def cartierUp (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] →ₗ[ℤ_[p]] PowerSeries ℤ_[p] :=
  PowerSeries.cartier ℤ_[p] p 0

/-- Unfolding lemma for `cartierUp`. -/
theorem cartierUp_def (p : ℕ) [Fact p.Prime] :
    cartierUp p = PowerSeries.cartier ℤ_[p] p 0 := by rw [cartierUp]

/-- Coefficient formula for `cartierUp`: $[X^n]\,U_p(f) = [X^{p n}]\,f$. -/
@[simp]
theorem coeff_cartierUp (p : ℕ) [Fact p.Prime] (n : ℕ) (f : PowerSeries ℤ_[p]) :
    PowerSeries.coeff n (cartierUp p f) = PowerSeries.coeff (p * n) f := by
  rw [cartierUp_def, PowerSeries.coeff_cartier, Nat.add_zero]

/-- The Cartier-twisted $\mathbb{Z}_p$-linear operator $\phi : \mathbb{Z}_p\llbracket X \rrbracket
\to \mathbb{Z}_p\llbracket X \rrbracket$ sending $f(X)$ to $U_p(E(X) \cdot f(X))$. -/
def artinHassePhi (p : ℕ) [Fact p.Prime] :
    PowerSeries ℤ_[p] →ₗ[ℤ_[p]] PowerSeries ℤ_[p] :=
  (cartierUp p).comp (LinearMap.mulLeft ℤ_[p] (artinHasseSeriesPadic p))

/-- Unfolding lemma for `artinHassePhi`. -/
theorem artinHassePhi_def (p : ℕ) [Fact p.Prime] :
    artinHassePhi p =
      (cartierUp p).comp (LinearMap.mulLeft ℤ_[p] (artinHasseSeriesPadic p)) := by
  rw [artinHassePhi]

/-- Evaluation of `artinHassePhi` on a formal power series `f`. -/
@[simp, grind =]
theorem artinHassePhi_apply (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) :
    artinHassePhi p f = cartierUp p (artinHasseSeriesPadic p * f) := by
  rw [artinHassePhi_def, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- Action of `artinHassePhi p` on the monomial basis $X^r$: the coefficient of $X^c$ in
$\phi(X^r)$ equals $u_{p c - r} \in \mathbb{Z}_p$. -/
theorem coeff_artinHassePhi_X_pow (p : ℕ) [Fact p.Prime] (r c : ℕ) :
    PowerSeries.coeff c (artinHassePhi p (PowerSeries.X ^ r)) =
      artinHasseUIntPadic p ((p : ℤ) * c - r) := by
  rw [artinHassePhi_apply, mul_comm, coeff_cartierUp, PowerSeries.coeff_X_pow_mul']
  by_cases hle : r ≤ p * c
  · rw [ite_eq_left hle, coeff_artinHasseSeriesPadic]
    have hsub : (p : ℤ) * c - r = ((p * c - r : ℕ) : ℤ) := by rw [Nat.cast_sub hle, Nat.cast_mul]
    rw [hsub, artinHasseUIntPadic_natCast]
  · rw [ite_eq_right hle, artinHasseUIntPadic_of_neg]
    have hcast : (p : ℤ) * (c : ℤ) < (r : ℤ) := by exact_mod_cast (show p * c < r by omega)
    linarith

/-- The `m × m` leading principal submatrix of the operator `artinHassePhi p` with respect to the
monomial basis $\{1, X, \dots, X^{m-1}\}$, with $(r, c)$-entry $[X^c]\,\phi(X^r) = u_{p c - r}$. -/
def artinHassePhiMatrix (p : ℕ) [Fact p.Prime] (m : ℕ) : Matrix (Fin m) (Fin m) ℤ_[p] :=
  Matrix.of fun r c : Fin m ↦ PowerSeries.coeff c.1 (artinHassePhi p (PowerSeries.X ^ r.1))

/-- Unfolding lemma for `artinHassePhiMatrix`. -/
theorem artinHassePhiMatrix_def (p : ℕ) [Fact p.Prime] (m : ℕ) :
    artinHassePhiMatrix p m = Matrix.of fun r c : Fin m ↦
      PowerSeries.coeff c.1 (artinHassePhi p (PowerSeries.X ^ r.1)) := by
  rw [artinHassePhiMatrix]

/-- Entry formula for `artinHassePhiMatrix`. -/
@[simp, grind =]
theorem artinHassePhiMatrix_apply (p : ℕ) [Fact p.Prime] {m : ℕ} (r c : Fin m) :
    artinHassePhiMatrix p m r c = artinHasseUIntPadic p ((p : ℤ) * c.1 - r.1) := by
  rw [artinHassePhiMatrix_def, Matrix.of_apply, coeff_artinHassePhi_X_pow]

/-- The $(\ell + 1) \times (\ell + 1)$ leading principal minor ($0 \le r, c \le \ell$) of the
transpose of `artinHassePhiMatrix` equals the $\ell \times \ell$ determinant
$\det(u_{p i - j})_{1 \le i, j \le \ell}$. -/
theorem det_transpose_artinHassePhiMatrix_succ (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    (artinHassePhiMatrix p (ℓ + 1)).transpose.det =
      (Matrix.of fun i j : Fin ℓ ↦
        artinHasseUIntPadic p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.transpose_apply, artinHassePhiMatrix_apply,
      Nat.cast_zero, mul_zero, sub_self, artinHasseUIntPadic_zero]
    congr 1; ext i j; simp [Fin.val_succ]
  · intro j _ hj0
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    simp only [Matrix.transpose_apply, artinHassePhiMatrix_apply, Fin.val_zero, Nat.cast_zero,
      mul_zero, zero_sub, Fin.val_succ]
    rw [artinHasseUIntPadic_of_neg (by omega), mul_zero, zero_mul]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

end Papers.arxiv_2106_06084

end
