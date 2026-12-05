/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $2\times 2$ Matrices Modulo $n$", arXiv:2103.11077 (v1),
   https://arxiv.org/abs/2103.11077. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum.Prime
public import Papers.arxiv_2103_11077.PrimePowers

/-!
# Value Counts, Divisor Partition for $F_n(x)$, and Worked Examples

This module formalizes the remaining results of Ayush Bohra and A. Satyanarayana Reddy,
*Permanents of $2\times 2$ Matrices Modulo $n$* (`arXiv:2103.11077v1`):
* Section 1 GCD invariance of $|F_n(x)|$ and the divisor-sum partition
  $|M_2(\mathbb{Z}/n\mathbb{Z})| = \sum_{d \mid n} \varphi(n/d)\, |F_n(d)|$;
* Corollary 2.4 characterizing the exact value set of $g_n(x)$ for odd $n = \prod_{i=1}^r p_i^{a_i}$
  and even $n = 2^a \prod_{i=1}^r p_i^{a_i}$ ($a > 0$), giving the upper bounds $2^r$ and $2^r + 1$,
  exact equality under distinctness of subset products (unconditional for $r \le 2$), and the
  explicit counterexample at $n = 24$ ($r = 1$) refuting the paper's typographical formula
  $2^{r-1} + 1$;
* the two worked examples at the end of Section 2 for $n = 75$ and $n = 24$.
-/

public section

namespace Papers.arxiv_2103_11077

/-! ### Section 1: GCD Invariance and Divisor Partition for $|F_n(x)|$ -/

private def scaleMatRow1 {n : ℕ} (u : (ZMod n)ˣ) (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    Matrix (Fin 2) (Fin 2) (ZMod n) :=
  Matrix.of ![![u.1 * A 0 0, u.1 * A 0 1], ![A 1 0, A 1 1]]

private lemma scaleMatRow1_permanent {n : ℕ} (u : (ZMod n)ˣ)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    Matrix.permanent (scaleMatRow1 u A) = u.1 * Matrix.permanent A := by
  rw [permanent_fin_two, permanent_fin_two]
  simp only [scaleMatRow1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def matPermSetUnitModEquiv {n : ℕ} (u : (ZMod n)ˣ) (y : ZMod n) :
    { A : Matrix (Fin 2) (Fin 2) (ZMod n) // Matrix.permanent A = y } ≃
      { B : Matrix (Fin 2) (Fin 2) (ZMod n) // Matrix.permanent B = u.1 * y } where
  toFun A := ⟨scaleMatRow1 u A.1, by rw [scaleMatRow1_permanent, A.2]⟩
  invFun B := ⟨scaleMatRow1 u⁻¹ B.1, by
    rw [scaleMatRow1_permanent, B.2, ← mul_assoc, Units.inv_mul, one_mul]⟩
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleMatRow1, ← mul_assoc, Units.inv_mul]
  right_inv B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleMatRow1, ← mul_assoc, Units.mul_inv]

private lemma natPrime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    {f : ℕ → ℕ} : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      simp

private lemma exists_coprime_add_mul_left {m d q : ℕ} (hd : d ≠ 0)
    (hq : q.Coprime m) : ∃ k : ℕ, (q + m * k).Coprime (d * m) := by
  classical
  let S := d.primeFactors.filter (fun p : ℕ ↦ ¬ p ∣ q)
  let k : ℕ := ∏ p ∈ S, p
  refine ⟨k, Nat.coprime_of_dvd fun p hp hpdvd hpdm ↦ ?_⟩
  rcases hp.dvd_mul.mp hpdm with hpd | hpm
  · by_cases hpq : p ∣ q
    · have hpmk : p ∣ m * k := (Nat.dvd_add_right hpq).mp hpdvd
      rcases hp.dvd_mul.mp hpmk with hpm | hpk
      · have hdvd1 : p ∣ 1 := hq ▸ Nat.dvd_gcd hpq hpm
        exact hp.not_dvd_one hdvd1
      · rw [natPrime_dvd_finset_prod_iff hp] at hpk
        rcases hpk with ⟨r, hrS, hpr⟩
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
        have hnrq : ¬ r ∣ q := (Finset.mem_filter.mp hrS).2
        have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr
        exact hnrq (heq ▸ hpq)
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩, hpq⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
      have hpq' : p ∣ q := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpk m)).mp hpdvd
      exact hpq hpq'
  · have hpq : p ∣ q := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpm k)).mp hpdvd
    have hdvd1 : p ∣ 1 := hq ▸ Nat.dvd_gcd hpq hpm
    exact hp.not_dvd_one hdvd1

private lemma card_matPermSet_eq_card_matPermSet_gcd_nat (n y : ℕ) [NeZero n] :
    Nat.card (matPermSet n y) = Nat.card (matPermSet n (Nat.gcd y n)) := by
  have hn : n ≠ 0 := NeZero.ne n
  set d : ℕ := Nat.gcd y n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right y n
  have hd_dvd_y : d ∣ y := Nat.gcd_dvd_left y n
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hd_dvd_n
  set m : ℕ := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  set q : ℕ := y / d
  have hdq : d * q = y := Nat.mul_div_cancel' hd_dvd_y
  have hcop : q.Coprime m := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hd_ne)
  obtain ⟨k, hkm_cop⟩ := exists_coprime_add_mul_left hd_ne hcop
  have hu_cop : (q + m * k).Coprime n := hdm ▸ hkm_cop
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime (q + m * k) hu_cop
  have hmod_eq : (u.1 * (d : ZMod n) : ZMod n) = ((y : ℤ) : ZMod n) := by
    have hu_val : (u.1 : ZMod n) = ((q + m * k : ℕ) : ZMod n) := ZMod.coe_unitOfCoprime _ hu_cop
    have hmul : (q + m * k) * d = d * q + n * k := by
      calc
        (q + m * k) * d = d * q + (d * m) * k := by ring
        _ = d * q + n * k := by rw [hdm]
    rw [hu_val, Int.cast_natCast, ← Nat.cast_mul, hmul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ← Nat.cast_mul, hdq]
  have hset1 :
      matPermSet n d =
        { A : Matrix (Fin 2) (Fin 2) (ZMod n) | Matrix.permanent A = (d : ZMod n) } := by
    ext A
    simp only [mem_matPermSet_iff, Int.cast_natCast, Set.mem_ofPred_eq]
  have hset2 :
      matPermSet n y =
        { B : Matrix (Fin 2) (Fin 2) (ZMod n) | Matrix.permanent B = u.1 * (d : ZMod n) } := by
    ext B
    rw [hmod_eq]
    simp only [mem_matPermSet_iff, Set.mem_ofPred_eq]
  rw [hset2, hset1]
  exact (Nat.card_congr (matPermSetUnitModEquiv u (d : ZMod n))).symm

private lemma card_matPermSet_eq_card_matPermSet_gcd (n : ℕ) [NeZero n] (x : ℤ) :
    Nat.card (matPermSet n x) = Nat.card (matPermSet n (Int.gcd x n)) := by
  set y : ℕ := (x : ZMod n).val
  have hdvd : (n : ℤ) ∣ (y : ℤ) - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have hgcd : Int.gcd x n = Nat.gcd y n := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Int.ofNat_dvd.mp (Int.gcd_dvd_right x n))
      rw [← Int.ofNat_dvd]
      have h1 : ((Int.gcd x n : ℕ) : ℤ) ∣ (y : ℤ) - x :=
        dvd_trans (Int.gcd_dvd_right x n) hdvd
      have h2 := dvd_add h1 (Int.gcd_dvd_left x n)
      simpa using h2
    · refine Int.dvd_gcd ?_ (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right y n))
      have h1 : ((Nat.gcd y n : ℕ) : ℤ) ∣ (y : ℤ) - x :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right y n)) hdvd
      have h2 := dvd_sub (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left y n)) h1
      simpa using h2
  have hmem : matPermSet n x = matPermSet n (y : ℕ) := by
    ext A
    simp only [mem_matPermSet_iff, Int.cast_natCast]
    rw [ZMod.natCast_zmod_val]
  rw [hmem, hgcd, card_matPermSet_eq_card_matPermSet_gcd_nat n y]

/-- Section 1 GCD invariance for $|F_n(x)|$: if $\gcd(a, n) = \gcd(b, n)$, then
$|F_n(a)| = |F_n(b)|$. -/
theorem card_matPermSet_eq_of_gcd_eq {n : ℕ} [NeZero n] {a b : ℤ}
    (h : Int.gcd a n = Int.gcd b n) :
    Nat.card (matPermSet n a) = Nat.card (matPermSet n b) := by
  rw [card_matPermSet_eq_card_matPermSet_gcd n a, card_matPermSet_eq_card_matPermSet_gcd n b, h]

private lemma card_matPermSet_mul_unit_eq {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (u : (ZMod (n / d))ˣ) :
    Nat.card (matPermSet n ((d * u.1.val : ℕ) : ℤ)) = Nat.card (matPermSet n d) := by
  apply card_matPermSet_eq_of_gcd_eq
  rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast]
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hd
  have hnd_ne : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨NeZero.ne n, hd_ne⟩
  have : NeZero (n / d) := ⟨hnd_ne⟩
  have hu_cop : Nat.Coprime u.1.val (n / d) := by
    have hu := u.isUnit
    rw [← ZMod.natCast_zmod_val u.1, ZMod.isUnit_iff_coprime] at hu
    exact hu
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  conv_lhs => arg 2; rw [hn_eq]
  rw [Nat.gcd_mul_left, hu_cop.gcd_eq_one, mul_one]
  exact (Nat.gcd_eq_left hd).symm

private lemma card_mat_fiber_gcd_eq_divisor {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card { A : Matrix (Fin 2) (Fin 2) (ZMod n) //
      Nat.gcd (Matrix.permanent A).val n = d } =
      Nat.totient (n / d) * Nat.card (matPermSet n d) := by
  classical
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hd
  have hnd_ne : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨NeZero.ne n, hd_ne⟩
  have : NeZero (n / d) := ⟨hnd_ne⟩
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hd
  let S := Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod n) ↦
    Nat.gcd (Matrix.permanent A).val n = d
  let U := Finset.univ.filter fun u : ZMod (n / d) ↦ IsUnit u
  let proj : Matrix (Fin 2) (Fin 2) (ZMod n) → ZMod (n / d) := fun A ↦
    (((Matrix.permanent A).val / d : ℕ) : ZMod (n / d))
  have hcardS :
      Nat.card { A : Matrix (Fin 2) (Fin 2) (ZMod n) //
        Nat.gcd (Matrix.permanent A).val n = d } = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmaps : Set.MapsTo proj S U := by
    intro A hA
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp only [U, proj, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.isUnit_iff_coprime]
    have hcop := Nat.coprime_div_gcd_div_gcd
      (m := (Matrix.permanent A).val) (n := n) (by omega)
    rwa [hA] at hcop
  have hfib : ∀ u ∈ U, (S.filter fun A ↦ proj A = u).card = Nat.card (matPermSet n d) := by
    intro u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨u_unit, rfl⟩
    have hu_cop : Nat.Coprime u_unit.1.val (n / d) := by
      have h1 := u_unit.isUnit
      rw [← ZMod.natCast_zmod_val u_unit.1, ZMod.isUnit_iff_coprime] at h1
      exact h1
    have hfilter_eq :
        (S.filter fun A ↦ proj A = u_unit.1) =
          Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod n) ↦
            Matrix.permanent A = (((d * u_unit.1.val : ℕ) : ℤ) : ZMod n) := by
      ext A
      simp only [S, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hgcd, hproj⟩
        have hd_dvd : d ∣ (Matrix.permanent A).val := by
          rw [← hgcd]
          exact Nat.gcd_dvd_left _ _
        have hlt1 : (Matrix.permanent A).val / d < n / d := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd_ne), mul_comm, hn_eq]
          exact ZMod.val_lt _
        have hdiv_eq : (Matrix.permanent A).val / d = u_unit.1.val := by
          have hval_eq := congrArg ZMod.val hproj
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hval_eq
        have hval_perm : (Matrix.permanent A).val = d * u_unit.1.val := by
          rw [← hdiv_eq, Nat.mul_div_cancel' hd_dvd]
        rw [← ZMod.natCast_zmod_val (Matrix.permanent A), hval_perm, Int.cast_natCast]
      · intro hperm
        have hlt_prod : d * u_unit.1.val < n := by
          calc
            d * u_unit.1.val < d * (n / d) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _)
              (Nat.pos_of_ne_zero hd_ne)
            _ = n := hn_eq
        have hval_perm : (Matrix.permanent A).val = d * u_unit.1.val := by
          rw [hperm, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_prod]
        refine ⟨?_, ?_⟩
        · rw [hval_perm]
          conv_lhs => arg 2; rw [← hn_eq]
          rw [Nat.gcd_mul_left, hu_cop.gcd_eq_one, mul_one]
        · rw [hval_perm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd_ne),
            ZMod.natCast_zmod_val]
    rw [hfilter_eq, ← card_matPermSet_mul_unit_eq hd u_unit, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp only [mem_matPermSet_iff]
  have hU_card : U.card = Nat.totient (n / d) := by
    rw [← ZMod.card_units_eq_totient (n / d)]
    refine (Finset.card_bij (s := (Finset.univ : Finset (ZMod (n / d))ˣ))
      (fun u _ ↦ u.1) (fun u _ ↦ ?_) (fun _ _ _ _ h ↦ Units.ext h) ?_).symm
    · simp [U, u.isUnit]
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_univ u, rfl⟩
  rw [hcardS, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, hU_card]

/-- Section 1 divisor-sum partition for $M_2(\mathbb{Z}/n\mathbb{Z})$:
$|M_2(\mathbb{Z}/n\mathbb{Z})| = \sum_{d \mid n} \varphi(n / d)\, |F_n(d)|$. -/
theorem sum_totient_mul_card_matPermSet (n : ℕ) [NeZero n] :
    Nat.card (Matrix (Fin 2) (Fin 2) (ZMod n)) =
      ∑ d ∈ n.divisors, Nat.totient (n / d) * Nat.card (matPermSet n d) := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  let gmap : Matrix (Fin 2) (Fin 2) (ZMod n) → ℕ := fun A ↦
    Nat.gcd (Matrix.permanent A).val n
  have hmaps : Set.MapsTo gmap (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod n)))
      n.divisors := by
    intro A _
    simp only [gmap, Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right _ _, hn⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [← card_mat_fiber_gcd_eq_divisor hd_dvd, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Explicit form $n^4 = \sum_{d \mid n} \varphi(n / d)\, |F_n(d)|$ for $n > 0$. -/
theorem pow_four_eq_sum_totient_mul_card_matPermSet (n : ℕ) [NeZero n] :
    n ^ 4 = ∑ d ∈ n.divisors, Nat.totient (n / d) * Nat.card (matPermSet n d) := by
  rw [← sum_totient_mul_card_matPermSet n, Nat.card_eq_fintype_card]
  change _ = Fintype.card (Fin 2 → Fin 2 → ZMod n)
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-! ### Corollary 2.4: Exact Value Set and Distinct-Value Counts of $g_n(x)$ -/

/-- For a finite set $S$ of odd primes, exponent function $e$, and subset $I \subseteq S$,
the subset product $\left(\prod_{p \in I} g_{p^{e(p)}}(0)\right)
\left(\prod_{p \in S \setminus I} g_{p^{e(p)}}(1)\right)$ arising as $g_n(x)$ when
$I = \{p \in S \mid p \mid x\}$. -/
noncomputable def oddPrimePowSubsetValue (S : Finset ℕ) (e : ℕ → ℕ) (I : Finset ℕ) : ℕ :=
  (∏ p ∈ I, g (p ^ e p) 0) * (∏ p ∈ S \ I, g (p ^ e p) 1)

/-- Definitional unfolding of `oddPrimePowSubsetValue`. -/
theorem oddPrimePowSubsetValue_def (S : Finset ℕ) (e : ℕ → ℕ) (I : Finset ℕ) :
    oddPrimePowSubsetValue S e I =
      (∏ p ∈ I, g (p ^ e p) 0) * (∏ p ∈ S \ I, g (p ^ e p) 1) := by
  unfold oddPrimePowSubsetValue; rfl

private lemma pairwise_coprime_prime_pow (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ((S : Set ℕ)).Pairwise fun p q ↦ (p ^ e p).Coprime (q ^ e q) := by
  intro p hp q hq hpq
  exact Nat.Coprime.pow _ _
    ((hS p hp).coprime_iff_not_dvd.mpr fun hdvd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hdvd))

private lemma g_odd_prime_prod_eq_subsetValue {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 0 < e p) (x : ℤ) :
    g (∏ p ∈ S, p ^ e p) x =
      oddPrimePowSubsetValue S e (S.filter fun p : ℕ ↦ (p : ℤ) ∣ x) := by
  classical
  rw [g_prod_of_pairwise_coprime S (fun p ↦ p ^ e p) (pairwise_coprime_prime_pow S e hS) x,
    oddPrimePowSubsetValue,
    ← Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ ↦ (p : ℤ) ∣ x)
      (fun p : ℕ ↦ g (p ^ e p) x)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact g_prime_pow_of_dvd (hS p hp.1) (he p hp.1) hp.2
  · have hdiff :
        S \ S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x) = S.filter (fun p : ℕ ↦ ¬ ((p : ℤ) ∣ x)) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hdiff]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact g_prime_pow_of_not_dvd (hS p hp.1) (he p hp.1) hp.2

private lemma filter_dvd_prod_eq_of_subset {S I : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hIS : I ⊆ S) :
    (S.filter fun p : ℕ ↦ (p : ℤ) ∣ ((∏ q ∈ I, q : ℕ) : ℤ)) = I := by
  ext p
  simp only [Finset.mem_filter, Int.ofNat_dvd]
  constructor
  · rintro ⟨hpS, hdvd⟩
    rw [natPrime_dvd_finset_prod_iff (hS p hpS)] at hdvd
    rcases hdvd with ⟨q, hqI, hpq⟩
    have hqS : q ∈ S := hIS hqI
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hS p hpS) (hS q hqS)).mp hpq
    rwa [heq]
  · intro hpI
    exact ⟨hIS hpI, Finset.dvd_prod_of_mem _ hpI⟩

/-- Corollary 2.4(i), exact image characterization: if $n = \prod_{p \in S} p^{e(p)}$ for a
finite set $S$ of distinct odd primes and exponents $e(p) > 0$, then the set of values assumed by
$g_n(x)$ as $x$ ranges over $\mathbb{Z}$ is precisely the image of $\mathcal{P}(S)$ under
`oddPrimePowSubsetValue S e`. -/
theorem range_g_odd_prime_prod {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) :
    Set.range (g (∏ p ∈ S, p ^ e p)) =
      oddPrimePowSubsetValue S e '' (S.powerset : Set (Finset ℕ)) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  ext y
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x), Finset.filter_subset _ _, ?_⟩
    exact (g_odd_prime_prod_eq_subsetValue hSp he x).symm
  · rintro ⟨I, hIS, rfl⟩
    refine ⟨((∏ q ∈ I, q : ℕ) : ℤ), ?_⟩
    rw [g_odd_prime_prod_eq_subsetValue hSp he, filter_dvd_prod_eq_of_subset hSp hIS]

/-- Corollary 2.4(i), upper bound: for $n = \prod_{p \in S} p^{e(p)}$ with $S$ a set of $r$
distinct odd primes and $e(p) > 0$, $g_n(x)$ takes at most $2^r$ values. -/
theorem ncard_range_g_odd_prime_prod_le {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) :
    (Set.range (g (∏ p ∈ S, p ^ e p))).ncard ≤ 2 ^ S.card := by
  classical
  rw [range_g_odd_prime_prod hS he, ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by rw [Finset.card_powerset])

/-- Corollary 2.4(i), exact count under subset-product distinctness: when the $2^r$ subset
products `oddPrimePowSubsetValue S e I` are pairwise distinct across $I \subseteq S$, $g_n(x)$
takes exactly $2^r$ distinct values. -/
theorem ncard_range_g_odd_prime_prod_eq_of_injOn {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p)
    (hinj : Set.InjOn (oddPrimePowSubsetValue S e) (S.powerset : Set (Finset ℕ))) :
    (Set.range (g (∏ p ∈ S, p ^ e p))).ncard = 2 ^ S.card := by
  classical
  rw [range_g_odd_prime_prod hS he, ← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injOn hinj, Finset.card_powerset]

private lemma g_odd_prime_pow_zero_eq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    g (p ^ k) 0 = (p ^ (k - 1) * (p - 1)) ^ 3 := by
  rw [g_prime_pow_zero hp hp2 hk]
  congr 1
  calc
    p ^ k - p ^ (k - 1) = p ^ (k - 1) * p - p ^ (k - 1) * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hk, mul_one]
    _ = p ^ (k - 1) * (p - 1) := (Nat.mul_sub _ _ _).symm

private lemma g_odd_prime_pow_zero_lt_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    g (p ^ k) 0 < g (p ^ k) 1 := by
  rw [g_odd_prime_pow_zero_eq hp hp2 hk, g_prime_pow_one hp hp2 hk]
  have hp_pos : 0 < p := hp.pos
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow3 : (p ^ (k - 1)) ^ 3 = p ^ (3 * (k - 1)) := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    (p ^ (k - 1) * (p - 1)) ^ 3 = p ^ (3 * (k - 1)) * (p - 1) * (p - 1) ^ 2 := by
      rw [mul_pow, hpow3]
      ring
    _ < p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1) := by
      refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.mul_pos (pow_pos hp_pos _) hp1_pos)
      zify [hp.one_lt.le]
      nlinarith [hp.one_lt]

private lemma g_odd_prime_pow_zero_pos {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    0 < g (p ^ k) 0 := by
  rw [g_odd_prime_pow_zero_eq hp hp2 hk]
  exact pow_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) 3

private lemma oddPrimePowSubsetValue_pos {S I : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) (hIS : I ⊆ S) :
    0 < oddPrimePowSubsetValue S e I := by
  rw [oddPrimePowSubsetValue]
  refine Nat.mul_pos (Finset.prod_pos fun p hp ↦ ?_) (Finset.prod_pos fun p hp ↦ ?_)
  · have hpS := hIS hp
    exact g_odd_prime_pow_zero_pos (hS p hpS).1 (hS p hpS).2 (he p hpS)
  · have hpS := (Finset.mem_sdiff.mp hp).1
    exact lt_trans (g_odd_prime_pow_zero_pos (hS p hpS).1 (hS p hpS).2 (he p hpS))
      (g_odd_prime_pow_zero_lt_one (hS p hpS).1 (hS p hpS).2 (he p hpS))

private lemma odd_prime_pair_cross_ne {p q k l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (hq : q.Prime) (hq2 : q ≠ 2) (hl : 0 < l) (hpq : p ≠ q) :
    g (p ^ k) 0 * g (q ^ l) 1 ≠ g (p ^ k) 1 * g (q ^ l) 0 := by
  rw [g_odd_prime_pow_zero_eq hp hp2 hk, g_prime_pow_one hp hp2 hk,
    g_odd_prime_pow_zero_eq hq hq2 hl, g_prime_pow_one hq hq2 hl]
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hpow3p : (p ^ (k - 1)) ^ 3 = p ^ (3 * (k - 1)) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow3q : (q ^ (l - 1)) ^ 3 = q ^ (3 * (l - 1)) := by
    rw [← pow_mul]
    congr 1
    omega
  have hrewrite1 :
      (p ^ (k - 1) * (p - 1)) ^ 3 * (q ^ (3 * (l - 1)) * (q - 1) * (q ^ 2 + 1)) =
        (p ^ (3 * (k - 1)) * q ^ (3 * (l - 1)) * (p - 1) * (q - 1)) *
          ((p - 1) ^ 2 * (q ^ 2 + 1)) := by
    rw [mul_pow, hpow3p]
    ring
  have hrewrite2 :
      (p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1)) * (q ^ (l - 1) * (q - 1)) ^ 3 =
        (p ^ (3 * (k - 1)) * q ^ (3 * (l - 1)) * (p - 1) * (q - 1)) *
          ((q - 1) ^ 2 * (p ^ 2 + 1)) := by
    rw [mul_pow, hpow3q]
    ring
  rw [hrewrite1, hrewrite2]
  have hcommon_ne : p ^ (3 * (k - 1)) * q ^ (3 * (l - 1)) * (p - 1) * (q - 1) ≠ 0 := by
    positivity
  intro hmul
  have hcore := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hcommon_ne) hmul
  have hcore_z : ((p : ℤ) - 1) ^ 2 * ((q : ℤ) ^ 2 + 1) =
      ((q : ℤ) - 1) ^ 2 * ((p : ℤ) ^ 2 + 1) := by
    zify [hp.one_lt.le, hq.one_lt.le] at hcore
    exact hcore
  have hdiff : ((p : ℤ) - 1) ^ 2 * ((q : ℤ) ^ 2 + 1) -
      ((q : ℤ) - 1) ^ 2 * ((p : ℤ) ^ 2 + 1) =
        2 * ((p : ℤ) - (q : ℤ)) * ((p : ℤ) * (q : ℤ) - 1) := by ring
  rw [hcore_z, sub_self] at hdiff
  have hpq_z : (p : ℤ) - (q : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hpq)
  have hp3 : 3 ≤ p := by have := hp.one_lt; omega
  have hq3 : 3 ≤ q := by have := hq.one_lt; omega
  have hp_ge : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hq_ge : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hlin_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) - 1 := by nlinarith
  have hprod_ne : 2 * ((p : ℤ) - (q : ℤ)) * ((p : ℤ) * (q : ℤ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpq_z) hlin_pos.ne'
  exact hprod_ne hdiff.symm

/-- For $r \le 2$ distinct odd primes, the $2^r$ subset products are unconditionally pairwise
distinct. -/
theorem oddPrimePowSubsetValue_injOn_of_card_le_two {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) (hcard : S.card ≤ 2) :
    Set.InjOn (oddPrimePowSubsetValue S e) (S.powerset : Set (Finset ℕ)) := by
  intro I hI J hJ hij
  rw [Finset.mem_coe, Finset.mem_powerset] at hI hJ
  by_cases hIJ : I = J
  · exact hIJ
  · exfalso
    rcases Nat.le_succ_iff.mp hcard with hle1 | hcard2
    · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
      · rw [Nat.le_zero, Finset.card_eq_zero] at hcard0
        subst hcard0
        rw [Finset.subset_empty] at hI hJ
        exact hIJ (hI.trans hJ.symm)
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hpS : p ∈ ({p} : Finset ℕ) := Finset.mem_singleton_self p
        rcases Finset.subset_singleton_iff.mp hI with rfl | rfl <;>
          rcases Finset.subset_singleton_iff.mp hJ with hJe | hJp
        · exact absurd hJe.symm hIJ
        · subst hJp
          simp only [oddPrimePowSubsetValue, Finset.sdiff_empty, Finset.prod_singleton,
            Finset.prod_empty, one_mul, Finset.sdiff_self, mul_one] at hij
          exact (g_odd_prime_pow_zero_lt_one (hS p hpS).1 (hS p hpS).2 (he p hpS)).ne' hij
        · subst hJe
          simp only [oddPrimePowSubsetValue, Finset.sdiff_self, Finset.prod_singleton,
            Finset.prod_empty, mul_one, Finset.sdiff_empty, one_mul] at hij
          exact (g_odd_prime_pow_zero_lt_one (hS p hpS).1 (hS p hpS).2 (he p hpS)).ne hij
        · exact hIJ hJp.symm
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hpS : p ∈ ({p, q} : Finset ℕ) := by simp
      have hqS : q ∈ ({p, q} : Finset ℕ) := by simp
      have hsub (K : Finset ℕ) (hK : K ⊆ ({p, q} : Finset ℕ)) :
          K = ∅ ∨ K = {p} ∨ K = {q} ∨ K = {p, q} := by
        by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
        · right; right; right
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ by simpa using hK hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
        · right; left
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hpK⟩
          rcases Finset.mem_insert.mp (hK hx) with rfl | hxq
          · rfl
          · exact absurd (Finset.mem_singleton.mp hxq ▸ hx) hqK
        · right; right; left
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hqK⟩
          rcases Finset.mem_insert.mp (hK hx) with hxp | hxq
          · exact absurd (hxp ▸ hx) hpK
          · exact Finset.mem_singleton.mp hxq
        · left
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases Finset.mem_insert.mp (hK hx) with rfl | hxq
          · exact hpK hx
          · exact hqK (Finset.mem_singleton.mp hxq ▸ hx)
      have hv_empty : oddPrimePowSubsetValue {p, q} e ∅ = g (p ^ e p) 1 * g (q ^ e q) 1 := by
        simp [oddPrimePowSubsetValue, Finset.prod_pair hpq]
      have hv_p : oddPrimePowSubsetValue {p, q} e {p} = g (p ^ e p) 0 * g (q ^ e q) 1 := by
        have hsd : ({p, q} : Finset ℕ) \ {p} = {q} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, hx ▸ hpq.symm⟩⟩
        simp [oddPrimePowSubsetValue, hsd]
      have hv_q : oddPrimePowSubsetValue {p, q} e {q} = g (p ^ e p) 1 * g (q ^ e q) 0 := by
        have hsd : ({p, q} : Finset ℕ) \ {q} = {p} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun hx ↦ ⟨Or.inl hx, hx ▸ hpq⟩⟩
        simp [oddPrimePowSubsetValue, hsd, mul_comm]
      have hv_pq :
          oddPrimePowSubsetValue {p, q} e {p, q} = g (p ^ e p) 0 * g (q ^ e q) 0 := by
        simp [oddPrimePowSubsetValue, Finset.prod_pair hpq]
      have hp01 := g_odd_prime_pow_zero_lt_one (hS p hpS).1 (hS p hpS).2 (he p hpS)
      have hq01 := g_odd_prime_pow_zero_lt_one (hS q hqS).1 (hS q hqS).2 (he q hqS)
      have hp0_pos := g_odd_prime_pow_zero_pos (hS p hpS).1 (hS p hpS).2 (he p hpS)
      have hq0_pos := g_odd_prime_pow_zero_pos (hS q hqS).1 (hS q hqS).2 (he q hqS)
      have hp1_pos := lt_trans hp0_pos hp01
      have hq1_pos := lt_trans hq0_pos hq01
      rcases hsub I hI with rfl | rfl | rfl | rfl <;>
        rcases hsub J hJ with rfl | rfl | rfl | rfl
      · exact hIJ rfl
      · rw [hv_empty, hv_p] at hij
        exact (Nat.mul_lt_mul_of_pos_right hp01 hq1_pos).ne' hij
      · rw [hv_empty, hv_q] at hij
        exact (Nat.mul_lt_mul_of_pos_left hq01 hp1_pos).ne' hij
      · rw [hv_empty, hv_pq] at hij
        exact (Nat.mul_lt_mul'' hp01 hq01).ne' hij
      · rw [hv_p, hv_empty] at hij
        exact (Nat.mul_lt_mul_of_pos_right hp01 hq1_pos).ne hij
      · exact hIJ rfl
      · rw [hv_p, hv_q] at hij
        exact odd_prime_pair_cross_ne (hS p hpS).1 (hS p hpS).2 (he p hpS)
          (hS q hqS).1 (hS q hqS).2 (he q hqS) hpq hij
      · rw [hv_p, hv_pq] at hij
        exact (Nat.mul_lt_mul_of_pos_left hq01 hp0_pos).ne' hij
      · rw [hv_q, hv_empty] at hij
        exact (Nat.mul_lt_mul_of_pos_left hq01 hp1_pos).ne hij
      · rw [hv_q, hv_p] at hij
        exact odd_prime_pair_cross_ne (hS p hpS).1 (hS p hpS).2 (he p hpS)
          (hS q hqS).1 (hS q hqS).2 (he q hqS) hpq hij.symm
      · exact hIJ rfl
      · rw [hv_q, hv_pq] at hij
        exact (Nat.mul_lt_mul_of_pos_right hp01 hq0_pos).ne' hij
      · rw [hv_pq, hv_empty] at hij
        exact (Nat.mul_lt_mul'' hp01 hq01).ne hij
      · rw [hv_pq, hv_p] at hij
        exact (Nat.mul_lt_mul_of_pos_left hq01 hp0_pos).ne hij
      · rw [hv_pq, hv_q] at hij
        exact (Nat.mul_lt_mul_of_pos_right hp01 hq0_pos).ne hij
      · exact hIJ rfl

private lemma coprime_two_pow_odd_prime_prod {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (2 ^ a).Coprime (∏ p ∈ S, p ^ e p) := by
  refine Nat.Coprime.prod_right fun p hp ↦ Nat.Coprime.pow _ _ ?_
  exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd ↦
    (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp hdvd).symm

/-- Corollary 2.4(ii), exact image characterization: if $n = 2^a \prod_{p \in S} p^{e(p)}$
with $a > 0$ and $S$ a finite set of distinct odd primes with $e(p) > 0$, then the set of
values assumed by $g_n(x)$ is $\{0\} \cup \{g_{2^a}(1)\,\Phi_{S,e}(I) \mid I \subseteq S\}$. -/
theorem range_g_two_mul_odd_prime_prod {a : ℕ} (ha : 0 < a) {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) :
    Set.range (g (2 ^ a * ∏ p ∈ S, p ^ e p)) =
      insert 0 ((fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I) ''
        (S.powerset : Set (Finset ℕ))) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  have hcop := coprime_two_pow_odd_prime_prod (a := a) (e := e) hS
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
    Finset.mem_powerset]
  constructor
  · rintro ⟨x, rfl⟩
    rw [g_mul_of_coprime hcop x]
    by_cases h2x : (2 : ℤ) ∣ x
    · left
      rw [g_prime_pow_of_dvd Nat.prime_two ha h2x, g_two_pow_zero ha, zero_mul]
    · right
      refine ⟨S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x), Finset.filter_subset _ _, ?_⟩
      rw [g_prime_pow_of_not_dvd Nat.prime_two ha h2x, g_odd_prime_prod_eq_subsetValue hSp he x]
  · rintro (rfl | ⟨I, hIS, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [g_mul_of_coprime hcop 0, g_two_pow_zero ha, zero_mul]
    · refine ⟨((∏ q ∈ I, q : ℕ) : ℤ), ?_⟩
      have hndvd2 : ¬ (((2 : ℕ) : ℤ) ∣ ((∏ q ∈ I, q : ℕ) : ℤ)) := by
        rw [Int.ofNat_dvd, natPrime_dvd_finset_prod_iff Nat.prime_two]
        rintro ⟨q, hqI, h2q⟩
        have hqS := hIS hqI
        exact (hS q hqS).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS q hqS).1).mp h2q).symm
      rw [g_mul_of_coprime hcop, g_prime_pow_of_not_dvd Nat.prime_two ha hndvd2,
        g_odd_prime_prod_eq_subsetValue hSp he, filter_dvd_prod_eq_of_subset hSp hIS]

/-- Corollary 2.4(ii), upper bound: for $n = 2^a \prod_{p \in S} p^{e(p)}$ with $a > 0$ and
$r = |S|$ distinct odd primes, $g_n(x)$ takes at most $2^r + 1$ values. -/
theorem ncard_range_g_two_mul_odd_prime_prod_le {a : ℕ} (ha : 0 < a) {S : Finset ℕ}
    {e : ℕ → ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p) :
    (Set.range (g (2 ^ a * ∏ p ∈ S, p ^ e p))).ncard ≤ 2 ^ S.card + 1 := by
  classical
  rw [range_g_two_mul_odd_prime_prod ha hS he, ← Finset.coe_image]
  calc
    (insert 0 ((S.powerset.image fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I) :
        Set ℕ)).ncard ≤
        ((S.powerset.image fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I) :
          Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
    _ = (S.powerset.image fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I).card + 1 := by
        rw [Set.ncard_coe_finset]
    _ ≤ S.powerset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 ^ S.card + 1 := by rw [Finset.card_powerset]

/-- Corollary 2.4(ii), corrected exact count $2^r + 1$: when the $2^r$ odd-prime subset
products are pairwise distinct, $g_n(x)$ for $n = 2^a \prod_{p \in S} p^{e(p)}$ ($a > 0$) takes
$2^r + 1$ distinct values (correcting the paper's typographical $2^{r-1} + 1$). -/
theorem ncard_range_g_two_mul_odd_prime_prod_eq_of_injOn {a : ℕ} (ha : 0 < a) {S : Finset ℕ}
    {e : ℕ → ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (he : ∀ p ∈ S, 0 < e p)
    (hinj : Set.InjOn (oddPrimePowSubsetValue S e) (S.powerset : Set (Finset ℕ))) :
    (Set.range (g (2 ^ a * ∏ p ∈ S, p ^ e p))).ncard = 2 ^ S.card + 1 := by
  classical
  have hg2_pos : 0 < g (2 ^ a) 1 := by
    rw [g_two_pow_one ha]
    positivity
  have hnotmem :
      0 ∉ (fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I) ''
        (S.powerset : Set (Finset ℕ)) := by
    rintro ⟨I, hIS, hzero⟩
    rw [Finset.mem_coe, Finset.mem_powerset] at hIS
    exact (Nat.mul_pos hg2_pos (oddPrimePowSubsetValue_pos hS he hIS)).ne' hzero
  have hinj' :
      Set.InjOn (fun I ↦ g (2 ^ a) 1 * oddPrimePowSubsetValue S e I)
        (S.powerset : Set (Finset ℕ)) := by
    intro I hI J hJ hij
    exact hinj hI hJ (Nat.eq_of_mul_eq_mul_left hg2_pos hij)
  rw [range_g_two_mul_odd_prime_prod ha hS he, Set.ncard_insert_of_notMem hnotmem,
    ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj',
    Finset.card_powerset]

/-! ### Worked Examples at the End of Section 2 ($n = 75$ and $n = 24$) -/

private lemma g_three_zero : g 3 0 = 8 := by
  simpa using g_prime_pow_zero (p := 3) (k := 1) (by decide) (by decide) (by decide)

private lemma g_three_one : g 3 1 = 20 := by
  simpa using g_prime_pow_one (p := 3) (k := 1) (by decide) (by decide) (by decide)

private lemma g_twenty_five_zero : g 25 0 = 8000 := by
  simpa [show (25 : ℕ) = 5 ^ 2 by decide] using
    g_prime_pow_zero (p := 5) (k := 2) (by decide) (by decide) (by decide)

private lemma g_twenty_five_one : g 25 1 = 13000 := by
  simpa [show (25 : ℕ) = 5 ^ 2 by decide] using
    g_prime_pow_one (p := 5) (k := 2) (by decide) (by decide) (by decide)

private lemma g_eight_zero : g 8 0 = 0 := by
  simpa [show (8 : ℕ) = 2 ^ 3 by decide] using g_two_pow_zero (k := 3) (by decide)

private lemma g_eight_one : g 8 1 = 384 := by
  simpa [show (8 : ℕ) = 2 ^ 3 by decide] using g_two_pow_one (k := 3) (by decide)

/-- Worked Example 1 (1): $g_{75}(0) = g_3(0)\, g_{25}(0) = 64000$. -/
theorem g_75_zero : g 75 0 = 64000 := by
  rw [show (75 : ℕ) = 3 * 25 by decide, g_mul_of_coprime (by decide) 0,
    g_three_zero, g_twenty_five_zero]

/-- Worked Example 1 (2): $g_{75}(1) = g_3(1)\, g_{25}(1) = 260000$. -/
theorem g_75_one : g 75 1 = 260000 := by
  rw [show (75 : ℕ) = 3 * 25 by decide, g_mul_of_coprime (by decide) 1,
    g_three_one, g_twenty_five_one]

/-- Worked Example 1 (3): $g_{75}(3) = g_3(0)\, g_{25}(1) = 104000$. -/
theorem g_75_three : g 75 3 = 104000 := by
  rw [show (75 : ℕ) = 3 * 25 by decide, g_mul_of_coprime (by decide) 3,
    show (3 : ℕ) = 3 ^ 1 by decide,
    g_prime_pow_of_dvd (p := 3) (k := 1) (by decide) (by decide) (by decide),
    show (25 : ℕ) = 5 ^ 2 by decide,
    g_prime_pow_of_not_dvd (p := 5) (k := 2) (by decide) (by decide) (by decide),
    show (3 ^ 1 : ℕ) = 3 by decide, show (5 ^ 2 : ℕ) = 25 by decide,
    g_three_zero, g_twenty_five_one]

/-- Worked Example 1 (4): $g_{75}(5) = g_3(1)\, g_{25}(0) = 160000$. -/
theorem g_75_five : g 75 5 = 160000 := by
  rw [show (75 : ℕ) = 3 * 25 by decide, g_mul_of_coprime (by decide) 5,
    show (3 : ℕ) = 3 ^ 1 by decide,
    g_prime_pow_of_not_dvd (p := 3) (k := 1) (by decide) (by decide) (by decide),
    show (25 : ℕ) = 5 ^ 2 by decide,
    g_prime_pow_of_dvd (p := 5) (k := 2) (by decide) (by decide) (by decide),
    show (3 ^ 1 : ℕ) = 3 by decide, show (5 ^ 2 : ℕ) = 25 by decide,
    g_three_one, g_twenty_five_zero]

/-- Worked Example 1 illustration: $g_{75}(14) = 260000$. -/
theorem g_75_fourteen : g 75 14 = 260000 := by
  rw [g_eq_of_gcd_eq (n := 75) (a := 14) (b := 1) (by decide), g_75_one]

/-- Worked Example 1 illustration: $g_{75}(35) = 160000$. -/
theorem g_75_thirty_five : g 75 35 = 160000 := by
  rw [g_eq_of_gcd_eq (n := 75) (a := 35) (b := 5) (by decide), g_75_five]

/-- Worked Example 1 complete value set: $\mathrm{range}(g_{75}) =
\{64000, 260000, 104000, 160000\}$. -/
theorem range_g_75 : Set.range (g 75) = {64000, 260000, 104000, 160000} := by
  let S : Finset ℕ := {3, 5}
  let e : ℕ → ℕ := fun p ↦ if p = 3 then 1 else 2
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have he : ∀ p ∈ S, 0 < e p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hprod : ∏ p ∈ S, p ^ e p = 75 := by
    rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]
    decide
  rw [← hprod, range_g_odd_prime_prod hS he]
  have hpow : (S.powerset : Set (Finset ℕ)) = {∅, {3}, {5}, {3, 5}} := by
    ext I
    simp only [Finset.mem_coe, Finset.mem_powerset, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hI
      by_cases h3 : 3 ∈ I <;> by_cases h5 : 5 ∈ I
      · right; right; right
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa [S] using hI hx,
          fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
      · right; left
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h3⟩
        rcases Finset.mem_insert.mp (hI hx) with rfl | hx5
        · rfl
        · exact absurd (Finset.mem_singleton.mp hx5 ▸ hx) h5
      · right; right; left
        ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h5⟩
        rcases Finset.mem_insert.mp (hI hx) with hx3 | hx5
        · exact absurd (hx3 ▸ hx) h3
        · exact Finset.mem_singleton.mp hx5
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hI hx) with rfl | hx5
        · exact h3 hx
        · exact h5 (Finset.mem_singleton.mp hx5 ▸ hx)
    · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all [S]
  have h3_0 : g (3 ^ e 3) 0 = 8 := by
    have : 3 ^ e 3 = 3 := by decide
    rw [this, g_three_zero]
  have h3_1 : g (3 ^ e 3) 1 = 20 := by
    have : 3 ^ e 3 = 3 := by decide
    rw [this, g_three_one]
  have h5_0 : g (5 ^ e 5) 0 = 8000 := by
    have : 5 ^ e 5 = 25 := by decide
    rw [this, g_twenty_five_zero]
  have h5_1 : g (5 ^ e 5) 1 = 13000 := by
    have : 5 ^ e 5 = 25 := by decide
    rw [this, g_twenty_five_one]
  rw [hpow, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  have hv_empty : oddPrimePowSubsetValue S e ∅ = 260000 := by
    have hsd : S \ ∅ = {3, 5} := Finset.sdiff_empty
    rw [oddPrimePowSubsetValue, Finset.prod_empty, one_mul, hsd,
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5), h3_1, h5_1]
    norm_num
  have hv_3 : oddPrimePowSubsetValue S e {3} = 104000 := by
    have hsd : S \ {3} = {5} := by
      ext x
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [oddPrimePowSubsetValue, Finset.prod_singleton, hsd, Finset.prod_singleton, h3_0, h5_1]
  have hv_5 : oddPrimePowSubsetValue S e {5} = 160000 := by
    have hsd : S \ {5} = {3} := by
      ext x
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [oddPrimePowSubsetValue, Finset.prod_singleton, hsd, Finset.prod_singleton, h3_1, h5_0]
  have hv_35 : oddPrimePowSubsetValue S e {3, 5} = 64000 := by
    have hsd : S \ {3, 5} = ∅ := Finset.sdiff_self _
    rw [oddPrimePowSubsetValue, hsd, Finset.prod_empty, mul_one,
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5), h3_0, h5_0]
    norm_num
  rw [hv_empty, hv_3, hv_5, hv_35]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Worked Example 1 value count: $g_{75}$ takes $4 = 2^2$ distinct values. -/
theorem ncard_range_g_75 : (Set.range (g 75)).ncard = 4 := by
  rw [range_g_75, Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_singleton]

/-- Worked Example 2 (1): $g_{24}(0) = g_8(0)\, g_3(0) = 0$. -/
theorem g_24_zero : g 24 0 = 0 := by
  rw [show (24 : ℕ) = 8 * 3 by decide, g_mul_of_coprime (by decide) 0,
    g_eight_zero, zero_mul]

/-- Worked Example 2 (2): $g_{24}(1) = g_8(1)\, g_3(1) = 7680$. -/
theorem g_24_one : g 24 1 = 7680 := by
  rw [show (24 : ℕ) = 8 * 3 by decide, g_mul_of_coprime (by decide) 1,
    g_eight_one, g_three_one]

/-- Worked Example 2 (3): $g_{24}(3) = g_8(1)\, g_3(0) = 3072$. -/
theorem g_24_three : g 24 3 = 3072 := by
  rw [show (24 : ℕ) = 8 * 3 by decide, g_mul_of_coprime (by decide) 3,
    show (8 : ℕ) = 2 ^ 3 by decide,
    g_prime_pow_of_not_dvd (p := 2) (k := 3) (by decide) (by decide) (by decide)]
  conv_lhs => arg 2; rw [show (3 : ℕ) = 3 ^ 1 by decide]
  rw [g_prime_pow_of_dvd (p := 3) (k := 1) (by decide) (by decide) (by decide),
    show (2 ^ 3 : ℕ) = 8 by decide, show (3 ^ 1 : ℕ) = 3 by decide,
    g_eight_one, g_three_zero]

/-- Worked Example 2 illustration: $g_{24}(14) = 0$. -/
theorem g_24_fourteen : g 24 14 = 0 := by
  rw [show (24 : ℕ) = 8 * 3 by decide, g_mul_of_coprime (by decide) 14,
    show (8 : ℕ) = 2 ^ 3 by decide,
    g_prime_pow_of_dvd (p := 2) (k := 3) (by decide) (by decide) (by decide),
    g_two_pow_zero (k := 3) (by decide), zero_mul]

/-- Worked Example 2 illustration: $g_{24}(35) = g_{24}(11) = 7680$. -/
theorem g_24_thirty_five : g 24 35 = 7680 := by
  rw [g_eq_of_gcd_eq (n := 24) (a := 35) (b := 11) (by decide),
    g_eq_of_gcd_eq (n := 24) (a := 11) (b := 1) (by decide), g_24_one]

/-- Worked Example 2 complete value set: $\mathrm{range}(g_{24}) = \{0, 7680, 3072\}$. -/
theorem range_g_24 : Set.range (g 24) = {0, 7680, 3072} := by
  let S : Finset ℕ := {3}
  let e : ℕ → ℕ := fun _ ↦ 1
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    simp only [S, Finset.mem_singleton] at hp
    subst hp
    decide
  have he : ∀ p ∈ S, 0 < e p := fun _ _ ↦ Nat.zero_lt_one
  have hprod : 2 ^ 3 * ∏ p ∈ S, p ^ e p = 24 := by
    simp [S, e]
  rw [← hprod, range_g_two_mul_odd_prime_prod (a := 3) (by decide) hS he]
  have hpow : (S.powerset : Set (Finset ℕ)) = {∅, {3}} := by
    ext I
    simp only [S, Finset.mem_coe, Finset.mem_powerset, Finset.subset_singleton_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hpow, Set.image_insert_eq, Set.image_singleton]
  have hg8 : g (2 ^ 3) 1 = 384 := by simpa [show (2 ^ 3 : ℕ) = 8 by decide] using g_eight_one
  have hv_empty : oddPrimePowSubsetValue S e ∅ = 20 := by
    simp [S, e, oddPrimePowSubsetValue, g_three_one]
  have hv_3 : oddPrimePowSubsetValue S e {3} = 8 := by
    simp [S, e, oddPrimePowSubsetValue, g_three_zero]
  rw [hg8, hv_empty, hv_3]

/-- Worked Example 2 value count and formal counterexample to Corollary 2.4(ii)'s typo:
$24 = 2^3 \cdot 3^1$ has $r = 1$ odd prime factor and $g_{24}$ takes $3 = 2^1 + 1$ distinct values,
whereas Corollary 2.4(ii) in the paper misstates $2^{r-1} + 1 = 2^0 + 1 = 2$. -/
theorem corollary_2_4_ii_counterexample_24 :
    (Set.range (g 24)).ncard = 3 ∧ (Set.range (g 24)).ncard ≠ 2 ^ (1 - 1) + 1 := by
  have hcard : (Set.range (g 24)).ncard = 3 := by
    rw [range_g_24, Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
  exact ⟨hcard, by omega⟩

end Papers.arxiv_2103_11077
