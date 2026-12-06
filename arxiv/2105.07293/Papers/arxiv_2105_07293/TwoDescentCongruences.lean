module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2105_07293.TwoDescent

/-!
# Integral 2-Descent Decomposition and Modular Congruence Criteria

This module supplies the integral squarefree decomposition, rational cross-multiplication,
odd-prime quadratic-reciprocity (`lbit`) equations, and $2$-adic (`ZMod 8`) congruence criteria
used in the upper rank bounds of `arXiv:2105.07293v1` on `diagQ A B`.

## Source correspondence

* `arXiv:2105.07293v1`, Sections 2–4 (2-descent upper-bound equations on `y^2 = x(x + A)(x + B)`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Integral 2-descent decomposition and congruence tools -/

section IntegralTwoDescent

/-- Helper multiplier `p` when `b = true`, else `1`. -/
@[expose] def powIf (p : ℕ) (b : Bool) : ℕ := if b then p else 1

@[simp] theorem powIf_true (p : ℕ) : powIf p true = p := by rw [powIf]; simp
@[simp] theorem powIf_false (p : ℕ) : powIf p false = 1 := by rw [powIf]; simp

theorem not_dvd_powIf {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (b : Bool) :
    ¬ p ∣ powIf q b := by
  cases b <;> simp [powIf, hp.not_dvd_one, hpq]

theorem peel_primes : ∀ (ps : List ℕ) {n : ℕ}, 0 < n → ps.Nodup →
    (∀ p ∈ ps, p.Prime) → (∀ p, p.Prime → p ∉ ps → Even (n.factorization p)) →
    ∃ z : ℕ, n = (ps.map fun p ↦ powIf p (decide (Odd (n.factorization p)))).prod * z ^ 2
  | [], _, _, _, _, hev =>
    let ⟨z, hz⟩ := Nat.isSquare_iff_even_factorization.mpr fun p hp ↦ hev p hp (by simp)
    ⟨z, by simp [hz, sq]⟩
  | p :: ps, n, hn, hnd, hpr, hev => by
    rw [List.nodup_cons] at hnd; have hp := hpr p List.mem_cons_self
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq ↦ hpr q (List.mem_cons_of_mem p hq)
    by_cases hodd : Odd (n.factorization p)
    · have hpd : p ∣ n := by_contra fun h ↦
        Nat.not_odd_zero (Nat.factorization_eq_zero_of_not_dvd h ▸ hodd)
      set m := n / p; have hm_eq : n = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hm_fac : ∀ q, m.factorization q = n.factorization q - (if p = q then 1 else 0) :=
        fun q ↦ by
          have h1 := congrArg (fun k : ℕ ↦ k.factorization q) hm_eq
          rw [Nat.factorization_mul hp.ne_zero hm_pos.ne', hp.factorization] at h1
          simp only [Finsupp.add_apply, Finsupp.single_apply] at h1; omega
      obtain ⟨z, hz⟩ := peel_primes ps hm_pos hnd.2 hpr' fun q hq hnin ↦ by
        rw [hm_fac q]; split_ifs with hqp
        · subst hqp; rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd
          have := hp.factorization_pos_of_dvd hn.ne' hpd; omega
        · exact hev q hq (by simp [Ne.symm hqp, hnin])
      have hmap : (ps.map fun q ↦ powIf q (decide (Odd (m.factorization q)))) =
          ps.map fun q ↦ powIf q (decide (Odd (n.factorization q))) :=
        List.map_congr_left fun q hq ↦ by simp [hm_fac q, show p ≠ q from fun h ↦ hnd.1 (h ▸ hq)]
      exact ⟨z, by rw [List.map_cons, List.prod_cons, show powIf p (decide _) = p from by
        simp [powIf, hodd], ← hmap, mul_assoc]; exact hm_eq.trans (congrArg (p * ·) hz)⟩
    · obtain ⟨z, hz⟩ := peel_primes ps hn hnd.2 hpr' fun q hq hnin ↦
        if hqp : q = p then hqp ▸ Nat.not_odd_iff_even.mp hodd else hev q hq (by simp [hqp, hnin])
      exact ⟨z, by rw [List.map_cons, List.prod_cons, show powIf p (decide _) = 1 from by
        simp [powIf, hodd], one_mul]; exact hz⟩

theorem even_fac_of_v {p n t : ℕ} (hp : p.Prime) (hn : n ≠ 0) (ht : t ≠ 0)
    (he : (padicValRat p ((n : ℚ) / (t : ℚ) ^ 2) : ZMod 2) = 0) : Even (n.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩; have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [padicValRat.div (Nat.cast_ne_zero.mpr hn) (pow_ne_zero 2 htq), sq, padicValRat.mul htq htq,
    padicValRat.of_nat, padicValRat.of_nat, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨k, hk⟩ := he; exact Nat.even_iff.mpr (by omega)

theorem sum_even_fac_of_mul3_sq {a b c y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) (p : ℕ) :
    Even (a.factorization p + b.factorization p + c.factorization p) := ⟨y.factorization p, by
  have h0 := congrArg (fun k : ℕ ↦ k.factorization p) h
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb,
    Nat.factorization_pow] at h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, two_mul] at h0; exact h0⟩

theorem even_fac_of_not_mem {a b c y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) {l₁ l₂ l : List ℕ}
    (hs₁ : ∀ p ∈ l₁, p ∈ l) (hs₂ : ∀ p ∈ l₂, p ∈ l)
    (hd₁ : ∀ {p : ℕ}, p.Prime → p ∣ a → p ∣ b → p ∈ l₁)
    (hd₂ : ∀ {p : ℕ}, p.Prime → p ∣ a → p ∣ c → p ∈ l₂)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ l) : Even (a.factorization p) := by
  by_cases hpa : p ∣ a
  · have hb' : ¬ p ∣ b := fun hb' ↦ hn (hs₁ p (hd₁ hp hpa hb'))
    have hc' : ¬ p ∣ c := fun hc' ↦ hn (hs₂ p (hd₂ hp hpa hc'))
    have hs := sum_even_fac_of_mul3_sq ha hb hc h p
    rwa [Nat.factorization_eq_zero_of_not_dvd hb', Nat.factorization_eq_zero_of_not_dvd hc'] at hs
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Even.zero

theorem odd_iff_of_mul3_sq {a b c y p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = y ^ 2) (hce : Even (c.factorization p)) :
    Odd (a.factorization p) ↔ Odd (b.factorization p) := by
  have hs := sum_even_fac_of_mul3_sq ha hb hc h p
  rw [Nat.odd_iff, Nat.odd_iff]; rw [Nat.even_iff] at hs hce; omega

theorem dvd_step_of_coprime {m t p a k : ℕ} (hcop : Nat.Coprime m t) (hp : p.Prime)
    (ha : p ∣ m + a * t ^ 2) (hak : p ∣ m + (a + k) * t ^ 2) : p ∣ k := by
  refine (hp.dvd_mul.mp ((Nat.dvd_add_right ha).mp
    (by rw [show m + a * t ^ 2 + k * t ^ 2 = m + (a + k) * t ^ 2 by ring]
        exact hak))).resolve_right
    fun ht ↦ hp.not_dvd_one ?_
  have hpt := hp.dvd_of_dvd_pow ht
  exact hcop ▸ Nat.dvd_gcd
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp ha) hpt

theorem dvd_prime_prod_mem {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List (ℕ × ℕ)}, (∀ x ∈ ps, x.1.Prime) →
      p ∣ (ps.map fun x ↦ x.1 ^ x.2).prod → p ∈ ps.map Prod.fst
  | [], _, h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | (q, k) :: ps, hpr, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hrest
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (hpr _ List.mem_cons_self)).mp
        (hp.dvd_of_dvd_pow hq)).resolve_left hp.ne_one))
    · exact List.mem_cons.mpr (Or.inr (dvd_prime_prod_mem hp
        (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx)) hrest))

theorem dvd_prod_of_add {f₁ t a b A B p : ℕ} {ps : List (ℕ × ℕ)}
    (hcop : Nat.Coprime f₁ t) (hpr : ∀ x ∈ ps, x.1.Prime)
    (ha : a = f₁ + A * t ^ 2) (hb : b = f₁ + B * t ^ 2)
    (hAB : A + (ps.map fun x ↦ x.1 ^ x.2).prod = B)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) : p ∈ ps.map Prod.fst :=
  dvd_prime_prod_mem hp hpr <| dvd_step_of_coprime hcop hp (ha ▸ hpa) ((hAB ▸ hb) ▸ hpb)

theorem isSquare_zmod_of_mul_sq {p : ℕ} [Fact p.Prime] {u a b : ZMod p}
    (hb : b ≠ 0) (h : u * b ^ 2 = a ^ 2) : IsSquare u := ⟨a * b⁻¹, by
  rw [← sq, mul_pow, ← h, mul_assoc, ← mul_pow,
    ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr hb), one_pow, mul_one]⟩

theorem zmod_sq_of_mod_cong {p t f₁ fa fb u₁ ua ub z₁ za zb A B k : ℕ} {rA : ZMod p}
    (hp : p.Prime) (hcop : Nat.Coprime f₁ t) (hrA : (A : ZMod p) = rA ^ 2) (hrA0 : rA ≠ 0)
    (hpB : p ∣ B) (hfa : fa = f₁ + A * t ^ 2) (hfb : fb = f₁ + B * t ^ 2)
    (hf1 : f₁ = u₁ * z₁ ^ 2) (hfa' : fa = ua * za ^ 2) (hfb' : fb = ub * zb ^ 2)
    (hmul : ¬ p ∣ f₁ → u₁ * ub = ua * k ^ 2 ∧ ¬ p ∣ k) : IsSquare (ua : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpf1 : p ∣ f₁
  · have hpt : ¬ p ∣ t := fun ht ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpf1 ht)
    have hpA : ¬ p ∣ A := fun hpa ↦ hrA0 <| by
      have h0 : rA ^ 2 = 0 := by rw [← hrA, ZMod.natCast_eq_zero_iff]; exact hpa
      exact sq_eq_zero_iff.mp h0
    have hpza : ¬ p ∣ za := fun hza ↦ (hp.dvd_mul.mp ((Nat.dvd_add_right hpf1).mp
      (hfa ▸ hfa' ▸ dvd_mul_of_dvd_right (dvd_pow hza two_ne_zero) _))).elim
      hpA (fun h2 ↦ hpt (hp.dvd_of_dvd_pow h2))
    refine isSquare_zmod_of_mul_sq (a := rA * (t : ZMod p))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) (hfa'.symm.trans hfa)
    push_cast at h1 ⊢
    rw [h1, (ZMod.natCast_eq_zero_iff f₁ p).mpr hpf1, zero_add, hrA]; ring
  · obtain ⟨hk_eq, hpk⟩ := hmul hpf1
    have hpzb : ¬ p ∣ zb := fun hzb ↦ hpf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpB _)).mp
      (hfb ▸ hfb' ▸ dvd_mul_of_dvd_right (dvd_pow hzb two_ne_zero) _))
    refine isSquare_zmod_of_mul_sq (a := (u₁ * z₁ : ZMod p))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hp.dvd_mul.mp (not_or.mpr ⟨hpzb, hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hfb
    push_cast at h1; rw [(ZMod.natCast_eq_zero_iff B p).mpr hpB, zero_mul, add_zero, hf1, hfb']
      at h1
    have h2 := congrArg ((u₁ : ZMod p) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod p) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(zb : ZMod p) ^ 2 * hk + h2

theorem zmod_sq_of_mod_cong_diff {p t f₁ f₂ f₃ u₁ u₂ u₃ z₁ z₂ z₃ A B k : ℕ} {rNegA : ZMod p}
    (hp : p.Prime) (hcop : Nat.Coprime f₁ t) (hrA : (-((A : ℤ) : ZMod p)) = rNegA ^ 2)
    (hrA0 : rNegA ≠ 0) (hpC : p ∣ B - A) (hAB : A < B)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hf2' : f₂ = u₂ * z₂ ^ 2) (hf3' : f₃ = u₃ * z₃ ^ 2)
    (hmul : ¬ p ∣ f₂ → u₂ * u₃ = u₁ * k ^ 2 ∧ ¬ p ∣ k) : IsSquare (u₁ : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  by_cases hpf2 : p ∣ f₂
  · have hpf1 : ¬ p ∣ f₁ := fun h1 ↦ by
      have hpAt : p ∣ A * t ^ 2 := (Nat.dvd_add_right h1).mp (hf2 ▸ hpf2)
      rcases hp.dvd_mul.mp hpAt with hpA | hpt
      · exact hrA0 (sq_eq_zero_iff.mp (by
          rw [← hrA, neg_eq_zero, Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hpA))
      · exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h1 (hp.dvd_of_dvd_pow hpt))
    have hpt : ¬ p ∣ t := fun ht ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow ht two_ne_zero) _)).mp (hf2 ▸ hpf2)) ht)
    have hpz1 : ¬ p ∣ z₁ := fun hz1 ↦ hpf1 (hf1' ▸ dvd_mul_of_dvd_right (dvd_pow hz1 two_ne_zero) _)
    refine isSquare_zmod_of_mul_sq (a := rNegA * (t : ZMod p))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_
    have h2 : (f₁ : ZMod p) = (f₂ : ZMod p) - (A : ZMod p) * (t : ZMod p) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hf2; push_cast at this; linear_combination -this
    have hf1_m : (u₁ : ZMod p) * (z₁ : ZMod p) ^ 2 = -((A : ℤ) : ZMod p) * (t : ZMod p) ^ 2 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hf1'; push_cast at hc
      rw [← hc, h2, (ZMod.natCast_eq_zero_iff f₂ p).mpr hpf2, zero_sub]
      simp [neg_mul]
    rw [hf1_m, hrA]; ring
  · obtain ⟨hk_eq, hpk⟩ := hmul hpf2
    have hpz3 : ¬ p ∣ z₃ := fun hz3 ↦ hpf2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpC _)).mp
      (hf32 ▸ hf3' ▸ dvd_mul_of_dvd_right (dvd_pow hz3 two_ne_zero) _))
    refine isSquare_zmod_of_mul_sq (a := (u₂ * z₂ : ZMod p))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hp.dvd_mul.mp (not_or.mpr ⟨hpz3, hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hf32
    push_cast at h1; rw [(ZMod.natCast_eq_zero_iff (B - A) p).mpr hpC, zero_mul, add_zero, hf2',
      hf3'] at h1
    have h2 := congrArg ((u₂ : ZMod p) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod p) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(z₃ : ZMod p) ^ 2 * hk + h2

theorem diag_rat_cross {A B : ℕ} (_hA : 0 < A) (_hAB : A < B) {x y : ℚ}
    (hns : (diagQ A B).toAffine.Nonsingular x y) (hx_pos : 0 < x) :
    ∃ f₁ f₂ f₃ t : ℕ, 0 < f₁ ∧ 0 < t ∧ Nat.Coprime f₁ t ∧
      f₂ = f₁ + A * t ^ 2 ∧ f₃ = f₁ + B * t ^ 2 ∧
      f₁ * f₂ * f₃ = y.num.natAbs ^ 2 ∧ x = (f₁ : ℚ) / (t : ℚ) ^ 2 ∧
      x + A = (f₂ : ℚ) / (t : ℚ) ^ 2 ∧ x + B = (f₃ : ℚ) / (t : ℚ) ^ 2 := by
  set m := x.num.natAbs; set q := x.den
  have hx_eq : x = (m : ℚ) / (q : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [← Int.cast_natCast x.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx_pos.le)]
  have hy_eq : y ^ 2 = x * (x + A) * (x + B) := (diagQ_equation_iff A B x y).mp hns.left
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hcross : y.num.natAbs ^ 2 * q ^ 3 =
      y.den ^ 2 * (m * (m + A * q) * (m + B * q)) := by
    exact_mod_cast (by
      rw [← Rat.num_div_den y, hx_eq] at hy_eq; field_simp [hq0, hy0] at hy_eq
      rw [show (y.num.natAbs : ℚ) ^ 2 = (y.num : ℚ) ^ 2 by
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]]
      linear_combination hy_eq : (y.num.natAbs : ℚ) ^ 2 * (q : ℚ) ^ 3 =
        (y.den : ℚ) ^ 2 * ((m : ℚ) * ((m : ℚ) + A * q) * ((m : ℚ) + B * q)))
  have hcop_add : ∀ k : ℕ, Nat.Coprime (m + k * q) q := fun k ↦ Nat.coprime_of_dvd fun p hp h1 h2 ↦
    hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_right h2 _)).mp h1)
      h2)
  have hq3_eq : q ^ 3 = y.den ^ 2 := Nat.dvd_antisymm
    ((((x.reduced.mul_left (hcop_add A)).mul_left (hcop_add B)).symm.pow_left 3
      ).dvd_of_dvd_mul_right ⟨y.num.natAbs ^ 2, by rw [mul_comm (q ^ 3), ← hcross]⟩)
    ((y.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
      ⟨m * (m + A * q) * (m + B * q), by rw [mul_comm (q ^ 3), hcross]⟩)
  obtain ⟨t, ht_eq⟩ := (Nat.isSquare_iff_even_factorization (n := q)).mpr fun p _ ↦ by
    have h32 : 3 * q.factorization p = 2 * y.den.factorization p := by
      simpa [Nat.factorization_pow] using congrArg (fun k : ℕ ↦ k.factorization p) hq3_eq
    rw [Nat.even_iff]; omega
  rw [← sq] at ht_eq; have ht_pos : 0 < t := by have := Nat.pos_of_ne_zero x.den_nz; nlinarith
  refine ⟨m, m + A * t ^ 2, m + B * t ^ 2, t,
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx_pos.ne'), ht_pos,
    Nat.coprime_of_dvd fun p hp hpm hpt ↦ hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hpm
      (show p ∣ q from ht_eq ▸ dvd_pow hpt two_ne_zero)), rfl, rfl,
    mul_left_cancel₀ (pow_ne_zero 2 y.den_nz) (by rw [← ht_eq, ← hcross, hq3_eq]; ring),
    by rw [hx_eq, ht_eq]; push_cast; rfl, ?_, ?_⟩ <;>
    (rw [hx_eq, ht_eq]; push_cast; field_simp [Nat.cast_ne_zero.mpr ht_pos.ne'])

private lemma list_prod_ofFn : ∀ {k : ℕ} (f : Fin k → ℕ),
    (List.ofFn f).prod = ∏ i : Fin k, f i
  | 0, _ => by simp
  | _ + 1, f => by rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn]

theorem peel_fin_primes {k : ℕ} (ps : Fin k → ℕ) {n : ℕ} (hn : 0 < n)
    (hinj : Function.Injective ps) (hpr : ∀ i : Fin k, (ps i).Prime)
    (hev : ∀ p : ℕ, p.Prime → (∀ i : Fin k, ps i ≠ p) → Even (n.factorization p)) :
    ∃ z : ℕ, n =
      (∏ i : Fin k, powIf (ps i) (decide (Odd (n.factorization (ps i))))) * z ^ 2 := by
  obtain ⟨z, hz⟩ := peel_primes (List.ofFn ps) hn (List.nodup_ofFn.mpr hinj)
    (fun p hp ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hp; hi ▸ hpr i)
    (fun p hp hnin ↦ hev p hp fun i hi ↦ hnin (List.mem_ofFn.mpr ⟨i, hi⟩))
  rw [List.map_ofFn, Function.comp_def, list_prod_ofFn] at hz
  exact ⟨z, hz⟩

theorem powIf_mul_xor (p : ℕ) (b₁ b₂ : Bool) :
    powIf p b₁ * powIf p (xor b₁ b₂) = powIf p b₂ * (powIf p (b₁ && !b₂)) ^ 2 := by
  cases b₁ <;> cases b₂ <;> simp [powIf, sq]

theorem powIf_mul_eq_xor (p : ℕ) (b₁ b₂ : Bool) :
    powIf p b₁ * powIf p b₂ = powIf p (xor b₁ b₂) * (powIf p (b₁ && b₂)) ^ 2 := by
  cases b₁ <;> cases b₂ <;> simp [powIf, sq]

theorem powIf_mul_xor' (p : ℕ) (b₁ b₂ : Bool) :
    powIf p b₂ * powIf p (xor b₁ b₂) = powIf p b₁ * (powIf p (b₂ && !b₁)) ^ 2 := by
  cases b₁ <;> cases b₂ <;> simp [powIf, sq]

theorem prod_powIf_mul_xor {k : ℕ} (ps : Fin k → ℕ) (b₁ b₂ : Fin k → Bool) :
    (∏ i : Fin k, powIf (ps i) (b₁ i)) * (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) =
      (∏ i : Fin k, powIf (ps i) (b₂ i)) *
        (∏ i : Fin k, powIf (ps i) (b₁ i && !b₂ i)) ^ 2 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ powIf_mul_xor (ps i) (b₁ i) (b₂ i)

theorem prod_powIf_mul_eq_xor {k : ℕ} (ps : Fin k → ℕ) (b₁ b₂ : Fin k → Bool) :
    (∏ i : Fin k, powIf (ps i) (b₁ i)) * (∏ i : Fin k, powIf (ps i) (b₂ i)) =
      (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) *
        (∏ i : Fin k, powIf (ps i) (b₁ i && b₂ i)) ^ 2 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ powIf_mul_eq_xor (ps i) (b₁ i) (b₂ i)

theorem prod_powIf_mul_xor' {k : ℕ} (ps : Fin k → ℕ) (b₁ b₂ : Fin k → Bool) :
    (∏ i : Fin k, powIf (ps i) (b₂ i)) * (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) =
      (∏ i : Fin k, powIf (ps i) (b₁ i)) *
        (∏ i : Fin k, powIf (ps i) (b₂ i && !b₁ i)) ^ 2 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ powIf_mul_xor' (ps i) (b₁ i) (b₂ i)

theorem not_dvd_prod_powIf {q : ℕ} (hq : q.Prime) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q) (c : Fin k → Bool) (hc₀ : c i₀ = false) :
    ¬ q ∣ ∏ i : Fin k, powIf (ps i) (c i) := by
  refine Finset.prod_induction (fun i ↦ powIf (ps i) (c i)) (fun x ↦ ¬ q ∣ x)
    (fun x y hx hy hxy ↦ (hq.dvd_mul.mp hxy).elim hx hy) hq.not_dvd_one fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp [powIf, hc₀, hq.not_dvd_one]
  · exact not_dvd_powIf hq (fun hd ↦
      hi (hinj (hps₀.trans (((Nat.dvd_prime (hpr i)).mp hd).resolve_left hq.ne_one)).symm))
      _

/-- Binary modular exponentiation with explicit fuel for fast kernel `decide` evaluation. -/
@[expose] def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, b, e + 1, m =>
      let h := modPowFuel fuel ((b * b) % m) ((e + 1) / 2) m
      if (e + 1) % 2 = 0 then h else (b * h) % m

theorem modPowFuel_eq : ∀ (fuel b e m : ℕ), e < 2 ^ fuel → modPowFuel fuel b e m = b ^ e % m
  | 0, b, e, m, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; rfl
  | fuel + 1, b, 0, m, _ => rfl
  | fuel + 1, b, e + 1, m, he => by
      have he_div : (e + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      have ih := modPowFuel_eq fuel ((b * b) % m) ((e + 1) / 2) m he_div
      have hsq : ((b * b) % m) ^ ((e + 1) / 2) % m = b ^ (2 * ((e + 1) / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul, mul_comm 2]
      rw [modPowFuel, ih, hsq]
      split_ifs with hev
      · rw [show 2 * ((e + 1) / 2) = e + 1 by omega]
      · rw [Nat.mul_mod_mod, ← pow_succ', show 2 * ((e + 1) / 2) + 1 = e + 1 by omega]

/-- Decidable quadratic-residue predicate mod `q` on integers (`true` if square or `q ∣ a`). -/
@[expose] def isLegendreSqInt (q : ℕ) (a : ℤ) : Bool :=
  let r := (a % (q : ℤ)).natAbs
  if r = 0 then true else decide (modPowFuel 20 r (q / 2) q = 1)

/-- Quadratic-character bit in `ZMod 2` (`0` if `isLegendreSqInt q a`, `1` otherwise). -/
@[expose] def lbit (q : ℕ) (a : ℤ) : ZMod 2 :=
  if isLegendreSqInt q a then 0 else 1

theorem lbit_def (q : ℕ) (a : ℤ) :
    lbit q a = if isLegendreSqInt q a then 0 else 1 := by
  rw [lbit]

theorem isLegendreSqInt_eq_true_iff {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21)
    {a : ℤ} (ha : (a : ZMod q) ≠ 0) :
    isLegendreSqInt q a = true ↔ IsSquare (a : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  set r := (a % (q : ℤ)).natAbs
  have hr_cast : (r : ℤ) = a % (q : ℤ) := Int.natAbs_of_nonneg (Int.emod_nonneg a hq0)
  have hrz : (r : ZMod q) = (a : ZMod q) := by
    have := congrArg (Int.cast : ℤ → ZMod q) hr_cast
    simpa [ZMod.intCast_mod] using this
  have hr_ne0 : r ≠ 0 := fun hr0 ↦ ha (by rw [← hrz, hr0, Nat.cast_zero])
  have hpow : modPowFuel 20 r (q / 2) q = r ^ (q / 2) % q :=
    modPowFuel_eq 20 r (q / 2) q (by omega)
  have hcast_pow : ((r ^ (q / 2) % q : ℕ) : ZMod q) = (r : ZMod q) ^ (q / 2) := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have heq1 : modPowFuel 20 r (q / 2) q = 1 ↔ (r : ZMod q) ^ (q / 2) = 1 := by
    rw [hpow]
    refine ⟨fun h ↦ by rw [← hcast_pow, h, Nat.cast_one], fun h ↦ ?_⟩
    have hv := congrArg ZMod.val h
    rw [← hcast_pow, ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos), ZMod.val_one q] at hv
    exact hv
  change (if r = 0 then true else decide (modPowFuel 20 r (q / 2) q = 1)) = true ↔
    IsSquare (a : ZMod q)
  rw [ite_eq_right hr_ne0, decide_eq_true_iff, heq1, hrz]
  exact (ZMod.euler_criterion q ha).symm

theorem lbit_eq_zero_iff {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21)
    {a : ℤ} (ha : (a : ZMod q) ≠ 0) :
    lbit q a = 0 ↔ IsSquare (a : ZMod q) := by
  rw [lbit, ← isLegendreSqInt_eq_true_iff hq hq21 ha]
  cases isLegendreSqInt q a <;> simp

theorem lbit_eq_zero_of_isSquare {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21)
    {a : ℤ} (ha : (a : ZMod q) ≠ 0) (hs : IsSquare (a : ZMod q)) : lbit q a = 0 :=
  (lbit_eq_zero_iff hq hq21 ha).mpr hs

theorem lbit_mul {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {a b : ℤ}
    (ha : (a : ZMod q) ≠ 0) (hb : (b : ZMod q) ≠ 0) :
    lbit q (a * b) = lbit q a + lbit q b := by
  have : Fact q.Prime := ⟨hq⟩
  have hab : ((a * b : ℤ) : ZMod q) ≠ 0 := by push_cast; exact mul_ne_zero ha hb
  have hchar : ∀ {x : ℤ}, (x : ZMod q) ≠ 0 →
      (lbit q x = 0 ↔ legendreSym q x = 1) ∧
      (lbit q x = 1 ↔ legendreSym q x = -1) := fun {x} hx ↦ by
    have h0 := (lbit_eq_zero_iff hq hq21 hx).trans (legendreSym.eq_one_iff q hx).symm
    have hneg : ¬ IsSquare (x : ZMod q) ↔ legendreSym q x = -1 :=
      (legendreSym.eq_neg_one_iff q).symm
    have h1 : lbit q x = 1 ↔ ¬ IsSquare (x : ZMod q) := by
      rw [← lbit_eq_zero_iff hq hq21 hx, lbit]
      cases isLegendreSqInt q x <;> simp
    exact ⟨h0, h1.trans hneg⟩
  rcases legendreSym.eq_one_or_neg_one q ha with ha1 | ha1 <;>
    rcases legendreSym.eq_one_or_neg_one q hb with hb1 | hb1
  · have hmul : legendreSym q (a * b) = 1 := by rw [legendreSym.mul, ha1, hb1]; norm_num
    rw [(hchar hab).1.mpr hmul, (hchar ha).1.mpr ha1, (hchar hb).1.mpr hb1, add_zero]
  · have hmul : legendreSym q (a * b) = -1 := by rw [legendreSym.mul, ha1, hb1]; norm_num
    rw [(hchar hab).2.mpr hmul, (hchar ha).1.mpr ha1, (hchar hb).2.mpr hb1, zero_add]
  · have hmul : legendreSym q (a * b) = -1 := by rw [legendreSym.mul, ha1, hb1]; norm_num
    rw [(hchar hab).2.mpr hmul, (hchar ha).2.mpr ha1, (hchar hb).1.mpr hb1, add_zero]
  · have hmul : legendreSym q (a * b) = 1 := by rw [legendreSym.mul, ha1, hb1]; norm_num
    rw [(hchar hab).1.mpr hmul, (hchar ha).2.mpr ha1, (hchar hb).2.mpr hb1]; decide

theorem lbit_powIf {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) (p : ℕ)
    (_hp : ((p : ℤ) : ZMod q) ≠ 0) (b : Bool) :
    lbit q ((powIf p b : ℕ) : ℤ) = b2z b * lbit q (p : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  cases b
  · rw [powIf_false, Nat.cast_one, b2z_false, zero_mul]
    exact lbit_eq_zero_of_isSquare hq hq21 (by norm_num) (by simp)
  · rw [powIf_true, b2z_true, one_mul]

theorem lbit_prod_powIf_erase {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ}
    (ps : Fin k → ℕ) (b : Fin k → Bool) (i₀ : Fin k) (hb0 : b i₀ = false)
    (hne : ∀ i : Fin k, i ≠ i₀ → ((ps i : ℤ) : ZMod q) ≠ 0) :
    lbit q ((∏ i : Fin k, powIf (ps i) (b i) : ℕ) : ℤ) =
      ∑ i ∈ Finset.univ.erase i₀, b2z (b i) * lbit q (ps i : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hprod_eq : ∏ i : Fin k, powIf (ps i) (b i) =
      ∏ i ∈ Finset.univ.erase i₀, powIf (ps i) (b i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ powIf (ps i) (b i)) (Finset.mem_univ i₀),
      hb0, powIf_false, one_mul]
  rw [hprod_eq]
  have hgen : ∀ s : Finset (Fin k), i₀ ∉ s →
      lbit q ((∏ i ∈ s, powIf (ps i) (b i) : ℕ) : ℤ) =
        ∑ i ∈ s, b2z (b i) * lbit q (ps i : ℤ) ∧
      (((∏ i ∈ s, powIf (ps i) (b i) : ℕ) : ℤ) : ZMod q) ≠ 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Nat.cast_one, Finset.sum_empty]
        refine ⟨lbit_eq_zero_of_isSquare hq hq21 (by norm_num) (by simp), by norm_num⟩
    | @insert a s has ih =>
        have ha0 : a ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
        have hss : i₀ ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
        obtain ⟨ih_eq, ih_ne⟩ := ih hss
        have hpa : ((powIf (ps a) (b a) : ℕ) : ZMod q) ≠ 0 := by
          cases b a <;> simp [powIf]
          simpa using hne a ha0
        have hpaZ : (((powIf (ps a) (b a) : ℕ) : ℤ) : ZMod q) ≠ 0 := by simpa using hpa
        rw [Finset.prod_insert has, Nat.cast_mul, Int.cast_mul,
          lbit_mul hq hq21 hpaZ ih_ne, lbit_powIf hq hq21 (ps a) (hne a ha0), ih_eq,
          Finset.sum_insert has]
        exact ⟨rfl, mul_ne_zero hpaZ ih_ne⟩
  exact (hgen _ (Finset.notMem_erase i₀ _)).1

private lemma zmod_sq_of_even_div_pow_B {q t f₁ fa fb u₁ ua ub z₁ za zb A B k y : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqB : q ∣ B)
    (hoddB : Odd (B.factorization q)) (hf1 : 0 < f₁) (ht : 0 < t)
    (hfa : fa = f₁ + A * t ^ 2) (hfb : fb = f₁ + B * t ^ 2)
    (hprod : f₁ * fa * fb = y ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hfa' : fa = ua * za ^ 2) (hfb' : fb = ub * zb ^ 2)
    (hev1 : Even (f₁.factorization q))
    (hq_nd1 : ¬ q ∣ u₁) (hq_ndb : ¬ q ∣ ub) (hk_eq : u₁ * ub = ua * k ^ 2) (hpk : ¬ q ∣ k) :
    IsSquare (ua : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqf1 : q ∣ f₁
  · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
    have hqfa : ¬ q ∣ fa := fun h ↦
      (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hfa ▸ h))).elim hqA
        (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
    have hfa_ne : fa ≠ 0 := by omega
    have hfb_ne : fb ≠ 0 := by omega
    have hevb : Even (fb.factorization q) := by
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hfa_ne hfb_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqfa, add_zero] at hs
      exact (Nat.even_add.mp hs).mp hev1
    have hB0 : B ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.factorization_zero] at hoddB; exact Nat.not_odd_zero hoddB
    have hvB_odd : Odd ((B * t ^ 2).factorization q) := by
      rw [Nat.factorization_mul hB0 (pow_ne_zero 2 ht.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
      rw [Nat.odd_iff] at hoddB; omega
    set e := f₁.factorization q
    set vB := (B * t ^ 2).factorization q
    have he_lt : e < vB := by
      by_contra hle
      have hne : e ≠ vB := fun heq ↦
        Nat.not_odd_iff_even.mpr hev1 (heq ▸ hvB_odd)
      have hv_lt : vB < e := by omega
      have hqf : q ^ (vB + 1) ∣ f₁ :=
        (hq.pow_dvd_iff_le_factorization hf1.ne').mpr (by omega)
      have hqBt : q ^ vB ∣ B * t ^ 2 := Nat.ordProj_dvd _ _
      have hqBt_not : ¬ q ^ (vB + 1) ∣ B * t ^ 2 := fun hd ↦ by
        have := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hB0 (pow_ne_zero 2 ht.ne'))).mp hd
        omega
      have hqfb : q ^ vB ∣ fb := hfb ▸ dvd_add ((pow_dvd_pow q (by omega)).trans hqf) hqBt
      have hqfb_not : ¬ q ^ (vB + 1) ∣ fb := fun hd ↦
        hqBt_not ((Nat.dvd_add_right hqf).mp (hfb ▸ hd))
      have hfb_fac : fb.factorization q = vB := by
        have hle1 := (hq.pow_dvd_iff_le_factorization hfb_ne).mp hqfb
        have hlt1 : fb.factorization q < vB + 1 := by
          by_contra hc
          exact hqfb_not ((hq.pow_dvd_iff_le_factorization hfb_ne).mpr (by omega))
        omega
      exact Nat.not_odd_iff_even.mpr hevb (hfb_fac ▸ hvB_odd)
    obtain ⟨m, hm_raw⟩ := hev1
    have hm : e = 2 * m := by change e = m + m at hm_raw; omega
    set Q := q ^ m
    have hQ0 : Q ≠ 0 := pow_ne_zero m hq.ne_zero
    have hQ2_eq : Q ^ 2 = q ^ e := by dsimp only [Q]; rw [← pow_mul, mul_comm, ← hm]
    have hQ2_f1 : Q ^ 2 ∣ f₁ := hQ2_eq ▸ Nat.ordProj_dvd _ _
    have hqf1_not : ¬ q ^ (e + 1) ∣ f₁ := fun hd ↦ by
      have := (hq.pow_dvd_iff_le_factorization hf1.ne').mp hd; omega
    have hQ2_Bt : Q ^ 2 * q ∣ B * t ^ 2 := by
      rw [hQ2_eq, ← pow_succ]
      exact (hq.pow_dvd_iff_le_factorization (mul_ne_zero hB0 (pow_ne_zero 2 ht.ne'))).mpr
        (by omega)
    obtain ⟨f₁', hf1'_eq⟩ := hQ2_f1
    have hqf1' : ¬ q ∣ f₁' := fun hd ↦ hqf1_not <| by
      rw [hf1'_eq, pow_succ, ← hQ2_eq]
      exact mul_dvd_mul_left (Q ^ 2) hd
    have hQ_z1 : Q ∣ z₁ := by
      have hz10 : z₁ ≠ 0 := fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_pow two_ne_zero, mul_zero])
      have hu10 : u₁ ≠ 0 := fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_mul])
      have hle_z : 2 * m ≤ 2 * z₁.factorization q := by
        have hfa_mul := congrArg (fun x : ℕ ↦ x.factorization q) hf1'
        rw [Nat.factorization_mul hu10 (pow_ne_zero 2 hz10), Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hq_nd1, zero_add] at hfa_mul
        have hf1_eq_e : f₁.factorization q = e := rfl
        rw [hfa_mul] at hf1_eq_e
        omega
      exact (hq.pow_dvd_iff_le_factorization hz10).mpr (by omega)
    obtain ⟨z₁', hz1'⟩ := hQ_z1
    have hf1'_sq : f₁' = u₁ * z₁' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hQ0) <| by
      calc Q ^ 2 * f₁' = f₁ := hf1'_eq.symm
        _ = u₁ * (Q * z₁') ^ 2 := by rw [hf1', hz1']
        _ = Q ^ 2 * (u₁ * z₁' ^ 2) := by ring
    obtain ⟨w, hw⟩ := hQ2_Bt
    have hQ2_fb : Q ^ 2 ∣ fb := hfb ▸ dvd_add ⟨f₁', hf1'_eq⟩ ⟨q * w, by rw [hw]; ring⟩
    have hQ_zb : Q ∣ zb := by
      have hfb_le : e ≤ fb.factorization q :=
        (hq.pow_dvd_iff_le_factorization hfb_ne).mp (hQ2_eq ▸ hQ2_fb)
      have hzb0 : zb ≠ 0 := fun h0 ↦ hfb_ne (by rw [hfb', h0, zero_pow two_ne_zero, mul_zero])
      have hub0 : ub ≠ 0 := fun h0 ↦ hfb_ne (by rw [hfb', h0, zero_mul])
      have hfb_mul := congrArg (fun x : ℕ ↦ x.factorization q) hfb'
      rw [Nat.factorization_mul hub0 (pow_ne_zero 2 hzb0), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hq_ndb, zero_add] at hfb_mul
      exact (hq.pow_dvd_iff_le_factorization hzb0).mpr (by omega)
    obtain ⟨zb', hzb'⟩ := hQ_zb
    have hfb'_eq : ub * zb' ^ 2 = f₁' + q * w := mul_left_cancel₀ (pow_ne_zero 2 hQ0) <| by
      calc Q ^ 2 * (ub * zb' ^ 2) = ub * (Q * zb') ^ 2 := by ring
        _ = fb := by rw [← hzb', ← hfb']
        _ = f₁ + B * t ^ 2 := hfb
        _ = Q ^ 2 * (f₁' + q * w) := by rw [hf1'_eq, hw]; ring
    have hqzb' : ¬ q ∣ zb' := fun hd ↦ hqf1' <| by
      have h1 : q ∣ ub * zb' ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _
      rw [hfb'_eq] at h1; exact (Nat.dvd_add_left (dvd_mul_right q w)).mp h1
    refine isSquare_zmod_of_mul_sq (a := (u₁ * z₁' : ZMod q))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hq.dvd_mul.mp (not_or.mpr ⟨hqzb', hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hfb'_eq
    push_cast at h1
    rw [ZMod.natCast_self, zero_mul, add_zero, hf1'_sq] at h1
    have h2 := congrArg ((u₁ : ZMod q) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod q) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(zb' : ZMod q) ^ 2 * hk + h2
  · have hqzb : ¬ q ∣ zb := fun hzb ↦ hqf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqB _)).mp
      (hfb ▸ hfb' ▸ dvd_mul_of_dvd_right (dvd_pow hzb two_ne_zero) _))
    refine isSquare_zmod_of_mul_sq (a := (u₁ * z₁ : ZMod q))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hq.dvd_mul.mp (not_or.mpr ⟨hqzb, hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hfb
    push_cast at h1
    rw [(ZMod.natCast_eq_zero_iff B q).mpr hqB, zero_mul, add_zero, hf1', hfb'] at h1
    have h2 := congrArg ((u₁ : ZMod q) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod q) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(zb : ZMod q) ^ 2 * hk + h2

theorem zmod_sq_of_odd_B {q t f₁ fa fb u₁ ua ub z₁ za zb A B k y : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqB : q ∣ B)
    (hoddB : Odd (B.factorization q)) (hf1 : 0 < f₁) (ht : 0 < t)
    (hfa : fa = f₁ + A * t ^ 2) (hfb : fb = f₁ + B * t ^ 2)
    (hprod : f₁ * fa * fb = y ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hfa' : fa = ua * za ^ 2) (hfb' : fb = ub * zb ^ 2)
    (hq_nd1 : Even (f₁.factorization q) → ¬ q ∣ u₁)
    (hq_ndb : Even (fb.factorization q) → ¬ q ∣ ub)
    (hmul : Even (f₁.factorization q) → u₁ * ub = ua * k ^ 2 ∧ ¬ q ∣ k) :
    (Even (f₁.factorization q) → IsSquare (ua : ZMod q)) ∧
      (Odd (f₁.factorization q) → IsSquare ((A * ua : ℕ) : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨fun hev1 ↦ ?_, fun hodd1 ↦ ?_⟩
  · have hfa_ne : fa ≠ 0 := by omega
    have hfb_ne : fb ≠ 0 := by omega
    have hevb : Even (fb.factorization q) := by
      by_cases hqf1 : q ∣ f₁
      · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
        have hqfa : ¬ q ∣ fa := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hfa ▸ h))).elim hqA
            (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
        have hs := sum_even_fac_of_mul3_sq hf1.ne' hfa_ne hfb_ne hprod q
        rw [Nat.factorization_eq_zero_of_not_dvd hqfa, add_zero] at hs
        exact (Nat.even_add.mp hs).mp hev1
      · have hqfb : ¬ q ∣ fb := fun h ↦
          hqf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqB _)).mp (hfb ▸ h))
        rw [Nat.factorization_eq_zero_of_not_dvd hqfb]; exact Even.zero
    obtain ⟨hk_eq, hpk⟩ := hmul hev1
    exact zmod_sq_of_even_div_pow_B hq hcop hqA hqB hoddB hf1 ht hfa hfb hprod hf1' hfa' hfb'
      hev1 (hq_nd1 hev1) (hq_ndb hevb) hk_eq hpk
  · have hqf1 : q ∣ f₁ := by_contra fun h ↦
      Nat.not_odd_zero (Nat.factorization_eq_zero_of_not_dvd h ▸ hodd1)
    have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
    have hqza : ¬ q ∣ za := fun hza ↦ (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp
      (hfa ▸ hfa' ▸ dvd_mul_of_dvd_right (dvd_pow hza two_ne_zero) _))).elim
      hqA (fun h2 ↦ hqt (hq.dvd_of_dvd_pow h2))
    refine isSquare_zmod_of_mul_sq (a := ((A * t : ℕ) : ZMod q))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) (hfa'.symm.trans hfa)
    push_cast at h1 ⊢
    rw [(ZMod.natCast_eq_zero_iff f₁ q).mpr hqf1, zero_add] at h1
    linear_combination (A : ZMod q) * h1

private lemma xor_odd_decide_eq {a b c : ℕ} (h : Even (a + b + c)) :
    xor (decide (Odd a)) (decide (Odd b)) = decide (Odd c) := by
  have h' : (a + b + c) % 2 = 0 := Nat.even_iff.mp h
  simp only [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp [ha, hb, hc] <;> omega

private lemma primes_ne_zero_mod {q : ℕ} (hq : q.Prime) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q) :
    ∀ i : Fin k, i ≠ i₀ → ((ps i : ℤ) : ZMod q) ≠ 0 := fun i hi h0 ↦ by
  have : Fact q.Prime := ⟨hq⟩
  push_cast at h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact hi (hinj (hps₀.trans (((Nat.dvd_prime (hpr i)).mp h0).resolve_left hq.ne_one)).symm)

theorem lbit_odd_B {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqB : q ∣ B)
    (hoddB : Odd (B.factorization q)) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    b2z (b₁ i₀) * lbit q (A : ℤ) +
      ∑ i ∈ Finset.univ.erase i₀, b2z (b₂ i) * lbit q (ps i : ℤ) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne := primes_ne_zero_mod hq ps hpr hinj i₀ hps₀
  have hqA_z : ((A : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hb3_0 : xor (b₁ i₀) (b₂ i₀) = decide (Odd (f₃.factorization q)) := by
    rw [hb1 i₀, hb2 i₀, hps₀]
    exact xor_odd_decide_eq (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q)
  have hodd_step := zmod_sq_of_odd_B hq hcop hqA hqB hoddB hf1 ht hf2 hf3 hprod hf1' hf2' hf3'
    (fun hev ↦ not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₁ (by simp [hb1 i₀, hps₀, hev]))
    (fun hev ↦ not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _ (by simp [hb3_0, hev]))
    (fun hev ↦ ⟨prod_powIf_mul_xor ps b₁ b₂, not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _
      (by simp [hb1 i₀, hps₀, hev])⟩)
  have hb2_0 : b₂ i₀ = false := by
    simp only [hb2 i₀, hps₀, decide_eq_false_iff_not, Nat.not_odd_iff_even]
    by_cases hqf1 : q ∣ f₁
    · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
      have hqf2 : ¬ q ∣ f₂ := fun h ↦
        (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hf2 ▸ h))).elim hqA
          (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
      rw [Nat.factorization_eq_zero_of_not_dvd hqf2]; exact Even.zero
    · have hqf3 : ¬ q ∣ f₃ := fun h ↦
        hqf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqB _)).mp (hf3 ▸ h))
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqf1,
        Nat.factorization_eq_zero_of_not_dvd hqf3, zero_add, add_zero] at hs
      exact hs
  set ua := ∏ i : Fin k, powIf (ps i) (b₂ i)
  have hua_z : ((ua : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₂ hb2_0
  have hua_z' : ((ua : ℤ) : ZMod q) ≠ 0 := by simpa using hua_z
  have hlbit_ua : lbit q (ua : ℤ) = ∑ i ∈ Finset.univ.erase i₀, b2z (b₂ i) * lbit q (ps i : ℤ) :=
    lbit_prod_powIf_erase hq hq21 ps b₂ i₀ hb2_0 hne
  rw [← hlbit_ua]
  by_cases hodd1 : Odd (f₁.factorization q)
  · have hb1_0 : b₁ i₀ = true := by simp [hb1 i₀, hps₀, hodd1]
    have hsq := hodd_step.2 hodd1
    have hl0 := lbit_eq_zero_of_isSquare hq hq21 (a := (A : ℤ) * (ua : ℤ))
      (by push_cast; exact mul_ne_zero (by simpa using hqA_z) (by simpa using hua_z'))
      (by push_cast at hsq ⊢; exact hsq)
    rw [lbit_mul hq hq21 hqA_z hua_z'] at hl0
    rw [hb1_0, b2z_true, one_mul]; exact hl0
  · have hev1 : Even (f₁.factorization q) := Nat.not_odd_iff_even.mp hodd1
    have hb1_0 : b₁ i₀ = false := by simp [hb1 i₀, hps₀, hodd1]
    have hsq := hodd_step.1 hev1
    have hl0 := lbit_eq_zero_of_isSquare hq hq21 hua_z' (by exact_mod_cast hsq)
    rw [hb1_0, b2z_false, zero_mul, zero_add]; exact hl0

theorem lbit_odd_A {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqB : ¬ q ∣ B) (hqA : q ∣ A)
    (hoddA : Odd (A.factorization q)) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    b2z (b₁ i₀) * lbit q (B : ℤ) +
      ∑ i ∈ Finset.univ.erase i₀, b2z (xor (b₁ i) (b₂ i)) * lbit q (ps i : ℤ) = 0 := by
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hprod' : f₁ * f₃ * f₂ = y ^ 2 := by rw [← hprod]; ring
  have hb3 : ∀ i, xor (b₁ i) (b₂ i) = decide (Odd (f₃.factorization (ps i))) := fun i ↦ by
    rw [hb1 i, hb2 i]
    exact xor_odd_decide_eq (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod (ps i))
  have hf2'' : f₂ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (xor (b₁ i) (b₂ i)))) * z₂ ^ 2 := by
    simpa [Bool.xor_left_inj] using hf2'
  exact lbit_odd_B hq hq21 ps hpr hinj i₀ hps₀ hcop hqB hqA hoddA hf1 ht hf3 hf2 hprod'
    hb1 hb3 hf1' hf3' hf2''

private lemma zmod_sq_of_even_div_pow_B_diff {q t f₁ f₂ f₃ u₁ u₂ u₃ z₁ z₂ z₃ A B k y : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqC : q ∣ B - A)
    (hoddC : Odd ((B - A).factorization q)) (hAB : A < B) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hf2' : f₂ = u₂ * z₂ ^ 2) (hf3' : f₃ = u₃ * z₃ ^ 2)
    (hev2 : Even (f₂.factorization q))
    (hq_nd2 : ¬ q ∣ u₂) (hq_nd3 : ¬ q ∣ u₃) (hk_eq : u₂ * u₃ = u₁ * k ^ 2) (hpk : ¬ q ∣ k) :
    IsSquare (u₁ : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hf2_pos : 0 < f₂ := by omega
  by_cases hqf2 : q ∣ f₂
  · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
    have hqf1 : ¬ q ∣ f₁ := fun h ↦
      (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
        (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
    have hf3_ne : f₃ ≠ 0 := by omega
    have hev3 : Even (f₃.factorization q) := by
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_pos.ne' hf3_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqf1, zero_add] at hs
      exact (Nat.even_add.mp hs).mp hev2
    have hC0 : B - A ≠ 0 := Nat.sub_ne_zero_of_lt hAB
    have hvC_odd : Odd (((B - A) * t ^ 2).factorization q) := by
      rw [Nat.factorization_mul hC0 (pow_ne_zero 2 ht.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
      rw [Nat.odd_iff] at hoddC; omega
    set e := f₂.factorization q
    set vC := ((B - A) * t ^ 2).factorization q
    have he_lt : e < vC := by
      by_contra hle
      have hne : e ≠ vC := fun heq ↦ Nat.not_odd_iff_even.mpr hev2 (heq ▸ hvC_odd)
      have hv_lt : vC < e := by omega
      have hqf : q ^ (vC + 1) ∣ f₂ :=
        (hq.pow_dvd_iff_le_factorization hf2_pos.ne').mpr (by omega)
      have hqCt : q ^ vC ∣ (B - A) * t ^ 2 := Nat.ordProj_dvd _ _
      have hqCt_not : ¬ q ^ (vC + 1) ∣ (B - A) * t ^ 2 := fun hd ↦ by
        have := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hC0 (pow_ne_zero 2 ht.ne'))).mp hd
        omega
      have hqf3 : q ^ vC ∣ f₃ := hf32 ▸ dvd_add ((pow_dvd_pow q (by omega)).trans hqf) hqCt
      have hqf3_not : ¬ q ^ (vC + 1) ∣ f₃ := fun hd ↦
        hqCt_not ((Nat.dvd_add_right hqf).mp (hf32 ▸ hd))
      have hf3_fac : f₃.factorization q = vC := by
        have hle1 := (hq.pow_dvd_iff_le_factorization hf3_ne).mp hqf3
        have hlt1 : f₃.factorization q < vC + 1 := by
          by_contra hc
          exact hqf3_not ((hq.pow_dvd_iff_le_factorization hf3_ne).mpr (by omega))
        omega
      exact Nat.not_odd_iff_even.mpr hev3 (hf3_fac ▸ hvC_odd)
    obtain ⟨m, hm_raw⟩ := hev2
    have hm : e = 2 * m := by change e = m + m at hm_raw; omega
    set Q := q ^ m
    have hQ0 : Q ≠ 0 := pow_ne_zero m hq.ne_zero
    have hQ2_eq : Q ^ 2 = q ^ e := by dsimp only [Q]; rw [← pow_mul, mul_comm, ← hm]
    have hQ2_f2 : Q ^ 2 ∣ f₂ := hQ2_eq ▸ Nat.ordProj_dvd _ _
    have hqf2_not : ¬ q ^ (e + 1) ∣ f₂ := fun hd ↦ by
      have := (hq.pow_dvd_iff_le_factorization hf2_pos.ne').mp hd; omega
    have hQ2_Ct : Q ^ 2 * q ∣ (B - A) * t ^ 2 := by
      rw [hQ2_eq, ← pow_succ]
      exact (hq.pow_dvd_iff_le_factorization (mul_ne_zero hC0 (pow_ne_zero 2 ht.ne'))).mpr
        (by omega)
    obtain ⟨f₂', hf2'_eq⟩ := hQ2_f2
    have hqf2' : ¬ q ∣ f₂' := fun hd ↦ hqf2_not <| by
      rw [hf2'_eq, pow_succ, ← hQ2_eq]
      exact mul_dvd_mul_left (Q ^ 2) hd
    have hQ_z2 : Q ∣ z₂ := by
      have hz20 : z₂ ≠ 0 := fun h0 ↦ hf2_pos.ne' (by rw [hf2', h0, zero_pow two_ne_zero, mul_zero])
      have hu20 : u₂ ≠ 0 := fun h0 ↦ hf2_pos.ne' (by rw [hf2', h0, zero_mul])
      have hle_z : 2 * m ≤ 2 * z₂.factorization q := by
        have hfa_mul := congrArg (fun x : ℕ ↦ x.factorization q) hf2'
        rw [Nat.factorization_mul hu20 (pow_ne_zero 2 hz20), Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hq_nd2, zero_add] at hfa_mul
        have hf2_eq_e : f₂.factorization q = e := rfl
        rw [hfa_mul] at hf2_eq_e; omega
      exact (hq.pow_dvd_iff_le_factorization hz20).mpr (by omega)
    obtain ⟨z₂', hz2'⟩ := hQ_z2
    have hf2'_sq : f₂' = u₂ * z₂' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hQ0) <| by
      calc Q ^ 2 * f₂' = f₂ := hf2'_eq.symm
        _ = u₂ * (Q * z₂') ^ 2 := by rw [hf2', hz2']
        _ = Q ^ 2 * (u₂ * z₂' ^ 2) := by ring
    obtain ⟨w, hw⟩ := hQ2_Ct
    have hQ2_f3 : Q ^ 2 ∣ f₃ := hf32 ▸ dvd_add ⟨f₂', hf2'_eq⟩ ⟨q * w, by rw [hw]; ring⟩
    have hQ_z3 : Q ∣ z₃ := by
      have hf3_le : e ≤ f₃.factorization q :=
        (hq.pow_dvd_iff_le_factorization hf3_ne).mp (hQ2_eq ▸ hQ2_f3)
      have hz30 : z₃ ≠ 0 := fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_pow two_ne_zero, mul_zero])
      have hu30 : u₃ ≠ 0 := fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_mul])
      have hf3_mul := congrArg (fun x : ℕ ↦ x.factorization q) hf3'
      rw [Nat.factorization_mul hu30 (pow_ne_zero 2 hz30), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hq_nd3, zero_add] at hf3_mul
      exact (hq.pow_dvd_iff_le_factorization hz30).mpr (by omega)
    obtain ⟨z₃', hz3'⟩ := hQ_z3
    have hf3'_eq : u₃ * z₃' ^ 2 = f₂' + q * w := mul_left_cancel₀ (pow_ne_zero 2 hQ0) <| by
      calc Q ^ 2 * (u₃ * z₃' ^ 2) = u₃ * (Q * z₃') ^ 2 := by ring
        _ = f₃ := by rw [← hz3', ← hf3']
        _ = f₂ + (B - A) * t ^ 2 := hf32
        _ = Q ^ 2 * (f₂' + q * w) := by rw [hf2'_eq, hw]; ring
    have hqz3' : ¬ q ∣ z₃' := fun hd ↦ hqf2' <| by
      have h1 : q ∣ u₃ * z₃' ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _
      rw [hf3'_eq] at h1; exact (Nat.dvd_add_left (dvd_mul_right q w)).mp h1
    refine isSquare_zmod_of_mul_sq (a := (u₂ * z₂' : ZMod q))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hq.dvd_mul.mp (not_or.mpr ⟨hqz3', hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hf3'_eq
    push_cast at h1
    rw [ZMod.natCast_self, zero_mul, add_zero, hf2'_sq] at h1
    have h2 := congrArg ((u₂ : ZMod q) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod q) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(z₃' : ZMod q) ^ 2 * hk + h2
  · have hqz3 : ¬ q ∣ z₃ := fun hz3 ↦ hqf2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqC _)).mp
      (hf32 ▸ hf3' ▸ dvd_mul_of_dvd_right (dvd_pow hz3 two_ne_zero) _))
    refine isSquare_zmod_of_mul_sq (a := (u₂ * z₂ : ZMod q))
      (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hq.dvd_mul.mp (not_or.mpr ⟨hqz3, hpk⟩)) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hf32
    push_cast at h1
    rw [(ZMod.natCast_eq_zero_iff (B - A) q).mpr hqC, zero_mul, add_zero, hf2', hf3'] at h1
    have h2 := congrArg ((u₂ : ZMod q) * ·) h1
    have hk := congrArg (Nat.cast : ℕ → ZMod q) hk_eq; push_cast at h2 hk ⊢
    linear_combination -(z₃ : ZMod q) ^ 2 * hk + h2

theorem zmod_sq_of_odd_B_diff {q t f₁ f₂ f₃ u₁ u₂ u₃ z₁ z₂ z₃ A B k y : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqC : q ∣ B - A)
    (hoddC : Odd ((B - A).factorization q)) (hAB : A < B) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hf2' : f₂ = u₂ * z₂ ^ 2) (hf3' : f₃ = u₃ * z₃ ^ 2)
    (hq_nd2 : Even (f₂.factorization q) → ¬ q ∣ u₂)
    (hq_nd3 : Even (f₃.factorization q) → ¬ q ∣ u₃)
    (hmul : Even (f₂.factorization q) → u₂ * u₃ = u₁ * k ^ 2 ∧ ¬ q ∣ k) :
    (Even (f₂.factorization q) → IsSquare (u₁ : ZMod q)) ∧
      (Odd (f₂.factorization q) → IsSquare (((-(A : ℤ) * (u₁ : ℤ)) : ℤ) : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  refine ⟨fun hev2 ↦ ?_, fun hodd2 ↦ ?_⟩
  · have hev3 : Even (f₃.factorization q) := by
      by_cases hqf2 : q ∣ f₂
      · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
        have hqf1 : ¬ q ∣ f₁ := fun h ↦
          (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
            (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
        have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
        rw [Nat.factorization_eq_zero_of_not_dvd hqf1, zero_add] at hs
        exact (Nat.even_add.mp hs).mp hev2
      · have hqf3 : ¬ q ∣ f₃ := fun h ↦
          hqf2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqC _)).mp (hf32 ▸ h))
        rw [Nat.factorization_eq_zero_of_not_dvd hqf3]; exact Even.zero
    obtain ⟨hk_eq, hpk⟩ := hmul hev2
    exact zmod_sq_of_even_div_pow_B_diff hq hcop hqA hqC hoddC hAB hf1 ht hf2 hf3 hprod
      hf1' hf2' hf3' hev2 (hq_nd2 hev2) (hq_nd3 hev3) hk_eq hpk
  · have hqf2 : q ∣ f₂ := by_contra fun h ↦
      Nat.not_odd_zero (Nat.factorization_eq_zero_of_not_dvd h ▸ hodd2)
    have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
    have hqf1 : ¬ q ∣ f₁ := fun h ↦
      (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
        (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
    have hqz1 : ¬ q ∣ z₁ := fun hz1 ↦ hqf1 (hf1' ▸ dvd_mul_of_dvd_right (dvd_pow hz1 two_ne_zero) _)
    refine isSquare_zmod_of_mul_sq (a := ((A * t : ℕ) : ZMod q))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) (hf1'.symm ▸ hf2)
    push_cast at h1 ⊢
    rw [(ZMod.natCast_eq_zero_iff f₂ q).mpr hqf2] at h1
    linear_combination (A : ZMod q) * h1

theorem lbit_odd_B_diff {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqC : q ∣ B - A)
    (hoddC : Odd ((B - A).factorization q)) (hAB : A < B) (hf1 : 0 < f₁) (ht : 0 < t)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    b2z (b₂ i₀) * lbit q (-((A : ℕ) : ℤ)) +
      ∑ i ∈ Finset.univ.erase i₀, b2z (b₁ i) * lbit q (ps i : ℤ) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne := primes_ne_zero_mod hq ps hpr hinj i₀ hps₀
  have hnegA_z : ((-((A : ℕ) : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hb3_0 : xor (b₁ i₀) (b₂ i₀) = decide (Odd (f₃.factorization q)) := by
    rw [hb1 i₀, hb2 i₀, hps₀]
    exact xor_odd_decide_eq (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q)
  have hodd_step := zmod_sq_of_odd_B_diff hq hcop hqA hqC hoddC hAB hf1 ht hf2 hf3 hprod
    hf1' hf2' hf3'
    (fun hev ↦ not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₂ (by simp [hb2 i₀, hps₀, hev]))
    (fun hev ↦ not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _ (by simp [hb3_0, hev]))
    (fun hev ↦ ⟨prod_powIf_mul_xor' ps b₁ b₂, not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _
      (by simp [hb2 i₀, hps₀, hev])⟩)
  have hb1_0 : b₁ i₀ = false := by
    simp only [hb1 i₀, hps₀, decide_eq_false_iff_not, Nat.not_odd_iff_even]
    by_cases hqf2 : q ∣ f₂
    · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
      have hqf1 : ¬ q ∣ f₁ := fun h ↦
        (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
          (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
      rw [Nat.factorization_eq_zero_of_not_dvd hqf1]; exact Even.zero
    · have hqf3 : ¬ q ∣ f₃ := fun h ↦
        hqf2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqC _)).mp (hf32 ▸ h))
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqf2,
        Nat.factorization_eq_zero_of_not_dvd hqf3, add_zero, add_zero] at hs
      exact hs
  set u₁ := ∏ i : Fin k, powIf (ps i) (b₁ i)
  have hu1_z : ((u₁ : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₁ hb1_0
  have hu1_z' : ((u₁ : ℤ) : ZMod q) ≠ 0 := by simpa using hu1_z
  have hlbit_u1 : lbit q (u₁ : ℤ) = ∑ i ∈ Finset.univ.erase i₀, b2z (b₁ i) * lbit q (ps i : ℤ) :=
    lbit_prod_powIf_erase hq hq21 ps b₁ i₀ hb1_0 hne
  rw [← hlbit_u1]
  by_cases hodd2 : Odd (f₂.factorization q)
  · have hb2_0 : b₂ i₀ = true := by simp [hb2 i₀, hps₀, hodd2]
    have hsq := hodd_step.2 hodd2
    have hl0 := lbit_eq_zero_of_isSquare hq hq21 (a := -((A : ℕ) : ℤ) * (u₁ : ℤ))
      (by push_cast; exact mul_ne_zero (by simpa using hnegA_z) (by simpa using hu1_z')) hsq
    rw [lbit_mul hq hq21 hnegA_z hu1_z'] at hl0
    rw [hb2_0, b2z_true, one_mul]; exact hl0
  · have hev2 : Even (f₂.factorization q) := Nat.not_odd_iff_even.mp hodd2
    have hb2_0 : b₂ i₀ = false := by simp [hb2 i₀, hps₀, hodd2]
    have hsq := hodd_step.1 hev2
    have hl0 := lbit_eq_zero_of_isSquare hq hq21 hu1_z' (by exact_mod_cast hsq)
    rw [hb2_0, b2z_false, zero_mul, zero_add]; exact hl0

theorem lbit_sqA_of_dvd_B {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqB : q ∣ B)
    (hlA : lbit q (A : ℤ) = 0) (hf1 : 0 < f₁)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    ∑ i ∈ Finset.univ.erase i₀, b2z (b₂ i) * lbit q (ps i : ℤ) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne := primes_ne_zero_mod hq ps hpr hinj i₀ hps₀
  have hqA_z : ((A : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
  obtain ⟨rA, hrA⟩ := (lbit_eq_zero_iff hq hq21 hqA_z).mp hlA
  have hrA_sq : (A : ZMod q) = rA ^ 2 := by rw [sq]; exact_mod_cast hrA
  have hrA0 : rA ≠ 0 := fun h0 ↦ hqA_z (by push_cast; rw [hrA_sq, h0, zero_pow two_ne_zero])
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hb2_0 : b₂ i₀ = false := by
    simp only [hb2 i₀, hps₀, decide_eq_false_iff_not, Nat.not_odd_iff_even]
    by_cases hqf1 : q ∣ f₁
    · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqf1 h)
      have hqf2 : ¬ q ∣ f₂ := fun h ↦
        (hq.dvd_mul.mp ((Nat.dvd_add_right hqf1).mp (hf2 ▸ h))).elim hqA
          (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
      rw [Nat.factorization_eq_zero_of_not_dvd hqf2]; exact Even.zero
    · have hqf3 : ¬ q ∣ f₃ := fun h ↦
        hqf1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqB _)).mp (hf3 ▸ h))
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqf1,
        Nat.factorization_eq_zero_of_not_dvd hqf3, zero_add, add_zero] at hs
      exact hs
  have hsq := zmod_sq_of_mod_cong hq hcop hrA_sq hrA0 hqB hf2 hf3 hf1' hf2' hf3' fun hnf ↦
    ⟨prod_powIf_mul_xor ps b₁ b₂, not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _
      (by simp [hb1 i₀, hps₀, Nat.factorization_eq_zero_of_not_dvd hnf])⟩
  set ua := ∏ i : Fin k, powIf (ps i) (b₂ i)
  have hua_z' : ((ua : ℤ) : ZMod q) ≠ 0 := by
    simpa [Ne, ZMod.natCast_eq_zero_iff] using not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₂ hb2_0
  rw [← lbit_prod_powIf_erase hq hq21 ps b₂ i₀ hb2_0 hne]
  exact lbit_eq_zero_of_isSquare hq hq21 hua_z' (by exact_mod_cast hsq)

theorem lbit_sqB_of_dvd_A {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqB : ¬ q ∣ B) (hqA : q ∣ A)
    (hlB : lbit q (B : ℤ) = 0) (hf1 : 0 < f₁)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    ∑ i ∈ Finset.univ.erase i₀, b2z (xor (b₁ i) (b₂ i)) * lbit q (ps i : ℤ) = 0 := by
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hprod' : f₁ * f₃ * f₂ = y ^ 2 := by rw [← hprod]; ring
  have hb3 : ∀ i, xor (b₁ i) (b₂ i) = decide (Odd (f₃.factorization (ps i))) := fun i ↦ by
    rw [hb1 i, hb2 i]
    exact xor_odd_decide_eq (sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod (ps i))
  have hf2'' : f₂ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (xor (b₁ i) (b₂ i)))) * z₂ ^ 2 := by
    simpa [Bool.xor_left_inj] using hf2'
  exact lbit_sqA_of_dvd_B hq hq21 ps hpr hinj i₀ hps₀ hcop hqB hqA hlB hf1 hf3 hf2 hprod'
    hb1 hb3 hf1' hf3' hf2''

theorem lbit_sqNegA_of_dvd_diff {q : ℕ} (hq : q.Prime) (hq21 : q < 2 ^ 21) {k : ℕ} (ps : Fin k → ℕ)
    (hpr : ∀ i : Fin k, (ps i).Prime) (hinj : Function.Injective ps)
    (i₀ : Fin k) (hps₀ : ps i₀ = q)
    {t f₁ f₂ f₃ A B y z₁ z₂ z₃ : ℕ} (hcop : Nat.Coprime f₁ t) (hqA : ¬ q ∣ A) (hqC : q ∣ B - A)
    (hlNegA : lbit q (-((A : ℕ) : ℤ)) = 0) (hAB : A < B) (hf1 : 0 < f₁)
    (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2) (hprod : f₁ * f₂ * f₃ = y ^ 2)
    {b₁ b₂ : Fin k → Bool}
    (hb1 : ∀ i, b₁ i = decide (Odd (f₁.factorization (ps i))))
    (hb2 : ∀ i, b₂ i = decide (Odd (f₂.factorization (ps i))))
    (hf1' : f₁ = (∏ i : Fin k, powIf (ps i) (b₁ i)) * z₁ ^ 2)
    (hf2' : f₂ = (∏ i : Fin k, powIf (ps i) (b₂ i)) * z₂ ^ 2)
    (hf3' : f₃ = (∏ i : Fin k, powIf (ps i) (xor (b₁ i) (b₂ i))) * z₃ ^ 2) :
    ∑ i ∈ Finset.univ.erase i₀, b2z (b₁ i) * lbit q (ps i : ℤ) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne := primes_ne_zero_mod hq ps hpr hinj i₀ hps₀
  have hnegA_z : ((-((A : ℕ) : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hqA
  obtain ⟨rNegA, hrNegA⟩ := (lbit_eq_zero_iff hq hq21 hnegA_z).mp hlNegA
  have hrA_sq : (-((A : ℤ) : ZMod q)) = rNegA ^ 2 := by rw [sq]; exact_mod_cast hrNegA
  have hrA0 : rNegA ≠ 0 := fun h0 ↦ hnegA_z <| by
    rw [Int.cast_neg, Int.cast_natCast]
    have hs : (-((A : ℤ) : ZMod q)) = 0 := by rw [hrA_sq, h0, zero_pow two_ne_zero]
    exact_mod_cast hs
  have hf2_ne : f₂ ≠ 0 := by omega
  have hf3_ne : f₃ ≠ 0 := by omega
  have hf32 : f₃ = f₂ + (B - A) * t ^ 2 := by rw [hf2, hf3]; zify [hAB.le]; ring
  have hcop2 : Nat.Coprime f₂ t := Nat.coprime_of_dvd fun p hp hp2 hpt ↦
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) _)).mp (hf2 ▸ hp2)) hpt)
  have hb1_0 : b₁ i₀ = false := by
    simp only [hb1 i₀, hps₀, decide_eq_false_iff_not, Nat.not_odd_iff_even]
    by_cases hqf2 : q ∣ f₂
    · have hqt : ¬ q ∣ t := fun h ↦ hq.not_dvd_one (hcop2 ▸ Nat.dvd_gcd hqf2 h)
      have hqf1 : ¬ q ∣ f₁ := fun h ↦
        (hq.dvd_mul.mp ((Nat.dvd_add_right h).mp (hf2 ▸ hqf2))).elim hqA
          (fun ht2 ↦ hqt (hq.dvd_of_dvd_pow ht2))
      rw [Nat.factorization_eq_zero_of_not_dvd hqf1]; exact Even.zero
    · have hqf3 : ¬ q ∣ f₃ := fun h ↦
        hqf2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hqC _)).mp (hf32 ▸ h))
      have hs := sum_even_fac_of_mul3_sq hf1.ne' hf2_ne hf3_ne hprod q
      rw [Nat.factorization_eq_zero_of_not_dvd hqf2,
        Nat.factorization_eq_zero_of_not_dvd hqf3, add_zero, add_zero] at hs
      exact hs
  have hsq := zmod_sq_of_mod_cong_diff hq hcop hrA_sq hrA0 hqC hAB hf2 hf3 hf1' hf2' hf3'
    fun hnf ↦ ⟨prod_powIf_mul_xor' ps b₁ b₂, not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ _
      (by simp [hb2 i₀, hps₀, Nat.factorization_eq_zero_of_not_dvd hnf])⟩
  set u₁ := ∏ i : Fin k, powIf (ps i) (b₁ i)
  have hu1_z' : ((u₁ : ℤ) : ZMod q) ≠ 0 := by
    simpa [Ne, ZMod.natCast_eq_zero_iff] using not_dvd_prod_powIf hq ps hpr hinj i₀ hps₀ b₁ hb1_0
  rw [← lbit_prod_powIf_erase hq hq21 ps b₁ i₀ hb1_0 hne]
  exact lbit_eq_zero_of_isSquare hq hq21 hu1_z' (by exact_mod_cast hsq)

private lemma zmod8_sq_of_not_two_dvd {n : ℕ} (hn : ¬ 2 ∣ n) : (n : ZMod 8) ^ 2 = 1 := by
  have hm : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    have h2 : n % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hn (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [← ZMod.natCast_mod n 8]
  rcases hm with h | h | h | h <;> rw [h] <;> decide

theorem even_zmod8_one_of_32_dvd_B {t f₁ f₂ f₃ u₁ u₂ u₃ z₁ z₂ z₃ A B k : ℕ}
    (hcop : Nat.Coprime f₁ t) (hA1 : (A : ZMod 8) = 1) (hB32 : 32 ∣ B)
    (hf1 : 0 < f₁) (hf2 : f₂ = f₁ + A * t ^ 2) (hf3 : f₃ = f₁ + B * t ^ 2)
    (hf1' : f₁ = u₁ * z₁ ^ 2) (hf2' : f₂ = u₂ * z₂ ^ 2) (hf3' : f₃ = u₃ * z₃ ^ 2)
    (hev1 : Even (f₁.factorization 2))
    (h2_nd1 : ¬ 2 ∣ u₁) (h2_nd3 : ¬ 2 ∣ u₃)
    (hmul : u₁ * u₃ = u₂ * k ^ 2) (h2k : ¬ 2 ∣ k) :
    (u₂ : ZMod 8) = 1 := by
  have h2p : Nat.Prime 2 := by decide
  have hval1 : (1 : ZMod 8).val = 1 := by decide
  have hA_odd : ¬ 2 ∣ A := fun ⟨q, hq⟩ ↦ by
    have hv := congrArg ZMod.val hA1
    rw [hval1, ZMod.val_natCast, hq] at hv; omega
  have hB8 : (B : ZMod 8) = 0 :=
    (ZMod.natCast_eq_zero_iff B 8).mpr (dvd_trans (by decide : 8 ∣ 32) hB32)
  have h2B : 2 ∣ B := dvd_trans (by decide : 2 ∣ 32) hB32
  have hk8 : (k : ZMod 8) ^ 2 = 1 := zmod8_sq_of_not_two_dvd h2k
  have hu1_sq8 : (u₁ : ZMod 8) ^ 2 = 1 := zmod8_sq_of_not_two_dvd h2_nd1
  set e₁ := f₁.factorization 2
  rcases (by obtain ⟨m, hm⟩ := hev1; change e₁ = m + m at hm; omega : e₁ = 0 ∨ e₁ = 2 ∨ 4 ≤ e₁)
    with he0 | he2 | he4
  · have h2f1 : ¬ 2 ∣ f₁ := fun hd ↦ by
      have := h2p.factorization_pos_of_dvd hf1.ne' hd; omega
    have h2z1 : ¬ 2 ∣ z₁ := fun hd ↦ h2f1 (hf1' ▸ dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _)
    have h2f3 : ¬ 2 ∣ f₃ := fun hd ↦
      h2f1 ((Nat.dvd_add_left (dvd_mul_of_dvd_left h2B _)).mp (hf3 ▸ hd))
    have h2z3 : ¬ 2 ∣ z₃ := fun hd ↦ h2f3 (hf3' ▸ dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _)
    have hf3_mod : (f₃ : ZMod 8) = (f₁ : ZMod 8) := by
      have := congrArg (Nat.cast : ℕ → ZMod 8) hf3
      push_cast at this; rwa [hB8, zero_mul, add_zero] at this
    have hu13 : (u₁ : ZMod 8) = (u₃ : ZMod 8) := by
      have c1 := congrArg (Nat.cast : ℕ → ZMod 8) hf1'
      have c3 := congrArg (Nat.cast : ℕ → ZMod 8) hf3'
      push_cast at c1 c3
      rw [zmod8_sq_of_not_two_dvd h2z1, mul_one] at c1
      rw [zmod8_sq_of_not_two_dvd h2z3, mul_one] at c3
      exact c1.symm.trans (hf3_mod.symm.trans c3)
    have hm := congrArg (Nat.cast : ℕ → ZMod 8) hmul
    push_cast at hm
    rw [← hu13, ← sq, hu1_sq8, hk8, mul_one] at hm
    exact hm.symm
  · have hf1_4 : 4 ∣ f₁ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, h2p.pow_dvd_iff_le_factorization hf1.ne']
      change 2 ≤ e₁; omega
    have hf1_n8 : ¬ 8 ∣ f₁ := fun hd ↦ by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, h2p.pow_dvd_iff_le_factorization hf1.ne'] at hd
      change 3 ≤ e₁ at hd; omega
    have h2f1 : 2 ∣ f₁ := dvd_trans (by decide : 2 ∣ 4) hf1_4
    have h2t : ¬ 2 ∣ t := fun hd ↦ h2p.not_dvd_one (hcop ▸ Nat.dvd_gcd h2f1 hd)
    obtain ⟨f₁', hf1'_eq⟩ := hf1_4
    have h2f1' : ¬ 2 ∣ f₁' := fun hd ↦ hf1_n8 (hf1'_eq ▸ mul_dvd_mul_left 4 hd)
    obtain ⟨B', hB'_eq⟩ := hB32
    have hf3_eq : f₃ = 4 * (f₁' + 8 * B' * t ^ 2) := by rw [hf3, hf1'_eq, hB'_eq]; ring
    have hz1_fac : z₁.factorization 2 = 1 := by
      have hz10 : z₁ ≠ 0 := fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_pow two_ne_zero, mul_zero])
      have hu10 : u₁ ≠ 0 := fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_mul])
      have hfm := congrArg (fun x : ℕ ↦ x.factorization 2) hf1'
      rw [Nat.factorization_mul hu10 (pow_ne_zero 2 hz10), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd h2_nd1, zero_add] at hfm
      change e₁ = 2 * z₁.factorization 2 at hfm; omega
    have h2z1 : 2 ∣ z₁ := (h2p.dvd_iff_one_le_factorization
      (fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_pow two_ne_zero, mul_zero]))).mpr (by omega)
    obtain ⟨z₁', hz1'_eq⟩ := h2z1
    have h2z1' : ¬ 2 ∣ z₁' := fun hd ↦ by
      have hz1_4 : 4 ∣ z₁ := hz1'_eq ▸ mul_dvd_mul_left 2 hd
      rw [show (4 : ℕ) = 2 ^ 2 by decide, h2p.pow_dvd_iff_le_factorization
        (fun h0 ↦ hf1.ne' (by rw [hf1', h0, zero_pow two_ne_zero, mul_zero]))] at hz1_4
      omega
    have hf1'_sq : f₁' = u₁ * z₁' ^ 2 := mul_left_cancel₀ (by decide : 4 ≠ 0) <| by
      calc 4 * f₁' = f₁ := hf1'_eq.symm
        _ = u₁ * (2 * z₁') ^ 2 := by rw [hf1', hz1'_eq]
        _ = 4 * (u₁ * z₁' ^ 2) := by ring
    set f₃' := f₁' + 8 * B' * t ^ 2
    have h2f3' : ¬ 2 ∣ f₃' := fun hd ↦ h2f1'
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _) _)).mp
        hd)
    have hf3_ne : f₃ ≠ 0 := by omega
    have hf3_fac : f₃.factorization 2 = 2 := by
      have hfm := congrArg (fun x : ℕ ↦ x.factorization 2) hf3_eq
      have hf3'_ne : f₃' ≠ 0 := fun h0 ↦ hf3_ne (by rw [hf3_eq, h0, mul_zero])
      rw [Nat.factorization_mul (by decide) hf3'_ne, Finsupp.add_apply,
        show (4 : ℕ).factorization 2 = 2 by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_pow, Finsupp.smul_apply,
            smul_eq_mul, h2p.factorization, Finsupp.single_eq_same, mul_one],
        Nat.factorization_eq_zero_of_not_dvd h2f3', add_zero] at hfm
      exact hfm
    have hz3_fac : z₃.factorization 2 = 1 := by
      have hz30 : z₃ ≠ 0 := fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_pow two_ne_zero, mul_zero])
      have hu30 : u₃ ≠ 0 := fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_mul])
      have hfm := congrArg (fun x : ℕ ↦ x.factorization 2) hf3'
      rw [Nat.factorization_mul hu30 (pow_ne_zero 2 hz30), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd h2_nd3, zero_add] at hfm
      omega
    have h2z3 : 2 ∣ z₃ := (h2p.dvd_iff_one_le_factorization
      (fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_pow two_ne_zero, mul_zero]))).mpr (by omega)
    obtain ⟨z₃', hz3'_eq⟩ := h2z3
    have h2z3' : ¬ 2 ∣ z₃' := fun hd ↦ by
      have hz3_4 : 4 ∣ z₃ := hz3'_eq ▸ mul_dvd_mul_left 2 hd
      rw [show (4 : ℕ) = 2 ^ 2 by decide, h2p.pow_dvd_iff_le_factorization
        (fun h0 ↦ hf3_ne (by rw [hf3', h0, zero_pow two_ne_zero, mul_zero]))] at hz3_4
      omega
    have hf3'_sq : f₃' = u₃ * z₃' ^ 2 := mul_left_cancel₀ (by decide : 4 ≠ 0) <| by
      calc 4 * f₃' = f₃ := hf3_eq.symm
        _ = u₃ * (2 * z₃') ^ 2 := by rw [hf3', hz3'_eq]
        _ = 4 * (u₃ * z₃' ^ 2) := by ring
    have hf3'_mod : (f₃' : ZMod 8) = (f₁' : ZMod 8) := by
      have hdef : f₃' = f₁' + 8 * B' * t ^ 2 := rfl
      have := congrArg (Nat.cast : ℕ → ZMod 8) hdef
      push_cast at this
      rw [show (8 : ZMod 8) = 0 from by decide, zero_mul, zero_mul, add_zero] at this
      exact this
    have hu13 : (u₁ : ZMod 8) = (u₃ : ZMod 8) := by
      have c1 := congrArg (Nat.cast : ℕ → ZMod 8) hf1'_sq
      have c3 := congrArg (Nat.cast : ℕ → ZMod 8) hf3'_sq
      push_cast at c1 c3
      rw [zmod8_sq_of_not_two_dvd h2z1', mul_one] at c1
      rw [zmod8_sq_of_not_two_dvd h2z3', mul_one] at c3
      exact c1.symm.trans (hf3'_mod.symm.trans c3)
    have hm := congrArg (Nat.cast : ℕ → ZMod 8) hmul
    push_cast at hm
    rw [← hu13, ← sq, hu1_sq8, hk8, mul_one] at hm
    exact hm.symm
  · have hf1_8 : 8 ∣ f₁ := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, h2p.pow_dvd_iff_le_factorization hf1.ne']
      change 3 ≤ e₁; omega
    have h2f1 : 2 ∣ f₁ := dvd_trans (by decide : 2 ∣ 8) hf1_8
    have h2t : ¬ 2 ∣ t := fun hd ↦ h2p.not_dvd_one (hcop ▸ Nat.dvd_gcd h2f1 hd)
    have h2f2 : ¬ 2 ∣ f₂ := fun hd ↦
      (h2p.dvd_mul.mp ((Nat.dvd_add_right h2f1).mp (hf2 ▸ hd))).elim hA_odd
        (fun ht2 ↦ h2t (h2p.dvd_of_dvd_pow ht2))
    have h2z2 : ¬ 2 ∣ z₂ := fun hd ↦ h2f2 (hf2' ▸ dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _)
    have hf1_mod : (f₁ : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff f₁ 8).mpr hf1_8
    have h1 := congrArg (Nat.cast : ℕ → ZMod 8) (hf2'.symm.trans hf2)
    push_cast at h1
    rw [zmod8_sq_of_not_two_dvd h2z2, mul_one, hf1_mod, hA1, zmod8_sq_of_not_two_dvd h2t,
      zero_add, one_mul] at h1
    exact h1

/-- Parity bit `(n % 8 = 5 ∨ n % 8 = 7)` in `ZMod 2` for odd integers modulo `8`. -/
@[expose] def zmod8bit57 (n : ℕ) : ZMod 2 :=
  if n % 8 = 5 ∨ n % 8 = 7 then 1 else 0

theorem zmod8bit57_def (n : ℕ) :
    zmod8bit57 n = if n % 8 = 5 ∨ n % 8 = 7 then 1 else 0 := by
  rw [zmod8bit57]

theorem zmod8bit57_mul {a b : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) :
    zmod8bit57 (a * b) = zmod8bit57 a + zmod8bit57 b := by
  have ha1 : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hb1 : b % 8 < 8 := Nat.mod_lt b (by decide)
  have ha2 : (a % 8) % 2 = 1 := by
    have := Nat.mod_two_ne_zero.mp fun h ↦ ha (Nat.dvd_of_mod_eq_zero h); omega
  have hb2 : (b % 8) % 2 = 1 := by
    have := Nat.mod_two_ne_zero.mp fun h ↦ hb (Nat.dvd_of_mod_eq_zero h); omega
  have hdec : ∀ x y : Fin 8, x.1 % 2 = 1 → y.1 % 2 = 1 →
      (if (x.1 * y.1) % 8 = 5 ∨ (x.1 * y.1) % 8 = 7 then (1 : ZMod 2) else 0) =
        (if x.1 = 5 ∨ x.1 = 7 then (1 : ZMod 2) else 0) +
          (if y.1 = 5 ∨ y.1 = 7 then (1 : ZMod 2) else 0) := by decide
  simpa only [zmod8bit57, Nat.mul_mod, Nat.mod_mod] using
    hdec ⟨a % 8, ha1⟩ ⟨b % 8, hb1⟩ ha2 hb2

theorem zmod8bit57_powIf {p : ℕ} (_hp : ¬ 2 ∣ p) (b : Bool) :
    zmod8bit57 (powIf p b) = b2z b * zmod8bit57 p := by
  cases b
  · simp [powIf, zmod8bit57]
  · simp [powIf]

theorem zmod8bit57_prod_powIf_erase {k : ℕ} (ps : Fin k → ℕ) (b : Fin k → Bool)
    (i₀ : Fin k) (hb0 : b i₀ = false) (hodd : ∀ i : Fin k, i ≠ i₀ → ¬ 2 ∣ ps i)
    (hu1 : ((∏ i : Fin k, powIf (ps i) (b i) : ℕ) : ZMod 8) = 1) :
    ∑ i ∈ Finset.univ.erase i₀, b2z (b i) * zmod8bit57 (ps i) = 0 := by
  have hprod_eq : ∏ i : Fin k, powIf (ps i) (b i) =
      ∏ i ∈ Finset.univ.erase i₀, powIf (ps i) (b i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ powIf (ps i) (b i)) (Finset.mem_univ i₀),
      hb0, powIf_false, one_mul]
  have hgen : ∀ s : Finset (Fin k), i₀ ∉ s →
      zmod8bit57 (∏ i ∈ s, powIf (ps i) (b i)) =
        ∑ i ∈ s, b2z (b i) * zmod8bit57 (ps i) ∧
      ¬ 2 ∣ ∏ i ∈ s, powIf (ps i) (b i) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact ⟨by simp [zmod8bit57], by decide⟩
    | @insert a s has ih =>
        have ha0 : a ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
        have hss : i₀ ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
        obtain ⟨ih_eq, ih_odd⟩ := ih hss
        have hpa_odd : ¬ 2 ∣ powIf (ps a) (b a) := by
          cases hb : b a <;> simp only [powIf, ↓reduceIte]
          · exact Nat.Prime.not_dvd_one (by decide)
          · exact hodd a ha0
        rw [Finset.prod_insert has, zmod8bit57_mul hpa_odd ih_odd, zmod8bit57_powIf (hodd a ha0),
          ih_eq, Finset.sum_insert has]
        exact ⟨rfl, fun hd ↦ ((by decide : Nat.Prime 2).dvd_mul.mp hd).elim hpa_odd ih_odd⟩
  rw [← (hgen _ (Finset.notMem_erase i₀ _)).1, ← hprod_eq]
  have hval1 : (1 : ZMod 8).val = 1 := by decide
  have hm : (∏ i : Fin k, powIf (ps i) (b i)) % 8 = 1 := by
    have hv := congrArg ZMod.val hu1
    rwa [ZMod.val_natCast, hval1] at hv
  simp [zmod8bit57, hm]

end IntegralTwoDescent

end Papers.arxiv_2105_07293

end
