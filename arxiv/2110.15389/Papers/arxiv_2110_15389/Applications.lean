module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pérez Maletzki, "Ley de Reciprocidad
   Cuadr\'atica y aplicaciones", arXiv:2110.15389 (v1), https://arxiv.org/abs/2110.15389.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2110_15389.Reciprocity

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications of Quadratic Reciprocity: Congruences, Primes, and an Elliptic Curve

Formalization of Sections 3.2, 3.3, and 3.4 of Mario Pérez Maletzki,
*Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`):
reduction of general quadratic congruences $ax^2 + bx + c \equiv 0 \pmod m$ via completing
the square modulo $4am$, Euclid's theorem on the infinitude of primes, Schur's theorem that
every non-constant integer polynomial has infinitely many prime divisors (`\label{euclides-ext}`),
the infinitude of primes $p \equiv 4 \pmod 5$ (`\label{4mod5}`), and the absence of integer
solutions on the elliptic curve $y^2 + 3 = x^3 - x$.

## Main declarations

* `Papers.«arxiv-2110.15389».quadratic_congruence_iff_four_mul` and
  `Papers.«arxiv-2110.15389».exists_quadratic_congruence_iff`: reduction of
  $ax^2 + bx + c \equiv 0 \pmod m$ ($a \neq 0$) to $(2ax + b)^2 \equiv b^2 - 4ac \pmod{4am}$.
* `Papers.«arxiv-2110.15389».euclid_infinitely_many_primes`: infinitude of prime numbers.
* `Papers.«arxiv-2110.15389».schur_infinite_prime_divisors_poly`: for any non-constant
  $f \in \mathbb{Z}[X]$, infinitely many primes divide $f(n)$ for some $n \in \mathbb{N}$
  (`\label{euclides-ext}`).
* `Papers.«arxiv-2110.15389».infinitely_many_primes_isSquare`: for every prime $p$, there are
  infinitely many primes $q$ modulo which $p$ is a quadratic residue.
* `Papers.«arxiv-2110.15389».infinitely_many_primes_mod_five_eq_four`: there are infinitely
  many primes $p \equiv 4 \pmod 5$ (`\label{4mod5}`).
* `Papers.«arxiv-2110.15389».elliptic_curve_no_int_solutions`: the elliptic curve
  $y^2 + 3 = x^3 - x$ has no integer solutions.

## Source correspondence

* Section 3.2 (Ecuaciones en congruencias de segundo grado), `main.tex:488-495`:
  `quadratic_congruence_iff_four_mul`, `exists_quadratic_congruence_iff`,
  `exists_monic_quadratic_congruence_iff`
* Theorem (Euclides), `main.tex:501-507`: `euclid_infinitely_many_primes`
* Proposition (`\label{euclides-ext}`), `main.tex:511-521`:
  `schur_infinite_prime_divisors_poly`
* Consequence for quadratic residues, `main.tex:523`: `infinitely_many_primes_isSquare`
* Theorem (`\label{4mod5}`), `main.tex:527-534`: `infinitely_many_primes_mod_five_eq_four`
* Proposition (Elliptic curve $y^2 + 3 = x^3 - x$), `main.tex:551-568`:
  `elliptic_curve_no_int_solutions`
-/

public section

namespace Papers.arxiv_2110_15389

open Finset Polynomial

/-! ### Section 3.2: Quadratic congruences -/

/-- Completing-the-square equivalence (`main.tex:492`): for $a \neq 0$,
$ax^2 + bx + c \equiv 0 \pmod m$ holds if and only if
$(2ax + b)^2 \equiv b^2 - 4ac \pmod{4am}$. -/
theorem quadratic_congruence_iff_four_mul {a b c m x : ℤ} (ha : a ≠ 0) :
    a * x ^ 2 + b * x + c ≡ 0 [ZMOD m] ↔
      (2 * a * x + b) ^ 2 ≡ b ^ 2 - 4 * a * c [ZMOD (4 * a * m)] := by
  rw [Int.modEq_zero_iff_dvd, Int.modEq_iff_dvd]
  have hid : (b ^ 2 - 4 * a * c) - (2 * a * x + b) ^ 2 =
      -(4 * a) * (a * x ^ 2 + b * x + c) := by ring
  rw [hid]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [hk]
    ring
  · rintro ⟨k, hk⟩
    have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
    refine ⟨-k, ?_⟩
    apply mul_left_cancel₀ h4a
    calc
      4 * a * (a * x ^ 2 + b * x + c) = -(-(4 * a) * (a * x ^ 2 + b * x + c)) := by ring
      _ = -(4 * a * m * k) := by rw [hk]
      _ = 4 * a * (m * -k) := by ring

/-- Solvability characterization of $ax^2 + bx + c \equiv 0 \pmod m$ (`main.tex:493-494`)
for $a \neq 0$: a solution $x \in \mathbb{Z}$ exists if and only if there exists $y \in \mathbb{Z}$
solving $y^2 \equiv b^2 - 4ac \pmod{4am}$ such that the linear congruence
$2ax + b \equiv y \pmod{4am}$ has a solution $x \in \mathbb{Z}$. -/
theorem exists_quadratic_congruence_iff {a b c m : ℤ} (ha : a ≠ 0) :
    (∃ x : ℤ, a * x ^ 2 + b * x + c ≡ 0 [ZMOD m]) ↔
      (∃ y : ℤ, y ^ 2 ≡ b ^ 2 - 4 * a * c [ZMOD (4 * a * m)] ∧
        ∃ x : ℤ, 2 * a * x + b ≡ y [ZMOD (4 * a * m)]) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * a * x + b, (quadratic_congruence_iff_four_mul ha).mp hx, x, Int.ModEq.rfl⟩
  · rintro ⟨y, hy, x, hxy⟩
    refine ⟨x, (quadratic_congruence_iff_four_mul ha).mpr ?_⟩
    exact (hxy.pow 2).trans hy

/-- Monic specialization ($a = 1$) of `exists_quadratic_congruence_iff`:
$x^2 + bx + c \equiv 0 \pmod m$ is solvable if and only if
$y^2 \equiv b^2 - 4c \pmod{4m}$ is solvable. -/
theorem exists_monic_quadratic_congruence_iff (b c m : ℤ) :
    (∃ x : ℤ, x ^ 2 + b * x + c ≡ 0 [ZMOD m]) ↔
      (∃ y : ℤ, y ^ 2 ≡ b ^ 2 - 4 * c [ZMOD (4 * m)]) := by
  have ha1 : (1 : ℤ) ≠ 0 := one_ne_zero
  have h1 := exists_quadratic_congruence_iff (a := 1) (b := b) (c := c) (m := m) ha1
  simp only [one_mul, mul_one] at h1
  rw [h1]
  refine ⟨fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy, ?_⟩⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hy
  have heven : Even (y - b) := by
    have hprod : (y - b) * (y + b) = -4 * (m * k + c) := by linear_combination -hk
    have h2dvd : (2 : ℤ) ∣ (y - b) * (y + b) :=
      ⟨-2 * (m * k + c), by linear_combination hprod⟩
    rcases Int.prime_two.dvd_mul.mp h2dvd with hsub | hadd
    · exact even_iff_two_dvd.mpr hsub
    · obtain ⟨t, ht⟩ := hadd
      exact ⟨t - b, by linarith⟩
  obtain ⟨x, hx⟩ := heven
  exact ⟨x, Int.modEq_iff_dvd.mpr ⟨0, by linarith⟩⟩

/-! ### Section 3.3: Infinitude of primes, Schur's theorem, and primes $p \equiv 4 \pmod 5$ -/

/-- **Euclid's theorem** (`main.tex:501-507`): there are infinitely many prime numbers. -/
theorem euclid_infinitely_many_primes : {p : ℕ | p.Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  let m := Nat.factorial n + 1
  have hm : 1 < m := Nat.succ_lt_succ (Nat.factorial_pos n)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  refine ⟨p, hp, ?_⟩
  by_contra hle
  push Not at hle
  have hpdvd_fac : p ∣ Nat.factorial n := Nat.dvd_factorial hp.pos hle
  have hpdvd_m : p ∣ Nat.factorial n + 1 := Nat.minFac_dvd m
  have hpdvd_one : p ∣ 1 := (Nat.dvd_add_right hpdvd_fac).mp hpdvd_m
  exact hp.not_dvd_one hpdvd_one

private lemma eval_mul_const_eq_const_mul (f : ℤ[X]) (t : ℤ) :
    ∃ q : ℤ, f.eval (f.eval 0 * t) = f.eval 0 * (1 + t * q) := by
  have hX : X ∣ (f - C (f.eval 0)) := by
    rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, coeff_C_zero, sub_self]
  obtain ⟨g, hg⟩ := hX
  have hf : f = C (f.eval 0) + X * g := eq_add_of_sub_eq' hg
  refine ⟨g.eval (f.eval 0 * t), ?_⟩
  conv_lhs => arg 2; rw [hf]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  ring

private lemma exists_natAbs_eval_gt {h : ℤ[X]} (hh : 0 < h.natDegree) (B : ℕ) :
    ∃ k : ℕ, B < (h.eval (k : ℤ)).natAbs := by
  by_contra h_bdd
  push Not at h_bdd
  let T : Finset ℤ := Icc (-(B : ℤ)) (B : ℤ)
  let S : Finset ℕ := range ((2 * B + 1) * h.natDegree + 1)
  have hmaps : ∀ k ∈ S, h.eval (k : ℤ) ∈ T := by
    intro k _
    have habs : |h.eval (k : ℤ)| ≤ (B : ℤ) :=
      Int.natCast_natAbs (h.eval (k : ℤ)) ▸ Int.ofNat_le.mpr (h_bdd k)
    exact mem_Icc.mpr (abs_le.mp habs)
  have hcard_T : #T ≤ 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hlt : #T * h.natDegree < #S := by
    rw [card_range]
    nlinarith
  have hex_fiber : ∃ y ∈ T, h.natDegree < #(S.filter (fun k : ℕ ↦ h.eval (k : ℤ) = y)) := by
    by_contra h_all
    push Not at h_all
    have hsub : S ⊆ T.biUnion (fun y ↦ S.filter (fun k : ℕ ↦ h.eval (k : ℤ) = y)) := by
      intro k hk
      rw [mem_biUnion]
      exact ⟨h.eval (k : ℤ), hmaps k hk, mem_filter.mpr ⟨hk, rfl⟩⟩
    have hle : #S ≤ #T * h.natDegree := by
      calc
        #S ≤ #(T.biUnion (fun y ↦ S.filter (fun k : ℕ ↦ h.eval (k : ℤ) = y))) :=
          card_le_card hsub
        _ ≤ ∑ y ∈ T, #(S.filter (fun k : ℕ ↦ h.eval (k : ℤ) = y)) := card_biUnion_le
        _ ≤ ∑ _y ∈ T, h.natDegree := Finset.sum_le_sum h_all
        _ = #T * h.natDegree := by simp
    omega
  obtain ⟨y, _, hy_fiber⟩ := hex_fiber
  let q : ℤ[X] := h - C y
  have hq_deg : q.natDegree = h.natDegree := by
    dsimp only [q]
    rw [sub_eq_add_neg, ← C_neg]
    exact natDegree_add_C
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hq_deg
    omega
  let fib := S.filter (fun k : ℕ ↦ h.eval (k : ℤ) = y)
  have hsub_roots : fib.image (fun k : ℕ ↦ (k : ℤ)) ⊆ q.roots.toFinset := by
    intro z hz
    rw [mem_image] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    rw [mem_filter] at hk
    rw [Multiset.mem_toFinset, mem_roots hq_ne, IsRoot.def, eval_sub, eval_C, hk.2, sub_self]
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℤ)) fib := fun _ _ _ _ h ↦ Int.ofNat.inj h
  have hcard_le : #fib ≤ q.natDegree := by
    calc
      #fib = #(fib.image (fun k : ℕ ↦ (k : ℤ))) := (card_image_of_injOn hinj).symm
      _ ≤ #q.roots.toFinset := card_le_card hsub_roots
      _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
  dsimp only [fib] at hcard_le
  omega

/-- **Schur's theorem on prime divisors of integer polynomials** (`\label{euclides-ext}`,
`main.tex:511-521`): for any non-constant polynomial $f \in \mathbb{Z}[X]$, the set
$P_f = \{p \text{ prime} \mid \exists n \in \mathbb{N},\ p \mid f(n)\}$ is infinite. -/
theorem schur_infinite_prime_divisors_poly {f : ℤ[X]} (hf : 0 < f.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)}.Infinite := by
  by_cases hf0 : f.eval 0 = 0
  · refine euclid_infinitely_many_primes.mono ?_
    intro p hp
    have hX : X ∣ f := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
    obtain ⟨g, rfl⟩ := hX
    refine ⟨hp, p, g.eval (p : ℤ), ?_⟩
    simp [eval_mul, eval_X]
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    let F : Finset ℕ := hfin.toFinset
    let P : ℕ := ∏ p ∈ F, p
    have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hfin.mem_toFinset.mp hp).1.pos
    let sgn : ℤ := if 0 ≤ f.eval 0 then 1 else -1
    have hsgn_mul : sgn * f.eval 0 = ((f.eval 0).natAbs : ℤ) := by
      dsimp only [sgn]
      split_ifs with h0
      · simp [Int.natAbs_of_nonneg h0]
      · push Not at h0
        have := Int.ofNat_natAbs_of_nonpos h0.le
        linarith
    let c : ℤ := ((f.eval 0).natAbs : ℤ) * (P : ℤ)
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hf0))
      (Int.natCast_ne_zero.mpr hP_pos.ne')
    let h : ℤ[X] := f.comp (C c * X)
    have hh_deg : 0 < h.natDegree := by
      rw [natDegree_comp, natDegree_C_mul_X _ hc_ne, mul_one]
      exact hf
    obtain ⟨k, hk⟩ := exists_natAbs_eval_gt hh_deg (f.eval 0).natAbs
    let n : ℕ := k * (f.eval 0).natAbs * P
    have hn_eq : (n : ℤ) = c * (k : ℤ) := by
      push_cast [n, c]
      ring
    have heval_eq : h.eval (k : ℤ) = f.eval (n : ℤ) := by
      simp only [h, eval_comp, eval_mul, eval_C, eval_X, hn_eq]
    let t : ℤ := sgn * (k : ℤ) * (P : ℤ)
    have hn_mul : (n : ℤ) = f.eval 0 * t := by
      calc
        (n : ℤ) = ((f.eval 0).natAbs : ℤ) * (P : ℤ) * (k : ℤ) := hn_eq
        _ = (sgn * f.eval 0) * (P : ℤ) * (k : ℤ) := by rw [hsgn_mul]
        _ = f.eval 0 * t := by dsimp only [t]; ring
    obtain ⟨q, hq⟩ := eval_mul_const_eq_const_mul f t
    rw [← hn_mul] at hq
    let M : ℤ := 1 + t * q
    have hM_gt : 1 < M.natAbs := by
      have hmul_abs : (f.eval (n : ℤ)).natAbs = (f.eval 0).natAbs * M.natAbs := by
        rw [hq, Int.natAbs_mul]
      rw [heval_eq, hmul_abs] at hk
      have hf0_abs_pos : 0 < (f.eval 0).natAbs := Int.natAbs_pos.mpr hf0
      nlinarith
    let r : ℕ := M.natAbs.minFac
    have hr_prime : r.Prime := Nat.minFac_prime hM_gt.ne'
    have hr_dvd_M : (r : ℤ) ∣ M := Int.natCast_dvd.mpr (Nat.minFac_dvd M.natAbs)
    have hr_dvd_fn : (r : ℤ) ∣ f.eval (n : ℤ) := by
      rw [hq]
      exact dvd_mul_of_dvd_right hr_dvd_M _
    have hr_mem : r ∈ F := hfin.mem_toFinset.mpr ⟨hr_prime, n, hr_dvd_fn⟩
    have hr_dvd_P : r ∣ P := Finset.dvd_prod_of_mem _ hr_mem
    have hr_dvd_t : (r : ℤ) ∣ t := by
      dsimp only [t]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hr_dvd_P) _
    have hr_dvd_one : (r : ℤ) ∣ 1 := by
      have hsub : M - t * q = 1 := by dsimp only [M]; ring
      rw [← hsub]
      exact dvd_sub hr_dvd_M (dvd_mul_of_dvd_left hr_dvd_t q)
    exact hr_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hr_dvd_one)

/-- Consequence of `schur_infinite_prime_divisors_poly` (`main.tex:523`): for every prime $p$,
there exist infinitely many primes $q$ modulo which $p$ is a quadratic residue. -/
theorem infinitely_many_primes_isSquare {p : ℕ} (hp : p.Prime) :
    {q : ℕ | q.Prime ∧ IsSquare (p : ZMod q)}.Infinite := by
  have _ := hp.pos
  let f : ℤ[X] := X ^ 2 - C (p : ℤ)
  have hf : 0 < f.natDegree := by
    have hdeg : f.natDegree = 2 := by
      dsimp only [f]
      rw [natDegree_sub_C, natDegree_X_pow]
    omega
  refine (schur_infinite_prime_divisors_poly hf).mono ?_
  rintro q ⟨hq, n, hdvd⟩
  refine ⟨hq, ⟨(n : ZMod q), ?_⟩⟩
  have hmod : ((n ^ 2 - p : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (by simpa [f] using hdvd)
  push_cast at hmod
  linear_combination -hmod

private lemma mod_five_eq_one_or_four_of_dvd_five_sq_sub_one {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : (p : ℤ) ∣ 5 * (n : ℤ) ^ 2 - 1) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hdvd
    omega
  have h5_ne : ((5 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact ZMod.prime_ne_zero p 5 hp5
  have hmod0 : ((5 * (n : ℤ) ^ 2 - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hmod0
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro hn
    rw [hn, sq, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hmod0
    exact one_ne_zero hmod0
  have hsq5 : IsSquare ((5 : ℤ) : ZMod p) := by
    refine ⟨(n : ZMod p)⁻¹, ?_⟩
    have h5n2 : (5 : ZMod p) * ((n : ZMod p) * (n : ZMod p)) = 1 := by
      linear_combination hmod0
    calc
      ((5 : ℤ) : ZMod p) = (5 : ZMod p) * 1 := by norm_num
      _ = (5 : ZMod p) * (((n : ZMod p) * (n : ZMod p)⁻¹) *
            ((n : ZMod p) * (n : ZMod p)⁻¹)) := by
          rw [mul_inv_cancel₀ hn0]
          ring
      _ = ((5 : ZMod p) * ((n : ZMod p) * (n : ZMod p))) *
            ((n : ZMod p)⁻¹ * (n : ZMod p)⁻¹) := by ring
      _ = 1 * ((n : ZMod p)⁻¹ * (n : ZMod p)⁻¹) := by rw [h5n2]
      _ = (n : ZMod p)⁻¹ * (n : ZMod p)⁻¹ := one_mul _
  have hleg5p : legendreSym p 5 = 1 := (legendreSym_eq_one_iff h5_ne).mpr hsq5
  have hqr := quadratic_reciprocity (p := 5) (q := p) (by decide) hp2 hp5.symm
  have h5_cast : ((5 : ℕ) : ℤ) = 5 := rfl
  have hexp : (5 - 1) * (p - 1) / 4 = p - 1 := by omega
  rw [h5_cast, hleg5p, one_mul, hexp, (hp.even_sub_one hp2).neg_one_pow] at hqr
  have hp5_ne : ((p : ℤ) : ZMod 5) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ZMod.prime_ne_zero 5 p hp5.symm
  have hsqp5 : IsSquare ((p : ℤ) : ZMod 5) :=
    (legendreSym_eq_one_iff hp5_ne).mp hqr
  obtain ⟨u, hu⟩ := hsqp5
  have hval : p % 5 = (u * u).val := by
    rw [← ZMod.val_natCast (n := 5) p]
    congr 1
  fin_cases u
  · change p % 5 = 0 at hval
    exact absurd ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hval)) hp5
  · change p % 5 = 1 at hval; omega
  · change p % 5 = 4 at hval; omega
  · change p % 5 = 4 at hval; omega
  · change p % 5 = 1 at hval; omega

/-- **Infinitude of primes congruent to $4$ modulo $5$** (`\label{4mod5}`, `main.tex:527-534`):
there are infinitely many primes $p$ such that $p \equiv 4 \pmod 5$. -/
theorem infinitely_many_primes_mod_five_eq_four :
    {p : ℕ | p.Prime ∧ p % 5 = 4}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset ℕ := hfin.toFinset
  let prodF : ℕ := ∏ p ∈ F, p
  have hprodF_pos : 0 < prodF := Finset.prod_pos fun p hp ↦ (hfin.mem_toFinset.mp hp).1.pos
  let n : ℕ := 2 * prodF
  let N : ℕ := 5 * n ^ 2 - 1
  have hn_ge : 2 ≤ n := by
    dsimp only [n]
    omega
  have hn2_ge : 4 ≤ n ^ 2 := by nlinarith
  have h1_le : 1 ≤ 5 * n ^ 2 := by omega
  have hN_gt : 1 < N := by
    dsimp only [N]
    omega
  have hN_odd : Odd N := by
    have hn_even : Even n := ⟨prodF, by dsimp only [n]; ring⟩
    obtain ⟨k, hk⟩ := hn_even
    have h_even : Even (5 * n ^ 2) := ⟨10 * k ^ 2, by rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := h_even
    dsimp only [N]
    exact ⟨m - 1, by omega⟩
  have h_all_one : ∀ p ∈ N.primeFactors, p % 5 = 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hN_odd
      omega
    have hpdvd_int : (p : ℤ) ∣ 5 * (n : ℤ) ^ 2 - 1 := by
      have hN_int : (N : ℤ) = 5 * (n : ℤ) ^ 2 - 1 := by
        dsimp only [N]
        zify [h1_le]
      rw [← hN_int]
      exact Int.natCast_dvd_natCast.mpr hpdvd
    rcases mod_five_eq_one_or_four_of_dvd_five_sq_sub_one hp hp2 hpdvd_int with h1 | h4
    · exact h1
    · exfalso
      have hpF : p ∈ F := hfin.mem_toFinset.mpr ⟨hp, h4⟩
      have hpdvd_n : p ∣ n := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpF) 2
      have hpdvd_5n2 : p ∣ 5 * n ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpdvd_n two_ne_zero) 5
      have hN_add : N + 1 = 5 * n ^ 2 := by
        dsimp only [N]
        omega
      have hpdvd_one : p ∣ 1 := (Nat.dvd_add_right hpdvd).mp (hN_add ▸ hpdvd_5n2)
      exact hp.not_dvd_one hpdvd_one
  have h_mod_prod : ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p % 5 = 1) → m % 5 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_pos hm_all
      rcases eq_or_ne m 1 with rfl | hm1
      · norm_num
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        obtain ⟨k, rfl⟩ := hpm
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hm_pos
        have hp1 : p % 5 = 1 :=
          hm_all p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p k, hm_pos.ne'⟩)
        have hk_lt : k < p * k := by nlinarith [hp.one_lt]
        have hk1 : k % 5 = 1 := ih k hk_lt hk_pos
          fun q hq ↦ hm_all q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq,
             dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p, hm_pos.ne'⟩)
        rw [Nat.mul_mod, hp1, hk1]
  have hprod_one : N % 5 = 1 := h_mod_prod N (by omega) h_all_one
  have hN_mod5 : N % 5 = 4 := by
    have hN_add : N + 1 = 5 * n ^ 2 := by
      dsimp only [N]
      omega
    omega
  omega

/-! ### Section 3.4: Integer solutions of the elliptic curve $y^2 + 3 = x^3 - x$ -/

private lemma exists_prime_mod_three_eq_two_of_odd_pos {z : ℕ} (hz_odd : Odd z)
    (hz_mod : z % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ z := by
  have hz_pos : 0 < z := by obtain ⟨k, rfl⟩ := hz_odd; omega
  by_contra h_none
  push Not at h_none
  have h_all_one : ∀ p ∈ z.primeFactors, p % 3 = 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ z := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, rfl⟩ := hz_odd
      omega
    have hp3 : p ≠ 3 := by
      rintro rfl
      omega
    have hp_ne2 : p % 3 ≠ 2 := fun h2 ↦ h_none p hp hp2 h2 hpdvd
    have hp_ne0 : p % 3 ≠ 0 :=
      fun h0 ↦ hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
    omega
  have h_mod_prod : ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p % 3 = 1) → m % 3 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_pos hm_all
      rcases eq_or_ne m 1 with rfl | hm1
      · norm_num
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        obtain ⟨k, rfl⟩ := hpm
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hm_pos
        have hp1 : p % 3 = 1 :=
          hm_all p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p k, hm_pos.ne'⟩)
        have hk_lt : k < p * k := by nlinarith [hp.one_lt]
        have hk1 : k % 3 = 1 := ih k hk_lt hk_pos
          fun q hq ↦ hm_all q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq,
             dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p, hm_pos.ne'⟩)
        rw [Nat.mul_mod, hp1, hk1]
  have hprod_one : z % 3 = 1 := h_mod_prod z hz_pos h_all_one
  omega

/-- **Absence of integer solutions on $y^2 + 3 = x^3 - x$** (`main.tex:551-568`):
there do not exist integers $x, y \in \mathbb{Z}$ satisfying $y^2 + 3 = x^3 - x$. -/
theorem elliptic_curve_no_int_solutions (x y : ℤ) : y ^ 2 + 3 ≠ x ^ 3 - x := by
  intro heq
  -- Step 1: `y` must be odd, so `4 ∣ y^2 + 3` and `¬(8 ∣ y^2 + 3)`.
  have hy_odd : y % 2 = 1 := by
    have hx_even : (x ^ 3 - x) % 2 = 0 := by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h0 | h1
      · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
        have : (2 * k) ^ 3 - 2 * k = 2 * (4 * k ^ 3 - k) := by ring
        omega
      · obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
        have : x ^ 3 - x = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 2 * k) := by rw [hk]; ring
        omega
    have hy2_mod : y ^ 2 % 2 = 1 := by omega
    have : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases this with h0 | h1
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    · exact h1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, y = 2 * k + 1 := ⟨y / 2, by omega⟩
  have hy_four : y ^ 2 + 3 = 4 * (k ^ 2 + k + 1) := by rw [hk]; ring
  have hk_odd : (k ^ 2 + k + 1) % 2 = 1 := by
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with h0 | h1
    · obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      have : (2 * m) ^ 2 + 2 * m + 1 = 2 * (2 * m ^ 2 + m) + 1 := by ring
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have : k ^ 2 + k + 1 = 2 * (2 * m ^ 2 + 3 * m + 1) + 1 := by rw [hm]; ring
      omega
  -- Step 2: `x` cannot be odd (else `8 ∣ x^3 - x`), so `x` is even.
  have hx_even : x % 2 = 0 := by
    by_contra hx_not
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x = 2 * m + 1 := ⟨x / 2, by omega⟩
    have hm_even : (m * (m + 1)) % 2 = 0 := by
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases this with h0 | h1
      · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero h0
        have : 2 * t * (2 * t + 1) = 2 * (t * (2 * t + 1)) := by ring
        omega
      · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
        have : m * (m + 1) = 2 * ((2 * t + 1) * (t + 1)) := by rw [ht]; ring
        omega
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hm_even
    have hx8 : x ^ 3 - x = 8 * (t * (2 * m + 1)) := by
      calc
        x ^ 3 - x = (2 * m + 1) ^ 3 - (2 * m + 1) := by rw [hm]
        _ = 4 * (m * (m + 1)) * (2 * m + 1) := by ring
        _ = 4 * (2 * t) * (2 * m + 1) := by rw [ht]
        _ = 8 * (t * (2 * m + 1)) := by ring
    omega
  -- Step 3: `4 ∣ x` and `¬(8 ∣ x)`, so `x = 4 * u` with `u` odd.
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero hx_even
  have hm_even : m % 2 = 0 := by
    have hprod : 4 * (k ^ 2 + k + 1) = 2 * m * (4 * m ^ 2 - 1) := by
      calc
        4 * (k ^ 2 + k + 1) = y ^ 2 + 3 := hy_four.symm
        _ = (2 * m) ^ 3 - 2 * m := heq
        _ = 2 * m * (4 * m ^ 2 - 1) := by ring
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · exact h0
    · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      have h1' : 4 * (k ^ 2 + k + 1) =
          4 * (t * (4 * (2 * t + 1) ^ 2 - 1)) + 2 * (4 * (2 * t + 1) ^ 2 - 1) := by
        calc
          4 * (k ^ 2 + k + 1) = 2 * m * (4 * m ^ 2 - 1) := hprod
          _ = 2 * (2 * t + 1) * (4 * (2 * t + 1) ^ 2 - 1) := by rw [ht]
          _ = 4 * (t * (4 * (2 * t + 1) ^ 2 - 1)) + 2 * (4 * (2 * t + 1) ^ 2 - 1) := by ring
      omega
  obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero hm_even
  have hu_odd : u % 2 = 1 := by
    have hprod : k ^ 2 + k + 1 = u * (16 * u ^ 2 - 1) := by
      have h4 : 4 * (k ^ 2 + k + 1) = 4 * (u * (16 * u ^ 2 - 1)) := by
        calc
          4 * (k ^ 2 + k + 1) = y ^ 2 + 3 := hy_four.symm
          _ = (2 * (2 * u)) ^ 3 - 2 * (2 * u) := heq
          _ = 4 * (u * (16 * u ^ 2 - 1)) := by ring
      linarith
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with h0 | h1
    · obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      have : 2 * t * (16 * (2 * t) ^ 2 - 1) = 2 * (t * (64 * t ^ 2 - 1)) := by ring
      omega
    · exact h1
  -- Step 4: Since `y^2 + 3 > 0`, `u > 0`, so `4*u - 1`, `u`, `4*u + 1` are positive odd integers.
  have hu_pos : 0 < u := by
    have hpos : 0 < 4 * (u * (16 * u ^ 2 - 1)) := by
      have h4 : 4 * (u * (16 * u ^ 2 - 1)) = y ^ 2 + 3 := by
        calc
          4 * (u * (16 * u ^ 2 - 1)) = (2 * (2 * u)) ^ 3 - 2 * (2 * u) := by ring
          _ = y ^ 2 + 3 := heq.symm
      rw [h4]
      nlinarith [sq_nonneg y]
    by_contra hu_le
    push Not at hu_le
    rcases eq_or_lt_of_le hu_le with rfl | hu_neg
    · simp at hpos
    · have hu_sq : 1 ≤ u ^ 2 := by nlinarith
      have hfac : 0 < 16 * u ^ 2 - 1 := by linarith
      have hneg : u * (16 * u ^ 2 - 1) < 0 := by nlinarith
      linarith
  have hfact : k ^ 2 + k + 1 = (4 * u - 1) * u * (4 * u + 1) := by
    have h4 : 4 * (k ^ 2 + k + 1) = 4 * ((4 * u - 1) * u * (4 * u + 1)) := by
      calc
        4 * (k ^ 2 + k + 1) = y ^ 2 + 3 := hy_four.symm
        _ = (2 * (2 * u)) ^ 3 - 2 * (2 * u) := heq
        _ = 4 * ((4 * u - 1) * u * (4 * u + 1)) := by ring
    linarith
  -- Step 5: One of `4*u - 1`, `u`, `4*u + 1` is `≡ 2 [ZMOD 3]`, giving a prime `p ≡ 2 [MOD 3]`.
  have hmod3_cases : (4 * u - 1) % 3 = 2 ∨ u % 3 = 2 ∨ (4 * u + 1) % 3 = 2 := by
    have : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    omega
  have hex_prime : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ (p : ℤ) ∣ y ^ 2 + 3 := by
    have h_from_factor : ∀ z : ℤ, 0 < z → z % 2 = 1 → z % 3 = 2 → z ∣ k ^ 2 + k + 1 →
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ (p : ℤ) ∣ y ^ 2 + 3 := by
      intro z hz_pos hz_odd hz_mod hzdvd
      obtain ⟨p, hp, hp2, hp3, hpdvd_nat⟩ :=
        exists_prime_mod_three_eq_two_of_odd_pos
          (z := z.natAbs) (Nat.odd_iff.mpr (by omega)) (by omega)
      refine ⟨p, hp, hp2, hp3, ?_⟩
      have hpdvd_z : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hpdvd_nat
      rw [hy_four]
      exact dvd_mul_of_dvd_right (dvd_trans hpdvd_z hzdvd) 4
    rcases hmod3_cases with h1 | h2 | h3
    · exact h_from_factor (4 * u - 1) (by omega) (by omega) h1
        ⟨u * (4 * u + 1), by rw [hfact]; ring⟩
    · exact h_from_factor u hu_pos hu_odd h2
        ⟨(4 * u - 1) * (4 * u + 1), by rw [hfact]; ring⟩
    · exact h_from_factor (4 * u + 1) (by omega) (by omega) h3
        ⟨(4 * u - 1) * u, by rw [hfact]; ring⟩
  -- Step 6: Contradiction via Quadratic Reciprocity on `(-3 / p)`.
  obtain ⟨p, hp, hp2, hp3_mod, hpdvd_y2⟩ := hex_prime
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3_ne : p ≠ 3 := by omega
  have hleg_neg3 : legendreSym p (-3) = 1 := by
    have hmod0 : ((y ^ 2 + 3 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd_y2
    push_cast at hmod0
    have hsq : IsSquare ((-3 : ℤ) : ZMod p) := by
      refine ⟨(y : ZMod p), ?_⟩
      push_cast
      linear_combination -hmod0
    have hneg3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, neg_ne_zero, Int.cast_ofNat]
      exact ZMod.prime_ne_zero p 3 hp3_ne
    exact (legendreSym_eq_one_iff hneg3_ne).mpr hsq
  have hqr := quadratic_reciprocity (p := 3) (q := p) (by decide) hp2 hp3_ne.symm
  have hleg3p : legendreSym 3 p = -1 := by
    rw [legendreSym.mod 3 p]
    have hp_int_mod : (p : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast hp3_mod
    rw [hp_int_mod, legendreSym_eq_neg_one_iff]
    rintro ⟨u, hu⟩
    fin_cases u <;> (dsimp at hu; cases hu)
  rw [hleg3p] at hqr
  have h_neg3_split : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    have h3 : (-3 : ℤ) = (-1) * 3 := by norm_num
    rw [h3, legendreSym.mul]
  have h_exp_eq : (-1 : ℤ) ^ ((3 - 1) * (p - 1) / 4) = legendreSym p (-1) := by
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := hp_odd
    have h_div : (3 - 1) * (2 * m + 1 - 1) / 4 = m := by omega
    rw [h_div, legendreSym_neg_one hp2]
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hpar : (2 * (t + t) + 1) % 4 = 1 := by omega
      simp [hpar, Even.neg_one_pow ⟨t, rfl⟩]
    · have hpar : (2 * (2 * t + 1) + 1) % 4 ≠ 1 := by omega
      simp [hpar, Odd.neg_one_pow ⟨t, rfl⟩]
  have hsq1 : legendreSym p 3 ^ 2 = 1 :=
    legendreSym.sq_one p (by rw [Int.cast_ofNat]; exact ZMod.prime_ne_zero p 3 hp3_ne)
  have h1 : legendreSym p (-1) * legendreSym p 3 = 1 := h_neg3_split.symm.trans hleg_neg3
  have h2 : legendreSym p (-1) = -legendreSym p 3 := by
    calc
      legendreSym p (-1) = (-1 : ℤ) ^ ((3 - 1) * (p - 1) / 4) := h_exp_eq.symm
      _ = legendreSym p 3 * -1 := hqr.symm
      _ = -legendreSym p 3 := by ring
  have h3 : (1 : ℤ) = -1 := by
    calc
      (1 : ℤ) = legendreSym p (-1) * legendreSym p 3 := h1.symm
      _ = (-legendreSym p 3) * legendreSym p 3 := by rw [h2]
      _ = -(legendreSym p 3 ^ 2) := by ring
      _ = -1 := by rw [hsq1]
  omega

end Papers.arxiv_2110_15389
