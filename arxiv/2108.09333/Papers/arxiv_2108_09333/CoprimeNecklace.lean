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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2108_09333.NecklaceOperators

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Dirichlet Hyperplanes, Coprime Parts, and Necklace Multiplicativity

This module defines Dirichlet character hyperplanes $\mathcal{H}_q$ (Definition 3.11), the
coprime/non-coprime factorization $d = \tilde{d} \cdot (d/\tilde{d})$ modulo $n$, and
multiplicativity $\varphi_{ab} = \varphi_a \varphi_b$ for $\gcd(a, b) = 1$.

## Main declarations
- `Papers.arxiv_2108_09333.dirichletHyperplane`,
  `Papers.arxiv_2108_09333.dirichletHyperplaneNat`: hyperplanes
  $\mathcal{H}_q = \{\chi \in \widehat{\mathcal{U}}_n : \chi(q) = 1\}$ (Definition 3.11).
- `Papers.arxiv_2108_09333.coprimePart`, `Papers.arxiv_2108_09333.nonCoprimePart`:
  the largest divisor $\tilde{d} \mid d$ coprime to $n$ and its complement $d / \tilde{d}$.
- `Papers.arxiv_2108_09333.necklaceOp_mul_of_coprime`: $\varphi_{ab} = \varphi_a \varphi_b$ for
  coprime $a, b$.
-/

public section

namespace Papers.arxiv_2108_09333

/-! ### Hyperplanes in Dirichlet character groups (Definition 3.11) -/

/-- Definition 3.11: For `n ≥ 1` and `q ∈ (ℤ/nℤ)ˣ`, the hyperplane `ℋ_q ⊆ \hat{𝒰}_n`
is the set of Dirichlet characters `χ` modulo `n` satisfying `χ(q) = 1`. -/
@[expose]
def dirichletHyperplane (n : ℕ) (q : (ZMod n)ˣ) : Set (DirichletCharacter ℂ n) :=
  {χ | χ q = 1}

/-- Hyperplane `ℋ_q` indexed by a natural number `q : ℕ`. -/
@[expose]
def dirichletHyperplaneNat (n q : ℕ) : Set (DirichletCharacter ℂ n) :=
  {χ | χ (q : ZMod n) = 1}

@[simp]
lemma mem_dirichletHyperplane_iff {n : ℕ} (q : (ZMod n)ˣ)
    (χ : DirichletCharacter ℂ n) :
    χ ∈ dirichletHyperplane n q ↔ χ q = 1 :=
  Iff.rfl

@[simp]
lemma mem_dirichletHyperplaneNat_iff {n q : ℕ} (χ : DirichletCharacter ℂ n) :
    χ ∈ dirichletHyperplaneNat n q ↔ χ (q : ZMod n) = 1 :=
  Iff.rfl

lemma dirichletHyperplaneNat_eq_dirichletHyperplane {n q : ℕ}
    (hq : Nat.Coprime q n) :
    dirichletHyperplaneNat n q = dirichletHyperplane n (ZMod.unitOfCoprime q hq) := by
  ext χ
  simp

/-! ### Coprime and non-coprime parts of positive integers and multiplicativity of `φ_d` -/

/-- The largest divisor `d̃` of `d` coprime to `n`: product of `p ^ v_p(d)` over primes `p ∣ d`
with `¬ p ∣ n`. -/
@[expose]
noncomputable def coprimePart (d n : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ n), p ^ d.factorization p

/-- The complementary divisor `d / d̃`: product of `p ^ v_p(d)` over primes `p ∣ d` with `p ∣ n`. -/
@[expose]
noncomputable def nonCoprimePart (d n : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ p ∣ n), p ^ d.factorization p

lemma coprimePart_mul_nonCoprimePart {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    coprimePart d n * nonCoprimePart d n = d := by
  unfold coprimePart nonCoprimePart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not, ← Nat.support_factorization d]
  exact Nat.prod_factorization_pow_eq_self (by omega)

lemma coprimePart_pos (d n : ℕ) : 1 ≤ coprimePart d n :=
  Finset.one_le_prod fun _ hp ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma nonCoprimePart_pos (d n : ℕ) : 1 ≤ nonCoprimePart d n :=
  Finset.one_le_prod fun _ hp ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma coprimePart_dvd {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : coprimePart d n ∣ d :=
  ⟨nonCoprimePart d n, (coprimePart_mul_nonCoprimePart hd n).symm⟩

lemma nonCoprimePart_dvd {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : nonCoprimePart d n ∣ d :=
  ⟨coprimePart d n, by rw [mul_comm, coprimePart_mul_nonCoprimePart hd n]⟩

lemma coprime_coprimePart (d n : ℕ) : Nat.Coprime (coprimePart d n) n :=
  Nat.Coprime.prod_left fun p hp ↦ by
    obtain ⟨hm, hpn⟩ := Finset.mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mpr hpn).pow_left _

lemma coprime_coprimePart_nonCoprimePart (d n : ℕ) :
    Nat.Coprime (coprimePart d n) (nonCoprimePart d n) :=
  Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ by
    obtain ⟨hm, hpn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqm, hqn⟩ := Finset.mem_filter.mp hq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hm)
      (Nat.prime_of_mem_primeFactors hqm)).mpr fun h ↦ hpn (h ▸ hqn)).pow _ _

lemma primeFactors_coprimePart {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (coprimePart d n).primeFactors = d.primeFactors.filter (fun p ↦ ¬ p ∣ n) := by
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨fun ⟨hp, hpd, _⟩ ↦ ⟨⟨hp, dvd_trans hpd (coprimePart_dvd hd n), by omega⟩, fun hpn ↦
    hp.ne_one ((Nat.Coprime.coprime_dvd_left hpd (coprime_coprimePart d n)).eq_one_of_dvd hpn)⟩,
    fun ⟨⟨hp, hpd, _⟩, hpn⟩ ↦ ⟨hp, ?_, by have := coprimePart_pos d n; omega⟩⟩
  have hpos : 1 ≤ d.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp
      (Nat.support_factorization d ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))
  have hdvd_mem : p ^ d.factorization p ∣ coprimePart d n :=
    Finset.dvd_prod_of_mem (fun q ↦ q ^ d.factorization q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hpn⟩)
  simpa only [pow_one] using dvd_trans (pow_dvd_pow p hpos) hdvd_mem

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (h : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨q, hq, hpq⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

lemma not_coprime_of_dvd_nonCoprimePart {d n e : ℕ} (he : e ∣ nonCoprimePart d n) (he1 : 1 < e) :
    ¬ Nat.Coprime e n := by
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp _ _ (dvd_trans hpe he)
  obtain ⟨hq_fac, hqn⟩ := Finset.mem_filter.mp hq_mem
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq_fac)).mp
      (hp.dvd_of_dvd_pow hpq)
  subst heq
  exact fun hcop ↦ hp.ne_one ((hcop.coprime_dvd_left hpe).eq_one_of_dvd hqn)

lemma coprime_div_iff_nonCoprimePart_dvd {d n e : ℕ} (hd : 1 ≤ d) (he : e ∣ d) :
    Nat.Coprime (d / e) n ↔ nonCoprimePart d n ∣ e := by
  have hsplit := coprimePart_mul_nonCoprimePart hd n
  have hm_pos := nonCoprimePart_pos d n
  refine ⟨fun hcop ↦ ?_, ?_⟩
  · have hm_dvd_mul : nonCoprimePart d n ∣ e * (d / e) := by
      rw [Nat.mul_div_cancel' he]
      exact nonCoprimePart_dvd hd n
    have hm_cop : Nat.Coprime (nonCoprimePart d n) (d / e) := by
      by_contra hnc
      have hg0 : 0 < Nat.gcd (nonCoprimePart d n) (d / e) := Nat.gcd_pos_of_pos_left _ hm_pos
      have hne1 : Nat.gcd (nonCoprimePart d n) (d / e) ≠ 1 := hnc
      exact not_coprime_of_dvd_nonCoprimePart (Nat.gcd_dvd_left _ _)
        (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hg0.ne', hne1⟩)
        (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hcop)
    exact hm_cop.dvd_of_dvd_mul_right hm_dvd_mul
  · rintro ⟨f, rfl⟩
    have hf_dvd : f ∣ coprimePart d n := by
      have : nonCoprimePart d n * f ∣ nonCoprimePart d n * coprimePart d n := by
        rw [Nat.mul_comm (nonCoprimePart d n) (coprimePart d n), hsplit]; exact he
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
    have hdiv_eq : d / (nonCoprimePart d n * f) = coprimePart d n / f := by
      conv_lhs =>
        arg 1
        rw [← hsplit, Nat.mul_comm (coprimePart d n) (nonCoprimePart d n)]
      exact Nat.mul_div_mul_left _ _ (by omega : 0 < nonCoprimePart d n)
    rw [hdiv_eq]
    exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hf_dvd) (coprime_coprimePart d n)

lemma prime_dvd_cocore_iff {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    p ∣ cocore d ↔ p ^ 2 ∣ d := by
  have hd0 : d ≠ 0 := by omega
  have hmul := cocore_mul_core d
  refine ⟨fun hpc ↦ ?_, fun hp2 ↦ ?_⟩
  · have hpcore : p ∣ core d :=
      (UniqueFactorizationMonoid.dvd_radical_iff hp.squarefree.isRadical hd0).mpr
        (dvd_trans hpc ⟨core d, hmul.symm⟩)
    rw [sq, ← hmul]; exact mul_dvd_mul hpc hpcore
  · obtain ⟨c, hc⟩ := (UniqueFactorizationMonoid.dvd_radical_iff hp.squarefree.isRadical hd0).mpr
      (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2)
    have hpc_not : ¬ p ∣ c := fun hpc ↦
      hp.not_isUnit (UniqueFactorizationMonoid.squarefree_radical p (hc ▸ mul_dvd_mul_left p hpc))
    have hp_mul : p * p ∣ p * (cocore d * c) := by
      have : p * (cocore d * c) = d := by
        calc p * (cocore d * c) = cocore d * (p * c) := by rw [mul_left_comm]
          _ = cocore d * UniqueFactorizationMonoid.radical d := by rw [← hc]
          _ = cocore d * core d := rfl
          _ = d := hmul
      rwa [this, ← sq]
    exact (hp.coprime_iff_not_dvd.mpr hpc_not).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hp_mul)

lemma squarefree_nonCoprimePart_iff_coprime_cocore {d n : ℕ} (hd : 1 ≤ d) :
    Squarefree (nonCoprimePart d n) ↔ Nat.Coprime (cocore d) n := by
  refine ⟨fun hsf ↦ ?_, fun hcop x hx ↦ ?_⟩
  · by_contra hg1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
    have hp2_d : p ^ 2 ∣ d := (prime_dvd_cocore_iff hd hp).mp (dvd_trans hpg (Nat.gcd_dvd_left _ _))
    have hcop_p2 : Nat.Coprime (p ^ 2) (coprimePart d n) :=
      ((coprime_coprimePart d n).symm.coprime_dvd_left
        (dvd_trans hpg (Nat.gcd_dvd_right _ _))).pow_left 2
    have hp2_m : p ^ 2 ∣ nonCoprimePart d n := by
      have : p ^ 2 ∣ nonCoprimePart d n * coprimePart d n := by
        rwa [Nat.mul_comm, coprimePart_mul_nonCoprimePart hd n]
      exact hcop_p2.dvd_of_dvd_mul_right this
    exact hp.not_isUnit (hsf p (sq p ▸ hp2_m))
  · by_contra hxu
    obtain ⟨p, hp, hpx⟩ :=
      Nat.exists_prime_and_dvd (fun (h : x = 1) ↦ hxu (by rw [h]; exact isUnit_one))
    have hp2 : p ^ 2 ∣ nonCoprimePart d n := dvd_trans (sq p ▸ mul_dvd_mul hpx hpx) hx
    have hpm : p ∣ nonCoprimePart d n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
    have hpn : p ∣ n := by
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp _ _ hpm
      obtain ⟨hq_fac, hqn⟩ := Finset.mem_filter.mp hq_mem
      exact ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq_fac)).mp
        (hp.dvd_of_dvd_pow hpq)) ▸ hqn
    have hpc : p ∣ cocore d :=
      (prime_dvd_cocore_iff hd hp).mpr (dvd_trans hp2 (nonCoprimePart_dvd hd n))
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd_iff.mpr ⟨hpc, hpn⟩)

private lemma gcd_mul_gcd_of_dvd_mul {e a b : ℕ} (he : e ∣ a * b) (hab : Nat.Coprime a b) :
    Nat.gcd e a * Nat.gcd e b = e := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact (hab.coprime_dvd_left (Nat.gcd_dvd_right e a) |>.coprime_dvd_right
      (Nat.gcd_dvd_right e b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e a) (Nat.gcd_dvd_left e b)
  · rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd_iff.mpr ⟨Nat.dvd_gcd_iff.mpr ⟨dvd_mul_right e e, dvd_mul_left e a⟩,
      Nat.dvd_gcd_iff.mpr ⟨dvd_mul_right e b, he⟩⟩

/-- Multiplicativity of necklace operators `φ_{ab} = φ_a * φ_b` in `ℤΨ` for coprime `a, b`. -/
theorem necklaceOp_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    necklaceOp (a * b) = necklaceOp a * necklaceOp b := by
  change (∑ e ∈ (a * b).divisors, MonoidAlgebra.single (a * b / e) (ArithmeticFunction.moebius e)) =
    (∑ e₁ ∈ a.divisors, MonoidAlgebra.single (a / e₁) (ArithmeticFunction.moebius e₁)) *
      (∑ e₂ ∈ b.divisors, MonoidAlgebra.single (b / e₂) (ArithmeticFunction.moebius e₂))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨e₁, e₂⟩ hp
    obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hp
    rw [Nat.mem_divisors] at he₁ he₂ ⊢
    exact ⟨mul_dvd_mul he₁.1 he₂.1, Nat.mul_ne_zero he₁.2 he₂.2⟩
  · rintro ⟨e₁, e₂⟩ hp₁ ⟨f₁, f₂⟩ hp₂ hmul
    dsimp only at hmul
    obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hp₂
    have h1 : e₁ = f₁ := Nat.dvd_antisymm
      ((hab.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors hf₂)).dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right e₁ e₂))
      ((hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hf₁) |>.coprime_dvd_right
        (Nat.dvd_of_mem_divisors he₂)).dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right f₁ f₂))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors he₁) (h1 ▸ hmul))
  · intro e he
    rw [Finset.mem_coe, Nat.mem_divisors] at he
    exact ⟨(Nat.gcd e a, Nat.gcd e b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e a, fun ha0 ↦ he.2 (by simp [ha0] at he)⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e b, fun hb0 ↦ he.2 (by simp [hb0] at he)⟩⟩,
      gcd_mul_gcd_of_dvd_mul he.1 hab⟩
  · rintro ⟨e₁, e₂⟩ hp
    obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hp
    have he₁_dvd := Nat.dvd_of_mem_divisors he₁
    have he₂_dvd := Nat.dvd_of_mem_divisors he₂
    rw [MonoidAlgebra.single_mul_single]
    congr 1
    · refine Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.pos_of_mem_divisors he₁) (Nat.pos_of_mem_divisors he₂)) ?_
      calc (a / e₁ * (b / e₂)) * (e₁ * e₂) = (a / e₁ * e₁) * (b / e₂ * e₂) := by
            rw [mul_mul_mul_comm]
        _ = a * b := by rw [Nat.div_mul_cancel he₁_dvd, Nat.div_mul_cancel he₂_dvd]
        _ = (a * b) / (e₁ * e₂) * (e₁ * e₂) :=
            (Nat.div_mul_cancel (mul_dvd_mul he₁_dvd he₂_dvd)).symm
    · exact (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hab.coprime_dvd_left he₁_dvd |>.coprime_dvd_right he₂_dvd)).symm

end Papers.arxiv_2108_09333
