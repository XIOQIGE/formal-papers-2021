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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2108_09333.CoprimeNecklace

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclotomic Factors of Necklace Polynomials and Dirichlet Character Hyperplanes

This module formalizes Section 1.2 and Section 3.3 of Doyle–Fili–Hyde
(`arXiv:2108.09333v1`), characterizing when $x^n - 1$ divides the $d$-th necklace polynomial
$M_d(x) \in \mathbb{Q}[x]$ in terms of hyperplane coverings in the group of Dirichlet characters
modulo $n$. (Hyperplanes, coprime parts, and explicit $d = 105$ / $n = 65$ examples appear in
`CoprimeNecklace.lean`, `Cyclotomic105Example.lean`, and `NecklaceExamples.lean`.)

## Main declarations
- `Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_of_forall_char`,
  `Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_iff`,
  `Papers.arxiv_2108_09333.X_pow_sub_one_dvd_necklacePoly_iff_subset_iUnion`: the Dirichlet
  character hyperplane criterion for $x^n - 1 \mid M_d(x)$ (Theorem 1.4 / Theorem 3.12, with the
  sharp coprimality condition $\gcd(\mathrm{cocore}(d), n) = 1$ required for the forward
  implication).
- `Papers.arxiv_2108_09333.necklaceOp_groupRing_eq_zero_of_X_pow_sub_one_dvd`: vanishing of
  $\varphi_d$ in $\mathbb{Z}[(\mathbb{Z}/n\mathbb{Z})^\times]$ when $\gcd(n, d) = 1$ and
  $x^n - 1 \mid M_d(x)$.

## Source correspondence
- Section 1.2 (``): `X_pow_sub_one_dvd_necklacePoly_iff`.
- Section 3.3 (``): `X_pow_sub_one_dvd_necklacePoly_iff`,
  `necklaceOp_groupRing_eq_zero_of_X_pow_sub_one_dvd`.

## Formalization notes
- Theorem 1.4 (``) and Theorem 3.12 (``) omit the
  hypothesis $\gcd(\mathrm{cocore}(d), n) = 1$ (equivalently, $d/\tilde{d}$ is squarefree): in the
  proof of Theorem 3.12, the projection of $S_d(x)$ onto the coprime-to-$n$ exponent subspace is
  $\mu(d/\tilde{d}) S_{\tilde{d}}(x)$, which vanishes identically rather than equaling
  $\pm S_{\tilde{d}}(x)$ whenever some prime $p$ satisfies $p^2 \mid d$ and $p \mid n$. For
  instance, at $d = 4$ and $n = 2$, $M_4(x) = \frac{1}{4}x^2(x^2 - 1)$ is divisible by $x^2 - 1$
  while $\{p \mid 4 : p \nmid 2\} = \emptyset$
  (`not_X_pow_sub_one_dvd_necklacePoly_iff_unconditional`).
  Adding `Nat.Coprime (cocore d) n` restores the exact equivalence under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

/-! ### Group-ring necklace operator and Dirichlet character criterion (Theorem 1.4 / 3.12) -/

/-- The `d`-th necklace operator `φ_d` projected into the group ring `R[(ℤ/nℤ)ˣ]` when
`Nat.Coprime d n`. -/
@[expose]
noncomputable def unitGroupNecklaceOp (R : Type*) [CommRing R] (n d : ℕ)
    (hdn : Nat.Coprime d n) : MonoidAlgebra R (ZMod n)ˣ :=
  ∑ e ∈ d.divisors.attach,
    MonoidAlgebra.single
      (ZMod.unitOfCoprime (d / e.1)
        (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2))))
      (ArithmeticFunction.moebius e.1 : R)

private lemma unitOfCoprime_mul_div {n d e : ℕ} (hdn : Nat.Coprime d n) (he : e ∣ d) :
    ZMod.unitOfCoprime d hdn *
      (ZMod.unitOfCoprime e (hdn.coprime_dvd_left he))⁻¹ =
    ZMod.unitOfCoprime (d / e) (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd he)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext
  simp [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, Nat.div_mul_cancel he]

private lemma dite_prop_left {α : Type*} {P : Prop} [Decidable P] {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by
  split_ifs; rfl

private lemma prod_one_sub_single_inv (R : Type*) [CommRing R] (n : ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Nat.Coprime p n) :
    ∏ p ∈ s.attach,
      (1 - MonoidAlgebra.single (ZMod.unitOfCoprime p.1 (hs p.1 p.2).2)⁻¹ (1 : R)) =
      ∑ t ∈ s.powerset.attach,
        MonoidAlgebra.single
          (ZMod.unitOfCoprime (∏ p ∈ t.1, p)
            (Nat.Coprime.prod_left fun p hp ↦ (hs p (Finset.mem_powerset.mp t.2 hp)).2))⁻¹
          ((-1 : R) ^ t.1.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hatt : (∅ : Finset ℕ).powerset.attach =
        {⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩} := by
      ext ⟨x, hx⟩
      rw [Finset.powerset_empty, Finset.mem_singleton] at hx
      subst hx
      exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finset.mem_attach _ _⟩
    rw [Finset.attach_empty, Finset.prod_empty, hatt, Finset.sum_singleton]
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, MonoidAlgebra.one_def]
    congr 2
    symm
    rw [inv_eq_one]
    ext
    simp [ZMod.coe_unitOfCoprime]
  | insert p s hp ih =>
    have hp_spec := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime ∧ Nat.Coprime q n :=
      fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hprod_ins :
        (∏ q ∈ (insert p s).attach,
          (1 - MonoidAlgebra.single (ZMod.unitOfCoprime q.1 (hs q.1 q.2).2)⁻¹ (1 : R))) =
        (1 - MonoidAlgebra.single (ZMod.unitOfCoprime p hp_spec.2)⁻¹ (1 : R)) *
          ∏ q ∈ s.attach,
            (1 - MonoidAlgebra.single (ZMod.unitOfCoprime q.1 (hs' q.1 q.2).2)⁻¹ (1 : R)) := by
      have h1 :
          (∏ q ∈ (insert p s).attach,
            (1 - MonoidAlgebra.single (ZMod.unitOfCoprime q.1 (hs q.1 q.2).2)⁻¹ (1 : R))) =
          ∏ q ∈ insert p s, if hq : q ∈ insert p s then
            1 - MonoidAlgebra.single (ZMod.unitOfCoprime q (hs q hq).2)⁻¹ (1 : R) else 1 := by
        rw [← Finset.prod_attach (insert p s) (fun q ↦ if hq : q ∈ insert p s then
          1 - MonoidAlgebra.single (ZMod.unitOfCoprime q (hs q hq).2)⁻¹ (1 : R) else 1)]
        exact Finset.prod_congr rfl fun q _ ↦ by rw [dite_prop_left q.2]
      have h2 :
          (∏ q ∈ s.attach,
            (1 - MonoidAlgebra.single (ZMod.unitOfCoprime q.1 (hs' q.1 q.2).2)⁻¹ (1 : R))) =
          ∏ q ∈ s, if hq : q ∈ s then
            1 - MonoidAlgebra.single (ZMod.unitOfCoprime q (hs' q hq).2)⁻¹ (1 : R) else 1 := by
        rw [← Finset.prod_attach s (fun q ↦ if hq : q ∈ s then
          1 - MonoidAlgebra.single (ZMod.unitOfCoprime q (hs' q hq).2)⁻¹ (1 : R) else 1)]
        exact Finset.prod_congr rfl fun q _ ↦ by rw [dite_prop_left q.2]
      rw [h1, h2, Finset.prod_insert hp, dite_prop_left (Finset.mem_insert_self p s)]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [dite_prop_left hq, dite_prop_left (Finset.mem_insert_of_mem hq)]
    rw [hprod_ins, ih hs', sub_mul, one_mul]
    have hsum1 :
        (∑ t ∈ (insert p s).powerset.attach,
          MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t.1, q)
            (Nat.Coprime.prod_left fun q hq ↦ (hs q (Finset.mem_powerset.mp t.2 hq)).2))⁻¹
            ((-1 : R) ^ t.1.card)) =
        ∑ t ∈ (insert p s).powerset,
          if ht : t ⊆ insert p s then MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t, q)
            (Nat.Coprime.prod_left fun q hq ↦ (hs q (ht hq)).2))⁻¹ ((-1 : R) ^ t.card)
          else 0 := by
      rw [← Finset.sum_attach (insert p s).powerset (fun t ↦
        if ht : t ⊆ insert p s then MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t, q)
          (Nat.Coprime.prod_left fun q hq ↦ (hs q (ht hq)).2))⁻¹ ((-1 : R) ^ t.card)
        else 0)]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [dite_prop_left (Finset.mem_powerset.mp t.2)]
    have hsum2 :
        (∑ t ∈ s.powerset.attach,
          MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t.1, q)
            (Nat.Coprime.prod_left fun q hq ↦ (hs' q (Finset.mem_powerset.mp t.2 hq)).2))⁻¹
            ((-1 : R) ^ t.1.card)) =
        ∑ t ∈ s.powerset,
          if ht : t ⊆ s then MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t, q)
            (Nat.Coprime.prod_left fun q hq ↦ (hs' q (ht hq)).2))⁻¹ ((-1 : R) ^ t.card)
          else 0 := by
      rw [← Finset.sum_attach s.powerset (fun t ↦
        if ht : t ⊆ s then MonoidAlgebra.single (ZMod.unitOfCoprime (∏ q ∈ t, q)
          (Nat.Coprime.prod_left fun q hq ↦ (hs' q (ht hq)).2))⁻¹ ((-1 : R) ^ t.card)
        else 0)]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [dite_prop_left (Finset.mem_powerset.mp t.2)]
    rw [hsum1, hsum2, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact Finset.notMem_of_mem_powerset_of_notMem ht1 hp (Finset.mem_insert_self p u)),
      Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 : p ∉ u₁ := Finset.notMem_of_mem_powerset_of_notMem hu₁ hp
        have h2 : p ∉ u₂ := Finset.notMem_of_mem_powerset_of_notMem hu₂ hp
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congr_arg (fun x : Finset ℕ ↦ x.erase p) heq)]
    rw [sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : t ⊆ s := Finset.mem_powerset.mp ht
      rw [dite_prop_left ht', dite_prop_left (ht'.trans (Finset.subset_insert p s))]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' : t ⊆ s := Finset.mem_powerset.mp ht
      have hpt : p ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht hp
      rw [dite_prop_left ht',
        dite_prop_left (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self p s,
          ht'.trans (Finset.subset_insert p s)⟩),
        MonoidAlgebra.single_mul_single, one_mul, Finset.card_insert_of_notMem hpt,
        pow_succ, mul_neg_one, MonoidAlgebra.single_neg]
      congr 2
      rw [← mul_inv, inv_inj]
      ext
      simp [ZMod.coe_unitOfCoprime, Finset.prod_insert hpt, mul_comm]

private lemma prod_primes_spec {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) ∧
      (∏ p ∈ s, p).primeFactors = s ∧
      ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime := hs p (Finset.mem_insert_self p s)
    obtain ⟨hsf, hpf, hmob⟩ := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_prime (hs q (Finset.mem_insert_of_mem hq))).mpr (fun h ↦ hp (h ▸ hq))
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, hsf⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hp_prime.ne_zero (Finset.prod_ne_zero_iff.mpr
        fun q hq ↦ (hs q (Finset.mem_insert_of_mem hq)).ne_zero),
        hp_prime.primeFactors, hpf, Finset.insert_eq]
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp_prime, hmob, pow_succ']

private lemma prod_subset_primeFactors_dvd {d : ℕ} {t : Finset ℕ} (ht : t ⊆ d.primeFactors) :
    ∏ p ∈ t, p ∣ d := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (ht (Finset.mem_insert_self p t))
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_prime
        (Nat.prime_of_mem_primeFactors (ht (Finset.mem_insert_of_mem hq)))).mpr
        (fun h ↦ hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors (ht (Finset.mem_insert_self p t)))
      (ih fun q hq ↦ ht (Finset.mem_insert_of_mem hq))

/-- Product factorization `φ_{\tilde{d}} = [\tilde{d}] ∏_{p ∣ \tilde{d}} (1 - [p]⁻¹)` in
`R[(ℤ/nℤ)ˣ]` when `1 ≤ \tilde{d}` and `Nat.Coprime \tilde{d} n`. -/
theorem unitGroupNecklaceOp_eq_mul_prod (R : Type*) [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : Nat.Coprime d n) :
    unitGroupNecklaceOp R n d hdn =
      MonoidAlgebra.single (ZMod.unitOfCoprime d hdn) 1 *
        ∏ p ∈ d.primeFactors.attach,
          (1 - MonoidAlgebra.single
            (ZMod.unitOfCoprime p.1
              (hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2)))⁻¹ (1 : R)) := by
  classical
  rw [prod_one_sub_single_inv R n d.primeFactors
    (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
      hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩), Finset.mul_sum]
  unfold unitGroupNecklaceOp
  have hlhs_att :
      (∑ e ∈ d.divisors.attach,
        MonoidAlgebra.single (ZMod.unitOfCoprime (d / e.1)
          (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2))))
          (ArithmeticFunction.moebius e.1 : R)) =
      ∑ e ∈ d.divisors,
        if he : e ∣ d then MonoidAlgebra.single (ZMod.unitOfCoprime (d / e)
          (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd he))) (ArithmeticFunction.moebius e : R)
        else 0 := by
    rw [← Finset.sum_attach d.divisors (fun e ↦
      if he : e ∣ d then MonoidAlgebra.single (ZMod.unitOfCoprime (d / e)
        (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd he))) (ArithmeticFunction.moebius e : R)
      else 0)]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [dite_prop_left (Nat.dvd_of_mem_divisors e.2)]
  have hrhs_att :
      (∑ i ∈ d.primeFactors.powerset.attach,
        MonoidAlgebra.single (ZMod.unitOfCoprime d hdn) 1 *
          MonoidAlgebra.single (ZMod.unitOfCoprime (∏ p ∈ i.1, p)
            (Nat.Coprime.prod_left fun p hp ↦
              hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors
                (Finset.mem_powerset.mp i.2 hp))))⁻¹ ((-1 : R) ^ i.1.card)) =
      ∑ i ∈ d.primeFactors.powerset,
        if hi : i ⊆ d.primeFactors then MonoidAlgebra.single (ZMod.unitOfCoprime d hdn) 1 *
          MonoidAlgebra.single (ZMod.unitOfCoprime (∏ p ∈ i, p)
            (Nat.Coprime.prod_left fun p hp ↦
              hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (hi hp))))⁻¹ ((-1 : R) ^ i.card)
        else 0 := by
    rw [← Finset.sum_attach d.primeFactors.powerset (fun i ↦
      if hi : i ⊆ d.primeFactors then MonoidAlgebra.single (ZMod.unitOfCoprime d hdn) 1 *
        MonoidAlgebra.single (ZMod.unitOfCoprime (∏ p ∈ i, p)
          (Nat.Coprime.prod_left fun p hp ↦
            hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (hi hp))))⁻¹ ((-1 : R) ^ i.card)
      else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_prop_left (Finset.mem_powerset.mp i.2)]
  rw [hlhs_att, hrhs_att]
  have hsplit : ∑ e ∈ d.divisors,
      (if he : e ∣ d then
        MonoidAlgebra.single (ZMod.unitOfCoprime (d / e)
          (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd he)))
          (ArithmeticFunction.moebius e : R) else 0) =
      ∑ e ∈ d.divisors with Squarefree e,
        (if he : e ∣ d then
          MonoidAlgebra.single (ZMod.unitOfCoprime (d / e)
            (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd he)))
            (ArithmeticFunction.moebius e : R) else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    rw [Finset.mem_filter, not_and] at hnot
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnot he)]; simp
  rw [hsplit]
  symm
  refine Finset.sum_nbij (fun t : Finset ℕ ↦ ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have ht_sub : t ⊆ d.primeFactors := Finset.mem_powerset.mp ht
    obtain ⟨hsf, _, _⟩ := prod_primes_spec fun p hp ↦ Nat.prime_of_mem_primeFactors (ht_sub hp)
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨prod_subset_primeFactors_dvd ht_sub, by omega⟩, hsf⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    obtain ⟨_, hpf₁, _⟩ := prod_primes_spec fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₁ hp)
    obtain ⟨_, hpf₂, _⟩ := prod_primes_spec fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₂ hp)
    rw [← hpf₁, ← hpf₂, heq]
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hed, hd0⟩, hsf⟩ := he
    exact ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hed hd0),
      Nat.prod_primeFactors_of_squarefree hsf⟩
  · intro t ht
    have ht_sub := Finset.mem_powerset.mp ht
    obtain ⟨_, _, hmob⟩ := prod_primes_spec fun p hp ↦ Nat.prime_of_mem_primeFactors (ht_sub hp)
    have hdvd : ∏ p ∈ t, p ∣ d := prod_subset_primeFactors_dvd ht_sub
    rw [dite_prop_left ht_sub, dite_prop_left hdvd, MonoidAlgebra.single_mul_single, one_mul, hmob,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    exact unitOfCoprime_mul_div hdn hdvd

private lemma complex_hasEnoughRootsOfUnity (k : ℕ) [NeZero k] : HasEnoughRootsOfUnity ℂ k :=
  ⟨⟨_, Complex.isPrimitiveRoot_exp k NeZero.out⟩, rootsOfUnity.isCyclic ℂ k⟩

/-- Extension of a complex Dirichlet character `χ` modulo `n` to a `ℂ`-algebra homomorphism
`ℂ[(ℤ/nℤ)ˣ] →ₐ[ℂ] ℂ`. -/
@[expose]
noncomputable def charEvalGroupRing (n : ℕ) (χ : DirichletCharacter ℂ n) :
    MonoidAlgebra ℂ (ZMod n)ˣ →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (ZMod n)ˣ ((Units.coeHom ℂ).comp χ.toUnitHom)

@[simp]
lemma charEvalGroupRing_single (n : ℕ) (χ : DirichletCharacter ℂ n)
    (u : (ZMod n)ˣ) (c : ℂ) :
    charEvalGroupRing n χ (MonoidAlgebra.single u c) = c * χ (u : ZMod n) := by
  simp [charEvalGroupRing, smul_eq_mul]

private lemma groupRing_eq_zero_of_forall_charEval_eq_zero {n : ℕ} (hn : 1 ≤ n) [NeZero n]
    (α : MonoidAlgebra ℂ (ZMod n)ˣ)
    (h : ∀ χ : DirichletCharacter ℂ n, charEvalGroupRing n χ α = 0) :
    α = 0 := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ) :=
    complex_hasEnoughRootsOfUnity _
  ext u
  have hsum0 : ∑ χ : DirichletCharacter ℂ n,
      χ (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * charEvalGroupRing n χ α = 0 := by
    simp [h]
  have hswap : (∑ χ : DirichletCharacter ℂ n,
      χ (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * charEvalGroupRing n χ α) =
      α.coeff u * (n.totient : ℂ) := by
    have hα : α = α.coeff.sum fun v c ↦ MonoidAlgebra.single v c := by
      ext v
      rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
      exact DFunLike.congr_fun (Finsupp.sum_single α.coeff).symm v
    conv_lhs =>
      rw [hα]
      simp only [map_finsuppSum, Finsupp.sum, map_sum, charEvalGroupRing_single, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v ∈ α.coeff.support,
        (∑ χ : DirichletCharacter ℂ n,
          χ (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * (α.coeff v * χ (v : ZMod n))) =
        if v = u then α.coeff u * (n.totient : ℂ) else 0 := by
      intro v _
      have hpull : (∑ χ : DirichletCharacter ℂ n,
          χ (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * (α.coeff v * χ (v : ZMod n))) =
          α.coeff v * ∑ χ : DirichletCharacter ℂ n,
            χ ((u : ZMod n)⁻¹) * χ (v : ZMod n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        have hinv : (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) = (u : ZMod n)⁻¹ := by simp
        rw [hinv, mul_left_comm]
      rw [hpull, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod n)]
      by_cases hvu : v = u
      · subst hvu; simp
      · have hne : (u : ZMod n) ≠ (v : ZMod n) := fun h ↦ hvu (Units.ext h.symm)
        simp [hvu, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    split_ifs with hu
    · rfl
    · rw [Finsupp.notMem_support_iff.mp hu, zero_mul]
  rw [hswap] at hsum0
  have htot : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  exact (mul_eq_zero.mp hsum0).resolve_right htot

lemma unitGroupNecklaceOp_complex_eq_zero_iff {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) [NeZero n]
    (hdn : Nat.Coprime d n) :
    unitGroupNecklaceOp ℂ n d hdn = 0 ↔
      ∀ χ : DirichletCharacter ℂ n, ∃ p ∈ d.primeFactors, χ (p : ZMod n) = 1 := by
  refine ⟨fun h0 χ ↦ ?_, fun hall ↦ groupRing_eq_zero_of_forall_charEval_eq_zero hn _ fun χ ↦ ?_⟩
  · have heval := congr_arg (charEvalGroupRing n χ) h0
    rw [map_zero, unitGroupNecklaceOp_eq_mul_prod ℂ hd hdn, map_mul, map_prod,
      charEvalGroupRing_single, one_mul] at heval
    have hunit_ne : χ ((ZMod.unitOfCoprime d hdn : (ZMod n)ˣ) : ZMod n) ≠ 0 :=
      (χ.toUnitHom (ZMod.unitOfCoprime d hdn)).isUnit.ne_zero
    rw [mul_eq_zero, Finset.prod_eq_zero_iff] at heval
    rcases heval with hzero | ⟨⟨p, hp⟩, _, hp0⟩
    · exact absurd hzero hunit_ne
    · simp only [map_sub, map_one, charEvalGroupRing_single, one_mul, sub_eq_zero] at hp0
      have hcop_p := hdn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      have hinv : χ (((ZMod.unitOfCoprime p hcop_p)⁻¹ : (ZMod n)ˣ) : ZMod n) *
          χ ((ZMod.unitOfCoprime p hcop_p : (ZMod n)ˣ) : ZMod n) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [hp0.symm, one_mul, ZMod.coe_unitOfCoprime] at hinv
      exact ⟨p, hp, hinv⟩
  · obtain ⟨p, hp, hχp⟩ := hall χ
    rw [unitGroupNecklaceOp_eq_mul_prod ℂ hd hdn, map_mul, map_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_attach _ ⟨p, hp⟩) ?_)
    simp [hχp]

/-! ### Embedding `ℤ[(ℤ/nℤ)ˣ]` into `ℤΨ_{0,n}` and Theorem 1.4 / Theorem 3.12 -/

/-- Canonical injective monoid homomorphism `(ℤ/nℤ)ˣ →* QuotNecklaceMonoid 0 n`. -/
@[expose]
def unitToQuotNecklaceMonoid (n : ℕ) : (ZMod n)ˣ →* QuotNecklaceMonoid 0 n where
  toFun u := toQuotNecklaceMonoid 0 n u.val.val
  map_one' := by
    apply (cyclicTailMulCon 0 n).eq.mpr
    refine Or.inr ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [Nat.ModEq, Units.val_one, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_mod]
  map_mul' u v := by
    apply (cyclicTailMulCon 0 n).eq.mpr
    refine Or.inr ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [Nat.ModEq, Units.val_mul, ZMod.val_mul]
    exact Nat.mod_modEq _ _

lemma unitToQuotNecklaceMonoid_injective (n : ℕ) [NeZero n] :
    Function.Injective (unitToQuotNecklaceMonoid n) := by
  intro u v h
  have hrel : cyclicTailRel 0 n u.val.val v.val.val := (cyclicTailMulCon 0 n).eq.mp h
  ext
  rcases hrel with heq | ⟨_, _, hmod⟩
  · exact ZMod.val_injective n heq
  · rw [Nat.ModEq, Nat.mod_eq_of_lt u.val.val_lt, Nat.mod_eq_of_lt v.val.val_lt] at hmod
    exact ZMod.val_injective n hmod

lemma unitToQuotNecklaceMonoid_unitOfCoprime (n k : ℕ) (hk : Nat.Coprime k n) :
    unitToQuotNecklaceMonoid n (ZMod.unitOfCoprime k hk) = toQuotNecklaceMonoid 0 n k := by
  apply (cyclicTailMulCon 0 n).eq.mpr
  refine Or.inr ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact Nat.mod_modEq k n

lemma mapDomain_unitGroupNecklaceOp_int {n d : ℕ} (hdn : Nat.Coprime d n) :
    MonoidAlgebra.mapDomainRingHom ℤ (unitToQuotNecklaceMonoid n)
      (unitGroupNecklaceOp ℤ n d hdn) =
      toQuotNecklaceRing ℤ 0 n (necklaceOp d) := by
  unfold unitGroupNecklaceOp
  change MonoidAlgebra.mapDomainRingHom ℤ (unitToQuotNecklaceMonoid n)
    (∑ e ∈ d.divisors.attach,
      MonoidAlgebra.single (ZMod.unitOfCoprime (d / e.1)
        (hdn.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2))))
        (ArithmeticFunction.moebius e.1)) =
    MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 n)
      (∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e))
  rw [map_sum, map_sum,
    ← Finset.sum_attach d.divisors (fun e ↦
      (MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 n))
        (MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e)))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change MonoidAlgebra.mapDomain (unitToQuotNecklaceMonoid n)
    (MonoidAlgebra.single _ _) = MonoidAlgebra.mapDomain (toQuotNecklaceMonoid 0 n)
    (MonoidAlgebra.single _ _)
  simp only [MonoidAlgebra.mapDomain_single, unitToQuotNecklaceMonoid_unitOfCoprime]

lemma unitGroupNecklaceOp_int_eq_zero_iff_toQuot {n d : ℕ} [NeZero n] (hdn : Nat.Coprime d n) :
    unitGroupNecklaceOp ℤ n d hdn = 0 ↔ toQuotNecklaceRing ℤ 0 n (necklaceOp d) = 0 := by
  rw [← mapDomain_unitGroupNecklaceOp_int hdn]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦
    MonoidAlgebra.mapDomain_injective (unitToQuotNecklaceMonoid_injective n)
      (h.trans (map_zero (MonoidAlgebra.mapDomainRingHom ℤ (unitToQuotNecklaceMonoid n))).symm)⟩

lemma unitGroupNecklaceOp_complex_eq_zero_iff_int {n d : ℕ} (hdn : Nat.Coprime d n) :
    unitGroupNecklaceOp ℂ n d hdn = 0 ↔ unitGroupNecklaceOp ℤ n d hdn = 0 := by
  have hmap : unitGroupNecklaceOp ℂ n d hdn =
      MonoidAlgebra.mapRingHom (ZMod n)ˣ (Int.castRingHom ℂ)
        (unitGroupNecklaceOp ℤ n d hdn) := by
    unfold unitGroupNecklaceOp
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp
  rw [hmap]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext u
  have hu := congr_arg (fun f : MonoidAlgebra ℂ (ZMod n)ˣ ↦ f.coeff u) h
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero] at hu
  exact Int.cast_eq_zero.mp hu

lemma toQuotNecklaceRing_zero_eq_zero_iff_dvd_necklacePoly {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    toQuotNecklaceRing ℤ 0 n (necklaceOp d) = 0 ↔
      (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d := by
  refine ⟨fun h0 ↦ ?_, fun hdvd ↦ necklaceOp_quot_eq_zero hn hd (Nat.zero_le _) hdvd⟩
  let φ_rat : NecklaceRing ℚ :=
    MonoidAlgebra.mapRingHom ℕ (Int.castRingHom ℚ) (necklaceOp d)
  have hrat0 : toQuotNecklaceRing ℚ 0 n φ_rat = 0 := by
    rw [toQuotNecklaceRing_mapRingHom, h0, map_zero]
  have hpoly0 := congr_arg (quotNecklaceToQuotPolyLinear 0 n) hrat0
  rw [map_zero] at hpoly0
  change quotPolyAction 0 n (toQuotNecklaceRing ℚ 0 n φ_rat)
    (Ideal.Quotient.mk _ Polynomial.X) = 0 at hpoly0
  rw [quotPolyAction_mk, polyNecklaceAction_necklaceOp_X,
    ← C_mul_necklacePoly hd, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hpoly0
  simp only [zero_add, pow_zero] at hpoly0
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have hC : Polynomial.C ((d : ℚ)⁻¹) *
      (Polynomial.C (d : ℚ) * necklacePoly d) = necklacePoly d := by
    rw [← mul_assoc (Polynomial.C ((d : ℚ)⁻¹)), ← Polynomial.C_mul, inv_mul_cancel₀ hd_ne,
      Polynomial.C_1, one_mul]
  rw [← hC]
  exact dvd_mul_of_dvd_right hpoly0 _

/-- Sufficient direction of Theorem 1.4 / Theorem 3.12 (unconditional on `cocore d`): if every
Dirichlet character modulo `n` vanishes at `1` on at least one prime `p ∣ d` with `¬ p ∣ n`, then
`X ^ n - 1` divides `necklacePoly d` in `ℚ[X]`. -/
theorem X_pow_sub_one_dvd_necklacePoly_of_forall_char {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    [NeZero n]
    (hchar : ∀ χ : DirichletCharacter ℂ n, ∃ p ∈ d.primeFactors, ¬ p ∣ n ∧ χ (p : ZMod n) = 1) :
    (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d := by
  rw [← toQuotNecklaceRing_zero_eq_zero_iff_dvd_necklacePoly hn hd]
  have hdt_pos : 1 ≤ coprimePart d n := coprimePart_pos d n
  have hdt_cop : Nat.Coprime (coprimePart d n) n := coprime_coprimePart d n
  have hchar_dt : ∀ χ : DirichletCharacter ℂ n,
      ∃ p ∈ (coprimePart d n).primeFactors, χ (p : ZMod n) = 1 := by
    intro χ
    obtain ⟨p, hp, hpn, hχp⟩ := hchar χ
    rw [primeFactors_coprimePart hd n]
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpn⟩, hχp⟩
  have hdt_zero : toQuotNecklaceRing ℤ 0 n (necklaceOp (coprimePart d n)) = 0 :=
    (unitGroupNecklaceOp_int_eq_zero_iff_toQuot hdt_cop).mp
      ((unitGroupNecklaceOp_complex_eq_zero_iff_int hdt_cop).mp
        ((unitGroupNecklaceOp_complex_eq_zero_iff hn hdt_pos hdt_cop).mpr hchar_dt))
  rw [← coprimePart_mul_nonCoprimePart hd n,
    necklaceOp_mul_of_coprime (coprime_coprimePart_nonCoprimePart d n), map_mul, hdt_zero, zero_mul]

private lemma finsupp_finset_sum_apply {ι G M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → G →₀ M) (a : G) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Theorem 1.4 (``) and Theorem 3.12 (``):
for `1 ≤ d`, `1 ≤ n`, and `Nat.Coprime (cocore d) n` (i.e. `d / coprimePart d n` is squarefree),
`X ^ n - 1` divides `necklacePoly d` in `ℚ[X]` if and only if every Dirichlet character modulo `n`
evaluates to `1` on at least one prime `p ∣ d` with `¬ p ∣ n`. -/
theorem X_pow_sub_one_dvd_necklacePoly_iff {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) [NeZero n]
    (hcop : Nat.Coprime (cocore d) n) :
    (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d ↔
      ∀ χ : DirichletCharacter ℂ n, ∃ p ∈ d.primeFactors, ¬ p ∣ n ∧ χ (p : ZMod n) = 1 := by
  classical
  refine ⟨fun hdvd ↦ ?_, X_pow_sub_one_dvd_necklacePoly_of_forall_char hd hn⟩
  have h0 : toQuotNecklaceRing ℤ 0 n (necklaceOp d) = 0 :=
    (toQuotNecklaceRing_zero_eq_zero_iff_dvd_necklacePoly hn hd).mpr hdvd
  let m := nonCoprimePart d n
  let dtilde := coprimePart d n
  have hm_pos : 1 ≤ m := nonCoprimePart_pos d n
  have hdt_pos : 1 ≤ dtilde := coprimePart_pos d n
  have hdt_cop : Nat.Coprime dtilde n := coprime_coprimePart d n
  have hsplit : dtilde * m = d := coprimePart_mul_nonCoprimePart hd n
  have hsf_m : Squarefree m := (squarefree_nonCoprimePart_iff_coprime_cocore hd).mpr hcop
  have hmob_m : ArithmeticFunction.moebius m ≠ 0 :=
    ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsf_m
  have hdt_int0 : unitGroupNecklaceOp ℤ n dtilde hdt_cop = 0 := by
    ext u
    have hcoeff0 : (toQuotNecklaceRing ℤ 0 n (necklaceOp d)).coeff
        (unitToQuotNecklaceMonoid n u) = 0 := by
      simp [h0]
    have hcoeff_sum :
        (toQuotNecklaceRing ℤ 0 n (necklaceOp d)).coeff (unitToQuotNecklaceMonoid n u) =
        ∑ e ∈ d.divisors with toQuotNecklaceMonoid 0 n (d / e) = unitToQuotNecklaceMonoid n u,
          ArithmeticFunction.moebius e := by
      change ((MonoidAlgebra.mapDomainRingHom ℤ (toQuotNecklaceMonoid 0 n))
        (∑ x ∈ d.divisors, MonoidAlgebra.single (d / x) (ArithmeticFunction.moebius x))).coeff
          (unitToQuotNecklaceMonoid n u) = _
      rw [map_sum, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
      change (∑ x ∈ d.divisors, (MonoidAlgebra.mapDomain (toQuotNecklaceMonoid 0 n)
        (MonoidAlgebra.single (d / x) (ArithmeticFunction.moebius x))).coeff
        (unitToQuotNecklaceMonoid n u)) = _
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs with h <;> simp [h]
    have hcoeff_dt :
        (unitGroupNecklaceOp ℤ n dtilde hdt_cop).coeff u =
        ∑ f ∈ dtilde.divisors with
          toQuotNecklaceMonoid 0 n (dtilde / f) = unitToQuotNecklaceMonoid n u,
          ArithmeticFunction.moebius f := by
      unfold unitGroupNecklaceOp
      simp only [Int.cast_id]
      rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply, Finset.sum_filter,
        ← Finset.sum_attach dtilde.divisors (fun f ↦
          if toQuotNecklaceMonoid 0 n (dtilde / f) = unitToQuotNecklaceMonoid n u then
            ArithmeticFunction.moebius f else 0)]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hiff : ZMod.unitOfCoprime (dtilde / f.1)
          (hdt_cop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors f.2))) = u ↔
          toQuotNecklaceMonoid 0 n (dtilde / f.1) = unitToQuotNecklaceMonoid n u := by
        rw [← (unitToQuotNecklaceMonoid_injective n).eq_iff,
          unitToQuotNecklaceMonoid_unitOfCoprime]
      by_cases h1 : ZMod.unitOfCoprime (dtilde / f.1)
          (hdt_cop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors f.2))) = u
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    have hbij :
        (∑ e ∈ d.divisors with toQuotNecklaceMonoid 0 n (d / e) = unitToQuotNecklaceMonoid n u,
          ArithmeticFunction.moebius e) =
        ArithmeticFunction.moebius m *
          (∑ f ∈ dtilde.divisors with
            toQuotNecklaceMonoid 0 n (dtilde / f) = unitToQuotNecklaceMonoid n u,
            ArithmeticFunction.moebius f) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun f ↦ m * f) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, Nat.mem_divisors] at hf ⊢
        obtain ⟨⟨hfd, _⟩, hquot⟩ := hf
        have hdiv : d / (m * f) = dtilde / f := by
          rw [← hsplit, mul_comm dtilde m, Nat.mul_div_mul_left _ _ (by omega)]
        refine ⟨⟨?_, by omega⟩, hdiv ▸ hquot⟩
        calc m * f ∣ m * dtilde := mul_dvd_mul_left m hfd
          _ = d := by rw [mul_comm, hsplit]
      · intro f₁ _ f₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (by omega) heq
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
        obtain ⟨⟨hed, _⟩, hquot⟩ := he
        have hcop_de : Nat.Coprime (d / e) n := by
          have hu_cop : Nat.Coprime u.val.val n :=
            (ZMod.isUnit_iff_coprime u.val.val n).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
          have hrel : cyclicTailRel 0 n (d / e) u.val.val :=
            (cyclicTailMulCon 0 n).eq.mp hquot
          rcases hrel with hval | ⟨_, _, hmod⟩
          · rwa [hval]
          · rwa [Nat.Coprime, Nat.ModEq.gcd_eq hmod]
        obtain ⟨f, rfl⟩ := (coprime_div_iff_nonCoprimePart_dvd hd hed).mp hcop_de
        have hfd : f ∣ dtilde := by
          have : m * f ∣ m * dtilde := by rwa [mul_comm m dtilde, hsplit]
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
        have hdiv : d / (m * f) = dtilde / f := by
          rw [← hsplit, mul_comm dtilde m, Nat.mul_div_mul_left _ _ (by omega)]
        refine ⟨f, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfd, by omega⟩, hdiv ▸ hquot⟩, rfl⟩
      · intro f hf
        rw [Finset.mem_filter, Nat.mem_divisors] at hf
        have hcop_mf : Nat.Coprime m f :=
          (coprime_coprimePart_nonCoprimePart d n).symm.coprime_dvd_right hf.1.1
        exact (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mf).symm
    rw [hcoeff_sum, hbij, ← hcoeff_dt, mul_eq_zero] at hcoeff0
    exact hcoeff0.resolve_left hmob_m
  have hchar_dt := (unitGroupNecklaceOp_complex_eq_zero_iff hn hdt_pos hdt_cop).mp
    ((unitGroupNecklaceOp_complex_eq_zero_iff_int hdt_cop).mpr hdt_int0)
  intro χ
  obtain ⟨p, hp, hχp⟩ := hchar_dt χ
  rw [primeFactors_coprimePart hd n, Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2, hχp⟩

/-- Hyperplane-union formulation of Theorem 1.4 / Theorem 3.12:
`X ^ n - 1 ∣ M_d(X)` iff `\hat{𝒰}_n ⊆ ⋃_{p ∣ d, p ∤ n} ℋ_p` (under `gcd(cocore(d), n) = 1`). -/
theorem X_pow_sub_one_dvd_necklacePoly_iff_subset_iUnion {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    [NeZero n] (hcop : Nat.Coprime (cocore d) n) :
    (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d ↔
      (Set.univ : Set (DirichletCharacter ℂ n)) ⊆
        ⋃ p ∈ d.primeFactors.filter (fun p ↦ ¬ p ∣ n), dirichletHyperplaneNat n p := by
  rw [X_pow_sub_one_dvd_necklacePoly_iff hd hn hcop]
  simp only [Set.subset_def, Set.mem_univ, Set.mem_iUnion, Finset.mem_filter,
    mem_dirichletHyperplaneNat_iff, forall_true_left, exists_prop, and_assoc]

/-- Counterexample showing why `Nat.Coprime (cocore d) n` is necessary for the forward implication
in Theorem 1.4 / Theorem 3.12: for `d = 4` and `n = 2`, `X ^ 2 - 1` divides
`M_4(X) = (1/4) X^2 (X^2 - 1)`, yet `{p ∈ (4).primeFactors | ¬ p ∣ 2} = ∅`. -/
theorem not_X_pow_sub_one_dvd_necklacePoly_iff_unconditional :
    ¬ ((Polynomial.X ^ 2 - 1 : ℚ[X]) ∣ necklacePoly 4 ↔
      ∀ χ : DirichletCharacter ℂ 2, ∃ p ∈ (4 : ℕ).primeFactors, ¬ p ∣ 2 ∧ χ (p : ZMod 2) = 1) := by
  have hdvd : (Polynomial.X ^ 2 - 1 : ℚ[X]) ∣ necklacePoly 4 := by
    have hpoly : necklacePoly 4 =
        Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) := by
      have hmul14 : (1 / 4 : ℚ) * ((4 : ℕ) : ℚ) = 1 :=
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by decide))
      calc necklacePoly 4
          = Polynomial.C (1 / 4 : ℚ) * (Polynomial.C ((4 : ℕ) : ℚ) * necklacePoly 4) := by
            rw [← mul_assoc, ← Polynomial.C_mul, hmul14, Polynomial.C_1, one_mul]
        _ = Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) := by
            rw [C_mul_necklacePoly (by decide : 1 ≤ 4), show (4 : ℕ).divisors = {1, 2, 4} by decide]
            simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
              Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
              ArithmeticFunction.moebius_apply_prime Nat.prime_two,
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide : ¬ Squarefree 4)]
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Int.cast_neg,
              Int.cast_zero, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_0, one_mul, neg_mul,
              zero_mul, add_zero, Nat.reduceDiv, mul_assoc]
            congr 1
            rw [mul_sub, mul_one, ← pow_add, show (2 : ℕ) + 2 = 4 from rfl, sub_eq_add_neg]
    rw [hpoly]; exact dvd_mul_left _ _
  intro hiff
  obtain ⟨p, hp, hpn, _⟩ := (hiff.mp hdvd) 1
  have hp2 : p = 2 := by
    have hpf4 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
        Nat.prime_two.primeFactors]
    exact Finset.mem_singleton.mp (hpf4 ▸ hp)
  subst hp2; exact hpn (dvd_refl 2)

/-- Vanishing in the group ring `ℤ[(ℤ/nℤ)ˣ]` when `1 ≤ d`, `1 ≤ n`, `Nat.Coprime n d`, and
`X ^ n - 1 ∣ M_d(X)` in `ℚ[X]`. -/
theorem necklaceOp_groupRing_eq_zero_of_X_pow_sub_one_dvd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    [NeZero n] (hn_d : Nat.Coprime n d)
    (hdvd : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    ∑ e ∈ d.divisors.attach,
      (ArithmeticFunction.moebius e.1 : ℤ) •
        MonoidAlgebra.single
          (ZMod.unitOfCoprime (d / e.1)
            (hn_d.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors e.2))))
          (1 : ℤ) = 0 := by
  have hgrp0 : unitGroupNecklaceOp ℤ n d hn_d.symm = 0 :=
    (unitGroupNecklaceOp_int_eq_zero_iff_toQuot hn_d.symm).mpr
      (necklaceOp_quot_eq_zero hn hd (Nat.zero_le _) hdvd)
  rw [← hgrp0]; unfold unitGroupNecklaceOp
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MonoidAlgebra.smul_single, zsmul_eq_mul, mul_one, Int.cast_id]

end Papers.arxiv_2108_09333
