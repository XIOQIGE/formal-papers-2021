module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.MaximalCriterion

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Maximal Ideal Extensions and Unique Maximal Over-Ideals in $\mathfrak{A}$

This module formalizes coprime splitting and the maximal-extension results for prime ideals
containing an integer-nonvanishing function in $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`), corresponding to Theorem 3.7 (``,
`main.tex:226-229`) and Corollary 3.8 (`main.tex:251-253`) of Béchir Amri, *On the structure of
the ring of integer-valued entire functions* (`arXiv:2110.12872`):

1. **Coprime splitting (`exists_split_coprime_of_forall_int_ne_zero`)**: factoring a function $g$
   nonvanishing on $\mathbb{Z}$ as $g = h \cdot r$ relative to any $u \in \mathfrak{A}$ so that
   $\Pi(h) \subseteq \Pi(u)$ and $\mathrm{IsCoprime}(r, u)$.
2. **Adjoining an element with $m(f) = 1$ (Theorem 3.7)**: counterexample
   `not_isMaximal_sup_span_singleton` (for $P = M_{0,2}$ and $f = 3$) and the repaired theorem
   `isMaximal_sup_span_singleton_of_ne_top` under the properness assumption $(P, f) \neq
   \mathfrak{A}$.
3. **Unique maximal over-ideal (Corollary 3.8)**:
   `existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.exists_split_coprime_of_forall_int_ne_zero`
* `IntValuedEntire.not_isMaximal_sup_span_singleton`
* `IntValuedEntire.isMaximal_sup_span_singleton_of_ne_top`
* `IntValuedEntire.existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero`

## Source correspondence

Corresponds to Section 3 (`main.tex:226-259`) of `arXiv:2110.12872`:
* Theorem 3.7 (``, `main.tex:226-229`):
  `IntValuedEntire.not_isMaximal_sup_span_singleton`,
  `IntValuedEntire.isMaximal_sup_span_singleton_of_ne_top`.
* Corollary 3.8 (`main.tex:251-253`):
  `IntValuedEntire.existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero`.

## Formalization Notes

* Theorem 3.7 (``, `main.tex:226-229`) omits the properness hypothesis $(P, f) \neq
  \mathfrak{A}$. Witness `IntValuedEntire.not_isMaximal_sup_span_singleton` refutes the unguarded
  claim with $P = M_{0,2}$ and $f = 3$; `IntValuedEntire.isMaximal_sup_span_singleton_of_ne_top`
  proves the repaired version.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section ExtensionsAndUniqueMaximal

private lemma finset_prod_prime_pow_dvd (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (e : ℕ → ℕ) (m : ℕ) (hd : ∀ p ∈ s, p ^ e p ∣ m) : ∏ p ∈ s, p ^ e p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha_p : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) :=
      Nat.Coprime.prod_right fun p hp ↦
        ((Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp))).mpr
          (fun h ↦ has (h ▸ hp))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hd p (Finset.mem_insert_of_mem hp)))

/-- Given $g \in \mathfrak{A}$ nonvanishing on $\mathbb{Z}$ and any $u \in \mathfrak{A}$, factor
$g = h \cdot r$ with $\Pi(h) \subseteq \Pi(u)$, $\mathrm{IsCoprime}(r, u)$, and both $h, r$
nonvanishing on $\mathbb{Z}$. -/
theorem exists_split_coprime_of_forall_int_ne_zero {g u : IntValuedEntire}
    (hg : ∀ n : ℤ, g (n : ℂ) ≠ 0) :
    ∃ h r : IntValuedEntire, g = h * r ∧ irredDivisors h ⊆ irredDivisors u ∧
      IsCoprime r u ∧ (∀ n : ℤ, h (n : ℂ) ≠ 0) ∧ (∀ n : ℤ, r (n : ℂ) ≠ 0) := by
  classical
  have hg0 : g ≠ 0 := fun h0 ↦ hg 0 (by simp [h0])
  have hg0' : g.toEntire ≠ 0 := fun h0 ↦ hg0 (toEntire_injective h0)
  let A : Set ℂ := g.zeroSet ∩ u.zeroSet
  have hA_sub : A ⊆ g.toEntire.zeroSet := by
    rw [← zeroSet_def g]
    exact Set.inter_subset_left
  obtain ⟨h₀, _, _, hh₀_nz, _, hh₀_zero, _, hh₀_ord, _⟩ :=
    Complex.EntireFunction.exists_split_zeroSet hg0' hA_sub
  let h_int : ℤ → ℤ := fun n ↦
    if u.intVal n = 0 then g.intVal n
    else ∏ p ∈ (u.intVal n).natAbs.primeFactors,
      (p : ℤ) ^ ((g.intVal n).natAbs.factorization p)
  have hh_int_nz : ∀ n : ℤ, h_int n ≠ 0 := fun n ↦ by
    dsimp only [h_int]
    split_ifs with hu0
    · exact fun h0 ↦ hg n (intVal_eq_zero_iff.mp h0)
    · rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _ (Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hh_int_natAbs : ∀ n : ℤ, u.intVal n ≠ 0 → (h_int n).natAbs =
      ∏ p ∈ (u.intVal n).natAbs.primeFactors,
        p ^ ((g.intVal n).natAbs.factorization p) := fun n hu0 ↦ by
    have hnat : ((h_int n).natAbs : ℤ) =
        ∏ p ∈ (u.intVal n).natAbs.primeFactors,
          (p : ℤ) ^ ((g.intVal n).natAbs.factorization p) := by
      dsimp only [h_int]
      simp only [hu0, ↓reduceIte]
      exact Int.natAbs_of_nonneg (Finset.prod_nonneg fun p _ ↦
        pow_nonneg (Int.natCast_nonneg p) _)
    have hcast : ((∏ p ∈ (u.intVal n).natAbs.primeFactors,
        p ^ ((g.intVal n).natAbs.factorization p) : ℕ) : ℤ) =
        ∏ p ∈ (u.intVal n).natAbs.primeFactors,
          (p : ℤ) ^ ((g.intVal n).natAbs.factorization p) := by
      push_cast; rfl
    rw [← hcast] at hnat
    exact Int.ofNat.inj hnat
  have hh_int_dvd : ∀ n : ℤ, h_int n ∣ g.intVal n := fun n ↦ by
    by_cases hu0 : u.intVal n = 0
    · dsimp only [h_int]; simp only [hu0, ↓reduceIte]; exact dvd_refl _
    · rw [← Int.natAbs_dvd_natAbs, hh_int_natAbs n hu0]
      exact finset_prod_prime_pow_dvd _ (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _ _
        (fun p _ ↦ Nat.ordProj_dvd _ _)
  have hh₀_int_nz : ∀ n : ℤ, h₀ (n : ℂ) ≠ 0 := fun n h0 ↦ by
    have hmem : (n : ℂ) ∈ h₀.zeroSet := Complex.EntireFunction.mem_zeroSet_iff.mpr h0
    rw [hh₀_zero] at hmem
    exact hg n (mem_zeroSet_iff.mp hmem.1)
  obtain ⟨α₀, hα₀_nz, hα₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun n ↦ (h₀ (n : ℂ))⁻¹ * (h_int n : ℂ))
    (fun n ↦ mul_ne_zero (inv_ne_zero (hh₀_int_nz n)) (Int.cast_ne_zero.mpr (hh_int_nz n)))
  let h : IntValuedEntire := ⟨α₀ * h₀, fun n ↦ ⟨h_int n, by
    rw [Complex.EntireFunction.mul_apply, hα₀_eq n, mul_assoc, mul_comm _ (h₀ (n : ℂ)),
      ← mul_assoc, inv_mul_cancel₀ (hh₀_int_nz n), one_mul]⟩⟩
  have hh_to : h.toEntire = α₀ * h₀ := rfl
  have hh_int : ∀ n : ℤ, h.intVal n = h_int n := fun n ↦ intVal_eq_iff.mpr (by
    rw [← coe_toEntire, hh_to]
    rw [Complex.EntireFunction.mul_apply, hα₀_eq n, mul_assoc, mul_comm _ (h₀ (n : ℂ)),
      ← mul_assoc, inv_mul_cancel₀ (hh₀_int_nz n), one_mul])
  have hh_ord : ∀ z : ℂ, h.orderAt z ≤ g.orderAt z := fun z ↦ by
    rw [orderAt_def, hh_to, Complex.EntireFunction.orderAt_mul,
      Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hα₀_nz z), zero_add]
    by_cases hz : z ∈ A
    · rw [hh₀_ord z hz, orderAt_def]
    · rw [← hh₀_zero] at hz
      have hz0 : h₀ z ≠ 0 := fun h0 ↦ hz (Complex.EntireFunction.mem_zeroSet_iff.mpr h0)
      rw [Complex.EntireFunction.orderAt_eq_zero_iff.mpr hz0]; exact bot_le
  have hhg : h ∣ g := (dvd_iff_of_forall_intVal_ne_zero (fun n ↦ by
    rw [hh_int n]; exact hh_int_nz n)).mpr ⟨hh_ord, fun n ↦ by
      rw [hh_int n]; exact hh_int_dvd n⟩
  obtain ⟨r, hghr⟩ := hhg
  have hhnz : ∀ n : ℤ, h (n : ℂ) ≠ 0 := fun n h0 ↦ hh_int_nz n (by
    rw [← hh_int n]; exact intVal_eq_zero_iff.mpr h0)
  have hrnz : ∀ n : ℤ, r (n : ℂ) ≠ 0 := fun n h0 ↦ hg n (by
    rw [hghr, mul_apply, h0, mul_zero])
  have hdisj : Disjoint r.zeroSet u.zeroSet := by
    refine Set.disjoint_left.mpr fun z hzr hzu ↦ ?_
    have hzA : z ∈ A := ⟨mem_zeroSet_iff.mpr (by
      rw [hghr, mul_apply, mem_zeroSet_iff.mp hzr, mul_zero]), hzu⟩
    have hord_h : h.orderAt z = g.orderAt z := by
      rw [orderAt_def, hh_to, Complex.EntireFunction.orderAt_mul,
        Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hα₀_nz z), zero_add, hh₀_ord z hzA,
        orderAt_def]
    have hord_r : 0 < r.orderAt z := orderAt_pos_iff.mpr (mem_zeroSet_iff.mp hzr)
    have hmul : g.orderAt z = h.orderAt z + r.orderAt z := by rw [hghr, orderAt_mul]
    rw [hord_h] at hmul
    have hr0 : r ≠ 0 := fun h0 ↦ hrnz 0 (by simp [h0])
    obtain ⟨ng, hng⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg0 z)
    obtain ⟨nr, hnr⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hr0 z)
    rw [← hng] at hmul
    rw [← hnr] at hmul hord_r
    have : ng = ng + nr := WithTop.coe_injective (by exact_mod_cast hmul)
    have : 0 < nr := by exact_mod_cast hord_r
    omega
  have hgcd : ∀ n : ℤ, Int.gcd (r.intVal n) (u.intVal n) = 1 := by
    intro n
    have hmul_n : h.intVal n * r.intVal n = g.intVal n := by rw [← intVal_mul, ← hghr]
    by_cases hu0 : u.intVal n = 0
    · have hh_eq : h.intVal n = g.intVal n := by
        rw [hh_int n]; dsimp only [h_int]; simp only [hu0, ↓reduceIte]
      have hgn0 : g.intVal n ≠ 0 := fun h0 ↦ hg n (intVal_eq_zero_iff.mp h0)
      rw [hh_eq] at hmul_n
      have hr1 : r.intVal n = 1 := mul_left_cancel₀ hgn0 (by rw [hmul_n, mul_one])
      rw [hu0, hr1]; decide
    · rw [Int.gcd_def, Nat.coprime_iff_gcd_eq_one.symm]
      refine Nat.coprime_of_dvd fun q hq hqr hqu ↦ ?_
      have hq_mem : q ∈ (u.intVal n).natAbs.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq, hqu, Int.natAbs_ne_zero.mpr hu0⟩
      let k := (g.intVal n).natAbs.factorization q
      have hqk_h : q ^ k ∣ (h.intVal n).natAbs := by
        rw [hh_int n, hh_int_natAbs n hu0]
        exact Finset.dvd_prod_of_mem _ hq_mem
      have hq1_g : q ^ (k + 1) ∣ (g.intVal n).natAbs := by
        have hmul_nat : (h.intVal n).natAbs * (r.intVal n).natAbs = (g.intVal n).natAbs := by
          rw [← Int.natAbs_mul, hmul_n]
        rw [← hmul_nat, pow_succ]
        exact mul_dvd_mul hqk_h hqr
      have hle_k := (hq.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (fun h0 ↦ hg n (intVal_eq_zero_iff.mp h0)))).mp hq1_g
      omega
  have hirr_sub : irredDivisors h ⊆ irredDivisors u := by
    intro δ hδh_mem
    obtain ⟨hδ_irr, hδh⟩ := mem_irredDivisors_iff.mp hδh_mem
    refine mem_irredDivisors_iff.mpr ⟨hδ_irr, ?_⟩
    rcases irreducible_iff.mp hδ_irr with
        ⟨hδ_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, _, hzero, hδ_ord⟩, hδ_int⟩
    · refine (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
        by_cases hkn : k = n
        · subst hkn; exact hpn.ne_zero
        · rcases hrest k hkn with hk | hk <;> omega)).mpr ⟨fun z ↦ by
          rw [orderAt_eq_zero_iff.mpr (hδ_nz z)]; exact bot_le, fun k ↦ ?_⟩
      by_cases hkn : k = n
      · subst hkn
        by_cases hu0 : u.intVal k = 0
        · rw [hu0]; exact dvd_zero _
        · have hp_dvd_h : (δ.intVal k).natAbs ∣ (h.intVal k).natAbs :=
            Int.natAbs_dvd_natAbs.mpr (by
              obtain ⟨q, hq⟩ := hδh; exact ⟨q.intVal k, by rw [← intVal_mul, ← hq]⟩)
          rw [hh_int k, hh_int_natAbs k hu0] at hp_dvd_h
          have hp_nat : Nat.Prime (δ.intVal k).natAbs :=
            Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs _) hpn)
          obtain ⟨p, hp_mem, hp_dvd⟩ :=
            (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp_nat) _).mp hp_dvd_h
          have hp_eq : (δ.intVal k).natAbs = p :=
            (Nat.prime_dvd_prime_iff_eq hp_nat (Nat.prime_of_mem_primeFactors hp_mem)).mp
              (hp_nat.dvd_of_dvd_pow hp_dvd)
          rw [← Int.natAbs_dvd_natAbs, hp_eq]
          exact Nat.dvd_of_mem_primeFactors hp_mem
      · rcases hrest k hkn with hk | hk
        · rw [hk]; exact one_dvd _
        · rw [hk]; exact neg_dvd.mpr (one_dvd _)
    · refine (dvd_iff_of_forall_intVal_isUnit hδ_int).mpr fun z ↦ ?_
      rcases eq_or_ne z a with rfl | hza
      · rw [hδ_ord]
        have ha_h : h z = 0 := by
          obtain ⟨q, hq⟩ := hδh
          have hδa : δ z = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton z)
          rw [hq, mul_apply, hδa, zero_mul]
        have ha_h₀ : z ∈ h₀.zeroSet := by
          rw [← coe_toEntire, hh_to] at ha_h
          rw [Complex.EntireFunction.mul_apply, mul_eq_zero, or_iff_right (hα₀_nz z)] at ha_h
          exact Complex.EntireFunction.mem_zeroSet_iff.mpr ha_h
        rw [hh₀_zero] at ha_h₀
        exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr (mem_zeroSet_iff.mp ha_h₀.2))
      · have hdz : δ z ≠ 0 := fun h0 ↦
          hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
        rw [orderAt_eq_zero_iff.mpr hdz]; exact bot_le
  exact ⟨h, r, hghr, hirr_sub, isCoprime_iff.mpr ⟨hdisj, hgcd⟩, hhnz, hrnz⟩

/-- **Counterexample to unguarded Theorem 3.7** (`arXiv:2110.12872`, ``): the prime
ideal $P = M_{0,2}$ contains $2$ (which does not vanish on $\mathbb{Z}$), and $f = 3 \in
\mathfrak{A}$ has $m(3) = 1$, yet $(P, f) = \mathfrak{A}$ is not maximal. -/
theorem not_isMaximal_sup_span_singleton :
    ∃ (P : Ideal IntValuedEntire) (f : IntValuedEntire),
      P.IsPrime ∧ (∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) ∧ supOrderIrred f = 1 ∧
      ¬ (P ⊔ Ideal.span {f}).IsMaximal := by
  let P : Ideal IntValuedEntire := fixedModIdeal 0 2
  let f : IntValuedEntire := ((3 : ℕ) : IntValuedEntire)
  have hP : P.IsPrime := (isMaximal_fixedModIdeal 0 Int.prime_two).isPrime
  have hg : ((2 : ℕ) : IntValuedEntire) ∈ P ∧
      ∀ n : ℤ, ((2 : ℕ) : IntValuedEntire) (n : ℂ) ≠ 0 :=
    ⟨by rw [mem_fixedModIdeal_iff, intVal_natCast]; exact dvd_refl _,
      fun n ↦ by rw [natCast_apply]; norm_num⟩
  have hf_m1 : supOrderIrred f = 1 := by
    rw [supOrderIrred_eq_one_iff]
    refine ⟨fun hu ↦ ?_, fun n ↦ by rw [natCast_apply]; norm_num, fun z ↦ ?_,
      fun n p hp hp2 ↦ ?_⟩
    · have h3 := (isUnit_iff.mp hu).2 0
      rw [intVal_natCast] at h3
      omega
    · rw [orderAt_eq_zero_iff.mpr (by rw [natCast_apply]; norm_num)]; exact bot_le
    · rw [intVal_natCast] at hp2
      have hp_nat : Nat.Prime p.natAbs :=
        Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)
      have hp2_nat : p.natAbs ^ 2 ∣ 3 := by
        have := Int.natAbs_dvd_natAbs.mpr hp2
        simpa [Int.natAbs_pow] using this
      have hle : p.natAbs ^ 2 ≤ 3 := Nat.le_of_dvd (by norm_num) hp2_nat
      have h2 : 2 ≤ p.natAbs := hp_nat.two_le
      nlinarith
  have htop : P ⊔ Ideal.span {f} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : IntValuedEntire) = f - ((2 : ℕ) : IntValuedEntire) := by
      ext z; rw [sub_apply, natCast_apply, natCast_apply, one_apply]; norm_num
    rw [h1]
    exact Submodule.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
      (Ideal.mem_sup_left hg.1)
  refine ⟨P, f, hP, ⟨((2 : ℕ) : IntValuedEntire), hg⟩, hf_m1, fun hmax ↦ hmax.ne_top htop⟩

/-- **Theorem 3.7 (repaired)** (`arXiv:2110.12872`, ``): let $P$ be a prime ideal of
$\mathfrak{A}$ containing a function nonvanishing on $\mathbb{Z}$ and let $f \in \mathfrak{A}$
satisfy $m(f) = 1$. If $(P, f) \neq \mathfrak{A}$, then $(P, f)$ is a maximal ideal. -/
theorem isMaximal_sup_span_singleton_of_ne_top {P : Ideal IntValuedEntire} (hP : P.IsPrime)
    (hnz : ∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) {f : IntValuedEntire} (hmf : supOrderIrred f = 1)
    (hne : P ⊔ Ideal.span {f} ≠ ⊤) : (P ⊔ Ideal.span {f}).IsMaximal := by
  let M : Ideal IntValuedEntire := P ⊔ Ideal.span {f}
  obtain ⟨g, hgP, hgnz⟩ := hnz
  obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf
  have hf_mem_M : f ∈ M := Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  have hP_le_M : P ≤ M := le_sup_left
  have hsplit_f : ∀ u v : IntValuedEntire, f = u * v → u ∈ M ∨ v ∈ M := by
    intro u v huv
    obtain ⟨h, r, hghr, hirr_sub, hru, _, _⟩ :=
      exists_split_coprime_of_forall_int_ne_zero (u := u) hgnz
    have huv_cop : IsCoprime u v := by
      rw [isCoprime_iff, ← disjoint_irredDivisors_iff]
      refine Set.disjoint_left.mpr fun δ hδu_mem hδv_mem ↦ ?_
      obtain ⟨hδ_irr, hδu⟩ := mem_irredDivisors_iff.mp hδu_mem
      obtain ⟨_, hδv⟩ := mem_irredDivisors_iff.mp hδv_mem
      have h2 : δ ^ 2 ∣ f := by rw [huv, pow_two]; exact mul_dvd_mul hδu hδv
      have h2_le : (2 : ℕ∞) ≤ orderIrred δ f := le_orderIrred_iff_pow_dvd.mpr h2
      have hle1 : orderIrred δ f ≤ 1 := by
        rw [← hmf, supOrderIrred_def]
        exact le_sSup ⟨δ, mem_irredDivisors_iff.mpr ⟨hδ_irr, dvd_trans hδu ⟨v, huv⟩⟩, rfl⟩
      have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle1
      norm_num at h21
    have hhv : IsCoprime h v := by
      rw [isCoprime_iff, ← disjoint_irredDivisors_iff]
      exact (disjoint_irredDivisors_iff.mpr (isCoprime_iff.mp huv_cop)).mono_left hirr_sub
    rcases hP.mem_or_mem (hghr ▸ hgP) with hhP | hrP
    · left
      obtain ⟨α₁, β₁, hαβ⟩ := hhv
      have hu_eq : u = α₁ * u * h + β₁ * f := by
        calc u = (α₁ * h + β₁ * v) * u := by rw [hαβ, one_mul]
          _ = α₁ * u * h + β₁ * (u * v) := by ring
          _ = α₁ * u * h + β₁ * f := by rw [← huv]
      rw [hu_eq]
      exact M.add_mem (M.mul_mem_left _ (hP_le_M hhP)) (M.mul_mem_left _ hf_mem_M)
    · right
      obtain ⟨θ₁, l₁, huv1⟩ := hru
      have hv_eq : v = θ₁ * v * r + l₁ * f := by
        calc v = (θ₁ * r + l₁ * u) * v := by rw [huv1, one_mul]
          _ = θ₁ * v * r + l₁ * (u * v) := by ring
          _ = θ₁ * v * r + l₁ * f := by rw [← huv]
      rw [hv_eq]
      exact M.add_mem (M.mul_mem_left _ (hP_le_M hrP)) (M.mul_mem_left _ hf_mem_M)
  have hM_prime : M.IsPrime := by
    refine ⟨hne, fun {f₁ f₂} hprod ↦ ?_⟩
    by_cases hf₁M : f₁ ∈ M
    · exact Or.inl hf₁M
    · right
      have hmem_sup := hprod
      rw [Submodule.mem_sup] at hmem_sup
      obtain ⟨p, hpP, y, hy, hpy⟩ := hmem_sup
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
      have hprod_eq : f₁ * f₂ = a * f + p := by
        rw [← hpy, ha, mul_comm f a, add_comm]
      obtain ⟨d, hd_span, hd_nz, hd_f₁, hd_f⟩ :=
        exists_common_divisor_of_forall_int_ne_zero hfnz (fun _ : Fin 1 ↦ f₁)
      obtain ⟨f₁s, hf₁s⟩ := hd_f 0
      obtain ⟨fs, hfs⟩ := hd_f₁
      have hcop : IsCoprime f₁s fs := by
        have hd_mem : d ∈ Ideal.span (insert f (Set.range (fun _ : Fin 1 ↦ f₁))) :=
          hd_span ▸ Ideal.mem_span_singleton_self d
        have hd_pair : d ∈ Ideal.span ({f, f₁} : Set IntValuedEntire) := by
          have :
              insert f (Set.range (fun _ : Fin 1 ↦ f₁)) = ({f, f₁} : Set IntValuedEntire) := by
            ext x; simp
          rwa [← this]
        obtain ⟨ν, μ, hνμ⟩ := Ideal.mem_span_pair.mp hd_pair
        have hd0 : d ≠ 0 := fun h0 ↦ hd_nz 0 (by simp [h0])
        refine ⟨μ, ν, mul_left_cancel₀ hd0 ?_⟩
        calc d * (μ * f₁s + ν * fs) = μ * (d * f₁s) + ν * (d * fs) := by ring
          _ = μ * f₁ + ν * f := by rw [← hf₁s, ← hfs]
          _ = d * 1 := by rw [add_comm, hνμ, mul_one]
      have hd_not_M : d ∉ M := fun hdM ↦ hf₁M (hf₁s ▸ M.mul_mem_right f₁s hdM)
      have hfs_M : fs ∈ M := (hsplit_f d fs hfs).resolve_left hd_not_M
      have hd_not_P : d ∉ P := fun hdP ↦ hd_not_M (hP_le_M hdP)
      have hd_rel : d * (f₁s * f₂ - a * fs) = p := by
        calc d * (f₁s * f₂ - a * fs) = (d * f₁s) * f₂ - a * (d * fs) := by ring
          _ = f₁ * f₂ - a * f := by rw [← hf₁s, ← hfs]
          _ = p := by rw [hprod_eq]; ring
      have hsub_P : f₁s * f₂ - a * fs ∈ P :=
        (hP.mem_or_mem (hd_rel.symm ▸ hpP)).resolve_left hd_not_P
      have hprod_M : f₁s * f₂ ∈ M := by
        have hsum : f₁s * f₂ = (f₁s * f₂ - a * fs) + a * fs := by ring
        rw [hsum]
        exact M.add_mem (hP_le_M hsub_P) (M.mul_mem_left a hfs_M)
      obtain ⟨μ, ν, hμν⟩ := hcop
      have hf₂_eq : f₂ = μ * (f₁s * f₂) + (ν * f₂) * fs := by
        calc f₂ = (μ * f₁s + ν * fs) * f₂ := by rw [hμν, one_mul]
          _ = μ * (f₁s * f₂) + (ν * f₂) * fs := by ring
      rw [hf₂_eq]
      exact M.add_mem (M.mul_mem_left μ hprod_M) (M.mul_mem_left _ hfs_M)
  exact (isMaximal_iff_exists_supOrderIrred_eq_one hM_prime).mpr ⟨f, hf_mem_M, hmf⟩

/-- **Corollary 3.8** (`arXiv:2110.12872`): any prime ideal $P$ of $\mathfrak{A}$ containing a
function that does not vanish on $\mathbb{Z}$ is contained in a unique maximal ideal of
$\mathfrak{A}$. -/
theorem existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero
    {P : Ideal IntValuedEntire} (hP : P.IsPrime) (hnz : ∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) :
    ∃! M : Ideal IntValuedEntire, M.IsMaximal ∧ P ≤ M := by
  obtain ⟨M₁, hM₁, hPM₁⟩ := Ideal.exists_le_maximal P hP.ne_top
  refine ⟨M₁, ⟨hM₁, hPM₁⟩, fun M₂ ⟨hM₂, hPM₂⟩ ↦ ?_⟩
  obtain ⟨f₁, hf₁M₁, hmf₁⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM₁
  obtain ⟨f₂, hf₂M₂, hmf₂⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM₂
  have hM₁_eq : P ⊔ Ideal.span {f₁} = M₁ := by
    have hle : P ⊔ Ideal.span {f₁} ≤ M₁ :=
      sup_le hPM₁ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₁M₁))
    have hmax := isMaximal_sup_span_singleton_of_ne_top hP hnz hmf₁ (fun ht ↦
      hM₁.ne_top (eq_top_mono hle ht))
    exact hmax.eq_of_le hM₁.ne_top hle
  have hM₂_eq : P ⊔ Ideal.span {f₂} = M₂ := by
    have hle : P ⊔ Ideal.span {f₂} ≤ M₂ :=
      sup_le hPM₂ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₂M₂))
    have hmax := isMaximal_sup_span_singleton_of_ne_top hP hnz hmf₂ (fun ht ↦
      hM₂.ne_top (eq_top_mono hle ht))
    exact hmax.eq_of_le hM₂.ne_top hle
  obtain ⟨_, hf₁_nz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf₁
  obtain ⟨d, hd_span, hd_nz, _, _⟩ :=
    exists_gcd_of_disjoint_int (f := f₁) (g := f₂) (fun n ↦ Or.inl (hf₁_nz n))
  obtain ⟨f₁s, hf₁s⟩ := Ideal.mem_span_singleton.mp
    (hd_span ▸ Ideal.subset_span (by simp : f₁ ∈ ({f₁, f₂} : Set IntValuedEntire)))
  obtain ⟨f₂s, hf₂s⟩ := Ideal.mem_span_singleton.mp
    (hd_span ▸ Ideal.subset_span (by simp : f₂ ∈ ({f₁, f₂} : Set IntValuedEntire)))
  have hcop : IsCoprime f₁s f₂s := by
    have hd_mem : d ∈ Ideal.span ({f₁, f₂} : Set IntValuedEntire) :=
      hd_span ▸ Ideal.mem_span_singleton_self d
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
    have hd0 : d ≠ 0 := fun h0 ↦ hd_nz 0 (by simp [h0])
    refine ⟨u, v, mul_left_cancel₀ hd0 ?_⟩
    calc d * (u * f₁s + v * f₂s) = u * (d * f₁s) + v * (d * f₂s) := by ring
      _ = u * f₁ + v * f₂ := by rw [← hf₁s, ← hf₂s]
      _ = d * 1 := by rw [huv, mul_one]
  by_cases hdM₁ : d ∈ M₁
  · have hf₂_M₁ : f₂ ∈ M₁ := hf₂s ▸ M₁.mul_mem_right f₂s hdM₁
    have hle : M₂ ≤ M₁ := by
      rw [← hM₂_eq]
      exact sup_le hPM₁ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₂_M₁))
    exact hM₂.eq_of_le hM₁.ne_top hle
  by_cases hdM₂ : d ∈ M₂
  · have hf₁_M₂ : f₁ ∈ M₂ := hf₁s ▸ M₂.mul_mem_right f₁s hdM₂
    have hle : M₁ ≤ M₂ := by
      rw [← hM₁_eq]
      exact sup_le hPM₂ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₁_M₂))
    exact (hM₁.eq_of_le hM₂.ne_top hle).symm
  exfalso
  have hf₁s_M₁ : f₁s ∈ M₁ := (hM₁.isPrime.mem_or_mem (hf₁s ▸ hf₁M₁)).resolve_left hdM₁
  have hf₂s_M₂ : f₂s ∈ M₂ := (hM₂.isPrime.mem_or_mem (hf₂s ▸ hf₂M₂)).resolve_left hdM₂
  obtain ⟨g, hgP, hgnz⟩ := hnz
  obtain ⟨g₁, g₂, hgg₁g₂, hsub, hg₂_cop, _, _⟩ :=
    exists_split_coprime_of_forall_int_ne_zero (u := f₂s) hgnz
  have hg₁_cop : IsCoprime g₁ f₁s := by
    rw [isCoprime_iff, ← disjoint_irredDivisors_iff]
    exact (disjoint_irredDivisors_iff.mpr (isCoprime_iff.mp hcop.symm)).mono_left hsub
  rcases hP.mem_or_mem (hgg₁g₂ ▸ hgP) with hg₁P | hg₂P
  · obtain ⟨u, v, huv⟩ := hg₁_cop
    exact hM₁.ne_top ((Ideal.eq_top_iff_one M₁).mpr
      (huv ▸ M₁.add_mem (M₁.mul_mem_left u (hPM₁ hg₁P)) (M₁.mul_mem_left v hf₁s_M₁)))
  · obtain ⟨u, v, huv⟩ := hg₂_cop
    exact hM₂.ne_top ((Ideal.eq_top_iff_one M₂).mpr
      (huv ▸ M₂.add_mem (M₂.mul_mem_left u (hPM₂ hg₂P)) (M₂.mul_mem_left v hf₂s_M₂)))

end ExtensionsAndUniqueMaximal

end IntValuedEntire

end Papers.arxiv_2110_12872
