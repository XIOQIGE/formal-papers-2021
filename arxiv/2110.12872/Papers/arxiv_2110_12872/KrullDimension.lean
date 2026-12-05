module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.DominationPrimes
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Example 3.17 and Infinite Krull Dimension of $\mathfrak{A}$

This module formalizes Example 3.17 (`main.tex:383-395`) and the infinite Krull dimension of
$\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`, theorem `ringKrullDim_eq_top`) from
Béchir Amri, *On the structure of the ring of integer-valued entire functions* (`arXiv:2110.12872`),
under standard Lean axioms:

1. **Modular cofinite ideal**: `cofiniteModIdeal p hp` of functions $f \in \mathfrak{A}$ with
   $\{n \in \mathbb{Z} \mid \gcd(f(n), p) = 1\}$ finite, and properness `cofiniteModIdeal_ne_top`.
2. **Example 3.17 counterexamples**: `not_int_valued_example_exponent` (negative $n$ and odd $k$
   under $p^{n^k}$) and `not_domPrimeIdeal_strictMono_example` ($P_{f_k} \not\subseteq P_{f_{k+1}}$
   under $f_{k+1} \gg f_k$).
3. **Repaired descending prime chain and infinite Krull dimension**:
   `exists_strictAnti_domPrimeIdeal_chain` (using $p^{|n|^k}$ and $P_{f_{k+1}} \subsetneq P_{f_k}$)
   and `ringKrullDim_eq_top` ($\mathrm{Kdim}(\mathfrak{A}) = \infty$).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.cofiniteModIdeal`
* `IntValuedEntire.mem_cofiniteModIdeal_iff`
* `IntValuedEntire.cofiniteModIdeal_ne_top`
* `IntValuedEntire.not_int_valued_example_exponent`
* `IntValuedEntire.not_domPrimeIdeal_strictMono_example`
* `IntValuedEntire.exists_strictAnti_domPrimeIdeal_chain`
* `IntValuedEntire.ringKrullDim_eq_top`

## Source correspondence

Corresponds to Section 3, Example 3.17 (`main.tex:383-395`) of `arXiv:2110.12872`:
* Ideal $I$ (`main.tex:383-385`): `IntValuedEntire.cofiniteModIdeal`,
  `IntValuedEntire.mem_cofiniteModIdeal_iff`, `IntValuedEntire.cofiniteModIdeal_ne_top`.
* Example 3.17 discrepancies (`main.tex:389, 394`):
  `IntValuedEntire.not_int_valued_example_exponent`,
  `IntValuedEntire.not_domPrimeIdeal_strictMono_example`.
* Repaired descending prime chain and infinite Krull dimension (`main.tex:385-395`):
  `IntValuedEntire.exists_strictAnti_domPrimeIdeal_chain`,
  `IntValuedEntire.ringKrullDim_eq_top`.

## Formalization Notes

* Example 3.17 (`main.tex:383-395`) defines $f_k(n) = p^{n^k}$ for $|n| > k$ (`main.tex:389`),
  which is non-integral for odd $k$ and negative $n$ (e.g., $p^{-2} \notin \mathbb{Z}$ at $k = 1$,
  $n = -2$, proved in `IntValuedEntire.not_int_valued_example_exponent`), and writes the inclusion
  $P_{f_k} \subsetneq P_{f_{k+1}}$ (`main.tex:394`) rather than the opposite inclusion
  $P_{f_{k+1}} \subsetneq P_{f_k}$ (`IntValuedEntire.not_domPrimeIdeal_strictMono_example`).
  Replacing $p^{n^k}$ by $p^{|n|^k}$ gives $f_{k+1} \gg f_k$ and the strictly descending prime
  chain $P_{f_{k+1}} \subsetneq P_{f_k}$ (`IntValuedEntire.exists_strictAnti_domPrimeIdeal_chain`),
  establishing `ringKrullDim IntValuedEntire = ⊤` (`IntValuedEntire.ringKrullDim_eq_top`).
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section ExampleAndKrullDimension

private lemma int_gcd_eq_one_iff_not_dvd {a p : ℤ} (hp : Prime p) :
    Int.gcd a p = 1 ↔ ¬ p ∣ a := by
  have hp_nat : Nat.Prime p.natAbs :=
    Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)
  rw [Int.gcd_def, Nat.coprime_iff_gcd_eq_one.symm, Nat.coprime_comm,
    hp_nat.coprime_iff_not_dvd, Int.natAbs_dvd_natAbs]

/-- For a prime integer $p$, the ideal $\{f \in \mathfrak{A} \mid \{n \in \mathbb{Z} \mid
\gcd(f(n), p) = 1\} \text{ is finite}\}$ of Example 3.17 (`main.tex:383-385`). -/
noncomputable def cofiniteModIdeal (p : ℤ) (hp : Prime p) : Ideal IntValuedEntire where
  carrier := {f : IntValuedEntire | {n : ℤ | Int.gcd (f.intVal n) p = 1}.Finite}
  zero_mem' := by
    have hp_nat : Nat.Prime p.natAbs :=
      Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)
    have hsub : {n : ℤ | Int.gcd ((0 : IntValuedEntire).intVal n) p = 1} = ∅ := by
      ext n
      simp [hp_nat.ne_one]
    change {n : ℤ | Int.gcd ((0 : IntValuedEntire).intVal n) p = 1}.Finite
    rw [hsub]
    exact Set.finite_empty
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine (hf₁.union hf₂).subset fun n hn ↦ ?_
    simp only [mem_ofPred_eq, intVal_add, int_gcd_eq_one_iff_not_dvd hp] at hn ⊢
    by_contra hboth
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_not, not_not] at hboth
    exact hn (dvd_add hboth.1 hboth.2)
  smul_mem' c {f} hf := by
    refine hf.subset fun n hn ↦ ?_
    simp only [smul_eq_mul, mem_ofPred_eq, intVal_mul, int_gcd_eq_one_iff_not_dvd hp] at hn ⊢
    exact fun hd ↦ hn (dvd_mul_of_dvd_right hd _)

/-- Membership characterization for `IntValuedEntire.cofiniteModIdeal`. -/
@[simp, grind =]
theorem mem_cofiniteModIdeal_iff {p : ℤ} (hp : Prime p) {f : IntValuedEntire} :
    f ∈ cofiniteModIdeal p hp ↔ {n : ℤ | Int.gcd (f.intVal n) p = 1}.Finite := by
  rfl

/-- For any prime integer $p$, `cofiniteModIdeal p hp` is a proper ideal of $\mathfrak{A}$. -/
theorem cofiniteModIdeal_ne_top {p : ℤ} (hp : Prime p) : cofiniteModIdeal p hp ≠ ⊤ := by
  intro htop
  have h1 : (1 : IntValuedEntire) ∈ cofiniteModIdeal p hp := htop ▸ Submodule.mem_top
  rw [mem_cofiniteModIdeal_iff] at h1
  have huniv : {n : ℤ | Int.gcd ((1 : IntValuedEntire).intVal n) p = 1} = Set.univ := by
    ext n; simp
  rw [huniv] at h1
  exact Set.infinite_univ h1

/-- **Counterexample to exponent formula in Example 3.17** (`main.tex:389`, `arXiv:2110.12872`):
for any prime integer $p$, at $k = 1$ and $n = -2$ ($|n| > k$), $p^{n^k} = p^{-2} \notin
\mathbb{Z}$. -/
theorem not_int_valued_example_exponent {p : ℤ} (hp : Prime p) :
    ¬ ∃ m : ℤ, ((p : ℚ) ^ ((-2 : ℤ) ^ (1 : ℕ))) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have hpow : ((-2 : ℤ) ^ (1 : ℕ)) = (-2 : ℤ) := by norm_num
  rw [hpow, zpow_neg, zpow_two] at hm
  have hp_nz : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne_zero
  have hmul_q : (m : ℚ) * ((p : ℚ) * (p : ℚ)) = 1 := by
    calc (m : ℚ) * ((p : ℚ) * (p : ℚ)) = ((p : ℚ) * (p : ℚ))⁻¹ * ((p : ℚ) * (p : ℚ)) := by
          rw [← hm]
      _ = 1 := inv_mul_cancel₀ (mul_ne_zero hp_nz hp_nz)
  have hmul_z : m * (p * p) = 1 := by exact_mod_cast hmul_q
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨m * p, by linarith⟩)

private lemma mem_cofiniteModIdeal_of_example_val {p : ℤ} (hp : Prime p) {k : ℕ}
    {f : IntValuedEntire}
    (hf : ∀ n : ℤ, f.intVal n = if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k)) :
    f ∈ cofiniteModIdeal p hp := by
  rw [mem_cofiniteModIdeal_iff]
  have hsub : {n : ℤ | Int.gcd (f.intVal n) p = 1} ⊆ Set.Icc (-(k : ℤ)) (k : ℤ) := by
    intro n hn
    simp only [mem_ofPred_eq, int_gcd_eq_one_iff_not_dvd hp, hf n] at hn
    have hle : n.natAbs ≤ k := by
      by_contra hgt
      push Not at hgt
      simp only [not_le_of_gt hgt, ↓reduceIte] at hn
      have hpos : 0 < n.natAbs ^ k := Nat.pow_pos (by omega)
      exact hn (dvd_pow_self p hpos.ne')
    rw [Set.mem_Icc]
    omega
  exact (Set.finite_Icc (-(k : ℤ)) (k : ℤ)).subset hsub

private lemma orderIrred_ne_top_of_forall_int_ne_zero {δ g : IntValuedEntire}
    (hδ : Irreducible δ) (hg : ∀ n : ℤ, g (n : ℂ) ≠ 0) : orderIrred δ g ≠ ⊤ := by
  have hg0 : g ≠ 0 := fun h0 ↦ hg 0 (by simp [h0])
  rcases irreducible_iff.mp hδ with ⟨_, n, ⟨hpn, _⟩, _⟩ | ⟨⟨a, _, _, hord⟩, _⟩
  · have hgn0 : g.intVal n ≠ 0 := fun h0 ↦ hg n (intVal_eq_zero_iff.mp h0)
    let K := (g.intVal n).natAbs + 1
    have hnot : ¬ δ ^ K ∣ g := by
      intro hdvd
      have hdvd_n : (δ.intVal n) ^ K ∣ g.intVal n := by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q.intVal n, by rw [← intVal_pow, ← intVal_mul, ← hq]⟩
      have hnat_dvd : (δ.intVal n).natAbs ^ K ∣ (g.intVal n).natAbs := by
        simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_n
      have hp_nat : Nat.Prime (δ.intVal n).natAbs :=
        Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs _) hpn)
      have hle : (δ.intVal n).natAbs ^ K ≤ (g.intVal n).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hgn0) hnat_dvd
      have h2_le : 2 ^ K ≤ (δ.intVal n).natAbs ^ K := Nat.pow_le_pow_left hp_nat.two_le K
      have hlt : K < 2 ^ K := Nat.lt_two_pow_self
      omega
    intro htop
    have hK : (K : ℕ∞) ≤ orderIrred δ g := htop ▸ le_top
    exact hnot (le_orderIrred_iff_pow_dvd.mp hK)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg0 a)
    have hnot : ¬ δ ^ (k + 1) ∣ g := by
      intro ⟨q, hq⟩
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ g.orderAt a := by
        calc ((k + 1 : ℕ) : ℕ∞) = (k + 1 : ℕ∞) * δ.orderAt a := by
              rw [hord, mul_one]; norm_cast
          _ = (δ ^ (k + 1)).orderAt a := (orderAt_pow δ (k + 1) a).symm
          _ ≤ g.orderAt a := by rw [hq, orderAt_mul]; exact le_self_add
      rw [← hk] at hle
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
    intro htop
    have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ orderIrred δ g := htop ▸ le_top
    exact hnot (le_orderIrred_iff_pow_dvd.mp hk1)

private lemma not_domLL_self_of_forall_int_ne_zero {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {g : IntValuedEntire} (hg : ∀ n : ℤ, g (n : ℂ) ≠ 0) : ¬ domLL M g g := by
  intro hll
  rw [domLL_def] at hll
  have hle := hll 2 (by norm_num)
  rw [domLE_def] at hle
  obtain ⟨_, hgM, e, heM, hsub, hord⟩ := hle
  obtain ⟨δ, hδ_irr, hδe⟩ :=
    exists_irred_dvd_of_not_isUnit (not_isUnit_of_mem_proper hM.ne_top heM)
  have hδe_mem : δ ∈ irredDivisors e := mem_irredDivisors_iff.mpr ⟨hδ_irr, hδe⟩
  have hδ_g : δ ∣ g := (mem_irredDivisors_iff.mp (hsub hδe_mem).1).2
  have h1_le : 1 ≤ orderIrred δ g := one_le_orderIrred_iff.mpr hδ_g
  obtain ⟨m, hm⟩ :=
    ENat.ne_top_iff_exists.mp (orderIrred_ne_top_of_forall_int_ne_zero hδ_irr hg)
  have hle_2 : orderIrred δ (g ^ 2) ≤ orderIrred δ g := hord δ hδe_mem
  rw [orderIrred_pow hδ_irr, ← hm] at hle_2
  have h1m : 1 ≤ m := by exact_mod_cast (hm.symm ▸ h1_le)
  have h2m : 2 * m ≤ m := by exact_mod_cast hle_2
  omega

private lemma domLL_example_succ {p : ℤ} (hp : Prime p) {M : Ideal IntValuedEntire}
    (hle : cofiniteModIdeal p hp ≤ M) {k : ℕ} {f₀ f₁ : IntValuedEntire}
    (hf₀ : ∀ n : ℤ, f₀.intVal n = if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k))
    (hf₁ : ∀ n : ℤ, f₁.intVal n = if n.natAbs ≤ k + 1 then 1 else p ^ (n.natAbs ^ (k + 1))) :
    domLL M f₀ f₁ := by
  have hf₀M : f₀ ∈ M := hle (mem_cofiniteModIdeal_of_example_val hp hf₀)
  have hf₁M : f₁ ∈ M := hle (mem_cofiniteModIdeal_of_example_val hp hf₁)
  rw [domLL_def]
  intro N hN
  let M₀ := max (k + 1) N
  let e_int : ℤ → ℤ := fun n ↦ if n.natAbs ≤ M₀ then 1 else p
  have he_int_nz : ∀ n : ℤ, e_int n ≠ 0 := fun n ↦ by
    dsimp only [e_int]
    split_ifs
    · exact one_ne_zero
    · exact hp.ne_zero
  obtain ⟨e₀, he₀_nz, he₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun n ↦ (e_int n : ℂ)) (fun n ↦ Int.cast_ne_zero.mpr (he_int_nz n))
  let e : IntValuedEntire := ⟨e₀, fun n ↦ ⟨e_int n, he₀_eq n⟩⟩
  have he_to : e.toEntire = e₀ := rfl
  have he_apply : ∀ z : ℂ, e z = e₀ z := fun z ↦ by rw [← coe_toEntire, he_to]
  have he_val : ∀ n : ℤ, e.intVal n = e_int n := fun n ↦
    intVal_eq_iff.mpr (by rw [he_apply]; exact he₀_eq n)
  have he_cof : e ∈ cofiniteModIdeal p hp := by
    rw [mem_cofiniteModIdeal_iff]
    have hsub : {n : ℤ | Int.gcd (e.intVal n) p = 1} ⊆ Set.Icc (-(M₀ : ℤ)) (M₀ : ℤ) := by
      intro n hn
      simp only [mem_ofPred_eq, int_gcd_eq_one_iff_not_dvd hp, he_val n, e_int] at hn
      have hle_M : n.natAbs ≤ M₀ := by
        by_contra hgt
        push Not at hgt
        simp only [not_le_of_gt hgt, ↓reduceIte] at hn
        exact hn (dvd_refl p)
      rw [Set.mem_Icc]
      omega
    exact (Set.finite_Icc (-(M₀ : ℤ)) (M₀ : ℤ)).subset hsub
  have heM : e ∈ M := hle he_cof
  have hp_nat : Nat.Prime p.natAbs :=
    Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)
  have hord_le : ∀ δ ∈ irredDivisors e,
      δ ∣ f₁ ∧ δ ∣ f₀ ^ N ∧ orderIrred δ (f₀ ^ N) ≤ orderIrred δ f₁ := by
    intro δ hδ
    obtain ⟨hδ_irr, hδe⟩ := mem_irredDivisors_iff.mp hδ
    rcases irreducible_iff.mp hδ_irr with
        ⟨hδ_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, _, hzero, _⟩, _⟩
    · have hδe_n : δ.intVal n ∣ e.intVal n := by
        obtain ⟨q, hq⟩ := hδe
        exact ⟨q.intVal n, by rw [← intVal_mul, ← hq]⟩
      have hgt : M₀ < n.natAbs := by
        by_contra hle_M
        have he1 : e.intVal n = 1 := by
          rw [he_val n]; dsimp only [e_int]; simp only [not_lt.mp hle_M, ↓reduceIte]
        rw [he1] at hδe_n
        exact hpn.not_isUnit (isUnit_of_dvd_one hδe_n)
      have he_n : e.intVal n = p := by
        rw [he_val n]; dsimp only [e_int]; simp only [not_le_of_gt hgt, ↓reduceIte]
      rw [he_n] at hδe_n
      have hass : Associated (δ.intVal n) p := hpn.associated_of_dvd hp hδe_n
      have heq_dvd : ∀ (t : ℕ) (g : IntValuedEntire), δ ^ t ∣ g ↔ p ^ t ∣ g.intVal n := by
        intro t g
        constructor
        · intro ⟨q, hq⟩
          exact (Associated.pow_pow hass).dvd_iff_dvd_left.mp
            ⟨q.intVal n, by rw [← intVal_pow, ← intVal_mul, ← hq]⟩
        · intro hpt
          exact dvd_pow_of_irred_intPrime hpn.ne_zero hδ_nz rfl hrest
            ((Associated.pow_pow hass).dvd_iff_dvd_left.mpr hpt)
      have hnk : k < n.natAbs :=
        lt_of_le_of_lt (Nat.le_trans (Nat.le_succ k) (le_max_left _ _)) hgt
      have hnk1 : k + 1 < n.natAbs := lt_of_le_of_lt (le_max_left _ _) hgt
      have hnN : N < n.natAbs := lt_of_le_of_lt (le_max_right _ _) hgt
      have hf₀N_val : (f₀ ^ N).intVal n = p ^ (N * n.natAbs ^ k) := by
        rw [intVal_pow, hf₀ n]
        simp only [not_le_of_gt hnk, ↓reduceIte, ← pow_mul, mul_comm]
      have hf₁_val : f₁.intVal n = p ^ (n.natAbs ^ (k + 1)) := by
        rw [hf₁ n]
        simp only [not_le_of_gt hnk1, ↓reduceIte]
      have hexp_le : N * n.natAbs ^ k ≤ n.natAbs ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hnN.le
      have hexp_pos : 0 < N * n.natAbs ^ k := Nat.mul_pos hN (Nat.pow_pos (by omega))
      have hdvd_f₀N : δ ∣ f₀ ^ N := by
        simpa using (heq_dvd 1 (f₀ ^ N)).mpr (by
          rw [hf₀N_val, pow_one]; exact dvd_pow_self p hexp_pos.ne')
      have hdvd_f₁ : δ ∣ f₁ := by
        simpa using (heq_dvd 1 f₁).mpr (by
          rw [hf₁_val, pow_one]; exact dvd_pow_self p (by omega))
      have hord_delta : orderIrred δ (f₀ ^ N) ≤ orderIrred δ f₁ := by
        rw [orderIrred_def, orderIrred_def]
        refine sSup_le_sSup ?_
        rintro x ⟨t, rfl, ht⟩
        refine ⟨t, rfl, (heq_dvd t f₁).mpr ?_⟩
        have ht0 := (heq_dvd t (f₀ ^ N)).mp ht
        rw [hf₀N_val] at ht0
        rw [hf₁_val]
        have hnat_dvd : p.natAbs ^ t ∣ p.natAbs ^ (N * n.natAbs ^ k) := by
          simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr ht0
        have ht_le : t ≤ N * n.natAbs ^ k :=
          (Nat.pow_dvd_pow_iff_le_right hp_nat.one_lt).mp hnat_dvd
        exact pow_dvd_pow p (ht_le.trans hexp_le)
      exact ⟨hdvd_f₁, hdvd_f₀N, hord_delta⟩
    · exfalso
      obtain ⟨q, hq⟩ := hδe
      have ha0 : δ a = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton a)
      exact he₀_nz a (by rw [← he_apply a, hq, mul_apply, ha0, zero_mul])
  rw [domLE_def]
  refine ⟨Ideal.pow_mem_of_mem M hf₀M N hN, hf₁M, e, heM, fun δ hδe ↦ ?_, fun δ hδe ↦
    (hord_le δ hδe).2.2⟩
  have hδ_irr : Irreducible δ := (mem_irredDivisors_iff.mp hδe).1
  exact ⟨mem_irredDivisors_iff.mpr ⟨hδ_irr, (hord_le δ hδe).1⟩,
    mem_irredDivisors_iff.mpr ⟨hδ_irr, (hord_le δ hδe).2.1⟩⟩

/-- **Counterexample to inclusion direction in Example 3.17** (`main.tex:394`,
`arXiv:2110.12872`): for any prime $p$, maximal ideal $M \supseteq I$, and functions $f_k, f_{k+1}
\in M$ with $f_j(n) = 1$ for $|n| \le j$ and $f_j(n) = p^{|n|^j}$ for $|n| > j$, we have
$f_{k+1} \gg f_k$, yet $P_{f_k} \not\subseteq P_{f_{k+1}}$; instead $P_{f_{k+1}} \subsetneq
P_{f_k}$. -/
theorem not_domPrimeIdeal_strictMono_example {p : ℤ} (hp : Prime p)
    {M : Ideal IntValuedEntire} (hM : M.IsMaximal) (hle : cofiniteModIdeal p hp ≤ M)
    {k : ℕ} {f₀ f₁ : IntValuedEntire}
    (hf₀ : ∀ n : ℤ, f₀.intVal n = if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k))
    (hf₁ : ∀ n : ℤ, f₁.intVal n = if n.natAbs ≤ k + 1 then 1 else p ^ (n.natAbs ^ (k + 1)))
    (hf₀M : f₀ ∈ M) (hf₁M : f₁ ∈ M) :
    domLL M f₀ f₁ ∧
    ¬ domPrimeIdeal M hM {f₀} (Set.singleton_subset_iff.mpr hf₀M) ≤
        domPrimeIdeal M hM {f₁} (Set.singleton_subset_iff.mpr hf₁M) ∧
    domPrimeIdeal M hM {f₁} (Set.singleton_subset_iff.mpr hf₁M) <
      domPrimeIdeal M hM {f₀} (Set.singleton_subset_iff.mpr hf₀M) := by
  have hll : domLL M f₀ f₁ := domLL_example_succ hp hle hf₀ hf₁
  have hle_dom : domLE M f₀ f₁ := by simpa using (domLL_def M f₀ f₁).mp hll 1 one_pos
  have hf₁_nz : ∀ n : ℤ, f₁ (n : ℂ) ≠ 0 := fun n hn0 ↦ by
    have h0 : f₁.intVal n = 0 := intVal_eq_zero_iff.mpr hn0
    rw [hf₁ n] at h0
    split_ifs at h0
    · norm_num at h0
    · exact pow_ne_zero _ hp.ne_zero h0
  have hf₁_in_P₀ : f₁ ∈ domPrimeIdeal M hM {f₀} (Set.singleton_subset_iff.mpr hf₀M) := by
    rw [mem_domPrimeIdeal_iff]
    refine ⟨hf₁M, fun g hg ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hg]
    exact hll
  have hf₁_not_P₁ : f₁ ∉ domPrimeIdeal M hM {f₁} (Set.singleton_subset_iff.mpr hf₁M) := by
    rw [mem_domPrimeIdeal_iff, not_and]
    intro _ hforall
    exact not_domLL_self_of_forall_int_ne_zero hM hf₁_nz (hforall f₁ rfl)
  have hnot_le : ¬ domPrimeIdeal M hM {f₀} (Set.singleton_subset_iff.mpr hf₀M) ≤
      domPrimeIdeal M hM {f₁} (Set.singleton_subset_iff.mpr hf₁M) := fun hsub ↦
    hf₁_not_P₁ (hsub hf₁_in_P₀)
  have hlt : domPrimeIdeal M hM {f₁} (Set.singleton_subset_iff.mpr hf₁M) <
      domPrimeIdeal M hM {f₀} (Set.singleton_subset_iff.mpr hf₀M) := by
    rw [domPrimeIdeal_singleton hM hf₁M, domPrimeIdeal_singleton hM hf₀M]
    refine lt_of_le_of_ne (domPrimeSingleIdeal_antitone hM hf₀M hf₁M hle_dom) fun heq ↦ ?_
    rw [← domPrimeIdeal_singleton hM hf₁M, ← domPrimeIdeal_singleton hM hf₀M] at heq
    exact hnot_le heq.ge
  exact ⟨hll, hnot_le, hlt⟩

/-- **Repaired Example 3.17 (strictly descending prime chain)** (`main.tex:383-395`,
`arXiv:2110.12872`): for any prime $p$ and maximal ideal $M \supseteq I$, choosing $f_k \in M$
with $f_k(n) = 1$ for $|n| \le k$ and $f_k(n) = p^{|n|^k}$ for $|n| > k$ yields $f_{k+1} \gg f_k$
and a strictly descending chain $P_{f_{k+1}} \subsetneq P_{f_k}$ of prime ideals. -/
theorem exists_strictAnti_domPrimeIdeal_chain {p : ℤ} (hp : Prime p)
    {M : Ideal IntValuedEntire} (hM : M.IsMaximal) (hle : cofiniteModIdeal p hp ≤ M) :
    ∃ (f : ℕ → IntValuedEntire) (hf : ∀ k : ℕ, f k ∈ M),
      (∀ (k : ℕ) (n : ℤ),
        (f k).intVal n = if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k)) ∧
      (∀ k : ℕ, domLL M (f k) (f (k + 1))) ∧
      StrictAnti (fun k : ℕ ↦
        domPrimeIdeal M hM {f k} (Set.singleton_subset_iff.mpr (hf k))) := by
  classical
  have hex : ∀ k : ℕ, ∃ fk : IntValuedEntire,
      ∀ n : ℤ, fk.intVal n = if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k) := fun k ↦
    exists_intVal_eq fun n ↦ if n.natAbs ≤ k then 1 else p ^ (n.natAbs ^ k)
  choose f hf_val using hex
  have hfM : ∀ k : ℕ, f k ∈ M := fun k ↦
    hle (mem_cofiniteModIdeal_of_example_val hp (hf_val k))
  refine ⟨f, hfM, hf_val, fun k ↦ domLL_example_succ hp hle (hf_val k) (hf_val (k + 1)), ?_⟩
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  exact (not_domPrimeIdeal_strictMono_example hp hM hle
    (hf_val k) (hf_val (k + 1)) (hfM k) (hfM (k + 1))).2.2

/-- **Infinite Krull dimension** (`Example 3.17`, `arXiv:2110.12872`): the ring $\mathfrak{A}$ has
infinite Krull dimension ($\mathrm{Kdim}(\mathfrak{A}) = \infty$). -/
theorem ringKrullDim_eq_top : ringKrullDim IntValuedEntire = ⊤ := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (cofiniteModIdeal 2 Int.prime_two)
    (cofiniteModIdeal_ne_top Int.prime_two)
  obtain ⟨f, hfM, _, _, hanti⟩ :=
    exists_strictAnti_domPrimeIdeal_chain Int.prime_two hM hle
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun n ↦ ?_
  let P : ℕ → PrimeSpectrum IntValuedEntire := fun k ↦
    ⟨domPrimeIdeal M hM {f k} (Set.singleton_subset_iff.mpr (hfM k)),
      isPrime_domPrimeIdeal hM _⟩
  let s : LTSeries (PrimeSpectrum IntValuedEntire) :=
    { length := n
      toFun := fun i ↦ P (n - i.val)
      step := fun i ↦ by
        change (P (n - i.val)).asIdeal < (P (n - (i.val + 1))).asIdeal
        exact hanti (by omega) }
  simpa [s, ringKrullDim] using Order.LTSeries.length_le_krullDim s

end ExampleAndKrullDimension

end IntValuedEntire

end Papers.arxiv_2110_12872
