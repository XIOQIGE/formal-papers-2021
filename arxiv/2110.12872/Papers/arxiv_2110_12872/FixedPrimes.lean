module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.FixedIdeals
public import Papers.arxiv_2110_12872.IrredDivisorOrders

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Classification of Fixed Prime Ideals and Prime-Maximal Intervals in $\mathfrak{A}$

This module formalizes Theorem 3.5 (``, `main.tex:195-201`) and Corollary 3.6
(`main.tex:211-213`) of Béchir Amri, *On the structure of the ring of integer-valued entire
functions* (`arXiv:2110.12872`), classifying nonzero prime ideals of $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`) whose elements share a common irreducible divisor
and describing the prime-maximal intervals around $P_n$ and $M_{n, p}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.fixed_prime_ideal_classification`
* `IntValuedEntire.fixedZeroIdeal_lt_fixedModIdeal`
* `IntValuedEntire.unique_prime_lt_fixedModIdeal`
* `IntValuedEntire.existsUnique_prime_lt_fixedModIdeal`
* `IntValuedEntire.isMaximal_of_fixedZeroIdeal_le`
* `IntValuedEntire.isMaximal_and_fixedZeroIdeal_le_iff`

## Source correspondence

Corresponds to Section 3 (`main.tex:195-225`) of `arXiv:2110.12872`:
* Theorem 3.5 (``, `main.tex:195-201`):
  `IntValuedEntire.fixed_prime_ideal_classification`.
* Corollary 3.6 (`main.tex:211-213`): `IntValuedEntire.fixedZeroIdeal_lt_fixedModIdeal`,
  `IntValuedEntire.unique_prime_lt_fixedModIdeal`,
  `IntValuedEntire.existsUnique_prime_lt_fixedModIdeal`,
  `IntValuedEntire.isMaximal_of_fixedZeroIdeal_le`,
  `IntValuedEntire.isMaximal_and_fixedZeroIdeal_le_iff`.

## Formalization Notes

None for this module; note that Theorem `` (`main.tex:195-201`) tacitly assumes
$P \neq (0)$ in part (i) (the zero ideal has $\bigcap_{f \in (0)} \Pi(f) = \Pi(0) \neq \emptyset$
and $\bigcap_{f \in (0)} Z(f) = \mathbb{C} \neq \emptyset$, while every point-vanishing ideal
$M_a$ is nonzero).
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section FixedPrimesClassification

private lemma nat_prime_natAbs_of_prime {p : ℤ} (hp : Prime p) : Nat.Prime p.natAbs :=
  Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)

/-- **Theorem 3.5** (`arXiv:2110.12872`, ``): let $P \neq (0)$ be a prime ideal of
$\mathfrak{A}$ such that $\bigcap_{f \in P} \Pi(f) \neq \emptyset$.
(i) If $\bigcap_{f \in P} Z(f) \neq \emptyset$, then $P = \{f \in \mathfrak{A} \mid f(a) = 0\}$
for some $a \in \mathbb{C}$.
(ii) If $\bigcap_{f \in P} Z(f) = \emptyset$, then $P = \{f \in \mathfrak{A} \mid p \mid f(n)\}$
for some $n \in \mathbb{Z}$ and prime integer $p$. -/
theorem fixed_prime_ideal_classification {P : Ideal IntValuedEntire} (hP : P.IsPrime)
    (hPne : P ≠ ⊥) (hPi : (⋂ f ∈ (P : Set IntValuedEntire), irredDivisors f).Nonempty) :
    ((⋂ f ∈ (P : Set IntValuedEntire), f.zeroSet).Nonempty →
      ∃ a : ℂ, P = fixedZeroIdeal a) ∧
    ((⋂ f ∈ (P : Set IntValuedEntire), f.zeroSet) = ∅ →
      ∃ n p : ℤ, Prime p ∧ P = fixedModIdeal n p) := by
  constructor
  · rintro ⟨a, ha⟩
    have ha_mem : ∀ f ∈ P, f a = 0 := fun f hf ↦ mem_zeroSet_iff.mp (mem_iInter₂.mp ha f hf)
    have hP_le : P ≤ fixedZeroIdeal a := fun f hf ↦ mem_fixedZeroIdeal_iff.mpr (ha_mem f hf)
    have hex_nz : ∃ f ∈ P, f ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hPne (eq_bot_iff.mpr h0)
    obtain ⟨f, hfP, hf0⟩ := hex_nz
    refine ⟨a, ?_⟩
    by_cases ha_int : ∃ n : ℤ, a = n
    · obtain ⟨n, rfl⟩ := ha_int
      have hfn0 : f (n : ℂ) = 0 := ha_mem f hfP
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf0 (n : ℂ))
      have hlin_nz :
          (Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) ^ r ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have := congrArg (fun g : Complex.EntireFunction ↦ g ((n : ℂ) + 1)) h0
        simp at this
      have hdvd_ent :
          (Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) ^ r ∣
            f.toEntire :=
        (Complex.EntireFunction.dvd_iff_forall_orderAt_le hlin_nz).mpr fun z ↦ by
          rw [Complex.EntireFunction.orderAt_pow]
          rcases eq_or_ne z (n : ℂ) with rfl | hzn
          · rw [Complex.EntireFunction.orderAt_coord_sub_self, mul_one, ← orderAt_def, ← hr]
          · rw [Complex.EntireFunction.orderAt_coord_sub_of_ne hzn, mul_zero]; exact bot_le
      obtain ⟨ℓ, hℓ⟩ := hdvd_ent
      have hℓ_nz : ℓ (n : ℂ) ≠ 0 := by
        intro h0
        have hord_ℓ : 0 < ℓ.orderAt (n : ℂ) := Complex.EntireFunction.orderAt_pos_iff.mpr h0
        have hord_eq : f.orderAt (n : ℂ) =
            ((Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) ^ r).orderAt
              (n : ℂ) + ℓ.orderAt (n : ℂ) := by
          rw [orderAt_def, hℓ, Complex.EntireFunction.orderAt_mul]
        rw [Complex.EntireFunction.orderAt_pow, Complex.EntireFunction.orderAt_coord_sub_self,
          mul_one, ← hr] at hord_eq
        have hℓ0 : ℓ ≠ 0 := fun h ↦
          hf0 (toEntire_injective (by rw [hℓ, h, mul_zero, toEntire_zero]))
        obtain ⟨nℓ, hnℓ⟩ := ENat.ne_top_iff_exists.mp (Complex.EntireFunction.orderAt_ne_top hℓ0 _)
        rw [← hnℓ] at hord_eq hord_ℓ
        have : r = r + nℓ := WithTop.coe_injective (by exact_mod_cast hord_eq)
        have : 0 < nℓ := by exact_mod_cast hord_ℓ
        omega
      obtain ⟨α, _, hα_eq⟩ := exists_isUnit_entire_apply_int_eq
        (a := fun k ↦ if k = n then (ℓ (n : ℂ))⁻¹ else ((k : ℂ) - n) ^ r)
        (fun k ↦ by
          split_ifs with hk
          · exact inv_ne_zero hℓ_nz
          · exact pow_ne_zero r (sub_ne_zero.mpr (by exact_mod_cast hk)))
      have hαℓ_mem : ∀ k : ℤ, ∃ m : ℤ, (α * ℓ) (k : ℂ) = m := fun k ↦ by
        by_cases hkn : k = n
        · subst hkn
          refine ⟨1, ?_⟩
          rw [Complex.EntireFunction.mul_apply, hα_eq k]
          simp only [↓reduceIte, inv_mul_cancel₀ hℓ_nz, Int.cast_one]
        · refine ⟨f.intVal k, ?_⟩
          have hfk_eq : f (k : ℂ) = ((k : ℂ) - n) ^ r * ℓ (k : ℂ) := by
            have := congrArg (fun g : Complex.EntireFunction ↦ g (k : ℂ)) hℓ
            simpa using this
          rw [Complex.EntireFunction.mul_apply, hα_eq k]
          simp only [hkn, ↓reduceIte, ← hfk_eq, coe_intVal]
      let q_entire := (Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) * α
      have hq_mem : ∀ k : ℤ, ∃ m : ℤ, q_entire (k : ℂ) = m := fun k ↦ by
        by_cases hkn : k = n
        · subst hkn
          exact ⟨0, by simp [q_entire]⟩
        · refine ⟨(k - n) ^ (r + 1), ?_⟩
          simp only [q_entire, Complex.EntireFunction.mul_apply, Complex.EntireFunction.sub_apply,
            Complex.EntireFunction.coord_apply, Complex.EntireFunction.const_apply, hα_eq k,
            hkn, ↓reduceIte]
          push_cast; ring
      let q : IntValuedEntire := ⟨q_entire, hq_mem⟩
      let αℓ : IntValuedEntire := ⟨α * ℓ, hαℓ_mem⟩
      have hαℓ_to : αℓ.toEntire = α * ℓ := rfl
      have hαℓ_not_P : αℓ ∉ P := fun hmem ↦ by
        have h0 := hP_le hmem
        rw [mem_fixedZeroIdeal_iff] at h0
        have h1 : αℓ (n : ℂ) = 1 := by
          rw [← coe_toEntire, hαℓ_to, Complex.EntireFunction.mul_apply, hα_eq n]
          simp only [↓reduceIte, inv_mul_cancel₀ hℓ_nz]
        rw [h1] at h0
        exact one_ne_zero h0
      have h_lin_to : (coord - (n : IntValuedEntire)).toEntire =
          Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ) := by
        ext z
        simp
      have hpow_mem : (coord - (n : IntValuedEntire)) ^ (r + 1) * αℓ ∈ P := by
        have h_eq : (coord - (n : IntValuedEntire)) ^ (r + 1) * αℓ = q * f :=
          toEntire_injective (by
            have hq_to : q.toEntire = q_entire := rfl
            rw [toEntire_mul, toEntire_pow, h_lin_to, hαℓ_to, toEntire_mul, hq_to]
            dsimp only [q_entire]
            rw [hℓ, pow_succ']
            ring)
        rw [h_eq]
        exact P.mul_mem_left q hfP
      have hpow_P : (coord - (n : IntValuedEntire)) ^ (r + 1) ∈ P :=
        (hP.mem_or_mem hpow_mem).resolve_right hαℓ_not_P
      have hlin_P : coord - (n : IntValuedEntire) ∈ P := hP.mem_of_pow_mem (r + 1) hpow_P
      refine le_antisymm hP_le fun b hb ↦ ?_
      have hbn0 : b (n : ℂ) = 0 := mem_fixedZeroIdeal_iff.mp hb
      obtain ⟨a₀, ha₀⟩ := Complex.EntireFunction.exists_eq_sub_mul_of_apply_eq_zero hbn0
      obtain ⟨β₀, _, hβ₀_eq⟩ := exists_isUnit_entire_apply_int_eq
        (a := fun k ↦ if k = n then (1 : ℂ) else (k : ℂ) - n)
        (fun k ↦ by
          split_ifs with hk
          · exact one_ne_zero
          · exact sub_ne_zero.mpr (by exact_mod_cast hk))
      have hβ_mem : ∀ k : ℤ, ∃ m : ℤ, β₀ (k : ℂ) = m := fun k ↦ by
        by_cases hkn : k = n
        · subst hkn
          exact ⟨1, by rw [hβ₀_eq k]; simp only [↓reduceIte, Int.cast_one]⟩
        · exact ⟨k - n, by rw [hβ₀_eq k]; simp only [hkn, ↓reduceIte]; push_cast; rfl⟩
      let β : IntValuedEntire := ⟨β₀, hβ_mem⟩
      have hβ_to : β.toEntire = β₀ := rfl
      have hβa₀b_mem : ∀ k : ℤ, ∃ m : ℤ, (β₀ * a₀ * b.toEntire) (k : ℂ) = m := fun k ↦ by
        by_cases hkn : k = n
        · subst hkn
          exact ⟨0, by simp [coe_toEntire, hbn0]⟩
        · refine ⟨b.intVal k * b.intVal k, ?_⟩
          have hbk : b (k : ℂ) = ((k : ℂ) - n) * a₀ (k : ℂ) := by
            have := congrArg (fun g : Complex.EntireFunction ↦ g (k : ℂ)) ha₀
            simpa using this
          rw [Complex.EntireFunction.mul_apply, Complex.EntireFunction.mul_apply, coe_toEntire,
            hβ₀_eq k]
          simp only [hkn, ↓reduceIte, ← hbk, ← coe_intVal, Int.cast_mul]
      let c : IntValuedEntire := ⟨β₀ * a₀ * b.toEntire, hβa₀b_mem⟩
      have hc_to : c.toEntire = β₀ * a₀ * b.toEntire := rfl
      have hβb2 : β * b ^ 2 = (coord - (n : IntValuedEntire)) * c := toEntire_injective (by
        rw [toEntire_mul, toEntire_pow, hβ_to, toEntire_mul, h_lin_to, hc_to]
        calc β₀ * (b.toEntire ^ 2)
            = β₀ * (b.toEntire * b.toEntire) := by rw [sq]
          _ = β₀ * (((Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) * a₀)
              * b.toEntire) := by rw [← ha₀]
          _ = (Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) *
              (β₀ * a₀ * b.toEntire) := by ring)
      have hβ_not_P : β ∉ P := fun hmem ↦ by
        have h0 := mem_fixedZeroIdeal_iff.mp (hP_le hmem)
        rw [← coe_toEntire, hβ_to, hβ₀_eq n] at h0
        simp only [↓reduceIte] at h0
        exact one_ne_zero h0
      have hb2_P : b ^ 2 ∈ P := (hP.mem_or_mem (by
        rw [hβb2]; exact P.mul_mem_right c hlin_P)).resolve_left hβ_not_P
      exact hP.mem_of_pow_mem 2 hb2_P
    · have ha_nint : ∀ k : ℤ, a ≠ k := fun k hk ↦ ha_int ⟨k, hk⟩
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf0 a)
      obtain ⟨δ, hδ_zero, hδ_ord, hδ_int, _⟩ := exists_irred_zero a ha_nint
      have hpow_dvd : δ ^ r ∣ f := dvd_pow_of_irred_zero hδ_zero hδ_ord
        (fun k ↦ Or.inl (hδ_int k)) (by rw [← hr])
      obtain ⟨q, hq⟩ := hpow_dvd
      have hqa_nz : q a ≠ 0 := by
        intro hq0
        have hord_q : 0 < q.orderAt a := orderAt_pos_iff.mpr hq0
        have hord_eq : f.orderAt a = (δ ^ r).orderAt a + q.orderAt a := by
          rw [hq, orderAt_mul]
        rw [orderAt_pow, hδ_ord, mul_one, ← hr] at hord_eq
        have hq0' : q ≠ 0 := fun h0 ↦ hf0 (by rw [hq, h0, mul_zero])
        obtain ⟨nq, hnq⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hq0' a)
        rw [← hnq] at hord_eq hord_q
        have : r = r + nq := WithTop.coe_injective (by exact_mod_cast hord_eq)
        have : 0 < nq := by exact_mod_cast hord_q
        omega
      have hq_not_P : q ∉ P := fun hqP ↦ hqa_nz (ha_mem q hqP)
      have hpow_P : δ ^ r ∈ P := (hP.mem_or_mem (hq ▸ hfP)).resolve_right hq_not_P
      have hδ_P : δ ∈ P := hP.mem_of_pow_mem r hpow_P
      refine le_antisymm hP_le fun b hb ↦ ?_
      have hb_dvd : δ ∣ b := (dvd_iff_of_forall_intVal_isUnit (fun k ↦ Or.inl (hδ_int k))).mpr
        fun z ↦ by
          rcases eq_or_ne z a with rfl | hza
          · rw [hδ_ord]
            exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr (mem_fixedZeroIdeal_iff.mp hb))
          · have hdz : δ z ≠ 0 := fun h0 ↦
              hza (mem_singleton_iff.mp (hδ_zero ▸ mem_zeroSet_iff.mpr h0))
            rw [orderAt_eq_zero_iff.mpr hdz]; exact bot_le
      obtain ⟨c, rfl⟩ := hb_dvd
      exact P.mul_mem_right c hδ_P
  · intro hempty
    obtain ⟨δ, hδ⟩ := hPi
    have hδ_mem : ∀ f ∈ P, Irreducible δ ∧ δ ∣ f := fun f hf ↦ mem_irredDivisors_iff.mp
      (mem_iInter₂.mp hδ f hf)
    have hδ_irr : Irreducible δ := (hδ_mem 0 P.zero_mem).1
    rcases irreducible_iff.mp hδ_irr with
        ⟨hδ_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, _, hzero, _⟩, _⟩
    · refine ⟨n, δ.intVal n, hpn, ?_⟩
      have hP_le : P ≤ fixedModIdeal n (δ.intVal n) := fun f hf ↦ mem_fixedModIdeal_iff.mpr (by
        obtain ⟨q, hq⟩ := (hδ_mem f hf).2
        exact ⟨q.intVal n, by rw [← intVal_mul, ← hq]⟩)
      have hex_fnz : ∃ f ∈ P, f (n : ℂ) ≠ 0 := by
        by_contra h0
        push Not at h0
        have hmem : (n : ℂ) ∈ ⋂ f ∈ (P : Set IntValuedEntire), f.zeroSet :=
          mem_iInter₂.mpr fun f hf ↦ mem_zeroSet_iff.mpr (h0 f hf)
        rw [hempty] at hmem
        exact hmem
      obtain ⟨f, hfP, hfn0⟩ := hex_fnz
      have hf_int_nz : f.intVal n ≠ 0 := fun h0 ↦ hfn0 (intVal_eq_zero_iff.mp h0)
      have hp_nat : Nat.Prime (δ.intVal n).natAbs := nat_prime_natAbs_of_prime hpn
      let r := (f.intVal n).natAbs.factorization (δ.intVal n).natAbs
      have hr_dvd : (δ.intVal n) ^ r ∣ f.intVal n := Int.natAbs_dvd_natAbs.mp (by
        rw [Int.natAbs_pow]
        exact Nat.ordProj_dvd _ _)
      have hnot_succ : ¬ (δ.intVal n) ^ (r + 1) ∣ f.intVal n := fun h ↦ by
        have hnat : ((δ.intVal n).natAbs) ^ (r + 1) ∣ (f.intVal n).natAbs := by
          simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
        have hle := (hp_nat.pow_dvd_iff_le_factorization
          (Int.natAbs_ne_zero.mpr hf_int_nz)).mp hnat
        omega
      have hpow_dvd : δ ^ r ∣ f := dvd_pow_of_irred_intPrime hpn.ne_zero hδ_nz rfl hrest hr_dvd
      obtain ⟨q, hq⟩ := hpow_dvd
      have hq_not_mod : ¬ δ.intVal n ∣ q.intVal n := fun hqd ↦ by
        apply hnot_succ
        have hfq_n : f.intVal n = (δ.intVal n) ^ r * q.intVal n := by
          rw [← intVal_pow, ← intVal_mul, ← hq]
        rw [hfq_n, pow_succ]
        exact mul_dvd_mul_left _ hqd
      have hq_not_P : q ∉ P := fun hqP ↦ hq_not_mod (mem_fixedModIdeal_iff.mp (hP_le hqP))
      have hpow_P : δ ^ r ∈ P := (hP.mem_or_mem (hq ▸ hfP)).resolve_right hq_not_P
      have hδ_P : δ ∈ P := hP.mem_of_pow_mem r hpow_P
      refine le_antisymm hP_le fun b hb ↦ ?_
      have hb_dvd : δ ∣ b := by
        simpa using dvd_pow_of_irred_intPrime hpn.ne_zero hδ_nz rfl hrest (m := 1)
          (by simpa using mem_fixedModIdeal_iff.mp hb)
      obtain ⟨c, rfl⟩ := hb_dvd
      exact P.mul_mem_right c hδ_P
    · exfalso
      have hmem : a ∈ ⋂ f ∈ (P : Set IntValuedEntire), f.zeroSet := by
        refine mem_iInter₂.mpr fun f hf ↦ mem_zeroSet_iff.mpr ?_
        obtain ⟨q, hq⟩ := (hδ_mem f hf).2
        have ha0 : δ a = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton a)
        rw [hq, mul_apply, ha0, zero_mul]
      rw [hempty] at hmem
      exact hmem

/-- For $n \in \mathbb{Z}$ and a prime integer $p$, the point-vanishing ideal $P_n$ is strictly
contained in the modular maximal ideal $M_{n, p}$. -/
theorem fixedZeroIdeal_lt_fixedModIdeal (n : ℤ) {p : ℤ} (hp : Prime p) :
    fixedZeroIdeal (n : ℂ) < fixedModIdeal n p := by
  refine lt_of_le_of_ne (fun f hf ↦ mem_fixedModIdeal_iff.mpr (by
    rw [intVal_eq_zero_iff.mpr (mem_fixedZeroIdeal_iff.mp hf)]; exact dvd_zero p)) fun heq ↦ ?_
  have hp_mem : (p : IntValuedEntire) ∈ fixedModIdeal n p := mem_fixedModIdeal_iff.mpr (by simp)
  rw [← heq, mem_fixedZeroIdeal_iff, intCast_apply] at hp_mem
  exact hp.ne_zero (by exact_mod_cast hp_mem)

/-- **Corollary 3.6** (first part, `arXiv:2110.12872`): for $n \in \mathbb{Z}$ and a prime integer
$p$, any nonzero prime ideal strictly contained in $M_{n, p}$ equals
$P_n = \{f \in \mathfrak{A} \mid f(n) = 0\}$. -/
theorem unique_prime_lt_fixedModIdeal (n : ℤ) {p : ℤ} (hp : Prime p) :
    ∀ P : Ideal IntValuedEntire,
      P.IsPrime → P ≠ ⊥ → P < fixedModIdeal n p → P = fixedZeroIdeal (n : ℂ) := by
  intro P hP hPne hPlt
  have hP_le_zero : P ≤ fixedZeroIdeal (n : ℂ) := by
    intro f hfP
    rw [mem_fixedZeroIdeal_iff]
    by_contra hfn0
    have hfn_int0 : f.intVal n ≠ 0 := fun h0 ↦ hfn0 (intVal_eq_zero_iff.mp h0)
    have hp_nat : Nat.Prime p.natAbs := nat_prime_natAbs_of_prime hp
    let r := (f.intVal n).natAbs.factorization p.natAbs
    have hr_dvd : p ^ r ∣ f.intVal n := Int.natAbs_dvd_natAbs.mp (by
      rw [Int.natAbs_pow]
      exact Nat.ordProj_dvd _ _)
    have hnot_succ : ¬ p ^ (r + 1) ∣ f.intVal n := fun h ↦ by
      have hnat : p.natAbs ^ (r + 1) ∣ (f.intVal n).natAbs := by
        simpa only [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
      have hle := (hp_nat.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr hfn_int0)).mp hnat
      omega
    obtain ⟨h, hh_nz, hh_n, hh_rest, _⟩ := exists_irred_intPrime n hp
    have hpow_dvd : h ^ r ∣ f := dvd_pow_of_irred_intPrime hp.ne_zero hh_nz hh_n
      (fun k hk ↦ Or.inl (hh_rest k hk)) hr_dvd
    obtain ⟨g, hfg⟩ := hpow_dvd
    have hg_not_mod : ¬ p ∣ g.intVal n := fun hgd ↦ by
      apply hnot_succ
      have heq_n : f.intVal n = p ^ r * g.intVal n := by
        have := congrArg (fun u : IntValuedEntire ↦ u.intVal n) hfg
        simpa only [intVal_mul, intVal_pow, hh_n] using this
      rw [heq_n, pow_succ]
      exact mul_dvd_mul_left _ hgd
    have hg_not_P : g ∉ P := fun hgP ↦ hg_not_mod (mem_fixedModIdeal_iff.mp (hPlt.le hgP))
    have hpow_P : h ^ r ∈ P := (hP.mem_or_mem (hfg ▸ hfP)).resolve_right hg_not_P
    have hh_P : h ∈ P := hP.mem_of_pow_mem r hpow_P
    have hmod_le : fixedModIdeal n p ≤ P := fun u hu ↦ by
      have hu_dvd : h ∣ u := by
        simpa using dvd_pow_of_irred_intPrime hp.ne_zero hh_nz hh_n
          (fun k hk ↦ Or.inl (hh_rest k hk)) (m := 1) (by simpa using mem_fixedModIdeal_iff.mp hu)
      obtain ⟨c, rfl⟩ := hu_dvd
      exact P.mul_mem_right c hh_P
    exact hPlt.ne (le_antisymm hPlt.le hmod_le)
  obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr⟩ := exists_irred_intPrime n Int.prime_two
  have hPi : (⋂ f ∈ (P : Set IntValuedEntire), irredDivisors f).Nonempty := by
    refine ⟨δ, mem_iInter₂.mpr fun f hfP ↦ mem_irredDivisors_iff.mpr ⟨hδ_irr, ?_⟩⟩
    have hfn0 : f (n : ℂ) = 0 := mem_fixedZeroIdeal_iff.mp (hP_le_zero hfP)
    simpa using dvd_pow_of_irred_intPrime (by norm_num) hδ_nz hδ_n
      (fun k hk ↦ Or.inl (hδ_rest k hk)) (m := 1)
      (by rw [pow_one, intVal_eq_zero_iff.mpr hfn0]; exact dvd_zero _)
  have hZ : (⋂ f ∈ (P : Set IntValuedEntire), f.zeroSet).Nonempty :=
    ⟨(n : ℂ), mem_iInter₂.mpr fun f hfP ↦ mem_zeroSet_iff.mpr
      (mem_fixedZeroIdeal_iff.mp (hP_le_zero hfP))⟩
  obtain ⟨a, ha⟩ := (fixed_prime_ideal_classification hP hPne hPi).1 hZ
  have han : a = (n : ℂ) := by
    by_contra hne
    have hPa : fixedZeroIdeal a ≤ fixedZeroIdeal (n : ℂ) := ha ▸ hP_le_zero
    by_cases ha_int : ∃ m : ℤ, a = m
    · obtain ⟨m, rfl⟩ := ha_int
      have hm_ne : m ≠ n := fun h ↦ hne (by rw [h])
      have hmem : coord - (m : IntValuedEntire) ∈ fixedZeroIdeal (m : ℂ) := by simp
      have h0 := mem_fixedZeroIdeal_iff.mp (hPa hmem)
      simp [sub_eq_zero] at h0
      exact hm_ne (by exact_mod_cast h0.symm)
    · obtain ⟨δ', hδ'_zero, _, _, _⟩ := exists_irred_zero a (fun k hk ↦ ha_int ⟨k, hk⟩)
      have hmem : δ' ∈ fixedZeroIdeal a :=
        mem_fixedZeroIdeal_iff.mpr (mem_zeroSet_iff.mp (hδ'_zero ▸ mem_singleton a))
      have h0 := mem_fixedZeroIdeal_iff.mp (hPa hmem)
      have heq := mem_singleton_iff.mp (hδ'_zero ▸ mem_zeroSet_iff.mpr h0)
      exact hne heq.symm
  rw [ha, han]

/-- **Corollary 3.6** (uniqueness part, `arXiv:2110.12872`): for $n \in \mathbb{Z}$ and a prime
integer $p$, there is a unique nonzero prime ideal of $\mathfrak{A}$ strictly contained in
$M_{n, p}$, namely $P_n = \{f \in \mathfrak{A} \mid f(n) = 0\}$. -/
theorem existsUnique_prime_lt_fixedModIdeal (n : ℤ) {p : ℤ} (hp : Prime p) :
    ∃! P : Ideal IntValuedEntire, P.IsPrime ∧ P ≠ ⊥ ∧ P < fixedModIdeal n p :=
  ⟨fixedZeroIdeal (n : ℂ),
    ⟨isPrime_fixedZeroIdeal (n : ℂ), fixedZeroIdeal_ne_bot (n : ℂ),
      fixedZeroIdeal_lt_fixedModIdeal n hp⟩,
    fun P ⟨hP, hPne, hPlt⟩ ↦ unique_prime_lt_fixedModIdeal n hp P hP hPne hPlt⟩

private lemma not_intVal_isUnit_of_mem_isMaximal_of_fixedZeroIdeal_le {n : ℤ}
    {N : Ideal IntValuedEntire} (hN : N.IsMaximal) (hle : fixedZeroIdeal (n : ℂ) ≤ N)
    {u : IntValuedEntire} (huN : u ∈ N) (hun0 : u (n : ℂ) ≠ 0) :
    ¬ (u.intVal n = 1 ∨ u.intVal n = -1) := by
  intro hunit
  obtain ⟨α₀, hα₀_nz, hα₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun k ↦ if k = n then (1 : ℂ) else ((k : ℂ) - n)⁻¹)
    (fun k ↦ by
      split_ifs with hk
      · exact one_ne_zero
      · exact inv_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk)))
  let h₀ := (Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ)) * α₀
  have hh_mem : ∀ k : ℤ, ∃ m : ℤ, h₀ (k : ℂ) = m := fun k ↦ by
    by_cases hkn : k = n
    · subst hkn; exact ⟨0, by simp [h₀]⟩
    · refine ⟨1, ?_⟩
      simp only [h₀, Complex.EntireFunction.mul_apply, Complex.EntireFunction.sub_apply,
        Complex.EntireFunction.coord_apply, Complex.EntireFunction.const_apply, hα₀_eq k,
        hkn, ↓reduceIte]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hkn)), Int.cast_one]
  let h : IntValuedEntire := ⟨h₀, hh_mem⟩
  have hh_to : h.toEntire = h₀ := rfl
  have hh_P : h ∈ fixedZeroIdeal (n : ℂ) := mem_fixedZeroIdeal_iff.mpr (by
    rw [← coe_toEntire, hh_to]
    simp [h₀])
  have hh_zero : h.zeroSet = {(n : ℂ)} := by
    ext z
    rw [mem_zeroSet_iff, ← coe_toEntire, hh_to]
    simp [h₀, hα₀_nz z, sub_eq_zero]
  have hdisj : Disjoint h.zeroSet u.zeroSet := Set.disjoint_left.mpr fun z hzh hzu ↦ by
    have hzn : z = (n : ℂ) := mem_singleton_iff.mp (hh_zero ▸ hzh)
    rw [hzn] at hzu
    exact hun0 (mem_zeroSet_iff.mp hzu)
  have hgcd : ∀ k : ℤ, Int.gcd (h.intVal k) (u.intVal k) = 1 := fun k ↦ by
    by_cases hkn : k = n
    · subst hkn
      have hh_n : h.intVal k = 0 := intVal_eq_zero_iff.mpr (mem_fixedZeroIdeal_iff.mp hh_P)
      rw [hh_n, Int.gcd_zero_left]
      rcases hunit with h1 | h1 <;> rw [h1] <;> decide
    · have hh_k : h.intVal k = 1 := intVal_eq_iff.mpr (by
        rw [Int.cast_one, ← coe_toEntire, hh_to]
        simp only [h₀, Complex.EntireFunction.mul_apply, Complex.EntireFunction.sub_apply,
          Complex.EntireFunction.coord_apply, Complex.EntireFunction.const_apply, hα₀_eq k,
          hkn, ↓reduceIte]
        exact mul_inv_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hkn)))
      rw [hh_k]; simp
  obtain ⟨r, s, hrs⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj hgcd
  exact hN.ne_top ((Ideal.eq_top_iff_one N).mpr
    (hrs ▸ N.add_mem (N.mul_mem_left r (hle hh_P)) (N.mul_mem_left s huN)))

/-- **Corollary 3.6** (second part, `arXiv:2110.12872`): every maximal ideal $N$ of $\mathfrak{A}$
containing $P_n$ is of the form $M_{n, p}$ for some prime integer $p$. -/
theorem isMaximal_of_fixedZeroIdeal_le (n : ℤ) {N : Ideal IntValuedEntire} (hN : N.IsMaximal)
    (hle : fixedZeroIdeal (n : ℂ) ≤ N) :
    ∃ p : ℤ, Prime p ∧ N = fixedModIdeal n p := by
  classical
  have hN_ne : N ≠ fixedZeroIdeal (n : ℂ) := fun h ↦
    not_isMaximal_fixedZeroIdeal_int n (h ▸ hN)
  have hex : ∃ f ∈ N, f ∉ fixedZeroIdeal (n : ℂ) := by
    by_contra h0
    push Not at h0
    exact hN_ne (le_antisymm h0 hle)
  obtain ⟨f, hfN, hfn_not⟩ := hex
  have hfn0 : f (n : ℂ) ≠ 0 := fun h0 ↦ hfn_not (mem_fixedZeroIdeal_iff.mpr h0)
  have hfn_int0 : f.intVal n ≠ 0 := fun h0 ↦ hfn0 (intVal_eq_zero_iff.mp h0)
  have hne_pm1 := not_intVal_isUnit_of_mem_isMaximal_of_fixedZeroIdeal_le hN hle hfN hfn0
  have hge2 : 2 ≤ (f.intVal n).natAbs := by omega
  let fn := (f.intVal n).natAbs
  let s := fn.primeFactors
  have hfn_ne0 : fn ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hge2)
  have hprod_eq : fn = ∏ p ∈ s, p ^ (fn.factorization p) := by
    simpa only [s] using Nat.prod_primeFactors_pow_factorization hfn_ne0
  have hprod_int : f.intVal n =
      (if 0 ≤ f.intVal n then (1 : ℤ) else -1) *
        ∏ p ∈ s, (p : ℤ) ^ (fn.factorization p) := by
    have hsign : f.intVal n = (if 0 ≤ f.intVal n then (1 : ℤ) else -1) * (fn : ℤ) := by
      dsimp only [fn]
      split_ifs with h
      · rw [one_mul, Int.natAbs_of_nonneg h]
      · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h), neg_neg]
    have hcast : (fn : ℤ) = ∏ p ∈ s, (p : ℤ) ^ (fn.factorization p) := by
      conv_lhs => rw [hprod_eq]
      push_cast
      rfl
    nth_rw 1 [hsign]
    rw [hcast]
  let fac : ℕ → IntValuedEntire := fun p ↦
    if hp : Nat.Prime p then
      (exists_irred_intPrime n (Nat.prime_iff_prime_int.mp hp)).choose
    else 1
  have hfac_spec : ∀ p : ℕ, (hp : Nat.Prime p) →
      (∀ z : ℂ, fac p z ≠ 0) ∧ (fac p).intVal n = (p : ℤ) ∧
      (∀ k : ℤ, k ≠ n → (fac p).intVal k = 1) := fun p hp ↦ by
    simp only [fac, hp, ↓reduceDIte]
    have hs := (exists_irred_intPrime n (Nat.prime_iff_prime_int.mp hp)).choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  let P_prod : IntValuedEntire := ∏ p ∈ s, (fac p) ^ (fn.factorization p)
  have hP_z_nz : ∀ z : ℂ, P_prod z ≠ 0 := fun z ↦ by
    rw [← evalRingHom_apply z P_prod]
    dsimp only [P_prod]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro p hp
    rw [map_pow, evalRingHom_apply]
    exact pow_ne_zero _ ((hfac_spec p (Nat.prime_of_mem_primeFactors hp)).1 z)
  have hP_int : ∀ k : ℤ, P_prod.intVal k =
      if k = n then ∏ p ∈ s, (p : ℤ) ^ (fn.factorization p) else 1 := fun k ↦ by
    rw [← intValRingHom_apply k P_prod]
    dsimp only [P_prod]
    rw [map_prod]
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [map_pow, intValRingHom_apply, (hfac_spec p (Nat.prime_of_mem_primeFactors hp)).2.1]
    · simp only [hkn, ↓reduceIte]
      exact Finset.prod_eq_one fun p hp ↦ by
        rw [map_pow, intValRingHom_apply,
          (hfac_spec p (Nat.prime_of_mem_primeFactors hp)).2.2 k hkn, one_pow]
  have hP_dvd : P_prod ∣ f := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
    rw [hP_int k]
    split_ifs
    · rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact pow_ne_zero _
        (Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    · exact one_ne_zero)).mpr ⟨fun z ↦ by
      rw [orderAt_eq_zero_iff.mpr (hP_z_nz z)]; exact bot_le, fun k ↦ by
      rw [hP_int k]
      split_ifs with hk
      · subst hk; rw [hprod_int]; exact dvd_mul_left _ _
      · exact one_dvd _⟩
  obtain ⟨g, hfg⟩ := hP_dvd
  have hprod_nz : ∏ p ∈ s, (p : ℤ) ^ (fn.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hg_unit_n : g.intVal n = 1 ∨ g.intVal n = -1 := by
    have hgn : P_prod.intVal n * g.intVal n = f.intVal n := by rw [← intVal_mul, ← hfg]
    rw [hP_int n] at hgn
    simp only [↓reduceIte] at hgn
    rw [hprod_int, mul_comm _ (∏ p ∈ s, _)] at hgn
    have hg_eq : g.intVal n = if 0 ≤ f.intVal n then (1 : ℤ) else -1 :=
      mul_left_cancel₀ hprod_nz (by rw [hgn])
    split_ifs at hg_eq <;> simp [hg_eq]
  have hg_nz : g (n : ℂ) ≠ 0 := fun h0 ↦ by
    have := intVal_eq_zero_iff.mpr h0
    rcases hg_unit_n with h1 | h1 <;> omega
  have hg_not_N : g ∉ N := fun hgN ↦
    not_intVal_isUnit_of_mem_isMaximal_of_fixedZeroIdeal_le hN hle hgN hg_nz hg_unit_n
  have hP_mem_N : P_prod ∈ N := (hN.isPrime.mem_or_mem (hfg ▸ hfN)).resolve_right hg_not_N
  obtain ⟨p, hps, hfac_mem⟩ := (hN.isPrime.prod_mem_iff).mp hP_mem_N
  have hp_nat : Nat.Prime p := Nat.prime_of_mem_primeFactors hps
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_nat
  have hfac_p : fac p ∈ N := hN.isPrime.mem_of_pow_mem _ hfac_mem
  have hmod_le : fixedModIdeal n (p : ℤ) ≤ N := fun u hu ↦ by
    have hu_dvd : fac p ∣ u := by
      simpa using dvd_pow_of_irred_intPrime hp_int.ne_zero (hfac_spec p hp_nat).1
        (hfac_spec p hp_nat).2.1 (fun k hk ↦ Or.inl ((hfac_spec p hp_nat).2.2 k hk))
        (m := 1) (by simpa using mem_fixedModIdeal_iff.mp hu)
    obtain ⟨c, rfl⟩ := hu_dvd
    exact N.mul_mem_right c hfac_p
  exact ⟨(p : ℤ), hp_int,
    ((isMaximal_fixedModIdeal n hp_int).eq_of_le hN.ne_top hmod_le).symm⟩

/-- **Corollary 3.6** (maximal-ideal classification above $P_n$, `arXiv:2110.12872`): a maximal
ideal $N$ of $\mathfrak{A}$ contains $P_n = \{f \in \mathfrak{A} \mid f(n) = 0\}$ if and only if
$N = M_{n, p}$ for some prime integer $p$. -/
theorem isMaximal_and_fixedZeroIdeal_le_iff (n : ℤ) (N : Ideal IntValuedEntire) :
    N.IsMaximal ∧ fixedZeroIdeal (n : ℂ) ≤ N ↔ ∃ p : ℤ, Prime p ∧ N = fixedModIdeal n p := by
  constructor
  · rintro ⟨hN, hle⟩
    exact isMaximal_of_fixedZeroIdeal_le n hN hle
  · rintro ⟨p, hp, rfl⟩
    exact ⟨isMaximal_fixedModIdeal n hp, (fixedZeroIdeal_lt_fixedModIdeal n hp).le⟩

end FixedPrimesClassification

end IntValuedEntire

end Papers.arxiv_2110_12872
