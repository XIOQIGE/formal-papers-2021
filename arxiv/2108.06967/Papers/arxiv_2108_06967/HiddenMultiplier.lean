module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multiparty secret
   sharing based on hidden multipliers", arXiv:2108.06967, https://arxiv.org/abs/2108.06967.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

import Cslib.Probability.PMF
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

/-!
# Hidden-Multiplier Encryption and Order-Oracle Distinguishability (Sections 3 & 5)

Formalization of Section 3 (`sec:3`, `main.tex:177-206`) and the order-oracle distinguishability
analysis in Section 5 (`main.tex:337-349`) of Vitaly Roman'kov, *Multiparty secret sharing based on
hidden multipliers* (`arXiv:2108.06967`).

## Main definitions

* `Papers.arxiv_2108_06967.hiddenMultiplierEncScheme`: instantiation of the hidden-multiplier
  encryption scheme as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main results

* `Papers.arxiv_2108_06967.pow_eq_self_of_modEq_one` and
  `Papers.arxiv_2108_06967.exists_decrypt_exp`: modular-exponentiation identities for hidden
  multipliers.
* `Papers.arxiv_2108_06967.hiddenMultiplier_decrypt_of_pow` and
  `Papers.arxiv_2108_06967.hiddenMultiplier_decrypt`: decryption correctness
  `(h * f) ^ (l * l') = f` over any commutative monoid/group (covering `Kˣ` for any commutative
  ring `K` with unity, `(ZMod n)ˣ`, and `Fˣ` for any finite field `F`).
* `Papers.arxiv_2108_06967.disjoint_of_coprime_exponent` and
  `Papers.arxiv_2108_06967.mul_injective_of_coprime_exponent`: `F ⊓ H = ⊥` and injectivity of
  `(h, f) ↦ h * f`, establishing multi-form encryption with `Nat.card H` distinct ciphertexts per
  message and disjoint ciphertext cosets for distinct messages.
* `Papers.arxiv_2108_06967.orderOf_inv_mul_coprime_true` and
  `Papers.arxiv_2108_06967.orderOf_inv_mul_eq_mul`: exact order formulas for the order-oracle
  distinguisher (`main.tex:340`).
* `Papers.arxiv_2108_06967.order_oracle_literal_counterexample`: concrete counterexample in
  `(ZMod 31)ˣ` showing that the literal pair-by-pair prime-divisor test of `main.tex:340` fails to
  distinguish two nontrivial secrets when `exp(F)` is composite.
* `Papers.arxiv_2108_06967.order_oracle_distinguishes_of_max_order`,
  `Papers.arxiv_2108_06967.order_oracle_distinguishes_of_isPrimePow`, and
  `Papers.arxiv_2108_06967.order_oracle_distinguishes_lcm`: sharp sufficient conditions for the
  literal test and an unconditional `lcm`-based order-oracle distinguisher valid for all distinct
  messages `m₁, m₂ ∈ F`.
-/

public section

namespace Papers.arxiv_2108_06967

/-- If `m ^ d = 1` in a monoid and `a ≡ b [MOD d]`, then `m ^ a = m ^ b`. -/
theorem pow_eq_pow_of_modEq {G : Type*} [Monoid G] {m : G} {d a b : ℕ}
    (hm : m ^ d = 1) (h : a ≡ b [MOD d]) : m ^ a = m ^ b := by
  have haux : ∀ k : ℕ, m ^ k = m ^ (k % d) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, hm, one_pow, one_mul]
  rw [haux a, haux b, h]

/-- If `m ^ d = 1` in a monoid and `e ≡ 1 [MOD d]`, then `m ^ e = m`. -/
theorem pow_eq_self_of_modEq_one {G : Type*} [Monoid G] {m : G} {d e : ℕ}
    (hm : m ^ d = 1) (he : e ≡ 1 [MOD d]) : m ^ e = m := by
  simpa only [pow_one] using pow_eq_pow_of_modEq hm he

/-- Existence of a modular decryption exponent `l'` satisfying `l * l' ≡ 1 [MOD k]` whenever
`k` and `l` are coprime (`main.tex:181`). -/
theorem exists_decrypt_exp {k l : ℕ} (hcop : Nat.Coprime k l) :
    ∃ l' : ℕ, l * l' ≡ 1 [MOD k] := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hl : l = 1 := by simpa only [Nat.Coprime, Nat.gcd_zero_left] using hcop
    exact ⟨1, by simp only [hl, mul_one]; rfl⟩
  · have : NeZero k := ⟨hk_pos.ne'⟩
    let u : (ZMod k)ˣ := ZMod.unitOfCoprime l hcop.symm
    refine ⟨((u⁻¹ : (ZMod k)ˣ) : ZMod k).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hmul : (u : ZMod k) * ((u⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simpa only [u, ZMod.coe_unitOfCoprime] using hmul

/-- Hidden-multiplier decryption correctness (`main.tex:185-186`) in any commutative monoid
(including `Kˣ` for any commutative ring `K` with unity, `main.tex:202-205`):
if `f ^ k = 1`, `h ^ l = 1`, and `l * l' ≡ 1 [MOD k]`, then `(h * f) ^ (l * l') = f`. -/
theorem hiddenMultiplier_decrypt_of_pow {G : Type*} [CommMonoid G] {f h : G} {k l l' : ℕ}
    (hf : f ^ k = 1) (hh : h ^ l = 1) (hl' : l * l' ≡ 1 [MOD k]) :
    (h * f) ^ (l * l') = f := by
  rw [mul_pow, pow_mul, hh, one_pow, one_mul, pow_eq_self_of_modEq_one hf hl']

/-- Subgroup-exponent form of hidden-multiplier decryption (`main.tex:181-186`):
for subgroups `F, H ≤ G` of a commutative group `G` and `l'` with
`Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F]`, every `f ∈ F` and `h ∈ H` satisfy
`(h * f) ^ (Monoid.exponent H * l') = f`. -/
theorem hiddenMultiplier_decrypt {G : Type*} [CommGroup G] {F H : Subgroup G} {l' : ℕ}
    (hl' : Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F])
    {f h : G} (hf : f ∈ F) (hh : h ∈ H) :
    (h * f) ^ (Monoid.exponent H * l') = f :=
  hiddenMultiplier_decrypt_of_pow (Subgroup.pow_exponent_eq_one hf)
    (Subgroup.pow_exponent_eq_one hh) hl'

/-- Two subgroups of finite coprime exponents intersect trivially (`F ⊓ H = ⊥`). -/
theorem disjoint_of_coprime_exponent {G : Type*} [Group G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H)) :
    F ⊓ H = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxF, hxH⟩
  have h1 : x ^ Monoid.exponent F = 1 := Subgroup.pow_exponent_eq_one hxF
  have h2 : x ^ Monoid.exponent H = 1 := Subgroup.pow_exponent_eq_one hxH
  have hd1 : orderOf x ∣ Monoid.exponent F := orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf x ∣ Monoid.exponent H := orderOf_dvd_of_pow_eq_one h2
  have hdg : orderOf x ∣ Nat.gcd (Monoid.exponent F) (Monoid.exponent H) := Nat.dvd_gcd hd1 hd2
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdg
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hdg)

/-- Injectivity of `(h, f) ↦ h * f` on `H × F` when `F` and `H` have coprime exponents:
every message `f ∈ F` has `Nat.card H` distinct ciphertext representations (`main.tex:45, 64`),
and distinct messages have disjoint ciphertext cosets. -/
theorem mul_injective_of_coprime_exponent {G : Type*} [Group G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H)) :
    Function.Injective (fun p : H × F ↦ (p.1 : G) * (p.2 : G)) := by
  intro ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ heq
  dsimp only at heq
  have hdisj : F ⊓ H = ⊥ := disjoint_of_coprime_exponent hcop
  have hmem : (h₂ : G)⁻¹ * (h₁ : G) = (f₂ : G) * (f₁ : G)⁻¹ := by
    calc (h₂ : G)⁻¹ * (h₁ : G)
        = (h₂ : G)⁻¹ * ((h₁ : G) * (f₁ : G)) * (f₁ : G)⁻¹ := by group
      _ = (h₂ : G)⁻¹ * ((h₂ : G) * (f₂ : G)) * (f₁ : G)⁻¹ := by rw [heq]
      _ = (f₂ : G) * (f₁ : G)⁻¹ := by group
  have hinF : (h₂ : G)⁻¹ * (h₁ : G) ∈ F := by
    rw [hmem]
    exact F.mul_mem f₂.2 (F.inv_mem f₁.2)
  have hinH : (h₂ : G)⁻¹ * (h₁ : G) ∈ H := H.mul_mem (H.inv_mem h₂.2) h₁.2
  have hbot : (h₂ : G)⁻¹ * (h₁ : G) ∈ (⊥ : Subgroup G) := hdisj ▸ ⟨hinF, hinH⟩
  have hh_eq : (h₁ : G) = (h₂ : G) := by
    have h1 : (h₂ : G)⁻¹ * (h₁ : G) = 1 := Subgroup.mem_bot.mp hbot
    calc (h₁ : G) = (h₂ : G) * ((h₂ : G)⁻¹ * (h₁ : G)) := by group
      _ = (h₂ : G) := by rw [h1, mul_one]
  have hf_eq : (f₁ : G) = (f₂ : G) := by
    rw [hh_eq] at heq
    exact mul_left_cancel heq
  exact Prod.ext (Subtype.ext hh_eq) (Subtype.ext hf_eq)

/-- Distinct secrets in `F` have disjoint hidden-multiplier ciphertext cosets `H · f₁` and
`H · f₂`. -/
theorem ciphertext_coset_disjoint {G : Type*} [Group G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {f₁ f₂ : G} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (hne : f₁ ≠ f₂)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    h₁ * f₁ ≠ h₂ * f₂ := by
  intro heq
  have hinj := mul_injective_of_coprime_exponent hcop
  have hpair : ((⟨h₁, hh₁⟩ : H), (⟨f₁, hf₁⟩ : F)) = ((⟨h₂, hh₂⟩ : H), (⟨f₂, hf₂⟩ : F)) := hinj heq
  exact hne (congrArg (fun p : H × F ↦ (p.2 : G)) hpair)

/-- Randomized hidden-multiplier encryption (`main.tex:183-187`) packaged as an upstream
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`: encryption samples `h ∈ H` uniformly at random
and outputs `h * f`; decryption raises the ciphertext to `Monoid.exponent H * l'`. -/
noncomputable def hiddenMultiplierEncScheme {G : Type*} [CommGroup G]
    (F H : Subgroup G) [Fintype H] [DecidablePred (· ∈ F)]
    (l' : ℕ) (hl' : Monoid.exponent H * l' ≡ 1 [MOD Monoid.exponent F]) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme F ℕ G where
  gen := PMF.pure (Monoid.exponent H * l')
  enc _ m := (Cslib.Probability.PMF.uniformOfFintype H).map (fun h : H ↦ (h : G) * (m : G))
  dec e c := if hc : c ^ e ∈ F then ⟨c ^ e, hc⟩ else 1
  correct key hkey m c hc := by
    rw [PMF.mem_support_pure_iff] at hkey
    subst hkey
    rw [PMF.mem_support_map_iff] at hc
    obtain ⟨h, _, rfl⟩ := hc
    have hdec : ((h : G) * (m : G)) ^ (Monoid.exponent H * l') = (m : G) :=
      hiddenMultiplier_decrypt hl' m.2 h.2
    simp only [hdec, m.2, ↓reduceDIte, Subtype.coe_eta]

/-- Order-oracle distinguisher, true-secret half (`main.tex:340`):
when `c = h * m₁` with `h ∈ H`, `m₁ ∈ F`, and `F, H` have coprime exponents,
`e₁ = orderOf m₁` and `e₁' = orderOf (c⁻¹ * m₁)` are coprime (so no prime divisor of `e₁`
divides `e₁'`). -/
theorem orderOf_inv_mul_coprime_true {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) :
    Nat.Coprime (orderOf m₁) (orderOf ((h * m₁)⁻¹ * m₁)) := by
  have hcancel : (h * m₁)⁻¹ * m₁ = h⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hcancel, orderOf_inv]
  have hdF : orderOf m₁ ∣ Monoid.exponent F :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hm₁)
  have hdH : orderOf h ∣ Monoid.exponent H :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hh)
  exact (hcop.coprime_dvd_left hdF).coprime_dvd_right hdH

/-- Exact order of `c⁻¹ * m₂` (`main.tex:340`): when `c = h * m₁` with `h ∈ H`, `m₁, m₂ ∈ F`,
and `F, H` have coprime exponents, `orderOf (c⁻¹ * m₂) = orderOf h * orderOf (m₁⁻¹ * m₂)`. -/
theorem orderOf_inv_mul_eq_mul {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ m₂ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) (hm₂ : m₂ ∈ F) :
    orderOf ((h * m₁)⁻¹ * m₂) = orderOf h * orderOf (m₁⁻¹ * m₂) := by
  have hrew : (h * m₁)⁻¹ * m₂ = h⁻¹ * (m₁⁻¹ * m₂) := by
    rw [mul_inv, mul_assoc]
  rw [hrew]
  have hcop_ord : Nat.Coprime (orderOf h⁻¹) (orderOf (m₁⁻¹ * m₂)) := by
    rw [orderOf_inv]
    have hdH : orderOf h ∣ Monoid.exponent H :=
      orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hh)
    have hdF : orderOf (m₁⁻¹ * m₂) ∣ Monoid.exponent F :=
      orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one (F.mul_mem (F.inv_mem hm₁) hm₂))
    exact (hcop.symm.coprime_dvd_left hdH).coprime_dvd_right hdF
  rw [(Commute.all h⁻¹ (m₁⁻¹ * m₂)).orderOf_mul_eq_mul_orderOf_of_coprime hcop_ord, orderOf_inv]

/-- Counterexample to the literal pair-by-pair prime-divisor claim in Section 5 (`main.tex:340`):
in `(ZMod 31)ˣ`, taking `F = Subgroup.zpowers (3 ^ 5)` (order `6`), `H = Subgroup.zpowers (3 ^ 6)`
(order `5`), distinct nontrivial secrets `m₁ = (3 ^ 5) ^ 5` (order `6`) and `m₂ = (3 ^ 5) ^ 2`
(order `3`), and `h = 3 ^ 6` (order `5`), the ciphertext `c = h * m₁` satisfies BOTH
`Nat.Coprime (orderOf m₁) (orderOf (c⁻¹ * m₁))` AND
`Nat.Coprime (orderOf m₂) (orderOf (c⁻¹ * m₂))` (since `orderOf (c⁻¹ * m₂) = 10` is coprime to
`orderOf m₂ = 3`). -/
theorem order_oracle_literal_counterexample :
    ∃ (F H : Subgroup (ZMod 31)ˣ) (h m₁ m₂ : (ZMod 31)ˣ),
      Monoid.exponent F = 6 ∧
      Monoid.exponent H = 5 ∧
      Nat.Coprime (Monoid.exponent F) (Monoid.exponent H) ∧
      h ∈ H ∧ h ≠ 1 ∧
      m₁ ∈ F ∧ m₂ ∈ F ∧ m₁ ≠ 1 ∧ m₂ ≠ 1 ∧ m₁ ≠ m₂ ∧
      Nat.Coprime (orderOf m₁) (orderOf ((h * m₁)⁻¹ * m₁)) ∧
      Nat.Coprime (orderOf m₂) (orderOf ((h * m₁)⁻¹ * m₂)) := by
  let g : (ZMod 31)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let f : (ZMod 31)ˣ := g ^ 5
  let h : (ZMod 31)ˣ := g ^ 6
  let F : Subgroup (ZMod 31)ˣ := Subgroup.zpowers f
  let H : Subgroup (ZMod 31)ˣ := Subgroup.zpowers h
  let m₁ : (ZMod 31)ˣ := f ^ 5
  let m₂ : (ZMod 31)ˣ := f ^ 2
  have hord_f : orderOf f = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro p hp hdvd
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · decide
    · decide
    · exact absurd hp (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  have hord_h : orderOf h = 5 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro p hp hdvd
    have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd
    subst hp_eq
    decide
  have hexpF : Monoid.exponent F = 6 := by
    apply Nat.dvd_antisymm
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one (fun x ↦ ?_)
      rcases x.2 with ⟨k, hk⟩
      ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one, ← hk]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hord_f, pow_orderOf_eq_one, one_zpow]
    · have hfdvd : orderOf (⟨f, Subgroup.mem_zpowers f⟩ : F) ∣ Monoid.exponent F :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one _)
      have hord_sub : orderOf (⟨f, Subgroup.mem_zpowers f⟩ : F) = orderOf f :=
        (Subgroup.orderOf_coe ⟨f, Subgroup.mem_zpowers f⟩).symm
      rw [hord_sub, hord_f] at hfdvd
      exact hfdvd
  have hexpH : Monoid.exponent H = 5 := by
    apply Nat.dvd_antisymm
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one (fun x ↦ ?_)
      rcases x.2 with ⟨k, hk⟩
      ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one, ← hk]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hord_h, pow_orderOf_eq_one, one_zpow]
    · have hhdvd : orderOf (⟨h, Subgroup.mem_zpowers h⟩ : H) ∣ Monoid.exponent H :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one _)
      have hord_sub : orderOf (⟨h, Subgroup.mem_zpowers h⟩ : H) = orderOf h :=
        (Subgroup.orderOf_coe ⟨h, Subgroup.mem_zpowers h⟩).symm
      rw [hord_sub, hord_h] at hhdvd
      exact hhdvd
  have hord_m₁ : orderOf m₁ = 6 := by
    simp only [m₁, orderOf_pow, hord_f]
    decide
  have hord_m₂ : orderOf m₂ = 3 := by
    simp only [m₂, orderOf_pow, hord_f]
    decide
  have hord_diff : orderOf (m₁⁻¹ * m₂) = 2 := by
    have hpow : m₁⁻¹ * m₂ = f ^ 3 := by
      have hf6 : f ^ 6 = 1 := hord_f ▸ pow_orderOf_eq_one f
      calc m₁⁻¹ * m₂ = (f ^ 5)⁻¹ * f ^ 2 := rfl
        _ = (f ^ 5)⁻¹ * (f ^ 5 * f ^ 3) := by
            have : f ^ 5 * f ^ 3 = f ^ 2 := by
              calc f ^ 5 * f ^ 3 = f ^ 6 * f ^ 2 := by group
                _ = f ^ 2 := by rw [hf6, one_mul]
            rw [this]
        _ = f ^ 3 := by group
    rw [hpow, orderOf_pow, hord_f]
    decide
  have hcopFH : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H) := by
    rw [hexpF, hexpH]; decide
  have hm₁F : m₁ ∈ F := Subgroup.pow_mem F (Subgroup.mem_zpowers f) 5
  have hm₂F : m₂ ∈ F := Subgroup.pow_mem F (Subgroup.mem_zpowers f) 2
  have hhH : h ∈ H := Subgroup.mem_zpowers h
  refine ⟨F, H, h, m₁, m₂, hexpF, hexpH, hcopFH, hhH, ?_, hm₁F, hm₂F, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh1; rw [hh1, orderOf_one] at hord_h; omega
  · intro hm1; rw [hm1, orderOf_one] at hord_m₁; omega
  · intro hm2; rw [hm2, orderOf_one] at hord_m₂; omega
  · intro heq; rw [heq] at hord_m₁; omega
  · exact orderOf_inv_mul_coprime_true hcopFH hhH hm₁F
  · rw [orderOf_inv_mul_eq_mul hcopFH hhH hm₁F hm₂F, hord_h, hord_diff, hord_m₂]
    decide

/-- Sharp condition for the literal prime-divisor distinguisher (`main.tex:340`):
if some prime divisor of `orderOf (m₁⁻¹ * m₂)` also divides `orderOf m₂`, then
`orderOf m₂` and `orderOf (c⁻¹ * m₂)` are NOT coprime. -/
theorem order_oracle_distinguishes_of_prime_dvd {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ m₂ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) (hm₂ : m₂ ∈ F)
    (hp : ∃ p : ℕ, p.Prime ∧ p ∣ orderOf (m₁⁻¹ * m₂) ∧ p ∣ orderOf m₂) :
    ¬ Nat.Coprime (orderOf m₂) (orderOf ((h * m₁)⁻¹ * m₂)) := by
  rw [orderOf_inv_mul_eq_mul hcop hh hm₁ hm₂]
  rcases hp with ⟨p, hprime, hp_diff, hp_m₂⟩
  intro hcop'
  have hpdvd : p ∣ Nat.gcd (orderOf m₂) (orderOf h * orderOf (m₁⁻¹ * m₂)) :=
    Nat.dvd_gcd hp_m₂ (dvd_mul_of_dvd_right hp_diff _)
  rw [hcop'.gcd_eq_one] at hpdvd
  exact hprime.not_dvd_one hpdvd

/-- The literal prime-divisor distinguisher of `main.tex:340` succeeds whenever `m₂` has maximal
order `orderOf m₂ = Monoid.exponent F` (e.g., `m₂` generates cyclic `F`) and `m₁ ≠ m₂`. -/
theorem order_oracle_distinguishes_of_max_order {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ m₂ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) (hm₂ : m₂ ∈ F)
    (hne : m₁ ≠ m₂) (hmax : orderOf m₂ = Monoid.exponent F) :
    ¬ Nat.Coprime (orderOf m₂) (orderOf ((h * m₁)⁻¹ * m₂)) := by
  have hd_dvd : orderOf (m₁⁻¹ * m₂) ∣ Monoid.exponent F :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one (F.mul_mem (F.inv_mem hm₁) hm₂))
  have hd_ne_one : orderOf (m₁⁻¹ * m₂) ≠ 1 := by
    intro h1
    have hmul1 : m₁⁻¹ * m₂ = 1 := orderOf_eq_one_iff.mp h1
    exact hne (inv_mul_eq_one.mp hmul1)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hd_ne_one
  exact order_oracle_distinguishes_of_prime_dvd hcop hh hm₁ hm₂
    ⟨p, hp, hpdvd, hmax.symm ▸ dvd_trans hpdvd hd_dvd⟩

/-- The literal prime-divisor distinguisher of `main.tex:340` succeeds whenever `Monoid.exponent F`
is a prime power and `m₁ ≠ m₂`, `m₂ ≠ 1`. -/
theorem order_oracle_distinguishes_of_isPrimePow {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ m₂ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) (hm₂ : m₂ ∈ F)
    (hne : m₁ ≠ m₂) (hm₂_ne : m₂ ≠ 1) (hpp : IsPrimePow (Monoid.exponent F)) :
    ¬ Nat.Coprime (orderOf m₂) (orderOf ((h * m₁)⁻¹ * m₂)) := by
  rcases hpp with ⟨p, k, hp_prime, _, hexp⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hd1 : orderOf (m₁⁻¹ * m₂) ∣ p ^ k :=
    hexp ▸ orderOf_dvd_of_pow_eq_one
      (Subgroup.pow_exponent_eq_one (F.mul_mem (F.inv_mem hm₁) hm₂))
  have hd2 : orderOf m₂ ∣ p ^ k :=
    hexp ▸ orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hm₂)
  have hne1 : orderOf (m₁⁻¹ * m₂) ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp h1))
  have hne2 : orderOf m₂ ≠ 1 := fun h1 ↦ hm₂_ne (orderOf_eq_one_iff.mp h1)
  have hp1 : p ∣ orderOf (m₁⁻¹ * m₂) := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (dvd_trans hqd hd1))
    exact hqp ▸ hqd
  have hp2 : p ∣ orderOf m₂ := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne2
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (dvd_trans hqd hd2))
    exact hqp ▸ hqd
  exact order_oracle_distinguishes_of_prime_dvd hcop hh hm₁ hm₂ ⟨p, hp, hp1, hp2⟩

/-- Unconditional repaired order-oracle distinguisher (`main.tex:340`): comparing
`eᵢ' = orderOf (c⁻¹ * mᵢ)` against `L = Nat.lcm (orderOf m₁) (orderOf m₂)` distinguishes ANY two
distinct secrets `m₁, m₂ ∈ F` (even if `Monoid.exponent F` is composite or one secret is `1`):
`L` is coprime to `e₁'` and NOT coprime to `e₂'`. -/
theorem order_oracle_distinguishes_lcm {G : Type*} [CommGroup G] {F H : Subgroup G}
    (hcop : Nat.Coprime (Monoid.exponent F) (Monoid.exponent H))
    {h m₁ m₂ : G} (hh : h ∈ H) (hm₁ : m₁ ∈ F) (hm₂ : m₂ ∈ F) (hne : m₁ ≠ m₂) :
    Nat.Coprime (Nat.lcm (orderOf m₁) (orderOf m₂)) (orderOf ((h * m₁)⁻¹ * m₁)) ∧
    ¬ Nat.Coprime (Nat.lcm (orderOf m₁) (orderOf m₂)) (orderOf ((h * m₁)⁻¹ * m₂)) := by
  have hd1 : orderOf m₁ ∣ Monoid.exponent F :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hm₁)
  have hd2 : orderOf m₂ ∣ Monoid.exponent F :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hm₂)
  have hL_dvd : Nat.lcm (orderOf m₁) (orderOf m₂) ∣ Monoid.exponent F := Nat.lcm_dvd hd1 hd2
  have hdH : orderOf h ∣ Monoid.exponent H :=
    orderOf_dvd_of_pow_eq_one (Subgroup.pow_exponent_eq_one hh)
  refine ⟨?_, ?_⟩
  · have hcancel : (h * m₁)⁻¹ * m₁ = h⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcancel, orderOf_inv]
    exact (hcop.coprime_dvd_left hL_dvd).coprime_dvd_right hdH
  · rw [orderOf_inv_mul_eq_mul hcop hh hm₁ hm₂]
    have hdiff_pow : (m₁⁻¹ * m₂) ^ Nat.lcm (orderOf m₁) (orderOf m₂) = 1 := by
      rw [mul_pow, inv_pow]
      have h1 : m₁ ^ Nat.lcm (orderOf m₁) (orderOf m₂) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
      have h2 : m₂ ^ Nat.lcm (orderOf m₁) (orderOf m₂) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
      rw [h1, h2, inv_one, one_mul]
    have hdiff_dvd_L : orderOf (m₁⁻¹ * m₂) ∣ Nat.lcm (orderOf m₁) (orderOf m₂) :=
      orderOf_dvd_of_pow_eq_one hdiff_pow
    have hdiff_ne_one : orderOf (m₁⁻¹ * m₂) ≠ 1 :=
      fun h1 ↦ hne (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp h1))
    intro hcop'
    have hdg : orderOf (m₁⁻¹ * m₂) ∣
        Nat.gcd (Nat.lcm (orderOf m₁) (orderOf m₂)) (orderOf h * orderOf (m₁⁻¹ * m₂)) :=
      Nat.dvd_gcd hdiff_dvd_L (dvd_mul_left _ _)
    rw [hcop'.gcd_eq_one, Nat.dvd_one] at hdg
    exact hdiff_ne_one hdg

end Papers.arxiv_2108_06967
