module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Karakostas, Aggelos Kiayias,
   "Filling the Tax Gap via Programmable Money", arXiv:2107.12069,
   https://arxiv.org/abs/2107.12069. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Provisions Setup over Prime-Order Groups

Formalization of the Provisions proof-of-assets commitment layer from Section 3
(`sec:provisions-extension`, equations `eq:balance-commit` and `eq:ownership-commit`,
`main.tex:362-393, 418-436`) of Dimitris Karakostas and Aggelos Kiayias,
*Filling the Tax Gap via Programmable Money* (`arXiv:2107.12069`).

All proofs operate in a multiplicative group `G` of prime order `q` with public generators
`g, h : G`. Since `G` has prime order `q`, `G` is cyclic (hence commutative) and every element
satisfies `x ^ q = 1`, giving a well-defined `ZMod q`-exponentiation `gpow x a = x ^ a.val`
compatible with the `ZMod q`-module structure on `Additive G`.

## Main definitions

* `Papers.arxiv_2107_12069.gpow`: exponentiation `x ^ a` by `a : ZMod q` in a group `G` of
  order `q`.
* `Papers.arxiv_2107_12069.bitVal`: embedding of an ownership bit `sᵢ : Bool` into
  `{0, 1} ⊆ ZMod q`.
* `Papers.arxiv_2107_12069.balanceBaseCommitment`: binding commitment `bᵢ = g^{bal(yᵢ)}`.
* `Papers.arxiv_2107_12069.balanceCommitment`: Pedersen balance commitment
  `pᵢ = bᵢ^{sᵢ} · h^{vᵢ} = g^{bal(yᵢ)·sᵢ} · h^{vᵢ}` (`eq:balance-commit`).
* `Papers.arxiv_2107_12069.ownershipCommitment`: Pedersen ownership commitment
  `lᵢ = yᵢ^{sᵢ} · h^{tᵢ} = g^{xᵢ·sᵢ} · h^{tᵢ}` (`eq:ownership-commit`).
* `Papers.arxiv_2107_12069.totalAssets`, `aggregateCommitment`, `aggregateBlinding`:
  aggregate assets `\Theta = \sum sᵢ bal(yᵢ)`, commitment `Z_\Theta = \prod pᵢ`, and
  blinding `v = \sum vᵢ`.
* `Papers.arxiv_2107_12069.schnorrMulProtocol`: multiplicative Schnorr Sigma protocol in
  base `h : G`.

## Main results

* `Papers.arxiv_2107_12069.isGenerator_iff_ne_one`: in a prime-order group `G`, `h` generates
  `G` iff `h ≠ 1`.
* `Papers.arxiv_2107_12069.balanceCommitment_eq`, `ownershipCommitment_eq`: equations (1) and (2).
* `Papers.arxiv_2107_12069.aggregateCommitment_eq`: homomorphic aggregation
  `Z_\Theta = \prod pᵢ = g^\Theta · h^v`.
* `Papers.arxiv_2107_12069.balanceCommitment_of_owned`, `ownershipCommitment_of_owned`:
  specialization at `sᵢ = true` (`sᵢ = 1`).
* `Papers.arxiv_2107_12069.balanceCommitment_uniform`, `ownershipCommitment_uniform`:
  unconditional perfect hiding of `pᵢ` and `lᵢ` when `h ≠ 1`.
* `Papers.arxiv_2107_12069.dlog_of_double_asset_opening`,
  `dlog_of_unowned_balance_opening`, `dlog_of_unowned_ownership_opening`:
  discrete-logarithm extraction from equivocating asset totals or forging `sᵢ = 1` on unowned keys.
-/

public section

namespace Papers.arxiv_2107_12069

open Cslib Cslib.Probability

section PrimeOrderExponentiation

/-- Every finite group of prime order is automatically commutative (in fact cyclic). -/
theorem mul_comm_of_prime_card {q : ℕ} {H : Type*} [Group H] [Fintype H] [Fact q.Prime]
    (hcard : Fintype.card H = q) (x y : H) : x * y = y * x := by
  have : IsCyclic H := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hcard)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  rw [← zpow_add, add_comm, zpow_add]

variable {G : Type*} [CommGroup G] {q : ℕ}

/-- Exponentiation `x ^ a` in a finite group `G` of order `q`, defined via the canonical
representative `a.val : ℕ`. -/
@[expose] def gpow (x : G) (a : ZMod q) : G :=
  x ^ a.val

/-- Exponentiation by `0` gives `1`. -/
@[simp]
theorem gpow_zero (x : G) : gpow (q := q) x 0 = 1 := by
  simp [gpow]

/-- Exponentiation by `1` is the identity when `q` is prime. -/
@[simp]
theorem gpow_one [Fact q.Prime] (x : G) : gpow (q := q) x 1 = x := by
  unfold gpow
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h1 : (1 : ZMod q).val = 1 := ZMod.val_one q
  rw [h1, pow_one]

/-- Exponentiation of `1` is always `1`. -/
@[simp]
theorem one_gpow (a : ZMod q) : gpow (1 : G) a = 1 := by
  simp [gpow]

/-- Exponentiation distributes over products: `(x * y)^a = x^a * y^a`. -/
theorem mul_gpow (x y : G) (a : ZMod q) :
    gpow (x * y) a = gpow x a * gpow y a := by
  simp [gpow, mul_pow]

/-- Exponentiation commutes with inversion: `(x⁻¹)^a = (x^a)⁻¹`. -/
theorem inv_gpow (x : G) (a : ZMod q) :
    gpow x⁻¹ a = (gpow x a)⁻¹ := by
  simp [gpow]

variable [Fintype G]

/-- Every element of a group of order `q` satisfies `x ^ q = 1`. -/
theorem pow_order_eq_one (hcard : Fintype.card G = q) (x : G) : x ^ q = 1 := by
  rw [← hcard]
  exact pow_card_eq_one

/-- `gpow x (n : ZMod q) = x ^ n` for every natural number `n`. -/
@[simp]
theorem gpow_natCast (hcard : Fintype.card G = q) (x : G) (n : ℕ) :
    gpow x (n : ZMod q) = x ^ n := by
  unfold gpow
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, pow_order_eq_one hcard x, one_pow, one_mul]

/-- Multiplicative homomorphism in the exponent: `x^(a + b) = x^a * x^b`. -/
theorem gpow_add (hcard : Fintype.card G = q) [NeZero q] (x : G) (a b : ZMod q) :
    gpow x (a + b) = gpow x a * gpow x b := by
  unfold gpow
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) q
  conv_rhs => rw [← hdiv, pow_add, pow_mul, pow_order_eq_one hcard x, one_pow, one_mul]

/-- Inversion in the exponent: `x^(-a) = (x^a)⁻¹`. -/
theorem gpow_neg (hcard : Fintype.card G = q) [NeZero q] (x : G) (a : ZMod q) :
    gpow x (-a) = (gpow x a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← gpow_add hcard, neg_add_cancel, gpow_zero]

/-- Subtraction in the exponent: `x^(a - b) = x^a * (x^b)⁻¹`. -/
theorem gpow_sub (hcard : Fintype.card G = q) [NeZero q] (x : G) (a b : ZMod q) :
    gpow x (a - b) = gpow x a * (gpow x b)⁻¹ := by
  rw [sub_eq_add_neg, gpow_add hcard, gpow_neg hcard]

/-- Nested exponentiation: `(x^a)^b = x^(a * b)`. -/
theorem gpow_mul (hcard : Fintype.card G = q) (x : G) (a b : ZMod q) :
    gpow (gpow x a) b = gpow x (a * b) := by
  unfold gpow
  rw [← pow_mul, ZMod.val_mul]
  have hdiv := Nat.div_add_mod (a.val * b.val) q
  conv_lhs => rw [← hdiv, pow_add, pow_mul, pow_order_eq_one hcard x, one_pow, one_mul]

/-- Product of powers equals power of sum: `∏ i ∈ s, x^(f i) = x^(∑ i ∈ s, f i)`. -/
theorem prod_gpow {ι : Type*} (hcard : Fintype.card G = q) [NeZero q]
    (s : Finset ι) (x : G) (f : ι → ZMod q) :
    ∏ i ∈ s, gpow x (f i) = gpow x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, gpow_add hcard, ih]

/-- In a group `G` of prime order `q`, an element `h : G` generates `G` iff `h ≠ 1`. -/
theorem isGenerator_iff_ne_one [Fact q.Prime] (hcard : Fintype.card G = q) (h : G) :
    Subgroup.zpowers h = ⊤ ↔ h ≠ 1 := by
  have hq : q.Prime := Fact.out
  have hnat : Nat.card G = q := Nat.card_eq_fintype_card.trans hcard
  constructor
  · intro hgen h1
    subst h1
    have hcard_eq : Nat.card (Subgroup.zpowers (1 : G)) = Nat.card (⊤ : Subgroup G) :=
      congrArg (fun S : Subgroup G ↦ Nat.card S) hgen
    rw [Nat.card_zpowers, orderOf_one, Subgroup.card_top, hnat] at hcard_eq
    exact hq.ne_one hcard_eq.symm
  · intro hne
    have hdvd : orderOf h ∣ q := hcard ▸ orderOf_dvd_card
    have hord_ne_one : orderOf h ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)
    have hord : orderOf h = q := (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hord_ne_one
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hnat]

/-- In a prime-order group `G`, exponentiation `a ↦ h^a` is injective whenever `h ≠ 1`. -/
theorem gpow_injective_of_ne_one [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) : Function.Injective (gpow (q := q) h) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hdvd : orderOf h ∣ q := hcard ▸ orderOf_dvd_card
  have hord : orderOf h = q :=
    (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 ↦ hh (orderOf_eq_one_iff.mp h1))
  intro a b hab
  have hdiff : h ^ (a - b).val = 1 := by
    change gpow h (a - b) = 1
    rw [gpow_sub hcard, hab, mul_inv_cancel]
  have hdvd_val : q ∣ (a - b).val := by
    have h1 := orderOf_dvd_of_pow_eq_one hdiff
    rwa [hord] at h1
  have hzero_val : (a - b).val = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_val (ZMod.val_lt (a - b))
  have hzero : a - b = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hzero_val, Nat.cast_zero]
  exact sub_eq_zero.mp hzero

/-- In a prime-order group `G`, exponentiation `a ↦ h^a` is a bijection `ZMod q ≃ G` whenever
`h ≠ 1`. -/
noncomputable def gpowEquiv [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) : ZMod q ≃ G :=
  Equiv.ofBijective (gpow (q := q) h)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gpow_injective_of_ne_one hcard hh, by rw [ZMod.card, hcard]⟩)

@[simp]
theorem gpowEquiv_apply [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) (a : ZMod q) : gpowEquiv hcard hh a = gpow h a := by
  simp [gpowEquiv]

/-- Canonical `ZMod q`-module structure on `Additive G` for any group `G` of order `q`, matching
`Cslib.Crypto.Protocols.SigmaProtocol.Linear`. -/
abbrev additiveZModModule (hcard : Fintype.card G = q) : Module (ZMod q) (Additive G) :=
  AddCommGroup.zmodModule fun x ↦ by
    change Additive.ofMul ((Additive.toMul x) ^ q) = Additive.ofMul 1
    rw [pow_order_eq_one hcard]

/-- Scalar multiplication in `Additive G` agrees with `gpow` in `G`. -/
theorem additiveZModModule_smul (hcard : Fintype.card G = q) [NeZero q]
    (a : ZMod q) (x : G) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hcard
    Additive.toMul (a • Additive.ofMul x) = gpow x a := by
  dsimp only
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hcard
  calc Additive.toMul (a • Additive.ofMul x)
      = Additive.toMul ((a.val : ZMod q) • Additive.ofMul x) := by rw [ZMod.natCast_zmod_val]
    _ = Additive.toMul (a.val • Additive.ofMul x) := by rw [Nat.cast_smul_eq_nsmul (ZMod q)]
    _ = gpow x a := rfl

end PrimeOrderExponentiation

section ProvisionsCommitments

variable {G : Type*} [CommGroup G] {q : ℕ}

/-- Embedding of an ownership bit `sᵢ : Bool` into `{0, 1} ⊆ ZMod q` (`main.tex:367`). -/
@[expose] def bitVal (s : Bool) : ZMod q :=
  if s then 1 else 0

@[simp]
theorem bitVal_false : bitVal (q := q) false = 0 := rfl

@[simp]
theorem bitVal_true : bitVal (q := q) true = 1 := rfl

/-- Binding (non-hiding) balance base commitment `bᵢ = g^{bal(yᵢ)}` (`main.tex:370`). -/
def balanceBaseCommitment (g : G) (bal : ZMod q) : G :=
  gpow g bal

/-- Pedersen balance commitment `pᵢ = bᵢ^{sᵢ} · h^{vᵢ}` (`eq:balance-commit`, `main.tex:375`). -/
def balanceCommitment (g h : G) (bal : ZMod q) (s : Bool) (v : ZMod q) : G :=
  gpow (balanceBaseCommitment g bal) (bitVal (q := q) s) * gpow h v

/-- Pedersen ownership commitment `lᵢ = yᵢ^{sᵢ} · h^{tᵢ}` (`eq:ownership-commit`, `main.tex:376`).
-/
def ownershipCommitment (h y : G) (s : Bool) (t : ZMod q) : G :=
  gpow y (bitVal (q := q) s) * gpow h t

/-- When `sᵢ = true` (`sᵢ = 1`), the ownership commitment simplifies to `lᵢ = yᵢ · h^{tᵢ}`
(`main.tex:432`). -/
theorem ownershipCommitment_of_owned [Fact q.Prime] (h y : G) (t : ZMod q) :
    ownershipCommitment h y true t = y * gpow h t := by
  unfold ownershipCommitment
  rw [bitVal_true, gpow_one]

/-- When `sᵢ = false` (`sᵢ = 0`), the ownership commitment simplifies to `lᵢ = h^{tᵢ}`. -/
theorem ownershipCommitment_of_unowned (h y : G) (t : ZMod q) :
    ownershipCommitment h y false t = gpow h t := by
  unfold ownershipCommitment
  rw [bitVal_false, gpow_zero, one_mul]

/-- Total controlled assets `\Theta = \sum_{i=1}^n sᵢ · bal(yᵢ)` (`main.tex:369`). -/
@[expose] def totalAssets {n : ℕ} (s : Fin n → Bool) (bal : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, bitVal (s i) * bal i

/-- Natural-number total controlled assets `\sum_{i : sᵢ = 1} bal(yᵢ)`. -/
def totalNatAssets {n : ℕ} (s : Fin n → Bool) (balNat : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, if s i then balNat i else 0

/-- Casting natural-number total assets to `ZMod q` agrees with `totalAssets`. -/
theorem natCast_totalNatAssets {n : ℕ} (s : Fin n → Bool) (balNat : Fin n → ℕ) :
    ((totalNatAssets s balNat : ℕ) : ZMod q) =
      totalAssets s (fun i ↦ (balNat i : ZMod q)) := by
  unfold totalNatAssets totalAssets
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp [bitVal]

/-- Publicly computable aggregate balance commitment `Z_\Theta = \prod_{i=1}^n pᵢ`
(`main.tex:386`). -/
def aggregateCommitment {n : ℕ} (p : Fin n → G) : G :=
  ∏ i : Fin n, p i

/-- Aggregate blinding factor `v = \sum_{i=1}^n vᵢ` (`main.tex:387`). -/
@[expose] def aggregateBlinding {n : ℕ} (v : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, v i

variable [Fintype G]

/-- Equation (1) (`eq:balance-commit`, `main.tex:375`):
`pᵢ = bᵢ^{sᵢ} · h^{vᵢ} = g^{bal(yᵢ)·sᵢ} · h^{vᵢ}`. -/
theorem balanceCommitment_eq (hcard : Fintype.card G = q)
    (g h : G) (bal : ZMod q) (s : Bool) (v : ZMod q) :
    balanceCommitment g h bal s v = gpow g (bal * bitVal s) * gpow h v := by
  unfold balanceCommitment balanceBaseCommitment
  rw [gpow_mul hcard]

/-- Equation (2) (`eq:ownership-commit`, `main.tex:376`): when `yᵢ = g^{xᵢ}`,
`lᵢ = yᵢ^{sᵢ} · h^{tᵢ} = g^{\hat{x}_i} · h^{tᵢ}` where `\hat{x}_i = xᵢ · sᵢ`. -/
theorem ownershipCommitment_eq (hcard : Fintype.card G = q)
    (g h y : G) (x : ZMod q) (hy : y = gpow g x) (s : Bool) (t : ZMod q) :
    ownershipCommitment h y s t = gpow g (x * bitVal s) * gpow h t := by
  unfold ownershipCommitment
  rw [hy, gpow_mul hcard]

/-- When `sᵢ = true` (`sᵢ = 1`), the balance commitment simplifies to `pᵢ = g^{bal(yᵢ)} · h^{vᵢ}`
(`main.tex:431`). -/
theorem balanceCommitment_of_owned (hcard : Fintype.card G = q)
    (g h : G) (bal v : ZMod q) :
    balanceCommitment g h bal true v = gpow g bal * gpow h v := by
  rw [balanceCommitment_eq hcard, bitVal_true, mul_one]

/-- When `sᵢ = false` (`sᵢ = 0`), the balance commitment simplifies to `pᵢ = h^{vᵢ}`. -/
theorem balanceCommitment_of_unowned (hcard : Fintype.card G = q)
    (g h : G) (bal v : ZMod q) :
    balanceCommitment g h bal false v = gpow h v := by
  rw [balanceCommitment_eq hcard, bitVal_false, mul_zero, gpow_zero, one_mul]

/-- Homomorphic aggregation of Provisions balance commitments (`main.tex:386-387`):
if `pᵢ = g^{bal(yᵢ)·sᵢ} · h^{vᵢ}` for all `i`, then
`Z_\Theta = \prod_{i=1}^n pᵢ = g^\Theta · h^v` where `\Theta = \sum sᵢ · bal(yᵢ)` and
`v = \sum vᵢ`. -/
theorem aggregateCommitment_eq {n : ℕ} (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) (bal : Fin n → ZMod q) (s : Fin n → Bool) (v : Fin n → ZMod q)
    (p : Fin n → G) (hp : ∀ i, p i = balanceCommitment g h (bal i) (s i) (v i)) :
    aggregateCommitment p =
      gpow g (totalAssets s bal) * gpow h (aggregateBlinding v) := by
  unfold aggregateCommitment totalAssets aggregateBlinding
  have h1 : (∏ i : Fin n, p i) =
      (∏ i : Fin n, gpow g (bitVal (s i) * bal i)) * ∏ i : Fin n, gpow h (v i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hp i, balanceCommitment_eq hcard, mul_comm (bal i)]
  rw [h1, prod_gpow hcard, prod_gpow hcard]

/-- Unconditional perfect hiding of Pedersen commitments in a prime-order group: for any base
element `base : G` and any generator `h ≠ 1`, sampling `r ← Uniform(ZMod q)` yields `base * h^r`
uniformly distributed on `G` (independent of `base`). -/
theorem mul_gpow_uniform [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) (base : G) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r ↦ base * gpow h r) =
      PMF.uniformOfFintype G := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have : Nonempty G := ⟨base⟩
  let e : ZMod q ≃ G := (gpowEquiv hcard hh).trans (Equiv.mulLeft base)
  have he : (fun r ↦ base * gpow h r) = e := by
    funext r
    simp [e]
  rw [he]
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, ZMod.card, hcard]
  · intro r hr
    have hne : x ≠ e r := fun hxe ↦ hr (e.injective (by simpa using hxe.symm))
    simp [hne]

/-- Perfect hiding of Provisions balance commitments `pᵢ` (`main.tex:375`): for any generator
`h ≠ 1`, any balance `bal`, and any ownership bit `s`, a uniform blinding `v ← Uniform(ZMod q)`
makes `pᵢ` uniformly distributed on `G`. -/
theorem balanceCommitment_uniform [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) (g : G) (bal : ZMod q) (s : Bool) :
    (PMF.uniformOfFintype (ZMod q)).map (fun v ↦ balanceCommitment g h bal s v) =
      PMF.uniformOfFintype G := by
  simp only [balanceCommitment]
  exact mul_gpow_uniform hcard hh (gpow (balanceBaseCommitment g bal) (bitVal (q := q) s))

/-- Perfect hiding of Provisions ownership commitments `lᵢ` (`main.tex:376`): for any generator
`h ≠ 1`, any public key `y`, and any ownership bit `s`, a uniform blinding `t ← Uniform(ZMod q)`
makes `lᵢ` uniformly distributed on `G`. -/
theorem ownershipCommitment_uniform [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) (y : G) (s : Bool) :
    (PMF.uniformOfFintype (ZMod q)).map (fun t ↦ ownershipCommitment h y s t) =
      PMF.uniformOfFintype G := by
  simp only [ownershipCommitment]
  exact mul_gpow_uniform hcard hh (gpow y (bitVal (q := q) s))

/-- Pedersen binding for asset declarations: if the same commitment `Z` opens to two distinct
asset totals `\Theta₁ ≠ \Theta₂` (`Z = g^{\Theta₁} h^{v₁} = g^{\Theta₂} h^{v₂}`), then
`(v₂ - v₁) * (\Theta₁ - \Theta₂)⁻¹` is the discrete logarithm of `g` in base `h`. -/
theorem dlog_of_double_asset_opening [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h Z : G} {θ₁ θ₂ v₁ v₂ : ZMod q} (hne : θ₁ ≠ θ₂)
    (h₁ : Z = gpow g θ₁ * gpow h v₁) (h₂ : Z = gpow g θ₂ * gpow h v₂) :
    g = gpow h ((v₂ - v₁) * (θ₁ - θ₂)⁻¹) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsub_ne : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hne
  have heq : gpow g (θ₁ - θ₂) = gpow h (v₂ - v₁) := by
    rw [gpow_sub hcard, gpow_sub hcard]
    have h12 : gpow g θ₁ * gpow h v₁ = gpow g θ₂ * gpow h v₂ := h₁.symm.trans h₂
    have hmul : gpow g θ₁ * (gpow g θ₂)⁻¹ * gpow h v₁ = gpow h v₂ := by
      calc gpow g θ₁ * (gpow g θ₂)⁻¹ * gpow h v₁
          = (gpow g θ₁ * gpow h v₁) * (gpow g θ₂)⁻¹ := by ac_rfl
        _ = (gpow g θ₂ * gpow h v₂) * (gpow g θ₂)⁻¹ := by rw [h12]
        _ = gpow h v₂ := by rw [mul_comm (gpow g θ₂), mul_inv_cancel_right]
    rw [← hmul, mul_inv_cancel_right]
  calc g = gpow g 1 := (gpow_one g).symm
    _ = gpow g ((θ₁ - θ₂) * (θ₁ - θ₂)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne]
    _ = gpow (gpow g (θ₁ - θ₂)) (θ₁ - θ₂)⁻¹ := (gpow_mul hcard g _ _).symm
    _ = gpow (gpow h (v₂ - v₁)) (θ₁ - θ₂)⁻¹ := by rw [heq]
    _ = gpow h ((v₂ - v₁) * (θ₁ - θ₂)⁻¹) := gpow_mul hcard h _ _

/-- Binding soundness of the `pᵢ` check in `\mathcal{P}_{address}` (`main.tex:425-434`): if an
unowned address (`sᵢ = false`) has nonzero balance `bal ≠ 0` and its balance commitment
`pᵢ = h^{v'}` also satisfies the `sᵢ = 1` relation `pᵢ = g^{bal} · h^v`, then
`(v' - v) * bal⁻¹` is the discrete logarithm of `g` in base `h`. -/
theorem dlog_of_unowned_balance_opening [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h p : G} {bal v' v : ZMod q} (hbal : bal ≠ 0)
    (hunowned : p = balanceCommitment g h bal false v')
    (howned : p = gpow g bal * gpow h v) :
    g = gpow h ((v' - v) * bal⁻¹) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [balanceCommitment_of_unowned hcard] at hunowned
  have h1 : p = gpow g bal * gpow h v := howned
  have h2 : p = gpow g (0 : ZMod q) * gpow h v' := by simpa using hunowned
  simpa using dlog_of_double_asset_opening hcard hbal h1 h2

/-- Binding soundness of the `lᵢ` check in `\mathcal{P}_{address}` (`main.tex:425-434`): if an
unowned address (`sᵢ = false`) with public key `yᵢ = g^{xᵢ}` (`xᵢ ≠ 0`) has ownership commitment
`lᵢ = h^{t'}` also satisfying `lᵢ = yᵢ · h^t`, then `(t' - t) * xᵢ⁻¹` is the discrete logarithm
of `g` in base `h`. -/
theorem dlog_of_unowned_ownership_opening [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h y l : G} {x t' t : ZMod q} (hx : x ≠ 0) (hy : y = gpow g x)
    (hunowned : l = ownershipCommitment h y false t')
    (howned : l = y * gpow h t) :
    g = gpow h ((t' - t) * x⁻¹) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [ownershipCommitment_of_unowned] at hunowned
  have h1 : l = gpow g x * gpow h t := by rwa [← hy]
  have h2 : l = gpow g (0 : ZMod q) * gpow h t' := by simpa using hunowned
  simpa using dlog_of_double_asset_opening hcard hx h1 h2

end ProvisionsCommitments

section MultiplicativeSchnorr

open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal NNReal

variable {G : Type} [CommGroup G]

/-- Multiplicative Schnorr Sigma protocol in base `h : G` over a group `G` of order `q`, proving
knowledge of `x : ZMod q` with `h^x = u` (`main.tex:390,434`). This is the multiplicative-notation
counterpart of `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`. -/
@[expose] noncomputable def schnorrMulProtocol [DecidableEq G] (q : ℕ) [NeZero q] (h : G) :
    SigmaProtocol (ZMod q) G G (ZMod q) (ZMod q) where
  State := ZMod q
  commit _ _ := (PMF.uniformOfFintype (ZMod q)).map fun r ↦ (gpow h r, r)
  respond x _ r c := r + c * x
  verify u lam c theta := decide (gpow h theta = lam * gpow u c)

/-- Deterministic special-soundness witness extractor `(c - c')⁻¹ * (θ - θ')` for
`schnorrMulProtocol`. -/
@[expose] def schnorrMulExtract {q : ℕ} (_ : G) (_ : G) (c theta c' theta' : ZMod q) : ZMod q :=
  (c - c')⁻¹ * (theta - theta')

/-- Exact special-HVZK simulator for `schnorrMulProtocol`: draw uniform `θ : ZMod q` and solve
`λ = h^θ · u^{-c}`. -/
noncomputable def schnorrMulSimulate (q : ℕ) [NeZero q] (h : G) (u : G) (c : ZMod q) :
    PMF (G × ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).map fun theta ↦ (gpow h theta * (gpow u c)⁻¹, theta)

/-- `ProbComp` commitment sampler realizing `schnorrMulProtocol.commit`. -/
noncomputable def schnorrMulCommitComp (q : ℕ) [NeZero q] (h : G) :
    ZMod q → G → ProbComp (G × ZMod q) :=
  fun _ _ ↦ (fun r ↦ (gpow h r, r)) <$> ProbComp.uniform (ZMod q)

/-- `ProbComp` simulator realizing `schnorrMulSimulate`. -/
noncomputable def schnorrMulSimComp (q : ℕ) [NeZero q] (h : G) (u : G) (c : ZMod q) :
    ProbComp (G × ZMod q) :=
  (fun theta ↦ (gpow h theta * (gpow u c)⁻¹, theta)) <$> ProbComp.uniform (ZMod q)

/-- Verification predicate of `schnorrMulProtocol`: `h^θ = λ · u^c`. -/
@[simp]
theorem schnorrMulProtocol_accepts_iff [DecidableEq G] {q : ℕ} [NeZero q]
    {h u lam : G} {c theta : ZMod q} :
    (schnorrMulProtocol q h).Accepts u lam c theta ↔ gpow h theta = lam * gpow u c := by
  simp [SigmaProtocol.Accepts, schnorrMulProtocol]

/-- Commitment distribution of `schnorrMulProtocol`: draw uniform `r` and output `(h^r, r)`. -/
theorem schnorrMulProtocol_commit [DecidableEq G] (q : ℕ) [NeZero q] (h : G)
    (x : ZMod q) (u : G) :
    (schnorrMulProtocol q h).commit x u =
      (PMF.uniformOfFintype (ZMod q)).map fun r ↦ (gpow h r, r) :=
  rfl

/-- Independence of `schnorrMulCommitComp` from statement and witness. -/
theorem schnorrMulCommitComp_const (q : ℕ) [NeZero q] (h : G) (x₁ x₂ : ZMod q) (u₁ u₂ : G) :
    schnorrMulCommitComp q h x₁ u₁ = schnorrMulCommitComp q h x₂ u₂ := by
  simp [schnorrMulCommitComp]

/-- `ProbComp.eval` of `schnorrMulCommitComp` equals the uniform commitment law. -/
theorem eval_schnorrMulCommitComp (q : ℕ) [NeZero q] (h : G) (x : ZMod q) (u : G) :
    ProbComp.eval (schnorrMulCommitComp q h x u) =
      (PMF.uniformOfFintype (ZMod q)).map fun r ↦ (gpow h r, r) := by
  simp [schnorrMulCommitComp]

/-- Transcript distribution of `schnorrMulProtocol`. -/
theorem schnorrMulProtocol_transcript [DecidableEq G] (q : ℕ) [NeZero q] (h : G)
    (x : ZMod q) (u : G) (c : ZMod q) :
    (schnorrMulProtocol q h).transcript x u c =
      (PMF.uniformOfFintype (ZMod q)).map fun r ↦ (gpow h r, r + c * x) := by
  simp only [SigmaProtocol.transcript, schnorrMulProtocol, PMF.map_comp]
  rfl

/-- `schnorrMulCommitComp` realizes `(schnorrMulProtocol q h).commit`. -/
theorem commitRealizedBy_schnorrMul [DecidableEq G] (q : ℕ) [NeZero q] (h : G) :
    (schnorrMulProtocol q h).CommitRealizedBy (schnorrMulCommitComp q h) := by
  intro x u
  simp [schnorrMulCommitComp, schnorrMulProtocol]

/-- `schnorrMulSimComp` evaluates to `schnorrMulSimulate`. -/
@[simp]
theorem eval_schnorrMulSimComp (q : ℕ) [NeZero q] (h u : G) (c : ZMod q) :
    ProbComp.eval (schnorrMulSimComp q h u c) = schnorrMulSimulate q h u c := by
  simp [schnorrMulSimComp, schnorrMulSimulate]

variable [Fintype G] [DecidableEq G] {q : ℕ}

/-- First-projection commitment marginal of `schnorrMulProtocol` for any generator `h ≠ 1`:
uniform on `G`. -/
theorem schnorrMulProtocol_commit_map_fst [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) (x : ZMod q) (u : G) :
    ((schnorrMulProtocol q h).commit x u).map Prod.fst = PMF.uniformOfFintype G := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h1 := mul_gpow_uniform hcard hh (1 : G)
  simp only [one_mul] at h1
  simpa [schnorrMulProtocol, PMF.map_comp, Function.comp_def] using h1

/-- Completeness of `schnorrMulProtocol` for `h^x = u`. -/
theorem schnorrMulProtocol_complete (hcard : Fintype.card G = q) [NeZero q] (h : G) :
    (schnorrMulProtocol q h).Complete fun x u ↦ gpow h x = u := by
  intro x u hxu c tz htz
  rw [schnorrMulProtocol_transcript] at htz
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
  rw [schnorrMulProtocol_accepts_iff, gpow_add hcard, ← hxu, gpow_mul hcard, mul_comm c x]

/-- 2-special soundness of `schnorrMulProtocol` when `q` is prime. -/
theorem schnorrMulProtocol_specialSoundness [Fact q.Prime] (hcard : Fintype.card G = q) (h : G) :
    (schnorrMulProtocol q h).SpecialSoundness (fun x u ↦ gpow h x = u) schnorrMulExtract := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro u lam c theta c' theta' hc hacc hacc'
  rw [schnorrMulProtocol_accepts_iff] at hacc hacc'
  have hne : c - c' ≠ 0 := sub_ne_zero.mpr hc
  have hdiff : gpow h (theta - theta') = gpow u (c - c') := by
    rw [gpow_sub hcard, gpow_sub hcard, hacc, hacc']
    calc lam * gpow u c * (lam * gpow u c')⁻¹
        = (lam * lam⁻¹) * (gpow u c * (gpow u c')⁻¹) := by
          rw [mul_inv]; ac_rfl
      _ = gpow u c * (gpow u c')⁻¹ := by rw [mul_inv_cancel, one_mul]
  calc gpow h (schnorrMulExtract u lam c theta c' theta')
      = gpow h ((theta - theta') * (c - c')⁻¹) := by
        simp [schnorrMulExtract, mul_comm]
    _ = gpow (gpow h (theta - theta')) (c - c')⁻¹ := (gpow_mul hcard h _ _).symm
    _ = gpow (gpow u (c - c')) (c - c')⁻¹ := by rw [hdiff]
    _ = gpow u ((c - c') * (c - c')⁻¹) := gpow_mul hcard u _ _
    _ = gpow u 1 := by rw [mul_inv_cancel₀ hne]
    _ = u := gpow_one u

/-- Exact special HVZK of `schnorrMulProtocol`. -/
theorem schnorrMulProtocol_specialHVZK (hcard : Fintype.card G = q) [NeZero q] (h : G) :
    (schnorrMulProtocol q h).SpecialHVZK (fun x u ↦ gpow h x = u) (schnorrMulSimulate q h) where
  accepts u c tz htz := by
    obtain ⟨theta, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [schnorrMulProtocol_accepts_iff, inv_mul_cancel_right]
  transcript_eq x u hxu c := by
    rw [schnorrMulProtocol_transcript, schnorrMulSimulate]
    conv_lhs => rw [← PMF.uniformOfFintype_map_add_right (c * x), PMF.map_comp]
    congr 1 with r : 1
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    rw [gpow_add hcard, ← hxu, gpow_mul hcard, mul_comm c x, mul_inv_cancel_right]

/-- Unpredictable commitments for `schnorrMulProtocol` when `h ≠ 1` (generator of `G`):
every commitment element occurs with probability `1 / q`. -/
theorem schnorrMulProtocol_unpredictableCommitments [Fact q.Prime] (hcard : Fintype.card G = q)
    {h : G} (hh : h ≠ 1) :
    (schnorrMulProtocol q h).UnpredictableCommitments
      (fun x u ↦ gpow h x = u) (1 / (q : ℝ≥0)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro x u _ t
  rw [schnorrMulProtocol_commit_map_fst hcard hh, PMF.uniformOfFintype_apply, hcard]
  have hq : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [ENNReal.coe_div hq, ENNReal.coe_one, ENNReal.coe_natCast, one_div]

end MultiplicativeSchnorr

end Papers.arxiv_2107_12069
