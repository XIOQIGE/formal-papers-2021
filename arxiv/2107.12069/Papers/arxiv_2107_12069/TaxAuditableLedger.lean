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

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tax Auditable Distributed Ledger

Formalization of Section 1.1 (`sec:taxation`) and Section 2 (`sec:taxchain`) of
Dimitris Karakostas and Aggelos Kiayias, *Filling the Tax Gap via Programmable Money*
(`arXiv:2107.12069`).

An auditable distributed ledger (`\mathcal{L}^t`) freezes assets held at uncertified addresses
at the end of each taxation period (every `d` blocks; `d = 52560` in the Bitcoin instantiation).
To unfreeze assets, a taxpayer certifies a freshly generated address `\alpha_U` with the
taxation authority `T`, obtaining a certified address `\langle \alpha_U, \sigma \rangle` where
`\sigma` is a digital signature under `T`'s verification key `vk_T` in a
`Cslib.Crypto.Signature.Scheme`. Miners accept a transaction spending frozen assets only when the
destination is a valid certified address, allowing `T` to compute the taxpayer's declared assets
`\Theta_U = \sum_{i=1}^n bal(\alpha_U[i])`.

## Main definitions

* `Papers.arxiv_2107_12069.CertifiedAddress`: a pair `\langle \alpha, \sigma \rangle` of an
  address and a certification signature from a taxation authority.
* `Papers.arxiv_2107_12069.RecipientAddress`: standard or certified destination address.
* `Papers.arxiv_2107_12069.LedgerTransaction`: transaction
  `\tau = \langle \alpha_s, \alpha_d, \Theta \rangle`.
* `Papers.arxiv_2107_12069.TaxAuditingSchedule`: taxation period parameter `d > 0` and
  tax-auditing block predicate (`d ∣ height` for `height > 0`), instantiated at `52560` blocks.
* `Papers.arxiv_2107_12069.IsValidCertifiedAddress`, `IsValidUnfreezingTx`: single-authority
  certification and unfreezing validity predicates.
* `Papers.arxiv_2107_12069.IsValidFederationUnfreezingTx`: multi-authority federation validity.
* `Papers.arxiv_2107_12069.IsValidKeyUpdate`: authority key-rotation certification validity.
* `Papers.arxiv_2107_12069.declaredTaxpayerAssets`: total balance `\Theta_U` across a taxpayer's
  certified addresses.

## Main results

* `Papers.arxiv_2107_12069.isValidCertifiedAddress_of_sign`: correctness of honest address
  certification under a correct signature scheme.
* `Papers.arxiv_2107_12069.not_isValidUnfreezingTx_standard`: standard (uncertified) destinations
  never unfreeze frozen assets.
* `Papers.arxiv_2107_12069.unfreezingTx_registered_or_forgery`: any valid unfreezing transaction
  targets either an address registered by `T` or an existential signature forgery under `vk_T`.
* `Papers.arxiv_2107_12069.declaredTaxpayerAssets_le_of_subset`: monotonicity of declared assets.
* `Papers.arxiv_2107_12069.isValidFederationUnfreezingTx_iff_single`: reduction of a singleton
  authority federation to the single-authority rule.
-/

public section

namespace Papers.arxiv_2107_12069

open Cslib Cslib.Crypto.Signature Cslib.Probability

/-- A certified taxation address `\alpha_U^t = \langle \alpha_U, \sigma \rangle` pairing a ledger
address with a taxation authority's signature (`main.tex:268-269`). -/
@[ext]
structure CertifiedAddress (Addr Sig : Type) where
  /-- The underlying ledger address `\alpha_U`. -/
  address : Addr
  /-- The taxation authority's certification signature `\sigma = Sign(\alpha_U, sk_T)`. -/
  signature : Sig

/-- A destination address in an auditable ledger: either a standard address or a certified
taxation address (`main.tex:268-277`). -/
inductive RecipientAddress (Addr Sig : Type) where
  /-- A standard (non-certified) ledger address. -/
  | standard (address : Addr)
  /-- A taxation-certified address `\langle \alpha, \sigma \rangle`. -/
  | certified (cert : CertifiedAddress Addr Sig)

/-- A ledger transaction `\tau = \langle \alpha_s, \alpha_d, \Theta \rangle` moving `amount` assets
from `source` to `dest` (`main.tex:274`). -/
@[ext]
structure LedgerTransaction (Addr Sig Asset : Type) where
  /-- Source address `\alpha_s`. -/
  source : Addr
  /-- Destination address `\alpha_d`. -/
  dest : RecipientAddress Addr Sig
  /-- Transferred asset amount `\Theta`. -/
  amount : Asset

/-- Taxation period schedule with positive period length `period` (`d` blocks; `main.tex:255`,
`307-309`). -/
@[ext]
structure TaxAuditingSchedule where
  /-- Number of blocks `d` in each taxation period. -/
  period : ℕ
  /-- The taxation period length is strictly positive. -/
  period_pos : 0 < period

/-- Block `height` is a tax-auditing block when it is a positive multiple of the taxation period
(`main.tex:308-309`). -/
def TaxAuditingSchedule.IsTaxAuditingBlock (sched : TaxAuditingSchedule) (height : ℕ) : Prop :=
  height ≠ 0 ∧ sched.period ∣ height

/-- The Bitcoin-like taxation period of `52560` blocks (~1 calendar year; `main.tex:308`). -/
def bitcoinTaxSchedule : TaxAuditingSchedule where
  period := 52560
  period_pos := by decide

/-- Block `52560` and all its positive multiples are tax-auditing blocks in `\mathcal{L}^t`. -/
theorem bitcoinTaxSchedule_isTaxAuditingBlock_mul {k : ℕ} (hk : k ≠ 0) :
    bitcoinTaxSchedule.IsTaxAuditingBlock (52560 * k) :=
  ⟨Nat.mul_ne_zero (by decide) hk, ⟨k, rfl⟩⟩

section SingleAuthority

variable {PK SK Addr Sig Asset : Type}

/-- Validity of a certified address `\langle \alpha, \sigma \rangle` under taxation authority
verification key `vk`: `Verify(\alpha, \sigma, vk) = 1` (`main.tex:276-277`). -/
def IsValidCertifiedAddress (S : Scheme PK SK Addr Sig) (vk : PK)
    (c : CertifiedAddress Addr Sig) : Prop :=
  S.verify vk c.address c.signature = true

/-- Validity of a transaction `\tau = \langle \alpha_s, \alpha_d, \Theta \rangle` spending frozen
assets: `\alpha_d = \langle \alpha, \sigma \rangle` with `Verify(\alpha, \sigma, vk) = 1`
(`main.tex:274-277`). -/
def IsValidUnfreezingTx (S : Scheme PK SK Addr Sig) (vk : PK)
    (τ : LedgerTransaction Addr Sig Asset) : Prop :=
  match τ.dest with
  | .standard _ => False
  | .certified c => IsValidCertifiedAddress S vk c

/-- A transaction sending frozen assets to a standard (non-certified) address is rejected. -/
@[simp]
theorem not_isValidUnfreezingTx_standard (S : Scheme PK SK Addr Sig) (vk : PK)
    (src dst : Addr) (amt : Asset) :
    ¬ IsValidUnfreezingTx S vk ⟨src, .standard dst, amt⟩ :=
  id

/-- A transaction sending frozen assets to a certified address is valid iff its certification
signature verifies. -/
@[simp]
theorem isValidUnfreezingTx_certified_iff (S : Scheme PK SK Addr Sig) (vk : PK)
    (src : Addr) (c : CertifiedAddress Addr Sig) (amt : Asset) :
    IsValidUnfreezingTx S vk ⟨src, .certified c, amt⟩ ↔ IsValidCertifiedAddress S vk c :=
  Iff.rfl

/-- Honest certification under a correct signature scheme always produces a valid certified
address (`main.tex:266-269`). -/
theorem isValidCertifiedAddress_of_sign {S : Scheme PK SK Addr Sig} (hS : S.Correct)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support) (α : Addr)
    {σ : Sig} (hσ : σ ∈ (ProbComp.eval (S.sign keys.2 α)).support) :
    IsValidCertifiedAddress S keys.1 ⟨α, σ⟩ :=
  hS keys hkeys α σ hσ

/-- Honest certification makes any unfreezing transaction to the certified address valid. -/
theorem isValidUnfreezingTx_of_sign {S : Scheme PK SK Addr Sig} (hS : S.Correct)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (src α : Addr) (amt : Asset)
    {σ : Sig} (hσ : σ ∈ (ProbComp.eval (S.sign keys.2 α)).support) :
    IsValidUnfreezingTx S keys.1 ⟨src, .certified ⟨α, σ⟩, amt⟩ :=
  isValidCertifiedAddress_of_sign hS hkeys α hσ

/-- Unfreezing soundness vs. signature forgery (`main.tex:274-282`): given the set `registered` of
addresses ever certified by the taxation authority `T`, any valid unfreezing transaction either
transfers funds to an address in `registered` (and is therefore visible to `T`'s audit) or
exhibits a valid signature forgery `(α, σ)` on an uncertified address `α ∉ registered`. -/
theorem unfreezingTx_registered_or_forgery (S : Scheme PK SK Addr Sig) (vk : PK)
    (registered : Set Addr) (τ : LedgerTransaction Addr Sig Asset)
    (hvalid : IsValidUnfreezingTx S vk τ) :
    ∃ c : CertifiedAddress Addr Sig, τ.dest = .certified c ∧
      (c.address ∈ registered ∨
        (c.address ∉ registered ∧ S.verify vk c.address c.signature = true)) := by
  cases hdest : τ.dest with
  | standard a =>
    simp [IsValidUnfreezingTx, hdest] at hvalid
  | certified c =>
    refine ⟨c, rfl, ?_⟩
    by_cases hreg : c.address ∈ registered
    · exact Or.inl hreg
    · refine Or.inr ⟨hreg, ?_⟩
      simpa [IsValidUnfreezingTx, IsValidCertifiedAddress, hdest] using hvalid

/-- Authority key-update validity: `T` signs a fresh verification key `vkNew` under its current
signing key, verified against `vkOld` (`main.tex:305-307`). -/
def IsValidKeyUpdate (S : Scheme PK SK PK Sig) (vkOld vkNew : PK) (σ : Sig) : Prop :=
  S.verify vkOld vkNew σ = true

/-- An honest key update issued under a correct signature scheme is valid. -/
theorem isValidKeyUpdate_of_sign {S : Scheme PK SK PK Sig} (hS : S.Correct)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support) (vkNew : PK)
    {σ : Sig} (hσ : σ ∈ (ProbComp.eval (S.sign keys.2 vkNew)).support) :
    IsValidKeyUpdate S keys.1 vkNew σ :=
  hS keys hkeys vkNew σ hσ

end SingleAuthority

section Federation

variable {AuthId : Type*} {PK SK Addr Sig Asset : Type}

/-- Validity of an unfreezing transaction in a federation of taxation authorities, where each
authority `j : AuthId` publishes its verification key `keys j` on the ledger (`main.tex:284-288`).
-/
def IsValidFederationUnfreezingTx (S : Scheme PK SK Addr Sig) (keys : AuthId → PK)
    (τ : LedgerTransaction Addr Sig Asset) : Prop :=
  ∃ j : AuthId, IsValidUnfreezingTx S (keys j) τ

/-- A federation with a unique taxation authority reduces directly to the single-authority
validity condition. -/
theorem isValidFederationUnfreezingTx_iff_single [Unique AuthId]
    (S : Scheme PK SK Addr Sig) (keys : AuthId → PK)
    (τ : LedgerTransaction Addr Sig Asset) :
    IsValidFederationUnfreezingTx S keys τ ↔ IsValidUnfreezingTx S (keys default) τ := by
  constructor
  · rintro ⟨j, hj⟩
    rwa [Unique.eq_default j] at hj
  · exact fun h ↦ ⟨default, h⟩

end Federation

section AssetAccounting

variable {Addr Asset : Type*} [AddCommMonoid Asset]

/-- Total assets `\Theta_U := \sum_{\alpha \in A_U} bal(\alpha)` declared by taxpayer `U` across
the finite set `addrs` of `U`'s certified addresses (`main.tex:154`, `280-282`). -/
def declaredTaxpayerAssets (bal : Addr → Asset) (addrs : Finset Addr) : Asset :=
  ∑ α ∈ addrs, bal α

/-- The declared assets over an empty address set are zero. -/
@[simp]
theorem declaredTaxpayerAssets_empty (bal : Addr → Asset) :
    declaredTaxpayerAssets bal ∅ = 0 :=
  Finset.sum_empty

/-- Declaring an additional distinct certified address adds its balance to `\Theta_U`. -/
theorem declaredTaxpayerAssets_insert [DecidableEq Addr] (bal : Addr → Asset)
    {addrs : Finset Addr} {α : Addr} (hα : α ∉ addrs) :
    declaredTaxpayerAssets bal (insert α addrs) = bal α + declaredTaxpayerAssets bal addrs :=
  Finset.sum_insert hα

/-- Under nonnegative balances, certifying a subset of addresses yields declared assets at most
the taxpayer's full asset total. -/
theorem declaredTaxpayerAssets_le_of_subset {Asset' : Type*} [AddCommMonoid Asset']
    [PartialOrder Asset'] [CanonicallyOrderedAdd Asset']
    (bal : Addr → Asset') {declared owned : Finset Addr} (hsub : declared ⊆ owned) :
    declaredTaxpayerAssets bal declared ≤ declaredTaxpayerAssets bal owned :=
  Finset.sum_le_sum_of_subset hsub

/-- When every owned address is certified and registered in `A_U`, the authority's computed
asset sum equals the taxpayer's full balance across all owned addresses (`main.tex:154,280`). -/
theorem declaredTaxpayerAssets_eq_of_eq (bal : Addr → Asset)
    {declared owned : Finset Addr} (heq : declared = owned) :
    declaredTaxpayerAssets bal declared = declaredTaxpayerAssets bal owned :=
  congrArg (declaredTaxpayerAssets bal) heq

end AssetAccounting

section Witness

/-- Non-degenerate intended-domain witness for Section 2: a correct signature scheme on
`ℕ`-keyed addresses over `ZMod 7`, valid honest certification, rejection of uncertified
destinations, and exact Bitcoin-period accounting at block `52560`. -/
theorem taxAuditableLedger_nonvacuity :
    ∃ (S : Scheme (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)) (vk sk α : ZMod 7) (σ : ZMod 7),
      S.Correct ∧
      (vk, sk) ∈ (ProbComp.eval S.keyGen).support ∧
      σ ∈ (ProbComp.eval (S.sign sk α)).support ∧
      IsValidUnfreezingTx S vk ⟨(1 : ZMod 7), .certified ⟨α, σ⟩, (42 : ℕ)⟩ ∧
      ¬ IsValidUnfreezingTx S vk ⟨(1 : ZMod 7), .standard α, (42 : ℕ)⟩ ∧
      bitcoinTaxSchedule.IsTaxAuditingBlock 52560 ∧
      declaredTaxpayerAssets (fun a : ZMod 7 ↦ a.val * 10) ({(2 : ZMod 7), 3} : Finset (ZMod 7))
        = 50 := by
  let S : Scheme (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) :=
    { keyGen := pure (3, 3)
      sign := fun sk m ↦ pure (sk * m + 1)
      verify := fun vk m σ ↦ decide (σ = vk * m + 1) }
  have hS : S.Correct := by
    intro keys hkeys m σ hσ
    simp only [S, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
    subst hkeys hσ
    simp [S]
  have hkeys : ((3 : ZMod 7), (3 : ZMod 7)) ∈ (ProbComp.eval S.keyGen).support := by
    simp [S]
  have hσ : (3 * 2 + 1 : ZMod 7) ∈ (ProbComp.eval (S.sign 3 2)).support := by
    simp [S]
  refine ⟨S, 3, 3, 2, 3 * 2 + 1, hS, hkeys, hσ,
    isValidUnfreezingTx_of_sign hS hkeys 1 2 42 hσ,
    not_isValidUnfreezingTx_standard S 3 1 2 42,
    by simpa using bitcoinTaxSchedule_isTaxAuditingBlock_mul (k := 1) (by decide), ?_⟩
  decide

end Witness

end Papers.arxiv_2107_12069
