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

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction
public import Papers.arxiv_2107_12069.ProvisionsDefs
import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Sound
import CslibFrontier.Probability.PMF

/-!
# Address Verification Protocol `\mathcal{P}_{address}` (Lemma 2)

Formalization of Figure 2 (`fig:taxation_verification_proto`), Lemma 2 (`thm:user-proto`,
`main.tex:417-460`), and the Fiat–Shamir NIZK transformation (`main.tex:462-464`) of
Dimitris Karakostas and Aggelos Kiayias, *Filling the Tax Gap via Programmable Money*
(`arXiv:2107.12069`).

Given public generators `g, h` of a prime-order group `G` of order `q` and public address data
`(y_i, l_i, p_i, bal(y_i))`, the protocol `\mathcal{P}_{address}` proves knowledge of
`(t_i, v_i) \in \mathbb{Z}_q \times \mathbb{Z}_q` satisfying `l_i = y_i \cdot h^{t_i}` and
`p_i = g^{bal(y_i)} \cdot h^{v_i}`:
1. Prover samples `r_1, r_2 \xleftarrow{\$} \mathbb{Z}_q` and sends
   `(\lambda_1, \lambda_2) = (h^{r_1}, h^{r_2})`.
2. Verifier replies with challenge `c \xleftarrow{\$} \mathbb{Z}_q`.
3. Prover sends `(\theta_1, \theta_2) = (r_1 + c \cdot t_i, r_2 + c \cdot v_i)`.
4. Verifier accepts iff `h^{\theta_1} = \lambda_1 \cdot (l_i \cdot y_i^{-1})^c` and
   `h^{\theta_2} = \lambda_2 \cdot (p_i \cdot g^{-bal(y_i)})^c`.

The protocol is constructed via `SigmaProtocol.andProof` and `SigmaProtocol.comap` from two
copies of `schnorrMulProtocol q h`.

## Main definitions

* `Papers.arxiv_2107_12069.AddressStatement`: public statement `(y_i, l_i, p_i, bal(y_i))`.
* `Papers.arxiv_2107_12069.AddressRelation`: relation
  `l_i = y_i \cdot h^{t_i} \land p_i = g^{bal(y_i)} \cdot h^{v_i}`.
* `Papers.arxiv_2107_12069.addressVerificationProtocol`: `\mathcal{P}_{address}` as a
  `Cslib.Crypto.Protocols.SigmaProtocol`.
* `Papers.arxiv_2107_12069.addressVerificationExtract`, `addressVerificationSimulate`: explicit
  special-soundness extractor and perfect special-HVZK simulator.
* `Papers.arxiv_2107_12069.PayerAddressAuditAccepted`: full two-condition payer address audit
  checking `addr = H(y_i)` alongside `\mathcal{P}_{address}` (`main.tex:421-436`).

## Main results

* `Papers.arxiv_2107_12069.addressVerification_complete`,
  `addressVerification_specialSoundness`, `addressVerification_specialHVZK`,
  `lemma_user_proto`: Lemma 2 (`thm:user-proto`), completeness, 2-special soundness, and exact
  special HVZK for `\mathcal{P}_{address}`.
* `Papers.arxiv_2107_12069.addressVerification_interactive_complete`,
  `addressVerification_interactive_sound`, `addressVerification_interactive_hvzk`: plain-model
  interactive completeness, soundness error `1 / q`, and `0`-error HVZK.
* `Papers.arxiv_2107_12069.addressVerification_fiatShamirNIZK_complete`,
  `addressVerification_fiatShamirNIZK_zk_bound`, `addressVerification_fiatShamirNIZK_pok_bound`,
  `addressVerification_fiatShamirNIZK_soundness_of_false`: random-oracle Fiat–Shamir NIZK
  completeness, adaptive zero-knowledge bound (`Qp * (Qp + Qro) / q^2`), and proof-of-knowledge /
  soundness bounds.
* `Papers.arxiv_2107_12069.addressVerification_dlog_of_unowned_balance`,
  `addressVerification_dlog_of_unowned_ownership`: binding reductions showing that proving
  `s_i = 1` on an unowned key (`s_i = 0`) extracts `\log_h g`.
* `Papers.arxiv_2107_12069.addressVerification_nonvacuity`: concrete prime-order group witness
  (`q = 7`).
-/

public section

namespace Papers.arxiv_2107_12069

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Interactive Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

/-- Public statement `(y_i, l_i, p_i, bal(y_i))` for the Address Verification protocol
`\mathcal{P}_{address}` (`fig:taxation_verification_proto`, `thm:user-proto`, `main.tex:438-460`).
-/
@[ext]
structure AddressStatement (G : Type) (q : ℕ) where
  /-- Public key `y_i` from the Provisions anonymity set. -/
  pubKey : G
  /-- Ownership commitment `l_i = y_i^{s_i} \cdot h^{t_i}`. -/
  ownershipCommit : G
  /-- Balance commitment `p_i = g^{bal(y_i) \cdot s_i} \cdot h^{v_i}`. -/
  balanceCommit : G
  /-- Public balance `bal(y_i)` associated with `y_i`. -/
  balance : ZMod q

instance instDecidableEqAddressStatement {G : Type} {q : ℕ} [DecidableEq G] :
    DecidableEq (AddressStatement G q) := fun a b ↦
  decidable_of_iff
    (a.pubKey = b.pubKey ∧ a.ownershipCommit = b.ownershipCommit ∧
      a.balanceCommit = b.balanceCommit ∧ a.balance = b.balance)
    (by rw [AddressStatement.ext_iff])

section AddressDefs

variable {G : Type} [CommGroup G] {q : ℕ}

/-- Pair of reduced base-`h` targets `(l_i \cdot y_i^{-1}, p_i \cdot g^{-bal(y_i)})`
(`main.tex:450-451`). -/
def addressTargets (g : G) (stmt : AddressStatement G q) : G × G :=
  (stmt.ownershipCommit * stmt.pubKey⁻¹, stmt.balanceCommit * (gpow g stmt.balance)⁻¹)

/-- Witness relation for Lemma 2 (`thm:user-proto`, `main.tex:458-459`):
`l_i = y_i \cdot h^{t_i}` and `p_i = g^{bal(y_i)} \cdot h^{v_i}`. -/
def AddressRelation (g h : G) (w : ZMod q × ZMod q) (stmt : AddressStatement G q) : Prop :=
  stmt.ownershipCommit = stmt.pubKey * gpow h w.1 ∧
  stmt.balanceCommit = gpow g stmt.balance * gpow h w.2

instance instDecidableAddressRelation [DecidableEq G] (g h : G) (w : ZMod q × ZMod q)
    (stmt : AddressStatement G q) : Decidable (AddressRelation g h w stmt) :=
  inferInstanceAs
    (Decidable (stmt.ownershipCommit = stmt.pubKey * gpow h w.1 ∧
      stmt.balanceCommit = gpow g stmt.balance * gpow h w.2))

/-- Equivalence between `AddressRelation` and the AND-composed base-`h` discrete-log relation. -/
theorem addressRelation_iff_and_gpow (g h : G) (w : ZMod q × ZMod q)
    (stmt : AddressStatement G q) :
    AddressRelation g h w stmt ↔
      gpow h w.1 = (addressTargets g stmt).1 ∧ gpow h w.2 = (addressTargets g stmt).2 := by
  unfold AddressRelation addressTargets
  constructor
  · rintro ⟨hl, hp⟩
    exact ⟨by rw [hl, mul_comm stmt.pubKey, mul_inv_cancel_right],
      by rw [hp, mul_comm (gpow g stmt.balance), mul_inv_cancel_right]⟩
  · rintro ⟨hl, hp⟩
    exact ⟨by rw [hl, mul_comm stmt.pubKey, inv_mul_cancel_right],
      by rw [hp, mul_comm (gpow g stmt.balance), inv_mul_cancel_right]⟩

/-- Language reduction from `AddressRelation` to the AND-composed base-`h` discrete-log relation. -/
theorem addressLanguageReduction (g h : G) :
    LanguageReduction (AddressRelation (q := q) g h)
      (fun (w : ZMod q × ZMod q) (u : G × G) ↦ gpow h w.1 = u.1 ∧ gpow h w.2 = u.2)
      (fun w _ ↦ w) (addressTargets g) :=
  LanguageReduction.of_witnessMap
    (fun w stmt hw ↦ (addressRelation_iff_and_gpow g h w stmt).mp hw)
    (fun w _ ↦ w)
    (fun w stmt hw ↦ (addressRelation_iff_and_gpow g h w stmt).mpr hw)

/-- The Address Verification Sigma protocol `\mathcal{P}_{address}`
(`fig:taxation_verification_proto`, `main.tex:438-453`), constructed as the `SigmaProtocol.andProof`
composition of two base-`h` Schnorr protocols pulled back along `addressTargets`. -/
@[expose] noncomputable def addressVerificationProtocol [DecidableEq G] (q : ℕ) [NeZero q]
    (g h : G) :
    SigmaProtocol (ZMod q × ZMod q) (AddressStatement G q) (G × G) (ZMod q) (ZMod q × ZMod q) :=
  ((schnorrMulProtocol q h).andProof (schnorrMulProtocol q h)).comap (fun w _ ↦ w)
    (addressTargets g)

/-- Deterministic special-soundness witness extractor for `\mathcal{P}_{address}`, recovering
`(t_i, v_i) = ((c - c')⁻¹ (θ₁ - θ₁'), (c - c')⁻¹ (θ₂ - θ₂'))`. -/
@[expose] def addressVerificationExtract (_ : AddressStatement G q) (_ : G × G)
    (c : ZMod q) (theta : ZMod q × ZMod q) (c' : ZMod q) (theta' : ZMod q × ZMod q) :
    ZMod q × ZMod q :=
  ((c - c')⁻¹ * (theta.1 - theta'.1), (c - c')⁻¹ * (theta.2 - theta'.2))

/-- Exact special-HVZK simulator for `\mathcal{P}_{address}`: independently simulate both halves at
the shared challenge `c`. -/
noncomputable def addressVerificationSimulate (q : ℕ) [NeZero q] (g h : G)
    (stmt : AddressStatement G q) (c : ZMod q) : PMF ((G × G) × (ZMod q × ZMod q)) :=
  andSimulate (schnorrMulSimulate q h) (schnorrMulSimulate q h) (addressTargets g stmt) c

/-- `ProbComp` commitment sampler realizing `(addressVerificationProtocol q g h).commit`. -/
noncomputable def addressVerificationCommitComp [DecidableEq G] (q : ℕ) [NeZero q] (h : G) :
    ZMod q × ZMod q → AddressStatement G q → ProbComp ((G × G) × (ZMod q × ZMod q)) :=
  fun w stmt ↦
    andCommit (P₀ := schnorrMulProtocol q h) (P₁ := schnorrMulProtocol q h)
      (schnorrMulCommitComp q h) (schnorrMulCommitComp q h) w (addressTargets h stmt)

/-- `ProbComp` simulator realizing `addressVerificationSimulate`. -/
noncomputable def addressVerificationSimComp (q : ℕ) [NeZero q] (g h : G)
    (stmt : AddressStatement G q) (c : ZMod q) : ProbComp ((G × G) × (ZMod q × ZMod q)) :=
  andSimComp (schnorrMulSimComp q h) (schnorrMulSimComp q h) (addressTargets g stmt) c

/-- Full two-condition payer address audit (`main.tex:421-436`): the prover provides an index
`i : Fin n` in the Provisions anonymity set such that (i) the sender address matches `H(y_i)` and
(ii) the conversation `(lam, c, theta)` is accepted by `\mathcal{P}_{address}` for
`(y_i, l_i, p_i, bal(y_i))`. -/
def PayerAddressAuditAccepted [DecidableEq G] (q : ℕ) [NeZero q] {Addr : Type*} {n : ℕ}
    (H : G → Addr) (g h : G) (y l p : Fin n → G) (bal : Fin n → ZMod q)
    (addr : Addr) (i : Fin n) (lam : G × G) (c : ZMod q) (theta : ZMod q × ZMod q) : Prop :=
  addr = H (y i) ∧
  (addressVerificationProtocol q g h).Accepts ⟨y i, l i, p i, bal i⟩ lam c theta

/-- `addressVerificationCommitComp` realizes `(addressVerificationProtocol q g h).commit`. -/
theorem commitRealizedBy_addressVerification [DecidableEq G] (q : ℕ) [NeZero q] (g h : G) :
    (addressVerificationProtocol q g h).CommitRealizedBy (addressVerificationCommitComp q h) := by
  intro w stmt
  have h1 := commitRealizedBy_andProof
    (commitRealizedBy_schnorrMul q h)
    (commitRealizedBy_schnorrMul q h) w (addressTargets g stmt)
  change ProbComp.eval
      (andCommit (P₀ := schnorrMulProtocol q h) (P₁ := schnorrMulProtocol q h)
        (schnorrMulCommitComp q h) (schnorrMulCommitComp q h) w (addressTargets h stmt)) =
    ((schnorrMulProtocol q h).andProof (schnorrMulProtocol q h)).commit w (addressTargets g stmt)
  rw [← h1]
  simp only [andCommit, schnorrMulCommitComp_const q h w.1 w.1 (addressTargets h stmt).1
      (addressTargets g stmt).1,
    schnorrMulCommitComp_const q h w.2 w.2 (addressTargets h stmt).2
      (addressTargets g stmt).2]
  rfl

end AddressDefs

section AddressProtocol

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {q : ℕ}

/-- Step 4 verification equations of `\mathcal{P}_{address}` (`fig:taxation_verification_proto`,
`main.tex:450-451`):
`h^{\theta_1} = \lambda_1 \cdot (l_i \cdot y_i^{-1})^c` and
`h^{\theta_2} = \lambda_2 \cdot (p_i \cdot g^{-bal(y_i)})^c`. -/
theorem addressVerification_accepts_iff (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) (stmt : AddressStatement G q) (lam : G × G) (c : ZMod q) (theta : ZMod q × ZMod q) :
    (addressVerificationProtocol q g h).Accepts stmt lam c theta ↔
      gpow h theta.1 = lam.1 * gpow (stmt.ownershipCommit * stmt.pubKey⁻¹) c ∧
      gpow h theta.2 =
        lam.2 * gpow (stmt.balanceCommit * gpow g (-stmt.balance)) c := by
  change ((schnorrMulProtocol q h).andProof (schnorrMulProtocol q h)).Accepts
    (addressTargets g stmt) lam c theta ↔ _
  rw [andProof_accepts_iff, schnorrMulProtocol_accepts_iff, schnorrMulProtocol_accepts_iff]
  simp only [addressTargets, gpow_neg hcard]

/-- Completeness of `\mathcal{P}_{address}` (`thm:user-proto`, `main.tex:455-460`). -/
theorem addressVerification_complete (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    (addressVerificationProtocol q g h).Complete (AddressRelation g h) :=
  (addressLanguageReduction g h).complete
    (andProof_complete (schnorrMulProtocol_complete hcard h)
      (schnorrMulProtocol_complete hcard h))

/-- 2-special soundness of `\mathcal{P}_{address}` (`thm:user-proto`, `main.tex:455-460`):
from two accepting conversations with common `(\lambda_1, \lambda_2)` and `c ≠ c'`,
`addressVerificationExtract` recovers `(t_i, v_i)` satisfying `l_i = y_i \cdot h^{t_i}` and
`p_i = g^{bal(y_i)} \cdot h^{v_i}`. -/
theorem addressVerification_specialSoundness [Fact q.Prime] (hcard : Fintype.card G = q)
    (g h : G) :
    (addressVerificationProtocol q g h).SpecialSoundness (AddressRelation g h)
      addressVerificationExtract := by
  have hbase := andProof_specialSoundness
    (schnorrMulProtocol_specialSoundness hcard h)
    (schnorrMulProtocol_specialSoundness hcard h)
  exact (hbase.comap (fun w _ ↦ w) (addressTargets g)).mono
    fun w stmt hw ↦ (addressRelation_iff_and_gpow g h w stmt).mpr hw

/-- Exact special honest-verifier zero knowledge of `\mathcal{P}_{address}` (`thm:user-proto`,
`main.tex:455-460`). -/
theorem addressVerification_specialHVZK (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    (addressVerificationProtocol q g h).SpecialHVZK (AddressRelation g h)
      (addressVerificationSimulate q g h) :=
  (addressLanguageReduction g h).specialHVZK
    (andProof_specialHVZK (schnorrMulProtocol_specialHVZK hcard h)
      (schnorrMulProtocol_specialHVZK hcard h))

/-- Honest-verifier zero-knowledge conversation equality for `\mathcal{P}_{address}`: with a
uniform challenge `c \xleftarrow{\$} \mathbb{Z}_q`, the honest conversation has the exact law of
the witness-free simulator `addressVerificationSimulate`. -/
theorem addressVerification_honestVerifier_conversation_eq (hcard : Fintype.card G = q)
    [NeZero q] (g h : G) {w : ZMod q × ZMod q} {stmt : AddressStatement G q}
    (hw : AddressRelation g h w stmt) :
    (addressVerificationProtocol q g h).conversation w stmt = do
      let c ← PMF.uniformOfFintype (ZMod q)
      let tz ← addressVerificationSimulate q g h stmt c
      return (tz.1, c, tz.2) :=
  (addressVerification_specialHVZK hcard g h).conversation_eq hw

/-- **Lemma 2 (`thm:user-proto`, `main.tex:455-460`)**: For public values `g, h` and
`y_i, l_i, p_i, bal(y_i)`, the Address Verification protocol `\mathcal{P}_{address}` is a
complete, 2-special-sound, special honest-verifier zero-knowledge proof of knowledge of
`(t_i, v_i) \in \mathbb{Z}_q \times \mathbb{Z}_q` satisfying `l_i = y_i \cdot h^{t_i}` and
`p_i = g^{bal(y_i)} \cdot h^{v_i}`. -/
theorem lemma_user_proto [Fact q.Prime] (hcard : Fintype.card G = q) (g h : G) :
    (addressVerificationProtocol q g h).Complete (AddressRelation g h) ∧
    (addressVerificationProtocol q g h).SpecialSoundness (AddressRelation g h)
      addressVerificationExtract ∧
    (addressVerificationProtocol q g h).SpecialHVZK (AddressRelation g h)
      (addressVerificationSimulate q g h) :=
  ⟨addressVerification_complete hcard g h,
    addressVerification_specialSoundness hcard g h,
    addressVerification_specialHVZK hcard g h⟩

/-- End-to-end Provisions completeness for `\mathcal{P}_{address}` (`main.tex:428-436`): when
`s_i = true` (`s_i = 1`), `addr = H(y_i)`, `l_i = y_i^{s_i} h^{t_i}`, and
`p_i = g^{bal(y_i) s_i} h^{v_i}`, every honest conversation passes `PayerAddressAuditAccepted`. -/
theorem addressVerification_honest_provisions_accepts [Fact q.Prime] (hcard : Fintype.card G = q)
    {Addr : Type*} {n : ℕ} (H : G → Addr) (g h : G)
    (y l p : Fin n → G) (bal t v : Fin n → ZMod q) (s : Fin n → Bool)
    (i : Fin n) (hs : s i = true)
    (hl : l i = ownershipCommitment h (y i) (s i) (t i))
    (hp : p i = balanceCommitment g h (bal i) (s i) (v i))
    {lam : G × G} {c : ZMod q} {theta : ZMod q × ZMod q}
    (hconv : (lam, c, theta) ∈
      ((addressVerificationProtocol q g h).conversation (t i, v i)
        ⟨y i, l i, p i, bal i⟩).support) :
    PayerAddressAuditAccepted q H g h y l p bal (H (y i)) i lam c theta := by
  have hrel : AddressRelation g h (t i, v i) ⟨y i, l i, p i, bal i⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hl, hs, ownershipCommitment_of_owned]
    · rw [hp, hs, balanceCommitment_of_owned hcard]
  exact ⟨rfl, (addressVerification_complete hcard g h).accepts_of_mem_support_conversation
    hrel hconv⟩

/-- Binding soundness of the balance check in `\mathcal{P}_{address}` (`main.tex:425-434`): if an
unowned key (`s_i = false`) has nonzero balance `bal ≠ 0` and a cheating prover produces two
accepting transcripts of `\mathcal{P}_{address}` with common `lam` and `c ≠ c'`, we explicitly
extract `\log_h g`. -/
theorem addressVerification_dlog_of_unowned_balance [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h y l p : G} {bal v' : ZMod q} (hbal : bal ≠ 0)
    (hp : p = balanceCommitment g h bal false v')
    {lam : G × G} {c : ZMod q} {theta : ZMod q × ZMod q}
    {c' : ZMod q} {theta' : ZMod q × ZMod q} (hc : c ≠ c')
    (hacc : (addressVerificationProtocol q g h).Accepts ⟨y, l, p, bal⟩ lam c theta)
    (hacc' : (addressVerificationProtocol q g h).Accepts ⟨y, l, p, bal⟩ lam c' theta') :
    g = gpow h ((v' - (addressVerificationExtract ⟨y, l, p, bal⟩ lam c theta c' theta').2) *
      bal⁻¹) := by
  have hw := addressVerification_specialSoundness hcard g h ⟨y, l, p, bal⟩
    lam c theta c' theta' hc hacc hacc'
  exact dlog_of_unowned_balance_opening hcard hbal hp hw.2

/-- Binding soundness of the ownership check in `\mathcal{P}_{address}` (`main.tex:425-434`): if an
unowned key (`s_i = false`) has `y = g^x` with `x ≠ 0` and a cheating prover produces two accepting
transcripts of `\mathcal{P}_{address}` with common `lam` and `c ≠ c'`, we explicitly extract
`\log_h g`. -/
theorem addressVerification_dlog_of_unowned_ownership [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h y l p : G} {x bal t' : ZMod q} (hx : x ≠ 0) (hy : y = gpow g x)
    (hl : l = ownershipCommitment h y false t')
    {lam : G × G} {c : ZMod q} {theta : ZMod q × ZMod q}
    {c' : ZMod q} {theta' : ZMod q × ZMod q} (hc : c ≠ c')
    (hacc : (addressVerificationProtocol q g h).Accepts ⟨y, l, p, bal⟩ lam c theta)
    (hacc' : (addressVerificationProtocol q g h).Accepts ⟨y, l, p, bal⟩ lam c' theta') :
    g = gpow h ((t' - (addressVerificationExtract ⟨y, l, p, bal⟩ lam c theta c' theta').1) *
      x⁻¹) := by
  have hw := addressVerification_specialSoundness hcard g h ⟨y, l, p, bal⟩
    lam c theta c' theta' hc hacc hacc'
  exact dlog_of_unowned_ownership_opening hcard hx hy hl hw.1

/-! ### Plain-Model Interactive Security -/

/-- Interactive plain-model completeness of `\mathcal{P}_{address}` with `0` error. -/
theorem addressVerification_interactive_complete (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) :
    ((addressVerificationProtocol q g h).toInteractiveReduction
      (addressVerificationCommitComp q h)).Complete World.plain
        (Function.swap (AddressRelation g h)) Accept 0 :=
  (addressVerification_complete hcard g h).toInteractiveReduction
    (commitRealizedBy_addressVerification q g h)

/-- Interactive plain-model soundness of `\mathcal{P}_{address}` against unbounded provers with
soundness error `1 / q`. -/
theorem addressVerification_interactive_sound [Fact q.Prime] (hcard : Fintype.card G = q)
    (g h : G) (langOut : Set Unit := Set.univ) :
    (addressVerificationProtocol q g h).toInteractiveVerifier.Sound World.plain
      (language (Function.swap (AddressRelation g h))) langOut (1 / (q : ℝ≥0∞)) := by
  simpa [ZMod.card] using
    (addressVerification_specialSoundness hcard g h).sound langOut

/-- Interactive plain-model perfect honest-verifier zero knowledge (`0` simulation error) of
`\mathcal{P}_{address}`. -/
theorem addressVerification_interactive_hvzk (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    ((addressVerificationProtocol q g h).toInteractiveReduction
      (addressVerificationCommitComp q h)).HVZK (Function.swap (AddressRelation g h))
        ((addressVerificationProtocol q g h).interactiveSim (addressVerificationSimComp q g h))
        0 :=
  (addressVerification_specialHVZK hcard g h).hvzk_zero
    (commitRealizedBy_addressVerification q g h)
    (fun stmt c ↦ eval_andSimComp (eval_schnorrMulSimComp q h) (eval_schnorrMulSimComp q h)
      (addressTargets g stmt) c)

/-! ### Fiat–Shamir Non-Interactive Proof of Knowledge in the Random Oracle Model -/

/-- `1 / q^2`-unpredictable commitments for `\mathcal{P}_{address}` whenever `h ≠ 1` (generator):
since `(\lambda_1, \lambda_2) = (h^{r_1}, h^{r_2})` is uniform on `G \times G`, every commitment
pair has probability `1 / q^2`. -/
theorem addressVerification_unpredictableCommitments [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h : G} (hh : h ≠ 1) :
    (addressVerificationProtocol q g h).UnpredictableCommitments
      (AddressRelation g h) (1 / ((q : ℝ≥0) ^ 2)) := by
  intro w stmt _ t
  have hmap : ((addressVerificationProtocol q g h).commit w stmt).map Prod.fst =
      (PMF.uniformOfFintype G).bind fun a ↦
        (PMF.uniformOfFintype G).map fun b ↦ (a, b) := by
    have hfst₁ := schnorrMulProtocol_commit_map_fst hcard hh w.1 (addressTargets g stmt).1
    have hfst₂ := schnorrMulProtocol_commit_map_fst hcard hh w.2 (addressTargets g stmt).2
    calc ((addressVerificationProtocol q g h).commit w stmt).map Prod.fst
        = (((schnorrMulProtocol q h).commit w.1 (addressTargets g stmt).1).map Prod.fst).bind
            fun a ↦
              (((schnorrMulProtocol q h).commit w.2 (addressTargets g stmt).2).map Prod.fst).map
                fun b ↦ (a, b) := by
          simp only [addressVerificationProtocol, SigmaProtocol.comap, SigmaProtocol.andProof,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def]
      _ = (PMF.uniformOfFintype G).bind fun a ↦
            (PMF.uniformOfFintype G).map fun b ↦ (a, b) := by
          rw [hfst₁, hfst₂]
  rw [hmap, PMF.bind_apply]
  have hsingle : ∀ a : G,
      PMF.uniformOfFintype G a * ((PMF.uniformOfFintype G).map (fun b ↦ (a, b))) t =
        if a = t.1 then (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ else 0 := by
    intro a
    rw [PMF.map_apply, PMF.uniformOfFintype_apply]
    by_cases ha : a = t.1
    · subst ha
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_eq_single t.2]
      · simp [PMF.uniformOfFintype_apply]
      · intro b hb
        have hne : t ≠ (t.1, b) := fun htb ↦ hb (congrArg Prod.snd htb).symm
        simp [hne]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
      have hzero : ∀ b : G, t ≠ (a, b) := fun b htb ↦ ha (congrArg Prod.fst htb).symm
      simp [hzero]
  simp_rw [hsingle]
  rw [tsum_ite_eq, hcard]
  have hq : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [ENNReal.coe_div (pow_ne_zero 2 hq), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_natCast,
    one_div, sq, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
      (Or.inl (ENNReal.natCast_ne_top q))]

/-- Fiat–Shamir NIZK completeness of `\mathcal{P}_{address}` in the lazy random-oracle model
(`main.tex:462-464`). -/
theorem addressVerification_fiatShamirNIZK_complete (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) {w : ZMod q × ZMod q} {stmt : AddressStatement G q}
    (hw : AddressRelation g h w stmt)
    (cache : List ((AddressStatement G q × (G × G)) × ZMod q)) :
    (do
      let coins ← (addressVerificationProtocol q g h).commit w stmt
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod q))
        (fiatShamirNIZKProve (addressVerificationProtocol q g h) w stmt coins)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod q))
        (fiatShamirNIZKVerify (addressVerificationProtocol q g h) stmt prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete (addressVerification_complete hcard g h) hw cache

/-- Fiat–Shamir NIZK adaptive zero-knowledge bound for `\mathcal{P}_{address}` in the programmable
random-oracle model (`main.tex:462-464`): any distinguisher making at most `Qp` prove queries and
`Qro` hash queries has advantage at most `Qp * (Qp + Qro) * (1 / q^2)`. -/
theorem addressVerification_fiatShamirNIZK_zk_bound [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h : G} (hh : h ≠ 1) {valid : ZMod q × ZMod q → AddressStatement G q → Bool}
    (hvalid : ∀ w stmt, valid w stmt = true → AddressRelation g h w stmt)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q × ZMod q) (AddressStatement G q)
      (G × G) (ZMod q) (ZMod q × ZMod q)) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    Game.advantage (fiatShamirNIZKRealGame (addressVerificationProtocol q g h) valid D)
      (fiatShamirNIZKSimGame (addressVerificationSimulate q g h) valid D) ≤
      Qp * (Qp + Qro) * (1 / ((q : ℝ≥0) ^ 2)) :=
  advantage_fiatShamirNIZKRealGame_simGame_le hvalid
    (addressVerification_specialHVZK hcard g h)
    (addressVerification_unpredictableCommitments hcard hh) hD

/-- Fiat–Shamir NIZK proof-of-knowledge extraction bound for `\mathcal{P}_{address}` in the random
oracle model (`main.tex:462-464`). -/
theorem addressVerification_fiatShamirNIZK_pok_bound [Fact q.Prime] (hcard : Fintype.card G = q)
    (g h : G) (A : NIZKProver (AddressStatement G q) (G × G) (ZMod q) (ZMod q × ZMod q))
    {Qro : ℕ} (stmt : AddressStatement G q) (hQro : ∀ s, IsQueryBounded (A.prove stmt s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (addressVerificationProtocol q g h) A stmt) : ℝ) ≤
      (Qro + 1) / q +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKExtractGame (AddressRelation g h)
            (fiatShamirNIZKExtract (addressVerificationProtocol q g h)
              addressVerificationExtract A Qro stmt) stmt)) := by
  simpa [ZMod.card] using
    succProbability_fiatShamirNIZKPokGame_le
      (addressVerification_specialSoundness hcard g h) A stmt hQro

/-- Fiat–Shamir NIZK soundness bound on any false statement for `\mathcal{P}_{address}`
(`main.tex:462-464`). -/
theorem addressVerification_fiatShamirNIZK_soundness_of_false [Fact q.Prime]
    (hcard : Fintype.card G = q) (g h : G) {stmt : AddressStatement G q}
    (hfalse : ∀ w, ¬ AddressRelation g h w stmt)
    (A : NIZKProver (AddressStatement G q) (G × G) (ZMod q) (ZMod q × ZMod q))
    {Qro : ℕ} (hQro : ∀ s, IsQueryBounded (A.prove stmt s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (addressVerificationProtocol q g h) A stmt) : ℝ) ≤
      (Qro + 1) / q := by
  simpa [ZMod.card] using
    succProbability_fiatShamirNIZKPokGame_le_of_false
      (addressVerification_specialSoundness hcard g h) hfalse A hQro

end AddressProtocol

section Witness

/-- Concrete non-degenerate intended-domain joint-hypothesis witness for Lemma 2
(`thm:user-proto`): in `Multiplicative (ZMod 7)` (`q = 7`) with generators `g = ofAdd 1 ≠ 1` and
`h = ofAdd 3 ≠ 1`, an owned address (`s_i = true`) with private key `x_i = 2`, balance `bal = 5`,
and blindings `(t_i, v_i) = (4, 6)` satisfies `AddressRelation`, produces two accepting
conversations at distinct challenges `1 ≠ 5`, and `addressVerificationExtract` recovers `(4, 6)`.
-/
theorem addressVerification_nonvacuity :
    Fintype.card (Multiplicative (ZMod 7)) = 7 ∧
    Fact (Nat.Prime 7) ∧
    ∃ (g h : Multiplicative (ZMod 7))
      (stmt : AddressStatement (Multiplicative (ZMod 7)) 7)
      (t_i v_i : ZMod 7),
      g ≠ 1 ∧ h ≠ 1 ∧
      t_i ≠ 0 ∧ v_i ≠ 0 ∧ stmt.balance ≠ 0 ∧
      AddressRelation g h (t_i, v_i) stmt ∧
      (addressVerificationProtocol 7 g h).Accepts stmt
        (gpow h (2 : ZMod 7), gpow h (3 : ZMod 7)) 1 (2 + 1 * t_i, 3 + 1 * v_i) ∧
      (addressVerificationProtocol 7 g h).Accepts stmt
        (gpow h (2 : ZMod 7), gpow h (3 : ZMod 7)) 5 (2 + 5 * t_i, 3 + 5 * v_i) ∧
      addressVerificationExtract stmt
        (gpow h (2 : ZMod 7), gpow h (3 : ZMod 7)) 1 (2 + 1 * t_i, 3 + 1 * v_i)
        5 (2 + 5 * t_i, 3 + 5 * v_i) = (t_i, v_i) := by
  have hgne : Multiplicative.ofAdd (1 : ZMod 7) ≠ 1 := by decide
  have hhne : Multiplicative.ofAdd (3 : ZMod 7) ≠ 1 := by decide
  have hne : (1 : ZMod 7) - 5 ≠ 0 := by decide
  have htne : (4 : ZMod 7) ≠ 0 := by decide
  have hvne : (6 : ZMod 7) ≠ 0 := by decide
  have hbne : (5 : ZMod 7) ≠ 0 := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Fintype.card (Multiplicative (ZMod 7)) = 7 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  let g : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)
  let h : Multiplicative (ZMod 7) := Multiplicative.ofAdd (3 : ZMod 7)
  let y_i : Multiplicative (ZMod 7) := gpow g (2 : ZMod 7)
  let bal_i : ZMod 7 := 5
  let t_i : ZMod 7 := 4
  let v_i : ZMod 7 := 6
  let l_i : Multiplicative (ZMod 7) := ownershipCommitment h y_i true t_i
  let p_i : Multiplicative (ZMod 7) := balanceCommitment g h bal_i true v_i
  let stmt : AddressStatement (Multiplicative (ZMod 7)) 7 := ⟨y_i, l_i, p_i, bal_i⟩
  have hrel : AddressRelation g h (t_i, v_i) stmt :=
    ⟨ownershipCommitment_of_owned h y_i t_i, balanceCommitment_of_owned hcard g h bal_i v_i⟩
  have hacc : ∀ c : ZMod 7, (addressVerificationProtocol 7 g h).Accepts stmt
      (gpow h (2 : ZMod 7), gpow h (3 : ZMod 7)) c (2 + c * t_i, 3 + c * v_i) := by
    intro c
    rw [addressVerification_accepts_iff hcard]
    have ht := (addressRelation_iff_and_gpow g h (t_i, v_i) stmt).mp hrel
    simp only [addressTargets, ← gpow_neg hcard] at ht
    exact ⟨by rw [← ht.1, gpow_add hcard, gpow_mul hcard, mul_comm c t_i],
      by rw [← ht.2, gpow_add hcard, gpow_mul hcard, mul_comm c v_i]⟩
  refine ⟨hcard, hp7, g, h, stmt, t_i, v_i, hgne, hhne, htne, hvne, hbne, hrel, hacc 1, hacc 5, ?_⟩
  unfold addressVerificationExtract
  ext <;> dsimp only
  · calc ((1 : ZMod 7) - 5)⁻¹ * ((2 + 1 * t_i) - (2 + 5 * t_i))
        = (((1 : ZMod 7) - 5)⁻¹ * ((1 : ZMod 7) - 5)) * t_i := by ring
      _ = 1 * t_i := by rw [inv_mul_cancel₀ hne]
      _ = t_i := one_mul _
  · calc ((1 : ZMod 7) - 5)⁻¹ * ((3 + 1 * v_i) - (3 + 5 * v_i))
        = (((1 : ZMod 7) - 5)⁻¹ * ((1 : ZMod 7) - 5)) * v_i := by ring
      _ = 1 * v_i := by rw [inv_mul_cancel₀ hne]
      _ = v_i := one_mul _

end Witness

end Papers.arxiv_2107_12069
