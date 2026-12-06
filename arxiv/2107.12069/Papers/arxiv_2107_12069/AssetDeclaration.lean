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
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction
public import Papers.arxiv_2107_12069.ProvisionsDefs
import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Sound
import CslibFrontier.Probability.PMF

/-!
# Asset Declaration Protocol `\mathcal{P}_{asset}` (Lemma 1)

Formalization of Figure 1 (`fig:taxation_auth_proto`), Lemma 1 (`thm:tax-auth-proto`,
`main.tex:381-415`), and the Fiat–Shamir NIZK transformation (`main.tex:462-464`) of
Dimitris Karakostas and Aggelos Kiayias, *Filling the Tax Gap via Programmable Money*
(`arXiv:2107.12069`).

Given public generators `g, h` of a prime-order group `G` of order `q`, public aggregate
commitment `Z_\Theta = \prod_{i=1}^n p_i`, and declared total assets `\Theta \in \mathbb{Z}_q`,
the protocol `\mathcal{P}_{asset}` proves knowledge of the aggregate blinding `v \in \mathbb{Z}_q`
satisfying `Z_\Theta = g^\Theta \cdot h^v`:
1. Prover samples `r \xleftarrow{\$} \mathbb{Z}_q` and sends `\lambda = h^r`.
2. Verifier replies with challenge `c \xleftarrow{\$} \mathbb{Z}_q`.
3. Prover sends `\theta = r + c \cdot v`.
4. Verifier accepts iff `h^\theta = \lambda \cdot (Z_\Theta \cdot g^{-\Theta})^c`.

The protocol is realized as a pullback (`SigmaProtocol.comap`) of `schnorrMulProtocol q h` along
`stmt ↦ stmt.aggregateCommit * (gpow g stmt.declaredAssets)⁻¹`.

## Main definitions

* `Papers.arxiv_2107_12069.AssetStatement`: public statement `(Z_\Theta, \Theta)`.
* `Papers.arxiv_2107_12069.AssetRelation`: relation `Z_\Theta = g^\Theta \cdot h^v`.
* `Papers.arxiv_2107_12069.assetDeclarationProtocol`: `\mathcal{P}_{asset}` as a
  `Cslib.Crypto.Protocols.SigmaProtocol`.
* `Papers.arxiv_2107_12069.assetDeclarationExtract`, `assetDeclarationSimulate`: explicit
  special-soundness extractor and perfect special-HVZK simulator.

## Main results

* `Papers.arxiv_2107_12069.assetDeclaration_complete`,
  `assetDeclaration_specialSoundness`, `assetDeclaration_specialHVZK`,
  `lemma_tax_auth_proto`: Lemma 1 (`thm:tax-auth-proto`), completeness, 2-special soundness, and
  exact special HVZK for `\mathcal{P}_{asset}` (and `lemma_tax_auth_proto_provisions` for
  `Z_\Theta = \prod_{i=1}^n p_i`).
* `Papers.arxiv_2107_12069.assetDeclaration_interactive_complete`,
  `assetDeclaration_interactive_sound`, `assetDeclaration_interactive_hvzk`: plain-model
  interactive completeness, soundness error `1 / q`, and `0`-error HVZK.
* `Papers.arxiv_2107_12069.assetDeclaration_fiatShamirNIZK_complete`,
  `assetDeclaration_fiatShamirNIZK_zk_bound`, `assetDeclaration_fiatShamirNIZK_pok_bound`,
  `assetDeclaration_fiatShamirNIZK_soundness_of_false`: random-oracle Fiat–Shamir NIZK
  completeness, adaptive zero-knowledge bound, and proof-of-knowledge / soundness bounds.
* `Papers.arxiv_2107_12069.assetDeclaration_dlog_of_false_declaration`: equivocating to a false
  asset total `\Theta' \neq \Theta` extracts `\log_h g`.
* `Papers.arxiv_2107_12069.assetDeclaration_nonvacuity`: concrete prime-order group witness
  (`q = 7`, `n = 3` accounts).
-/

public section

namespace Papers.arxiv_2107_12069

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Interactive Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

/-- Public statement `(Z_\Theta, \Theta)` for the Asset Declaration protocol `\mathcal{P}_{asset}`
(`fig:taxation_auth_proto`, `main.tex:395-397`). -/
@[ext]
structure AssetStatement (G : Type) (q : ℕ) where
  /-- Public aggregate balance commitment `Z_\Theta = \prod_{i=1}^n p_i`. -/
  aggregateCommit : G
  /-- Declared total assets `\Theta \in \mathbb{Z}_q`. -/
  declaredAssets : ZMod q

instance instDecidableEqAssetStatement {G : Type} {q : ℕ} [DecidableEq G] :
    DecidableEq (AssetStatement G q) := fun a b ↦
  decidable_of_iff (a.aggregateCommit = b.aggregateCommit ∧ a.declaredAssets = b.declaredAssets)
    (by rw [AssetStatement.ext_iff])

section AssetDefs

variable {G : Type} [CommGroup G] {q : ℕ}

/-- Target group element `Z_\Theta \cdot g^{-\Theta}` reduced to base-`h` discrete logarithm
(`main.tex:405`). -/
def assetTarget (g : G) (stmt : AssetStatement G q) : G :=
  stmt.aggregateCommit * (gpow g stmt.declaredAssets)⁻¹

/-- Witness relation for Lemma 1 (`thm:tax-auth-proto`, `main.tex:414`):
`Z_\Theta = g^\Theta \cdot h^v`. -/
def AssetRelation (g h : G) (v : ZMod q) (stmt : AssetStatement G q) : Prop :=
  stmt.aggregateCommit = gpow g stmt.declaredAssets * gpow h v

instance instDecidableAssetRelation [DecidableEq G] (g h : G) (v : ZMod q)
    (stmt : AssetStatement G q) : Decidable (AssetRelation g h v stmt) :=
  inferInstanceAs (Decidable (stmt.aggregateCommit = gpow g stmt.declaredAssets * gpow h v))

/-- Equivalence between `AssetRelation` and the reduced base-`h` discrete-log relation
`h^v = Z_\Theta \cdot g^{-\Theta}`. -/
theorem assetRelation_iff_gpow_eq (g h : G) (v : ZMod q) (stmt : AssetStatement G q) :
    AssetRelation g h v stmt ↔ gpow h v = assetTarget g stmt := by
  unfold AssetRelation assetTarget
  constructor
  · intro hv
    rw [hv, mul_comm (gpow g stmt.declaredAssets), mul_inv_cancel_right]
  · intro hv
    rw [hv, mul_comm (gpow g stmt.declaredAssets), inv_mul_cancel_right]

/-- Language reduction from `AssetRelation` to base-`h` discrete log. -/
theorem assetLanguageReduction (g h : G) :
    LanguageReduction (AssetRelation (q := q) g h) (fun v u ↦ gpow h v = u)
      (fun v _ ↦ v) (assetTarget g) :=
  LanguageReduction.of_witnessMap
    (fun v stmt hv ↦ (assetRelation_iff_gpow_eq g h v stmt).mp hv)
    (fun v _ ↦ v)
    (fun v stmt hv ↦ (assetRelation_iff_gpow_eq g h v stmt).mpr hv)

/-- The Asset Declaration Sigma protocol `\mathcal{P}_{asset}` (`fig:taxation_auth_proto`,
`main.tex:394-407`), constructed via `SigmaProtocol.comap` from `schnorrMulProtocol q h`. -/
@[expose] noncomputable def assetDeclarationProtocol [DecidableEq G] (q : ℕ) [NeZero q] (g h : G) :
    SigmaProtocol (ZMod q) (AssetStatement G q) G (ZMod q) (ZMod q) :=
  (schnorrMulProtocol q h).comap (fun v _ ↦ v) (assetTarget g)

/-- Deterministic special-soundness witness extractor for `\mathcal{P}_{asset}`. -/
@[expose] def assetDeclarationExtract (_ : AssetStatement G q) (_ : G)
    (c theta c' theta' : ZMod q) : ZMod q :=
  (c - c')⁻¹ * (theta - theta')

/-- Exact special-HVZK simulator for `\mathcal{P}_{asset}`: sample uniform `\theta \in \mathbb{Z}_q`
and compute `\lambda = h^\theta \cdot (Z_\Theta \cdot g^{-\Theta})^{-c}`. -/
noncomputable def assetDeclarationSimulate (q : ℕ) [NeZero q] (g h : G)
    (stmt : AssetStatement G q) (c : ZMod q) : PMF (G × ZMod q) :=
  schnorrMulSimulate q h (assetTarget g stmt) c

/-- `ProbComp` commitment sampler realizing `(assetDeclarationProtocol q g h).commit`. -/
noncomputable def assetDeclarationCommitComp (q : ℕ) [NeZero q] (h : G) :
    ZMod q → AssetStatement G q → ProbComp (G × ZMod q) :=
  fun _ _ ↦ (fun r ↦ (gpow h r, r)) <$> ProbComp.uniform (ZMod q)

/-- `ProbComp` simulator realizing `assetDeclarationSimulate`. -/
noncomputable def assetDeclarationSimComp (q : ℕ) [NeZero q] (g h : G)
    (stmt : AssetStatement G q) (c : ZMod q) : ProbComp (G × ZMod q) :=
  schnorrMulSimComp q h (assetTarget g stmt) c

/-- `assetDeclarationCommitComp` realizes `(assetDeclarationProtocol q g h).commit`. -/
theorem commitRealizedBy_assetDeclaration [DecidableEq G] (q : ℕ) [NeZero q] (g h : G) :
    (assetDeclarationProtocol q g h).CommitRealizedBy (assetDeclarationCommitComp q h) := by
  intro v stmt
  change ProbComp.eval (assetDeclarationCommitComp q h v stmt) =
    (schnorrMulProtocol q h).commit v (assetTarget g stmt)
  rw [schnorrMulProtocol_commit]
  simp [assetDeclarationCommitComp]

end AssetDefs

section AssetProtocol

variable {G : Type} [CommGroup G] [Fintype G] {q : ℕ}

/-- `assetTarget g stmt = Z_\Theta \cdot g^{-\Theta}` written with negated exponent. -/
theorem assetTarget_eq_gpow_neg (hcard : Fintype.card G = q) [NeZero q]
    (g : G) (stmt : AssetStatement G q) :
    assetTarget g stmt = stmt.aggregateCommit * gpow g (-stmt.declaredAssets) := by
  rw [assetTarget, gpow_neg hcard]

variable [DecidableEq G]

/-- Step 4 verification equation of `\mathcal{P}_{asset}` (`fig:taxation_auth_proto`,
`main.tex:405`): `h^\theta = \lambda \cdot (Z_\Theta \cdot g^{-\Theta})^c`. -/
theorem assetDeclaration_accepts_iff (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) (stmt : AssetStatement G q) (lam : G) (c theta : ZMod q) :
    (assetDeclarationProtocol q g h).Accepts stmt lam c theta ↔
      gpow h theta =
        lam * gpow (stmt.aggregateCommit * gpow g (-stmt.declaredAssets)) c := by
  change (schnorrMulProtocol q h).Accepts (assetTarget g stmt) lam c theta ↔ _
  rw [schnorrMulProtocol_accepts_iff, assetTarget_eq_gpow_neg hcard]

/-- Completeness of `\mathcal{P}_{asset}` (`thm:tax-auth-proto`, `main.tex:410-415`). -/
theorem assetDeclaration_complete (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    (assetDeclarationProtocol q g h).Complete (AssetRelation g h) :=
  (assetLanguageReduction g h).complete (schnorrMulProtocol_complete hcard h)

/-- 2-special soundness of `\mathcal{P}_{asset}` (`thm:tax-auth-proto`, `main.tex:410-415`):
from two accepting conversations with common `\lambda` and distinct challenges `c ≠ c'`,
`assetDeclarationExtract` recovers `v \in \mathbb{Z}_q` with `Z_\Theta = g^\Theta \cdot h^v`. -/
theorem assetDeclaration_specialSoundness [Fact q.Prime] (hcard : Fintype.card G = q) (g h : G) :
    (assetDeclarationProtocol q g h).SpecialSoundness (AssetRelation g h)
      assetDeclarationExtract := by
  exact ((schnorrMulProtocol_specialSoundness hcard h).comap (fun v _ ↦ v) (assetTarget g)).mono
    fun v stmt hv ↦ (assetRelation_iff_gpow_eq g h v stmt).mpr hv

/-- Exact special honest-verifier zero knowledge of `\mathcal{P}_{asset}` (`thm:tax-auth-proto`,
`main.tex:410-415`). -/
theorem assetDeclaration_specialHVZK (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    (assetDeclarationProtocol q g h).SpecialHVZK (AssetRelation g h)
      (assetDeclarationSimulate q g h) :=
  (assetLanguageReduction g h).specialHVZK (schnorrMulProtocol_specialHVZK hcard h)

/-- Honest-verifier zero-knowledge conversation equality for `\mathcal{P}_{asset}`: with a uniform
verifier challenge `c \xleftarrow{\$} \mathbb{Z}_q`, the honest conversation has the exact law of
the witness-free simulator `assetDeclarationSimulate`. -/
theorem assetDeclaration_honestVerifier_conversation_eq (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) {v : ZMod q} {stmt : AssetStatement G q} (hv : AssetRelation g h v stmt) :
    (assetDeclarationProtocol q g h).conversation v stmt = do
      let c ← PMF.uniformOfFintype (ZMod q)
      let tz ← assetDeclarationSimulate q g h stmt c
      return (tz.1, c, tz.2) :=
  (assetDeclaration_specialHVZK hcard g h).conversation_eq hv

/-- **Lemma 1 (`thm:tax-auth-proto`, `main.tex:410-415`)**: For public values `g, h` and
`Z_\Theta`, the Asset Declaration protocol `\mathcal{P}_{asset}` is a complete, 2-special-sound,
special honest-verifier zero-knowledge proof of knowledge of `v \in \mathbb{Z}_q` satisfying
`Z_\Theta = g^\Theta \cdot h^v`. -/
theorem lemma_tax_auth_proto [Fact q.Prime] (hcard : Fintype.card G = q) (g h : G) :
    (assetDeclarationProtocol q g h).Complete (AssetRelation g h) ∧
    (assetDeclarationProtocol q g h).SpecialSoundness (AssetRelation g h)
      assetDeclarationExtract ∧
    (assetDeclarationProtocol q g h).SpecialHVZK (AssetRelation g h)
      (assetDeclarationSimulate q g h) :=
  ⟨assetDeclaration_complete hcard g h,
    assetDeclaration_specialSoundness hcard g h,
    assetDeclaration_specialHVZK hcard g h⟩

/-- Provisions instantiation of Lemma 1 (`thm:tax-auth-proto`, `main.tex:410-415`) for an explicit
public commitment vector `p : Fin n → G` with `Z_\Theta = \prod_{i=1}^n p_i`: completeness,
2-special soundness, and exact special HVZK for `v` satisfying
`\prod_{i=1}^n p_i = g^\Theta \cdot h^v`. -/
theorem lemma_tax_auth_proto_provisions [Fact q.Prime] (hcard : Fintype.card G = q)
    {n : ℕ} (g h : G) (p : Fin n → G) (declared : ZMod q) :
    (∀ v, aggregateCommitment p = gpow g declared * gpow h v →
      ∀ c, ∀ tz ∈ ((assetDeclarationProtocol q g h).transcript v
        ⟨aggregateCommitment p, declared⟩ c).support,
        (assetDeclarationProtocol q g h).Accepts ⟨aggregateCommitment p, declared⟩ tz.1 c tz.2) ∧
    (∀ lam c theta c' theta', c ≠ c' →
      (assetDeclarationProtocol q g h).Accepts ⟨aggregateCommitment p, declared⟩ lam c theta →
      (assetDeclarationProtocol q g h).Accepts ⟨aggregateCommitment p, declared⟩ lam c' theta' →
      aggregateCommitment p = gpow g declared *
        gpow h (assetDeclarationExtract ⟨aggregateCommitment p, declared⟩ lam c theta c' theta')) ∧
    (∀ v, aggregateCommitment p = gpow g declared * gpow h v →
      (assetDeclarationProtocol q g h).conversation v ⟨aggregateCommitment p, declared⟩ = do
        let c ← PMF.uniformOfFintype (ZMod q)
        let tz ← assetDeclarationSimulate q g h ⟨aggregateCommitment p, declared⟩ c
        return (tz.1, c, tz.2)) :=
  ⟨fun v hv ↦ assetDeclaration_complete hcard g h v ⟨aggregateCommitment p, declared⟩ hv,
    fun lam c theta c' theta' hc h1 h2 ↦
      assetDeclaration_specialSoundness hcard g h ⟨aggregateCommitment p, declared⟩
        lam c theta c' theta' hc h1 h2,
    fun _ hv ↦ assetDeclaration_honestVerifier_conversation_eq hcard g h hv⟩

/-- End-to-end Provisions completeness for `\mathcal{P}_{asset}` (`main.tex:386-407`): when
`p_i = g^{bal(y_i)·s_i} · h^{v_i}`, declaring `\Theta = \sum s_i bal(y_i)` with witness
`v = \sum v_i` makes every honest conversation accepted by the taxation authority. -/
theorem assetDeclaration_honest_provisions_accepts (hcard : Fintype.card G = q) [NeZero q]
    {n : ℕ} (g h : G) (bal : Fin n → ZMod q) (s : Fin n → Bool) (v : Fin n → ZMod q)
    (p : Fin n → G) (hp : ∀ i, p i = balanceCommitment g h (bal i) (s i) (v i))
    {lam : G} {c theta : ZMod q}
    (hconv : (lam, c, theta) ∈
      ((assetDeclarationProtocol q g h).conversation (aggregateBlinding v)
        ⟨aggregateCommitment p, totalAssets s bal⟩).support) :
    (assetDeclarationProtocol q g h).Accepts ⟨aggregateCommitment p, totalAssets s bal⟩
      lam c theta :=
  (assetDeclaration_complete hcard g h).accepts_of_mem_support_conversation
    (show AssetRelation g h (aggregateBlinding v) ⟨aggregateCommitment p, totalAssets s bal⟩ from
      aggregateCommitment_eq hcard g h bal s v p hp)
    hconv

/-- Tax-evasion binding soundness: if `Z_\Theta` was committed with true total `\Theta_{true}` and
blinding `v_{true}`, then any cheating prover producing two accepting transcripts of
`\mathcal{P}_{asset}` for a false declared total `\Theta_{false} ≠ \Theta_{true}` (with common
`\lambda` and `c ≠ c'`) yields an explicit discrete logarithm of `g` in base `h`. -/
theorem assetDeclaration_dlog_of_false_declaration [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h Z : G} {θTrue θFalse vTrue : ZMod q}
    (hZ : Z = gpow g θTrue * gpow h vTrue) (hne : θTrue ≠ θFalse)
    {lam : G} {c theta c' theta' : ZMod q} (hc : c ≠ c')
    (hacc : (assetDeclarationProtocol q g h).Accepts ⟨Z, θFalse⟩ lam c theta)
    (hacc' : (assetDeclarationProtocol q g h).Accepts ⟨Z, θFalse⟩ lam c' theta') :
    g = gpow h ((assetDeclarationExtract ⟨Z, θFalse⟩ lam c theta c' theta' - vTrue) *
      (θTrue - θFalse)⁻¹) := by
  have hfalse : Z = gpow g θFalse *
      gpow h (assetDeclarationExtract ⟨Z, θFalse⟩ lam c theta c' theta') :=
    assetDeclaration_specialSoundness hcard g h ⟨Z, θFalse⟩ lam c theta c' theta' hc hacc hacc'
  exact dlog_of_double_asset_opening hcard hne hZ hfalse

/-! ### Plain-Model Interactive Security -/

/-- Interactive plain-model completeness of `\mathcal{P}_{asset}` with `0` error. -/
theorem assetDeclaration_interactive_complete (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    ((assetDeclarationProtocol q g h).toInteractiveReduction
      (assetDeclarationCommitComp q h)).Complete World.plain
        (Function.swap (AssetRelation g h)) Accept 0 :=
  (assetDeclaration_complete hcard g h).toInteractiveReduction
    (commitRealizedBy_assetDeclaration q g h)

/-- Interactive plain-model soundness of `\mathcal{P}_{asset}` against unbounded provers with
soundness error `1 / q`. -/
theorem assetDeclaration_interactive_sound [Fact q.Prime] (hcard : Fintype.card G = q)
    (g h : G) (langOut : Set Unit := Set.univ) :
    (assetDeclarationProtocol q g h).toInteractiveVerifier.Sound World.plain
      (language (Function.swap (AssetRelation g h))) langOut (1 / (q : ℝ≥0∞)) := by
  simpa [ZMod.card] using
    (assetDeclaration_specialSoundness hcard g h).sound langOut

/-- Interactive plain-model perfect honest-verifier zero knowledge (`0` simulation error) of
`\mathcal{P}_{asset}`. -/
theorem assetDeclaration_interactive_hvzk (hcard : Fintype.card G = q) [NeZero q] (g h : G) :
    ((assetDeclarationProtocol q g h).toInteractiveReduction
      (assetDeclarationCommitComp q h)).HVZK (Function.swap (AssetRelation g h))
        ((assetDeclarationProtocol q g h).interactiveSim (assetDeclarationSimComp q g h)) 0 :=
  (assetDeclaration_specialHVZK hcard g h).hvzk_zero
    (commitRealizedBy_assetDeclaration q g h)
    (fun stmt c ↦ eval_schnorrMulSimComp q h (assetTarget g stmt) c)

/-! ### Fiat–Shamir Non-Interactive Proof of Knowledge in the Random Oracle Model -/

/-- `1 / q`-unpredictable commitments for `\mathcal{P}_{asset}` whenever `h ≠ 1` (generator). -/
theorem assetDeclaration_unpredictableCommitments [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h : G} (hh : h ≠ 1) :
    (assetDeclarationProtocol q g h).UnpredictableCommitments
      (AssetRelation g h) (1 / (q : ℝ≥0)) :=
  fun v stmt hv t ↦ schnorrMulProtocol_unpredictableCommitments hcard hh v (assetTarget g stmt)
    ((assetRelation_iff_gpow_eq g h v stmt).mp hv) t

/-- Fiat–Shamir NIZK completeness of `\mathcal{P}_{asset}` in the lazy random-oracle model
(`main.tex:462-464`). -/
theorem assetDeclaration_fiatShamirNIZK_complete (hcard : Fintype.card G = q) [NeZero q]
    (g h : G) {v : ZMod q} {stmt : AssetStatement G q} (hv : AssetRelation g h v stmt)
    (cache : List ((AssetStatement G q × G) × ZMod q)) :
    (do
      let coins ← (assetDeclarationProtocol q g h).commit v stmt
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod q))
        (fiatShamirNIZKProve (assetDeclarationProtocol q g h) v stmt coins)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod q))
        (fiatShamirNIZKVerify (assetDeclarationProtocol q g h) stmt prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete (assetDeclaration_complete hcard g h) hv cache

/-- Fiat–Shamir NIZK adaptive zero-knowledge bound for `\mathcal{P}_{asset}` in the programmable
random-oracle model (`main.tex:462-464`): any distinguisher making at most `Qp` prove queries and
`Qro` hash queries has advantage at most `Qp * (Qp + Qro) * (1 / q)`. -/
theorem assetDeclaration_fiatShamirNIZK_zk_bound [Fact q.Prime] (hcard : Fintype.card G = q)
    {g h : G} (hh : h ≠ 1) {valid : ZMod q → AssetStatement G q → Bool}
    (hvalid : ∀ v stmt, valid v stmt = true → AssetRelation g h v stmt)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q) (AssetStatement G q) G (ZMod q) (ZMod q)) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    Game.advantage (fiatShamirNIZKRealGame (assetDeclarationProtocol q g h) valid D)
      (fiatShamirNIZKSimGame (assetDeclarationSimulate q g h) valid D) ≤
      Qp * (Qp + Qro) * (1 / (q : ℝ≥0)) :=
  advantage_fiatShamirNIZKRealGame_simGame_le hvalid
    (assetDeclaration_specialHVZK hcard g h)
    (assetDeclaration_unpredictableCommitments hcard hh) hD

/-- Fiat–Shamir NIZK proof-of-knowledge extraction bound for `\mathcal{P}_{asset}` in the random
oracle model (`main.tex:462-464`): any cheating prover making at most `Qro` hash queries satisfies
`\varepsilon \le (Qro + 1) / q + \sqrt{(Qro + 1) \cdot \varepsilon'}`. -/
theorem assetDeclaration_fiatShamirNIZK_pok_bound [Fact q.Prime] (hcard : Fintype.card G = q)
    (g h : G) (A : NIZKProver (AssetStatement G q) G (ZMod q) (ZMod q))
    {Qro : ℕ} (stmt : AssetStatement G q) (hQro : ∀ s, IsQueryBounded (A.prove stmt s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (assetDeclarationProtocol q g h) A stmt) : ℝ) ≤
      (Qro + 1) / q +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKExtractGame (AssetRelation g h)
            (fiatShamirNIZKExtract (assetDeclarationProtocol q g h)
              assetDeclarationExtract A Qro stmt) stmt)) := by
  simpa [ZMod.card] using
    succProbability_fiatShamirNIZKPokGame_le
      (assetDeclaration_specialSoundness hcard g h) A stmt hQro

/-- Fiat–Shamir NIZK soundness bound on any false statement (`main.tex:462-464`): if `stmt` has
no witness `v`, any prover making at most `Qro` hash queries succeeds with probability at most
`(Qro + 1) / q`. -/
theorem assetDeclaration_fiatShamirNIZK_soundness_of_false [Fact q.Prime]
    (hcard : Fintype.card G = q) (g h : G) {stmt : AssetStatement G q}
    (hfalse : ∀ v, ¬ AssetRelation g h v stmt)
    (A : NIZKProver (AssetStatement G q) G (ZMod q) (ZMod q))
    {Qro : ℕ} (hQro : ∀ s, IsQueryBounded (A.prove stmt s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (assetDeclarationProtocol q g h) A stmt) : ℝ) ≤
      (Qro + 1) / q := by
  simpa [ZMod.card] using
    succProbability_fiatShamirNIZKPokGame_le_of_false
      (assetDeclaration_specialSoundness hcard g h) hfalse A hQro

end AssetProtocol

section Witness

/-- Concrete non-degenerate intended-domain joint-hypothesis witness for Lemma 1
(`thm:tax-auth-proto`): in the prime-order group `Multiplicative (ZMod 7)` (`q = 7`) with
generators `g = ofAdd 1 ≠ 1` and `h = ofAdd 3 ≠ 1`, over `n = 3` Provisions accounts with mixed
ownership `s = ![true, false, true]`, balances `![2, 5, 3]`, and blindings `![1, 4, 3]`, the
aggregate commitment satisfies `Z_\Theta = g^5 · h^1` (`totalAssets ≠ 0`, `aggregateBlinding ≠ 0`),
two distinct accepting transcripts recover the exact blinding `v = 1`, and all Lemma 1
Sigma-protocol properties hold. -/
theorem assetDeclaration_nonvacuity :
    Fintype.card (Multiplicative (ZMod 7)) = 7 ∧
    Fact (Nat.Prime 7) ∧
    ∃ (g h : Multiplicative (ZMod 7))
      (bal v : Fin 3 → ZMod 7) (s : Fin 3 → Bool)
      (p : Fin 3 → Multiplicative (ZMod 7)),
      g ≠ 1 ∧ h ≠ 1 ∧
      totalAssets s bal ≠ 0 ∧ aggregateBlinding v ≠ 0 ∧
      (∀ i, p i = balanceCommitment g h (bal i) (s i) (v i)) ∧
      AssetRelation g h (aggregateBlinding v) ⟨aggregateCommitment p, totalAssets s bal⟩ ∧
      (assetDeclarationProtocol 7 g h).Accepts
        ⟨aggregateCommitment p, totalAssets s bal⟩ (gpow h (2 : ZMod 7)) 1
        (2 + 1 * aggregateBlinding v) ∧
      (assetDeclarationProtocol 7 g h).Accepts
        ⟨aggregateCommitment p, totalAssets s bal⟩ (gpow h (2 : ZMod 7)) 4
        (2 + 4 * aggregateBlinding v) ∧
      assetDeclarationExtract ⟨aggregateCommitment p, totalAssets s bal⟩
        (gpow h (2 : ZMod 7)) 1 (2 + 1 * aggregateBlinding v) 4
        (2 + 4 * aggregateBlinding v) = aggregateBlinding v := by
  have hgne : Multiplicative.ofAdd (1 : ZMod 7) ≠ 1 := by decide
  have hhne : Multiplicative.ofAdd (3 : ZMod 7) ≠ 1 := by decide
  have hne : (1 : ZMod 7) - 4 ≠ 0 := by decide
  have htot : totalAssets ![true, false, true] (![2, 5, 3] : Fin 3 → ZMod 7) ≠ 0 := by decide
  have hagg : aggregateBlinding (![1, 4, 3] : Fin 3 → ZMod 7) ≠ 0 := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Fintype.card (Multiplicative (ZMod 7)) = 7 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  let g : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)
  let h : Multiplicative (ZMod 7) := Multiplicative.ofAdd (3 : ZMod 7)
  let bal : Fin 3 → ZMod 7 := ![2, 5, 3]
  let s : Fin 3 → Bool := ![true, false, true]
  let v : Fin 3 → ZMod 7 := ![1, 4, 3]
  let p : Fin 3 → Multiplicative (ZMod 7) := fun i ↦ balanceCommitment g h (bal i) (s i) (v i)
  have hrel : AssetRelation g h (aggregateBlinding v)
      ⟨aggregateCommitment p, totalAssets s bal⟩ :=
    aggregateCommitment_eq hcard g h bal s v p (fun _ ↦ rfl)
  have hacc1 : (assetDeclarationProtocol 7 g h).Accepts
      ⟨aggregateCommitment p, totalAssets s bal⟩ (gpow h (2 : ZMod 7)) 1
      (2 + 1 * aggregateBlinding v) := by
    rw [assetDeclaration_accepts_iff hcard, ← assetTarget_eq_gpow_neg hcard]
    have ht : gpow h (aggregateBlinding v) =
        assetTarget g ⟨aggregateCommitment p, totalAssets s bal⟩ :=
      (assetRelation_iff_gpow_eq g h _ _).mp hrel
    rw [← ht, gpow_add hcard, gpow_mul hcard, mul_comm (1 : ZMod 7)]
  have hacc2 : (assetDeclarationProtocol 7 g h).Accepts
      ⟨aggregateCommitment p, totalAssets s bal⟩ (gpow h (2 : ZMod 7)) 4
      (2 + 4 * aggregateBlinding v) := by
    rw [assetDeclaration_accepts_iff hcard, ← assetTarget_eq_gpow_neg hcard]
    have ht : gpow h (aggregateBlinding v) =
        assetTarget g ⟨aggregateCommitment p, totalAssets s bal⟩ :=
      (assetRelation_iff_gpow_eq g h _ _).mp hrel
    rw [← ht, gpow_add hcard, gpow_mul hcard, mul_comm (4 : ZMod 7)]
  refine ⟨hcard, hp7, g, h, bal, v, s, p, hgne, hhne, htot, hagg, fun _ ↦ rfl,
    hrel, hacc1, hacc2, ?_⟩
  unfold assetDeclarationExtract
  calc ((1 : ZMod 7) - 4)⁻¹ * ((2 + 1 * aggregateBlinding v) - (2 + 4 * aggregateBlinding v))
      = ((1 : ZMod 7) - 4)⁻¹ * (((1 : ZMod 7) - 4) * aggregateBlinding v) := by ring
    _ = (((1 : ZMod 7) - 4)⁻¹ * ((1 : ZMod 7) - 4)) * aggregateBlinding v := by ring
    _ = 1 * aggregateBlinding v := by rw [inv_mul_cancel₀ hne]
    _ = aggregateBlinding v := one_mul _

end Witness

end Papers.arxiv_2107_12069
