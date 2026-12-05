module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Hybrid
public import Papers.arxiv_2110_09733.SimpleFQM
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Construction of Franchised Quantum Money & Correctness (Section 5)

This module formalizes the cryptographic primitives, the Full FQM construction, and Theorem
`thm:correctness` (`main.tex:506-625`):

* `SignatureSchemeFQM` (`KL14`, Def. 12.1, `main.tex:510-520`) and `EUFCMAForger` / `eufCmaGame`.
* `SymEncSchemeFQM` (`KL14`, Def. 3.7, `main.tex:523-533`), `CPAAdversary` / `cpaGame` /
  `cpaAdvantage`, and unconditional ciphertext-collision reduction
  `cpa_ciphertext_collision_le_adv`.
* `FullMSK`, `FullSVK`, `FullNoteBasis`, `fullNoteState`, `fullVerOp`, and
  `@[expose] fullFQM (P : SimpleParams) (Sig) (Enc) : FQMScheme` (`main.tex:552-615`).
* **Theorem `thm:correctness`** (`fullFQM_correct`, `main.tex:617-624`):
  `(fullFQM P Sig Enc).IsCorrect`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Cryptographic primitives (`KL14`, Definitions 12.1 and 3.7) -/

/-- Digital signature scheme (`KL14`, Definition 12.1; `main.tex:510-520`) with deterministic
verification and perfect correctness on key/signature supports. -/
structure SignatureSchemeFQM (Msg : ℕ → Type) where
  /-- Public verification key space. -/
  PK : ℕ → Type
  /-- Secret signing key space. -/
  SK : ℕ → Type
  /-- Signature space. -/
  Sig : ℕ → Type
  /-- Finiteness of the public key space. -/
  [instFintypePK : ∀ lam, Fintype (PK lam)]
  /-- Decidable equality on the public key space. -/
  [instDecEqPK : ∀ lam, DecidableEq (PK lam)]
  /-- Nonemptiness of the public key space. -/
  [instNonemptyPK : ∀ lam, Nonempty (PK lam)]
  /-- Finiteness of the secret key space. -/
  [instFintypeSK : ∀ lam, Fintype (SK lam)]
  /-- Decidable equality on the secret key space. -/
  [instDecEqSK : ∀ lam, DecidableEq (SK lam)]
  /-- Nonemptiness of the secret key space. -/
  [instNonemptySK : ∀ lam, Nonempty (SK lam)]
  /-- Finiteness of the signature space. -/
  [instFintypeSig : ∀ lam, Fintype (Sig lam)]
  /-- Decidable equality on the signature space. -/
  [instDecEqSig : ∀ lam, DecidableEq (Sig lam)]
  /-- Nonemptiness of the signature space. -/
  [instNonemptySig : ∀ lam, Nonempty (Sig lam)]
  /-- `SigKeyGen(1^λ)` sampling `(sig_pk, sig_sk)`. -/
  keygen : ∀ lam, PMF (PK lam × SK lam)
  /-- `Sign(sig_sk, msg)` sampling a signature `σ`. -/
  sign : ∀ lam, SK lam → Msg lam → PMF (Sig lam)
  /-- Deterministic `SigVer(sig_pk, msg, σ) → Bool`. -/
  verify : ∀ lam, PK lam → Msg lam → Sig lam → Bool
  /-- Perfect correctness: valid signatures always verify (`main.tex:621`). -/
  correct : ∀ lam pk sk msg sig,
    (pk, sk) ∈ (keygen lam).support → sig ∈ (sign lam sk msg).support →
    verify lam pk msg sig = true

instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Fintype (S.PK lam) :=
  S.instFintypePK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : DecidableEq (S.PK lam) :=
  S.instDecEqPK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Nonempty (S.PK lam) :=
  S.instNonemptyPK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Fintype (S.SK lam) :=
  S.instFintypeSK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : DecidableEq (S.SK lam) :=
  S.instDecEqSK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Nonempty (S.SK lam) :=
  S.instNonemptySK lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Fintype (S.Sig lam) :=
  S.instFintypeSig lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : DecidableEq (S.Sig lam) :=
  S.instDecEqSig lam
instance {Msg : ℕ → Type} (S : SignatureSchemeFQM Msg) (lam : ℕ) : Nonempty (S.Sig lam) :=
  S.instNonemptySig lam

/-- Secret-key encryption scheme (`KL14`, Definition 3.7; `main.tex:523-533`) with deterministic
decryption and perfect correctness on key/ciphertext supports. -/
structure SymEncSchemeFQM (Msg : ℕ → Type) where
  /-- Secret encryption key space. -/
  Key : ℕ → Type
  /-- Ciphertext space. -/
  CT : ℕ → Type
  /-- Finiteness of the encryption key space. -/
  [instFintypeKey : ∀ lam, Fintype (Key lam)]
  /-- Decidable equality on the encryption key space. -/
  [instDecEqKey : ∀ lam, DecidableEq (Key lam)]
  /-- Nonemptiness of the encryption key space. -/
  [instNonemptyKey : ∀ lam, Nonempty (Key lam)]
  /-- Finiteness of the ciphertext space. -/
  [instFintypeCT : ∀ lam, Fintype (CT lam)]
  /-- Decidable equality on the ciphertext space. -/
  [instDecEqCT : ∀ lam, DecidableEq (CT lam)]
  /-- Nonemptiness of the ciphertext space. -/
  [instNonemptyCT : ∀ lam, Nonempty (CT lam)]
  /-- `EncKeyGen(1^λ)` sampling a secret key `enc_k`. -/
  keygen : ∀ lam, PMF (Key lam)
  /-- `Enc(enc_k, msg)` sampling a ciphertext `c`. -/
  enc : ∀ lam, Key lam → Msg lam → PMF (CT lam)
  /-- Deterministic `Dec(enc_k, c) → msg`. -/
  dec : ∀ lam, Key lam → CT lam → Msg lam
  /-- Perfect correctness: `Dec(enc_k, Enc(enc_k, msg)) = msg` (`main.tex:530`). -/
  correct : ∀ lam k msg ct,
    k ∈ (keygen lam).support → ct ∈ (enc lam k msg).support →
    dec lam k ct = msg

instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : Fintype (E.Key lam) :=
  E.instFintypeKey lam
instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : DecidableEq (E.Key lam) :=
  E.instDecEqKey lam
instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : Nonempty (E.Key lam) :=
  E.instNonemptyKey lam
instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : Fintype (E.CT lam) :=
  E.instFintypeCT lam
instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : DecidableEq (E.CT lam) :=
  E.instDecEqCT lam
instance {Msg : ℕ → Type} (E : SymEncSchemeFQM Msg) (lam : ℕ) : Nonempty (E.CT lam) :=
  E.instNonemptyCT lam

/-! ### EUF-CMA and CPA security games (`KL14`) -/

/-- Chosen-message forger against `SignatureSchemeFQM`: given `pk`, chooses `q(λ)` messages
(with auxiliary state), receives their signatures, and outputs a candidate forgery `(msg*, σ*)`. -/
structure EUFCMAForger {Msg : ℕ → Type} (Sig : SignatureSchemeFQM Msg) where
  /-- Number of signing queries `q(λ) = poly(λ)`. -/
  q : ℕ → ℕ
  /-- Polynomial bound on `q`. -/
  q_poly : Cslib.PolynomiallyBounded q
  /-- Internal state passed from message-selection to forgery stage. -/
  State : ℕ → Type
  /-- Stage 1: given `pk`, sample internal state and `q(λ)` messages to be signed. -/
  chooseMsgs : ∀ lam, Sig.PK lam → PMF (State lam × (Fin (q lam) → Msg lam))
  /-- Stage 2: given `pk`, state, and signed messages, output a candidate forgery `(msg*, σ*)`. -/
  forge : ∀ lam, Sig.PK lam → State lam → (Fin (q lam) → Msg lam × Sig.Sig lam) →
    PMF (Msg lam × Sig.Sig lam)

/-- EUF-CMA forgery game (`KL14`, Def. 12.1; `main.tex:521, 644`): wins iff `verify pk msg* σ*`
and `msg*` is distinct from all `q(λ)` signed messages. -/
noncomputable def eufCmaGame {Msg : ℕ → Type} [∀ lam, DecidableEq (Msg lam)]
    (Sig : SignatureSchemeFQM Msg) (F : EUFCMAForger Sig) (lam : ℕ) : Game :=
  (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
    (F.chooseMsgs lam pk).bind fun ⟨st, msgs⟩ =>
      (Cslib.Probability.PMF.pi fun r : Fin (F.q lam) => Sig.sign lam sk (msgs r)).bind fun sigs =>
        (F.forge lam pk st (fun r => (msgs r, sigs r))).map fun ⟨mStar, σStar⟩ =>
          Sig.verify lam pk mStar σStar && decide (∀ r : Fin (F.q lam), mStar ≠ msgs r)

theorem eufCmaGame_eq {Msg : ℕ → Type} [∀ lam, DecidableEq (Msg lam)]
    (Sig : SignatureSchemeFQM Msg) (F : EUFCMAForger Sig) (lam : ℕ) :
    eufCmaGame Sig F lam =
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (F.chooseMsgs lam pk).bind fun ⟨st, msgs⟩ =>
          (Cslib.Probability.PMF.pi fun r : Fin (F.q lam) =>
            Sig.sign lam sk (msgs r)).bind fun sigs =>
            (F.forge lam pk st (fun r => (msgs r, sigs r))).map fun ⟨mStar, σStar⟩ =>
              Sig.verify lam pk mStar σStar &&
                decide (∀ r : Fin (F.q lam), mStar ≠ msgs r) := by rfl

/-- Winning probability of an EUF-CMA forger `F` at security parameter `lam`. -/
noncomputable def eufCmaWinProb {Msg : ℕ → Type} [∀ lam, DecidableEq (Msg lam)]
    (Sig : SignatureSchemeFQM Msg) (F : EUFCMAForger Sig) (lam : ℕ) : ℝ :=
  (succProbability (eufCmaGame Sig F lam) : ℝ)

theorem eufCmaWinProb_eq {Msg : ℕ → Type} [∀ lam, DecidableEq (Msg lam)]
    (Sig : SignatureSchemeFQM Msg) (F : EUFCMAForger Sig) (lam : ℕ) :
    eufCmaWinProb Sig F lam = (succProbability (eufCmaGame Sig F lam) : ℝ) := by rfl

/-- Left-or-right CPA adversary against `SymEncSchemeFQM` (`KL14`, Def. 3.7; `main.tex:534, 646`):
chooses `q(λ)` auxiliary messages and a challenge pair `(m₀, m₁)`, receives their encryptions
under a fresh key `k ← keygen`, and outputs a distinguishing bit. -/
structure CPAAdversary {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg) where
  /-- Number of auxiliary encryption queries `q(λ) = poly(λ)`. -/
  q : ℕ → ℕ
  /-- Polynomial bound on `q`. -/
  q_poly : Cslib.PolynomiallyBounded q
  /-- Internal state passed from message-selection to distinguishing stage. -/
  State : ℕ → Type
  /-- Stage 1: sample state, `q(λ)` auxiliary messages, and challenge pair `(m₀, m₁)`. -/
  choose : ∀ lam, PMF (State lam × (Fin (q lam) → Msg lam) × Msg lam × Msg lam)
  /-- Stage 2: given state, `q(λ)` auxiliary ciphertexts, and challenge ciphertext, output a bit. -/
  dist : ∀ lam, State lam → (Fin (q lam) → Enc.CT lam) → Enc.CT lam → Game

/-- Left-or-right CPA distinguishing game (`b = false` encrypts `m₀`, `b = true` encrypts `m₁`). -/
noncomputable def cpaGame {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (D : CPAAdversary Enc) (b : Bool) (lam : ℕ) : Game :=
  (Enc.keygen lam).bind fun k =>
    (D.choose lam).bind fun ⟨st, auxMsgs, m₀, m₁⟩ =>
      (Cslib.Probability.PMF.pi fun r : Fin (D.q lam) => Enc.enc lam k (auxMsgs r)).bind
        fun auxCTs =>
          (Enc.enc lam k (if b = false then m₀ else m₁)).bind fun cStar =>
            D.dist lam st auxCTs cStar

theorem cpaGame_eq {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (D : CPAAdversary Enc) (b : Bool) (lam : ℕ) :
    cpaGame Enc D b lam =
      (Enc.keygen lam).bind fun k =>
        (D.choose lam).bind fun ⟨st, auxMsgs, m₀, m₁⟩ =>
          (Cslib.Probability.PMF.pi fun r : Fin (D.q lam) => Enc.enc lam k (auxMsgs r)).bind
            fun auxCTs =>
              (Enc.enc lam k (if b = false then m₀ else m₁)).bind fun cStar =>
                D.dist lam st auxCTs cStar := by rfl

/-- CPA distinguishing advantage `|Pr[b = false → 1] - Pr[b = true → 1]|`. -/
noncomputable def cpaAdvantage {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (D : CPAAdversary Enc) (lam : ℕ) : ℝ≥0 :=
  advantage (cpaGame Enc D false lam) (cpaGame Enc D true lam)

theorem cpaAdvantage_eq {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (D : CPAAdversary Enc) (lam : ℕ) :
    (cpaAdvantage Enc D lam : ℝ) =
      |(succProbability (cpaGame Enc D false lam) : ℝ) -
        succProbability (cpaGame Enc D true lam)| := by
  exact coe_advantage _ _

/-- 1-query CPA adversary detecting ciphertext collisions on a distribution `msgDist` of messages
(choosing `m₀ ← msgDist` and `m₁ := altMsg m₀ ≠ m₀`, encrypting `m₀` once via the oracle, and
checking whether the challenge ciphertext collides with the oracle ciphertext). -/
noncomputable def collisionCPAAdv {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (msgDist : ∀ lam, PMF (Msg lam)) (altMsg : ∀ lam, Msg lam → Msg lam) :
    CPAAdversary Enc where
  q _ := 1
  q_poly := Cslib.PolynomiallyBounded.const 1
  State _ := Unit
  choose lam := (msgDist lam).map fun m => ((), fun _ => m, m, altMsg lam m)
  dist _ _ auxCTs cStar := PMF.pure (decide (auxCTs 0 = cStar))

/-- Unconditional ciphertext-collision bound: for any symmetric encryption scheme `Enc`, any pair of
messages `m₁, m₂`, the probability that two independent encryptions under `k ← Enc.keygen` collide
is `0` if `m₁ ≠ m₂`, and for any `msgDist` with `altMsg m ≠ m`, the expected self-collision
probability equals `cpaAdvantage Enc (collisionCPAAdv Enc msgDist altMsg) lam`. -/
theorem enc_collision_eq_zero_of_ne {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg) (lam : ℕ)
    {m₁ m₂ : Msg lam} (hne : m₁ ≠ m₂) :
    (((Enc.keygen lam).bind fun k =>
      (Enc.enc lam k m₁).bind fun c₁ =>
        (Enc.enc lam k m₂).map fun c₂ => decide (c₁ = c₂)) true) = 0 := by
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro k
  by_cases hk : k ∈ (Enc.keygen lam).support
  · rw [PMF.bind_apply, mul_eq_zero]; right
    rw [tsum_eq_zero_iff]; intro c₁
    by_cases hc₁ : c₁ ∈ (Enc.enc lam k m₁).support
    · rw [PMF.map_apply, mul_eq_zero]; right
      rw [tsum_eq_zero_iff]; intro c₂
      by_cases hc₂ : c₂ ∈ (Enc.enc lam k m₂).support
      · have hne_c : c₁ ≠ c₂ := by
          intro h
          have h1 := Enc.correct lam k m₁ c₁ hk hc₁
          have h2 := Enc.correct lam k m₂ c₂ hk hc₂
          rw [h] at h1
          exact hne (h1.symm.trans h2)
        simp [hne_c]
      · rw [PMF.mem_support_iff, not_not] at hc₂; simp [hc₂]
    · rw [PMF.mem_support_iff, not_not] at hc₁; simp [hc₁]
  · rw [PMF.mem_support_iff, not_not] at hk; simp [hk]

/-- Expected self-collision probability of two independent encryptions of `m ← msgDist lam` equals
the CPA advantage of `collisionCPAAdv Enc msgDist altMsg` (provided `∀ m, altMsg lam m ≠ m`). -/
theorem cpa_self_collision_eq_adv {Msg : ℕ → Type} (Enc : SymEncSchemeFQM Msg)
    (msgDist : ∀ lam, PMF (Msg lam)) (altMsg : ∀ lam, Msg lam → Msg lam)
    (halt : ∀ lam m, altMsg lam m ≠ m) (lam : ℕ) :
    (((Enc.keygen lam).bind fun k =>
      (msgDist lam).bind fun m =>
        (Enc.enc lam k m).bind fun c₁ =>
          (Enc.enc lam k m).map fun c₂ => decide (c₁ = c₂)) true).toReal =
      (cpaAdvantage Enc (collisionCPAAdv Enc msgDist altMsg) lam : ℝ) := by
  have hfalse : cpaGame Enc (collisionCPAAdv Enc msgDist altMsg) false lam =
      (Enc.keygen lam).bind fun k =>
        (msgDist lam).bind fun m =>
          (Enc.enc lam k m).bind fun c₁ =>
            (Enc.enc lam k m).map fun c₂ => decide (c₁ = c₂) := by
    unfold cpaGame collisionCPAAdv
    refine bind_congr_on_support _ _ _ fun k _ => ?_
    rw [PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun m _ => ?_
    have hpi : (Cslib.Probability.PMF.pi fun _ : Fin 1 => Enc.enc lam k m) =
        (Enc.enc lam k m).map (fun c _ => c) := by
      ext f
      rw [pi_apply, PMF.map_apply, Fin.prod_univ_one]
      have huniq : ∀ c : Enc.CT lam, f = (fun _ : Fin 1 => c) ↔ c = f 0 := fun c =>
        ⟨fun h => (congrFun h 0).symm, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
      simp_rw [huniq]
      rw [tsum_eq_single (f 0) (fun c hc => by simp [hc])]
      simp
    dsimp only [Function.comp_apply]
    rw [hpi, PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun c₁ _ => ?_
    rfl
  have htrue : (cpaGame Enc (collisionCPAAdv Enc msgDist altMsg) true lam) true = 0 := by
    have hrewrite : cpaGame Enc (collisionCPAAdv Enc msgDist altMsg) true lam =
        (msgDist lam).bind fun m =>
          (Enc.keygen lam).bind fun k =>
            (Enc.enc lam k m).bind fun c₁ =>
              (Enc.enc lam k (altMsg lam m)).map fun c₂ => decide (c₁ = c₂) := by
      unfold cpaGame collisionCPAAdv
      rw [PMF.bind_comm]
      rw [PMF.bind_map]
      refine bind_congr_on_support _ _ _ fun m _ => ?_
      refine bind_congr_on_support _ _ _ fun k _ => ?_
      have hpi : (Cslib.Probability.PMF.pi fun _ : Fin 1 => Enc.enc lam k m) =
          (Enc.enc lam k m).map (fun c _ => c) := by
        ext f
        rw [pi_apply, PMF.map_apply, Fin.prod_univ_one]
        have huniq : ∀ c : Enc.CT lam, f = (fun _ : Fin 1 => c) ↔ c = f 0 := fun c =>
          ⟨fun h => (congrFun h 0).symm, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
        simp_rw [huniq]
        rw [tsum_eq_single (f 0) (fun c hc => by simp [hc])]
        simp
      dsimp only [Function.comp_apply]
      rw [hpi, PMF.bind_map]
      refine bind_congr_on_support _ _ _ fun c₁ _ => ?_
      rfl
    rw [hrewrite, PMF.bind_apply, tsum_eq_zero_iff]
    intro m
    rw [enc_collision_eq_zero_of_ne Enc lam (halt lam m).symm, mul_zero]
  rw [cpaAdvantage_eq, coe_succProbability, coe_succProbability, hfalse, htrue, ENNReal.toReal_zero,
    sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]

/-! ### Full FQM construction (`main.tex:552-615`) -/

/-- Master secret key `msk = (sig_pk, sig_sk, enc_k_1, …, enc_k_n)` of the Full FQM construction
(`main.tex:562`). -/
@[ext]
structure FullMSK (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) where
  /-- Signature public verification key `sig_pk`. -/
  pk : Sig.PK lam
  /-- Signature secret signing key `sig_sk`. -/
  sk : Sig.SK lam
  /-- `n = 2 * m` secret encryption keys `(enc_k_1, …, enc_k_n)`. -/
  encKeys : Fin (2 * P.m lam) → Enc.Key lam

/-- Secret verification key `svk = (sig_pk, I, J, {enc_k_i}_{i∈I}, {enc_k_{j+m}}_{j∈J})` of the
Full FQM construction (`main.tex:571`). -/
@[ext]
structure FullSVK (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) where
  /-- Signature public verification key `sig_pk`. -/
  pk : Sig.PK lam
  /-- Pool indices `I ⊆ Fin m` for `V`. -/
  I : Finset (Fin (P.m lam))
  /-- Pool indices `J ⊆ Fin m` for `W`. -/
  J : Finset (Fin (P.m lam))
  /-- Encryption keys `enc_k_i` revealed for `i ∈ I`. -/
  vKeys : Fin (P.m lam) → Option (Enc.Key lam)
  /-- Encryption keys `enc_k_{j+m}` revealed for `j ∈ J`. -/
  wKeys : Fin (P.m lam) → Option (Enc.Key lam)

/-- Computational basis of a Full FQM banknote `(|x⟩, c_1, …, c_n, σ)` (`main.tex:588`). -/
abbrev FullNoteBasis (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) : Type :=
  Vec (2 * P.m lam) × (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam

/-- Valid Full FQM banknote pure state `|A⟩ ⊗ |c, σ⟩` (`main.tex:588`). -/
noncomputable def fullNoteState {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (A : SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) :
    EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam) :=
  WithLp.toLp 2 fun p => if p.2.1 = c ∧ p.2.2 = σ then (subspaceState A).ofLp p.1 else 0

theorem fullNoteState_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (A : SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam)
    (p : FullNoteBasis P Enc Sig lam) :
    (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ).ofLp p =
      if p.2.1 = c ∧ p.2.2 = σ then (subspaceState A).ofLp p.1 else 0 := by rfl

@[simp] theorem norm_fullNoteState {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (A : SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) :
    ‖fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner : ∀ x : Vec (2 * P.m lam),
      ∑ p : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ‖(fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ).ofLp (x, p)‖ ^ 2 =
      ‖(subspaceState A).ofLp x‖ ^ 2 := by
    intro x
    rw [sum_eq_single (c, σ)
      (fun p _ hp => by
        have hnot : ¬ (p.1 = c ∧ p.2 = σ) := fun h => hp (Prod.ext h.1 h.2)
        simp [fullNoteState_apply, hnot])
      (fun h => absurd (mem_univ _) h)]
    simp [fullNoteState_apply]
  simp_rw [hinner]
  rw [← EuclideanSpace.norm_sq_eq, norm_subspaceState, one_pow]

/-- Subspace `V(svk, c) := span{Dec(enc_k_i, c_i) | i ∈ svk.I}` decoded by `Ver`
(`main.tex:601`). -/
def fullVerSubspaceV {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  Submodule.span (ZMod 2)
    {x : Vec (2 * P.m lam) | ∃ (i : Fin (P.m lam)) (k : Enc.Key lam),
      i ∈ svk.I ∧ svk.vKeys i = some k ∧ Enc.dec lam k (c ⟨i.1, by omega⟩) = x}

theorem fullVerSubspaceV_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    fullVerSubspaceV svk c = Submodule.span (ZMod 2)
      {x : Vec (2 * P.m lam) | ∃ (i : Fin (P.m lam)) (k : Enc.Key lam),
        i ∈ svk.I ∧ svk.vKeys i = some k ∧ Enc.dec lam k (c ⟨i.1, by omega⟩) = x} := by rfl

/-- Subspace `W(svk, c) := span{Dec(enc_k_{j+m}, c_{j+m}) | j ∈ svk.J}` decoded by `Ver`
(`main.tex:602`). -/
def fullVerSubspaceW {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  Submodule.span (ZMod 2)
    {y : Vec (2 * P.m lam) | ∃ (j : Fin (P.m lam)) (k : Enc.Key lam),
      j ∈ svk.J ∧ svk.wKeys j = some k ∧ Enc.dec lam k (c ⟨P.m lam + j.1, by omega⟩) = y}

theorem fullVerSubspaceW_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    fullVerSubspaceW svk c = Submodule.span (ZMod 2)
      {y : Vec (2 * P.m lam) | ∃ (j : Fin (P.m lam)) (k : Enc.Key lam),
        j ∈ svk.J ∧ svk.wKeys j = some k ∧
          Enc.dec lam k (c ⟨P.m lam + j.1, by omega⟩) = y} := by rfl

/-- Kraus / measurement branch operator of Full FQM `Ver(svk, ·)` (`main.tex:596-613`) for outcome
`b = (sigOk, compOk, fourierOk) : Bool × Bool × Bool`. Block-diagonal in classical `(c, σ)`. -/
noncomputable def fullVerOp {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (b : Bool × Bool × Bool) :
    EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam) →ₗ[ℂ]
      EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam) where
  toFun ψ := WithLp.toLp 2 fun ⟨x, c, σ⟩ =>
    if Sig.verify lam svk.pk c σ = true then
      if b.1 = true then
        (verBranch (fullVerSubspaceV svk c) (fullVerSubspaceW svk c) b.2.1 b.2.2
          (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ))).ofLp x
      else 0
    else
      if b = (false, false, false) then ψ.ofLp (x, c, σ) else 0
  map_add' ψ₁ ψ₂ := by
    ext ⟨x, c, σ⟩
    simp only [PiLp.add_apply]
    change (if Sig.verify lam svk.pk c σ = true then
        if b.1 = true then
          (verBranch (fullVerSubspaceV svk c) (fullVerSubspaceW svk c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => ψ₁.ofLp (x', c, σ) + ψ₂.ofLp (x', c, σ))).ofLp x
        else 0
      else if b = (false, false, false) then ψ₁.ofLp (x, c, σ) + ψ₂.ofLp (x, c, σ) else 0) = _
    have hsplit : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
        ψ₁.ofLp (x', c, σ) + ψ₂.ofLp (x', c, σ)) =
        (WithLp.toLp 2 fun x' => ψ₁.ofLp (x', c, σ)) +
        (WithLp.toLp 2 fun x' => ψ₂.ofLp (x', c, σ)) := rfl
    split_ifs <;> simp [hsplit, map_add]
  map_smul' α ψ := by
    ext ⟨x, c, σ⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (if Sig.verify lam svk.pk c σ = true then
        if b.1 = true then
          (verBranch (fullVerSubspaceV svk c) (fullVerSubspaceW svk c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => α * ψ.ofLp (x', c, σ))).ofLp x
        else 0
      else if b = (false, false, false) then α * ψ.ofLp (x, c, σ) else 0) = _
    have hsplit : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) => α * ψ.ofLp (x', c, σ)) =
        α • (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ)) := rfl
    split_ifs <;> simp [hsplit, map_smul]

theorem fullVerOp_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam) (b : Bool × Bool × Bool)
    (ψ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam)) (x : Vec (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) :
    (fullVerOp svk b ψ).ofLp (x, c, σ) =
      if Sig.verify lam svk.pk c σ = true then
        if b.1 = true then
          (verBranch (fullVerSubspaceV svk c) (fullVerSubspaceW svk c) b.2.1 b.2.2
            (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ))).ofLp x
        else 0
      else
        if b = (false, false, false) then ψ.ofLp (x, c, σ) else 0 := by rfl

theorem fullVerOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (svk : FullSVK P Enc Sig lam)
    (ψ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam)) :
    ∑ b : Bool × Bool × Bool, ‖fullVerOp svk b ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hinner_lhs : ∀ b : Bool × Bool × Bool,
      ∑ p : FullNoteBasis P Enc Sig lam, ‖(fullVerOp svk b ψ).ofLp p‖ ^ 2 =
      ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ∑ x : Vec (2 * P.m lam), ‖(fullVerOp svk b ψ).ofLp (x, cs)‖ ^ 2 := fun b =>
    Fintype.sum_prod_type_right _
  simp_rw [hinner_lhs]
  rw [Finset.sum_comm, Fintype.sum_prod_type_right
    (f := fun p : FullNoteBasis P Enc Sig lam => ‖ψ.ofLp p‖ ^ 2)]
  refine sum_congr rfl fun cs _ => ?_
  rcases cs with ⟨c, σ⟩
  by_cases hsig : Sig.verify lam svk.pk c σ = true
  · rw [Fintype.sum_prod_type]
    rw [sum_eq_single true
      (fun b₁ _ hb₁ => by
        refine sum_eq_zero fun b₂ _ => sum_eq_zero fun x _ => ?_
        simp [fullVerOp_apply, hsig, hb₁])
      (fun h => absurd (mem_univ _) h)]
    have hbranch : ∀ b₂ : Bool × Bool,
        ∑ x : Vec (2 * P.m lam), ‖(fullVerOp svk (true, b₂) ψ).ofLp (x, c, σ)‖ ^ 2 =
          ‖verBranch (fullVerSubspaceV svk c) (fullVerSubspaceW svk c) b₂.1 b₂.2
            (WithLp.toLp 2 fun x' => ψ.ofLp (x', c, σ))‖ ^ 2 := fun b₂ => by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun x _ => by simp [fullVerOp_apply, hsig]
    simp_rw [hbranch]
    rw [sum_norm_sq_verBranch, EuclideanSpace.norm_sq_eq]
  · rw [sum_eq_single (false, false, false)
      (fun b _ hb => by
        refine sum_eq_zero fun x _ => ?_
        simp [fullVerOp_apply, hsig, hb])
      (fun h => absurd (mem_univ _) h)]
    refine sum_congr rfl fun x _ => by simp [fullVerOp_apply, hsig]

/-- Full FQM `Setup(1^λ)` (`main.tex:552-563`). -/
noncomputable def fullSetupPMF (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) : PMF (FullMSK P Enc Sig lam) :=
  (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).map fun encKeys =>
      ⟨pk, sk, encKeys⟩

/-- Extract a `FullSVK` from `msk` given index tuples `(I_tup, J_tup)` (`main.tex:570-571`). -/
def mkFullSVK {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) : FullSVK P Enc Sig lam :=
  let I := Finset.univ.image I_tup
  let J := Finset.univ.image J_tup
  { pk := msk.pk
    I := I
    J := J
    vKeys := fun i => if i ∈ I then some (msk.encKeys ⟨i.1, by omega⟩) else none
    wKeys := fun j => if j ∈ J then some (msk.encKeys ⟨P.m lam + j.1, by omega⟩) else none }

theorem mkFullSVK_pk {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) :
    (mkFullSVK msk I_tup J_tup).pk = msk.pk := by rfl

theorem mkFullSVK_I {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) :
    (mkFullSVK msk I_tup J_tup).I = Finset.univ.image I_tup := by rfl

theorem mkFullSVK_J {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) :
    (mkFullSVK msk I_tup J_tup).J = Finset.univ.image J_tup := by rfl

theorem mkFullSVK_vKeys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) (i : Fin (P.m lam)) :
    (mkFullSVK msk I_tup J_tup).vKeys i =
      if i ∈ Finset.univ.image I_tup then some (msk.encKeys ⟨i.1, by omega⟩) else none := by rfl

theorem mkFullSVK_wKeys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam)
    (I_tup J_tup : Fin (P.t lam) → Fin (P.m lam)) (j : Fin (P.m lam)) :
    (mkFullSVK msk I_tup J_tup).wKeys j =
      if j ∈ Finset.univ.image J_tup then some (msk.encKeys ⟨P.m lam + j.1, by omega⟩)
      else none := by rfl

/-- Full FQM `Franchise(msk)` (`main.tex:566-573`). -/
noncomputable def fullFranchisePMF {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam) : PMF (FullSVK P Enc Sig lam) :=
  have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
  (uniformOfFintype (Fin (P.t lam) → Fin (P.m lam))).bind fun I_tup =>
    (uniformOfFintype (Fin (P.t lam) → Fin (P.m lam))).map fun J_tup =>
      mkFullSVK msk I_tup J_tup

/-- Full FQM `Mint(msk)` (`main.tex:575-590`): samples `A`, random vectors `v ∈ A^m, w ∈ (A⊥)^m`,
encrypts each under `enc_k_i`, signs the ciphertext tuple, and outputs `|A⟩ ⊗ |c, σ⟩`. -/
noncomputable def fullMintPMF {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (msk : FullMSK P Enc Sig lam) :
    PMF (EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam)) :=
  (uniformSubspacePMF (2 * P.m lam) (P.m lam) (by omega)).bind fun A =>
    (uniformVecTupleInSubspacePMF A (P.m lam)).bind fun v =>
      (uniformVecTupleInSubspacePMF (orthComplement A) (P.m lam)).bind fun w =>
        (Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
          Enc.enc lam (msk.encKeys idx)
            (if h : idx.1 < P.m lam then v ⟨idx.1, h⟩ else w ⟨idx.1 - P.m lam, by omega⟩)).bind
          fun c =>
            (Sig.sign lam msk.sk c).map fun σ =>
              fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ

/-- The Full FQM construction (`main.tex:552-615`) packaged as an `FQMScheme`. -/
@[expose] noncomputable def fullFQM (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)) : FQMScheme where
  MSK lam _ := FullMSK P Enc Sig lam
  SVK lam _ := FullSVK P Enc Sig lam
  NoteBasis lam := FullNoteBasis P Enc Sig lam
  VerOutcome _ := Bool × Bool × Bool
  verAccept _ b := b.1 && b.2.1 && b.2.2
  setup lam _ := fullSetupPMF P Enc Sig lam
  franchise _ _ msk _ := fullFranchisePMF msk
  mint _ _ msk := fullMintPMF msk
  mint_norm lam _ msk ψ hψ := by
    unfold fullMintPMF at hψ
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hψ
    rcases hψ with ⟨A, _, v, _, w, _, c, _, σ, _, rfl⟩
    exact norm_fullNoteState A c σ
  verOp _ _ svk b := fullVerOp svk b
  verOp_complete _ _ svk ψ := fullVerOp_complete svk ψ

/-- **Theorem `thm:correctness`** (`main.tex:617-624`): the Full FQM construction is correct
(exact acceptance probability `1` and trace distance `0` on the full support of `Setup`,
`Franchise`, and `Mint`). -/
theorem fullFQM_correct (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)) :
    (fullFQM P Enc Sig).IsCorrect := by
  have hboth : ∀ (lam : ℕ)
      (msk : FullMSK P Enc Sig lam), msk ∈ (fullSetupPMF P Enc Sig lam).support →
      ∀ (svk : FullSVK P Enc Sig lam), svk ∈ (fullFranchisePMF msk).support →
      ∀ (ψ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam)), ψ ∈ (fullMintPMF msk).support →
      (∑ ω : Bool × Bool × Bool with (ω.1 && ω.2.1 && ω.2.2) = true,
        ‖fullVerOp svk ω ψ‖ ^ 2) = 1 ∧
        traceDistance (pureState ψ)
          (∑ ω : Bool × Bool × Bool, pureState (fullVerOp svk ω ψ)) = 0 := by
    intro lam msk hmsk svk hsvk ψ hψ
    -- Extract support witnesses from `Setup`, `Franchise`, and `Mint`.
    have hsetup : (msk.pk, msk.sk) ∈ (Sig.keygen lam).support ∧
        ∀ idx : Fin (2 * P.m lam), msk.encKeys idx ∈ (Enc.keygen lam).support := by
      unfold fullSetupPMF at hmsk
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmsk
      rcases hmsk with ⟨⟨pk, sk⟩, hpk, encKeys, henc, heq⟩
      cases heq
      exact ⟨hpk, fun idx => (mem_support_pi_iff _ _).mp henc idx⟩
    have hfran : ∃ I_tup J_tup : Fin (P.t lam) → Fin (P.m lam),
        svk = mkFullSVK msk I_tup J_tup := by
      unfold fullFranchisePMF at hsvk
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsvk
      rcases hsvk with ⟨I_tup, _, J_tup, _, rfl⟩
      exact ⟨I_tup, J_tup, rfl⟩
    rcases hfran with ⟨I_tup, J_tup, rfl⟩
    have hmint : ∃ (A : SubspaceZ2 (2 * P.m lam)) (v w : Fin (P.m lam) → Vec (2 * P.m lam))
        (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam),
        (∀ i, v i ∈ A) ∧ (∀ j, w j ∈ orthComplement A) ∧
        (∀ i : Fin (P.m lam), c ⟨i.1, by omega⟩ ∈
          (Enc.enc lam (msk.encKeys ⟨i.1, by omega⟩) (v i)).support) ∧
        (∀ j : Fin (P.m lam), c ⟨P.m lam + j.1, by omega⟩ ∈
          (Enc.enc lam (msk.encKeys ⟨P.m lam + j.1, by omega⟩) (w j)).support) ∧
        σ ∈ (Sig.sign lam msk.sk c).support ∧
        ψ = fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ := by
      unfold fullMintPMF at hψ
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hψ
      rcases hψ with ⟨A, _, v, hv, w, hw, c, hc, σ, hσ, rfl⟩
      have hvA : ∀ i, v i ∈ A := fun i => by
        rw [PMF.mem_support_iff, uniformVecTupleInSubspacePMF_apply] at hv
        have hne : uniformInSubspacePMF A (v i) ≠ 0 := fun h0 =>
          hv (Finset.prod_eq_zero (mem_univ i) h0)
        exact mem_support_uniformInSubspacePMF.mp (by rwa [PMF.mem_support_iff])
      have hwA : ∀ j, w j ∈ orthComplement A := fun j => by
        rw [PMF.mem_support_iff, uniformVecTupleInSubspacePMF_apply] at hw
        have hne : uniformInSubspacePMF (orthComplement A) (w j) ≠ 0 := fun h0 =>
          hw (Finset.prod_eq_zero (mem_univ j) h0)
        exact mem_support_uniformInSubspacePMF.mp (by rwa [PMF.mem_support_iff])
      refine ⟨A, v, w, c, σ, hvA, hwA, fun i => ?_, fun j => ?_, hσ, rfl⟩
      · have hci := (mem_support_pi_iff _ c).mp hc ⟨i.1, by omega⟩
        simpa [i.isLt] using hci
      · have hcj := (mem_support_pi_iff _ c).mp hc ⟨P.m lam + j.1, by omega⟩
        have hnot : ¬ (P.m lam + j.1 < P.m lam) := by omega
        have hsub : (⟨P.m lam + j.1 - P.m lam, by omega⟩ : Fin (P.m lam)) = j :=
          Fin.ext (by dsimp; omega)
        simpa [hnot, hsub] using hcj
    rcases hmint with ⟨A, v, w, c, σ, hvA, hwA, hcV, hcW, hσ, rfl⟩
    have hsig_ok : Sig.verify lam (mkFullSVK msk I_tup J_tup).pk c σ = true :=
      Sig.correct lam msk.pk msk.sk c σ hsetup.1 hσ
    have hV_le : fullVerSubspaceV (mkFullSVK msk I_tup J_tup) c ≤ A := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨i, k, hi, hk, rfl⟩
      simp only [mkFullSVK] at hi hk
      simp only [hi, ↓reduceIte, Option.some.injEq] at hk
      rw [← hk, Enc.correct lam (msk.encKeys ⟨i.1, by omega⟩) (v i) (c ⟨i.1, by omega⟩)
        (hsetup.2 _) (hcV i)]
      exact hvA i
    have hW_le : fullVerSubspaceW (mkFullSVK msk I_tup J_tup) c ≤ orthComplement A := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨j, k, hj, hk, rfl⟩
      simp only [mkFullSVK] at hj hk
      simp only [hj, ↓reduceIte, Option.some.injEq] at hk
      rw [← hk, Enc.correct lam (msk.encKeys ⟨P.m lam + j.1, by omega⟩) (w j)
        (c ⟨P.m lam + j.1, by omega⟩) (hsetup.2 _) (hcW j)]
      exact hwA j
    -- Evaluate `fullVerOp` on `fullNoteState A c σ` for every outcome `b`.
    have hop_acc : fullVerOp (mkFullSVK msk I_tup J_tup) (true, true, true)
        (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ) =
        fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ := by
      ext ⟨x, c', σ'⟩
      rw [fullVerOp_apply, fullNoteState_apply]
      by_cases hcs : c' = c ∧ σ' = σ
      · rcases hcs with ⟨hc', hσ'⟩
        subst hc'; subst hσ'
        simp only [hsig_ok, ↓reduceIte, and_self]
        have hvec : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
            (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c' σ').ofLp (x', c', σ')) =
            subspaceState A := by
          ext x'; simp [fullNoteState_apply]
        rw [hvec, ← verAcceptOp_eq_verBranch, verAcceptOp_subspaceState_of_le hV_le hW_le]
      · simp only [hcs, ↓reduceIte]
        have hvec : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
            (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ).ofLp (x', c', σ')) = 0 := by
          ext x'; simp [fullNoteState_apply, hcs]
        split_ifs
        · rw [hvec, map_zero]; rfl
        · rfl
        · rfl
    have hop_other : ∀ b : Bool × Bool × Bool, b ≠ (true, true, true) →
        fullVerOp (mkFullSVK msk I_tup J_tup) b
          (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ) = 0 := by
      intro b hb
      have hnorm0 : ‖fullVerOp (mkFullSVK msk I_tup J_tup) b
          (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)‖ ^ 2 = 0 := by
        have htot := fullVerOp_complete (mkFullSVK msk I_tup J_tup)
          (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)
        rw [norm_fullNoteState, one_pow] at htot
        have hsplit : ∑ b' : Bool × Bool × Bool,
            ‖fullVerOp (mkFullSVK msk I_tup J_tup) b'
              (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)‖ ^ 2 =
            ‖fullVerOp (mkFullSVK msk I_tup J_tup) (true, true, true)
              (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)‖ ^ 2 +
            ∑ b' ∈ Finset.univ.erase (true, true, true),
              ‖fullVerOp (mkFullSVK msk I_tup J_tup) b'
                (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)‖ ^ 2 :=
          (Finset.add_sum_erase _ _ (mem_univ _)).symm
        rw [hsplit, hop_acc, norm_fullNoteState, one_pow] at htot
        have hrest0 : ∑ b' ∈ Finset.univ.erase (true, true, true),
            ‖fullVerOp (mkFullSVK msk I_tup J_tup) b'
              (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ)‖ ^ 2 = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrest0 b
          (mem_erase.mpr ⟨hb, mem_univ _⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    constructor
    · have hfilt : (Finset.univ.filter fun ω : Bool × Bool × Bool =>
          (ω.1 && ω.2.1 && ω.2.2) = true) = {(true, true, true)} := by
        ext ⟨b₁, b₂, b₃⟩; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
      rw [hfilt, sum_singleton, hop_acc, norm_fullNoteState, one_pow]
    · have hpost : (∑ ω : Bool × Bool × Bool,
          pureState (fullVerOp (mkFullSVK msk I_tup J_tup) ω
            (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ))) =
          pureState (fullNoteState (P := P) (Enc := Enc) (Sig := Sig) A c σ) := by
        rw [sum_eq_single (true, true, true)
          (fun b _ hb => by
            rw [hop_other b hb]; ext i j; simp [pureState_apply])
          (fun h => absurd (mem_univ _) h), hop_acc]
      rw [hpost, traceDistance_self]
  refine FQMScheme.isCorrect_of_perfect (fullFQM P Enc Sig) ?_ ?_
  · intro lam N _id msk hmsk svk hsvk ψ hψ
    rw [FQMScheme.verAcceptProb_eq]
    exact (hboth lam msk hmsk svk hsvk ψ hψ).1
  · intro lam N _id msk hmsk svk hsvk ψ hψ
    rw [FQMScheme.verPostDensity_eq]
    exact (hboth lam msk hmsk svk hsvk ψ hψ).2

end Papers.arxiv_2110_09733
