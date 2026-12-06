module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanru Chen, Jinguang Han, Jiguo Li, Liquan
   Chen, Song Li, "A Privacy-Preserving Logistics Information System with Traceability",
   arXiv:2109.05216, https://arxiv.org/abs/2109.05216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05216.Unforgeability
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Rewinding

/-!
# PPLIST Traceability (Section 2.4.2 & Theorem 2, Section 4)

This module formalizes the repaired traceability security model (§2.4.2, `main.tex:236-260`) and
proves the repaired Theorem 2 (§4, `main.tex:351-400`) of Chen et al. (`arXiv:2109.05216`).

A two-stage traceability adversary interacts with the station public keys, the trace keypair
`(xₜ, Yₜ)`, an honest target user's public key `Y_{u*}`, and random/signing oracles `(H₁, H₂, Sign)`
in Stage 1, outputting a forged multi-signature payload `ForgeOutput` together with a
`User-Ownership-Verify` commitment `(V₁, V₂)` and saved state; in Stage 2 it responds to a uniform
challenge `c ← ZMod q` with `(r₁, r₂)`. It wins if the signature verifies under
`YA' = publicKeyAggregation H₂ agY'` and either:
* **Type-1** (`main.tex:396`): some honest station `j` in `agY'` never signed `(pseudonym, msg)` —
  reduced to co-CDH via `pplist_unforgeability_concrete`; or
* **Type-2** (`main.tex:398`): `trace xₜ pseudonym = Y_{u*}` and `(V₁, V₂, c, (r₁, r₂))` is an
  accepting `User-Ownership-Verify` transcript — reduced to the discrete logarithm problem in `G₂`
  via `Cslib.Probability.Rewinding` and 2-special soundness of `userOwnershipSigma`.

## Main definitions

* `Papers.arxiv_2109_05216.TraceStage1Output`, `Papers.arxiv_2109_05216.TraceAdversary`,
  `Papers.arxiv_2109_05216.TraceAdversary.CallBounded`: two-stage traceability adversary model.
* `Papers.arxiv_2109_05216.traceabilityGame`, `Papers.arxiv_2109_05216.traceabilityAdvantage`,
  `Papers.arxiv_2109_05216.traceType1Game`, `Papers.arxiv_2109_05216.traceType1Advantage`,
  `Papers.arxiv_2109_05216.traceType2Game`, `Papers.arxiv_2109_05216.traceType2Advantage`:
  repaired traceability game and Type-1 / Type-2 components.
* `Papers.arxiv_2109_05216.traceToUnforgeForger`,
  `Papers.arxiv_2109_05216.traceCoCdhReduction`,
  `Papers.arxiv_2109_05216.traceDlogReduction`: explicit co-CDH and `G₂`-DL reductions.

## Main results

* `Papers.arxiv_2109_05216.traceabilityAdvantage_le_add`: union bound
  `ε_trace ≤ ε_type1 + ε_type2`.
* `Papers.arxiv_2109_05216.pplist_traceability_type1_concrete`: concrete Type-1 co-CDH bound.
* `Papers.arxiv_2109_05216.pplist_traceability_type2_concrete`,
  `Papers.arxiv_2109_05216.pplist_traceability_type2_dl_lower`: concrete Type-2 `G₂`-DL
  rewinding bounds `ε_type2 ≤ 1 / q + √ε_DL` and `ε_type2² - ε_type2 / q ≤ ε_DL`.
* `Papers.arxiv_2109_05216.pplist_traceability_concrete`: combined concrete traceability bound.
* `Papers.arxiv_2109_05216.pplist_traceability_asymptotic`: asymptotic negligibility of
  `traceabilityAdvantage` under polynomially bounded queries and negligible `q⁻¹`, co-CDH, and
  `G₂`-DL advantages.
-/

public section

namespace Papers.arxiv_2109_05216

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability
  Cslib.RandomOracle
open scoped ENNReal NNReal

private theorem pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ => q) = q := by
  ext b
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Two-Stage Traceability Adversary and Games (§2.4.2, §4) -/

/-- First-stage output of a PPLIST traceability adversary: a multi-signature forgery payload
together with a `User-Ownership-Verify` Sigma-protocol commitment `(V₁, V₂) ∈ G₂ × G₂`. -/
structure TraceStage1Output (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) where
  /-- Output multi-signature payload `(pseudonym, msg, agY, sig)`. -/
  forge : ForgeOutput P d M
  /-- First-move commitment `(V₁, V₂)` for `User-Ownership-Verify` (`main.tex:291-292`). -/
  commit : P.G₁.Carrier d × P.G₁.Carrier d

/-- Two-stage traceability adversary against PPLIST (§2.4.2, `main.tex:236-260`; §4,
`main.tex:374-399`). In Stage 1, given station public keys `pks`, the trace secret key `xₜ` (from
which `Yₜ = xₜ • g₂` is computable), the honest target user's public key `Y_{u*}`, and private
coins, the adversary interacts with `(H₁, H₂, Sign)` to produce a `TraceStage1Output` and saved
state. In Stage 2, given a uniform challenge `c : ZMod q`, it outputs a response `(r₁, r₂)`. -/
structure TraceAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) where
  /-- Type of Stage-1 private randomness (also covering any independent `H₃` / corrupted-user
  choices). -/
  Coins : Type
  /-- Type of state passed from Stage 1 to Stage 2. -/
  State : Type
  /-- Distribution of Stage-1 private randomness. -/
  coins : PMF Coins
  /-- Stage 1: query `(H₁, H₂, Sign)` and output `(TraceStage1Output, State)`. -/
  stage1 : (Fin n → P.G₁.Carrier d) → ZMod (P.G₀.order d) → P.G₁.Carrier d → Coins →
    OracleComp (UnforgeSpec P d M n) (TraceStage1Output P d M × State)
  /-- Stage 2: respond to challenge `c : ZMod q` with `(r₁, r₂)` for `User-Ownership-Verify`. -/
  stage2 : State → ZMod (P.G₀.order d) → PMF (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))

/-- Query-budget certificate for a traceability adversary: at most `q₁` `H₁`-queries, `q₂`
`H₂`-queries, and `ϱ` `Sign`-queries in Stage 1. -/
structure TraceAdversary.CallBounded {P : PairingGroupFamily} {d : P.G₀.Desc} {M : Type} {n : ℕ}
    (A : TraceAdversary P d M n) (q₁ q₂ ϱ : ℕ) : Prop where
  /-- Bound on direct `H₁` queries. -/
  h₁_bounded : ∀ pks xₜ yStar coins,
    (A.stage1 pks xₜ yStar coins).IsCostBounded (h₁Cost P d M n) q₁
  /-- Bound on direct `H₂` queries. -/
  h₂_bounded : ∀ pks xₜ yStar coins,
    (A.stage1 pks xₜ yStar coins).IsCostBounded (h₂Cost P d M n) q₂
  /-- Bound on `Sign` queries. -/
  sign_bounded : ∀ pks xₜ yStar coins,
    (A.stage1 pks xₜ yStar coins).IsCostBounded (signCost P d M n) ϱ

/-- Full execution record of a traceability game run. -/
structure TraceExecution (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) where
  /-- Honest station secret keys. -/
  stationKeys : Fin n → ZMod (P.G₀.order d)
  /-- Trace authority secret key `xₜ`. -/
  traceKey : ZMod (P.G₀.order d)
  /-- Target honest user secret key `x_{u*}`. -/
  targetUserKey : ZMod (P.G₀.order d)
  /-- Random oracle `H₂`. -/
  h₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d)
  /-- Stage-1 adversary output. -/
  out : TraceStage1Output P d M
  /-- Value of `H₁(out.forge.pseudonym, out.forge.msg)`. -/
  h₁Star : P.G₀.Carrier d
  /-- Log of `(station, pseudonym, msg)` signing queries. -/
  signedLog : List (Fin n × Pseudonym P d × M)
  /-- Uniform Sigma-protocol challenge `c`. -/
  challenge : ZMod (P.G₀.order d)
  /-- Adversary Stage-2 response `(r₁, r₂)`. -/
  response : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)

/-- Joint execution distribution of the PPLIST traceability game. -/
@[expose]
noncomputable def traceExecDist {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (A : TraceAdversary P d M n) : PMF (TraceExecution P d M n) := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  exact (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
    let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xₜ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xStar =>
        A.coins.bind fun coins =>
          (PMF.uniformOfFintype
              (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
            ((OracleComp.interpret (realUnforgeHandler P d x H₂)
                (A.stage1 pks xₜ (xStar • P.G₁.generator d) coins)).run ([], [])).bind
              fun ((out, st), (cache₁, log)) =>
                (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
                    (out.forge.pseudonym, out.forge.msg) cache₁).bind fun (uStar, _) =>
                  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
                    (A.stage2 st c).map fun resp =>
                      ⟨x, xₜ, xStar, H₂, out, uStar, log, c, resp⟩

/-- Type-1 traceability win predicate (`main.tex:396`): valid multi-signature bound to
`YA' = publicKeyAggregation H₂ agY'` with an honest station `j` in `agY'` that never signed
`(pseudonym, msg)`. -/
@[expose]
noncomputable def traceType1Win {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {n : ℕ} (e : TraceExecution P d M n) : Bool :=
  let pks : Fin n → P.G₁.Carrier d := fun i => e.stationKeys i • P.G₁.generator d
  let ya := publicKeyAggregation P d e.h₂ e.out.forge.agY
  decide ((∃ j : Fin n, pks j ∈ e.out.forge.agY ∧
      (j, e.out.forge.pseudonym, e.out.forge.msg) ∉ e.signedLog) ∧
    verify P d e.out.forge.sig e.h₁Star ya = true)

/-- Type-2 traceability win predicate (`main.tex:398`): `trace` verifies the multi-signature under
`YA' = publicKeyAggregation H₂ agY'` and recovers the honest target user `Y_{u*}`, accompanied by
an accepting `User-Ownership-Verify` transcript. -/
@[expose]
noncomputable def traceType2Win {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (e : TraceExecution P d M n) : Bool := by
  classical
  let ya := publicKeyAggregation P d e.h₂ e.out.forge.agY
  exact decide (trace P d e.out.forge.sig e.traceKey e.out.forge.pseudonym e.h₁Star ya =
      some (e.targetUserKey • P.G₁.generator d) ∧
    (userOwnershipSigma P d).Accepts
      (e.traceKey • P.G₁.generator d, (e.out.forge.pseudonym.c₁, e.out.forge.pseudonym.c₂))
      e.out.commit e.challenge e.response)

/-- Semantic characterization of `traceType2Win`. -/
theorem traceType2Win_eq_true_iff {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (e : TraceExecution P d M n) :
    traceType2Win P d e = true ↔
      trace P d e.out.forge.sig e.traceKey e.out.forge.pseudonym e.h₁Star
          (publicKeyAggregation P d e.h₂ e.out.forge.agY) =
        some (e.targetUserKey • P.G₁.generator d) ∧
      (userOwnershipSigma P d).Accepts
        (e.traceKey • P.G₁.generator d, (e.out.forge.pseudonym.c₁, e.out.forge.pseudonym.c₂))
        e.out.commit e.challenge e.response := by
  unfold traceType2Win
  rw [decide_eq_true_eq]

/-- **Repaired Traceability Game** (§2.4.2, `main.tex:236-260`; §4, `main.tex:394-399`): the
adversary wins if it achieves either a Type-1 multi-signature forgery or a Type-2 honest-user
framing with an accepting `User-Ownership-Verify` proof. -/
@[expose]
noncomputable def traceabilityGame {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : Game :=
  (traceExecDist P d n A).map fun e => traceType1Win P d e || traceType2Win P d e

/-- Traceability advantage in `traceabilityGame`. -/
@[expose]
noncomputable def traceabilityAdvantage {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : ℝ≥0 :=
  Game.succProbability (traceabilityGame P d n A)

/-- Traceability advantage is bounded above by `1`. -/
theorem traceabilityAdvantage_le_one {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    traceabilityAdvantage P d n A ≤ 1 := by
  rw [← ENNReal.toNNReal_one]
  exact ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

/-- Type-1 traceability game (multi-signature forgery component). -/
@[expose]
noncomputable def traceType1Game {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : Game :=
  (traceExecDist P d n A).map (traceType1Win P d)

/-- Type-1 traceability advantage. -/
@[expose]
noncomputable def traceType1Advantage {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : ℝ≥0 :=
  Game.succProbability (traceType1Game P d n A)

/-- Type-2 traceability game (honest-user framing + `User-Ownership-Verify` component). -/
@[expose]
noncomputable def traceType2Game {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : Game :=
  (traceExecDist P d n A).map (traceType2Win P d)

/-- Type-2 traceability advantage. -/
@[expose]
noncomputable def traceType2Advantage {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) : ℝ≥0 :=
  Game.succProbability (traceType2Game P d n A)

/-- Bind expansion of `traceType2Game` over the underlying execution distribution. -/
theorem traceType2Game_eq_bind {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
    let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
    traceType2Game P d n A =
      (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
        let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xₜ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xStar =>
            A.coins.bind fun coins =>
              (PMF.uniformOfFintype
                  (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
                ((OracleComp.interpret (realUnforgeHandler P d x H₂)
                    (A.stage1 pks xₜ (xStar • P.G₁.generator d) coins)).run ([], [])).bind
                  fun ((out, st), (cache₁, log)) =>
                    (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
                        (out.forge.pseudonym, out.forge.msg) cache₁).bind fun (uStar, _) =>
                      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
                        (A.stage2 st c).map fun resp =>
                          traceType2Win P d ⟨x, xₜ, xStar, H₂, out, uStar, log, c, resp⟩ := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  unfold traceType2Game traceExecDist
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- If `traceType2Game` always outputs `true`, then `traceType2Advantage = 1`. -/
theorem traceType2Advantage_eq_one_of_game_eq {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n)
    (h : traceType2Game P d n A = PMF.pure true) :
    traceType2Advantage P d n A = 1 := by
  simp only [traceType2Advantage, Game.succProbability, h, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Type-2 traceability advantage is bounded above by full `traceabilityAdvantage`. -/
theorem traceType2Advantage_le_traceabilityAdvantage {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    traceType2Advantage P d n A ≤ traceabilityAdvantage P d n A := by
  have hmono : traceType2Game P d n A true ≤ traceabilityGame P d n A true := by
    simp only [traceType2Game, traceabilityGame, PMF.map_apply]
    refine tsum_le_tsum fun e => ?_
    cases traceType1Win P d e <;> cases traceType2Win P d e <;> simp
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hmono

/-- Union bound splitting `traceabilityAdvantage` into Type-1 and Type-2 advantages. -/
theorem traceabilityAdvantage_le_add {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    traceabilityAdvantage P d n A ≤
      traceType1Advantage P d n A + traceType2Advantage P d n A := by
  have hle : traceabilityGame P d n A true ≤
      traceType1Game P d n A true + traceType2Game P d n A true := by
    simp only [traceabilityGame, traceType1Game, traceType2Game, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun e => ?_
    cases traceType1Win P d e <;> cases traceType2Win P d e <;> simp
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hr
  simpa only [traceabilityAdvantage, traceType1Advantage, traceType2Advantage,
    Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hr

/-! ### Type-1 Reduction to Co-CDH via Unforgeability (Theorem 1) -/

/-- Wrap a `TraceAdversary` into an `UnforgeForger` by sampling `(xₜ, x_{u*})` in its coins and
projecting Stage 1's `ForgeOutput`. -/
@[expose]
noncomputable def traceToUnforgeForger {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (n : ℕ) (A : TraceAdversary P d M n) : UnforgeForger P d M n where
  Coins := ZMod (P.G₀.order d) × ZMod (P.G₀.order d) × A.Coins
  coins :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xₜ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xStar =>
        A.coins.map fun c => (xₜ, xStar, c)
  forge pks := fun (xₜ, xStar, c) => do
    let r ← A.stage1 pks xₜ (xStar • P.G₁.generator d) c
    return r.1.forge

/-- `traceToUnforgeForger` preserves the query budget `(q₁, q₂, ϱ)`. -/
theorem traceToUnforgeForger_callBounded {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc}
    {n q₁ q₂ ϱ : ℕ} {A : TraceAdversary P d M n} (hA : A.CallBounded q₁ q₂ ϱ) :
    (traceToUnforgeForger P d n A).CallBounded q₁ q₂ ϱ where
  h₁_bounded pks := fun (xₜ, xStar, c) =>
    (hA.h₁_bounded pks xₜ (xStar • P.G₁.generator d) c).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0
  h₂_bounded pks := fun (xₜ, xStar, c) =>
    (hA.h₂_bounded pks xₜ (xStar • P.G₁.generator d) c).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0
  sign_bounded pks := fun (xₜ, xStar, c) =>
    (hA.sign_bounded pks xₜ (xStar • P.G₁.generator d) c).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0

/-- Explicit co-CDH reduction from a Type-1 traceability adversary, factoring through
`unforgeCoCdhReduction`. -/
@[expose]
noncomputable def traceCoCdhReduction {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ} [NeZero n]
    (A : TraceAdversary P d M n) (q₁ q₂ ϱ : ℕ) :
    P.G₀.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d → PMF (P.G₀.Carrier d) :=
  unforgeCoCdhReduction P d (traceToUnforgeForger P d n A) q₁ q₂ ϱ

/-- The Type-1 traceability game has the exact same law as `unforgeGame` for
`traceToUnforgeForger`. -/
theorem traceType1Game_eq_unforgeGame {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    traceType1Game P d n A = unforgeGame P d n (traceToUnforgeForger P d n A) := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  rw [unforgeGame_eq_of_proj P d n (traceToUnforgeForger P d n A)
    (fun pks (xₜ, xStar, c) => A.stage1 pks xₜ (xStar • P.G₁.generator d) c)
    (fun r => r.1.forge) (fun _ _ => rfl)]
  unfold traceType1Game traceExecDist traceToUnforgeForger
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
  refine PMF.bind_congr_on_support _ _ _ fun x _ =>
    PMF.bind_congr_on_support _ _ _ fun xₜ _ =>
    PMF.bind_congr_on_support _ _ _ fun xStar _ =>
    PMF.bind_congr_on_support _ _ _ fun coins _ =>
    PMF.bind_congr_on_support _ _ _ fun H₂ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, st⟩, ⟨cache₁, log⟩⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨uStar, _⟩ _ => ?_
  have hdrop :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
        (A.stage2 st c).map fun resp =>
          traceType1Win P d ⟨x, xₜ, xStar, H₂, out, uStar, log, c, resp⟩) =
      PMF.pure (decide ((∃ j : Fin n, x j • P.G₁.generator d ∈ out.forge.agY ∧
          (j, out.forge.pseudonym, out.forge.msg) ∉ log) ∧
        verify P d out.forge.sig uStar (publicKeyAggregation P d H₂ out.forge.agY) = true)) := by
    simp only [traceType1Win, PMF.map, Function.comp_def]
    have h1 :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
          (A.stage2 st c).bind fun _ => PMF.pure (decide ((∃ j : Fin n,
            x j • P.G₁.generator d ∈ out.forge.agY ∧
            (j, out.forge.pseudonym, out.forge.msg) ∉ log) ∧
            verify P d out.forge.sig uStar
              (publicKeyAggregation P d H₂ out.forge.agY) = true))) =
        PMF.pure (decide ((∃ j : Fin n, x j • P.G₁.generator d ∈ out.forge.agY ∧
            (j, out.forge.pseudonym, out.forge.msg) ∉ log) ∧
            verify P d out.forge.sig uStar
              (publicKeyAggregation P d H₂ out.forge.agY) = true)) :=
      (PMF.bind_congr_on_support _ _ _ fun c _ => pmf_bind_const _ _).trans (pmf_bind_const _ _)
    convert h1
  simpa [Function.comp_def] using hdrop

/-- **Repaired Theorem 2 — Type-1 Concrete Bound** (§4, `main.tex:396`):
`ε_type1 ≤ n · Q₁ · (Q₂ / q + √(Q₂ · ε_coCDH))`. -/
theorem pplist_traceability_type1_concrete {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    (A : TraceAdversary P d M n) (hA : A.CallBounded q₁ q₂ ϱ) :
    (traceType1Advantage P d n A : ℝ) ≤
      (n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ) *
        (((q₂ + ϱ + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
          √(((q₂ + ϱ + 1 : ℕ) : ℝ) *
            (coCdhPMFAdvantage P d (traceCoCdhReduction P d A q₁ q₂ ϱ) : ℝ))) := by
  have heq : traceType1Advantage P d n A =
      unforgeAdvantage P d n (traceToUnforgeForger P d n A) :=
    unforgeAdvantage_eq_of_game_eq P d n _ _ (traceType1Game_eq_unforgeGame P d n A)
  rw [heq]
  exact pplist_unforgeability_concrete P d (traceToUnforgeForger P d n A)
    (traceToUnforgeForger_callBounded hA)

/-! ### Type-2 Reduction to `G₂`-DL via Rewinding (`Cslib.Probability.Rewinding`) -/

/-- Stage-1 simulation given a fixed target user public key `yStar : G₂`: generates all honest
station keys, trace key `xₜ`, and random oracles `(H₁, H₂)` honestly with zero abort, and outputs
`(xₜ, out, st)`. -/
@[expose]
noncomputable def traceStage1ForTarget {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (A : TraceAdversary P d M n) (yStar : P.G₁.Carrier d) :
    PMF (ZMod (P.G₀.order d) × TraceStage1Output P d M × A.State) := by
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  exact (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
    let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xₜ =>
      A.coins.bind fun coins =>
        (PMF.uniformOfFintype
            (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
          ((OracleComp.interpret (realUnforgeHandler P d x H₂)
              (A.stage1 pks xₜ yStar coins)).run ([], [])).map fun ((out, st), _) =>
            (xₜ, out, st)

/-- Explicit `G₂`-DL rewinding reduction (`main.tex:398`): run Stage 1 on challenge `yStar`, sample
two independent uniform challenges `c, c' ← ZMod q`, run Stage 2 on both, and apply the
2-special-soundness extractor of `userOwnershipSigma` to recover `x_{u*}`. -/
@[expose]
noncomputable def traceDlogReduction {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (A : TraceAdversary P d M n) (yStar : P.G₁.Carrier d) :
    PMF (ZMod (P.G₀.order d)) :=
  (traceStage1ForTarget P d n A yStar).bind fun (xₜ, out, st) =>
    let stmt := (xₜ • P.G₁.generator d, (out.forge.pseudonym.c₁, out.forge.pseudonym.c₂))
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c' =>
        (A.stage2 st c).bind fun r =>
          (A.stage2 st c').map fun r' =>
            (SigmaProtocol.linearExtract (negChallengeEmb (P.G₀.order d)) stmt out.commit
              c r c' r').2

/-- First-stage joint distribution `(xStar, xₜ, out, st)` for the rewinding lemma. -/
private noncomputable def traceRewindFirst {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    PMF (ZMod (P.G₀.order d) × ZMod (P.G₀.order d) × TraceStage1Output P d M × A.State) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun xStar =>
    (traceStage1ForTarget P d n A (xStar • P.G₁.generator d)).map fun r => (xStar, r)

/-- Decidable check that pseudonym decrypts to `xStar • g₂` and `User-Ownership-Verify` accepts. -/
private noncomputable def traceDecryptAccepts {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (xStar xₜ : ZMod (P.G₀.order d)) (out : TraceStage1Output P d M)
    (c : ZMod (P.G₀.order d)) (resp : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) : Bool := by
  classical
  exact decide (out.forge.pseudonym.c₂ - xₜ • out.forge.pseudonym.c₁ = xStar • P.G₁.generator d ∧
    (userOwnershipSigma P d).Accepts
      (xₜ • P.G₁.generator d, (out.forge.pseudonym.c₁, out.forge.pseudonym.c₂))
      out.commit c resp)

/-- Acceptance predicate for the rewinding lemma: pseudonym decrypts to `xStar • g₂` and
`User-Ownership-Verify` accepts. -/
private noncomputable def traceRewindOk {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n : ℕ} {A : TraceAdversary P d M n}
    (s : ZMod (P.G₀.order d) × ZMod (P.G₀.order d) × TraceStage1Output P d M × A.State)
    (c : ZMod (P.G₀.order d)) (resp : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) : Bool :=
  traceDecryptAccepts P d s.1 s.2.1 s.2.2.1 c resp

/-- One-run rewinding success dominates `traceType2Game`. -/
private theorem traceType2Game_le_rewindingOnce {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    traceType2Game P d n A true ≤
      Rewinding.once (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  have honce_eq :
      Rewinding.once (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) =
      (traceExecDist P d n A).map fun e =>
        traceDecryptAccepts P d e.targetUserKey e.traceKey e.out e.challenge e.response := by
    unfold Rewinding.once traceRewindFirst traceStage1ForTarget traceExecDist traceRewindOk
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind, PMF.map_comp]
    -- Commute `xStar` inside `(x, xₜ)` on LHS to match `traceExecDist`.
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun xₜ _ =>
      PMF.bind_congr_on_support _ _ _ fun xStar _ =>
      PMF.bind_congr_on_support _ _ _ fun coins _ =>
      PMF.bind_congr_on_support _ _ _ fun H₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, st⟩, ⟨cache₁, log⟩⟩ _ => ?_
    simp only [Function.comp_def, PMF.map]
    exact (pmf_bind_const _ _).symm
  rw [honce_eq]
  unfold traceType2Game
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun e => ?_
  by_cases h2 : traceType2Win P d e = true
  · have hok :
        traceDecryptAccepts P d e.targetUserKey e.traceKey e.out e.challenge e.response = true := by
      unfold traceType2Win at h2
      unfold traceDecryptAccepts
      rw [decide_eq_true_eq] at h2 ⊢
      exact ⟨((trace_eq_some_iff P d _ _ _ _ _ _).mp h2.1).2, h2.2⟩
    simp [h2, hok]
  · simp [h2]

/-- Two-run rewinding success with distinct challenges implies `traceDlogReduction` solves `G₂`-DL
by 2-special soundness of `userOwnershipSigma` and `trace_of_ownership_relation`. -/
private theorem rewindingTwice_le_dlPMFGame {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    Rewinding.twice (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true ≤
      dlPMFGame P d (traceDlogReduction P d n A) true := by
  unfold Rewinding.twice traceRewindFirst
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine bind_le_dlPMFGame_true P d (traceDlogReduction P d n A) _ fun xStar => ?_
  unfold traceDlogReduction
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨xₜ, out, st⟩ _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun c _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun c' _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
  let stmt := (xₜ • P.G₁.generator d, (out.forge.pseudonym.c₁, out.forge.pseudonym.c₂))
  change ((A.stage2 st c').map fun r' =>
      traceRewindOk P d (A := A) (xStar, xₜ, out, st) c r &&
        traceRewindOk P d (A := A) (xStar, xₜ, out, st) c' r' && (c != c')) true ≤
    ((A.stage2 st c').map fun r' =>
      decide ((SigmaProtocol.linearExtract (negChallengeEmb (P.G₀.order d)) stmt out.commit
        c r c' r').2 = xStar)) true
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun r' => ?_
  by_cases hgood : (traceRewindOk P d (A := A) (xStar, xₜ, out, st) c r &&
      traceRewindOk P d (A := A) (xStar, xₜ, out, st) c' r' && (c != c')) = true
  · simp only [Bool.and_eq_true, bne_iff_ne] at hgood
    obtain ⟨⟨h1, h2⟩, hne⟩ := hgood
    unfold traceRewindOk traceDecryptAccepts at h1 h2
    rw [decide_eq_true_eq] at h1 h2
    set w := SigmaProtocol.linearExtract (negChallengeEmb (P.G₀.order d)) stmt out.commit c r c' r'
    have hrel := userOwnershipSigma_specialSoundness P d stmt out.commit c r c' r' hne h1.2 h2.2
    have htrace := trace_of_ownership_relation P d xₜ w.1 w.2 out.forge.pseudonym hrel.1 hrel.2
    have hpk_eq : w.2 • P.G₁.generator d = xStar • P.G₁.generator d :=
      htrace.symm.trans h1.1
    have hx_eq : w.2 = xStar :=
      P.G₁.toFamily.smul_generator_injective d hpk_eq
    simp only [w, hx_eq, decide_true, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact zero_le
  · simp [hgood]

/-- **Repaired Theorem 2 — Type-2 Concrete Upper Bound** (§4, `main.tex:398`):
`ε_type2 ≤ 1 / q + √ε_DL`. -/
theorem pplist_traceability_type2_concrete {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    (traceType2Advantage P d n A : ℝ) ≤
      1 / (P.G₀.order d : ℝ) + √(dlPMFAdvantage P d (traceDlogReduction P d n A) : ℝ) := by
  have h1 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (traceType2Game_le_rewindingOnce P d n A)
  have hrew := Rewinding.le_inv_add_sqrt_twice (traceRewindFirst P d n A)
    (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A))
  simp only [ZMod.card] at hrew
  have h2 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (rewindingTwice_le_dlPMFGame P d n A)
  have hsqrt :
      √(Rewinding.twice (traceRewindFirst P d n A)
          (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
          (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true).toReal ≤
        √(dlPMFAdvantage P d (traceDlogReduction P d n A) : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [dlPMFAdvantage_coe]
    exact h2
  have h1' : (traceType2Advantage P d n A : ℝ) ≤
      (Rewinding.once (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true).toReal := by
    simpa only [traceType2Advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using h1
  exact h1'.trans (hrew.trans (add_le_add le_rfl hsqrt))

/-- **Repaired Theorem 2 — Type-2 Quadratic `G₂`-DL Lower Bound** (§4, `main.tex:398`):
`ε_type2² - ε_type2 / q ≤ ε_DL`. -/
theorem pplist_traceability_type2_dl_lower {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) (A : TraceAdversary P d M n) :
    (traceType2Advantage P d n A : ℝ) ^ 2 -
        (traceType2Advantage P d n A : ℝ) / (P.G₀.order d : ℝ) ≤
      (dlPMFAdvantage P d (traceDlogReduction P d n A) : ℝ) := by
  have hq_pos : (0 : ℝ) < P.G₀.order d := Nat.cast_pos.mpr (P.G₀.prime_order d).pos
  set ε := (traceType2Advantage P d n A : ℝ)
  set δ := (dlPMFAdvantage P d (traceDlogReduction P d n A) : ℝ)
  have hε0 : 0 ≤ ε := NNReal.coe_nonneg _
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  by_cases hle : ε ≤ 1 / (P.G₀.order d : ℝ)
  · have hsub : ε ^ 2 - ε / (P.G₀.order d : ℝ) ≤ 0 := by
      have : ε ^ 2 ≤ ε * (1 / (P.G₀.order d : ℝ)) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hle hε0
      linarith [show ε * (1 / (P.G₀.order d : ℝ)) = ε / (P.G₀.order d : ℝ) by ring]
    exact hsub.trans hδ0
  · push Not at hle
    have h1 : ε ≤ (Rewinding.once (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true).toReal := by
      simpa only [ε, traceType2Advantage, Game.succProbability,
          ENNReal.coe_toNNReal_eq_toReal] using
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (traceType2Game_le_rewindingOnce P d n A)
    set p := (Rewinding.once (traceRewindFirst P d n A)
      (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true).toReal
    have hrew := Rewinding.sq_sub_le_twice (traceRewindFirst P d n A)
      (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A))
    simp only [ZMod.card] at hrew
    have h2 : (Rewinding.twice (traceRewindFirst P d n A)
        (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (fun s c => A.stage2 s.2.2.2 c) (traceRewindOk P d (A := A)) true).toReal ≤ δ := by
      rw [show δ = (dlPMFGame P d (traceDlogReduction P d n A) true).toReal from
        dlPMFAdvantage_coe P d _]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (rewindingTwice_le_dlPMFGame P d n A)
    have hmono : ε ^ 2 - ε / (P.G₀.order d : ℝ) ≤ p ^ 2 - p / (P.G₀.order d : ℝ) := by
      have hfac : (p ^ 2 - p / (P.G₀.order d : ℝ)) - (ε ^ 2 - ε / (P.G₀.order d : ℝ)) =
          (p - ε) * (p + ε - 1 / (P.G₀.order d : ℝ)) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ p + ε - 1 / (P.G₀.order d : ℝ))]
    exact hmono.trans (hrew.trans h2)

/-! ### Repaired Theorem 2: Combined Concrete & Asymptotic Traceability (§4, `main.tex:351-400`) -/

/-- **Repaired Theorem 2 (Concrete Upper Bound)** (§4, `main.tex:351-400`):
For any call-bounded traceability adversary `A` making at most `(q₁, q₂, ϱ)` queries against
`n ≥ 1` honest stations over pairing parameters `d` of prime order `q = P.G₀.order d`:
`ε_trace ≤ n · Q₁ · (Q₂ / q + √(Q₂ · ε_coCDH)) + (1 / q + √ε_DL)`. -/
theorem pplist_traceability_concrete {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    (A : TraceAdversary P d M n) (hA : A.CallBounded q₁ q₂ ϱ) :
    (traceabilityAdvantage P d n A : ℝ) ≤
      (n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ) *
          (((q₂ + ϱ + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
            √(((q₂ + ϱ + 1 : ℕ) : ℝ) *
              (coCdhPMFAdvantage P d (traceCoCdhReduction P d A q₁ q₂ ϱ) : ℝ))) +
        (1 / (P.G₀.order d : ℝ) +
          √(dlPMFAdvantage P d (traceDlogReduction P d n A) : ℝ)) := by
  have hunion : (traceabilityAdvantage P d n A : ℝ) ≤
      (traceType1Advantage P d n A : ℝ) + (traceType2Advantage P d n A : ℝ) := by
    exact_mod_cast traceabilityAdvantage_le_add P d n A
  exact hunion.trans (add_le_add
    (pplist_traceability_type1_concrete P d A hA)
    (pplist_traceability_type2_concrete P d n A))

/-- **Repaired Theorem 2 (Asymptotic Traceability)** (§4, `main.tex:351-400`):
If `n, q₁, q₂, ϱ` are polynomially bounded, `q⁻¹` is negligible, and both the co-CDH reduction
advantage and the `G₂`-DL rewinding reduction advantage are negligible, then
`traceabilityAdvantage` is negligible. -/
theorem pplist_traceability_asymptotic {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (desc : ℕ → P.G₀.Desc)
    (n q₁ q₂ ϱ : ℕ → ℕ) [∀ l, NeZero (n l)]
    (A : ∀ l, TraceAdversary P (desc l) M (n l))
    (hA : ∀ l, (A l).CallBounded (q₁ l) (q₂ l) (ϱ l))
    (hn : PolynomiallyBounded n) (hq₁ : PolynomiallyBounded q₁)
    (hq₂ : PolynomiallyBounded q₂) (hϱ : PolynomiallyBounded ϱ)
    (hord : Negligible fun l => ((P.G₀.order (desc l) : ℝ≥0))⁻¹)
    (hcdh : Negligible fun l =>
      coCdhPMFAdvantage P (desc l) (traceCoCdhReduction P (desc l) (A l) (q₁ l) (q₂ l) (ϱ l)))
    (hdl : Negligible fun l =>
      dlPMFAdvantage P (desc l) (traceDlogReduction P (desc l) (n l) (A l))) :
    Negligible fun l => traceabilityAdvantage P (desc l) (n l) (A l) := by
  have ht1 : Negligible fun l => traceType1Advantage P (desc l) (n l) (A l) := by
    have hfun : (fun l => traceType1Advantage P (desc l) (n l) (A l)) =
        fun l => unforgeAdvantage P (desc l) (n l) (traceToUnforgeForger P (desc l) (n l) (A l)) :=
      funext fun l =>
        unforgeAdvantage_eq_of_game_eq P (desc l) (n l) _ _
          (traceType1Game_eq_unforgeGame P (desc l) (n l) (A l))
    rw [hfun]
    exact pplist_unforgeability_asymptotic P desc n q₁ q₂ ϱ
      (fun l => traceToUnforgeForger P (desc l) (n l) (A l))
      (fun l => traceToUnforgeForger_callBounded (hA l)) hn hq₁ hq₂ hϱ hord hcdh
  have ht2 : Negligible fun l => traceType2Advantage P (desc l) (n l) (A l) := by
    have hbound : Negligible fun l =>
        ((P.G₀.order (desc l) : ℝ≥0))⁻¹ +
          NNReal.sqrt (dlPMFAdvantage P (desc l) (traceDlogReduction P (desc l) (n l) (A l))) :=
      hord.add hdl.sqrt
    refine negligible_of_le hbound fun l => ?_
    rw [← NNReal.coe_le_coe]
    have hsqrt_coe : ∀ r : ℝ≥0, ((NNReal.sqrt r : ℝ≥0) : ℝ) = √(r : ℝ) := fun r => by
      rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt r)), ← NNReal.coe_pow, NNReal.sq_sqrt]
    simpa only [NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast, hsqrt_coe, one_div] using
      pplist_traceability_type2_concrete P (desc l) (n l) (A l)
  exact negligible_of_le (ht1.add ht2) fun l => traceabilityAdvantage_le_add P (desc l) (n l) (A l)

end Papers.arxiv_2109_05216
