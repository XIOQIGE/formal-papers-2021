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

public import Papers.arxiv_2109_05216.Defs
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.Forking
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# PPLIST Multi-Signature Unforgeability Core Infrastructure (Section 2.4.1 & Theorem 1)

This module defines the multi-station random-oracle unforgeability game (§2.4.1,
`main.tex:214-234`), the deduplicating indexed oracle compiler, the Bellare–Neven General Forking
Lemma reduction `coCdhForkProgram` / `unforgeCoCdhReduction`, and the fork-soundness bound
`fork_le_coCdhPMFAdvantage` feeding `Unforgeability.lean`.

## Main definitions

* `Papers.arxiv_2109_05216.UnforgeQuery`, `Papers.arxiv_2109_05216.UnforgeSpec`: oracle
  interface for `H₁`, `H₂`, and `Sign` queries.
* `Papers.arxiv_2109_05216.ForgeOutput`, `Papers.arxiv_2109_05216.UnforgeForger`,
  `Papers.arxiv_2109_05216.UnforgeForger.CallBounded`: forger model and query bounds.
* `Papers.arxiv_2109_05216.unforgeGame`, `Papers.arxiv_2109_05216.unforgeAdvantage`,
  `Papers.arxiv_2109_05216.unforgeGameFreshMsg`,
  `Papers.arxiv_2109_05216.unforgeAdvantageFreshMsg`: repaired unforgeability game and
  message-freshness variant.
* `Papers.arxiv_2109_05216.UnforgeForkSeed`, `Papers.arxiv_2109_05216.ForkPayload`,
  `Papers.arxiv_2109_05216.coCdhForkProgram`, `Papers.arxiv_2109_05216.unforgeCoCdhReduction`:
  forking-lemma co-CDH reduction.

## Main results

* `Papers.arxiv_2109_05216.unforgeAdvantageFreshMsg_le`: message-freshness advantage is bounded
  by `unforgeAdvantage`.
* `Papers.arxiv_2109_05216.isQueryBounded_coCdhForkProgram`: `coCdhForkProgram` makes at most
  `q₂ + ϱ + 1` queries to the forked `H₂^{=j*}` oracle.
* `Papers.arxiv_2109_05216.fork_le_coCdhPMFAdvantage`: every successful fork recovers the exact
  co-CDH solution `(α * β) • g₁`.

## Implementation notes

Cross-module semantic API lemmas for the forked random-oracle helpers (including
`combineH₂_self`, `combineH₂_of_ne`, `forkedH₂Step_self`, and `forkedH₂Step_of_ne`) keep
`Unforgeability.lean` encapsulated without unfolding definitions across module boundaries.
-/

public section

namespace Papers.arxiv_2109_05216

open Cslib Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### Multi-Station Unforgeability Oracle Specification and Forger (§2.4.1) -/

/-- Oracle queries available to a PPLIST unforgeability forger (§2.4.1, `main.tex:214-226`):
random oracle `H₁`, random oracle `H₂`, and single-station `Sign` queries for honest stations
`0, …, n - 1`. -/
inductive UnforgeQuery (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) where
  /-- Random oracle `H₁(C₁ ‖ C₂ ‖ m) ∈ G₁`. -/
  | h₁ (ps : Pseudonym P d) (m : M)
  /-- Random oracle `H₂(Y ‖ AgY) ∈ ZMod q`. -/
  | h₂ (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d))
  /-- Single-station signature query for honest station `station` on `(agY, ps, m)`. -/
  | sign (station : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M)

/-- Response types of `UnforgeQuery`. -/
abbrev UnforgeSpec (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) :
    OracleSpec (UnforgeQuery P d M n)
  | .h₁ _ _ => P.G₀.Carrier d
  | .h₂ _ _ => ZMod (P.G₀.order d)
  | .sign _ _ _ _ => P.G₀.Carrier d

/-- Candidate forgery output by a PPLIST unforgeability forger (§2.4.1, `main.tex:226`). -/
@[ext]
structure ForgeOutput (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) where
  /-- Forged aggregate signature `σ' ∈ G₁`. -/
  sig : P.G₀.Carrier d
  /-- Pseudonym `(C₁, C₂)`. -/
  pseudonym : Pseudonym P d
  /-- Product information `m'`. -/
  msg : M
  /-- Selected station public key set `AgY`. -/
  agY : Finset (P.G₁.Carrier d)

/-- A PPLIST unforgeability forger with explicit random coins and oracle access to `H₁`, `H₂`, and
`Sign` for `n` honest stations. -/
structure UnforgeForger (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) where
  /-- Internal coin space. -/
  Coins : Type
  /-- Distribution over internal coins. -/
  coins : PMF Coins
  /-- Oracle program receiving the `n` honest station public keys and internal coins. -/
  forge : (Fin n → P.G₁.Carrier d) → Coins →
    OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M)

/-- Cost indicator counting `H₁` queries. -/
@[expose]
def h₁Cost (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) :
    UnforgeQuery P d M n → ℕ
  | .h₁ _ _ => 1
  | _ => 0

/-- Cost indicator counting `H₂` queries. -/
@[expose]
def h₂Cost (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) :
    UnforgeQuery P d M n → ℕ
  | .h₂ _ _ => 1
  | _ => 0

/-- Cost indicator counting `Sign` queries. -/
@[expose]
def signCost (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) :
    UnforgeQuery P d M n → ℕ
  | .sign _ _ _ _ => 1
  | _ => 0

/-- `h₁Cost` on an `H₁` query is `1`. -/
@[simp] theorem h₁Cost_h₁ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (ps : Pseudonym P d) (m : M) : h₁Cost P d M n (.h₁ ps m) = 1 := rfl

/-- `h₁Cost` on an `H₂` query is `0`. -/
@[simp] theorem h₁Cost_h₂ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d)) : h₁Cost P d M n (.h₂ y agY) = 0 := rfl

/-- `h₁Cost` on a `Sign` query is `0`. -/
@[simp] theorem h₁Cost_sign {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (i : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M) :
    h₁Cost P d M n (.sign i agY ps m) = 0 := rfl

/-- `h₂Cost` on an `H₁` query is `0`. -/
@[simp] theorem h₂Cost_h₁ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (ps : Pseudonym P d) (m : M) : h₂Cost P d M n (.h₁ ps m) = 0 := rfl

/-- `h₂Cost` on an `H₂` query is `1`. -/
@[simp] theorem h₂Cost_h₂ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d)) : h₂Cost P d M n (.h₂ y agY) = 1 := rfl

/-- `h₂Cost` on a `Sign` query is `0`. -/
@[simp] theorem h₂Cost_sign {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (i : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M) :
    h₂Cost P d M n (.sign i agY ps m) = 0 := rfl

/-- `signCost` on an `H₁` query is `0`. -/
@[simp] theorem signCost_h₁ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (ps : Pseudonym P d) (m : M) : signCost P d M n (.h₁ ps m) = 0 := rfl

/-- `signCost` on an `H₂` query is `0`. -/
@[simp] theorem signCost_h₂ {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d)) : signCost P d M n (.h₂ y agY) = 0 := rfl

/-- `signCost` on a `Sign` query is `1`. -/
@[simp] theorem signCost_sign {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ)
    (i : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M) :
    signCost P d M n (.sign i agY ps m) = 1 := rfl

/-- Query bounds `(q₁, q₂, ϱ)` on a PPLIST unforgeability forger: at most `q₁` direct `H₁` queries,
`q₂` direct `H₂` queries, and `ϱ` signing queries. -/
structure UnforgeForger.CallBounded {P : PairingGroupFamily} {d : P.G₀.Desc} {M : Type} {n : ℕ}
    (F : UnforgeForger P d M n) (q₁ q₂ ϱ : ℕ) : Prop where
  /-- Direct `H₁` query bound. -/
  h₁_bounded : ∀ pks coins, (F.forge pks coins).IsCostBounded (h₁Cost P d M n) q₁
  /-- Direct `H₂` query bound. -/
  h₂_bounded : ∀ pks coins, (F.forge pks coins).IsCostBounded (h₂Cost P d M n) q₂
  /-- Signing query bound. -/
  sign_bounded : ∀ pks coins, (F.forge pks coins).IsCostBounded (signCost P d M n) ϱ

/-! ### Repaired Unforgeability Game (§2.4.1, Definition 3) -/

/-- Real-world lazy `H₁` + eager `H₂` handler for `UnforgeSpec`, recording all `(station, ps, m)`
signing queries in `signedLog`. -/
@[expose]
noncomputable def realUnforgeHandler {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d)) :
    (q : UnforgeQuery P d M n) →
      StateT (List ((Pseudonym P d × M) × P.G₀.Carrier d) × List (Fin n × Pseudonym P d × M))
        PMF (UnforgeSpec P d M n q)
  | .h₁ ps m => fun (cache₁, log) => by
      let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
      exact (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) (ps, m) cache₁).map
        fun (u, cache₁') => (u, (cache₁', log))
  | .h₂ y agY => fun st => PMF.pure (H₂ (y, agY), st)
  | .sign i agY ps m => fun (cache₁, log) => by
      let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
      exact (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) (ps, m) cache₁).map
        fun (u, cache₁') =>
          let h := H₂ (x i • P.G₁.generator d, agY)
          ((h * x i) • u, (cache₁', (i, ps, m) :: log))

/-- Evaluation of `realUnforgeHandler` on a `Sign` query. -/
theorem realUnforgeHandler_sign {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {n : ℕ} (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (i : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M)
    (cache₁ : List ((Pseudonym P d × M) × P.G₀.Carrier d))
    (log : List (Fin n × Pseudonym P d × M)) :
    let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
    (realUnforgeHandler P d x H₂ (.sign i agY ps m)).run (cache₁, log) =
      (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) (ps, m) cache₁).map
        fun (u, cache₁') =>
          ((H₂ (x i • P.G₁.generator d, agY) * x i) • u, (cache₁', (i, ps, m) :: log)) := rfl

/-- Repaired PPLIST unforgeability game (§2.4.1, Definition 3, `main.tex:214-234`) with
`YA' = Public-Key-Aggregation(H₂, AgY')`: the forger wins iff it outputs `(σ', ps', m', AgY')`
containing an honest station `j` for which `(j, ps', m')` was never queried to `Sign`, and `verify`
accepts against `H₁(ps', m')` and `YA'`. -/
@[expose]
noncomputable def unforgeGame {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    (n : ℕ) (F : UnforgeForger P d M n) : Game := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  exact
    (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
      let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
      F.coins.bind fun coins =>
        (PMF.uniformOfFintype
            (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
          ((OracleComp.interpret (realUnforgeHandler P d x H₂)
              (F.forge pks coins)).run ([], [])).bind fun (out, (cache₁, log)) =>
            (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
                (out.pseudonym, out.msg) cache₁).map fun (uStar, _) =>
              let ya := publicKeyAggregation P d H₂ out.agY
              decide ((∃ j : Fin n, pks j ∈ out.agY ∧ (j, out.pseudonym, out.msg) ∉ log) ∧
                verify P d out.sig uStar ya = true)

/-- Advantage of `F` in the repaired PPLIST unforgeability game. -/
@[expose]
noncomputable def unforgeAdvantage {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) : ℝ≥0 :=
  Game.succProbability (unforgeGame P d n F)

/-- Real-valued characterization of `unforgeAdvantage`. -/
theorem unforgeAdvantage_coe {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) :
    (unforgeAdvantage P d n F : ℝ) = (unforgeGame P d n F true).toReal := by
  simp only [unforgeAdvantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]

/-- Congruence for `unforgeAdvantage` from game equality. -/
theorem unforgeAdvantage_eq_of_game_eq {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) (G : Game)
    (h : G = unforgeGame P d n F) :
    Game.succProbability G = unforgeAdvantage P d n F := by
  rw [h, unforgeAdvantage]

/-- Expansion of `unforgeGame` when `F.coins` is a mapped distribution and `F.forge` projects a
larger computation `prog`. -/
theorem unforgeGame_eq_of_proj {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    (n : ℕ) (F : UnforgeForger P d M n) {α : Type}
    (prog : (Fin n → P.G₁.Carrier d) → F.Coins → OracleComp (UnforgeSpec P d M n) α)
    (proj : α → ForgeOutput P d M)
    (hforge : ∀ pks c, F.forge pks c = (prog pks c >>= fun a => pure (proj a))) :
    let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
    let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
    unforgeGame P d n F =
      (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
        let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
        F.coins.bind fun coins =>
          (PMF.uniformOfFintype
              (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
            ((OracleComp.interpret (realUnforgeHandler P d x H₂)
                (prog pks coins)).run ([], [])).bind fun (a, (cache₁, log)) =>
              (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
                  ((proj a).pseudonym, (proj a).msg) cache₁).map fun (uStar, _) =>
                let ya := publicKeyAggregation P d H₂ (proj a).agY
                decide ((∃ j : Fin n, pks j ∈ (proj a).agY ∧
                    (j, (proj a).pseudonym, (proj a).msg) ∉ log) ∧
                  verify P d (proj a).sig uStar ya = true) := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  unfold unforgeGame
  refine PMF.bind_congr_on_support _ _ _ fun x _ =>
    PMF.bind_congr_on_support _ _ _ fun coins _ =>
    PMF.bind_congr_on_support _ _ _ fun H₂ _ => ?_
  rw [hforge]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

/-- Message-freshness variant of `unforgeGame` matching `main.tex:226` ("$\mathcal{F}$ has not
conducted signature query on the message $m'$"). -/
@[expose]
noncomputable def unforgeGameFreshMsg {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) : Game := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  exact
    (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
      let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
      F.coins.bind fun coins =>
        (PMF.uniformOfFintype
            (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
          ((OracleComp.interpret (realUnforgeHandler P d x H₂)
              (F.forge pks coins)).run ([], [])).bind fun (out, (cache₁, log)) =>
            (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
                (out.pseudonym, out.msg) cache₁).map fun (uStar, _) =>
              let ya := publicKeyAggregation P d H₂ out.agY
              decide ((∃ j : Fin n, pks j ∈ out.agY) ∧
                (∀ e ∈ log, e.2.2 ≠ out.msg) ∧
                verify P d out.sig uStar ya = true)

/-- Advantage of `F` in `unforgeGameFreshMsg`. -/
@[expose]
noncomputable def unforgeAdvantageFreshMsg {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) : ℝ≥0 :=
  Game.succProbability (unforgeGameFreshMsg P d n F)

/-- Message-freshness unforgeability advantage is bounded above by `unforgeAdvantage`. -/
theorem unforgeAdvantageFreshMsg_le {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) (F : UnforgeForger P d M n) :
    unforgeAdvantageFreshMsg P d n F ≤ unforgeAdvantage P d n F := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  unfold unforgeGameFreshMsg unforgeGame
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun x _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun coins _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun H₂ _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨out, cache₁, log⟩ _ => ?_
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun res => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have h1' := h1.symm
    simp only [decide_eq_true_eq] at h1'
    obtain ⟨⟨j, hj⟩, hfresh, hver⟩ := h1'
    exact (decide_eq_true ⟨⟨j, hj, fun hmem => hfresh _ hmem rfl⟩, hver⟩).symm
  · exact zero_le
  · exact le_rfl

/-! ### Uniformity Resampling Lemmas -/

/-- Resampling one coordinate `j` of a uniform function `ι → α` preserves uniformity. -/
theorem uniformOfFintype_bind_update {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (j : ι) :
    ((PMF.uniformOfFintype (ι → α)).bind fun f =>
        (PMF.uniformOfFintype α).map fun a => Function.update f j a) =
      PMF.uniformOfFintype (ι → α) := by
  let e : ((ι → α) × α) ≃ ((ι → α) × α) :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun ⟨f, a⟩ => by
        apply Prod.ext
        · funext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi]
        · simp
      right_inv := fun ⟨f, a⟩ => by
        apply Prod.ext
        · funext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi]
        · simp }
  exact Probability.PMF.uniformOfFintype_bind_map_fst_equiv e

/-- Combine `H₂Other` (off `a₀`) and `H₂Target` (at `a₀`) into a single `A × B → C` map. -/
@[expose]
def combineH₂ {A B C : Type*} [DecidableEq A] (a₀ : A)
    (other : A × B → C) (target : B → C) : A × B → C :=
  fun p => if p.1 = a₀ then target p.2 else other p

/-- Evaluation of `combineH₂` on the target slice `a₀`. -/
@[simp] theorem combineH₂_self {A B C : Type*} [DecidableEq A] (a₀ : A)
    (other : A × B → C) (target : B → C) (b : B) :
    combineH₂ a₀ other target (a₀, b) = target b := by
  simp [combineH₂]

/-- Evaluation of `combineH₂` away from the target slice `a₀`. -/
theorem combineH₂_of_ne {A B C : Type*} [DecidableEq A] {a a₀ : A} (h : a ≠ a₀)
    (other : A × B → C) (target : B → C) (b : B) :
    combineH₂ a₀ other target (a, b) = other (a, b) := by
  simp [combineH₂, h]

/-- Combining independent uniform `other : A × B → C` and `target : B → C` along slice `a₀` gives
a uniform function `A × B → C`. -/
theorem uniformOfFintype_combineH₂ {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [Nonempty C] (a₀ : A) :
    ((PMF.uniformOfFintype (A × B → C)).bind fun other =>
        (PMF.uniformOfFintype (B → C)).map fun target => combineH₂ a₀ other target) =
      PMF.uniformOfFintype (A × B → C) := by
  let e : ((A × B → C) × (B → C)) ≃ ((A × B → C) × (B → C)) :=
    { toFun := fun p => (combineH₂ a₀ p.1 p.2, fun b => p.1 (a₀, b))
      invFun := fun p => (combineH₂ a₀ p.1 p.2, fun b => p.1 (a₀, b))
      left_inv := fun ⟨other, target⟩ => by
        apply Prod.ext
        · funext ⟨a, b⟩
          by_cases ha : a = a₀
          · subst ha; simp [combineH₂]
          · simp [combineH₂, ha]
        · funext b; simp [combineH₂]
      right_inv := fun ⟨other, target⟩ => by
        apply Prod.ext
        · funext ⟨a, b⟩
          by_cases ha : a = a₀
          · subst ha; simp [combineH₂]
          · simp [combineH₂, ha]
        · funext b; simp [combineH₂] }
  exact Probability.PMF.uniformOfFintype_bind_map_fst_equiv e

/-! ### Deduplicating Indexed Cache Compiler for `OracleComp` -/

/-- Cached `OracleComp` query: on a cache hit returns `(idx, v)` with zero underlying oracle calls;
on a cache miss queries the underlying oracle once, assigns `idx = cache.length`, and records it.
-/
@[expose]
def dedupQuery {Key Val : Type} [DecidableEq Key] (k : Key) :
    StateT (List (Key × (ℕ × Val))) (OracleComp (fun _ : Key => Val)) (ℕ × Val) :=
  fun cache =>
    match cache.lookup k with
    | some p => pure (p, cache)
    | none => do
      let v ← OracleComp.query k
      let idx := cache.length
      return ((idx, v), (k, (idx, v)) :: cache)

/-- `dedupQuery` on a cache hit returns the cached `(idx, v)` without querying the oracle. -/
theorem dedupQuery_of_lookup_some {Key Val : Type} [DecidableEq Key] {k : Key}
    {cache : List (Key × (ℕ × Val))} {p : ℕ × Val} (h : cache.lookup k = some p) :
    dedupQuery k cache = pure (p, cache) := by
  simp [dedupQuery, h]

/-- `dedupQuery` on a cache miss queries the oracle once and records `(k, (cache.length, v))`. -/
theorem dedupQuery_of_lookup_none {Key Val : Type} [DecidableEq Key] {k : Key}
    {cache : List (Key × (ℕ × Val))} (h : cache.lookup k = none) :
    dedupQuery k cache =
      (OracleComp.query (spec := fun _ : Key => Val) k >>= fun v =>
        pure ((cache.length, v), (k, (cache.length, v)) :: cache)) := by
  simp [dedupQuery, h]

/-- Invariant linking a deduplicated cache to the list of fresh oracle queries and answers. -/
@[expose]
def DedupCacheInv {Key Val : Type}
    (default : Val) (answers : List Val) (cache : List (Key × (ℕ × Val)))
    (queries : List Key) : Prop :=
  cache.length = queries.length ∧
    (cache.map Prod.fst).Nodup ∧
    ∀ k idx v, (k, (idx, v)) ∈ cache →
      idx < queries.length ∧ queries[idx]? = some k ∧ v = answers.getD idx default

/-- Under `Nodup` on keys, list lookup is equivalent to list membership. -/
theorem list_lookup_eq_some_iff_of_nodup {α β : Type*} [DecidableEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) (k : α) (p : β) :
    l.lookup k = some p ↔ (k, p) ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [List.lookup]
    rw [List.mem_cons]
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hp; exact Or.inl hp.symm
      · rintro (rfl | hmem)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(k, p), hmem, rfl⟩) hnd.1
    · simp only [beq_eq_false_iff_ne.mpr hk, Prod.mk.injEq, hk, false_and, false_or]
      exact ih hnd.2

/-- Under `DedupCacheInv`, list lookup is equivalent to list membership. -/
theorem dedupCacheInv_lookup_iff {Key Val : Type} [DecidableEq Key]
    {default : Val} {answers : List Val} {cache : List (Key × (ℕ × Val))} {queries : List Key}
    (hinv : DedupCacheInv default answers cache queries) (k : Key) (p : ℕ × Val) :
    cache.lookup k = some p ↔ (k, p) ∈ cache :=
  list_lookup_eq_some_iff_of_nodup hinv.2.1 k p

/-- Running `dedupQuery` under `runWithAnswers` preserves `DedupCacheInv`. -/
theorem runWithAnswers_dedupQuery {Key Val : Type} [DecidableEq Key]
    (default : Val) (answers : List Val) (k : Key)
    (cache : List (Key × (ℕ × Val))) (queries : List Key)
    (hinv : DedupCacheInv default answers cache queries) :
    let res := runWithAnswers default (dedupQuery k cache) (answers.drop queries.length)
    DedupCacheInv default answers res.1.2 (queries ++ res.2) ∧
      res.1.2.lookup k = some res.1.1 ∧
      (∀ k' p', cache.lookup k' = some p' → res.1.2.lookup k' = some p') ∧
      (res.2 = [] ∨ res.2 = [k]) := by
  dsimp only [dedupQuery]
  cases hlook : cache.lookup k with
  | some p =>
    rw [runWithAnswers_pure]
    exact ⟨by simpa only [List.append_nil] using hinv, hlook, fun _ _ h => h, Or.inl rfl⟩
  | none =>
    have hnotmem : k ∉ cache.map Prod.fst := by
      intro hmem
      obtain ⟨⟨k', p'⟩, hpair, rfl⟩ := List.mem_map.mp hmem
      have := (dedupCacheInv_lookup_iff hinv k' p').mpr hpair
      rw [hlook] at this
      cases this
    have hrun : runWithAnswers default
        (do
          let v ← OracleComp.query (spec := fun _ : Key => Val) k
          let idx := cache.length
          return ((idx, v), (k, (idx, v)) :: cache))
        (answers.drop queries.length) =
        (((cache.length, (answers.drop queries.length).headD default),
          (k, (cache.length, (answers.drop queries.length).headD default)) :: cache), [k]) := by
      rw [runWithAnswers_query_bind, runWithAnswers_pure]
    rw [hrun]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, Or.inr rfl⟩
    · simp [hinv.1]
    · simp [hnotmem, hinv.2.1]
    · intro k' idx' v' hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · rcases Prod.mk.inj heq with ⟨rfl, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        refine ⟨by simp [hinv.1], by simp [hinv.1], ?_⟩
        rw [hinv.1]
        by_cases hlt : queries.length < answers.length
        · rw [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            Nat.add_zero, List.getD_eq_getElem?_getD]
        · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt), List.headD_nil,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            Option.getD_none]
      · obtain ⟨hlt, hq, hv⟩ := hinv.2.2 k' idx' v' htail
        refine ⟨?_, ?_, hv⟩
        · simpa only [List.length_append, List.length_singleton] using Nat.lt_succ_of_lt hlt
        · rw [List.getElem?_append_left hlt, hq]
    · simp
    · intro k' p' hk'
      have hne : k' ≠ k := fun h => by rw [h, hlook] at hk'; cases hk'
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hk']

/-- Each `dedupQuery` issues at most `1` underlying oracle query. -/
theorem isQueryBounded_dedupQuery {Key Val : Type} [DecidableEq Key] (k : Key)
    (cache : List (Key × (ℕ × Val))) :
    (dedupQuery k cache).IsQueryBounded 1 := by
  dsimp only [dedupQuery]
  cases cache.lookup k with
  | some p => exact IsCostBounded.pure _ 1
  | none =>
    exact (IsCostBounded.query k).bind fun _ => IsCostBounded.pure _ 0

/-- Stripping query indices from a `dedupQuery` list commutes with `List.lookup`. -/
theorem list_lookup_map_snd_snd {α β γ : Type} [BEq α]
    (l : List (α × (β × γ))) (k : α) :
    (l.map fun e => (e.1, e.2.2)).lookup k = (l.lookup k).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.map_cons, List.lookup]
    cases (k == a)
    · exact ih
    · rfl

/-- Interpreting `dedupQuery` with uniform replies matches `memoize` after stripping indices. -/
theorem interpret_uniform_dedupQuery {Key Val : Type} [DecidableEq Key]
    [Fintype Val] [Nonempty Val] (k : Key) (cache : List (Key × (ℕ × Val))) :
    (OracleComp.interpret (fun _ : Key => PMF.uniformOfFintype Val) (dedupQuery k cache)).map
        (fun (p, c') => (p.2, c'.map fun e => (e.1, e.2.2))) =
      memoize (fun _ => PMF.uniformOfFintype Val) k (cache.map fun e => (e.1, e.2.2)) := by
  dsimp only [dedupQuery]
  have hlook := list_lookup_map_snd_snd cache k
  cases hc : cache.lookup k with
  | some p =>
    rw [hc] at hlook
    rw [memoize_of_some _ _ _ _ hlook]
    simp [interp_norm, pmf_norm]
  | none =>
    rw [hc] at hlook
    rw [memoize_of_none _ _ _ hlook]
    simp only [interp_norm, pmf_norm]
    rfl

/-! ### Stage 1: Presampling `H₁` into `Fin Q₁ → G₁` -/

/-- Handler compiling `UnforgeSpec` to a deduplicated `H₁` oracle with fixed station keys `x` and
fixed `H₂`. -/
@[expose]
def unforgeH₁Handler {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n : ℕ} (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d)) :
    (q : UnforgeQuery P d M n) →
      StateT (List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) ×
        List (Fin n × Pseudonym P d × M))
        (OracleComp (fun _ : Pseudonym P d × M => P.G₀.Carrier d)) (UnforgeSpec P d M n q)
  | .h₁ ps m => fun (cache₁, log) => do
      let (p, cache₁') ← dedupQuery (ps, m) cache₁
      return (p.2, (cache₁', log))
  | .h₂ y agY => fun st => pure (H₂ (y, agY), st)
  | .sign i agY ps m => fun (cache₁, log) => do
      let (p, cache₁') ← dedupQuery (ps, m) cache₁
      let h := H₂ (x i • P.G₁.generator d, agY)
      return ((h * x i) • p.2, (cache₁', (i, ps, m) :: log))

/-- Compile `F.forge pks coins` + final `H₁(out.pseudonym, out.msg)` lookup into an
`OracleComp (fun _ : Pseudonym P d × M => G₁)` with cached `H₁` queries and deterministic `H₂`. -/
@[expose]
def unforgeH₁Core {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n : ℕ} (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (prog : OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M)) :
    OracleComp (fun _ : Pseudonym P d × M => P.G₀.Carrier d)
      (ForgeOutput P d M × (ℕ × P.G₀.Carrier d) × List (Fin n × Pseudonym P d × M)) := do
  let (out, (cache₁, log)) ← (OracleComp.interpret (unforgeH₁Handler P d x H₂) prog).run ([], [])
  let (pStar, _) ← dedupQuery (out.pseudonym, out.msg) cache₁
  return (out, pStar, log)

/-- `runWithAnswers` decomposition of `unforgeH₁Core`. -/
theorem runWithAnswers_unforgeH₁Core {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {n : ℕ} (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (prog : OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M))
    (answers : List (P.G₀.Carrier d)) :
    let rMain := runWithAnswers (0 : P.G₀.Carrier d)
      ((OracleComp.interpret (unforgeH₁Handler P d x H₂) prog).run ([], [])) answers
    let rLast := runWithAnswers (0 : P.G₀.Carrier d)
      (dedupQuery (rMain.1.1.pseudonym, rMain.1.1.msg) rMain.1.2.1) (answers.drop rMain.2.length)
    (runWithAnswers (0 : P.G₀.Carrier d) (unforgeH₁Core P d x H₂ prog) answers).1 =
      (rMain.1.1, rLast.1.1, rMain.1.2.2) := by
  dsimp only [unforgeH₁Core]
  simp only [runWithAnswers_bind, runWithAnswers_pure]

/-- `unforgeH₁Core` issues at most `q₁ + ϱ + 1` underlying `H₁` queries. -/
theorem isQueryBounded_unforgeH₁Core {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    {prog : OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M)}
    {q₁ ϱ : ℕ} (hq₁ : prog.IsCostBounded (h₁Cost P d M n) q₁)
    (hϱ : prog.IsCostBounded (signCost P d M n) ϱ) :
    (unforgeH₁Core P d x H₂ prog).IsQueryBounded (q₁ + ϱ + 1) := by
  have hmain : ((OracleComp.interpret (unforgeH₁Handler P d x H₂) prog).run
      ([], [])).IsQueryBounded (q₁ + ϱ) := by
    refine IsCostBounded.run_interpret (cost := fun q => h₁Cost P d M n q + signCost P d M n q)
      (fun q st => ?_) (hq₁.add hϱ) ([], [])
    cases q with
    | h₁ ps m =>
      rcases st with ⟨cache₁, log⟩
      exact (isQueryBounded_dedupQuery (ps, m) cache₁).bind fun _ => IsCostBounded.pure _ 0
    | h₂ y agY => exact IsCostBounded.pure _ 0
    | sign i agY ps m =>
      rcases st with ⟨cache₁, log⟩
      exact (isQueryBounded_dedupQuery (ps, m) cache₁).bind fun _ => IsCostBounded.pure _ 0
  refine hmain.bind fun ⟨out, (cache₁, log)⟩ => ?_
  exact (isQueryBounded_dedupQuery (out.pseudonym, out.msg) cache₁).bind
    fun _ => IsCostBounded.pure _ 0

/-- The final `H₁` cache index returned by `runWithAnswers 0 (unforgeH₁Core ...) (List.ofFn vals)`
is strictly less than `q₁ + ϱ + 1` whenever `prog` satisfies the `(q₁, ϱ)` query bounds. -/
theorem runWithAnswers_unforgeH₁Core_idx_lt {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ ϱ : ℕ}
    (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    {prog : OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M)}
    (hq₁ : prog.IsCostBounded (h₁Cost P d M n) q₁)
    (hϱ : prog.IsCostBounded (signCost P d M n) ϱ)
    (vals : Fin (q₁ + ϱ + 1) → P.G₀.Carrier d) :
    (runWithAnswers (0 : P.G₀.Carrier d) (unforgeH₁Core P d x H₂ prog)
      (List.ofFn vals)).1.2.1.1 < q₁ + ϱ + 1 := by
  have hqb := isQueryBounded_unforgeH₁Core P d x H₂ hq₁ hϱ
  have hlen_le := hqb.length_runWithAnswers_le (0 : P.G₀.Carrier d) (List.ofFn vals)
  have hinv_init : DedupCacheInv (0 : P.G₀.Carrier d) (List.ofFn vals)
      ([] : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))) [] :=
    ⟨rfl, List.nodup_nil, (fun _ _ _ h => nomatch h)⟩
  have hinv_main := runWithAnswers_run_interpret_invariant (0 : P.G₀.Carrier d)
    (unforgeH₁Handler P d x H₂) (List.ofFn vals)
    (fun st qs => DedupCacheInv (0 : P.G₀.Carrier d) (List.ofFn vals) st.1 qs)
    (fun q st qs hinv => by
      cases q with
      | h₁ ps m =>
        rcases st with ⟨c₁, lg⟩
        dsimp only [unforgeH₁Handler, StateT.run]
        rw [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        exact (runWithAnswers_dedupQuery 0 (List.ofFn vals) (ps, m) c₁ qs hinv).1
      | h₂ y agY =>
        dsimp only [unforgeH₁Handler, StateT.run]
        rw [runWithAnswers_pure, List.append_nil]
        exact hinv
      | sign i agY ps m =>
        rcases st with ⟨c₁, lg⟩
        dsimp only [unforgeH₁Handler, StateT.run]
        rw [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        exact (runWithAnswers_dedupQuery 0 (List.ofFn vals) (ps, m) c₁ qs hinv).1)
    prog ([], []) [] hinv_init
  dsimp only [unforgeH₁Core] at hlen_le ⊢
  rw [runWithAnswers_bind] at hlen_le ⊢
  set r1 := runWithAnswers (0 : P.G₀.Carrier d)
    ((OracleComp.interpret (unforgeH₁Handler P d x H₂) prog).run ([], [])) (List.ofFn vals)
  rw [runWithAnswers_bind, runWithAnswers_pure, List.append_nil] at hlen_le ⊢
  have hlast := runWithAnswers_dedupQuery (0 : P.G₀.Carrier d) (List.ofFn vals)
    (r1.1.1.pseudonym, r1.1.1.msg) r1.1.2.1 r1.2 hinv_main
  have hmem := (dedupCacheInv_lookup_iff hlast.1 _ _).mp hlast.2.1
  have hlt_q := (hlast.1.2.2 _ _ _ hmem).1
  have hlen_le' : (r1.2 ++ (runWithAnswers (0 : P.G₀.Carrier d)
      (dedupQuery (r1.1.1.pseudonym, r1.1.1.msg) r1.1.2.1)
      ((List.ofFn vals).drop r1.2.length)).2).length ≤ q₁ + ϱ + 1 := hlen_le
  exact lt_of_lt_of_le hlt_q hlen_le'

/-- Interpreting `unforgeH₁Core` with uniform `G₁` replies equals running `realUnforgeHandler`
followed by the final `H₁` lookup in `unforgeGame`. -/
theorem interpret_uniform_unforgeH₁Core {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (x : Fin n → ZMod (P.G₀.order d))
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (prog : OracleComp (UnforgeSpec P d M n) (ForgeOutput P d M)) :
    let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
        (unforgeH₁Core P d x H₂ prog)).map (fun (out, pStar, log) => (out, pStar.2, log)) =
      ((OracleComp.interpret (realUnforgeHandler P d x H₂) prog).run ([], [])).bind
        fun (out, (cache₁, log)) =>
          (memoize (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
              (out.pseudonym, out.msg) cache₁).map fun (uStar, _) => (out, uStar, log) := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let strip : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) ×
        List (Fin n × Pseudonym P d × M) →
      List ((Pseudonym P d × M) × P.G₀.Carrier d) × List (Fin n × Pseudonym P d × M) :=
    fun (c, l) => (c.map fun e => (e.1, e.2.2), l)
  have hstep : ∀ {α : Type} (p : OracleComp (UnforgeSpec P d M n) α)
      (st : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) ×
        List (Fin n × Pseudonym P d × M)),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
          ((OracleComp.interpret (unforgeH₁Handler P d x H₂) p).run st)).map
          (fun (a, st') => (a, strip st')) =
        (OracleComp.interpret (realUnforgeHandler P d x H₂) p).run (strip st) := by
    intro α p
    induction p with
    | pure a =>
      intro st
      simp [interp_norm, pmf_norm]
    | liftBind q cont ih =>
      intro st
      change (OracleComp.interpret (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d))
          ((OracleComp.interpret (unforgeH₁Handler P d x H₂)
            (OracleComp.query q >>= cont)).run st)).map _ =
        (OracleComp.interpret (realUnforgeHandler P d x H₂)
          (OracleComp.query q >>= cont)).run (strip st)
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      cases q with
      | h₁ ps m =>
        rcases st with ⟨cache₁, log⟩
        dsimp only [unforgeH₁Handler, realUnforgeHandler, strip, StateT.run]
        simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
        have hq := interpret_uniform_dedupQuery (ps, m) cache₁
        rw [← hq, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨p, cache₁'⟩ _ => ih p.2 (cache₁', log)
      | h₂ y agY =>
        dsimp only [unforgeH₁Handler, realUnforgeHandler, StateT.run]
        simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind]
        exact ih (H₂ (y, agY)) st
      | sign i agY ps m =>
        rcases st with ⟨cache₁, log⟩
        dsimp only [unforgeH₁Handler, realUnforgeHandler, strip, StateT.run]
        simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
        have hq := interpret_uniform_dedupQuery (ps, m) cache₁
        rw [← hq, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨p, cache₁'⟩ _ =>
          ih ((H₂ (x i • P.G₁.generator d, agY) * x i) • p.2) (cache₁', (i, ps, m) :: log)
  dsimp only [unforgeH₁Core]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind]
  have hmain := hstep prog ([], [])
  simp only [strip, List.map_nil] at hmain
  rw [← hmain, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, (cache₁, log)⟩ _ => ?_
  dsimp only [Function.comp_apply]
  have hlast := interpret_uniform_dedupQuery (out.pseudonym, out.msg) cache₁
  rw [← hlast, PMF.map_comp]
  simp only [PMF.pure_map]
  rfl

/-- Presampled `H₁` bank representation of `unforgeGame` for a `(q₁, q₂, ϱ)`-bounded forger. -/
theorem unforgeGame_eq_banked {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ q₂ ϱ : ℕ} {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ) :
    let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
    let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
    unforgeGame P d n F =
      (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
        let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
        F.coins.bind fun coins =>
          (PMF.uniformOfFintype
              (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
            (PMF.uniformOfFintype (Fin (q₁ + ϱ + 1) → P.G₀.Carrier d)).map fun vals =>
              let res := (runWithAnswers (0 : P.G₀.Carrier d)
                (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
              let ya := publicKeyAggregation P d H₂ res.1.agY
              decide ((∃ j : Fin n, pks j ∈ res.1.agY ∧
                  (j, res.1.pseudonym, res.1.msg) ∉ res.2.2) ∧
                verify P d res.1.sig res.2.1.2 ya = true) := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  unfold unforgeGame
  refine PMF.bind_congr_on_support _ _ _ fun x _ =>
    PMF.bind_congr_on_support _ _ _ fun coins _ =>
    PMF.bind_congr_on_support _ _ _ fun H₂ _ => ?_
  let pks := fun i => x i • P.G₁.generator d
  have hcore := interpret_uniform_unforgeH₁Core P d x H₂ (F.forge pks coins)
  have hpres := OracleComp.interpret_uniform_eq (0 : P.G₀.Carrier d)
    (unforgeH₁Core P d x H₂ (F.forge pks coins))
    (isQueryBounded_unforgeH₁Core P d x H₂ (hF.h₁_bounded pks coins)
      (hF.sign_bounded pks coins))
  let fwin : ForgeOutput P d M × P.G₀.Carrier d × List (Fin n × Pseudonym P d × M) → Bool :=
    fun (out, uStar, log) =>
      decide ((∃ j : Fin n, pks j ∈ out.agY ∧ (j, out.pseudonym, out.msg) ∉ log) ∧
        verify P d out.sig uStar (publicKeyAggregation P d H₂ out.agY) = true)
  have hmap := congrArg (PMF.map fwin) hcore
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hmap
  rw [← hmap, hpres, PMF.map_comp]
  rfl

/-! ### Stage 2: Forking Program and Co-CDH Reduction -/

/-- State threaded through the deterministic `H₁` + cached forked `H₂^{=j*}` simulation. -/
structure SimState (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n : ℕ) where
  /-- Indexed cache for `H₁` queries. -/
  cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))
  /-- Indexed cache for forked `H₂(b₂, AgY)` queries. -/
  cache₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))
  /-- Log of all `(station, ps, m)` signing queries made so far. -/
  signedLog : List (Fin n × Pseudonym P d × M)
  /-- Whether the reduction aborted on a target `Sign` query. -/
  aborted : Bool

/-- Deterministic lookup/insert in `cache₁` using a fixed vector `vals : Fin Q₁ → G₁`. -/
@[expose]
def stepH₁Det {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q₁ : ℕ} (vals : Fin Q₁ → P.G₀.Carrier d) (key : Pseudonym P d × M)
    (cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))) :
    (ℕ × P.G₀.Carrier d) × List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) :=
  match cache₁.lookup key with
  | some p => (p, cache₁)
  | none =>
    let idx := cache₁.length
    let u := if h : idx < Q₁ then vals ⟨idx, h⟩ else 0
    ((idx, u), (key, (idx, u)) :: cache₁)

/-- `stepH₁Det` on a cache hit returns the cached entry without modifying `cache₁`. -/
theorem stepH₁Det_of_lookup_some {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {Q₁ : ℕ} (vals : Fin Q₁ → P.G₀.Carrier d) {key : Pseudonym P d × M}
    {cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))} {p : ℕ × P.G₀.Carrier d}
    (h : cache₁.lookup key = some p) :
    stepH₁Det P d vals key cache₁ = (p, cache₁) := by
  simp [stepH₁Det, h]

/-- `stepH₁Det` on a cache miss assigns `idx = cache₁.length` and inserts into `cache₁`. -/
theorem stepH₁Det_of_lookup_none {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {Q₁ : ℕ} (vals : Fin Q₁ → P.G₀.Carrier d) {key : Pseudonym P d × M}
    {cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))}
    (h : cache₁.lookup key = none) :
    stepH₁Det P d vals key cache₁ =
      let u := if hlt : cache₁.length < Q₁ then vals ⟨cache₁.length, hlt⟩ else 0
      ((cache₁.length, u), (key, (cache₁.length, u)) :: cache₁) := by
  simp [stepH₁Det, h]

/-- Invariant satisfied by `stepH₁Det`: unique indices per key and values drawn from `vals`. -/
@[expose]
def H₁DetInv {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q₁ : ℕ} (vals : Fin Q₁ → P.G₀.Carrier d)
    (cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))) : Prop :=
  (cache₁.map Prod.fst).Nodup ∧
    (∀ k idx u, (k, (idx, u)) ∈ cache₁ →
      idx < cache₁.length ∧ (∀ h : idx < Q₁, u = vals ⟨idx, h⟩)) ∧
    (∀ k₁ k₂ idx u₁ u₂, (k₁, (idx, u₁)) ∈ cache₁ → (k₂, (idx, u₂)) ∈ cache₁ → k₁ = k₂)

/-- `stepH₁Det` preserves `H₁DetInv`, grows length by at most `1`, and preserves prior lookups. -/
theorem stepH₁Det_inv {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q₁ : ℕ} (vals : Fin Q₁ → P.G₀.Carrier d) (key : Pseudonym P d × M)
    (cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)))
    (hinv : H₁DetInv P d vals cache₁) :
    let res := stepH₁Det P d vals key cache₁
    H₁DetInv P d vals res.2 ∧
      res.2.length ≤ cache₁.length + 1 ∧
      res.2.lookup key = some res.1 ∧
      (∀ h : res.1.1 < Q₁, res.1.2 = vals ⟨res.1.1, h⟩) ∧
      (∀ k p, cache₁.lookup k = some p → res.2.lookup k = some p) := by
  dsimp only [stepH₁Det]
  have hlook_iff := list_lookup_eq_some_iff_of_nodup hinv.1
  cases hc : cache₁.lookup key with
  | some p =>
    have hmem := (hlook_iff key p).mp hc
    exact ⟨hinv, Nat.le_succ _, hc, (hinv.2.1 key p.1 p.2 hmem).2, fun _ _ h => h⟩
  | none =>
    have hnotmem : key ∉ cache₁.map Prod.fst := by
      intro hm
      obtain ⟨⟨k', p'⟩, hp, rfl⟩ := List.mem_map.mp hm
      have := (hlook_iff k' p').mpr hp
      rw [hc] at this
      cases this
    refine ⟨⟨?_, ?_, ?_⟩, by simp, by simp, ?_, ?_⟩
    · simp [hnotmem, hinv.1]
    · intro k idx u hm
      rcases List.mem_cons.mp hm with heq | htail
      · rcases Prod.mk.inj heq with ⟨rfl, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        exact ⟨by simp, fun h => by simp [h]⟩
      · obtain ⟨hlt, hv⟩ := hinv.2.1 k idx u htail
        exact ⟨Nat.lt_succ_of_lt hlt, hv⟩
    · intro k₁ k₂ idx u₁ u₂ h₁ h₂
      rcases List.mem_cons.mp h₁ with heq₁ | ht₁ <;>
        rcases List.mem_cons.mp h₂ with heq₂ | ht₂
      · rcases Prod.mk.inj heq₁ with ⟨rfl, _⟩
        rcases Prod.mk.inj heq₂ with ⟨rfl, _⟩
        rfl
      · rcases Prod.mk.inj heq₁ with ⟨_, hp₁⟩
        rcases Prod.mk.inj hp₁ with ⟨rfl, _⟩
        exact absurd (hinv.2.1 k₂ _ u₂ ht₂).1 (Nat.lt_irrefl _)
      · rcases Prod.mk.inj heq₂ with ⟨_, hp₂⟩
        rcases Prod.mk.inj hp₂ with ⟨rfl, _⟩
        exact absurd (hinv.2.1 k₁ _ u₁ ht₁).1 (Nat.lt_irrefl _)
      · exact hinv.2.2 k₁ k₂ idx u₁ u₂ ht₁ ht₂
    · intro h
      simp [h]
    · intro k p hk
      have hne : k ≠ key := fun h => by rw [h, hc] at hk; cases hk
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hk]

/-- Base randomness `S` held fixed across both runs of the Bellare–Neven General Forking Lemma for
PPLIST unforgeability. -/
structure UnforgeForkSeed (P : PairingGroupFamily) (d : P.G₀.Desc) (M : Type) (n q₁ ϱ : ℕ)
    (F : UnforgeForger P d M n) where
  /-- Co-CDH challenge `a = α • g₁ ∈ G₁`. -/
  chalA : P.G₀.Carrier d
  /-- Co-CDH challenge `b₁ = β • g₁ ∈ G₁`. -/
  chalB₁ : P.G₀.Carrier d
  /-- Co-CDH challenge `b₂ = β • g₂ ∈ G₂`. -/
  chalB₂ : P.G₁.Carrier d
  /-- Guessed honest target station index `j*`. -/
  targetStation : Fin n
  /-- Secret keys for all stations `i ≠ j*`. -/
  otherKeys : Fin n → ZMod (P.G₀.order d)
  /-- Forger's internal coins. -/
  coins : F.Coins
  /-- Guessed `H₁` query index `k* < q₁ + ϱ + 1` where `a` is planted. -/
  targetH₁Idx : Fin (q₁ + ϱ + 1)
  /-- Exponents `t` for non-target `H₁` queries. -/
  h₁Exps : Fin (q₁ + ϱ + 1) → ZMod (P.G₀.order d)
  /-- Fixed `H₂` oracle values for all keys `y ≠ b₂`. -/
  h₂Other : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d)

/-- Output payload returned alongside the named `H₂^{=j*}` fork index. -/
@[ext]
structure ForkPayload (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Forged aggregate signature `σ`. -/
  sig : P.G₀.Carrier d
  /-- Selected station set `AgY`. -/
  agY : Finset (P.G₁.Carrier d)
  /-- Forked `H₂(b₂, AgY)` weight. -/
  weight : ZMod (P.G₀.order d)

/-- Derived public-key vector used by `coCdhForkProgram`. -/
@[expose]
def seedPks {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc} {n q₁ ϱ : ℕ}
    {F : UnforgeForger P d M n} (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    Fin n → P.G₁.Carrier d :=
  fun i => if i = s.targetStation then s.chalB₂ else s.otherKeys i • P.G₁.generator d

/-- When `s.chalB₂ = β • g₂`, `seedPks s` matches the updated secret-key vector. -/
theorem seedPks_eq_update {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc} {n q₁ ϱ : ℕ}
    {F : UnforgeForger P d M n} {s : UnforgeForkSeed P d M n q₁ ϱ F}
    {β : ZMod (P.G₀.order d)} (h : s.chalB₂ = β • P.G₁.generator d) :
    seedPks s = fun i => Function.update s.otherKeys s.targetStation β i • P.G₁.generator d := by
  funext i
  dsimp only [seedPks]
  by_cases hi : i = s.targetStation
  · subst hi; simp [h]
  · simp [hi]

/-- Derived `H₁` answer vector used by `coCdhForkProgram` and `idealForkProgram`. -/
@[expose]
def seedVals {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc} {n q₁ ϱ : ℕ}
    {F : UnforgeForger P d M n} (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    Fin (q₁ + ϱ + 1) → P.G₀.Carrier d :=
  fun idx => if idx = s.targetH₁Idx then s.chalA else s.h₁Exps idx • P.G₀.generator d

/-- Evaluation of `seedVals` away from `targetH₁Idx`. -/
theorem seedVals_of_ne {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc} {n q₁ ϱ : ℕ}
    {F : UnforgeForger P d M n} (s : UnforgeForkSeed P d M n q₁ ϱ F)
    {idx : Fin (q₁ + ϱ + 1)} (h : idx ≠ s.targetH₁Idx) :
    seedVals s idx = s.h₁Exps idx • P.G₀.generator d := by
  simp [seedVals, h]

/-- Evaluation of `seedVals` when `s.chalA = α • g₁`. -/
theorem seedVals_eq_of_chalA {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc} {n q₁ ϱ : ℕ}
    {F : UnforgeForger P d M n} {s : UnforgeForkSeed P d M n q₁ ϱ F}
    {α : ZMod (P.G₀.order d)} (h : s.chalA = α • P.G₀.generator d) :
    seedVals s = fun idx =>
      if idx = s.targetH₁Idx then α • P.G₀.generator d else s.h₁Exps idx • P.G₀.generator d := by
  funext idx
  simp [seedVals, h]

/-- Forked `H₂` query step: calls `dedupQuery` when `y = yTarget`, otherwise uses `h₂Other`. -/
@[expose]
def forkedH₂Step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (yTarget : P.G₁.Carrier d)
    (h₂Other : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d))
    (cache₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :
    OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
      (ZMod (P.G₀.order d) × List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :=
  if y = yTarget then do
    let (p, cache₂') ← dedupQuery agY cache₂
    return (p.2, cache₂')
  else pure (h₂Other (y, agY), cache₂)

/-- `forkedH₂Step` on the target key `yTarget` forwards to `dedupQuery`. -/
theorem forkedH₂Step_self (P : PairingGroupFamily) (d : P.G₀.Desc)
    (yTarget : P.G₁.Carrier d)
    (h₂Other : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (agY : Finset (P.G₁.Carrier d))
    (cache₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :
    forkedH₂Step P d yTarget h₂Other yTarget agY cache₂ =
      (dedupQuery agY cache₂ >>= fun (p, cache₂') => pure (p.2, cache₂')) := by
  simp [forkedH₂Step]

/-- `forkedH₂Step` away from `yTarget` answers deterministically from `h₂Other`. -/
theorem forkedH₂Step_of_ne (P : PairingGroupFamily) (d : P.G₀.Desc)
    {y yTarget : P.G₁.Carrier d} (hy : y ≠ yTarget)
    (h₂Other : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (agY : Finset (P.G₁.Carrier d))
    (cache₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :
    forkedH₂Step P d yTarget h₂Other y agY cache₂ = pure (h₂Other (y, agY), cache₂) := by
  simp [forkedH₂Step, hy]

/-- Oracle handler for `coCdhForkProgram`, answering `Sign` at `targetStation` using `chalB₁`
whenever the `H₁` index differs from `targetH₁Idx` and marking `aborted := true` otherwise. -/
@[expose]
def coCdhForkHandler {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n)
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    (q : UnforgeQuery P d M n) →
      StateT (SimState P d M n)
        (OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d)))
        (UnforgeSpec P d M n q)
  | .h₁ ps m => fun st =>
      let (p, cache₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
      pure (p.2, ⟨cache₁', st.cache₂, st.signedLog, st.aborted⟩)
  | .h₂ y agY => fun st => do
      let (h, cache₂') ← forkedH₂Step P d s.chalB₂ s.h₂Other y agY st.cache₂
      return (h, ⟨st.cache₁, cache₂', st.signedLog, st.aborted⟩)
  | .sign i agY ps m => fun st => do
      let (h, cache₂') ← forkedH₂Step P d s.chalB₂ s.h₂Other (seedPks s i) agY st.cache₂
      let (p₁, cache₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
      let log' := (i, ps, m) :: st.signedLog
      if i = s.targetStation then
        if hlt : p₁.1 < q₁ + ϱ + 1 then
          if ⟨p₁.1, hlt⟩ = s.targetH₁Idx then
            return (0, ⟨cache₁', cache₂', log', true⟩)
          else
            return ((h * s.h₁Exps ⟨p₁.1, hlt⟩) • s.chalB₁, ⟨cache₁', cache₂', log', st.aborted⟩)
        else
          return (0, ⟨cache₁', cache₂', log', true⟩)
      else
        return ((h * s.otherKeys i) • p₁.2, ⟨cache₁', cache₂', log', st.aborted⟩)

/-- Evaluation of `coCdhForkHandler` on a `Sign` query. -/
theorem coCdhForkHandler_sign {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n) (s : UnforgeForkSeed P d M n q₁ ϱ F)
    (i : Fin n) (agY : Finset (P.G₁.Carrier d)) (ps : Pseudonym P d) (m : M)
    (st : SimState P d M n) :
    (coCdhForkHandler P d F s (.sign i agY ps m)).run st =
      (forkedH₂Step P d s.chalB₂ s.h₂Other (seedPks s i) agY st.cache₂ >>= fun (h, cache₂') =>
        let (p₁, cache₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
        let log' := (i, ps, m) :: st.signedLog
        if i = s.targetStation then
          if hlt : p₁.1 < q₁ + ϱ + 1 then
            if ⟨p₁.1, hlt⟩ = s.targetH₁Idx then
              return (0, ⟨cache₁', cache₂', log', true⟩)
            else
              return ((h * s.h₁Exps ⟨p₁.1, hlt⟩) • s.chalB₁, ⟨cache₁', cache₂', log', st.aborted⟩)
          else
            return (0, ⟨cache₁', cache₂', log', true⟩)
        else
          return ((h * s.otherKeys i) • p₁.2, ⟨cache₁', cache₂', log', st.aborted⟩)) := rfl

/-- The co-CDH forking-lemma oracle program `coCdhForkProgram`: given seed `s` (knowing only the
co-CDH challenge `(a, b₁, b₂)`, NOT `α` or `β`), it simulates `H₁`, `H₂`, and `Sign` for `F` while
forwarding fresh `H₂(b₂, AgY)` queries to the Forking Lemma oracle `Finset G₂ → ZMod q`. -/
@[expose]
def coCdhForkProgram {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n)
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
      (Option ℕ × ForkPayload P d) := do
  let (out, st) ← (OracleComp.interpret (coCdhForkHandler P d F s)
    (F.forge (seedPks s) s.coins)).run ⟨[], [], [], false⟩
  let (p₁Star, _) := stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) st.cache₁
  if s.chalB₂ ∈ out.agY then do
    let (p₂Star, _) ← dedupQuery out.agY st.cache₂
    let ya := p₂Star.2 • s.chalB₂ +
      ∑ y ∈ out.agY.erase s.chalB₂, s.h₂Other (y, out.agY) • y
    if !st.aborted ∧ (s.targetStation, out.pseudonym, out.msg) ∉ st.signedLog ∧
        p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true then
      return (some p₂Star.1, ⟨out.sig, out.agY, p₂Star.2⟩)
    else
      return (none, ⟨0, ∅, 0⟩)
  else
    return (none, ⟨0, ∅, 0⟩)

/-- `runWithAnswers` decomposition of `coCdhForkProgram`. -/
theorem runWithAnswers_coCdhForkProgram {M : Type} [DecidableEq M] (P : PairingGroupFamily)
    (d : P.G₀.Desc) {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n)
    (s : UnforgeForkSeed P d M n q₁ ϱ F) (answers : List (ZMod (P.G₀.order d))) :
    let rMain := runWithAnswers (0 : ZMod (P.G₀.order d))
      ((OracleComp.interpret (coCdhForkHandler P d F s)
        (F.forge (seedPks s) s.coins)).run ⟨[], [], [], false⟩) answers
    let out := rMain.1.1
    let st := rMain.1.2
    let p₁Star := (stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) st.cache₁).1
    runWithAnswers (0 : ZMod (P.G₀.order d)) (coCdhForkProgram P d F s) answers =
      let tail := runWithAnswers (0 : ZMod (P.G₀.order d))
        (if s.chalB₂ ∈ out.agY then do
          let (p₂Star, _) ← dedupQuery out.agY st.cache₂
          let ya := p₂Star.2 • s.chalB₂ +
            ∑ y ∈ out.agY.erase s.chalB₂, s.h₂Other (y, out.agY) • y
          if !st.aborted ∧ (s.targetStation, out.pseudonym, out.msg) ∉ st.signedLog ∧
              p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true then
            return (some p₂Star.1, ⟨out.sig, out.agY, p₂Star.2⟩)
          else
            return (none, ⟨0, ∅, 0⟩)
        else return (none, ⟨0, ∅, 0⟩)) (answers.drop rMain.2.length)
      (tail.1, rMain.2 ++ tail.2) := by
  dsimp only [coCdhForkProgram]
  rw [runWithAnswers_bind]

/-- Sampling distribution of the auxiliary seed fields given a co-CDH challenge `(a, b₁, b₂)`. -/
@[expose]
noncomputable def unforgeSeedDist {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} [NeZero n] (F : UnforgeForger P d M n)
    (a b₁ : P.G₀.Carrier d) (b₂ : P.G₁.Carrier d) :
    PMF (UnforgeForkSeed P d M n q₁ ϱ F) := by
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  exact
    (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
      (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun otherKeys =>
        F.coins.bind fun coins =>
          (PMF.uniformOfFintype (Fin (q₁ + ϱ + 1))).bind fun kStar =>
            (PMF.uniformOfFintype (Fin (q₁ + ϱ + 1) → ZMod (P.G₀.order d))).bind fun h₁Exps =>
              (PMF.uniformOfFintype
                  (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).map
                fun h₂Other =>
                  ⟨a, b₁, b₂, jStar, otherKeys, coins, kStar, h₁Exps, h₂Other⟩

/-- Every seed in the support of `unforgeSeedDist P d F a b₁ b₂` carries `(a, b₁, b₂)`. -/
theorem mem_support_unforgeSeedDist_chal {M : Type} {P : PairingGroupFamily} {d : P.G₀.Desc}
    {n q₁ ϱ : ℕ} [NeZero n] {F : UnforgeForger P d M n}
    {a b₁ : P.G₀.Carrier d} {b₂ : P.G₁.Carrier d} {s : UnforgeForkSeed P d M n q₁ ϱ F}
    (hs : s ∈ (unforgeSeedDist P d F a b₁ b₂).support) :
    s.chalA = a ∧ s.chalB₁ = b₁ ∧ s.chalB₂ = b₂ := by
  unfold unforgeSeedDist at hs
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs
  exact ⟨rfl, rfl, rfl⟩

/-- Bind expansion of `unforgeSeedDist`. -/
theorem unforgeSeedDist_bind {M β : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} [NeZero n] (F : UnforgeForger P d M n)
    (a b₁ : P.G₀.Carrier d) (b₂ : P.G₁.Carrier d)
    (f : UnforgeForkSeed P d M n q₁ ϱ F → PMF β) :
    let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
    (unforgeSeedDist P d F a b₁ b₂).bind f =
      (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun otherKeys =>
          F.coins.bind fun coins =>
            (PMF.uniformOfFintype (Fin (q₁ + ϱ + 1))).bind fun kStar =>
              (PMF.uniformOfFintype (Fin (q₁ + ϱ + 1) → ZMod (P.G₀.order d))).bind fun h₁Exps =>
                (PMF.uniformOfFintype
                    (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
                  fun h₂Other =>
                    f ⟨a, b₁, b₂, jStar, otherKeys, coins, kStar, h₁Exps, h₂Other⟩ := by
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  simp only [unforgeSeedDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Full seed distribution including uniform `α, β ← ZMod q` for the General Forking Lemma. -/
@[expose]
noncomputable def fullForkSeedDist {M : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} [NeZero n] (F : UnforgeForger P d M n) :
    PMF (UnforgeForkSeed P d M n q₁ ϱ F) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      unforgeSeedDist P d F (α • P.G₀.generator d) (β • P.G₀.generator d) (β • P.G₁.generator d)

/-- Bind expansion of `fullForkSeedDist`. -/
theorem fullForkSeedDist_bind {M β : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} [NeZero n] (F : UnforgeForger P d M n)
    (f : UnforgeForkSeed P d M n q₁ ϱ F → PMF β) :
    (fullForkSeedDist P d F).bind f =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (unforgeSeedDist P d F (α • P.G₀.generator d) (β • P.G₀.generator d)
            (β • P.G₁.generator d)).bind f := by
  simp only [fullForkSeedDist, PMF.bind_bind]

/-- Explicit co-CDH reduction `unforgeCoCdhReduction` (Theorem 1, `main.tex:307-348`): given
`(a, b₁, b₂) = (g₁^α, g₁^β, g₂^β)`, sample the auxiliary seed, fork `coCdhForkProgram` using
`Forking.fork`, and extract `(hⱼ - hⱼ')⁻¹ • (σ₁ - σ₂)`. -/
@[expose]
noncomputable def unforgeCoCdhReduction {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ} [NeZero n]
    (F : UnforgeForger P d M n) (q₁ q₂ ϱ : ℕ)
    (a b₁ : P.G₀.Carrier d) (b₂ : P.G₁.Carrier d) : PMF (P.G₀.Carrier d) :=
  (Forking.fork (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F a b₁ b₂)
      (forkingAlgorithm 0 (q₂ + ϱ + 1) (coCdhForkProgram P d F))).map fun res =>
    match res with
    | some (_, ((_, out₁), _), ((_, out₂), _)) =>
        (out₁.weight - out₂.weight)⁻¹ • (out₁.sig - out₂.sig)
    | none => 0

/-! ### Query-Bound and Fork-Correctness Invariants for `coCdhForkProgram` -/

/-- Each `forkedH₂Step` makes at most `1` query to the forked `H₂^{=j*}` oracle. -/
theorem isQueryBounded_forkedH₂Step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (yTarget : P.G₁.Carrier d)
    (h₂Other : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (y : P.G₁.Carrier d) (agY : Finset (P.G₁.Carrier d))
    (cache₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :
    (forkedH₂Step P d yTarget h₂Other y agY cache₂).IsQueryBounded 1 := by
  dsimp only [forkedH₂Step]
  split_ifs
  · exact (isQueryBounded_dedupQuery agY cache₂).bind fun _ => IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ 1

/-- `coCdhForkProgram` makes at most `q₂ + ϱ + 1` queries to the forked `H₂^{=j*}` oracle. -/
theorem isQueryBounded_coCdhForkProgram {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ}
    {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ)
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    (coCdhForkProgram P d F s).IsQueryBounded (q₂ + ϱ + 1) := by
  have hmain : ((OracleComp.interpret (coCdhForkHandler P d F s)
      (F.forge (seedPks s) s.coins)).run
        ({ cache₁ := [], cache₂ := [], signedLog := [], aborted := false } :
          SimState P d M n)).IsQueryBounded (q₂ + ϱ) := by
    refine IsCostBounded.run_interpret (cost := fun q => h₂Cost P d M n q + signCost P d M n q)
      (fun q st => ?_)
      ((hF.h₂_bounded (seedPks s) s.coins).add (hF.sign_bounded (seedPks s) s.coins))
      ({ cache₁ := [], cache₂ := [], signedLog := [], aborted := false } : SimState P d M n)
    cases q with
    | h₁ ps m => exact IsCostBounded.pure _ 0
    | h₂ y agY =>
      exact (isQueryBounded_forkedH₂Step P d s.chalB₂ s.h₂Other y agY st.cache₂).bind
        fun _ => IsCostBounded.pure _ 0
    | sign i agY ps m =>
      exact (isQueryBounded_forkedH₂Step P d s.chalB₂ s.h₂Other (seedPks s i) agY
        st.cache₂).bind (m := 0) fun _ => by
        dsimp only
        split_ifs <;> exact IsCostBounded.pure _ 0
  refine hmain.bind fun ⟨out, st⟩ => ?_
  dsimp only
  split_ifs
  · exact (isQueryBounded_dedupQuery out.agY st.cache₂).bind (m := 0) fun _ => by
      split_ifs <;> exact IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ 1

/-- Soundness of a single `runWithAnswers` execution of `coCdhForkProgram`. -/
private theorem coCdhForkProgram_sound {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ ϱ : ℕ}
    (F : UnforgeForger P d M n)
    (s : UnforgeForkSeed P d M n q₁ ϱ F)
    (answers : List (ZMod (P.G₀.order d)))
    {idx : ℕ} {payload : ForkPayload P d} {queries : List (Finset (P.G₁.Carrier d))}
    (hrun : runWithAnswers 0 (coCdhForkProgram P d F s) answers = ((some idx, payload), queries)) :
    idx < queries.length ∧
      queries[idx]? = some payload.agY ∧
      payload.weight = answers.getD idx 0 ∧
      s.chalB₂ ∈ payload.agY ∧
      verify P d payload.sig s.chalA
        (payload.weight • s.chalB₂ +
          ∑ y ∈ payload.agY.erase s.chalB₂, s.h₂Other (y, payload.agY) • y) = true := by
  have hinv_step : ∀ (q : UnforgeQuery P d M n) (st : SimState P d M n)
      (qs : List (Finset (P.G₁.Carrier d))),
      H₁DetInv P d (seedVals s) st.cache₁ ∧ DedupCacheInv 0 answers st.cache₂ qs →
      let r := runWithAnswers 0 (coCdhForkHandler P d F s q st) (answers.drop qs.length)
      H₁DetInv P d (seedVals s) r.1.2.cache₁ ∧
        DedupCacheInv 0 answers r.1.2.cache₂ (qs ++ r.2) := by
    intro q st qs ⟨h1, h2⟩
    cases q with
    | h₁ ps m =>
      dsimp only [coCdhForkHandler]
      rw [runWithAnswers_pure, List.append_nil]
      exact ⟨(stepH₁Det_inv P d (seedVals s) (ps, m) st.cache₁ h1).1, h2⟩
    | h₂ y agY =>
      dsimp only [coCdhForkHandler, forkedH₂Step]
      split_ifs
      · simp only [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        exact ⟨h1, (runWithAnswers_dedupQuery 0 answers agY st.cache₂ qs h2).1⟩
      · simp only [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        exact ⟨h1, h2⟩
    | sign i agY ps m =>
      dsimp only [coCdhForkHandler, forkedH₂Step]
      have h1' := (stepH₁Det_inv P d (seedVals s) (ps, m) st.cache₁ h1).1
      split_ifs <;>
        simp only [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
      · exact ⟨h1', (runWithAnswers_dedupQuery 0 answers agY st.cache₂ qs h2).1⟩
      · exact ⟨h1', (runWithAnswers_dedupQuery 0 answers agY st.cache₂ qs h2).1⟩
      · exact ⟨h1', (runWithAnswers_dedupQuery 0 answers agY st.cache₂ qs h2).1⟩
      · exact ⟨h1', (runWithAnswers_dedupQuery 0 answers agY st.cache₂ qs h2).1⟩
      · exact ⟨h1', h2⟩
      · exact ⟨h1', h2⟩
      · exact ⟨h1', h2⟩
      · exact ⟨h1', h2⟩
  have hinv_init : H₁DetInv P d (seedVals s)
        ([] : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))) ∧
      DedupCacheInv 0 answers
        ([] : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) [] :=
    ⟨⟨List.nodup_nil, (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩,
     ⟨rfl, List.nodup_nil, (fun _ _ _ h => nomatch h)⟩⟩
  have hmain_inv :=
    runWithAnswers_run_interpret_invariant 0 (coCdhForkHandler P d F s) answers
      (fun st qs => H₁DetInv P d (seedVals s) st.cache₁ ∧ DedupCacheInv 0 answers st.cache₂ qs)
      hinv_step (F.forge (seedPks s) s.coins) ⟨[], [], [], false⟩ [] hinv_init
  dsimp only [coCdhForkProgram] at hrun
  rw [runWithAnswers_bind] at hrun
  set first := runWithAnswers 0
    ((OracleComp.interpret (coCdhForkHandler P d F s) (F.forge (seedPks s) s.coins)).run
      ⟨[], [], [], false⟩) answers
  have hfirst_inv : H₁DetInv P d (seedVals s) first.1.2.cache₁ ∧
      DedupCacheInv 0 answers first.1.2.cache₂ first.2 := by
    simpa [first] using hmain_inv
  have hp₁ := stepH₁Det_inv P d (seedVals s) (first.1.1.pseudonym, first.1.1.msg)
    first.1.2.cache₁ hfirst_inv.1
  split_ifs at hrun with hmem
  · rw [runWithAnswers_bind] at hrun
    set second := runWithAnswers 0 (dedupQuery first.1.1.agY first.1.2.cache₂)
      (answers.drop first.2.length)
    have hsec := runWithAnswers_dedupQuery 0 answers first.1.1.agY
      first.1.2.cache₂ first.2 hfirst_inv.2
    dsimp only at hrun
    split_ifs at hrun with hcond
    · rw [runWithAnswers_pure, List.append_nil] at hrun
      rcases Prod.mk.inj hrun with ⟨hpair, hqeq⟩
      rcases Prod.mk.inj hpair with ⟨hidx_eq, hpay_eq⟩
      cases hidx_eq
      cases hpay_eq
      subst hqeq
      obtain ⟨_, _, hp1idx, hver⟩ := hcond
      have hlookup_mem := (dedupCacheInv_lookup_iff hsec.1 first.1.1.agY second.1.1).mp hsec.2.1
      obtain ⟨hlt, hqidx, hval⟩ := hsec.1.2.2 first.1.1.agY second.1.1.1 second.1.1.2 hlookup_mem
      have hu_eq : (stepH₁Det P d (seedVals s) (first.1.1.pseudonym, first.1.1.msg)
          first.1.2.cache₁).1.2 = s.chalA := by
        have hlt1 : (stepH₁Det P d (seedVals s) (first.1.1.pseudonym, first.1.1.msg)
            first.1.2.cache₁).1.1 < q₁ + ϱ + 1 := hp1idx ▸ s.targetH₁Idx.isLt
        rw [hp₁.2.2.2.1 hlt1]
        dsimp only [seedVals]
        have heq_fin : (⟨_, hlt1⟩ : Fin (q₁ + ϱ + 1)) = s.targetH₁Idx := Fin.ext hp1idx
        simp [heq_fin]
      rw [hu_eq] at hver
      exact ⟨hlt, hqidx, hval, hmem, hver⟩
    · rw [runWithAnswers_pure] at hrun
      cases hrun
  · rw [runWithAnswers_pure] at hrun
    cases hrun

/-- Every successful fork of `coCdhForkProgram` yields the exact co-CDH solution `(α * β) • g₁`. -/
theorem fork_le_coCdhPMFAdvantage {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    (F : UnforgeForger P d M n) :
    ((Forking.fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
        (forkingAlgorithm 0 (q₂ + ϱ + 1) (coCdhForkProgram P d F))).map Option.isSome true) ≤
      coCdhPMFGame P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) true := by
  have hfork_expand :
      (Forking.fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
          (forkingAlgorithm 0 (q₂ + ϱ + 1) (coCdhForkProgram P d F))) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            Forking.fork (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F (α • P.G₀.generator d)
                (β • P.G₀.generator d) (β • P.G₁.generator d))
              (forkingAlgorithm 0 (q₂ + ϱ + 1) (coCdhForkProgram P d F)) := by
    simp only [Forking.fork, fullForkSeedDist, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hfork_expand, PMF.map_bind]
  simp only [PMF.map_bind]
  refine bind_le_coCdhPMFGame_true P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) _ fun α β => ?_
  dsimp only [unforgeCoCdhReduction]
  rw [PMF.map_comp]
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun res => ?_
  by_cases hmem : res ∈ (Forking.fork (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F
      (α • P.G₀.generator d) (β • P.G₀.generator d) (β • P.G₁.generator d))
    (forkingAlgorithm 0 (q₂ + ϱ + 1) (coCdhForkProgram P d F))).support
  · cases res with
    | none => simp
    | some triple =>
      rcases triple with ⟨j, ⟨⟨pos₁, out₁⟩, qs₁⟩, ⟨⟨pos₂, out₂⟩, qs₂⟩⟩
      obtain ⟨s, hs, h, h', _, hne, hrun₁, hrun₂, hpos₁, hpos₂, _, query, hq₁, hq₂⟩ :=
        Cslib.OracleComp.mem_support_fork hmem
      have hs_ab := mem_support_unforgeSeedDist_chal hs
      dsimp only [forkNamedPosition, runWithAnswersOutput] at hpos₁ hpos₂
      subst hpos₁
      subst hpos₂
      have hs₁ := coCdhForkProgram_sound P d F s (List.ofFn h) hrun₁.symm
      have hs₂ := coCdhForkProgram_sound P d F s (List.ofFn h') hrun₂.symm
      have hagY_eq : out₁.agY = out₂.agY := by
        have h1 : some out₁.agY = some query := hs₁.2.1.symm.trans hq₁
        have h2 : some out₂.agY = some query := hs₂.2.1.symm.trans hq₂
        exact Option.some.inj (h1.trans h2.symm)
      have hw₁ : out₁.weight = h j := by
        rw [hs₁.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [j.isLt]
      have hw₂ : out₂.weight = h' j := by
        rw [hs₂.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [j.isLt]
      let H₂₁ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d) :=
        fun p => if p.1 = s.chalB₂ then out₁.weight else s.h₂Other p
      let H₂₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d) :=
        fun p => if p.1 = s.chalB₂ then out₂.weight else s.h₂Other p
      have hya₁ : publicKeyAggregation P d H₂₁ out₁.agY =
          out₁.weight • s.chalB₂ +
            ∑ y ∈ out₁.agY.erase s.chalB₂, s.h₂Other (y, out₁.agY) • y := by
        rw [publicKeyAggregation_erase_add P d H₂₁ hs₁.2.2.2.1]
        congr 1
        · simp [H₂₁]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp [H₂₁, Finset.ne_of_mem_erase hy]
      have hya₂ : publicKeyAggregation P d H₂₂ out₁.agY =
          out₂.weight • s.chalB₂ +
            ∑ y ∈ out₂.agY.erase s.chalB₂, s.h₂Other (y, out₂.agY) • y := by
        rw [hagY_eq, publicKeyAggregation_erase_add P d H₂₂ hs₂.2.2.2.1]
        congr 1
        · simp [H₂₂]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp [H₂₂, Finset.ne_of_mem_erase hy]
      have hextract := extract_cocdh_from_fork P d α β out₁.agY H₂₁ H₂₂ out₁.sig out₂.sig
        (hs_ab.2.2 ▸ hs₁.2.2.2.1)
        (fun y _ hy => by simp [H₂₁, H₂₂, hs_ab.2.2 ▸ hy])
        (by simp [H₂₁, H₂₂, hs_ab.2.2, hw₁, hw₂, hne])
        (by rw [hya₁, ← hs_ab.1]; exact hs₁.2.2.2.2)
        (by rw [hya₂, ← hs_ab.1]; exact hs₂.2.2.2.2)
      simp only [H₂₁, H₂₂, hs_ab.2.2, ↓reduceIte] at hextract
      simp [Function.comp_apply, hextract]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

end Papers.arxiv_2109_05216
