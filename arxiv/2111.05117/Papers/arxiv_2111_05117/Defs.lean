module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongli Li, Yonghui Wang, Yongbiao Ma, Wenyi
   Jia, Liang Bai, "AEAD Modes for ZUC Family Stream Ciphers", arXiv:2111.05117,
   https://arxiv.org/abs/2111.05117. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Papers.arxiv_2111_05117.GCMField
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity

/-!
# Cryptographic Definitions, AEAD Security Games, and `DeriveKey`

This module formalizes Section 2.2 (Definitions 1–8 and `ε`-AXU hash functions,
`main.tex`, lines 114–174), Section 2.3 (the ZUC keystream
generator interface `ZUC_l(IV, K)`, lines 175–186), and Section 5 (`DeriveKey`, lines 620–638)
of *AEAD Modes for ZUC Family Stream Ciphers* (`arXiv:2111.05117`).

All security games are built directly on `Cslib.Crypto.Game`, `Cslib.Crypto.PRF`,
`Cslib.Crypto.PRG`, `Cslib.Probability.IsDeltaUniversalHash`, and `Cslib.ProbOracleComp`.

## Main definitions

* `Papers.arxiv_2111_05117.Func`, `Perm`, `urf`: Definition 1 (random function / permutation).
* `Papers.arxiv_2111_05117.cpaAdvantage`, `cpaAdvantageSigned`: Definition 2 (CPA advantage).
* `Papers.arxiv_2111_05117.prfAdvantage`, `StreamKeyGen`, `StreamPRFAdversary`,
  `streamPrfAdvantage`, `streamPrfMaxAdvantage`: Definition 3 (PRF) and Section 2.3 stream cipher.
* `Papers.arxiv_2111_05117.prgAdvantage`: Definition 4 (PRG advantage, via `Cslib.Crypto.PRG`).
* `Papers.arxiv_2111_05117.ccaAdvantage`: Definition 5 (CCA advantage).
* `Papers.arxiv_2111_05117.EncQuery`, `DecQuery`, `AeadEncSpec`, `AeadDecSpec`, `AeadCcaSpec`:
  bounded AEAD query interfaces respecting `|A| < 2^64`, `|P| < 2^64`, and block count `≤ L`.
* `Papers.arxiv_2111_05117.IsNonceRespecting`, `IsCcaNonceRespecting`, `IsMrAeadValid`,
  `IsLowBitsNonceRespecting`: structural adversary admissibility predicates.
* `Papers.arxiv_2111_05117.naeadPrivAdvantage`: Definition 6 (privacy of nAEAD).
* `Papers.arxiv_2111_05117.naeadAuthAdvantage`: Definition 7 (authenticity of nAEAD).
* `Papers.arxiv_2111_05117.mrAeadAdvantage`: Definition 8 (mrAEAD distinguishing advantage).
* `Papers.arxiv_2111_05117.IsAXUHash`: `ε`-AXU hash function (`IsDeltaUniversalHash`).
* `Papers.arxiv_2111_05117.deriveKey`: Section 5 key derivation `H ∥ K = ZUC_{128+k}(IV_0, K_0)`.

## Main results

* `Papers.arxiv_2111_05117.streamPrfAdvantage_ideal_eq_zero`,
  `Papers.arxiv_2111_05117.streamPrfMaxAdvantage_ideal_eq_zero`: an ideal uniform random
  keystream generator has zero PRF advantage under every query and bit-length budget.
* `Papers.arxiv_2111_05117.prfAdvantage_fixed_eq_streamPrfAdvantage`: embeds fixed-length
  `Cslib.Crypto.PRF` adversaries into variable-length `StreamPRFAdversary`.
* `Papers.arxiv_2111_05117.deriveKey_indistinguishable_uniform`: PRG reduction for Section 5
  `DeriveKey`.
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Definition 1: Random functions and permutations (`main.tex:117`) -/

/-- `Func(n, m)`: the set of all functions `{0, 1}^n → {0, 1}^m` (Definition 1, `main.tex:117`). -/
abbrev Func (n m : ℕ) : Type := BitString n → BitString m

/-- `Perm(n)`: the set of all permutations over `{0, 1}^n` (Definition 1, `main.tex:117`). -/
abbrev Perm (n : ℕ) : Type := Equiv.Perm (BitString n)

/-- Uniform random function `R ←$ Func(n, m)` (Definition 1, `main.tex:117`). -/
noncomputable def urf (n m : ℕ) : PMF (Func n m) :=
  PMF.uniformOfFintype (Func n m)

/-! ### Definition 2: CPA security (`main.tex:119-122`) -/

/-- The Boolean distribution obtained by sampling a uniform key `K ←$ K̂` and running `A` with
oracle access to `F K`. -/
noncomputable def keyedGame {K D R : Type} [Fintype K] [Nonempty K]
    (F : K → D → R) (A : ProbOracleComp (fun _ : D => R) Bool) : Game :=
  ProbComp.eval (PRF.realExperiment F A)

/-- Unsigned CPA distinguishing advantage `|Pr[A^{F_K} ⇒ 1] - Pr[A^{G_{K'}} ⇒ 1]|`
(Definition 2, `main.tex:119-122`). -/
noncomputable def cpaAdvantage {K K' D R : Type} [Fintype K] [Nonempty K]
    [Fintype K'] [Nonempty K'] (F : K → D → R) (G : K' → D → R)
    (A : ProbOracleComp (fun _ : D => R) Bool) : ℝ≥0 :=
  Game.advantage (keyedGame F A) (keyedGame G A)

/-- Signed CPA distinguishing advantage `Pr[A^{F_K} ⇒ 1] - Pr[A^{G_{K'}} ⇒ 1]` as printed in
Definition 2 (`main.tex:121`). -/
noncomputable def cpaAdvantageSigned {K K' D R : Type} [Fintype K] [Nonempty K]
    [Fintype K'] [Nonempty K'] (F : K → D → R) (G : K' → D → R)
    (A : ProbOracleComp (fun _ : D => R) Bool) : ℝ :=
  (keyedGame F A).succProbability - (keyedGame G A).succProbability

theorem abs_cpaAdvantageSigned {K K' D R : Type} [Fintype K] [Nonempty K]
    [Fintype K'] [Nonempty K'] (F : K → D → R) (G : K' → D → R)
    (A : ProbOracleComp (fun _ : D => R) Bool) :
    |cpaAdvantageSigned F G A| = (cpaAdvantage F G A : ℝ) :=
  (Game.coe_advantage _ _).symm

theorem cpaAdvantageSigned_le_cpaAdvantage {K K' D R : Type} [Fintype K] [Nonempty K]
    [Fintype K'] [Nonempty K'] (F : K → D → R) (G : K' → D → R)
    (A : ProbOracleComp (fun _ : D => R) Bool) :
    cpaAdvantageSigned F G A ≤ (cpaAdvantage F G A : ℝ) := by
  rw [← abs_cpaAdvantageSigned]
  exact le_abs_self _

/-! ### Definition 3 & Section 2.3: PRF and Stream-Cipher PRF (`main.tex:123-131, 175-186`) -/

/-- Fixed-length PRF advantage `Adv^{prf}_{F_K}(A)` (Definition 3, `main.tex:125`), reusing
`Cslib.Crypto.PRF.advantage`. -/
noncomputable abbrev prfAdvantage {K D R : Type} [Fintype K] [Nonempty K]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (F : K → D → R) (A : PRF.Adversary D R) : ℝ≥0 :=
  PRF.advantage F A

/-- `prfAdvantage F A` coincides with `cpaAdvantage F id A` where `id` is the uniform random
function on `D → R` (Definition 3, `main.tex:125`). -/
theorem prfAdvantage_eq_cpaAdvantage {K D R : Type} [Fintype K] [Nonempty K]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (F : K → D → R) (A : PRF.Adversary D R) :
    prfAdvantage F A = cpaAdvantage F (fun (f : D → R) => f) A := by
  rfl

/-- A nonce-keyed stream cipher generating up to `M` bits of keystream per `(IV, K)` pair
(Section 2.3, `main.tex:178-186`): `ZUC_l(IV, K)` is `takeBits l (F K IV)` for any `l ≤ M`. -/
abbrev StreamKeyGen (Key : Type) (v M : ℕ) : Type :=
  Key → BitString v → BitString M

/-- Oracle specification for variable-length keystream PRF queries `(IV, l)` with `l ≤ M`,
returning `BitString l`. -/
abbrev StreamQuerySpec (v M : ℕ) : OracleSpec (BitString v × Fin (M + 1)) :=
  fun q => BitString q.2.val

/-- An adaptive adversary with private coins querying a variable-length keystream oracle. -/
abbrev StreamPRFAdversary (v M : ℕ) : Type :=
  ProbOracleComp (StreamQuerySpec v M) Bool

/-- Pathwise query-count and total keystream bit-length budget `(q, σ)` for a
`StreamPRFAdversary` (Definition 3, `main.tex:129-131`). -/
@[expose] def StreamPRFAdversary.IsBounded {v M : ℕ} (A : StreamPRFAdversary v M) (q σ : ℕ) :
    Prop :=
  A.IsQueryBounded q ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun req : BitString v × Fin (M + 1) =>
      req.2.val)) A σ

/-- Real variable-length PRF experiment for a keystream generator `F`. -/
@[expose] noncomputable def streamPrfRealGame {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) (A : StreamPRFAdversary v M) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    A.run fun q => pure (takeBits q.2.val (F key q.1))

/-- Ideal variable-length PRF experiment: a uniform random function `R : BitString v → BitString M`
answers each query `(iv, l)` with its first `l` bits. -/
@[expose] noncomputable def streamPrfIdealGame {v M : ℕ} (A : StreamPRFAdversary v M) : Game :=
  ProbComp.eval do
    let R ← ProbComp.uniform (BitString v → BitString M)
    A.run fun q => pure (takeBits q.2.val (R q.1))

/-- Variable-length PRF distinguishing advantage `Adv^{prf}_F(A)`. -/
@[expose] noncomputable def streamPrfAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) (A : StreamPRFAdversary v M) : ℝ≥0 :=
  Game.advantage (streamPrfRealGame F A) (streamPrfIdealGame A)

theorem streamPrfRealGame_eq_bind {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) (A : StreamPRFAdversary v M) :
    streamPrfRealGame F A =
      (PMF.uniformOfFintype Key).bind fun key =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun q : BitString v × Fin (M + 1) => PMF.pure (takeBits q.2.val (F key q.1))) A := by
  simp only [streamPrfRealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.eval_run, ProbComp.eval_pure]

theorem streamPrfAdvantage_eq_gameAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) (A : StreamPRFAdversary v M) :
    streamPrfAdvantage F A = Game.advantage (streamPrfRealGame F A) (streamPrfIdealGame A) := rfl

/-- Supremum PRF advantage `Adv^{prf}_F(q, σ)` over all adversaries making at most `q` queries
of total keystream length at most `σ` bits (Definition 3, `main.tex:129-131`). -/
noncomputable def streamPrfMaxAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) (q σ : ℕ) : ℝ≥0∞ :=
  ⨆ (A : StreamPRFAdversary v M) (_ : A.IsBounded q σ), (streamPrfAdvantage F A : ℝ≥0∞)

theorem streamPrfAdvantage_le_max {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) {A : StreamPRFAdversary v M} {q σ : ℕ}
    (hA : A.IsBounded q σ) :
    (streamPrfAdvantage F A : ℝ≥0∞) ≤ streamPrfMaxAdvantage F q σ :=
  le_iSup₂ (f := fun (B : StreamPRFAdversary v M) (_ : B.IsBounded q σ) =>
    (streamPrfAdvantage F B : ℝ≥0∞)) A hA

theorem streamPrfMaxAdvantage_mono {Key : Type} [Fintype Key] [Nonempty Key] {v M : ℕ}
    (F : StreamKeyGen Key v M) {q₁ q₂ σ₁ σ₂ : ℕ} (hq : q₁ ≤ q₂) (hσ : σ₁ ≤ σ₂) :
    streamPrfMaxAdvantage F q₁ σ₁ ≤ streamPrfMaxAdvantage F q₂ σ₂ := by
  refine iSup₂_le fun A hA => ?_
  exact streamPrfAdvantage_le_max F ⟨hA.1.mono hq, hA.2.mono hσ⟩

/-- An ideal uniform random keystream generator `id : (BitString v → BitString M) → _` has zero
PRF advantage against every adversary. -/
@[simp] theorem streamPrfAdvantage_ideal_eq_zero {v M : ℕ} (A : StreamPRFAdversary v M) :
    streamPrfAdvantage (fun (R : BitString v → BitString M) => R) A = 0 :=
  Game.advantage_self _

/-- An ideal uniform random keystream generator has zero supremum PRF advantage for every
`(q, σ)`. -/
@[simp] theorem streamPrfMaxAdvantage_ideal_eq_zero {v M : ℕ} (q σ : ℕ) :
    streamPrfMaxAdvantage (fun (R : BitString v → BitString M) => R) q σ = 0 := by
  unfold streamPrfMaxAdvantage
  simp

/-- Embed a fixed-`τ`-bit PRF adversary into a `StreamPRFAdversary v M` (when `τ ≤ M`),
requesting length `τ` on every query. -/
def fixedToStreamPRF {v M : ℕ} (τ : ℕ) (hτ : τ ≤ M)
    (A : PRF.Adversary (BitString v) (BitString τ)) : StreamPRFAdversary v M :=
  ProbOracleComp.simulate (fun iv => ProbOracleComp.query (iv, ⟨τ, Nat.lt_succ_of_le hτ⟩)) A

theorem isBounded_fixedToStreamPRF {v M : ℕ} (τ : ℕ) (hτ : τ ≤ M)
    {A : PRF.Adversary (BitString v) (BitString τ)} {q : ℕ} (hq : A.IsQueryBounded q) :
    (fixedToStreamPRF τ hτ A).IsBounded q (q * τ) := by
  let req (iv : BitString v) : BitString v × Fin (M + 1) := (iv, ⟨τ, Nat.lt_succ_of_le hτ⟩)
  refine ⟨?_, ?_⟩
  · simpa only [fixedToStreamPRF] using
      hq.simulate fun iv =>
        ProbOracleComp.IsQueryBounded.query (spec := StreamQuerySpec v M) (req iv)
  · have hscale : OracleComp.IsCostBounded
        (Sum.elim (fun _ : ℕ => 0) (fun _ : BitString v => τ)) A (q * τ) := by
      induction hq with
      | pure a n => exact .pure a (n * τ)
      | liftBind x cont n _ ih =>
        cases x with
        | inl m =>
          simpa only [Sum.elim_inl, Nat.add_zero] using
            OracleComp.IsCostBounded.liftBind (Sum.inl m) cont (n * τ) ih
        | inr iv =>
          rw [Sum.elim_inr, Nat.add_mul, Nat.one_mul]
          exact OracleComp.IsCostBounded.liftBind (Sum.inr iv) cont (n * τ) ih
    exact ProbOracleComp.isCostBounded_simulate (cost := fun _ => τ)
      (cost' := fun r : BitString v × Fin (M + 1) => r.2.val)
      (fun iv => ProbOracleComp.isCostBounded_query
        (fun r : BitString v × Fin (M + 1) => r.2.val) (req iv))
      hscale

private theorem map_uniform_takeBits {v M τ : ℕ} (hτ : τ ≤ M) :
    (PMF.uniformOfFintype (BitString v → BitString M)).map
        (fun R iv => takeBits τ (R iv)) =
      PMF.uniformOfFintype (BitString v → BitString τ) := by
  let split : BitString M ≃ BitString τ × BitString (M - τ) :=
    { toFun := fun z => (takeBits τ z, fun j => z ⟨τ + j.val, by omega⟩)
      invFun := fun p i => if h : i.val < τ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - τ, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h : i.val < τ
        · simp only [h, ↓reduceDIte]
          exact takeBits_apply_of_lt z i.isLt
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · dsimp only
          rw [takeBits_apply_of_lt _ (show i.val < M by omega)]
          simp only [i.isLt, ↓reduceDIte]
        · have hnot : ¬ (τ + i.val < τ) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega) }
  let fnSplit : (BitString v → BitString M) ≃
      (BitString v → BitString τ) × (BitString v → BitString (M - τ)) :=
    (Equiv.arrowCongr (Equiv.refl (BitString v)) split).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hfst : (fun R : BitString v → BitString M => fun iv => takeBits τ (R iv)) =
      Prod.fst ∘ fnSplit := by
    funext R iv
    rfl
  rw [hfst, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv fnSplit,
    Probability.PMF.uniformOfFintype_prod_map_fst]

/-- Evaluating a fixed-`τ`-bit PRF adversary against `takeBits τ (F K ·)` has the exact same
advantage as evaluating `fixedToStreamPRF τ hτ A` against `F`. -/
theorem prfAdvantage_fixed_eq_streamPrfAdvantage {Key : Type} [Fintype Key] [Nonempty Key]
    {v M τ : ℕ} (hτ : τ ≤ M) (F : StreamKeyGen Key v M)
    (A : PRF.Adversary (BitString v) (BitString τ)) :
    PRF.advantage (fun K iv => takeBits τ (F K iv)) A =
      streamPrfAdvantage F (fixedToStreamPRF τ hτ A) := by
  have hreal : ProbComp.eval (PRF.realExperiment (fun K iv => takeBits τ (F K iv)) A) =
      streamPrfRealGame F (fixedToStreamPRF τ hτ A) := by
    simp only [PRF.eval_realExperiment, streamPrfRealGame, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure, fixedToStreamPRF]
    refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun key => ?_)
    simp only [ProbOracleComp.interpret_simulate, ProbOracleComp.interpret_query]
  have hideal : ProbComp.eval (PRF.idealExperiment A) =
      streamPrfIdealGame (fixedToStreamPRF τ hτ A) := by
    simp only [PRF.eval_idealExperiment, streamPrfIdealGame, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure, fixedToStreamPRF]
    rw [← map_uniform_takeBits (v := v) hτ, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype (BitString v → BitString M)).bind) (funext fun R => ?_)
    simp only [Function.comp_def, ProbOracleComp.interpret_simulate, ProbOracleComp.interpret_query]
  rw [PRF.advantage, streamPrfAdvantage, hreal, hideal]

/-! ### Definition 4: Pseudorandom Generator (`main.tex:133-137`) -/

/-- PRG distinguishing advantage `Adv^{prg}_{KS(r)}(A)` (Definition 4, `main.tex:135`), reusing
`Cslib.Crypto.PRG.Generator.advantage`. -/
noncomputable def prgAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {r : ℕ}
    (KS : Key → BitString r) (A : PRG.Adversary (BitString r)) : ℝ :=
  (PRG.Generator.mk KS).advantage A

/-! ### Definition 5: CCA advantage for keyed permutations (`main.tex:141-145`) -/

/-- Two-oracle specification `(E_K, E_K⁻¹)` on `n`-bit strings
(Definition 5, `main.tex:141-145`). -/
abbrev CcaPermSpec (n : ℕ) : OracleSpec (BitString n ⊕ BitString n) :=
  fun _ => BitString n

/-- CCA experiment running `A` against `(E_K, E_K⁻¹)` for uniform `K ←$ K̂`. -/
noncomputable def ccaPermGame {Key : Type} [Fintype Key] [Nonempty Key] {n : ℕ}
    (E : Key → Perm n) (A : ProbOracleComp (CcaPermSpec n) Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    A.run fun q => match q with
      | .inl x => pure (E key x)
      | .inr y => pure ((E key).symm y)

/-- CCA distinguishing advantage `Adv^{cca}_{E_K, G_{K'}}(A)` (Definition 5, `main.tex:143`). -/
noncomputable def ccaAdvantage {K K' : Type} [Fintype K] [Nonempty K] [Fintype K'] [Nonempty K']
    {n : ℕ} (E : K → Perm n) (G : K' → Perm n) (A : ProbOracleComp (CcaPermSpec n) Bool) : ℝ≥0 :=
  Game.advantage (ccaPermGame E A) (ccaPermGame G A)

/-! ### AEAD Query Structures & Conversion Helpers -/

/-- Convert a bit list `s` to a fixed-length `BitString s.length`. -/
@[expose] def listToBitString (s : List Bool) : BitString s.length :=
  fun i => s[i.val]

theorem listToBitString_apply (s : List Bool) (i : Fin s.length) :
    listToBitString s i = s[i.val] := rfl

@[simp] theorem ofFn_listToBitString (s : List Bool) :
    List.ofFn (listToBitString s) = s := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp [listToBitString]

@[simp] theorem listToBitString_ofFn {n : ℕ} (x : BitString n) :
    listToBitString (List.ofFn x) =
      fun i => x ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩ := by
  funext i
  simp [listToBitString]

/-- Valid AEAD encryption query `(N, A, P)` satisfying `|A| < 2^{64}`, `|P| < 2^{64}`, and
`GHASH` block length `(gcmHashInput A P).length ≤ L` (`main.tex:204-215, 302`). -/
@[ext]
structure EncQuery (v L : ℕ) where
  /-- Nonce / initialization vector `N ∈ {0, 1}^v`. -/
  nonce : BitString v
  /-- Associated data `A ∈ {0, 1}^*`. -/
  ad : List Bool
  /-- Plaintext `P ∈ {0, 1}^*`. -/
  pt : List Bool
  /-- Standing length bound `|A| < 2^{64}`. -/
  ad_lt : ad.length < 2 ^ 64
  /-- Standing length bound `|P| < 2^{64}`. -/
  pt_lt : pt.length < 2 ^ 64
  /-- Block count bound `⌈|A|/128⌉ + ⌈|P|/128⌉ + 1 ≤ L`. -/
  blocks_le : (gcmHashInput ad pt).length ≤ L
  deriving DecidableEq

/-- Plaintext length is bounded by `128 * L`. -/
theorem EncQuery.pt_length_le {v L : ℕ} (q : EncQuery v L) : q.pt.length ≤ 128 * L := by
  have h := q.blocks_le
  rw [length_gcmHashInput] at h
  omega

/-- Associated data length is bounded by `128 * L`. -/
theorem EncQuery.ad_length_le {v L : ℕ} (q : EncQuery v L) : q.ad.length ≤ 128 * L := by
  have h := q.blocks_le
  rw [length_gcmHashInput] at h
  omega

/-- Injective encoding of `EncQuery v L` into a finite dependent product. -/
def encQueryEncode {v L : ℕ} (q : EncQuery v L) :
    BitString v × (Σ l : Fin (128 * L + 1), BitString l.val) ×
      (Σ l : Fin (128 * L + 1), BitString l.val) :=
  (q.nonce,
    ⟨⟨q.ad.length, Nat.lt_succ_of_le q.ad_length_le⟩, listToBitString q.ad⟩,
    ⟨⟨q.pt.length, Nat.lt_succ_of_le q.pt_length_le⟩, listToBitString q.pt⟩)

/-- `encQueryEncode` is injective. -/
theorem encQueryEncode_injective {v L : ℕ} :
    Function.Injective (encQueryEncode (v := v) (L := L)) := by
  intro q₁ q₂ h
  have hN : q₁.nonce = q₂.nonce := congrArg Prod.fst h
  have hA : (⟨⟨q₁.ad.length, Nat.lt_succ_of_le q₁.ad_length_le⟩, listToBitString q₁.ad⟩ :
      Σ l : Fin (128 * L + 1), BitString l.val) =
      ⟨⟨q₂.ad.length, Nat.lt_succ_of_le q₂.ad_length_le⟩, listToBitString q₂.ad⟩ :=
    congrArg (fun p => p.2.1) h
  have hP : (⟨⟨q₁.pt.length, Nat.lt_succ_of_le q₁.pt_length_le⟩, listToBitString q₁.pt⟩ :
      Σ l : Fin (128 * L + 1), BitString l.val) =
      ⟨⟨q₂.pt.length, Nat.lt_succ_of_le q₂.pt_length_le⟩, listToBitString q₂.pt⟩ :=
    congrArg (fun p => p.2.2) h
  have hA_len : q₁.ad.length = q₂.ad.length := by
    have := congrArg (fun s => s.1.val) hA
    simpa using this
  have hP_len : q₁.pt.length = q₂.pt.length := by
    have := congrArg (fun s => s.1.val) hP
    simpa using this
  have hA_eq : q₁.ad = q₂.ad := by
    rw [← ofFn_listToBitString q₁.ad, ← ofFn_listToBitString q₂.ad]
    have := congrArg (fun s : Σ l : Fin (128 * L + 1), BitString l.val => List.ofFn s.2) hA
    simpa using this
  have hP_eq : q₁.pt = q₂.pt := by
    rw [← ofFn_listToBitString q₁.pt, ← ofFn_listToBitString q₂.pt]
    have := congrArg (fun s : Σ l : Fin (128 * L + 1), BitString l.val => List.ofFn s.2) hP
    simpa using this
  exact EncQuery.ext hN hA_eq hP_eq

noncomputable instance instFintypeEncQuery {v L : ℕ} : Fintype (EncQuery v L) :=
  Fintype.ofInjective encQueryEncode encQueryEncode_injective

/-- Empty encryption query `(0^v, ε, ε)` witnessing non-emptiness whenever `1 ≤ L`. -/
def EncQuery.empty (v L : ℕ) (hL : 1 ≤ L) : EncQuery v L where
  nonce := 0
  ad := []
  pt := []
  ad_lt := by norm_num
  pt_lt := by norm_num
  blocks_le := by rw [length_gcmHashInput]; simpa

/-- Valid AEAD decryption query `(N, A, C, Tag)` with `|A| < 2^{64}`, `|C| < 2^{64}`, and
`GHASH` block length `(gcmHashInput A C).length ≤ L` (`main.tex:252, 276, 302`). -/
@[ext]
structure DecQuery (v τ L : ℕ) where
  /-- Nonce / initialization vector `N ∈ {0, 1}^v`. -/
  nonce : BitString v
  /-- Associated data `A ∈ {0, 1}^*`. -/
  ad : List Bool
  /-- Ciphertext `C ∈ {0, 1}^*`. -/
  ct : List Bool
  /-- Authentication tag `Tag ∈ {0, 1}^τ`. -/
  tag : BitString τ
  /-- Standing length bound `|A| < 2^{64}`. -/
  ad_lt : ad.length < 2 ^ 64
  /-- Standing length bound `|C| < 2^{64}`. -/
  ct_lt : ct.length < 2 ^ 64
  /-- Block count bound `⌈|A|/128⌉ + ⌈|C|/128⌉ + 1 ≤ L`. -/
  blocks_le : (gcmHashInput ad ct).length ≤ L
  deriving DecidableEq

/-- Ciphertext length is bounded by `128 * L`. -/
theorem DecQuery.ct_length_le {v τ L : ℕ} (q : DecQuery v τ L) : q.ct.length ≤ 128 * L := by
  have h := q.blocks_le
  rw [length_gcmHashInput] at h
  omega

/-- Construct the `DecQuery` corresponding to an encryption query `q` and its output `(c, t)`. -/
@[expose] def mkDecQuery {v τ L : ℕ} (q : EncQuery v L) (c : BitString q.pt.length)
    (t : BitString τ) : DecQuery v τ L where
  nonce := q.nonce
  ad := q.ad
  ct := List.ofFn c
  tag := t
  ad_lt := q.ad_lt
  ct_lt := by simpa only [List.length_ofFn] using q.pt_lt
  blocks_le := by
    rw [length_gcmHashInput, List.length_ofFn]
    simpa only [length_gcmHashInput] using q.blocks_le

@[simp] theorem mkDecQuery_nonce {v τ L : ℕ} (q : EncQuery v L) (c : BitString q.pt.length)
    (t : BitString τ) : (mkDecQuery q c t).nonce = q.nonce := rfl

@[simp] theorem mkDecQuery_ad {v τ L : ℕ} (q : EncQuery v L) (c : BitString q.pt.length)
    (t : BitString τ) : (mkDecQuery q c t).ad = q.ad := rfl

@[simp] theorem mkDecQuery_ct {v τ L : ℕ} (q : EncQuery v L) (c : BitString q.pt.length)
    (t : BitString τ) : (mkDecQuery q c t).ct = List.ofFn c := rfl

@[simp] theorem mkDecQuery_tag {v τ L : ℕ} (q : EncQuery v L) (c : BitString q.pt.length)
    (t : BitString τ) : (mkDecQuery q c t).tag = t := rfl

/-- Encryption oracle specification: on `q : EncQuery v L`, returns `(C, Tag)` with `|C| = |P|`. -/
abbrev AeadEncSpec (v τ L : ℕ) : OracleSpec (EncQuery v L) :=
  fun q => BitString q.pt.length × BitString τ

/-- Decryption oracle specification: on `q : DecQuery v τ L`, returns `some P` (with `|P| = |C|`)
or `none` (`⊥`). -/
abbrev AeadDecSpec (v τ L : ℕ) : OracleSpec (DecQuery v τ L) :=
  fun q => Option (BitString q.ct.length)

/-- Combined CCA oracle specification `(AEnc, ADec)` for AEAD schemes. -/
abbrev AeadCcaSpec (v τ L : ℕ) : OracleSpec (EncQuery v L ⊕ DecQuery v τ L) :=
  AeadEncSpec v τ L ⊕ₒ AeadDecSpec v τ L

/-! ### Structural Adversary Admissibility & Resource Budgets -/

/-- Structural nonce-respecting predicate for CPA encryption adversaries starting from an already
used nonce list `seen`: every encryption query uses a nonce not in `seen`. -/
@[expose] def NonceRespectingFrom {v τ L : ℕ} {α : Type} :
    List (BitString v) → ProbOracleComp (AeadEncSpec v τ L) α → Prop
  | _, .pure _ => True
  | seen, .liftBind (.inl _) cont => ∀ i, NonceRespectingFrom seen (cont i)
  | seen, .liftBind (.inr q) cont =>
      q.nonce ∉ seen ∧ ∀ r, NonceRespectingFrom (q.nonce :: seen) (cont r)

/-- A CPA adversary is nonce-respecting (`main.tex:147-152`) when all encryption queries carry
distinct nonces along every execution path. -/
@[expose] def IsNonceRespecting {v τ L : ℕ} {α : Type}
    (A : ProbOracleComp (AeadEncSpec v τ L) α) : Prop :=
  NonceRespectingFrom [] A

/-- Structural predicate for Theorem 3(a) (`main.tex:592`): the least significant `v - τ` bits of
the nonce `N` are never reused across encryption queries. -/
@[expose] def LowBitsNonceRespectingFrom {v τ L : ℕ} (hτ : τ ≤ v) {α : Type} :
    List (BitString (v - τ)) → ProbOracleComp (AeadEncSpec v τ L) α → Prop
  | _, .pure _ => True
  | seen, .liftBind (.inl _) cont => ∀ i, LowBitsNonceRespectingFrom hτ seen (cont i)
  | seen, .liftBind (.inr q) cont =>
      let low : BitString (v - τ) := fun j => q.nonce ⟨τ + j.val, by omega⟩
      low ∉ seen ∧ ∀ r, LowBitsNonceRespectingFrom hτ (low :: seen) (cont r)

/-- A CPA adversary never reuses the least significant `v - τ` bits of `N` (`main.tex:592`). -/
@[expose] def IsLowBitsNonceRespecting {v τ L : ℕ} (hτ : τ ≤ v) {α : Type}
    (A : ProbOracleComp (AeadEncSpec v τ L) α) : Prop :=
  LowBitsNonceRespectingFrom hτ [] A

/-- Structural nonce-respecting predicate for CCA adversaries (`main.tex:278`): encryption queries
never repeat a nonce, while decryption queries may repeat nonces freely. -/
@[expose] def CcaNonceRespectingFrom {v τ L : ℕ} {α : Type} :
    List (BitString v) → ProbOracleComp (AeadCcaSpec v τ L) α → Prop
  | _, .pure _ => True
  | seen, .liftBind (.inl _) cont => ∀ i, CcaNonceRespectingFrom seen (cont i)
  | seen, .liftBind (.inr (.inl q)) cont =>
      q.nonce ∉ seen ∧ ∀ r, CcaNonceRespectingFrom (q.nonce :: seen) (cont r)
  | seen, .liftBind (.inr (.inr _)) cont =>
      ∀ r, CcaNonceRespectingFrom seen (cont r)

/-- A CCA adversary is nonce-respecting on encryption queries (`main.tex:278`). -/
@[expose] def IsCcaNonceRespecting {v τ L : ℕ} {α : Type}
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) : Prop :=
  CcaNonceRespectingFrom [] A

/-- Structural mrAEAD validity predicate (`main.tex:168, 280`): the adversary never submits the
same encryption triple `(N, A, P)` twice, and never submits an already-returned encryption tuple
`(N, A, C, T)` to the decryption oracle. -/
@[expose] def MrAeadValidFrom {v τ L : ℕ} {α : Type} :
    List (EncQuery v L) → List (DecQuery v τ L) → ProbOracleComp (AeadCcaSpec v τ L) α → Prop
  | _, _, .pure _ => True
  | encSeen, decForbid, .liftBind (.inl _) cont =>
      ∀ i, MrAeadValidFrom encSeen decForbid (cont i)
  | encSeen, decForbid, .liftBind (.inr (.inl q)) cont =>
      q ∉ encSeen ∧ ∀ r, MrAeadValidFrom (q :: encSeen) (mkDecQuery q r.1 r.2 :: decForbid) (cont r)
  | encSeen, decForbid, .liftBind (.inr (.inr q)) cont =>
      q ∉ decForbid ∧ ∀ r, MrAeadValidFrom encSeen decForbid (cont r)

/-- An mrAEAD adversary satisfies the standard non-triviality conditions (`main.tex:168, 280`). -/
@[expose] def IsMrAeadValid {v τ L : ℕ} {α : Type} (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    Prop :=
  MrAeadValidFrom [] [] A

/-- Encryption query count and total plaintext bit-length budget `(q, σ)` for CPA adversaries. -/
@[expose] def IsEncBounded {v τ L : ℕ} {α : Type} (A : ProbOracleComp (AeadEncSpec v τ L) α)
    (q σ : ℕ) : Prop :=
  A.IsQueryBounded q ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun req : EncQuery v L => req.pt.length)) A σ

/-- Separate encryption/decryption query counts and bit-length budgets `(qE, qD, σE, σD)` for CCA
adversaries (`main.tex:295, 463, 605`). -/
@[expose] def IsCcaBounded {v τ L : ℕ} {α : Type} (A : ProbOracleComp (AeadCcaSpec v τ L) α)
    (qE qD σE σD : ℕ) : Prop :=
  OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A qE ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qD ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun q : EncQuery v L => q.pt.length) (fun _ => 0))) A σE ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun q : DecQuery v τ L => q.ct.length))) A σD

/-! ### Definitions 6, 7, 8: AEAD Security Games (`main.tex:149-169`) -/

/-- Real nAEAD privacy experiment `A^{AEnc_K}` (Definition 6, `main.tex:151`). -/
@[expose] noncomputable def naeadPrivRealGame {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    A.run fun q => pure (enc key q)

/-- Ideal nAEAD privacy experiment `A^$` returning independent uniform `(C, Tag)` of length
`(|P|, τ)` on each query (Definition 6, `main.tex:147-151`). -/
@[expose] noncomputable def naeadPrivIdealGame {v τ L : ℕ}
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : Game :=
  ProbComp.eval (A.run fun q => ProbComp.uniform (BitString q.pt.length × BitString τ))

/-- Privacy advantage `Adv^{priv}_{nAEAD}(A)` (Definition 6, `main.tex:151`). -/
@[expose] noncomputable def naeadPrivAdvantage {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : ℝ≥0 :=
  Game.advantage (naeadPrivRealGame enc A) (naeadPrivIdealGame A)

/-- Stateful authenticity challenger oracle tracking the encryption response log and latching
`forged := true` whenever a fresh decryption query returns `some _` (Definition 7,
`main.tex:157-162`). -/
@[expose] def naeadAuthOracle {Key : Type} {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (key : Key) (q : EncQuery v L ⊕ DecQuery v τ L) :
    StateT (List (DecQuery v τ L) × Bool) ProbComp (AeadCcaSpec v τ L q) :=
  match q with
  | .inl eq => fun st =>
    let res := enc key eq
    pure (res, (mkDecQuery eq res.1 res.2 :: st.1, st.2))
  | .inr dq => fun st =>
    let res := dec key dq
    let hit := res.isSome && decide (dq ∉ st.1)
    pure (res, (st.1, st.2 || hit))

/-- Authenticity experiment returning `true` iff the CCA adversary forges (Definition 7,
`main.tex:159-162`). -/
@[expose] noncomputable def naeadAuthGame {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    {α : Type}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    let (_, st) ← (A.runState (naeadAuthOracle enc dec key)).run ([], false)
    return st.2

/-- Authenticity advantage `Adv^{auth}_{nAEAD}(A) = Pr[A^{AEnc_K, ADec_K} forges]`
(Definition 7, `main.tex:159`). -/
@[expose] noncomputable def naeadAuthAdvantage {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L : ℕ} {α : Type}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) : ℝ≥0 :=
  (naeadAuthGame enc dec A).succProbability

/-- Real mrAEAD experiment `A^{AEnc_K, ADec_K}` (Definition 8, `main.tex:166`). -/
@[expose] noncomputable def mrAeadRealGame {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    A.run fun q => match q with
      | .inl eq => pure (enc key eq)
      | .inr dq => pure (dec key dq)

/-- Ideal mrAEAD experiment `A^{$, ⊥}` returning independent uniform `(C, Tag)` on encryption
queries and `⊥` (`none`) on all decryption queries (Definition 8, `main.tex:166-168`). -/
@[expose] noncomputable def mrAeadIdealGame {v τ L : ℕ}
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : Game :=
  ProbComp.eval (A.run fun q => match q with
    | .inl eq => ProbComp.uniform (BitString eq.pt.length × BitString τ)
    | .inr _ => pure none)

/-- mrAEAD distinguishing advantage `Adv^{mrAEAD}(A)` (Definition 8, `main.tex:166`). -/
@[expose] noncomputable def mrAeadAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : ℝ≥0 :=
  Game.advantage (mrAeadRealGame enc dec A) (mrAeadIdealGame A)

theorem naeadPrivRealGame_eq_bind {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    naeadPrivRealGame enc A =
      (PMF.uniformOfFintype Key).bind fun key =>
        ProbComp.eval (A.run fun q => pure (enc key q)) := by
  simp only [naeadPrivRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]

theorem naeadPrivIdealGame_eq_interpret {v τ L : ℕ}
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    naeadPrivIdealGame A =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun q : EncQuery v L => PMF.uniformOfFintype (BitString q.pt.length × BitString τ)) A := by
  simp only [naeadPrivIdealGame, ProbOracleComp.eval_run, ProbComp.eval_uniform]

theorem naeadPrivIdealGame_eq_eval {v τ L : ℕ}
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    naeadPrivIdealGame A =
      ProbComp.eval (A.run fun q => ProbComp.uniform (BitString q.pt.length × BitString τ)) := rfl

theorem naeadPrivAdvantage_eq_gameAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    naeadPrivAdvantage enc A = Game.advantage (naeadPrivRealGame enc A) (naeadPrivIdealGame A) :=
  rfl

theorem naeadAuthOracle_inl {Key : Type} {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (key : Key) (eq : EncQuery v L) (st : List (DecQuery v τ L) × Bool) :
    naeadAuthOracle enc dec key (.inl eq) st =
      pure (enc key eq, (mkDecQuery eq (enc key eq).1 (enc key eq).2 :: st.1, st.2)) := rfl

theorem naeadAuthOracle_inr {Key : Type} {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (key : Key) (dq : DecQuery v τ L) (st : List (DecQuery v τ L) × Bool) :
    naeadAuthOracle enc dec key (.inr dq) st =
      pure (dec key dq, (st.1, st.2 || ((dec key dq).isSome && decide (dq ∉ st.1)))) := rfl

theorem naeadAuthGame_eq_bind {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ} {α : Type}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    naeadAuthGame enc dec A =
      (PMF.uniformOfFintype Key).bind fun key =>
        (ProbComp.eval ((A.runState (naeadAuthOracle enc dec key)).run ([], false))).bind
          fun x => PMF.pure x.2.2 := by
  simp only [naeadAuthGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

theorem naeadAuthAdvantage_eq_succProbability {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L : ℕ} {α : Type}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    naeadAuthAdvantage enc dec A = (naeadAuthGame enc dec A).succProbability := rfl

theorem mrAeadRealGame_eq_bind {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    mrAeadRealGame enc dec A =
      (PMF.uniformOfFintype Key).bind fun key =>
        ProbComp.eval (A.run fun q => match q with
          | .inl eq => pure (enc key eq)
          | .inr dq => pure (dec key dq)) := by
  simp only [mrAeadRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]

theorem mrAeadIdealGame_eq_eval {v τ L : ℕ}
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    mrAeadIdealGame A = ProbComp.eval (A.run fun q => match q with
      | .inl eq => ProbComp.uniform (BitString eq.pt.length × BitString τ)
      | .inr _ => pure none) := rfl

theorem mrAeadAdvantage_eq_gameAdvantage {Key : Type} [Fintype Key] [Nonempty Key] {v τ L : ℕ}
    (enc : Key → (q : EncQuery v L) → BitString q.pt.length × BitString τ)
    (dec : Key → (q : DecQuery v τ L) → Option (BitString q.ct.length))
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    mrAeadAdvantage enc dec A = Game.advantage (mrAeadRealGame enc dec A) (mrAeadIdealGame A) := rfl

/-! ### `ε`-AXU Hash Function (`main.tex:170-174`) -/

/-- An `ε`-AXU (Almost XOR Universal) keyed hash function on `n`-bit strings (`main.tex:172`),
reusing `Cslib.Probability.IsDeltaUniversalHash` (since subtraction on `BitString n` is XOR). -/
abbrev IsAXUHash {K D : Type*} {n : ℕ} (seed : PMF K) (H : K → D → BitString n) (ε : ℝ≥0∞) : Prop :=
  IsDeltaUniversalHash seed H ε

/-! ### Section 5: Key Derivation `DeriveKey` (`main.tex:620-638`) -/

/-- `DeriveKey(IV_0, K_0)` (`main.tex:623-625`): derives a 128-bit GHASH key `H` and a `k`-bit
cipher key `K` via `H ∥ K = ZUC_{128 + k}(IV_0, K_0)`. -/
@[expose] def deriveKey {v k : ℕ} (ZUC : BitString k → BitString v → BitString (128 + k))
    (iv0 : BitString v) (K0 : BitString k) : BitString 128 × BitString k :=
  (BitString.fstBits (ZUC K0 iv0), BitString.sndBits (ZUC K0 iv0))

/-- Section 5 security reduction for `DeriveKey`: replacing the derived pair `(H, K)` with two
independent uniform keys `(H, K) ←$ {0,1}^{128} × {0,1}^k` changes the acceptance probability of
any test `D` by at most the PRG advantage of `K_0 ↦ ZUC_{128 + k}(IV_0, K_0)`. -/
theorem deriveKey_indistinguishable_uniform {v k : ℕ}
    (ZUC : BitString k → BitString v → BitString (128 + k))
    (iv0 : BitString v) (D : BitString 128 × BitString k → PMF Bool) :
    (Game.advantage
        ((PMF.uniformOfFintype (BitString k)).bind fun K0 => D (deriveKey ZUC iv0 K0))
        ((PMF.uniformOfFintype (BitString 128 × BitString k)).bind D) : ℝ) =
      prgAdvantage (fun K0 => ZUC K0 iv0)
        (fun z => D (BitString.fstBits z, BitString.sndBits z)) := by
  let splitEquiv : BitString (128 + k) ≃ BitString 128 × BitString k :=
    (Fin.appendEquiv 128 k).symm
  have hreal : ((PMF.uniformOfFintype (BitString k)).bind fun K0 => D (deriveKey ZUC iv0 K0)) =
      (PRG.Generator.mk (fun K0 => ZUC K0 iv0)).realExperiment
        (fun z => D (BitString.fstBits z, BitString.sndBits z)) :=
    (PMF.bind_map (PMF.uniformOfFintype (BitString k)) (fun K0 => ZUC K0 iv0)
      (fun z => D (BitString.fstBits z, BitString.sndBits z))).symm
  have hideal : ((PMF.uniformOfFintype (BitString 128 × BitString k)).bind D) =
      PRG.Generator.idealExperiment
        (fun z => D (BitString.fstBits z, BitString.sndBits z)) := by
    change ((PMF.uniformOfFintype (BitString 128 × BitString k)).bind D) =
      (PMF.uniformOfFintype (BitString (128 + k))).bind
        (fun z => D (BitString.fstBits z, BitString.sndBits z))
    rw [← PMF.uniformOfFintype_map_equiv splitEquiv, PMF.bind_map]
    rfl
  rw [Game.coe_advantage, prgAdvantage]
  change |(((PMF.uniformOfFintype (BitString k)).bind fun K0 =>
      D (deriveKey ZUC iv0 K0)) true).toReal -
    (((PMF.uniformOfFintype (BitString 128 × BitString k)).bind D) true).toReal| =
    |(((PRG.Generator.mk (fun K0 => ZUC K0 iv0)).realExperiment
      (fun z => D (BitString.fstBits z, BitString.sndBits z))) true).toReal -
    ((PRG.Generator.idealExperiment
      (fun z => D (BitString.fstBits z, BitString.sndBits z))) true).toReal|
  rw [hreal, hideal]

end Papers.arxiv_2111_05117
