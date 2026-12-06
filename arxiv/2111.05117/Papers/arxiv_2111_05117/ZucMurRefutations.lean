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

public import Papers.arxiv_2111_05117.ZucGxm
public import Papers.arxiv_2111_05117.ZucMur
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Lemma 1, Theorem 2, and Theorem 3 for Single-Key `ZUC-MUR`

This module formalizes concrete counterexamples showing that when `ZUC-MUR` uses a single ZUC key
`K₁ = K₂ = K` as specified in Section 4.2 (`main.tex`, lines 404,
408–447, and 504), the claimed security bounds of **Lemma 1** (`main.tex:506-509`), **Theorem 2**
(`main.tex:463-473`), and **Theorem 3** (privacy (a), privacy (b), and authenticity;
`main.tex:590-614`) are false under all standing and local hypotheses of the paper (even when `ZUC`
is modeled as an ideal uniform random keystream generator with zero PRF advantage):

1. **Deterministic forgery attack (`murForgeAdversary`)**: With `q_E = 1`, `q_D = 1`, `σ_E = τ`,
   `σ_D = 0`, and `L = 2`:
   * Query `Enc(0^v, ε, 0^τ)` to receive `(C₁, T₁)`, where `C₁ = ZUC_τ(Conv(T₁), K)`.
   * Query `Dec(Conv(T₁), ε, ε, C₁)`. Because `GHASH_H(ε, ε) = 0^{128}` (`zucGhash_nil_nil`),
     `IV₂ = Conv(0^{128}) ⊕ Conv(T₁) = Conv(T₁)`, so `Tag' = ZUC_τ(Conv(T₁), K) = C₁`, and
     decryption succeeds (`some ε`) with probability `1` for every key `(H, K)` and every `ZUC`.
   * Because `|ε| = 0 ≠ τ = |C₁|`, the decryption query is strictly fresh (`IsMrAeadValid`), and
     there is only one encryption query (`IsCcaNonceRespecting`).
   * This yields `mrAeadAdvantage = 1` and `naeadAuthAdvantage = 1`, refuting **Theorem 2**
     (`theorem2_zucMur_singleKey_refuted`), **Lemma 1** (`lemma1_zucMur_singleKey_refuted`), and
     **Theorem 3 (Authenticity)** (`theorem3_zucMur_singleKey_authenticity_refuted`).

2. **Single-query privacy distinguisher (`murSingleQueryPrivacyAdversary` and
   `murRandNoncePrivacyAdversary`)**: With `q_E = 1`, `σ_E = τ`, `L = 2`, querying `(N, ε, 0^τ)`
   (for fixed `N = 0^v` or uniform random `N ←$ {0,1}^v`) and testing `C = Tag`:
   * By `map_uniform_zucGhash_nil_zeros`, `Y = GHASH_H(ε, 0^τ)` is exactly uniform on `{0,1}^{128}`.
   * The nonce `N` cancels in `IV₁ ⊕ IV₂ = Conv(Tag) ⊕ Conv(Y)`, so `IV₁ = IV₂` holds iff
     `Y = Conv_{128}(Tag)`, which occurs with exact probability `2^{-128}` regardless of `N`.
   * Under ideal `ZUC`, `Pr_real[C = Tag] = 2^{-τ} + 2^{-128}(1 - 2^{-τ})` whereas
     `Pr_ideal[C = Tag] = 2^{-τ}`, giving exact privacy advantage `(1 - 2^{-τ}) / 2^{128} > 0`.
   * This refutes **Theorem 3(a)** (`theorem3a_zucMur_singleKey_privacy_refuted`) and
     **Theorem 3(b)** (`theorem3b_zucMur_singleKey_randNonce_privacy_refuted`).

Concrete standing-hypothesis non-vacuity witnesses on the paper's `GF(2^{128})` carrier `GCMField`
(`gcmBitEquiv`) for both ZUC-128 (`v = 128, τ = 128`) and ZUC-256 (`v = 184, τ = 128`) are proved
at the end of the module. The repaired two-independent-key composition (`K₁, K₂` independent) is
proved in `Papers.arxiv_2111_05117.ZucMurTwoKey`.

## Main definitions

* `Papers.arxiv_2111_05117.murForgeAdversary`: deterministic `(q_E = 1, q_D = 1)` forgery
  adversary against single-key `ZUC-MUR`.
* `Papers.arxiv_2111_05117.murSingleQueryPrivacyAdversary`: deterministic-nonce single-query
  privacy adversary against single-key `ZUC-MUR`.
* `Papers.arxiv_2111_05117.murRandNoncePrivacyAdversary`: random-nonce single-query privacy
  adversary against single-key `ZUC-MUR`.

## Main results

* `Papers.arxiv_2111_05117.zucMur_singleKey_mrAeadAdvantage_eq_one`,
  `Papers.arxiv_2111_05117.zucMur_singleKey_naeadAuthAdvantage_eq_one`: exact advantage `1` for
  every keystream generator `ZUC`.
* `Papers.arxiv_2111_05117.theorem2_zucMur_singleKey_refuted`: refutation of Theorem 2.
* `Papers.arxiv_2111_05117.lemma1_zucMur_singleKey_refuted`: refutation of Lemma 1.
* `Papers.arxiv_2111_05117.theorem3_zucMur_singleKey_authenticity_refuted`: refutation of
  Theorem 3 (Authenticity).
* `Papers.arxiv_2111_05117.theorem3a_zucMur_singleKey_privacy_refuted`,
  `Papers.arxiv_2111_05117.theorem3b_zucMur_singleKey_randNonce_privacy_refuted`: refutations of
  Theorem 3(a) and Theorem 3(b).
* `Papers.arxiv_2111_05117.zucMur_refutations_nonvacuous_zuc128`,
  `Papers.arxiv_2111_05117.zucMur_refutations_nonvacuous_zuc256`: concrete `GCMField` witnesses.
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Attack A: Deterministic 1-Query Forgery Against Single-Key `ZUC-MUR` -/

/-- Encryption query `(N, ε, 0^τ)` parameterized by an arbitrary nonce `N ∈ {0,1}^v`, with
`τ ≤ 128` and `2 ≤ L`. -/
@[expose] def murZeroPtEncQuery {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L)
    (N : BitString v) : EncQuery v L where
  nonce := N
  ad := []
  pt := List.replicate τ false
  ad_lt := by norm_num
  pt_lt := by
    rw [List.length_replicate]
    omega
  blocks_le := by
    rw [length_gcmHashInput, List.length_nil, List.length_replicate]
    omega

/-- Encryption query `(0^v, ε, 0^τ)` used by `murForgeAdversary` and
`murSingleQueryPrivacyAdversary`. -/
@[expose] def murForgeEncQuery {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) : EncQuery v L :=
  murZeroPtEncQuery hτ hL 0

/-- Forged decryption query `(Conv(t), ε, ε, c)` constructed from the encryption output `(c, t)` of
`murForgeEncQuery`. -/
@[expose] def murForgeDecQuery {v τ L : ℕ} (hL : 2 ≤ L)
    (c : BitString (List.replicate τ false).length) (t : BitString τ) : DecQuery v τ L where
  nonce := conv t
  ad := []
  ct := []
  tag := fun i => c ⟨i.val, by simpa only [List.length_replicate] using i.isLt⟩
  ad_lt := by norm_num
  ct_lt := by norm_num
  blocks_le := by
    rw [length_gcmHashInput, List.length_nil]
    omega

/-- Deterministic `(q_E = 1, q_D = 1, σ_E = τ, σ_D = 0)` CCA forgery adversary against single-key
`ZUC-MUR`: encrypts `(0^v, ε, 0^τ)` to obtain `(c, t)`, then decrypts `(Conv(t), ε, ε, c)` and
outputs `1` iff decryption succeeds. -/
@[expose] def murForgeAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    ProbOracleComp (AeadCcaSpec v τ L) Bool := do
  let res ← ProbOracleComp.query (spec := AeadCcaSpec v τ L) (Sum.inl (murForgeEncQuery hτ hL))
  let dec ← ProbOracleComp.query (spec := AeadCcaSpec v τ L)
    (Sum.inr (murForgeDecQuery hL res.1 res.2))
  return dec.isSome

private theorem murForgeDecQuery_ne_mkDecQuery {v τ L : ℕ} (hτ0 : 0 < τ) (hτ : τ ≤ 128)
    (hL : 2 ≤ L) (c : BitString (List.replicate τ false).length) (t : BitString τ) :
    murForgeDecQuery (v := v) hL c t ≠ mkDecQuery (murForgeEncQuery hτ hL) c t := by
  intro h
  have hlen := congrArg (fun q : DecQuery v τ L => q.ct.length) h
  simp only [murForgeDecQuery, mkDecQuery_ct, murForgeEncQuery, murZeroPtEncQuery,
    List.length_nil, List.length_ofFn, List.length_replicate] at hlen
  omega

/-- `murForgeAdversary` satisfies `IsMrAeadValid` whenever `0 < τ` (its decryption query has
empty ciphertext `|ε| = 0 ≠ τ = |C₁|`). -/
theorem isMrAeadValid_murForgeAdversary {v τ L : ℕ} (hτ0 : 0 < τ) (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsMrAeadValid (murForgeAdversary (v := v) hτ hL) := by
  refine ⟨List.not_mem_nil, fun res => ?_⟩
  refine ⟨?_, fun _ => trivial⟩
  simp only [List.mem_singleton]
  exact murForgeDecQuery_ne_mkDecQuery hτ0 hτ hL res.1 res.2

/-- `murForgeAdversary` satisfies `IsCcaNonceRespecting` (it makes only one encryption query). -/
theorem isCcaNonceRespecting_murForgeAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsCcaNonceRespecting (murForgeAdversary (v := v) hτ hL) :=
  ⟨List.not_mem_nil, fun _ _ => trivial⟩

/-- `murForgeAdversary` has exact CCA resource budget `(q_E = 1, q_D = 1, σ_E = τ, σ_D = 0)`. -/
theorem isCcaBounded_murForgeAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsCcaBounded (murForgeAdversary (v := v) hτ hL) 1 1 τ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun res =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun d =>
        OracleComp.IsCostBounded.pure d.isSome _⟩⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun res =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun d =>
        OracleComp.IsCostBounded.pure d.isSome _⟩⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp [murForgeEncQuery, murZeroPtEncQuery],
      fun res => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun d =>
        OracleComp.IsCostBounded.pure d.isSome _⟩⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun res =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp [murForgeDecQuery], fun d =>
        OracleComp.IsCostBounded.pure d.isSome _⟩⟩

private theorem listToBitString_replicate_false (n : ℕ) :
    listToBitString (List.replicate n false) = 0 := by
  funext i
  change (List.replicate n false)[i.val] = false
  simp

private theorem zucMurEnc_murZeroPtEncQuery {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hL : 2 ≤ L)
    (key : BitString 128 × Key) (N : BitString v) :
    let res := zucMurEnc (τ := τ) ZUC e key (murZeroPtEncQuery hτ hL N)
    let t := takeBits τ (ZUC key.2 (conv (zucGhash e key.1 [] (List.replicate τ false)) + N))
    res.2 = t ∧
      (fun i : Fin τ => res.1 ⟨i.val, by simpa only [murZeroPtEncQuery,
        List.length_replicate] using i.isLt⟩) =
      takeBits τ (ZUC key.2 (conv t + N)) := by
  refine ⟨zucMurEnc_snd ZUC e key _, ?_⟩
  funext i
  have h1 : (zucMurEnc (τ := τ) ZUC e key (murZeroPtEncQuery hτ hL N)).1
      ⟨i.val, by simpa only [murZeroPtEncQuery, List.length_replicate] using i.isLt⟩ =
      (listToBitString (murZeroPtEncQuery (v := v) hτ hL N).pt +
        takeBits (murZeroPtEncQuery (v := v) hτ hL N).pt.length
          (ZUC key.2 (conv (zucMurEnc (τ := τ) ZUC e key (murZeroPtEncQuery hτ hL N)).2 + N)))
      ⟨i.val, by simpa only [murZeroPtEncQuery, List.length_replicate] using i.isLt⟩ := rfl
  rw [h1, zucMurEnc_snd]
  have hpt : listToBitString (murZeroPtEncQuery (v := v) hτ hL N).pt = 0 :=
    listToBitString_replicate_false τ
  rw [hpt, zero_add]
  exact takeBits_cast_index _ _ i rfl

/-- Core algebraic collision of single-key `ZUC-MUR`: for EVERY keystream generator `ZUC`, EVERY
`GF(2^{128})` isomorphism `e`, and EVERY key `(H, K)`, the forged decryption query
`murForgeDecQuery hL res.1 res.2` produced from `res = zucMurEnc ZUC e key (murForgeEncQuery ...)`
succeeds and returns `some 0`. -/
theorem zucMur_singleKey_forge_dec_eq_some {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hL : 2 ≤ L)
    (key : BitString 128 × Key) :
    let res := zucMurEnc (τ := τ) ZUC e key (murForgeEncQuery hτ hL)
    (zucMurDec ZUC e key (murForgeDecQuery hL res.1 res.2)).isSome = true := by
  dsimp only
  rw [zucMurDec_eq_some_of_tag_eq, Option.isSome_some]
  dsimp only [murForgeDecQuery]
  have hnil : ∀ f : BitString ([] : List Bool).length, List.ofFn f = [] :=
    fun _ => List.eq_nil_of_length_eq_zero (by simp)
  rw [hnil, zucGhash_nil_nil, conv_zero, zero_add]
  obtain ⟨ht2, hc1⟩ := zucMurEnc_murZeroPtEncQuery (τ := τ) ZUC e hτ hL key 0
  change takeBits τ (ZUC key.2 (conv (zucMurEnc (τ := τ) ZUC e key
    (murZeroPtEncQuery hτ hL 0)).2)) =
    fun i : Fin τ => (zucMurEnc (τ := τ) ZUC e key (murZeroPtEncQuery hτ hL 0)).1
      ⟨i.val, by simpa only [murZeroPtEncQuery, List.length_replicate] using i.isLt⟩
  rw [ht2, hc1, add_zero, add_zero]

/-- For EVERY keystream generator `ZUC` and EVERY `GF(2^{128})` isomorphism `e`,
`murForgeAdversary` achieves mrAEAD advantage exactly `1` against single-key `ZUC-MUR`. -/
theorem zucMur_singleKey_mrAeadAdvantage_eq_one {Key : Type} {F : Type*} [Fintype Key]
    [Nonempty Key] [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    mrAeadAdvantage (zucMurEnc (τ := τ) ZUC e) (zucMurDec ZUC e)
      (murForgeAdversary hτ hL) = 1 := by
  have hreal : mrAeadRealGame (zucMurEnc (τ := τ) ZUC e) (zucMurDec ZUC e)
      (murForgeAdversary hτ hL) = PMF.pure true := by
    rw [mrAeadRealGame_eq_bind]
    simp only [murForgeAdversary, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    have hconst : (fun key : BitString 128 × Key =>
        PMF.pure (zucMurDec ZUC e key (murForgeDecQuery hL
          (zucMurEnc (τ := τ) ZUC e key (murForgeEncQuery hτ hL)).1
          (zucMurEnc (τ := τ) ZUC e key (murForgeEncQuery hτ hL)).2)).isSome) =
        fun _ => PMF.pure true := by
      funext key
      rw [zucMur_singleKey_forge_dec_eq_some ZUC e hτ hL key]
    rw [hconst, PMF.bind_const]
  have hideal : mrAeadIdealGame (murForgeAdversary (v := v) (τ := τ) hτ hL) = PMF.pure false := by
    rw [mrAeadIdealGame_eq_eval]
    simp only [murForgeAdversary, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, Option.isSome_none, PMF.bind_const]
  apply NNReal.coe_injective
  rw [mrAeadAdvantage_eq_gameAdvantage, hreal, hideal, Game.coe_advantage]
  simp [Game.coe_succProbability]

/-- For EVERY keystream generator `ZUC` and EVERY `GF(2^{128})` isomorphism `e`,
`murForgeAdversary` achieves authenticity forgery probability exactly `1` against single-key
`ZUC-MUR` whenever `0 < τ`. -/
theorem zucMur_singleKey_naeadAuthAdvantage_eq_one {Key : Type} {F : Type*} [Fintype Key]
    [Nonempty Key] [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ0 : 0 < τ) (hτ : τ ≤ 128)
    (hL : 2 ≤ L) :
    naeadAuthAdvantage (zucMurEnc (τ := τ) ZUC e) (zucMurDec ZUC e)
      (murForgeAdversary hτ hL) = 1 := by
  have hgame : naeadAuthGame (zucMurEnc (τ := τ) ZUC e) (zucMurDec ZUC e)
      (murForgeAdversary hτ hL) = PMF.pure true := by
    rw [naeadAuthGame_eq_bind]
    refine (congrArg ((PMF.uniformOfFintype (BitString 128 × Key)).bind)
      (funext fun key => ?_)).trans (PMF.bind_const _ _)
    simp only [murForgeAdversary, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    rw [naeadAuthOracle_inl]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [naeadAuthOracle_inr]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [zucMur_singleKey_forge_dec_eq_some ZUC e hτ hL key]
    have hne := murForgeDecQuery_ne_mkDecQuery (v := v) hτ0 hτ hL
      (zucMurEnc (τ := τ) ZUC e key (murForgeEncQuery hτ hL)).1
      (zucMurEnc (τ := τ) ZUC e key (murForgeEncQuery hτ hL)).2
    simp [hne]
  apply NNReal.coe_injective
  rw [naeadAuthAdvantage_eq_succProbability, hgame]
  simp [Game.coe_succProbability]

/-! ### Public Disproofs of Theorem 2, Lemma 1, and Theorem 3 (Authenticity) -/

private theorem inv_two_pow_le_half {τ : ℕ} (hτ : 1 ≤ τ) :
    (2 ^ τ : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
  refine ENNReal.inv_le_inv.mpr ?_
  have h : (2 : ℕ) ^ 1 ≤ 2 ^ τ := Nat.pow_le_pow_right (by norm_num) hτ
  simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr h

private theorem div_two_pow_128_lt_half {L : ℕ} (hL : L < 2 ^ 127) :
    (L : ℝ≥0∞) / 2 ^ 128 < (2 : ℝ≥0∞)⁻¹ := by
  have hcast : (L : ℝ≥0∞) < (2 : ℝ≥0∞) ^ 127 := by
    exact_mod_cast hL
  have h128 : (2 : ℝ≥0∞) ^ 128 = 2 ^ 127 * 2 := by ring
  have hne0 : (2 : ℝ≥0∞) ^ 127 ≠ 0 := by positivity
  have hnetop : (2 : ℝ≥0∞) ^ 127 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.div_eq_inv_mul, h128, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop)]
  calc ((2 : ℝ≥0∞) ^ 127)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)
      = (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 127)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by ring
    _ < (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 127)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        refine ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
          (ENNReal.inv_ne_top.mpr (by norm_num : (2 : ℝ≥0∞) ≠ 0)) ?_
        exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hnetop)
          (ENNReal.inv_ne_top.mpr hne0) hcast
    _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- **Disproof of Theorem 2 for literal single-key `ZUC-MUR`** (`main.tex:463-473`):
for every `GF(2^{128})` isomorphism `e`, every `v ≥ 128`, `1 ≤ τ ≤ 128`, `2 ≤ L < 2^{127}`, and
`128 * L ≤ M`, modeling `ZUC` as an ideal uniform random keystream function yields an admissible
adversary `A = murForgeAdversary` (`IsMrAeadValid`, `IsCcaNonceRespecting`, budget
`q_E = 1, q_D = 1, σ_E = τ, σ_D = 0`) whose `mrAeadAdvantage` strictly exceeds the Theorem 2 bound
`Adv^{prf}_{ZUC}(2, 2τ) + Adv^{prf}_{ZUC}(2, τ) + C(2, 2)·(L/2^{128}) + C(1, 2)/2^τ + 1/2^τ`. -/
theorem theorem2_zucMur_singleKey_refuted {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128) (hL2 : 2 ≤ L) (hL127 : L < 2 ^ 127) :
    let ZUC : StreamKeyGen (BitString v → BitString M) v M := fun R => R
    let A := murForgeAdversary (v := v) (τ := τ) (L := L) hτ128 hL2
    IsMrAeadValid A ∧ IsCcaNonceRespecting A ∧ IsCcaBounded A 1 1 τ 0 ∧
      streamPrfMaxAdvantage ZUC 2 (2 * τ) + streamPrfMaxAdvantage ZUC 2 τ +
        (Nat.choose 2 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) +
        (Nat.choose 1 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ + (1 : ℝ≥0∞) / 2 ^ τ <
      (mrAeadAdvantage (zucMurEnc ZUC e) (zucMurDec ZUC e) A : ℝ≥0∞) := by
  dsimp only
  refine ⟨isMrAeadValid_murForgeAdversary (by omega) hτ128 hL2,
    isCcaNonceRespecting_murForgeAdversary hτ128 hL2,
    isCcaBounded_murForgeAdversary hτ128 hL2, ?_⟩
  rw [streamPrfMaxAdvantage_ideal_eq_zero, streamPrfMaxAdvantage_ideal_eq_zero,
    zucMur_singleKey_mrAeadAdvantage_eq_one]
  simp only [Nat.choose_self, Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_one,
    Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, ENNReal.coe_one, one_div]
  have h1 := div_two_pow_128_lt_half hL127
  have h2 := inv_two_pow_le_half hτ1
  have hsum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  calc (L : ℝ≥0∞) / 2 ^ 128 + (2 ^ τ : ℝ≥0∞)⁻¹
      < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.mpr (by positivity)) h1 h2
    _ = 1 := hsum

/-- **Disproof of Lemma 1 for literal single-key `ZUC-MUR`** (`main.tex:506-509`):
for every `GF(2^{128})` isomorphism `e`, every `128 ≤ v`, `2 ≤ τ ≤ 128`, `2 ≤ L < 2^{127}`, and
`128 * L ≤ M`, under ideal `ZUC` there exist NO adversaries `A₁` (`≤ 2` `TagG` queries) and `A₂`
(`≤ 2` `Enc` queries, covering both `q_E = 1` and `q_E + q_D = 2`) satisfying
`Adv^{mrAEAD}_{ZUC-MUR}(murForgeAdversary) ≤ Adv^{prf}_{TagG}(A₁) + Adv^{priv}_{Enc}(A₂) + 1/2^τ`.
The proof uses our verified Lemma 2 (`lemma2_tagG_prf`) and Lemma 3 (`murEnc_ideal_priv_le`). -/
theorem lemma1_zucMur_singleKey_refuted {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hv : 128 ≤ v) (hτ2 : 2 ≤ τ) (hτ128 : τ ≤ 128)
    (hL2 : 2 ≤ L) (hL127 : L < 2 ^ 127) (hM : 128 * L ≤ M) :
    let ZUC : StreamKeyGen (BitString v → BitString M) v M := fun R => R
    let A := murForgeAdversary (v := v) (τ := τ) (L := L) hτ128 hL2
    IsMrAeadValid A ∧ IsCcaBounded A 1 1 τ 0 ∧
      ¬ ∃ (A₁ : PRF.Adversary (EncQuery v L) (BitString τ))
          (A₂ : ProbOracleComp (AeadEncSpec v τ L) Bool),
          A₁.IsQueryBounded 2 ∧ A₂.IsQueryBounded 2 ∧
            (mrAeadAdvantage (zucMurEnc ZUC e) (zucMurDec ZUC e) A : ℝ≥0∞) ≤
              (PRF.advantage (tagG ZUC e) A₁ : ℝ≥0∞) +
                (murEncPrivAdvantage ZUC A₂ : ℝ≥0∞) + (1 : ℝ≥0∞) / 2 ^ τ := by
  dsimp only
  refine ⟨isMrAeadValid_murForgeAdversary (by omega) hτ128 hL2,
    isCcaBounded_murForgeAdversary hτ128 hL2, ?_⟩
  rintro ⟨A₁, A₂, hA₁, hA₂, hle⟩
  have h1 := lemma2_tagG_prf (fun R : BitString v → BitString M => R) e hv (by omega) A₁ hA₁
  rw [streamPrfMaxAdvantage_ideal_eq_zero, zero_add] at h1
  have h2 := murEnc_ideal_priv_le (v := v) (τ := τ) (L := L) (M := M) (by omega) hM A₂ hA₂
  rw [zucMur_singleKey_mrAeadAdvantage_eq_one] at hle
  have hbound : (1 : ℝ≥0∞) ≤ (L : ℝ≥0∞) / 2 ^ 128 + 2 * (2 ^ τ : ℝ≥0∞)⁻¹ := by
    calc (1 : ℝ≥0∞)
        ≤ (PRF.advantage (tagG (fun R : BitString v → BitString M => R) e) A₁ : ℝ≥0∞) +
            (murEncPrivAdvantage (fun R : BitString v → BitString M => R) A₂ : ℝ≥0∞) +
            (1 : ℝ≥0∞) / 2 ^ τ := by simpa only [ENNReal.coe_one] using hle
      _ ≤ (Nat.choose 2 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) +
            (Nat.choose 2 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ + (1 : ℝ≥0∞) / 2 ^ τ :=
          add_le_add (add_le_add h1 h2) le_rfl
      _ = (L : ℝ≥0∞) / 2 ^ 128 + 2 * (2 ^ τ : ℝ≥0∞)⁻¹ := by
          simp only [Nat.choose_self, Nat.cast_one, one_mul, one_div]
          ring
  have hlt1 : (L : ℝ≥0∞) / 2 ^ 128 < (2 : ℝ≥0∞)⁻¹ := div_two_pow_128_lt_half hL127
  have hle2 : 2 * (2 ^ τ : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hpow : (2 : ℝ≥0∞) ^ 2 ≤ (2 : ℝ≥0∞) ^ τ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hτ2
    have hinv : (2 ^ τ : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 2)⁻¹ := ENNReal.inv_le_inv.mpr hpow
    calc 2 * (2 ^ τ : ℝ≥0∞)⁻¹
        ≤ 2 * ((2 : ℝ≥0∞) ^ 2)⁻¹ := mul_le_mul_right hinv 2
      _ = (2 : ℝ≥0∞)⁻¹ := by
          rw [sq, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  have hsum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  have hstrict : (L : ℝ≥0∞) / 2 ^ 128 + 2 * (2 ^ τ : ℝ≥0∞)⁻¹ < 1 := by
    calc (L : ℝ≥0∞) / 2 ^ 128 + 2 * (2 ^ τ : ℝ≥0∞)⁻¹
        < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
          ENNReal.add_lt_add_of_lt_of_le
            (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr (by positivity)))
            hlt1 hle2
      _ = 1 := hsum
  exact not_lt_of_ge hbound hstrict

/-- **Disproof of Theorem 3 (Authenticity) for literal single-key `ZUC-MUR`** (`main.tex:605-614`):
for every `GF(2^{128})` isomorphism `e`, every `v`, `1 ≤ τ ≤ 128`, `2 ≤ L < 2^τ`, and `M`, under
ideal `ZUC` the nonce-respecting adversary `A = murForgeAdversary` (`q_E = 1, q_D = 1, σ_E = τ,
σ_D = 0`) achieves authenticity advantage `1`, strictly exceeding the claimed bound
`Adv^{prf}_{ZUC}(2, τ) + Adv^{prf}_{ZUC}(2, 2τ) + 1 · (L / 2^τ)`. -/
theorem theorem3_zucMur_singleKey_authenticity_refuted {F : Type*} [Field F]
    (e : F ≃+ BitString 128) {v τ L M : ℕ} (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128)
    (hL2 : 2 ≤ L) (hLτ : L < 2 ^ τ) :
    let ZUC : StreamKeyGen (BitString v → BitString M) v M := fun R => R
    let A := murForgeAdversary (v := v) (τ := τ) (L := L) hτ128 hL2
    IsCcaNonceRespecting A ∧ IsMrAeadValid A ∧ IsCcaBounded A 1 1 τ 0 ∧
      streamPrfMaxAdvantage ZUC 2 τ + streamPrfMaxAdvantage ZUC 2 (2 * τ) +
        (1 : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) <
      (naeadAuthAdvantage (zucMurEnc ZUC e) (zucMurDec ZUC e) A : ℝ≥0∞) := by
  dsimp only
  refine ⟨isCcaNonceRespecting_murForgeAdversary hτ128 hL2,
    isMrAeadValid_murForgeAdversary (by omega) hτ128 hL2,
    isCcaBounded_murForgeAdversary hτ128 hL2, ?_⟩
  rw [streamPrfMaxAdvantage_ideal_eq_zero, streamPrfMaxAdvantage_ideal_eq_zero,
    zucMur_singleKey_naeadAuthAdvantage_eq_one _ e (by omega) hτ128 hL2]
  simp only [zero_add, one_mul, ENNReal.coe_one]
  have hcast : (L : ℝ≥0∞) < (2 : ℝ≥0∞) ^ τ := by exact_mod_cast hLτ
  have hne0 : (2 : ℝ≥0∞) ^ τ ≠ 0 := by positivity
  have hnetop : (2 : ℝ≥0∞) ^ τ ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [ENNReal.div_eq_inv_mul, mul_comm]
  calc (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ τ)⁻¹
      < (2 : ℝ≥0∞) ^ τ * ((2 : ℝ≥0∞) ^ τ)⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hnetop)
          (ENNReal.inv_ne_top.mpr hne0) hcast
    _ = 1 := ENNReal.mul_inv_cancel hne0 hnetop

/-! ### Attack B: Single-Query Privacy Distinguisher Against Single-Key `ZUC-MUR` -/

/-- Test `C = Tag` on the encryption output of `murZeroPtEncQuery`. -/
@[expose] def eqCipherTag {τ : ℕ} (c : BitString (List.replicate τ false).length)
    (t : BitString τ) : Bool :=
  decide ((fun i : Fin τ => c ⟨i.val, by simpa only [List.length_replicate] using i.isLt⟩) = t)

/-- Deterministic-nonce single-query CPA adversary (`q_E = 1, σ_E = τ`) against single-key
`ZUC-MUR` (`main.tex:590-596`): queries `(0^v, ε, 0^τ)` and outputs `1` iff `C = Tag`. -/
@[expose] def murSingleQueryPrivacyAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    ProbOracleComp (AeadEncSpec v τ L) Bool := do
  let res ← ProbOracleComp.query (spec := AeadEncSpec v τ L) (murForgeEncQuery hτ hL)
  return eqCipherTag res.1 res.2

/-- Random-nonce single-query CPA adversary (`q_E = 1, σ_E = τ`) against single-key `ZUC-MUR`
(`main.tex:598-603`): samples `N ←$ {0,1}^v`, queries `(N, ε, 0^τ)`, and outputs `1` iff
`C = Tag`. -/
@[expose] noncomputable def murRandNoncePrivacyAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    ProbOracleComp (AeadEncSpec v τ L) Bool := do
  let N ← ProbOracleComp.sample (ProbComp.uniform (BitString v))
  let res ← ProbOracleComp.query (spec := AeadEncSpec v τ L) (murZeroPtEncQuery hτ hL N)
  return eqCipherTag res.1 res.2

/-- `murSingleQueryPrivacyAdversary` is nonce-respecting (it makes only one query). -/
theorem isNonceRespecting_murSingleQueryPrivacyAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsNonceRespecting (murSingleQueryPrivacyAdversary (v := v) (τ := τ) hτ hL) :=
  ⟨List.not_mem_nil, fun _ => trivial⟩

/-- `murSingleQueryPrivacyAdversary` never reuses the least significant `v - τ` bits of `N`
(it makes only one query). -/
theorem isLowBitsNonceRespecting_murSingleQueryPrivacyAdversary {v τ L : ℕ}
    (hτv : τ ≤ v) (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsLowBitsNonceRespecting hτv (murSingleQueryPrivacyAdversary (v := v) (τ := τ) hτ hL) :=
  ⟨List.not_mem_nil, fun _ => trivial⟩

/-- `murSingleQueryPrivacyAdversary` has CPA resource budget `(q_E = 1, σ_E = τ)`. -/
theorem isEncBounded_murSingleQueryPrivacyAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsEncBounded (murSingleQueryPrivacyAdversary (v := v) (τ := τ) hτ hL) 1 τ := by
  refine ⟨?_, ?_⟩
  · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun res =>
      OracleComp.IsCostBounded.pure (eqCipherTag res.1 res.2) _⟩
  · exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [murForgeEncQuery, murZeroPtEncQuery], fun res =>
        OracleComp.IsCostBounded.pure (eqCipherTag res.1 res.2) _⟩

/-- `murRandNoncePrivacyAdversary` has CPA resource budget `(q_E = 1, σ_E = τ)`. -/
theorem isEncBounded_murRandNoncePrivacyAdversary {v τ L : ℕ} (hτ : τ ≤ 128) (hL : 2 ≤ L) :
    IsEncBounded (murRandNoncePrivacyAdversary (v := v) (τ := τ) hτ hL) 1 τ := by
  refine ⟨?_, ?_⟩
  · have h0 : (ProbOracleComp.sample (spec := AeadEncSpec v τ L)
        (ProbComp.uniform (BitString v))).IsQueryBounded 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) _
    have hq (N : BitString v) :
        (ProbOracleComp.query (spec := AeadEncSpec v τ L) (murZeroPtEncQuery hτ hL N) >>=
          fun res => pure (eqCipherTag res.1 res.2)).IsQueryBounded 1 :=
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun res =>
        OracleComp.IsCostBounded.pure (eqCipherTag res.1 res.2) _⟩
    simpa only [murRandNoncePrivacyAdversary, Nat.zero_add] using h0.bind hq
  · have h0 : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (fun req : EncQuery v L => req.pt.length))
        (ProbOracleComp.sample (spec := AeadEncSpec v τ L) (ProbComp.uniform (BitString v))) 0 :=
      ProbOracleComp.isCostBounded_sample (fun req : EncQuery v L => req.pt.length) _
    have hq (N : BitString v) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun req : EncQuery v L => req.pt.length))
          (ProbOracleComp.query (spec := AeadEncSpec v τ L) (murZeroPtEncQuery hτ hL N) >>=
            fun res => pure (eqCipherTag res.1 res.2)) τ :=
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp [murZeroPtEncQuery], fun res =>
        OracleComp.IsCostBounded.pure (eqCipherTag res.1 res.2) _⟩
    simpa only [murRandNoncePrivacyAdversary, Nat.zero_add] using h0.bind hq

private theorem conv_eq_conv_iff_eq_conv128 {v τ : ℕ} (hτ128 : τ ≤ 128) (hv : 128 ≤ v)
    (t : BitString τ) (y : BitString 128) :
    conv (v := v) t = conv (v := v) y ↔ y = conv (v := 128) t := by
  constructor
  · intro h
    funext j
    let jv : Fin v := ⟨j.val, by omega⟩
    have hj : conv (v := v) t jv = conv (v := v) y jv := congrFun h jv
    rw [conv_apply_of_lt (i := jv) y (show jv.val < 128 from j.isLt)] at hj
    by_cases h1 : j.val < τ
    · rw [conv_apply_of_lt (i := jv) t (show jv.val < τ from h1)] at hj
      rw [conv_apply_of_lt (i := j) t h1]
      exact hj.symm
    · rw [conv_apply_of_ge (i := jv) t (show τ ≤ jv.val by dsimp only [jv]; omega)] at hj
      rw [conv_apply_of_ge (i := j) t (by omega)]
      exact hj.symm
  · intro h
    subst h
    funext i
    by_cases h1 : i.val < τ
    · have h2 : i.val < 128 := by omega
      let i128 : Fin 128 := ⟨i.val, h2⟩
      rw [conv_apply_of_lt (i := i) t h1, conv_apply_of_lt (i := i) _ h2,
        conv_apply_of_lt (i := i128) t (show i128.val < τ from h1)]
    · by_cases h2 : i.val < 128
      · let i128 : Fin 128 := ⟨i.val, h2⟩
        rw [conv_apply_of_ge (i := i) t (by omega), conv_apply_of_lt (i := i) _ h2,
          conv_apply_of_ge (i := i128) t (show τ ≤ i128.val by dsimp only [i128]; omega)]
      · rw [conv_apply_of_ge (i := i) t (by omega), conv_apply_of_ge (i := i) _ (by omega)]

private theorem map_uniform_takeBits {τ M : ℕ} (hτM : τ ≤ M) :
    (PMF.uniformOfFintype (BitString M)).map (takeBits τ) =
      PMF.uniformOfFintype (BitString τ) := by
  have hfn : takeBits (M := M) τ = fun f i => f (Fin.castLEEmb hτM i) := by
    funext f i
    exact takeBits_apply_of_lt f (lt_of_lt_of_le i.isLt hτM)
  rw [hfn]
  exact Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hτM)

private theorem map_uniform_pi_eval {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i₀ : ι) :
    (PMF.uniformOfFintype (ι → α)).map (fun f => f i₀) = PMF.uniformOfFintype α := by
  let eqv := Equiv.piSplitAt i₀ (fun _ : ι => α)
  have hcomp : (fun f : ι → α => f i₀) = Prod.fst ∘ eqv := by
    funext f; rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eqv]
  exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst

private theorem uniform_decide_eq_true {τ : ℕ} (t : BitString τ) :
    ((PMF.uniformOfFintype (BitString τ)).map fun x => decide (x = t)) true =
      (2 ^ τ : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single t]
  · simp
  · intro x hx
    simp [hx]

private theorem ideal_single_query_prob_true {τ : ℕ} :
    ((PMF.uniformOfFintype (BitString (List.replicate τ false).length × BitString τ)).bind
      fun res => PMF.pure (eqCipherTag res.1 res.2)) true = (2 ^ τ : ℝ≥0∞)⁻¹ := by
  let eqv : BitString (List.replicate τ false).length ≃ BitString τ :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (List.length_replicate))
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  have hswap : ((PMF.uniformOfFintype (BitString (List.replicate τ false).length)).bind fun c =>
      (PMF.uniformOfFintype (BitString τ)).bind fun t => PMF.pure (eqCipherTag c t)) =
      (PMF.uniformOfFintype (BitString τ)).bind fun t =>
        (PMF.uniformOfFintype (BitString τ)).map fun c => decide (c = t) := by
    rw [PMF.bind_comm]
    refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun t => ?_)
    rw [← PMF.uniformOfFintype_map_equiv eqv, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [hswap, PMF.bind_apply]
  have hconst : ∀ t : BitString τ,
      ((PMF.uniformOfFintype (BitString τ)).map fun c => decide (c = t)) true =
        (2 ^ τ : ℝ≥0∞)⁻¹ :=
    fun t => uniform_decide_eq_true t
  simp_rw [hconst]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem real_fixed_nonce_prob_true {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hv : 128 ≤ v) (hτ0 : 0 < τ) (hτ128 : τ ≤ 128) (hL : 2 ≤ L) (hτM : τ ≤ M)
    (N : BitString v) :
    ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
      let res := zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e key
        (murZeroPtEncQuery hτ128 hL N)
      PMF.pure (eqCipherTag res.1 res.2)) true =
    (2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  have hrew : (fun p : BitString 128 × (BitString v → BitString M) =>
      let res := zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e p
        (murZeroPtEncQuery hτ128 hL N)
      PMF.pure (eqCipherTag res.1 res.2)) =
      fun p =>
        let y := zucGhash e p.1 [] (List.replicate τ false)
        let t := takeBits τ (p.2 (conv y + N))
        PMF.pure (decide (takeBits τ (p.2 (conv t + N)) = t)) := by
    funext ⟨H, R⟩
    obtain ⟨ht2, hc1⟩ := zucMurEnc_murZeroPtEncQuery (τ := τ)
      (fun R : BitString v → BitString M => R) e hτ128 hL (H, R) N
    change PMF.pure (decide ((fun i : Fin τ => (zucMurEnc (τ := τ)
      (fun R : BitString v → BitString M => R) e (H, R) (murZeroPtEncQuery hτ128 hL N)).1
        ⟨i.val, by simpa only [murZeroPtEncQuery, List.length_replicate] using i.isLt⟩) =
      (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e (H, R)
        (murZeroPtEncQuery hτ128 hL N)).2)) = _
    rw [hc1, ht2]
  simp_rw [show ∀ H R,
      PMF.pure (eqCipherTag
        (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e (H, R)
          (murZeroPtEncQuery hτ128 hL N)).1
        (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e (H, R)
          (murZeroPtEncQuery hτ128 hL N)).2) =
      PMF.pure (decide (takeBits τ (R (conv (takeBits τ
        (R (conv (zucGhash e H [] (List.replicate τ false)) + N))) + N)) =
        takeBits τ (R (conv (zucGhash e H [] (List.replicate τ false)) + N))))
    from fun H R => congrFun hrew (H, R)]
  have hpush : ((PMF.uniformOfFintype (BitString 128)).bind fun H =>
      (PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
        PMF.pure (decide (takeBits τ (R (conv (takeBits τ
          (R (conv (zucGhash e H [] (List.replicate τ false)) + N))) + N)) =
          takeBits τ (R (conv (zucGhash e H [] (List.replicate τ false)) + N))))) =
      (PMF.uniformOfFintype (BitString 128)).bind fun y =>
        (PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
          PMF.pure (decide (takeBits τ (R (conv (takeBits τ (R (conv y + N))) + N)) =
            takeBits τ (R (conv y + N)))) := by
    conv_rhs => rw [← map_uniform_zucGhash_nil_zeros e hτ0 hτ128, PMF.bind_map]
    simp only [Function.comp_def]
  rw [hpush]
  have hstep_y (y : BitString 128) :
      ((PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
        PMF.pure (decide (takeBits τ (R (conv (takeBits τ (R (conv y + N))) + N)) =
          takeBits τ (R (conv y + N))))) true =
      ∑' t : BitString τ, (PMF.uniformOfFintype (BitString τ) t) *
        if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹ := by
    let iv2 : BitString v := conv y + N
    let eqv := Equiv.piSplitAt iv2 (fun _ : BitString v => BitString M)
    rw [← PMF.uniformOfFintype_map_equiv eqv.symm, PMF.bind_map,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    have hinner_eq (r0 : BitString M) :
        ((PMF.uniformOfFintype ({x : BitString v // x ≠ iv2} → BitString M)).bind fun R' =>
          PMF.pure (decide (takeBits τ (eqv.symm (r0, R')
              (conv (takeBits τ (eqv.symm (r0, R') iv2)) + N)) =
            takeBits τ (eqv.symm (r0, R') iv2)))) true =
        if y = conv (v := 128) (takeBits τ r0) then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹ := by
      have hval (R' : {x : BitString v // x ≠ iv2} → BitString M) :
          eqv.symm (r0, R') iv2 = r0 := by simp [eqv, Equiv.piSplitAt]
      simp_rw [hval]
      set t : BitString τ := takeBits τ r0
      have hiff : conv (v := v) t + N = iv2 ↔ y = conv (v := 128) t := by
        have hadd : conv (v := v) t + N = conv (v := v) y + N ↔ conv (v := v) t = conv (v := v) y :=
          add_left_inj N
        exact hadd.trans (conv_eq_conv_iff_eq_conv128 hτ128 hv t y)
      by_cases hy : y = conv (v := 128) t
      · simp only [hy, ↓reduceIte]
        have heq : conv (v := v) t + N = iv2 := hiff.mpr hy
        simp_rw [heq, hval]
        simp [t, PMF.bind_const]
      · simp only [hy, ↓reduceIte]
        have hne : conv (v := v) t + N ≠ iv2 := fun h => hy (hiff.mp h)
        have hne_val (R' : {x : BitString v // x ≠ iv2} → BitString M) :
            eqv.symm (r0, R') (conv (v := v) t + N) = R' ⟨conv (v := v) t + N, hne⟩ := by
          simp [eqv, Equiv.piSplitAt, hne]
        simp_rw [hne_val]
        have hmap : ((PMF.uniformOfFintype ({x : BitString v // x ≠ iv2} → BitString M)).bind
            fun R' => PMF.pure (decide (takeBits τ (R' ⟨conv (v := v) t + N, hne⟩) = t))) =
            (PMF.uniformOfFintype (BitString τ)).map fun x => decide (x = t) := by
          conv_rhs =>
            rw [← map_uniform_takeBits hτM,
              ← map_uniform_pi_eval (⟨conv (v := v) t + N, hne⟩ : {x : BitString v // x ≠ iv2}),
              PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
          rfl
        rw [hmap]
        exact uniform_decide_eq_true t
    rw [PMF.bind_apply]
    have htsum_eq : (∑' r0 : BitString M, (PMF.uniformOfFintype (BitString M) r0) *
        ((PMF.uniformOfFintype ({x : BitString v // x ≠ iv2} → BitString M)).bind fun R' =>
          PMF.pure (decide (takeBits τ (eqv.symm (r0, R')
              (conv (takeBits τ (eqv.symm (r0, R') iv2)) + N)) =
            takeBits τ (eqv.symm (r0, R') iv2)))) true) =
        ∑' r0 : BitString M, (PMF.uniformOfFintype (BitString M) r0) *
          (if y = conv (v := 128) (takeBits τ r0) then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) :=
      tsum_congr fun r0 => congrArg ((PMF.uniformOfFintype (BitString M) r0) * ·) (hinner_eq r0)
    have hmap_t : ∑' r0 : BitString M,
        (PMF.uniformOfFintype (BitString M) r0) *
          (if y = conv (v := 128) (takeBits τ r0) then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) =
        ∑' t : BitString τ,
          (PMF.uniformOfFintype (BitString τ) t) *
            (if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) := by
      have h := congrArg (fun p : PMF Bool => p true)
        (PMF.bind_map (PMF.uniformOfFintype (BitString M)) (takeBits τ)
          (fun t => if y = conv (v := 128) t then PMF.pure true else
            (PMF.uniformOfFintype (BitString τ)).map fun x => decide (x = t)))
      rw [map_uniform_takeBits hτM] at h
      simp only [PMF.bind_apply, Function.comp_def] at h
      have h1 : (∑' r0 : BitString M, (PMF.uniformOfFintype (BitString M) r0) *
            if y = conv (v := 128) (takeBits τ r0) then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) =
          ∑' r0 : BitString M, (PMF.uniformOfFintype (BitString M) r0) *
            (if y = conv (v := 128) (takeBits τ r0) then PMF.pure true else
              (PMF.uniformOfFintype (BitString τ)).map fun x => decide (x = takeBits τ r0)) true :=
        tsum_congr fun r0 => by split_ifs <;> simp
      have h2 : (∑' t : BitString τ, (PMF.uniformOfFintype (BitString τ) t) *
            (if y = conv (v := 128) t then PMF.pure true else
              (PMF.uniformOfFintype (BitString τ)).map fun x => decide (x = t)) true) =
          ∑' t : BitString τ, (PMF.uniformOfFintype (BitString τ) t) *
            if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹ :=
        tsum_congr fun t => by split_ifs <;> simp
      exact h1.trans (h.symm.trans h2)
    exact htsum_eq.trans hmap_t
  rw [PMF.bind_apply]
  simp_rw [hstep_y]
  have hcomm : (∑' y : BitString 128, (PMF.uniformOfFintype (BitString 128) y) *
      ∑' t : BitString τ, (PMF.uniformOfFintype (BitString τ) t) *
        if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) =
      ∑' t : BitString τ, (PMF.uniformOfFintype (BitString τ) t) *
        ∑' y : BitString 128, (PMF.uniformOfFintype (BitString 128) y) *
          if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹ := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun t => tsum_congr fun y => by ring
  rw [hcomm]
  have hinner_t (t : BitString τ) :
      ∑' y : BitString 128, (PMF.uniformOfFintype (BitString 128) y) *
          (if y = conv (v := 128) t then (1 : ℝ≥0∞) else (2 ^ τ : ℝ≥0∞)⁻¹) =
        (2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) := by
    have hunif : ∀ y : BitString 128,
        PMF.uniformOfFintype (BitString 128) y = (2 ^ 128 : ℝ≥0∞)⁻¹ := by
      intro y
      simp only [PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hunif]
    rw [ENNReal.tsum_mul_left, tsum_fintype]
    refine congrArg ((2 ^ 128 : ℝ≥0∞)⁻¹ * ·) ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hcard1 : (Finset.univ.filter fun y : BitString 128 => y = conv (v := 128) t).card = 1 := by
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
    have hcard2 : (Finset.univ.filter fun y : BitString 128 => ¬y = conv (v := 128) t).card =
        2 ^ 128 - 1 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString 128))) (p := fun y => y = conv (v := 128) t)
      rw [hcard1, Finset.card_univ, BitString.card] at htot
      omega
    rw [hcard1, hcard2, Nat.cast_one]
  simp_rw [hinner_t]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem attackB_prob_sub_eq {τ : ℕ} :
    |(ENNReal.toReal ((2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹))) -
      ENNReal.toReal (2 ^ τ : ℝ≥0∞)⁻¹| =
      (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
  have hreal_val : ENNReal.toReal
      ((2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹)) =
      (2 ^ 128 : ℝ)⁻¹ * (1 + ((2 ^ 128 : ℝ) - 1) * (2 ^ τ : ℝ)⁻¹) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hsub : ((2 ^ 128 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ 128 - 1 := by
      rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 128)]
      norm_num
    rw [hsub]
  rw [hreal_val, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hdiff : (2 ^ 128 : ℝ)⁻¹ * (1 + ((2 ^ 128 : ℝ) - 1) * (2 ^ τ : ℝ)⁻¹) - (2 ^ τ : ℝ)⁻¹ =
      (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
    have h128 : (2 : ℝ) ^ 128 ≠ 0 := by positivity
    field_simp [h128]
    ring
  rw [hdiff]
  have hpos : 0 ≤ (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ τ := by
      exact_mod_cast Nat.one_le_pow τ 2 (by norm_num)
    have hinv : (2 ^ τ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
    exact div_nonneg (sub_nonneg.mpr hinv) (by positivity)
  exact abs_of_nonneg hpos

private theorem attackB_adv_pos {τ : ℕ} (hτ1 : 1 ≤ τ) :
    0 < (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
  have hpow : (1 : ℝ) < (2 : ℝ) ^ τ := by
    have : 1 < 2 ^ τ := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) hτ1)
    exact_mod_cast this
  have hinv : (2 ^ τ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  exact div_pos (sub_pos.mpr hinv) (by positivity)

/-- Exact privacy advantage of `murSingleQueryPrivacyAdversary` against single-key `ZUC-MUR` with
ideal `ZUC`: `(1 - 2^{-τ}) / 2^{128} > 0` for all `128 ≤ v`, `1 ≤ τ ≤ 128`, `2 ≤ L`, `τ ≤ M`. -/
theorem zucMur_singleKey_singleQuery_priv_eq {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hv : 128 ≤ v) (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128) (hL : 2 ≤ L) (hτM : τ ≤ M) :
    (naeadPrivAdvantage (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
      (murSingleQueryPrivacyAdversary hτ128 hL) : ℝ) =
    (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
  rw [naeadPrivAdvantage_eq_gameAdvantage, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability]
  have hreal : (naeadPrivRealGame (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
      (murSingleQueryPrivacyAdversary hτ128 hL)) true =
      (2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) := by
    rw [naeadPrivRealGame_eq_bind]
    simpa only [murSingleQueryPrivacyAdversary, murForgeEncQuery,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind] using
      real_fixed_nonce_prob_true e hv (by omega) hτ128 hL hτM (0 : BitString v)
  have hideal : (naeadPrivIdealGame
      (murSingleQueryPrivacyAdversary (v := v) (τ := τ) hτ128 hL)) true = (2 ^ τ : ℝ≥0∞)⁻¹ := by
    rw [naeadPrivIdealGame_eq_eval]
    simpa only [murSingleQueryPrivacyAdversary, murForgeEncQuery,
      murZeroPtEncQuery, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind] using
      ideal_single_query_prob_true (τ := τ)
  rw [hreal, hideal]
  exact attackB_prob_sub_eq

/-- Exact privacy advantage of `murRandNoncePrivacyAdversary` (sampling `N ←$ {0,1}^v` uniformly at
random) against single-key `ZUC-MUR` with ideal `ZUC`: `(1 - 2^{-τ}) / 2^{128} > 0`. -/
theorem zucMur_singleKey_randNonce_priv_eq {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hv : 128 ≤ v) (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128) (hL : 2 ≤ L) (hτM : τ ≤ M) :
    (naeadPrivAdvantage (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
      (murRandNoncePrivacyAdversary hτ128 hL) : ℝ) =
    (1 - (2 ^ τ : ℝ)⁻¹) / (2 ^ 128 : ℝ) := by
  rw [naeadPrivAdvantage_eq_gameAdvantage, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability]
  have hreal : (naeadPrivRealGame (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
      (murRandNoncePrivacyAdversary hτ128 hL)) true =
      (2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) := by
    rw [naeadPrivRealGame_eq_bind]
    simp only [murRandNoncePrivacyAdversary, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_comm, PMF.bind_apply]
    have hconst : ∀ N : BitString v,
        ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
          let res := zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e key
            (murZeroPtEncQuery hτ128 hL N)
          PMF.pure (eqCipherTag res.1 res.2)) true =
        (2 ^ 128 : ℝ≥0∞)⁻¹ * (1 + ((2 ^ 128 - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) :=
      fun N => real_fixed_nonce_prob_true e hv (by omega) hτ128 hL hτM N
    simp_rw [hconst]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hideal : (naeadPrivIdealGame
      (murRandNoncePrivacyAdversary (v := v) (τ := τ) hτ128 hL)) true = (2 ^ τ : ℝ≥0∞)⁻¹ := by
    rw [naeadPrivIdealGame_eq_eval]
    simp only [murRandNoncePrivacyAdversary, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_apply]
    have hconst : ∀ N : BitString v,
        ((PMF.uniformOfFintype (BitString (murZeroPtEncQuery (v := v) hτ128 hL N).pt.length ×
          BitString τ)).bind fun res => PMF.pure (eqCipherTag res.1 res.2)) true =
        (2 ^ τ : ℝ≥0∞)⁻¹ :=
      fun _ => ideal_single_query_prob_true (τ := τ)
    simp_rw [hconst]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hreal, hideal]
  exact attackB_prob_sub_eq

/-- **Disproof of Theorem 3(a) (Nonce-Respecting Privacy) for literal single-key `ZUC-MUR`**
(`main.tex:590-596`): for every `GF(2^{128})` isomorphism `e`, every `128 ≤ v`, `1 ≤ τ ≤ 128`,
`2 ≤ L`, and `τ ≤ M`, under ideal `ZUC` the single-query adversary `murSingleQueryPrivacyAdversary`
satisfies `IsNonceRespecting`, `IsLowBitsNonceRespecting`, and `IsEncBounded · 1 τ`, yet achieves
privacy advantage `(1 - 2^{-τ}) / 2^{128} > 0 = Adv^{prf}_{ZUC}(1, τ)`. -/
theorem theorem3a_zucMur_singleKey_privacy_refuted {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {v τ L M : ℕ} (hv : 128 ≤ v) (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128) (hL : 2 ≤ L) (hτM : τ ≤ M) :
    let ZUC : StreamKeyGen (BitString v → BitString M) v M := fun R => R
    let A := murSingleQueryPrivacyAdversary (v := v) (τ := τ) (L := L) hτ128 hL
    IsNonceRespecting A ∧ IsLowBitsNonceRespecting (le_trans hτ128 hv) A ∧ IsEncBounded A 1 τ ∧
      streamPrfMaxAdvantage ZUC 1 τ < (naeadPrivAdvantage (zucMurEnc ZUC e) A : ℝ≥0∞) := by
  dsimp only
  refine ⟨isNonceRespecting_murSingleQueryPrivacyAdversary hτ128 hL,
    isLowBitsNonceRespecting_murSingleQueryPrivacyAdversary (le_trans hτ128 hv) hτ128 hL,
    isEncBounded_murSingleQueryPrivacyAdversary hτ128 hL, ?_⟩
  rw [streamPrfMaxAdvantage_ideal_eq_zero]
  have hpos : (0 : ℝ) <
      (naeadPrivAdvantage (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
        (murSingleQueryPrivacyAdversary hτ128 hL) : ℝ) := by
    rw [zucMur_singleKey_singleQuery_priv_eq e hv hτ1 hτ128 hL hτM]
    exact attackB_adv_pos hτ1
  exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hpos)

/-- **Disproof of Theorem 3(b) (Random-Nonce Privacy) for literal single-key `ZUC-MUR`**
(`main.tex:598-603`): for every `GF(2^{128})` isomorphism `e`, every `128 ≤ v`, `1 ≤ τ ≤ 128`,
`2 ≤ L`, and `τ ≤ M`, under ideal `ZUC` the single-query random-nonce adversary
`murRandNoncePrivacyAdversary` satisfies `IsEncBounded · 1 τ`, yet achieves privacy advantage
`(1 - 2^{-τ}) / 2^{128} > 0 = Adv^{prf}_{ZUC}(1, τ) + C(1, 2) / 2^v`. -/
theorem theorem3b_zucMur_singleKey_randNonce_privacy_refuted {F : Type*} [Field F]
    (e : F ≃+ BitString 128) {v τ L M : ℕ} (hv : 128 ≤ v) (hτ1 : 1 ≤ τ) (hτ128 : τ ≤ 128)
    (hL : 2 ≤ L) (hτM : τ ≤ M) :
    let ZUC : StreamKeyGen (BitString v → BitString M) v M := fun R => R
    let A := murRandNoncePrivacyAdversary (v := v) (τ := τ) (L := L) hτ128 hL
    IsEncBounded A 1 τ ∧
      streamPrfMaxAdvantage ZUC 1 τ + (Nat.choose 1 2 : ℕ) * (2 ^ v : ℝ≥0∞)⁻¹ <
        (naeadPrivAdvantage (zucMurEnc ZUC e) A : ℝ≥0∞) := by
  dsimp only
  refine ⟨isEncBounded_murRandNoncePrivacyAdversary hτ128 hL, ?_⟩
  rw [streamPrfMaxAdvantage_ideal_eq_zero]
  norm_num only [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_zero, zero_mul, add_zero]
  have hpos : (0 : ℝ) <
      (naeadPrivAdvantage (zucMurEnc (τ := τ) (fun R : BitString v → BitString M => R) e)
        (murRandNoncePrivacyAdversary hτ128 hL) : ℝ) := by
    rw [zucMur_singleKey_randNonce_priv_eq e hv hτ1 hτ128 hL hτM]
    exact attackB_adv_pos hτ1
  exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hpos)

/-! ### Concrete Standing-Hypothesis Non-Vacuity Witnesses (ZUC-128 and ZUC-256 on `GCMField`) -/

/-- Concrete standing-hypothesis non-vacuity witness for the single-key `ZUC-MUR` refutations on
the ZUC-128 parameter set (`v = 128, τ = 128, L = 2, M = 256`) over the paper's `GF(2^{128})`
carrier `GCMField` (`gcmBitEquiv`). -/
theorem zucMur_refutations_nonvacuous_zuc128 :
    let ZUC : StreamKeyGen (BitString 128 → BitString 256) 128 256 := fun R => R
    let Aforge := murForgeAdversary (v := 128) (τ := 128) (L := 2) (by norm_num) (by norm_num)
    let Apriv := murSingleQueryPrivacyAdversary (v := 128) (τ := 128) (L := 2)
      (by norm_num) (by norm_num)
    let Arand := murRandNoncePrivacyAdversary (v := 128) (τ := 128) (L := 2)
      (by norm_num) (by norm_num)
    (IsMrAeadValid Aforge ∧ IsCcaNonceRespecting Aforge ∧ IsCcaBounded Aforge 1 1 128 0) ∧
      (mrAeadAdvantage (zucMurEnc ZUC gcmBitEquiv) (zucMurDec ZUC gcmBitEquiv) Aforge = 1) ∧
      (naeadAuthAdvantage (zucMurEnc ZUC gcmBitEquiv) (zucMurDec ZUC gcmBitEquiv) Aforge = 1) ∧
      (IsNonceRespecting Apriv ∧ IsEncBounded Apriv 1 128 ∧
        0 < naeadPrivAdvantage (zucMurEnc ZUC gcmBitEquiv) Apriv) ∧
      (IsEncBounded Arand 1 128 ∧
        0 < naeadPrivAdvantage (zucMurEnc ZUC gcmBitEquiv) Arand) := by
  have h2 := theorem2_zucMur_singleKey_refuted gcmBitEquiv (v := 128) (τ := 128) (L := 2)
    (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3a := theorem3a_zucMur_singleKey_privacy_refuted gcmBitEquiv (v := 128) (τ := 128) (L := 2)
    (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3b := theorem3b_zucMur_singleKey_randNonce_privacy_refuted gcmBitEquiv (v := 128)
    (τ := 128) (L := 2) (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  dsimp only at h2 h3a h3b
  rw [streamPrfMaxAdvantage_ideal_eq_zero] at h3a h3b
  norm_num only [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_zero, zero_mul,
    add_zero] at h3b
  exact ⟨⟨h2.1, h2.2.1, h2.2.2.1⟩,
    zucMur_singleKey_mrAeadAdvantage_eq_one _ gcmBitEquiv (by norm_num) (by norm_num),
    zucMur_singleKey_naeadAuthAdvantage_eq_one _ gcmBitEquiv (by norm_num) (by norm_num)
      (by norm_num),
    ⟨h3a.1, h3a.2.2.1, ENNReal.coe_pos.mp h3a.2.2.2⟩,
    ⟨h3b.1, ENNReal.coe_pos.mp h3b.2⟩⟩

/-- Concrete standing-hypothesis non-vacuity witness for the single-key `ZUC-MUR` refutations on
the ZUC-256 parameter set (`v = 184, τ = 128, L = 2, M = 256`) over the paper's `GF(2^{128})`
carrier `GCMField` (`gcmBitEquiv`). -/
theorem zucMur_refutations_nonvacuous_zuc256 :
    let ZUC : StreamKeyGen (BitString 184 → BitString 256) 184 256 := fun R => R
    let Aforge := murForgeAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num)
    let Apriv := murSingleQueryPrivacyAdversary (v := 184) (τ := 128) (L := 2)
      (by norm_num) (by norm_num)
    let Arand := murRandNoncePrivacyAdversary (v := 184) (τ := 128) (L := 2)
      (by norm_num) (by norm_num)
    (IsMrAeadValid Aforge ∧ IsCcaNonceRespecting Aforge ∧ IsCcaBounded Aforge 1 1 128 0) ∧
      (mrAeadAdvantage (zucMurEnc ZUC gcmBitEquiv) (zucMurDec ZUC gcmBitEquiv) Aforge = 1) ∧
      (naeadAuthAdvantage (zucMurEnc ZUC gcmBitEquiv) (zucMurDec ZUC gcmBitEquiv) Aforge = 1) ∧
      (IsNonceRespecting Apriv ∧ IsLowBitsNonceRespecting (by norm_num) Apriv ∧
        IsEncBounded Apriv 1 128 ∧
        0 < naeadPrivAdvantage (zucMurEnc ZUC gcmBitEquiv) Apriv) ∧
      (IsEncBounded Arand 1 128 ∧
        0 < naeadPrivAdvantage (zucMurEnc ZUC gcmBitEquiv) Arand) := by
  have h2 := theorem2_zucMur_singleKey_refuted gcmBitEquiv (v := 184) (τ := 128) (L := 2)
    (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3a := theorem3a_zucMur_singleKey_privacy_refuted gcmBitEquiv (v := 184) (τ := 128) (L := 2)
    (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3b := theorem3b_zucMur_singleKey_randNonce_privacy_refuted gcmBitEquiv (v := 184)
    (τ := 128) (L := 2) (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  dsimp only at h2 h3a h3b
  rw [streamPrfMaxAdvantage_ideal_eq_zero] at h3a h3b
  norm_num only [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_zero, zero_mul,
    add_zero] at h3b
  exact ⟨⟨h2.1, h2.2.1, h2.2.2.1⟩,
    zucMur_singleKey_mrAeadAdvantage_eq_one _ gcmBitEquiv (by norm_num) (by norm_num),
    zucMur_singleKey_naeadAuthAdvantage_eq_one _ gcmBitEquiv (by norm_num) (by norm_num)
      (by norm_num),
    ⟨h3a.1, h3a.2.1, h3a.2.2.1, ENNReal.coe_pos.mp h3a.2.2.2⟩,
    ⟨h3b.1, ENNReal.coe_pos.mp h3b.2⟩⟩

/-- Concrete standing-hypothesis non-vacuity witness for **Theorem 1** (`ZUC-GXM` privacy and
authenticity) on the ZUC-256 parameter set (`v = 184, τ = 128, L = 2, M = 384`) over `GCMField`
(`gcmBitEquiv`) with nontrivial `(q = 1, q_v = 1, σ₁ = 128)` adversaries. -/
theorem zucGxm_nonvacuous_zuc256 :
    let ZUC : StreamKeyGen (BitString 184 → BitString 384) 184 384 := fun R => R
    let Acpa := murSingleQueryPrivacyAdversary (v := 184) (τ := 128) (L := 2)
      (by norm_num) (by norm_num)
    let Acca := murForgeAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num)
    IsNonceRespecting Acpa ∧ IsEncBounded Acpa 1 128 ∧
      naeadPrivAdvantage (zucGxmEnc ZUC gcmBitEquiv (by norm_num)) Acpa ≤
        streamPrfMaxAdvantage ZUC 1 (128 + 128 * 1) ∧
      IsCcaNonceRespecting Acca ∧ IsCcaBounded Acca 1 1 128 0 ∧
      (naeadAuthAdvantage (zucGxmEnc ZUC gcmBitEquiv (by norm_num))
          (zucGxmDec ZUC gcmBitEquiv (by norm_num)) Acca : ℝ≥0∞) ≤
        streamPrfMaxAdvantage ZUC 2 (128 + 0 + 128 * 2) + (1 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 2 ^ 128) := by
  dsimp only
  have hpriv := theorem1_zucGxm_privacy (fun R : BitString 184 → BitString 384 => R)
    gcmBitEquiv (τ := 128) (L := 2) (by norm_num) (by norm_num)
    (murSingleQueryPrivacyAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num))
    (isNonceRespecting_murSingleQueryPrivacyAdversary (by norm_num) (by norm_num))
    (isEncBounded_murSingleQueryPrivacyAdversary (by norm_num) (by norm_num))
  have hauth := theorem1_zucGxm_authenticity (fun R : BitString 184 → BitString 384 => R)
    gcmBitEquiv (τ := 128) (L := 2) (by norm_num) (by norm_num)
    (murForgeAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num))
    (isCcaNonceRespecting_murForgeAdversary (by norm_num) (by norm_num))
    (isCcaBounded_murForgeAdversary (by norm_num) (by norm_num))
  exact ⟨isNonceRespecting_murSingleQueryPrivacyAdversary (by norm_num) (by norm_num),
    isEncBounded_murSingleQueryPrivacyAdversary (by norm_num) (by norm_num), hpriv,
    isCcaNonceRespecting_murForgeAdversary (by norm_num) (by norm_num),
    isCcaBounded_murForgeAdversary (by norm_num) (by norm_num), by simpa using hauth⟩

end Papers.arxiv_2111_05117
