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

public import CslibFrontier.Crypto.Primitives.PRF.HashThenPRF
public import Papers.arxiv_2111_05117.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Positivity

/-!
# ZUC-MUR Specification, Correctness, and Component Security Lemmas (Lemmas 2–3)

This module formalizes the algorithms and sound component security lemmas of Section 4
(`main.tex`, lines 402–575) of
*AEAD Modes for ZUC Family Stream Ciphers* (`arXiv:2111.05117`):

* Literal single-key `ZUC-MUR_E` and `ZUC-MUR_D` (`K₁ = K₂ = K`, `main.tex:404, 408-447`) and
  decryption correctness (`zucMur_correct`).
* The authentication tag generator `TagG_{H,K}(N, A, P) = ZUC_τ(Conv(GHASH_H(A, P)) ⊕ N, K)`
  (`main.tex:496-499`) and **Lemma 2** (`lemma2_tagG_prf`, `main.tex:515-523`), proved via
  `Cslib.Crypto.PRF.advantage_hashThenPRF_le`.
* The randomized-IV encryption component `Enc_{K_2}` (`main.tex:500-502`) and **Lemma 3**
  (`lemma3_enc_privacy`, `main.tex:558-562`), proved via lazy random-function sampling and
  `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_le`.

Counterexamples refuting Lemma 1, Theorem 2, and Theorem 3 for literal single-key `ZUC-MUR`
(`K₁ = K₂ = K`), together with the sound two-independent-key composition (`K₁, K₂` independent),
appear in `Papers.arxiv_2111_05117.ZucMurRefutations`.

## Main definitions

* `Papers.arxiv_2111_05117.zucMurEnc`, `Papers.arxiv_2111_05117.zucMurDec`: literal
  single-key `ZUC-MUR_E` and `ZUC-MUR_D`.
* `Papers.arxiv_2111_05117.tagGHash`, `Papers.arxiv_2111_05117.tagG`: the `TagG` component.
* `Papers.arxiv_2111_05117.murEncRealGame`, `Papers.arxiv_2111_05117.murEncPrivAdvantage`,
  `Papers.arxiv_2111_05117.murEncReduction`: the `Enc` privacy game and stream-PRF reduction.

## Main results

* `Papers.arxiv_2111_05117.zucMur_correct`: decryption correctness of `ZUC-MUR`.
* `Papers.arxiv_2111_05117.isUniversalHash_tagGHash`: `Conv(GHASH_H(A, P)) ⊕ N` is
  `(L / 2^{128})`-universal whenever `128 ≤ v`.
* `Papers.arxiv_2111_05117.lemma2_tagG_prf`: Lemma 2 (`TagG` PRF bound).
* `Papers.arxiv_2111_05117.lemma3_enc_privacy`: Lemma 3 (`Enc` privacy bound).
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### ZUC-MUR Encryption and Decryption (`main.tex:408-447`) -/

/-- Algorithm `ZUC-MUR_E_{H,K}(N, A, P)` (`main.tex:408-415`) using a single ZUC key `K₁ = K₂ = K`
(`main.tex:404`):
1. `Y ← GHASH_H(A, P)`
2. `Tag ← ZUC_τ(Conv(Y) ⊕ N, K)`
3. `Z ← ZUC_{|P|}(Conv(Tag) ⊕ N, K)`
4. `C ← P ⊕ Z`
5. Return `(C, Tag)`. -/
@[expose] def zucMurEnc {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : EncQuery v L) :
    BitString q.pt.length × BitString τ :=
  let y : BitString 128 := zucGhash e key.1 q.ad q.pt
  let iv2 : BitString v := conv y + q.nonce
  let tag : BitString τ := takeBits τ (ZUC key.2 iv2)
  let iv1 : BitString v := conv tag + q.nonce
  let z : BitString q.pt.length := takeBits q.pt.length (ZUC key.2 iv1)
  (listToBitString q.pt + z, tag)

/-- Algorithm `ZUC-MUR_D_{H,K}(N, A, C, Tag)` (`main.tex:439-447`) using a single ZUC key
`K₁ = K₂ = K`:
1. `Z ← ZUC_{|C|}(Conv(Tag) ⊕ N, K)`
2. `P ← C ⊕ Z`
3. `Y ← GHASH_H(A, P)`
4. `Tag' ← ZUC_τ(Conv(Y) ⊕ N, K)`
5. If `Tag' ≠ Tag` return `⊥`, else return `P`. -/
@[expose] def zucMurDec {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : DecQuery v τ L) :
    Option (BitString q.ct.length) :=
  let iv1 : BitString v := conv q.tag + q.nonce
  let z : BitString q.ct.length := takeBits q.ct.length (ZUC key.2 iv1)
  let p : BitString q.ct.length := listToBitString q.ct + z
  let y : BitString 128 := zucGhash e key.1 q.ad (List.ofFn p)
  let iv2 : BitString v := conv y + q.nonce
  let tag' : BitString τ := takeBits τ (ZUC key.2 iv2)
  if tag' = q.tag then some p else none

theorem zucMurEnc_snd {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : EncQuery v L) :
    (zucMurEnc (τ := τ) ZUC e key q).2 =
      takeBits τ (ZUC key.2 (conv (zucGhash e key.1 q.ad q.pt) + q.nonce)) := rfl

theorem zucMurEnc_fst {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : EncQuery v L) :
    (zucMurEnc (τ := τ) ZUC e key q).1 =
      listToBitString q.pt +
        takeBits q.pt.length (ZUC key.2 (conv (zucMurEnc (τ := τ) ZUC e key q).2 + q.nonce)) := rfl

theorem zucMurDec_eq_some_of_tag_eq {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : DecQuery v τ L)
    (h : takeBits τ (ZUC key.2 (conv (zucGhash e key.1 q.ad
      (List.ofFn (listToBitString q.ct +
        takeBits q.ct.length (ZUC key.2 (conv q.tag + q.nonce))))) + q.nonce)) = q.tag) :
    zucMurDec ZUC e key q =
      some (listToBitString q.ct + takeBits q.ct.length (ZUC key.2 (conv q.tag + q.nonce))) := by
  dsimp only [zucMurDec]
  simp only [h, ↓reduceIte]

/-- Exact `BitString` correctness of `ZUC-MUR`: decrypting the output of `zucMurEnc` always
succeeds and recovers `q.pt`. -/
theorem zucMur_dec_mkDecQuery {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hM : 128 * L ≤ M) (key : BitString 128 × Key) (q : EncQuery v L) :
    let res := zucMurEnc (τ := τ) ZUC e key q
    zucMurDec ZUC e key (mkDecQuery q res.1 res.2) =
      some (fun i => listToBitString q.pt ⟨i.val, by simpa only [mkDecQuery_ct,
        List.length_ofFn] using i.isLt⟩) := by
  have hptM : q.pt.length ≤ M := le_trans q.pt_length_le hM
  dsimp only [zucMurEnc, zucMurDec]
  set tag := takeBits τ (ZUC key.2 (conv (zucGhash e key.1 q.ad q.pt) + q.nonce))
  set iv1 : BitString v := conv tag + q.nonce
  set c : BitString q.pt.length := listToBitString q.pt + takeBits q.pt.length (ZUC key.2 iv1)
  have hp : (listToBitString (mkDecQuery q c tag).ct +
      takeBits (mkDecQuery q c tag).ct.length
        (ZUC key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))) =
      fun i => listToBitString q.pt ⟨i.val, by simpa only [mkDecQuery_ct,
        List.length_ofFn] using i.isLt⟩ := by
    funext i
    have hi : i.val < q.pt.length := by simpa only [mkDecQuery_ct, List.length_ofFn] using i.isLt
    have hiM : i.val < M := lt_of_lt_of_le hi hptM
    change xor ((List.ofFn c)[i.val]) (takeBits (mkDecQuery q c tag).ct.length (ZUC key.2 iv1) i) =
      q.pt[i.val]
    simp only [List.getElem_ofFn, c]
    rw [takeBits_apply_of_lt (i := i) _ hiM]
    change xor (xor (q.pt[i.val]) (takeBits q.pt.length (ZUC key.2 iv1) ⟨i.val, hi⟩))
      (ZUC key.2 iv1 ⟨i.val, hiM⟩) = q.pt[i.val]
    rw [takeBits_apply_of_lt (i := ⟨i.val, hi⟩) _ hiM]
    simp
  have hpList : List.ofFn (listToBitString (mkDecQuery q c tag).ct +
      takeBits (mkDecQuery q c tag).ct.length
        (ZUC key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))) = q.pt := by
    rw [hp]
    refine List.ext_getElem (by simp only [List.length_ofFn, mkDecQuery_ct]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, listToBitString_apply]
  have hcond : takeBits τ (ZUC key.2 (conv (zucGhash e key.1 (mkDecQuery q c tag).ad
      (List.ofFn (listToBitString (mkDecQuery q c tag).ct +
        takeBits (mkDecQuery q c tag).ct.length
          (ZUC key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))))) +
      (mkDecQuery q c tag).nonce)) = (mkDecQuery q c tag).tag := by
    rw [hpList]
    rfl
  refine (ite_eq_left_iff.mpr fun h => absurd hcond h).trans (congrArg some hp)

/-- List-level correctness of `ZUC-MUR`: `(zucMurDec ... (mkDecQuery q c t)).map List.ofFn =
some q.pt`. -/
theorem zucMur_correct {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hM : 128 * L ≤ M) (key : BitString 128 × Key) (q : EncQuery v L) :
    let res := zucMurEnc (τ := τ) ZUC e key q
    (zucMurDec ZUC e key (mkDecQuery q res.1 res.2)).map List.ofFn = some q.pt := by
  dsimp only
  rw [zucMur_dec_mkDecQuery (τ := τ) ZUC e hM key q]
  simp only [Option.map_some, Option.some.injEq]
  refine List.ext_getElem (by simp only [List.length_ofFn, mkDecQuery_ct]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn, listToBitString_apply]

/-! ### Component `TagG` and Lemma 2 (`main.tex:496-499, 515-555`) -/

/-- The keyed universal hash `H_tag(H, (N, A, P)) = Conv(GHASH_H(A, P)) ⊕ N` inside `TagG`
(`main.tex:499`). -/
@[expose] def tagGHash {F : Type*} [Field F] {v L : ℕ} (e : F ≃+ BitString 128)
    (H : BitString 128) (q : EncQuery v L) : BitString v :=
  conv (zucGhash e H q.ad q.pt) + q.nonce

/-- Authentication tag generator `TagG_{H,K}(N, A, P) = ZUC_τ(Conv(GHASH_H(A, P)) ⊕ N, K)`
(`main.tex:496-499`, equation (4.1)). -/
@[expose] def tagG {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (key : BitString 128 × Key) (q : EncQuery v L) : BitString τ :=
  takeBits τ (ZUC key.2 (tagGHash e key.1 q))

private theorem bitString_xor_eq_iff {n : ℕ} (a b c d : BitString n) :
    a + b = c + d ↔ a + c = b + d := by
  constructor <;> intro h <;> funext i
  · have hi := congrFun h i
    change xor (a i) (b i) = xor (c i) (d i) at hi
    change xor (a i) (c i) = xor (b i) (d i)
    cases h1 : a i <;> cases h2 : b i <;> cases h3 : c i <;> cases h4 : d i <;> simp_all
  · have hi := congrFun h i
    change xor (a i) (c i) = xor (b i) (d i) at hi
    change xor (a i) (b i) = xor (c i) (d i)
    cases h1 : a i <;> cases h2 : b i <;> cases h3 : c i <;> cases h4 : d i <;> simp_all

/-- `tagGHash` is `(L / 2^{128})`-universal (`IsUniversalHash`) whenever `128 ≤ v`
(`main.tex:541-550`). -/
theorem isUniversalHash_tagGHash {F : Type*} [Field F] {v L : ℕ} (e : F ≃+ BitString 128)
    (hv : 128 ≤ v) :
    IsUniversalHash (PMF.uniformOfFintype (BitString 128))
      (tagGHash e (v := v) (L := L)) ((L : ℝ≥0∞) / 2 ^ 128) := by
  intro q₁ q₂ hne
  have hset : {H : BitString 128 | tagGHash e H q₁ = tagGHash e H q₂} =
      {H | conv (v := v) (zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt) =
        q₁.nonce + q₂.nonce} := by
    ext H
    simp only [Set.mem_ofPred_eq, tagGHash, conv_add]
    exact bitString_xor_eq_iff _ _ _ _
  rw [hset]
  by_cases hAP : (q₁.ad, q₁.pt) = (q₂.ad, q₂.pt)
  · rcases Prod.mk.inj hAP with ⟨hA, hP⟩
    have hN : q₁.nonce ≠ q₂.nonce := fun h => hne (EncQuery.ext h hA hP)
    have hN0 : q₁.nonce + q₂.nonce ≠ 0 := by
      intro h0
      apply hN
      funext i
      have hi := congrFun h0 i
      change xor (q₁.nonce i) (q₂.nonce i) = false at hi
      cases h1 : q₁.nonce i <;> cases h2 : q₂.nonce i <;> simp_all
    have hempty : {H : BitString 128 |
        conv (v := v) (zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt) =
          q₁.nonce + q₂.nonce} = ∅ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hA, hP]
      have hz : zucGhash e H q₂.ad q₂.pt + zucGhash e H q₂.ad q₂.pt = 0 := by
        funext i; change xor _ _ = false; simp
      rw [hz, conv_zero]
      exact hN0.symm
    rw [hempty, MeasureTheory.measure_empty]
    exact bot_le
  · by_cases hex : ∃ d : BitString 128, conv (v := v) d = q₁.nonce + q₂.nonce
    · obtain ⟨d, hd⟩ := hex
      have hset' : {H : BitString 128 |
          conv (v := v) (zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt) =
            q₁.nonce + q₂.nonce} =
          {H | zucGhash e H q₁.ad q₁.pt - zucGhash e H q₂.ad q₂.pt = d} := by
        ext H
        simp only [Set.mem_ofPred_eq, ← hd, conv_eq_iff hv]
        have hsub : zucGhash e H q₁.ad q₁.pt - zucGhash e H q₂.ad q₂.pt =
            zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt := by
          funext i; rfl
        rw [hsub]
      rw [hset']
      let adFn : Bool → List Bool := fun b => if b then q₁.ad else q₂.ad
      let ptFn : Bool → List Bool := fun b => if b then q₁.pt else q₂.pt
      have hduf : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
          (fun H b => zucGhash e H (adFn b) (ptFn b)) ((L : ℝ≥0∞) / 2 ^ 128) :=
        isDeltaUniversalHash_zucGhash e adFn ptFn
          (fun b₁ b₂ ha hp => by
            cases b₁ <;> cases b₂
            · rfl
            · simp only [adFn, ptFn, Bool.false_eq_true, ↓reduceIte] at ha hp
              exact absurd (Prod.ext ha.symm hp.symm) hAP
            · simp only [adFn, ptFn, Bool.false_eq_true, ↓reduceIte] at ha hp
              exact absurd (Prod.ext ha hp) hAP
            · rfl)
          (fun b => by cases b <;> [exact q₂.ad_lt; exact q₁.ad_lt])
          (fun b => by cases b <;> [exact q₂.pt_lt; exact q₁.pt_lt])
          (fun b => by cases b <;> [exact q₂.blocks_le; exact q₁.blocks_le])
      simpa only [adFn, ptFn, ↓reduceIte, Bool.false_eq_true] using hduf true false (by decide) d
    · have hempty : {H : BitString 128 |
          conv (v := v) (zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt) =
            q₁.nonce + q₂.nonce} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hex ⟨zucGhash e H q₁.ad q₁.pt + zucGhash e H q₂.ad q₂.pt, h⟩
      rw [hempty, MeasureTheory.measure_empty]
      exact bot_le

/-- **Lemma 2 (`TagG` PRF security, `main.tex:515-523`)**, explicit-reduction form: for any
adaptive PRF adversary `A₁` making at most `q_f` queries,
`Adv^{prf}_{TagG}(A₁) ≤ Adv^{prf}_{ZUC}(fixedToStreamPRF (hashReduction tagGHash A₁)) +
C(q_f, 2) * (L / 2^{128})`. -/
theorem lemma2_tagG_prf_reduction {Key : Type} {F : Type*} [Fintype Key] [Nonempty Key] [Field F]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hv : 128 ≤ v) (hτM : τ ≤ M)
    (A₁ : PRF.Adversary (EncQuery v L) (BitString τ)) {qF : ℕ} (hqF : A₁.IsQueryBounded qF) :
    (PRF.advantage (tagG ZUC e) A₁ : ℝ≥0∞) ≤
      (streamPrfAdvantage ZUC
        (fixedToStreamPRF τ hτM (PRF.hashReduction (tagGHash e) A₁)) : ℝ≥0∞) +
        (qF.choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) := by
  have hhtp : tagG (L := L) ZUC e =
      PRF.hashThenPRF (tagGHash (L := L) e) (fun K iv => takeBits τ (ZUC K iv)) := rfl
  rw [hhtp, ← prfAdvantage_fixed_eq_streamPrfAdvantage hτM ZUC]
  exact PRF.advantage_hashThenPRF_le (isUniversalHash_tagGHash e hv)
    (fun K iv => takeBits τ (ZUC K iv)) hqF

/-- **Lemma 2 (`TagG` PRF security, `main.tex:515-523`)**: for any adaptive PRF adversary `A₁`
making at most `q_f` queries of `(N, A, P)`,
`Adv^{prf}_{TagG}(A₁) ≤ Adv^{prf}_{ZUC}(q_f, q_f * τ) + C(q_f, 2) * (L / 2^{128})`. -/
theorem lemma2_tagG_prf {Key : Type} {F : Type*} [Fintype Key] [Nonempty Key] [Field F]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hv : 128 ≤ v) (hτM : τ ≤ M)
    (A₁ : PRF.Adversary (EncQuery v L) (BitString τ)) {qF : ℕ} (hqF : A₁.IsQueryBounded qF) :
    (PRF.advantage (tagG ZUC e) A₁ : ℝ≥0∞) ≤
      streamPrfMaxAdvantage ZUC qF (qF * τ) +
        (qF.choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) := by
  calc (PRF.advantage (tagG ZUC e) A₁ : ℝ≥0∞)
      ≤ (streamPrfAdvantage ZUC
          (fixedToStreamPRF τ hτM (PRF.hashReduction (tagGHash e) A₁)) : ℝ≥0∞) +
          (qF.choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) :=
        lemma2_tagG_prf_reduction ZUC e hv hτM A₁ hqF
    _ ≤ streamPrfMaxAdvantage ZUC qF (qF * τ) +
          (qF.choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) :=
        add_le_add
          (streamPrfAdvantage_le_max ZUC
            (isBounded_fixedToStreamPRF τ hτM (PRF.isQueryBounded_hashReduction (tagGHash e) hqF)))
          le_rfl

/-! ### Component `Enc` and Lemma 3 (`main.tex:500-502, 558-575`) -/

/-- Real randomized-IV encryption game `Enc_{K_2}` (`main.tex:500-502, 558-562`): on each query
`(N, A, P)`, samples a fresh uniform tag `Tag ←$ {0,1}^τ`, sets `IV_1 = Conv(Tag) ⊕ N`, and
returns `(P ⊕ ZUC_{|P|}(IV_1, K_2), Tag)`. -/
@[expose] noncomputable def murEncRealGame {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform Key
    A.run fun q => do
      let tag ← ProbComp.uniform (BitString τ)
      let iv1 : BitString v := conv tag + q.nonce
      return (listToBitString q.pt + takeBits q.pt.length (ZUC key iv1), tag)

/-- Privacy advantage `Adv^{priv}_{Enc}(A)` of the `Enc` component (`main.tex:560`). -/
@[expose] noncomputable def murEncPrivAdvantage {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : ℝ≥0 :=
  Game.advantage (murEncRealGame ZUC A) (naeadPrivIdealGame A)

theorem murEncRealGame_eq_bind {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    murEncRealGame ZUC A =
      (PMF.uniformOfFintype Key).bind fun key =>
        ProbComp.eval (A.run fun q => do
          let tag ← ProbComp.uniform (BitString τ)
          return (listToBitString q.pt + takeBits q.pt.length (ZUC key (conv tag + q.nonce)),
            tag)) := by
  simp only [murEncRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]

theorem murEncPrivAdvantage_eq_gameAdvantage {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    murEncPrivAdvantage ZUC A = Game.advantage (murEncRealGame ZUC A) (naeadPrivIdealGame A) := rfl

/-- Explicit stream-PRF reduction for Lemma 3 (`main.tex:560`): replaces `ZUC` in `Enc` by the
stream keystream oracle, making `1` query of length `|P|` per encryption query of `A`. -/
noncomputable def murEncReduction {v τ L M : ℕ} (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : StreamPRFAdversary v M :=
  ProbOracleComp.simulate (fun q => do
    let tag ← ProbOracleComp.sample (ProbComp.uniform (BitString τ))
    let l : Fin (M + 1) := ⟨q.pt.length, by have := q.pt_length_le; omega⟩
    let z ← ProbOracleComp.query (spec := StreamQuerySpec v M) (conv tag + q.nonce, l)
    return (listToBitString q.pt + z, tag)) A

/-- Resource budget of `murEncReduction`: `IsEncBounded A q_E σ_E →
(murEncReduction A).IsBounded q_E σ_E`. -/
theorem isBounded_murEncReduction {v τ L M : ℕ} (hM : 128 * L ≤ M)
    {A : ProbOracleComp (AeadEncSpec v τ L) Bool} {qE σE : ℕ} (hA : IsEncBounded A qE σE) :
    (murEncReduction hM A).IsBounded qE σE := by
  refine ⟨?_, ?_⟩
  · refine hA.1.simulate fun q => ?_
    have h0 : (ProbOracleComp.sample (spec := StreamQuerySpec v M)
        (ProbComp.uniform (BitString τ))).IsQueryBounded 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) _
    simpa only [Nat.zero_add] using h0.bind fun tag => by
      let l : Fin (M + 1) := ⟨q.pt.length, by have := q.pt_length_le; omega⟩
      exact ((ProbOracleComp.IsQueryBounded.query (spec := StreamQuerySpec v M)
        (conv tag + q.nonce, l)).bind fun z =>
          OracleComp.IsCostBounded.pure (listToBitString q.pt + z, tag) 0).mono (by omega)
  · refine ProbOracleComp.isCostBounded_simulate
      (cost := fun q : EncQuery v L => q.pt.length)
      (cost' := fun r : BitString v × Fin (M + 1) => r.2.val) (fun q => ?_) hA.2
    have h0 : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (fun r : BitString v × Fin (M + 1) => r.2.val))
        (ProbOracleComp.sample (spec := StreamQuerySpec v M) (ProbComp.uniform (BitString τ))) 0 :=
      ProbOracleComp.isCostBounded_sample (fun r : BitString v × Fin (M + 1) => r.2.val) _
    simpa only [Nat.zero_add] using h0.bind fun tag => by
      let l : Fin (M + 1) := ⟨q.pt.length, by have := q.pt_length_le; omega⟩
      have hq1 := ProbOracleComp.isCostBounded_query (spec := StreamQuerySpec v M)
        (fun r : BitString v × Fin (M + 1) => r.2.val) (conv tag + q.nonce, l)
      exact (hq1.bind fun z => OracleComp.IsCostBounded.pure
        (listToBitString q.pt + z, tag) 0).mono (by simp [l])

private theorem streamPrfRealGame_murEncReduction {Key : Type} [Fintype Key] [Nonempty Key]
    {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    streamPrfRealGame ZUC (murEncReduction hM A) = murEncRealGame ZUC A := by
  rw [streamPrfRealGame_eq_bind, murEncRealGame_eq_bind]
  simp only [murEncReduction, ProbOracleComp.eval_run, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun K => ?_)
  rw [ProbOracleComp.interpret_simulate]
  congr 1
  funext x
  cases x with
  | inl m => rfl
  | inr q =>
    dsimp only [OracleComp.sumHandler]
    rw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
      ← OracleComp.evalWith_eq_interpret]
    change (ProbComp.eval (ProbComp.uniform (BitString τ))).bind _ = _
    rw [ProbComp.eval_uniform]
    refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun tag => ?_)
    simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind,
      PMF.monad_pure_eq_pure]

private theorem streamPrfIdealGame_murEncReduction {v τ L M : ℕ} (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    streamPrfIdealGame (murEncReduction hM A) =
      murEncRealGame (fun (R : BitString v → BitString M) => R) A :=
  streamPrfRealGame_murEncReduction (fun (R : BitString v → BitString M) => R) hM A

section IdealEnc

variable {v τ L M : ℕ}

private theorem map_uniform_xor_takeBits {l : ℕ} (hl : l ≤ M) (p : BitString l) :
    (PMF.uniformOfFintype (BitString M)).map (fun z => p + takeBits l z) =
      PMF.uniformOfFintype (BitString l) := by
  let split : BitString M ≃ BitString l × BitString (M - l) :=
    { toFun := fun z => (p + takeBits l z, fun j => z ⟨l + j.val, by omega⟩)
      invFun := fun ab i => if h : i.val < l then (p + ab.1) ⟨i.val, h⟩
        else ab.2 ⟨i.val - l, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h : i.val < l
        · simp only [h, ↓reduceDIte]
          change xor (p ⟨i.val, h⟩) (xor (p ⟨i.val, h⟩) (takeBits l z ⟨i.val, h⟩)) = z i
          rw [takeBits_apply_of_lt (i := ⟨i.val, h⟩) _ i.isLt]
          simp
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · change xor (p i) (takeBits l (fun j => if h : j.val < l then (p + a) ⟨j.val, h⟩
              else b ⟨j.val - l, by omega⟩) i) = a i
          rw [takeBits_apply_of_lt _ (show i.val < M by omega)]
          simp only [i.isLt, ↓reduceDIte]
          change xor (p i) (xor (p i) (a i)) = a i
          simp
        · have hnot : ¬ (l + i.val < l) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega) }
  have hcomp : (fun z : BitString M => p + takeBits l z) = Prod.fst ∘ split := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv split,
    Probability.PMF.uniformOfFintype_prod_map_fst]

private noncomputable def murEncFullReduction (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    ProbOracleComp (fun _ : BitString v => BitString M) Bool :=
  ProbOracleComp.simulate (fun q => do
    let tag ← ProbOracleComp.sample (ProbComp.uniform (BitString τ))
    let z ← ProbOracleComp.query (spec := fun _ : BitString v => BitString M) (conv tag + q.nonce)
    return (listToBitString q.pt + takeBits q.pt.length z, tag)) A

private noncomputable def encLazyUnflagged (q : EncQuery v L) :
    StateT (List (BitString v × BitString M)) PMF (BitString q.pt.length × BitString τ) :=
  fun cache =>
    (PMF.uniformOfFintype (BitString τ)).bind fun tag =>
      let iv : BitString v := conv tag + q.nonce
      match cache.lookup iv with
      | some z => PMF.pure ((listToBitString q.pt + takeBits q.pt.length z, tag), cache)
      | none =>
        (PMF.uniformOfFintype (BitString M)).map fun z =>
          ((listToBitString q.pt + takeBits q.pt.length z, tag), (iv, z) :: cache)

private noncomputable def encLazyStep (q : EncQuery v L)
    (cache : List (BitString v × BitString M)) :
    PMF ((BitString q.pt.length × BitString τ) × (List (BitString v × BitString M) × Bool)) :=
  (PMF.uniformOfFintype (BitString τ)).bind fun tag =>
    let iv : BitString v := conv tag + q.nonce
    match cache.lookup iv with
    | some z => PMF.pure ((listToBitString q.pt + takeBits q.pt.length z, tag), (cache, true))
    | none =>
      (PMF.uniformOfFintype (BitString M)).map fun z =>
        ((listToBitString q.pt + takeBits q.pt.length z, tag), ((iv, z) :: cache, false))

private noncomputable def encIdealStep (q : EncQuery v L)
    (cache : List (BitString v × BitString M)) :
    PMF ((BitString q.pt.length × BitString τ) × (List (BitString v × BitString M) × Bool)) :=
  (PMF.uniformOfFintype (BitString τ)).bind fun tag =>
    let iv : BitString v := conv tag + q.nonce
    let hit := (cache.lookup iv).isSome
    (PMF.uniformOfFintype (BitString M)).map fun z =>
      ((listToBitString q.pt + takeBits q.pt.length z, tag), ((iv, z) :: cache, hit))

private theorem encLazy_identicalUntilBad_encIdeal :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (encLazyStep (v := v) (τ := τ) (L := L) (M := M)))
      (OracleComp.withBadFlag (encIdealStep (v := v) (τ := τ) (L := L) (M := M)))
      OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q cache res cache' => ?_
  simp only [encLazyStep, encIdealStep, PMF.bind_apply]
  refine tsum_congr fun tag => congrArg (_ * ·) ?_
  cases h : cache.lookup (conv tag + q.nonce) with
  | none => simp
  | some z =>
    simp only [Option.isSome_some, PMF.pure_apply, PMF.map_apply]
    have hne : (res, cache', false) ≠
        ((listToBitString q.pt + takeBits q.pt.length z, tag), cache, true) := by simp
    simp only [hne, ↓reduceIte]
    symm
    refine tsum_eq_zero_iff.mpr fun w => ?_
    have hne2 : (res, cache', false) ≠
        ((listToBitString q.pt + takeBits q.pt.length w, tag),
          (conv tag + q.nonce, w) :: cache, true) := by simp
    simp [hne2]

private theorem runWith_memoize_fullReduction_eq_encLazy
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (cache : List (BitString v × BitString M)) :
    ProbOracleComp.runWith (memoize fun _ : BitString v => PMF.uniformOfFintype (BitString M))
      (murEncFullReduction (M := M) A) cache =
    ProbOracleComp.runWith (encLazyUnflagged (v := v) (τ := τ) (L := L) (M := M)) A cache := by
  induction A generalizing cache with
  | pure a =>
    simp [murEncFullReduction, ProbOracleComp.runWith_pure]
  | liftBind x cont ih =>
    have hlb : PFunctor.FreeM.liftBind x cont =
        OracleComp.query (spec := probOracleSpec (AeadEncSpec v τ L)) x >>= cont := rfl
    cases x with
    | inl m =>
      have hsim : murEncFullReduction (M := M) (PFunctor.FreeM.liftBind (Sum.inl m) cont) =
          ProbOracleComp.sample (spec := fun _ : BitString v => BitString M)
            (ProbComp.unifFin m) >>= fun i => murEncFullReduction (M := M) (cont i) := by
        rw [murEncFullReduction, hlb]
        have hq : OracleComp.query (spec := probOracleSpec (AeadEncSpec v τ L)) (Sum.inl m) =
            ProbOracleComp.sample (ProbComp.unifFin m) := rfl
        rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
        rfl
      rw [hsim]
      simp only [ProbOracleComp.runWith_eq_run_interpret]
      rw [hlb, OracleComp.interpret_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample]
      dsimp only [OracleComp.sumHandler, StateT.run, StateT.lift]
      rw [ProbComp.eval_unifFin]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
      refine congrArg ((ProbComp.unifOracle m).bind) (funext fun i => ?_)
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih i cache
    | inr q =>
      have hsim : murEncFullReduction (M := M) (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
          (do
            let tag ← ProbOracleComp.sample (ProbComp.uniform (BitString τ))
            let z ← ProbOracleComp.query (spec := fun _ : BitString v => BitString M)
              (conv tag + q.nonce)
            murEncFullReduction (M := M)
              (cont (listToBitString q.pt + takeBits q.pt.length z, tag))) := by
        rw [murEncFullReduction, hlb]
        have hq : OracleComp.query (spec := probOracleSpec (AeadEncSpec v τ L)) (Sum.inr q) =
            ProbOracleComp.query (spec := AeadEncSpec v τ L) q := rfl
        rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
        simp [bind_assoc]
        rfl
      rw [hsim]
      simp only [ProbOracleComp.runWith_eq_run_interpret]
      rw [hlb, OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
        ProbComp.eval_uniform]
      dsimp only [OracleComp.sumHandler, encLazyUnflagged, StateT.run]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind]
      refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun tag => ?_)
      dsimp only [Function.comp_def]
      change StateT.run (OracleComp.interpret _ (ProbOracleComp.query _ >>= _)) cache = _
      rw [OracleComp.interpret_bind, ProbOracleComp.interpret_query, StateT.run_bind]
      dsimp only [memoize, StateT.run]
      cases hlu : cache.lookup (conv tag + q.nonce) with
      | some z =>
        simp only [PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih _ cache
      | none =>
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
          PMF.bind_map]
        refine congrArg ((PMF.uniformOfFintype (BitString M)).bind) (funext fun z => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, Function.comp_def] using
          ih _ ((conv tag + q.nonce, z) :: cache)

private theorem murEncRealGame_ideal_eq_encLazy (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    murEncRealGame (fun (R : BitString v → BitString M) => R) A =
      ((ProbOracleComp.runWith (OracleComp.withBadFlag
        (encLazyStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).map Prod.fst) := by
  have heager : murEncRealGame (fun (R : BitString v → BitString M) => R) A =
      (do
        let R ← PMF.pi fun _ : BitString v => PMF.uniformOfFintype (BitString M)
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun iv => PMF.pure (R iv))
          (murEncFullReduction (M := M) A)) := by
    rw [PMF.monad_bind_eq_bind, PMF.pi_uniformOfFintype]
    simp only [murEncRealGame, murEncFullReduction, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_run]
    refine congrArg ((PMF.uniformOfFintype (BitString v → BitString M)).bind) (funext fun R => ?_)
    rw [ProbOracleComp.interpret_simulate]
    congr 1
    funext x
    cases x with
    | inl m => rfl
    | inr q =>
      dsimp only [OracleComp.sumHandler]
      rw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
        ← OracleComp.evalWith_eq_interpret]
      change _ = (ProbComp.eval (ProbComp.uniform (BitString τ))).bind _
      rw [ProbComp.eval_uniform]
      refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun tag => ?_)
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
        OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind,
        PMF.monad_pure_eq_pure]
  rw [heager, RandomOracle.interpret_prob_eq_memoize, runWith_memoize_fullReduction_eq_encLazy]
  have hproj := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_withBadFlag_map_fst
      (encLazyStep (v := v) (τ := τ) (L := L) (M := M))
      (encLazyUnflagged (v := v) (τ := τ) (L := L) (M := M))
      (fun q cache => by
        simp only [encLazyStep, encLazyUnflagged, PMF.map_bind]
        refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun tag => ?_)
        cases cache.lookup (conv tag + q.nonce) with
        | some z => simp
        | none => simp [PMF.map_comp, Function.comp_def])
      A [] false)
  simp only [PMF.map_comp, Function.comp_def] at hproj
  exact hproj.symm

private theorem naeadPrivIdealGame_eq_encIdeal (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    naeadPrivIdealGame A =
      ((ProbOracleComp.runWith (OracleComp.withBadFlag
        (encIdealStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).map Prod.fst) := by
  have hproj := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_map_state
      (OracleComp.withBadFlag (encIdealStep (v := v) (τ := τ) (L := L) (M := M)))
      (fun q _ => (PMF.uniformOfFintype (BitString q.pt.length × BitString τ)).map (·, ()))
      (fun _ => ())
      (fun q ⟨cache, b⟩ => by
        simp only [OracleComp.withBadFlag, encIdealStep, PMF.map_comp, PMF.map_bind,
          Function.comp_def, Prod.map_apply, id_eq, ← PMF.uniformOfFintype_prod]
        have h1 : ∀ tag : BitString τ,
            ((PMF.uniformOfFintype (BitString M)).map fun z =>
              ((listToBitString q.pt + takeBits q.pt.length z, tag), ())) =
            (PMF.uniformOfFintype (BitString q.pt.length)).map fun c => ((c, tag), ()) := by
          intro tag
          have hl : q.pt.length ≤ M := le_trans q.pt_length_le hM
          rw [← map_uniform_xor_takeBits hl (listToBitString q.pt), PMF.map_comp]
          rfl
        have h2 : ((PMF.uniformOfFintype (BitString τ)).bind fun tag =>
            (PMF.uniformOfFintype (BitString M)).map fun z =>
              ((listToBitString q.pt + takeBits q.pt.length z, tag), ())) =
            (PMF.uniformOfFintype (BitString q.pt.length)).bind fun c =>
              (PMF.uniformOfFintype (BitString τ)).map fun tag => ((c, tag), ()) := by
          have hstep : ((PMF.uniformOfFintype (BitString τ)).bind fun tag =>
              (PMF.uniformOfFintype (BitString M)).map fun z =>
                ((listToBitString q.pt + takeBits q.pt.length z, tag), ())) =
              (PMF.uniformOfFintype (BitString τ)).bind fun tag =>
                (PMF.uniformOfFintype (BitString q.pt.length)).map fun c => ((c, tag), ()) :=
            congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext h1)
          rw [hstep]
          simp only [PMF.map, Function.comp_def]
          rw [PMF.bind_comm]
        exact h2)
      A ([], false))
  have hunit : (ProbOracleComp.runWith
      (fun q (_ : Unit) => (PMF.uniformOfFintype (BitString q.pt.length × BitString τ)).map (·, ()))
      A ()).map Prod.fst = naeadPrivIdealGame A := by
    rw [ProbOracleComp.runWith_readOnly
      (fun q (_ : Unit) => PMF.uniformOfFintype (BitString q.pt.length × BitString τ)) A (),
      PMF.map_comp, naeadPrivIdealGame_eq_interpret]
    simp only [Function.comp_def, OracleComp.evalWith_eq_interpret]
    exact PMF.map_id _
  rw [← hunit, ← hproj, PMF.map_comp]
  rfl

private theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases hk : (a == k) = true
    · simp only [hk, Option.some.injEq] at h
      have heq : a = k := beq_iff_eq.mp hk
      subst heq h
      exact List.mem_cons_self ..
    · have hk' : (a == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hk'] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem encIdeal_step_bad_le (hv : τ ≤ v) (q : EncQuery v L)
    (cache : List (BitString v × BitString M)) :
    (OracleComp.withBadFlag (encIdealStep (v := v) (τ := τ) (L := L) (M := M)) q
        (cache, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (cache.length : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  rw [OracleComp.withBadFlag_false, encIdealStep]
  have heq : ((PMF.uniformOfFintype (BitString τ)).bind fun tag =>
      (PMF.uniformOfFintype (BitString M)).map fun z =>
        ((listToBitString q.pt + takeBits q.pt.length z, tag),
          ((conv tag + q.nonce, z) :: cache,
            (cache.lookup (conv tag + q.nonce)).isSome))).toOuterMeasure
        {x | OracleComp.FlagBad x.2} =
      (PMF.uniformOfFintype (BitString τ)).toOuterMeasure
        {tag | (cache.lookup (conv tag + q.nonce)).isSome = true} := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hinner (tag : BitString τ) :
        ((PMF.uniformOfFintype (BitString M)).map fun z =>
          ((listToBitString q.pt + takeBits q.pt.length z, tag),
            ((conv tag + q.nonce, z) :: cache,
              (cache.lookup (conv tag + q.nonce)).isSome))).toOuterMeasure
          {x | OracleComp.FlagBad x.2} =
        if (cache.lookup (conv tag + q.nonce)).isSome = true then 1 else 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      cases h : (cache.lookup (conv tag + q.nonce)).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hempty : (fun z : BitString M =>
            ((listToBitString q.pt + takeBits q.pt.length z, tag),
              ((conv tag + q.nonce, z) :: cache, false))) ⁻¹'
              {x | OracleComp.FlagBad x.2} = ∅ := by
          ext z; simp [OracleComp.FlagBad]
        rw [hempty, MeasureTheory.measure_empty]
      · simp only [↓reduceIte]
        have huniv : (fun z : BitString M =>
            ((listToBitString q.pt + takeBits q.pt.length z, tag),
              ((conv tag + q.nonce, z) :: cache, true))) ⁻¹'
              {x | OracleComp.FlagBad x.2} = Set.univ := by
          ext z; simp [OracleComp.FlagBad]
        rw [huniv, PMF.toOuterMeasure_apply]
        simpa only [Set.indicator_univ] using (PMF.uniformOfFintype (BitString M)).tsum_coe
    simp only [hinner, PMF.toOuterMeasure_apply]
    refine tsum_congr fun tag => ?_
    by_cases h : (cache.lookup (conv tag + q.nonce)).isSome = true
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one]
    · have hf : (cache.lookup (conv tag + q.nonce)).isSome = false := Bool.eq_false_iff.mpr h
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf, Bool.false_eq_true, ↓reduceIte,
        mul_zero]
  rw [heq]
  have hsub : {tag : BitString τ | (cache.lookup (conv tag + q.nonce)).isSome = true} ⊆
      ⋃ p ∈ (cache.toFinset : Set (BitString v × BitString M)),
        {tag : BitString τ | conv tag + q.nonce = p.1} := by
    intro tag htag
    simp only [Set.mem_ofPred_eq, Option.isSome_iff_exists] at htag
    obtain ⟨w, hw⟩ := htag
    have hmem : (conv tag + q.nonce, w) ∈ cache := mem_of_lookup_eq_some hw
    exact Set.mem_iUnion₂.mpr ⟨(conv tag + q.nonce, w), List.mem_toFinset.mpr hmem, rfl⟩
  calc (PMF.uniformOfFintype (BitString τ)).toOuterMeasure
        {tag | (cache.lookup (conv tag + q.nonce)).isSome = true}
      ≤ (PMF.uniformOfFintype (BitString τ)).toOuterMeasure
          (⋃ p ∈ (cache.toFinset : Set (BitString v × BitString M)),
            {tag : BitString τ | conv tag + q.nonce = p.1}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ p ∈ cache.toFinset, (PMF.uniformOfFintype (BitString τ)).toOuterMeasure
          {tag : BitString τ | conv tag + q.nonce = p.1} :=
        MeasureTheory.measure_biUnion_finset_le cache.toFinset _
    _ ≤ ∑ _p ∈ cache.toFinset, (2 ^ τ : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hss : {tag : BitString τ | conv tag + q.nonce = p.1}.Subsingleton := by
          intro t₁ ht₁ t₂ ht₂
          simp only [Set.mem_ofPred_eq] at ht₁ ht₂
          have hconv : conv (v := v) t₁ = conv (v := v) t₂ := by
            have := ht₁.trans ht₂.symm
            funext i
            have hi := congrFun this i
            change xor (conv t₁ i) (q.nonce i) = xor (conv t₂ i) (q.nonce i) at hi
            cases h1 : conv t₁ i <;> cases h2 : conv t₂ i <;> cases h3 : q.nonce i <;> simp_all
          exact conv_injective hv hconv
        simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
          Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton hss
    _ = (cache.toFinset.card : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cache.length : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
        refine mul_le_mul_left ?_ _
        exact_mod_cast List.toFinset_card_le cache

/-- Ideal `Enc` privacy bound (`main.tex:568-570`): replacing `ZUC` by a uniform random keystream
function yields privacy advantage at most `C(q_E, 2) / 2^τ` whenever `τ ≤ v` and `128 * L ≤ M`. -/
theorem murEnc_ideal_priv_le (hv : τ ≤ v) (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) {qE : ℕ} (hqE : A.IsQueryBounded qE) :
    (murEncPrivAdvantage (fun (R : BitString v → BitString M) => R) A : ℝ≥0∞) ≤
      (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  have hiub := encLazy_identicalUntilBad_encIdeal (v := v) (τ := τ) (L := L) (M := M)
  have hbad_le : (ProbOracleComp.runWith (OracleComp.withBadFlag
        (encIdealStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤ (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
    have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
      (handler := OracleComp.withBadFlag (encIdealStep (v := v) (τ := τ) (L := L) (M := M)))
      (bad := OracleComp.FlagBad)
      (size := fun st => st.1.length) (δ := (2 ^ τ : ℝ≥0∞)⁻¹)
      (fun q ⟨cache, b⟩ hb => by
        have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        exact encIdeal_step_bad_le hv q cache)
      (fun q ⟨cache, b⟩ hb x hx _ => by
        have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        rw [OracleComp.withBadFlag_false, encIdealStep, PMF.mem_support_bind_iff] at hx
        obtain ⟨tag, -, hz⟩ := hx
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        simp)
      hqE (s := ([], false)) (by simp [OracleComp.FlagBad])
    simpa only [List.length_nil, mul_zero, zero_add] using h
  have hbad_eq := hiub.bad_eq A ([], false)
  have habs := hiub.abs_sub_le A ([], false) (fun x => PMF.pure x.1) true
  have h1 : ((ProbOracleComp.runWith (OracleComp.withBadFlag
        (encLazyStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).bind
        (fun x => PMF.pure x.1)) true =
      (murEncRealGame (fun (R : BitString v → BitString M) => R) A) true := by
    rw [murEncRealGame_ideal_eq_encLazy]; rfl
  have h2 : ((ProbOracleComp.runWith (OracleComp.withBadFlag
        (encIdealStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).bind
        (fun x => PMF.pure x.1)) true =
      (naeadPrivIdealGame A) true := by
    rw [naeadPrivIdealGame_eq_encIdeal hM]; rfl
  rw [h1, h2, hbad_eq] at habs
  have hfin : (ProbOracleComp.runWith (OracleComp.withBadFlag
        (encIdealStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (by positivity))) hbad_le
  have hadv : (murEncPrivAdvantage (fun (R : BitString v → BitString M) => R) A : ℝ≥0∞) ≤
      (ProbOracleComp.runWith (OracleComp.withBadFlag
        (encIdealStep (v := v) (τ := τ) (L := L) (M := M))) A ([], false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} := by
    rw [← ENNReal.ofReal_toReal hfin, murEncPrivAdvantage,
      ← ENNReal.ofReal_coe_nnreal, Game.coe_advantage]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Game.coe_succProbability] using habs)
  exact hadv.trans hbad_le

end IdealEnc

/-- **Lemma 3 (`Enc` Privacy, `main.tex:558-562`)**, explicit-reduction form: for any adaptive
CPA adversary `A₂` making at most `q_E` queries,
`Adv^{priv}_{Enc}(A₂) ≤ Adv^{prf}_{ZUC}(murEncReduction A₂) + C(q_E, 2) / 2^τ`. -/
theorem lemma3_enc_privacy_reduction {Key : Type} [Fintype Key] [Nonempty Key] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (hv : τ ≤ v) (hM : 128 * L ≤ M)
    (A₂ : ProbOracleComp (AeadEncSpec v τ L) Bool) {qE : ℕ} (hqE : A₂.IsQueryBounded qE) :
    (murEncPrivAdvantage ZUC A₂ : ℝ≥0∞) ≤
      (streamPrfAdvantage ZUC (murEncReduction hM A₂) : ℝ≥0∞) +
        (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  have htri : murEncPrivAdvantage ZUC A₂ ≤
      streamPrfAdvantage ZUC (murEncReduction hM A₂) +
        murEncPrivAdvantage (fun (R : BitString v → BitString M) => R) A₂ := by
    rw [murEncPrivAdvantage, murEncPrivAdvantage, streamPrfAdvantage_eq_gameAdvantage,
      streamPrfRealGame_murEncReduction ZUC hM A₂,
      streamPrfIdealGame_murEncReduction hM A₂]
    exact Game.advantage_triangle _ _ _
  calc (murEncPrivAdvantage ZUC A₂ : ℝ≥0∞)
      ≤ (streamPrfAdvantage ZUC (murEncReduction hM A₂) : ℝ≥0∞) +
          (murEncPrivAdvantage (fun (R : BitString v → BitString M) => R) A₂ : ℝ≥0∞) := by
        exact_mod_cast htri
    _ ≤ (streamPrfAdvantage ZUC (murEncReduction hM A₂) : ℝ≥0∞) +
          (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ :=
        add_le_add le_rfl (murEnc_ideal_priv_le hv hM A₂ hqE)

/-- **Lemma 3 (`Enc` Privacy, `main.tex:558-562`)**: for any adaptive CPA adversary `A₂` making at
most `q_E` queries of total plaintext bit-length `σ_E`,
`Adv^{priv}_{Enc}(A₂) ≤ Adv^{prf}_{ZUC}(q_E, σ_E) + C(q_E, 2) / 2^τ`. -/
theorem lemma3_enc_privacy {Key : Type} [Fintype Key] [Nonempty Key] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (hv : τ ≤ v) (hM : 128 * L ≤ M)
    (A₂ : ProbOracleComp (AeadEncSpec v τ L) Bool) {qE σE : ℕ} (hA₂ : IsEncBounded A₂ qE σE) :
    (murEncPrivAdvantage ZUC A₂ : ℝ≥0∞) ≤
      streamPrfMaxAdvantage ZUC qE σE + (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  calc (murEncPrivAdvantage ZUC A₂ : ℝ≥0∞)
      ≤ (streamPrfAdvantage ZUC (murEncReduction hM A₂) : ℝ≥0∞) +
          (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ :=
        lemma3_enc_privacy_reduction ZUC hv hM A₂ hA₂.1
    _ ≤ streamPrfMaxAdvantage ZUC qE σE + (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ :=
        add_le_add (streamPrfAdvantage_le_max ZUC (isBounded_murEncReduction hM hA₂)) le_rfl

end Papers.arxiv_2111_05117
