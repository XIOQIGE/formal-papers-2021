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

public import Papers.arxiv_2111_05117.ZucMurRefutations
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Two-Independent-Key `ZUC-MUR` Composition (Two-Key Lemma 1 & Theorem 2)

While literal single-key `ZUC-MUR` (`K₁ = K₂ = K`, `main.tex:404`) admits a deterministic forgery
and a single-query privacy distinguisher (`Papers.arxiv_2111_05117.ZucMurRefutations`), the
paper's SIV/NSIV composition argument (`main.tex:463-509`) becomes sound once `TagG` and `Enc` use
independent keys `K₁` and `K₂` (`key = ((H, K₁), K₂)`).

This module formalizes the two-independent-key variant (`zucMurTwoKeyEnc`, `zucMurTwoKeyDec`),
proves decryption correctness (`zucMurTwoKey_correct`), proves the SIV composition bound
(`lemma1_zucMurTwoKey`) via a three-game hybrid (`TagG` PRF reduction → decryption rejection bound
`q_D / 2^τ` under `IsMrAeadValid` → `Enc` privacy reduction), and composes it with the verified
`lemma2_tagG_prf` and `lemma3_enc_privacy` to obtain the full two-key mrAEAD bound
(`theorem2_zucMurTwoKey`).

## Main definitions

* `Papers.arxiv_2111_05117.zucMurTwoKeyEnc`, `Papers.arxiv_2111_05117.zucMurTwoKeyDec`:
  two-independent-key `ZUC-MUR` encryption and decryption.
* `Papers.arxiv_2111_05117.twoKeyTagGReduction`: explicit PRF reduction to `TagG` making at most
  `q_E + q_D` queries.
* `Papers.arxiv_2111_05117.twoKeyEncReduction`: explicit CPA reduction to `Enc` answering all
  decryption queries with `⊥`.

## Main results

* `Papers.arxiv_2111_05117.zucMurTwoKey_correct`: decryption correctness.
* `Papers.arxiv_2111_05117.lemma1_zucMurTwoKey`: SIV composition bound for two-key `ZUC-MUR`.
* `Papers.arxiv_2111_05117.theorem2_zucMurTwoKey`: full mrAEAD security bound for two-key
  `ZUC-MUR`.
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Two-Independent-Key `ZUC-MUR` Algorithms & Correctness -/

/-- Construct the `EncQuery` corresponding to a decryption query `dq` and candidate decrypted
plaintext `p : BitString dq.ct.length`. -/
@[expose] def mkEncQuery {v τ L : ℕ} (dq : DecQuery v τ L) (p : BitString dq.ct.length) :
    EncQuery v L where
  nonce := dq.nonce
  ad := dq.ad
  pt := List.ofFn p
  ad_lt := dq.ad_lt
  pt_lt := by simpa only [List.length_ofFn] using dq.ct_lt
  blocks_le := by
    rw [length_gcmHashInput, List.length_ofFn]
    simpa only [length_gcmHashInput] using dq.blocks_le

/-- Two-independent-key `ZUC-MUR` encryption: computes `Tag ← TagG_{H, K₁}(N, A, P)` with key
`(H, K₁)` and encrypts `P` using `ZUC₂` under independent key `K₂`. -/
@[expose] def zucMurTwoKeyEnc {Key₁ Key₂ : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M) (e : F ≃+ BitString 128)
    (key : (BitString 128 × Key₁) × Key₂) (q : EncQuery v L) :
    BitString q.pt.length × BitString τ :=
  let tag : BitString τ := tagG ZUC₁ e key.1 q
  let iv1 : BitString v := conv tag + q.nonce
  let z : BitString q.pt.length := takeBits q.pt.length (ZUC₂ key.2 iv1)
  (listToBitString q.pt + z, tag)

/-- Two-independent-key `ZUC-MUR` decryption: decrypts with `ZUC₂` under `K₂` and verifies the tag
with `TagG_{H, K₁}` under independent key `(H, K₁)`. -/
@[expose] def zucMurTwoKeyDec {Key₁ Key₂ : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M) (e : F ≃+ BitString 128)
    (key : (BitString 128 × Key₁) × Key₂) (q : DecQuery v τ L) :
    Option (BitString q.ct.length) :=
  let iv1 : BitString v := conv q.tag + q.nonce
  let z : BitString q.ct.length := takeBits q.ct.length (ZUC₂ key.2 iv1)
  let p : BitString q.ct.length := listToBitString q.ct + z
  let tag' : BitString τ := tagG ZUC₁ e key.1 (mkEncQuery q p)
  if tag' = q.tag then some p else none

/-- Exact `BitString` decryption correctness for two-independent-key `ZUC-MUR`. -/
theorem zucMurTwoKey_dec_mkDecQuery {Key₁ Key₂ : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M) (e : F ≃+ BitString 128)
    (hM : 128 * L ≤ M) (key : (BitString 128 × Key₁) × Key₂) (q : EncQuery v L) :
    let res := zucMurTwoKeyEnc (τ := τ) ZUC₁ ZUC₂ e key q
    zucMurTwoKeyDec ZUC₁ ZUC₂ e key (mkDecQuery q res.1 res.2) =
      some (fun i => listToBitString q.pt ⟨i.val, by simpa only [mkDecQuery_ct,
        List.length_ofFn] using i.isLt⟩) := by
  have hptM : q.pt.length ≤ M := le_trans q.pt_length_le hM
  dsimp only [zucMurTwoKeyEnc, zucMurTwoKeyDec]
  set tag := tagG (τ := τ) ZUC₁ e key.1 q
  set iv1 : BitString v := conv tag + q.nonce
  set c : BitString q.pt.length := listToBitString q.pt + takeBits q.pt.length (ZUC₂ key.2 iv1)
  have hp : (listToBitString (mkDecQuery q c tag).ct +
      takeBits (mkDecQuery q c tag).ct.length
        (ZUC₂ key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))) =
      fun i => listToBitString q.pt
        ⟨i.val, by simpa only [mkDecQuery_ct, List.length_ofFn] using i.isLt⟩ := by
    funext i
    have hi : i.val < q.pt.length := by simpa only [mkDecQuery_ct, List.length_ofFn] using i.isLt
    have hiM : i.val < M := lt_of_lt_of_le hi hptM
    change xor ((List.ofFn c)[i.val])
      (takeBits (mkDecQuery q c tag).ct.length (ZUC₂ key.2 iv1) i) = q.pt[i.val]
    simp only [List.getElem_ofFn, c]
    rw [takeBits_apply_of_lt (i := i) _ hiM]
    change xor (xor (q.pt[i.val]) (takeBits q.pt.length (ZUC₂ key.2 iv1) ⟨i.val, hi⟩))
      (ZUC₂ key.2 iv1 ⟨i.val, hiM⟩) = q.pt[i.val]
    rw [takeBits_apply_of_lt (i := ⟨i.val, hi⟩) _ hiM]
    simp
  have hpList : List.ofFn (listToBitString (mkDecQuery q c tag).ct +
      takeBits (mkDecQuery q c tag).ct.length
        (ZUC₂ key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))) = q.pt := by
    rw [hp]
    refine List.ext_getElem (by simp only [List.length_ofFn, mkDecQuery_ct]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, listToBitString_apply]
  have hqeq : mkEncQuery (mkDecQuery q c tag) (listToBitString (mkDecQuery q c tag).ct +
      takeBits (mkDecQuery q c tag).ct.length
        (ZUC₂ key.2 (conv (mkDecQuery q c tag).tag + (mkDecQuery q c tag).nonce))) = q :=
    EncQuery.ext rfl rfl hpList
  rw [hqeq]
  change (if tag = tag then some _ else none) = _
  simp only [↓reduceIte]
  exact congrArg some hp

/-- List-level correctness for two-independent-key `ZUC-MUR`. -/
theorem zucMurTwoKey_correct {Key₁ Key₂ : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M) (e : F ≃+ BitString 128)
    (hM : 128 * L ≤ M) (key : (BitString 128 × Key₁) × Key₂) (q : EncQuery v L) :
    let res := zucMurTwoKeyEnc (τ := τ) ZUC₁ ZUC₂ e key q
    (zucMurTwoKeyDec ZUC₁ ZUC₂ e key (mkDecQuery q res.1 res.2)).map List.ofFn = some q.pt := by
  dsimp only
  rw [zucMurTwoKey_dec_mkDecQuery (τ := τ) ZUC₁ ZUC₂ e hM key q]
  simp only [Option.map_some, Option.some.injEq]
  refine List.ext_getElem (by simp only [List.length_ofFn, mkDecQuery_ct]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn, listToBitString_apply]

/-! ### Explicit Reductions for Two-Key Lemma 1 -/

/-- Explicit PRF reduction to `TagG` for two-independent-key `ZUC-MUR`: samples `K₂` internally
and uses the `TagG` oracle on both encryption and decryption queries (making `1` oracle query per
`A` query). -/
noncomputable def twoKeyTagGReduction {Key₂ : Type} [Fintype Key₂] [Nonempty Key₂]
    {v τ L M : ℕ} (ZUC₂ : StreamKeyGen Key₂ v M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ProbOracleComp (fun _ : EncQuery v L => BitString τ) Bool :=
  ProbOracleComp.sample (spec := fun _ : EncQuery v L => BitString τ)
    (ProbComp.uniform Key₂) >>= fun K₂ =>
  ProbOracleComp.simulate (fun q => match q with
    | .inl eq => do
      let tag ← ProbOracleComp.query (spec := fun _ : EncQuery v L => BitString τ) eq
      return (listToBitString eq.pt + takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)), tag)
    | .inr dq => do
      let p := listToBitString dq.ct + takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))
      let tag' ← ProbOracleComp.query (spec := fun _ : EncQuery v L => BitString τ)
        (mkEncQuery dq p)
      return if tag' = dq.tag then some p else none) A

/-- Explicit CPA reduction to `Enc` for two-independent-key `ZUC-MUR`: forwards encryption queries
and answers all decryption queries with `⊥` (`none`). -/
def twoKeyEncReduction {v τ L : ℕ} (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ProbOracleComp (AeadEncSpec v τ L) Bool :=
  ProbOracleComp.simulate (fun q => match q with
    | .inl eq => ProbOracleComp.query (spec := AeadEncSpec v τ L) eq
    | .inr _ => pure none) A

/-- Query-count bound for `twoKeyTagGReduction`: `IsCcaBounded A qE qD σE σD` implies
`(twoKeyTagGReduction ZUC₂ A).IsQueryBounded (qE + qD)`. -/
theorem isQueryBounded_twoKeyTagGReduction {Key₂ : Type} [Fintype Key₂] [Nonempty Key₂]
    {v τ L M : ℕ} (ZUC₂ : StreamKeyGen Key₂ v M)
    {A : ProbOracleComp (AeadCcaSpec v τ L) Bool} {qE qD σE σD : ℕ}
    (hA : IsCcaBounded A qE qD σE σD) :
    (twoKeyTagGReduction ZUC₂ A).IsQueryBounded (qE + qD) := by
  have hsum : A.IsQueryBounded (qE + qD) := by
    have h := hA.1.add hA.2.1
    have hcost : (fun q : ℕ ⊕ (EncQuery v L ⊕ DecQuery v τ L) =>
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)) q +
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)) q) =
        Sum.elim (fun _ => 0) (fun _ => 1) := by
      funext q; cases q with
      | inl _ => rfl
      | inr q => cases q <;> rfl
    simpa only [ProbOracleComp.IsQueryBounded, hcost] using h
  have h0 : (ProbOracleComp.sample (spec := fun _ : EncQuery v L => BitString τ)
      (ProbComp.uniform Key₂)).IsQueryBounded 0 :=
    ProbOracleComp.isCostBounded_sample (fun _ => 1) _
  simpa only [twoKeyTagGReduction, Nat.zero_add] using h0.bind fun K₂ =>
    hsum.simulate fun q => by
      cases q with
      | inl eq =>
        exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun tag =>
          OracleComp.IsCostBounded.pure _ _⟩
      | inr dq =>
        exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun tag' =>
          OracleComp.IsCostBounded.pure _ _⟩

/-- Resource bound for `twoKeyEncReduction`: `IsCcaBounded A qE qD σE σD` implies
`IsEncBounded (twoKeyEncReduction A) qE σE`. -/
theorem isEncBounded_twoKeyEncReduction {v τ L : ℕ}
    {A : ProbOracleComp (AeadCcaSpec v τ L) Bool} {qE qD σE σD : ℕ}
    (hA : IsCcaBounded A qE qD σE σD) :
    IsEncBounded (twoKeyEncReduction A) qE σE := by
  refine ⟨?_, ?_⟩
  · refine ProbOracleComp.isCostBounded_simulate
      (cost := Sum.elim (fun _ : EncQuery v L => 1) (fun _ : DecQuery v τ L => 0))
      (cost' := fun _ : EncQuery v L => 1) (fun q => ?_) hA.1
    cases q with
    | inl eq => exact ProbOracleComp.IsQueryBounded.query (spec := AeadEncSpec v τ L) eq
    | inr dq => exact OracleComp.IsCostBounded.pure none 0
  · refine ProbOracleComp.isCostBounded_simulate
      (cost := Sum.elim (fun eq : EncQuery v L => eq.pt.length) (fun _ : DecQuery v τ L => 0))
      (cost' := fun eq : EncQuery v L => eq.pt.length) (fun q => ?_) hA.2.2.1
    cases q with
    | inl eq => exact OracleComp.IsCostBounded.query (Sum.inr eq)
    | inr dq => exact OracleComp.IsCostBounded.pure none 0

/-! ### Hybrid Games and Proofs of Two-Key Lemma 1 & Theorem 2 -/

section TwoKeyHybrid

variable {Key₁ Key₂ : Type} {F : Type*} [Field F] {v τ L M : ℕ}

private def twoKeyEncWith (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (q : EncQuery v L) :
    BitString q.pt.length × BitString τ :=
  (listToBitString q.pt + takeBits q.pt.length (ZUC₂ K₂ (conv (T q) + q.nonce)), T q)

private def twoKeyDecWith (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (q : DecQuery v τ L) :
    Option (BitString q.ct.length) :=
  let p := listToBitString q.ct + takeBits q.ct.length (ZUC₂ K₂ (conv q.tag + q.nonce))
  if T (mkEncQuery q p) = q.tag then some p else none

private theorem dec_eq_mkDecQuery_of_mkEncQuery_eq (ZUC₂ : StreamKeyGen Key₂ v M)
    (hM : 128 * L ≤ M) (K₂ : Key₂) (dq : DecQuery v τ L) (eq : EncQuery v L) (tag : BitString τ)
    (heq : mkEncQuery dq
      (listToBitString dq.ct + takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))) = eq)
    (htag : dq.tag = tag) :
    dq = mkDecQuery eq
      (listToBitString eq.pt + takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce))) tag := by
  have hnonce : dq.nonce = eq.nonce := congrArg EncQuery.nonce heq
  have had : dq.ad = eq.ad := congrArg EncQuery.ad heq
  have hpt : List.ofFn
      (listToBitString dq.ct + takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))) =
      eq.pt := congrArg EncQuery.pt heq
  have hlen : dq.ct.length = eq.pt.length := by
    rw [← hpt, List.length_ofFn]
  have hctM : dq.ct.length ≤ M := le_trans dq.ct_length_le hM
  refine DecQuery.ext hnonce had ?_ htag
  refine List.ext_getElem (by simp only [mkDecQuery_ct, List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
  have hi2 : i < eq.pt.length := hlen ▸ hi₁
  simp only [mkDecQuery_ct, List.getElem_ofFn]
  have hget : eq.pt[i]'hi2 =
      xor (dq.ct[i]'hi₁) (takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce)) ⟨i, hi₁⟩) := by
    have := congrArg (fun l : List Bool => l[i]?) hpt
    simp only [List.getElem?_eq_getElem hi2, List.getElem?_ofFn, hi₁, ↓reduceDIte,
      Option.some.injEq] at this
    rw [← this]
    rfl
  change dq.ct[i] = xor (eq.pt[i]'hi2)
    (takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)) ⟨i, hi2⟩)
  rw [hget]
  have htb : takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce)) ⟨i, hi₁⟩ =
      takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)) ⟨i, hi2⟩ := by
    have hiM : i < M := lt_of_lt_of_le hi₁ hctM
    rw [takeBits_apply_of_lt (i := ⟨i, hi₁⟩) _ hiM, takeBits_apply_of_lt (i := ⟨i, hi2⟩) _ hiM,
      htag, hnonce]
  rw [htb]
  cases dq.ct[i] <;> cases takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)) ⟨i, hi2⟩ <;> rfl

private noncomputable def twoKeyRun1 (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : PMF Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun q => match q with
      | .inl eq => PMF.pure (twoKeyEncWith ZUC₂ K₂ T eq)
      | .inr dq => PMF.pure (twoKeyDecWith ZUC₂ K₂ T dq)) A

private noncomputable def twoKeyRun2 (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : PMF Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun q => match q with
      | .inl eq => PMF.pure (twoKeyEncWith ZUC₂ K₂ T eq)
      | .inr _ => PMF.pure none) A

private noncomputable def twoKeyBadEvent (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) :
    ProbOracleComp (AeadCcaSpec v τ L) Bool → PMF Bool
  | .pure _ => PMF.pure false
  | .liftBind (.inl m) cont =>
      (ProbComp.unifOracle m).bind fun i => twoKeyBadEvent ZUC₂ K₂ T (cont i)
  | .liftBind (.inr (.inl eq)) cont =>
      twoKeyBadEvent ZUC₂ K₂ T (cont (twoKeyEncWith ZUC₂ K₂ T eq))
  | .liftBind (.inr (.inr dq)) cont =>
      let p := listToBitString dq.ct + takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))
      if T (mkEncQuery dq p) = dq.tag then PMF.pure true
      else twoKeyBadEvent ZUC₂ K₂ T (cont none)

private noncomputable def twoKeyGame1 [Fintype Key₂] [Nonempty Key₂] (ZUC₂ : StreamKeyGen Key₂ v M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : Game :=
  (PMF.uniformOfFintype Key₂).bind fun K₂ =>
    (PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
      twoKeyRun1 ZUC₂ K₂ T A

private noncomputable def twoKeyGame2 [Fintype Key₂] [Nonempty Key₂] (ZUC₂ : StreamKeyGen Key₂ v M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) : Game :=
  (PMF.uniformOfFintype Key₂).bind fun K₂ =>
    (PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
      twoKeyRun2 ZUC₂ K₂ T A

private theorem cca_liftBind_inl {m : ℕ}
    (cont : Fin (m + 1) → ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    PFunctor.FreeM.liftBind (Sum.inl m) cont =
      ProbOracleComp.sample (spec := AeadCcaSpec v τ L) (ProbComp.unifFin m) >>= cont := rfl

private theorem cca_liftBind_inr (q : EncQuery v L ⊕ DecQuery v τ L)
    (cont : AeadCcaSpec v τ L q → ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    PFunctor.FreeM.liftBind (Sum.inr q) cont =
      ProbOracleComp.query (spec := AeadCcaSpec v τ L) q >>= cont := rfl

private theorem interpret_simulate_twoKeyTagG (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x : EncQuery v L => PMF.pure (T x))
        (ProbOracleComp.simulate (fun q => match q with
          | .inl eq => do
            let tag ← ProbOracleComp.query (spec := fun _ : EncQuery v L => BitString τ) eq
            return (listToBitString eq.pt + takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)),
              tag)
          | .inr dq => do
            let p := listToBitString dq.ct +
              takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))
            let tag' ← ProbOracleComp.query (spec := fun _ : EncQuery v L => BitString τ)
              (mkEncQuery dq p)
            return if tag' = dq.tag then some p else none) A) =
      twoKeyRun1 ZUC₂ K₂ T A := by
  induction A with
  | pure b =>
    simp [twoKeyRun1, ProbOracleComp.simulate_pure]
  | liftBind x cont ih =>
    cases x with
    | inl m =>
      rw [cca_liftBind_inl, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
        twoKeyRun1, OracleComp.interpret_bind, ProbOracleComp.interpret_sample]
      simp only [PMF.monad_bind_eq_bind]
      exact congrArg ((ProbComp.eval (ProbComp.unifFin m)).bind) (funext ih)
    | inr q =>
      rw [cca_liftBind_inr, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        OracleComp.interpret_bind, twoKeyRun1, OracleComp.interpret_bind,
        ProbOracleComp.interpret_query]
      cases q with
      | inl eq =>
        simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
        exact ih (twoKeyEncWith ZUC₂ K₂ T eq)
      | inr dq =>
        simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
        exact ih (twoKeyDecWith ZUC₂ K₂ T dq)

private theorem prfRealGame_twoKeyTagGReduction [Fintype Key₁] [Nonempty Key₁]
    [Fintype Key₂] [Nonempty Key₂] (ZUC₁ : StreamKeyGen Key₁ v M)
    (ZUC₂ : StreamKeyGen Key₂ v M) (e : F ≃+ BitString 128)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ProbComp.eval (PRF.realExperiment (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A)) =
      mrAeadRealGame (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A := by
  rw [PRF.eval_realExperiment, mrAeadRealGame_eq_bind]
  simp only [twoKeyTagGReduction, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    interpret_simulate_twoKeyTagG, ProbOracleComp.eval_run]
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  refine congrArg ((PMF.uniformOfFintype (BitString 128 × Key₁)).bind) (funext fun k1 => ?_)
  change (ProbComp.eval (ProbComp.uniform Key₂)).bind _ = _
  rw [ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype Key₂).bind) (funext fun k2 => ?_)
  simp only [twoKeyRun1, zucMurTwoKeyEnc, zucMurTwoKeyDec, twoKeyEncWith, twoKeyDecWith]
  congr 1
  funext q
  cases q with
  | inl _ => rfl
  | inr q => cases q <;> simp [OracleComp.sumHandler, ProbComp.eval_pure]

private theorem prfIdealGame_twoKeyTagGReduction [Fintype Key₂] [Nonempty Key₂]
    (ZUC₂ : StreamKeyGen Key₂ v M) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ProbComp.eval (PRF.idealExperiment (twoKeyTagGReduction ZUC₂ A)) = twoKeyGame1 ZUC₂ A := by
  rw [PRF.eval_idealExperiment]
  simp only [twoKeyTagGReduction, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    interpret_simulate_twoKeyTagG]
  have heq : (fun T : EncQuery v L → BitString τ =>
      (OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform Key₂)).bind fun K₂ =>
        twoKeyRun1 ZUC₂ K₂ T A) =
      fun T => (PMF.uniformOfFintype Key₂).bind fun K₂ => twoKeyRun1 ZUC₂ K₂ T A := by
    funext T
    change (ProbComp.eval (ProbComp.uniform Key₂)).bind _ = _
    rw [ProbComp.eval_uniform]
  change ((PMF.uniformOfFintype _).bind _) = _
  rw [show (fun f : EncQuery v L → BitString τ =>
      do let a ← OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform Key₂)
         twoKeyRun1 ZUC₂ a f A) =
      fun T => (PMF.uniformOfFintype Key₂).bind fun K₂ => twoKeyRun1 ZUC₂ K₂ T A from heq]
  rw [PMF.bind_comm]
  rfl

private theorem abs_sub_twoKeyRun1_twoKeyRun2_le (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (T : EncQuery v L → BitString τ) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    |(twoKeyRun1 ZUC₂ K₂ T A true).toReal - (twoKeyRun2 ZUC₂ K₂ T A true).toReal| ≤
      (twoKeyBadEvent ZUC₂ K₂ T A true).toReal := by
  induction A with
  | pure b =>
    simp [twoKeyRun1, twoKeyRun2, twoKeyBadEvent]
  | liftBind x cont ih =>
    cases x with
    | inl m =>
      have h1 : twoKeyRun1 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inl m) cont) true =
          ∑ i : Fin (m + 1), ProbComp.unifOracle m i * twoKeyRun1 ZUC₂ K₂ T (cont i) true := by
        rw [twoKeyRun1, cca_liftBind_inl, OracleComp.interpret_bind,
          ProbOracleComp.interpret_sample]
        change ((ProbComp.eval (ProbComp.unifFin m)).bind
          fun i => twoKeyRun1 ZUC₂ K₂ T (cont i)) true = _
        rw [ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
        rfl
      have h2 : twoKeyRun2 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inl m) cont) true =
          ∑ i : Fin (m + 1), ProbComp.unifOracle m i * twoKeyRun2 ZUC₂ K₂ T (cont i) true := by
        rw [twoKeyRun2, cca_liftBind_inl, OracleComp.interpret_bind,
          ProbOracleComp.interpret_sample]
        change ((ProbComp.eval (ProbComp.unifFin m)).bind
          fun i => twoKeyRun2 ZUC₂ K₂ T (cont i)) true = _
        rw [ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
        rfl
      have hb : twoKeyBadEvent ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inl m) cont) true =
          ∑ i : Fin (m + 1), ProbComp.unifOracle m i * twoKeyBadEvent ZUC₂ K₂ T (cont i) true := by
        simp only [twoKeyBadEvent, PMF.bind_apply, tsum_fintype]
      rw [h1, h2, hb]
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)),
        ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)),
        ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin (m + 1),
              ((ProbComp.unifOracle m i * twoKeyRun1 ZUC₂ K₂ T (cont i) true).toReal -
               (ProbComp.unifOracle m i * twoKeyRun2 ZUC₂ K₂ T (cont i) true).toReal)|
          ≤ ∑ i : Fin (m + 1),
              |(ProbComp.unifOracle m i * twoKeyRun1 ZUC₂ K₂ T (cont i) true).toReal -
               (ProbComp.unifOracle m i * twoKeyRun2 ZUC₂ K₂ T (cont i) true).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1),
              (ProbComp.unifOracle m i * twoKeyBadEvent ZUC₂ K₂ T (cont i) true).toReal := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
              abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (ih i) ENNReal.toReal_nonneg
    | inr q =>
      cases q with
      | inl eq =>
        have h1 : twoKeyRun1 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl eq)) cont) =
            twoKeyRun1 ZUC₂ K₂ T (cont (twoKeyEncWith ZUC₂ K₂ T eq)) := by
          rw [twoKeyRun1, cca_liftBind_inr, OracleComp.interpret_bind,
            ProbOracleComp.interpret_query]
          simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
          rfl
        have h2 : twoKeyRun2 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl eq)) cont) =
            twoKeyRun2 ZUC₂ K₂ T (cont (twoKeyEncWith ZUC₂ K₂ T eq)) := by
          rw [twoKeyRun2, cca_liftBind_inr, OracleComp.interpret_bind,
            ProbOracleComp.interpret_query]
          simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
          rfl
        rw [h1, h2, twoKeyBadEvent]
        exact ih (twoKeyEncWith ZUC₂ K₂ T eq)
      | inr dq =>
        have h1 : twoKeyRun1 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont) =
            twoKeyRun1 ZUC₂ K₂ T (cont (twoKeyDecWith ZUC₂ K₂ T dq)) := by
          rw [twoKeyRun1, cca_liftBind_inr, OracleComp.interpret_bind,
            ProbOracleComp.interpret_query]
          simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
          rfl
        have h2 : twoKeyRun2 ZUC₂ K₂ T (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont) =
            twoKeyRun2 ZUC₂ K₂ T (cont none) := by
          rw [twoKeyRun2, cca_liftBind_inr, OracleComp.interpret_bind,
            ProbOracleComp.interpret_query]
          simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
          rfl
        rw [h1, h2]
        dsimp only [twoKeyBadEvent, twoKeyDecWith]
        split_ifs with hhit
        · simp only [PMF.pure_apply_self, ENNReal.toReal_one]
          have hle1 (p q : PMF Bool) : |(p true).toReal - (q true).toReal| ≤ 1 := by
            have ha0 : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
            have hb0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
            have ha1 : (p true).toReal ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p true)
            have hb1 : (q true).toReal ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one q true)
            rw [abs_le]
            constructor <;> linarith
          exact hle1 _ _
        · exact ih none

private def mergeTag (encSeen : List (EncQuery v L)) (f : EncQuery v L → BitString τ)
    (T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ) (q : EncQuery v L) : BitString τ :=
  if h : q ∈ encSeen then f q else T_rem ⟨q, h⟩

private theorem map_uniform_pi_eval_sub {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] (i₀ : α) :
    (PMF.uniformOfFintype (α → β)).map (fun f => f i₀) = PMF.uniformOfFintype β := by
  let eqv := Equiv.piSplitAt i₀ (fun _ : α => β)
  have hcomp : (fun f : α → β => f i₀) = Prod.fst ∘ eqv := by funext f; rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eqv]
  exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst

private def splitNotMemEquiv {α : Type*} (s : List α) (a : α) (ha : a ∉ s) :
    {x : {q : α // q ∉ s} // x ≠ ⟨a, ha⟩} ≃ {q : α // q ∉ a :: s} where
  toFun x := ⟨x.1.1, by
    intro hm
    rcases List.mem_cons.mp hm with heq | hmem
    · exact x.2 (Subtype.ext heq)
    · exact x.1.2 hmem⟩
  invFun y := ⟨⟨y.1, fun h => y.2 (List.mem_cons_of_mem a h)⟩, fun h => by
    have hv : y.1 = a := congrArg Subtype.val h
    exact y.2 (by rw [hv]; exact List.mem_cons_self)⟩
  left_inv x := rfl
  right_inv y := rfl

private theorem bind_uniform_notMem_cons {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] (s : List α) (a : α) (ha : a ∉ s)
    (F : ({q : α // q ∉ s} → β) → PMF γ) :
    (PMF.uniformOfFintype ({q : α // q ∉ s} → β)).bind F =
      (PMF.uniformOfFintype β).bind fun b =>
        (PMF.uniformOfFintype ({q : α // q ∉ a :: s} → β)).bind fun g =>
          F (fun x => if h : x = ⟨a, ha⟩ then b else g (splitNotMemEquiv s a ha ⟨x, h⟩)) := by
  let e : ({q : α // q ∉ s} → β) ≃ β × ({q : α // q ∉ a :: s} → β) :=
    { toFun := fun f => (f ⟨a, ha⟩, fun y => f ((splitNotMemEquiv s a ha).symm y).1)
      invFun := fun p x => if h : x = ⟨a, ha⟩ then p.1 else p.2 (splitNotMemEquiv s a ha ⟨x, h⟩)
      left_inv := fun f => by
        funext x
        by_cases h : x = ⟨a, ha⟩
        · subst h; simp
        · simp [h, splitNotMemEquiv]
      right_inv := fun ⟨b, g⟩ => by
        apply Prod.ext
        · simp
        · funext y
          have hne : y.1 ≠ a := fun h => y.2 (by rw [h]; exact List.mem_cons_self)
          simp [splitNotMemEquiv, hne] }
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.bind_map,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem mergeTag_split (encSeen : List (EncQuery v L)) (eq : EncQuery v L)
    (heq : eq ∉ encSeen) (f : EncQuery v L → BitString τ) (tag : BitString τ)
    (T_rem : {q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ) :
    mergeTag encSeen f
      (fun x => if h : x = ⟨eq, heq⟩ then tag else T_rem (splitNotMemEquiv encSeen eq heq ⟨x, h⟩)) =
      mergeTag (eq :: encSeen) (Function.update f eq tag) T_rem := by
  funext q
  simp only [mergeTag]
  by_cases h1 : q = eq
  · subst h1
    simp [heq]
  · by_cases h2 : q ∈ encSeen
    · have h3 : q ∈ eq :: encSeen := List.mem_cons_of_mem eq h2
      simp [h1, h2, h3]
    · have h3 : q ∉ eq :: encSeen := by simp [h1, h2]
      have hne : (⟨q, h2⟩ : {x // x ∉ encSeen}) ≠ ⟨eq, heq⟩ := fun h =>
        h1 (congrArg Subtype.val h)
      simp only [h2, h3, ↓reduceDIte, hne]
      rfl

private theorem avg_twoKeyBadEvent_le (ZUC₂ : StreamKeyGen Key₂ v M) (hM : 128 * L ≤ M) (K₂ : Key₂)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ∀ (encSeen : List (EncQuery v L)) (decForbid : List (DecQuery v τ L))
      (f : EncQuery v L → BitString τ) (qD : ℕ),
      (∀ eq ∈ encSeen,
        mkDecQuery eq (twoKeyEncWith ZUC₂ K₂ f eq).1 (f eq) ∈ decForbid) →
      MrAeadValidFrom encSeen decForbid A →
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qD →
      ((PMF.uniformOfFintype ({q : EncQuery v L // q ∉ encSeen} → BitString τ)).bind fun T_rem =>
        twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem) A) true ≤
        (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  induction A with
  | pure b =>
    intro encSeen decForbid f qD _ _ _
    simp [twoKeyBadEvent, PMF.bind_const]
  | liftBind x cont ih =>
    intro encSeen decForbid f qD hinv hvalid hdec
    cases x with
    | inl m =>
      obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hdec
      simp only [Sum.elim_inl, Nat.sub_zero] at hcont
      simp only [twoKeyBadEvent]
      rw [PMF.bind_comm, PMF.bind_apply]
      calc ∑' i : Fin (m + 1), ProbComp.unifOracle m i *
            ((PMF.uniformOfFintype ({q : EncQuery v L // q ∉ encSeen} → BitString τ)).bind
              fun T_rem => twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem) (cont i)) true
          ≤ ∑' i : Fin (m + 1), ProbComp.unifOracle m i * ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) :=
            CompleteLattice.summable.tsum_le_tsum (fun i => mul_le_mul_right
              (ih i encSeen decForbid f qD hinv (hvalid i) (hcont i)) _) CompleteLattice.summable
        _ = (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr q =>
      cases q with
      | inl eq =>
        rcases hvalid with ⟨heq, hvalid_cont⟩
        obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hdec
        simp only [Sum.elim_inr, Sum.elim_inl, Nat.sub_zero] at hcont
        simp only [twoKeyBadEvent]
        rw [bind_uniform_notMem_cons encSeen eq heq]
        rw [PMF.bind_apply]
        calc ∑' tag : BitString τ, (PMF.uniformOfFintype (BitString τ) tag) *
              ((PMF.uniformOfFintype ({q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ)).bind
                fun T_rem =>
                  let T := mergeTag encSeen f (fun x =>
                    if h : x = ⟨eq, heq⟩ then tag
                    else T_rem (splitNotMemEquiv encSeen eq heq ⟨x, h⟩))
                  twoKeyBadEvent ZUC₂ K₂ T (cont (twoKeyEncWith ZUC₂ K₂ T eq))) true
            ≤ ∑' tag : BitString τ, (PMF.uniformOfFintype (BitString τ) tag) *
                ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹) := by
              refine CompleteLattice.summable.tsum_le_tsum (fun tag => mul_le_mul_right ?_ _)
                CompleteLattice.summable
              let f' := Function.update f eq tag
              let res := twoKeyEncWith ZUC₂ K₂ f' eq
              have hmerge (T_rem : {q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ) :
                  mergeTag encSeen f (fun x =>
                    if h : x = ⟨eq, heq⟩ then tag
                    else T_rem (splitNotMemEquiv encSeen eq heq ⟨x, h⟩)) =
                  mergeTag (eq :: encSeen) f' T_rem :=
                mergeTag_split encSeen eq heq f tag T_rem
              have hres (T_rem : {q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ) :
                  twoKeyEncWith ZUC₂ K₂ (mergeTag (eq :: encSeen) f' T_rem) eq = res := by
                simp [res, twoKeyEncWith, mergeTag]
              simp_rw [hmerge, hres]
              have hinv' : ∀ eq' ∈ eq :: encSeen,
                  mkDecQuery eq' (twoKeyEncWith ZUC₂ K₂ f' eq').1 (f' eq') ∈
                    mkDecQuery eq res.1 res.2 :: decForbid := by
                intro eq' heq'
                rcases List.mem_cons.mp heq' with rfl | hmem
                · exact List.mem_cons_self
                · have hne : eq' ≠ eq := fun h => heq (h ▸ hmem)
                  have hf' : f' eq' = f eq' := Function.update_of_ne hne tag f
                  have henc' : twoKeyEncWith ZUC₂ K₂ f' eq' = twoKeyEncWith ZUC₂ K₂ f eq' := by
                    simp [twoKeyEncWith, hf']
                  rw [hf', henc']
                  exact List.mem_cons_of_mem _ (hinv eq' hmem)
              exact ih res (eq :: encSeen) (mkDecQuery eq res.1 res.2 :: decForbid) f' qD
                hinv' (hvalid_cont res) (hcont res)
          _ = (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | inr dq =>
        rcases hvalid with ⟨hdq, hvalid_cont⟩
        obtain ⟨hqD1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hdec
        simp only [Sum.elim_inr] at hqD1 hcont
        set p := listToBitString dq.ct + takeBits dq.ct.length (ZUC₂ K₂ (conv dq.tag + dq.nonce))
        set eq' := mkEncQuery dq p
        rw [PMF.bind_apply]
        have hpoint (T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ) :
            (twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem)
              (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont)) true ≤
            (if mergeTag encSeen f T_rem eq' = dq.tag then (1 : ℝ≥0∞) else 0) +
              (twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem) (cont none)) true := by
          dsimp only [twoKeyBadEvent]
          split_ifs with hhit
          · simp
          · simp
        have hsplit : ∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
            (PMF.uniformOfFintype _ T_rem) *
              (twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem)
                (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont)) true ≤
            (∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
              (PMF.uniformOfFintype _ T_rem) *
                if mergeTag encSeen f T_rem eq' = dq.tag then (1 : ℝ≥0∞) else 0) +
            (∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
              (PMF.uniformOfFintype _ T_rem) *
                (twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem) (cont none)) true) := by
          rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
          refine CompleteLattice.summable.tsum_le_tsum (fun T_rem => ?_) CompleteLattice.summable
          rw [← mul_add]
          exact mul_le_mul_right (hpoint T_rem) _
        have hnow : (∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
            (PMF.uniformOfFintype _ T_rem) *
              if mergeTag encSeen f T_rem eq' = dq.tag then (1 : ℝ≥0∞) else 0) ≤
            (2 ^ τ : ℝ≥0∞)⁻¹ := by
          by_cases hmem : eq' ∈ encSeen
          · have hne : f eq' ≠ dq.tag := by
              intro heqt
              have hdec_eq := dec_eq_mkDecQuery_of_mkEncQuery_eq ZUC₂ hM K₂ dq eq' (f eq') rfl
                heqt.symm
              have hmem_forb := hinv eq' hmem
              rw [twoKeyEncWith] at hmem_forb
              exact hdq (hdec_eq ▸ hmem_forb)
            have hzero : ∀ T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
                (if mergeTag encSeen f T_rem eq' = dq.tag then (1 : ℝ≥0∞) else 0) = 0 := by
              intro T_rem
              simp [mergeTag, hmem, hne]
            simp_rw [hzero, mul_zero, tsum_zero]
            exact bot_le
          · have heval : (∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
                (PMF.uniformOfFintype _ T_rem) *
                  if mergeTag encSeen f T_rem eq' = dq.tag then (1 : ℝ≥0∞) else 0) =
                ((PMF.uniformOfFintype ({q : EncQuery v L // q ∉ encSeen} → BitString τ)).map
                  fun T_rem => T_rem ⟨eq', hmem⟩) dq.tag := by
              rw [PMF.map_apply]
              refine tsum_congr fun T_rem => ?_
              simp only [mergeTag, hmem, ↓reduceDIte]
              by_cases he : T_rem ⟨eq', hmem⟩ = dq.tag
              · simp [he]
              · simp [he, Ne.symm he]
            rw [heval, map_uniform_pi_eval_sub (⟨eq', hmem⟩ : {q : EncQuery v L // q ∉ encSeen}),
              PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
        have hlater : (∑' T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ,
            (PMF.uniformOfFintype _ T_rem) *
              (twoKeyBadEvent ZUC₂ K₂ (mergeTag encSeen f T_rem) (cont none)) true) ≤
            ((qD - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
          simpa only [PMF.bind_apply] using
            ih none encSeen decForbid f (qD - 1) hinv (hvalid_cont none) (hcont none)
        calc _ ≤ (2 ^ τ : ℝ≥0∞)⁻¹ + ((qD - 1 : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ :=
              hsplit.trans (add_le_add hnow hlater)
          _ = ((1 + (qD - 1) : ℕ) : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
              push_cast; ring
          _ = (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
              rw [Nat.add_sub_of_le hqD1]

private theorem advantage_twoKeyGame1_twoKeyGame2_le [Fintype Key₂] [Nonempty Key₂]
    (ZUC₂ : StreamKeyGen Key₂ v M)
    (hM : 128 * L ≤ M) (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) {qD : ℕ}
    (hvalid : IsMrAeadValid A)
    (hdec : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qD) :
    (Game.advantage (twoKeyGame1 ZUC₂ A) (twoKeyGame2 ZUC₂ A) : ℝ≥0∞) ≤
      (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  have hK₂_bound (K₂ : Key₂) :
      |(((PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
          twoKeyRun1 ZUC₂ K₂ T A) true).toReal -
        (((PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
          twoKeyRun2 ZUC₂ K₂ T A) true).toReal| ≤
        (((PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
          twoKeyBadEvent ZUC₂ K₂ T A) true).toReal := by
    simp only [PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
      ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
      ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
      ← Finset.sum_sub_distrib]
    calc |∑ T : EncQuery v L → BitString τ,
            (((PMF.uniformOfFintype _ T) * twoKeyRun1 ZUC₂ K₂ T A true).toReal -
             ((PMF.uniformOfFintype _ T) * twoKeyRun2 ZUC₂ K₂ T A true).toReal)|
        ≤ ∑ T : EncQuery v L → BitString τ,
            |((PMF.uniformOfFintype _ T) * twoKeyRun1 ZUC₂ K₂ T A true).toReal -
             ((PMF.uniformOfFintype _ T) * twoKeyRun2 ZUC₂ K₂ T A true).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T : EncQuery v L → BitString τ,
            ((PMF.uniformOfFintype _ T) * twoKeyBadEvent ZUC₂ K₂ T A true).toReal := by
          refine Finset.sum_le_sum fun T _ => ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub,
            abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_sub_twoKeyRun1_twoKeyRun2_le ZUC₂ K₂ T A)
            ENNReal.toReal_nonneg
  have hbad_K₂ (K₂ : Key₂) :
      ((PMF.uniformOfFintype (EncQuery v L → BitString τ)).bind fun T =>
        twoKeyBadEvent ZUC₂ K₂ T A) true ≤ (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
    let eqv : (EncQuery v L → BitString τ) ≃ ({q : EncQuery v L // q ∉ ([] : List (EncQuery v L))} →
        BitString τ) :=
      Equiv.piCongrLeft' (fun _ => BitString τ)
        { toFun := fun q => ⟨q, List.not_mem_nil⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hmerge : ∀ T_rem : {q : EncQuery v L // q ∉ ([] : List (EncQuery v L))} → BitString τ,
        eqv.symm T_rem = mergeTag [] (fun _ => 0) T_rem := by
      intro T_rem; funext q; simp [eqv, mergeTag]
    rw [← PMF.uniformOfFintype_map_equiv eqv.symm, PMF.bind_map]
    simp only [Function.comp_def, hmerge]
    exact avg_twoKeyBadEvent_le ZUC₂ hM K₂ A [] [] (fun _ => 0) qD
      (fun _ h => absurd h List.not_mem_nil) hvalid hdec
  have hfin : (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
  have hreal : (Game.advantage (twoKeyGame1 ZUC₂ A) (twoKeyGame2 ZUC₂ A) : ℝ) ≤
      ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹).toReal := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      twoKeyGame1, twoKeyGame2, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
    rw [ENNReal.toReal_sum (fun K₂ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
      ENNReal.toReal_sum (fun K₂ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
      ← Finset.sum_sub_distrib]
    calc |∑ K₂ : Key₂,
            (((PMF.uniformOfFintype Key₂ K₂) *
                ((PMF.uniformOfFintype _).bind fun T => twoKeyRun1 ZUC₂ K₂ T A) true).toReal -
             ((PMF.uniformOfFintype Key₂ K₂) *
                ((PMF.uniformOfFintype _).bind fun T => twoKeyRun2 ZUC₂ K₂ T A) true).toReal)|
        ≤ ∑ K₂ : Key₂,
            |((PMF.uniformOfFintype Key₂ K₂) *
                ((PMF.uniformOfFintype _).bind fun T => twoKeyRun1 ZUC₂ K₂ T A) true).toReal -
             ((PMF.uniformOfFintype Key₂ K₂) *
                ((PMF.uniformOfFintype _).bind fun T => twoKeyRun2 ZUC₂ K₂ T A) true).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ K₂ : Key₂, (PMF.uniformOfFintype Key₂ K₂).toReal *
            ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹).toReal := by
          refine Finset.sum_le_sum fun K₂ _ => ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
            abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ((hK₂_bound K₂).trans ?_) ENNReal.toReal_nonneg
          exact ENNReal.toReal_mono hfin (hbad_K₂ K₂)
      _ = (∑ K₂ : Key₂, (PMF.uniformOfFintype Key₂ K₂).toReal) *
            ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹).toReal := by
          rw [Finset.sum_mul]
      _ = ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹).toReal := by
          have hsum1 : (∑ K₂ : Key₂, PMF.uniformOfFintype Key₂ K₂) = 1 := by
            have := PMF.tsum_coe (PMF.uniformOfFintype Key₂)
            rwa [tsum_fintype] at this
          rw [← ENNReal.toReal_sum (fun K₂ _ => PMF.apply_ne_top _ _), hsum1, ENNReal.toReal_one,
            one_mul]
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem twoKeyRun2_avg_eq_murEnc (ZUC₂ : StreamKeyGen Key₂ v M) (K₂ : Key₂)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    ∀ (encSeen : List (EncQuery v L)) (decForbid : List (DecQuery v τ L))
      (f : EncQuery v L → BitString τ),
      MrAeadValidFrom encSeen decForbid A →
      ((PMF.uniformOfFintype ({q : EncQuery v L // q ∉ encSeen} → BitString τ)).bind fun T_rem =>
        twoKeyRun2 ZUC₂ K₂ (mergeTag encSeen f T_rem) A) =
      ProbComp.eval ((twoKeyEncReduction A).run fun q => do
        let tag ← ProbComp.uniform (BitString τ)
        return (listToBitString q.pt + takeBits q.pt.length (ZUC₂ K₂ (conv tag + q.nonce)),
          tag)) := by
  induction A with
  | pure b =>
    intro encSeen decForbid f _
    simp [twoKeyRun2, twoKeyEncReduction, ProbOracleComp.simulate_pure, ProbOracleComp.run_pure,
      PMF.bind_const]
  | liftBind x cont ih =>
    intro encSeen decForbid f hvalid
    cases x with
    | inl m =>
      have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inl m) cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= fun i => twoKeyEncReduction (cont i) := by
        rw [twoKeyEncReduction, cca_liftBind_inl, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample]
        rfl
      rw [hsim, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
        ProbComp.eval_unifFin]
      have hstep (T_rem : {q : EncQuery v L // q ∉ encSeen} → BitString τ) :
          twoKeyRun2 ZUC₂ K₂ (mergeTag encSeen f T_rem) (PFunctor.FreeM.liftBind (Sum.inl m) cont) =
            (ProbComp.unifOracle m).bind fun i =>
              twoKeyRun2 ZUC₂ K₂ (mergeTag encSeen f T_rem) (cont i) := by
        rw [twoKeyRun2, cca_liftBind_inl, OracleComp.interpret_bind,
          ProbOracleComp.interpret_sample]
        change (ProbComp.eval (ProbComp.unifFin m)).bind _ = _
        rw [ProbComp.eval_unifFin]
        rfl
      simp_rw [hstep]
      rw [PMF.bind_comm]
      exact congrArg ((ProbComp.unifOracle m).bind) (funext fun i =>
        ih i encSeen decForbid f (hvalid i))
    | inr q =>
      cases q with
      | inl eq =>
        rcases hvalid with ⟨heq, hvalid_cont⟩
        have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl eq)) cont) =
            ProbOracleComp.query (spec := AeadEncSpec v τ L) eq >>= fun res =>
              twoKeyEncReduction (cont res) := by
          rw [twoKeyEncReduction, cca_liftBind_inr, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query]
          rfl
        rw [hsim, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
          ProbComp.eval_bind, ProbComp.eval_uniform]
        simp only [ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        simp_rw [twoKeyRun2, cca_liftBind_inr, OracleComp.interpret_bind,
          ProbOracleComp.interpret_query, PMF.monad_bind_eq_bind, PMF.pure_bind]
        rw [bind_uniform_notMem_cons encSeen eq heq]
        refine congrArg ((PMF.uniformOfFintype (BitString τ)).bind) (funext fun tag => ?_)
        let f' := Function.update f eq tag
        let res : BitString eq.pt.length × BitString τ :=
          (listToBitString eq.pt + takeBits eq.pt.length (ZUC₂ K₂ (conv tag + eq.nonce)), tag)
        have hmerge (T_rem : {q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ) :
            mergeTag encSeen f (fun x =>
              if h : x = ⟨eq, heq⟩ then tag
              else T_rem (splitNotMemEquiv encSeen eq heq ⟨x, h⟩)) =
            mergeTag (eq :: encSeen) f' T_rem :=
          mergeTag_split encSeen eq heq f tag T_rem
        have hres (T_rem : {q : EncQuery v L // q ∉ eq :: encSeen} → BitString τ) :
            twoKeyEncWith ZUC₂ K₂ (mergeTag (eq :: encSeen) f' T_rem) eq = res := by
          simp [res, f', twoKeyEncWith, mergeTag]
        simp_rw [hmerge, hres]
        exact ih res (eq :: encSeen) (mkDecQuery eq res.1 res.2 :: decForbid) f' (hvalid_cont res)
      | inr dq =>
        rcases hvalid with ⟨_, hvalid_cont⟩
        have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont) =
            twoKeyEncReduction (cont none) := by
          rw [twoKeyEncReduction, cca_liftBind_inr, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query, pure_bind]
          rfl
        rw [hsim]
        simp_rw [twoKeyRun2, cca_liftBind_inr, OracleComp.interpret_bind,
          ProbOracleComp.interpret_query, PMF.monad_bind_eq_bind, PMF.pure_bind]
        exact ih none encSeen decForbid f (hvalid_cont none)

private theorem twoKeyGame2_eq_murEncRealGame [Fintype Key₂] [Nonempty Key₂]
    (ZUC₂ : StreamKeyGen Key₂ v M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) (hvalid : IsMrAeadValid A) :
    twoKeyGame2 ZUC₂ A = murEncRealGame ZUC₂ (twoKeyEncReduction A) := by
  rw [murEncRealGame_eq_bind]
  dsimp only [twoKeyGame2]
  refine congrArg ((PMF.uniformOfFintype Key₂).bind) (funext fun K₂ => ?_)
  let eqv : (EncQuery v L → BitString τ) ≃ ({q : EncQuery v L // q ∉ ([] : List (EncQuery v L))} →
      BitString τ) :=
    Equiv.piCongrLeft' (fun _ => BitString τ)
      { toFun := fun q => ⟨q, List.not_mem_nil⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hmerge : ∀ T_rem : {q : EncQuery v L // q ∉ ([] : List (EncQuery v L))} → BitString τ,
      eqv.symm T_rem = mergeTag [] (fun _ => 0) T_rem := by
    intro T_rem; funext q; simp [eqv, mergeTag]
  rw [← PMF.uniformOfFintype_map_equiv eqv.symm, PMF.bind_map]
  simp only [Function.comp_def, hmerge]
  exact twoKeyRun2_avg_eq_murEnc ZUC₂ K₂ A [] [] (fun _ => 0) hvalid

private theorem mrAeadIdealGame_eq_naeadPrivIdealGame
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) :
    mrAeadIdealGame A = naeadPrivIdealGame (twoKeyEncReduction A) := by
  induction A with
  | pure b =>
    rw [mrAeadIdealGame_eq_eval, naeadPrivIdealGame_eq_eval]
    simp [twoKeyEncReduction, ProbOracleComp.simulate_pure, ProbOracleComp.run_pure]
  | liftBind x cont ih =>
    cases x with
    | inl m =>
      have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inl m) cont) =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= fun i => twoKeyEncReduction (cont i) := by
        rw [twoKeyEncReduction, cca_liftBind_inl, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample]
        rfl
      rw [mrAeadIdealGame_eq_eval, naeadPrivIdealGame_eq_eval, hsim, cca_liftBind_inl,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbComp.eval_bind, ProbComp.eval_bind]
      exact congrArg ((ProbComp.eval (ProbComp.unifFin m)).bind) (funext ih)
    | inr q =>
      cases q with
      | inl eq =>
        have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl eq)) cont) =
            ProbOracleComp.query (spec := AeadEncSpec v τ L) eq >>= fun res =>
              twoKeyEncReduction (cont res) := by
          rw [twoKeyEncReduction, cca_liftBind_inr, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query]
          rfl
        rw [mrAeadIdealGame_eq_eval, naeadPrivIdealGame_eq_eval, hsim, cca_liftBind_inr,
          ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbComp.eval_bind, ProbComp.eval_bind]
        exact congrArg ((ProbComp.eval _).bind) (funext ih)
      | inr dq =>
        have hsim : twoKeyEncReduction (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr dq)) cont) =
            twoKeyEncReduction (cont none) := by
          rw [twoKeyEncReduction, cca_liftBind_inr, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query, pure_bind]
          rfl
        rw [mrAeadIdealGame_eq_eval, naeadPrivIdealGame_eq_eval, hsim, cca_liftBind_inr,
          ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        exact ih none

/-- **Repaired Two-Key Lemma 1**: for any mrAEAD-valid CCA adversary `A` making at most `q_D`
decryption queries, the two-independent-key `ZUC-MUR` variant satisfies
`Adv^{mrAEAD}(A) ≤ Adv^{prf}_{TagG}(twoKeyTagGReduction ZUC₂ A) +
Adv^{priv}_{Enc}(twoKeyEncReduction A) + q_D / 2^τ`. -/
theorem lemma1_zucMurTwoKey [Fintype Key₁] [Nonempty Key₁] [Fintype Key₂] [Nonempty Key₂]
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M)
    (e : F ≃+ BitString 128) (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) {qE qD σE σD : ℕ}
    (hvalid : IsMrAeadValid A) (hA : IsCcaBounded A qE qD σE σD) :
    (mrAeadAdvantage (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A : ℝ≥0∞) ≤
      (PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) : ℝ≥0∞) +
        (murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) : ℝ≥0∞) +
        (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  have htri1 : mrAeadAdvantage (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A ≤
      PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) +
        Game.advantage (twoKeyGame1 ZUC₂ A) (mrAeadIdealGame A) := by
    rw [mrAeadAdvantage_eq_gameAdvantage, PRF.advantage,
      prfRealGame_twoKeyTagGReduction ZUC₁ ZUC₂ e A,
      prfIdealGame_twoKeyTagGReduction ZUC₂ A]
    exact Game.advantage_triangle _ _ _
  have htri2 : Game.advantage (twoKeyGame1 ZUC₂ A) (mrAeadIdealGame A) ≤
      Game.advantage (twoKeyGame1 ZUC₂ A) (twoKeyGame2 ZUC₂ A) +
        murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) := by
    rw [murEncPrivAdvantage_eq_gameAdvantage, ← twoKeyGame2_eq_murEncRealGame ZUC₂ A hvalid,
      ← mrAeadIdealGame_eq_naeadPrivIdealGame A]
    exact Game.advantage_triangle _ _ _
  have hstep2 := advantage_twoKeyGame1_twoKeyGame2_le ZUC₂ hM A hvalid hA.2.1
  calc (mrAeadAdvantage (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A : ℝ≥0∞)
      ≤ (PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) : ℝ≥0∞) +
          ((Game.advantage (twoKeyGame1 ZUC₂ A) (twoKeyGame2 ZUC₂ A) : ℝ≥0∞) +
            (murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) : ℝ≥0∞)) := by
        exact_mod_cast htri1.trans (add_le_add le_rfl htri2)
    _ ≤ (PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) : ℝ≥0∞) +
          ((qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ +
            (murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) : ℝ≥0∞)) :=
        add_le_add le_rfl (add_le_add hstep2 le_rfl)
    _ = (PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) : ℝ≥0∞) +
          (murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) : ℝ≥0∞) +
          (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by ring

/-- **Repaired Two-Key Theorem 2**: for any mrAEAD-valid CCA adversary `A` with resource budget
`(q_E, q_D, σ_E, σ_D)`, `128 ≤ v`, `τ ≤ 128`, and `128 * L ≤ M`, the two-independent-key `ZUC-MUR`
variant satisfies the full mrAEAD bound
`Adv^{mrAEAD}(A) ≤ Adv^{prf}_{ZUC₁}(q_f, q_f · τ) + Adv^{prf}_{ZUC₂}(q_E, σ_E) +
C(q_f, 2) · (L / 2^{128}) + C(q_E, 2) · (1 / 2^τ) + q_D / 2^τ`, where `q_f = q_E + q_D`. -/
theorem theorem2_zucMurTwoKey [Fintype Key₁] [Nonempty Key₁] [Fintype Key₂] [Nonempty Key₂]
    (ZUC₁ : StreamKeyGen Key₁ v M) (ZUC₂ : StreamKeyGen Key₂ v M)
    (e : F ≃+ BitString 128) (hv : 128 ≤ v) (hτ128 : τ ≤ 128) (hL : 1 ≤ L) (hM : 128 * L ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) Bool) {qE qD σE σD : ℕ}
    (hvalid : IsMrAeadValid A) (hA : IsCcaBounded A qE qD σE σD) :
    (mrAeadAdvantage (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A : ℝ≥0∞) ≤
      streamPrfMaxAdvantage ZUC₁ (qE + qD) ((qE + qD) * τ) +
        streamPrfMaxAdvantage ZUC₂ qE σE +
        ((qE + qD).choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) +
        (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ +
        (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by
  have h1 := lemma1_zucMurTwoKey ZUC₁ ZUC₂ e hM A hvalid hA
  have h2 := lemma2_tagG_prf ZUC₁ e hv (by omega) (twoKeyTagGReduction ZUC₂ A)
    (isQueryBounded_twoKeyTagGReduction ZUC₂ hA)
  have h3 := lemma3_enc_privacy ZUC₂ (by omega) hM (twoKeyEncReduction A)
    (isEncBounded_twoKeyEncReduction hA)
  calc (mrAeadAdvantage (zucMurTwoKeyEnc ZUC₁ ZUC₂ e) (zucMurTwoKeyDec ZUC₁ ZUC₂ e) A : ℝ≥0∞)
      ≤ (PRF.advantage (tagG ZUC₁ e) (twoKeyTagGReduction ZUC₂ A) : ℝ≥0∞) +
          (murEncPrivAdvantage ZUC₂ (twoKeyEncReduction A) : ℝ≥0∞) +
          (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := h1
    _ ≤ (streamPrfMaxAdvantage ZUC₁ (qE + qD) ((qE + qD) * τ) +
            ((qE + qD).choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128)) +
          (streamPrfMaxAdvantage ZUC₂ qE σE + (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹) +
          (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ :=
        add_le_add (add_le_add h2 h3) le_rfl
    _ = streamPrfMaxAdvantage ZUC₁ (qE + qD) ((qE + qD) * τ) +
          streamPrfMaxAdvantage ZUC₂ qE σE +
          ((qE + qD).choose 2 : ℕ) * ((L : ℝ≥0∞) / 2 ^ 128) +
          (qE.choose 2 : ℕ) * (2 ^ τ : ℝ≥0∞)⁻¹ +
          (qD : ℝ≥0∞) * (2 ^ τ : ℝ≥0∞)⁻¹ := by ring

end TwoKeyHybrid

/-- Concrete standing-hypothesis non-vacuity witness for **Lemma 2**, **Lemma 3**,
**Two-Key Lemma 1**, and **Two-Key Theorem 2** on the ZUC-256 parameter set
(`v = 184, τ = 128, L = 2, M = 256`) over `GCMField` (`gcmBitEquiv`) using the nontrivial
`(q_E = 1, q_D = 1, σ_E = 128)` adversary `murForgeAdversary` (which breaks single-key `ZUC-MUR`
with probability `1`, but is bounded by `2 / 2^{128} + 1 / 2^{128}` against two-key `ZUC-MUR`). -/
theorem zucMurTwoKey_nonvacuous_zuc256 :
    let ZUC : StreamKeyGen (BitString 184 → BitString 256) 184 256 := fun R => R
    let A := murForgeAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num)
    IsMrAeadValid A ∧ IsCcaBounded A 1 1 128 0 ∧
      (mrAeadAdvantage (zucMurTwoKeyEnc ZUC ZUC gcmBitEquiv)
          (zucMurTwoKeyDec ZUC ZUC gcmBitEquiv) A : ℝ≥0∞) ≤
        streamPrfMaxAdvantage ZUC 2 (2 * 128) + streamPrfMaxAdvantage ZUC 1 128 +
          ((Nat.choose 2 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) / 2 ^ 128) +
          ((Nat.choose 1 2 : ℕ) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
          (1 : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  dsimp only
  have h := theorem2_zucMurTwoKey (fun R : BitString 184 → BitString 256 => R)
    (fun R : BitString 184 → BitString 256 => R) gcmBitEquiv (v := 184) (τ := 128) (L := 2)
    (M := 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (murForgeAdversary (v := 184) (τ := 128) (L := 2) (by norm_num) (by norm_num))
    (isMrAeadValid_murForgeAdversary (by norm_num) (by norm_num) (by norm_num))
    (isCcaBounded_murForgeAdversary (by norm_num) (by norm_num))
  exact ⟨isMrAeadValid_murForgeAdversary (by norm_num) (by norm_num) (by norm_num),
    isCcaBounded_murForgeAdversary (by norm_num) (by norm_num), by simpa using h⟩

end Papers.arxiv_2111_05117
