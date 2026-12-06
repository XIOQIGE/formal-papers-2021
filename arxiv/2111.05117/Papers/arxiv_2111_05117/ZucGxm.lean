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

public import Papers.arxiv_2111_05117.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Positivity

/-!
# ZUC-GXM Specification, Correctness, and Security Proof (Theorem 1)

This module formalizes Section 3 (`main.tex`, lines 187–369) of
*AEAD Modes for ZUC Family Stream Ciphers* (`arXiv:2111.05117`):

* Algorithms `ZUC-GXM_{H,K}` and `ZUC-GXM_D_{H,K}` (`main.tex:220-261`).
* Decryption correctness (`zucGxm_correct`).
* Ideal privacy (`Adv^{priv}_{$-GXM}(A) = 0`, `main.tex:317`) and **Theorem 1 (Privacy)**
  (`main.tex:289-293`) for arbitrary adaptive nonce-respecting CPA adversaries.
* Ideal authenticity (`Adv^{auth}_{$-GXM[τ]}(A) ≤ q_v * L / 2^τ`, `main.tex:359`) and
  **Theorem 1 (Authenticity)** (`main.tex:295-303`) for arbitrary adaptive interleaved
  encryption-nonce-respecting CCA adversaries.

## Main definitions

* `Papers.arxiv_2111_05117.zucGxmEnc`, `Papers.arxiv_2111_05117.zucGxmDec`: ZUC-GXM
  authenticated encryption and decryption.
* `Papers.arxiv_2111_05117.gxmPrivReduction`, `Papers.arxiv_2111_05117.gxmAuthReduction`:
  explicit stream-PRF reductions for privacy and authenticity.

## Main results

* `Papers.arxiv_2111_05117.zucGxm_correct`: decryption recovers the plaintext on valid outputs.
* `Papers.arxiv_2111_05117.zucGxm_ideal_priv_eq_zero`: `Adv^{priv}_{$-GXM}(A) = 0`.
* `Papers.arxiv_2111_05117.theorem1_zucGxm_privacy`: Theorem 1 (Privacy).
* `Papers.arxiv_2111_05117.zucGxm_ideal_auth_le`: `Adv^{auth}_{$-GXM[τ]}(A) ≤ q_v * L / 2^τ`.
* `Papers.arxiv_2111_05117.theorem1_zucGxm_authenticity`: Theorem 1 (Authenticity).
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

private theorem uniform_prod_bind {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind f =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f (a, b) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg ((PMF.uniformOfFintype α).bind) (funext fun a => ?_)
  rw [PMF.bind_map]
  rfl

private theorem bind_uniform_update {ι κ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (x : ι) (g : (ι → κ) → PMF γ) :
    (PMF.uniformOfFintype (ι → κ)).bind g =
      (PMF.uniformOfFintype (ι → κ)).bind fun f =>
        (PMF.uniformOfFintype κ).bind fun v => g (Function.update f x v) :=
  (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => x) (fun _ _ => rfl) g).symm

private theorem isCostBounded_mul_left {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ} (c : ℕ)
    (h : OracleComp.IsCostBounded cost program n) :
    OracleComp.IsCostBounded (fun q => c * cost q) program (c * n) := by
  induction h with
  | pure a k => exact .pure a (c * k)
  | liftBind q cont k _ ih =>
    rw [Nat.mul_add]
    exact .liftBind q cont (c * k) ih

/-! ### ZUC-GXM Encryption and Decryption (`main.tex:220-261`) -/

/-- ZUC-GXM encryption from a pre-generated keystream `z : BitString (q.pt.length + 128)`
(`main.tex:220-228`): splits `z = Z[0] ∥ Z[1]` (`|Z[0]| = 128`, `|Z[1]| = |P|`), computes
`C = P ⊕ Z[1]`, `Y = GHASH_H(A, C)`, and `Tag = MSB_τ(Z[0] ⊕ Y)`. -/
@[expose] def zucGxmEncFromStream {F : Type*} [Field F] {v τ L : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (H : BitString 128)
    (q : EncQuery v L) (z : BitString (q.pt.length + 128)) :
    BitString q.pt.length × BitString τ :=
  let z0 : BitString 128 := takeBits 128 z
  let z1 : BitString q.pt.length := fun i => z ⟨128 + i.val, by omega⟩
  let c : BitString q.pt.length := listToBitString q.pt + z1
  let y : BitString 128 := zucGhash e H q.ad (List.ofFn c)
  (c, msb τ hτ (z0 + y))

/-- ZUC-GXM decryption from a pre-generated keystream `z : BitString (q.ct.length + 128)`
(`main.tex:252-261`): verifies `MSB_τ(Z[0] ⊕ GHASH_H(A, C)) = Tag`, returning `some (C ⊕ Z[1])`
if valid and `none` (`⊥`) otherwise. -/
@[expose] def zucGxmDecFromStream {F : Type*} [Field F] {v τ L : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (H : BitString 128)
    (q : DecQuery v τ L) (z : BitString (q.ct.length + 128)) :
    Option (BitString q.ct.length) :=
  let z0 : BitString 128 := takeBits 128 z
  let z1 : BitString q.ct.length := fun i => z ⟨128 + i.val, by omega⟩
  let y : BitString 128 := zucGhash e H q.ad q.ct
  if msb τ hτ (z0 + y) = q.tag then some (listToBitString q.ct + z1) else none

/-- Algorithm `ZUC-GXM_{H,K}(N, A, P)` (`main.tex:220-228`) instantiated with a stream keystream
generator `ZUC : StreamKeyGen Key v M` (`128 * L + 128 ≤ M`). -/
@[expose] def zucGxmEnc {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (key : BitString 128 × Key) (q : EncQuery v L) :
    BitString q.pt.length × BitString τ :=
  zucGxmEncFromStream e hτ key.1 q (takeBits (q.pt.length + 128) (ZUC key.2 q.nonce))

/-- Algorithm `ZUC-GXM_D_{H,K}(N, A, C, Tag)` (`main.tex:252-261`) instantiated with `ZUC`. -/
@[expose] def zucGxmDec {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (key : BitString 128 × Key) (q : DecQuery v τ L) :
    Option (BitString q.ct.length) :=
  zucGxmDecFromStream e hτ key.1 q (takeBits (q.ct.length + 128) (ZUC key.2 q.nonce))

/-- Exact `BitString` correctness of `ZUC-GXM`: decrypting the output of `zucGxmEnc` on
`mkDecQuery q c t` always succeeds and recovers `q.pt`. -/
theorem zucGxm_dec_mkDecQuery {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (key : BitString 128 × Key) (q : EncQuery v L) :
    let res := zucGxmEnc ZUC e hτ key q
    zucGxmDec ZUC e hτ key (mkDecQuery q res.1 res.2) =
      some (fun i => listToBitString q.pt ⟨i.val, by simpa only [mkDecQuery_ct,
        List.length_ofFn] using i.isLt⟩) := by
  have hptM : q.pt.length + 128 ≤ M := by
    have := q.pt_length_le; omega
  dsimp only [zucGxmEnc, zucGxmDec, zucGxmEncFromStream, zucGxmDecFromStream]
  set c : BitString q.pt.length := listToBitString q.pt +
    fun i : Fin q.pt.length => takeBits (q.pt.length + 128) (ZUC key.2 q.nonce) ⟨128 + i.val,
      by omega⟩
  set t : BitString τ := msb τ hτ (takeBits 128 (takeBits (q.pt.length + 128) (ZUC key.2 q.nonce)) +
    zucGhash e key.1 q.ad (List.ofFn c))
  have hcond : msb τ hτ (takeBits 128 (takeBits ((mkDecQuery q c t).ct.length + 128)
      (ZUC key.2 (mkDecQuery q c t).nonce)) +
      zucGhash e key.1 (mkDecQuery q c t).ad (mkDecQuery q c t).ct) = (mkDecQuery q c t).tag := by
    simp only [mkDecQuery_nonce, mkDecQuery_ad, mkDecQuery_ct, mkDecQuery_tag]
    dsimp only [t]
    rw [takeBits_takeBits (by omega), takeBits_takeBits (by omega)]
  refine (ite_eq_left_iff.mpr fun h => absurd hcond h).trans (congrArg some ?_)
  funext i
  have hi : i.val < q.pt.length := by simpa only [mkDecQuery_ct, List.length_ofFn] using i.isLt
  have hi128 : 128 + i.val < M := by omega
  change xor ((List.ofFn c)[i.val])
    (takeBits ((List.ofFn c).length + 128) (ZUC key.2 q.nonce)
      ⟨128 + i.val, by rw [List.length_ofFn]; omega⟩) = q.pt[i.val]
  simp only [List.getElem_ofFn, c]
  rw [takeBits_apply_of_lt (i := ⟨128 + i.val, _⟩) _ hi128]
  change xor (xor (q.pt[i.val])
    (takeBits (q.pt.length + 128) (ZUC key.2 q.nonce) ⟨128 + i.val, by omega⟩))
    (ZUC key.2 q.nonce ⟨128 + i.val, hi128⟩) = q.pt[i.val]
  rw [takeBits_apply_of_lt (i := ⟨128 + i.val, _⟩) _ hi128]
  simp

/-- List-level correctness of `ZUC-GXM`: `(zucGxmDec ... (mkDecQuery q c t)).map List.ofFn =
some q.pt`. -/
theorem zucGxm_correct {Key : Type} {F : Type*} [Field F] {v τ L M : ℕ}
    (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (key : BitString 128 × Key) (q : EncQuery v L) :
    let res := zucGxmEnc ZUC e hτ key q
    (zucGxmDec ZUC e hτ key (mkDecQuery q res.1 res.2)).map List.ofFn = some q.pt := by
  dsimp only
  rw [zucGxm_dec_mkDecQuery ZUC e hτ hM key q]
  simp only [Option.map_some, Option.some.injEq]
  refine List.ext_getElem (by simp only [List.length_ofFn, mkDecQuery_ct]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_ofFn, listToBitString_apply]

/-! ### Keystream Overwrite Involution & One-Query Uniformity -/

section Overwrite

variable {F : Type*} [Field F] {v τ L M : ℕ}

private def gxmOverwrite' (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (H : BitString 128)
    (q : EncQuery v L) (c : BitString q.pt.length) (t : BitString τ) (z : BitString M) :
    BitString M :=
  fun i =>
    if h1 : i.val < τ then
      xor (t ⟨i.val, h1⟩) (zucGhash e H q.ad (List.ofFn c) ⟨i.val, lt_of_lt_of_le h1 hτ⟩)
    else if h2 : 128 ≤ i.val ∧ i.val < 128 + q.pt.length then
      xor (q.pt[i.val - 128]'(by omega)) (c ⟨i.val - 128, by omega⟩)
    else
      z i

private theorem enc_gxmOverwrite (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (q : EncQuery v L)
    (c : BitString q.pt.length) (t : BitString τ) (z : BitString M) :
    zucGxmEncFromStream e hτ H q
      (takeBits (q.pt.length + 128) (gxmOverwrite' e hτ H q c t z)) = (c, t) := by
  have hpt : q.pt.length ≤ 128 * L := q.pt_length_le
  have hc : (listToBitString q.pt + fun i : Fin q.pt.length =>
      takeBits (q.pt.length + 128) (gxmOverwrite' e hτ H q c t z) ⟨128 + i.val, by omega⟩) = c := by
    funext i
    have hiM : 128 + i.val < M := by omega
    have hnot : ¬ (128 + i.val < τ) := by omega
    have hmid : 128 ≤ 128 + i.val ∧ 128 + i.val < 128 + q.pt.length := ⟨by omega, by omega⟩
    change xor (q.pt[i.val]) (if h : 128 + i.val < M then
      gxmOverwrite' e hτ H q c t z ⟨128 + i.val, h⟩ else false) = c i
    simp only [hiM, ↓reduceDIte, gxmOverwrite', hnot, hmid, and_self]
    have hsub : 128 + i.val - 128 = i.val := by omega
    simp only [hsub, ← Bool.xor_assoc, bne_self_eq_false, Bool.false_xor]
  refine Prod.ext hc ?_
  dsimp only [zucGxmEncFromStream]
  rw [hc]
  funext i
  have hi128 : i.val < 128 := lt_of_lt_of_le i.isLt hτ
  have hiP : i.val < q.pt.length + 128 := by omega
  have hiM : i.val < M := by omega
  change xor (takeBits 128 (takeBits (q.pt.length + 128) (gxmOverwrite' e hτ H q c t z))
      ⟨i.val, hi128⟩) (zucGhash e H q.ad (List.ofFn c) ⟨i.val, hi128⟩) = t i
  rw [takeBits_takeBits (by omega), takeBits_apply_of_lt (i := ⟨i.val, hi128⟩) _ hiM]
  simp [gxmOverwrite', i.isLt]

private theorem gxmOverwrite_enc_self (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (q : EncQuery v L) (z : BitString M) :
    let res := zucGxmEncFromStream e hτ H q (takeBits (q.pt.length + 128) z)
    gxmOverwrite' e hτ H q res.1 res.2 z = z := by
  funext i
  dsimp only [gxmOverwrite', zucGxmEncFromStream]
  split_ifs with h1 h2
  · have hi128 : i.val < 128 := lt_of_lt_of_le h1 hτ
    change xor (xor (takeBits 128 (takeBits (q.pt.length + 128) z) ⟨i.val, hi128⟩) _) _ = z i
    rw [takeBits_takeBits (by omega), takeBits_apply_of_lt (i := ⟨i.val, hi128⟩) _ i.isLt]
    simp only [Bool.xor_assoc, bne_self_eq_false, Bool.xor_false]
  · have hidx : 128 + (i.val - 128) = i.val := by omega
    have hiP : 128 + (i.val - 128) < q.pt.length + 128 := by omega
    change xor (q.pt[i.val - 128]'(by omega))
      (xor (q.pt[i.val - 128]'(by omega)) (takeBits (q.pt.length + 128) z ⟨128 + (i.val - 128),
        hiP⟩)) = z i
    rw [takeBits_apply_of_lt (i := ⟨128 + (i.val - 128), hiP⟩) _ (show 128 + (i.val - 128) < M by
      omega)]
    simp only [hidx, ← Bool.xor_assoc, bne_self_eq_false, Bool.false_xor]
  · rfl

private theorem gxmOverwrite_idem (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (H : BitString 128)
    (q : EncQuery v L) (c₁ c₂ : BitString q.pt.length) (t₁ t₂ : BitString τ) (z : BitString M) :
    gxmOverwrite' e hτ H q c₁ t₁ (gxmOverwrite' e hτ H q c₂ t₂ z) =
      gxmOverwrite' e hτ H q c₁ t₁ z := by
  funext i
  dsimp only [gxmOverwrite']
  split_ifs <;> rfl

private theorem uniform_gxmEnc_overwrite {β : Type} (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (q : EncQuery v L)
    (G : BitString q.pt.length × BitString τ → BitString M → PMF β) :
    (PMF.uniformOfFintype (BitString M)).bind (fun z =>
        G (zucGxmEncFromStream e hτ H q (takeBits (q.pt.length + 128) z)) z) =
      (PMF.uniformOfFintype (BitString q.pt.length × BitString τ)).bind fun ct =>
        (PMF.uniformOfFintype (BitString M)).bind fun z' =>
          G ct (gxmOverwrite' e hτ H q ct.1 ct.2 z') := by
  let CT := BitString q.pt.length × BitString τ
  let enc (z : BitString M) : CT :=
    zucGxmEncFromStream e hτ H q (takeBits (q.pt.length + 128) z)
  let swap : CT × BitString M → CT × BitString M := fun p =>
    (enc p.2, gxmOverwrite' e hτ H q p.1.1 p.1.2 p.2)
  have hinv : Function.Involutive swap := fun ⟨⟨c, t⟩, z⟩ => by
    dsimp only [swap, enc]
    refine Prod.ext (enc_gxmOverwrite e hτ hM H q c t z) ?_
    rw [gxmOverwrite_idem]
    exact gxmOverwrite_enc_self e hτ H q z
  have hmap : (PMF.uniformOfFintype (CT × BitString M)).map swap =
      PMF.uniformOfFintype (CT × BitString M) :=
    PMF.uniformOfFintype_map_equiv (Equiv.ofBijective swap hinv.bijective)
  have hbind : ((PMF.uniformOfFintype (CT × BitString M)).map swap).bind
      (fun p => G (enc p.2) p.2) =
      (PMF.uniformOfFintype (CT × BitString M)).bind (fun p => G (enc p.2) p.2) := by
    rw [hmap]
  rw [PMF.bind_map] at hbind
  have hlhs : (PMF.uniformOfFintype (CT × BitString M)).bind
      (fun p => G (enc p.2) p.2) =
      (PMF.uniformOfFintype (BitString M)).bind (fun z => G (enc z) z) := by
    rw [uniform_prod_bind]
    simp only [PMF.bind_const]
  have hrhs : (PMF.uniformOfFintype (CT × BitString M)).bind
      ((fun p => G (enc p.2) p.2) ∘ swap) =
      (PMF.uniformOfFintype CT).bind fun ct =>
        (PMF.uniformOfFintype (BitString M)).bind fun z' =>
          G ct (gxmOverwrite' e hτ H q ct.1 ct.2 z') := by
    rw [uniform_prod_bind]
    refine congrArg ((PMF.uniformOfFintype CT).bind) (funext fun ct => ?_)
    refine congrArg ((PMF.uniformOfFintype (BitString M)).bind) (funext fun z' => ?_)
    dsimp only [Function.comp_def, swap, enc]
    rw [enc_gxmOverwrite e hτ hM H q ct.1 ct.2 z']
  rw [← hlhs, ← hrhs, hbind]

private theorem map_uniform_gxmEnc (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (q : EncQuery v L) :
    (PMF.uniformOfFintype (BitString M)).map
        (fun z => zucGxmEncFromStream e hτ H q (takeBits (q.pt.length + 128) z)) =
      PMF.uniformOfFintype (BitString q.pt.length × BitString τ) := by
  have h := uniform_gxmEnc_overwrite e hτ hM H q (fun ct _ => PMF.pure ct)
  simp only [PMF.bind_const, PMF.bind_pure] at h
  exact h

end Overwrite

/-! ### Theorem 1 (Privacy) (`main.tex:289-293, 312-325`) -/

/-- Explicit stream-PRF reduction `A_1` for ZUC-GXM privacy (`main.tex:323`): samples a fresh
uniform GHASH key `H ←$ {0,1}^{128}` and answers each encryption query `(N, A, P)` with one
length-`(|P| + 128)` call to the stream keystream oracle on `N`. -/
noncomputable def gxmPrivReduction {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) : StreamPRFAdversary v M := do
  let H ← ProbOracleComp.sample (ProbComp.uniform (BitString 128))
  ProbOracleComp.simulate (fun q => do
    let l : Fin (M + 1) := ⟨q.pt.length + 128, by have := q.pt_length_le; omega⟩
    let z ← ProbOracleComp.query (spec := StreamQuerySpec v M) (q.nonce, l)
    return zucGxmEncFromStream e hτ H q z) A

/-- Resource budget of `gxmPrivReduction`: if `A` makes at most `q` encryption queries of total
plaintext length `σ`, then `gxmPrivReduction` makes at most `q` stream-PRF queries requesting at
most `σ + 128 * q` total keystream bits. -/
theorem isBounded_gxmPrivReduction {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    {A : ProbOracleComp (AeadEncSpec v τ L) Bool} {q σ : ℕ} (hA : IsEncBounded A q σ) :
    (gxmPrivReduction e hτ hM A).IsBounded q (σ + 128 * q) := by
  refine ⟨?_, ?_⟩
  · rw [gxmPrivReduction]
    have h0 : (ProbOracleComp.sample (spec := StreamQuerySpec v M)
        (ProbComp.uniform (BitString 128))).IsQueryBounded 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) _
    simpa only [Nat.zero_add] using h0.bind fun H =>
      hA.1.simulate fun req => by
        let l : Fin (M + 1) := ⟨req.pt.length + 128, by have := req.pt_length_le; omega⟩
        simpa only [Nat.add_zero] using
          (ProbOracleComp.IsQueryBounded.query (spec := StreamQuerySpec v M) (req.nonce, l)).bind
            fun z => .pure (zucGxmEncFromStream e hτ H req z) 0
  · rw [gxmPrivReduction]
    have h0 : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (fun r : BitString v × Fin (M + 1) => r.2.val))
        (ProbOracleComp.sample (spec := StreamQuerySpec v M)
          (ProbComp.uniform (BitString 128))) 0 :=
      ProbOracleComp.isCostBounded_sample (fun r : BitString v × Fin (M + 1) => r.2.val) _
    simpa only [Nat.zero_add] using h0.bind fun H => by
      have hscale : OracleComp.IsCostBounded
          (Sum.elim (fun _ : ℕ => 0) (fun _ : EncQuery v L => 128)) A (128 * q) :=
        (isCostBounded_mul_left 128 hA.1).of_le fun x => by cases x <;> simp
      have hsum : OracleComp.IsCostBounded
          (Sum.elim (fun _ : ℕ => 0) (fun req : EncQuery v L => req.pt.length + 128)) A
          (σ + 128 * q) :=
        (hA.2.add hscale).of_le fun x => by cases x <;> simp
      refine ProbOracleComp.isCostBounded_simulate
        (cost := fun req : EncQuery v L => req.pt.length + 128)
        (cost' := fun r : BitString v × Fin (M + 1) => r.2.val) (fun req => ?_) hsum
      let l : Fin (M + 1) := ⟨req.pt.length + 128, by have := req.pt_length_le; omega⟩
      have hq1 := ProbOracleComp.isCostBounded_query
        (spec := StreamQuerySpec v M) (fun r : BitString v × Fin (M + 1) => r.2.val) (req.nonce, l)
      exact (hq1.bind fun z => OracleComp.IsCostBounded.pure
        (zucGxmEncFromStream e hτ H req z) 0).mono (by simp [l])

private theorem streamPrfRealGame_gxmPrivReduction {Key : Type} {F : Type*} [Fintype Key]
    [Nonempty Key] [Field F] {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M) (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    streamPrfRealGame ZUC (gxmPrivReduction e hτ hM A) =
      naeadPrivRealGame (zucGxmEnc ZUC e hτ) A := by
  rw [streamPrfRealGame_eq_bind, naeadPrivRealGame_eq_bind]
  simp only [gxmPrivReduction, ProbOracleComp.eval_run, ProbComp.eval_pure]
  rw [uniform_prod_bind, PMF.bind_comm]
  refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun K => ?_)
  rw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    ← OracleComp.evalWith_eq_interpret]
  change (ProbComp.eval (ProbComp.uniform (BitString 128))).bind _ = _
  rw [ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype (BitString 128)).bind) (funext fun H => ?_)
  rw [ProbOracleComp.interpret_simulate]
  congr 1
  funext x
  cases x with
  | inl m => rfl
  | inr q =>
    simp only [OracleComp.sumHandler, OracleComp.interpret_bind, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.monad_pure_eq_pure,
      zucGxmEnc]

private theorem streamPrfIdealGame_gxmPrivReduction {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) :
    streamPrfIdealGame (gxmPrivReduction e hτ hM A) =
      naeadPrivRealGame (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ) A :=
  streamPrfRealGame_gxmPrivReduction (fun (R : BitString v → BitString M) => R) e hτ hM A

private theorem gxm_ideal_priv_from {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M) (H : BitString 128)
    (seen : List (BitString v)) (base : BitString v → BitString M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (hNR : NonceRespectingFrom seen A) :
    (PMF.uniformOfFintype (BitString v → BitString M)).bind (fun R =>
      let R' (n : BitString v) := if n ∈ seen then base n else R n
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => PMF.pure (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R') q)))
        A) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun q : EncQuery v L => PMF.uniformOfFintype (BitString q.pt.length × BitString τ)))
        A := by
  induction A generalizing seen base with
  | pure a => simp
  | liftBind x cont ih =>
    have hlb : PFunctor.FreeM.liftBind x cont =
        OracleComp.query (spec := probOracleSpec (AeadEncSpec v τ L)) x >>= cont := rfl
    cases x with
    | inl m =>
      rw [hlb]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        PMF.monad_bind_eq_bind]
      rw [PMF.bind_comm]
      exact congrArg ((ProbComp.unifOracle m).bind) (funext fun i => ih i seen base (hNR i))
    | inr q =>
      obtain ⟨hfresh, hcont⟩ := hNR
      rw [hlb]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        PMF.monad_bind_eq_bind, PMF.pure_bind]
      rw [bind_uniform_update q.nonce]
      have hstep : (PMF.uniformOfFintype (BitString v → BitString M)).bind (fun R =>
          (PMF.uniformOfFintype (BitString M)).bind fun z =>
            let R' (n : BitString v) :=
              if n ∈ seen then base n else Function.update R q.nonce z n
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
              (fun q' => PMF.pure
                (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R') q')))
              (cont (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R') q))) =
          (PMF.uniformOfFintype (BitString M)).bind fun z =>
            let ct := zucGxmEncFromStream e hτ H q (takeBits (q.pt.length + 128) z)
            (PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
              let base' := Function.update base q.nonce z
              let R'' (n : BitString v) :=
                if n ∈ q.nonce :: seen then base' n else R n
              OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
                (fun q' => PMF.pure
                  (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R'') q')))
                (cont ct) := by
        rw [PMF.bind_comm]
        refine congrArg ((PMF.uniformOfFintype (BitString M)).bind) (funext fun z => ?_)
        refine congrArg ((PMF.uniformOfFintype (BitString v → BitString M)).bind)
          (funext fun R => ?_)
        have hqval : (if q.nonce ∈ seen then base q.nonce
            else Function.update R q.nonce z q.nonce) = z := by
          simp [hfresh]
        have hfun : ∀ n, (if n ∈ seen then base n else Function.update R q.nonce z n) =
            (if n ∈ q.nonce :: seen then Function.update base q.nonce z n else R n) := by
          intro n
          by_cases hn : n = q.nonce
          · subst hn; simp [hfresh]
          · simp [hn]
        dsimp only [zucGxmEnc]
        rw [hqval]
        congr 1
        funext y
        cases y with
        | inl _ => rfl
        | inr q' => simp only [OracleComp.sumHandler, hfun q'.nonce]
      rw [hstep]
      conv_lhs =>
        enter [2, z]
        rw [ih _ (q.nonce :: seen) (Function.update base q.nonce z) (hcont _)]
      rw [← map_uniform_gxmEnc e hτ hM H q, PMF.bind_map]
      rfl

private theorem zucGxm_ideal_priv_game_eq {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (hNR : IsNonceRespecting A) :
    naeadPrivRealGame (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ) A =
      naeadPrivIdealGame A := by
  rw [naeadPrivRealGame_eq_bind, naeadPrivIdealGame_eq_interpret]
  simp only [ProbOracleComp.eval_run, ProbComp.eval_pure]
  rw [uniform_prod_bind]
  have hH : ∀ H : BitString 128,
      (PMF.uniformOfFintype (BitString v → BitString M)).bind (fun R =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure (zucGxmEnc (fun f => f) e hτ (H, R) q))) A) =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q : EncQuery v L => PMF.uniformOfFintype (BitString q.pt.length × BitString τ)))
          A := by
    intro H
    simpa only [List.not_mem_nil, ↓reduceIte] using
      gxm_ideal_priv_from e hτ hM H [] (fun _ => 0) A hNR
  simp only [hH, PMF.bind_const]

/-- Ideal privacy of `$-GXM` (`main.tex:317`): for every adaptive nonce-respecting CPA adversary
`A`, replacing `ZUC` by a uniform random keystream function yields exact advantage `0`. -/
theorem zucGxm_ideal_priv_eq_zero {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (hNR : IsNonceRespecting A) :
    naeadPrivAdvantage (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ) A = 0 := by
  rw [naeadPrivAdvantage_eq_gameAdvantage, zucGxm_ideal_priv_game_eq e hτ hM A hNR,
    Game.advantage_self]

/-- **Theorem 1 (Privacy)** (`main.tex:289-293`), explicit-reduction form: for every adaptive
nonce-respecting CPA adversary `A`, the ZUC-GXM privacy advantage equals the stream-PRF advantage
of `gxmPrivReduction`. -/
theorem theorem1_zucGxm_privacy_reduction {Key : Type} {F : Type*} [Fintype Key] [Nonempty Key]
    [Field F] {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (hNR : IsNonceRespecting A) :
    naeadPrivAdvantage (zucGxmEnc ZUC e hτ) A =
      streamPrfAdvantage ZUC (gxmPrivReduction e hτ hM A) := by
  rw [naeadPrivAdvantage_eq_gameAdvantage, streamPrfAdvantage_eq_gameAdvantage,
    streamPrfRealGame_gxmPrivReduction ZUC e hτ hM A,
    streamPrfIdealGame_gxmPrivReduction e hτ hM A,
    zucGxm_ideal_priv_game_eq e hτ hM A hNR]

/-- **Theorem 1 (Privacy)** (`main.tex:289-293`): for every adaptive nonce-respecting CPA
adversary `A` making at most `q` encryption queries of total plaintext length `σ`,
`Adv^{priv}_{ZUC-GXM}(A) ≤ Adv^{prf}_{ZUC}(q, σ + 128 * q)`. -/
theorem theorem1_zucGxm_privacy {Key : Type} {F : Type*} [Fintype Key] [Nonempty Key]
    [Field F] {v τ L M : ℕ} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadEncSpec v τ L) Bool) (hNR : IsNonceRespecting A)
    {q σ : ℕ} (hA : IsEncBounded A q σ) :
    naeadPrivAdvantage (zucGxmEnc ZUC e hτ) A ≤ streamPrfMaxAdvantage ZUC q (σ + 128 * q) := by
  rw [theorem1_zucGxm_privacy_reduction ZUC e hτ hM A hNR]
  exact streamPrfAdvantage_le_max ZUC (isBounded_gxmPrivReduction e hτ hM hA)

/-! ### Theorem 1 (Authenticity) (`main.tex:295-303, 327-369`) -/

section IdealAuth

variable {F : Type*} [Field F] {v τ L M : ℕ}

private structure GxmEncEntry (v τ L : ℕ) where
  eq : EncQuery v L
  c : BitString eq.pt.length
  t : BitString τ

private def GxmEncEntry.toDec (entry : GxmEncEntry v τ L) : DecQuery v τ L :=
  mkDecQuery entry.eq entry.c entry.t

private def GxmLogConsistent (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M)
    (log : List (GxmEncEntry v τ L)) : Prop :=
  ∀ entry ∈ log,
    zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R) entry.eq = (entry.c, entry.t)

private def lookupPlaintext (log : List (GxmEncEntry v τ L)) (dq : DecQuery v τ L) :
    Option (BitString dq.ct.length) :=
  match log with
  | [] => none
  | entry :: rest =>
    if h : entry.toDec = dq then
      some (fun i => listToBitString entry.eq.pt ⟨i.val, by
        have := congrArg (fun d => d.ct.length) h
        simp only [GxmEncEntry.toDec, mkDecQuery_ct, List.length_ofFn] at this
        omega⟩)
    else
      lookupPlaintext rest dq

private theorem lookupPlaintext_isSome_iff (log : List (GxmEncEntry v τ L)) (dq : DecQuery v τ L) :
    (lookupPlaintext log dq).isSome ↔ dq ∈ log.map GxmEncEntry.toDec := by
  induction log with
  | nil => simp [lookupPlaintext]
  | cons entry rest ih =>
    simp only [lookupPlaintext, List.map_cons, List.mem_cons]
    by_cases h : entry.toDec = dq
    · simp [h]
    · simp [h, Ne.symm h, ih]

private theorem lookupPlaintext_eq_dec_of_mem (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (R : BitString v → BitString M)
    {log : List (GxmEncEntry v τ L)} (hlog : GxmLogConsistent e hτ H R log)
    {dq : DecQuery v τ L} (hdq : dq ∈ log.map GxmEncEntry.toDec) :
    lookupPlaintext log dq =
      zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq := by
  induction log with
  | nil => simp at hdq
  | cons entry rest ih =>
    simp only [lookupPlaintext]
    by_cases h : entry.toDec = dq
    · simp only [h, ↓reduceDIte]
      have henc := hlog entry (List.mem_cons_self ..)
      have hcor := zucGxm_dec_mkDecQuery (fun (f : BitString v → BitString M) => f) e hτ hM
        (H, R) entry.eq
      rcases entry with ⟨eq, c, t⟩
      dsimp only [GxmEncEntry.toDec] at h
      subst h
      have hpair : (c, t) = zucGxmEnc (fun f => f) e hτ (H, R) eq := henc.symm
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact hcor.symm
    · simp only [h, ↓reduceDIte]
      simp only [List.map_cons, List.mem_cons] at hdq
      rcases hdq with hhd | htl
      · exact absurd hhd.symm h
      · exact ih (fun x hx => hlog x (List.mem_cons_of_mem _ hx)) htl

private def gxmPushConsistent (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M) (eq : EncQuery v L)
    (s : Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L))) :
    Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L)) :=
  let res := zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R) eq
  ⟨⟨eq, res.1, res.2⟩ :: s.1, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Prod.mk.eta.symm
    · exact s.2 x hmem⟩

private noncomputable def gxmAuthStep (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M)
    (q : EncQuery v L ⊕ DecQuery v τ L)
    (s : Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L))) :
    PMF (AeadCcaSpec v τ L q ×
      (Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L)) × Bool)) :=
  match q with
  | .inl eq =>
    PMF.pure (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R) eq,
      (gxmPushConsistent e hτ H R eq s, false))
  | .inr dq =>
    let res := zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq
    PMF.pure (res, (s, res.isSome && decide (dq ∉ s.1.map GxmEncEntry.toDec)))

private noncomputable def gxmSimStep (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M)
    (q : EncQuery v L ⊕ DecQuery v τ L)
    (s : Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L))) :
    PMF (AeadCcaSpec v τ L q ×
      (Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L)) × Bool)) :=
  match q with
  | .inl eq =>
    PMF.pure (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R) eq,
      (gxmPushConsistent e hτ H R eq s, false))
  | .inr dq =>
    if dq ∈ s.1.map GxmEncEntry.toDec then
      PMF.pure (lookupPlaintext s.1 dq, (s, false))
    else
      PMF.pure (none,
        (s, (zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq).isSome))

private theorem gxmAuth_identicalUntilBad_gxmSim (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (R : BitString v → BitString M) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (gxmAuthStep e hτ H R (v := v) (τ := τ) (L := L)))
      (OracleComp.withBadFlag (gxmSimStep e hτ H R (v := v) (τ := τ) (L := L)))
      OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  cases q with
  | inl eq => rfl
  | inr dq =>
    simp only [gxmAuthStep, gxmSimStep]
    by_cases hmem : dq ∈ s.1.map GxmEncEntry.toDec
    · simp only [hmem, not_true_eq_false, decide_false, Bool.and_false, ↓reduceIte]
      rw [lookupPlaintext_eq_dec_of_mem e hτ hM H R s.2 hmem]
    · simp only [hmem, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      cases hdec : zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq with
      | none => simp
      | some p => simp [PMF.pure_apply]

private noncomputable def gxmSimUnrestricted (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M)
    (q : EncQuery v L ⊕ DecQuery v τ L) :
    StateT (List (GxmEncEntry v τ L) × Bool) PMF (AeadCcaSpec v τ L q) :=
  OracleComp.withBadFlag (fun q' log =>
    match q' with
    | .inl eq =>
      let res := zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ (H, R) eq
      PMF.pure (res, (⟨eq, res.1, res.2⟩ :: log, false))
    | .inr dq =>
      if dq ∈ log.map GxmEncEntry.toDec then
        PMF.pure (lookupPlaintext log dq, (log, false))
      else
        let hit := (zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq).isSome
        PMF.pure (none, (log, hit))) q

private theorem gxmAuth_prob_eq_gxmSim {α : Type} (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) (H : BitString 128) (R : BitString v → BitString M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    ((ProbComp.eval ((A.runState (naeadAuthOracle
        (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ)
        (zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ) (H, R))).run ([], false))).map
      (fun x => x.2.2)) true =
      ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A ([], false)).map
        (fun x => x.2.2)) true := by
  let s0 : Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L)) :=
    ⟨[], fun _ h => by simp at h⟩
  have hmap1 :
      (ProbOracleComp.runWith (OracleComp.withBadFlag (gxmAuthStep e hτ H R)) A (s0, false)).map
        (Prod.map id (fun st => (st.1.1.map GxmEncEntry.toDec, st.2))) =
      ProbComp.eval ((A.runState (naeadAuthOracle
        (zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ)
        (zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ) (H, R))).run ([], false)) := by
    rw [ProbOracleComp.eval_runState]
    exact ProbOracleComp.runWith_map_state
      (OracleComp.withBadFlag (gxmAuthStep e hτ H R (v := v) (τ := τ) (L := L))) _
      (fun st => (st.1.1.map GxmEncEntry.toDec, st.2))
      (fun q ⟨s, b⟩ => by
        cases q <;> simp [OracleComp.withBadFlag, gxmAuthStep, gxmPushConsistent,
          naeadAuthOracle_inl, naeadAuthOracle_inr, GxmEncEntry.toDec])
      A (s0, false)
  have hmap2 :
      (ProbOracleComp.runWith (OracleComp.withBadFlag (gxmSimStep e hτ H R)) A (s0, false)).map
        (Prod.map id (fun st => (st.1.1, st.2))) =
      ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A ([], false) :=
    ProbOracleComp.runWith_map_state
      (OracleComp.withBadFlag (gxmSimStep e hτ H R (v := v) (τ := τ) (L := L)))
      (gxmSimUnrestricted e hτ H R) (fun st => (st.1.1, st.2))
      (fun q ⟨s, b⟩ => by
        cases q with
        | inl eq =>
          simp [OracleComp.withBadFlag, gxmSimStep, gxmPushConsistent, gxmSimUnrestricted]
        | inr dq =>
          simp only [OracleComp.withBadFlag, gxmSimStep, gxmSimUnrestricted]
          split_ifs <;> simp)
      A (s0, false)
  have hprob (μ : PMF (α ×
      (Subtype (GxmLogConsistent e hτ H R (v := v) (τ := τ) (L := L)) × Bool))) :
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} = (μ.map (fun x => x.2.2)) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; congr 1
  rw [← hmap1, ← hmap2, PMF.map_comp, PMF.map_comp]
  change ((ProbOracleComp.runWith _ A (s0, false)).map (fun x => x.2.2)) true =
    ((ProbOracleComp.runWith _ A (s0, false)).map (fun x => x.2.2)) true
  rw [← hprob, ← hprob]
  exact (gxmAuth_identicalUntilBad_gxmSim e hτ hM H R).bad_eq A (s0, false)

private def gxmReconstructR (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (H : BitString 128)
    (log : List (GxmEncEntry v τ L)) (R : BitString v → BitString M) :
    BitString v → BitString M :=
  match log with
  | [] => R
  | entry :: rest =>
    Function.update (gxmReconstructR e hτ H rest R) entry.eq.nonce
      (gxmOverwrite' e hτ H entry.eq entry.c entry.t (R entry.eq.nonce))

private theorem gxmReconstructR_apply_of_not_mem (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) {log : List (GxmEncEntry v τ L)} {n : BitString v}
    (hn : n ∉ log.map (fun x => x.eq.nonce)) (R : BitString v → BitString M) :
    gxmReconstructR e hτ H log R n = R n := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [gxmReconstructR, Function.update_of_ne hn.1, ih hn.2]

private theorem gxmReconstructR_congr_of_forall_ne (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) {log : List (GxmEncEntry v τ L)} {n₀ : BitString v}
    (hn₀ : n₀ ∉ log.map (fun x => x.eq.nonce)) {R₁ R₂ : BitString v → BitString M}
    (hR : ∀ n ≠ n₀, R₁ n = R₂ n) :
    ∀ n ≠ n₀, gxmReconstructR e hτ H log R₁ n = gxmReconstructR e hτ H log R₂ n := by
  induction log with
  | nil => exact hR
  | cons entry rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hn₀
    intro n hn
    by_cases he : n = entry.eq.nonce
    · subst he
      simp only [gxmReconstructR, Function.update_self, hR entry.eq.nonce (Ne.symm hn₀.1)]
    · simp only [gxmReconstructR, Function.update_of_ne he]
      exact ih hn₀.2 n hn

private theorem gxmReconstructR_update_overwrite (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) {log : List (GxmEncEntry v τ L)} (entry : GxmEncEntry v τ L)
    (hn : entry.eq.nonce ∉ log.map (fun x => x.eq.nonce))
    (R : BitString v → BitString M) (z : BitString M) :
    gxmReconstructR e hτ H log
      (Function.update R entry.eq.nonce (gxmOverwrite' e hτ H entry.eq entry.c entry.t z)) =
    gxmReconstructR e hτ H (entry :: log) (Function.update R entry.eq.nonce z) := by
  funext n
  by_cases hne : n = entry.eq.nonce
  · subst hne
    rw [gxmReconstructR_apply_of_not_mem e hτ H hn, Function.update_self,
      gxmReconstructR, Function.update_self, Function.update_self]
  · rw [gxmReconstructR, Function.update_of_ne hne]
    exact gxmReconstructR_congr_of_forall_ne e hτ H hn
      (fun m hm => by simp [Function.update_of_ne hm]) n hne

private theorem gxmReconstructR_apply_of_mem (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) {log : List (GxmEncEntry v τ L)}
    (hnodup : (log.map (fun x => x.eq.nonce)).Nodup)
    {entry : GxmEncEntry v τ L} (hmem : entry ∈ log) (R : BitString v → BitString M) :
    gxmReconstructR e hτ H log R entry.eq.nonce =
      gxmOverwrite' e hτ H entry.eq entry.c entry.t (R entry.eq.nonce) := by
  induction log with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [gxmReconstructR]
    · have hne : entry.eq.nonce ≠ hd.eq.nonce := fun heq =>
        hnodup.1 (heq ▸ List.mem_map.mpr ⟨entry, htl, rfl⟩)
      rw [gxmReconstructR, Function.update_of_ne hne]
      exact ih hnodup.2 htl

private theorem uniform_gxmReconstructR_enc_step {β : Type} (e : F ≃+ BitString 128)
    (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M) (H : BitString 128)
    {log : List (GxmEncEntry v τ L)} (eq : EncQuery v L)
    (hfresh : eq.nonce ∉ log.map (fun x => x.eq.nonce))
    (G : BitString eq.pt.length × BitString τ → (BitString v → BitString M) → PMF β) :
    (PMF.uniformOfFintype (BitString v → BitString M)).bind (fun R =>
      let res := zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ
        (H, gxmReconstructR e hτ H log R) eq
      G res (gxmReconstructR e hτ H log R)) =
    (PMF.uniformOfFintype (BitString eq.pt.length × BitString τ)).bind fun res =>
      (PMF.uniformOfFintype (BitString v → BitString M)).bind fun R' =>
        G res (gxmReconstructR e hτ H (⟨eq, res.1, res.2⟩ :: log) R') := by
  rw [bind_uniform_update eq.nonce]
  conv_lhs =>
    enter [2, R]
    rw [show (PMF.uniformOfFintype (BitString M)).bind (fun z =>
        let res := zucGxmEnc (fun (f : BitString v → BitString M) => f) e hτ
          (H, gxmReconstructR e hτ H log (Function.update R eq.nonce z)) eq
        G res (gxmReconstructR e hτ H log (Function.update R eq.nonce z))) =
      (PMF.uniformOfFintype (BitString M)).bind (fun z =>
        let res := zucGxmEncFromStream e hτ H eq (takeBits (eq.pt.length + 128) z)
        G res (gxmReconstructR e hτ H log (Function.update R eq.nonce z))) from
      congrArg ((PMF.uniformOfFintype (BitString M)).bind) (funext fun z => by
        dsimp only [zucGxmEnc]
        rw [gxmReconstructR_apply_of_not_mem e hτ H hfresh, Function.update_self])]
    rw [uniform_gxmEnc_overwrite e hτ hM H eq
      (fun ct z => G ct (gxmReconstructR e hτ H log (Function.update R eq.nonce z)))]
  rw [PMF.bind_comm]
  refine congrArg ((PMF.uniformOfFintype (BitString eq.pt.length × BitString τ)).bind)
    (funext fun res => ?_)
  conv_rhs => rw [bind_uniform_update eq.nonce]
  refine congrArg ((PMF.uniformOfFintype (BitString v → BitString M)).bind) (funext fun R => ?_)
  refine congrArg ((PMF.uniformOfFintype (BitString M)).bind) (funext fun z' => ?_)
  rw [gxmReconstructR_update_overwrite e hτ H ⟨eq, res.1, res.2⟩ hfresh R z']

private theorem prob_msb_takeBits_eq {τ M : ℕ} (hτ : τ ≤ 128) (h128 : 128 ≤ M) (t : BitString τ) :
    (PMF.uniformOfFintype (BitString M)).toOuterMeasure
      {z | msb τ hτ (takeBits 128 z) = t} = (2 ^ τ : ℝ≥0∞)⁻¹ := by
  let split : BitString M ≃ BitString τ × BitString (M - τ) :=
    { toFun := fun z => (msb τ hτ (takeBits 128 z), fun j => z ⟨τ + j.val, by omega⟩)
      invFun := fun p i => if h : i.val < τ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - τ, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h : i.val < τ
        · simp only [h, ↓reduceDIte, msb_apply]
          exact takeBits_apply_of_lt (i := ⟨i.val, by omega⟩) z i.isLt
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · dsimp only
          rw [msb_apply, takeBits_apply_of_lt (l := 128) (i := ⟨i.val, by omega⟩) _
            (show i.val < M by omega)]
          simp only [i.isLt, ↓reduceDIte]
        · have hnot : ¬ (τ + i.val < τ) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega) }
  have hmap : (PMF.uniformOfFintype (BitString M)).map (fun z => msb τ hτ (takeBits 128 z)) =
      PMF.uniformOfFintype (BitString τ) := by
    have hcomp : (fun z => msb τ hτ (takeBits 128 z)) = Prod.fst ∘ split := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv split,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  have hpre : {z : BitString M | msb τ hτ (takeBits 128 z) = t} =
      (fun z => msb τ hτ (takeBits 128 z)) ⁻¹' {t} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat]

private theorem prob_single_dec_forge_le (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) {log : List (GxmEncEntry v τ L)}
    (hnodup : (log.map (fun x => x.eq.nonce)).Nodup)
    {dq : DecQuery v τ L} (hfresh : dq ∉ log.map GxmEncEntry.toDec) :
    ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
      PMF.pure ((zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ
        (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome)) true ≤
      (L : ℝ≥0∞) / 2 ^ τ := by
  have hL1 : 1 ≤ L := by
    have := dq.blocks_le
    rw [length_gcmHashInput] at this
    omega
  have hctM : dq.ct.length + 128 ≤ M := by
    have := dq.ct_length_le; omega
  have hdec_isSome (H : BitString 128) (R : BitString v → BitString M) :
      (zucGxmDec (fun (f : BitString v → BitString M) => f) e hτ (H, R) dq).isSome =
        decide (msb τ hτ (takeBits 128 (R dq.nonce)) + msb τ hτ (zucGhash e H dq.ad dq.ct) =
          dq.tag) := by
    have hz0 : takeBits 128 (takeBits (dq.ct.length + 128) (R dq.nonce)) =
        takeBits 128 (R dq.nonce) :=
      takeBits_takeBits (by omega) _
    dsimp only [zucGxmDec, zucGxmDecFromStream]
    rw [hz0, msb_add]
    split_ifs with h <;> simp [h]
  by_cases hN : dq.nonce ∈ log.map (fun x => x.eq.nonce)
  · obtain ⟨entry, hmem, hnonce⟩ := List.mem_map.mp hN
    have hbind : ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
        fun key => PMF.pure ((zucGxmDec (fun f => f) e hτ
          (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome)) true =
        (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
          {H | msb τ hτ (zucGhash e H dq.ad dq.ct +
              zucGhash e H entry.eq.ad (List.ofFn entry.c)) = dq.tag + entry.t} := by
      rw [uniform_prod_bind]
      have hconst (H : BitString 128) (R : BitString v → BitString M) :
          (zucGxmDec (fun f => f) e hτ (H, gxmReconstructR e hτ H log R) dq).isSome =
            decide (msb τ hτ (zucGhash e H dq.ad dq.ct +
              zucGhash e H entry.eq.ad (List.ofFn entry.c)) = dq.tag + entry.t) := by
        rw [hdec_isSome, ← hnonce, gxmReconstructR_apply_of_mem e hτ H hnodup hmem R]
        have hmsb : msb τ hτ (takeBits 128 (gxmOverwrite' e hτ H entry.eq entry.c entry.t
            (R entry.eq.nonce))) =
            entry.t + msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c)) := by
          funext i
          rw [msb_apply, takeBits_apply_of_lt (l := 128) (i := ⟨i.val, lt_of_lt_of_le i.isLt hτ⟩)
            _ (show i.val < M by omega)]
          simp only [gxmOverwrite', i.isLt, ↓reduceDIte]
          rfl
        rw [hmsb, msb_add]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · calc msb τ hτ (zucGhash e H dq.ad dq.ct) +
                msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c))
              = (entry.t + msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c)) +
                  msb τ hτ (zucGhash e H dq.ad dq.ct)) + entry.t := by
                funext i
                change xor _ _ = xor (xor (xor _ _) _) _
                cases entry.t i <;> cases msb τ hτ (zucGhash e H dq.ad dq.ct) i <;>
                  cases msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c)) i <;> rfl
            _ = dq.tag + entry.t := by rw [h]
        · calc entry.t + msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c)) +
                msb τ hτ (zucGhash e H dq.ad dq.ct)
              = (msb τ hτ (zucGhash e H dq.ad dq.ct) +
                  msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c))) + entry.t := by
                funext i
                change xor (xor _ _) _ = xor (xor _ _) _
                cases entry.t i <;> cases msb τ hτ (zucGhash e H dq.ad dq.ct) i <;>
                  cases msb τ hτ (zucGhash e H entry.eq.ad (List.ofFn entry.c)) i <;> rfl
            _ = (dq.tag + entry.t) + entry.t := by rw [h]
            _ = dq.tag := by
                funext i
                change xor (xor _ _) _ = _
                simp
      simp only [hconst, PMF.bind_const]
      change ((PMF.uniformOfFintype (BitString 128)).map (fun H =>
        decide (msb τ hτ (zucGhash e H dq.ad dq.ct +
          zucGhash e H entry.eq.ad (List.ofFn entry.c)) = dq.tag + entry.t))) true = _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
    rw [hbind]
    by_cases hAC : (dq.ad, dq.ct) = (entry.eq.ad, List.ofFn entry.c)
    · rcases Prod.mk.inj hAC with ⟨hA, hC⟩
      have htag_ne : dq.tag ≠ entry.t := by
        intro htag
        apply hfresh
        refine List.mem_map.mpr ⟨entry, hmem, ?_⟩
        exact DecQuery.ext hnonce hA.symm hC.symm htag.symm
      have hne0 : dq.tag + entry.t ≠ 0 := by
        intro h0
        apply htag_ne
        funext i
        have := congrFun h0 i
        change xor (dq.tag i) (entry.t i) = false at this
        cases h1 : dq.tag i <;> cases h2 : entry.t i <;> simp_all
      have hempty : {H : BitString 128 | msb τ hτ (zucGhash e H dq.ad dq.ct +
          zucGhash e H entry.eq.ad (List.ofFn entry.c)) = dq.tag + entry.t} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hA, hC]
        have hzero : zucGhash e H entry.eq.ad (List.ofFn entry.c) +
            zucGhash e H entry.eq.ad (List.ofFn entry.c) = 0 := by
          funext i; change xor _ _ = false; simp
        rw [hzero, msb_zero]
        exact hne0.symm
      rw [hempty, MeasureTheory.measure_empty]
      exact bot_le
    · have hC_lt : (List.ofFn entry.c).length < 2 ^ 64 := by
        simpa only [List.length_ofFn] using entry.eq.pt_lt
      have hL2 : (gcmHashInput entry.eq.ad (List.ofFn entry.c)).length ≤ L := by
        rw [length_gcmHashInput, List.length_ofFn]
        simpa only [length_gcmHashInput] using entry.eq.blocks_le
      exact prob_msb_zucGhash_xor_le e hτ hAC dq.ad_lt dq.ct_lt entry.eq.ad_lt hC_lt
        dq.blocks_le hL2 (dq.tag + entry.t)
  · rw [uniform_prod_bind]
    have hinner (H : BitString 128) :
        ((PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
          PMF.pure ((zucGxmDec (fun f => f) e hτ
            (H, gxmReconstructR e hτ H log R) dq).isSome)) true = (2 ^ τ : ℝ≥0∞)⁻¹ := by
      have hrew : ∀ R : BitString v → BitString M,
          (zucGxmDec (fun f => f) e hτ (H, gxmReconstructR e hτ H log R) dq).isSome =
            decide (msb τ hτ (takeBits 128 (R dq.nonce)) =
              dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct)) := by
        intro R
        rw [hdec_isSome, gxmReconstructR_apply_of_not_mem e hτ H hN]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · calc msb τ hτ (takeBits 128 (R dq.nonce))
              = (msb τ hτ (takeBits 128 (R dq.nonce)) + msb τ hτ (zucGhash e H dq.ad dq.ct)) +
                  msb τ hτ (zucGhash e H dq.ad dq.ct) := by
                funext i; change _ = xor (xor _ _) _; simp
            _ = dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct) := by rw [h]
        · rw [h]
          funext i; change xor (xor _ _) _ = _; simp
      have hbindeq : ((PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
          PMF.pure ((zucGxmDec (fun f => f) e hτ
            (H, gxmReconstructR e hτ H log R) dq).isSome)) =
          (PMF.uniformOfFintype (BitString v → BitString M)).bind fun R =>
            PMF.pure (decide (msb τ hτ (takeBits 128 (R dq.nonce)) =
              dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct))) :=
        congrArg ((PMF.uniformOfFintype _).bind) (funext fun R => congrArg PMF.pure (hrew R))
      rw [hbindeq, bind_uniform_update dq.nonce]
      simp only [Function.update_self, PMF.bind_const]
      change ((PMF.uniformOfFintype (BitString M)).map (fun z =>
        decide (msb τ hτ (takeBits 128 z) = dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct)))) true = _
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      have hset : (fun z : BitString M => decide (msb τ hτ (takeBits 128 z) =
          dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct))) ⁻¹' {true} =
          {z | msb τ hτ (takeBits 128 z) = dq.tag + msb τ hτ (zucGhash e H dq.ad dq.ct)} := by
        ext z; simp
      rw [hset]
      exact prob_msb_takeBits_eq hτ (by omega) _
    rw [PMF.bind_apply]
    simp only [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.div_eq_inv_mul]
    have h1 : (1 : ℝ≥0∞) ≤ (L : ℝ≥0∞) := by exact_mod_cast hL1
    simpa only [mul_one] using mul_le_mul_right h1 ((2 ^ τ : ℝ≥0∞)⁻¹)

private theorem runWith_gxmSim_true_eq_one {α : Type} (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (H : BitString 128) (R : BitString v → BitString M) (log : List (GxmEncEntry v τ L))
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A (log, true)).map
      (fun x => x.2.2)) true = 1 := by
  have hmono : OracleComp.IsFlagMonotone (gxmSimUnrestricted e hτ H R (v := v) (τ := τ) (L := L)) :=
    OracleComp.isFlagMonotone_withBadFlag _
  have hinv : ∀ x ∈ (ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A (log, true)).support,
      x.2.2 = true := by
    intro ⟨a, st⟩ hx
    exact ProbOracleComp.runWith_invariant (gxmSimUnrestricted e hτ H R) OracleComp.FlagBad
      (fun q s hs a' s' h' => hmono.absorb q s hs (a', s') h') A (log, true) rfl a st hx
  have hfalse : ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A (log, true)).map
      (fun x => x.2.2)) false = 0 := by
    by_contra hne
    have hmem : false ∈ ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A (log, true)).map
        (fun x => x.2.2)).support := (PMF.mem_support_iff _ _).mpr hne
    obtain ⟨x, hx, hxf⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have := hinv x hx
    rw [this] at hxf
    exact Bool.noConfusion hxf
  have hsum := ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R) A (log, true)).map
    (fun x => x.2.2)).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, hfalse, add_zero] at hsum
  exact hsum

private theorem gxmSim_ideal_bound {α : Type} (e : F ≃+ BitString 128) (hτ : τ ≤ 128)
    (hM : 128 * L + 128 ≤ M) {A : ProbOracleComp (AeadCcaSpec v τ L) α} {qD : ℕ}
    (hqD : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qD) :
    ∀ (log : List (GxmEncEntry v τ L)),
      (log.map (fun x => x.eq.nonce)).Nodup →
      CcaNonceRespectingFrom (log.map (fun x => x.eq.nonce)) A →
      ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
        (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
          (gxmReconstructR e hτ key.1 log key.2)) A (log, false)).map (fun x => x.2.2)) true ≤
        (qD : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
  induction hqD with
  | pure a n =>
    intro log _ _
    simp [ProbOracleComp.runWith_pure]
  | liftBind x cont n _ ih =>
    intro log hnodup hNR
    cases x with
    | inl m =>
      have hstep : ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
          fun key =>
            (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
              (gxmReconstructR e hτ key.1 log key.2))
              (OracleComp.query (Sum.inl m) >>= cont) (log, false)).map (fun x => x.2.2)) =
          (ProbComp.unifOracle m).bind fun i =>
            (PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
              (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2)) (cont i) (log, false)).map
                  (fun x => x.2.2) := by
        rw [PMF.bind_comm]
        refine congrArg ((PMF.uniformOfFintype _).bind) (funext fun key => ?_)
        rw [ProbOracleComp.runWith_eq_run_interpret]
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind,
          PMF.monad_pure_eq_pure, PMF.pure_bind, ProbOracleComp.runWith_eq_run_interpret]
      rw [hstep, PMF.bind_apply]
      simp only [Sum.elim_inl, Nat.add_zero]
      calc ∑' i, (ProbComp.unifOracle m) i * _
          ≤ ∑' i, (ProbComp.unifOracle m) i * ((n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ)) :=
            tsum_le_tsum fun i => mul_le_mul_right (ih i log hnodup (hNR i)) _
        _ = (n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr q =>
      cases q with
      | inl eq =>
        obtain ⟨hfresh, hcont⟩ := hNR
        simp only [Sum.elim_inr, Sum.elim_inl, Nat.add_zero]
        have hrew : ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
            fun key =>
              (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (OracleComp.query (Sum.inr (Sum.inl eq)) >>= cont) (log, false)).map
                  (fun x => x.2.2)) =
            (PMF.uniformOfFintype (BitString eq.pt.length × BitString τ)).bind fun res =>
              (PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
                (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                  (gxmReconstructR e hτ key.1 (⟨eq, res.1, res.2⟩ :: log) key.2))
                  (cont res) (⟨eq, res.1, res.2⟩ :: log, false)).map (fun x => x.2.2) := by
          rw [uniform_prod_bind]
          conv_rhs =>
            enter [2, res]
            rw [uniform_prod_bind]
          conv_rhs => rw [PMF.bind_comm]
          refine congrArg ((PMF.uniformOfFintype (BitString 128)).bind) (funext fun H => ?_)
          have hinner := uniform_gxmReconstructR_enc_step e hτ hM H eq hfresh
            (fun res R => (ProbOracleComp.runWith (gxmSimUnrestricted e hτ H R)
              (cont res) (⟨eq, res.1, res.2⟩ :: log, false)).map (fun x => x.2.2))
          rw [← hinner]
          refine congrArg ((PMF.uniformOfFintype (BitString v → BitString M)).bind)
            (funext fun R => ?_)
          simp only [ProbOracleComp.runWith_eq_run_interpret]
          rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
          dsimp only [OracleComp.sumHandler, gxmSimUnrestricted, StateT.run]
          rw [OracleComp.withBadFlag_false, PMF.monad_bind_eq_bind, PMF.pure_bind]
        rw [hrew, PMF.bind_apply]
        calc ∑' res, (PMF.uniformOfFintype _) res * _
            ≤ ∑' res, (PMF.uniformOfFintype _) res * ((n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ)) :=
              tsum_le_tsum fun res => mul_le_mul_right
                (ih res (⟨eq, res.1, res.2⟩ :: log)
                  (by simp [List.nodup_cons, hfresh, hnodup]) (hcont res)) _
          _ = (n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | inr dq =>
        simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        by_cases hmem : dq ∈ log.map GxmEncEntry.toDec
        · have hstep (key : BitString 128 × (BitString v → BitString M)) :
              (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) (log, false)).map
                  (fun x => x.2.2) =
              (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (cont (lookupPlaintext log dq)) (log, false)).map (fun x => x.2.2) := by
            simp only [ProbOracleComp.runWith_eq_run_interpret]
            rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
            dsimp only [OracleComp.sumHandler, gxmSimUnrestricted, StateT.run]
            rw [OracleComp.withBadFlag_false]
            simp only [hmem, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
          simp only [hstep]
          exact (ih (lookupPlaintext log dq) log hnodup (hNR _)).trans le_self_add
        · have hpt (key : BitString 128 × (BitString v → BitString M)) :
              ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) (log, false)).map
                  (fun x => x.2.2)) true ≤
              (PMF.pure ((zucGxmDec (fun f => f) e hτ
                (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome)) true +
              ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (cont none) (log, false)).map (fun x => x.2.2)) true := by
            have heval : (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) (log, false)).map
                  (fun x => x.2.2) =
                (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                  (gxmReconstructR e hτ key.1 log key.2))
                  (cont none) (log, (zucGxmDec (fun f => f) e hτ
                    (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome)).map
                      (fun x => x.2.2) := by
              simp only [ProbOracleComp.runWith_eq_run_interpret]
              rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
              dsimp only [OracleComp.sumHandler, gxmSimUnrestricted, StateT.run]
              rw [OracleComp.withBadFlag_false]
              simp only [hmem, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.pure_bind]
            rw [heval]
            cases hhit : (zucGxmDec (fun f => f) e hτ
                (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome
            · simp
            · rw [runWith_gxmSim_true_eq_one, PMF.pure_apply_self]
              exact le_self_add
          have havg : ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
              fun key => (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                (gxmReconstructR e hτ key.1 log key.2))
                (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) (log, false)).map
                  (fun x => x.2.2)) true ≤
              ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
                fun key => PMF.pure ((zucGxmDec (fun f => f) e hτ
                  (key.1, gxmReconstructR e hτ key.1 log key.2) dq).isSome)) true +
              ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind
                fun key => (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
                  (gxmReconstructR e hτ key.1 log key.2))
                  (cont none) (log, false)).map (fun x => x.2.2)) true := by
            simp only [PMF.bind_apply]
            rw [← tsum_add]
            refine tsum_le_tsum fun key => ?_
            rw [← mul_add]
            exact mul_le_mul_right (hpt key) _
          calc _ ≤ _ := havg
            _ ≤ (L : ℝ≥0∞) / 2 ^ τ + (n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) :=
                add_le_add (prob_single_dec_forge_le e hτ hM hnodup hmem)
                  (ih none log hnodup (hNR none))
            _ = (n : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) + (L : ℝ≥0∞) / 2 ^ τ := add_comm _ _

end IdealAuth

/-- Ideal authenticity of `$-GXM[τ]` (`main.tex:359`): for every adaptive CCA adversary `A` that
is nonce-respecting on encryption queries and makes at most `q_v` decryption queries,
`Adv^{auth}_{$-GXM[τ]}(A) ≤ q_v * (L / 2^τ)`. -/
theorem zucGxm_ideal_auth_le {F : Type*} [Field F] {v τ L M : ℕ} {α : Type}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) (hNR : IsCcaNonceRespecting A)
    {qV : ℕ}
    (hqV : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qV) :
    (naeadAuthAdvantage
      (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
      (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) A : ℝ≥0∞) ≤
      (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
  have heq : (naeadAuthAdvantage
      (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
      (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) A : ℝ≥0∞) =
      ((PMF.uniformOfFintype (BitString 128 × (BitString v → BitString M))).bind fun key =>
        (ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
          (gxmReconstructR e hτ key.1 ([] : List (GxmEncEntry v τ L)) key.2)) A ([], false)).map
            (fun x => x.2.2)) true := by
    rw [naeadAuthAdvantage_eq_succProbability, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), naeadAuthGame_eq_bind]
    have hmap (key : BitString 128 × (BitString v → BitString M)) :
        ((ProbComp.eval ((A.runState (naeadAuthOracle
            (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
            (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) key)).run ([], false))).bind
          (fun x => PMF.pure x.2.2)) true =
        ((ProbOracleComp.runWith (gxmSimUnrestricted e hτ key.1
          (gxmReconstructR e hτ key.1 ([] : List (GxmEncEntry v τ L)) key.2)) A ([], false)).map
            (fun x => x.2.2)) true := by
      exact gxmAuth_prob_eq_gxmSim e hτ hM key.1 key.2 A
    simp only [PMF.bind_apply, hmap]
  rw [heq]
  exact gxmSim_ideal_bound e hτ hM hqV [] List.nodup_nil hNR

/-- Stateful stream-PRF handler simulating the ZUC-GXM authenticity challenger (`main.tex:366`). -/
private noncomputable def gxmAuthSimHandler {F : Type*} [Field F] {v τ L M : ℕ}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M) (H : BitString 128)
    (q : EncQuery v L ⊕ DecQuery v τ L) :
    StateT (List (DecQuery v τ L) × Bool) (ProbOracleComp (StreamQuerySpec v M))
      (AeadCcaSpec v τ L q) :=
  match q with
  | .inl eq => fun st => do
    let l : Fin (M + 1) := ⟨eq.pt.length + 128, by have := eq.pt_length_le; omega⟩
    let z ← ProbOracleComp.query (spec := StreamQuerySpec v M) (eq.nonce, l)
    let res := zucGxmEncFromStream e hτ H eq z
    return (res, (mkDecQuery eq res.1 res.2 :: st.1, st.2))
  | .inr dq => fun st => do
    let l : Fin (M + 1) := ⟨dq.ct.length + 128, by have := dq.ct_length_le; omega⟩
    let z ← ProbOracleComp.query (spec := StreamQuerySpec v M) (dq.nonce, l)
    let res := zucGxmDecFromStream e hτ H dq z
    let hit := res.isSome && decide (dq ∉ st.1)
    return (res, (st.1, st.2 || hit))

/-- Explicit stream-PRF reduction `A_2` for ZUC-GXM authenticity (`main.tex:366-368`): samples
uniform `H ←$ {0,1}^{128}`, runs `A` against the ZUC-GXM authenticity challenger using the
stream-PRF oracle, and outputs `true` iff `A` forges. -/
noncomputable def gxmAuthReduction {F : Type*} [Field F] {v τ L M : ℕ} {α : Type}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) : StreamPRFAdversary v M := do
  let H ← ProbOracleComp.sample (ProbComp.uniform (BitString 128))
  let (_, st) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (gxmAuthSimHandler e hτ hM H)) A).run ([], false)
  return st.2

/-- Resource budget of `gxmAuthReduction` (`main.tex:299`): if `A` satisfies
`IsCcaBounded A q q_v σ_1 σ_2`, then `gxmAuthReduction` makes at most `q + q_v` stream-PRF
queries requesting at most `σ_1 + σ_2 + 128 * (q + q_v)` total keystream bits. -/
theorem isBounded_gxmAuthReduction {F : Type*} [Field F] {v τ L M : ℕ} {α : Type}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    {A : ProbOracleComp (AeadCcaSpec v τ L) α} {q qV σ₁ σ₂ : ℕ}
    (hA : IsCcaBounded A q qV σ₁ σ₂) :
    (gxmAuthReduction e hτ hM A).IsBounded (q + qV) (σ₁ + σ₂ + 128 * (q + qV)) := by
  have hQtotal : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0) (fun _ : EncQuery v L ⊕ DecQuery v τ L => 1)) A (q + qV) :=
    (hA.1.add hA.2.1).of_le fun x => by cases x with | inl _ => simp | inr y => cases y <;> simp
  have hBtotal : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0)
        (Sum.elim (fun eq : EncQuery v L => eq.pt.length)
          (fun dq : DecQuery v τ L => dq.ct.length)))
      A (σ₁ + σ₂) :=
    (hA.2.2.1.add hA.2.2.2).of_le fun x => by
      cases x with | inl _ => simp | inr y => cases y <;> simp
  have h128 : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0) (fun _ : EncQuery v L ⊕ DecQuery v τ L => 128)) A
      (128 * (q + qV)) :=
    (isCostBounded_mul_left 128 hQtotal).of_le fun x => by cases x <;> simp
  have hBfull : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0)
        (Sum.elim (fun eq : EncQuery v L => eq.pt.length + 128)
          (fun dq : DecQuery v τ L => dq.ct.length + 128)))
      A (σ₁ + σ₂ + 128 * (q + qV)) :=
    (hBtotal.add h128).of_le fun x => by
      cases x with | inl _ => simp | inr y => cases y <;> simp
  refine ⟨?_, ?_⟩
  · rw [gxmAuthReduction]
    have h0 : (ProbOracleComp.sample (spec := StreamQuerySpec v M)
        (ProbComp.uniform (BitString 128))).IsQueryBounded 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) _
    simpa only [Nat.zero_add] using h0.bind fun H => by
      have hrun := OracleComp.IsCostBounded.run_interpret
        (cost' := Sum.elim (fun _ => 0) (fun _ : BitString v × Fin (M + 1) => 1))
        (handler := OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (gxmAuthSimHandler e hτ hM H))
        (fun x st => by
          cases x with
          | inl m =>
            simpa only [OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, Nat.add_zero] using
              (ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin m)).bind
                fun _ => .pure _ 0
          | inr y =>
            cases y with
            | inl eq =>
              let l : Fin (M + 1) := ⟨eq.pt.length + 128, by have := eq.pt_length_le; omega⟩
              dsimp only [OracleComp.sumHandler, Sum.elim_inr, gxmAuthSimHandler, StateT.run]
              exact ((ProbOracleComp.IsQueryBounded.query (spec := StreamQuerySpec v M)
                (eq.nonce, l)).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            | inr dq =>
              let l : Fin (M + 1) := ⟨dq.ct.length + 128, by have := dq.ct_length_le; omega⟩
              dsimp only [OracleComp.sumHandler, Sum.elim_inr, gxmAuthSimHandler, StateT.run]
              exact ((ProbOracleComp.IsQueryBounded.query (spec := StreamQuerySpec v M)
                (dq.nonce, l)).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega))
        hQtotal ([], false)
      simpa only [Nat.add_zero] using hrun.bind fun _ => .pure _ 0
  · rw [gxmAuthReduction]
    have h0 : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (fun r : BitString v × Fin (M + 1) => r.2.val))
        (ProbOracleComp.sample (spec := StreamQuerySpec v M)
          (ProbComp.uniform (BitString 128))) 0 :=
      ProbOracleComp.isCostBounded_sample (fun r : BitString v × Fin (M + 1) => r.2.val) _
    simpa only [Nat.zero_add] using h0.bind fun H => by
      have hrun := OracleComp.IsCostBounded.run_interpret
        (cost' := Sum.elim (fun _ => 0) (fun r : BitString v × Fin (M + 1) => r.2.val))
        (handler := OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (gxmAuthSimHandler e hτ hM H))
        (fun x st => by
          cases x with
          | inl m =>
            simpa only [OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, Nat.add_zero] using
              (ProbOracleComp.isCostBounded_sample
                (fun r : BitString v × Fin (M + 1) => r.2.val) (ProbComp.unifFin m)).bind
                fun _ => .pure _ 0
          | inr y =>
            cases y with
            | inl eq =>
              let l : Fin (M + 1) := ⟨eq.pt.length + 128, by have := eq.pt_length_le; omega⟩
              dsimp only [OracleComp.sumHandler, Sum.elim_inr, gxmAuthSimHandler, StateT.run]
              have hq1 := ProbOracleComp.isCostBounded_query (spec := StreamQuerySpec v M)
                (fun r : BitString v × Fin (M + 1) => r.2.val) (eq.nonce, l)
              exact (hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [l])
            | inr dq =>
              let l : Fin (M + 1) := ⟨dq.ct.length + 128, by have := dq.ct_length_le; omega⟩
              dsimp only [OracleComp.sumHandler, Sum.elim_inr, gxmAuthSimHandler, StateT.run]
              have hq1 := ProbOracleComp.isCostBounded_query (spec := StreamQuerySpec v M)
                (fun r : BitString v × Fin (M + 1) => r.2.val) (dq.nonce, l)
              exact (hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [l]))
        hBfull ([], false)
      simpa only [Nat.add_zero] using hrun.bind fun _ => .pure _ 0

private theorem streamPrfRealGame_gxmAuthReduction {Key : Type} {F : Type*} [Fintype Key]
    [Nonempty Key] [Field F] {v τ L M : ℕ} {α : Type} (ZUC : StreamKeyGen Key v M)
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    streamPrfRealGame ZUC (gxmAuthReduction e hτ hM A) =
      naeadAuthGame (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A := by
  rw [streamPrfRealGame_eq_bind, naeadAuthGame_eq_bind]
  dsimp only [gxmAuthReduction]
  rw [uniform_prod_bind, PMF.bind_comm]
  refine congrArg ((PMF.uniformOfFintype Key).bind) (funext fun K => ?_)
  rw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    ← OracleComp.evalWith_eq_interpret]
  change (ProbComp.eval (ProbComp.uniform (BitString 128))).bind _ = _
  rw [ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype (BitString 128)).bind) (funext fun H => ?_)
  rw [OracleComp.interpret_bind]
  have hinner : ∀ (st : List (DecQuery v τ L) × Bool),
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun req : BitString v × Fin (M + 1) => PMF.pure (takeBits req.2.val (ZUC K req.1))))
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (gxmAuthSimHandler e hτ hM H)) A).run st) =
      ProbComp.eval ((A.runState (naeadAuthOracle
        (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) (H, K))).run st) := by
    induction A with
    | pure a =>
      intro st
      simp [ProbOracleComp.runState]
    | liftBind x cont ih =>
      intro st
      have hlb : PFunctor.FreeM.liftBind x cont =
          OracleComp.query (spec := probOracleSpec (AeadCcaSpec v τ L)) x >>= cont := rfl
      rw [hlb, ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret]
      cases x with
      | inl m =>
        rw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind, StateT.run_bind]
        dsimp only [OracleComp.sumHandler]
        rw [StateT.run_lift, StateT.run_lift, OracleComp.interpret_bind, OracleComp.interpret_bind,
          ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
        simp only [OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind]
        change (ProbComp.eval (ProbComp.unifFin m)).bind _ = _
        rw [ProbComp.eval_unifFin]
        refine congrArg ((ProbComp.unifOracle m).bind) (funext fun i => ?_)
        simpa only [ProbOracleComp.eval_runState,
          ProbOracleComp.runWith_eq_run_interpret] using ih i st
      | inr q =>
        rw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind, StateT.run_bind]
        dsimp only [OracleComp.sumHandler]
        cases q with
        | inl eq =>
          dsimp only [gxmAuthSimHandler, StateT.run]
          rw [OracleComp.interpret_bind, OracleComp.interpret_bind, ProbOracleComp.interpret_query,
            naeadAuthOracle_inl, ProbComp.eval_pure]
          simp only [OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.pure_bind]
          have h := ih (zucGxmEnc ZUC e hτ (H, K) eq) (mkDecQuery eq
            (zucGxmEnc ZUC e hτ (H, K) eq).1 (zucGxmEnc ZUC e hτ (H, K) eq).2 :: st.1, st.2)
          rwa [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at h
        | inr dq =>
          dsimp only [gxmAuthSimHandler, StateT.run]
          rw [OracleComp.interpret_bind, OracleComp.interpret_bind, ProbOracleComp.interpret_query,
            naeadAuthOracle_inr, ProbComp.eval_pure]
          simp only [OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.pure_bind]
          have h := ih (zucGxmDec ZUC e hτ (H, K) dq)
            (st.1, st.2 || (zucGxmDec ZUC e hτ (H, K) dq).isSome && decide (dq ∉ st.1))
          rwa [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret] at h
  rw [hinner ([], false)]
  simp only [OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

private theorem streamPrfIdealGame_gxmAuthReduction {F : Type*} [Field F] {v τ L M : ℕ} {α : Type}
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) :
    streamPrfIdealGame (gxmAuthReduction e hτ hM A) =
      naeadAuthGame
        (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
        (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) A :=
  streamPrfRealGame_gxmAuthReduction (fun (R : BitString v → BitString M) => R) e hτ hM A

/-- **Theorem 1 (Authenticity)** (`main.tex:295-303`), explicit-reduction form: for every adaptive
encryption-nonce-respecting CCA adversary `A` making at most `q_v` decryption queries,
`Adv^{auth}_{ZUC-GXM[τ]}(A) ≤ Adv^{prf}_{ZUC}(gxmAuthReduction A) + q_v * (L / 2^τ)`. -/
theorem theorem1_zucGxm_authenticity_reduction {Key : Type} {F : Type*} [Fintype Key]
    [Nonempty Key] [Field F] {v τ L M : ℕ} {α : Type} (ZUC : StreamKeyGen Key v M)
    (e : F ≃+ BitString 128) (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) (hNR : IsCcaNonceRespecting A)
    {qV : ℕ}
    (hqV : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A qV) :
    (naeadAuthAdvantage (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A : ℝ≥0∞) ≤
      (streamPrfAdvantage ZUC (gxmAuthReduction e hτ hM A) : ℝ≥0∞) +
        (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
  have htri : naeadAuthAdvantage (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A ≤
      streamPrfAdvantage ZUC (gxmAuthReduction e hτ hM A) +
        naeadAuthAdvantage
          (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
          (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) A := by
    rw [naeadAuthAdvantage_eq_succProbability, naeadAuthAdvantage_eq_succProbability,
      streamPrfAdvantage_eq_gameAdvantage,
      ← streamPrfRealGame_gxmAuthReduction ZUC e hτ hM A,
      ← streamPrfIdealGame_gxmAuthReduction e hτ hM A]
    have hsub := le_abs_self
      (((streamPrfRealGame ZUC (gxmAuthReduction e hτ hM A)).succProbability : ℝ) -
        ((streamPrfIdealGame (gxmAuthReduction e hτ hM A)).succProbability : ℝ))
    rw [← Game.coe_advantage] at hsub
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    linarith
  calc (naeadAuthAdvantage (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A : ℝ≥0∞)
      ≤ (streamPrfAdvantage ZUC (gxmAuthReduction e hτ hM A) : ℝ≥0∞) +
          (naeadAuthAdvantage
            (zucGxmEnc (fun (R : BitString v → BitString M) => R) e hτ)
            (zucGxmDec (fun (R : BitString v → BitString M) => R) e hτ) A : ℝ≥0∞) := by
        exact_mod_cast htri
    _ ≤ (streamPrfAdvantage ZUC (gxmAuthReduction e hτ hM A) : ℝ≥0∞) +
          (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) :=
        add_le_add le_rfl (zucGxm_ideal_auth_le e hτ hM A hNR hqV)

/-- **Theorem 1 (Authenticity)** (`main.tex:295-303`): for every adaptive encryption-nonce-
respecting CCA adversary `A` with budget `(q, q_v, σ_1, σ_2)`,
`Adv^{auth}_{ZUC-GXM[τ]}(A) ≤ Adv^{prf}_{ZUC}(q + q_v, σ_1 + σ_2 + 128 * (q + q_v)) +
q_v * (L / 2^τ)`. -/
theorem theorem1_zucGxm_authenticity {Key : Type} {F : Type*} [Fintype Key] [Nonempty Key]
    [Field F] {v τ L M : ℕ} {α : Type} (ZUC : StreamKeyGen Key v M) (e : F ≃+ BitString 128)
    (hτ : τ ≤ 128) (hM : 128 * L + 128 ≤ M)
    (A : ProbOracleComp (AeadCcaSpec v τ L) α) (hNR : IsCcaNonceRespecting A)
    {q qV σ₁ σ₂ : ℕ} (hA : IsCcaBounded A q qV σ₁ σ₂) :
    (naeadAuthAdvantage (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A : ℝ≥0∞) ≤
      (streamPrfMaxAdvantage ZUC (q + qV) (σ₁ + σ₂ + 128 * (q + qV)) : ℝ≥0∞) +
        (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) := by
  calc (naeadAuthAdvantage (zucGxmEnc ZUC e hτ) (zucGxmDec ZUC e hτ) A : ℝ≥0∞)
      ≤ (streamPrfAdvantage ZUC (gxmAuthReduction e hτ hM A) : ℝ≥0∞) +
          (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) :=
        theorem1_zucGxm_authenticity_reduction ZUC e hτ hM A hNR hA.2.1
    _ ≤ (streamPrfMaxAdvantage ZUC (q + qV) (σ₁ + σ₂ + 128 * (q + qV)) : ℝ≥0∞) +
          (qV : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ τ) :=
        add_le_add (streamPrfAdvantage_le_max ZUC (isBounded_gxmAuthReduction e hτ hM hA)) le_rfl

end Papers.arxiv_2111_05117
