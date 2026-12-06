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

public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Efficient

/-!
# Computational Strict-PPT Security of `\mathcal{P}_{asset}` and `\mathcal{P}_{address}`

Instantiation of Lemma 1 (`thm:tax-auth-proto`, `main.tex:410-415`) and Lemma 2
(`thm:user-proto`, `main.tex:455-460`) of Dimitris Karakostas and Aggelos Kiayias,
*Filling the Tax Gap via Programmable Money* (`arXiv:2107.12069`) over an arbitrary
`Cslib.Crypto.PrimeOrderGroupFamily` `F`.

Following `CslibFrontier.Crypto.Computational.SchnorrProtocol`, the group `F.Carrier d` of prime
order `q = F.order d` is written additively, with `F.generator d` serving as the commitment
blinding generator `h` and `baseG : F.Carrier d` as the public value generator `g`. Both
`\mathcal{P}_{asset}` and `\mathcal{P}_{address}` inherit deterministic polynomial-time
verification (`EfficientVerifier`), polynomial-time special-soundness extraction
(`EfficientSpecialSoundness`), uniform strict-PPT rewinding proof-of-knowledge extraction
(`ProofOfKnowledge`), and uniform strict-PPT computational special HVZK
(`EfficientSpecialHVZK`, `ComputationalSpecialHVZK`) via `SigmaProtocol.andProof` and
`SigmaProtocol.comap`.

## Main definitions

* `Papers.arxiv_2107_12069.AssetFamilyStatement`, `assetFamily`, `assetFamilyEncoding`:
  indexed family version of `\mathcal{P}_{asset}` over `PrimeOrderGroupFamily`.
* `Papers.arxiv_2107_12069.AddressFamilyStatement`, `addressFamily`, `addressFamilyEncoding`:
  indexed family version of `\mathcal{P}_{address}` over `PrimeOrderGroupFamily`.

## Main results

* `Papers.arxiv_2107_12069.assetFamily_complete`, `assetFamily_efficientVerifier`,
  `assetFamily_efficientSpecialSoundness`, `assetFamily_efficientSpecialHVZK`,
  `assetFamily_computationalSpecialHVZK`, `assetFamily_knowledgeExtractor_isPPT`,
  `assetFamily_knowledgeExtractor_bound`: strict-PPT computational security of Lemma 1.
* `Papers.arxiv_2107_12069.addressFamily_complete`, `addressFamily_efficientVerifier`,
  `addressFamily_efficientSpecialSoundness`, `addressFamily_efficientSpecialHVZK`,
  `addressFamily_computationalSpecialHVZK`, `addressFamily_knowledgeExtractor_isPPT`,
  `addressFamily_knowledgeExtractor_bound`: strict-PPT computational security of Lemma 2.
-/

public section

namespace Papers.arxiv_2107_12069

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Helpers

/-- Subtracting `a • x` in `F.Carrier d` equals adding `(q - a.val % q) • x`. -/
private theorem sub_smul_eq_add_sub_mod_smul (F : PrimeOrderGroupFamily) (d : F.Desc)
    (z x : F.Carrier d) (a : ZMod (F.order d)) :
    z + ((F.order d - a.val % F.order d : ℕ) : ZMod (F.order d)) • x = z - a • x := by
  have hlt : a.val < F.order d := ZMod.val_lt a
  rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, ZMod.natCast_zmod_val,
    zero_sub, neg_smul, sub_eq_add_neg]

/-- Subtracting `x` in `F.Carrier d` equals adding `(q - 1) • x`. -/
private theorem sub_eq_add_pred_smul (F : PrimeOrderGroupFamily) (d : F.Desc)
    (l y : F.Carrier d) :
    l + ((F.order d - 1 : ℕ) : ZMod (F.order d)) • y = l - y := by
  have hpos : 1 ≤ F.order d := (F.prime_order d).one_lt.le
  rw [Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub, neg_smul, one_smul,
    sub_eq_add_neg]

/-- `EfficientVerifier` transfers through `andProof` when the two families share index and
challenge encodings. -/
private theorem efficientVerifier_andProof {I : Type}
    {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : I → Type}
    {P₀ : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    {enc₀ : Encoding I Y₀ T₀ C Z₀} {enc₁ : Encoding I Y₁ T₁ C Z₁}
    (hI : enc₀.index = enc₁.index) (hC : ∀ i, enc₀.challenge i = enc₁.challenge i)
    (h₀ : EfficientVerifier P₀ enc₀) (h₁ : EfficientVerifier P₁ enc₁) :
    EfficientVerifier (fun i ↦ (P₀ i).andProof (P₁ i)) (enc₀.andProof enc₁) := by
  obtain ⟨v₀, hv₀, hreal₀⟩ := h₀
  obtain ⟨v₁, hv₁, hreal₁⟩ := h₁
  rw [← hI] at hv₁
  refine ⟨fun p ↦
      v₀ (p.1, unframe p.2.1, unframe p.2.2.1, p.2.2.2.1, unframe p.2.2.2.2) &&
      v₁ (p.1, dropFrame p.2.1, dropFrame p.2.2.1, p.2.2.2.1, dropFrame p.2.2.2.2),
    by fun_prop, ?_⟩
  intro i ⟨y₀, y₁⟩ ⟨t₀, t₁⟩ c ⟨z₀, z₁⟩
  simp only [Encoding.andProof, SigmaProtocol.andProof, unframe_encPair, dropFrame_encPair]
  rw [hreal₀ i y₀ t₀ c z₀, hC i, hreal₁ i y₁ t₁ c z₁]

end Helpers

/-! ### Asset Declaration Family (`\mathcal{P}_{asset}`, Lemma 1) -/

section AssetFamily

variable (F : PrimeOrderGroupFamily)

/-- Public statement `(g, Z_\Theta, \Theta)` for `\mathcal{P}_{asset}` over group `F.Carrier d`
(`main.tex:395-397, 411`). -/
@[ext]
structure AssetFamilyStatement (d : F.Desc) where
  /-- Public value generator `g`. -/
  baseG : F.Carrier d
  /-- Public aggregate commitment `Z_\Theta`. -/
  aggregateCommit : F.Carrier d
  /-- Declared total assets `\Theta`. -/
  declaredAssets : ZMod (F.order d)

/-- Additive-notation witness relation for Lemma 1 over `F.Carrier d`:
`Z_\Theta = \Theta • g + v • h` where `h = F.generator d`. -/
def AssetFamilyRelation (i : ℕ × F.Desc) (v : ZMod (F.order i.2))
    (stmt : AssetFamilyStatement F i.2) : Prop :=
  stmt.aggregateCommit = stmt.declaredAssets • stmt.baseG + v • F.generator i.2

/-- Statement reduction `stmt ↦ Z_\Theta - \Theta • g`. -/
def assetFamilyTarget (i : ℕ × F.Desc) (stmt : AssetFamilyStatement F i.2) : F.Carrier i.2 :=
  stmt.aggregateCommit - stmt.declaredAssets • stmt.baseG

/-- Equivalence between `AssetFamilyRelation` and Schnorr's relation on `assetFamilyTarget`. -/
theorem assetFamilyRelation_iff (i : ℕ × F.Desc) (v : ZMod (F.order i.2))
    (stmt : AssetFamilyStatement F i.2) :
    AssetFamilyRelation F i v stmt ↔ v • F.generator i.2 = assetFamilyTarget F i stmt := by
  unfold AssetFamilyRelation assetFamilyTarget
  constructor
  · intro hv
    rw [hv, add_sub_cancel_left]
  · intro hv
    rw [hv, add_sub_cancel]

/-- Bit-string encoding of `AssetFamilyStatement F d` as nested framed pairs. -/
def encAssetFamilyStatement (d : F.Desc) : AssetFamilyStatement F d ↪ List Bool where
  toFun s := encPair (F.encodeEmbedding d)
    (encPair (F.encodeEmbedding d) (F.encScalar d))
    (s.baseG, (s.aggregateCommit, s.declaredAssets))
  inj' s₁ s₂ h := by
    have h' := (encPair (F.encodeEmbedding d)
      (encPair (F.encodeEmbedding d) (F.encScalar d))).injective h
    obtain ⟨hg, hrest⟩ := Prod.mk.inj h'
    obtain ⟨hz, hθ⟩ := Prod.mk.inj hrest
    exact AssetFamilyStatement.ext hg hz hθ

/-- Word-level statement reduction computing `encode(Z_\Theta - \Theta • g)` in polynomial time. -/
def assetFamilyTargetWord (p : (ℕ × F.Desc) × List Bool) : List Bool :=
  F.add (p.1.2, unframe (dropFrame p.2),
    F.smul (p.1.2, F.order p.1.2 - ofBits (dropFrame (dropFrame p.2)) % F.order p.1.2,
      unframe p.2))

/-- `assetFamilyTargetWord` is deterministic polynomial time. -/
theorem computableInPolyTime_assetFamilyTargetWord :
    ComputableInPolyTime (assetFamilyTargetWord F)
      (encPair (encPair encUnary F.encDesc) encBits) encBits := by
  let encIn := encPair (encPair encUnary F.encDesc) encBits
  have hd : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ p.1.2) encIn F.encDesc := by
    fun_prop
  have hg : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ unframe p.2)
      encIn encBits := by fun_prop
  have hz : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ unframe (dropFrame p.2))
      encIn encBits := by fun_prop
  have hθ : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦
      ofBits (dropFrame (dropFrame p.2))) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hord : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ F.order p.1.2)
      encIn encNat := F.computableInPolyTime_order_comp hd
  have hexp : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦
      F.order p.1.2 - ofBits (dropFrame (dropFrame p.2)) % F.order p.1.2) encIn encNat :=
    ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.binary_mod' hθ hord)
  exact F.computableInPolyTime_add_comp hd hz (F.computableInPolyTime_smul_comp hd hexp hg)

/-- `assetFamilyTargetWord` computes `assetFamilyTarget` on encodings. -/
theorem assetFamilyTargetWord_encode (i : ℕ × F.Desc) (stmt : AssetFamilyStatement F i.2) :
    assetFamilyTargetWord F (i, encAssetFamilyStatement F i.2 stmt) =
      F.schnorrEncoding.statement i (assetFamilyTarget F i stmt) := by
  obtain ⟨n, d⟩ := i
  simp only [assetFamilyTargetWord, encAssetFamilyStatement, Function.Embedding.coeFn_mk,
    unframe_encPair, dropFrame_encPair, encodeEmbedding, encScalar, encNat_apply, ofBits_bits,
    F.smul_encode, F.add_encode, schnorrEncoding, assetFamilyTarget]
  exact congrArg (F.encode d) (sub_smul_eq_add_sub_mod_smul F d _ _ _)

/-- The indexed Asset Declaration Sigma protocol family `\mathcal{P}_{asset}` over `F`. -/
noncomputable def assetFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2)) (AssetFamilyStatement F i.2) (F.Carrier i.2)
      (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.schnorrFamily i).comap (fun v _ ↦ v) (assetFamilyTarget F i)

/-- Word encodings for `assetFamily F`. -/
def assetFamilyEncoding :
    Encoding (ℕ × F.Desc) (fun i ↦ AssetFamilyStatement F i.2) (fun i ↦ F.Carrier i.2)
      (fun i ↦ ZMod (F.order i.2)) (fun i ↦ ZMod (F.order i.2)) :=
  F.schnorrEncoding.withStatement (fun i ↦ encAssetFamilyStatement F i.2)

/-- Completeness of `assetFamily F` (Lemma 1 over `PrimeOrderGroupFamily`). -/
theorem assetFamily_complete (i : ℕ × F.Desc) :
    (assetFamily F i).Complete (AssetFamilyRelation F i) :=
  (schnorr_complete (ι := Function.Embedding.refl _) (g := F.generator i.2)).comap
    fun v stmt hv ↦ (assetFamilyRelation_iff F i v stmt).mp hv

/-- Deterministic polynomial-time verification of `assetFamily F`. -/
theorem assetFamily_efficientVerifier :
    EfficientVerifier (assetFamily F) (assetFamilyEncoding F) :=
  F.efficientVerifier_schnorr.comap (fun _ v _ ↦ v)
    (computableInPolyTime_assetFamilyTargetWord F) (assetFamilyTargetWord_encode F)

/-- Deterministic polynomial-time 2-special soundness of `assetFamily F` (Lemma 1). -/
theorem assetFamily_efficientSpecialSoundness :
    EfficientSpecialSoundness (assetFamily F) (AssetFamilyRelation F)
      (assetFamilyEncoding F) (fun i ↦ F.encScalar i.2)
      (fun i stmt ↦ F.schnorrExtract i (assetFamilyTarget F i stmt)) := by
  have h := F.efficientSpecialSoundness_schnorr.comap (fun _ v _ ↦ v)
    (computableInPolyTime_assetFamilyTargetWord F) (assetFamilyTargetWord_encode F)
  exact ⟨fun i ↦ (h.specialSoundness i).mono fun v stmt hv ↦
      (assetFamilyRelation_iff F i v stmt).mpr hv,
    h.polyTime⟩

/-- Strict-PPT special HVZK of `assetFamily F` with error `1 / 2^n` (Lemma 1). -/
theorem assetFamily_efficientSpecialHVZK :
    EfficientSpecialHVZK (assetFamily F) (AssetFamilyRelation F)
      (assetFamilyEncoding F)
      (fun i stmt c ↦ linearSimulate
        (fun _ ↦ LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2))
        id (Function.Embedding.refl _) (assetFamilyTarget F i stmt) c)
      (fun i ↦ 1 / 2 ^ i.1) :=
  F.efficientSpecialHVZK_schnorr_ideal.comap
    (fun i v stmt hv ↦ (assetFamilyRelation_iff F i v stmt).mp hv)
    (computableInPolyTime_assetFamilyTargetWord F) (assetFamilyTargetWord_encode F)

/-- Computational special HVZK (Definition 20.6) of `assetFamily F` over any group setup
`setup : ℕ → PMF F.Desc` (Lemma 1). -/
theorem assetFamily_computationalSpecialHVZK (setup : ℕ → PMF F.Desc) :
    ∃ sim, ComputationalSpecialHVZK (assetFamily F) (AssetFamilyRelation F)
      (assetFamilyEncoding F) (fun i ↦ F.encScalar i.2) (fun n ↦ (setup n).map (n, ·))
      sim (fun i ↦ 1 / 2 ^ i.1) :=
  (assetFamily_efficientSpecialHVZK F).exists_computationalSpecialHVZK
    (fun i ↦ F.encScalar i.2) (fun n ↦ (setup n).map (n, ·))
    (exists_negligible_inv_two_pow_map setup)

/-- Strict-PPT rewinding knowledge extractor for `assetFamily F` (Lemma 1): for any strict-PPT
malicious prover `A`, there is a uniform strict-PPT knowledge extractor achieving extraction
probability `ε'` with `ε ≤ 1 / q + 2 / 2^n + √ε'`. -/
theorem assetFamily_proofOfKnowledge :
    ∃ extractWord,
      (∀ (A : MaliciousProver (ℕ × F.Desc)), A.IsPPT (assetFamilyEncoding F).index →
        IsPPTOn (encPair (assetFamilyEncoding F).index encBits) encBits
          (knowledgeExtractor (assetFamilyEncoding F) F.schnorrSampleChallenge extractWord A)) ∧
      (∀ (A : MaliciousProver (ℕ × F.Desc)) (i : ℕ × F.Desc) (stmt : AssetFamilyStatement F i.2),
        (Game.succProbability (acceptanceGame (assetFamily F) (assetFamilyEncoding F) A i stmt
          (PMF.uniformOfFintype (ZMod (F.order i.2)))) : ℝ) ≤
          1 / (F.order i.2 : ℝ) + 2 * (1 / 2 ^ i.1 : ℝ≥0) +
            √(Game.succProbability (extractionGame (assetFamilyEncoding F)
              (fun j ↦ F.encScalar j.2) (AssetFamilyRelation F)
              (knowledgeExtractor (assetFamilyEncoding F) F.schnorrSampleChallenge extractWord A)
              i stmt))) := by
  have hs := assetFamily_efficientSpecialSoundness F
  obtain ⟨extractWord, hpoly, hreal⟩ := hs.polyTime
  refine ⟨extractWord, fun A hA ↦ ?_, fun A i stmt ↦ ?_⟩
  · exact isPPTOn_knowledgeExtractor (enc := assetFamilyEncoding F)
      F.isPPTOn_schnorrSampleChallenge hpoly hA
  · simpa only [ZMod.card] using
      le_add_sqrt_extractionGame hs.specialSoundness hreal A i stmt
        (F.closeTo_schnorrSampleChallenge i)

end AssetFamily

/-! ### Address Verification Family (`\mathcal{P}_{address}`, Lemma 2) -/

section AddressFamily

variable (F : PrimeOrderGroupFamily)

/-- Public statement `(g, y_i, l_i, p_i, bal(y_i))` for `\mathcal{P}_{address}` over `F.Carrier d`
(`main.tex:439, 456`). -/
@[ext]
structure AddressFamilyStatement (d : F.Desc) where
  /-- Public value generator `g`. -/
  baseG : F.Carrier d
  /-- Public key `y_i`. -/
  pubKey : F.Carrier d
  /-- Ownership commitment `l_i`. -/
  ownershipCommit : F.Carrier d
  /-- Balance commitment `p_i`. -/
  balanceCommit : F.Carrier d
  /-- Public balance `bal(y_i)`. -/
  balance : ZMod (F.order d)

/-- Additive-notation witness relation for Lemma 2 over `F.Carrier d`:
`l_i = y_i + t_i • h` and `p_i = bal(y_i) • g + v_i • h`. -/
def AddressFamilyRelation (i : ℕ × F.Desc) (w : ZMod (F.order i.2) × ZMod (F.order i.2))
    (stmt : AddressFamilyStatement F i.2) : Prop :=
  stmt.ownershipCommit = stmt.pubKey + w.1 • F.generator i.2 ∧
  stmt.balanceCommit = stmt.balance • stmt.baseG + w.2 • F.generator i.2

/-- Statement reduction `stmt ↦ (l_i - y_i, p_i - bal(y_i) • g)`. -/
def addressFamilyTargets (i : ℕ × F.Desc) (stmt : AddressFamilyStatement F i.2) :
    F.Carrier i.2 × F.Carrier i.2 :=
  (stmt.ownershipCommit - stmt.pubKey, stmt.balanceCommit - stmt.balance • stmt.baseG)

/-- Equivalence between `AddressFamilyRelation` and the AND-composed Schnorr relation. -/
theorem addressFamilyRelation_iff (i : ℕ × F.Desc)
    (w : ZMod (F.order i.2) × ZMod (F.order i.2)) (stmt : AddressFamilyStatement F i.2) :
    AddressFamilyRelation F i w stmt ↔
      w.1 • F.generator i.2 = (addressFamilyTargets F i stmt).1 ∧
      w.2 • F.generator i.2 = (addressFamilyTargets F i stmt).2 := by
  unfold AddressFamilyRelation addressFamilyTargets
  constructor
  · rintro ⟨hl, hp⟩
    exact ⟨by rw [hl, add_sub_cancel_left], by rw [hp, add_sub_cancel_left]⟩
  · rintro ⟨hl, hp⟩
    exact ⟨by rw [hl, add_sub_cancel], by rw [hp, add_sub_cancel]⟩

/-- Bit-string encoding of `AddressFamilyStatement F d` as nested framed pairs. -/
def encAddressFamilyStatement (d : F.Desc) : AddressFamilyStatement F d ↪ List Bool where
  toFun s := encPair (F.encodeEmbedding d)
    (encPair (F.encodeEmbedding d)
      (encPair (F.encodeEmbedding d)
        (encPair (F.encodeEmbedding d) (F.encScalar d))))
    (s.baseG, (s.pubKey, (s.ownershipCommit, (s.balanceCommit, s.balance))))
  inj' s₁ s₂ h := by
    have h' := (encPair (F.encodeEmbedding d)
      (encPair (F.encodeEmbedding d)
        (encPair (F.encodeEmbedding d)
          (encPair (F.encodeEmbedding d) (F.encScalar d))))).injective h
    obtain ⟨hg, hr1⟩ := Prod.mk.inj h'
    obtain ⟨hy, hr2⟩ := Prod.mk.inj hr1
    obtain ⟨hl, hr3⟩ := Prod.mk.inj hr2
    obtain ⟨hp, hb⟩ := Prod.mk.inj hr3
    exact AddressFamilyStatement.ext hg hy hl hp hb

/-- Word-level statement reduction computing `encode(l_i - y_i, p_i - bal(y_i) • g)` in polynomial
time. -/
def addressFamilyTargetsWord (p : (ℕ × F.Desc) × List Bool) : List Bool :=
  encPair encBits encBits
    (F.add (p.1.2, unframe (dropFrame (dropFrame p.2)),
        F.smul (p.1.2, F.order p.1.2 - 1, unframe (dropFrame p.2))),
     F.add (p.1.2, unframe (dropFrame (dropFrame (dropFrame p.2))),
        F.smul (p.1.2,
          F.order p.1.2 -
            ofBits (dropFrame (dropFrame (dropFrame (dropFrame p.2)))) % F.order p.1.2,
          unframe p.2)))

/-- `addressFamilyTargetsWord` is deterministic polynomial time. -/
theorem computableInPolyTime_addressFamilyTargetsWord :
    ComputableInPolyTime (addressFamilyTargetsWord F)
      (encPair (encPair encUnary F.encDesc) encBits) encBits := by
  let encIn := encPair (encPair encUnary F.encDesc) encBits
  have hd : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ p.1.2) encIn F.encDesc := by
    fun_prop
  have hg : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ unframe p.2)
      encIn encBits := by fun_prop
  have hy : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ unframe (dropFrame p.2))
      encIn encBits := by fun_prop
  have hl : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦ unframe (dropFrame (dropFrame p.2)))
      encIn encBits := by fun_prop
  have hp : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦ unframe (dropFrame (dropFrame (dropFrame p.2))))
      encIn encBits := by fun_prop
  have hbal : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦
        ofBits (dropFrame (dropFrame (dropFrame (dropFrame p.2))))) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hord : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ F.order p.1.2)
      encIn encNat := F.computableInPolyTime_order_comp hd
  have hpred : ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool ↦ F.order p.1.2 - 1)
      encIn encNat :=
    ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.const (1 : ℕ))
  have hexp : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦
        F.order p.1.2 -
          ofBits (dropFrame (dropFrame (dropFrame (dropFrame p.2)))) % F.order p.1.2)
      encIn encNat :=
    ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.binary_mod' hbal hord)
  have hleft : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦
        F.add (p.1.2, unframe (dropFrame (dropFrame p.2)),
          F.smul (p.1.2, F.order p.1.2 - 1, unframe (dropFrame p.2)))) encIn encBits :=
    F.computableInPolyTime_add_comp hd hl (F.computableInPolyTime_smul_comp hd hpred hy)
  have hright : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦
        F.add (p.1.2, unframe (dropFrame (dropFrame (dropFrame p.2))),
          F.smul (p.1.2,
            F.order p.1.2 -
              ofBits (dropFrame (dropFrame (dropFrame (dropFrame p.2)))) % F.order p.1.2,
            unframe p.2))) encIn encBits :=
    F.computableInPolyTime_add_comp hd hp (F.computableInPolyTime_smul_comp hd hexp hg)
  have hpair : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool ↦
        (F.add (p.1.2, unframe (dropFrame (dropFrame p.2)),
            F.smul (p.1.2, F.order p.1.2 - 1, unframe (dropFrame p.2))),
         F.add (p.1.2, unframe (dropFrame (dropFrame (dropFrame p.2))),
            F.smul (p.1.2,
              F.order p.1.2 -
                ofBits (dropFrame (dropFrame (dropFrame (dropFrame p.2)))) % F.order p.1.2,
              unframe p.2))))
      encIn (encPair encBits encBits) :=
    ComputableInPolyTime.pair hleft hright
  exact hpair.encoding_comp

/-- `addressFamilyTargetsWord` computes `addressFamilyTargets` on encodings. -/
theorem addressFamilyTargetsWord_encode (i : ℕ × F.Desc) (stmt : AddressFamilyStatement F i.2) :
    addressFamilyTargetsWord F (i, encAddressFamilyStatement F i.2 stmt) =
      (F.schnorrEncoding.andProof F.schnorrEncoding).statement i
        (addressFamilyTargets F i stmt) := by
  obtain ⟨n, d⟩ := i
  simp only [addressFamilyTargetsWord, encAddressFamilyStatement, Function.Embedding.coeFn_mk,
    unframe_encPair, dropFrame_encPair, encodeEmbedding, encScalar, encNat_apply, ofBits_bits,
    F.smul_encode, F.add_encode, Encoding.andProof, schnorrEncoding, addressFamilyTargets]
  rw [sub_eq_add_pred_smul F d stmt.ownershipCommit stmt.pubKey,
    sub_smul_eq_add_sub_mod_smul F d stmt.balanceCommit stmt.baseG stmt.balance]
  simp only [encPair_apply, encBits, Function.Embedding.refl_apply, Function.Embedding.coeFn_mk]

/-- The indexed Address Verification Sigma protocol family `\mathcal{P}_{address}` over `F`. -/
noncomputable def addressFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2) × ZMod (F.order i.2)) (AddressFamilyStatement F i.2)
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2))
      (ZMod (F.order i.2) × ZMod (F.order i.2)) :=
  ((F.schnorrFamily i).andProof (F.schnorrFamily i)).comap (fun w _ ↦ w)
    (addressFamilyTargets F i)

/-- Word encodings for `addressFamily F`. -/
def addressFamilyEncoding :
    Encoding (ℕ × F.Desc) (fun i ↦ AddressFamilyStatement F i.2)
      (fun i ↦ F.Carrier i.2 × F.Carrier i.2) (fun i ↦ ZMod (F.order i.2))
      (fun i ↦ ZMod (F.order i.2) × ZMod (F.order i.2)) :=
  (F.schnorrEncoding.andProof F.schnorrEncoding).withStatement
    (fun i ↦ encAddressFamilyStatement F i.2)

/-- Completeness of `addressFamily F` (Lemma 2 over `PrimeOrderGroupFamily`). -/
theorem addressFamily_complete (i : ℕ × F.Desc) :
    (addressFamily F i).Complete (AddressFamilyRelation F i) :=
  (andProof_complete
    (schnorr_complete (ι := Function.Embedding.refl _) (g := F.generator i.2))
    (schnorr_complete (ι := Function.Embedding.refl _) (g := F.generator i.2))).comap
    fun w stmt hw ↦ (addressFamilyRelation_iff F i w stmt).mp hw

/-- Deterministic polynomial-time verification of `addressFamily F`. -/
theorem addressFamily_efficientVerifier :
    EfficientVerifier (addressFamily F) (addressFamilyEncoding F) :=
  (efficientVerifier_andProof rfl (fun _ ↦ rfl)
    F.efficientVerifier_schnorr F.efficientVerifier_schnorr).comap
    (fun _ w _ ↦ w)
    (computableInPolyTime_addressFamilyTargetsWord F) (addressFamilyTargetsWord_encode F)

/-- Deterministic polynomial-time 2-special soundness of `addressFamily F` (Lemma 2). -/
theorem addressFamily_efficientSpecialSoundness :
    EfficientSpecialSoundness (addressFamily F) (AddressFamilyRelation F)
      (addressFamilyEncoding F) (fun i ↦ encPair (F.encScalar i.2) (F.encScalar i.2))
      (fun i stmt ↦ andExtract (F.schnorrExtract i) (F.schnorrExtract i)
        (addressFamilyTargets F i stmt)) := by
  have hand := F.efficientSpecialSoundness_schnorr.andProof rfl (fun _ ↦ rfl)
    F.efficientSpecialSoundness_schnorr
  have h := hand.comap (fun _ w _ ↦ w)
    (computableInPolyTime_addressFamilyTargetsWord F) (addressFamilyTargetsWord_encode F)
  exact ⟨fun i ↦ (h.specialSoundness i).mono fun w stmt hw ↦
      (addressFamilyRelation_iff F i w stmt).mpr hw,
    h.polyTime⟩

/-- Strict-PPT special HVZK of `addressFamily F` with error `1 / 2^n + 1 / 2^n` (Lemma 2). -/
theorem addressFamily_efficientSpecialHVZK :
    EfficientSpecialHVZK (addressFamily F) (AddressFamilyRelation F)
      (addressFamilyEncoding F)
      (fun i stmt c ↦ andSimulate
        (linearSimulate
          (fun _ ↦ LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2))
          id (Function.Embedding.refl _))
        (linearSimulate
          (fun _ ↦ LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2))
          id (Function.Embedding.refl _))
        (addressFamilyTargets F i stmt) c)
      (fun i ↦ 1 / 2 ^ i.1 + 1 / 2 ^ i.1) :=
  (F.efficientSpecialHVZK_schnorr_ideal.andProof rfl (fun _ ↦ rfl)
    F.efficientSpecialHVZK_schnorr_ideal).comap
    (fun i w stmt hw ↦ (addressFamilyRelation_iff F i w stmt).mp hw)
    (computableInPolyTime_addressFamilyTargetsWord F) (addressFamilyTargetsWord_encode F)

/-- Computational special HVZK (Definition 20.6) of `addressFamily F` over any group setup
`setup : ℕ → PMF F.Desc` (Lemma 2). -/
theorem addressFamily_computationalSpecialHVZK (setup : ℕ → PMF F.Desc) :
    ∃ sim, ComputationalSpecialHVZK (addressFamily F) (AddressFamilyRelation F)
      (addressFamilyEncoding F) (fun i ↦ encPair (F.encScalar i.2) (F.encScalar i.2))
      (fun n ↦ (setup n).map (n, ·)) sim (fun i ↦ 1 / 2 ^ i.1 + 1 / 2 ^ i.1) := by
  have hnegl : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ n, ∀ i ∈ ((setup n).map (n, ·)).support, (1 / 2 ^ i.1 + 1 / 2 ^ i.1 : ℝ≥0∞) ≤ ε n := by
    obtain ⟨ε, hε, hle⟩ := exists_negligible_inv_two_pow_map setup
    refine ⟨fun n ↦ ε n + ε n, hε.add hε, fun n i hi ↦ ?_⟩
    rw [ENNReal.coe_add]
    exact add_le_add (hle n i hi) (hle n i hi)
  exact (addressFamily_efficientSpecialHVZK F).exists_computationalSpecialHVZK
    (fun i ↦ encPair (F.encScalar i.2) (F.encScalar i.2))
    (fun n ↦ (setup n).map (n, ·)) hnegl

/-- Strict-PPT rewinding knowledge extractor for `addressFamily F` (Lemma 2): for any strict-PPT
malicious prover `A`, there is a uniform strict-PPT knowledge extractor achieving extraction
probability `ε'` with `ε ≤ 1 / q + 2 / 2^n + √ε'`. -/
theorem addressFamily_proofOfKnowledge :
    ∃ extractWord,
      (∀ (A : MaliciousProver (ℕ × F.Desc)), A.IsPPT (addressFamilyEncoding F).index →
        IsPPTOn (encPair (addressFamilyEncoding F).index encBits) encBits
          (knowledgeExtractor (addressFamilyEncoding F) F.schnorrSampleChallenge extractWord A)) ∧
      (∀ (A : MaliciousProver (ℕ × F.Desc)) (i : ℕ × F.Desc)
          (stmt : AddressFamilyStatement F i.2),
        (Game.succProbability (acceptanceGame (addressFamily F) (addressFamilyEncoding F) A i stmt
          (PMF.uniformOfFintype (ZMod (F.order i.2)))) : ℝ) ≤
          1 / (F.order i.2 : ℝ) + 2 * (1 / 2 ^ i.1 : ℝ≥0) +
            √(Game.succProbability (extractionGame (addressFamilyEncoding F)
              (fun j ↦ encPair (F.encScalar j.2) (F.encScalar j.2)) (AddressFamilyRelation F)
              (knowledgeExtractor (addressFamilyEncoding F) F.schnorrSampleChallenge extractWord A)
              i stmt))) := by
  have hs := addressFamily_efficientSpecialSoundness F
  obtain ⟨extractWord, hpoly, hreal⟩ := hs.polyTime
  refine ⟨extractWord, fun A hA ↦ ?_, fun A i stmt ↦ ?_⟩
  · exact isPPTOn_knowledgeExtractor (enc := addressFamilyEncoding F)
      F.isPPTOn_schnorrSampleChallenge hpoly hA
  · simpa only [ZMod.card] using
      le_add_sqrt_extractionGame hs.specialSoundness hreal A i stmt
        (F.closeTo_schnorrSampleChallenge i)

end AddressFamily

end Papers.arxiv_2107_12069
