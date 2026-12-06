module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.AuxInputAmp
public import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
public import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Combined
public import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Tactic.PolyTime

/-!
# Auxiliary-Input Holenstein PRG Construction

Given an auxiliary-input function `f` and a positive polynomial `p`, this module builds the
auxiliary-input pseudorandom generator `aiPRG f p : AuxInputFunction` by applying Holenstein's
entropy-grid three-source extractor (`EntropyGrid.combinedGenerate`) to the explicit seed
realization of the hashed-parity pair `HashPair.sample (ampEval f p z)`. It also proves the
exact distribution laws, entropy chain rule, and a captured-function polynomial-time certificate
for `HashPair.wordInverter`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Crypto.GoldreichLevin
open Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped NNReal BigOperators

/-! ### Explicit seed realization of `HashPair.sample (ampEval f p z)` -/

/-- Number of fair coin bits used to sample the dyadic hash-length index. -/
@[expose] def hashPairIdxBits (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  Nat.log 2 (ampInLen f p k + 6) + 1

/-- Total seed length for sampling one hashed-parity observation and bit of `ampEval f p z`. -/
@[expose] def hashPairSrcBits (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  let m := ampInLen f p k
  hashPairIdxBits f p k + (HashPair.hashCount m * m + (m + m))

/-- Deterministic word evaluator realizing `HashPair.sample (ampEval f p z) (ampInLen f p |z|)`. -/
@[expose] def hashPairEval (f : AuxInputFunction) (p : Polynomial ℕ)
    (z seed : List Bool) : List Bool × Bool :=
  let k := z.length
  let m := ampInLen f p k
  let bIdx := hashPairIdxBits f p k
  let idxTape := seed.take bIdx
  let rest1 := seed.drop bIdx
  let matLen := HashPair.hashCount m * m
  let matrix := rest1.take matLen
  let rest2 := rest1.drop matLen
  let query := rest2.take m
  let input := (rest2.drop m).take m
  let index := boundedBinaryValue (HashPair.hashCount m) idxTape
  (HashPair.wordObservation (ampEval f p z input) index matrix
    (LinearHash.wordHash (index + 1) matrix input) query,
    listDot input query)

/-- Explicit upper bound on the encoded length of any `HashPair.wordObservation` produced by
`hashPairEval f p z`. -/
@[expose] def hashPairObsBound (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  let m := ampInLen f p k
  let hc := HashPair.hashCount m
  2 * ampOutLen f p k + 2 * hc + 2 * (hc * m) + 2 * hc + m + 16

/-- Entropy-grid density resolution for `ampInLen f p k`. -/
@[expose] def hashPairDensBound (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  16 * (ampInLen f p k + 7)

private theorem isPolyTime_bitsLen' :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.encoding_length encBits

private theorem isPolyTime_natLog2 :
    ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
  ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary

theorem isPolyTime_hashPairIdxBits (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (hashPairIdxBits f p) encUnary encUnary :=
  (isPolyTime_natLog2.comp ((isPolyTime_ampInLen f p).unary_add' (.const 6))).unary_add' (.const 1)

theorem isPolyTime_hashPairSrcBits (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (hashPairSrcBits f p) encUnary encUnary := by
  have hm := isPolyTime_ampInLen f p
  have hhc := HashPair.computableInPolyTime_hashCount hm
  exact (isPolyTime_hashPairIdxBits f p).unary_add'
    ((hhc.unary_mul' hm).unary_add' (hm.unary_add' hm))

theorem isPolyTime_hashPairObsBound (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (hashPairObsBound f p) encUnary encUnary := by
  have hm := isPolyTime_ampInLen f p
  have hhc := HashPair.computableInPolyTime_hashCount hm
  have hout := isPolyTime_ampOutLen f p
  exact ((((((ComputableInPolyTime.const 2).unary_mul' hout).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' hhc)).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' (hhc.unary_mul' hm))).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' hhc)).unary_add' hm).unary_add' (.const 16)

theorem isPolyTime_hashPairDensBound (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (hashPairDensBound f p) encUnary encUnary :=
  (ComputableInPolyTime.const 16).unary_mul' ((isPolyTime_ampInLen f p).unary_add' (.const 7))

private theorem dyadicSize_mono : Monotone dyadicSize := by
  intro a b hab
  unfold dyadicSize
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.log_mono_right hab) 1)

private theorem hashCount_mono : Monotone HashPair.hashCount :=
  fun _ _ h => dyadicSize_mono (Nat.add_le_add_right h 6)

theorem hashPairIdxBits_mono (f : AuxInputFunction) (p : Polynomial ℕ) :
    Monotone (hashPairIdxBits f p) :=
  fun _ _ h =>
    Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (ampInLen_mono f p h) 6)) 1

theorem hashPairSrcBits_mono (f : AuxInputFunction) (p : Polynomial ℕ) :
    Monotone (hashPairSrcBits f p) := by
  intro a b hab
  have hm := ampInLen_mono f p hab
  have hhc := hashCount_mono hm
  have hidx := hashPairIdxBits_mono f p hab
  have hmul := Nat.mul_le_mul hhc hm
  dsimp only [hashPairSrcBits]; omega

theorem hashPairDensBound_mono (f : AuxInputFunction) (p : Polynomial ℕ) :
    Monotone (hashPairDensBound f p) :=
  fun _ _ h => Nat.mul_le_mul_left 16 (Nat.add_le_add_right (ampInLen_mono f p h) 7)

theorem isPolyTime_hashPairEval (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (fun q : List Bool × List Bool => hashPairEval f p q.1 q.2)
      (encPair encBits encBits) (encPair encBits encBool) := by
  unfold hashPairEval
  have hz := ComputableInPolyTime.fst encBits encBits
  have hseed := ComputableInPolyTime.snd encBits encBits
  have hk := isPolyTime_bitsLen'.comp hz
  have hm := (isPolyTime_ampInLen f p).comp hk
  have hbIdx := (isPolyTime_hashPairIdxBits f p).comp hk
  have hhc := HashPair.computableInPolyTime_hashCount hm
  have hmatLen := hhc.unary_mul' hm
  have hidxTape := ComputableInPolyTime.bitsTakeWithInput hseed hbIdx
  have hrest1 := ComputableInPolyTime.bitsDropWithInput hseed hbIdx
  have hmatrix := ComputableInPolyTime.bitsTakeWithInput hrest1 hmatLen
  have hrest2 := ComputableInPolyTime.bitsDropWithInput hrest1 hmatLen
  have hquery := ComputableInPolyTime.bitsTakeWithInput hrest2 hm
  have hinput := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hrest2 hm) hm
  have hindex := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hhc hidxTape
  have himg := (isPolyTime_ampEval f p).comp (hz.prod hinput)
  have hdig := LinearHash.computableInPolyTime_wordHash
    (hindex.unary_add' (.const 1)) hmatrix hinput
  have hobs := HashPair.computableInPolyTime_wordObservation himg hindex hmatrix hdig hquery
  exact hobs.prod (hinput.bitsListDot hquery)

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  pmf_bind_congr_support p (PMF.pure ∘ f) (PMF.pure ∘ g) fun a ha => congrArg PMF.pure (h a ha)

/-- Uniform seeds of length `hashPairSrcBits f p |z|` realize `HashPair.sample (ampEval f p z)`. -/
theorem eval_hashPairEval (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    (uniformList (hashPairSrcBits f p z.length)).map (hashPairEval f p z) =
      ProbComp.eval (HashPair.sample (ampEval f p z) (ampInLen f p z.length)) := by
  set k := z.length
  set m := ampInLen f p k
  set bIdx := hashPairIdxBits f p k
  set matLen := HashPair.hashCount m * m
  have hsplit : hashPairEval f p z =
      fun tape => hashPairEval f p z (tape.take bIdx ++ tape.drop bIdx) :=
    funext fun tape => by rw [List.take_append_drop]
  change PMF.map (hashPairEval f p z) (uniformList (bIdx + (matLen + (m + m)))) = _
  rw [hsplit, uniformList_map_split bIdx (matLen + (m + m))
    (fun a b => hashPairEval f p z (a ++ b))]
  have hmain :
      (uniformList bIdx).bind (fun idxTape =>
        (uniformList (matLen + (m + m))).map fun rest1 => hashPairEval f p z (idxTape ++ rest1)) =
      (uniformList bIdx).bind fun idxTape =>
        (uniformList matLen).bind fun matrix =>
          (uniformList m).bind fun query =>
            (uniformList m).map fun input =>
              (HashPair.wordObservation (ampEval f p z input)
                (boundedBinaryValue (HashPair.hashCount m) idxTape) matrix
                (LinearHash.wordHash
                  (boundedBinaryValue (HashPair.hashCount m) idxTape + 1)
                  matrix input) query,
                listDot input query) := by
    refine pmf_bind_congr_support _ _ _ fun idxTape hidx => ?_
    have hidxL : idxTape.length = bIdx := length_of_mem_support_uniformList hidx
    have hsplit2 : (fun rest1 => hashPairEval f p z (idxTape ++ rest1)) =
        fun rest1 => hashPairEval f p z
          (idxTape ++ (rest1.take matLen ++ ((rest1.drop matLen).take m ++
            (rest1.drop matLen).drop m))) :=
      funext fun rest1 => by rw [List.take_append_drop, List.take_append_drop]
    rw [hsplit2, uniformList_map_split3 matLen m m
      (fun a b c => hashPairEval f p z (idxTape ++ (a ++ (b ++ c))))]
    refine pmf_bind_congr_support _ _ _ fun matrix hmat => ?_
    have hmatL : matrix.length = matLen := length_of_mem_support_uniformList hmat
    refine pmf_bind_congr_support _ _ _ fun query hq => ?_
    have hqL : query.length = m := length_of_mem_support_uniformList hq
    refine pmf_map_congr_support _ _ _ fun input hin => ?_
    have hinL : input.length = m := length_of_mem_support_uniformList hin
    simp only [hashPairEval, k, m]
    rw [List.take_left' hidxL, List.drop_left' hidxL,
      List.take_left' hmatL, List.drop_left' hmatL,
      List.take_left' hqL, List.drop_left' hqL, List.take_of_length_le hinL.le]
  rw [hmain]
  simp only [HashPair.sample, ProbComp.sampleDyadicIndex, HashPair.hashCount,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, bIdx, hashPairIdxBits, matLen, m]

/-! ### Finite view, observation length bound, and entropy chain rule at fixed `z` -/

/-- Finite function corresponding to `ampEval f p z` on `ampInLen f p |z|`-bit inputs. -/
@[expose] def aiAmpFinFun (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    BitString (ampInLen f p z.length) → BitString (ampOutLen f p z.length) :=
  fun x => BitString.ofList (ampOutLen f p z.length) (ampEval f p z (List.ofFn x))

/-- Injective encoding of finite `ampEval f p z` images as bit strings. -/
@[expose] def aiAmpEncImg (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :
    BitString (ampOutLen f p k) ↪ List Bool :=
  ⟨List.ofFn, fun _ _ h => List.ofFn_inj.mp h⟩

theorem aiAmpFinFun_encode (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool)
    (x : BitString (ampInLen f p z.length)) :
    ampEval f p z (List.ofFn x) = aiAmpEncImg f p z.length (aiAmpFinFun f p z x) :=
  (BitString.ofFn_ofList (length_ampEval f p z (List.ofFn x))).symm

/-- Finite observation type for `ampEval f p z`. -/
abbrev AIAmpObs (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :=
  HashPair.Observation (ampInLen f p k) (HashPair.hashCount (ampInLen f p k))
    (BitString (ampOutLen f p k))

/-- Injective word encoding of `AIAmpObs`. -/
@[expose] def aiAmpEncObs (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :
    AIAmpObs f p k ↪ List Bool :=
  HashPair.encObservation (aiAmpEncImg f p k)

theorem aiAmpEncObs_eq (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ)
    (obs : AIAmpObs f p k) :
    aiAmpEncObs f p k obs = HashPair.encodeObservation (aiAmpEncImg f p k) obs := rfl

/-- Finite joint law of the hashed-parity pair for `ampEval f p z`. -/
noncomputable def aiAmpJoint (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    PMF (AIAmpObs f p z.length × Bool) :=
  HashPair.joint (count := HashPair.hashCount (ampInLen f p z.length)) (aiAmpFinFun f p z)

theorem aiAmpJoint_eq (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    aiAmpJoint f p z =
      HashPair.joint (count := HashPair.hashCount (ampInLen f p z.length)) (aiAmpFinFun f p z) := by
  rfl

theorem aiAmpObs_length_le (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ)
    (obs : AIAmpObs f p k) :
    (aiAmpEncObs f p k obs).length ≤ hashPairObsBound f p k := by
  have hsum2 : ∀ {n : ℕ} (g : Fin n → Bool),
      (List.ofFn ((fun _ : Bool => (2 : ℕ)) ∘ g)).sum = 2 * n := fun g => by
    simp [Function.comp_def, List.ofFn_const, Nat.mul_comm]
  have hlen : (aiAmpEncObs f p k obs).length =
      2 * (aiAmpEncImg f p k obs.image).length + 1 +
      (2 * obs.index.val + 1 +
      (2 * (List.ofFn obs.matrix).length + 1 +
      (2 * (List.ofFn obs.digest).length + 1 + (List.ofFn obs.query).length))) := by
    simp [aiAmpEncObs, HashPair.encObservation, encPair_apply, frame, encUnary_apply,
      encBits_apply, hsum2]
    ring
  rw [hlen]
  have hi : (aiAmpEncImg f p k obs.image).length = ampOutLen f p k := List.length_ofFn
  have hidx : obs.index.val + 1 ≤ HashPair.hashCount (ampInLen f p k) := obs.index.isLt
  have hmat : (List.ofFn obs.matrix).length =
      HashPair.hashCount (ampInLen f p k) * ampInLen f p k := List.length_ofFn
  have hdig : (List.ofFn obs.digest).length = obs.index.val + 1 := List.length_ofFn
  have hq : (List.ofFn obs.query).length = ampInLen f p k := List.length_ofFn
  rw [hi, hmat, hdig, hq]
  dsimp only [hashPairObsBound]
  omega

theorem eval_hashPairEval_eq_joint (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    (uniformList (hashPairSrcBits f p z.length)).map (hashPairEval f p z) =
      (aiAmpJoint f p z).map (fun pair => (aiAmpEncObs f p z.length pair.1, pair.2)) := by
  rw [eval_hashPairEval f p z]
  exact HashPair.eval_sample (ampEval f p z) (aiAmpFinFun f p z)
    (aiAmpEncImg f p z.length) (aiAmpFinFun_encode f p z)

/-- Finite seed-to-output map for `hashPairEval f p z`. -/
noncomputable def aiAmpSeedOutput (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool)
    (bits : BitString (hashPairSrcBits f p z.length)) : AIAmpObs f p z.length × Bool :=
  have hex : ∃ output : AIAmpObs f p z.length × Bool,
      (aiAmpEncObs f p z.length output.1, output.2) = hashPairEval f p z (List.ofFn bits) := by
    have hmem : hashPairEval f p z (List.ofFn bits) ∈
        ((uniformList (hashPairSrcBits f p z.length)).map (hashPairEval f p z)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr
        ⟨List.ofFn bits, mem_support_uniformList_iff.mpr List.length_ofFn, rfl⟩
    rw [eval_hashPairEval_eq_joint f p z] at hmem
    obtain ⟨out, _, hout⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact ⟨out, hout⟩
  hex.choose

theorem aiAmpSeedOutput_encode (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool)
    (bits : BitString (hashPairSrcBits f p z.length)) :
    (aiAmpEncObs f p z.length (aiAmpSeedOutput f p z bits).1, (aiAmpSeedOutput f p z bits).2) =
      hashPairEval f p z (List.ofFn bits) := by
  classical
  have hex : ∃ output : AIAmpObs f p z.length × Bool,
      (aiAmpEncObs f p z.length output.1, output.2) = hashPairEval f p z (List.ofFn bits) := by
    have hmem : hashPairEval f p z (List.ofFn bits) ∈
        ((uniformList (hashPairSrcBits f p z.length)).map (hashPairEval f p z)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr
        ⟨List.ofFn bits, mem_support_uniformList_iff.mpr List.length_ofFn, rfl⟩
    rw [eval_hashPairEval_eq_joint f p z] at hmem
    obtain ⟨out, _, hout⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact ⟨out, hout⟩
  exact hex.choose_spec

theorem aiAmpSeedOutput_dist (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    (PMF.uniformOfFintype (BitString (hashPairSrcBits f p z.length))).map (aiAmpSeedOutput f p z) =
      aiAmpJoint f p z := by
  apply PMF.map_injective (f := fun out : AIAmpObs f p z.length × Bool =>
      (aiAmpEncObs f p z.length out.1, out.2))
    ((aiAmpEncObs f p z.length).injective.prodMap Function.injective_id)
  rw [PMF.map_comp]
  simpa only [uniformList, PMF.map_comp, Function.comp_def, aiAmpSeedOutput_encode] using
    eval_hashPairEval_eq_joint f p z

/-- Finite joint law retaining the full sampler seed. -/
@[expose] noncomputable def aiAmpJointWithSeed (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) :
    PMF ((AIAmpObs f p z.length × Bool) × BitString (hashPairSrcBits f p z.length)) :=
  (PMF.uniformOfFintype (BitString (hashPairSrcBits f p z.length))).map
    (fun bits => (aiAmpSeedOutput f p z bits, bits))

theorem aiAmpJointWithSeed_eq (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    aiAmpJointWithSeed f p z =
      (PMF.uniformOfFintype (BitString (hashPairSrcBits f p z.length))).map
        (fun bits => (aiAmpSeedOutput f p z bits, bits)) := rfl

theorem aiAmpJointWithSeed_map_fst (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    (aiAmpJointWithSeed f p z).map Prod.fst = aiAmpJoint f p z := by
  simpa only [aiAmpJointWithSeed, PMF.map_comp, Function.comp_def] using aiAmpSeedOutput_dist f p z

theorem aiAmp_entropy_chain_rule (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    PMF.entropy ((aiAmpJoint f p z).map Prod.fst) + PMF.conditionalEntropy (aiAmpJoint f p z) +
      PMF.conditionalEntropy (aiAmpJointWithSeed f p z) = hashPairSrcBits f p z.length := by
  simp only [PMF.conditionalEntropy, aiAmpJointWithSeed_map_fst, add_sub_cancel]
  rw [aiAmpJointWithSeed, PMF.entropy_map_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp [PMF.entropy_uniform, Real.logb_pow]

theorem aiAmpJoint_mass_ge (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool)
    (out : AIAmpObs f p z.length × Bool) (hout : out ∈ (aiAmpJoint f p z).support) :
    (2 : ℝ) ^ (-(hashPairSrcBits f p z.length : ℝ)) ≤ (aiAmpJoint f p z out).toReal := by
  rw [← aiAmpSeedOutput_dist f p z] at hout ⊢
  simpa [BitString, Fintype.card_fun, Real.logb_pow] using
    PMF.uniform_map_mass_ge (aiAmpSeedOutput f p z) out hout

theorem aiAmpJointWithSeed_mass_ge (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool)
    (res) (hres : res ∈ (aiAmpJointWithSeed f p z).support) :
    (2 : ℝ) ^ (-(hashPairSrcBits f p z.length : ℝ)) ≤ (aiAmpJointWithSeed f p z res).toReal := by
  simpa [aiAmpJointWithSeed, BitString, Fintype.card_fun, Real.logb_pow] using
    PMF.uniform_map_mass_ge (fun bits => (aiAmpSeedOutput f p z bits, bits)) res hres

/-! ### Common seed length and the auxiliary-input PRG `aiPRG f p` -/

/-- Common padded seed length for the entropy grid of `hashPairEval f p`. -/
@[expose] noncomputable def aiPRGCommon (f : AuxInputFunction) (p : Polynomial ℕ) : ℕ → ℕ :=
  (EntropyGrid.exists_common_seedLength (isPolyTime_hashPairSrcBits f p)
    (isPolyTime_hashPairObsBound f p) (isPolyTime_hashPairDensBound f p)).choose

theorem aiPRGCommon_spec (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiPRGCommon f p) encUnary encUnary ∧
    StrictMono (aiPRGCommon f p) ∧
    (∀ k, k + 1 ≤ aiPRGCommon f p k) ∧
    ∀ k idx, idx < EntropyGrid.size (hashPairSrcBits f p k) (hashPairDensBound f p k) →
      EntropyGrid.seedLength k (hashPairSrcBits f p k) (hashPairObsBound f p k)
        (hashPairDensBound f p k) idx ≤ aiPRGCommon f p k :=
  (EntropyGrid.exists_common_seedLength (isPolyTime_hashPairSrcBits f p)
    (isPolyTime_hashPairObsBound f p) (isPolyTime_hashPairDensBound f p)).choose_spec

/-- Grid size at auxiliary-input length `k`. -/
@[expose] def aiPRGGridSize (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  EntropyGrid.size (hashPairSrcBits f p k) (hashPairDensBound f p k)

/-- Input length of `aiPRG f p` at auxiliary-input length `k`. -/
@[expose] noncomputable def aiPRGInLen (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  aiPRGGridSize f p k * aiPRGCommon f p k

/-- Evaluation of the auxiliary-input Holenstein PRG `aiPRG f p`. -/
@[expose] noncomputable def aiPRGEval (f : AuxInputFunction) (p : Polynomial ℕ)
    (z seed : List Bool) : List Bool :=
  EntropyGrid.combinedGenerate z.length (hashPairSrcBits f p z.length)
    (hashPairObsBound f p z.length) (hashPairDensBound f p z.length)
    (aiPRGCommon f p z.length) (hashPairEval f p z) seed

theorem isPolyTime_aiPRGGridSize (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiPRGGridSize f p) encUnary encUnary :=
  EntropyGrid.isPolyTime_size (isPolyTime_hashPairSrcBits f p) (isPolyTime_hashPairDensBound f p)

theorem isPolyTime_aiPRGInLen (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiPRGInLen f p) encUnary encUnary :=
  (isPolyTime_aiPRGGridSize f p).unary_mul' (aiPRGCommon_spec f p).1

theorem isPolyTime_aiPRGRaw (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        EntropyGrid.generate q.1.1.length (hashPairSrcBits f p q.1.1.length)
          (hashPairObsBound f p q.1.1.length) (hashPairDensBound f p q.1.1.length)
          q.1.2 (hashPairEval f p q.1.1) q.2)
      (encPair (encPair encBits encUnary) encBits) encBits := by
  let inputEnc := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hz := hp1.fst'
  have hk := isPolyTime_bitsLen'.comp hz
  have hproj : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool => (q.1.1.1, q.2))
      (encPair inputEnc encBits) (encPair encBits encBits) :=
    ((ComputableInPolyTime.fst inputEnc encBits).trans hz).prod
      (ComputableInPolyTime.snd inputEnc encBits)
  have heval : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool => hashPairEval f p q.1.1.1 q.2)
      (encPair inputEnc encBits) (encPair encBits encBool) :=
    hproj.trans (isPolyTime_hashPairEval f p)
  exact EntropyGrid.isPolyTime_generate (input := inputEnc)
    (n := fun q : (List Bool × ℕ) × List Bool => q.1.1.length)
    (sourceBits := fun q => hashPairSrcBits f p q.1.1.length)
    (observationBound := fun q => hashPairObsBound f p q.1.1.length)
    (densityBound := fun q => hashPairDensBound f p q.1.1.length)
    (index := fun q => q.1.2)
    (evaluate := fun q => hashPairEval f p q.1.1)
    (seed := fun q => q.2)
    hk ((isPolyTime_hashPairSrcBits f p).comp hk)
    ((isPolyTime_hashPairObsBound f p).comp hk) ((isPolyTime_hashPairDensBound f p).comp hk)
    hp1.snd' heval (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)

theorem isPolyTime_aiPRGPadded (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        EntropyGrid.paddedGenerate q.1.1.length (hashPairSrcBits f p q.1.1.length)
          (hashPairObsBound f p q.1.1.length) (hashPairDensBound f p q.1.1.length)
          (aiPRGCommon f p q.1.1.length) q.1.2 (hashPairEval f p q.1.1) q.2)
      (encPair (encPair encBits encUnary) encBits) encBits := by
  let encIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hz := hp1.fst'
  have hidx := hp1.snd'
  have hk := isPolyTime_bitsLen'.comp hz
  have hsrc := (isPolyTime_hashPairSrcBits f p).comp hk
  have hobs := (isPolyTime_hashPairObsBound f p).comp hk
  have hdens := (isPolyTime_hashPairDensBound f p).comp hk
  have hcom := (aiPRGCommon_spec f p).1.comp hk
  have hseedLen := EntropyGrid.isPolyTime_seedLength hk hsrc hobs hdens hidx
  have hraw := (isPolyTime_aiPRGRaw f p).comp
    (((ComputableInPolyTime.fst encIn encBits).fst').prod (.snd encIn encBits))
  exact GeneratorPadding.isPolyTime_generate hseedLen hcom hraw (.snd _ _)

theorem isPolyTime_aiPRGAmplified (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        EntropyGrid.amplifiedGenerate q.1.1.length (hashPairSrcBits f p q.1.1.length)
          (hashPairObsBound f p q.1.1.length) (hashPairDensBound f p q.1.1.length)
          (aiPRGCommon f p q.1.1.length) q.1.2 (hashPairEval f p q.1.1) q.2)
      (encPair (encPair encBits encUnary) encBits) encBits := by
  let encIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hk := isPolyTime_bitsLen'.comp hp1.fst'
  have hcom := (aiPRGCommon_spec f p).1.comp hk
  have hcnt := (((isPolyTime_aiPRGInLen f p).unary_add' (.const 1)).unary_sub'
    (aiPRGCommon_spec f p).1).comp hk
  have hgen := (isPolyTime_aiPRGPadded f p).comp
    (((ComputableInPolyTime.fst encIn encBits).fst').prod (.snd encIn encBits))
  exact PRGStretch.polyTime_iterate hgen hcom hcnt (.snd _ _)

theorem isPolyTime_aiPRGEval (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (fun q : List Bool × List Bool => aiPRGEval f p q.1 q.2)
      (encPair encBits encBits) encBits := by
  unfold aiPRGEval EntropyGrid.combinedGenerate
  have hz := ComputableInPolyTime.fst encBits encBits
  have hk := isPolyTime_bitsLen'.comp hz
  have hsz := (isPolyTime_aiPRGGridSize f p).comp hk
  have hcom := (aiPRGCommon_spec f p).1.comp hk
  have hout := ((isPolyTime_aiPRGInLen f p).unary_add' (.const 1)).comp hk
  let e1 := encPair (encPair encBits encBits) encUnary
  have hf1 := ComputableInPolyTime.fst e1 encBits
  have hgen := (isPolyTime_aiPRGAmplified f p).comp
    (((hf1.fst'.fst').prod hf1.snd').prod (.snd e1 encBits))
  exact GeneratorXor.isPolyTime_generate hsz hcom hout hgen (.snd encBits encBits)

/-- The auxiliary-input Holenstein pseudorandom generator built from `(f, p)`. -/
@[expose] noncomputable def aiPRG (f : AuxInputFunction) (p : Polynomial ℕ) :
    AuxInputFunction where
  inputLen := aiPRGInLen f p
  outputLen k := aiPRGInLen f p k + 1
  eval := aiPRGEval f p
  polyTime := isPolyTime_aiPRGEval f p
  inputLen_poly := isPolyTime_aiPRGInLen f p
  outputLen_poly := (isPolyTime_aiPRGInLen f p).unary_add' (.const 1)
  inputLen_polyRelated := ⟨1, 1, fun k => by
    have h1 := (aiPRGCommon_spec f p).2.2.1 k
    have h2 : aiPRGCommon f p k ≤ aiPRGInLen f p k :=
      Nat.le_mul_of_pos_left _ (EntropyGrid.size_pos ..)
    simp; omega⟩
  outputLen_polyRelated := ⟨1, 1, fun k => by
    have h1 := (aiPRGCommon_spec f p).2.2.1 k
    have h2 : aiPRGCommon f p k ≤ aiPRGInLen f p k :=
      Nat.le_mul_of_pos_left _ (EntropyGrid.size_pos ..)
    simp; omega⟩
  inputLen_mono := fun a b hab => by
    unfold aiPRGInLen aiPRGGridSize EntropyGrid.size
    have hsrc := hashPairSrcBits_mono f p hab
    have hd := dyadicSize_mono (hashPairDensBound_mono f p hab)
    have hcom := (aiPRGCommon_spec f p).2.1.monotone hab
    have hsz : (dyadicSize (hashPairDensBound f p a) * hashPairSrcBits f p a + 1) *
        dyadicSize (hashPairDensBound f p a) ≤
        (dyadicSize (hashPairDensBound f p b) * hashPairSrcBits f p b + 1) *
        dyadicSize (hashPairDensBound f p b) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hd hsrc) 1) hd
    exact Nat.mul_le_mul hsz hcom
  outputLen_mono := fun a b hab => by
    have h : aiPRGInLen f p a ≤ aiPRGInLen f p b := by
      unfold aiPRGInLen aiPRGGridSize EntropyGrid.size
      have hsrc := hashPairSrcBits_mono f p hab
      have hd := dyadicSize_mono (hashPairDensBound_mono f p hab)
      have hcom := (aiPRGCommon_spec f p).2.1.monotone hab
      have hsz := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hd hsrc) 1) hd
      exact Nat.mul_le_mul hsz hcom
    exact Nat.add_le_add_right h 1
  length_eval z seed _ := by
    unfold aiPRGEval aiPRGInLen aiPRGGridSize
    exact EntropyGrid.length_combinedGenerate ..

theorem aiPRG_strict_stretch (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :
    (aiPRG f p).inputLen k < (aiPRG f p).outputLen k :=
  Nat.lt_succ_self _

/-! ### Captured-function PPT certificate for `HashPair.wordInverter` -/

/-- `GoldreichLevin.wordCheckCandidates` is polynomial-time when the checked function `fn`
captures the input `a`. -/
theorem polyTime_wordCheckCandidates_captured {α : Type} {input : α ↪ List Bool}
    {fn : α → List Bool → List Bool} {dimension : α → ℕ} {image : α → List Bool}
    {candidates : α → List (List Bool)}
    (hfn : ComputableInPolyTime (fun p : α × List Bool => fn p.1 p.2)
      (encPair input encBits) encBits)
    (hdimension : ComputableInPolyTime dimension input encUnary)
    (himage : ComputableInPolyTime image input encBits)
    (hcandidates : ComputableInPolyTime candidates input (encList encBits)) :
    ComputableInPolyTime
      (fun a => wordCheckCandidates (fn a) (dimension a) (image a) (candidates a))
      input encBits := by
  unfold wordCheckCandidates
  have hpred : ComputableInPolyTime (fun p : α × List Bool => fn p.1 p.2 == image p.1)
      (encPair input encBits) encBool :=
    hfn.beq (himage.comp (ComputableInPolyTime.fst input encBits))
  have hfind := ComputableInPolyTime.findWithInput (test := fun a c => fn a c == image a)
    hcandidates hpred
  exact ComputableInPolyTime.optionGetDWithInput hfind
    ((ComputableInPolyTime.bitsReplicate false).comp hdimension)

/-- `GoldreichLevin.wordDecode` is polynomial-time with a captured function `fn`. -/
theorem polyTime_wordDecode_captured {α : Type} {input : α ↪ List Bool}
    {fn : α → List Bool → List Bool} {predictor : α → List Bool → Bool}
    {dimension : α → ℕ} {image masks : α → List Bool} (degree : ℕ)
    (hfn : ComputableInPolyTime (fun p : α × List Bool => fn p.1 p.2)
      (encPair input encBits) encBits)
    (hpredictor : ComputableInPolyTime (fun p : α × List Bool => predictor p.1 p.2)
      (encPair input encBits) encBool)
    (hdimension : ComputableInPolyTime dimension input encUnary)
    (himage : ComputableInPolyTime image input encBits)
    (hmasks : ComputableInPolyTime masks input encBits) :
    ComputableInPolyTime
      (fun a => wordDecode (fn a) (predictor a) degree (dimension a) (image a) (masks a))
      input encBits := by
  unfold wordDecode
  apply polyTime_wordCheckCandidates_captured hfn hdimension himage
  have hmc : ComputableInPolyTime
      (fun a => maskCount (dimension a) (precision degree (dimension a))) input encUnary :=
    polyTime_maskCount hdimension (polyTime_precision hdimension degree)
  exact polyTime_wordCandidates hpredictor hdimension
    (ComputableInPolyTime.bitsRowsWithInput hmc hdimension hmasks)
    (polyTime_enumList_maskCount hdimension degree)

/-- `HashPair.wordInverter` is strict PPT with a captured function `fn`. -/
theorem isPPTOn_wordInverter_captured {α : Type} {input : α ↪ List Bool}
    {fn : α → List Bool → List Bool}
    {evaluate : α → (ℕ × List Bool) → List Bool → Bool}
    {parameter : α → ℕ} {image : α → List Bool}
    (hfn : ComputableInPolyTime (fun p : α × List Bool => fn p.1 p.2)
      (encPair input encBits) encBits)
    (hevaluate : ComputableInPolyTime (fun ((a, obs), tape) => evaluate a obs tape)
      (encPair (encPair input (encPair encUnary encBits)) encBits) encBool)
    (hparameter : ComputableInPolyTime parameter input encUnary)
    (himage : ComputableInPolyTime image input encBits) (c d degree : ℕ) :
    IsPPTOn input encBits
      (fun a => HashPair.wordInverter (fn a) (evaluate a) c d degree (parameter a) (image a)) := by
  let e₅ := encPair (encPair (encPair (encPair (encPair input encBits) encUnary) encBits) encBits)
    encBits
  have hinput : ComputableInPolyTime
      (fun q : ((((α × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.1.1)
      e₅ input := by fun_prop
  have hevaluate' : ComputableInPolyTime
      (fun ((p, obs), tape) => evaluate p.1.1.1.1.1.1 obs tape :
        ((((((((α × List Bool) × ℕ) × List Bool) × List Bool) × List Bool) × List Bool) ×
          (ℕ × List Bool)) × List Bool) → Bool)
      (encPair (encPair (encPair e₅ encBits) (encPair encUnary encBits)) encBits) encBool :=
    hevaluate.comp (show ComputableInPolyTime
      (fun ((p, obs), tape) => ((p.1.1.1.1.1.1, obs), tape) :
        ((((((((α × List Bool) × ℕ) × List Bool) × List Bool) × List Bool) × List Bool) ×
          (ℕ × List Bool)) × List Bool) → (α × (ℕ × List Bool)) × List Bool)
      (encPair (encPair (encPair e₅ encBits) (encPair encUnary encBits)) encBits)
      (encPair (encPair input (encPair encUnary encBits)) encBits) by fun_prop)
  have hpredictor : ComputableInPolyTime
      (fun p : (((((α × List Bool) × ℕ) × List Bool) × List Bool) × List Bool) × List Bool =>
        HashPair.predictWithCoins (evaluate p.1.1.1.1.1.1) (parameter p.1.1.1.1.1.1)
          (image p.1.1.1.1.1.1) p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.1.1.1.1.2 p.2)
      (encPair e₅ encBits) encBool :=
    HashPair.computableInPolyTime_predictWithCoins hevaluate' (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hfn' : ComputableInPolyTime
      (fun p : (((((α × List Bool) × ℕ) × List Bool) × List Bool) × List Bool) × List Bool =>
        fn p.1.1.1.1.1.1 p.2)
      (encPair e₅ encBits) encBits :=
    hfn.comp ((hinput.comp (.fst e₅ encBits)).prod (.snd e₅ encBits))
  exact IsPPTOn.bind_with (left := encBits)
    (isPPTOn_sampleList.preprocess
      (HashPair.computableInPolyTime_coinBudget c d hparameter (by fun_prop))) <|
    IsPPTOn.bind_with (left := encUnary) (isPPTOn_sampleDyadicIndex (by fun_prop)) <|
    IsPPTOn.bind_with (left := encBits) (isPPTOn_sampleList.preprocess (by fun_prop)) <|
    IsPPTOn.bind_with (left := encBits) (isPPTOn_sampleList.preprocess (by fun_prop)) <|
    IsPPTOn.bind_with (left := encBits) (isPPTOn_sampleList.preprocess (by fun_prop))
      (polyTime_wordDecode_captured degree hfn' hpredictor (hparameter.comp hinput)
        (himage.comp hinput) (.snd _ _)).isPPTOn

end Papers.lipics_itcs_2021_29
