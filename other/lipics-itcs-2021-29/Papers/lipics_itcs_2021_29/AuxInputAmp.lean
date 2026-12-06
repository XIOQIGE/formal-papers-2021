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

public import Papers.lipics_itcs_2021_29.Defs
public import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PolyTime

/-!
# Auxiliary-Input Yao Hardness Amplification

Given an auxiliary-input function `f` and a positive polynomial `p`, this module constructs the
parallel direct-product auxiliary-input function `ampEval f p` and proves the auxiliary-input
analog of Yao's weak-to-strong amplification reduction: any uniform PPT inverter that succeeds on
`ampEval f p` with probability exceeding `1 / qB(|z|)` for all sufficiently long `z` yields a
uniform PPT inverter that `(1 - 1 / p)`-inverts `f` on every auxiliary input `z`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Crypto Cslib.Crypto.OneWayAmplification Cslib.Probability Cslib.BitString
open Turing.MultiTapeTM
open scoped NNReal BigOperators

/-! ### Padded base function and parallel direct-product parameters -/

/-- Padded input width `f.inputLen k + 1` (always at least `1`). -/
@[expose] def padInLen (f : AuxInputFunction) (k : ℕ) : ℕ :=
  f.inputLen k + 1

/-- Padded evaluation of `f` reading the first `f.inputLen |z|` bits of `x`. -/
@[expose] def padEval (f : AuxInputFunction) (z x : List Bool) : List Bool :=
  f.eval z (BitString.listRow (f.inputLen z.length) 0 x)

/-- Number of parallel blocks `2 * p(f.inputLen k) * (k + 1)`. -/
@[expose] def ampBlocks (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  2 * p.eval (f.inputLen k) * (k + 1)

theorem ampBlocks_eq (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :
    ampBlocks f p k = 2 * p.eval (f.inputLen k) * (k + 1) := rfl

/-- Total input length of the parallel direct product. -/
@[expose] def ampInLen (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  ampBlocks f p k * padInLen f k

/-- Total output length of the parallel direct product. -/
@[expose] def ampOutLen (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  ampBlocks f p k * f.outputLen k

/-- Parallel direct-product evaluation `ampEval f p z X`. -/
@[expose] def ampEval (f : AuxInputFunction) (p : Polynomial ℕ) (z X : List Bool) : List Bool :=
  parallelCore (ampBlocks f p) (padInLen f) (padEval f z) z.length X

theorem length_padEval (f : AuxInputFunction) (z x : List Bool) :
    (padEval f z x).length = f.outputLen z.length :=
  f.length_eval z _ (BitString.length_listRow ..)

theorem length_ampEval (f : AuxInputFunction) (p : Polynomial ℕ) (z X : List Bool) :
    (ampEval f p z X).length = ampOutLen f p z.length := by
  simp [ampEval, ampOutLen, parallelCore, List.length_flatMap, length_padEval]

theorem padInLen_pos (f : AuxInputFunction) (k : ℕ) : 0 < padInLen f k :=
  Nat.succ_pos _

theorem ampBlocks_pos (f : AuxInputFunction) {p : Polynomial ℕ} (hp : ∀ n, 0 < p.eval n) (k : ℕ) :
    0 < ampBlocks f p k :=
  Nat.mul_pos (Nat.mul_pos (by decide) (hp _)) (Nat.succ_pos k)

theorem succ_le_ampInLen (f : AuxInputFunction) {p : Polynomial ℕ} (hp : ∀ n, 0 < p.eval n)
    (k : ℕ) : k + 1 ≤ ampInLen f p k := by
  have h1 : 1 ≤ 2 * p.eval (f.inputLen k) := by have := hp (f.inputLen k); omega
  have h2 : 1 ≤ padInLen f k := padInLen_pos f k
  have h3 : k + 1 ≤ ampBlocks f p k := by
    unfold ampBlocks
    exact Nat.le_mul_of_pos_left (k + 1) h1
  exact h3.trans (Nat.le_mul_of_pos_right _ h2)

theorem padInLen_mono (f : AuxInputFunction) : Monotone (padInLen f) :=
  fun _ _ h => Nat.add_le_add_right (f.inputLen_mono h) 1

private theorem poly_eval_mono (p : Polynomial ℕ) : Monotone (fun n => p.eval n) := by
  intro a b hab
  dsimp only
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem ampBlocks_mono (f : AuxInputFunction) (p : Polynomial ℕ) : Monotone (ampBlocks f p) :=
  fun _ _ h => Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 (poly_eval_mono p (f.inputLen_mono h))) (Nat.add_le_add_right h 1)

theorem ampInLen_mono (f : AuxInputFunction) (p : Polynomial ℕ) : Monotone (ampInLen f p) :=
  fun _ _ h => Nat.mul_le_mul (ampBlocks_mono f p h) (padInLen_mono f h)

theorem ampOutLen_mono (f : AuxInputFunction) (p : Polynomial ℕ) : Monotone (ampOutLen f p) :=
  fun _ _ h => Nat.mul_le_mul (ampBlocks_mono f p h) (f.outputLen_mono h)

theorem polyTime_poly_eval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n => p.eval n) encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simpa [Polynomial.eval_add] using ih₁.unary_add' ih₂
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using
      (ComputableInPolyTime.const a).unary_mul' (ComputableInPolyTime.unary_pow n)

theorem isPolyTime_padInLen (f : AuxInputFunction) :
    ComputableInPolyTime (padInLen f) encUnary encUnary :=
  f.inputLen_poly.unary_add' (.const 1)

theorem isPolyTime_ampBlocks (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (ampBlocks f p) encUnary encUnary :=
  ((ComputableInPolyTime.const 2).unary_mul'
    ((polyTime_poly_eval p).comp f.inputLen_poly)).unary_mul'
    (ComputableInPolyTime.id'.unary_add' (.const 1))

theorem isPolyTime_ampInLen (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (ampInLen f p) encUnary encUnary :=
  (isPolyTime_ampBlocks f p).unary_mul' (isPolyTime_padInLen f)

theorem isPolyTime_ampOutLen (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (ampOutLen f p) encUnary encUnary :=
  (isPolyTime_ampBlocks f p).unary_mul' f.outputLen_poly

private theorem isPolyTime_bitsLen :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.encoding_length encBits

theorem isPolyTime_padEval (f : AuxInputFunction) :
    ComputableInPolyTime (fun q : List Bool × List Bool => padEval f q.1 q.2)
      (encPair encBits encBits) encBits := by
  unfold padEval
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hlen : ComputableInPolyTime (fun q : List Bool × List Bool => f.inputLen q.1.length)
      (encPair encBits encBits) encUnary :=
    f.inputLen_poly.comp (isPolyTime_bitsLen.comp h1)
  exact f.polyTime.comp (h1.prod (ComputableInPolyTime.bitsRowWithInput hlen (.const 0) h2))

theorem isPolyTime_ampEval (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (fun q : List Bool × List Bool => ampEval f p q.1 q.2)
      (encPair encBits encBits) encBits := by
  unfold ampEval parallelCore
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hk : ComputableInPolyTime (fun q : List Bool × List Bool => ampBlocks f p q.1.length)
      (encPair encBits encBits) encUnary :=
    (isPolyTime_ampBlocks f p).comp (isPolyTime_bitsLen.comp h1)
  have hw : ComputableInPolyTime (fun q : List Bool × List Bool => padInLen f q.1.length)
      (encPair encBits encBits) encUnary :=
    (isPolyTime_padInLen f).comp (isPolyTime_bitsLen.comp h1)
  have hlist : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        (List.range (ampBlocks f p q.1.length)).map
          (fun j => padEval f q.1 (BitString.listRow (padInLen f q.1.length) j q.2)))
      (encPair encBits encBits) (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hk)
    have hfst := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
    have hsnd := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
    exact (isPolyTime_padEval f).comp
      ((h1.comp hfst).prod
        (ComputableInPolyTime.bitsRowWithInput (hw.comp hfst) hsnd (h2.comp hfst)))
  exact (ComputableInPolyTime.bitsFlatten hlist).of_enc_eq fun q => by
    simp only [encBits_apply]
    induction List.range (ampBlocks f p q.1.length) with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]

/-! ### Finite-prefix lookup table patching -/

private noncomputable def smallZTable (f : AuxInputFunction) (K : ℕ) :
    List ((List Bool × List Bool) × List Bool) :=
  (List.range K).flatMap fun k =>
    (BitString.enumList k).flatMap fun z =>
      (BitString.enumList (f.inputLen k)).map fun x => ((z, f.eval z x), x)

private theorem mem_enumList_iff' {k : ℕ} {w : List Bool} :
    w ∈ BitString.enumList k ↔ w.length = k := by
  unfold BitString.enumList
  rw [List.mem_map]
  constructor
  · rintro ⟨b, _, rfl⟩; exact List.length_ofFn
  · intro hw
    exact ⟨BitString.ofList k w, BitString.mem_enum k _, BitString.ofFn_ofList hw⟩

private theorem mem_smallZTable (f : AuxInputFunction) {K : ℕ} {z x : List Bool}
    (hz : z.length < K) (hx : x.length = f.inputLen z.length) :
    ((z, f.eval z x), x) ∈ smallZTable f K := by
  unfold smallZTable
  rw [List.mem_flatMap]
  refine ⟨z.length, List.mem_range.mpr hz, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨z, mem_enumList_iff'.mpr rfl, ?_⟩
  rw [List.mem_map]
  exact ⟨x, mem_enumList_iff'.mpr hx, rfl⟩

private theorem smallZTable_sound (f : AuxInputFunction) {K : ℕ}
    {e : (List Bool × List Bool) × List Bool} (he : e ∈ smallZTable f K) :
    e.2.length = f.inputLen e.1.1.length ∧ f.eval e.1.1 e.2 = e.1.2 := by
  unfold smallZTable at he
  rw [List.mem_flatMap] at he
  obtain ⟨k, _, he⟩ := he
  rw [List.mem_flatMap] at he
  obtain ⟨z, hz, he⟩ := he
  rw [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  have hzk : z.length = k := mem_enumList_iff'.mp hz
  have hxk : x.length = f.inputLen k := mem_enumList_iff'.mp hx
  exact ⟨by rw [hzk]; exact hxk, rfl⟩

private noncomputable def lookupSmallZ (f : AuxInputFunction) (K : ℕ)
    (q : List Bool × List Bool) : List Bool :=
  (((smallZTable f K).find? (fun e => e.1 == q)).getD (([], []), [])).2

private theorem isPolyTime_lookupSmallZ (f : AuxInputFunction) (K : ℕ) :
    ComputableInPolyTime (lookupSmallZ f K) (encPair encBits encBits) encBits := by
  let encE := encPair (encPair encBits encBits) encBits
  have htable : ComputableInPolyTime (fun _ : List Bool × List Bool => smallZTable f K)
      (encPair encBits encBits) (encList encE) :=
    ComputableInPolyTime.const (smallZTable f K)
  have hpred : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ((List Bool × List Bool) × List Bool) =>
        p.2.1 == p.1)
      (encPair (encPair encBits encBits) encE) encBool := by
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encE
    have hp2 := ComputableInPolyTime.snd (encPair encBits encBits) encE
    exact (hp2.fst').beq hp1
  have hfind : ComputableInPolyTime
      (fun q : List Bool × List Bool => (smallZTable f K).find? (fun e => e.1 == q))
      (encPair encBits encBits) (encOption encE) :=
    ComputableInPolyTime.findWithInput htable hpred
  have hgetD := ComputableInPolyTime.optionGetDWithInput hfind
    (ComputableInPolyTime.const (encIn := encPair encBits encBits) (encOut := encE) (([], []), []))
  exact (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hgetD

/-- Patch a uniform PPT inverter `A_large` that `(1 - 1/p)`-inverts `f` on all `|z| ≥ K` into one
that `(1 - 1/p)`-inverts `f` on all auxiliary inputs `z`. -/
theorem patch_small_auxInputs (f : AuxInputFunction) (p : Polynomial ℕ)
    (A_large : List Bool × List Bool → ProbComp (List Bool))
    (hA : IsPPTOn (encPair encBits encBits) encBits A_large) (K : ℕ)
    (hInv : ∀ z : List Bool, K ≤ z.length →
      1 - 1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ) ≤
        invertSuccessProb (f.eval z) (f.inputLen z.length)
          (fun y => ProbComp.eval (A_large (z, y)))) :
    ∃ A : List Bool × List Bool → ProbComp (List Bool),
      IsPPTOn (encPair encBits encBits) encBits A ∧
      InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) (fun q => ProbComp.eval (A q)) := by
  let A : List Bool × List Bool → ProbComp (List Bool) := fun q =>
    if q.1.length < K then pure (lookupSmallZ f K q) else A_large q
  have hcond : ComputableInPolyTime (fun q : List Bool × List Bool => decide (q.1.length < K))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_lt'
      (isPolyTime_bitsLen.comp (ComputableInPolyTime.fst encBits encBits))
      (.const K)
  have hPPT : IsPPTOn (encPair encBits encBits) encBits A := by
    refine IsPPTOn.ite hcond (isPolyTime_lookupSmallZ f K).isPPTOn hA |>.congr fun q => ?_
    by_cases hq : q.1.length < K <;> simp [A, hq]
  refine ⟨A, hPPT, fun z => ?_⟩
  by_cases hz : z.length < K
  · have hprob1 : invertSuccessProb (f.eval z) (f.inputLen z.length)
        (fun y => ProbComp.eval (A (z, y))) = 1 := by
      rw [invertSuccessProb_eq]
      have hbind : ((BitString.uniformList (f.inputLen z.length)).bind fun x =>
          (ProbComp.eval (A (z, f.eval z x))).map fun x' =>
            decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x)) =
          PMF.pure true := by
        rw [← PMF.bind_const (BitString.uniformList (f.inputLen z.length)) (PMF.pure true)]
        refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
        have hxlen : x.length = f.inputLen z.length :=
          BitString.length_of_mem_support_uniformList hx
        simp only [A, hz, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
        have hex : ∃ e ∈ smallZTable f K, (e.1 == (z, f.eval z x)) = true :=
          ⟨((z, f.eval z x), x), mem_smallZTable f hz hxlen, beq_self_eq_true _⟩
        obtain ⟨e, he_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have he_mem : e ∈ smallZTable f K := List.mem_of_find?_eq_some he_find
        have he_beq := List.find?_some he_find
        have he_eq : e.1 = (z, f.eval z x) := beq_iff_eq.mp he_beq
        obtain ⟨hl, hf⟩ := smallZTable_sound f he_mem
        rw [he_eq] at hl hf
        simp [lookupSmallZ, he_find, hl, hf]
      rw [hbind, PMF.pure_apply_self, ENNReal.toReal_one]
    rw [hprob1]
    have hnonneg : (0 : ℝ) ≤ 1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ) := by positivity
    linarith
  · have hge : K ≤ z.length := Nat.le_of_not_lt hz
    have heq : (fun y => ProbComp.eval (A (z, y))) = fun y => ProbComp.eval (A_large (z, y)) := by
      ext y; simp [A, hz]
    rw [heq]
    exact hInv z hge

/-! ### Auxiliary-input planted-slot inverter and Yao reduction -/

private theorem inv_two_mul_le_one {m : ℕ} (hm : 0 < m) : 1 / (2 * (m : ℝ)) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem pow_one_sub_inv_two_mul_le {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (1 - 1 / (2 * (q : ℝ))) ^ (2 * q * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα1 : 1 / (2 * (q : ℝ)) ≤ 1 := inv_two_mul_le_one hq
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (2 * q) ≤ 1 / 2 :=
    one_sub_pow_le_half (by positivity) hα1 (by push_cast; field_simp; rfl)
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hα1) _) hbase r

private theorem pow_one_sub_le_inv_two_mul {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 - 1 / (2 * (m : ℝ))) ^ (4 * q * m) ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (inv_two_mul_le_one hm)
    (4 * q * m)
  have hmul : ((4 * q * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 2 * (q : ℝ) := by
    push_cast; field_simp; ring
  rw [hmul] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one))

private theorem ai_amplification_real_bound {k q pVal : ℕ} (hq : 0 < q) (hp : 0 < pVal)
    {famProb invProb gProb : ENNReal} (hinv_top : invProb ≠ ⊤) (hg_top : gProb ≠ ⊤)
    (hpar : famProb ≤ gProb ^ (2 * q * (k + 1)) +
      (2 * q * (k + 1) : ℕ) * ENNReal.ofReal (1 / (2 * ((2 * q * (k + 1) * pVal : ℕ) : ℝ))))
    (hgood : gProb ≤ invProb +
      (1 - ENNReal.ofReal (1 / (2 * ((2 * q * (k + 1) * pVal : ℕ) : ℝ)))) ^
        (4 * q * (2 * q * (k + 1) * pVal)))
    (hweak : invProb.toReal < 1 - 1 / (q : ℝ))
    (hgeom : ((1 / 2 : ℝ) ^ k) ≤ 1 / (pVal : ℝ)) :
    famProb.toReal ≤ 1 / (pVal : ℝ) := by
  let blk : ℕ := 2 * q * (k + 1)
  let m_kp : ℕ := blk * pVal
  have hblk_pos : 0 < blk := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos k)
  have hm_pos : 0 < m_kp := Nat.mul_pos hblk_pos hp
  let θ : ℝ := 1 / (2 * (m_kp : ℝ))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := inv_two_mul_le_one hm_pos
  let c : ENNReal := ENNReal.ofReal θ
  have h1mc_top : (1 - c) ^ (4 * q * m_kp) ≠ ⊤ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hgood_real : gProb.toReal ≤ invProb.toReal + (1 - θ) ^ (4 * q * m_kp) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinv_top, h1mc_top⟩) hgood
    rwa [ENNReal.toReal_add hinv_top h1mc_top, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hθ_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_le_one)] at hle
  have ht_pow : (1 - θ) ^ (4 * q * m_kp) ≤ 1 / (2 * (q : ℝ)) :=
    pow_one_sub_le_inv_two_mul hq hm_pos
  have hgood_lt : gProb.toReal ≤ 1 - 1 / (2 * (q : ℝ)) :=
    hgood_real.trans ((add_le_add hweak.le ht_pow).trans_eq (by ring))
  have hgood_pow_le : gProb.toReal ^ blk ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hgood_lt blk).trans
      (pow_one_sub_inv_two_mul_le hq (k + 1))
  have hk_top : (blk : ENNReal) * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top blk) ENNReal.ofReal_ne_top
  have hg_pow_top : gProb ^ blk ≠ ⊤ := ENNReal.pow_ne_top hg_top
  have hpar_real : famProb.toReal ≤ gProb.toReal ^ blk + (blk : ℝ) * θ := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_pow_top, hk_top⟩) hpar
    rwa [ENNReal.toReal_add hg_pow_top hk_top, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hθ_nonneg] at hle
  have hk_θ : (blk : ℝ) * θ = 1 / (2 * (pVal : ℝ)) := by
    have hblkR : (blk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hblk_pos.ne'
    dsimp [θ, m_kp]; push_cast; field_simp
  have hgeom_w : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / (2 * (pVal : ℝ)) := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hgeom (by norm_num)).trans_eq (by ring)
  exact hpar_real.trans ((add_le_add (hgood_pow_le.trans hgeom_w) hk_θ.le).trans_eq (by ring))

private def aiPickPreimage (g : List Bool → List Bool) (y : List Bool) :
    List (List Bool) → List Bool
  | [] => []
  | c :: cs => if g c == y then c else aiPickPreimage g y cs

private theorem eval_aiPickPreimage_of_mem {g : List Bool → List Bool} {y : List Bool}
    {cs : List (List Bool)} {c : List Bool} (hc : c ∈ cs) (hgc : g c = y) :
    g (aiPickPreimage g y cs) = y := by
  induction cs with
  | nil => cases hc
  | cons a rest ih =>
    simp only [aiPickPreimage]
    by_cases ha : g a == y
    · simpa [ha] using beq_iff_eq.mp ha
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact absurd (beq_iff_eq.mpr hgc) ha
      · exact ih hmem

private theorem aiPickPreimage_eq_findD (g : List Bool → List Bool) (y : List Bool)
    (cs : List (List Bool)) :
    aiPickPreimage g y cs = (cs.find? (fun c => g c == y)).getD [] := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    simp only [aiPickPreimage, List.find?_cons]
    cases h : (g a == y) <;> simp [ih]

private def aiSlotCand (f : AuxInputFunction) (p : Polynomial ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z y seed : List Bool) (j : ℕ) : List Bool :=
  let m := ampInLen f p z.length
  let Z := seed.take m
  let coins := seed.drop m
  let Y := plantedImage (ampBlocks f p) (padInLen f) (padEval f z) z.length j y Z
  BitString.listRow (padInLen f z.length) j (evalB (z, Y) coins)

private def aiMegaTrial (f : AuxInputFunction) (p : Polynomial ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z y seed : List Bool) : List Bool :=
  aiPickPreimage (padEval f z) y
    ((List.range (ampBlocks f p z.length)).map (aiSlotCand f p evalB z y seed))

private def aiRunTrials (f : AuxInputFunction) (p : Polynomial ℕ) (t seedLen : ℕ → ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z y allSeeds : List Bool) : List Bool :=
  aiPickPreimage (padEval f z) y
    ((List.range (t z.length)).map fun r =>
      aiMegaTrial f p evalB z y (BitString.listRow (seedLen z.length) r allSeeds))

private theorem eval_aiMegaTrial_of_slotCand {f : AuxInputFunction} {p : Polynomial ℕ}
    {evalB : (List Bool × List Bool) → List Bool → List Bool}
    {z y seed : List Bool} {j : ℕ} (hj : j < ampBlocks f p z.length)
    (h : padEval f z (aiSlotCand f p evalB z y seed j) = y) :
    padEval f z (aiMegaTrial f p evalB z y seed) = y :=
  eval_aiPickPreimage_of_mem (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) h

private theorem aiRunTrials_fail_imp_all_fail {f : AuxInputFunction} {p : Polynomial ℕ}
    {t seedLen : ℕ → ℕ} {evalB : (List Bool × List Bool) → List Bool → List Bool}
    {z y allSeeds : List Bool}
    (hfail : (padEval f z (aiRunTrials f p t seedLen evalB z y allSeeds) == y) = false) :
    (List.range (t z.length)).all (fun r =>
      !(padEval f z (aiMegaTrial f p evalB z y
        (BitString.listRow (seedLen z.length) r allSeeds)) == y)) = true := by
  rw [List.all_eq_true]
  intro r hr
  by_contra hne
  have htrue : (padEval f z (aiMegaTrial f p evalB z y
      (BitString.listRow (seedLen z.length) r allSeeds)) == y) = true := by
    cases h : (padEval f z (aiMegaTrial f p evalB z y
      (BitString.listRow (seedLen z.length) r allSeeds)) == y)
    · exfalso; exact hne (by simp [h])
    · rfl
  have hhit : padEval f z (aiRunTrials f p t seedLen evalB z y allSeeds) = y :=
    eval_aiPickPreimage_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩) (beq_iff_eq.mp htrue)
  rw [beq_iff_eq.mpr hhit] at hfail
  exact (by decide : (true : Bool) ≠ false) hfail

private theorem computable_aiPickPreimage {α : Type} {input : α ↪ List Bool}
    (f : AuxInputFunction) {z y : α → List Bool} {cs : α → List (List Bool)}
    (hz : ComputableInPolyTime z input encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hcs : ComputableInPolyTime cs input (encList encBits)) :
    ComputableInPolyTime (fun a => aiPickPreimage (padEval f (z a)) (y a) (cs a))
      input encBits := by
  have hpred : ComputableInPolyTime (fun p : α × List Bool => padEval f (z p.1) p.2 == y p.1)
      (encPair input encBits) encBool := by
    have hp1 := ComputableInPolyTime.fst input encBits
    have hp2 := ComputableInPolyTime.snd input encBits
    exact ((isPolyTime_padEval f).comp ((hz.comp hp1).prod hp2)).beq (hy.comp hp1)
  have hfind := ComputableInPolyTime.findWithInput (test := fun a c => padEval f (z a) c == y a)
    hcs hpred
  have hgetD := ComputableInPolyTime.optionGetDWithInput hfind
    (ComputableInPolyTime.const (encIn := input) (encOut := encBits) ([] : List Bool))
  exact hgetD.of_enc_eq fun a => by
    simp only [aiPickPreimage_eq_findD]

private theorem computable_aiPlantedImage {α : Type} {input : α ↪ List Bool}
    (f : AuxInputFunction) (p : Polynomial ℕ)
    {z y Z : α → List Bool} {j : α → ℕ}
    (hz : ComputableInPolyTime z input encBits)
    (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hZ : ComputableInPolyTime Z input encBits) :
    ComputableInPolyTime
      (fun a => plantedImage (ampBlocks f p) (padInLen f) (padEval f (z a))
        (z a).length (j a) (y a) (Z a)) input encBits := by
  unfold plantedImage
  have hlen : ComputableInPolyTime (fun a => (z a).length) input encUnary :=
    isPolyTime_bitsLen.comp hz
  have hblk := (isPolyTime_ampBlocks f p).comp hlen
  have hw := (isPolyTime_padInLen f).comp hlen
  have hlist : ComputableInPolyTime
      (fun a => (List.range (ampBlocks f p (z a).length)).map fun i =>
        if i = j a then y a else
          padEval f (z a) (BitString.listRow (padInLen f (z a).length) i (Z a)))
      input (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hblk)
    have hfst := ComputableInPolyTime.fst input encUnary
    have hsnd := ComputableInPolyTime.snd input encUnary
    exact ComputableInPolyTime.ite_decide
      (hsnd.decide_eq' (hj.comp hfst))
      (hy.comp hfst)
      ((isPolyTime_padEval f).comp ((hz.comp hfst).prod
        (ComputableInPolyTime.bitsRowWithInput (hw.comp hfst) hsnd (hZ.comp hfst))))
  exact (ComputableInPolyTime.bitsFlatten hlist).of_enc_eq fun a => by
    simp only [encBits_apply]
    induction List.range (ampBlocks f p (z a).length) with
    | nil => rfl
    | cons x l ih => simp [List.flatMap_cons, ih]

private theorem computable_aiSlotCand {α : Type} {input : α ↪ List Bool}
    (f : AuxInputFunction) (p : Polynomial ℕ)
    {evalB : (List Bool × List Bool) → List Bool → List Bool}
    (hevalB : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => evalB q.1 q.2)
      (encPair (encPair encBits encBits) encBits) encBits)
    {z y seed : α → List Bool} {j : α → ℕ}
    (hz : ComputableInPolyTime z input encBits)
    (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => aiSlotCand f p evalB (z a) (y a) (seed a) (j a))
      input encBits := by
  unfold aiSlotCand
  have hlen := isPolyTime_bitsLen.comp hz
  have hm := (isPolyTime_ampInLen f p).comp hlen
  have hw := (isPolyTime_padInLen f).comp hlen
  have hZ := ComputableInPolyTime.bitsTakeWithInput hseed hm
  have hcoins := ComputableInPolyTime.bitsDropWithInput hseed hm
  have hY := computable_aiPlantedImage f p hz hj hy hZ
  have hout := hevalB.comp ((hz.prod hY).prod hcoins)
  exact ComputableInPolyTime.bitsRowWithInput hw hj hout

private theorem computable_aiMegaTrial {α : Type} {input : α ↪ List Bool}
    (f : AuxInputFunction) (p : Polynomial ℕ)
    {evalB : (List Bool × List Bool) → List Bool → List Bool}
    (hevalB : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => evalB q.1 q.2)
      (encPair (encPair encBits encBits) encBits) encBits)
    {z y seed : α → List Bool}
    (hz : ComputableInPolyTime z input encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => aiMegaTrial f p evalB (z a) (y a) (seed a)) input encBits := by
  unfold aiMegaTrial
  apply computable_aiPickPreimage f hz hy
  have hblk := (isPolyTime_ampBlocks f p).comp (isPolyTime_bitsLen.comp hz)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hblk)
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  exact computable_aiSlotCand f p hevalB (hz.comp hfst) hsnd (hy.comp hfst) (hseed.comp hfst)

private theorem computable_aiRunTrials {α : Type} {input : α ↪ List Bool}
    (f : AuxInputFunction) (p : Polynomial ℕ) {t seedLen : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hseedLen : ComputableInPolyTime seedLen encUnary encUnary)
    {evalB : (List Bool × List Bool) → List Bool → List Bool}
    (hevalB : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => evalB q.1 q.2)
      (encPair (encPair encBits encBits) encBits) encBits)
    {z y allSeeds : α → List Bool}
    (hz : ComputableInPolyTime z input encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hallSeeds : ComputableInPolyTime allSeeds input encBits) :
    ComputableInPolyTime (fun a => aiRunTrials f p t seedLen evalB (z a) (y a) (allSeeds a))
      input encBits := by
  unfold aiRunTrials
  apply computable_aiPickPreimage f hz hy
  have hlen := isPolyTime_bitsLen.comp hz
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (ht.comp hlen))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.bitsRowWithInput
    ((hseedLen.comp hlen).comp hfst) hsnd (hallSeeds.comp hfst)
  exact computable_aiMegaTrial f p hevalB (hz.comp hfst) (hy.comp hfst) hrow

/-! ### Quantitative probability bounds for a fixed auxiliary input `z` -/

private theorem aiSlot_event_eq_planted (f : AuxInputFunction) (p : Polynomial ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z : List Bool) (B : ℕ) (good : List Bool → Bool) {j : ℕ} (hj : j < ampBlocks f p z.length) :
    (((BitString.uniformList (ampInLen f p z.length)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        !good (BitString.listRow (padInLen f z.length) j X) &&
          (padEval f z (BitString.listRow (padInLen f z.length) j
              (evalB (z, ampEval f p z X) coins)) ==
            padEval f z (BitString.listRow (padInLen f z.length) j X))))) true) =
    (((BitString.uniformList (padInLen f z.length)).bind (fun x =>
      (BitString.uniformList (ampInLen f p z.length + B)).map (fun seed =>
        !good x && (padEval f z (aiSlotCand f p evalB z (padEval f z x) seed j) ==
          padEval f z x)))) true) := by
  congr 1
  unfold ampInLen ampEval
  conv_lhs =>
    rw [← BitString.uniformList_replaceRow (padInLen f z.length) (ampBlocks f p z.length) ⟨j, hj⟩,
      PMF.bind_bind]
  apply PMF.bind_congr_on_support
  intro x hx
  have hx_len : x.length = padInLen f z.length := BitString.length_of_mem_support_uniformList hx
  rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.map]
  rw [← BitString.uniformList_bind_split (ampBlocks f p z.length * padInLen f z.length) B]
  simp only [BitString.listRow_replaceRow hx_len _ hj, ↓reduceIte,
    parallelCore_replaceRow (padEval f z) z.length j hx_len, aiSlotCand, ampInLen]

private noncomputable def aiGoodInput (f : AuxInputFunction) (p : Polynomial ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z : List Bool) (seedLen : ℕ) (c : ENNReal) (x : List Bool) : Bool := by
  classical
  exact decide (∃ j < ampBlocks f p z.length, c ≤
    ((BitString.uniformList seedLen).map (fun seed =>
      padEval f z (aiSlotCand f p evalB z (padEval f z x) seed j) == padEval f z x)) true)

private theorem aiAmp_inversion_le (f : AuxInputFunction) (p : Polynomial ℕ)
    (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z : List Bool) (B : ℕ) (c : ENNReal) :
    let good := aiGoodInput f p evalB z (ampInLen f p z.length + B) c
    (((BitString.uniformList (ampInLen f p z.length)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        ampEval f p z (evalB (z, ampEval f p z X) coins) == ampEval f p z X))) true) ≤
      (((BitString.uniformList (padInLen f z.length)).map good) true) ^ (ampBlocks f p z.length) +
        (ampBlocks f p z.length : ENNReal) * c := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (ampInLen f p z.length)).bind (fun X =>
      (BitString.uniformList B).map (fun coins => (X, coins)))
  let E (q : List Bool × List Bool) : Bool :=
    ampEval f p z (evalB (z, ampEval f p z q.1) q.2) == ampEval f p z q.1
  let E₀ (q : List Bool × List Bool) : Bool :=
    (List.range (ampBlocks f p z.length)).all (fun j =>
      good (BitString.listRow (padInLen f z.length) j q.1))
  let F (j : ℕ) (q : List Bool × List Bool) : Bool :=
    !good (BitString.listRow (padInLen f z.length) j q.1) &&
      (padEval f z (BitString.listRow (padInLen f z.length) j
          (evalB (z, ampEval f p z q.1) q.2)) ==
        padEval f z (BitString.listRow (padInLen f z.length) j q.1))
  have hjoint_map (G : List Bool × List Bool → Bool) :
      (joint.map G) true =
        ((BitString.uniformList (ampInLen f p z.length)).bind (fun X =>
          (BitString.uniformList B).map (fun coins => G (X, coins)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ q ∈ joint.support, E q = true →
      E₀ q = true ∨ ((List.range (ampBlocks f p z.length)).any (fun j => F j q)) = true := by
    rintro ⟨X, coins⟩ _ hE
    by_cases h0 : E₀ (X, coins) = true
    · exact Or.inl h0
    · right
      obtain ⟨j, hj_mem, hj_bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr h0)
      rw [List.any_eq_true]
      refine ⟨j, hj_mem, ?_⟩
      have hrow_eq := parallelCore_eq_imp_row_eq (outLen := fun _ => f.outputLen z.length)
        (fun x => length_padEval f z x) (beq_iff_eq.mp hE) (List.mem_range.mp hj_mem)
      simp [F, Bool.eq_false_iff.mpr hj_bad, hrow_eq]
  have hle1 : (joint.map E) true ≤
      (joint.map E₀) true + ∑ j ∈ Finset.range (ampBlocks f p z.length), (joint.map (F j)) true :=
    (PMF.map_true_le_add joint hsplit).trans
      (add_le_add_right (PMF.map_any_range_true_le_sum joint (ampBlocks f p z.length) F) _)
  have hE0_eq : (joint.map E₀) true =
      (((BitString.uniformList (padInLen f z.length)).map good) true) ^
        (ampBlocks f p z.length) := by
    rw [hjoint_map E₀]
    have hbind : ((BitString.uniformList (ampInLen f p z.length)).bind (fun X =>
        (BitString.uniformList B).map (fun coins => E₀ (X, coins)))) =
      (BitString.uniformList (ampInLen f p z.length)).map (fun X =>
        (List.range (ampBlocks f p z.length)).all
          (fun j => good (BitString.listRow (padInLen f z.length) j X))) := by
      simp only [E₀, PMF.map, Function.comp_def, PMF.bind_const]
    rw [hbind]; exact BitString.uniformList_all_listRow_true ..
  have hF_le : ∀ j ∈ Finset.range (ampBlocks f p z.length), (joint.map (F j)) true ≤ c := by
    intro j hj
    have hj_lt : j < ampBlocks f p z.length := Finset.mem_range.mp hj
    rw [hjoint_map (F j), aiSlot_event_eq_planted f p evalB z B good hj_lt]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · simp [hgx]
    · have hgf : good x = false := Bool.eq_false_iff.mpr hgx
      simpa [hgf] using le_of_not_ge fun hlt =>
        decide_eq_false_iff_not.mp hgf ⟨j, hj_lt, hlt⟩
  have hsum_le : ∑ j ∈ Finset.range (ampBlocks f p z.length), (joint.map (F j)) true ≤
      (ampBlocks f p z.length : ENNReal) * c := by
    simpa using Finset.sum_le_sum hF_le
  rw [← hjoint_map E]
  exact hle1.trans (by rw [hE0_eq]; exact add_le_add_right hsum_le _)

private theorem aiGood_prob_le_runTrials (f : AuxInputFunction) (p : Polynomial ℕ)
    (t seedLen : ℕ → ℕ) (evalB : (List Bool × List Bool) → List Bool → List Bool)
    (z : List Bool) (c : ENNReal) :
    let good := aiGoodInput f p evalB z (seedLen z.length) c
    (((BitString.uniformList (padInLen f z.length)).map good) true) ≤
      (((BitString.uniformList (padInLen f z.length)).bind (fun x =>
        (BitString.uniformList (t z.length * seedLen z.length)).map (fun allSeeds =>
          padEval f z (aiRunTrials f p t seedLen evalB z (padEval f z x) allSeeds) ==
            padEval f z x))) true) +
        (1 - c) ^ (t z.length) := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (padInLen f z.length)).bind (fun x =>
      (BitString.uniformList (t z.length * seedLen z.length)).map (fun allSeeds => (x, allSeeds)))
  let G (q : List Bool × List Bool) : Bool := good q.1
  let S (q : List Bool × List Bool) : Bool :=
    padEval f z (aiRunTrials f p t seedLen evalB z (padEval f z q.1) q.2) == padEval f z q.1
  let R (q : List Bool × List Bool) : Bool :=
    good q.1 && !(padEval f z (aiRunTrials f p t seedLen evalB z (padEval f z q.1) q.2) ==
      padEval f z q.1)
  have hjoint_map (H : List Bool × List Bool → Bool) :
      (joint.map H) true =
        ((BitString.uniformList (padInLen f z.length)).bind (fun x =>
          (BitString.uniformList (t z.length * seedLen z.length)).map
            (fun allSeeds => H (x, allSeeds)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ q ∈ joint.support, G q = true → S q = true ∨ R q = true := by
    rintro ⟨x, allSeeds⟩ _ hG
    by_cases hS : S (x, allSeeds) = true
    · exact Or.inl hS
    · exact Or.inr (by simp [G, R, S, hG, Bool.eq_false_iff.mpr hS])
  have hG_eq : (joint.map G) true =
      ((BitString.uniformList (padInLen f z.length)).map good) true := by
    rw [hjoint_map G]; simp only [G, PMF.map, Function.comp_def, PMF.bind_const]
  have hR_le : (joint.map R) true ≤ (1 - c) ^ (t z.length) := by
    rw [hjoint_map R]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · obtain ⟨j, hj_lt, hj_c⟩ := of_decide_eq_true hgx
      let succSeed (seed : List Bool) : Bool :=
        padEval f z (aiMegaTrial f p evalB z (padEval f z x) seed) == padEval f z x
      let failSeed (seed : List Bool) : Bool := !succSeed seed
      have hle_all :
          ((BitString.uniformList (t z.length * seedLen z.length)).map
              (fun allSeeds => R (x, allSeeds))) true ≤
            ((BitString.uniformList (t z.length * seedLen z.length)).map (fun allSeeds =>
              (List.range (t z.length)).all (fun r =>
                failSeed (BitString.listRow (seedLen z.length) r allSeeds)))) true := by
        refine PMF.map_true_mono _ fun allSeeds _ hR_true => ?_
        dsimp [R] at hR_true
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hR_true
        exact aiRunTrials_fail_imp_all_fail hR_true.2
      rw [BitString.uniformList_all_listRow_true] at hle_all
      refine hle_all.trans (pow_le_pow_left' ?_ (t z.length))
      have hsucc_ge : c ≤ ((BitString.uniformList (seedLen z.length)).map succSeed) true :=
        hj_c.trans (PMF.map_true_mono _ fun seed _ hs =>
          beq_iff_eq.mpr (eval_aiMegaTrial_of_slotCand hj_lt (beq_iff_eq.mp hs)))
      rw [show failSeed = fun seed => !succSeed seed from rfl, PMF.map_not_true]
      exact tsub_le_tsub_left hsucc_ge 1
    · simp [R, Bool.eq_false_iff.mpr hgx]
  have h1 := PMF.map_true_le_add joint hsplit
  rw [hG_eq, hjoint_map S] at h1
  exact h1.trans (add_le_add_right hR_le _)

private theorem exists_geom_threshold (qB : Polynomial ℕ) (hqB : ∀ n, 0 < qB.eval n) :
    ∃ K : ℕ, ∀ k ≥ K, ((1 / 2 : ℝ) ^ k) ≤ 1 / ((qB.eval k : ℕ) : ℝ) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp (polyTime_poly_eval qB).polynomiallyBounded
  have hlim : Filter.Tendsto (fun k : ℕ => ((c * (k + 1) ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ d) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa [mul_comm] using
        tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
    have hshift : Filter.Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ d) * (1 / 2 : ℝ) ^ (k + 1))
        Filter.atTop (nhds 0) := hpow.comp (Filter.tendsto_add_atTop_nat 1)
    have hscaled := hshift.const_mul (2 * (c : ℝ))
    rw [mul_zero] at hscaled
    refine hscaled.congr fun k => ?_
    push_cast; rw [pow_succ]; ring
  have hev := (tendsto_order.mp hlim).2 1 (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, fun k hk => ?_⟩
  have hqpos : (0 : ℝ) < (qB.eval k : ℕ) := Nat.cast_pos.mpr (hqB k)
  rw [le_div_iff₀ hqpos]
  have hle : ((qB.eval k : ℕ) : ℝ) ≤ ((c * (k + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcd k
  calc ((1 / 2 : ℝ) ^ k) * ((qB.eval k : ℕ) : ℝ)
      ≤ ((1 / 2 : ℝ) ^ k) * ((c * (k + 1) ^ d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((c * (k + 1) ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := mul_comm _ _
    _ ≤ 1 := (hK k hk).le

private theorem padEval_uniformList_eq_base (f : AuxInputFunction) (z : List Bool)
    (F : List Bool → PMF Bool) :
    ((BitString.uniformList (padInLen f z.length)).bind fun x => F (padEval f z x)) =
      ((BitString.uniformList (f.inputLen z.length)).bind fun x => F (f.eval z x)) := by
  unfold padInLen padEval
  rw [BitString.uniformList_add, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hxlen : x.length = f.inputLen z.length := BitString.length_of_mem_support_uniformList hx
  have hrow : ∀ r : List Bool, BitString.listRow (f.inputLen z.length) 0 (x ++ r) = x := fun r => by
    apply List.ext_getElem (by rw [BitString.length_listRow, hxlen])
    intro i hi _
    rw [BitString.length_listRow] at hi
    rw [BitString.getElem_listRow hi, Nat.zero_mul, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < x.length),
      List.getElem?_eq_getElem (by omega : i < x.length)]
    rfl
  simp only [PMF.bind_map, Function.comp_def, hrow, PMF.bind_const]

/-- **Auxiliary-input Yao amplification reduction**: if a uniform PPT inverter `B` inverts the
parallel direct product `ampEval f p` with probability strictly exceeding `1 / qB(|z|)` for all
`z` with `k₀ ≤ |z|`, then there exists a uniform PPT inverter `A` that `(1 - 1/p)`-inverts `f`
on every auxiliary input `z`. -/
theorem aiAmp_invert_to_base (f : AuxInputFunction) (p qB : Polynomial ℕ)
    (hp : ∀ n, 0 < p.eval n) (hqB : ∀ n, 0 < qB.eval n)
    (B : List Bool × List Bool → ProbComp (List Bool))
    (hB : IsPPTOn (encPair encBits encBits) encBits B) (k₀ : ℕ)
    (hInvB : ∀ z : List Bool, k₀ ≤ z.length →
      1 / ((qB.eval z.length : ℕ) : ℝ) <
        invertSuccessProb (ampEval f p z) (ampInLen f p z.length)
          (fun Y => ProbComp.eval (B (z, Y)))) :
    ∃ A : List Bool × List Bool → ProbComp (List Bool),
      IsPPTOn (encPair encBits encBits) encBits A ∧
      InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) (fun q => ProbComp.eval (A q)) := by
  classical
  obtain ⟨cB, dB, evalB, hevalB, _, hrealB⟩ := hB.exists_total_seeded_evaluator
  let coinB : ℕ → ℕ := fun k => cB * (2 * k + ampOutLen f p k + 3) ^ dB
  have hcoinB : ComputableInPolyTime coinB encUnary encUnary :=
    (ComputableInPolyTime.const cB).unary_mul'
      ((((((ComputableInPolyTime.const 2).unary_mul' .id').unary_add'
        (isPolyTime_ampOutLen f p)).unary_add' (.const 3)).trans (.unary_pow dB)))
  have hbudget : ∀ z Y : List Bool, Y.length = ampOutLen f p z.length →
      cB * ((encPair encBits encBits (z, Y)).length + 1) ^ dB ≤ coinB z.length := by
    intro z Y hY
    have hlen : (encPair encBits encBits (z, Y)).length + 1 ≤
        2 * z.length + ampOutLen f p z.length + 3 := by
      simp [encPair_apply, frame, encBits_apply, hY]; omega
    exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlen dB)
  let t : ℕ → ℕ := fun k => 4 * p.eval (f.inputLen k) * (ampBlocks f p k * qB.eval k)
  let seedLen : ℕ → ℕ := fun k => ampInLen f p k + coinB k
  have ht : ComputableInPolyTime t encUnary encUnary :=
    ((ComputableInPolyTime.const 4).unary_mul'
      ((polyTime_poly_eval p).comp f.inputLen_poly)).unary_mul'
      ((isPolyTime_ampBlocks f p).unary_mul' (polyTime_poly_eval qB))
  have hseedLen : ComputableInPolyTime seedLen encUnary encUnary :=
    (isPolyTime_ampInLen f p).unary_add' hcoinB
  let A_large : List Bool × List Bool → ProbComp (List Bool) := fun q => do
    let allSeeds ← BitString.sampleList (t q.1.length * seedLen q.1.length)
    return BitString.listRow (f.inputLen q.1.length) 0
      (aiRunTrials f p t seedLen evalB q.1 q.2 allSeeds)
  have hA_large : IsPPTOn (encPair encBits encBits) encBits A_large := by
    have hfst := ComputableInPolyTime.fst encBits encBits
    have hlen_in := isPolyTime_bitsLen.comp hfst
    have hsample := (ht.unary_mul' hseedLen).comp hlen_in |>.sampleList
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
    have hp2 := ComputableInPolyTime.snd (encPair encBits encBits) encBits
    have hrun := computable_aiRunTrials f p ht hseedLen hevalB
      (hfst.comp hp1) ((ComputableInPolyTime.snd encBits encBits).comp hp1) hp2
    have hfin := ComputableInPolyTime.bitsRowWithInput
      (f.inputLen_poly.comp (isPolyTime_bitsLen.comp (hfst.comp hp1)))
      (.const 0) hrun
    exact hsample.bind_with hfin.isPPTOn
  obtain ⟨K_geom, hK_geom⟩ := exists_geom_threshold qB hqB
  let K := max k₀ K_geom
  refine patch_small_auxInputs f p A_large hA_large K fun z hz => ?_
  have hzk0 : k₀ ≤ z.length := (le_max_left _ _).trans hz
  have hzgeom : K_geom ≤ z.length := (le_max_right _ _).trans hz
  by_contra hlt
  push Not at hlt
  let q := p.eval (f.inputLen z.length)
  let pVal := qB.eval z.length
  let blk := ampBlocks f p z.length
  let c : ENNReal := ENNReal.ofReal (1 / (2 * ((blk * pVal : ℕ) : ℝ)))
  have hfam_eq :
      (((BitString.uniformList (ampInLen f p z.length)).bind fun X =>
        (ProbComp.eval (B (z, ampEval f p z X))).map fun X' =>
          decide (X'.length = ampInLen f p z.length ∧ ampEval f p z X' = ampEval f p z X)) true) ≤
      (((BitString.uniformList (ampInLen f p z.length)).bind fun X =>
        (BitString.uniformList (coinB z.length)).map fun coins =>
          ampEval f p z (evalB (z, ampEval f p z X) coins) == ampEval f p z X) true) := by
    have hstep : ∀ X ∈ (BitString.uniformList (ampInLen f p z.length)).support,
        ((ProbComp.eval (B (z, ampEval f p z X))).map fun X' =>
          decide (X'.length = ampInLen f p z.length ∧ ampEval f p z X' = ampEval f p z X)) true ≤
        ((BitString.uniformList (coinB z.length)).map fun coins =>
          ampEval f p z (evalB (z, ampEval f p z X) coins) == ampEval f p z X) true := by
      intro X _
      rw [hrealB (z, ampEval f p z X) (coinB z.length)
        (hbudget z (ampEval f p z X) (length_ampEval f p z X)), PMF.map_comp]
      refine PMF.map_true_mono _ fun coins _ hdec => ?_
      exact beq_iff_eq.mpr (of_decide_eq_true hdec).2
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun X => ?_
    by_cases hX : (BitString.uniformList (ampInLen f p z.length)) X = 0
    · simp [hX]
    · exact mul_le_mul_right (hstep X ((PMF.mem_support_iff ..).mpr hX)) _
  have hpar := hfam_eq.trans (aiAmp_inversion_le f p evalB z (coinB z.length) c)
  have hgood := aiGood_prob_le_runTrials f p t seedLen evalB z c
  have hinv_eq :
      (((BitString.uniformList (padInLen f z.length)).bind fun x =>
        (BitString.uniformList (t z.length * seedLen z.length)).map fun allSeeds =>
          padEval f z (aiRunTrials f p t seedLen evalB z (padEval f z x) allSeeds) ==
            padEval f z x) true) =
      (((BitString.uniformList (f.inputLen z.length)).bind fun x =>
        (ProbComp.eval (A_large (z, f.eval z x))).map fun x' =>
          decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x)) true) := by
    have h1 := congrArg (fun d : PMF Bool => d true)
      (padEval_uniformList_eq_base f z fun y =>
        (BitString.uniformList (t z.length * seedLen z.length)).map fun allSeeds =>
          padEval f z (aiRunTrials f p t seedLen evalB z y allSeeds) == y)
    rw [h1]
    congr 1
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    simp only [A_large, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    change (BitString.uniformList _).bind (fun allSeeds => PMF.pure _) = _
    congr 1 with allSeeds : 1
    simp [padEval, BitString.length_listRow, beq_eq_decide]
  rw [hinv_eq] at hgood
  have hbound := ai_amplification_real_bound (k := z.length) (q := q) (pVal := pVal)
    (hp _) (hqB _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) hpar hgood hlt
    (hK_geom z.length hzgeom)
  have hB_gt := hInvB z hzk0
  rw [invertSuccessProb_eq] at hB_gt
  linarith only [hbound, hB_gt]

end Papers.lipics_itcs_2021_29
