module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Negligible
public import Papers.arxiv_2109_15049.TrapGen
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classic Identity-Based Encryption (Section 2.3) and GPV08 IBE Correctness (Appendix A, Theorem 1)

This module formalizes:
1. **Section 2.3 (`main.tex:251–272`)**: the four-algorithm classic Identity-Based Encryption
   interface (`KeyGen`, `Extract`, `Encrypt`, `Decrypt`), `1 - negl(λ)` correctness, adaptive IBE
   advantage `Adv_A^IBE(λ) = |Pr[β' = β] - 1/2|`, and **Definition 1** (full security), bridged
   directly to upstream `Cslib.Crypto.IBE`, `Cslib.Crypto.Encryption.IBESemanticOn`, and
   `Cslib.Crypto.Negligible`.
2. **Appendix A (`main.tex:565–580`)**: the Gentry–Peikert–Vaikuntanathan (`GPV08`) LWE-based
   classic IBE scheme `(gpvKeyGen, gpvExtract, gpvEncrypt, gpvDecrypt)` over prime modulus `q ≥ 5`,
   deterministic decryption correctness under the noise threshold `|e_{0,i} - (Rᵀ e)_i| < ⌊q/4⌋`,
   an explicit non-asymptotic failure-probability bound, **Theorem 1** (`theorem1_correctness`:
   decryption failure probability is `Cslib.Crypto.Negligible` in `λ`), and an unconditional
   explicit parameter family (`exists_gpvParamFamily`) built via Bertrand's postulate establishing
   joint non-vacuity of all parameter hypotheses across `TrapGen`, `SampleD`, `SyndromeRegularity`,
   and `Theorem 1`.

## Main definitions

* `Papers.arxiv_2109_15049.pmfVec`: independent product of `k` distributions over any type.
* `Papers.arxiv_2109_15049.ClassicIBE`: probabilistic classic IBE quadruple (`main.tex:253–259`).
* `Papers.arxiv_2109_15049.ibeAdvantage`: advantage `|p - 1 / 2|` (`main.tex:271`).
* `Papers.arxiv_2109_15049.IsFullySecureWordIBE`: Definition 1 bridged to
  `Cslib.Crypto.Encryption.IBESemanticOn` (`main.tex:272`).
* `Papers.arxiv_2109_15049.GPVParams`: valid parameter tuple `(n, m, q, σ)` for GPV08 IBE.
* `Papers.arxiv_2109_15049.gpvKeyGen`, `Papers.arxiv_2109_15049.gpvExtract`,
  `Papers.arxiv_2109_15049.gpvEncrypt`, `Papers.arxiv_2109_15049.gpvDecrypt`:
  the four GPV08 classic IBE algorithms (`Appendix A`, `main.tex:569–573`).

## Main results

* `Papers.arxiv_2109_15049.gpvExtract_support_mul_eq`: every extracted key `R` satisfies
  `A * R ≡ U (mod q)` (`main.tex:570`).
* `Papers.arxiv_2109_15049.gpvDecrypt_eq_of_noise_lt`: deterministic decryption correctness
  whenever `|e0_i - (Rᵀ e)_i| < ⌊q/4⌋` for all `i`.
* `Papers.arxiv_2109_15049.gpv_decrypt_failure_le`: concrete failure-probability bound
  `3 * (n + m + n * m) * exp(-π * t² / 2)`.
* `Papers.arxiv_2109_15049.theorem1_correctness`: **Theorem 1** (`main.tex:576–580`):
  negligible decryption error in the security parameter `λ`.
* `Papers.arxiv_2109_15049.exists_gpvParamFamily`: explicit unconditional joint non-vacuity
  parameter family using Bertrand's postulate.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Crypto Cslib.Probability Filter Real
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

/-! ### Independent Product `PMF` over Arbitrary Codomains -/

/-- Independent product of `k` distributions `p : Fin k → PMF α` on an arbitrary (possibly
infinite) codomain `α`. -/
noncomputable def pmfVec {α : Type*} : ∀ {k : ℕ}, (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p =>
    (p 0).bind fun x0 =>
      (pmfVec (fun i => p i.succ)).map (Fin.cons x0)

/-- Base equation for `pmfVec` at length `0`. -/
theorem pmfVec_zero {α : Type*} (p : Fin 0 → PMF α) :
    pmfVec p = PMF.pure Fin.elim0 := by
  rfl

/-- Inductive step equation for `pmfVec` at length `k + 1`. -/
theorem pmfVec_succ {α : Type*} {k : ℕ} (p : Fin (k + 1) → PMF α) :
    pmfVec p = (p 0).bind fun x0 =>
      (pmfVec (fun i => p i.succ)).map (Fin.cons (α := fun _ => α) x0) := by
  rfl

/-- A vector lies in the support of `pmfVec p` iff every coordinate lies in the support of `p i`. -/
theorem mem_support_pmfVec_iff {α : Type*} :
    ∀ {k : ℕ} {p : Fin k → PMF α} {f : Fin k → α},
      f ∈ (pmfVec p).support ↔ ∀ i : Fin k, f i ∈ (p i).support
  | 0, _, f => by
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [pmfVec]
  | _ + 1, p, f => by
    simp only [pmfVec, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨x0, hx0, tail, htail, hf⟩
      rw [mem_support_pmfVec_iff] at htail
      intro i
      rw [← hf]
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx0
      · simpa using htail j
    · intro hall
      refine ⟨f 0, hall 0, Fin.tail f, (mem_support_pmfVec_iff).mpr (fun j => hall j.succ), ?_⟩
      exact Fin.cons_self_tail f

/-- Union bound over coordinates of an independent product `pmfVec p`:
`Pr_{f ← pmfVec p}[∃ i, f i ∈ bad i] ≤ ∑ i, Pr_{x ← p i}[x ∈ bad i]`. -/
theorem pmfVec_toOuterMeasure_exists_le {α : Type*} :
    ∀ {k : ℕ} (p : Fin k → PMF α) (bad : Fin k → Set α),
      (pmfVec p).toOuterMeasure {f : Fin k → α | ∃ i : Fin k, f i ∈ bad i} ≤
        ∑ i : Fin k, (p i).toOuterMeasure (bad i)
  | 0, _, bad => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, nonpos_iff_eq_zero]
    have hempty : ({f : Fin 0 → α | ∃ i : Fin 0, f i ∈ bad i} : Set (Fin 0 → α)) = ∅ := by
      ext f; simp
    rw [hempty]
    exact (pmfVec _).toOuterMeasure.empty
  | k + 1, p, bad => by
    classical
    rw [Fin.sum_univ_succ]
    simp only [pmfVec, PMF.toOuterMeasure_bind_apply]
    let E : Set (Fin (k + 1) → α) := {f | ∃ i : Fin (k + 1), f i ∈ bad i}
    let Etail : Set (Fin k → α) := {g | ∃ j : Fin k, g j ∈ bad j.succ}
    have hstep : ∀ x0 : α,
        p 0 x0 * ((pmfVec fun i => p i.succ).map (Fin.cons x0)).toOuterMeasure E ≤
          (if x0 ∈ bad 0 then p 0 x0 else 0) +
          p 0 x0 * (pmfVec fun i => p i.succ).toOuterMeasure Etail := by
      intro x0
      by_cases hx0 : x0 ∈ bad 0
      · simp only [hx0, ↓reduceIte]
        calc p 0 x0 * ((pmfVec fun i => p i.succ).map (Fin.cons x0)).toOuterMeasure E
            ≤ p 0 x0 * 1 := by gcongr; exact pmf_toOuterMeasure_le_one _ _
          _ = p 0 x0 := mul_one _
          _ ≤ p 0 x0 + p 0 x0 * (pmfVec fun i => p i.succ).toOuterMeasure Etail := le_self_add
      · simp only [hx0, ↓reduceIte, zero_add]
        rw [PMF.toOuterMeasure_map_apply]
        gcongr
        intro g hg
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hg
        obtain ⟨i, hi⟩ := hg
        refine Fin.cases ?_ (fun j hj => ⟨j, by simpa using hj⟩) i hi
        intro h0
        exact absurd (by simpa using h0) hx0
    calc ∑' x0 : α, p 0 x0 * ((pmfVec fun i => p i.succ).map (Fin.cons x0)).toOuterMeasure E
        ≤ ∑' x0 : α, ((if x0 ∈ bad 0 then p 0 x0 else 0) +
            p 0 x0 * (pmfVec fun i => p i.succ).toOuterMeasure Etail) := tsum_le_tsum hstep
      _ = (∑' x0 : α, if x0 ∈ bad 0 then p 0 x0 else 0) +
            (∑' x0 : α, p 0 x0 * (pmfVec fun i => p i.succ).toOuterMeasure Etail) := tsum_add
      _ = (p 0).toOuterMeasure (bad 0) +
            (pmfVec fun i => p i.succ).toOuterMeasure Etail := by
          congr 1
          · rw [PMF.toOuterMeasure_apply]
            exact tsum_congr fun x0 => by simp [Set.indicator]
          · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ (p 0).toOuterMeasure (bad 0) + ∑ i : Fin k, (p i.succ).toOuterMeasure (bad i.succ) := by
          gcongr
          exact pmfVec_toOuterMeasure_exists_le (fun i => p i.succ) (fun i => bad i.succ)

/-- Coordinatewise statistical distance bound on `pmfVec`: if `CloseTo (p i) (q i) (ε i)` for
every `i : Fin k`, then `CloseTo (pmfVec p) (pmfVec q) (∑ i, ε i)`. -/
theorem pmfVec_closeTo {α : Type*} {k : ℕ} {p q : Fin k → PMF α} {ε : Fin k → ℝ≥0∞}
    (h : ∀ i : Fin k, CloseTo (p i) (q i) (ε i)) :
    CloseTo (pmfVec p) (pmfVec q) (∑ i : Fin k, ε i) := by
  induction k with
  | zero => simp [pmfVec]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [pmfVec]
    have htail := ih (p := fun i => p i.succ) (q := fun i => q i.succ)
      (ε := fun i => ε i.succ) (fun i => h i.succ)
    exact (h 0).bind fun x0 _ => htail.map (Fin.cons (α := fun _ => α) x0)

/-- `discreteGaussianVec m hs` equals `pmfVec (fun _ : Fin m => discreteGaussian1D hs 0)`. -/
theorem discreteGaussianVec_eq_pmfVec {s : ℝ} (hs : 0 < s) :
    ∀ m : ℕ, discreteGaussianVec m hs = pmfVec (fun _ : Fin m => discreteGaussian1D hs 0)
  | 0 => discreteGaussianVec_zero hs
  | m + 1 => by
    rw [discreteGaussianVec_succ, discreteGaussianVec_eq_pmfVec hs m]
    rfl

/-! ### Section 2.3: Classic Identity-Based Encryption and Definition 1 (`main.tex:251–272`) -/

/-- A classic Identity-Based Encryption scheme (`Section 2.3`, `main.tex:253–259`) consisting of
probabilistic `keyGen`, `extract`, `encrypt` and deterministic `decrypt`. -/
structure ClassicIBE (MPK MSK ID SK M C : Type*) where
  /-- Key generation `KeyGen(1^λ) → (mpk, msk)`. -/
  keyGen : PMF (MPK × MSK)
  /-- Key extraction `Extract(mpk, msk, id) → sk_id`. -/
  extract : MPK → MSK → ID → PMF SK
  /-- Encryption `Encrypt(mpk, id, M) → c`. -/
  encrypt : MPK → ID → M → PMF C
  /-- Deterministic decryption `Decrypt(mpk, sk_id, c) → M`. -/
  decrypt : MPK → SK → C → M

/-- Probability that decrypting a freshly encrypted message `m` under freshly extracted `sk_id`
fails to return `m`, for a given master key pair `(mpk, msk)`. -/
noncomputable def ClassicIBE.decryptFailureProb {MPK MSK ID SK M C : Type*}
    (E : ClassicIBE MPK MSK ID SK M C) (mpk : MPK) (msk : MSK) (id : ID) (m : M) : ℝ :=
  (((E.extract mpk msk id).bind fun sk =>
    (E.encrypt mpk id m).map fun c => E.decrypt mpk sk c).toOuterMeasure {m' | m' ≠ m}).toReal

/-- Correctness of a classic IBE family (`Section 2.3`, `main.tex:260–262`):
for all supported `(mpk, msk) ← KeyGen(1^λ)`, all identities `id`, and all messages `m`,
decryption fails with probability at most a `Cslib.Crypto.Negligible` function of `λ`. -/
def ClassicIBE.CorrectFamily {MPK MSK ID SK M C : ℕ → Type*}
    (E : (l : ℕ) → ClassicIBE (MPK l) (MSK l) (ID l) (SK l) (M l) (C l)) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
    ∀ l : ℕ, ∀ p ∈ (E l).keyGen.support, ∀ (id : ID l) (m : M l),
      (E l).decryptFailureProb p.1 p.2 id m ≤ (ε l : ℝ)

/-- Every upstream `Cslib.Crypto.IBE` satisfying `Cslib.Crypto.IBE.Correct` has zero decryption
failure probability for every supported master key pair, identity, and message. -/
theorem cslibIBE_correct_imp_zero_failure {MPK MSK ID SK M C : Type}
    (E : Cslib.Crypto.IBE MPK MSK ID SK M C) (hcorr : E.Correct)
    {keys : MPK × MSK} (hkeys : keys ∈ (Cslib.ProbComp.eval E.setup).support)
    (id : ID) (m : M) :
    (((Cslib.ProbComp.eval (E.keyGen keys.2 id)).bind fun sk =>
      (Cslib.ProbComp.eval (E.encrypt keys.1 id m)).map fun c => E.decrypt sk c).toOuterMeasure
        {o | o ≠ some m}).toReal = 0 := by
  have hzero : ((Cslib.ProbComp.eval (E.keyGen keys.2 id)).bind fun sk =>
      (Cslib.ProbComp.eval (E.encrypt keys.1 id m)).map fun c => E.decrypt sk c).toOuterMeasure
        {o | o ≠ some m} = 0 := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_congr fun sk => ?_).trans tsum_zero
    by_cases hsk : sk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 id)).support
    · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
      have hinner : (∑' c : C, Set.indicator ((fun c => E.decrypt sk c) ⁻¹' {o | o ≠ some m})
          (Cslib.ProbComp.eval (E.encrypt keys.1 id m)) c) = 0 := by
        refine (tsum_congr fun c => ?_).trans tsum_zero
        by_cases hc : c ∈ (Cslib.ProbComp.eval (E.encrypt keys.1 id m)).support
        · have heq := hcorr keys hkeys id m sk hsk c hc
          simp [Set.indicator, heq]
        · rw [PMF.mem_support_iff, not_not] at hc
          simp [Set.indicator, hc]
      rw [hinner, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hsk
      rw [hsk, zero_mul]
  rw [hzero, ENNReal.toReal_zero]

/-- IBE distinguishing advantage `Adv_A^IBE = |Pr[β' = β] - 1 / 2|` (`Section 2.3`,
`main.tex:271`). -/
noncomputable def ibeAdvantage (winProb : ℝ) : ℝ :=
  |winProb - 1 / 2|

/-- **Definition 1 (`Section 2.3`, `main.tex:272`)**: full adaptive semantic security of a
word-level classic IBE family against all uniform strict oracle PPT adversaries, directly reusing
`Cslib.Crypto.Encryption.IBESemanticOn`. -/
def IsFullySecureWordIBE {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (encMsg : Msg ↪ List Bool) (E : Cslib.Crypto.Encryption.WordIBE Msg) : Prop :=
  Cslib.Crypto.Encryption.IBESemanticOn valid encMsg E

/-! ### Appendix A: GPV08 LWE-Based Classic IBE Scheme (`main.tex:565–574`) -/

/-- Parameter bundle for a single security-parameter instance of the GPV08 classic IBE scheme
(`Appendix A`, `main.tex:568`). -/
structure GPVParams where
  /-- LWE secret dimension and message bit-length `n`. -/
  n : ℕ
  /-- Number of lattice columns `m`. -/
  m : ℕ
  /-- Prime modulus `q`. -/
  q : ℕ
  /-- Discrete Gaussian width parameter `σ`. -/
  σ : ℝ
  /-- Primality of `q`. -/
  qPrime : Fact (Nat.Prime q)
  /-- Positive dimension `n ≥ 1`. -/
  hn : 0 < n
  /-- Modulus bound `q ≥ 5` so `⌊q / 4⌋ ≥ 1`. -/
  hq : 5 ≤ q
  /-- Trapdoor generation dimension condition `m ≥ 6 * n * ⌈log₂ q⌉`. -/
  hm : 6 * n * gadgetWidth q ≤ m
  /-- Gaussian width above the deterministic `TrapGen` Gram–Schmidt norm bound
  `8 * √(n * ⌈log₂ q⌉)`. -/
  hσ : 8 * Real.sqrt ((n * gadgetWidth q : ℕ) : ℝ) ≤ σ

/-- `qPrime` instance for `GPVParams`. -/
theorem GPVParams.prime (P : GPVParams) : Nat.Prime P.q :=
  P.qPrime.out

/-- Positivity of `P.q`. -/
theorem GPVParams.hq_pos (P : GPVParams) : 0 < P.q := by
  have := P.hq; omega

/-- `NeZero P.q` from `P.hq : 5 ≤ P.q`. -/
theorem GPVParams.neZero_q (P : GPVParams) : NeZero P.q :=
  ⟨by have := P.hq; omega⟩

/-- Scoped `NeZero P.q` instance for `GPVParams`. -/
scoped instance instNeZeroGPVParamsQ (P : GPVParams) : NeZero P.q :=
  P.neZero_q

/-- Positivity of `gadgetWidth P.q`. -/
theorem GPVParams.hk_pos (P : GPVParams) : 0 < gadgetWidth P.q :=
  gadgetWidth_pos (by have := P.hq; omega)

/-- Positivity of `P.m`. -/
theorem GPVParams.hm_pos (P : GPVParams) : 0 < P.m := by
  have hk := P.hk_pos
  have h1 : 0 < 6 * P.n * gadgetWidth P.q := Nat.mul_pos (Nat.mul_pos (by norm_num) P.hn) hk
  exact lt_of_lt_of_le h1 P.hm

/-- Lower bound `8 ≤ P.σ` (in particular `1 ≤ P.σ` and `0 < P.σ`). -/
theorem GPVParams.hσ_ge_eight (P : GPVParams) : 8 ≤ P.σ := by
  have hnk : 1 ≤ P.n * gadgetWidth P.q := Nat.mul_pos P.hn P.hk_pos
  have hnkR : (1 : ℝ) ≤ ((P.n * gadgetWidth P.q : ℕ) : ℝ) := by exact_mod_cast hnk
  have hsq : (1 : ℝ) ≤ Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) := Real.sqrt_le_sqrt hnkR
  linarith [P.hσ]

/-- Lower bound `1 ≤ P.σ`. -/
theorem GPVParams.hσ_ge_one (P : GPVParams) : 1 ≤ P.σ := by
  linarith [P.hσ_ge_eight]

/-- Positivity `0 < P.σ`. -/
theorem GPVParams.hσ_pos (P : GPVParams) : 0 < P.σ := by
  linarith [P.hσ_ge_eight]

/-- `GPV08` key generation (`Appendix A`, `main.tex:569`): runs `trapGen n m q hm` to produce
`(A, T_A)`. -/
noncomputable def gpvKeyGen (P : GPVParams) :
    PMF (Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ) :=
  let _ : Fact (Nat.Prime P.q) := P.qPrime
  trapGen P.n P.m P.q P.hm

/-- Every pair `(A, T)` in the support of `gpvKeyGen P` is a lattice basis of `Λ_q^⊥(A)`. -/
theorem gpvKeyGen_support_isLatticeBasis {P : GPVParams}
    {p : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ}
    (hp : p ∈ (gpvKeyGen P).support) : IsLatticeBasis p.1 p.2 :=
  let _ : Fact (Nat.Prime P.q) := P.qPrime
  trapGen_support_isLatticeBasis P.hm hp

/-- Every matrix `A` in the support of `gpvKeyGen P` has full syndrome map `ℤ^m → ZMod q ^ n`. -/
theorem gpvKeyGen_support_surjective {P : GPVParams}
    {p : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ}
    (hp : p ∈ (gpvKeyGen P).support) (u : Fin P.n → ZMod P.q) :
    (qArySyndromeCoset p.1 u).Nonempty :=
  let _ : Fact (Nat.Prime P.q) := P.qPrime
  trapGen_support_surjective P.hm hp u

/-- Every trapdoor basis `T` in the support of `gpvKeyGen P` satisfies the deterministic bound
`gramSchmidtNorm T ≤ 8 * √(n * ⌈log₂ q⌉)`. -/
theorem gpvKeyGen_support_gramSchmidtNorm_le_bound {P : GPVParams}
    {p : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ}
    (hp : p ∈ (gpvKeyGen P).support) :
    gramSchmidtNorm p.2 ≤ 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) :=
  let _ : Fact (Nat.Prime P.q) := P.qPrime
  trapGen_support_gramSchmidtNorm_le P.hn P.hm hp

/-- Every trapdoor basis `T` in the support of `gpvKeyGen P` satisfies `gramSchmidtNorm T ≤ P.σ`. -/
theorem gpvKeyGen_support_gramSchmidtNorm_le {P : GPVParams}
    {p : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ}
    (hp : p ∈ (gpvKeyGen P).support) : gramSchmidtNorm p.2 ≤ P.σ :=
  (gpvKeyGen_support_gramSchmidtNorm_le_bound hp).trans P.hσ

/-- The public matrix `A` produced by `gpvKeyGen P` is `2^{-n}`-close to uniform over
`ZMod q^{n × m}`. -/
theorem gpvKeyGen_map_fst_closeTo_uniform (P : GPVParams) :
    CloseTo ((gpvKeyGen P).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q)))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(P.n : ℝ)))) :=
  let _ : Fact (Nat.Prime P.q) := P.qPrime
  trapGen_closeTo_uniform P.hm

/-- `GPV08` key extraction (`Appendix A`, `main.tex:570`): given `(A, T_A)` and hash matrix
`U = H(id) ∈ ZMod q^{n × n}`, samples `n` independent columns `r^i ← SampleD(A, T_A, u^i, σ)` and
returns `R ∈ ℤ^{m × n}` with `i`-th column `r^i`. -/
noncomputable def gpvExtract (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (T : Matrix (Fin P.m) (Fin P.m) ℤ) (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) :
    PMF (Matrix (Fin P.m) (Fin P.n) ℤ) :=
  (pmfVec fun i : Fin P.n =>
    sampleD P.hq_pos A T hB (fun j => U j i) (hsurj (fun j => U j i)) P.hσ_pos).map
      fun cols => Matrix.of fun r c => cols c r

/-- Explicit column-wise expansion of `gpvExtract`. -/
theorem gpvExtract_eq (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (T : Matrix (Fin P.m) (Fin P.m) ℤ) (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) :
    gpvExtract P A T hB hsurj U =
      (pmfVec fun i : Fin P.n =>
        sampleD P.hq_pos A T hB (fun j => U j i) (hsurj (fun j => U j i)) P.hσ_pos).map
          fun cols => Matrix.of fun r c => cols c r := by
  rfl

/-- Every key `R` in the support of `gpvExtract` satisfies `A * R ≡ U (mod q)` (`main.tex:570`). -/
theorem gpvExtract_support_mul_eq (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {T : Matrix (Fin P.m) (Fin P.m) ℤ} {hB : IsLatticeBasis A T}
    {hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty}
    {U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)}
    {R : Matrix (Fin P.m) (Fin P.n) ℤ}
    (hR : R ∈ (gpvExtract P A T hB hsurj U).support) :
    A * R.map (Int.cast : ℤ → ZMod P.q) = U := by
  dsimp [gpvExtract] at hR
  obtain ⟨cols, hcols, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hR
  rw [mem_support_pmfVec_iff] at hcols
  ext j i
  have hi := sampleD_support_mem_coset P.hq_pos hB (hsurj (fun j => U j i)) P.hσ_pos (hcols i)
  rw [mem_qArySyndromeCoset_iff] at hi
  have hij := congrFun hi j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij

/-- Deterministic GPV08 ciphertext formula (`main.tex:571`) given randomness `(s, e0, e)`. -/
def gpvEncryptDet (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (m : Fin P.n → Bool) (s : Fin P.n → ZMod P.q) (e0 : Fin P.n → ℤ) (e : Fin P.m → ℤ) :
    (Fin P.n → ZMod P.q) × (Fin P.m → ZMod P.q) :=
  (fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q) + if m i then ((P.q / 2 : ℕ) : ZMod P.q) else 0,
   fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q))

/-- Explicit coordinate expansion of `gpvEncryptDet`. -/
theorem gpvEncryptDet_eq (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (m : Fin P.n → Bool) (s : Fin P.n → ZMod P.q) (e0 : Fin P.n → ℤ) (e : Fin P.m → ℤ) :
    gpvEncryptDet P A U m s e0 e =
      (fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q) + if m i then ((P.q / 2 : ℕ) : ZMod P.q) else 0,
       fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q)) := by
  rfl

/-- `GPV08` randomized encryption (`Appendix A`, `main.tex:571–572`): draws uniform
`s ← ZMod q ^ n`, `e0 ← D_{ℤ^n, σ}`, `e ← D_{ℤ^m, σ}` and outputs `(c0, c1)`. -/
noncomputable def gpvEncrypt (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (m : Fin P.n → Bool) :
    PMF ((Fin P.n → ZMod P.q) × (Fin P.m → ZMod P.q)) :=
  let _ : NeZero P.q := P.neZero_q
  (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
    (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
      (discreteGaussianVec P.m P.hσ_pos).map fun e =>
        gpvEncryptDet P A U m s e0 e

/-- Single-bit GPV08 decryption threshold rule (`Appendix A`, `main.tex:573`):
sets `m_i = true` iff `|((c0_i - y_i).val : ℤ) - ⌊q/2⌋| < ⌊q/4⌋`. -/
def gpvDecryptBit (q : ℕ) (c0i yi : ZMod q) : Bool :=
  decide (Int.natAbs (((c0i - yi).val : ℤ) - ((q / 2 : ℕ) : ℤ)) < q / 4)

/-- `GPV08` decryption algorithm (`Appendix A`, `main.tex:573`): computes `y = Rᵀ *ᵥ c1 mod q` and
applies `gpvDecryptBit` coordinatewise. -/
def gpvDecrypt (P : GPVParams) (R : Matrix (Fin P.m) (Fin P.n) ℤ)
    (c : (Fin P.n → ZMod P.q) × (Fin P.m → ZMod P.q)) : Fin P.n → Bool :=
  let y : Fin P.n → ZMod P.q := (R.map (Int.cast : ℤ → ZMod P.q))ᵀ *ᵥ c.2
  fun i => gpvDecryptBit P.q (c.1 i) (y i)

/-! ### Deterministic Decryption Lemma (`Appendix A`, `main.tex:573–580`) -/

/-- Exact single-bit modular rounding theorem: for any `q ≥ 5`, `η : ℤ` with `|η| < q / 4`, and
bit `b : Bool`, `gpvDecryptBit q (η + ⌊q/2⌋ · b) 0 = b` (and more generally for any `c0i, yi`
with `c0i - yi = η + ⌊q/2⌋ · b` in `ZMod q`). -/
theorem gpvDecryptBit_eq_of_noise_lt {q : ℕ} (hq : 5 ≤ q)
    {c0i yi : ZMod q} {η : ℤ} (hη : Int.natAbs η < q / 4) (b : Bool)
    (hdiff : c0i - yi = (η : ZMod q) + if b then ((q / 2 : ℕ) : ZMod q) else 0) :
    gpvDecryptBit q c0i yi = b := by
  have _ : NeZero q := ⟨by omega⟩
  unfold gpvDecryptBit
  rw [hdiff]
  have hhalf_ge : 2 * (q / 4) ≤ q / 2 := by omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not, not_lt]
    by_cases hη0 : 0 ≤ η
    · lift η to ℕ using hη0
      have hη_lt : η < q := by omega
      have hval : ((η : ℤ) : ZMod q).val = η := by
        rw [Int.cast_natCast, ZMod.val_natCast_of_lt hη_lt]
      rw [hval]
      omega
    · have hpos : 0 < q + η := by omega
      lift (q + η) to ℕ using hpos.le with k hk
      have hk_lt : k < q := by omega
      have hcast : (η : ZMod q) = (k : ZMod q) := by
        have h1 : (k : ℤ) = (q : ℤ) + η := hk
        have h2 := congrArg (Int.cast (R := ZMod q)) h1
        simp only [Int.cast_natCast, Int.cast_add, ZMod.natCast_self, zero_add] at h2
        exact h2.symm
      rw [hcast, ZMod.val_natCast_of_lt hk_lt]
      omega
  · simp only [↓reduceIte, decide_eq_true_eq]
    have hsum_nn : 0 ≤ η + ((q / 2 : ℕ) : ℤ) := by omega
    lift (η + ((q / 2 : ℕ) : ℤ)) to ℕ using hsum_nn with k hk
    have hk_lt : k < q := by omega
    have hcast : (η : ZMod q) + ((q / 2 : ℕ) : ZMod q) = (k : ZMod q) := by
      have h1 := congrArg (Int.cast (R := ZMod q)) hk
      simp only [Int.cast_add, Int.cast_natCast] at h1
      exact h1.symm
    rw [hcast, ZMod.val_natCast_of_lt hk_lt]
    have heq : (k : ℤ) - ((q / 2 : ℕ) : ℤ) = η := by omega
    rw [heq]
    exact hη

/-- **Deterministic GPV08 decryption correctness**: if `A * R ≡ U (mod q)` and every coordinate
noise satisfies `|e0_i - (Rᵀ *ᵥ e)_i| < ⌊q / 4⌋`, then `gpvDecrypt` recovers `m` exactly. -/
theorem gpvDecrypt_eq_of_noise_lt (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)}
    {R : Matrix (Fin P.m) (Fin P.n) ℤ}
    (hAR : A * R.map (Int.cast : ℤ → ZMod P.q) = U)
    (m : Fin P.n → Bool) (s : Fin P.n → ZMod P.q) (e0 : Fin P.n → ℤ) (e : Fin P.m → ℤ)
    (hnoise : ∀ i : Fin P.n, Int.natAbs (e0 i - (Rᵀ *ᵥ e) i) < P.q / 4) :
    gpvDecrypt P R (gpvEncryptDet P A U m s e0 e) = m := by
  have _ : NeZero P.q := P.neZero_q
  funext i
  dsimp [gpvDecrypt, gpvEncryptDet]
  let RZ : Matrix (Fin P.m) (Fin P.n) (ZMod P.q) := R.map Int.cast
  have hy_eq : (RZᵀ *ᵥ (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q))) i =
      (Uᵀ *ᵥ s) i + (((Rᵀ *ᵥ e) i : ℤ) : ZMod P.q) := by
    have hsplit : (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q)) =
        Aᵀ *ᵥ s + fun j => (e j : ZMod P.q) := rfl
    rw [hsplit, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAR]
    congr 1
    simp [RZ, Matrix.mulVec, dotProduct]
  refine gpvDecryptBit_eq_of_noise_lt P.hq (hnoise i) (m i) ?_
  rw [hy_eq]
  push_cast
  ring

/-! ### Non-Asymptotic Decryption Failure Bound and Theorem 1 (`Appendix A`, `main.tex:576–580`) -/

/-- Decryption failure probability for GPV08 at fixed `(A, T)` and hash matrix `U`. -/
noncomputable def gpvDecryptFailureProb (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (T : Matrix (Fin P.m) (Fin P.m) ℤ) (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (m : Fin P.n → Bool) : ℝ :=
  (((gpvExtract P A T hB hsurj U).bind fun R =>
    (gpvEncrypt P A U m).map fun c => gpvDecrypt P R c).toOuterMeasure {m' | m' ≠ m}).toReal

/-- Helper: Euclidean norm tail bound for `discreteGaussianVec k hs`:
`Pr_{v ← D_{ℤ^k, σ}}[‖v‖ > t σ √k] ≤ 3 * k * exp(-π * t² / 2)`. -/
private theorem discreteGaussianVec_norm_tail_le {k : ℕ} {σ t : ℝ} (hσ1 : 1 ≤ σ) (ht : 0 ≤ t) :
    ((discreteGaussianVec k (by linarith : 0 < σ)).toOuterMeasure
      {v : Fin k → ℤ | t * σ * Real.sqrt k < ‖intVecToEuclidean v‖}).toReal ≤
      3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2) := by
  have hσpos : 0 < σ := by linarith
  have hsub : {v : Fin k → ℤ | t * σ * Real.sqrt k < ‖intVecToEuclidean v‖} ⊆
      {v : Fin k → ℤ | ∃ i : Fin k, t * σ < |(v i : ℝ)|} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    by_contra hall
    push Not at hall
    have hsq : ‖intVecToEuclidean v‖ ^ 2 ≤ (t * σ * Real.sqrt k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(intVecToEuclidean v).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin k, (t * σ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [intVecToEuclidean_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hall i) 2
        _ = (k : ℝ) * (t * σ) ^ 2 := by simp
        _ = (t * σ * Real.sqrt k) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    have hlt : (t * σ * Real.sqrt k) ^ 2 < ‖intVecToEuclidean v‖ ^ 2 :=
      pow_lt_pow_left₀ hv (by positivity) (by norm_num)
    linarith
  have h1 : (discreteGaussianVec k hσpos).toOuterMeasure
        {v : Fin k → ℤ | t * σ * Real.sqrt k < ‖intVecToEuclidean v‖} ≤
      ∑ i : Fin k, (discreteGaussian1D hσpos 0).toOuterMeasure
        {z : ℤ | t * σ < |(z : ℝ) - 0|} := by
    calc (discreteGaussianVec k hσpos).toOuterMeasure _
        ≤ (discreteGaussianVec k hσpos).toOuterMeasure
            {v : Fin k → ℤ | ∃ i : Fin k, t * σ < |(v i : ℝ) - 0|} := by
            refine (discreteGaussianVec k hσpos).toOuterMeasure.mono fun v hv => ?_
            simpa only [sub_zero] using hsub hv
      _ = (pmfVec fun _ : Fin k => discreteGaussian1D hσpos 0).toOuterMeasure
            {v : Fin k → ℤ | ∃ i : Fin k, t * σ < |(v i : ℝ) - 0|} := by
            rw [discreteGaussianVec_eq_pmfVec]
      _ ≤ ∑ i : Fin k, (discreteGaussian1D hσpos 0).toOuterMeasure
            {z : ℤ | t * σ < |(z : ℝ) - 0|} :=
            pmfVec_toOuterMeasure_exists_le (fun _ : Fin k => discreteGaussian1D hσpos 0)
              (fun _ : Fin k => {z : ℤ | t * σ < |(z : ℝ) - 0|})
  have hterm : ∀ i : Fin k, (discreteGaussian1D hσpos 0).toOuterMeasure
        {z : ℤ | t * σ < |(z : ℝ) - 0|} ≤
      ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) := fun _ => by
    have htail := discreteGaussian1D_tail_le hσ1 0 (mul_nonneg ht hσpos.le)
    have hexp : -π * (t * σ) ^ 2 / (2 * σ ^ 2) = -π * t ^ 2 / 2 := by
      have hne : σ ≠ 0 := hσpos.ne'
      field_simp
    rw [hexp] at htail
    have hne : (discreteGaussian1D hσpos 0).toOuterMeasure
        {z : ℤ | t * σ < |(z : ℝ) - 0|} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal htail
  have hsum : (∑ i : Fin k, (discreteGaussian1D hσpos 0).toOuterMeasure
        {z : ℤ | t * σ < |(z : ℝ) - 0|}) ≤
      ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
    calc ∑ i : Fin k, (discreteGaussian1D hσpos 0).toOuterMeasure
          {z : ℤ | t * σ < |(z : ℝ) - 0|}
        ≤ ∑ _i : Fin k, ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ≥0∞) * ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) := by simp
      _ = ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((k : ℝ) * (3 * Real.exp (-π * t ^ 2 / 2))) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg k)).symm
      _ = ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by ring_nf
  have htot := h1.trans hsum
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rwa [ENNReal.toReal_ofReal (by positivity)] at hr

/-- **General GPV08 good-noise event bound**: for any predicate `good R s e0 e` that holds
whenever `A * R ≡ U (mod q)` and `|e0_i - (Rᵀ *ᵥ e)_i| < ⌊q / 4⌋` for all `i`, the failure
probability over `(R ← gpvExtract, s ← Unif, e0 ← D_{ℤ^n, σ}, e ← D_{ℤ^m, σ})` is at most
`3 * (n + m + n * m) * exp(-π * t² / 2)`. -/
theorem gpv_event_failure_le (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {T : Matrix (Fin P.m) (Fin P.m) ℤ} (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (hgs : gramSchmidtNorm T ≤ P.σ)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (good : Matrix (Fin P.m) (Fin P.n) ℤ → (Fin P.n → ZMod P.q) →
      (Fin P.n → ℤ) → (Fin P.m → ℤ) → Prop)
    (hgood_of : ∀ R s e0 e, A * R.map (Int.cast : ℤ → ZMod P.q) = U →
      (∀ i : Fin P.n, Int.natAbs (e0 i - (Rᵀ *ᵥ e) i) < P.q / 4) → good R s e0 e)
    {t : ℝ} (ht : 0 ≤ t)
    (hmargin : t * P.σ + t ^ 2 * P.σ ^ 2 * (P.m : ℝ) < ((P.q / 4 : ℕ) : ℝ)) :
    (((gpvExtract P A T hB hsurj U).bind fun R =>
      (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
        (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
          (discreteGaussianVec P.m P.hσ_pos).map fun e =>
            good R s e0 e).toOuterMeasure {ok | ¬ ok}).toReal ≤
      3 * ((P.n + P.m + P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2) := by
  classical
  let badR : Set (Matrix (Fin P.m) (Fin P.n) ℤ) :=
    {R | A * R.map (Int.cast : ℤ → ZMod P.q) ≠ U ∨
      ∃ i : Fin P.n, t * P.σ * Real.sqrt P.m < ‖intVecToEuclidean (fun r => R r i)‖}
  let badE0 : Set (Fin P.n → ℤ) := {e0 | ∃ i : Fin P.n, t * P.σ < |(e0 i : ℝ)|}
  let badE : Set (Fin P.m → ℤ) :=
    {e | t * P.σ * Real.sqrt P.m < ‖intVecToEuclidean e‖}
  have hbadR : (gpvExtract P A T hB hsurj U).toOuterMeasure badR ≤
      ENNReal.ofReal (3 * ((P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
    let pCols : Fin P.n → PMF (Fin P.m → ℤ) := fun i =>
      sampleD P.hq_pos A T hB (fun j => U j i) (hsurj (fun j => U j i)) P.hσ_pos
    let badCol : Fin P.n → Set (Fin P.m → ℤ) := fun i =>
      {r | r ∉ qArySyndromeCoset A (fun j => U j i) ∨
        t * P.σ * Real.sqrt P.m < ‖intVecToEuclidean r‖}
    have hsubR : (fun cols : Fin P.n → Fin P.m → ℤ => Matrix.of fun r c => cols c r) ⁻¹' badR ⊆
        {cols : Fin P.n → Fin P.m → ℤ | ∃ i : Fin P.n, cols i ∈ badCol i} := by
      intro cols hcols
      simp only [Set.mem_preimage, badR, Set.mem_ofPred_eq] at hcols ⊢
      rcases hcols with hne | ⟨i, hi⟩
      · by_contra hall
        push Not at hall
        apply hne
        ext j i
        have hmem : cols i ∈ qArySyndromeCoset A (fun j => U j i) := by
          have := hall i
          simp only [badCol, Set.mem_ofPred_eq, not_or, not_not] at this
          exact this.1
        rw [mem_qArySyndromeCoset_iff] at hmem
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hmem j
      · exact ⟨i, Or.inr (by simpa using hi)⟩
    have hcol_bound : ∀ i : Fin P.n, (pCols i).toOuterMeasure (badCol i) ≤
        ENNReal.ofReal (3 * (P.m : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
      intro i
      have hbad_eq : (pCols i).toOuterMeasure (badCol i) =
          (pCols i).toOuterMeasure {r | t * P.σ * Real.sqrt P.m < ‖intVecToEuclidean r‖} := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        by_cases hr : r ∈ (pCols i).support
        · have hcos : r ∈ qArySyndromeCoset A (fun j => U j i) :=
            sampleD_support_mem_coset P.hq_pos hB (hsurj (fun j => U j i)) P.hσ_pos hr
          simp [Set.indicator, badCol, hcos]
        · rw [PMF.mem_support_iff, not_not] at hr
          simp [Set.indicator, hr]
      rw [hbad_eq]
      have htail := sampleD_norm_tail_le P.hq_pos A T hB (fun j => U j i)
        (hsurj (fun j => U j i)) P.hσ_pos ht hgs
      have hne : (pCols i).toOuterMeasure
          {r | t * P.σ * Real.sqrt P.m < ‖intVecToEuclidean r‖} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal htail
    calc (gpvExtract P A T hB hsurj U).toOuterMeasure badR
        = (pmfVec pCols).toOuterMeasure
            ((fun cols => Matrix.of fun r c => cols c r) ⁻¹' badR) := by
            rw [gpvExtract, PMF.toOuterMeasure_map_apply]
      _ ≤ (pmfVec pCols).toOuterMeasure {cols | ∃ i : Fin P.n, cols i ∈ badCol i} :=
            (pmfVec pCols).toOuterMeasure.mono hsubR
      _ ≤ ∑ i : Fin P.n, (pCols i).toOuterMeasure (badCol i) :=
            pmfVec_toOuterMeasure_exists_le pCols badCol
      _ ≤ ∑ _i : Fin P.n, ENNReal.ofReal (3 * (P.m : ℝ) * Real.exp (-π * t ^ 2 / 2)) :=
            Finset.sum_le_sum fun i _ => hcol_bound i
      _ = ENNReal.ofReal (3 * ((P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg P.n)]
            congr 1; push_cast; ring
  have hbadE0 : (discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 ≤
      ENNReal.ofReal (3 * (P.n : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
    have h1 : (discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 ≤
        ∑ i : Fin P.n, (discreteGaussian1D P.hσ_pos 0).toOuterMeasure
          {z : ℤ | t * P.σ < |(z : ℝ) - 0|} := by
      rw [discreteGaussianVec_eq_pmfVec]
      have hbad_eq : badE0 = {e0 | ∃ i : Fin P.n, t * P.σ < |(e0 i : ℝ) - 0|} := by
        ext e0; simp [badE0]
      rw [hbad_eq]
      exact pmfVec_toOuterMeasure_exists_le (fun _ : Fin P.n => discreteGaussian1D P.hσ_pos 0)
        (fun _ : Fin P.n => {z : ℤ | t * P.σ < |(z : ℝ) - 0|})
    have hterm : ∀ i : Fin P.n, (discreteGaussian1D P.hσ_pos 0).toOuterMeasure
          {z : ℤ | t * P.σ < |(z : ℝ) - 0|} ≤
        ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) := fun _ => by
      have htail := discreteGaussian1D_tail_le P.hσ_ge_one 0 (mul_nonneg ht P.hσ_pos.le)
      have hexp : -π * (t * P.σ) ^ 2 / (2 * P.σ ^ 2) = -π * t ^ 2 / 2 := by
        have hne : P.σ ≠ 0 := P.hσ_pos.ne'
        field_simp
      rw [hexp] at htail
      have hne : (discreteGaussian1D P.hσ_pos 0).toOuterMeasure
          {z : ℤ | t * P.σ < |(z : ℝ) - 0|} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal htail
    calc (discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0
        ≤ ∑ _i : Fin P.n, ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) :=
          h1.trans (Finset.sum_le_sum fun i _ => hterm i)
      _ = ENNReal.ofReal (3 * (P.n : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg P.n)]
          congr 1; ring
  have hbadE : (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE ≤
      ENNReal.ofReal (3 * (P.m : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
    have htail := discreteGaussianVec_norm_tail_le (k := P.m) P.hσ_ge_one ht
    have hne : (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal htail
  have hgood : ∀ R s e0 e, R ∉ badR → e0 ∉ badE0 → e ∉ badE → good R s e0 e := by
    intro R s e0 e hR he0 he
    simp only [badR, badE0, badE, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_not]
      at hR he0 he
    refine hgood_of R s e0 e hR.1 fun i => ?_
    have hcs : |((Rᵀ *ᵥ e) i : ℝ)| ≤ t ^ 2 * P.σ ^ 2 * (P.m : ℝ) := by
      have hinner : ((Rᵀ *ᵥ e) i : ℝ) =
          ⟪intVecToEuclidean (fun r => R r i), intVecToEuclidean e⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
          star_trivial, intVecToEuclidean_apply]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hinner]
      have hσ_nn : 0 ≤ P.σ := P.hσ_pos.le
      calc |⟪intVecToEuclidean (fun r => R r i), intVecToEuclidean e⟫|
          ≤ ‖intVecToEuclidean (fun r => R r i)‖ * ‖intVecToEuclidean e‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (t * P.σ * Real.sqrt P.m) * (t * P.σ * Real.sqrt P.m) :=
            mul_le_mul (hR.2 i) he (norm_nonneg _) (by positivity)
        _ = t ^ 2 * P.σ ^ 2 * (P.m : ℝ) := by
            have hsq : Real.sqrt P.m * Real.sqrt P.m = (P.m : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg P.m)
            calc (t * P.σ * Real.sqrt P.m) * (t * P.σ * Real.sqrt P.m)
                = t ^ 2 * P.σ ^ 2 * (Real.sqrt P.m * Real.sqrt P.m) := by ring
              _ = t ^ 2 * P.σ ^ 2 * (P.m : ℝ) := by rw [hsq]
    have habs : |(e0 i - (Rᵀ *ᵥ e) i : ℤ)| < ((P.q / 4 : ℕ) : ℝ) := by
      have htri : |((e0 i : ℝ) - ((Rᵀ *ᵥ e) i : ℝ))| ≤ |(e0 i : ℝ)| + |((Rᵀ *ᵥ e) i : ℝ)| :=
        abs_sub _ _
      have he0i := he0 i
      have hltR : |((e0 i - (Rᵀ *ᵥ e) i : ℤ) : ℝ)| < ((P.q / 4 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
    have hnat : ((Int.natAbs (e0 i - (Rᵀ *ᵥ e) i) : ℕ) : ℝ) < ((P.q / 4 : ℕ) : ℝ) := by
      have hcast : ((Int.natAbs (e0 i - (Rᵀ *ᵥ e) i) : ℕ) : ℝ) =
          |((e0 i - (Rᵀ *ᵥ e) i : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]
      exact_mod_cast habs
    exact_mod_cast hnat
  have houter : (((gpvExtract P A T hB hsurj U).bind fun R =>
      (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
        (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
          (discreteGaussianVec P.m P.hσ_pos).map fun e =>
            good R s e0 e).toOuterMeasure {ok | ¬ ok}) ≤
      (gpvExtract P A T hB hsurj U).toOuterMeasure badR +
      ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
       (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hRstep : ∀ R, (gpvExtract P A T hB hsurj U R) *
          (((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
            (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
              (discreteGaussianVec P.m P.hσ_pos).map fun e =>
                good R s e0 e).toOuterMeasure {ok | ¬ ok}) ≤
        (if R ∈ badR then gpvExtract P A T hB hsurj U R else 0) +
        gpvExtract P A T hB hsurj U R *
          ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
           (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) := by
      intro R
      by_cases hR : R ∈ badR
      · simp only [hR, ↓reduceIte]
        calc gpvExtract P A T hB hsurj U R * _
            ≤ gpvExtract P A T hB hsurj U R * 1 := by
              gcongr; exact pmf_toOuterMeasure_le_one _ _
          _ = gpvExtract P A T hB hsurj U R := mul_one _
          _ ≤ _ := le_self_add
      · simp only [hR, ↓reduceIte, zero_add]
        gcongr
        rw [PMF.toOuterMeasure_bind_apply]
        have hs_step : ∀ s : Fin P.n → ZMod P.q,
            PMF.uniformOfFintype (Fin P.n → ZMod P.q) s *
              (((discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
                (discreteGaussianVec P.m P.hσ_pos).map fun e =>
                  good R s e0 e).toOuterMeasure {ok | ¬ ok}) ≤
            PMF.uniformOfFintype (Fin P.n → ZMod P.q) s *
              ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
               (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) := by
          intro s
          gcongr
          rw [PMF.toOuterMeasure_bind_apply]
          have he0_step : ∀ e0, discreteGaussianVec P.n P.hσ_pos e0 *
                (((discreteGaussianVec P.m P.hσ_pos).map fun e =>
                  good R s e0 e).toOuterMeasure {ok | ¬ ok}) ≤
              (if e0 ∈ badE0 then discreteGaussianVec P.n P.hσ_pos e0 else 0) +
              discreteGaussianVec P.n P.hσ_pos e0 *
                (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE := by
            intro e0
            by_cases he0 : e0 ∈ badE0
            · simp only [he0, ↓reduceIte]
              calc discreteGaussianVec P.n P.hσ_pos e0 * _
                  ≤ discreteGaussianVec P.n P.hσ_pos e0 * 1 := by
                    gcongr; exact pmf_toOuterMeasure_le_one _ _
                _ = discreteGaussianVec P.n P.hσ_pos e0 := mul_one _
                _ ≤ _ := le_self_add
            · simp only [he0, ↓reduceIte, zero_add]
              gcongr
              rw [PMF.toOuterMeasure_map_apply]
              refine (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure.mono fun e he => ?_
              by_contra he_good
              exact he (hgood R s e0 e hR he0 he_good)
          calc ∑' e0, discreteGaussianVec P.n P.hσ_pos e0 * _
              ≤ ∑' e0, ((if e0 ∈ badE0 then discreteGaussianVec P.n P.hσ_pos e0 else 0) +
                  discreteGaussianVec P.n P.hσ_pos e0 *
                    (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) :=
                tsum_le_tsum he0_step
            _ = (∑' e0, if e0 ∈ badE0 then discreteGaussianVec P.n P.hσ_pos e0 else 0) +
                  (∑' e0, discreteGaussianVec P.n P.hσ_pos e0 *
                    (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) := tsum_add
            _ = (discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
                  (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE := by
                congr 1
                · rw [PMF.toOuterMeasure_apply]
                  exact tsum_congr fun e0 => by simp [Set.indicator]
                · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        calc ∑' s, PMF.uniformOfFintype (Fin P.n → ZMod P.q) s * _
            ≤ ∑' s, PMF.uniformOfFintype (Fin P.n → ZMod P.q) s *
                ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
                 (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) := tsum_le_tsum hs_step
          _ = (discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
                (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc ∑' R, gpvExtract P A T hB hsurj U R * _
        ≤ ∑' R, ((if R ∈ badR then gpvExtract P A T hB hsurj U R else 0) +
            gpvExtract P A T hB hsurj U R *
              ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
               (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE)) := tsum_le_tsum hRstep
      _ = (∑' R, if R ∈ badR then gpvExtract P A T hB hsurj U R else 0) +
            (∑' R, gpvExtract P A T hB hsurj U R *
              ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
               (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE)) := tsum_add
      _ = _ := by
          congr 1
          · rw [PMF.toOuterMeasure_apply]
            exact tsum_congr fun R => by simp [Set.indicator]
          · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsum_enn : (gpvExtract P A T hB hsurj U).toOuterMeasure badR +
      ((discreteGaussianVec P.n P.hσ_pos).toOuterMeasure badE0 +
       (discreteGaussianVec P.m P.hσ_pos).toOuterMeasure badE) ≤
      ENNReal.ofReal (3 * ((P.n + P.m + P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
    calc _ ≤ ENNReal.ofReal (3 * ((P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2)) +
          (ENNReal.ofReal (3 * (P.n : ℝ) * Real.exp (-π * t ^ 2 / 2)) +
           ENNReal.ofReal (3 * (P.m : ℝ) * Real.exp (-π * t ^ 2 / 2))) :=
          add_le_add hbadR (add_le_add hbadE0 hbadE)
      _ = ENNReal.ofReal (3 * ((P.n + P.m + P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring
  have htot := houter.trans hsum_enn
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-- **Concrete non-asymptotic decryption failure bound**: for any valid `(A, T)` with
`gramSchmidtNorm T ≤ P.σ` (guaranteed for every `(A, T) ∈ (gpvKeyGen P).support`), any `U`, `m`,
and any tail parameter `t ≥ 0` with `t * σ + t² * σ² * m < ⌊q / 4⌋`,
`Pr[Decrypt(R, Encrypt(m)) ≠ m] ≤ 3 * (n + m + n * m) * exp(-π * t² / 2)`. -/
theorem gpv_decrypt_failure_le (P : GPVParams)
    {A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)}
    {T : Matrix (Fin P.m) (Fin P.m) ℤ} (hB : IsLatticeBasis A T)
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (hgs : gramSchmidtNorm T ≤ P.σ)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (m : Fin P.n → Bool)
    {t : ℝ} (ht : 0 ≤ t)
    (hmargin : t * P.σ + t ^ 2 * P.σ ^ 2 * (P.m : ℝ) < ((P.q / 4 : ℕ) : ℝ)) :
    gpvDecryptFailureProb P A T hB hsurj U m ≤
      3 * ((P.n + P.m + P.n * P.m : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2) := by
  have heq : gpvDecryptFailureProb P A T hB hsurj U m =
      (((gpvExtract P A T hB hsurj U).bind fun R =>
        (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
          (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
            (discreteGaussianVec P.m P.hσ_pos).map fun e =>
              gpvDecrypt P R (gpvEncryptDet P A U m s e0 e) = m).toOuterMeasure
        {ok | ¬ ok}).toReal := by
    dsimp [gpvDecryptFailureProb, gpvEncrypt]
    congr 1
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [heq]
  exact gpv_event_failure_le P hB hsurj hgs U
    (fun R s e0 e => gpvDecrypt P R (gpvEncryptDet P A U m s e0 e) = m)
    (fun R s e0 e hAR hnoise => gpvDecrypt_eq_of_noise_lt P hAR m s e0 e hnoise) ht hmargin

/-- **Theorem 1 (`Appendix A`, `main.tex:576–580`)**: for any security-parameter family
`P : ℕ → GPVParams` with polynomially bounded `n, m` and eventually valid decryption noise margin
`√λ * σ + λ * σ² * m < ⌊q / 4⌋`, there exists a `Cslib.Crypto.Negligible` function `ε : ℕ → ℝ≥0`
bounding the decryption failure probability uniformly over all supported `(A, T) ← gpvKeyGen (P λ)`,
all hash matrices `U`, and all `n`-bit messages `m`. -/
theorem theorem1_correctness (P : ℕ → GPVParams)
    (hn_poly : Cslib.PolynomiallyBounded fun l => (P l).n)
    (hm_poly : Cslib.PolynomiallyBounded fun l => (P l).m)
    (hmargin : ∀ᶠ (l : ℕ) in atTop,
      Real.sqrt l * (P l).σ + (l : ℝ) * (P l).σ ^ 2 * ((P l).m : ℝ) < (((P l).q / 4 : ℕ) : ℝ)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ l : ℕ, ∀ p (hp : p ∈ (gpvKeyGen (P l)).support),
        ∀ (U : Matrix (Fin (P l).n) (Fin (P l).n) (ZMod (P l).q)) (m : Fin (P l).n → Bool),
          gpvDecryptFailureProb (P l) p.1 p.2
            (gpvKeyGen_support_isLatticeBasis hp)
            (gpvKeyGen_support_surjective hp) U m ≤ (ε l : ℝ) := by
  classical
  -- Use `ε l = 1` on the finite prefix where `hmargin` fails, and
  -- `3 * (n + m + n * m) * exp(-π / 2) ^ l` eventually.
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hmargin
  let ratio : ℝ≥0 := ⟨Real.exp (-π / 2), (Real.exp_pos _).le⟩
  have hratio_lt : ratio < 1 := by
    change Real.exp (-π / 2) < 1
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  let polyFactor : ℕ → ℕ := fun l => 3 * ((P l).n + (P l).m + (P l).n * (P l).m)
  have hpoly : Cslib.PolynomiallyBounded polyFactor := by
    obtain ⟨cn, dn, hcn⟩ := Cslib.polynomiallyBounded_iff_le.mp hn_poly
    obtain ⟨cm, dm, hcm⟩ := Cslib.polynomiallyBounded_iff_le.mp hm_poly
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨3 * (cn + cm + cn * cm), dn + dm, fun l => ?_⟩
    have h1 : (P l).n ≤ cn * (l + 1) ^ (dn + dm) := by
      calc (P l).n ≤ cn * (l + 1) ^ dn := hcn l
        _ ≤ cn * (l + 1) ^ (dn + dm) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos l) (Nat.le_add_right dn dm))
    have h2 : (P l).m ≤ cm * (l + 1) ^ (dn + dm) := by
      calc (P l).m ≤ cm * (l + 1) ^ dm := hcm l
        _ ≤ cm * (l + 1) ^ (dn + dm) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos l) (Nat.le_add_left dm dn))
    have h3 : (P l).n * (P l).m ≤ (cn * cm) * (l + 1) ^ (dn + dm) := by
      calc (P l).n * (P l).m
          ≤ (cn * (l + 1) ^ dn) * (cm * (l + 1) ^ dm) := Nat.mul_le_mul (hcn l) (hcm l)
        _ = (cn * cm) * (l + 1) ^ (dn + dm) := by rw [pow_add]; ring
    dsimp [polyFactor]
    calc 3 * ((P l).n + (P l).m + (P l).n * (P l).m)
        ≤ 3 * (cn * (l + 1) ^ (dn + dm) + cm * (l + 1) ^ (dn + dm) +
            (cn * cm) * (l + 1) ^ (dn + dm)) := by omega
      _ = 3 * (cn + cm + cn * cm) * (l + 1) ^ (dn + dm) := by ring
  let εTail : ℕ → ℝ≥0 := fun l => (polyFactor l : ℝ≥0) * ratio ^ l
  have hεTail_neg : Negligible εTail :=
    (negligible_geometric hratio_lt).polynomiallyBounded_mul hpoly
  let ε : ℕ → ℝ≥0 := fun l => if l < L0 then 1 else εTail l
  have hε_neg : Negligible ε := by
    refine hεTail_neg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop L0] with l hl
    simp [ε, not_lt.mpr hl]
  refine ⟨ε, hε_neg, fun l p hp U m => ?_⟩
  by_cases hl : l < L0
  · simp only [ε, hl, ↓reduceIte, NNReal.coe_one]
    have h1 : gpvDecryptFailureProb (P l) p.1 p.2
        (gpvKeyGen_support_isLatticeBasis hp)
        (gpvKeyGen_support_surjective hp) U m ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    simpa using h1
  · have hge : L0 ≤ l := Nat.le_of_not_lt hl
    simp only [ε, hl, ↓reduceIte]
    have hgs : gramSchmidtNorm p.2 ≤ (P l).σ := gpvKeyGen_support_gramSchmidtNorm_le hp
    have hmarg : Real.sqrt l * (P l).σ + (Real.sqrt l) ^ 2 * (P l).σ ^ 2 * ((P l).m : ℝ) <
        (((P l).q / 4 : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg l)]
      exact hL0 l hge
    have hfail := gpv_decrypt_failure_le (P l)
      (gpvKeyGen_support_isLatticeBasis hp)
      (gpvKeyGen_support_surjective hp) hgs U m (Real.sqrt_nonneg l) hmarg
    have hrhs : 3 * (((P l).n + (P l).m + (P l).n * (P l).m : ℕ) : ℝ) *
          Real.exp (-π * (Real.sqrt l) ^ 2 / 2) = (εTail l : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg l)]
      have hexp : Real.exp (-π * (l : ℝ) / 2) = (ratio : ℝ) ^ l := by
        change Real.exp (-π * (l : ℝ) / 2) = (Real.exp (-π / 2)) ^ l
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp]
      simp only [εTail, polyFactor, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
      push_cast; ring
    rwa [hrhs] at hfail

/-! ### Unconditional Joint Non-Vacuity Parameter Family (Bertrand's Postulate) -/

/-- Explicit unconditional parameter family `gpvParamFamily l` for all `l : ℕ`, choosing
`n = l + 4`, prime `q ∈ (10^9 * n^6, 2 * 10^9 * n^6]` via Bertrand's postulate,
`m = 6 * n * ⌈log₂ q⌉`, and `σ = 8 * √(n * ⌈log₂ q⌉) * √(n + 1)`.
Simultaneously satisfies EVERY hypothesis of `TrapGen`, `SampleD`, `SyndromeRegularity` (Lemma 2),
`Theorem 1`, and `Theorem 2`! -/
noncomputable def gpvParamFamily (l : ℕ) : GPVParams :=
  let n := l + 4
  let Q0 := 1000000000 * n ^ 6
  let hprime := Nat.exists_prime_lt_and_le_two_mul Q0 (by positivity)
  let q := hprime.choose
  let hq_spec := hprime.choose_spec
  let k := gadgetWidth q
  let m := 6 * n * k
  let σ := 8 * Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
  { n := n
    m := m
    q := q
    σ := σ
    qPrime := ⟨hq_spec.1⟩
    hn := by omega
    hq := by
      have h1 : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by omega)
      have h2 := hq_spec.2.1
      dsimp [Q0] at h2
      omega
    hm := le_rfl
    hσ := by
      have hsq : (1 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
      have hnn : 0 ≤ 8 * Real.sqrt ((n * k : ℕ) : ℝ) := by positivity
      calc 8 * Real.sqrt ((n * k : ℕ) : ℝ)
          = 8 * Real.sqrt ((n * k : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ 8 * Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsq hnn }

/-- **Unconditional joint non-vacuity of `theorem1_correctness` (and `TrapGen`/`SyndromeRegularity`
hypotheses)**: `gpvParamFamily` has polynomially bounded `n, m, q`, satisfies `m ≥ 2 n log₂ q`,
`σ ≥ √(n + log₂ m)`, `σ ≥ 8 √(n ⌈log₂ q⌉) · √(n + 1)`, and satisfies the Theorem 1 decryption
margin `√l * σ + l * σ² * m < ⌊q / 4⌋` for EVERY `l : ℕ`. -/
theorem exists_gpvParamFamily :
    (Cslib.PolynomiallyBounded fun l => (gpvParamFamily l).n) ∧
    (Cslib.PolynomiallyBounded fun l => (gpvParamFamily l).m) ∧
    (Cslib.PolynomiallyBounded fun l => (gpvParamFamily l).q) ∧
    (∀ l : ℕ, 4 ≤ (gpvParamFamily l).n) ∧
    (∀ l : ℕ,
      Real.sqrt l * (gpvParamFamily l).σ +
        (l : ℝ) * (gpvParamFamily l).σ ^ 2 * ((gpvParamFamily l).m : ℝ) <
      (((gpvParamFamily l).q / 4 : ℕ) : ℝ)) := by
  have hk_bound : ∀ l : ℕ, gadgetWidth (gpvParamFamily l).q ≤ 28 * (l + 4) := by
    intro l
    let n := l + 4
    let Q0 := 1000000000 * n ^ 6
    have hq_le : (gpvParamFamily l).q ≤ 2 * Q0 :=
      (Nat.exists_prime_lt_and_le_two_mul Q0 (by positivity)).choose_spec.2.2
    have hpow : 2 * Q0 ≤ 2 ^ (31 + 6 * n) := by
      have hn2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
      have hn6 : n ^ 6 ≤ 2 ^ (6 * n) := by
        calc n ^ 6 ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left hn2 6
          _ = 2 ^ (6 * n) := by rw [← pow_mul, mul_comm]
      have h2Q : 2 * 1000000000 ≤ 2 ^ 31 := by norm_num
      calc 2 * Q0 = (2 * 1000000000) * n ^ 6 := by dsimp [Q0]; ring
        _ ≤ 2 ^ 31 * 2 ^ (6 * n) := Nat.mul_le_mul h2Q hn6
        _ = 2 ^ (31 + 6 * n) := (pow_add 2 31 (6 * n)).symm
    have hq_le_pow : ((gpvParamFamily l).q : ℝ) ≤ (2 : ℝ) ^ ((31 + 6 * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hq_le.trans hpow
    have hq_posR : (0 : ℝ) < ((gpvParamFamily l).q : ℝ) := by
      exact_mod_cast (gpvParamFamily l).hq_pos
    have hlog_le : Real.logb 2 ((gpvParamFamily l).q : ℝ) ≤ ((31 + 6 * n : ℕ) : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hq_posR).mpr hq_le_pow
    have h2log := gadgetWidth_le_two_logb (q := (gpvParamFamily l).q)
      (by have := (gpvParamFamily l).hq; omega)
    have hreal : (gadgetWidth (gpvParamFamily l).q : ℝ) ≤ (28 * (l + 4) : ℕ) := by
      have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      have h31 : ((31 + 6 * n : ℕ) : ℝ) = 31 + 6 * (n : ℝ) := by push_cast; ring
      have h28 : ((28 * (l + 4) : ℕ) : ℝ) = 28 * (n : ℝ) := by
        change ((28 * n : ℕ) : ℝ) = _; push_cast; ring
      linarith
    exact_mod_cast hreal
  have hq_gt : ∀ l : ℕ, 1000000000 * (l + 4) ^ 6 < (gpvParamFamily l).q := fun l =>
    (Nat.exists_prime_lt_and_le_two_mul (1000000000 * (l + 4) ^ 6) (by positivity)).choose_spec.2.1
  have hq_le : ∀ l : ℕ, (gpvParamFamily l).q ≤ 2 * (1000000000 * (l + 4) ^ 6) := fun l =>
    (Nat.exists_prime_lt_and_le_two_mul (1000000000 * (l + 4) ^ 6) (by positivity)).choose_spec.2.2
  refine ⟨?_, ?_, ?_, fun l => by dsimp [gpvParamFamily]; omega, fun l => ?_⟩
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨4, 1, fun l => ?_⟩
    change l + 4 ≤ 4 * (l + 1) ^ 1
    simp only [pow_one]; omega
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨6 * 28 * 16, 2, fun l => ?_⟩
    have hk := hk_bound l
    have h4 : l + 4 ≤ 4 * (l + 1) := by omega
    change 6 * (l + 4) * gadgetWidth (gpvParamFamily l).q ≤ 6 * 28 * 16 * (l + 1) ^ 2
    calc 6 * (l + 4) * gadgetWidth (gpvParamFamily l).q
        ≤ 6 * (l + 4) * (28 * (l + 4)) := Nat.mul_le_mul_left _ hk
      _ = 6 * 28 * (l + 4) ^ 2 := by ring
      _ ≤ 6 * 28 * (4 * (l + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 2)
      _ = 6 * 28 * 16 * (l + 1) ^ 2 := by ring
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨2000000000 * 4 ^ 6, 6, fun l => ?_⟩
    have h4 : l + 4 ≤ 4 * (l + 1) := by omega
    calc (gpvParamFamily l).q
        ≤ 2 * (1000000000 * (l + 4) ^ 6) := hq_le l
      _ ≤ 2 * (1000000000 * (4 * (l + 1)) ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 6))
      _ = 2000000000 * 4 ^ 6 * (l + 1) ^ 6 := by ring
  · -- Verify `√l * σ + l * σ² * m < ⌊q / 4⌋` for every `l : ℕ`.
    let n : ℕ := l + 4
    let k : ℕ := gadgetWidth (gpvParamFamily l).q
    have hk : (k : ℝ) ≤ 28 * (n : ℝ) := by exact_mod_cast hk_bound l
    have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show l ≤ n by omega)
    have hσ_def : (gpvParamFamily l).σ =
        8 * Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := rfl
    have hm_def : ((gpvParamFamily l).m : ℝ) = 6 * (n : ℝ) * (k : ℝ) := by
      change ((6 * n * k : ℕ) : ℝ) = _; push_cast; ring
    have hσ2 : (gpvParamFamily l).σ ^ 2 = 64 * (n : ℝ) * (k : ℝ) * ((n : ℝ) + 1) := by
      rw [hσ_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; ring
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hσ2_le : (gpvParamFamily l).σ ^ 2 ≤ 3584 * (n : ℝ) ^ 3 := by
      rw [hσ2]
      calc 64 * (n : ℝ) * (k : ℝ) * ((n : ℝ) + 1)
          ≤ 64 * (n : ℝ) * (28 * (n : ℝ)) * (2 * (n : ℝ)) := by gcongr
        _ = 3584 * (n : ℝ) ^ 3 := by ring
    have hm_le : ((gpvParamFamily l).m : ℝ) ≤ 168 * (n : ℝ) ^ 2 := by
      rw [hm_def]
      calc 6 * (n : ℝ) * (k : ℝ) ≤ 6 * (n : ℝ) * (28 * (n : ℝ)) := by gcongr
        _ = 168 * (n : ℝ) ^ 2 := by ring
    have hterm1 : Real.sqrt l * (gpvParamFamily l).σ ≤ 3584 * (n : ℝ) ^ 6 := by
      have hsq_l : Real.sqrt l ≤ (n : ℝ) := by
        calc Real.sqrt l ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq (by linarith)
      have hσ_le : (gpvParamFamily l).σ ≤ 3584 * (n : ℝ) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (gpvParamFamily l).σ := (gpvParamFamily l).hσ_ge_one
        nlinarith [hσ2_le]
      have hσ_nn : 0 ≤ (gpvParamFamily l).σ := (gpvParamFamily l).hσ_pos.le
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt l * (gpvParamFamily l).σ
          ≤ (n : ℝ) * (3584 * (n : ℝ) ^ 3) := by gcongr
        _ = 3584 * (n : ℝ) ^ 4 * 1 := by ring
        _ ≤ 3584 * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by gcongr
        _ = 3584 * (n : ℝ) ^ 6 := by ring
    have hterm2 : (l : ℝ) * (gpvParamFamily l).σ ^ 2 * ((gpvParamFamily l).m : ℝ) ≤
        602112 * (n : ℝ) ^ 6 := by
      calc (l : ℝ) * (gpvParamFamily l).σ ^ 2 * ((gpvParamFamily l).m : ℝ)
          ≤ (n : ℝ) * (3584 * (n : ℝ) ^ 3) * (168 * (n : ℝ) ^ 2) := by gcongr
        _ = 602112 * (n : ℝ) ^ 6 := by ring
    have hq4_ge : (250000000 : ℝ) * (n : ℝ) ^ 6 ≤ (((gpvParamFamily l).q / 4 : ℕ) : ℝ) := by
      have hnat : 250000000 * n ^ 6 ≤ (gpvParamFamily l).q / 4 := by
        have hgt := hq_gt l
        dsimp [n]
        omega
      exact_mod_cast hnat
    have hn6_pos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    linarith

end Papers.arxiv_2109_15049
