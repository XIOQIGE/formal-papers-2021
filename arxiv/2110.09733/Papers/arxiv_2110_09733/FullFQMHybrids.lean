module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.FullFQMExp
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_09733.SuperspaceHybrid

/-!
# Full FQM Hybrid `h0 → h1`: EUF-CMA Forgery Reduction (`main.tex:639-644`)

This module factors `fullExpGame` through `FullExpSample` / `fullExpSamplePMF`, proves general PMF
expectation and Jensen-`√` bounds, and establishes the unconditional O2H / BBBV reduction from
distinguishing hybrid `h0` (real Full FQM) and hybrid `h1` (rejecting non-minted ciphertext tuples)
to EUF-CMA forgery against `Sig`:

* `FullExpSample`, `fullExpSamplePMF`, `fullExpGame_eq_bind_sample`, `succProb_bind_bernoulli`,
  `jensen_sqrt_pmf`.
* `isForgeryPred`, `fullCounterfeitForger`, `fullSabotageForger`.
* `fullFQM_h0_h1_counterfeit` and `fullFQM_h0_h1_sabotage`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### `FullExpSample` factoring and PMF expectation helpers -/

/-- Complete classical sample of one Full FQM security experiment with `m_notes` banknotes. -/
@[ext]
structure FullExpSample (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) where
  /-- Signature verification key `sig_pk`. -/
  pk : Sig.PK lam
  /-- Signature signing key `sig_sk`. -/
  sk : Sig.SK lam
  /-- `2 * m` symmetric encryption keys. -/
  encKeys : Fin (2 * P.m lam) → Enc.Key lam
  /-- `V`-pool index tuples for all `N` users. -/
  I_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)
  /-- `W`-pool index tuples for all `N` users. -/
  J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)
  /-- Subspaces and plaintext vectors for all `m_notes` minted banknotes. -/
  bv : Fin (m_notes lam) → BanknoteVectors (P.m lam)
  /-- Encrypted ciphertext tuples for all `m_notes` minted banknotes. -/
  c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam
  /-- Signatures on all `m_notes` minted ciphertext tuples. -/
  σ : Fin (m_notes lam) → Sig.Sig lam

instance instFiniteFullExpSample (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) : Finite (FullExpSample P Enc Sig m_notes lam) := by
  let f : FullExpSample P Enc Sig m_notes lam →
      Sig.PK lam × Sig.SK lam × (Fin (2 * P.m lam) → Enc.Key lam) ×
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) ×
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) ×
      (Fin (m_notes lam) → Sig.Sig lam) :=
    fun x => (x.pk, x.sk, x.encKeys, x.I_all, x.J_all, x.bv, x.c, x.σ)
  refine Finite.of_injective f fun x y h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.1) h
  have h3 := congrArg (fun p => p.2.2.1) h
  have h4 := congrArg (fun p => p.2.2.2.1) h
  have h5 := congrArg (fun p => p.2.2.2.2.1) h
  have h6 := congrArg (fun p => p.2.2.2.2.2.1) h
  have h7 := congrArg (fun p => p.2.2.2.2.2.2.1) h
  have h8 := congrArg (fun p => p.2.2.2.2.2.2.2) h
  exact FullExpSample.ext h1 h2 h3 h4 h5 h6 h7 h8

/-- Distribution over `FullExpSample` at CPA hybrid step `s`. -/
noncomputable def fullExpSamplePMF (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam s : ℕ) : PMF (FullExpSample P Enc Sig m_notes lam) :=
  have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
  (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
      (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
          (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
              (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                fun junk =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                      Enc.enc lam (encKeys idx)
                        (hybridPlaintext s (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                          (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Sig.sign lam sk (c r)).map fun σ =>
                        ⟨pk, sk, encKeys, I_all, J_all, bv, c, σ⟩

theorem fullExpSamplePMF_eq (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam s : ℕ) :
    fullExpSamplePMF P Enc Sig m_notes lam s =
      have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
            (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
              (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                banknoteVectorsPMF (P.m lam)).bind fun bv =>
                  (uniformOfFintype
                    (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                    fun junk =>
                      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                        Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                          Enc.enc lam (encKeys idx)
                            (hybridPlaintext s (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                              (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                        (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                          Sig.sign lam sk (c r)).map fun σ =>
                            ⟨pk, sk, encKeys, I_all, J_all, bv, c, σ⟩ := by rfl

/-- Factor `fullExpGame` as `fullExpSamplePMF.bind bernoulliOfReal`. -/
theorem fullExpGame_eq_bind_sample {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (lam s : ℕ)
    (winFn :
      Sig.PK lam → Sig.SK lam →
      (Fin (2 * P.m lam) → Enc.Key lam) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) →
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) →
      (Fin (m_notes lam) → Sig.Sig lam) → ℝ)
    (hwin_nn : ∀ pk sk ek I J bv c σ, 0 ≤ winFn pk sk ek I J bv c σ)
    (hwin_le : ∀ pk sk ek I J bv c σ, winFn pk sk ek I J bv c σ ≤ 1) :
    fullExpGame m_notes lam s winFn hwin_nn hwin_le =
      (fullExpSamplePMF P Enc Sig m_notes lam s).bind fun x =>
        bernoulliOfReal (winFn x.pk x.sk x.encKeys x.I_all x.J_all x.bv x.c x.σ)
          (hwin_nn x.pk x.sk x.encKeys x.I_all x.J_all x.bv x.c x.σ)
          (hwin_le x.pk x.sk x.encKeys x.I_all x.J_all x.bv x.c x.σ) := by
  rw [fullExpGame_eq]
  unfold fullExpSamplePMF
  simp only [PMF.bind_bind, PMF.bind_map]
  rfl

private theorem bind_congr_five {α₁ α₂ α₃ α₄ α₅ β : Type*}
    (p₁ : PMF α₁) (p₂ : PMF α₂) (p₃ : PMF α₃) (p₄ : PMF α₄) (p₅ : PMF α₅)
    (f g : α₁ → α₂ → α₃ → α₄ → α₅ → PMF β)
    (h : ∀ a₁ a₂ a₃ a₄ a₅, f a₁ a₂ a₃ a₄ a₅ = g a₁ a₂ a₃ a₄ a₅) :
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
      p₅.bind fun a₅ => f a₁ a₂ a₃ a₄ a₅) =
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
      p₅.bind fun a₅ => g a₁ a₂ a₃ a₄ a₅) := by
  simp_rw [h]

/-- At `s = 0`, `hybridPlaintext 0` ignores `junk`, so `fullExpSamplePMF ... 0` simplifies by
dropping the `junk` draw. -/
theorem fullExpSamplePMF_zero_eq (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) :
    fullExpSamplePMF P Enc Sig m_notes lam 0 =
      have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
            (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
              (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                banknoteVectorsPMF (P.m lam)).bind fun bv =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                      Enc.enc lam (encKeys idx) ((bv r).realVec idx)).bind fun c =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Sig.sign lam sk (c r)).map fun σ =>
                        ⟨pk, sk, encKeys, I_all, J_all, bv, c, σ⟩ := by
  unfold fullExpSamplePMF
  refine bind_congr_five _ _ _ _ _ _ _ fun ⟨pk, sk⟩ encKeys I_all J_all bv => ?_
  have hhyb : ∀ junk r idx,
      hybridPlaintext 0 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
        (fun r' => (bv r').realVec) junk r idx = (bv r).realVec idx := fun junk r idx => by
    rw [hybridPlaintext_eq]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  simp_rw [hhyb]
  exact PMF.bind_const _ _

/-- Success probability of `p.bind (fun a => bernoulliOfReal (f a) ...)` equals the expectation
`∑ a, (p a).toReal * f a`. -/
theorem succProb_bind_bernoulli {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (succProbability (p.bind fun a => bernoulliOfReal (f a) (hf0 a) (hf1 a)) : ℝ) =
      ∑ a : α, (p a).toReal * f a := by
  rw [coe_succProbability, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top p a)
      (PMF.apply_ne_top _ true))]
  refine sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, bernoulliOfReal_true_toReal (hf0 a) (hf1 a)]

/-- Success probability of `p.bind g` equals `∑ a, (p a).toReal * (g a true).toReal`. -/
theorem succProb_bind_game {α : Type*} [Fintype α] (p : PMF α) (g : α → Game) :
    (succProbability (p.bind g) : ℝ) = ∑ a : α, (p a).toReal * (g a true).toReal := by
  rw [coe_succProbability, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top p a)
      (PMF.apply_ne_top _ true))]
  refine sum_congr rfl fun a _ => ENNReal.toReal_mul

/-- Difference of two `bernoulliOfReal` expectations bounded by expected pointwise difference. -/
theorem abs_succProb_bind_bernoulli_sub_le {α : Type*} [Fintype α] (p : PMF α)
    (f g b : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (hb : ∀ a ∈ p.support, |f a - g a| ≤ b a) :
    |(succProbability (p.bind fun a => bernoulliOfReal (f a) (hf0 a) (hf1 a)) : ℝ) -
      (succProbability (p.bind fun a => bernoulliOfReal (g a) (hg0 a) (hg1 a)) : ℝ)| ≤
      ∑ a : α, (p a).toReal * b a := by
  rw [succProb_bind_bernoulli p f hf0 hf1, succProb_bind_bernoulli p g hg0 hg1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  by_cases ha : a ∈ p.support
  · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hb a ha) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- Jensen's inequality for `√` under a finite PMF `p` (`∑ p(a) √(x a) ≤ √(∑ p(a) x a)`). -/
theorem jensen_sqrt_pmf {α : Type*} [Fintype α] (p : PMF α) (x : α → ℝ)
    (hx : ∀ a, 0 ≤ x a) :
    ∑ a : α, (p a).toReal * Real.sqrt (x a) ≤ Real.sqrt (∑ a : α, (p a).toReal * x a) := by
  have hp_sum : ∑ a : α, (p a).toReal = 1 := by
    have h1 : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using PMF.tsum_coe p
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h1, ENNReal.toReal_one]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : α => Real.sqrt (p a).toReal)
    (fun a : α => Real.sqrt (p a).toReal * Real.sqrt (x a))
  have hlhs : (∑ a : α, Real.sqrt (p a).toReal *
      (Real.sqrt (p a).toReal * Real.sqrt (x a))) = ∑ a : α, (p a).toReal * Real.sqrt (x a) := by
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hrhs1 : ∑ a : α, (Real.sqrt (p a).toReal) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hp_sum
  have hrhs2 : ∑ a : α, (Real.sqrt (p a).toReal * Real.sqrt (x a)) ^ 2 =
      ∑ a : α, (p a).toReal * x a := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hx a)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

/-! ### Step 1 (`h0 → h1`): EUF-CMA Forgery Reduction (`main.tex:640, 644`) -/

/-- Exact EUF-CMA forgery predicate for `(c', σ')` against public key `pk` and minted list `c`. -/
def isForgeryPred {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes : ℕ} (pk : Sig.PK lam)
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (c' : Fin (2 * P.m lam) → Enc.CT lam) (σ' : Sig.Sig lam) : Bool :=
  Sig.verify lam pk c' σ' && decide (∀ r : Fin m_notes, c' ≠ validCs r)

theorem isForgeryPred_eq_true_iff {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes : ℕ} (pk : Sig.PK lam)
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (c' : Fin (2 * P.m lam) → Enc.CT lam) (σ' : Sig.Sig lam) :
    isForgeryPred pk validCs c' σ' = true ↔
      Sig.verify lam pk c' σ' = true ∧ (findNoteIdx validCs c').isSome = false := by
  unfold isForgeryPred
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.eq_false_iff]
  constructor
  · rintro ⟨hv, hne⟩
    refine ⟨hv, fun hs => ?_⟩
    rcases (findNoteIdx_isSome_iff validCs c').mp hs with ⟨r, hr⟩
    exact hne r hr.symm
  · rintro ⟨hv, hns⟩
    refine ⟨hv, fun r hr => hns ((findNoteIdx_isSome_iff validCs c').mpr ⟨r, hr.symm⟩)⟩

/-- Query-register O2H / BBBV bound between `h0` and `h1` oracles on any quantum algorithm
querying `FullVerQuery`. -/
theorem norm_runValue_fullH0_sub_h1_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes : ℕ} {W : Type*} [Fintype W]
    (pk : Sig.PK lam)
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam))
    (U : ℕ → ValueState (FullVerQuery P Enc Sig lam) Bool W →ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W)
    (ψ₀ : ValueState (FullVerQuery P Enc Sig lam) Bool W) (T : ℕ) :
    let O₀ := genFullVerOracle (Sig.verify lam pk) Vfn Wfn
    let O₁ := genFullVerOracle
      (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx validCs c').isSome) Vfn Wfn
    ‖runValue phaseStep U ψ₀ O₀ T - runValue phaseStep U ψ₀ O₁ T‖ ≤
      2 * Real.sqrt ((T : ℝ) * ∑ t : Fin T,
        ∑ p : FullVerQuery P Enc Sig lam × Bool × W with
            isForgeryPred pk validCs p.1.2.2.2.1 p.1.2.2.2.2 = true,
          ‖(runValue phaseStep U ψ₀ O₀ t.1).ofLp p‖ ^ 2) := by
  intro O₀ O₁
  let qf : ℕ → ℝ := fun t =>
    ∑ p : FullVerQuery P Enc Sig lam × Bool × W with
        isForgeryPred pk validCs p.1.2.2.2.1 p.1.2.2.2.2 = true,
      ‖(runValue phaseStep U ψ₀ O₀ t).ofLp p‖ ^ 2
  have hqf_nn : ∀ t, 0 ≤ qf t := fun t => sum_nonneg fun _ _ => sq_nonneg _
  have hstep : ∀ t : ℕ,
      ‖valueOracle phaseStep O₀ (runValue phaseStep U ψ₀ O₀ t) -
        valueOracle phaseStep O₁ (runValue phaseStep U ψ₀ O₀ t)‖ ≤ 2 * Real.sqrt (qf t) := by
    intro t
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (hqf_nn t)]
    refine (norm_sq_valueOracle_sub_le phaseStep O₀ O₁ _).trans ?_
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hqslice : ∀ q : FullVerQuery P Enc Sig lam,
        ‖querySlice q (runValue phaseStep U ψ₀ O₀ t)‖ ^ 2 =
          ∑ vw : Bool × W, ‖(runValue phaseStep U ψ₀ O₀ t).ofLp (q, vw)‖ ^ 2 := fun q => by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    simp_rw [hqslice]
    have hrew : qf t = ∑ q : FullVerQuery P Enc Sig lam,
        if isForgeryPred pk validCs q.2.2.2.1 q.2.2.2.2 = true then
          ∑ vw : Bool × W, ‖(runValue phaseStep U ψ₀ O₀ t).ofLp (q, vw)‖ ^ 2
        else 0 := by
      dsimp only [qf]
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun q _ => ?_
      by_cases hf : isForgeryPred pk validCs q.2.2.2.1 q.2.2.2.2 = true
      · simp [hf]
      · simp [hf]
    rw [hrew]
    refine sum_le_sum fun q _ => ?_
    by_cases hne : O₀ q ≠ O₁ q
    · have hf : isForgeryPred pk validCs q.2.2.2.1 q.2.2.2.2 = true := by
        rcases q with ⟨id, isV, x, c', σ'⟩
        rw [isForgeryPred_eq_true_iff]
        by_contra hnot
        apply hne
        dsimp only [O₀, O₁]
        rw [genFullVerOracle_apply, genFullVerOracle_apply]
        cases hv : Sig.verify lam pk c' σ' with
        | false => simp
        | true =>
          cases hs : (findNoteIdx validCs c').isSome with
          | true => simp
          | false => exact absurd ⟨hv, hs⟩ hnot
      simp [hne, hf]
    · simp only [hne, ↓reduceIte]
      split_ifs <;> positivity
  have htel := norm_runValue_sub_le phaseStep U ψ₀ O₀ O₁ T
  have hsum_le : ‖runValue phaseStep U ψ₀ O₀ T - runValue phaseStep U ψ₀ O₁ T‖ ≤
      2 * ∑ t : Fin T, Real.sqrt (qf t.1) := by
    calc ‖runValue phaseStep U ψ₀ O₀ T - runValue phaseStep U ψ₀ O₁ T‖
        ≤ ∑ t ∈ Finset.range T,
            ‖valueOracle phaseStep O₀ (runValue phaseStep U ψ₀ O₀ t) -
              valueOracle phaseStep O₁ (runValue phaseStep U ψ₀ O₀ t)‖ := htel
      _ ≤ ∑ t ∈ Finset.range T, 2 * Real.sqrt (qf t) := sum_le_sum fun t _ => hstep t
      _ = 2 * ∑ t ∈ Finset.range T, Real.sqrt (qf t) := (mul_sum _ _ _).symm
      _ = 2 * ∑ t : Fin T, Real.sqrt (qf t.1) := by rw [← Fin.sum_univ_eq_sum_range]
  refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
    (fun _ => (1 : ℝ)) (fun t => Real.sqrt (qf t.1))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ t : Fin T, (Real.sqrt (qf t.1)) ^ 2 = ∑ t : Fin T, qf t.1 :=
    sum_congr rfl fun t _ => Real.sq_sqrt (hqf_nn t.1)
  rwa [hsq] at hcs

/-- Explicit EUF-CMA forger extracted from a Full FQM counterfeiting adversary `A`
(`main.tex:644`): runs `A` in `h0` using `m_notes` signing queries and measures a uniformly chosen
query register or output banknote slot. -/
noncomputable def fullCounterfeitForger {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) : EUFCMAForger Sig where
  q := A.m_notes
  q_poly := A.m_notes_poly
  State lam :=
    (Fin (2 * P.m lam) → Enc.Key lam) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
  chooseMsgs lam _pk :=
    have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
      (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
          (Cslib.Probability.PMF.pi fun _ : Fin (A.m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
              (Cslib.Probability.PMF.pi fun r : Fin (A.m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (encKeys idx) ((bv r).realVec idx)).map fun c =>
                    ((encKeys, I_all, J_all, bv), c)
  forge lam pk st signedMsgs :=
    let encKeys := st.1
    let I_all := st.2.1
    let J_all := st.2.2.1
    let bv := st.2.2.2
    let skDummy : Sig.SK lam := Classical.arbitrary _
    let view : FullAdvView P Enc Sig A.m_notes lam :=
      (mkCorruptedSVKs pk skDummy encKeys I_all J_all, signedMsgs)
    let honestSVKs := mkHonestSVKs pk skDummy encKeys I_all J_all
    let O₀ := genFullVerOracle (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id))
    let Φ : ℕ → FullCounterfeitState P Enc Sig (A.u lam) (A.W₀ lam) lam := fun t =>
      runValue phaseStep (A.U lam view)
        (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O₀ t
    have hnorm : ∀ t, ‖Φ t‖ = 1 := fun t => by
      dsimp only [Φ]
      rw [norm_runValue, (A.E lam view).norm_map, norm_multiSubspaceState]
    (uniformOfFintype (Fin (A.T lam + A.u lam + 1))).bind fun slot =>
      if hT : slot.1 < A.T lam then
        measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2)) (Φ slot.1) (hnorm slot.1)
      else if hU : slot.1 - A.T lam < A.u lam then
        let k : Fin (A.u lam) := ⟨slot.1 - A.T lam, hU⟩
        measureMapPMF (fun p => ((p.2.2.1 k).2.1, (p.2.2.1 k).2.2))
          (Φ (A.T lam)) (hnorm (A.T lam))
      else
        PMF.pure (signedMsgs ⟨0, A.m_notes_pos lam⟩)

/-- **Hybrid `h0 → h1` (Counterfeiting, `main.tex:640, 644`)**: unconditional O2H / BBBV reduction
bounding `|fullH0CounterfeitWin A lam - fullH1CounterfeitWin A lam|` by the EUF-CMA forgery
probability of `fullCounterfeitForger A`. -/
theorem fullFQM_h0_h1_counterfeit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    |fullH0CounterfeitWin A lam - fullH1CounterfeitWin A lam| ≤
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ) * eufCmaWinProb Sig (fullCounterfeitForger A) lam +
      4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + A.u lam + 1 : ℕ) : ℝ) *
        eufCmaWinProb Sig (fullCounterfeitForger A) lam) := by
  classical
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig A.m_notes lam 0
  let viewOf : FullExpSample P Enc Sig A.m_notes lam → FullAdvView P Enc Sig A.m_notes lam :=
    fun x => (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
  let hSVK : FullExpSample P Enc Sig A.m_notes lam → Fin (P.N lam - P.C lam) →
      FullSVK P Enc Sig lam := fun x => mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all
  let O₀ : FullExpSample P Enc Sig A.m_notes lam → FullVerQuery P Enc Sig lam → Bool := fun x =>
    genFullVerOracle (Sig.verify lam x.pk)
      (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
  let O₁ : FullExpSample P Enc Sig A.m_notes lam → FullVerQuery P Enc Sig lam → Bool := fun x =>
    genFullVerOracle (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
  let Φ₀ : FullExpSample P Enc Sig A.m_notes lam → ℕ →
      FullCounterfeitState P Enc Sig (A.u lam) (A.W₀ lam) lam := fun x t =>
    runValue phaseStep (A.U lam (viewOf x))
      (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (O₀ x) t
  let Φ₁ : FullExpSample P Enc Sig A.m_notes lam →
      FullCounterfeitState P Enc Sig (A.u lam) (A.W₀ lam) lam := fun x =>
    runValue phaseStep (A.U lam (viewOf x))
      (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (O₁ x) (A.T lam)
  let qSum : FullExpSample P Enc Sig A.m_notes lam → ℝ := fun x =>
    ∑ t : Fin (A.T lam), ∑ p : FullVerQuery P Enc Sig lam × Bool ×
        ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam) with
        isForgeryPred x.pk x.c p.1.2.2.2.1 p.1.2.2.2.2 = true,
      ‖(Φ₀ x t.1).ofLp p‖ ^ 2
  let oSum : FullExpSample P Enc Sig A.m_notes lam → ℝ := fun x =>
    ∑ k : Fin (A.u lam), ∑ p : FullVerQuery P Enc Sig lam × Bool ×
        ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam) with
        isForgeryPred x.pk x.c (p.2.2.1 k).2.1 (p.2.2.1 k).2.2 = true,
      ‖(Φ₀ x (A.T lam)).ofLp p‖ ^ 2
  have hqSum_nn : ∀ x, 0 ≤ qSum x := fun x =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hoSum_nn : ∀ x, 0 ≤ oSum x := fun x =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  -- Step A: Pointwise bound `|win0 x - win1 x| ≤ oSum x + 4 * √(T * qSum x)`.
  have hpt : ∀ x : FullExpSample P Enc Sig A.m_notes lam,
      |fullCounterfeitInstWin A lam (viewOf x) x.bv (Sig.verify lam x.pk)
          (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id)) -
        fullCounterfeitInstWin A lam (viewOf x) x.bv
          (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
          (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))| ≤
        oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
    intro x
    set p0 := genFullCounterfeitProb (m_notes := A.m_notes lam)
      (fun _ => Sig.verify lam x.pk)
      (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
      (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k)))
      (reassocFullCounterfeit (Φ₀ x (A.T lam)))
    set pMid := genFullCounterfeitProb (m_notes := A.m_notes lam)
      (fun _ c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
      (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k)))
      (reassocFullCounterfeit (Φ₀ x (A.T lam)))
    set p1 := genFullCounterfeitProb (m_notes := A.m_notes lam)
      (fun _ c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
      (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k)))
      (reassocFullCounterfeit (Φ₁ x))
    have htri : |p0 - p1| ≤ |p0 - pMid| + |pMid - p1| := abs_sub_le p0 pMid p1
    have h1 : |p0 - pMid| ≤ oSum x := by
      have hdiff := abs_genFullCounterfeitProb_pred_diff_le (m_notes := A.m_notes lam)
        (isForgeryPred x.pk x.c)
        (fun _ => Sig.verify lam x.pk)
        (fun _ c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
        (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k)))
        (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
        (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k)))
        (fun k c' σ' hnf => by
          refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
          cases hv : Sig.verify lam x.pk c' σ' with
          | false => simp
          | true =>
            cases hs : (findNoteIdx x.c c').isSome with
            | true => simp
            | false =>
              have htf : isForgeryPred x.pk x.c c' σ' = true :=
                (isForgeryPred_eq_true_iff x.pk x.c c' σ').mpr ⟨hv, hs⟩
              rw [htf] at hnf; exact Bool.noConfusion hnf)
        (reassocFullCounterfeit (Φ₀ x (A.T lam)))
      refine hdiff.trans (le_of_eq ?_)
      refine sum_congr rfl fun k _ => ?_
      let eR : ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) ×
          (FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)) ≃
          (FullVerQuery P Enc Sig lam × Bool ×
            ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam)) :=
        { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
          invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [sum_filter, sum_filter]
      exact Fintype.sum_equiv eR _ _ fun ⟨f, q, v, w⟩ => by
        dsimp only [eR]
        rw [reassocFullCounterfeit_apply]; rfl
    have h2 : |pMid - p1| ≤ 4 * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
      have hn0 : ‖reassocFullCounterfeit (Φ₀ x (A.T lam))‖ = 1 := by
        rw [reassocFullCounterfeit.norm_map]; dsimp only [Φ₀]
        rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have hn1 : ‖reassocFullCounterfeit (Φ₁ x)‖ = 1 := by
        rw [reassocFullCounterfeit.norm_map]; dsimp only [Φ₁]
        rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have hsub := abs_genFullCounterfeitProb_sub_le (m_notes := A.m_notes lam)
        (fun _ c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun k => fullVerSubspaceV (hSVK x (A.ids lam (viewOf x) k)))
        (fun k => fullVerSubspaceW (hSVK x (A.ids lam (viewOf x) k))) hn0 hn1
      have hnorm_eq : ‖reassocFullCounterfeit (Φ₀ x (A.T lam)) - reassocFullCounterfeit (Φ₁ x)‖ =
          ‖Φ₀ x (A.T lam) - Φ₁ x‖ := by
        rw [← map_sub, reassocFullCounterfeit.norm_map]
      rw [hnorm_eq] at hsub
      have hbb := norm_runValue_fullH0_sub_h1_le x.pk x.c
        (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
        (A.U lam (viewOf x))
        (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (A.T lam)
      linarith
    rw [fullCounterfeitInstWin_eq, fullCounterfeitInstWin_eq]
    exact htri.trans (add_le_add h1 h2)
  -- Step B: Express `eufCmaWinProb Sig (fullCounterfeitForger A) lam` via `μ`, `qSum`, `oSum`.
  have hforger_eq : eufCmaWinProb Sig (fullCounterfeitForger A) lam =
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ)⁻¹ *
        ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * (qSum x + oSum x) := by
    have hgame : eufCmaGame Sig (fullCounterfeitForger A) lam =
        μ.bind fun x =>
          ((fullCounterfeitForger A).forge lam x.pk (x.encKeys, x.I_all, x.J_all, x.bv)
            (fun r => (x.c r, x.σ r))).map fun ⟨mStar, σStar⟩ =>
              isForgeryPred x.pk x.c mStar σStar := by
      rw [eufCmaGame_eq]
      unfold fullCounterfeitForger
      dsimp only [μ]
      rw [fullExpSamplePMF_zero_eq]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      exact bind_congr_five _ _ _ _ _ _ _ fun ⟨_, _⟩ _ _ _ _ => rfl
    rw [eufCmaWinProb_eq, hgame, succProb_bind_game, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hsk_cor : mkCorruptedSVKs x.pk (Classical.arbitrary (Sig.SK lam)) x.encKeys x.I_all
        x.J_all = mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all :=
      mkCorruptedSVKs_congr_keys _ _ _ _ _ _ _ (fun _ _ => rfl)
    have hsk_hon : mkHonestSVKs x.pk (Classical.arbitrary (Sig.SK lam)) x.encKeys x.I_all x.J_all =
        mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all := by
      funext id
      refine FullSVK.ext ?_ ?_ ?_ (funext fun i => ?_) (funext fun j => ?_) <;>
        simp [mkHonestSVKs_apply, mkFullSVK_pk, mkFullSVK_I, mkFullSVK_J, mkFullSVK_vKeys,
          mkFullSVK_wKeys]
    have hforge_prob : ((((fullCounterfeitForger A).forge lam x.pk
        (x.encKeys, x.I_all, x.J_all, x.bv) (fun r => (x.c r, x.σ r))).map
        fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal =
        ((A.T lam + A.u lam + 1 : ℕ) : ℝ)⁻¹ * (qSum x + oSum x) := by
      unfold fullCounterfeitForger
      dsimp only
      simp_rw [hsk_cor, hsk_hon]
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      have hcard : ∀ slot : Fin (A.T lam + A.u lam + 1),
          (uniformOfFintype (Fin (A.T lam + A.u lam + 1)) slot).toReal =
            ((A.T lam + A.u lam + 1 : ℕ) : ℝ)⁻¹ := fun slot => by
        rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
      simp_rw [ENNReal.toReal_mul, hcard, ← mul_sum]
      congr 1
      have hsplit_slot : ∀ f : Fin (A.T lam + A.u lam + 1) → ℝ,
          ∑ slot : Fin (A.T lam + A.u lam + 1), f slot =
            (∑ t : Fin (A.T lam), f ⟨t.1, by omega⟩) +
            (∑ k : Fin (A.u lam), f ⟨A.T lam + k.1, by omega⟩) +
            f ⟨A.T lam + A.u lam, by omega⟩ := fun f => by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
        rfl
      rw [hsplit_slot]
      have hΦ_norm : ∀ t, ‖Φ₀ x t‖ = 1 := fun t => by
        dsimp only [Φ₀]; rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have h1 : ∑ t : Fin (A.T lam),
            ((if hT : t.1 < A.T lam then
                measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2)) (Φ₀ x t.1) (hΦ_norm t.1)
              else if hU : t.1 - A.T lam < A.u lam then
                measureMapPMF (fun p => ((p.2.2.1 ⟨t.1 - A.T lam, hU⟩).2.1,
                  (p.2.2.1 ⟨t.1 - A.T lam, hU⟩).2.2)) (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
              else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
              (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = qSum x := by
        refine sum_congr rfl fun t _ => ?_
        simp only [t.isLt, ↓reduceDIte]
        exact measureMapPMF_map_true_toReal _ _ _ _
      have h2 : ∑ k : Fin (A.u lam),
            ((if hT : A.T lam + k.1 < A.T lam then
                measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2))
                  (Φ₀ x (A.T lam + k.1)) (hΦ_norm _)
              else if hU : A.T lam + k.1 - A.T lam < A.u lam then
                measureMapPMF (fun p => ((p.2.2.1 ⟨A.T lam + k.1 - A.T lam, hU⟩).2.1,
                  (p.2.2.1 ⟨A.T lam + k.1 - A.T lam, hU⟩).2.2))
                  (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
              else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
              (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = oSum x := by
        refine sum_congr rfl fun k _ => ?_
        have hnt : ¬ (A.T lam + k.1 < A.T lam) := by omega
        have hku : A.T lam + k.1 - A.T lam < A.u lam := by have := k.isLt; omega
        simp only [hnt, hku, ↓reduceDIte]
        have hfin : (⟨A.T lam + k.1 - A.T lam, hku⟩ : Fin (A.u lam)) = k :=
          Fin.ext (by dsimp; omega)
        simp_rw [hfin]
        exact measureMapPMF_map_true_toReal _ _ _ _
      have h3 : ((if hT : A.T lam + A.u lam < A.T lam then
            measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2))
              (Φ₀ x (A.T lam + A.u lam)) (hΦ_norm _)
          else if hU : A.T lam + A.u lam - A.T lam < A.u lam then
            measureMapPMF (fun p => ((p.2.2.1 ⟨A.T lam + A.u lam - A.T lam, hU⟩).2.1,
              (p.2.2.1 ⟨A.T lam + A.u lam - A.T lam, hU⟩).2.2))
              (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
          else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
          (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = 0 := by
        have hnt : ¬ (A.T lam + A.u lam < A.T lam) := by omega
        have hnu : ¬ (A.T lam + A.u lam - A.T lam < A.u lam) := by omega
        simp only [hnt, hnu, ↓reduceDIte, PMF.pure_map, PMF.pure_apply]
        have hnf : isForgeryPred x.pk x.c (x.c ⟨0, A.m_notes_pos lam⟩)
            (x.σ ⟨0, A.m_notes_pos lam⟩) = false := by
          unfold isForgeryPred
          have hdec : decide (∀ r : Fin (A.m_notes lam),
              x.c ⟨0, A.m_notes_pos lam⟩ ≠ x.c r) = false := by
            rw [decide_eq_false_iff_not]; push Not; exact ⟨⟨0, A.m_notes_pos lam⟩, rfl⟩
          simp [hdec]
        simp [hnf]
      rw [h1, h2, h3, add_zero]
    rw [hforge_prob]; ring
  -- Step C: Combine pointwise bound, Jensen for `√`, and `hforger_eq`.
  have hdiff : |fullH0CounterfeitWin A lam - fullH1CounterfeitWin A lam| ≤
      ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * (oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x)) := by
    rw [fullH0CounterfeitWin_eq, fullH1CounterfeitWin_eq,
      fullExpGame_eq_bind_sample, fullExpGame_eq_bind_sample]
    exact abs_succProb_bind_bernoulli_sub_le μ _ _ _ _ _ _ _ (fun x _ => hpt x)
  have hEQ_nn : 0 ≤ ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x :=
    sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hqSum_nn x)
  have hEO_nn : 0 ≤ ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x :=
    sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hoSum_nn x)
  have htot_eq : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x +
      ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x =
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ) * eufCmaWinProb Sig (fullCounterfeitForger A) lam := by
    rw [← sum_add_distrib]
    simp_rw [← mul_add]
    rw [hforger_eq]
    have hpos : ((A.T lam + A.u lam + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hO_le : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x ≤
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ) * eufCmaWinProb Sig (fullCounterfeitForger A) lam := by
    linarith
  have hQ_le : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x ≤
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ) * eufCmaWinProb Sig (fullCounterfeitForger A) lam := by
    linarith
  have hjens : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * Real.sqrt ((A.T lam : ℝ) * qSum x) ≤
      Real.sqrt ((A.T lam : ℝ) * ((A.T lam + A.u lam + 1 : ℕ) : ℝ) *
        eufCmaWinProb Sig (fullCounterfeitForger A) lam) := by
    refine (jensen_sqrt_pmf μ (fun x => (A.T lam : ℝ) * qSum x)
      (fun x => mul_nonneg (Nat.cast_nonneg _) (hqSum_nn x))).trans ?_
    refine Real.sqrt_le_sqrt ?_
    have hpull : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * ((A.T lam : ℝ) * qSum x) =
        (A.T lam : ℝ) * ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
    rw [hpull, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
  refine hdiff.trans ?_
  have hexp : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
      (μ x).toReal * (oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x)) =
      (∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x) +
      4 * ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
    simp_rw [mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← mul_sum]
  rw [hexp]
  linarith

/-- Explicit EUF-CMA forger extracted from a Full FQM sabotage adversary `A` (`main.tex:644`). -/
noncomputable def fullSabotageForger {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) : EUFCMAForger Sig where
  q := A.m_notes
  q_poly := A.m_notes_poly
  State lam :=
    (Fin (2 * P.m lam) → Enc.Key lam) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
  chooseMsgs lam _pk :=
    have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
      (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
          (Cslib.Probability.PMF.pi fun _ : Fin (A.m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
              (Cslib.Probability.PMF.pi fun r : Fin (A.m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (encKeys idx) ((bv r).realVec idx)).map fun c =>
                    ((encKeys, I_all, J_all, bv), c)
  forge lam pk st signedMsgs :=
    let encKeys := st.1
    let I_all := st.2.1
    let J_all := st.2.2.1
    let bv := st.2.2.2
    let skDummy : Sig.SK lam := Classical.arbitrary _
    let view : FullAdvView P Enc Sig A.m_notes lam :=
      (mkCorruptedSVKs pk skDummy encKeys I_all J_all, signedMsgs)
    let honestSVKs := mkHonestSVKs pk skDummy encKeys I_all J_all
    let O₀ := genFullVerOracle (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id))
    let Φ : ℕ → FullSabotageState P Enc Sig (A.W₀ lam) lam := fun t =>
      runValue phaseStep (A.U lam view)
        (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O₀ t
    have hnorm : ∀ t, ‖Φ t‖ = 1 := fun t => by
      dsimp only [Φ]
      rw [norm_runValue, (A.E lam view).norm_map, norm_multiSubspaceState]
    (uniformOfFintype (Fin (A.T lam + 2))).bind fun slot =>
      if hT : slot.1 < A.T lam then
        measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2)) (Φ slot.1) (hnorm slot.1)
      else if slot.1 = A.T lam then
        measureMapPMF (fun p => (p.2.2.1.2.1, p.2.2.1.2.2)) (Φ (A.T lam)) (hnorm (A.T lam))
      else
        PMF.pure (signedMsgs ⟨0, A.m_notes_pos lam⟩)

/-- **Hybrid `h0 → h1` (Sabotage, `main.tex:640, 644`)**: unconditional O2H / BBBV reduction
bounding `|fullH0SabWin A lam - fullH1SabWin A lam|` by the EUF-CMA forgery probability of
`fullSabotageForger A`. -/
theorem fullFQM_h0_h1_sabotage {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    |fullH0SabWin A lam - fullH1SabWin A lam| ≤
      ((A.T lam + 2 : ℕ) : ℝ) * eufCmaWinProb Sig (fullSabotageForger A) lam +
      4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + 2 : ℕ) : ℝ) *
        eufCmaWinProb Sig (fullSabotageForger A) lam) := by
  classical
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig A.m_notes lam 0
  let viewOf : FullExpSample P Enc Sig A.m_notes lam → FullAdvView P Enc Sig A.m_notes lam :=
    fun x => (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
  let hSVK : FullExpSample P Enc Sig A.m_notes lam → Fin (P.N lam - P.C lam) →
      FullSVK P Enc Sig lam := fun x => mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all
  let O₀ : FullExpSample P Enc Sig A.m_notes lam → FullVerQuery P Enc Sig lam → Bool := fun x =>
    genFullVerOracle (Sig.verify lam x.pk)
      (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
  let O₁ : FullExpSample P Enc Sig A.m_notes lam → FullVerQuery P Enc Sig lam → Bool := fun x =>
    genFullVerOracle (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
  let Φ₀ : FullExpSample P Enc Sig A.m_notes lam → ℕ →
      FullSabotageState P Enc Sig (A.W₀ lam) lam := fun x t =>
    runValue phaseStep (A.U lam (viewOf x))
      (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (O₀ x) t
  let Φ₁ : FullExpSample P Enc Sig A.m_notes lam →
      FullSabotageState P Enc Sig (A.W₀ lam) lam := fun x =>
    runValue phaseStep (A.U lam (viewOf x))
      (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (O₁ x) (A.T lam)
  let qSum : FullExpSample P Enc Sig A.m_notes lam → ℝ := fun x =>
    ∑ t : Fin (A.T lam), ∑ p : FullVerQuery P Enc Sig lam × Bool ×
        (FullNoteBasis P Enc Sig lam × A.W₀ lam) with
        isForgeryPred x.pk x.c p.1.2.2.2.1 p.1.2.2.2.2 = true,
      ‖(Φ₀ x t.1).ofLp p‖ ^ 2
  let oSum : FullExpSample P Enc Sig A.m_notes lam → ℝ := fun x =>
    ∑ p : FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × A.W₀ lam) with
        isForgeryPred x.pk x.c p.2.2.1.2.1 p.2.2.1.2.2 = true,
      ‖(Φ₀ x (A.T lam)).ofLp p‖ ^ 2
  have hqSum_nn : ∀ x, 0 ≤ qSum x := fun x =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hoSum_nn : ∀ x, 0 ≤ oSum x := fun x => sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ x : FullExpSample P Enc Sig A.m_notes lam,
      |fullSabInstWin A lam (viewOf x) x.bv (Sig.verify lam x.pk)
          (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id)) -
        fullSabInstWin A lam (viewOf x) x.bv
          (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
          (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))| ≤
        oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
    intro x
    set p0 := genFullSabProb (Sig.verify lam x.pk)
      (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x))))
      (reassocFullSab (Φ₀ x (A.T lam)))
    set pMid := genFullSabProb
      (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x))))
      (reassocFullSab (Φ₀ x (A.T lam)))
    set p1 := genFullSabProb
      (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
      (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
      (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
      (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x))))
      (reassocFullSab (Φ₁ x))
    have htri : |p0 - p1| ≤ |p0 - pMid| + |pMid - p1| := abs_sub_le p0 pMid p1
    have h1 : |p0 - pMid| ≤ oSum x := by
      have hdiff := abs_genFullSabProb_pred_diff_le (isForgeryPred x.pk x.c)
        (Sig.verify lam x.pk)
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x))))
        (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x))))
        (fun c' σ' hnf => by
          refine ⟨?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          cases hv : Sig.verify lam x.pk c' σ' with
          | false => simp
          | true =>
            cases hs : (findNoteIdx x.c c').isSome with
            | true => simp
            | false =>
              have htf : isForgeryPred x.pk x.c c' σ' = true :=
                (isForgeryPred_eq_true_iff x.pk x.c c' σ').mpr ⟨hv, hs⟩
              rw [htf] at hnf; exact Bool.noConfusion hnf)
        (reassocFullSab (Φ₀ x (A.T lam)))
      refine hdiff.trans (le_of_eq ?_)
      let eR : (FullNoteBasis P Enc Sig lam ×
          (FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)) ≃
          (FullVerQuery P Enc Sig lam × Bool × (FullNoteBasis P Enc Sig lam × A.W₀ lam)) :=
        { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
          invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      dsimp only [oSum]
      rw [sum_filter, sum_filter]
      exact Fintype.sum_equiv eR _ _ fun ⟨f, q, v, w⟩ => by
        dsimp only [eR]
        rw [reassocFullSab_apply]; rfl
    have h2 : |pMid - p1| ≤ 4 * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
      have hn0 : ‖reassocFullSab (Φ₀ x (A.T lam))‖ = 1 := by
        rw [reassocFullSab.norm_map]; dsimp only [Φ₀]
        rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have hn1 : ‖reassocFullSab (Φ₁ x)‖ = 1 := by
        rw [reassocFullSab.norm_map]; dsimp only [Φ₁]
        rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have hsub := abs_genFullSabProb_sub_le
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fullVerSubspaceV (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₁ lam (viewOf x))))
        (fullVerSubspaceV (hSVK x (A.id₂ lam (viewOf x))))
        (fullVerSubspaceW (hSVK x (A.id₂ lam (viewOf x)))) hn0 hn1
      have hnorm_eq : ‖reassocFullSab (Φ₀ x (A.T lam)) - reassocFullSab (Φ₁ x)‖ =
          ‖Φ₀ x (A.T lam) - Φ₁ x‖ := by
        rw [← map_sub, reassocFullSab.norm_map]
      rw [hnorm_eq] at hsub
      have hbb := norm_runValue_fullH0_sub_h1_le x.pk x.c
        (fun id => fullVerSubspaceV (hSVK x id)) (fun id => fullVerSubspaceW (hSVK x id))
        (A.U lam (viewOf x))
        (A.E lam (viewOf x) (multiSubspaceState (fun r => (x.bv r).A))) (A.T lam)
      linarith
    rw [fullSabInstWin_eq, fullSabInstWin_eq]
    exact htri.trans (add_le_add h1 h2)
  have hforger_eq : eufCmaWinProb Sig (fullSabotageForger A) lam =
      ((A.T lam + 2 : ℕ) : ℝ)⁻¹ *
        ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * (qSum x + oSum x) := by
    have hgame : eufCmaGame Sig (fullSabotageForger A) lam =
        μ.bind fun x =>
          ((fullSabotageForger A).forge lam x.pk (x.encKeys, x.I_all, x.J_all, x.bv)
            (fun r => (x.c r, x.σ r))).map fun ⟨mStar, σStar⟩ =>
              isForgeryPred x.pk x.c mStar σStar := by
      rw [eufCmaGame_eq]
      unfold fullSabotageForger
      dsimp only [μ]
      rw [fullExpSamplePMF_zero_eq]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      exact bind_congr_five _ _ _ _ _ _ _ fun ⟨_, _⟩ _ _ _ _ => rfl
    rw [eufCmaWinProb_eq, hgame, succProb_bind_game, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hsk_cor : mkCorruptedSVKs x.pk (Classical.arbitrary (Sig.SK lam)) x.encKeys x.I_all
        x.J_all = mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all :=
      mkCorruptedSVKs_congr_keys _ _ _ _ _ _ _ (fun _ _ => rfl)
    have hsk_hon : mkHonestSVKs x.pk (Classical.arbitrary (Sig.SK lam)) x.encKeys x.I_all x.J_all =
        mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all := by
      funext id
      refine FullSVK.ext ?_ ?_ ?_ (funext fun i => ?_) (funext fun j => ?_) <;>
        simp [mkHonestSVKs_apply, mkFullSVK_pk, mkFullSVK_I, mkFullSVK_J, mkFullSVK_vKeys,
          mkFullSVK_wKeys]
    have hforge_prob : ((((fullSabotageForger A).forge lam x.pk
        (x.encKeys, x.I_all, x.J_all, x.bv) (fun r => (x.c r, x.σ r))).map
        fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal =
        ((A.T lam + 2 : ℕ) : ℝ)⁻¹ * (qSum x + oSum x) := by
      unfold fullSabotageForger
      dsimp only
      simp_rw [hsk_cor, hsk_hon]
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      have hcard : ∀ slot : Fin (A.T lam + 2),
          (uniformOfFintype (Fin (A.T lam + 2)) slot).toReal = ((A.T lam + 2 : ℕ) : ℝ)⁻¹ :=
        fun slot => by
          rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
      simp_rw [ENNReal.toReal_mul, hcard, ← mul_sum]
      congr 1
      have hsplit_slot : ∀ f : Fin (A.T lam + 2) → ℝ,
          ∑ slot : Fin (A.T lam + 2), f slot =
            (∑ t : Fin (A.T lam), f ⟨t.1, by omega⟩) +
            f ⟨A.T lam, by omega⟩ + f ⟨A.T lam + 1, by omega⟩ := fun f => by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit_slot]
      have hΦ_norm : ∀ t, ‖Φ₀ x t‖ = 1 := fun t => by
        dsimp only [Φ₀]; rw [norm_runValue, (A.E lam (viewOf x)).norm_map, norm_multiSubspaceState]
      have h1 : ∑ t : Fin (A.T lam),
            ((if hT : t.1 < A.T lam then
                measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2)) (Φ₀ x t.1) (hΦ_norm t.1)
              else if t.1 = A.T lam then
                measureMapPMF (fun p => (p.2.2.1.2.1, p.2.2.1.2.2))
                  (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
              else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
              (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = qSum x := by
        refine sum_congr rfl fun t _ => ?_
        simp only [t.isLt, ↓reduceDIte]
        exact measureMapPMF_map_true_toReal _ _ _ _
      have h2 : ((if hT : A.T lam < A.T lam then
            measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2))
              (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
          else if A.T lam = A.T lam then
            measureMapPMF (fun p => (p.2.2.1.2.1, p.2.2.1.2.2))
              (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
          else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
          (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = oSum x := by
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        exact measureMapPMF_map_true_toReal _ _ _ _
      have h3 : ((if hT : A.T lam + 1 < A.T lam then
            measureMapPMF (fun p => (p.1.2.2.2.1, p.1.2.2.2.2))
              (Φ₀ x (A.T lam + 1)) (hΦ_norm _)
          else if A.T lam + 1 = A.T lam then
            measureMapPMF (fun p => (p.2.2.1.2.1, p.2.2.1.2.2))
              (Φ₀ x (A.T lam)) (hΦ_norm (A.T lam))
          else PMF.pure (x.c ⟨0, A.m_notes_pos lam⟩, x.σ ⟨0, A.m_notes_pos lam⟩)).map
          (fun p => isForgeryPred x.pk x.c p.1 p.2) true).toReal = 0 := by
        have hnt : ¬ (A.T lam + 1 < A.T lam) := by omega
        have hne : ¬ (A.T lam + 1 = A.T lam) := by omega
        simp only [hnt, hne, ↓reduceDIte, ↓reduceIte, PMF.pure_map, PMF.pure_apply]
        have hnf : isForgeryPred x.pk x.c (x.c ⟨0, A.m_notes_pos lam⟩)
            (x.σ ⟨0, A.m_notes_pos lam⟩) = false := by
          unfold isForgeryPred
          have hdec : decide (∀ r : Fin (A.m_notes lam),
              x.c ⟨0, A.m_notes_pos lam⟩ ≠ x.c r) = false := by
            rw [decide_eq_false_iff_not]; push Not; exact ⟨⟨0, A.m_notes_pos lam⟩, rfl⟩
          simp [hdec]
        simp [hnf]
      rw [h1, h2, h3, add_zero]
    rw [hforge_prob]; ring
  have hdiff : |fullH0SabWin A lam - fullH1SabWin A lam| ≤
      ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * (oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x)) := by
    rw [fullH0SabWin_eq, fullH1SabWin_eq,
      fullExpGame_eq_bind_sample, fullExpGame_eq_bind_sample]
    exact abs_succProb_bind_bernoulli_sub_le μ _ _ _ _ _ _ _ (fun x _ => hpt x)
  have hEQ_nn : 0 ≤ ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x :=
    sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hqSum_nn x)
  have hEO_nn : 0 ≤ ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x :=
    sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hoSum_nn x)
  have htot_eq : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x +
      ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x =
      ((A.T lam + 2 : ℕ) : ℝ) * eufCmaWinProb Sig (fullSabotageForger A) lam := by
    rw [← sum_add_distrib]
    simp_rw [← mul_add]
    rw [hforger_eq]
    have hpos : ((A.T lam + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hO_le : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x ≤
      ((A.T lam + 2 : ℕ) : ℝ) * eufCmaWinProb Sig (fullSabotageForger A) lam := by linarith
  have hQ_le : ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x ≤
      ((A.T lam + 2 : ℕ) : ℝ) * eufCmaWinProb Sig (fullSabotageForger A) lam := by linarith
  have hjens : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * Real.sqrt ((A.T lam : ℝ) * qSum x) ≤
      Real.sqrt ((A.T lam : ℝ) * ((A.T lam + 2 : ℕ) : ℝ) *
        eufCmaWinProb Sig (fullSabotageForger A) lam) := by
    refine (jensen_sqrt_pmf μ (fun x => (A.T lam : ℝ) * qSum x)
      (fun x => mul_nonneg (Nat.cast_nonneg _) (hqSum_nn x))).trans ?_
    refine Real.sqrt_le_sqrt ?_
    have hpull : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * ((A.T lam : ℝ) * qSum x) =
        (A.T lam : ℝ) * ∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * qSum x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
    rw [hpull, mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
  refine hdiff.trans ?_
  have hexp : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
      (μ x).toReal * (oSum x + 4 * Real.sqrt ((A.T lam : ℝ) * qSum x)) =
      (∑ x : FullExpSample P Enc Sig A.m_notes lam, (μ x).toReal * oSum x) +
      4 * ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * Real.sqrt ((A.T lam : ℝ) * qSum x) := by
    simp_rw [mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← mul_sum]
  rw [hexp]
  linarith

private theorem of_decide_eq_true_any {p : Prop} {d : Decidable p}
    (h : @decide p d = true) : p :=
  @of_decide_eq_true p d h

private theorem runValue_id_ofLp_ne_zero {ι W : Type*} [Fintype ι] [Fintype W]
    (ψ₀ : ValueState ι Bool W) (O : ι → Bool) (t : ℕ) (p : ι × Bool × W)
    (h : (runValue phaseStep (fun _ => LinearIsometry.id) ψ₀ O t).ofLp p ≠ 0) :
    ψ₀.ofLp p ≠ 0 := by
  rcases p with ⟨q, v, w⟩
  induction t with
  | zero => exact h
  | succ t ih =>
    apply ih
    intro hz
    apply h
    change (valueOracle phaseStep O (runValue phaseStep (fun _ => LinearIsometry.id) ψ₀ O t)).ofLp
      (q, v, w) = 0
    rw [valueOracle_apply]
    cases O q <;> cases v <;> simp [phaseStep, hz]

/-- If a Full FQM counterfeiting adversary uses identity step unitaries and its input embedding
is supported solely on basis elements carrying minted ciphertext tuples in the query and output
registers, then its extracted EUF-CMA forger `fullCounterfeitForger A` has win probability `0`. -/
theorem eufCmaWinProb_fullCounterfeitForger_eq_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (hU : ∀ view t, A.U lam view t = LinearIsometry.id)
    (hE_q : ∀ view ψ p, (A.E lam view ψ).ofLp p ≠ 0 → ∃ r, p.1.2.2.2.1 = (view.2 r).1)
    (hE_o : ∀ view ψ p k, (A.E lam view ψ).ofLp p ≠ 0 → ∃ r, (p.2.2.1 k).2.1 = (view.2 r).1) :
    eufCmaWinProb Sig (fullCounterfeitForger A) lam = 0 := by
  rw [eufCmaWinProb_eq, coe_succProbability, eufCmaGame_eq]
  suffices h0 : (((Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
      ((fullCounterfeitForger A).chooseMsgs lam pk).bind fun ⟨st, msgs⟩ =>
        (Cslib.Probability.PMF.pi fun r : Fin ((fullCounterfeitForger A).q lam) =>
          Sig.sign lam sk (msgs r)).bind fun sigs =>
          ((fullCounterfeitForger A).forge lam pk st (fun r => (msgs r, sigs r))).map
            fun ⟨mStar, σStar⟩ =>
              Sig.verify lam pk mStar σStar &&
                decide (∀ r : Fin ((fullCounterfeitForger A).q lam), mStar ≠ msgs r)) true) = 0 by
    rw [h0, ENNReal.toReal_zero]
  rw [PMF.bind_apply, tsum_eq_zero_iff]; rintro ⟨pk, sk⟩
  rw [mul_eq_zero]; right
  rw [PMF.bind_apply, tsum_eq_zero_iff]; rintro ⟨st, msgs⟩
  rw [mul_eq_zero]; right
  rw [PMF.bind_apply, tsum_eq_zero_iff]; intro sigs
  rw [mul_eq_zero]; right
  unfold fullCounterfeitForger; dsimp only
  rw [PMF.map_bind, PMF.bind_apply, tsum_eq_zero_iff]; intro slot
  rw [mul_eq_zero]; right
  set view : FullAdvView P Enc Sig A.m_notes lam :=
    (mkCorruptedSVKs pk (Classical.arbitrary _) st.1 st.2.1 st.2.2.1, fun r => (msgs r, sigs r))
  have hUeq : A.U lam view = fun _ => LinearIsometry.id := funext (hU view)
  have hmeas_zero : ∀ {α : Type} [Fintype α] (proj : α → (Fin (2 * P.m lam) → Enc.CT lam) ×
      Sig.Sig lam) (φ : EuclideanSpace ℂ α) (hφ : ‖φ‖ = 1)
      (g : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam → Bool),
      (∀ x, g x = true → ∀ r : Fin (A.m_notes lam), x.1 ≠ msgs r) →
      (∀ p, φ.ofLp p ≠ 0 → ∃ r, (proj p).1 = msgs r) →
      ((measureMapPMF proj φ hφ).map g) true = 0 := by
    intro α _ proj φ hφ g hg hsupp
    have htoR : (((measureMapPMF proj φ hφ).map g) true).toReal = 0 := by
      rw [measureMapPMF_map_true_toReal]
      refine sum_eq_zero fun p hp => ?_
      have hne := hg (proj p) (mem_filter.mp hp).2
      have hzp : φ.ofLp p = 0 := by
        by_contra hnz
        rcases hsupp p hnz with ⟨r, hr⟩
        exact hne r hr
      simp [hzp]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoR |>.resolve_right (PMF.apply_ne_top _ _)
  split_ifs with hT hU'
  · refine hmeas_zero _ _ _ _ ?_ fun p hp => ?_
    · intro x hx
      rw [Bool.and_eq_true] at hx
      exact of_decide_eq_true_any hx.2
    · rw [hUeq] at hp
      exact hE_q view _ p (runValue_id_ofLp_ne_zero _ _ _ p hp)
  · refine hmeas_zero _ _ _ _ ?_ fun p hp => ?_
    · intro x hx
      rw [Bool.and_eq_true] at hx
      exact of_decide_eq_true_any hx.2
    · rw [hUeq] at hp
      exact hE_o view _ p ⟨slot.1 - A.T lam, hU'⟩ (runValue_id_ofLp_ne_zero _ _ _ p hp)
  · rw [PMF.pure_map, PMF.pure_apply]
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_and, not_forall, not_not]
    exact fun _ => ⟨⟨0, A.m_notes_pos lam⟩, rfl⟩

/-- If a Full FQM sabotage adversary uses identity step unitaries and its input embedding is
supported solely on basis elements carrying minted ciphertext tuples in the query and output
registers, then its extracted EUF-CMA forger `fullSabotageForger A` has win probability `0`. -/
theorem eufCmaWinProb_fullSabotageForger_eq_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (hU : ∀ view t, A.U lam view t = LinearIsometry.id)
    (hE_q : ∀ view ψ p, (A.E lam view ψ).ofLp p ≠ 0 → ∃ r, p.1.2.2.2.1 = (view.2 r).1)
    (hE_o : ∀ view ψ p, (A.E lam view ψ).ofLp p ≠ 0 → ∃ r, p.2.2.1.2.1 = (view.2 r).1) :
    eufCmaWinProb Sig (fullSabotageForger A) lam = 0 := by
  rw [eufCmaWinProb_eq, coe_succProbability, eufCmaGame_eq]
  suffices h0 : (((Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
      ((fullSabotageForger A).chooseMsgs lam pk).bind fun ⟨st, msgs⟩ =>
        (Cslib.Probability.PMF.pi fun r : Fin ((fullSabotageForger A).q lam) =>
          Sig.sign lam sk (msgs r)).bind fun sigs =>
          ((fullSabotageForger A).forge lam pk st (fun r => (msgs r, sigs r))).map
            fun ⟨mStar, σStar⟩ =>
              Sig.verify lam pk mStar σStar &&
                decide (∀ r : Fin ((fullSabotageForger A).q lam), mStar ≠ msgs r)) true) = 0 by
    rw [h0, ENNReal.toReal_zero]
  rw [PMF.bind_apply, tsum_eq_zero_iff]; rintro ⟨pk, sk⟩
  rw [mul_eq_zero]; right
  rw [PMF.bind_apply, tsum_eq_zero_iff]; rintro ⟨st, msgs⟩
  rw [mul_eq_zero]; right
  rw [PMF.bind_apply, tsum_eq_zero_iff]; intro sigs
  rw [mul_eq_zero]; right
  unfold fullSabotageForger; dsimp only
  rw [PMF.map_bind, PMF.bind_apply, tsum_eq_zero_iff]; intro slot
  rw [mul_eq_zero]; right
  set view : FullAdvView P Enc Sig A.m_notes lam :=
    (mkCorruptedSVKs pk (Classical.arbitrary _) st.1 st.2.1 st.2.2.1, fun r => (msgs r, sigs r))
  have hUeq : A.U lam view = fun _ => LinearIsometry.id := funext (hU view)
  have hmeas_zero : ∀ {α : Type} [Fintype α] (proj : α → (Fin (2 * P.m lam) → Enc.CT lam) ×
      Sig.Sig lam) (φ : EuclideanSpace ℂ α) (hφ : ‖φ‖ = 1)
      (g : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam → Bool),
      (∀ x, g x = true → ∀ r : Fin (A.m_notes lam), x.1 ≠ msgs r) →
      (∀ p, φ.ofLp p ≠ 0 → ∃ r, (proj p).1 = msgs r) →
      ((measureMapPMF proj φ hφ).map g) true = 0 := by
    intro α _ proj φ hφ g hg hsupp
    have htoR : (((measureMapPMF proj φ hφ).map g) true).toReal = 0 := by
      rw [measureMapPMF_map_true_toReal]
      refine sum_eq_zero fun p hp => ?_
      have hne := hg (proj p) (mem_filter.mp hp).2
      have hzp : φ.ofLp p = 0 := by
        by_contra hnz
        rcases hsupp p hnz with ⟨r, hr⟩
        exact hne r hr
      simp [hzp]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoR |>.resolve_right (PMF.apply_ne_top _ _)
  split_ifs with hT hU'
  · refine hmeas_zero _ _ _ _ ?_ fun p hp => ?_
    · intro x hx
      rw [Bool.and_eq_true] at hx
      exact of_decide_eq_true_any hx.2
    · rw [hUeq] at hp
      exact hE_q view _ p (runValue_id_ofLp_ne_zero _ _ _ p hp)
  · refine hmeas_zero _ _ _ _ ?_ fun p hp => ?_
    · intro x hx
      rw [Bool.and_eq_true] at hx
      exact of_decide_eq_true_any hx.2
    · rw [hUeq] at hp
      exact hE_o view _ p (runValue_id_ofLp_ne_zero _ _ _ p hp)
  · rw [PMF.pure_map, PMF.pure_apply]
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_and, not_forall, not_not]
    exact fun _ => ⟨⟨0, A.m_notes_pos lam⟩, rfl⟩

end Papers.arxiv_2110_09733
