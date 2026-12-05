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

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2110_09733.Subspaces
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definition of Franchised Quantum Money (Section 3)

This module formalizes Section 3 (`main.tex:233-324`) of Roberts–Zhandry:

* `FQMScheme`: syntax of a franchised quantum money scheme `(Setup, Franchise, Mint, Ver)`
  operating on finite-dimensional banknote Hilbert spaces `EuclideanSpace ℂ (NoteBasis lam)` with
  complete quantum verification measurements (`verOp`, `verOp_complete`).
* `FQMScheme.verAcceptProb`, `FQMScheme.verPostDensity`, and `FQMScheme.IsCorrect`
  (Definition `def:correctness`, `main.tex:272-279`), using `Cslib.Quantum.traceDistance`.
* Entangled `u`-banknote counterfeiting win probability `counterfeitWinProb`
  (Definition `def:security_count`, `main.tex:283-306`) and sequential two-verifier sabotage win
  probability `sabotageWinProb` (Definition `def:security_sab`, `main.tex:310-324`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto
open scoped BigOperators NNReal ENNReal

/-! ### Franchised Quantum Money scheme syntax and correctness -/

/-- Syntax of a franchised quantum money (FQM) scheme (`main.tex:250-268`), parameterized by
security parameter `lam : ℕ` and number of distributed verification keys `N : ℕ`. -/
structure FQMScheme where
  /-- Master secret key space. -/
  MSK : ℕ → ℕ → Type
  /-- Secret verification key space. -/
  SVK : ℕ → ℕ → Type
  /-- Computational basis of the banknote Hilbert space. -/
  NoteBasis : ℕ → Type
  /-- Measurement outcome space of `Ver`. -/
  VerOutcome : ℕ → Type
  /-- Finiteness of the banknote basis. -/
  [instFintypeNote : ∀ lam, Fintype (NoteBasis lam)]
  /-- Decidable equality on the banknote basis. -/
  [instDecEqNote : ∀ lam, DecidableEq (NoteBasis lam)]
  /-- Finiteness of the verification outcome space. -/
  [instFintypeOut : ∀ lam, Fintype (VerOutcome lam)]
  /-- Decidable equality on the verification outcome space. -/
  [instDecEqOut : ∀ lam, DecidableEq (VerOutcome lam)]
  /-- Predicate determining whether a measurement outcome accepts (`true`) or rejects (`false`). -/
  verAccept : ∀ lam, VerOutcome lam → Bool
  /-- `Setup(1^λ)` sampling a master secret key. -/
  setup : ∀ lam N, PMF (MSK lam N)
  /-- `Franchise(msk)` sampling the secret verification key for user `id ∈ Fin N`. -/
  franchise : ∀ lam N, MSK lam N → Fin N → PMF (SVK lam N)
  /-- `Mint(msk)` sampling a valid pure banknote state `|$⟩`. -/
  mint : ∀ lam N, MSK lam N → PMF (EuclideanSpace ℂ (NoteBasis lam))
  /-- Every minted banknote is a unit vector. -/
  mint_norm : ∀ lam N msk ψ, ψ ∈ (mint lam N msk).support → ‖ψ‖ = 1
  /-- Kraus / measurement branch operators of `Ver(svk, ·)`. -/
  verOp : ∀ lam N, SVK lam N → VerOutcome lam →
    (EuclideanSpace ℂ (NoteBasis lam) →ₗ[ℂ] EuclideanSpace ℂ (NoteBasis lam))
  /-- Measurement completeness `∑ ω, ‖verOp svk ω ψ‖² = ‖ψ‖²`. -/
  verOp_complete : ∀ lam N svk ψ,
    ∑ ω : VerOutcome lam, ‖verOp lam N svk ω ψ‖ ^ 2 = ‖ψ‖ ^ 2

instance (F : FQMScheme) (lam : ℕ) : Fintype (F.NoteBasis lam) := F.instFintypeNote lam
instance (F : FQMScheme) (lam : ℕ) : DecidableEq (F.NoteBasis lam) := F.instDecEqNote lam
instance (F : FQMScheme) (lam : ℕ) : Fintype (F.VerOutcome lam) := F.instFintypeOut lam
instance (F : FQMScheme) (lam : ℕ) : DecidableEq (F.VerOutcome lam) := F.instDecEqOut lam

namespace FQMScheme

/-- Acceptance probability of `Ver(svk, ψ)` on a purported banknote `ψ`. -/
noncomputable def verAcceptProb (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) : ℝ :=
  ∑ ω : F.VerOutcome lam with F.verAccept lam ω = true, ‖F.verOp lam N svk ω ψ‖ ^ 2

/-- Post-verification density matrix of `Ver(svk, ψ)` after tracing out the outcome register. -/
noncomputable def verPostDensity (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) :
    Matrix (F.NoteBasis lam) (F.NoteBasis lam) ℂ :=
  ∑ ω : F.VerOutcome lam, pureState (F.verOp lam N svk ω ψ)

theorem verAcceptProb_eq (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) :
    F.verAcceptProb lam N svk ψ =
      ∑ ω : F.VerOutcome lam with F.verAccept lam ω = true, ‖F.verOp lam N svk ω ψ‖ ^ 2 := by
  rfl

theorem verPostDensity_eq (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) :
    F.verPostDensity lam N svk ψ =
      ∑ ω : F.VerOutcome lam, pureState (F.verOp lam N svk ω ψ) := by
  rfl

theorem verAcceptProb_nonneg (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) :
    0 ≤ F.verAcceptProb lam N svk ψ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem verAcceptProb_le_norm_sq (F : FQMScheme) (lam N : ℕ) (svk : F.SVK lam N)
    (ψ : EuclideanSpace ℂ (F.NoteBasis lam)) :
    F.verAcceptProb lam N svk ψ ≤ ‖ψ‖ ^ 2 := by
  rw [verAcceptProb, ← F.verOp_complete lam N svk ψ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)

/-- Expected rejection probability of a freshly minted banknote under `Ver(svk_{id}, |$)`. -/
noncomputable def expectedRejectProb (F : FQMScheme) (lam N : ℕ) (id : Fin N) : ℝ≥0 :=
  ENNReal.toNNReal <|
    ∑' msk : F.MSK lam N, F.setup lam N msk *
      ∑' svk : F.SVK lam N, F.franchise lam N msk id svk *
        ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam N msk ψ *
          ENNReal.ofReal (1 - F.verAcceptProb lam N svk ψ)

/-- Expected trace distance `T(|$⟩⟨$|, Ver(svk_{id}, |$))` between a freshly minted banknote and
its post-verification state. -/
noncomputable def expectedTraceDist (F : FQMScheme) (lam N : ℕ) (id : Fin N) : ℝ≥0 :=
  ENNReal.toNNReal <|
    ∑' msk : F.MSK lam N, F.setup lam N msk *
      ∑' svk : F.SVK lam N, F.franchise lam N msk id svk *
        ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam N msk ψ *
          ENNReal.ofReal (traceDistance (pureState ψ) (F.verPostDensity lam N svk ψ))

/-- **Correctness of an FQM scheme** (Definition `def:correctness`, `main.tex:272-279`):
for every polynomially bounded `N, C : ℕ → ℕ` (with `∀ lam, 0 < N lam`) and every verifier index
`id : ∀ lam, Fin (N lam)`, both the rejection probability and the trace distance between `|$⟩` and
its post-verification state are negligible in `λ`. -/
def IsCorrect (F : FQMScheme) : Prop :=
  ∀ (N C : ℕ → ℕ), Cslib.PolynomiallyBounded N → Cslib.PolynomiallyBounded C →
    (hN : ∀ lam, 0 < N lam) →
    ∀ (id : ∀ lam, Fin (N lam)),
      Negligible (fun lam => F.expectedRejectProb lam (N lam) (id lam)) ∧
      Negligible (fun lam => F.expectedTraceDist lam (N lam) (id lam))

/-- Perfect correctness on the full support implies `FQMScheme.IsCorrect`. -/
theorem isCorrect_of_perfect (F : FQMScheme)
    (hacc : ∀ lam N (id : Fin N) msk, msk ∈ (F.setup lam N).support →
      ∀ svk, svk ∈ (F.franchise lam N msk id).support →
      ∀ ψ, ψ ∈ (F.mint lam N msk).support → F.verAcceptProb lam N svk ψ = 1)
    (htd : ∀ lam N (id : Fin N) msk, msk ∈ (F.setup lam N).support →
      ∀ svk, svk ∈ (F.franchise lam N msk id).support →
      ∀ ψ, ψ ∈ (F.mint lam N msk).support →
        traceDistance (pureState ψ) (F.verPostDensity lam N svk ψ) = 0) :
    F.IsCorrect := by
  intro N C _ _ _ id
  have hrej : (fun lam => F.expectedRejectProb lam (N lam) (id lam)) = fun _ => 0 := by
    funext lam
    unfold expectedRejectProb
    have hz : (∑' msk : F.MSK lam (N lam), F.setup lam (N lam) msk *
        ∑' svk : F.SVK lam (N lam), F.franchise lam (N lam) msk (id lam) svk *
          ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
            ENNReal.ofReal (1 - F.verAcceptProb lam (N lam) svk ψ)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun msk => ?_
      by_cases hm : msk ∈ (F.setup lam (N lam)).support
      · have hz1 : (∑' svk : F.SVK lam (N lam), F.franchise lam (N lam) msk (id lam) svk *
            ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
              ENNReal.ofReal (1 - F.verAcceptProb lam (N lam) svk ψ)) = 0 := by
          refine tsum_eq_zero_iff.mpr fun svk => ?_
          by_cases hs : svk ∈ (F.franchise lam (N lam) msk (id lam)).support
          · have hz2 : (∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
                ENNReal.ofReal (1 - F.verAcceptProb lam (N lam) svk ψ)) = 0 := by
              refine tsum_eq_zero_iff.mpr fun ψ => ?_
              by_cases hψ : ψ ∈ (F.mint lam (N lam) msk).support
              · rw [hacc lam (N lam) (id lam) msk hm svk hs ψ hψ, sub_self, ENNReal.ofReal_zero,
                  mul_zero]
              · rw [PMF.mem_support_iff, not_not] at hψ; rw [hψ, zero_mul]
            rw [hz2, mul_zero]
          · rw [PMF.mem_support_iff, not_not] at hs; rw [hs, zero_mul]
        rw [hz1, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hm; rw [hm, zero_mul]
    rw [hz, ENNReal.toNNReal_zero]
  have hdist : (fun lam => F.expectedTraceDist lam (N lam) (id lam)) = fun _ => 0 := by
    funext lam
    unfold expectedTraceDist
    have hz : (∑' msk : F.MSK lam (N lam), F.setup lam (N lam) msk *
        ∑' svk : F.SVK lam (N lam), F.franchise lam (N lam) msk (id lam) svk *
          ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
            ENNReal.ofReal (traceDistance (pureState ψ)
              (F.verPostDensity lam (N lam) svk ψ))) = 0 := by
      refine tsum_eq_zero_iff.mpr fun msk => ?_
      by_cases hm : msk ∈ (F.setup lam (N lam)).support
      · have hz1 : (∑' svk : F.SVK lam (N lam), F.franchise lam (N lam) msk (id lam) svk *
            ∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
              ENNReal.ofReal (traceDistance (pureState ψ)
                (F.verPostDensity lam (N lam) svk ψ))) = 0 := by
          refine tsum_eq_zero_iff.mpr fun svk => ?_
          by_cases hs : svk ∈ (F.franchise lam (N lam) msk (id lam)).support
          · have hz2 : (∑' ψ : EuclideanSpace ℂ (F.NoteBasis lam), F.mint lam (N lam) msk ψ *
                ENNReal.ofReal (traceDistance (pureState ψ)
                  (F.verPostDensity lam (N lam) svk ψ))) = 0 := by
              refine tsum_eq_zero_iff.mpr fun ψ => ?_
              by_cases hψ : ψ ∈ (F.mint lam (N lam) msk).support
              · rw [htd lam (N lam) (id lam) msk hm svk hs ψ hψ, ENNReal.ofReal_zero, mul_zero]
              · rw [PMF.mem_support_iff, not_not] at hψ; rw [hψ, zero_mul]
            rw [hz2, mul_zero]
          · rw [PMF.mem_support_iff, not_not] at hs; rw [hs, zero_mul]
        rw [hz1, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hm; rw [hm, zero_mul]
    rw [hz, ENNReal.toNNReal_zero]
  rw [hrej, hdist]
  exact ⟨negligible_zero, negligible_zero⟩

/-! ### Challenge-stage operators for counterfeiting and sabotage -/

/-- Lift a linear operator `L` on `EuclideanSpace ℂ α` to act on the left factor of
`EuclideanSpace ℂ (α × W)`. -/
noncomputable def liftLeftLin {α W : Type*}
    (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × W) →ₗ[ℂ] EuclideanSpace ℂ (α × W) where
  toFun Φ := WithLp.toLp 2 fun p => (L (WithLp.toLp 2 fun a : α => Φ.ofLp (a, p.2))).ofLp p.1
  map_add' Φ₁ Φ₂ := by
    ext ⟨a, w⟩
    change (L (WithLp.toLp 2 fun a' : α => (Φ₁ + Φ₂).ofLp (a', w))).ofLp a = _
    have h : (WithLp.toLp 2 fun a' : α => (Φ₁ + Φ₂).ofLp (a', w)) =
        (WithLp.toLp 2 fun a' : α => Φ₁.ofLp (a', w)) +
        (WithLp.toLp 2 fun a' : α => Φ₂.ofLp (a', w)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c Φ := by
    ext ⟨a, w⟩
    change (L (WithLp.toLp 2 fun a' : α => (c • Φ).ofLp (a', w))).ofLp a = _
    have h : (WithLp.toLp 2 fun a' : α => (c • Φ).ofLp (a', w)) =
        c • (WithLp.toLp 2 fun a' : α => Φ.ofLp (a', w)) := by ext _; rfl
    rw [h, map_smul]; rfl

theorem liftLeftLin_apply {α W : Type*}
    (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (Φ : EuclideanSpace ℂ (α × W)) (a : α) (w : W) :
    (liftLeftLin L Φ).ofLp (a, w) = (L (WithLp.toLp 2 fun a' : α => Φ.ofLp (a', w))).ofLp a := by
  rfl

/-- Lift a single-banknote operator `L` to act on banknote slot `k : Fin u` of an entangled
`u`-banknote state `(Fin u → α) × W`. -/
noncomputable def liftSlotLin {α W : Type*} {u : ℕ}
    (k : Fin u) (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ ((Fin u → α) × W) →ₗ[ℂ] EuclideanSpace ℂ ((Fin u → α) × W) where
  toFun Φ := WithLp.toLp 2 fun p =>
    (L (WithLp.toLp 2 fun a : α => Φ.ofLp (Function.update p.1 k a, p.2))).ofLp (p.1 k)
  map_add' Φ₁ Φ₂ := by
    ext ⟨f, w⟩
    change (L (WithLp.toLp 2 fun a : α => (Φ₁ + Φ₂).ofLp (Function.update f k a, w))).ofLp
      (f k) = _
    have h : (WithLp.toLp 2 fun a : α => (Φ₁ + Φ₂).ofLp (Function.update f k a, w)) =
        (WithLp.toLp 2 fun a : α => Φ₁.ofLp (Function.update f k a, w)) +
        (WithLp.toLp 2 fun a : α => Φ₂.ofLp (Function.update f k a, w)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c Φ := by
    ext ⟨f, w⟩
    change (L (WithLp.toLp 2 fun a : α => (c • Φ).ofLp (Function.update f k a, w))).ofLp
      (f k) = _
    have h : (WithLp.toLp 2 fun a : α => (c • Φ).ofLp (Function.update f k a, w)) =
        c • (WithLp.toLp 2 fun a : α => Φ.ofLp (Function.update f k a, w)) := by ext _; rfl
    rw [h, map_smul]; rfl

theorem liftSlotLin_apply {α W : Type*} {u : ℕ}
    (k : Fin u) (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (Φ : EuclideanSpace ℂ ((Fin u → α) × W)) (f : Fin u → α) (w : W) :
    (liftSlotLin k L Φ).ofLp (f, w) =
      (L (WithLp.toLp 2 fun a : α => Φ.ofLp (Function.update f k a, w))).ofLp (f k) := by
  rfl

/-- Sequential verification of `u` possibly entangled banknotes on slots `0, …, u - 1` under
verification keys `svks : Fin u → F.SVK lam N` and outcome tuple `ω : Fin u → F.VerOutcome lam`. -/
noncomputable def verMultiOpAux (F : FQMScheme) (lam N u : ℕ) {W : Type*}
    (svks : Fin u → F.SVK lam N) (ω : Fin u → F.VerOutcome lam) :
    ∀ k : ℕ, k ≤ u →
      EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W) →ₗ[ℂ]
        EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    liftSlotLin ⟨k, hk⟩ (F.verOp lam N (svks ⟨k, hk⟩) (ω ⟨k, hk⟩)) ∘ₗ
      verMultiOpAux F lam N u svks ω k (Nat.le_of_succ_le hk)

/-- Full `u`-banknote verification branch operator for outcome profile `ω`. -/
noncomputable def verMultiOp (F : FQMScheme) (lam N u : ℕ) {W : Type*}
    (svks : Fin u → F.SVK lam N) (ω : Fin u → F.VerOutcome lam) :
    EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W) →ₗ[ℂ]
      EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W) :=
  verMultiOpAux F lam N u svks ω u le_rfl

/-- **Counterfeiting challenge win probability** (Definition `def:security_count`,
`main.tex:300-304`): probability that at least `m + 1` of the `u` possibly entangled purported
banknotes in `Φ` pass verification under `(svks 0, …, svks (u - 1))`. -/
noncomputable def counterfeitWinProb (F : FQMScheme) (lam N m u : ℕ) {W : Type*} [Fintype W]
    (svks : Fin u → F.SVK lam N)
    (Φ : EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W)) : ℝ :=
  ∑ ω : Fin u → F.VerOutcome lam with
      m + 1 ≤ #(Finset.univ.filter fun k : Fin u => F.verAccept lam (ω k) = true),
    ‖F.verMultiOp lam N u svks ω Φ‖ ^ 2

/-- **Sabotage challenge win probability** (Definition `def:security_sab`, `main.tex:315-322`):
probability that `Ver(svk₁, ·)` accepts `Φ` (`b₁ = 1`) and then `Ver(svk₂, ·)` rejects the
resulting post-verification state (`b₂ = 0`). -/
noncomputable def sabotageWinProb (F : FQMScheme) (lam N : ℕ) {W : Type*} [Fintype W]
    (svk₁ svk₂ : F.SVK lam N)
    (Φ : EuclideanSpace ℂ (F.NoteBasis lam × W)) : ℝ :=
  ∑ ω₁ : F.VerOutcome lam with F.verAccept lam ω₁ = true,
    ∑ ω₂ : F.VerOutcome lam with F.verAccept lam ω₂ = false,
      ‖liftLeftLin (F.verOp lam N svk₂ ω₂) (liftLeftLin (F.verOp lam N svk₁ ω₁) Φ)‖ ^ 2

theorem verMultiOp_eq (F : FQMScheme) (lam N u : ℕ) {W : Type*}
    (svks : Fin u → F.SVK lam N) (ω : Fin u → F.VerOutcome lam) :
    F.verMultiOp lam N u (W := W) svks ω =
      F.verMultiOpAux lam N u (W := W) svks ω u le_rfl := by rfl

theorem verMultiOpAux_zero (F : FQMScheme) (lam N u : ℕ) {W : Type*}
    (svks : Fin u → F.SVK lam N) (ω : Fin u → F.VerOutcome lam) :
    F.verMultiOpAux lam N u (W := W) svks ω 0 (Nat.zero_le u) = LinearMap.id := by rfl

theorem verMultiOpAux_succ (F : FQMScheme) (lam N u : ℕ) {W : Type*}
    (svks : Fin u → F.SVK lam N) (ω : Fin u → F.VerOutcome lam) (k : ℕ) (hk : k + 1 ≤ u) :
    F.verMultiOpAux lam N u (W := W) svks ω (k + 1) hk =
      liftSlotLin ⟨k, hk⟩ (F.verOp lam N (svks ⟨k, hk⟩) (ω ⟨k, hk⟩)) ∘ₗ
        F.verMultiOpAux lam N u svks ω k (Nat.le_of_succ_le hk) := by rfl

theorem counterfeitWinProb_eq (F : FQMScheme) (lam N m u : ℕ) {W : Type*} [Fintype W]
    (svks : Fin u → F.SVK lam N)
    (Φ : EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W)) :
    F.counterfeitWinProb lam N m u svks Φ =
      ∑ ω : Fin u → F.VerOutcome lam with
          m + 1 ≤ #(Finset.univ.filter fun k : Fin u => F.verAccept lam (ω k) = true),
        ‖F.verMultiOp lam N u svks ω Φ‖ ^ 2 := by rfl

theorem sabotageWinProb_eq (F : FQMScheme) (lam N : ℕ) {W : Type*} [Fintype W]
    (svk₁ svk₂ : F.SVK lam N) (Φ : EuclideanSpace ℂ (F.NoteBasis lam × W)) :
    F.sabotageWinProb lam N svk₁ svk₂ Φ =
      ∑ ω₁ : F.VerOutcome lam with F.verAccept lam ω₁ = true,
        ∑ ω₂ : F.VerOutcome lam with F.verAccept lam ω₂ = false,
          ‖liftLeftLin (F.verOp lam N svk₂ ω₂) (liftLeftLin (F.verOp lam N svk₁ ω₁) Φ)‖ ^ 2 := by
  rfl

theorem counterfeitWinProb_nonneg (F : FQMScheme) (lam N m u : ℕ) {W : Type*} [Fintype W]
    (svks : Fin u → F.SVK lam N)
    (Φ : EuclideanSpace ℂ ((Fin u → F.NoteBasis lam) × W)) :
    0 ≤ F.counterfeitWinProb lam N m u svks Φ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sabotageWinProb_nonneg (F : FQMScheme) (lam N : ℕ) {W : Type*} [Fintype W]
    (svk₁ svk₂ : F.SVK lam N)
    (Φ : EuclideanSpace ℂ (F.NoteBasis lam × W)) :
    0 ≤ F.sabotageWinProb lam N svk₁ svk₂ Φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end FQMScheme

end Papers.arxiv_2110_09733
