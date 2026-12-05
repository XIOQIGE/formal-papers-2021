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

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2110_09733.CoherentVerifier
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aaronson–Christiano Subspace-State Cloning Lower Bound ([AC12, Theorem 25])

This module completes Stage 3 of the unconditional proof of Aaronson–Christiano [AC12, Theorem 25]
under standard Lean axioms:

* `GL (Fin (2 * d)) (ZMod 2)` random self-reduction equalizing cloning probability across all
  `d`-dimensional subspaces `A ≤ ℤ₂^{2d}` without increasing query count.
* Grover amplitude amplification using `reflInit` and `reflGood` from `CoherentVerifier` to boost
  average cloning probability `ε` to `≥ 1 / 2` in `T + j · (2 T + 12)` queries, reducing to Stage 2
  (`ac12_constant_prob_query_bound`).
* Main theorems: `ac12_theorem25`, `ac12_theorem25_prob_bound`, and `ac12_theorem25_poly_negl`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum Filter
open scoped BigOperators NNReal

/-! ### `GL (Fin (2 * d)) (ZMod 2)` random self-reduction circuit -/

/-- Query-index permutation `(false, x) ↦ (false, M⁻¹ x)` and `(true, x) ↦ (true, Mᵀ x)` such that
`acOracle (mapSubspace M A) q = acOracle A (permQ M q)`. -/
private def permQ {d : ℕ} (M : GL (Fin (2 * d)) (ZMod 2)) :
    (Bool × Vec (2 * d)) ≃ (Bool × Vec (2 * d)) where
  toFun q := if q.1 then (true, M.valᵀ *ᵥ q.2) else (false, (M⁻¹).val *ᵥ q.2)
  invFun q := if q.1 then (true, (M⁻¹).valᵀ *ᵥ q.2) else (false, M.val *ᵥ q.2)
  left_inv q := by
    rcases q with ⟨b, x⟩
    cases b
    · simp [mulVec_mulVec]
    · simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, one_mulVec]
  right_inv q := by
    rcases q with ⟨b, x⟩
    cases b
    · simp [mulVec_mulVec]
    · simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, one_mulVec]

private theorem acOracle_mapSubspace {d : ℕ} (M : GL (Fin (2 * d)) (ZMod 2))
    (A : SubspaceZ2 (2 * d)) (q : Bool × Vec (2 * d)) :
    acOracle (mapSubspace M A) q = acOracle A (permQ M q) := by
  classical
  rcases q with ⟨b, x⟩
  cases b
  · change acOracle (mapSubspace M A) (false, x) = acOracle A (false, (M⁻¹).val *ᵥ x)
    rw [acOracle_false, acOracle_false]
    by_cases hx : x ∈ mapSubspace M A
    · rw [(subspaceOracle_eq_true _ _).mpr hx,
        (subspaceOracle_eq_true _ _).mpr ((mem_mapSubspace_iff M A x).mp hx)]
    · rw [(subspaceOracle_eq_false _ _).mpr hx,
        (subspaceOracle_eq_false _ _).mpr (fun h => hx ((mem_mapSubspace_iff M A x).mpr h))]
  · change acOracle (mapSubspace M A) (true, x) = acOracle A (true, M.valᵀ *ᵥ x)
    rw [acOracle_true, acOracle_true, orthComplement_mapSubspace]
    by_cases hx : x ∈ mapSubspace (glInvTranspose M) (orthComplement A)
    · have hx' := (mem_mapSubspace_iff (glInvTranspose M) (orthComplement A) x).mp hx
      rw [glInvTranspose_inv] at hx'
      rw [(subspaceOracle_eq_true _ _).mpr hx, (subspaceOracle_eq_true _ _).mpr hx']
    · have hx' : M.valᵀ *ᵥ x ∉ orthComplement A := by
        intro h; apply hx
        rw [mem_mapSubspace_iff, glInvTranspose_inv]; exact h
      rw [(subspaceOracle_eq_false _ _).mpr hx, (subspaceOracle_eq_false _ _).mpr hx']

/-- Controlled query permutation `|q, …, M, …⟩ ↦ |permQ M q, …, M, …⟩` on `AmpState d W₀`. -/
private def ctrlPermQEquiv (d : ℕ) (W₀ : Type*) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p := (permQ p.2.2.2.2.2.1 p.1, p.2)
  invFun p := ((permQ p.2.2.2.2.2.1).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Lift a unitary on `OrigClonerState d W₀` to act on `(q, v, x₁, x₂, w₀)` of `AmpState d W₀`,
leaving `(M, c_tmp, a₁₂, a₃₄)` untouched. -/
private noncomputable def liftOrigUnitary {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (V : OrigClonerState d W₀ ≃ₗᵢ[ℂ] OrigClonerState d W₀) :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    (V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, p.2.2.2.2.2))).ofLp
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
  invFun ψ := WithLp.toLp 2 fun p =>
    (V.symm (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, p.2.2.2.2.2))).ofLp
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
  left_inv ψ := by
    ext ⟨q, v, x₁, x₂, w₀, tail⟩
    change (V.symm (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      (V (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
        ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail))).ofLp r)).ofLp
        (q, v, x₁, x₂, w₀) = _
    have h : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        (V (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
          ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail))).ofLp r) =
        V (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
          ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail)) := by ext _; rfl
    rw [h, V.symm_apply_apply]
  right_inv ψ := by
    ext ⟨q, v, x₁, x₂, w₀, tail⟩
    change (V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      (V.symm (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
        ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail))).ofLp r)).ofLp
        (q, v, x₁, x₂, w₀) = _
    have h : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        (V.symm (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
          ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail))).ofLp r) =
        V.symm (WithLp.toLp 2 fun r' : OrigIdx d W₀ =>
          ψ.ofLp (r'.1, r'.2.1, r'.2.2.1, r'.2.2.2.1, r'.2.2.2.2, tail)) := by ext _; rfl
    rw [h, V.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, x₁, x₂, w₀, tail⟩
    change (V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      (ψ₁ + ψ₂).ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail))).ofLp
        (q, v, x₁, x₂, w₀) = _
    have h : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        (ψ₁ + ψ₂).ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)) =
        (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
          ψ₁.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)) +
        (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
          ψ₂.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, x₁, x₂, w₀, tail⟩
    change (V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      (c • ψ).ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail))).ofLp
        (q, v, x₁, x₂, w₀) = _
    have h : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        (c • ψ).ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)) =
        c • (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
          ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let e : ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
        (OrigIdx d W₀ ×
          (GL (Fin (2 * d)) (ZMod 2) × Bool × (Bool × Bool) × (Bool × Bool))) :=
      { toFun := fun p => ((p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1), p.2.2.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl }
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ p : ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀),
        ‖(V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
          ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, p.2.2.2.2.2))).ofLp
            (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)‖ ^ 2 = ∑ p, ‖ψ.ofLp p‖ ^ 2
    rw [Fintype.sum_equiv e
      (fun p => ‖(V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, p.2.2.2.2.2))).ofLp
          (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)‖ ^ 2)
      (fun q => ‖(V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, q.2))).ofLp q.1‖ ^ 2)
      (fun _ => rfl)]
    rw [Fintype.sum_equiv e
      (fun p => ‖ψ.ofLp p‖ ^ 2)
      (fun q => ‖ψ.ofLp (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2)‖ ^ 2)
      (fun _ => rfl)]
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun tail _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      (V.norm_map (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

private theorem liftOrigUnitary_apply {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (V : OrigClonerState d W₀ ≃ₗᵢ[ℂ] OrigClonerState d W₀) (ψ : AmpState d W₀)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d)) (w₀ : W₀)
    (tail : GL (Fin (2 * d)) (ZMod 2) × Bool × (Bool × Bool) × (Bool × Bool)) :
    (liftOrigUnitary V ψ).ofLp (q, v, x₁, x₂, w₀, tail) =
      (V (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, tail))).ofLp (q, v, x₁, x₂, w₀) := by
  rfl

/-- Controlled `matrixUnitary M` acting on `x₁` (`mapBank1Equiv`) and `matrixUnitary M⁻¹` on
`(x₁, x₂)` (`unmapBank12Equiv`). -/
private def mapBank1Equiv (d : ℕ) (W₀ : Type*) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p := (p.1, p.2.1, p.2.2.2.2.2.1.val *ᵥ p.2.2.1, p.2.2.2.1, p.2.2.2.2)
  invFun p := (p.1, p.2.1, (p.2.2.2.2.2.1⁻¹).val *ᵥ p.2.2.1, p.2.2.2.1, p.2.2.2.2)
  left_inv p := by simp [mulVec_mulVec]
  right_inv p := by simp [mulVec_mulVec]

private def unmapBank12Equiv (d : ℕ) (W₀ : Type*) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p := (p.1, p.2.1, (p.2.2.2.2.2.1⁻¹).val *ᵥ p.2.2.1,
    (p.2.2.2.2.2.1⁻¹).val *ᵥ p.2.2.2.1, p.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.2.2.2.1.val *ᵥ p.2.2.1,
    p.2.2.2.2.2.1.val *ᵥ p.2.2.2.1, p.2.2.2.2)
  left_inv p := by simp [mulVec_mulVec]
  right_inv p := by simp [mulVec_mulVec]

/-- Unitary preparing the uniform superposition `|GL|^{-1/2} ∑_M |M⟩` on the `M` register from
`|1⟩`, leaving all other registers unchanged. -/
private noncomputable def prepGLUnitary {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (U_G : EuclideanSpace ℂ (GL (Fin (2 * d)) (ZMod 2)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (GL (Fin (2 * d)) (ZMod 2))) :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    (U_G (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
      ψ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, M, p.2.2.2.2.2.2))).ofLp
      p.2.2.2.2.2.1
  invFun ψ := WithLp.toLp 2 fun p =>
    (U_G.symm (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
      ψ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, M, p.2.2.2.2.2.2))).ofLp
      p.2.2.2.2.2.1
  left_inv ψ := by
    ext ⟨q, v, x₁, x₂, w₀, M, rest⟩
    change (U_G.symm (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
      (U_G (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
        ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest))).ofLp M')).ofLp M = _
    have h : (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
        (U_G (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest))).ofLp M') =
        U_G (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest)) := by ext _; rfl
    rw [h, U_G.symm_apply_apply]
  right_inv ψ := by
    ext ⟨q, v, x₁, x₂, w₀, M, rest⟩
    change (U_G (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
      (U_G.symm (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
        ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest))).ofLp M')).ofLp M = _
    have h : (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
        (U_G.symm (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest))).ofLp M') =
        U_G.symm (WithLp.toLp 2 fun M'' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M'', rest)) := by ext _; rfl
    rw [h, U_G.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, x₁, x₂, w₀, M, rest⟩
    change (U_G (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
      (ψ₁ + ψ₂).ofLp (q, v, x₁, x₂, w₀, M', rest))).ofLp M = _
    have h : (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
        (ψ₁ + ψ₂).ofLp (q, v, x₁, x₂, w₀, M', rest)) =
        (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ₁.ofLp (q, v, x₁, x₂, w₀, M', rest)) +
        (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ₂.ofLp (q, v, x₁, x₂, w₀, M', rest)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, x₁, x₂, w₀, M, rest⟩
    change (U_G (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
      (c • ψ).ofLp (q, v, x₁, x₂, w₀, M', rest))).ofLp M = _
    have h : (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
        (c • ψ).ofLp (q, v, x₁, x₂, w₀, M', rest)) =
        c • (WithLp.toLp 2 fun M' : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M', rest)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let e : ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
        (GL (Fin (2 * d)) (ZMod 2) ×
          ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × W₀ ×
            (Bool × (Bool × Bool) × (Bool × Bool)))) :=
      { toFun := fun p => (p.2.2.2.2.2.1,
          (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2))
        invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
          q.2.2.2.2.2.1, q.1, q.2.2.2.2.2.2)
        left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ p : ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀),
        ‖(U_G (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
          ψ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, M, p.2.2.2.2.2.2))).ofLp
            p.2.2.2.2.2.1‖ ^ 2 = ∑ p, ‖ψ.ofLp p‖ ^ 2
    rw [Fintype.sum_equiv e
      (fun p => ‖(U_G (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
        ψ.ofLp (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, M, p.2.2.2.2.2.2))).ofLp
          p.2.2.2.2.2.1‖ ^ 2)
      (fun q => ‖(U_G (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
        ψ.ofLp (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, M,
          q.2.2.2.2.2.2))).ofLp q.1‖ ^ 2)
      (fun _ => rfl)]
    rw [Fintype.sum_equiv e
      (fun p => ‖ψ.ofLp p‖ ^ 2)
      (fun q => ‖ψ.ofLp (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.1,
        q.2.2.2.2.2.2)‖ ^ 2)
      (fun _ => rfl)]
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      (U_G.norm_map (WithLp.toLp 2 fun M : GL (Fin (2 * d)) (ZMod 2) =>
        ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, M, r.2.2.2.2.2)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

/-- `t`-step lifted simulation of `runValue phaseStep U` controlled on `M`, querying
`acOracle (mapSubspace M A)` via `acOracle A`. -/
private noncomputable def liftedSim {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (Ueq : ℕ → OrigClonerState d W₀ ≃ₗᵢ[ℂ] OrigClonerState d W₀) :
    ℕ → (Bool × Vec (2 * d) → Bool) → AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀
  | 0, _ => liftOrigUnitary (Ueq 0)
  | t + 1, x =>
    ((((liftedSim Ueq t x).trans (permUnitary (ctrlPermQEquiv d W₀))).trans
      (valueOracle phaseStep x)).trans (permUnitary (ctrlPermQEquiv d W₀)).symm).trans
        (liftOrigUnitary (Ueq (t + 1)))

private theorem isPhaseCircuit_liftedSim {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (Ueq : ℕ → OrigClonerState d W₀ ≃ₗᵢ[ℂ] OrigClonerState d W₀) (t : ℕ) :
    IsPhaseCircuit t (liftedSim Ueq t) := by
  induction t with
  | zero => exact isPhaseCircuit_const (liftOrigUnitary (Ueq 0))
  | succ t ih =>
    have h1 := isPhaseCircuit_trans ih (isPhaseCircuit_const (permUnitary (ctrlPermQEquiv d W₀)))
    have h2 := isPhaseCircuit_trans h1 isPhaseCircuit_oracle
    have h3 := isPhaseCircuit_trans h2
      (isPhaseCircuit_const (permUnitary (ctrlPermQEquiv d W₀)).symm)
    have h4 := isPhaseCircuit_trans h3 (isPhaseCircuit_const (liftOrigUnitary (Ueq (t + 1))))
    exact h4

private theorem liftedSim_apply {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (U : ℕ → OrigClonerState d W₀ →ₗᵢ[ℂ] OrigClonerState d W₀)
    (t : ℕ) (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d))
    (w₀ : W₀) (M : GL (Fin (2 * d)) (ZMod 2)) (rest : Bool × (Bool × Bool) × (Bool × Bool)) :
    (liftedSim (fun k => linearIsometryToEquiv (U k)) t (acOracle A) ψ).ofLp
        (q, v, x₁, x₂, w₀, M, rest) =
      (runValue phaseStep U
        (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
          ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest))
        (acOracle (mapSubspace M A)) t).ofLp (q, v, x₁, x₂, w₀) := by
  induction t generalizing q v x₁ x₂ w₀ with
  | zero =>
    simp [liftedSim, liftOrigUnitary, runValue]
  | succ t ih =>
    simp only [liftedSim, LinearIsometryEquiv.trans_apply]
    rw [liftOrigUnitary_apply, linearIsometryToEquiv_apply]
    change (U (t + 1) (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      ((permUnitary (ctrlPermQEquiv d W₀)).symm
        (valueOracle phaseStep (acOracle A)
          (permUnitary (ctrlPermQEquiv d W₀)
            (liftedSim (fun k => linearIsometryToEquiv (U k)) t (acOracle A) ψ)))).ofLp
        (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest))).ofLp (q, v, x₁, x₂, w₀) =
      (U (t + 1) (valueOracle phaseStep (acOracle (mapSubspace M A))
        (runValue phaseStep U
          (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
            ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest))
          (acOracle (mapSubspace M A)) t))).ofLp (q, v, x₁, x₂, w₀)
    have harg : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
        ((permUnitary (ctrlPermQEquiv d W₀)).symm
          (valueOracle phaseStep (acOracle A)
            (permUnitary (ctrlPermQEquiv d W₀)
              (liftedSim (fun k => linearIsometryToEquiv (U k)) t (acOracle A) ψ)))).ofLp
          (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest)) =
        valueOracle phaseStep (acOracle (mapSubspace M A))
          (runValue phaseStep U
            (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
              ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest))
            (acOracle (mapSubspace M A)) t) := by
      ext ⟨q', v', x₁', x₂', w₀'⟩
      dsimp only
      rw [permUnitary_symm_apply]
      change (valueOracle phaseStep (acOracle A) _).ofLp
        (permQ M q', v', x₁', x₂', w₀', M, rest) = _
      rw [valueOracle_apply, valueOracle_apply, ← acOracle_mapSubspace M A q']
      have hinner : (WithLp.toLp 2 fun v'' : Bool =>
          (permUnitary (ctrlPermQEquiv d W₀)
            (liftedSim (fun k => linearIsometryToEquiv (U k)) t (acOracle A) ψ)).ofLp
            (permQ M q', v'', x₁', x₂', w₀', M, rest)) =
          (WithLp.toLp 2 fun v'' : Bool =>
            (runValue phaseStep U
              (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
                ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, rest))
              (acOracle (mapSubspace M A)) t).ofLp (q', v'', x₁', x₂', w₀')) := by
        ext v''
        rw [permUnitary_apply]
        have hsymm : (ctrlPermQEquiv d W₀).symm (permQ M q', v'', x₁', x₂', w₀', M, rest) =
            (q', v'', x₁', x₂', w₀', M, rest) := by
          simp [ctrlPermQEquiv]
        rw [hsymm]
        exact ih q' v'' x₁' x₂' w₀'
      rw [hinner]
    rw [harg]

private theorem liftedSim_preserves_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (U : ℕ → OrigClonerState d W₀ →ₗᵢ[ℂ] OrigClonerState d W₀)
    (t : ℕ) (A : SubspaceZ2 (2 * d)) {ψ : AmpState d W₀} (hψ : ψ ∈ SubAnc0 d W₀) :
    liftedSim (fun k => linearIsometryToEquiv (U k)) t (acOracle A) ψ ∈ SubAnc0 d W₀ := by
  rw [mem_subAnc0_iff] at hψ ⊢
  intro q v x₁ x₂ w₀ M c a₁₂ a₃₄ h
  rw [liftedSim_apply]
  have hzero : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
      ψ.ofLp (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, c, a₁₂, a₃₄)) = 0 := by
    ext ⟨q', v', x₁', x₂', w₀'⟩; exact hψ _ _ _ _ _ _ _ _ _ h
  rw [hzero]
  have hr0 : ∀ k, runValue phaseStep U (0 : OrigClonerState d W₀)
      (acOracle (mapSubspace M A)) k = 0 := by
    intro k
    induction k with
    | zero => simp [runValue]
    | succ k ih =>
      change U (k + 1) (valueOracle phaseStep (acOracle (mapSubspace M A))
        (runValue phaseStep U 0 (acOracle (mapSubspace M A)) k)) = 0
      rw [ih, map_zero, map_zero]
  rw [hr0 t]; rfl

/-- Orbit-stabilizer averaging identity over `GL (Fin (2 * d)) (ZMod 2)`: for any `d`-subspace `A`
and any real function `f` on subspaces, averaging `f (mapSubspace M A)` over `M ∈ GL` equals the
uniform average of `f` over `subspacesOfDim (2 * d) d`. -/
private theorem avg_gl_mapSubspace {d : ℕ} {A : SubspaceZ2 (2 * d)}
    (hA : Module.finrank (ZMod 2) A = d) (f : SubspaceZ2 (2 * d) → ℝ) :
    (Fintype.card (GL (Fin (2 * d)) (ZMod 2)) : ℝ)⁻¹ *
        ∑ M : GL (Fin (2 * d)) (ZMod 2), f (mapSubspace M A) =
      (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
        ∑ B ∈ subspacesOfDim (2 * d) d, f B := by
  classical
  set G := GL (Fin (2 * d)) (ZMod 2)
  set SubD := subspacesOfDim (2 * d) d
  set Stab := Finset.univ.filter fun M : G => mapSubspace M A = A
  have hfiber : ∀ B ∈ SubD,
      #(Finset.univ.filter fun M : G => mapSubspace M A = B) = #Stab := by
    intro B hB
    have hBdim : Module.finrank (ZMod 2) B = d := mem_subspacesOfDim.mp hB
    obtain ⟨M₀, hM₀⟩ := exists_gl_mapSubspace_eq hA hBdim
    refine Finset.card_bij (fun M _ => M₀⁻¹ * M) ?_ ?_ ?_
    · intro M hM
      have hMA : mapSubspace M A = B := (mem_filter.mp hM).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [mapSubspace_mul, hMA, ← hM₀, ← mapSubspace_mul, inv_mul_cancel, mapSubspace_one]
    · intro M₁ _ M₂ _ h
      exact mul_left_cancel h
    · intro S hS
      have hSA : mapSubspace S A = A := (mem_filter.mp hS).2
      refine ⟨M₀ * S, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [mapSubspace_mul, hSA, hM₀]
  have hsum_part : ∑ M : G, f (mapSubspace M A) =
      (#Stab : ℝ) * ∑ B ∈ SubD, f B := by
    have hmaps : ∀ M ∈ (Finset.univ : Finset G), mapSubspace M A ∈ SubD := fun M _ =>
      mem_subspacesOfDim.mpr (by rw [finrank_mapSubspace, hA])
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have hconst : ∑ M ∈ Finset.univ.filter (fun M : G => mapSubspace M A = B),
        f (mapSubspace M A) =
        ∑ _M ∈ Finset.univ.filter (fun M : G => mapSubspace M A = B), f B :=
      sum_congr rfl fun M hM => congrArg f (mem_filter.mp hM).2
    rw [hconst, sum_const, hfiber B hB, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℝ) = (#Stab : ℝ) * (#SubD : ℝ) := by
    have hmaps : ∀ M ∈ (Finset.univ : Finset G), mapSubspace M A ∈ SubD := fun M _ =>
      mem_subspacesOfDim.mpr (by rw [finrank_mapSubspace, hA])
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    have h2 : ∑ B ∈ SubD, #(Finset.univ.filter fun M : G => mapSubspace M A = B) =
        #SubD * #Stab := by
      rw [sum_congr rfl (fun B hB => hfiber B hB), sum_const, smul_eq_mul]
    rw [h2] at h1
    have hc : Fintype.card G = #SubD * #Stab := by simpa using h1
    rw [hc, Nat.cast_mul, mul_comm]
  have hStab_pos : (0 : ℝ) < #Stab := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, mapSubspace_one A⟩⟩
  have hSubD_pos : (0 : ℝ) < #SubD := by
    exact_mod_cast (subspacesOfDim_nonempty (n := 2 * d) (d := d) (by omega)).card_pos
  rw [hsum_part, hcard]
  field_simp [hStab_pos.ne', hSubD_pos.ne']

/-! ### Aaronson–Christiano [AC12, Theorem 25] -/

/-- **Aaronson–Christiano [AC12, Theorem 25] (quantitative query lower bound)**:
for `d ≥ 8`, any `T`-query quantum cloning algorithm using `phaseStep` with arbitrary
`A`-independent embedding `E` that achieves average two-copy cloning probability `p ≥ ε` over
uniformly random `d`-dimensional subspaces `A ≤ ℤ₂^{2d}` (with `0 < ε` and `2^24 ≤ ε · 2^d`)
must make at least `√ε · 2^{d/2} / 768` queries. -/
theorem ac12_theorem25 {d : ℕ} (hd : 8 ≤ d) {W₀ : Type*} [Fintype W₀]
    (U : ℕ → OrigClonerState d W₀ →ₗᵢ[ℂ] OrigClonerState d W₀)
    (E : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ] OrigClonerState d W₀)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) (hεd : (2 : ℝ) ^ 24 ≤ ε * (2 : ℝ) ^ d)
    (hp : ε ≤ (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        twoCopyAcceptProb A
          (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))) :
    Real.sqrt ε * Real.sqrt ((2 : ℝ) ^ d) / 768 ≤ (T : ℝ) := by
  classical
  set SubD := subspacesOfDim (2 * d) d
  set pAvg : ℝ := (#SubD : ℝ)⁻¹ * ∑ A ∈ SubD,
    twoCopyAcceptProb A
      (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))
  have hSubD_pos : (0 : ℝ) < #SubD := by
    exact_mod_cast (subspacesOfDim_nonempty (n := 2 * d) (d := d) (by omega)).card_pos
  have hpAvg_le_one : pAvg ≤ 1 := by
    have hle1 : ∀ A ∈ SubD, twoCopyAcceptProb A
        (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)) ≤ 1 := by
      intro A _
      rw [twoCopyAcceptProb_eq_norm_sq]
      have hn : ‖twoCopyAcceptOp A
          (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))‖ ≤
            1 := by
        calc _ ≤ ‖reassocClonerState
              (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)‖ :=
            norm_twoCopyAcceptOp_le _ _
          _ = ‖runValue phaseStep U (E (subspaceState A)) (acOracle A) T‖ :=
            reassocClonerState.norm_map _
          _ = ‖E (subspaceState A)‖ := norm_runValue phaseStep U _ _ T
          _ = ‖subspaceState A‖ := E.norm_map _
          _ = 1 := norm_subspaceState A
      nlinarith [norm_nonneg (twoCopyAcceptOp A
        (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)))]
    calc pAvg ≤ (#SubD : ℝ)⁻¹ * ∑ _A ∈ SubD, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hle1) (by positivity)
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hSubD_pos.ne']
  have hε_le_one : ε ≤ 1 := le_trans hp hpAvg_le_one
  by_cases hhalf : (1 / 2 : ℝ) ≤ pAvg
  · have hconst := ac12_constant_prob_query_bound hd phaseStep U E T hhalf
    have hsq : Real.sqrt ((2 : ℝ) ^ d) ≤ 128 * (T : ℝ) := by
      have h := Real.sqrt_le_sqrt hconst
      have h16 : Real.sqrt (16384 * (T : ℝ) ^ 2) = 128 * (T : ℝ) := by
        rw [show (16384 : ℝ) * (T : ℝ) ^ 2 = (128 * (T : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rwa [h16] at h
    have hsε : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le_one
    have hprod : Real.sqrt ε * Real.sqrt ((2 : ℝ) ^ d) ≤ 128 * (T : ℝ) :=
      calc Real.sqrt ε * Real.sqrt ((2 : ℝ) ^ d)
          ≤ 1 * Real.sqrt ((2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hsε (Real.sqrt_nonneg _)
        _ = Real.sqrt ((2 : ℝ) ^ d) := one_mul _
        _ ≤ 128 * (T : ℝ) := hsq
    linarith
  · push Not at hhalf
    have hW₀_ne : Nonempty W₀ := by
      by_contra hempty
      have : IsEmpty W₀ := not_nonempty_iff.mp hempty
      have hp0 : pAvg = 0 := by
        dsimp only [pAvg]
        have hz : ∀ A ∈ SubD, twoCopyAcceptProb A
            (reassocClonerState
              (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)) = 0 := by
          intro A _
          rw [twoCopyAcceptProb_eq_sum_w]
          exact sum_eq_zero fun ⟨_, _, w⟩ _ => (IsEmpty.false w).elim
        rw [sum_eq_zero hz, mul_zero]
      linarith
    obtain ⟨w₀⟩ := hW₀_ne
    set G := GL (Fin (2 * d)) (ZMod 2)
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    let unifG : EuclideanSpace ℂ G :=
      WithLp.toLp 2 fun _ => (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)
    have hunifG_norm : ‖unifG‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      have hterm : ∀ M : G, ‖unifG.ofLp M‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ := fun _ => by
        change ‖(((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hGpos.le]
      simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hGpos.ne']
    obtain ⟨U_G, hU_G⟩ := exists_unitary_ket_eq_of_real (1 : G) unifG hunifG_norm (fun _ => rfl)
    obtain ⟨U_E, hU_E⟩ := exists_unitary_comp_eq_of_isometry (embedOrig (d := d) w₀) E
    -- Random self-reduction circuit `B` (`T` queries), left-associated for `isPhaseCircuit_trans`.
    let B : (Bool × Vec (2 * d) → Bool) → AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ := fun x =>
      ((((prepGLUnitary U_G).trans (permUnitary (mapBank1Equiv d W₀))).trans
        (liftOrigUnitary U_E)).trans
          (liftedSim (fun k => linearIsometryToEquiv (U k)) T x)).trans
            (permUnitary (unmapBank12Equiv d W₀))
    have hB_circ : IsPhaseCircuit T B := by
      have h1 := isPhaseCircuit_trans
        (isPhaseCircuit_const (prepGLUnitary (d := d) (W₀ := W₀) U_G))
        (isPhaseCircuit_const (permUnitary (mapBank1Equiv d W₀)))
      have h2 := isPhaseCircuit_trans h1 (isPhaseCircuit_const (liftOrigUnitary U_E))
      have h3 := isPhaseCircuit_trans h2
        (isPhaseCircuit_liftedSim (fun k => linearIsometryToEquiv (U k)) T)
      have h4 := isPhaseCircuit_trans h3
        (isPhaseCircuit_const (permUnitary (unmapBank12Equiv d W₀)))
      simpa using h4
    have hB_subAnc0 : ∀ (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀),
        ψ ∈ SubAnc0 d W₀ → B (acOracle A) ψ ∈ SubAnc0 d W₀ := by
      intro A ψ hψ
      have h1 : prepGLUnitary U_G ψ ∈ SubAnc0 d W₀ := by
        rw [mem_subAnc0_iff] at hψ ⊢
        intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
        change (U_G (WithLp.toLp 2 fun M' : G =>
          ψ.ofLp (q, v, x₁, x₂, w', M', c, a₁₂, a₃₄))).ofLp M = 0
        have hz : (WithLp.toLp 2 fun M' : G =>
            ψ.ofLp (q, v, x₁, x₂, w', M', c, a₁₂, a₃₄)) = 0 := by
          ext M'; exact hψ _ _ _ _ _ _ _ _ _ h
        rw [hz, map_zero]; rfl
      have h2 : permUnitary (mapBank1Equiv d W₀) (prepGLUnitary U_G ψ) ∈ SubAnc0 d W₀ := by
        rw [mem_subAnc0_iff] at h1 ⊢
        intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
        rw [permUnitary_apply]; exact h1 _ _ _ _ _ _ _ _ _ h
      have h3 : liftOrigUnitary U_E
          (permUnitary (mapBank1Equiv d W₀) (prepGLUnitary U_G ψ)) ∈ SubAnc0 d W₀ := by
        rw [mem_subAnc0_iff] at h2 ⊢
        intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
        change (U_E (WithLp.toLp 2 fun r : OrigIdx d W₀ => _)).ofLp _ = 0
        have hz : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
            (permUnitary (mapBank1Equiv d W₀) (prepGLUnitary U_G ψ)).ofLp
              (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, c, a₁₂, a₃₄)) = 0 := by
          ext ⟨_, _, _, _, _⟩; exact h2 _ _ _ _ _ _ _ _ _ h
        rw [hz, map_zero]; rfl
      have h4 := liftedSim_preserves_subAnc0 U T A h3
      rw [mem_subAnc0_iff] at h4 ⊢
      intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
      simp only [B, LinearIsometryEquiv.trans_apply]
      rw [permUnitary_apply]; exact h4 _ _ _ _ _ _ _ _ _ h
    have hB_symm_subAnc0 : ∀ (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀),
        ψ ∈ SubAnc0 d W₀ → (B (acOracle A)).symm ψ ∈ SubAnc0 d W₀ := by
      intro A ψ hψ
      let fB : SubAnc0 d W₀ →ₗ[ℂ] SubAnc0 d W₀ :=
        { toFun := fun x => ⟨B (acOracle A) x.1, hB_subAnc0 A x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
      have hinj : Function.Injective fB := fun x y hxy =>
        Subtype.ext ((B (acOracle A)).injective (congrArg Subtype.val hxy))
      have hsurj : Function.Surjective fB := LinearMap.injective_iff_surjective.mp hinj
      obtain ⟨x, hx⟩ := hsurj ⟨ψ, hψ⟩
      have hxval : B (acOracle A) x.1 = ψ := congrArg Subtype.val hx
      rw [← hxval, LinearIsometryEquiv.symm_apply_apply]
      exact x.2
    have hB_init_apply : ∀ (A : SubspaceZ2 (2 * d)) (q : Bool × Vec (2 * d)) (v : Bool)
        (x₁ x₂ : Vec (2 * d)) (w' : W₀) (M : G) (c : Bool) (a₁₂ a₃₄ : Bool × Bool),
        (B (acOracle A) (embedAmp w₀ (subspaceState A))).ofLp (q, v, x₁, x₂, w', M, c, a₁₂, a₃₄) =
          if c = false ∧ a₁₂ = (false, false) ∧ a₃₄ = (false, false) then
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
              (runValue phaseStep U (E (subspaceState (mapSubspace M A)))
                (acOracle (mapSubspace M A)) T).ofLp
                (q, v, M.val *ᵥ x₁, M.val *ᵥ x₂, w')
          else 0 := by
      intro A q v x₁ x₂ w' M c a₁₂ a₃₄
      by_cases hanc : c = false ∧ a₁₂ = (false, false) ∧ a₃₄ = (false, false)
      · rcases hanc with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        simp only [B, LinearIsometryEquiv.trans_apply]
        rw [permUnitary_apply]
        change (liftedSim (fun k => linearIsometryToEquiv (U k)) T (acOracle A) _).ofLp
          (q, v, M.val *ᵥ x₁, M.val *ᵥ x₂, w', M, false, (false, false), (false, false)) = _
        rw [liftedSim_apply]
        have hslice_E : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
            (liftOrigUnitary U_E
              (permUnitary (mapBank1Equiv d W₀)
                (prepGLUnitary U_G (embedAmp w₀ (subspaceState A))))).ofLp
              (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, false,
                (false, false), (false, false))) =
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) •
              E (subspaceState (mapSubspace M A)) := by
          rw [← hU_E, ← map_smul]
          have harg : (WithLp.toLp 2 fun r : OrigIdx d W₀ =>
              (permUnitary (mapBank1Equiv d W₀)
                (prepGLUnitary U_G (embedAmp w₀ (subspaceState A)))).ofLp
                (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, M, false,
                  (false, false), (false, false))) =
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) •
                embedOrig w₀ (subspaceState (mapSubspace M A)) := by
            ext ⟨q'', v'', z₁, z₂, w'''⟩
            dsimp only
            rw [permUnitary_apply]
            change (U_G (WithLp.toLp 2 fun M' : G =>
              (embedAmp w₀ (subspaceState A)).ofLp
                (q'', v'', (M⁻¹).val *ᵥ z₁, z₂, w''', M', false,
                  (false, false), (false, false)))).ofLp M = _
            have hvecG : (WithLp.toLp 2 fun M' : G =>
                (embedAmp w₀ (subspaceState A)).ofLp
                  (q'', v'', (M⁻¹).val *ᵥ z₁, z₂, w''', M', false,
                    (false, false), (false, false))) =
                ((embedOrig w₀ (subspaceState (mapSubspace M A))).ofLp
                  (q'', v'', z₁, z₂, w''')) • ket (1 : G) := by
              ext M'
              dsimp only
              rw [embedAmp_apply, embedOrig_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
                defaultAnc_eq]
              simp only [Prod.mk.injEq, and_true]
              by_cases hcond : q'' = (false, 0) ∧ v'' = false ∧ z₂ = 0 ∧ w''' = w₀
              · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
                by_cases hM' : M' = 1
                · subst hM'
                  simp only [and_self, ↓reduceIte, mul_one]
                  rw [← matrixUnitary_subspaceState, matrixUnitary_apply]
                · simp [hM']
              · have hn1 : ¬ (q'' = (false, 0) ∧ v'' = false ∧ z₂ = 0 ∧ w''' = w₀ ∧ M' = 1) :=
                  fun hc => hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
                simp [hcond, hn1]
            rw [hvecG, map_smul, hU_G]
            simp [unifG, PiLp.smul_apply, smul_eq_mul, mul_comm]
          ext ⟨q', v', y₁, y₂, w''⟩
          dsimp only
          rw [liftOrigUnitary_apply, harg]
        rw [hslice_E]
        have hrun_smul : ∀ (k : ℕ) (a : ℂ) (φ₀ : OrigClonerState d W₀),
            runValue phaseStep U (a • φ₀) (acOracle (mapSubspace M A)) k =
              a • runValue phaseStep U φ₀ (acOracle (mapSubspace M A)) k := by
          intro k a φ₀
          induction k with
          | zero => simp [runValue, map_smul]
          | succ k ih =>
            change U (k + 1) (valueOracle phaseStep (acOracle (mapSubspace M A))
              (runValue phaseStep U (a • φ₀) (acOracle (mapSubspace M A)) k)) = _
            rw [ih, map_smul, map_smul]; rfl
        rw [hrun_smul]; rfl
      · simp only [hanc, ↓reduceIte]
        exact (mem_subAnc0_iff _).mp
          (hB_subAnc0 A _ (embedAmp_mem_subAnc0 w₀ _)) q v x₁ x₂ w' M c a₁₂ a₃₄ hanc
    have hB_prob : ∀ A ∈ SubD,
        ‖pGoodAmp A (B (acOracle A) (embedAmp w₀ (subspaceState A)))‖ ^ 2 = pAvg := by
      intro A hA
      have hAdim : Module.finrank (ZMod 2) A = d := mem_subspacesOfDim.mp hA
      rw [norm_sq_pGoodAmp, twoCopyAcceptProb_eq_sum_w]
      have hsum_eq : ∑ w : (Bool × Vec (2 * d)) × Bool × AmpAnc d W₀,
          ‖∑ x : Vec (2 * d), ∑ y : Vec (2 * d),
            star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) *
              (reassocClonerState (B (acOracle A) (embedAmp w₀ (subspaceState A)))).ofLp
                (x, y, w)‖ ^ 2 =
          (Fintype.card G : ℝ)⁻¹ * ∑ M : G,
            twoCopyAcceptProb (mapSubspace M A)
              (reassocClonerState
                (runValue phaseStep U (E (subspaceState (mapSubspace M A)))
                  (acOracle (mapSubspace M A)) T)) := by
        let eW : ((Bool × Vec (2 * d)) × Bool × AmpAnc d W₀) ≃
            ((G × (Bool × (Bool × Bool) × (Bool × Bool))) ×
              ((Bool × Vec (2 * d)) × Bool × W₀)) :=
          { toFun := fun p => ((p.2.2.2.1, p.2.2.2.2), (p.1, p.2.1, p.2.2.1))
            invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1.1, q.1.2)
            left_inv := fun ⟨_, _, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl }
        rw [Fintype.sum_equiv eW _
          (fun q => ‖∑ x : Vec (2 * d), ∑ y : Vec (2 * d),
            star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) *
              (B (acOracle A) (embedAmp w₀ (subspaceState A))).ofLp
                (q.2.1, q.2.2.1, x, y, q.2.2.2, q.1.1, q.1.2)‖ ^ 2)
          (fun ⟨_, _, _, _, _⟩ => by simp [eW, reassocClonerState_apply])]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun M _ => ?_
        rw [sum_eq_single (false, (false, false), (false, false))]
        · rw [twoCopyAcceptProb_eq_sum_w, mul_sum]
          refine sum_congr rfl fun ⟨q, v, w'⟩ _ => ?_
          have hinnerM : ∑ x : Vec (2 * d), ∑ y : Vec (2 * d),
              star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) *
                (B (acOracle A) (embedAmp w₀ (subspaceState A))).ofLp
                  (q, v, x, y, w', M, false, (false, false), (false, false)) =
              (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
                ∑ x' : Vec (2 * d), ∑ y' : Vec (2 * d),
                  star ((subspaceState (mapSubspace M A)).ofLp x' *
                    (subspaceState (mapSubspace M A)).ofLp y') *
                    (reassocClonerState
                      (runValue phaseStep U (E (subspaceState (mapSubspace M A)))
                        (acOracle (mapSubspace M A)) T)).ofLp (x', y', q, v, w') := by
            let eM : Vec (2 * d) ≃ Vec (2 * d) :=
              { toFun := fun x => M.val *ᵥ x
                invFun := fun x => (M⁻¹).val *ᵥ x
                left_inv := fun x => by
                  dsimp only
                  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
                right_inv := fun x => by
                  dsimp only
                  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] }
            rw [mul_sum]
            refine Fintype.sum_equiv eM _ _ fun x => ?_
            rw [mul_sum]
            refine Fintype.sum_equiv eM _ _ fun y => ?_
            rw [hB_init_apply, reassocClonerState_apply]
            simp only [and_self, ↓reduceIte, eM, Equiv.coe_fn_mk]
            have hMAx : (subspaceState (mapSubspace M A)).ofLp (M.val *ᵥ x) =
                (subspaceState A).ofLp x := by
              rw [← matrixUnitary_subspaceState, matrixUnitary_apply, mulVec_mulVec,
                Units.inv_mul, one_mulVec]
            have hMAy : (subspaceState (mapSubspace M A)).ofLp (M.val *ᵥ y) =
                (subspaceState A).ofLp y := by
              rw [← matrixUnitary_subspaceState, matrixUnitary_apply, mulVec_mulVec,
                Units.inv_mul, one_mulVec]
            rw [hMAx, hMAy]; ring
          rw [hinnerM, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            inv_pow, Real.sq_sqrt hGpos.le]
        · intro rest _ hrest
          refine sum_eq_zero fun ⟨q, v, w'⟩ _ => ?_
          have hnot : ¬ (rest.1 = false ∧ rest.2.1 = (false, false) ∧
              rest.2.2 = (false, false)) := by
            intro hc; apply hrest; rcases rest with ⟨c, a₁₂, a₃₄⟩
            exact Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2)
          have hz : ∑ x : Vec (2 * d), ∑ y : Vec (2 * d),
              star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) *
                (B (acOracle A) (embedAmp w₀ (subspaceState A))).ofLp
                  (q, v, x, y, w', M, rest) = 0 := by
            refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
            rw [hB_init_apply]; simp [hnot]
          rw [hz, norm_zero, zero_pow two_ne_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum_eq]
      exact avg_gl_mapSubspace hAdim (fun B' =>
        twoCopyAcceptProb B'
          (reassocClonerState (runValue phaseStep U (E (subspaceState B')) (acOracle B') T)))
    -- Build Grover iterate `Q` (`2 * T + 12` queries) and amplified circuit `C_amp`.
    let R_alpha : (Bool × Vec (2 * d) → Bool) → AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ := fun x =>
      ((B x).symm.trans (reflInit w₀ x)).trans (B x)
    let Q_op : (Bool × Vec (2 * d) → Bool) → AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ := fun x =>
      ((reflGood x).trans (R_alpha x)).trans negUnitary
    have hQ_circ : IsPhaseCircuit (2 * T + 12) Q_op := by
      have hRa : IsPhaseCircuit (T + 4 + T) R_alpha :=
        isPhaseCircuit_trans (isPhaseCircuit_trans (isPhaseCircuit_symm hB_circ)
          (isPhaseCircuit_reflInit w₀)) hB_circ
      have hQ1 := isPhaseCircuit_trans (isPhaseCircuit_reflGood (d := d) (W₀ := W₀)) hRa
      have hQ2 := isPhaseCircuit_trans hQ1 (isPhaseCircuit_const negUnitary)
      have hcount : 8 + (T + 4 + T) + 0 = 2 * T + 12 := by omega
      rwa [hcount] at hQ2
    set θ : ℝ := Real.arcsin (Real.sqrt pAvg)
    set j : ℕ := ⌊Real.pi / (4 * θ)⌋₊
    let C_amp : (Bool × Vec (2 * d) → Bool) → AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ := fun x =>
      (B x).trans (iterateEquiv (Q_op x) j)
    have hCamp_circ : IsPhaseCircuit (T + j * (2 * T + 12)) C_amp :=
      isPhaseCircuit_trans hB_circ (isPhaseCircuit_iterate hQ_circ j)
    obtain ⟨hsin_ge, hj_le⟩ := grover_boost_ge_half hε hp hhalf
    have hCamp_prob : ∀ A ∈ SubD,
        (1 / 2 : ℝ) ≤ twoCopyAcceptProb A
          (reassocClonerState (C_amp (acOracle A) (embedAmp w₀ (subspaceState A)))) := by
      intro A hA
      let P_sub : SubAnc0 d W₀ →ₗ[ℂ] SubAnc0 d W₀ :=
        { toFun := fun x => ⟨pGoodAmp A x.1, pGoodAmp_mem_subAnc0 A x.2⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
      have hP_idem' : ∀ x : SubAnc0 d W₀, P_sub (P_sub x) = P_sub x := fun x =>
        Subtype.ext (pGoodAmp_idempotent A x.1)
      have hP_sa : ∀ x y : SubAnc0 d W₀, inner ℂ (P_sub x) y = inner ℂ x (P_sub y) := fun x y =>
        pGoodAmp_self_adjoint_inner A x.1 y.1
      let mkSubEquiv : ∀ (V : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀),
          (∀ ψ ∈ SubAnc0 d W₀, V ψ ∈ SubAnc0 d W₀) →
          (∀ ψ ∈ SubAnc0 d W₀, V.symm ψ ∈ SubAnc0 d W₀) →
          SubAnc0 d W₀ ≃ₗᵢ[ℂ] SubAnc0 d W₀ := fun V hV hVs =>
        { toFun := fun x => ⟨V x.1, hV x.1 x.2⟩
          invFun := fun x => ⟨V.symm x.1, hVs x.1 x.2⟩
          left_inv := fun x => Subtype.ext (V.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (V.apply_symm_apply x.1)
          map_add' := fun x y => Subtype.ext (map_add V x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul V c x.1)
          norm_map' := fun x => V.norm_map x.1 }
      have hRg_mem : ∀ ψ ∈ SubAnc0 d W₀, reflGood (acOracle A) ψ ∈ SubAnc0 d W₀ := by
        intro ψ hψ; rw [reflGood_apply_of_subAnc0 A hψ]
        exact (SubAnc0 d W₀).sub_mem hψ ((SubAnc0 d W₀).smul_mem _ (pGoodAmp_mem_subAnc0 A hψ))
      have hRg_symm_mem : ∀ ψ ∈ SubAnc0 d W₀, (reflGood (acOracle A)).symm ψ ∈ SubAnc0 d W₀ := by
        intro ψ hψ
        have hinv : reflGood (acOracle A) (reflGood (acOracle A) ψ) = ψ := by
          have hsub : ψ - (2 : ℂ) • pGoodAmp A ψ ∈ SubAnc0 d W₀ :=
            (SubAnc0 d W₀).sub_mem hψ ((SubAnc0 d W₀).smul_mem _ (pGoodAmp_mem_subAnc0 A hψ))
          rw [reflGood_apply_of_subAnc0 A hψ, reflGood_apply_of_subAnc0 A hsub,
            map_sub, map_smul, pGoodAmp_idempotent]
          module
        rw [(LinearIsometryEquiv.symm_apply_eq _).mpr hinv.symm]
        exact hRg_mem ψ hψ
      have hRi_mem : ∀ ψ ∈ SubAnc0 d W₀, reflInit w₀ (acOracle A) ψ ∈ SubAnc0 d W₀ := by
        intro ψ hψ; rw [reflInit_apply_of_subAnc0 w₀ A hψ]
        exact (SubAnc0 d W₀).sub_mem hψ
          ((SubAnc0 d W₀).smul_mem _ (embedAmp_mem_subAnc0 w₀ (subspaceState A)))
      have hRa_mem : ∀ ψ ∈ SubAnc0 d W₀, R_alpha (acOracle A) ψ ∈ SubAnc0 d W₀ := fun ψ hψ =>
        hB_subAnc0 A _ (hRi_mem _ (hB_symm_subAnc0 A ψ hψ))
      have hRa_symm_mem : ∀ ψ ∈ SubAnc0 d W₀, (R_alpha (acOracle A)).symm ψ ∈ SubAnc0 d W₀ := by
        intro ψ hψ
        have hinv : R_alpha (acOracle A) (R_alpha (acOracle A) ψ) = ψ := by
          simp only [R_alpha, LinearIsometryEquiv.trans_apply,
            LinearIsometryEquiv.symm_apply_apply]
          have h1 := hB_symm_subAnc0 A ψ hψ
          have h1' : (B (acOracle A)).symm ψ -
              (2 * inner ℂ (embedAmp w₀ (subspaceState A)) ((B (acOracle A)).symm ψ)) •
                embedAmp w₀ (subspaceState A) ∈ SubAnc0 d W₀ :=
            (SubAnc0 d W₀).sub_mem h1
              ((SubAnc0 d W₀).smul_mem _ (embedAmp_mem_subAnc0 w₀ (subspaceState A)))
          rw [reflInit_apply_of_subAnc0 w₀ A h1, reflInit_apply_of_subAnc0 w₀ A h1']
          have hαn : inner ℂ (embedAmp w₀ (subspaceState A))
              (embedAmp w₀ (subspaceState A)) = 1 := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), (embedAmp w₀).norm_map, norm_subspaceState]
            simp
          rw [inner_sub_right, inner_smul_right, hαn]
          have hcancel : (B (acOracle A)).symm ψ -
              (2 * inner ℂ (embedAmp w₀ (subspaceState A)) ((B (acOracle A)).symm ψ)) •
                embedAmp w₀ (subspaceState A) -
              (2 * (inner ℂ (embedAmp w₀ (subspaceState A)) ((B (acOracle A)).symm ψ) -
                2 * inner ℂ (embedAmp w₀ (subspaceState A)) ((B (acOracle A)).symm ψ) * 1)) •
                embedAmp w₀ (subspaceState A) = (B (acOracle A)).symm ψ := by
            module
          rw [hcancel, LinearIsometryEquiv.apply_symm_apply]
        rw [(LinearIsometryEquiv.symm_apply_eq _).mpr hinv.symm]
        exact hRa_mem ψ hψ
      have hQ_mem : ∀ ψ ∈ SubAnc0 d W₀, Q_op (acOracle A) ψ ∈ SubAnc0 d W₀ := fun ψ hψ => by
        simp only [Q_op, LinearIsometryEquiv.trans_apply, negUnitary_apply]
        exact (SubAnc0 d W₀).neg_mem (hRa_mem _ (hRg_mem ψ hψ))
      have hQ_symm_mem : ∀ ψ ∈ SubAnc0 d W₀, (Q_op (acOracle A)).symm ψ ∈ SubAnc0 d W₀ := by
        intro ψ hψ
        have hsymm : (Q_op (acOracle A)).symm ψ =
            (reflGood (acOracle A)).symm ((R_alpha (acOracle A)).symm (-ψ)) := by
          rw [LinearIsometryEquiv.symm_apply_eq]
          simp only [Q_op, LinearIsometryEquiv.trans_apply, negUnitary_apply,
            LinearIsometryEquiv.apply_symm_apply, neg_neg]
        rw [hsymm]
        exact hRg_symm_mem _ (hRa_symm_mem _ ((SubAnc0 d W₀).neg_mem hψ))
      let Rg_sub := mkSubEquiv (reflGood (acOracle A)) hRg_mem hRg_symm_mem
      let Ra_sub := mkSubEquiv (R_alpha (acOracle A)) hRa_mem hRa_symm_mem
      let Q_sub := mkSubEquiv (Q_op (acOracle A)) hQ_mem hQ_symm_mem
      let α_sub : SubAnc0 d W₀ :=
        ⟨B (acOracle A) (embedAmp w₀ (subspaceState A)),
          hB_subAnc0 A _ (embedAmp_mem_subAnc0 w₀ _)⟩
      have hα_norm : ‖α_sub‖ = 1 := by
        change ‖B (acOracle A) (embedAmp w₀ (subspaceState A))‖ = 1
        rw [(B (acOracle A)).norm_map, (embedAmp w₀).norm_map, norm_subspaceState]
      have hPα_sq : ‖P_sub α_sub‖ ^ 2 = pAvg := hB_prob A hA
      have hpAvg_pos : 0 < pAvg := lt_of_lt_of_le hε hp
      have hpAvg_lt1 : pAvg < 1 := lt_trans hhalf (by norm_num)
      have hRg_good : Rg_sub (P_sub α_sub) = -P_sub α_sub := by
        apply Subtype.ext
        change reflGood (acOracle A) (pGoodAmp A α_sub.1) = -(pGoodAmp A α_sub.1)
        rw [reflGood_apply_of_subAnc0 A (pGoodAmp_mem_subAnc0 A α_sub.2), pGoodAmp_idempotent]
        module
      have hRg_bad : Rg_sub (α_sub - P_sub α_sub) = α_sub - P_sub α_sub := by
        apply Subtype.ext
        change reflGood (acOracle A) (α_sub.1 - pGoodAmp A α_sub.1) = α_sub.1 - pGoodAmp A α_sub.1
        rw [reflGood_apply_of_subAnc0 A ((SubAnc0 d W₀).sub_mem α_sub.2
          (pGoodAmp_mem_subAnc0 A α_sub.2)), map_sub, pGoodAmp_idempotent, sub_self, smul_zero,
          sub_zero]
      have hRa_alpha : Ra_sub α_sub = -α_sub := by
        apply Subtype.ext
        change B (acOracle A) (reflInit w₀ (acOracle A)
          ((B (acOracle A)).symm (B (acOracle A) (embedAmp w₀ (subspaceState A))))) = -α_sub.1
        rw [LinearIsometryEquiv.symm_apply_apply,
          reflInit_apply_of_subAnc0 w₀ A (embedAmp_mem_subAnc0 w₀ _)]
        have h1 : inner ℂ (embedAmp w₀ (subspaceState A))
            (embedAmp w₀ (subspaceState A)) = 1 := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), (embedAmp w₀).norm_map, norm_subspaceState]
          simp
        rw [h1, mul_one]
        have hneg : embedAmp w₀ (subspaceState A) - (2 : ℂ) • embedAmp w₀ (subspaceState A) =
            -(embedAmp w₀ (subspaceState A)) := by module
        rw [hneg, map_neg]
      have hRa_orth : ∀ ψ : SubAnc0 d W₀, inner ℂ α_sub ψ = 0 → Ra_sub ψ = ψ := by
        intro ψ horth
        apply Subtype.ext
        change B (acOracle A) (reflInit w₀ (acOracle A) ((B (acOracle A)).symm ψ.1)) = ψ.1
        rw [reflInit_apply_of_subAnc0 w₀ A (hB_symm_subAnc0 A ψ.1 ψ.2)]
        have h0 : inner ℂ (embedAmp w₀ (subspaceState A)) ((B (acOracle A)).symm ψ.1) = 0 := by
          have h := (B (acOracle A)).inner_map_map (embedAmp w₀ (subspaceState A))
            ((B (acOracle A)).symm ψ.1)
          rw [LinearIsometryEquiv.apply_symm_apply] at h
          rw [← h]; exact horth
        rw [h0, mul_zero, zero_smul, sub_zero, LinearIsometryEquiv.apply_symm_apply]
      have hQ_eq : ∀ ψ : SubAnc0 d W₀, Q_sub ψ = -(Ra_sub (Rg_sub ψ)) := fun ψ => by
        apply Subtype.ext
        change Q_op (acOracle A) ψ.1 = -(R_alpha (acOracle A) (reflGood (acOracle A) ψ.1))
        simp [Q_op, negUnitary_apply]
      have hgrover := grover_iterate_plane P_sub hP_idem' hP_sa Rg_sub Ra_sub α_sub hα_norm
        hPα_sq hpAvg_pos hpAvg_lt1 hRg_good hRg_bad hRa_alpha hRa_orth Q_sub hQ_eq j
      have hiter_val : ∀ k, (iterateEquiv Q_sub k α_sub).1 =
          iterateEquiv (Q_op (acOracle A)) k α_sub.1 := by
        intro k
        induction k with
        | zero => rw [iterateEquiv_zero, iterateEquiv_zero]
        | succ k ih =>
          rw [iterateEquiv_succ, iterateEquiv_succ]
          change Q_op (acOracle A) (iterateEquiv Q_sub k α_sub).1 = _
          rw [ih]
      have hprob_eq : twoCopyAcceptProb A
          (reassocClonerState (C_amp (acOracle A) (embedAmp w₀ (subspaceState A)))) =
          ‖P_sub (iterateEquiv Q_sub j α_sub)‖ ^ 2 := by
        change twoCopyAcceptProb A (reassocClonerState (iterateEquiv (Q_op (acOracle A)) j
          α_sub.1)) = ‖pGoodAmp A (iterateEquiv Q_sub j α_sub).1‖ ^ 2
        rw [hiter_val j, norm_sq_pGoodAmp]
      rw [hprob_eq, hgrover]
      exact hsin_ge
    obtain ⟨U_amp, hU_amp⟩ := isPhaseCircuit_exists_runValue hCamp_circ
    set T' : ℕ := T + j * (2 * T + 12)
    have havg_ge : (1 / 2 : ℝ) ≤ (#SubD : ℝ)⁻¹ * ∑ A ∈ SubD,
        twoCopyAcceptProb A (reassocClonerState
          (runValue phaseStep U_amp (embedAmp w₀ (subspaceState A)) (acOracle A) T')) := by
      have hterm : ∀ A ∈ SubD, (1 / 2 : ℝ) ≤
          twoCopyAcceptProb A (reassocClonerState
            (runValue phaseStep U_amp (embedAmp w₀ (subspaceState A)) (acOracle A) T')) := by
        intro A hA
        rw [← hU_amp]
        exact hCamp_prob A hA
      calc (1 / 2 : ℝ) = (#SubD : ℝ)⁻¹ * ∑ _A ∈ SubD, (1 / 2 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSubD_pos.ne', one_mul]
        _ ≤ (#SubD : ℝ)⁻¹ * ∑ A ∈ SubD, _ :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    have hconst := ac12_constant_prob_query_bound hd phaseStep U_amp (embedAmp w₀) T' havg_ge
    have hsq : Real.sqrt ((2 : ℝ) ^ d) ≤ 128 * (T' : ℝ) := by
      have h := Real.sqrt_le_sqrt hconst
      have h16 : Real.sqrt (16384 * (T' : ℝ) ^ 2) = 128 * (T' : ℝ) := by
        rw [show (16384 : ℝ) * (T' : ℝ) ^ 2 = (128 * (T' : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rwa [h16] at h
    have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsε_le : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le_one
    have hT'_le : (T' : ℝ) ≤ (3 * (T : ℝ) + 12) / Real.sqrt ε := by
      have h1 : (T : ℝ) ≤ (T : ℝ) / Real.sqrt ε := by
        rw [le_div_iff₀ hsε_pos]
        exact mul_le_of_le_one_right (Nat.cast_nonneg T) hsε_le
      have h2 : (j : ℝ) * (2 * (T : ℝ) + 12) ≤ (2 * (T : ℝ) + 12) / Real.sqrt ε := by
        calc (j : ℝ) * (2 * (T : ℝ) + 12)
            ≤ (1 / Real.sqrt ε) * (2 * (T : ℝ) + 12) :=
              mul_le_mul_of_nonneg_right hj_le (by positivity)
          _ = (2 * (T : ℝ) + 12) / Real.sqrt ε := by ring
      have hcast : (T' : ℝ) = (T : ℝ) + (j : ℝ) * (2 * (T : ℝ) + 12) := by
        dsimp only [T']; push_cast; ring
      rw [hcast]
      linarith [show (T : ℝ) / Real.sqrt ε + (2 * (T : ℝ) + 12) / Real.sqrt ε =
        (3 * (T : ℝ) + 12) / Real.sqrt ε by ring]
    have hmul : Real.sqrt ε * Real.sqrt ((2 : ℝ) ^ d) ≤ 384 * (T : ℝ) + 1536 := by
      have h := mul_le_mul_of_nonneg_left (le_trans hsq (mul_le_mul_of_nonneg_left hT'_le
        (by norm_num))) hsε_pos.le
      have hsimp : Real.sqrt ε * (128 * ((3 * (T : ℝ) + 12) / Real.sqrt ε)) =
          384 * (T : ℝ) + 1536 := by
        field_simp [hsε_pos.ne']; ring
      linarith
    have h4096 : (4096 : ℝ) ≤ Real.sqrt ε * Real.sqrt ((2 : ℝ) ^ d) := by
      rw [← Real.sqrt_mul hε.le]
      have h := Real.sqrt_le_sqrt hεd
      have h24 : Real.sqrt ((2 : ℝ) ^ 24) = 4096 := by
        rw [show (2 : ℝ) ^ 24 = 4096 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h24] at h
    linarith

/-- **Unconditional probability upper bound form of [AC12, Theorem 25]**: for all `d ≥ 8` and
all `T : ℕ`, any `T`-query cloning algorithm achieves average cloning probability at most
`(2^24 + 768^2 · T^2) · 2^{-d}`. -/
theorem ac12_theorem25_prob_bound {d : ℕ} (hd : 8 ≤ d) {W₀ : Type*} [Fintype W₀]
    (U : ℕ → OrigClonerState d W₀ →ₗᵢ[ℂ] OrigClonerState d W₀)
    (E : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ] OrigClonerState d W₀)
    (T : ℕ) :
    (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        twoCopyAcceptProb A
          (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)) ≤
      ((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d := by
  set pAvg : ℝ := (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
    ∑ A ∈ subspacesOfDim (2 * d) d,
      twoCopyAcceptProb A
        (reassocClonerState (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  by_cases hbig : (2 : ℝ) ^ 24 ≤ pAvg * (2 : ℝ) ^ d
  · have hp_pos : 0 < pAvg := by
      have hpos : (0 : ℝ) < pAvg * (2 : ℝ) ^ d := lt_of_lt_of_le (by positivity) hbig
      exact (mul_pos_iff_of_pos_right h2d_pos).mp hpos
    have hq := ac12_theorem25 hd U E T hp_pos hbig le_rfl
    have hmul : Real.sqrt pAvg * Real.sqrt ((2 : ℝ) ^ d) ≤ 768 * (T : ℝ) := by linarith
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hmul
    rw [mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt h2d_pos.le, mul_pow] at hsq
    have hdiv := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr h2d_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ h2d_pos.ne', mul_one, ← inv_pow] at hdiv
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 24 * (2 : ℝ)⁻¹ ^ d := by positivity
    linarith
  · push Not at hbig
    have hdiv := mul_le_mul_of_nonneg_right hbig.le (inv_nonneg.mpr h2d_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ h2d_pos.ne', mul_one, ← inv_pow] at hdiv
    have hnn : (0 : ℝ) ≤ 768 ^ 2 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d := by positivity
    linarith

/-- **Asymptotic [AC12, Theorem 25]**: for any linearly growing subspace dimension
`d(λ) = Ω(λ)` and any polynomially bounded query count `T(λ) = poly(λ)`, the average cloning
probability over uniformly random `d(λ)`-dimensional subspaces of `ℤ₂^{2 d(λ)}` is negligible
in `λ`. -/
theorem ac12_theorem25_poly_negl
    (d : ℕ → ℕ) (hd_lin : ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ᶠ lam in atTop, lam ≤ c₀ * d lam)
    (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T)
    (W₀ : ℕ → Type*) [∀ lam, Fintype (W₀ lam)]
    (U : ∀ lam, ℕ → OrigClonerState (d lam) (W₀ lam) →ₗᵢ[ℂ] OrigClonerState (d lam) (W₀ lam))
    (E : ∀ lam, EuclideanSpace ℂ (Vec (2 * d lam)) →ₗᵢ[ℂ] OrigClonerState (d lam) (W₀ lam)) :
    Cslib.Crypto.Negligible (fun lam =>
      Real.toNNReal ((#(subspacesOfDim (2 * d lam) (d lam)) : ℝ)⁻¹ *
        ∑ A ∈ subspacesOfDim (2 * d lam) (d lam),
          twoCopyAcceptProb A
            (reassocClonerState
              (runValue phaseStep (U lam) (E lam (subspaceState A)) (acOracle A) (T lam))))) := by
  rcases hd_lin with ⟨c₀, hc₀_pos, hd_ev⟩
  obtain ⟨cT, degT, hT_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
  have hgeom : Cslib.Crypto.Negligible (fun k => ((2 : ℝ≥0)⁻¹) ^ k) :=
    Cslib.Crypto.negligible_geometric (by norm_num)
  have hd_tendsto : Tendsto d atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    rw [Filter.eventually_atTop] at hd_ev
    rcases hd_ev with ⟨N, hN⟩
    refine ⟨max N (c₀ * b), fun lam hlam => ?_⟩
    have h1 := hN lam (le_of_max_le_left hlam)
    have h2 : c₀ * b ≤ lam := le_of_max_le_right hlam
    nlinarith
  have hgeom_d : Cslib.Crypto.Negligible (fun lam => ((2 : ℝ≥0)⁻¹) ^ (d lam)) :=
    hgeom.comp_of_polynomial_bound hd_tendsto
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const c₀)
        Cslib.PolynomiallyBounded.id) hd_ev
  rw [Cslib.Crypto.negligible_iff_coe] at hgeom_d ⊢
  intro k
  have hpoly_deg : Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ))
      (fun lam => ((2 : ℝ)⁻¹ ^ d lam)) := by
    simpa using hgeom_d
  have hdec := hpoly_deg (k + 2 * degT)
  have hzero : Tendsto (fun lam : ℕ =>
      (lam : ℝ) ^ k * (((2 : ℝ) ^ 24 + 768 ^ 2 * ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2) *
        (2 : ℝ)⁻¹ ^ d lam)) atTop (nhds 0) := by
    have hC : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ lam : ℕ in atTop,
        (lam : ℝ) ^ k * ((2 : ℝ) ^ 24 + 768 ^ 2 * ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2) ≤
          M * (lam : ℝ) ^ (k + 2 * degT) := by
      refine ⟨(2 : ℝ) ^ 24 + 768 ^ 2 * (cT : ℝ) ^ 2 * (2 : ℝ) ^ (2 * degT), by positivity, ?_⟩
      rw [Filter.eventually_atTop]
      refine ⟨1, fun lam hlam => ?_⟩
      have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
      have hadd : (lam : ℝ) + 1 ≤ 2 * (lam : ℝ) := by linarith
      have hpow1 : ((lam : ℝ) + 1) ^ degT ≤ (2 * (lam : ℝ)) ^ degT :=
        pow_le_pow_left₀ (by positivity) hadd degT
      have hpow2 : (((lam : ℝ) + 1) ^ degT) ^ 2 ≤
          (2 : ℝ) ^ (2 * degT) * (lam : ℝ) ^ (2 * degT) := by
        calc (((lam : ℝ) + 1) ^ degT) ^ 2
            ≤ ((2 * (lam : ℝ)) ^ degT) ^ 2 := pow_le_pow_left₀ (by positivity) hpow1 2
          _ = (2 : ℝ) ^ (2 * degT) * (lam : ℝ) ^ (2 * degT) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm degT 2]
      have h1le : (1 : ℝ) ≤ (lam : ℝ) ^ (2 * degT) := one_le_pow₀ hlam1
      have hmain : (2 : ℝ) ^ 24 + 768 ^ 2 * ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2 ≤
          ((2 : ℝ) ^ 24 + 768 ^ 2 * (cT : ℝ) ^ 2 * (2 : ℝ) ^ (2 * degT)) *
            (lam : ℝ) ^ (2 * degT) := by
        have hsq : ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2 ≤
            (cT : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * degT) * (lam : ℝ) ^ (2 * degT)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow2 (sq_nonneg _)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 24 by positivity]
      calc (lam : ℝ) ^ k * ((2 : ℝ) ^ 24 + 768 ^ 2 * ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2)
          ≤ (lam : ℝ) ^ k * (((2 : ℝ) ^ 24 + 768 ^ 2 * (cT : ℝ) ^ 2 * (2 : ℝ) ^ (2 * degT)) *
              (lam : ℝ) ^ (2 * degT)) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
        _ = ((2 : ℝ) ^ 24 + 768 ^ 2 * (cT : ℝ) ^ 2 * (2 : ℝ) ^ (2 * degT)) *
              (lam : ℝ) ^ (k + 2 * degT) := by rw [pow_add]; ring
    rcases hC with ⟨M, hM_nn, hM_ev⟩
    have hupper : Tendsto (fun lam : ℕ => M * ((lam : ℝ) ^ (k + 2 * degT) * (2 : ℝ)⁻¹ ^ d lam))
        atTop (nhds 0) := by
      simpa using hdec.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun lam => by positivity) ?_ hupper
    filter_upwards [hM_ev] with lam hlam
    have := mul_le_mul_of_nonneg_right hlam (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d lam by positivity)
    linarith
  have hd8 : ∀ᶠ lam in atTop, 8 ≤ d lam := hd_tendsto.eventually (eventually_ge_atTop 8)
  refine squeeze_zero' (Eventually.of_forall fun lam => by positivity) ?_ hzero
  filter_upwards [hd8] with lam h8
  have hpb := ac12_theorem25_prob_bound h8 (U lam) (E lam) (T lam)
  have hnn : 0 ≤ (#(subspacesOfDim (2 * d lam) (d lam)) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d lam) (d lam),
        twoCopyAcceptProb A
          (reassocClonerState
            (runValue phaseStep (U lam) (E lam (subspaceState A)) (acOracle A) (T lam))) :=
    mul_nonneg (by positivity) (sum_nonneg fun A _ => by
      rw [twoCopyAcceptProb_eq_norm_sq]; exact sq_nonneg _)
  rw [Real.coe_toNNReal _ hnn]
  have hTcast : (T lam : ℝ) ≤ (cT : ℝ) * ((lam : ℝ) + 1) ^ degT := by
    exact_mod_cast hT_le lam
  have hTsq : (T lam : ℝ) ^ 2 ≤ ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hTcast 2
  have hle : ((2 : ℝ) ^ 24 + 768 ^ 2 * (T lam : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d lam ≤
      ((2 : ℝ) ^ 24 + 768 ^ 2 * ((cT : ℝ) * ((lam : ℝ) + 1) ^ degT) ^ 2) * (2 : ℝ)⁻¹ ^ d lam :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_trans hpb hle) (by positivity)

end Papers.arxiv_2110_09733
