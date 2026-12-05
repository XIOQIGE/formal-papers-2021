module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.EnsemblesStep

import Mathlib.Tactic.Ring

/-!
# Symmetric and Hermitian Two-Step Householder Dice: State and Algebraic Coupling

State recursion, pathwise matrix coupling, and two-step replacement identity for the `GOE(n)` and
`GUE(n)` Householder Dice reductions (`2 * T ≤ n`) from Section 3.4 (``) of
`arXiv:2101.07464` (Yue M. Lu, "Householder Dice"), proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix NNReal

/-! ### Alternating access modes and two-step state (`2 * T ≤ n`) -/

section SymmGaussianState

/-- Alternating step modes `[.direct, .adjoint, ...]` of length `2 * T`. -/
def goeStepMode (T : ℕ) : Fin (2 * T) → AccessMode :=
  fun s ↦ if s.1 % 2 = 0 then .direct else .adjoint

theorem goeStepMode_even (T : ℕ) {k : ℕ} (hk : k < T) :
    goeStepMode T ⟨2 * k, by omega⟩ = .direct := by
  simp [goeStepMode]

theorem goeStepMode_odd (T : ℕ) {k : ℕ} (hk : k < T) :
    goeStepMode T ⟨2 * k + 1, by omega⟩ = .adjoint := by
  simp [goeStepMode]

theorem rCount_goeStepMode_two_mul (T k : ℕ) (hk : k ≤ T) :
    rCount (goeStepMode T) (2 * k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      rCount_succ_adjoint _ (by omega) (goeStepMode_odd T hk),
      rCount_succ_direct _ (by omega) (goeStepMode_even T hk), ih (Nat.le_of_succ_le hk)]

theorem lCount_goeStepMode_two_mul (T k : ℕ) (hk : k ≤ T) :
    lCount (goeStepMode T) (2 * k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      lCount_succ_adjoint _ (by omega) (goeStepMode_odd T hk),
      lCount_succ_direct _ (by omega) (goeStepMode_even T hk), ih (Nat.le_of_succ_le hk)]

/-- Internal state maintained by the two-step symmetric/Hermitian Gaussian HD algorithm. -/
@[ext]
structure SymmGaussHDState (𝕜 : Type*) (n T d : ℕ) where
  /-- Current trajectory buffer `x : Fin (T + d + 1) → Fin n → 𝕜`. -/
  x : Fin (T + d + 1) → Fin n → 𝕜
  /-- Accumulated Householder reflectors and rank-one vectors `(R, L, u, v)`. -/
  rluv : GaussRLUV 𝕜 n n

/-- Recursive two-step Gaussian HD state for `c • (Q + Qᴴ)` (`2 * T ≤ n`). Each iteration queries
`gaussAdvance` twice on `x_t`: first `.direct` (`Q *ᵥ x_t`), then `.adjoint` (`Qᴴ *ᵥ x_t`). -/
def symmGaussHDState {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) :
    ∀ (k : ℕ) (hk : k ≤ T), GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega) →
      SymmGaussHDState 𝕜 n T d
  | 0, _, _ =>
    { x := fun i ↦ if hi : i.1 < d + 1 then xInit ⟨i.1, hi⟩ else 0
      rluv := gaussRLUVInit n n }
  | k + 1, hk1, g =>
    let prev := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1)
      (fun j ↦ g ⟨j.1, by omega⟩)
    let xt : Fin n → 𝕜 := prev.x ⟨d + k, by omega⟩
    let hk2 : 2 * k < 2 * T := by omega
    let hk21 : 2 * k + 1 < 2 * T := by omega
    let adv1 := gaussAdvance hT hT (2 * k) hk2
      (castVec (inDim_square n _).symm xt) (g ⟨2 * k, by omega⟩) prev.rluv
    let adv2 := gaussAdvance hT hT (2 * k + 1) hk21
      (castVec (inDim_square n _).symm xt) (g ⟨2 * k + 1, by omega⟩) adv1.1
    let yk : Fin n → 𝕜 :=
      (c : 𝕜) • (castVec (outDim_square n _) adv1.2 + castVec (outDim_square n _) adv2.2)
    let win : Fin (d + 1) → Fin n → 𝕜 := fun j ↦ prev.x ⟨d + k - j.1, by omega⟩
    { x := Function.update prev.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ yk win)
      rluv := adv2.1 }

theorem symmGaussHDState_zero {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * 0) (by omega)) :
    symmGaussHDState hT c f xInit 0 (Nat.zero_le T) g =
      { x := fun i ↦ if hi : i.1 < d + 1 then xInit ⟨i.1, hi⟩ else 0
        rluv := gaussRLUVInit n n } := (rfl)

theorem symmGaussHDState_succ {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega)) :
    symmGaussHDState hT c f xInit (k + 1) hk1 g =
      let prev := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1)
        (fun j ↦ g ⟨j.1, by omega⟩)
      let xt : Fin n → 𝕜 := prev.x ⟨d + k, by omega⟩
      let hk2 : 2 * k < 2 * T := by omega
      let hk21 : 2 * k + 1 < 2 * T := by omega
      let adv1 := gaussAdvance hT hT (2 * k) hk2
        (castVec (inDim_square n _).symm xt) (g ⟨2 * k, by omega⟩) prev.rluv
      let adv2 := gaussAdvance hT hT (2 * k + 1) hk21
        (castVec (inDim_square n _).symm xt) (g ⟨2 * k + 1, by omega⟩) adv1.1
      let yk : Fin n → 𝕜 :=
        (c : 𝕜) • (castVec (outDim_square n _) adv1.2 + castVec (outDim_square n _) adv2.2)
      let win : Fin (d + 1) → Fin n → 𝕜 := fun j ↦ prev.x ⟨d + k - j.1, by omega⟩
      { x := Function.update prev.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ yk win)
        rluv := adv2.1 } := (rfl)

/-- Cast-free two-step symmetric/Hermitian Gaussian HD trajectory over `Fin n → 𝕜`. -/
def hdSymmGaussTrajectorySq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T)) :
    Fin (T + d + 1) → Fin n → 𝕜 :=
  (symmGaussHDState hT c f xInit T le_rfl (restrictStepVecs (2 * T) le_rfl g)).x

theorem hdSymmGaussTrajectorySq_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T)) :
    hdSymmGaussTrajectorySq hT c f xInit g =
      (symmGaussHDState hT c f xInit T le_rfl (restrictStepVecs (2 * T) le_rfl g)).x := (rfl)

/-- Invariant matrix representation `Q^{(k)}` after `k` macro-steps (`2 * k` micro-steps). -/
def symmGaussRep {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk : k ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega))
    (G : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  let st := symmGaussHDState hT c f xInit k hk g
  (∑ i ∈ Finset.range (2 * k), Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i))) +
    ((prefixProdRight st.rluv.L k)ᴴ * suffixProj n k * G * suffixProj n k *
      prefixProdRight st.rluv.R k)

theorem symmGaussRep_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk : k ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega))
    (G : Matrix (Fin n) (Fin n) 𝕜) :
    symmGaussRep hT c f k hk xInit g G =
      (∑ i ∈ Finset.range (2 * k),
        Matrix.vecMulVec ((symmGaussHDState hT c f xInit k hk g).rluv.u i)
          (star ((symmGaussHDState hT c f xInit k hk g).rluv.v i))) +
      (((prefixProdRight (symmGaussHDState hT c f xInit k hk g).rluv.L k)ᴴ * suffixProj n k *
        G * suffixProj n k *
        prefixProdRight (symmGaussHDState hT c f xInit k hk g).rluv.R k) :
        Matrix (Fin n) (Fin n) 𝕜) := (rfl)

@[simp] theorem symmGaussRep_zero {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * 0) (by omega))
    (G : Matrix (Fin n) (Fin n) 𝕜) :
    symmGaussRep hT c f 0 (Nat.zero_le T) xInit g G = G := by
  simp [symmGaussRep]

/-- Simplified expansion of two consecutive `gaussAdvance` calls at indices `2 * k` (`.direct`)
and `2 * k + 1` (`.adjoint`). -/
theorem gaussAdvance_two_steps {𝕜 : Type*} [RCLike 𝕜] {n T : ℕ} (hT : 2 * T ≤ n)
    (k : ℕ) (hk : k < T) (xt : Fin n → 𝕜)
    (g0 : Fin (outDim n n (goeStepMode T ⟨2 * k, by omega⟩)) → 𝕜)
    (g1 : Fin (outDim n n (goeStepMode T ⟨2 * k + 1, by omega⟩)) → 𝕜)
    (acc : GaussRLUV 𝕜 n n) :
    let hk2 : 2 * k < 2 * T := by omega
    let hk21 : 2 * k + 1 < 2 * T := by omega
    let adv1 := gaussAdvance hT hT (2 * k) hk2 (castVec (inDim_square n _).symm xt) g0 acc
    let adv2 := gaussAdvance hT hT (2 * k + 1) hk21
      (castVec (inDim_square n _).symm xt) g1 adv1.1
    let hk_n : k < n := by omega
    let Rk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight acc.R k *ᵥ xt)
    let Lk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight acc.L k *ᵥ xt)
    let R' := Function.update acc.R k Rk
    let L' := Function.update acc.L k Lk
    let u0 := (prefixProdRight acc.L k)ᴴ *ᵥ (suffixProj n k *ᵥ castVec (outDim_square n _) g0)
    let v0 := (prefixProdRight R' (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let u1 := (prefixProdRight L' (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let v1 := (prefixProdRight R' (k + 1))ᴴ *ᵥ
      (suffixProj n (k + 1) *ᵥ castVec (outDim_square n _) g1)
    let u' := Function.update (Function.update acc.u (2 * k) u0) (2 * k + 1) u1
    let v' := Function.update (Function.update acc.v (2 * k) v0) (2 * k + 1) v1
    adv2.1.R = R' ∧ adv2.1.L = L' ∧ adv2.1.u = u' ∧ adv2.1.v = v' ∧
      castVec (outDim_square n _) adv1.2 =
        ∑ i ∈ Finset.range (2 * k + 1), (star (v' i) ⬝ᵥ xt) • u' i ∧
      castVec (outDim_square n _) adv2.2 =
        ∑ i ∈ Finset.range (2 * k + 2), (star (u' i) ⬝ᵥ xt) • v' i := by
  intro hk2 hk21 adv1 adv2 hk_n Rk Lk R' L' u0 v0 u1 v1 u' v'
  have hmd0 : goeStepMode T ⟨2 * k, hk2⟩ = .direct := goeStepMode_even T hk
  have hmd1 : goeStepMode T ⟨2 * k + 1, hk21⟩ = .adjoint := goeStepMode_odd T hk
  have hr0 : rCount (goeStepMode T) (2 * k) = k :=
    rCount_goeStepMode_two_mul T k (Nat.le_of_lt hk)
  have hl0 : lCount (goeStepMode T) (2 * k) = k :=
    lCount_goeStepMode_two_mul T k (Nat.le_of_lt hk)
  have hr1 : rCount (goeStepMode T) (2 * k + 1) = k + 1 := by
    rw [rCount_succ_direct _ hk2 hmd0, hr0]
  have hl1 : lCount (goeStepMode T) (2 * k + 1) = k := by
    rw [lCount_succ_direct _ hk2 hmd0, hl0]
  have hadv1 := gaussAdvance_direct hT hT (2 * k) hk2
    (castVec (inDim_square n _).symm xt) g0 acc hmd0
  dsimp only at hadv1
  simp only [hr0, hl0, castVec_castVec, castVec_rfl] at hadv1
  have hadv2 := gaussAdvance_adjoint hT hT (2 * k + 1) hk21
    (castVec (inDim_square n _).symm xt) g1 adv1.1 hmd1
  dsimp only [adv1] at hadv2
  rw [hadv1] at hadv2
  dsimp only at hadv2
  simp only [hr1, hl1, castVec_castVec, castVec_rfl] at hadv2
  dsimp only [adv2, adv1]; rw [hadv1, hadv2]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [castVec_castVec, castVec_rfl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ 2 * k + 1 := by have := Finset.mem_range.mp hi; omega
    simp only [u', v', Function.update_of_ne hi_ne]
    rfl
  · rw [castVec_castVec, castVec_rfl]

theorem symmGaussHDState_succ_parts {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (k : ℕ) (hk1 : k + 1 ≤ T)
    (g : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega)) :
    let st := symmGaussHDState hT c f xInit (k + 1) hk1 g
    let prev := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1)
      (fun j ↦ g ⟨j.1, by omega⟩)
    let xt := prev.x ⟨d + k, by omega⟩
    let hk_n : k < n := by omega
    let Rk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight prev.rluv.R k *ᵥ xt)
    let Lk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight prev.rluv.L k *ᵥ xt)
    let R' := Function.update prev.rluv.R k Rk
    let L' := Function.update prev.rluv.L k Lk
    let g0 := castVec (outDim_square n _) (g ⟨2 * k, by omega⟩)
    let g1 := castVec (outDim_square n _) (g ⟨2 * k + 1, by omega⟩)
    let u0 := (prefixProdRight prev.rluv.L k)ᴴ *ᵥ (suffixProj n k *ᵥ g0)
    let v0 := (prefixProdRight R' (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let u1 := (prefixProdRight L' (k + 1))ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜)
    let v1 := (prefixProdRight R' (k + 1))ᴴ *ᵥ (suffixProj n (k + 1) *ᵥ g1)
    let u' := Function.update (Function.update prev.rluv.u (2 * k) u0) (2 * k + 1) u1
    let v' := Function.update (Function.update prev.rluv.v (2 * k) v0) (2 * k + 1) v1
    let yk : Fin n → 𝕜 :=
      (c : 𝕜) • (∑ i ∈ Finset.range (2 * k + 1), (star (v' i) ⬝ᵥ xt) • u' i +
        ∑ i ∈ Finset.range (2 * k + 2), (star (u' i) ⬝ᵥ xt) • v' i)
    let win : Fin (d + 1) → Fin n → 𝕜 := fun j ↦ prev.x ⟨d + k - j.1, by omega⟩
    st.x = Function.update prev.x ⟨d + k + 1, by omega⟩ (f ⟨k, hk1⟩ yk win) ∧
      st.rluv.R = R' ∧ st.rluv.L = L' ∧ st.rluv.u = u' ∧ st.rluv.v = v' := by
  have h2 := gaussAdvance_two_steps hT k hk1
    ((symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g ⟨j.1, by omega⟩)).x
      ⟨d + k, by omega⟩)
    (g ⟨2 * k, by omega⟩) (g ⟨2 * k + 1, by omega⟩)
    (symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1) (fun j ↦ g ⟨j.1, by omega⟩)).rluv
  dsimp only at h2 ⊢
  rw [symmGaussHDState_succ]; dsimp only
  rw [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma restrictStepVecs_cast {𝕜 : Type*} {m n T : ℕ} {mode : Fin T → AccessMode}
    {k k' : ℕ} (hk : k ≤ T) (hk' : k' ≤ T) (hkk' : k ≤ k') (g : GaussStepVecs 𝕜 m n T mode) :
    (fun j : Fin k ↦ restrictStepVecs k' hk' g ⟨j.1, by omega⟩) =
      restrictStepVecs k hk g := by
  funext j; simp only [restrictStepVecs_apply]

theorem symmGaussHDState_prefix_congr {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n)
    (c : ℝ) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T))
    {k k' : ℕ} (hk : k ≤ T) (hk' : k' ≤ T) (hle : k ≤ k') :
    let st := symmGaussHDState hT c f xInit k hk (restrictStepVecs (2 * k) (by omega) g)
    let st' := symmGaussHDState hT c f xInit k' hk' (restrictStepVecs (2 * k') (by omega) g)
    (∀ i : Fin (T + d + 1), i.1 ≤ d + k → st'.x i = st.x i) ∧
      (∀ j, j < k → st'.rluv.R j = st.rluv.R j ∧ st'.rluv.L j = st.rluv.L j) ∧
      (∀ i, i < 2 * k → st'.rluv.u i = st.rluv.u i ∧ st'.rluv.v i = st.rluv.v i) := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · have hk'le : k ≤ k' := Nat.lt_succ_iff.mp hlt
      obtain ⟨ihx, ihRL, ihuv⟩ := ih (Nat.le_of_succ_le hk') hk'le
      have hp := symmGaussHDState_succ_parts hT c f xInit k' hk'
        (restrictStepVecs (2 * (k' + 1)) (by omega) g)
      dsimp only at hp
      rw [restrictStepVecs_cast (by omega) (by omega) (by omega) g] at hp
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · have hne : i ≠ ⟨d + k' + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [hp.1, Function.update_of_ne hne]; exact ihx i hi
      · have hne : j ≠ k' := by omega
        rw [hp.2.1, hp.2.2.1, Function.update_of_ne hne, Function.update_of_ne hne]
        exact ihRL j hj
      · have hne0 : i ≠ 2 * k' := by omega
        have hne1 : i ≠ 2 * k' + 1 := by omega
        rw [hp.2.2.2.1, hp.2.2.2.2, Function.update_of_ne hne1, Function.update_of_ne hne0,
          Function.update_of_ne hne1, Function.update_of_ne hne0]
        exact ihuv i hi

end SymmGaussianState

/-! ### Pathwise coupling via `symmGaussRep` and step replacement identity -/

section SymmPathwiseCoupling

private lemma symmGaussHDState_step_formulas {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ}
    (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T))
    {t : ℕ} (ht : t < T) :
    let st := symmGaussHDState hT c f xInit T le_rfl (restrictStepVecs (2 * T) le_rfl g)
    let xt := st.x ⟨d + t, by omega⟩
    let ht_n : t < n := by omega
    let g0 : Fin n → 𝕜 := castVec (outDim_square n _) (g ⟨2 * t, by omega⟩)
    let g1 : Fin n → 𝕜 := castVec (outDim_square n _) (g ⟨2 * t + 1, by omega⟩)
    st.rluv.R t = genHouseholder ⟨t, ht_n⟩ (prefixProdRight st.rluv.R t *ᵥ xt) ∧
      st.rluv.L t = genHouseholder ⟨t, ht_n⟩ (prefixProdRight st.rluv.L t *ᵥ xt) ∧
      st.rluv.u (2 * t) = (prefixProdRight st.rluv.L t)ᴴ *ᵥ (suffixProj n t *ᵥ g0) ∧
      st.rluv.v (2 * t) = (prefixProdRight st.rluv.R (t + 1))ᴴ *ᵥ Pi.single ⟨t, ht_n⟩ 1 ∧
      st.rluv.u (2 * t + 1) = (prefixProdRight st.rluv.L (t + 1))ᴴ *ᵥ Pi.single ⟨t, ht_n⟩ 1 ∧
      st.rluv.v (2 * t + 1) =
        (prefixProdRight st.rluv.R (t + 1))ᴴ *ᵥ (suffixProj n (t + 1) *ᵥ g1) := by
  intro st xt ht_n g0 g1
  have hp_t :=
    symmGaussHDState_prefix_congr hT c f xInit g (Nat.le_of_lt ht) le_rfl (Nat.le_of_lt ht)
  have hp_t1 := symmGaussHDState_prefix_congr hT c f xInit g ht le_rfl ht
  dsimp only at hp_t hp_t1
  let st_t := symmGaussHDState hT c f xInit t (Nat.le_of_lt ht)
    (restrictStepVecs (2 * t) (by omega) g)
  let st_t1 := symmGaussHDState hT c f xInit (t + 1) ht
    (restrictStepVecs (2 * (t + 1)) (by omega) g)
  have hxt : xt = st_t.x ⟨d + t, by omega⟩ := hp_t.1 ⟨d + t, by omega⟩ le_rfl
  have hRt_pre : prefixProdRight st.rluv.R t = prefixProdRight st_t.rluv.R t :=
    prefixProdRight_congr fun j hj ↦ (hp_t.2.1 j hj).1
  have hLt_pre : prefixProdRight st.rluv.L t = prefixProdRight st_t.rluv.L t :=
    prefixProdRight_congr fun j hj ↦ (hp_t.2.1 j hj).2
  have hRt1_pre : prefixProdRight st.rluv.R (t + 1) = prefixProdRight st_t1.rluv.R (t + 1) :=
    prefixProdRight_congr fun j hj ↦ (hp_t1.2.1 j hj).1
  have hLt1_pre : prefixProdRight st.rluv.L (t + 1) = prefixProdRight st_t1.rluv.L (t + 1) :=
    prefixProdRight_congr fun j hj ↦ (hp_t1.2.1 j hj).2
  have hsp := symmGaussHDState_succ_parts hT c f xInit t ht
    (restrictStepVecs (2 * (t + 1)) (by omega) g)
  dsimp only at hsp
  rw [restrictStepVecs_cast (by omega) (by omega) (by omega) g] at hsp
  have hg0_eq : castVec (outDim_square n _)
      (restrictStepVecs (2 * (t + 1)) (by omega) g ⟨2 * t, by omega⟩) = g0 := by
    dsimp only [g0]; ext i; simp only [castVec_apply, restrictStepVecs_apply]
  have hg1_eq : castVec (outDim_square n _)
      (restrictStepVecs (2 * (t + 1)) (by omega) g ⟨2 * t + 1, by omega⟩) = g1 := by
    dsimp only [g1]; ext i; simp only [castVec_apply, restrictStepVecs_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hp_t1.2.1 t (Nat.lt_succ_self t)).1, hsp.2.1, Function.update_self, hxt, hRt_pre]
  · rw [(hp_t1.2.1 t (Nat.lt_succ_self t)).2, hsp.2.2.1, Function.update_self, hxt, hLt_pre]
  · rw [(hp_t1.2.2 (2 * t) (by omega)).1, hsp.2.2.2.1,
      Function.update_of_ne (by omega : 2 * t ≠ 2 * t + 1), Function.update_self,
      hg0_eq, hLt_pre]
  · rw [(hp_t1.2.2 (2 * t) (by omega)).2, hsp.2.2.2.2,
      Function.update_of_ne (by omega : 2 * t ≠ 2 * t + 1), Function.update_self,
      hRt1_pre, hsp.2.1]
  · rw [(hp_t1.2.2 (2 * t + 1) (by omega)).1, hsp.2.2.2.1, Function.update_self,
      hLt1_pre, hsp.2.2.1]
  · rw [(hp_t1.2.2 (2 * t + 1) (by omega)).2, hsp.2.2.2.2, Function.update_self, hg1_eq,
      hRt1_pre, hsp.2.1]

/-- Pathwise coupling for `symmGaussRep`: applying `Q = symmGaussRep T` and `Qᴴ` to `x_t`
reproduces the two `gaussAdvance` outputs `(y₁, y₂)` at step `t`. -/
theorem symmGaussRep_mulVec_eq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T))
    (G : Matrix (Fin n) (Fin n) 𝕜) (t : Fin T) :
    let st := symmGaussHDState hT c f xInit T le_rfl (restrictStepVecs (2 * T) le_rfl g)
    let xt := st.x ⟨d + t.1, by omega⟩
    let rep := symmGaussRep hT c f T le_rfl xInit (restrictStepVecs (2 * T) le_rfl g) G
    rep *ᵥ xt = ∑ i ∈ Finset.range (2 * t.1 + 1), (star (st.rluv.v i) ⬝ᵥ xt) • st.rluv.u i ∧
      repᴴ *ᵥ xt = ∑ i ∈ Finset.range (2 * t.1 + 2), (star (st.rluv.u i) ⬝ᵥ xt) • st.rluv.v i := by
  intro st xt rep
  have hsf := fun s hs ↦ symmGaussHDState_step_formulas hT c f xInit g (t := s) hs
  have hRt := (hsf t.1 t.isLt).1
  have hLt := (hsf t.1 t.isLt).2.1
  set wR := prefixProdRight st.rluv.R (t.1 + 1) *ᵥ xt
  have hwR_zero : ∀ a : Fin n, t.1 + 1 ≤ a.1 → wR a = 0 := by
    rw [← suffixProj_mulVec_eq_zero_iff]
    have hPR1 : wR = st.rluv.R t.1 *ᵥ (prefixProdRight st.rluv.R t.1 *ᵥ xt) := by
      dsimp [wR]; rw [prefixProdRight_step, ← Matrix.mulVec_mulVec]
    rw [hPR1, hRt]; exact suffixProj_succ_mulVec_genHouseholder ⟨t.1, by omega⟩ _
  have hPR_const : ∀ j, t.1 + 1 ≤ j → j ≤ T → prefixProdRight st.rluv.R j *ᵥ xt = wR :=
    fun j hj hjT ↦ prefixProdRight_mulVec_eq_of_suffixZero hj st.rluv.R xt hwR_zero
      fun s _ hsj u hu ↦ by
        rw [(hsf s (lt_of_lt_of_le hsj hjT)).1]
        exact genHouseholder_mulVec_of_suffixZero le_rfl _ hu
  set wL := prefixProdRight st.rluv.L (t.1 + 1) *ᵥ xt
  have hwL_zero : ∀ a : Fin n, t.1 + 1 ≤ a.1 → wL a = 0 := by
    rw [← suffixProj_mulVec_eq_zero_iff]
    have hPL1 : wL = st.rluv.L t.1 *ᵥ (prefixProdRight st.rluv.L t.1 *ᵥ xt) := by
      dsimp [wL]; rw [prefixProdRight_step, ← Matrix.mulVec_mulVec]
    rw [hPL1, hLt]; exact suffixProj_succ_mulVec_genHouseholder ⟨t.1, by omega⟩ _
  have hPL_const : ∀ j, t.1 + 1 ≤ j → j ≤ T → prefixProdRight st.rluv.L j *ᵥ xt = wL :=
    fun j hj hjT ↦ prefixProdRight_mulVec_eq_of_suffixZero hj st.rluv.L xt hwL_zero
      fun s _ hsj u hu ↦ by
        rw [(hsf s (lt_of_lt_of_le hsj hjT)).2.1]
        exact genHouseholder_mulVec_of_suffixZero le_rfl _ hu
  have htailR : (((prefixProdRight st.rluv.L T)ᴴ * suffixProj n T * G * suffixProj n T *
      prefixProdRight st.rluv.R T) : Matrix (Fin n) (Fin n) 𝕜) *ᵥ xt = 0 := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hPR_const T t.isLt le_rfl, suffixProj_mulVec_of_suffixZero t.isLt hwR_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have htailL : (((prefixProdRight st.rluv.R T)ᴴ * suffixProj n T * Gᴴ * suffixProj n T *
      prefixProdRight st.rluv.L T) : Matrix (Fin n) (Fin n) 𝕜) *ᵥ xt = 0 := by
    simp only [← Matrix.mulVec_mulVec]
    rw [hPL_const T t.isLt le_rfl, suffixProj_mulVec_of_suffixZero t.isLt hwL_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hfutR : ∀ i ∈ Finset.Ico (2 * t.1 + 1) (2 * T),
      (star (st.rluv.v i) ⬝ᵥ xt) • st.rluv.u i = 0 := by
    intro i hi; obtain ⟨hit, hiT⟩ := Finset.mem_Ico.mp hi
    have hdot : star (st.rluv.v i) ⬝ᵥ xt = 0 := by
      rcases Nat.even_or_odd' i with ⟨s', rfl | rfl⟩
      · have hs' : s' < T := by omega
        rw [(hsf s' hs').2.2.2.1, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one,
          ← Matrix.dotProduct_mulVec, hPR_const (s' + 1) (by omega) hs']
        exact single_dotProduct_of_suffixZero (k := ⟨s', by omega⟩) (show t.1 + 1 ≤ s' by omega)
          hwR_zero
      · have hs' : s' < T := by omega
        rw [(hsf s' hs').2.2.2.2.2, Matrix.mulVec_mulVec, ← suffixProj_conjTranspose,
          ← Matrix.conjTranspose_mul, ← vecMul_eq_star_conjTranspose_mulVec,
          ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
          hPR_const (s' + 1) (by omega) hs',
          suffixProj_mulVec_of_suffixZero (by omega) hwR_zero, dotProduct_zero]
    rw [hdot, zero_smul]
  have hfutL : ∀ i ∈ Finset.Ico (2 * t.1 + 2) (2 * T),
      (star (st.rluv.u i) ⬝ᵥ xt) • st.rluv.v i = 0 := by
    intro i hi; obtain ⟨hit, hiT⟩ := Finset.mem_Ico.mp hi
    have hdot : star (st.rluv.u i) ⬝ᵥ xt = 0 := by
      rcases Nat.even_or_odd' i with ⟨s', rfl | rfl⟩
      · have hs' : s' < T := by omega
        rw [(hsf s' hs').2.2.1, Matrix.mulVec_mulVec, ← suffixProj_conjTranspose,
          ← Matrix.conjTranspose_mul, ← vecMul_eq_star_conjTranspose_mulVec,
          ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
          hPL_const s' (by omega) (Nat.le_of_lt hs'),
          suffixProj_mulVec_of_suffixZero (by omega) hwL_zero, dotProduct_zero]
      · have hs' : s' < T := by omega
        rw [(hsf s' hs').2.2.2.2.1, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one,
          ← Matrix.dotProduct_mulVec, hPL_const (s' + 1) (by omega) hs']
        exact single_dotProduct_of_suffixZero (k := ⟨s', by omega⟩) (show t.1 + 1 ≤ s' by omega)
          hwL_zero
    rw [hdot, zero_smul]
  constructor
  · rw [show rep =
        symmGaussRep hT c f T le_rfl xInit (restrictStepVecs (2 * T) le_rfl g) G from rfl,
      symmGaussRep_def, Matrix.add_mulVec, Matrix.sum_mulVec, htailR, add_zero]
    simp_rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 * t.1 + 1 ≤ 2 * T by omega),
      Finset.sum_eq_zero hfutR, add_zero]
  · have hrepH : repᴴ =
        ∑ i ∈ Finset.range (2 * T), Matrix.vecMulVec (st.rluv.v i) (star (st.rluv.u i)) +
          (((prefixProdRight st.rluv.R T)ᴴ * suffixProj n T * Gᴴ * suffixProj n T *
            prefixProdRight st.rluv.L T) : Matrix (Fin n) (Fin n) 𝕜) := by
      dsimp only [rep]; rw [symmGaussRep_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.conjTranspose_vecMulVec, star_star]
      · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          suffixProj_conjTranspose, ← Matrix.mul_assoc]; rfl
    rw [hrepH, Matrix.add_mulVec, Matrix.sum_mulVec, htailL, add_zero]
    simp_rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 * t.1 + 2 ≤ 2 * T by omega),
      Finset.sum_eq_zero hfutL, add_zero]

/-- Pathwise coupling for cast-free `squareDirectTrajectory`: running `squareDirectTrajectory` on
`(c : 𝕜) • (rep + repᴴ)` yields `hdSymmGaussTrajectorySq hT c f xInit g` identically. -/
theorem squareDirectTrajectory_symmGaussRep_eq {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ}
    (hT : 2 * T ≤ n) (c : ℝ) (mode : Fin T → AccessMode)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (g : GaussStepVecs 𝕜 n n (2 * T) (goeStepMode T))
    (G : Matrix (Fin n) (Fin n) 𝕜) :
    let rep := symmGaussRep hT c f T le_rfl xInit (restrictStepVecs (2 * T) le_rfl g) G
    squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit =
      hdSymmGaussTrajectorySq hT c f xInit g := by
  intro rep
  suffices hk : ∀ k : ℕ, (hk : k ≤ T) → ∀ i : Fin (d + k + 1),
      (symmGaussHDState hT c f xInit k hk (restrictStepVecs (2 * k) (by omega) g)).x
        ⟨i.1, by omega⟩ =
        squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit ⟨i.1, by omega⟩ by
    ext idx j
    rw [hdSymmGaussTrajectorySq_def]
    exact (congrFun (hk T le_rfl ⟨idx.1, by omega⟩) j).symm
  intro k hk
  induction k with
  | zero =>
    intro i
    rw [symmGaussHDState_zero]; dsimp only; rw [dite_eq_left i.isLt]
    exact (squareDirectTrajectory_init mode ((c : 𝕜) • (rep + repᴴ)) f xInit
      ⟨i.1, i.isLt⟩).symm
  | succ k ih =>
    intro i
    by_cases hi : i.1 < d + k + 1
    · have hp := symmGaussHDState_prefix_congr hT c f xInit g (Nat.le_of_succ_le hk) hk
        (Nat.le_succ k)
      dsimp only at hp
      rw [hp.1 ⟨i.1, by omega⟩ (Nat.lt_succ_iff.mp hi)]
      exact ih (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
    · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
      have hidx : (⟨i.1, by omega⟩ : Fin (T + d + 1)) = ⟨d + k + 1, by omega⟩ := Fin.ext hi_eq
      have hsp := symmGaussHDState_succ_parts hT c f xInit k hk
        (restrictStepVecs (2 * (k + 1)) (by omega) g)
      dsimp only at hsp
      have hrestr : (fun j : Fin (2 * k) ↦
          restrictStepVecs (2 * (k + 1)) (by omega) g ⟨j.1, by omega⟩) =
          restrictStepVecs (2 * k) (by omega) g :=
        restrictStepVecs_cast (by omega) (by omega) (by omega) g
      rw [hrestr] at hsp
      rw [hidx, hsp.1, Function.update_self]
      let t : Fin T := ⟨k, hk⟩
      have hsq := squareDirectTrajectory_step mode ((c : 𝕜) • (rep + repᴴ)) f xInit t
      change f t _ _ = squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit
        ⟨d + t.1 + 1, by omega⟩
      rw [hsq]
      have hp_T := symmGaussHDState_prefix_congr hT c f xInit g (Nat.le_of_lt hk) le_rfl
        (Nat.le_of_lt hk)
      have hp_k1 := symmGaussHDState_prefix_congr hT c f xInit g hk le_rfl hk
      dsimp only at hp_T hp_k1
      have hxt_eq : (symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk)
          (restrictStepVecs (2 * k) (by omega) g)).x ⟨d + k, by omega⟩ =
          squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit ⟨d + t.1, by omega⟩ :=
        ih (Nat.le_of_succ_le hk) ⟨d + k, by omega⟩
      have hxt_T : (symmGaussHDState hT c f xInit T le_rfl
          (restrictStepVecs (2 * T) le_rfl g)).x ⟨d + t.1, by omega⟩ =
          squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit ⟨d + t.1, by omega⟩ := by
        rw [hp_T.1 ⟨d + t.1, by omega⟩ le_rfl, hxt_eq]
      have hmul := symmGaussRep_mulVec_eq hT c f xInit g G t
      dsimp only at hmul
      have hmode : squareApplyMode ((c : 𝕜) • (rep + repᴴ)) (mode t)
          (squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit ⟨d + t.1, by omega⟩) =
          (c : 𝕜) • (rep *ᵥ (squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit
            ⟨d + t.1, by omega⟩) +
            repᴴ *ᵥ (squareDirectTrajectory mode ((c : 𝕜) • (rep + repᴴ)) f xInit
              ⟨d + t.1, by omega⟩)) := by
        cases mode t
        · simp only [squareApplyMode_direct, Matrix.smul_mulVec, Matrix.add_mulVec]
        · simp only [squareApplyMode_adjoint, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal,
            Matrix.smul_mulVec, Matrix.add_mulVec, add_comm]
      rw [hmode, ← hxt_T, hmul.1, hmul.2, hxt_T, ← hxt_eq]
      congr 1
      · congr 1
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : j < 2 * k + 1 := Finset.mem_range.mp hj
          have h1 := (hp_k1.2.2 j (by omega)).1; have h2 := (hp_k1.2.2 j (by omega)).2
          rw [hsp.2.2.2.1] at h1; rw [hsp.2.2.2.2] at h2
          rw [h1, h2]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : j < 2 * k + 2 := Finset.mem_range.mp hj
          have h1 := (hp_k1.2.2 j hj1).1; have h2 := (hp_k1.2.2 j hj1).2
          rw [hsp.2.2.2.1] at h1; rw [hsp.2.2.2.2] at h2
          rw [h1, h2]
      · funext j; exact ih (Nat.le_of_succ_le hk) ⟨d + k - j.1, by omega⟩

/-- Append two Gaussian step vectors `(gk0, gk1)` at micro-steps `(2 * k, 2 * k + 1)`. -/
def snocTwoGaussStep {𝕜 : Type*} {n T : ℕ} {k : ℕ} (hk1 : k + 1 ≤ T)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) (gk0 gk1 : Fin n → 𝕜) :
    GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * (k + 1)) (by omega) :=
  fun j ↦
    if hj : j.1 < 2 * k then gPref ⟨j.1, hj⟩
    else if j.1 = 2 * k then castVec (outDim_square n _).symm gk0
    else castVec (outDim_square n _).symm gk1

theorem snocTwoGaussStep_lt {𝕜 : Type*} {n T k : ℕ} (hk1 : k + 1 ≤ T)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) (gk0 gk1 : Fin n → 𝕜)
    (j : Fin (2 * k)) :
    snocTwoGaussStep hk1 gPref gk0 gk1 ⟨j.1, by omega⟩ = gPref j :=
  dite_eq_left j.isLt

theorem snocTwoGaussStep_even {𝕜 : Type*} {n T k : ℕ} (hk1 : k + 1 ≤ T)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) (gk0 gk1 : Fin n → 𝕜) :
    snocTwoGaussStep hk1 gPref gk0 gk1 ⟨2 * k, by omega⟩ =
      castVec (outDim_square n _).symm gk0 := by
  dsimp only [snocTwoGaussStep]
  rw [dite_eq_right (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem snocTwoGaussStep_odd {𝕜 : Type*} {n T k : ℕ} (hk1 : k + 1 ≤ T)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega)) (gk0 gk1 : Fin n → 𝕜) :
    snocTwoGaussStep hk1 gPref gk0 gk1 ⟨2 * k + 1, by omega⟩ =
      castVec (outDim_square n _).symm gk1 := by
  dsimp only [snocTwoGaussStep]
  rw [dite_eq_right (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- One macro-step matrix replacement for `symmGaussRep`: replaces row `k` via `gk1` and left
reflector `L_k`, then column `k` via `gk0` and right reflector `R_k`. -/
def symmGaussStepMat {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk1 : k + 1 ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega))
    (gk0 gk1 : Fin n → 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  let st := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1) gPref
  let xt := st.x ⟨d + k, by omega⟩
  let hk_n : k < n := by omega
  let Rk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.R k *ᵥ xt)
  let Lk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.L k *ᵥ xt)
  colReplace ⟨k, hk_n⟩ (Lkᴴ * rowReplace ⟨k, hk_n⟩ G (star gk1)) gk0 * Rk

/-- Definitional expansion of `symmGaussStepMat`. -/
theorem symmGaussStepMat_def {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk1 : k + 1 ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega))
    (gk0 gk1 : Fin n → 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜) :
    symmGaussStepMat hT c f k hk1 xInit gPref gk0 gk1 G =
      let st := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1) gPref
      let xt := st.x ⟨d + k, by omega⟩
      let hk_n : k < n := by omega
      let Rk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.R k *ᵥ xt)
      let Lk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.L k *ᵥ xt)
      colReplace ⟨k, hk_n⟩ (Lkᴴ * rowReplace ⟨k, hk_n⟩ G (star gk1)) gk0 * Rk := (rfl)

/-- Two-step algebraic replacement identity (`symmGaussRep (k + 1) = symmGaussRep k ∘ step`). -/
theorem symmGaussRep_step {𝕜 : Type*} [RCLike 𝕜] {n T d : ℕ} (hT : 2 * T ≤ n) (c : ℝ)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (k : ℕ) (hk1 : k + 1 ≤ T) (xInit : Fin (d + 1) → Fin n → 𝕜)
    (gPref : GaussStepPrefix 𝕜 n n (goeStepMode T) (2 * k) (by omega))
    (gk0 gk1 : Fin n → 𝕜) (G : Matrix (Fin n) (Fin n) 𝕜) :
    symmGaussRep hT c f (k + 1) hk1 xInit (snocTwoGaussStep hk1 gPref gk0 gk1) G =
      symmGaussRep hT c f k (Nat.le_of_succ_le hk1) xInit gPref
        (symmGaussStepMat hT c f k hk1 xInit gPref gk0 gk1 G) := by
  let st := symmGaussHDState hT c f xInit k (Nat.le_of_succ_le hk1) gPref
  let st1 := symmGaussHDState hT c f xInit (k + 1) hk1 (snocTwoGaussStep hk1 gPref gk0 gk1)
  have hrestr : (fun j : Fin (2 * k) ↦
      snocTwoGaussStep hk1 gPref gk0 gk1 ⟨j.1, by omega⟩) = gPref :=
    funext fun j ↦ snocTwoGaussStep_lt hk1 gPref gk0 gk1 j
  have hsp := symmGaussHDState_succ_parts hT c f xInit k hk1 (snocTwoGaussStep hk1 gPref gk0 gk1)
  dsimp only at hsp
  rw [hrestr] at hsp
  have hg0 : castVec (outDim_square n _)
      (snocTwoGaussStep hk1 gPref gk0 gk1 ⟨2 * k, by omega⟩) = gk0 := by
    rw [snocTwoGaussStep_even, castVec_castVec, castVec_rfl]
  have hg1 : castVec (outDim_square n _)
      (snocTwoGaussStep hk1 gPref gk0 gk1 ⟨2 * k + 1, by omega⟩) = gk1 := by
    rw [snocTwoGaussStep_odd, castVec_castVec, castVec_rfl]
  let hk_n : k < n := by omega
  let Rk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.R k *ᵥ st.x ⟨d + k, by omega⟩)
  let Lk := genHouseholder ⟨k, hk_n⟩ (prefixProdRight st.rluv.L k *ᵥ st.x ⟨d + k, by omega⟩)
  have hPR_eq : prefixProdRight st1.rluv.R k = prefixProdRight st.rluv.R k := by
    refine prefixProdRight_congr fun j hj ↦ ?_
    rw [hsp.2.1]; exact Function.update_of_ne hj.ne _ _
  have hPL_eq : prefixProdRight st1.rluv.L k = prefixProdRight st.rluv.L k := by
    refine prefixProdRight_congr fun j hj ↦ ?_
    rw [hsp.2.2.1]; exact Function.update_of_ne hj.ne _ _
  have hR_upd : prefixProdRight (Function.update st.rluv.R k Rk) (k + 1) =
      Rk * prefixProdRight st.rluv.R k := by
    rw [prefixProdRight_step, Function.update_self]
    congr 1; exact prefixProdRight_congr fun j hj ↦ Function.update_of_ne hj.ne _ _
  have hL_upd : prefixProdRight (Function.update st.rluv.L k Lk) (k + 1) =
      Lk * prefixProdRight st.rluv.L k := by
    rw [prefixProdRight_step, Function.update_self]
    congr 1; exact prefixProdRight_congr fun j hj ↦ Function.update_of_ne hj.ne _ _
  have hPR1 : prefixProdRight st1.rluv.R (k + 1) = Rk * prefixProdRight st.rluv.R k := by
    rw [hsp.2.1]; exact hR_upd
  have hPL1 : prefixProdRight st1.rluv.L (k + 1) = Lk * prefixProdRight st.rluv.L k := by
    rw [hsp.2.2.1]; exact hL_upd
  have hu2k : st1.rluv.u (2 * k) =
      (prefixProdRight st.rluv.L k)ᴴ *ᵥ (suffixProj n k *ᵥ gk0) := by
    rw [hsp.2.2.2.1, Function.update_of_ne (by omega : 2 * k ≠ 2 * k + 1),
      Function.update_self, hg0]
  have hv2k : star (st1.rluv.v (2 * k)) =
      Pi.single ⟨k, hk_n⟩ (1 : 𝕜) ᵥ* (Rk * prefixProdRight st.rluv.R k) := by
    have hv : st1.rluv.v (2 * k) =
        (Rk * prefixProdRight st.rluv.R k)ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜) := by
      rw [hsp.2.2.2.2, Function.update_of_ne (by omega : 2 * k ≠ 2 * k + 1),
        Function.update_self, hR_upd]
    rw [hv, ← vecMul_eq_star_conjTranspose_mulVec, star_single_one]
  have hu2k1 : st1.rluv.u (2 * k + 1) =
      (Lk * prefixProdRight st.rluv.L k)ᴴ *ᵥ Pi.single ⟨k, hk_n⟩ (1 : 𝕜) := by
    rw [hsp.2.2.2.1, Function.update_self, hL_upd]
  have hv2k1 : star (st1.rluv.v (2 * k + 1)) =
      star gk1 ᵥ* (suffixProj n (k + 1) * (Rk * prefixProdRight st.rluv.R k)) := by
    have hv : st1.rluv.v (2 * k + 1) =
        (Rk * prefixProdRight st.rluv.R k)ᴴ *ᵥ (suffixProj n (k + 1) *ᵥ gk1) := by
      rw [hsp.2.2.2.2, Function.update_self, hg1, hR_upd]
    rw [hv, Matrix.mulVec_mulVec]
    conv_rhs => rw [vecMul_eq_star_conjTranspose_mulVec, Matrix.conjTranspose_mul,
      suffixProj_conjTranspose]
  have hsum_lt : ∑ i ∈ Finset.range (2 * k), Matrix.vecMulVec (st1.rluv.u i) (star (st1.rluv.v i)) =
      ∑ i ∈ Finset.range (2 * k), Matrix.vecMulVec (st.rluv.u i) (star (st.rluv.v i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2k : i < 2 * k := Finset.mem_range.mp hi
    rw [hsp.2.2.2.1, hsp.2.2.2.2]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hmid :
      (suffixProj n k * symmGaussStepMat hT c f k hk1 xInit gPref gk0 gk1 G * suffixProj n k :
        Matrix (Fin n) (Fin n) 𝕜) =
      Matrix.vecMulVec (suffixProj n k *ᵥ gk0) (Pi.single ⟨k, hk_n⟩ (1 : 𝕜)) * Rk +
        (Lkᴴ * Matrix.vecMulVec (Pi.single ⟨k, hk_n⟩ (1 : 𝕜)) (star gk1 ᵥ* suffixProj n (k + 1)) *
          Rk +
          (Lkᴴ * suffixProj n (k + 1) * G * suffixProj n (k + 1) * Rk :
            Matrix (Fin n) (Fin n) 𝕜)) := by
    change (suffixProj n k *
        (colReplace ⟨k, hk_n⟩ (Lkᴴ * rowReplace ⟨k, hk_n⟩ G (star gk1)) gk0 * Rk) *
        suffixProj n k : Matrix (Fin n) (Fin n) 𝕜) = _
    have hRcomm : Rk * suffixProj n k = suffixProj n k * Rk :=
      (commute_suffixProj_genHouseholder (r := k) (k := ⟨k, hk_n⟩) le_rfl _).symm
    have hLcomm : suffixProj n k * Lkᴴ = Lkᴴ * suffixProj n k :=
      commute_suffixProj_genHouseholder_conjTranspose (r := k) (k := ⟨k, hk_n⟩) le_rfl _
    rw [Matrix.mul_assoc (suffixProj n k), Matrix.mul_assoc _ Rk (suffixProj n k), hRcomm,
      ← Matrix.mul_assoc _ (suffixProj n k) Rk, ← Matrix.mul_assoc (suffixProj n k) _ Rk,
      colReplace_eq_vecMulVec_add, Matrix.add_mul,
      Matrix.vecMulVec_mul, vecMul_single_suffixProj, Matrix.mul_assoc _ (singleZeroProj _),
      singleZeroProj_mul_suffixProj, Matrix.mul_add, Matrix.mul_vecMulVec,
      ← Matrix.mul_assoc (suffixProj n k) (Lkᴴ * _), ← Matrix.mul_assoc (suffixProj n k) Lkᴴ,
      hLcomm, Matrix.mul_assoc Lkᴴ, rowReplace_eq_vecMulVec_add, Matrix.mul_add,
      Matrix.mul_vecMulVec, suffixProj_mulVec_single ⟨k, hk_n⟩, ← Matrix.mul_assoc (suffixProj n k),
      suffixProj_mul_singleZeroProj ⟨k, hk_n⟩, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_assoc Lkᴴ (Matrix.vecMulVec _ _) _, Matrix.vecMulVec_mul]
    dsimp only; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.vecMulVec _ (star gk1)) (suffixProj n (k + 1)) Rk,
      Matrix.vecMulVec_mul]
  dsimp only [symmGaussRep]
  change (∑ i ∈ Finset.range (2 * (k + 1)), Matrix.vecMulVec (st1.rluv.u i) (star (st1.rluv.v i))) +
      (((prefixProdRight st1.rluv.L (k + 1))ᴴ * suffixProj n (k + 1) * G * suffixProj n (k + 1) *
        prefixProdRight st1.rluv.R (k + 1)) : Matrix (Fin n) (Fin n) 𝕜) = _
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    hsum_lt]
  rw [add_assoc (∑ i ∈ Finset.range (2 * k), _), add_assoc (∑ i ∈ Finset.range (2 * k), _)]
  congr 1
  rw [Matrix.mul_assoc ((prefixProdRight st.rluv.L k)ᴴ * suffixProj n k) _ (suffixProj n k),
    Matrix.mul_assoc ((prefixProdRight st.rluv.L k)ᴴ) (suffixProj n k),
    ← Matrix.mul_assoc (suffixProj n k), hmid,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    hu2k, hv2k, hu2k1, hv2k1, hPL1, hPR1, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]
  rw [add_assoc]

end SymmPathwiseCoupling

end Papers.arxiv_2101_07464
