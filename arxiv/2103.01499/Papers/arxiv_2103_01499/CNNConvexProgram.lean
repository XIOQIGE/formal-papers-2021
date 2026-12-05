module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01499.ScalingAndDuality
public import Papers.arxiv_2103_01499.HyperplaneArrangements

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exact Convex Program Equivalence for Batch-Normalized Convolutional ReLU Networks

Formalization of two-layer scalar-output convolutional neural networks (CNNs) with full-batch
Batch Normalization (BN) and ReLU activations over `K` spatial patches `X_k ∈ ℝ^{n×h}` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including BN patch-stacking
equivalence, scaling and weak duality, exact convex-program strong duality with Carathéodory
compression to `≤ n + 1` active filters, whitened chamber complexity bounds, and counterexamples to
the literal CNN convex and unsquared primal objectives.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022),
Section 3 and Appendix D (`543-576, 1509-1535`).
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 0. Internal Linear-Algebra, Scaling, and Duality Helpers -/

private lemma toEuclideanLin_mul_apply {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_transpose_mul_self {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : Aᵀ * A = 1) (x : EuclideanSpace ℝ (Fin p)) : ‖A.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hA] using
      Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin m) (Fin m) ℝ) x
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

private lemma finrank_range_of_transpose_mul_self {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : Aᵀ * A = 1) : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = p := by
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro s hs; rw [LinearMap.mem_ker] at hs
    have hnorm := norm_toEuclideanLin_of_transpose_mul_self hA s
    rw [hs, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm.symm
  have h1 := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rwa [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h1

private def mkAugVec {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (Fin.lastCases a fun k ↦ q.ofLp k)
@[simp] private lemma mkAugVec_castSucc {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ)
    (k : Fin r) : (mkAugVec q a).ofLp k.castSucc = q.ofLp k := by simp [mkAugVec]
@[simp] private lemma mkAugVec_last {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (mkAugVec q a).ofLp (Fin.last r) = a := by simp [mkAugVec]
private lemma norm_mkAugVec_sq {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    ‖mkAugVec q a‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]
private lemma toEuclideanLin_augmentedU_mkAugVec {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (augmentedU U).toEuclideanLin (mkAugVec q a) = U.toEuclideanLin q + a • unitOnesVec n := by
  ext i; change ((augmentedU U).mulVec (mkAugVec q a).ofLp) i =
    (U.mulVec q.ofLp) i + a * (unitOnesVec n).ofLp i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedU_castSucc,
    augmentedU_last, mkAugVec_castSucc, mkAugVec_last, unitOnesVec_ofLp_apply]; ring
private lemma mkAugVec_init_last {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) :
    mkAugVec (WithLp.toLp 2 (Fin.init s.ofLp)) (s.ofLp (Fin.last r)) = s := by
  ext p; exact Fin.lastCases (by simp) (fun k ↦ by simp [Fin.init]) p

private lemma exists_augmentedU_eq_bn {n d r : ℕ} {M : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat M))
    (w : EuclideanSpace ℝ (Fin d)) {γ α : ℝ} (hunit : γ ^ 2 + α ^ 2 = 1) :
    ∃ s' : EuclideanSpace ℝ (Fin (r + 1)),
      ‖s'‖ ≤ 1 ∧ (augmentedU D.U).toEuclideanLin s' = batchNormVec (M.toEuclideanLin w) γ α := by
  let z := centerVec (M.toEuclideanLin w)
  by_cases hz : z = 0
  · refine ⟨mkAugVec 0 α, ?_, ?_⟩
    · have hsq : ‖mkAugVec (0 : EuclideanSpace ℝ (Fin r)) α‖ ^ 2 ≤ 1 := by
        rw [norm_mkAugVec_sq, norm_zero, zero_pow two_ne_zero, zero_add]; nlinarith [sq_nonneg γ]
      nlinarith [norm_nonneg (mkAugVec (0 : EuclideanSpace ℝ (Fin r)) α)]
    · rw [toEuclideanLin_augmentedU_mkAugVec, map_zero, zero_add, batchNormVec_def]
      simp [show centerVec (M.toEuclideanLin w) = 0 from hz]
  · rcases hD with ⟨hU, _, _, hM⟩
    let u := (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w
    have hDu : D.U.toEuclideanLin u = z := by
      dsimp only [u, z]; rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← hM,
        toEuclideanLin_centerMat]
    have hu_norm : ‖u‖ = ‖z‖ := by
      rw [← hDu]; exact (norm_toEuclideanLin_of_transpose_mul_self hU u).symm
    have hz_norm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨mkAugVec ((γ / ‖z‖) • u) α, ?_, ?_⟩
    · have hq_sq : ‖(γ / ‖z‖) • u‖ ^ 2 = γ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm]; field_simp [hz_norm]
      have hsq : ‖mkAugVec ((γ / ‖z‖) • u) α‖ ^ 2 = 1 := by rw [norm_mkAugVec_sq, hq_sq, hunit]
      nlinarith [norm_nonneg (mkAugVec ((γ / ‖z‖) • u) α)]
    · rw [toEuclideanLin_augmentedU_mkAugVec, map_smul, hDu, batchNormVec_def]

private lemma neuron_of_inSignCone {n d r : ℕ} {M : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat M))
    {S : Finset (Fin n)} {s : EuclideanSpace ℝ (Fin (r + 1))} (hs_ne : s ≠ 0)
    (hs_cone : InSignCone S ((augmentedU D.U).toEuclideanLin s)) (sign : ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 ∧
      (sign * ‖s‖) • reluVec (batchNormVec (M.toEuclideanLin w) γ α) =
        sign • (signDiag S * augmentedU D.U).toEuclideanLin s := by
  let q : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Fin.init s.ofLp)
  let aLast : ℝ := s.ofLp (Fin.last r)
  have hs_norm_sq : ‖s‖ ^ 2 = ‖q‖ ^ 2 + aLast ^ 2 := by
    rw [← mkAugVec_init_last s, norm_mkAugVec_sq]
  have hs_ne' : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hUs :
      (augmentedU D.U).toEuclideanLin s = D.U.toEuclideanLin q + aLast • unitOnesVec n := by
    rw [← mkAugVec_init_last s, toEuclideanLin_augmentedU_mkAugVec]
  let w : EuclideanSpace ℝ (Fin d) :=
    if q = 0 then 0 else (D.V * Matrix.diagonal fun k ↦ (D.s k)⁻¹).toEuclideanLin q
  let γ := if q = 0 then 0 else ‖q‖ / ‖s‖; let α := aLast / ‖s‖
  have hunit : γ ^ 2 + α ^ 2 = 1 := by
    dsimp only [γ, α]; by_cases hq : q = 0
    · have ha : ‖s‖ ^ 2 = aLast ^ 2 := by simpa [hq] using hs_norm_sq
      simp [hq, div_pow, ← ha, div_self (pow_ne_zero 2 hs_ne')]
    · simp [hq, div_pow, ← add_div, ← hs_norm_sq, div_self (pow_ne_zero 2 hs_ne')]
  have hbn : batchNormVec (M.toEuclideanLin w) γ α =
      ‖s‖⁻¹ • (augmentedU D.U).toEuclideanLin s := by
    rw [batchNormVec_def, hUs]; by_cases hq : q = 0
    · simp [w, γ, α, hq, div_eq_inv_mul, mul_smul]
    · dsimp only [w, γ, α]; simp only [hq, ↓reduceIte]
      have hcz : centerVec (M.toEuclideanLin
          ((D.V * Matrix.diagonal fun k ↦ (D.s k)⁻¹).toEuclideanLin q)) = D.U.toEuclideanLin q := by
        rw [← toEuclideanLin_centerMat, ← toEuclideanLin_mul_apply,
          isPosCompactSVD_mul_V_inv_diag hD]
      have hDq : ‖D.U.toEuclideanLin q‖ = ‖q‖ :=
        norm_toEuclideanLin_of_transpose_mul_self hD.1 q
      have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      rw [hcz, hDq, smul_add]; congr 1
      · congr 1; field_simp [hs_ne', hq_ne]
      · rw [div_eq_inv_mul, mul_smul]
  refine ⟨w, γ, α, hunit, ?_⟩
  rw [hbn, reluVec_smul_of_nonneg (inv_nonneg.mpr hs_pos.le), smul_smul,
    show sign * ‖s‖ * ‖s‖⁻¹ = sign by field_simp [hs_ne'],
    reluVec_eq_signDiag_of_inSignCone hs_cone, toEuclideanLin_signDiag_mul]

private lemma ciInf_add_scaled_penalty {α : Type*} {f R : α → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ x, 0 ≤ f x) (hR : ∀ x, 0 ≤ R x) (scale : ℝ → α → α)
    (hscale : ∀ {τ : ℝ}, 0 < τ → ∀ x, f (scale τ x) = f x ∧ R (scale τ x) = τ ^ 2 * R x) :
    (⨅ x : α, (f x + (β / 2) * R x)) = ⨅ x : α, f x := by
  by_cases hne : Nonempty α
  · have hbE : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    have hbP : BddBelow (Set.range fun x ↦ f x + (β / 2) * R x) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (hf x) (mul_nonneg (by linarith) (hR x))⟩
    refine le_antisymm (le_ciInf fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (ciInf_mono hbE fun x ↦ by linarith [mul_nonneg (by linarith : 0 ≤ β / 2) (hR x)])
    have hd : 0 < β * R x + 1 := by nlinarith [hR x]
    set τ := Real.sqrt (ε / (β * R x + 1))
    obtain ⟨hfτ, hRτ⟩ := hscale (Real.sqrt_pos.mpr (div_pos hε hd)) x
    have hb : (β / 2) * R (scale τ x) ≤ ε := by
      rw [hRτ, Real.sq_sqrt (div_nonneg hε.le hd.le),
        show β / 2 * (ε / (β * R x + 1) * R x) = (ε * (β * R x / 2)) / (β * R x + 1) by ring,
        div_le_iff₀ hd]; nlinarith [hR x]
    exact (ciInf_le hbP (scale τ x)).trans (by linarith)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, iInf, show Set.range (fun x : α ↦ f x + (β / 2) * R x) = ∅ by ext; simp,
      show Set.range f = ∅ by ext; simp]

private lemma ciInf_eq_sInf_of_rescaling {α : Type*} {E S : α → ℝ} {P : α → Prop}
    (hE : ∀ x, 0 ≤ E x) (hS : ∀ x, 0 ≤ S x) (hP : Nonempty α → ∃ x, P x)
    (toE toS : α → α) (htoE : ∀ x, P x → E (toE x) = S x)
    (htoS : ∀ x, P (toS x) ∧ S (toS x) ≤ E x) :
    (⨅ x : α, E x) = sInf {val : ℝ | ∃ x : α, P x ∧ val = S x} := by
  by_cases hne : Nonempty α
  · obtain ⟨x₀, hx₀⟩ := hP hne
    have hbE : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hE x⟩
    have hbS : BddBelow {val : ℝ | ∃ x : α, P x ∧ val = S x} :=
      ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hS x⟩
    refine le_antisymm (le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_)
      (le_ciInf fun x ↦ (csInf_le hbS ⟨toS x, (htoS x).1, rfl⟩).trans (htoS x).2)
    rintro _ ⟨x, hx, rfl⟩; rw [← htoE x hx]; exact ciInf_le hbE (toE x)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, show Set.range E = ∅ by ext; simp,
      show {val : ℝ | ∃ x : α, P x ∧ val = S x} = ∅ by ext; simp]

/-! ### 1. CNN Architecture, Patch Batch Normalization, and Patch-Stacking Equivalence -/

/-- Parameters `(Z, γ, α, wOut)` of a two-layer scalar-output BN ReLU CNN with `m₁` filters of
size `h`. -/
@[ext] structure CnnScalarParams (h m₁ : ℕ) where
  /-- Filter weight matrix `Z ∈ ℝ^{h × m₁}`. -/
  Z : Matrix (Fin h) (Fin m₁) ℝ
  /-- Per-filter BN scale vector `γ ∈ ℝ^{m₁}`. -/
  γ : Fin m₁ → ℝ
  /-- Per-filter BN shift vector `α ∈ ℝ^{m₁}`. -/
  α : Fin m₁ → ℝ
  /-- Scalar output weights `wOut ∈ ℝ^{m₁}`. -/
  wOut : Fin m₁ → ℝ

/-- Unit-circle normalization condition `γ_j² + α_j² = 1` for every filter `j`. -/
def CnnScalarParams.IsUnitBN {h m₁ : ℕ} (θ : CnnScalarParams h m₁) : Prop :=
  ∀ j : Fin m₁, θ.γ j ^ 2 + θ.α j ^ 2 = 1
@[simp] lemma CnnScalarParams.isUnitBN_iff {h m₁ : ℕ} (θ : CnnScalarParams h m₁) :
    θ.IsUnitBN ↔ ∀ j : Fin m₁, θ.γ j ^ 2 + θ.α j ^ 2 = 1 := by rfl

/-- Joint batch-and-patch pre-activation mean `(nK)⁻¹ ∑_k 𝟏ᵀ (X_k z)` across all `K` patches. -/
def cnnPatchMean {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (z : EuclideanSpace ℝ (Fin h)) : ℝ :=
  ((n * K : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin n, ((X k).toEuclideanLin z).ofLp i
lemma cnnPatchMean_def {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (z : EuclideanSpace ℝ (Fin h)) :
    cnnPatchMean X z =
      ((n * K : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin n, ((X k).toEuclideanLin z).ofLp i := by rfl

/-- Full-batch CNN normalization of patch `k` under filter `z` and BN parameters `(γ, α)`. -/
def cnnBNVec {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) (k : Fin K) : EuclideanSpace ℝ (Fin n) :=
  (γ / Real.sqrt (∑ k' : Fin K,
      ‖(X k').toEuclideanLin z - cnnPatchMean X z • onesVec n‖ ^ 2)) •
    ((X k).toEuclideanLin z - cnnPatchMean X z • onesVec n) +
  (α / Real.sqrt (n * K : ℕ)) • onesVec n
lemma cnnBNVec_def {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) (k : Fin K) :
    cnnBNVec X z γ α k =
      (γ / Real.sqrt (∑ k' : Fin K,
          ‖(X k').toEuclideanLin z - cnnPatchMean X z • onesVec n‖ ^ 2)) •
        ((X k).toEuclideanLin z - cnnPatchMean X z • onesVec n) +
      (α / Real.sqrt (n * K : ℕ)) • onesVec n := by rfl

/-- Coordinatewise identity linking CNN patch BN to `batchNormVec` on `stackPatches X`. -/
theorem cnnBNVec_eq_block_batchNormVec_stackPatches {n K h : ℕ}
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) (k : Fin K)
    (i : Fin n) :
    (cnnBNVec X z γ α k).ofLp i =
      (batchNormVec ((stackPatches X).toEuclideanLin z) γ α).ofLp (finProdFinEquiv (i, k)) := by
  set u := (stackPatches X).toEuclideanLin z
  have hsum : ∑ idx : Fin (n * K), u.ofLp idx =
      ∑ k' : Fin K, ∑ i' : Fin n, ((X k').toEuclideanLin z).ofLp i' := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun i' _ ↦
      toEuclideanLin_stackPatches_finProdFinEquiv X z i' k'
  have hmean : ((n * K : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (n * K), u.ofLp idx = cnnPatchMean X z := by
    rw [hsum, cnnPatchMean_def]
  have hcenter : ∀ k' : Fin K, ∀ i' : Fin n,
      (centerVec u).ofLp (finProdFinEquiv (i', k')) =
        ((X k').toEuclideanLin z - cnnPatchMean X z • onesVec n).ofLp i' := fun k' i' ↦ by
    rw [centerVec_ofLp_apply, hmean, toEuclideanLin_stackPatches_finProdFinEquiv]
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hnorm : ‖centerVec u‖ = Real.sqrt (∑ k' : Fin K,
      ‖(X k').toEuclideanLin z - cnnPatchMean X z • onesVec n‖ ^ 2) := by
    have hsq : ‖centerVec u‖ ^ 2 = ∑ k' : Fin K,
        ‖(X k').toEuclideanLin z - cnnPatchMean X z • onesVec n‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i' _ ↦ by rw [hcenter k' i']
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [cnnBNVec_def, batchNormVec_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_ofLp_apply,
    unitOnesVec_ofLp_apply, hcenter k i, hnorm, div_eq_inv_mul, mul_one]; ring

/-- Forward prediction vector `f_{θ,2c}(X) ∈ ℝⁿ` of a two-layer scalar-output BN ReLU CNN. -/
def CnnScalarParams.forward {n K h m₁ : ℕ} (θ : CnnScalarParams h m₁)
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m₁, θ.wOut j • ∑ k : Fin K, reluVec (cnnBNVec X (colVec θ.Z j) (θ.γ j) (θ.α j) k)
lemma CnnScalarParams.forward_def {n K h m₁ : ℕ} (θ : CnnScalarParams h m₁)
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) :
    θ.forward X = ∑ j : Fin m₁,
      θ.wOut j • ∑ k : Fin K, reluVec (cnnBNVec X (colVec θ.Z j) (θ.γ j) (θ.α j) k) := by rfl

/-- Repaired squared-loss primal weight-decay objective for a two-layer scalar-output BN CNN. -/
def cnnPrimalObj {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
    (β / 2) * (‖θ.Z‖ ^ 2 + ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2))
lemma cnnPrimalObj_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) :
    cnnPrimalObj X y β θ = (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
      (β / 2) * (‖θ.Z‖ ^ 2 + ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2)) := by rfl

/-- Effective-regularization CNN objective dropping the scale-invariant filter Frobenius term. -/
def cnnEffRegObj {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
    (β / 2) * ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2)
lemma cnnEffRegObj_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) :
    cnnEffRegObj X y β θ = (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
      (β / 2) * ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2) := by rfl

/-- Scaled `ℓ₁`-regularized CNN primal objective on unit-circle BN parameters. -/
def cnnScaledObj {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 + β * ∑ j : Fin m₁, |θ.wOut j|
lemma cnnScaledObj_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) :
    cnnScaledObj X y β θ =
      (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 + β * ∑ j : Fin m₁, |θ.wOut j| := by rfl

/-- Nonnegativity of `cnnScaledObj` for `0 ≤ β`. -/
theorem cnnScaledObj_nonneg {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (θ : CnnScalarParams h m₁) :
    0 ≤ cnnScaledObj X y β θ := by
  rw [cnnScaledObj_def]
  have hsum : 0 ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Optimal value of the unscaled weight-decay CNN primal problem. -/
def cnnPrimalVal {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  ⨅ θ : CnnScalarParams h m₁, cnnPrimalObj X y β θ
lemma cnnPrimalVal_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cnnPrimalVal (m₁ := m₁) X y β = ⨅ θ : CnnScalarParams h m₁, cnnPrimalObj X y β θ := by rfl

/-- Optimal value of the unit-circle `ℓ₁`-scaled CNN primal problem. -/
def cnnScaledVal {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ θ : CnnScalarParams h m₁, θ.IsUnitBN ∧ val = cnnScaledObj X y β θ}
lemma cnnScaledVal_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cnnScaledVal (m₁ := m₁) X y β =
      sInf {val : ℝ | ∃ θ : CnnScalarParams h m₁, θ.IsUnitBN ∧ val = cnnScaledObj X y β θ} := by
  rfl

/-- Dual feasibility predicate for the CNN dual problem. -/
def IsCnnDualFeasible {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (w : EuclideanSpace ℝ (Fin h)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
    |⟪v, ∑ k : Fin K, reluVec (cnnBNVec X w γ α k)⟫_ℝ| ≤ β
lemma isCnnDualFeasible_def {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsCnnDualFeasible X β v ↔
      ∀ (w : EuclideanSpace ℝ (Fin h)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
        |⟪v, ∑ k : Fin K, reluVec (cnnBNVec X w γ α k)⟫_ℝ| ≤ β := by rfl

/-- The zero vector is dual-feasible for `IsCnnDualFeasible` whenever `0 ≤ β`. -/
theorem isCnnDualFeasible_zero {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : IsCnnDualFeasible X β 0 := by
  rw [isCnnDualFeasible_def]; intro _ _ _ _; simpa using hβ

/-- Optimal value of the CNN dual problem. -/
def cnnDualVal {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
    IsCnnDualFeasible X β v ∧ val = scalarDualObj y v}
lemma cnnDualVal_def {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cnnDualVal X y β = sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
      IsCnnDualFeasible X β v ∧ val = scalarDualObj y v} := by rfl

private lemma cnnBNVec_smul_input {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) (k : Fin K) :
    cnnBNVec X (τ • z) γ α k = cnnBNVec X z γ α k := by
  ext i; rw [cnnBNVec_eq_block_batchNormVec_stackPatches,
    cnnBNVec_eq_block_batchNormVec_stackPatches, map_smul, batchNormVec_smul_input hτ]
private lemma cnnBNVec_smul_params {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) (k : Fin K) :
    cnnBNVec X z (c * γ) (c * α) k = c • cnnBNVec X z γ α k := by
  ext i; rw [cnnBNVec_eq_block_batchNormVec_stackPatches, PiLp.smul_apply, smul_eq_mul,
    cnnBNVec_eq_block_batchNormVec_stackPatches, batchNormVec_smul_params]; rfl
private lemma cnnBNVec_zero_params {n K h : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (z : EuclideanSpace ℝ (Fin h)) (k : Fin K) : cnnBNVec X z 0 0 k = 0 := by
  ext i; rw [cnnBNVec_eq_block_batchNormVec_stackPatches, batchNormVec_zero_params]; rfl

/-- Equivalence between the repaired unscaled weight-decay CNN problem and the unit-circle
`ℓ₁`-scaled CNN problem for `0 ≤ β`. -/
theorem cnn_scaling_equivalence {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    cnnPrimalVal (m₁ := m₁) X y β = cnnScaledVal (m₁ := m₁) X y β := by
  have heff_nn : ∀ θ : CnnScalarParams h m₁, 0 ≤ cnnEffRegObj X y β θ := fun θ ↦ by
    rw [cnnEffRegObj_def]
    have : 0 ≤ ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have heff : cnnPrimalVal (m₁ := m₁) X y β = ⨅ θ : CnnScalarParams h m₁, cnnEffRegObj X y β θ := by
    have hd : ∀ θ : CnnScalarParams h m₁, cnnPrimalObj X y β θ =
        cnnEffRegObj X y β θ + (β / 2) * ‖θ.Z‖ ^ 2 := fun θ ↦ by
      rw [cnnPrimalObj_def, cnnEffRegObj_def]; ring
    rw [cnnPrimalVal_def]; simp_rw [hd]
    refine ciInf_add_scaled_penalty hβ heff_nn (fun _ ↦ sq_nonneg _)
      (fun τ θ ↦ ⟨τ • θ.Z, θ.γ, θ.α, θ.wOut⟩) fun {τ} hτ θ ↦ ⟨?_, ?_⟩
    · have hfwd : (CnnScalarParams.mk (τ • θ.Z) θ.γ θ.α θ.wOut).forward X = θ.forward X := by
        rw [CnnScalarParams.forward_def, CnnScalarParams.forward_def]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (θ.wOut j • ·) <|
          Finset.sum_congr rfl fun k _ ↦ ?_
        have hcol : colVec (τ • θ.Z) j = τ • colVec θ.Z j := by ext i; simp
        rw [hcol, cnnBNVec_smul_input X hτ]
      rw [cnnEffRegObj_def, cnnEffRegObj_def, hfwd]
    · simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heff, cnnScaledVal_def]
  let bnNorm (θ : CnnScalarParams h m₁) (j : Fin m₁) : ℝ := Real.sqrt (θ.γ j ^ 2 + θ.α j ^ 2)
  let toE (θ : CnnScalarParams h m₁) : CnnScalarParams h m₁ :=
    ⟨θ.Z, fun j ↦ Real.sqrt |θ.wOut j| * θ.γ j, fun j ↦ Real.sqrt |θ.wOut j| * θ.α j,
      fun j ↦ θ.wOut j / Real.sqrt |θ.wOut j|⟩
  let toS (θ : CnnScalarParams h m₁) : CnnScalarParams h m₁ :=
    ⟨θ.Z, fun j ↦ if bnNorm θ j = 0 then 1 else θ.γ j / bnNorm θ j,
      fun j ↦ if bnNorm θ j = 0 then 0 else θ.α j / bnNorm θ j, fun j ↦ bnNorm θ j * θ.wOut j⟩
  refine ciInf_eq_sInf_of_rescaling heff_nn (fun θ ↦ cnnScaledObj_nonneg X y hβ θ)
    (fun _ ↦ ⟨⟨0, fun _ ↦ 1, fun _ ↦ 0, 0⟩,
      by rw [CnnScalarParams.isUnitBN_iff]; intro _; norm_num⟩)
    toE toS (fun θ hUnit ↦ ?_) (fun θ ↦ ⟨?_, ?_⟩)
  · have hfwd : (toE θ).forward X = θ.forward X := by
      rw [CnnScalarParams.forward_def, CnnScalarParams.forward_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [toE]
      simp_rw [cnnBNVec_smul_params, reluVec_smul_of_nonneg (Real.sqrt_nonneg _),
        ← Finset.smul_sum, smul_smul]
      by_cases hw : θ.wOut j = 0; · simp [hw]
      · rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (abs_pos.mpr hw)).ne']
    rw [cnnEffRegObj_def, cnnScaledObj_def, hfwd]; congr 1
    have hsum : (∑ j : Fin m₁, ((Real.sqrt |θ.wOut j| * θ.γ j) ^ 2 +
        (Real.sqrt |θ.wOut j| * θ.α j) ^ 2 + (θ.wOut j / Real.sqrt |θ.wOut j|) ^ 2)) =
        ∑ j : Fin m₁, 2 * |θ.wOut j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := (CnnScalarParams.isUnitBN_iff _).mp hUnit j
      by_cases hw : θ.wOut j = 0; · simp [hw]
      · have hpos : 0 < |θ.wOut j| := abs_pos.mpr hw
        have hsq : Real.sqrt |θ.wOut j| ^ 2 = |θ.wOut j| := Real.sq_sqrt hpos.le
        have h1 : (Real.sqrt |θ.wOut j| * θ.γ j) ^ 2 +
            (Real.sqrt |θ.wOut j| * θ.α j) ^ 2 = |θ.wOut j| := by nlinarith
        rw [h1, div_pow, hsq, ← sq_abs (θ.wOut j)]; field_simp [hpos.ne']; ring
    dsimp only [toE]; rw [hsum, ← Finset.mul_sum]; ring
  · rw [CnnScalarParams.isUnitBN_iff]; intro j; dsimp only [toS]; split_ifs with hs
    · norm_num
    · dsimp only [bnNorm] at hs ⊢
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_self fun h ↦ hs (by simp [h])
  · have hfwd : (toS θ).forward X = θ.forward X := by
      rw [CnnScalarParams.forward_def, CnnScalarParams.forward_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [toS]
      have hterm : (∑ k : Fin K, reluVec (cnnBNVec X (colVec θ.Z j) (θ.γ j) (θ.α j) k)) =
          bnNorm θ j • ∑ k : Fin K, reluVec (cnnBNVec X (colVec θ.Z j)
            (if bnNorm θ j = 0 then 1 else θ.γ j / bnNorm θ j)
            (if bnNorm θ j = 0 then 0 else θ.α j / bnNorm θ j) k) := by
        split_ifs with hs
        · have hsq : bnNorm θ j ^ 2 = θ.γ j ^ 2 + θ.α j ^ 2 :=
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          rw [hs, zero_pow two_ne_zero] at hsq
          have hγ : θ.γ j = 0 := by nlinarith [sq_nonneg (θ.γ j), sq_nonneg (θ.α j)]
          have hα : θ.α j = 0 := by nlinarith [sq_nonneg (θ.γ j), sq_nonneg (θ.α j)]
          simp [hs, hγ, hα, cnnBNVec_zero_params]
        · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← reluVec_smul_of_nonneg (Real.sqrt_nonneg _), ← cnnBNVec_smul_params,
            mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
      rw [hterm, smul_smul, mul_comm]
    rw [cnnScaledObj_def, cnnEffRegObj_def, hfwd]
    have hle : ∑ j : Fin m₁, bnNorm θ j * |θ.wOut j| ≤
        (1 / 2 : ℝ) * ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [bnNorm]
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (θ.γ j)) (sq_nonneg (θ.α j))),
        sq_nonneg (Real.sqrt (θ.γ j ^ 2 + θ.α j ^ 2) - |θ.wOut j|), sq_abs (θ.wOut j)]
    have habs : ∑ j : Fin m₁, |(toS θ).wOut j| = ∑ j : Fin m₁, bnNorm θ j * |θ.wOut j| :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [toS, bnNorm]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith

/-- Weak duality `d_{2c}^* ≤ p_{2c}^*` (scaled) for scalar-output BN CNNs (`0 ≤ β`). -/
theorem cnnDualVal_le_scaledVal {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    cnnDualVal X y β ≤ cnnScaledVal (m₁ := m₁) X y β := by
  rw [cnnDualVal_def, cnnScaledVal_def]
  refine csSup_le ⟨scalarDualObj y 0, 0, isCnnDualFeasible_zero X hβ, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  let θ₀ : CnnScalarParams h m₁ := ⟨0, fun _ ↦ 1, fun _ ↦ 0, 0⟩
  refine le_csInf ⟨cnnScaledObj X y β θ₀, θ₀,
    by rw [CnnScalarParams.isUnitBN_iff]; intro _; norm_num, rfl⟩ ?_
  rintro _ ⟨θ, hUnit, rfl⟩
  have hpair : ⟪v, θ.forward X⟫_ℝ ≤ β * ∑ j : Fin m₁, |θ.wOut j| := by
    refine (le_abs_self _).trans ?_; rw [CnnScalarParams.forward_def, inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [inner_smul_right, abs_mul, mul_comm β]
    exact mul_le_mul_of_nonneg_left ((isCnnDualFeasible_def X β v).mp hv (colVec θ.Z j) (θ.γ j)
      (θ.α j) ((CnnScalarParams.isUnitBN_iff _).mp hUnit j)) (abs_nonneg _)
  rw [scalarDualObj_def, cnnScaledObj_def]
  have h1 := norm_sub_sq_real v y; have h2 := norm_sub_sq_real (θ.forward X) y
  have h3 : 0 ≤ ‖(θ.forward X + v) - y‖ ^ 2 := sq_nonneg _
  have h4 : ‖(θ.forward X + v) - y‖ ^ 2 = ‖θ.forward X‖ ^ 2 + 2 * ⟪v, θ.forward X⟫_ℝ +
      ‖v‖ ^ 2 - 2 * ⟪θ.forward X, y⟫_ℝ - 2 * ⟪v, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm v]; ring
  linarith

/-- Weak duality `d_{2c}^* ≤ p_{2c}^*` (unscaled) for scalar-output BN CNNs (`0 ≤ β`). -/
theorem cnnDualVal_le_primalVal {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    cnnDualVal X y β ≤ cnnPrimalVal (m₁ := m₁) X y β := by
  rw [cnn_scaling_equivalence X y hβ]; exact cnnDualVal_le_scaledVal X y hβ

/-! ### 2. Patch Block Extraction, Sign-Cone Splitting, and Convex Program -/

/-- Extract the `k`-th `ℝⁿ` patch block from a stacked vector `u ∈ ℝ^{n*K}`. -/
def patchBlock {n K : ℕ} (u : EuclideanSpace ℝ (Fin (n * K))) (k : Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u.ofLp (finProdFinEquiv (i, k))
lemma patchBlock_def {n K : ℕ} (u : EuclideanSpace ℝ (Fin (n * K))) (k : Fin K) :
    patchBlock u k = WithLp.toLp 2 fun i ↦ u.ofLp (finProdFinEquiv (i, k)) := by rfl
@[simp] lemma patchBlock_ofLp_apply {n K : ℕ} (u : EuclideanSpace ℝ (Fin (n * K)))
    (k : Fin K) (i : Fin n) : (patchBlock u k).ofLp i = u.ofLp (finProdFinEquiv (i, k)) := by rfl

/-- Linear map `u ↦ ∑ k, patchBlock u k` summing the `K` length-`n` blocks of `u ∈ ℝ^{n*K}`. -/
def patchSum {n K : ℕ} : EuclideanSpace ℝ (Fin (n * K)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := ∑ k : Fin K, patchBlock u k
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ext; simp
  map_smul' _ _ := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ext; simp
@[simp] lemma patchSum_apply {n K : ℕ} (u : EuclideanSpace ℝ (Fin (n * K))) :
    patchSum u = ∑ k : Fin K, patchBlock u k := by rfl

/-- Summing ReLU of `batchNormVec` across the `K` blocks of `stackPatches X` equals summing
`reluVec (cnnBNVec X z γ α k)`. -/
lemma patchSum_reluVec_batchNormVec_stackPatches {n K h : ℕ}
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (z : EuclideanSpace ℝ (Fin h)) (γ α : ℝ) :
    patchSum (reluVec (batchNormVec ((stackPatches X).toEuclideanLin z) γ α)) =
      ∑ k : Fin K, reluVec (cnnBNVec X z γ α k) := by
  rw [patchSum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext i
  rw [patchBlock_ofLp_apply, reluVec_ofLp_apply, reluVec_ofLp_apply,
    cnnBNVec_eq_block_batchNormVec_stackPatches]

/-- Extract the `k`-th `n × m` patch block from a stacked matrix `A ∈ ℝ^{(n*K)×m}`. -/
def patchMatrixBlock {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ) (k : Fin K) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ A (finProdFinEquiv (i, k)) j
lemma patchMatrixBlock_def {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ) (k : Fin K) :
    patchMatrixBlock A k = Matrix.of fun i j ↦ A (finProdFinEquiv (i, k)) j := by rfl
@[simp] lemma patchMatrixBlock_apply {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ)
    (k : Fin K) (i : Fin n) (j : Fin m) :
    patchMatrixBlock A k i j = A (finProdFinEquiv (i, k)) j := by rfl

/-- Extract the `k`-th `Fin n` sign-pattern slice from a stacked sign set `S ⊆ Fin (n * K)`. -/
def patchSignSlice {n K : ℕ} (S : Finset (Fin (n * K))) (k : Fin K) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ finProdFinEquiv (i, k) ∈ S
@[simp] lemma mem_patchSignSlice_iff {n K : ℕ} (S : Finset (Fin (n * K))) (k : Fin K) (i : Fin n) :
    i ∈ patchSignSlice S k ↔ finProdFinEquiv (i, k) ∈ S := by
  classical rw [patchSignSlice]; exact Finset.mem_filter_univ i

private lemma patchBlock_toEuclideanLin {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin m)) (k : Fin K) :
    patchBlock (A.toEuclideanLin q) k = (patchMatrixBlock A k).toEuclideanLin q := by
  ext i
  change (A.mulVec q.ofLp) (finProdFinEquiv (i, k)) = ((patchMatrixBlock A k).mulVec q.ofLp) i
  simp [Matrix.mulVec, dotProduct]

/-- A stacked vector `A q` belongs to `InSignCone S` iff each patch block `(A_k q)` belongs to
`InSignCone (patchSignSlice S k)`. -/
theorem inSignCone_iff_forall_patchSignSlice {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ)
    (S : Finset (Fin (n * K))) (q : EuclideanSpace ℝ (Fin m)) :
    InSignCone S (A.toEuclideanLin q) ↔
      ∀ k : Fin K, InSignCone (patchSignSlice S k) ((patchMatrixBlock A k).toEuclideanLin q) := by
  simp only [inSignCone_iff, ← patchBlock_toEuclideanLin, patchBlock_ofLp_apply,
    mem_patchSignSlice_iff]
  refine ⟨fun h k i ↦ h (finProdFinEquiv (i, k)), fun h idx ↦ ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx; exact h k i

/-- Summing masked blocks of `signDiag S * A` via `patchSum` equals summing the patchwise
masked blocks `signDiag (patchSignSlice S k) * patchMatrixBlock A k`. -/
theorem patchSum_signDiag_mul {n K m : ℕ} (A : Matrix (Fin (n * K)) (Fin m) ℝ)
    (S : Finset (Fin (n * K))) (q : EuclideanSpace ℝ (Fin m)) :
    patchSum ((signDiag S * A).toEuclideanLin q) =
      ∑ k : Fin K, (signDiag (patchSignSlice S k) * patchMatrixBlock A k).toEuclideanLin q := by
  ext i
  rw [patchSum_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [patchBlock_ofLp_apply, toEuclideanLin_signDiag_mul, toEuclideanLin_signDiag_ofLp,
    ← patchBlock_toEuclideanLin, mem_patchSignSlice_iff]

/-- Canonical enumeration of `strictArrangements A` for indexing the CNN convex program. -/
def cnnArrangementEnum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) : Finset (Fin n) :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1
lemma cnnArrangementEnum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) :
    cnnArrangementEnum A i =
      ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1 := by rfl

/-- Every enumerated arrangement belongs to `strictArrangements A`. -/
theorem cnnArrangementEnum_mem {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) : cnnArrangementEnum A i ∈ strictArrangements A :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).2

/-- Every element of `strictArrangements A` appears at some index of `cnnArrangementEnum A`. -/
theorem exists_cnnArrangementEnum_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {S : Finset (Fin n)} (hS : S ∈ strictArrangements A) :
    ∃ i : Fin (strictArrangements A).card, cnnArrangementEnum A i = S := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))
  exact ⟨e ⟨S, hS⟩, by
    rw [cnnArrangementEnum_def]; exact congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- Patchwise polyhedral sign-cone feasibility for the CNN convex program. -/
def IsCnnConvexFeasible {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    Prop :=
  ∀ (i : Fin (strictArrangements (augmentedU D.U)).card) (k : Fin K),
    InSignCone (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k)
        ((patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i)) ∧
      InSignCone (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k)
        ((patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q' i))
lemma isCnnConvexFeasible_def {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    IsCnnConvexFeasible D q q' ↔
      ∀ (i : Fin (strictArrangements (augmentedU D.U)).card) (k : Fin K),
        InSignCone (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k)
            ((patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i)) ∧
          InSignCone (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k)
            ((patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q' i)) := by rfl

/-- Equivalence between patchwise feasibility and stacked `InSignCone` feasibility on `U'_M`. -/
lemma isCnnConvexFeasible_iff_inSignCone {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    IsCnnConvexFeasible D q q' ↔
      ∀ i : Fin (strictArrangements (augmentedU D.U)).card,
        InSignCone (cnnArrangementEnum (augmentedU D.U) i) ((augmentedU D.U).toEuclideanLin (q i)) ∧
          InSignCone (cnnArrangementEnum (augmentedU D.U) i)
            ((augmentedU D.U).toEuclideanLin (q' i)) := by
  simp only [isCnnConvexFeasible_def, inSignCone_iff_forall_patchSignSlice, forall_and]

/-- Repaired finite-dimensional conic group-lasso objective for the BN CNN convex program. -/
def cnnConvexProgramObj {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    ℝ :=
  (1 / 2 : ℝ) * ‖(∑ i : Fin (strictArrangements (augmentedU D.U)).card, ∑ k : Fin K,
      (signDiag (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k) *
        patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i - q' i)) - y‖ ^ 2 +
    β * ∑ i : Fin (strictArrangements (augmentedU D.U)).card, (‖q i‖ + ‖q' i‖)
lemma cnnConvexProgramObj_def {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    cnnConvexProgramObj D y β q q' =
      (1 / 2 : ℝ) * ‖(∑ i : Fin (strictArrangements (augmentedU D.U)).card, ∑ k : Fin K,
          (signDiag (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k) *
            patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i - q' i)) - y‖ ^ 2 +
        β * ∑ i : Fin (strictArrangements (augmentedU D.U)).card, (‖q i‖ + ‖q' i‖) := by rfl

/-- Identification of `cnnConvexProgramObj` with `groupLassoObj` via `patchSum`. -/
lemma cnnConvexProgramObj_eq_groupLassoObj {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    cnnConvexProgramObj D y β q q' =
      groupLassoObj y β
        (fun i ↦ patchSum.comp
          ((signDiag (cnnArrangementEnum (augmentedU D.U) i) * augmentedU D.U).toEuclideanLin))
        q q' := by
  rw [cnnConvexProgramObj_def, groupLassoObj_def]
  simp_rw [LinearMap.comp_apply, patchSum_signDiag_mul]

/-- Nonnegativity of `cnnConvexProgramObj` for `0 ≤ β`. -/
theorem cnnConvexProgramObj_nonneg {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    0 ≤ cnnConvexProgramObj D y β q q' := by
  rw [cnnConvexProgramObj_def]
  have : 0 ≤ ∑ i, (‖q i‖ + ‖q' i‖) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  positivity

/-- Optimal value of the repaired finite-dimensional BN CNN convex program. -/
def cnnConvexProgramVal {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ q q' :
      Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
    IsCnnConvexFeasible D q q' ∧ val = cnnConvexProgramObj D y β q q'}
lemma cnnConvexProgramVal_def {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cnnConvexProgramVal D y β = sInf {val : ℝ | ∃ q q' :
        Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      IsCnnConvexFeasible D q q' ∧ val = cnnConvexProgramObj D y β q q'} := by rfl

/-! ### 3. Embedding, Carathéodory Compression, Strong Duality, and Arrangement Bounds -/

/-- Embed any unit-BN two-layer scalar CNN into a feasible solution `(q, q')` of the CNN convex
program without increasing the `ℓ₁` norm or objective. -/
theorem exists_cnnConvex_of_cnnScalar {n K h r m₁ : ℕ} (hn : 0 < n) (hK : 0 < K)
    {X : Fin K → Matrix (Fin n) (Fin h) ℝ} {D : Matrix.CompactSVD (n * K) h r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)))
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) {θ : CnnScalarParams h m₁} (hUnit : θ.IsUnitBN) :
    ∃ q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      IsCnnConvexFeasible D q q' ∧
      (∑ i, patchSum ((signDiag (cnnArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U).toEuclideanLin (q i - q' i)) = θ.forward X) ∧
      (∑ i, (‖q i‖ + ‖q' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j|) ∧
      (0 ≤ β → cnnConvexProgramObj D y β q q' ≤ cnnScaledObj X y β θ) := by
  classical
  let M := stackPatches X; let U' := augmentedU D.U
  let P := (strictArrangements U').card; let arr := cnnArrangementEnum U'
  have hex : ∀ j : Fin m₁, ∃ s₀ : EuclideanSpace ℝ (Fin (r + 1)), ‖s₀‖ ≤ 1 ∧
      U'.toEuclideanLin s₀ =
        batchNormVec (M.toEuclideanLin (colVec θ.Z j)) (θ.γ j) (θ.α j) := fun j ↦
    exists_augmentedU_eq_bn hD (colVec θ.Z j) ((CnnScalarParams.isUnitBN_iff _).mp hUnit j)
  let s₀ := fun j ↦ (hex j).choose
  have hs₀_norm : ∀ j, ‖s₀ j‖ ≤ 1 := fun j ↦ (hex j).choose_spec.1
  have hs₀_eq : ∀ j, U'.toEuclideanLin (s₀ j) = _ := fun j ↦ (hex j).choose_spec.2
  have hcover : ∀ j : Fin m₁, ∃ i : Fin P, InSignCone (arr i) (U'.toEuclideanLin (s₀ j)) ∧
      reluVec (U'.toEuclideanLin (s₀ j)) =
        (signDiag (arr i)).toEuclideanLin (U'.toEuclideanLin (s₀ j)) := fun j ↦ by
    obtain ⟨S, hS, hcone, hrelu⟩ := exists_mem_strictArrangements_inSignCone
      (hasNonzeroRows_augmentedU (Nat.mul_pos hn hK) D.U) (s₀ j)
    obtain ⟨i, rfl⟩ := exists_cnnArrangementEnum_eq U' hS; exact ⟨i, hcone, hrelu⟩
  let idx := fun j ↦ (hcover j).choose
  have hcone_j : ∀ j, InSignCone (arr (idx j)) (U'.toEuclideanLin (s₀ j)) :=
    fun j ↦ (hcover j).choose_spec.1
  have hrelu_j : ∀ j, reluVec (U'.toEuclideanLin (s₀ j)) = _ := fun j ↦ (hcover j).choose_spec.2
  let q : Fin P → EuclideanSpace ℝ (Fin (r + 1)) :=
    fun i ↦ ∑ j : Fin m₁, if idx j = i ∧ 0 ≤ θ.wOut j then θ.wOut j • s₀ j else 0
  let q' : Fin P → EuclideanSpace ℝ (Fin (r + 1)) :=
    fun i ↦ ∑ j : Fin m₁, if idx j = i ∧ θ.wOut j < 0 then (-θ.wOut j) • s₀ j else 0
  have hfeas : IsCnnConvexFeasible D q q' :=
    (isCnnConvexFeasible_iff_inSignCone D q q').mpr fun i ↦ by
      refine ⟨?_, ?_⟩ <;>
      · rw [map_sum]; refine Finset.sum_induction _ (fun z ↦ InSignCone (arr i) z)
          (fun _ _ ha hb ↦ ha.add hb) (inSignCone_zero _) fun j _ ↦ ?_
        split_ifs with h
        · rw [map_smul, ← h.1]; exact (hcone_j j).smul (by linarith [h.2])
        · rw [map_zero]; exact inSignCone_zero _
  have hfwd : ∑ i : Fin P, patchSum ((signDiag (arr i) * U').toEuclideanLin (q i - q' i)) =
      θ.forward X := by
    rw [CnnScalarParams.forward_def]
    have hexp : ∀ i : Fin P, patchSum ((signDiag (arr i) * U').toEuclideanLin (q i - q' i)) =
        ∑ j : Fin m₁, patchSum ((signDiag (arr i) * U').toEuclideanLin
          (if idx j = i then θ.wOut j • s₀ j else 0)) := fun i ↦ by
      dsimp only [q, q']; rw [← Finset.sum_sub_distrib, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ <| congrArg _ ?_
      rcases le_or_gt 0 (θ.wOut j) with hw | hw <;> by_cases hi : idx j = i <;>
        simp [hi, hw, not_lt_of_ge, not_le_of_gt]
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (∑ i : Fin P, patchSum ((signDiag (arr i) * U').toEuclideanLin
        (if idx j = i then θ.wOut j • s₀ j else 0))) =
        patchSum ((signDiag (arr (idx j)) * U').toEuclideanLin (θ.wOut j • s₀ j)) := by
      rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun i _ hi ↦ by
        rw [ite_eq_right hi.symm, map_zero, map_zero]]
      simp
    rw [hterm, map_smul, map_smul, toEuclideanLin_signDiag_mul, ← hrelu_j j, hs₀_eq j,
      patchSum_reluVec_batchNormVec_stackPatches]
  have hnorm : ∑ i : Fin P, (‖q i‖ + ‖q' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j| := by
    have hsplit : ∀ i : Fin P, ‖q i‖ + ‖q' i‖ ≤
        ∑ j : Fin m₁, if idx j = i then |θ.wOut j| * ‖s₀ j‖ else 0 := fun i ↦ by
      have h1 : ‖q i‖ ≤ ∑ j : Fin m₁,
          if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0 :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          split_ifs; · rw [norm_smul, Real.norm_eq_abs]
          · simp
      have h2 : ‖q' i‖ ≤ ∑ j : Fin m₁,
          if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0 :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          split_ifs; · rw [norm_smul, Real.norm_eq_abs, abs_neg]
          · simp
      refine (add_le_add h1 h2).trans_eq ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases le_or_gt 0 (θ.wOut j) with hw | hw <;> by_cases hi : idx j = i <;>
        simp [hi, hw, not_lt_of_ge, not_le_of_gt]
    calc ∑ i : Fin P, (‖q i‖ + ‖q' i‖)
        ≤ ∑ i : Fin P, ∑ j : Fin m₁, if idx j = i then |θ.wOut j| * ‖s₀ j‖ else 0 :=
          Finset.sum_le_sum fun i _ ↦ hsplit i
      _ = ∑ j : Fin m₁, ∑ i : Fin P, if idx j = i then |θ.wOut j| * ‖s₀ j‖ else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_le_sum fun j _ ↦ by
          rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm]]
          simp only [↓reduceIte]
          exact mul_le_of_le_one_right (abs_nonneg _) (hs₀_norm j)
  refine ⟨q, q', hfeas, hfwd, hnorm, fun hβ ↦ ?_⟩
  rw [cnnConvexProgramObj_eq_groupLassoObj, groupLassoObj_def, cnnScaledObj_def]
  simp only [LinearMap.comp_apply]; rw [hfwd]; nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]

/-- Carathéodory compression of any feasible solution `(q, q')` of the CNN convex program to a
unit-BN scalar CNN with `m₁ ≥ n + 1` filters and at most `n + 1` active filters. -/
theorem caratheodory_compress_cnnConvex {n K h r m₁ : ℕ}
    {X : Fin K → Matrix (Fin n) (Fin h) ℝ} {D : Matrix.CompactSVD (n * K) h r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X))) (hm₁ : n + 1 ≤ m₁)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)))
    (hfeas : IsCnnConvexFeasible D q q') :
    ∃ θ : CnnScalarParams h m₁, θ.IsUnitBN ∧
      θ.forward X = ∑ i, patchSum ((signDiag (cnnArrangementEnum (augmentedU D.U) i) *
        augmentedU D.U).toEuclideanLin (q i - q' i)) ∧
      (∑ j : Fin m₁, |θ.wOut j| = ∑ i, (‖q i‖ + ‖q' i‖)) ∧
      ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θ.wOut j = 0 := by
  classical
  let U' := augmentedU D.U; let P := (strictArrangements U').card
  let arr := cnnArrangementEnum U'
  let A : Fin P → EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun i ↦ patchSum.comp (signDiag (arr i) * U').toEuclideanLin
  let yhat := ∑ i : Fin P, A i (q i - q' i); let R := ∑ i : Fin P, (‖q i‖ + ‖q' i‖)
  let vec := Sum.elim q q'; let idxP : Fin P ⊕ Fin P → Fin P := Sum.elim id id
  let sgn : Fin P ⊕ Fin P → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hsgn_abs : ∀ p, |sgn p| = 1 := fun p ↦ by cases p <;> simp [sgn]
  have hcone_both := (isCnnConvexFeasible_iff_inSignCone D q q').mp hfeas
  have hcone_p : ∀ p, InSignCone (arr (idxP p)) (U'.toEuclideanLin (vec p)) := fun p ↦ by
    cases p with | inl i => exact (hcone_both i).1 | inr i => exact (hcone_both i).2
  have hsum_yhat : ∑ p, sgn p • A (idxP p) (vec p) = yhat := by
    rw [Fintype.sum_sum_type]
    simp only [sgn, idxP, vec, Sum.elim_inl, Sum.elim_inr, id_eq, one_smul, neg_smul, yhat,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_eq_add_neg]
  have hsum_R : ∑ p, ‖vec p‖ = R := by
    rw [Fintype.sum_sum_type]
    simp only [vec, Sum.elim_inl, Sum.elim_inr, R, Finset.sum_add_distrib]; rfl
  let J : Finset (Fin P ⊕ Fin P) := Finset.univ.filter fun p ↦ vec p ≠ 0
  rcases J.eq_empty_or_nonempty with hJ_empty | ⟨p₀, hp₀⟩
  · have hvec0 : ∀ p, vec p = 0 := fun p ↦ by
      by_contra hne
      exact Finset.notMem_empty p (hJ_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hy0 : yhat = 0 := by rw [← hsum_yhat]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hvec0 p]
    have hR0 : R = 0 := by rw [← hsum_R]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hvec0 p]
    refine ⟨⟨0, fun _ ↦ 1, fun _ ↦ 0, 0⟩, by rw [CnnScalarParams.isUnitBN_iff]; intro _; norm_num,
      ?_, ?_, ∅, by simp, fun _ _ ↦ rfl⟩
    · change _ = yhat; rw [CnnScalarParams.forward_def, hy0]; simp
    · change _ = R; rw [hR0]; simp
  · have hp₀_ne : vec p₀ ≠ 0 := (Finset.mem_filter.mp hp₀).2
    have hzero_out : ∀ p ∉ J, vec p = 0 := fun p hpJ ↦ by
      by_contra hne; exact hpJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hR_sumJ : ∑ p ∈ J, ‖vec p‖ = R := by
      rw [← hsum_R]
      exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ by simp [hzero_out p hpJ]
    have hR_pos : 0 < R := by
      rw [← hR_sumJ]; exact lt_of_lt_of_le (norm_pos_iff.mpr hp₀_ne)
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hp₀)
    let atom p := sgn p • A (idxP p) (‖vec p‖⁻¹ • vec p)
    have hmem_hull : R⁻¹ • yhat ∈ convexHull ℝ (Set.range (fun p : ↥J ↦ atom p.1)) := by
      refine mem_convexHull_of_exists_fintype (fun p : ↥J ↦ ‖vec p.1‖ / R)
        (fun p : ↥J ↦ atom p.1) (fun p ↦ div_nonneg (norm_nonneg _) hR_pos.le)
        (by rw [Finset.sum_coe_sort J (fun p ↦ ‖vec p‖ / R), ← Finset.sum_div, hR_sumJ,
          div_self hR_pos.ne'])
        (fun p ↦ Set.mem_range_self p) ?_
      rw [Finset.sum_coe_sort J (fun p ↦ (‖vec p‖ / R) • atom p)]
      have hterm : ∀ p ∈ J, (‖vec p‖ / R) • atom p = R⁻¹ • (sgn p • A (idxP p) (vec p)) :=
        fun p hp ↦ by
          have hp_ne : ‖vec p‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp hp).2
          dsimp only [atom]; rw [map_smul, smul_smul, smul_smul, smul_smul]
          congr 1; field_simp [hp_ne, hR_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]; congr 1; rw [← hsum_yhat]
      exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ by simp [hzero_out p hpJ]
    obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hz_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hmem_hull
    have hcard_le : Fintype.card ι ≤ n + 1 := by
      have h1 := hz_aff.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      omega
    let pk : ι → ↥J := fun k ↦ (hz_sub (Set.mem_range_self k)).choose
    have hpk : ∀ k, atom (pk k).1 = z k := fun k ↦ (hz_sub (Set.mem_range_self k)).choose_spec
    let sk : ι → EuclideanSpace ℝ (Fin (r + 1)) := fun k ↦ (w k * R / ‖vec (pk k).1‖) • vec (pk k).1
    have hpk_pos : ∀ k, 0 < ‖vec (pk k).1‖ := fun k ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp (pk k).2).2
    have hsk_pos : ∀ k, 0 < w k * R / ‖vec (pk k).1‖ := fun k ↦
      div_pos (mul_pos (hw_pos k) hR_pos) (hpk_pos k)
    have hsk_norm : ∀ k, ‖sk k‖ = w k * R := fun k ↦ by
      dsimp only [sk]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hsk_pos k),
        div_mul_cancel₀ _ (hpk_pos k).ne']
    have hsk_sum_yhat : ∑ k : ι, sgn (pk k).1 • A (idxP (pk k).1) (sk k) = yhat := by
      have hterm : ∀ k, sgn (pk k).1 • A (idxP (pk k).1) (sk k) = (w k * R) • z k := fun k ↦ by
        rw [← hpk k]; dsimp only [sk, atom]; simp only [map_smul, smul_smul]
        congr 1; have hpne := (hpk_pos k).ne'; field_simp [hpne]
      simp_rw [hterm, mul_comm (w _) R, ← smul_smul, ← Finset.smul_sum, hz_eq, smul_smul,
        mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hsk_sum_norm : ∑ k : ι, ‖sk k‖ = R := by
      simp_rw [hsk_norm, ← Finset.sum_mul, hw_sum, one_mul]
    have hneuron : ∀ k : ι, ∃ (wk : EuclideanSpace ℝ (Fin h)) (γk αk : ℝ), γk ^ 2 + αk ^ 2 = 1 ∧
        (sgn (pk k).1 * ‖sk k‖) • ∑ p : Fin K, reluVec (cnnBNVec X wk γk αk p) =
          sgn (pk k).1 • A (idxP (pk k).1) (sk k) := fun k ↦ by
      obtain ⟨wk, γk, αk, hu, heq⟩ := neuron_of_inSignCone hD
        (smul_ne_zero (hsk_pos k).ne' (Finset.mem_filter.mp (pk k).2).2)
        (by rw [map_smul]; exact (hcone_p (pk k).1).smul (hsk_pos k).le) (sgn (pk k).1)
      refine ⟨wk, γk, αk, hu, ?_⟩; have hps := congrArg patchSum heq
      rwa [map_smul, map_smul, patchSum_reluVec_batchNormVec_stackPatches] at hps
    let m := Fintype.card ι; let e : ι ≃ Fin m := Fintype.equivFin ι
    let θ : CnnScalarParams h m₁ :=
      ⟨matOfCols fun j ↦ if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose else 0,
       fun j ↦ if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose else 1,
       fun j ↦ if hj : j.1 < m then
         (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose else 0,
       fun j ↦ if hj : j.1 < m then sgn (pk (e.symm ⟨j.1, hj⟩)).1 * ‖sk (e.symm ⟨j.1, hj⟩)‖ else 0⟩
    have hθ_unit : θ.IsUnitBN := by
      rw [CnnScalarParams.isUnitBN_iff]; intro j; dsimp only [θ]; split_ifs with hj
      exacts [(hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose_spec.1, by norm_num]
    let ιEmb : ι ↪ Fin m₁ := ⟨fun k ↦ ⟨(e k).1, lt_of_lt_of_le (e k).2 (hcard_le.trans hm₁)⟩,
      fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
    let T : Finset (Fin m₁) := Finset.univ.map ιEmb
    have hmemT : ∀ j : Fin m₁, j ∈ T ↔ j.1 < m := fun j ↦ by
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, ιEmb]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hj ↦ ⟨e.symm ⟨j.1, hj⟩, Fin.ext ?_⟩⟩
      change (e (e.symm ⟨j.1, hj⟩)).1 = j.1; simp
    have hθ_supp : ∀ j ∉ T, θ.wOut j = 0 := fun j hj ↦ by
      simp [θ, show ¬ j.1 < m from fun hlt ↦ hj ((hmemT j).mpr hlt)]
    have hθ_fwd : θ.forward X = yhat := by
      rw [CnnScalarParams.forward_def, ← Finset.sum_subset (Finset.subset_univ T)
        fun j _ hj ↦ by rw [hθ_supp j hj, zero_smul], Finset.sum_map, ← hsk_sum_yhat]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := e.symm_apply_apply k
      dsimp only [θ]; rw [colVec_matOfCols]; simp only [hk_lt, ↓reduceDIte, hk_eq]
      exact (hneuron k).choose_spec.choose_spec.choose_spec.2
    have hθ_norm : ∑ j : Fin m₁, |θ.wOut j| = R := by
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hθ_supp j hj],
        Finset.sum_map, ← hsk_sum_norm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := e.symm_apply_apply k
      dsimp only [θ]; simp only [hk_lt, ↓reduceDIte, hk_eq, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (norm_nonneg _)]
    exact ⟨θ, hθ_unit, hθ_fwd, hθ_norm, T,
      by rw [Finset.card_map, Finset.card_univ]; exact hcard_le, hθ_supp⟩

/-- Exact convex equivalence and strong duality for two-layer scalar-output BN ReLU CNNs: for
`0 < n`, `0 < K`, `0 < β`, and `n + 1 ≤ m₁`, primal, scaled, dual, and convex-program values all
coincide and are attained with at most `n + 1` active filters. -/
theorem cnn_convexProgram_strongDuality {n K h r m₁ : ℕ} (hn : 0 < n) (hK : 0 < K)
    {X : Fin K → Matrix (Fin n) (Fin h) ℝ} {D : Matrix.CompactSVD (n * K) h r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    ∃ qStar qStar' :
        Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      IsCnnConvexFeasible D qStar qStar' ∧
      (∀ q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
        IsCnnConvexFeasible D q q' →
        cnnConvexProgramObj D y β qStar qStar' ≤ cnnConvexProgramObj D y β q q') ∧
      (let vStar := y - ∑ i, patchSum ((signDiag (cnnArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U).toEuclideanLin (qStar i - qStar' i));
        IsCnnDualFeasible X β vStar ∧ scalarDualObj y vStar = cnnDualVal X y β) ∧
      (∃ θStar : CnnScalarParams h m₁,
        θStar.IsUnitBN ∧
        cnnScaledObj X y β θStar = cnnScaledVal (m₁ := m₁) X y β ∧
        ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θStar.wOut j = 0) ∧
      cnnPrimalVal (m₁ := m₁) X y β = cnnScaledVal (m₁ := m₁) X y β ∧
      cnnScaledVal (m₁ := m₁) X y β = cnnDualVal X y β ∧
      cnnDualVal X y β = cnnConvexProgramVal D y β := by
  let U' := augmentedU D.U; let P := (strictArrangements U').card
  let arr := cnnArrangementEnum U'
  let A : Fin P → EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun i ↦ patchSum.comp (signDiag (arr i) * U').toEuclideanLin
  obtain ⟨qStar, qStar', hStar, hmin, hdual_eq, hpolar⟩ :=
    exists_groupLassoObj_strong_duality y hβ A
      (fun i ↦ show InSignCone (arr i) (U'.toEuclideanLin 0) by simp)
      (fun i ↦ isClosed_preimage_inSignCone (arr i) U')
      (fun i c hc x hx ↦ by change InSignCone _ _; rw [map_smul]; exact hx.smul hc)
      (fun i x hx z hz ↦ by change InSignCone _ _; rw [map_add]; exact hx.add hz)
  have hStar_feas := (isCnnConvexFeasible_iff_inSignCone D qStar qStar').mpr hStar
  have hmin_obj : ∀ q q', IsCnnConvexFeasible D q q' →
      cnnConvexProgramObj D y β qStar qStar' ≤ cnnConvexProgramObj D y β q q' := fun q q' hq ↦ by
    simp only [cnnConvexProgramObj_eq_groupLassoObj]
    exact hmin q q' ((isCnnConvexFeasible_iff_inSignCone D q q').mp hq)
  let vStar := y - ∑ i : Fin P, A i (qStar i - qStar' i)
  have hvStar_feas : IsCnnDualFeasible X β vStar := by
    rw [isCnnDualFeasible_def]; intro w γ α hunit
    obtain ⟨s', hs'_norm, hs'_eq⟩ := exists_augmentedU_eq_bn hD w hunit
    obtain ⟨S, hS, hcone, hrelu⟩ := exists_mem_strictArrangements_inSignCone
      (hasNonzeroRows_augmentedU (Nat.mul_pos hn hK) D.U) s'
    obtain ⟨i, rfl⟩ := exists_cnnArrangementEnum_eq U' hS
    have hAi : A i s' = ∑ k : Fin K, reluVec (cnnBNVec X w γ α k) := by
      dsimp only [A]; rw [LinearMap.comp_apply, toEuclideanLin_signDiag_mul, ← hrelu, hs'_eq,
        patchSum_reluVec_batchNormVec_stackPatches]
    rw [← hAi]; exact hpolar i s' hcone hs'_norm
  have hconv_val : cnnConvexProgramVal D y β = cnnConvexProgramObj D y β qStar qStar' := by
    rw [cnnConvexProgramVal_def]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨qStar, qStar', hStar_feas, rfl⟩)
      (le_csInf ⟨_, qStar, qStar', hStar_feas, rfl⟩ ?_)
    · rintro _ ⟨q, q', _, rfl⟩; exact cnnConvexProgramObj_nonneg D y hβ.le q q'
    · rintro _ ⟨q, q', hq, rfl⟩; exact hmin_obj q q' hq
  have hdual_le_ub : scalarDualObj y vStar ≤ cnnDualVal X y β := by
    rw [cnnDualVal_def]
    exact le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, fun _ ⟨v, _, hv⟩ ↦
      hv ▸ scalarDualObj_le_half_norm_sq y v⟩ ⟨vStar, hvStar_feas, rfl⟩
  have hdual_le_scaled := cnnDualVal_le_scaledVal (m₁ := m₁) X y hβ.le
  obtain ⟨θStar, hθ_unit, hθ_fwd, hθ_norm, active, hactive_card, hactive_zero⟩ :=
    caratheodory_compress_cnnConvex hD hm₁ qStar qStar' hStar_feas
  have hθ_obj : cnnScaledObj X y β θStar = cnnConvexProgramObj D y β qStar qStar' := by
    rw [cnnScaledObj_def, cnnConvexProgramObj_eq_groupLassoObj, groupLassoObj_def, hθ_fwd, hθ_norm]
    rfl
  have hscaled_le_θ : cnnScaledVal (m₁ := m₁) X y β ≤ cnnScaledObj X y β θStar := by
    rw [cnnScaledVal_def]
    exact csInf_le ⟨0, fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ cnnScaledObj_nonneg X y hβ.le θ⟩
      ⟨θStar, hθ_unit, rfl⟩
  have hdual_eq' : scalarDualObj y vStar = cnnConvexProgramObj D y β qStar qStar' := by
    rw [cnnConvexProgramObj_eq_groupLassoObj]; exact hdual_eq
  have hvStar_opt : scalarDualObj y vStar = cnnDualVal X y β := by linarith
  have hθ_opt : cnnScaledObj X y β θStar = cnnScaledVal (m₁ := m₁) X y β := by linarith
  exact ⟨qStar, qStar', hStar_feas, hmin_obj, ⟨hvStar_feas, hvStar_opt⟩,
    ⟨θStar, hθ_unit, hθ_opt, active, hactive_card, hactive_zero⟩,
    cnn_scaling_equivalence X y hβ.le, by linarith, by linarith⟩

/-- Concise value-equality form of CNN convex program strong duality. -/
theorem cnn_convexProgram_eq {n K h r m₁ : ℕ} (hn : 0 < n) (hK : 0 < K)
    {X : Fin K → Matrix (Fin n) (Fin h) ℝ} {D : Matrix.CompactSVD (n * K) h r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    cnnPrimalVal (m₁ := m₁) X y β = cnnScaledVal (m₁ := m₁) X y β ∧
    cnnScaledVal (m₁ := m₁) X y β = cnnDualVal X y β ∧
    cnnDualVal X y β = cnnConvexProgramVal D y β :=
  let ⟨_, _, _, _, _, _, h1, h2, h3⟩ := cnn_convexProgram_strongDuality hn hK hD y hβ hm₁
  ⟨h1, h2, h3⟩

/-- Specialization of CNN convex program strong duality to a positive compact SVD of
`centerMat (stackPatches X)` via `Matrix.exists_isPosCompactSVD`. -/
theorem cnn_convexProgram_canonical {n K h m₁ : ℕ} (hn : 0 < n) (hK : 0 < K)
    (X : Fin K → Matrix (Fin n) (Fin h) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    ∃ D : Matrix.CompactSVD (n * K) h (centerMat (stackPatches X)).rank,
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)) ∧
      cnnPrimalVal (m₁ := m₁) X y β = cnnScaledVal (m₁ := m₁) X y β ∧
      cnnScaledVal (m₁ := m₁) X y β = cnnDualVal X y β ∧
      cnnDualVal X y β = cnnConvexProgramVal D y β := by
  obtain ⟨U, s, V, hD⟩ := Matrix.exists_isPosCompactSVD (centerMat (stackPatches X))
  exact ⟨⟨U, s, V⟩, hD, cnn_convexProgram_eq hn hK hD y hβ hm₁⟩

/-- Repaired whitened CNN arrangement complexity bound on `augmentedU D.U` of rank `r + 1` with
`r ≤ h` and `n * K - 1` replacing the literal `n - 1` factor. -/
theorem cnn_augmentedU_arrangement_bound {n K h r : ℕ} (hn : 0 < n) (hK : 0 < K)
    {X : Fin K → Matrix (Fin n) (Fin h) ℝ} {D : Matrix.CompactSVD (n * K) h r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X))) :
    (augmentedU D.U)ᵀ * augmentedU D.U = 1 ∧ (augmentedU D.U).rank = r + 1 ∧ r ≤ h ∧ r + 1 ≤ n * K ∧
    (2 ≤ n * K → ((strictArrangements (augmentedU D.U)).card : ℝ) ≤
      2 * ((r + 1 : ℕ) : ℝ) *
        (Real.exp 1 * (((n * K : ℕ) - 1 : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (r + 1)) := by
  have horth := augmentedU_transpose_mul_self (Nat.mul_pos hn hK) hD
  have hfinrank := finrank_range_of_transpose_mul_self horth
  have hrank : (augmentedU D.U).rank = r + 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hfinrank]
  have hrh : r ≤ h := by
    have hV := finrank_range_of_transpose_mul_self hD.2.1
    have hle : Module.finrank ℝ (LinearMap.range D.V.toEuclideanLin) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin h)) := Submodule.finrank_le _
    rwa [hV, finrank_euclideanSpace_fin] at hle
  have hrnK : r + 1 ≤ n * K := by
    have hle : Module.finrank ℝ (LinearMap.range (augmentedU D.U).toEuclideanLin) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (n * K))) := Submodule.finrank_le _
    rwa [hfinrank, finrank_euclideanSpace_fin] at hle
  refine ⟨horth, hrank, hrh, hrnK, fun hnK2 ↦ ?_⟩
  simpa [Nat.cast_mul] using card_strictArrangements_cnn_le_exp_bound hnK2 (Nat.succ_pos r) hrnK
    (augmentedU D.U) (le_of_eq hrank)

/-! ### 4. Source Discrepancy Counterexamples -/

/-- Literal CNN convex objective from the source text, missing both `- y` and the square `^ 2`. -/
def cnnLiteralConvexObj {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r) (β : ℝ)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    ℝ :=
  (1 / 2 : ℝ) * ‖∑ i : Fin (strictArrangements (augmentedU D.U)).card, ∑ k : Fin K,
      (signDiag (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k) *
        patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i - q' i)‖ +
    β * ∑ i : Fin (strictArrangements (augmentedU D.U)).card, (‖q i‖ + ‖q' i‖)
lemma cnnLiteralConvexObj_def {n K h r : ℕ} (D : Matrix.CompactSVD (n * K) h r) (β : ℝ)
    (q q' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    cnnLiteralConvexObj D β q q' =
      (1 / 2 : ℝ) * ‖∑ i : Fin (strictArrangements (augmentedU D.U)).card, ∑ k : Fin K,
          (signDiag (patchSignSlice (cnnArrangementEnum (augmentedU D.U) i) k) *
            patchMatrixBlock (augmentedU D.U) k).toEuclideanLin (q i - q' i)‖ +
        β * ∑ i : Fin (strictArrangements (augmentedU D.U)).card, (‖q i‖ + ‖q' i‖) := by rfl

private lemma cnn_n1_K1_dualFeasible {X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ}
    {v : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ ≤ 1) : IsCnnDualFeasible X 1 v := by
  rw [isCnnDualFeasible_def]; intro w γ α hunit
  have hc : centerVec ((stackPatches X).toEuclideanLin w) = 0 := by
    ext i; rw [Fin.eq_zero i, centerVec_ofLp_apply]; simp [Finset.univ_unique]
  have hbn : (cnnBNVec X w γ α 0).ofLp 0 = α := by
    rw [cnnBNVec_eq_block_batchNormVec_stackPatches, batchNormVec_def, hc]
    simp [unitOnesVec_ofLp_apply]
  have hα : |α| ≤ 1 := by
    have : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg γ]
    nlinarith [abs_nonneg α, sq_abs α]
  have hbn_norm : ‖cnnBNVec X w γ α 0‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique]
    simpa [Fin.default_eq_zero, Real.norm_eq_abs, hbn] using hα
  have hrelu : ‖∑ k : Fin 1, reluVec (cnnBNVec X w γ α k)‖ ≤ 1 := by
    rw [Fin.sum_univ_one]; exact (norm_reluVec_le _).trans hbn_norm
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (by simpa using hrelu))

/-- Counterexample refuting the literal CNN convex objective: at `n = K = h = 1`, `X₀ = [1]`,
`y = [1]`, `β = 1`, the literal objective attains minimum `0` at `(0, 0)`, strictly below the true
scaled CNN optimal value `1 / 2`. -/
theorem cnn_convex_literal_counterexample (m₁ : ℕ) :
    let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1]]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let D : Matrix.CompactSVD (1 * 1) 1 0 := ⟨0, Fin.elim0, 0⟩
    Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)) ∧
    IsCnnConvexFeasible D 0 0 ∧ (∀ q q', 0 ≤ cnnLiteralConvexObj D 1 q q') ∧
    cnnLiteralConvexObj D 1 0 0 = 0 ∧ cnnScaledVal (m₁ := m₁) X y 1 = 1 / 2 ∧
    cnnLiteralConvexObj D 1 0 0 < cnnScaledVal (m₁ := m₁) X y 1 := by
  intro X y D
  have hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat (stackPatches X)) := by
    refine ⟨by ext i; exact i.elim0, by ext i; exact i.elim0, fun k ↦ k.elim0, ?_⟩
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [centerMat_def, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun l _ ↦ ?_).trans (by simp [D])
    have hl : l = 0 := Fin.ext (by omega)
    simp [hl, centeringMatrix_apply]
  have hfeas0 : IsCnnConvexFeasible D 0 0 := by rw [isCnnConvexFeasible_def]; intro i k; simp
  have hnn : ∀ q q', 0 ≤ cnnLiteralConvexObj D 1 q q' := fun q q' ↦ by
    rw [cnnLiteralConvexObj_def]
    have : 0 ≤ ∑ i, (‖q i‖ + ‖q' i‖) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    positivity
  have hlit0 : cnnLiteralConvexObj D 1 0 0 = 0 := by rw [cnnLiteralConvexObj_def]; simp
  have hy_norm : ‖y‖ = 1 := by rw [EuclideanSpace.norm_eq, Finset.univ_unique]; simp [y]
  have hdual_val : 1 / 2 ≤ cnnDualVal X y 1 := by
    rw [cnnDualVal_def]
    refine le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, fun _ ⟨v, _, hv⟩ ↦
      hv ▸ scalarDualObj_le_half_norm_sq y v⟩ ⟨y, cnn_n1_K1_dualFeasible (by rw [hy_norm]), ?_⟩
    rw [scalarDualObj_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hy_norm]
    norm_num
  have hscaled_le : cnnScaledVal (m₁ := m₁) X y 1 ≤ 1 / 2 := by
    let θ₀ : CnnScalarParams 1 m₁ := ⟨0, fun _ ↦ 1, fun _ ↦ 0, 0⟩
    have hobj : cnnScaledObj X y 1 θ₀ = 1 / 2 := by
      rw [cnnScaledObj_def]
      have hf0 : θ₀.forward X = 0 := by rw [CnnScalarParams.forward_def]; simp [θ₀]
      rw [hf0, zero_sub, norm_neg, hy_norm]; simp [θ₀]
    rw [cnnScaledVal_def, ← hobj]
    exact csInf_le ⟨0, fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ cnnScaledObj_nonneg X y zero_le_one θ⟩
      ⟨θ₀, by rw [CnnScalarParams.isUnitBN_iff]; intro _; norm_num, rfl⟩
  have hscaled_eq : cnnScaledVal (m₁ := m₁) X y 1 = 1 / 2 :=
    le_antisymm hscaled_le (hdual_val.trans (cnnDualVal_le_scaledVal X y zero_le_one))
  refine ⟨hD, hfeas0, hnn, hlit0, hscaled_eq, ?_⟩; rw [hlit0, hscaled_eq]; norm_num

/-- Literal unsquared CNN primal objective from the source text, omitting the square on
`‖θ.forward X - y‖`. -/
def cnnLiteralUnsquaredPrimalObj {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ +
    (β / 2) * (‖θ.Z‖ ^ 2 + ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2))
lemma cnnLiteralUnsquaredPrimalObj_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : CnnScalarParams h m₁) :
    cnnLiteralUnsquaredPrimalObj X y β θ = (1 / 2 : ℝ) * ‖θ.forward X - y‖ +
      (β / 2) * (‖θ.Z‖ ^ 2 + ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2)) := by rfl

/-- Optimal value of the literal unsquared CNN primal objective. -/
def cnnLiteralUnsquaredPrimalVal {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  ⨅ θ : CnnScalarParams h m₁, cnnLiteralUnsquaredPrimalObj X y β θ
lemma cnnLiteralUnsquaredPrimalVal_def {n K h m₁ : ℕ} (X : Fin K → Matrix (Fin n) (Fin h) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    cnnLiteralUnsquaredPrimalVal (m₁ := m₁) X y β =
      ⨅ θ : CnnScalarParams h m₁, cnnLiteralUnsquaredPrimalObj X y β θ := by rfl

/-- Counterexample refuting weak duality `p_{2c}^* ≥ d_{2c}^*` under the literal unsquared primal
objective: at `n = K = h = 1`, `X₀ = [1]`, `y = [4]`, `β = 1`, the zero network gives primal value
`≤ 2`, while the dual vector `v = [1]` is dual-feasible with objective `7 / 2 > 2`. -/
theorem cnn_primal_unsquared_dual_counterexample (m₁ : ℕ) :
    let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![1]]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    IsCnnDualFeasible X 1 v ∧ scalarDualObj y v = 7 / 2 ∧
    cnnLiteralUnsquaredPrimalObj X y 1 (⟨0, 0, 0, 0⟩ : CnnScalarParams 1 m₁) = 2 ∧
    cnnLiteralUnsquaredPrimalVal (m₁ := m₁) X y 1 ≤ 2 ∧ 7 / 2 ≤ cnnDualVal X y 1 ∧
    cnnLiteralUnsquaredPrimalVal (m₁ := m₁) X y 1 < cnnDualVal X y 1 := by
  intro X y v
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Finset.univ_unique]; simp [v]
  have hv_feas : IsCnnDualFeasible X 1 v := cnn_n1_K1_dualFeasible (by rw [hv_norm])
  have hy_norm : ‖y‖ = 4 := by rw [EuclideanSpace.norm_eq, Finset.univ_unique]; simp [y]
  have hvy_norm : ‖v - y‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique]; dsimp only [v, y]
    simp only [Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero]
    rw [show ((1 : ℝ) - 4) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdual_v : scalarDualObj y v = 7 / 2 := by rw [scalarDualObj_def, hvy_norm, hy_norm]; norm_num
  have hprimal_zero :
      cnnLiteralUnsquaredPrimalObj X y 1 (⟨0, 0, 0, 0⟩ : CnnScalarParams 1 m₁) = 2 := by
    rw [cnnLiteralUnsquaredPrimalObj_def]
    have hf0 : (⟨0, 0, 0, 0⟩ : CnnScalarParams 1 m₁).forward X = 0 := by
      rw [CnnScalarParams.forward_def]; simp
    rw [hf0, zero_sub, norm_neg, hy_norm]; simp [norm_zero]; norm_num
  have hbb : BddBelow (Set.range (cnnLiteralUnsquaredPrimalObj X y 1 :
      CnnScalarParams 1 m₁ → ℝ)) := by
    refine ⟨0, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ ?_⟩; rw [cnnLiteralUnsquaredPrimalObj_def]
    have : 0 ≤ ‖θ.Z‖ ^ 2 + ∑ j : Fin m₁, (θ.γ j ^ 2 + θ.α j ^ 2 + θ.wOut j ^ 2) :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    positivity
  have hprimal_le : cnnLiteralUnsquaredPrimalVal (m₁ := m₁) X y 1 ≤ 2 := by
    rw [cnnLiteralUnsquaredPrimalVal_def, ← hprimal_zero]; exact ciInf_le hbb _
  have hdual_ge : 7 / 2 ≤ cnnDualVal X y 1 := by
    rw [cnnDualVal_def, ← hdual_v]
    exact le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, fun _ ⟨v', _, hv'⟩ ↦
      hv' ▸ scalarDualObj_le_half_norm_sq y v'⟩ ⟨v, hv_feas, rfl⟩
  exact ⟨hv_feas, hdual_v, hprimal_zero, hprimal_le, hdual_ge, by linarith⟩

end Papers.arxiv_2103_01499
