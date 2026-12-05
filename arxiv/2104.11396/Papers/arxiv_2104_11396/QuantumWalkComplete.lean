module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11396.QuantumWalkBase
public import Papers.arxiv_2104_11396.Grover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szegedy Quantum Walk Search on a Complete Graph with Self-Loops

Formalizes Section 7.1 (`qwalk.tex` L118–140) of `arXiv:2104.11396v1` in
`namespace Papers.arxiv_2104_11396` under standard Lean axioms.

## Main declarations
- `completeLoopTransitionMat`, `isColumnStochastic_completeLoopTransitionMat`: uniform transition
  matrix $P = \frac{1}{N} e e^{\mathrm{T}}$.
- `szegedyDiffuser_completeLoop`, `szegedyOracle_completeLoop`, `szegedySearch_completeLoop`:
  eqs. (7.11)–(7.13) tensor factorizations of $U^{(d)}$, $U^{(o)}$, and $U^{(s)}$.
- `completeLoopSearchCircuit`, `completeLoopSearchIterCircuit`,
  `completeLoop_eq61_fig3_order_ne`, `completeLoopSearchCircuit_eq_szegedySearch`,
  `completeLoopSearchIterCircuit_eq_szegedySearch_pow`: Fig. 3 11-gate search circuit equivalence
  (`(-U^{(d)})` phases cancel on registers 1 and 2).
- `cpRank_completeLoop_iter_le_two`, `cpRank_completeLoop_sublayer_le_two`, `completeLoop_witness`:
  2D invariant subspaces and `cpRank ≤ 2` at every substep and elementary gate layer.

## Source correspondence
- `qwalk.tex`: `\label{sec:qwalk_complete_loop}`,
  eqs. (7.10)–(7.13).

## Formalization Notes
- As in `Grover.lean`, `completeLoopSearchCircuit` orders Fig. 3's $-U^{(d)}$ before $U^{(o)}$ on
  register $1$, matching eq. (7.13) and `szegedySearch_completeLoop`
  (`completeLoop_eq61_fig3_order_ne` records the non-commutativity with eq. 6.1's printed order).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Transition matrix and column stochasticity -/

/-- Transition matrix $P = \frac{1}{N} e e^{\mathrm{T}}$ on `Fin N`. -/
noncomputable def completeLoopTransitionMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (N : ℝ)⁻¹
theorem completeLoopTransitionMat_def (N : ℕ) :
    completeLoopTransitionMat N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := by
  rw [completeLoopTransitionMat]
@[simp, grind =] theorem completeLoopTransitionMat_apply (N : ℕ) (y x : Fin N) :
    completeLoopTransitionMat N y x = (N : ℝ)⁻¹ := by rw [completeLoopTransitionMat_def]; rfl
theorem completeLoopTransitionMat_eq_smul_vecMulVec (N : ℕ) : completeLoopTransitionMat N =
    (N : ℝ)⁻¹ • Matrix.vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) := by
  ext y x; simp [Matrix.vecMulVec_apply]
theorem isColumnStochastic_completeLoopTransitionMat {N : ℕ} [NeZero N] :
    Matrix.IsColStochastic (completeLoopTransitionMat N) := by
  rw [Matrix.isColStochastic_iff]
  refine ⟨fun _ _ ↦ by rw [completeLoopTransitionMat_apply]; positivity, fun _ ↦ ?_⟩
  simp only [completeLoopTransitionMat_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-! ### 2. Uniform vertex ket, edge states, and operator factorizations -/

/-- Uniform vertex superposition $|h\rangle = N^{-1/2} \sum_{x \in \mathrm{Fin}\,N} |x\rangle$. -/
noncomputable def completeLoopUniformKet (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
theorem completeLoopUniformKet_def (N : ℕ) : completeLoopUniformKet N =
    WithLp.toLp 2 fun _ ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by rw [completeLoopUniformKet]
@[simp, grind =] theorem completeLoopUniformKet_apply (N : ℕ) (x : Fin N) :
    (completeLoopUniformKet N).ofLp x = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
  rw [completeLoopUniformKet_def, WithLp.ofLp_toLp]
@[simp] theorem norm_completeLoopUniformKet {N : ℕ} [NeZero N] :
    ‖completeLoopUniformKet N‖ = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq : ‖completeLoopUniformKet N‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [completeLoopUniformKet_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hN.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  nlinarith [norm_nonneg (completeLoopUniformKet N)]
theorem isNormalizedState_completeLoopUniformKet {N : ℕ} [NeZero N] :
    IsNormalizedState (completeLoopUniformKet N) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_self_eq_norm_sq_to_K,
    norm_completeLoopUniformKet]; simp
@[simp] theorem regEquivVertex_uniformSuperposition (n : ℕ) :
    regEquivVertex n (uniformSuperposition n) = completeLoopUniformKet (2 ^ n) := by ext k; simp
@[simp] theorem szegedyPhi_completeLoopTransitionMat (N : ℕ) (x : Fin N) :
    szegedyPhi (completeLoopTransitionMat N) x = completeLoopUniformKet N := by
  ext y; simp [Real.sqrt_inv]
theorem szegedyEdgeState_completeLoopTransitionMat (N : ℕ) (x : Fin N) :
    szegedyEdgeState (completeLoopTransitionMat N) x =
      prodKet (EuclideanSpace.single x 1) (completeLoopUniformKet N) := by
  rw [szegedyEdgeState_def, szegedyPhi_completeLoopTransitionMat]

private lemma edgeProdOp_prodKet {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) (u : EuclideanSpace ℂ V)
    (v : EuclideanSpace ℂ W) : edgeProdOp A B (prodKet u v) = prodKet (A u) (B v) := by
  have hV : u = ∑ x : V, u.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    ext a; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]
  have hW : v = ∑ y : W, v.ofLp y • EuclideanSpace.single y (1 : ℂ) := by
    ext b; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]
  ext ⟨x', y'⟩
  have hr : (A u).ofLp x' * (B v).ofLp y' =
      ∑ x : V, ∑ y : W, (u.ofLp x * (A (EuclideanSpace.single x 1)).ofLp x') *
        (v.ofLp y * (B (EuclideanSpace.single y 1)).ofLp y') := by
    conv_lhs => rw [hV, hW]; simp only [map_sum, map_smul, WithLp.ofLp_sum, PiLp.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [edgeProdOp_apply, prodKet_apply, hr]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [prodKet_apply]; ring
private lemma edgeLin_ext {V W : Type*} [Finite V] [DecidableEq V] [Finite W] [DecidableEq W]
    {F G : EuclideanSpace ℂ (V × W) →ₗ[ℂ] EuclideanSpace ℂ (V × W)}
    (h : ∀ x y, F (prodKet (EuclideanSpace.single x 1) (EuclideanSpace.single y 1)) =
      G (prodKet (EuclideanSpace.single x 1) (EuclideanSpace.single y 1))) : F = G := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine LinearMap.ext fun ψ ↦ ?_
  have hexp : ψ = ∑ p : V × W, ψ.ofLp p •
      prodKet (EuclideanSpace.single p.1 (1 : ℂ)) (EuclideanSpace.single p.2 (1 : ℂ)) := by
    simp_rw [prodKet_single_one, Prod.mk.eta]
    ext q; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]
  conv_lhs => rw [hexp, map_sum]
  conv_rhs => rw [hexp, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, map_smul, h p.1 p.2]
private lemma edgeProdOp_comp_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A₁ A₂ : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B₁ B₂ : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    (edgeProdOp A₁ B₁).comp (edgeProdOp A₂ B₂) = edgeProdOp (A₁.comp A₂) (B₁.comp B₂) :=
  edgeLin_ext fun _ _ ↦ by simp only [LinearMap.comp_apply, edgeProdOp_prodKet]

/-- Diffusion operator $U^{(d)} = I \otimes (2|h\rangle\langle h| - I)$. -/
theorem szegedyDiffuser_completeLoop (N : ℕ) : szegedyDiffuser (completeLoopTransitionMat N) =
    edgeProdOp LinearMap.id ((2 : ℂ) •
      ketBra (completeLoopUniformKet N) (completeLoopUniformKet N) - LinearMap.id) := by
  rw [szegedyDiffuser_eq_sum_prodOp]; simp_rw [szegedyPhi_completeLoopTransitionMat]
  rw [← edgeProdOp_sum_left, sum_ketBra_single]

/-- Oracle operator $U^{(o)} = (I - 2|x^\ast\rangle\langle x^\ast|) \otimes I$. -/
theorem szegedyOracle_completeLoop {V : Type*} [Fintype V] [DecidableEq V] (xStar : V) :
    szegedyOracle xStar = edgeProdOp (LinearMap.id - (2 : ℂ) • ketBra
      (EuclideanSpace.single xStar 1) (EuclideanSpace.single xStar 1)) LinearMap.id :=
  edgeLin_ext fun a b ↦ by
    rw [edgeProdOp_prodKet, LinearMap.id_apply]; ext ⟨c, d⟩
    simp only [szegedyOracle_apply, prodKet_apply, prodKet_single_one, PiLp.ofLp_single,
      Pi.single_apply, Prod.ext_iff, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ketBra_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    by_cases ha : a = xStar
    · subst ha; by_cases hc : c = a <;> by_cases hd : d = b <;> simp [hc, hd]; ring
    · by_cases hc : c = a
      · subst hc; by_cases hd : d = b <;> simp [ha, hd]
      · simp [hc, Ne.symm ha]

/-- Conjugating $I \otimes A$ by `szegedySwap` yields $A \otimes I$. -/
theorem szegedySwap_conj_edgeProdOp_id {V : Type*} [Fintype V] [DecidableEq V]
    (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V) :
    (szegedySwap.toLinearMap.comp (edgeProdOp LinearMap.id A)).comp szegedySwap.toLinearMap =
      edgeProdOp A LinearMap.id :=
  edgeLin_ext fun _ _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, szegedySwap_prodKet, edgeProdOp_prodKet,
      LinearMap.id_apply]

/-- Search operator $U^{(s)} = ((I - 2|x^\ast\rangle\langle x^\ast|)(2|h\rangle\langle h| - I))
\otimes (2|h\rangle\langle h| - I)$. -/
theorem szegedySearch_completeLoop (N : ℕ) (xStar : Fin N) :
    szegedySearch (completeLoopTransitionMat N) xStar = edgeProdOp
      (((LinearMap.id : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) -
        (2 : ℂ) • ketBra (EuclideanSpace.single xStar 1) (EuclideanSpace.single xStar 1)).comp
        ((2 : ℂ) • ketBra (completeLoopUniformKet N) (completeLoopUniformKet N) - LinearMap.id))
      ((2 : ℂ) • ketBra (completeLoopUniformKet N) (completeLoopUniformKet N) -
        LinearMap.id) := by
  let D : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    (2 : ℂ) • ketBra (completeLoopUniformKet N) (completeLoopUniformKet N) - LinearMap.id
  have hww : (szegedyWalk (completeLoopTransitionMat N)).comp
      (szegedyWalk (completeLoopTransitionMat N)) = edgeProdOp D D := by
    rw [szegedyWalk_def, szegedyDiffuser_completeLoop]; rw [← LinearMap.comp_assoc,
      szegedySwap_conj_edgeProdOp_id, edgeProdOp_comp_eq, LinearMap.comp_id, LinearMap.id_comp]
  rw [szegedySearch_def, szegedyOracle_completeLoop, hww, edgeProdOp_comp_eq, LinearMap.id_comp]

/-! ### 3. Two-register embedding, initial state, lifting maps, and 11-sublayer circuit -/

/-- Two-register tensor product $|u\rangle \otimes |v\rangle \in \mathrm{QubitSpace}(n + n)$. -/
noncomputable def twoRegProd {n : ℕ} (u v : QubitSpace n) : QubitSpace (n + n) :=
  (twoRegEquivEdge n).symm (prodKet (regEquivVertex n u) (regEquivVertex n v))
theorem twoRegProd_def {n : ℕ} (u v : QubitSpace n) : twoRegProd u v =
    (twoRegEquivEdge n).symm (prodKet (regEquivVertex n u) (regEquivVertex n v)) := by
  rw [twoRegProd]
@[simp] theorem twoRegEquivEdge_twoRegProd {n : ℕ} (u v : QubitSpace n) :
    twoRegEquivEdge n (twoRegProd u v) = prodKet (regEquivVertex n u) (regEquivVertex n v) := by
  rw [twoRegProd_def, LinearIsometryEquiv.apply_symm_apply]
@[simp, grind =] theorem twoRegProd_apply {n : ℕ} (u v : QubitSpace n) (x : Fin (n + n) → Bool) :
    (twoRegProd u v).ofLp x =
      u.ofLp (fun i ↦ x (Fin.castAdd n i)) * v.ofLp (fun j ↦ x (Fin.natAdd n j)) := by
  rw [twoRegProd_def, twoRegEquivEdge_symm_apply, prodKet_apply, regEquivVertex_apply,
    regEquivVertex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
@[simp] theorem twoRegProd_pureQubitState (n : ℕ) (a b : Fin n → Bool → ℂ) :
    twoRegProd (pureQubitState a) (pureQubitState b) = pureQubitState (Fin.append a b) := by
  rw [twoRegProd_def, twoRegEquivEdge_symm_prodKet_pureQubitState]
private lemma fin_add_cases {n : ℕ} {P : Fin (n + n) → Prop}
    (h1 : ∀ i, P (Fin.castAdd n i)) (h2 : ∀ j, P (Fin.natAdd n j)) (z : Fin (n + n)) : P z :=
  if hz : z.1 < n then (Fin.ext rfl : z = Fin.castAdd n ⟨z.1, hz⟩) ▸ h1 _
  else (Fin.ext (by simp; omega) : z = Fin.natAdd n ⟨z.1 - n, by omega⟩) ▸ h2 _
private lemma qubitBasisVec_append {n : ℕ} (a b : Fin n → Bool) :
    (fun i : Fin (n + n) ↦ qubitBasisVec (Fin.append a b i)) =
      Fin.append (fun i ↦ qubitBasisVec (a i)) (fun j ↦ qubitBasisVec (b j)) :=
  funext <| fin_add_cases (fun _ ↦ by rw [Fin.append_left, Fin.append_left])
    (fun _ ↦ by rw [Fin.append_right, Fin.append_right])
theorem twoRegProd_ket (n : ℕ) (x y : Fin n → Bool) :
    twoRegProd (ket x) (ket y) = ket (Fin.append x y) := by
  rw [ket_eq_pureQubitState, ket_eq_pureQubitState, twoRegProd_pureQubitState,
    ket_eq_pureQubitState]; exact congr_arg pureQubitState (qubitBasisVec_append x y).symm
theorem twoRegProd_add_left {n : ℕ} (u₁ u₂ v : QubitSpace n) :
    twoRegProd (u₁ + u₂) v = twoRegProd u₁ v + twoRegProd u₂ v := by ext x; simp [add_mul]
theorem twoRegProd_sub_left {n : ℕ} (u₁ u₂ v : QubitSpace n) :
    twoRegProd (u₁ - u₂) v = twoRegProd u₁ v - twoRegProd u₂ v := by ext x; simp [sub_mul]
private lemma twoRegProd_sub_right {n : ℕ} (u v₁ v₂ : QubitSpace n) :
    twoRegProd u (v₁ - v₂) = twoRegProd u v₁ - twoRegProd u v₂ := by ext x; simp [mul_sub]
theorem twoRegProd_smul_left {n : ℕ} (c : ℂ) (u v : QubitSpace n) :
    twoRegProd (c • u) v = c • twoRegProd u v := by ext x; simp [mul_assoc]
theorem twoRegProd_smul_right {n : ℕ} (c : ℂ) (u v : QubitSpace n) :
    twoRegProd u (c • v) = c • twoRegProd u v := by ext x; simp; ring
theorem cpRank_twoRegProd_le {n : ℕ} [NeZero n] (u v : QubitSpace n) :
    cpRank (twoRegProd u v) ≤ cpRank u * cpRank v := by
  rw [twoRegProd_def]
  simpa using cpRank_twoRegEquivEdge_symm_prodKet_le (regEquivVertex n u) (regEquivVertex n v)
theorem cpRank_twoRegProd_le_one {n : ℕ} [NeZero n] {u v : QubitSpace n}
    (hu : cpRank u ≤ 1) (hv : cpRank v ≤ 1) : cpRank (twoRegProd u v) ≤ 1 :=
  (cpRank_twoRegProd_le u v).trans (by nlinarith)

/-- Initial rank-1 state $|h\rangle \otimes |h\rangle \in \mathrm{QubitSpace}(n + n)$. -/
noncomputable def completeLoopInitState (n : ℕ) : QubitSpace (n + n) :=
  (twoRegEquivEdge n).symm
    (prodKet (completeLoopUniformKet (2 ^ n)) (completeLoopUniformKet (2 ^ n)))
theorem completeLoopInitState_def (n : ℕ) : completeLoopInitState n = (twoRegEquivEdge n).symm
    (prodKet (completeLoopUniformKet (2 ^ n)) (completeLoopUniformKet (2 ^ n))) := by
  rw [completeLoopInitState]
theorem completeLoopInitState_eq_twoRegProd (n : ℕ) :
    completeLoopInitState n = twoRegProd (uniformSuperposition n) (uniformSuperposition n) := by
  rw [completeLoopInitState_def, twoRegProd_def, regEquivVertex_uniformSuperposition]
@[simp, grind =] theorem completeLoopInitState_apply (n : ℕ) (x : Fin (n + n) → Bool) :
    (completeLoopInitState n).ofLp x = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [completeLoopInitState_eq_twoRegProd, twoRegProd_apply, uniformSuperposition_apply,
    uniformSuperposition_apply, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]
theorem completeLoopInitState_eq_sum_edgeState (n : ℕ) :
    completeLoopInitState n = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) •
      ∑ x : Fin (2 ^ n), (twoRegEquivEdge n).symm
        (szegedyEdgeState (completeLoopTransitionMat (2 ^ n)) x) := by
  apply (twoRegEquivEdge n).injective
  rw [completeLoopInitState_def, LinearIsometryEquiv.apply_symm_apply, map_smul, map_sum]
  simp_rw [LinearIsometryEquiv.apply_symm_apply, szegedyEdgeState_completeLoopTransitionMat]
  ext ⟨u, v⟩; simp [Finset.sum_ite_eq]
theorem completeLoopInitState_eq_pureQubitState (n : ℕ) : completeLoopInitState n =
    pureQubitState (Fin.append (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
      (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)) := by
  rw [completeLoopInitState_eq_twoRegProd, uniformSuperposition_def, twoRegProd_pureQubitState]
theorem isNormalizedState_completeLoopInitState (n : ℕ) :
    IsNormalizedState (completeLoopInitState n) := by
  rw [completeLoopInitState_def, LinearIsometryEquiv.isNormalizedState_iff,
    isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_prodKet,
    (isNormalizedState_completeLoopUniformKet (N := 2 ^ n)).inner_self_eq_one, mul_one]
theorem cpRank_completeLoopInitState_eq_one (n : ℕ) [NeZero n] :
    cpRank (completeLoopInitState n) = 1 := by
  have _ : NeZero (n + n) := ⟨by have := NeZero.pos n; omega⟩
  have hle : cpRank (completeLoopInitState n) ≤ 1 := by
    rw [completeLoopInitState_eq_twoRegProd]
    exact cpRank_twoRegProd_le_one (by rw [cpRank_uniformSuperposition])
      (by rw [cpRank_uniformSuperposition])
  have hne : completeLoopInitState n ≠ 0 := fun h ↦ by
    have := (isNormalizedState_completeLoopInitState n).inner_self_eq_one (𝕜 := ℂ)
    simp [h] at this
  have hpos : cpRank (completeLoopInitState n) ≠ 0 := mt cpRank_eq_zero_iff.mp hne; omega

private noncomputable def twoRegOp {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (n + n) →ₗ[ℂ] QubitSpace (n + n) :=
  (twoRegEquivEdge n).symm.toLinearMap.comp ((edgeProdOp
    ((regEquivVertex n).toLinearMap.comp (A.comp (regEquivVertex n).symm.toLinearMap))
    ((regEquivVertex n).toLinearMap.comp (B.comp (regEquivVertex n).symm.toLinearMap))).comp
    (twoRegEquivEdge n).toLinearMap)
private lemma twoRegOp_twoRegProd {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (u v : QubitSpace n) : twoRegOp A B (twoRegProd u v) = twoRegProd (A u) (B v) := by
  change (twoRegEquivEdge n).symm (edgeProdOp _ _ (twoRegEquivEdge n (twoRegProd u v))) = _
  rw [twoRegEquivEdge_twoRegProd, edgeProdOp_prodKet]; simp; rfl
private lemma linearMap_eq_of_twoRegProd_ket {n : ℕ}
    (F G : QubitSpace (n + n) →ₗ[ℂ] QubitSpace (n + n))
    (h : ∀ a b : Fin n → Bool,
      F (twoRegProd (ket a) (ket b)) = G (twoRegProd (ket a) (ket b))) : F = G := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hexp : ψ = ∑ y : Fin (n + n) → Bool, ψ.ofLp y • ket y := by ext z; simp [WithLp.ofLp_sum]
  rw [hexp, map_sum, map_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [map_smul, map_smul, show ket y = twoRegProd (ket fun i ↦ y (Fin.castAdd n i))
      (ket fun j ↦ y (Fin.natAdd n j)) by rw [twoRegProd_ket, Fin.append_castAdd_natAdd], h]
private lemma equiv_eq_of_twoRegProd_ket {n : ℕ}
    (F G : QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n))
    (h : ∀ a b : Fin n → Bool,
      F (twoRegProd (ket a) (ket b)) = G (twoRegProd (ket a) (ket b))) : F = G :=
  LinearIsometryEquiv.ext fun ψ ↦
    LinearMap.congr_fun (linearMap_eq_of_twoRegProd_ket F.toLinearMap G.toLinearMap h) ψ
private noncomputable def twoRegLiftEquiv {n : ℕ} (A B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) :=
  LinearEquiv.isometryOfInner (LinearEquiv.ofLinearMap (twoRegOp A.toLinearMap B.toLinearMap)
    (twoRegOp A.symm.toLinearMap B.symm.toLinearMap)
    (linearMap_eq_of_twoRegProd_ket _ _ fun _ _ ↦ by simp [twoRegOp_twoRegProd])
    (linearMap_eq_of_twoRegProd_ket _ _ fun _ _ ↦ by simp [twoRegOp_twoRegProd]))
    fun ψ φ ↦ by
      change ⟪twoRegOp A.toLinearMap B.toLinearMap ψ,
        twoRegOp A.toLinearMap B.toLinearMap φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
      have hexp : ∀ χ : QubitSpace (n + n), χ = ∑ y : Fin (n + n) → Bool, χ.ofLp y •
          twoRegProd (ket fun i ↦ y (Fin.castAdd n i)) (ket fun j ↦ y (Fin.natAdd n j)) :=
        fun χ ↦ by
          simp_rw [twoRegProd_ket, Fin.append_castAdd_natAdd]; ext z; simp [WithLp.ofLp_sum]
      conv_lhs => rw [hexp ψ, hexp φ, map_sum, map_sum, sum_inner]
      conv_rhs => rw [hexp ψ, hexp φ, sum_inner]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, twoRegOp_twoRegProd,
        twoRegProd_def, (twoRegEquivEdge n).symm.inner_map_map, inner_prodKet,
        (regEquivVertex n).inner_map_map]
      simp [A.inner_map_map, B.inner_map_map]

/-- Lift a unitary `U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n` to register 1. -/
noncomputable def liftReg1Equiv {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) := twoRegLiftEquiv U (.refl ℂ (QubitSpace n))
/-- Lift a unitary `U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n` to register 2. -/
noncomputable def liftReg2Equiv {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) := twoRegLiftEquiv (.refl ℂ (QubitSpace n)) U
@[simp] theorem liftReg1Equiv_twoRegProd {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (u v : QubitSpace n) : liftReg1Equiv U (twoRegProd u v) = twoRegProd (U u) v :=
  twoRegOp_twoRegProd U.toLinearMap LinearMap.id u v
@[simp] theorem liftReg2Equiv_twoRegProd {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (u v : QubitSpace n) : liftReg2Equiv U (twoRegProd u v) = twoRegProd u (U v) :=
  twoRegOp_twoRegProd LinearMap.id U.toLinearMap u v

/-- Bundled `LinearIsometryEquiv` for `multiControlledGate` on `QubitSpace n`. -/
noncomputable def completeLoopMultiCtrlUnitary {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner (LinearEquiv.ofLinearMap (multiControlledGate ctrls t U)
    (multiControlledGate ctrls t Uᴴ)
    (LinearMap.ext fun ψ ↦ by
      change multiControlledGate ctrls t U (multiControlledGate ctrls t Uᴴ ψ) = ψ
      rw [multiControlledGate_comp_same ctrls t ht, mul_eq_one_comm.mpr hU,
        multiControlledGate_one]; rfl)
    (LinearMap.ext fun ψ ↦ by
      change multiControlledGate ctrls t Uᴴ (multiControlledGate ctrls t U ψ) = ψ
      rw [multiControlledGate_comp_same ctrls t ht, hU, multiControlledGate_one]; rfl))
    (inner_multiControlledGate_of_unitary ctrls t ht hU)
@[simp] theorem completeLoopMultiCtrlUnitary_apply {n : ℕ} (ctrls : List (Fin n × Bool))
    (t : Fin n) (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (ψ : QubitSpace n) :
    completeLoopMultiCtrlUnitary ctrls t ht U hU ψ = multiControlledGate ctrls t U ψ := by
  rw [completeLoopMultiCtrlUnitary]; rfl

private lemma update_append_castAdd {α : Type*} {n : ℕ} (x y : Fin n → α) (q : Fin n) (v : α) :
    Function.update (Fin.append x y) (Fin.castAdd n q) v =
      Fin.append (Function.update x q v) y :=
  funext <| fin_add_cases
    (fun _ ↦ by simp only [Function.update_apply, Fin.castAdd_inj, Fin.append_left])
    (fun _ ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Fin.append_right, Fin.append_right])
private lemma update_append_natAdd {α : Type*} {n : ℕ} (x y : Fin n → α) (q : Fin n) (v : α) :
    Function.update (Fin.append x y) (Fin.natAdd n q) v =
      Fin.append x (Function.update y q v) :=
  funext <| fin_add_cases
    (fun _ ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Fin.append_left, Fin.append_left])
    (fun _ ↦ by simp only [Function.update_apply, Fin.natAdd_inj, Fin.append_right])
private lemma append_eq_append_iff {α : Type*} {n : ℕ} (u₁ u₂ v₁ v₂ : Fin n → α) :
    Fin.append u₁ u₂ = Fin.append v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congr_fun h (Fin.castAdd n i),
    funext fun j ↦ by
      have hj := congr_fun h (Fin.natAdd n j); rwa [Fin.append_right, Fin.append_right] at hj⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

theorem liftReg1Equiv_singleQubitUnitary {n : ℕ} (q : Fin n) (M : Matrix Bool Bool ℂ)
    (hM : Mᴴ * M = 1) :
    liftReg1Equiv (singleQubitUnitary q M hM) = singleQubitUnitary (Fin.castAdd n q) M hM :=
  equiv_eq_of_twoRegProd_ket _ _ fun _ _ ↦ by
    rw [liftReg1Equiv_twoRegProd, singleQubitUnitary_apply, singleQubitUnitary_apply,
      twoRegProd_ket, ket_eq_pureQubitState, ket_eq_pureQubitState, ket_eq_pureQubitState,
      singleQubitGate_pureQubitState, singleQubitGate_pureQubitState, twoRegProd_pureQubitState,
      Fin.append_left, qubitBasisVec_append, update_append_castAdd]
theorem liftReg2Equiv_singleQubitUnitary {n : ℕ} (q : Fin n) (M : Matrix Bool Bool ℂ)
    (hM : Mᴴ * M = 1) :
    liftReg2Equiv (singleQubitUnitary q M hM) = singleQubitUnitary (Fin.natAdd n q) M hM :=
  equiv_eq_of_twoRegProd_ket _ _ fun _ _ ↦ by
    rw [liftReg2Equiv_twoRegProd, singleQubitUnitary_apply, singleQubitUnitary_apply,
      twoRegProd_ket, ket_eq_pureQubitState, ket_eq_pureQubitState, ket_eq_pureQubitState,
      singleQubitGate_pureQubitState, singleQubitGate_pureQubitState, twoRegProd_pureQubitState,
      Fin.append_right, qubitBasisVec_append, update_append_natAdd]
theorem liftReg1Equiv_multiControlled {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t)
    {ht1 : ∀ cb ∈ ctrls.map fun cb ↦ (Fin.castAdd n cb.1, cb.2), cb.1 ≠ Fin.castAdd n t}
    (M : Matrix Bool Bool ℂ) (hM : Mᴴ * M = 1) :
    liftReg1Equiv (completeLoopMultiCtrlUnitary ctrls t ht M hM) =
      completeLoopMultiCtrlUnitary (ctrls.map fun cb ↦ (Fin.castAdd n cb.1, cb.2))
        (Fin.castAdd n t) ht1 M hM :=
  equiv_eq_of_twoRegProd_ket _ _ fun _ b ↦ by
    ext z; simp only [liftReg1Equiv_twoRegProd, completeLoopMultiCtrlUnitary_apply]
    conv_rhs => rw [twoRegProd_ket, ← Fin.append_castAdd_natAdd (f := z)]
    rw [twoRegProd_apply]
    simp only [Fin.append_left, List.all_map, Function.comp_def, multiControlledGate_apply,
      Fintype.sum_bool, ket_apply, update_append_castAdd, append_eq_append_iff]
    by_cases hb : (fun j ↦ z (Fin.natAdd n j)) = b <;>
      simp only [hb, ↓reduceIte, mul_one, mul_zero, and_true, and_false, add_zero, ite_self]
theorem liftReg2Equiv_multiControlled {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t)
    {ht2 : ∀ cb ∈ ctrls.map fun cb ↦ (Fin.natAdd n cb.1, cb.2), cb.1 ≠ Fin.natAdd n t}
    (M : Matrix Bool Bool ℂ) (hM : Mᴴ * M = 1) :
    liftReg2Equiv (completeLoopMultiCtrlUnitary ctrls t ht M hM) =
      completeLoopMultiCtrlUnitary (ctrls.map fun cb ↦ (Fin.natAdd n cb.1, cb.2))
        (Fin.natAdd n t) ht2 M hM :=
  equiv_eq_of_twoRegProd_ket _ _ fun a _ ↦ by
    ext z; simp only [liftReg2Equiv_twoRegProd, completeLoopMultiCtrlUnitary_apply]
    conv_rhs => rw [twoRegProd_ket, ← Fin.append_castAdd_natAdd (f := z)]
    rw [twoRegProd_apply]
    simp only [Fin.append_right, List.all_map, Function.comp_def, multiControlledGate_apply,
      Fintype.sum_bool, ket_apply, update_append_natAdd, append_eq_append_iff]
    by_cases ha : (fun i ↦ z (Fin.castAdd n i)) = a <;>
      simp only [ha, ↓reduceIte, one_mul, zero_mul, mul_zero, true_and, false_and, add_zero,
        ite_self]

theorem groverDiffuser_conj_regEquivVertex (n : ℕ) :
    (regEquivVertex n).toLinearMap.comp
        ((groverDiffuser n).toLinearMap.comp (regEquivVertex n).symm.toLinearMap) =
      (2 : ℂ) • ketBra (completeLoopUniformKet (2 ^ n)) (completeLoopUniformKet (2 ^ n)) -
        LinearMap.id := by
  refine LinearMap.ext fun φ ↦ ?_
  have hin : ⟪uniformSuperposition n, (regEquivVertex n).symm φ⟫_ℂ =
      ⟪completeLoopUniformKet (2 ^ n), φ⟫_ℂ := by
    rw [← (regEquivVertex n).inner_map_map, regEquivVertex_uniformSuperposition,
      LinearIsometryEquiv.apply_symm_apply]
  change regEquivVertex n (groverDiffuser n ((regEquivVertex n).symm φ)) = _
  rw [groverDiffuser_apply, map_sub, map_smul, regEquivVertex_uniformSuperposition,
    LinearIsometryEquiv.apply_symm_apply, hin]; simp [ketBra_apply, smul_smul]
theorem groverOracle_conj_regEquivVertex (n : ℕ) (xStar : Fin n → Bool) :
    (regEquivVertex n).toLinearMap.comp
        ((groverOracle {xStar}).toLinearMap.comp (regEquivVertex n).symm.toLinearMap) =
      LinearMap.id - (2 : ℂ) • ketBra (EuclideanSpace.single (bitVecEquivFin n xStar) (1 : ℂ))
        (EuclideanSpace.single (bitVecEquivFin n xStar) (1 : ℂ)) := by
  refine LinearMap.ext fun φ ↦ ?_; ext k
  change (regEquivVertex n (groverOracle {xStar} ((regEquivVertex n).symm φ))).ofLp k = _
  rw [regEquivVertex_apply, groverOracle_apply]
  simp only [Finset.mem_singleton, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    ketBra_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.ofLp_single, Pi.single_apply, regEquivVertex_symm_apply,
    Equiv.apply_symm_apply]
  by_cases hk : k = bitVecEquivFin n xStar
  · subst hk; simp; ring
  · simp [hk, show (bitVecEquivFin n).symm k ≠ xStar from
      fun h ↦ hk ((bitVecEquivFin n).symm_apply_eq.mp h)]

theorem szegedySearch_completeLoop_twoRegProd (n : ℕ) (xStar : Fin n → Bool)
    (u v : QubitSpace n) :
    (twoRegEquivEdge n).symm (szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar) (twoRegEquivEdge n (twoRegProd u v))) =
      twoRegProd (groverOracle {xStar} (groverDiffuser n u)) (groverDiffuser n v) := by
  rw [szegedySearch_completeLoop, twoRegEquivEdge_twoRegProd, edgeProdOp_prodKet,
    LinearMap.comp_apply, ← groverDiffuser_conj_regEquivVertex n,
    ← groverOracle_conj_regEquivVertex n xStar]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]; rfl

/-- Under `twoRegEquivEdge n`, `szegedySearch (completeLoopTransitionMat (2 ^ n))` equals
$(U^{(o)}_{\mathrm{Grov}} U^{(d)}_{\mathrm{Grov}}) \otimes U^{(d)}_{\mathrm{Grov}}$. -/
theorem szegedySearch_completeLoop_eq_twoReg (n : ℕ) (xStar : Fin n → Bool)
    (ψ : QubitSpace (n + n)) :
    (twoRegEquivEdge n).symm (szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar) (twoRegEquivEdge n ψ)) =
      liftReg1Equiv ((groverDiffuser n).trans (groverOracle {xStar}))
        (liftReg2Equiv (groverDiffuser n) ψ) :=
  LinearMap.congr_fun (linearMap_eq_of_twoRegProd_ket
    ((twoRegEquivEdge n).symm.toLinearMap.comp
      ((szegedySearch (completeLoopTransitionMat (2 ^ n)) (bitVecEquivFin n xStar)).comp
        (twoRegEquivEdge n).toLinearMap))
    ((liftReg1Equiv ((groverDiffuser n).trans (groverOracle {xStar}))).toLinearMap.comp
      (liftReg2Equiv (groverDiffuser n)).toLinearMap) fun a b ↦ by
    change (twoRegEquivEdge n).symm (szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar) (twoRegEquivEdge n (twoRegProd (ket a) (ket b)))) =
      liftReg1Equiv ((groverDiffuser n).trans (groverOracle {xStar}))
        (liftReg2Equiv (groverDiffuser n) (twoRegProd (ket a) (ket b)))
    rw [szegedySearch_completeLoop_twoRegProd, liftReg2Equiv_twoRegProd,
      liftReg1Equiv_twoRegProd, LinearIsometryEquiv.trans_apply]) ψ

/-- On $n = 2$ qubits, `szegedySearch` differs from `groverIter {xStar}` on register 1. -/
theorem completeLoop_eq61_fig3_order_ne :
    let xStar : Fin 2 → Bool := fun _ ↦ false
    (twoRegEquivEdge 2).symm (szegedySearch (completeLoopTransitionMat (2 ^ 2))
      (bitVecEquivFin 2 xStar) (twoRegEquivEdge 2 (completeLoopInitState 2))) ≠
      liftReg1Equiv (groverIter {xStar})
        (liftReg2Equiv (groverDiffuser 2) (completeLoopInitState 2)) := by
  intro xStar h
  rw [completeLoopInitState_eq_twoRegProd, szegedySearch_completeLoop_twoRegProd,
    liftReg2Equiv_twoRegProd, liftReg1Equiv_twoRegProd] at h
  have hreg2 : ((groverDiffuser 2) (uniformSuperposition 2)).ofLp xStar ≠ 0 := by
    rw [show groverDiffuser 2 (uniformSuperposition 2) = uniformSuperposition 2 by
      rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_self], uniformSuperposition_apply]; simp
  apply grover_eq61_order_ne_eq67.2; ext x
  have hx := congr_arg (fun ψ : QubitSpace (2 + 2) ↦
    (twoRegEquivEdge 2 ψ).ofLp (bitVecEquivFin 2 x, bitVecEquivFin 2 xStar)) h
  simp only [twoRegEquivEdge_twoRegProd, prodKet_apply, regEquivVertex_apply,
    Equiv.symm_apply_apply] at hx
  exact mul_right_cancel₀ hreg2 hx

private lemma conjTranspose_pauliX_self : pauliXComplexMatᴴ * pauliXComplexMat = 1 := by
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
private lemma conjTranspose_pauliZ_self : pauliZComplexMatᴴ * pauliZComplexMat = 1 := by
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
private def lastWire (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
private def prefixWire (n : ℕ) (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
private def prefixCtrls (n : ℕ) (f : Fin n → Bool) : List (Fin n × Bool) :=
  (List.finRange (n - 1)).map fun i ↦ (prefixWire n i, f (prefixWire n i))
private lemma prefixCtrls_ne (n : ℕ) [NeZero n] (f : Fin n → Bool) :
    ∀ cb ∈ prefixCtrls n f, cb.1 ≠ lastWire n := by
  intro _ h; simp only [prefixCtrls, List.mem_map, List.mem_finRange, true_and] at h
  obtain ⟨i, rfl⟩ := h; intro e; have := congr_arg Fin.val e
  dsimp [prefixWire, lastWire] at this; omega
private lemma map_inj_ne {n : ℕ} {l : List (Fin n × Bool)} {t : Fin n}
    (ht : ∀ cb ∈ l, cb.1 ≠ t) {ι : Fin n → Fin (n + n)} (hι : Function.Injective ι) :
    ∀ cb ∈ l.map fun p ↦ (ι p.1, p.2), cb.1 ≠ ι t := by
  intro _ hcb h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcb; exact ht p hp (hι h)
private def oracleTargetMat (n : ℕ) [NeZero n] (xStar : Fin n → Bool) : Matrix Bool Bool ℂ :=
  if xStar (lastWire n) then pauliZComplexMat
  else pauliXComplexMat * pauliZComplexMat * pauliXComplexMat
private lemma oracleTargetMat_unitary (n : ℕ) [NeZero n] (xStar : Fin n → Bool) :
    (oracleTargetMat n xStar)ᴴ * oracleTargetMat n xStar = 1 :=
  (basisPhaseFlip_eq_multiControlledGate xStar).2.1
private noncomputable def negDiffuserCircuit (n : ℕ) [NeZero n] :
    List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  [ hadamardAll n, singleQubitUnitary (lastWire n) pauliXComplexMat conjTranspose_pauliX_self,
    completeLoopMultiCtrlUnitary (prefixCtrls n (fun _ ↦ false)) (lastWire n)
      (prefixCtrls_ne n _) pauliZComplexMat conjTranspose_pauliZ_self,
    singleQubitUnitary (lastWire n) pauliXComplexMat conjTranspose_pauliX_self, hadamardAll n ]
private noncomputable def reg1OracleGate (n : ℕ) [NeZero n] (xStar : Fin n → Bool) :
    QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) :=
  completeLoopMultiCtrlUnitary ((prefixCtrls n xStar).map fun p ↦ (Fin.castAdd n p.1, p.2))
    (Fin.castAdd n (lastWire n))
    (map_inj_ne (prefixCtrls_ne n xStar) fun _ _ ↦ Fin.castAdd_inj.mp)
    (oracleTargetMat n xStar) (oracleTargetMat_unitary n xStar)

/-- Eleven-sublayer elementary gate circuit implementing `+szegedySearch`. -/
noncomputable def completeLoopSearchCircuit (n : ℕ) [NeZero n] (xStar : Fin n → Bool) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  let x1 := singleQubitUnitary (Fin.castAdd n (lastWire n)) pauliXComplexMat
    conjTranspose_pauliX_self
  let x2 := singleQubitUnitary (Fin.natAdd n (lastWire n)) pauliXComplexMat
    conjTranspose_pauliX_self
  let c0 := prefixCtrls n (fun _ ↦ false); let hc0 := prefixCtrls_ne n (fun _ ↦ false)
  let mcz1 := completeLoopMultiCtrlUnitary (c0.map fun p ↦ (Fin.castAdd n p.1, p.2))
    (Fin.castAdd n (lastWire n)) (map_inj_ne hc0 fun _ _ ↦ Fin.castAdd_inj.mp)
    pauliZComplexMat conjTranspose_pauliZ_self
  let mcz2 := completeLoopMultiCtrlUnitary (c0.map fun p ↦ (Fin.natAdd n p.1, p.2))
    (Fin.natAdd n (lastWire n))
    (map_inj_ne hc0 fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    pauliZComplexMat conjTranspose_pauliZ_self
  [ liftReg2Equiv (hadamardAll n), x2, mcz2, x2, liftReg2Equiv (hadamardAll n),
    liftReg1Equiv (hadamardAll n), x1, mcz1, x1, liftReg1Equiv (hadamardAll n),
    reg1OracleGate n xStar ]
@[simp] theorem completeLoopSearchCircuit_length (n : ℕ) [NeZero n] (xStar : Fin n → Bool) :
    (completeLoopSearchCircuit n xStar).length = 11 := by simp [completeLoopSearchCircuit]

private lemma completeLoopSearchCircuit_eq_map (n : ℕ) [NeZero n] (xStar : Fin n → Bool) :
    completeLoopSearchCircuit n xStar = (negDiffuserCircuit n).map liftReg2Equiv ++
      (negDiffuserCircuit n).map liftReg1Equiv ++ [reg1OracleGate n xStar] := by
  simp only [completeLoopSearchCircuit, negDiffuserCircuit, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, liftReg1Equiv_singleQubitUnitary,
    liftReg2Equiv_singleQubitUnitary]
  rw [← liftReg1Equiv_multiControlled (prefixCtrls n _) (lastWire n) (prefixCtrls_ne n _)
      pauliZComplexMat conjTranspose_pauliZ_self,
    ← liftReg2Equiv_multiControlled (prefixCtrls n _) (lastWire n) (prefixCtrls_ne n _)
      pauliZComplexMat conjTranspose_pauliZ_self]
private lemma circuitUnitaryPrefix_map_congr {m k : ℕ}
    (L : List (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m))
    (φ : (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m) → (QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k))
    (P : QubitSpace m → QubitSpace k) (hφ : ∀ U x, φ U (P x) = P (U x)) :
    ∀ {r : ℕ}, r ≤ L.length → ∀ x,
      circuitUnitaryPrefix (L.map φ) r (P x) = P (circuitUnitaryPrefix L r x)
  | 0, _, _ => by simp
  | r + 1, hr, x => by
    rw [circuitUnitaryPrefix_succ _ (by simpa using hr), circuitUnitaryPrefix_succ L hr,
      List.getElem_map, circuitUnitaryPrefix_map_congr L φ P hφ (Nat.le_of_succ_le hr), hφ]
private lemma negDiffuserCircuit_prefix5 {n : ℕ} [NeZero n] (ψ : QubitSpace n) :
    circuitUnitaryPrefix (negDiffuserCircuit n) 5 ψ = -groverDiffuser n ψ := by
  let L := negDiffuserCircuit n
  iterate 5 rw [circuitUnitaryPrefix_succ L (by rw [show L.length = 5 from rfl]; omega)]
  simp only [L, negDiffuserCircuit, circuitUnitaryPrefix_zero, List.getElem_cons_succ,
    List.getElem_cons_zero, LinearIsometryEquiv.coe_refl, id_eq, singleQubitUnitary_apply,
    completeLoopMultiCtrlUnitary_apply]; exact fig3_neg_groverDiffuser n ψ
private lemma reg1OracleGate_twoRegProd {n : ℕ} [NeZero n] (xStar : Fin n → Bool)
    (u v : QubitSpace n) :
    reg1OracleGate n xStar (twoRegProd u v) = twoRegProd (groverOracle {xStar} u) v := by
  have h : multiControlledGate (prefixCtrls n xStar) (lastWire n) (oracleTargetMat n xStar) u =
      groverOracle {xStar} u := by
    rw [show groverOracle {xStar} u = basisPhaseFlip xStar u by
      ext y; simp [basisPhaseFlip_ofLp, groverOracle_apply]]
    exact (LinearMap.congr_fun (basisPhaseFlip_eq_multiControlledGate xStar).2.2 u).symm
  rw [reg1OracleGate, ← liftReg1Equiv_multiControlled (prefixCtrls n xStar) (lastWire n)
      (prefixCtrls_ne n xStar) (oracleTargetMat n xStar) (oracleTargetMat_unitary n xStar),
    liftReg1Equiv_twoRegProd, completeLoopMultiCtrlUnitary_apply, h]
private lemma completeLoopSearchCircuit_twoRegProd (n : ℕ) [NeZero n] (xStar : Fin n → Bool)
    (u v : QubitSpace n) :
    circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11 (twoRegProd u v) =
      twoRegProd (groverOracle {xStar} (groverDiffuser n u)) (groverDiffuser n v) := by
  rw [completeLoopSearchCircuit_eq_map]
  set L2 := (negDiffuserCircuit n).map liftReg2Equiv
  set L1 := (negDiffuserCircuit n).map liftReg1Equiv
  have hN : (negDiffuserCircuit n).length = 5 := rfl
  have h2 : L2.length = 5 := by simp [L2, hN]
  have h12 : (L2 ++ L1).length = 10 := by simp [L2, L1, hN]
  rw [show (11 : ℕ) = (L2 ++ L1).length + 1 by omega, circuitUnitaryPrefix_append_add, h12,
    show (10 : ℕ) = L2.length + 5 by omega, circuitUnitaryPrefix_append_add, h2,
    circuitUnitaryPrefix_map_congr _ liftReg2Equiv (twoRegProd u) (fun U x ↦ by simp)
      (by rw [hN]),
    circuitUnitaryPrefix_map_congr _ liftReg1Equiv (fun x ↦ twoRegProd x _) (fun U x ↦ by simp)
      (by rw [hN]),
    negDiffuserCircuit_prefix5, negDiffuserCircuit_prefix5,
    circuitUnitaryPrefix_succ [reg1OracleGate n xStar] (by simp)]
  simp only [circuitUnitaryPrefix_zero, List.getElem_cons_zero, LinearIsometryEquiv.coe_refl,
    id_eq]
  rw [← neg_one_smul ℂ (groverDiffuser n v), twoRegProd_smul_right, map_smul,
    reg1OracleGate_twoRegProd, map_neg,
    ← neg_one_smul ℂ (groverOracle {xStar} (groverDiffuser n u)),
    twoRegProd_smul_left, smul_smul]; norm_num
theorem completeLoopSearchCircuit_eq_szegedySearch (n : ℕ) [NeZero n] (xStar : Fin n → Bool)
    (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n (circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11 ψ) =
      szegedySearch (completeLoopTransitionMat (2 ^ n)) (bitVecEquivFin n xStar)
        (twoRegEquivEdge n ψ) := by
  apply (twoRegEquivEdge n).symm.injective; rw [LinearIsometryEquiv.symm_apply_apply]
  refine LinearMap.congr_fun (linearMap_eq_of_twoRegProd_ket
    (circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11).toLinearMap
    ((twoRegEquivEdge n).symm.toLinearMap.comp ((szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar)).comp (twoRegEquivEdge n).toLinearMap)) fun a b ↦ ?_) ψ
  change circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11 (twoRegProd (ket a) (ket b))
    = (twoRegEquivEdge n).symm (szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar) (twoRegEquivEdge n (twoRegProd (ket a) (ket b))))
  rw [completeLoopSearchCircuit_twoRegProd, szegedySearch_completeLoop_twoRegProd]

/-- $T$-iteration repetition of `completeLoopSearchCircuit n xStar` of length $11 T$. -/
noncomputable def completeLoopSearchIterCircuit (n : ℕ) [NeZero n] (xStar : Fin n → Bool)
    (T : ℕ) : List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  (List.replicate T (completeLoopSearchCircuit n xStar)).flatten
@[simp] theorem completeLoopSearchIterCircuit_length (n : ℕ) [NeZero n] (xStar : Fin n → Bool)
    (T : ℕ) : (completeLoopSearchIterCircuit n xStar T).length = 11 * T := by
  simp [completeLoopSearchIterCircuit, mul_comm]
private lemma circuitUnitaryPrefix_replicate_flatten {m : ℕ}
    (L : List (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)) (d : ℕ) (hd : L.length = d) :
    ∀ (T : ℕ) (ψ : QubitSpace m), circuitUnitaryPrefix (List.replicate T L).flatten (d * T) ψ =
      (circuitUnitaryPrefix L d)^[T] ψ
  | 0, _ => by simp
  | T + 1, ψ => by
    rw [List.replicate_succ, List.flatten_cons,
      show d * (T + 1) = L.length + d * T by rw [hd]; ring, circuitUnitaryPrefix_append_add, hd,
      circuitUnitaryPrefix_replicate_flatten L d hd T, Function.iterate_succ_apply]
private lemma circuitUnitaryPrefix_replicate_split {m : ℕ}
    (L : List (QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m)) (d : ℕ) (hd : L.length = d)
    {T t r : ℕ} (ht : t < T) (hr : r ≤ d) (ψ : QubitSpace m) :
    circuitUnitaryPrefix (List.replicate T L).flatten (d * t + r) ψ =
      circuitUnitaryPrefix L r ((circuitUnitaryPrefix L d)^[t] ψ) := by
  have hrep : List.replicate T L = List.replicate t L ++ L :: List.replicate (T - t - 1) L := by
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
  have hlen : (List.replicate t L).flatten.length = d * t := by simp [hd, mul_comm]
  rw [hrep, List.flatten_append, List.flatten_cons, ← hlen, circuitUnitaryPrefix_append_add,
    circuitUnitaryPrefix_append_left _ _ (by omega), hlen,
    circuitUnitaryPrefix_replicate_flatten L d hd t ψ]
theorem completeLoopSearchIterCircuit_eq_szegedySearch_pow (n : ℕ) [NeZero n]
    (xStar : Fin n → Bool) (T : ℕ) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n
      (circuitUnitaryPrefix (completeLoopSearchIterCircuit n xStar T) (11 * T) ψ) =
      (szegedySearch (completeLoopTransitionMat (2 ^ n)) (bitVecEquivFin n xStar))^[T]
        (twoRegEquivEdge n ψ) := by
  rw [completeLoopSearchIterCircuit,
    circuitUnitaryPrefix_replicate_flatten _ 11 (completeLoopSearchCircuit_length n xStar)]
  exact Function.Semiconj.iterate_right (completeLoopSearchCircuit_eq_szegedySearch n xStar) T ψ

/-! ### 4. 2D invariant subspace, `cpRank ≤ 2` bounds, and `n = 2` witness -/

private lemma cpRank_le_two_of_span_pair {n : ℕ} [NeZero n] {u v ψ : QubitSpace n}
    (hu : cpRank u ≤ 1) (hv : cpRank v ≤ 1)
    (hψ : ψ ∈ Submodule.span ℂ ({u, v} : Set (QubitSpace n))) : cpRank ψ ≤ 2 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hψ
  exact (cpRank_add_le _ _).trans
    (Nat.add_le_add ((cpRank_smul_le α u).trans hu) ((cpRank_smul_le β v).trans hv))

/-- Five-step operator-level sequence `U^{(d)}, S, U^{(d)}, S, U^{(o)}`. -/
noncomputable def completeLoopStepOp (n : ℕ) (xStar : Fin n → Bool) (T : ℕ)
    (k : Fin (5 * T)) : EdgeSpace (Fin (2 ^ n)) →ₗ[ℂ] EdgeSpace (Fin (2 ^ n)) :=
  match k.1 % 5 with
  | 0 | 2 => szegedyDiffuser (completeLoopTransitionMat (2 ^ n))
  | 1 | 3 => szegedySwap.toLinearMap
  | _ => szegedyOracle (bitVecEquivFin n xStar)

private lemma szegedyDiffuser_twoRegProd (n : ℕ) (u v : QubitSpace n) :
    (twoRegEquivEdge n).symm (szegedyDiffuser (completeLoopTransitionMat (2 ^ n))
      (twoRegEquivEdge n (twoRegProd u v))) = twoRegProd u (groverDiffuser n v) := by
  rw [szegedyDiffuser_completeLoop, twoRegEquivEdge_twoRegProd, edgeProdOp_prodKet,
    LinearMap.id_apply, ← groverDiffuser_conj_regEquivVertex n]; simp; rfl
private lemma szegedyOracle_twoRegProd (n : ℕ) (xStar : Fin n → Bool) (u v : QubitSpace n) :
    (twoRegEquivEdge n).symm (szegedyOracle (bitVecEquivFin n xStar)
      (twoRegEquivEdge n (twoRegProd u v))) = twoRegProd (groverOracle {xStar} u) v := by
  rw [szegedyOracle_completeLoop, twoRegEquivEdge_twoRegProd, edgeProdOp_prodKet,
    LinearMap.id_apply, ← groverOracle_conj_regEquivVertex n xStar]; simp; rfl
private lemma edgeOp_mem_span_pair {n : ℕ}
    (F : EdgeSpace (Fin (2 ^ n)) →ₗ[ℂ] EdgeSpace (Fin (2 ^ n))) {a b a' b' φ : QubitSpace (n + n)}
    (ha : (twoRegEquivEdge n).symm (F (twoRegEquivEdge n a)) ∈
      Submodule.span ℂ ({a', b'} : Set (QubitSpace (n + n))))
    (hb : (twoRegEquivEdge n).symm (F (twoRegEquivEdge n b)) ∈
      Submodule.span ℂ ({a', b'} : Set (QubitSpace (n + n))))
    (hφ : φ ∈ Submodule.span ℂ ({a, b} : Set (QubitSpace (n + n)))) :
    (twoRegEquivEdge n).symm (F (twoRegEquivEdge n φ)) ∈
      Submodule.span ℂ ({a', b'} : Set (QubitSpace (n + n))) := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hφ
  simpa only [map_add, map_smul] using
    Submodule.add_mem _ (Submodule.smul_mem _ α ha) (Submodule.smul_mem _ β hb)

/-- Operator-level 2D invariant subspace and `cpRank ≤ 2` bound for both $T$-step
`szegedySearch` iterates and every `U^{(d)}, S, U^{(d)}, S, U^{(o)}` substep. -/
theorem cpRank_completeLoop_iter_le_two (n : ℕ) [NeZero n] (xStar : Fin n → Bool) (T : ℕ) :
    let initE := twoRegEquivEdge n (completeLoopInitState n)
    let ψT := (twoRegEquivEdge n).symm
      ((szegedySearch (completeLoopTransitionMat (2 ^ n)) (bitVecEquivFin n xStar))^[T] initE)
    (ψT ∈ Submodule.span ℂ ({completeLoopInitState n,
      twoRegProd (ket xStar) (uniformSuperposition n)} : Set (QubitSpace (n + n))) ∧
      cpRank ψT ≤ 2) ∧
    ∀ (k : ℕ) (hk : k ≤ 5 * T),
      let ψk := (twoRegEquivEdge n).symm
        (circuitEvolution (5 * T) (fun m ↦ ⇑(completeLoopStepOp n xStar T m)) initE k hk)
      (if k % 5 = 2 ∨ k % 5 = 3 then
        ψk ∈ Submodule.span ℂ ({completeLoopInitState n,
          twoRegProd (uniformSuperposition n) (ket xStar)} : Set (QubitSpace (n + n)))
      else
        ψk ∈ Submodule.span ℂ ({completeLoopInitState n,
          twoRegProd (ket xStar) (uniformSuperposition n)} : Set (QubitSpace (n + n)))) ∧
      cpRank ψk ≤ 2 := by
  have _ : NeZero (n + n) := ⟨by have := NeZero.pos n; omega⟩
  let S1 := Submodule.span ℂ ({completeLoopInitState n,
    twoRegProd (ket xStar) (uniformSuperposition n)} : Set (QubitSpace (n + n)))
  let S2 := Submodule.span ℂ ({completeLoopInitState n,
    twoRegProd (uniformSuperposition n) (ket xStar)} : Set (QubitSpace (n + n)))
  have hdu : groverDiffuser n (uniformSuperposition n) = uniformSuperposition n := by
    rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_self]
  have hsd1 : ∀ {φ}, φ ∈ S1 → (twoRegEquivEdge n).symm
      (szegedyDiffuser (completeLoopTransitionMat (2 ^ n)) (twoRegEquivEdge n φ)) ∈ S1 :=
    edgeOp_mem_span_pair _
      (by rw [completeLoopInitState_eq_twoRegProd, szegedyDiffuser_twoRegProd, hdu,
            ← completeLoopInitState_eq_twoRegProd]; exact Submodule.subset_span (by simp))
      (by rw [szegedyDiffuser_twoRegProd, hdu]; exact Submodule.subset_span (by simp))
  have hsd2 : ∀ {φ}, φ ∈ S2 → (twoRegEquivEdge n).symm
      (szegedyDiffuser (completeLoopTransitionMat (2 ^ n)) (twoRegEquivEdge n φ)) ∈ S2 :=
    edgeOp_mem_span_pair _
      (by rw [completeLoopInitState_eq_twoRegProd, szegedyDiffuser_twoRegProd, hdu,
            ← completeLoopInitState_eq_twoRegProd]; exact Submodule.subset_span (by simp))
      (by rw [szegedyDiffuser_twoRegProd, groverDiffuser_apply, inner_uniformSuperposition_ket,
            twoRegProd_sub_right, twoRegProd_smul_right, ← completeLoopInitState_eq_twoRegProd]
          exact Submodule.mem_span_pair.mpr
            ⟨2 * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ), -1, by module⟩)
  have hsw : ∀ (u v : QubitSpace n) {φ}, φ ∈ Submodule.span ℂ ({completeLoopInitState n,
      twoRegProd u v} : Set (QubitSpace (n + n))) → (twoRegEquivEdge n).symm
        (szegedySwap (twoRegEquivEdge n φ)) ∈ Submodule.span ℂ
        ({completeLoopInitState n, twoRegProd v u} : Set (QubitSpace (n + n))) := fun u v ↦
    edgeOp_mem_span_pair szegedySwap.toLinearMap
      (by change (twoRegEquivEdge n).symm (szegedySwap (twoRegEquivEdge n _)) ∈ _
          rw [completeLoopInitState_eq_twoRegProd, twoRegEquivEdge_twoRegProd,
            szegedySwap_prodKet, ← twoRegProd_def, ← completeLoopInitState_eq_twoRegProd]
          exact Submodule.subset_span (by simp))
      (by change (twoRegEquivEdge n).symm (szegedySwap (twoRegEquivEdge n _)) ∈ _
          rw [twoRegEquivEdge_twoRegProd, szegedySwap_prodKet, ← twoRegProd_def]
          exact Submodule.subset_span (by simp))
  have hso : ∀ {φ}, φ ∈ S1 → (twoRegEquivEdge n).symm
      (szegedyOracle (bitVecEquivFin n xStar) (twoRegEquivEdge n φ)) ∈ S1 :=
    edgeOp_mem_span_pair _
      (by rw [completeLoopInitState_eq_twoRegProd, szegedyOracle_twoRegProd,
            show groverOracle {xStar} (uniformSuperposition n) = (1 : ℂ) • uniformSuperposition n
              - ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • ket xStar by
                simpa using groverOracle_singleton_span xStar 1 0,
            twoRegProd_sub_left, twoRegProd_smul_left, twoRegProd_smul_left,
            ← completeLoopInitState_eq_twoRegProd]
          exact Submodule.mem_span_pair.mpr
            ⟨1, -((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ), by module⟩)
      (by rw [szegedyOracle_twoRegProd, groverOracle_ket]; simp only [Finset.mem_singleton,
            ↓reduceIte, ← neg_one_smul ℂ (ket xStar), twoRegProd_smul_left]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hrk1 : cpRank (completeLoopInitState n) ≤ 1 := by rw [cpRank_completeLoopInitState_eq_one]
  have hrk2 : cpRank (twoRegProd (ket xStar) (uniformSuperposition n)) ≤ 1 :=
    cpRank_twoRegProd_le_one (by rw [cpRank_ket]) (by rw [cpRank_uniformSuperposition])
  have hrk3 : cpRank (twoRegProd (uniformSuperposition n) (ket xStar)) ≤ 1 :=
    cpRank_twoRegProd_le_one (by rw [cpRank_uniformSuperposition]) (by rw [cpRank_ket])
  have hT : ∀ t : ℕ, (twoRegEquivEdge n).symm ((szegedySearch (completeLoopTransitionMat (2 ^ n))
      (bitVecEquivFin n xStar))^[t] (twoRegEquivEdge n (completeLoopInitState n))) ∈ S1 := by
    intro t; induction t with
    | zero => simpa using Submodule.subset_span (Set.mem_insert _ _)
    | succ t ih =>
      rw [Function.iterate_succ_apply', szegedySearch_apply, szegedyWalk_apply, szegedyWalk_apply]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        hso (hsw _ _ (hsd2 (hsw _ _ (hsd1 ih))))
  have hsub : ∀ (m : ℕ) (hm : m ≤ 5 * T), let ψk := (twoRegEquivEdge n).symm (circuitEvolution
      (5 * T) (fun j ↦ ⇑(completeLoopStepOp n xStar T j))
      (twoRegEquivEdge n (completeLoopInitState n)) m hm)
      if m % 5 = 2 ∨ m % 5 = 3 then ψk ∈ S2 else ψk ∈ S1 := fun m hm ↦ by
    induction m with
    | zero =>
      simp only [Nat.zero_mod, circuitEvolution_zero, LinearIsometryEquiv.symm_apply_apply]
      norm_num; exact Submodule.subset_span (Set.mem_insert _ _)
    | succ m ih =>
      specialize ih (Nat.le_of_succ_le hm); simp only [circuitEvolution_succ]
      rw [← (twoRegEquivEdge n).apply_symm_apply (circuitEvolution (5 * T) _ _ m _)]
      rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
        h | h | h | h | h <;> (split_ifs at ih ⊢ <;> try omega) <;>
        simp only [completeLoopStepOp, h]
      · exact hsd1 ih
      · exact hsw _ _ ih
      · exact hsd2 ih
      · exact hsw _ _ ih
      · exact hso ih
  refine ⟨⟨hT T, cpRank_le_two_of_span_pair hrk1 hrk2 (hT T)⟩, fun k hk ↦ ?_⟩
  have hks := hsub k hk; refine ⟨hks, ?_⟩
  split_ifs at hks
  · exact cpRank_le_two_of_span_pair hrk1 hrk3 hks
  · exact cpRank_le_two_of_span_pair hrk1 hrk2 hks

private lemma multiControlled_ctrlsZero_pauliZ (n : ℕ) [NeZero n] :
    multiControlledGate (prefixCtrls n (fun _ ↦ false)) (lastWire n) pauliZComplexMat =
      LinearMap.id -
        (2 : ℂ) • pureProjector (Function.update (fun _ ↦ false) (lastWire n) true) := by
  let y₀ : Fin n → Bool := Function.update (fun _ ↦ false) (lastWire n) true
  have hctrls : ((List.finRange (n - 1)).map fun i ↦
      (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩,
        y₀ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩)) =
      prefixCtrls n (fun _ ↦ false) := List.map_congr_left fun i _ ↦ by
    have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : Fin n) ≠ lastWire n :=
      fun e ↦ by have := congr_arg Fin.val e; dsimp [lastWire] at this; omega
    exact Prod.ext rfl (by dsimp [y₀]; rw [Function.update_of_ne hne])
  have hbf := (basisPhaseFlip_eq_multiControlledGate y₀).2.2
  rw [show (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) = lastWire n from rfl, hctrls]
    at hbf
  simp only [basisPhaseFlip_def, y₀, Function.update_self, ↓reduceIte] at hbf; exact hbf.symm

private lemma mem_span_twoReg_left_one {n : ℕ} (u₁ u₂ v : QubitSpace n) (a b : ℂ) :
    twoRegProd (a • u₁ + b • u₂) v ∈
      Submodule.span ℂ ({twoRegProd u₁ v, twoRegProd u₂ v} : Set (QubitSpace (n + n))) :=
  Submodule.mem_span_pair.mpr
    ⟨a, b, by rw [twoRegProd_add_left, twoRegProd_smul_left, twoRegProd_smul_left]⟩
private lemma mem_span_twoReg_left_neg {n : ℕ} (u₁ u₂ v : QubitSpace n) (a b : ℂ) :
    twoRegProd (a • u₁ + b • u₂) (-v) ∈
      Submodule.span ℂ ({twoRegProd u₁ v, twoRegProd u₂ v} : Set (QubitSpace (n + n))) :=
  Submodule.mem_span_pair.mpr ⟨-a, -b, by
    rw [← neg_one_smul ℂ v, twoRegProd_smul_right, twoRegProd_add_left, twoRegProd_smul_left,
      twoRegProd_smul_left, neg_one_smul, neg_add, neg_smul, neg_smul]⟩

private lemma negDiffuserCircuit_action {n : ℕ} [NeZero n] (xStar : Fin n → Bool) (α β : ℂ) :
    let u0 := ket (fun _ : Fin n ↦ false)
    let ue0 := singleQubitGate (lastWire n) pauliXComplexMat u0
    let uHx := hadamardAll n (ket xStar)
    let uXHx := singleQubitGate (lastWire n) pauliXComplexMat uHx
    let α' := -α - 2 * β * ⟪ket (Function.update (fun _ ↦ false) (lastWire n) true), uXHx⟫_ℂ
    let w := α • uniformSuperposition n + β • ket xStar
    let L := negDiffuserCircuit n
    circuitUnitaryPrefix L 0 w = α • uniformSuperposition n + β • ket xStar ∧
    circuitUnitaryPrefix L 1 w = α • u0 + β • uHx ∧
    circuitUnitaryPrefix L 2 w = α • ue0 + β • uXHx ∧
    circuitUnitaryPrefix L 3 w = α' • ue0 + β • uXHx ∧
    circuitUnitaryPrefix L 4 w = α' • u0 + β • uHx ∧
    circuitUnitaryPrefix L 5 w = α' • uniformSuperposition n + β • ket xStar := by
  intro u0 ue0 uHx uXHx α' w L; have hlen : L.length = 5 := rfl
  have hX : ∀ v, singleQubitGate (lastWire n) pauliXComplexMat
      (singleQubitGate (lastWire n) pauliXComplexMat v) = v := fun v ↦ by
    rw [singleQubitGate_comp_same, show pauliXComplexMat * pauliXComplexMat = 1 by
      ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply], singleQubitGate_one]; rfl
  have hH0 : hadamardAll n u0 = uniformSuperposition n := hadamardAll_ket_false n
  have hHh : hadamardAll n (uniformSuperposition n) = u0 := by rw [← hH0, hadamardAll_involutive]
  have hue0 : ue0 = ket (Function.update (fun _ ↦ false) (lastWire n) true) := by
    dsimp [ue0, u0]; rw [ket_eq_pureQubitState, singleQubitGate_pureQubitState,
      ket_eq_pureQubitState]
    refine congr_arg pureQubitState (funext fun i ↦ ?_); by_cases hi : i = lastWire n
    · subst hi; ext b; cases b <;> simp [Matrix.mulVec, dotProduct]
    · simp [hi]
  have hnrm : ⟪ket (Function.update (fun _ : Fin n ↦ false) (lastWire n) true),
      ket (Function.update (fun _ : Fin n ↦ false) (lastWire n) true)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ket_def, PiLp.norm_single, norm_one]; simp
  have h0 : circuitUnitaryPrefix L 0 w = α • uniformSuperposition n + β • ket xStar := by simp [w]
  have h1 : circuitUnitaryPrefix L 1 w = α • u0 + β • uHx := by
    rw [circuitUnitaryPrefix_succ L (by rw [hlen]; omega), h0]
    simp only [L, negDiffuserCircuit, List.getElem_cons_zero, map_add, map_smul, hHh]; rfl
  have h2 : circuitUnitaryPrefix L 2 w = α • ue0 + β • uXHx := by
    rw [circuitUnitaryPrefix_succ L (by rw [hlen]; omega), h1]
    simp only [L, negDiffuserCircuit, List.getElem_cons_succ, List.getElem_cons_zero,
      singleQubitUnitary_apply, map_add, map_smul]; rfl
  have h3 : circuitUnitaryPrefix L 3 w = α' • ue0 + β • uXHx := by
    rw [circuitUnitaryPrefix_succ L (by rw [hlen]; omega), h2]
    simp only [L, negDiffuserCircuit, List.getElem_cons_succ, List.getElem_cons_zero,
      completeLoopMultiCtrlUnitary_apply, multiControlled_ctrlsZero_pauliZ, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply, pureProjector_apply, hue0, inner_add_right,
      inner_smul_right, hnrm]; dsimp [α']; module
  have h4 : circuitUnitaryPrefix L 4 w = α' • u0 + β • uHx := by
    rw [circuitUnitaryPrefix_succ L (by rw [hlen]; omega), h3]
    simp only [L, negDiffuserCircuit, List.getElem_cons_succ, List.getElem_cons_zero,
      singleQubitUnitary_apply, map_add, map_smul]; dsimp only [ue0, uXHx]; rw [hX u0, hX uHx]
  have h5 : circuitUnitaryPrefix L 5 w = α' • uniformSuperposition n + β • ket xStar := by
    rw [circuitUnitaryPrefix_succ L (by rw [hlen]; omega), h4]
    simp only [L, negDiffuserCircuit, List.getElem_cons_succ, List.getElem_cons_zero,
      map_add, map_smul, hH0, show hadamardAll n uHx = ket xStar from hadamardAll_involutive _]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private noncomputable def sublayerSpan (n : ℕ) [NeZero n] (xStar : Fin n → Bool) (r : ℕ) :
    Submodule ℂ (QubitSpace (n + n)) :=
  let u0 := ket (fun _ : Fin n ↦ false)
  let ue0 := singleQubitGate (lastWire n) pauliXComplexMat u0
  let uHx := hadamardAll n (ket xStar)
  let uXHx := singleQubitGate (lastWire n) pauliXComplexMat uHx
  if r = 0 ∨ r = 5 ∨ r = 10 ∨ r = 11 then Submodule.span ℂ ({completeLoopInitState n,
      twoRegProd (ket xStar) (uniformSuperposition n)} : Set (QubitSpace (n + n)))
  else if r = 1 ∨ r = 4 then Submodule.span ℂ ({twoRegProd (uniformSuperposition n) u0,
      twoRegProd (ket xStar) u0} : Set (QubitSpace (n + n)))
  else if r = 2 ∨ r = 3 then Submodule.span ℂ ({twoRegProd (uniformSuperposition n) ue0,
      twoRegProd (ket xStar) ue0} : Set (QubitSpace (n + n)))
  else if r = 6 ∨ r = 9 then Submodule.span ℂ ({twoRegProd u0 (uniformSuperposition n),
      twoRegProd uHx (uniformSuperposition n)} : Set (QubitSpace (n + n)))
  else Submodule.span ℂ ({twoRegProd ue0 (uniformSuperposition n),
      twoRegProd uXHx (uniformSuperposition n)} : Set (QubitSpace (n + n)))

private lemma single_iteration_sublayer_span {n : ℕ} [NeZero n] (xStar : Fin n → Bool)
    {ψ₀ : QubitSpace (n + n)} (hψ₀ : ψ₀ ∈ sublayerSpan n xStar 0) :
    ∀ r ≤ 11, circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) r ψ₀ ∈
      sublayerSpan n xStar r := by
  intro r hr; dsimp only [sublayerSpan] at hψ₀; simp only [true_or, ↓reduceIte] at hψ₀
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hψ₀
  let w := α • uniformSuperposition n + β • ket xStar
  rw [show α • completeLoopInitState n + β • twoRegProd (ket xStar) (uniformSuperposition n) =
      twoRegProd w (uniformSuperposition n) by
    simp [w, completeLoopInitState_eq_twoRegProd, twoRegProd_add_left, twoRegProd_smul_left],
    completeLoopSearchCircuit_eq_map]
  set L2 := (negDiffuserCircuit n).map liftReg2Equiv
  set L1 := (negDiffuserCircuit n).map liftReg1Equiv
  have hN : (negDiffuserCircuit n).length = 5 := rfl
  have h2 : L2.length = 5 := by simp [L2, hN]
  have h12 : (L2 ++ L1).length = 10 := by simp [L2, L1, hN]
  have hL2 : ∀ s ≤ 5, circuitUnitaryPrefix (L2 ++ L1 ++ [reg1OracleGate n xStar]) s
      (twoRegProd w (uniformSuperposition n)) =
      twoRegProd w (circuitUnitaryPrefix (negDiffuserCircuit n) s (uniformSuperposition n)) :=
    fun s hs ↦ by
      rw [List.append_assoc, circuitUnitaryPrefix_append_left _ _ (by omega),
        circuitUnitaryPrefix_map_congr _ liftReg2Equiv (twoRegProd w) (fun U x ↦ by simp)
          (by rw [hN]; exact hs)]
  have hact10 := negDiffuserCircuit_action xStar 1 0
  simp only [one_smul, zero_smul, add_zero, mul_zero, zero_mul, sub_zero, neg_one_smul] at hact10
  have hL1 : ∀ s ≤ 5, circuitUnitaryPrefix (L2 ++ L1 ++ [reg1OracleGate n xStar]) (5 + s)
      (twoRegProd w (uniformSuperposition n)) =
      twoRegProd (circuitUnitaryPrefix (negDiffuserCircuit n) s w) (-uniformSuperposition n) :=
    fun s hs ↦ by
      rw [circuitUnitaryPrefix_append_left _ [reg1OracleGate n xStar] (by rw [h12]; omega),
        show 5 + s = L2.length + s by rw [h2], circuitUnitaryPrefix_append_add, h2,
        circuitUnitaryPrefix_map_congr _ liftReg2Equiv (twoRegProd w) (fun U x ↦ by simp)
          (by rw [hN]), hact10.2.2.2.2.2,
        circuitUnitaryPrefix_map_congr _ liftReg1Equiv (fun x ↦ twoRegProd x _)
          (fun U x ↦ by simp) (by rw [hN]; exact hs)]
  have hactab := negDiffuserCircuit_action xStar α β
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
      r = 9 ∨ r = 10 ∨ r = 11) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [sublayerSpan]; simp only [Nat.reduceEqDiff, eq_self, or_self, or_false,
      or_true, ↓reduceIte])
  · rw [hL2 0 (by omega), hact10.1, completeLoopInitState_eq_twoRegProd]
    exact mem_span_twoReg_left_one _ _ _ α β
  · rw [hL2 1 (by omega), hact10.2.1]; exact mem_span_twoReg_left_one _ _ _ α β
  · rw [hL2 2 (by omega), hact10.2.2.1]; exact mem_span_twoReg_left_one _ _ _ α β
  · rw [hL2 3 (by omega), hact10.2.2.2.1]; exact mem_span_twoReg_left_neg _ _ _ α β
  · rw [hL2 4 (by omega), hact10.2.2.2.2.1]; exact mem_span_twoReg_left_neg _ _ _ α β
  · rw [hL2 5 (by omega), hact10.2.2.2.2.2, completeLoopInitState_eq_twoRegProd]
    exact mem_span_twoReg_left_neg _ _ _ α β
  · rw [show (6 : ℕ) = 5 + 1 from rfl, hL1 1 (by omega), hactab.2.1]
    exact mem_span_twoReg_left_neg _ _ _ α β
  · rw [show (7 : ℕ) = 5 + 2 from rfl, hL1 2 (by omega), hactab.2.2.1]
    exact mem_span_twoReg_left_neg _ _ _ α β
  · rw [show (8 : ℕ) = 5 + 3 from rfl, hL1 3 (by omega), hactab.2.2.2.1]
    exact mem_span_twoReg_left_neg _ _ _ _ β
  · rw [show (9 : ℕ) = 5 + 4 from rfl, hL1 4 (by omega), hactab.2.2.2.2.1]
    exact mem_span_twoReg_left_neg _ _ _ _ β
  · rw [show (10 : ℕ) = 5 + 5 from rfl, hL1 5 (by omega), hactab.2.2.2.2.2,
      completeLoopInitState_eq_twoRegProd]; exact mem_span_twoReg_left_neg _ _ _ _ β
  · have h10 := hL1 5 (by omega)
    rw [circuitUnitaryPrefix_append_left _ [reg1OracleGate n xStar] (by rw [h12])] at h10
    rw [show (11 : ℕ) = (L2 ++ L1).length + 1 by rw [h12], circuitUnitaryPrefix_append_add,
      h12, h10, hactab.2.2.2.2.2, circuitUnitaryPrefix_succ [reg1OracleGate n xStar] (by simp),
      circuitUnitaryPrefix_zero]
    simp only [List.getElem_cons_zero, LinearIsometryEquiv.coe_refl, id_eq,
      reg1OracleGate_twoRegProd, groverOracle_singleton_span, sub_eq_add_neg, ← neg_smul,
      completeLoopInitState_eq_twoRegProd]; exact mem_span_twoReg_left_neg _ _ _ _ _

private lemma cpRank_sublayerSpan_le_two {n : ℕ} [NeZero n] {xStar : Fin n → Bool} {r : ℕ}
    {ψ : QubitSpace (n + n)} (hψ : ψ ∈ sublayerSpan n xStar r) : cpRank ψ ≤ 2 := by
  have _ : NeZero (n + n) := ⟨by have := NeZero.pos n; omega⟩
  have hrk_h : cpRank (uniformSuperposition n) ≤ 1 := by rw [cpRank_uniformSuperposition]
  have hrk_x : cpRank (ket xStar) ≤ 1 := by rw [cpRank_ket]
  have hrk_u0 : cpRank (ket fun _ : Fin n ↦ false) ≤ 1 := by rw [cpRank_ket]
  have hrk_ue0 := (cpRank_singleQubitGate_le (lastWire n) pauliXComplexMat _).trans hrk_u0
  have hrk_uHx : cpRank (hadamardAll n (ket xStar)) ≤ 1 := by rw [cpRank_hadamardAll, cpRank_ket]
  have hrk_uXHx := (cpRank_singleQubitGate_le (lastWire n) pauliXComplexMat _).trans hrk_uHx
  dsimp only [sublayerSpan] at hψ; split_ifs at hψ
  · exact cpRank_le_two_of_span_pair (by rw [cpRank_completeLoopInitState_eq_one])
      (cpRank_twoRegProd_le_one hrk_x hrk_h) hψ
  · exact cpRank_le_two_of_span_pair (cpRank_twoRegProd_le_one hrk_h hrk_u0)
      (cpRank_twoRegProd_le_one hrk_x hrk_u0) hψ
  · exact cpRank_le_two_of_span_pair (cpRank_twoRegProd_le_one hrk_h hrk_ue0)
      (cpRank_twoRegProd_le_one hrk_x hrk_ue0) hψ
  · exact cpRank_le_two_of_span_pair (cpRank_twoRegProd_le_one hrk_u0 hrk_h)
      (cpRank_twoRegProd_le_one hrk_uHx hrk_h) hψ
  · exact cpRank_le_two_of_span_pair (cpRank_twoRegProd_le_one hrk_ue0 hrk_h)
      (cpRank_twoRegProd_le_one hrk_uXHx hrk_h) hψ

/-- Elementary-gate 2D invariant subspace and `cpRank ≤ 2` bound across all 11 sublayers per
iteration of `completeLoopSearchIterCircuit n xStar T` starting from `completeLoopInitState n`. -/
theorem cpRank_completeLoop_sublayer_le_two (n : ℕ) [NeZero n] (xStar : Fin n → Bool) (T : ℕ)
    (k : ℕ) (hk : k ≤ 11 * T) :
    let t₀ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let u0 : QubitSpace n := ket (fun _ ↦ false)
    let ue0 : QubitSpace n := singleQubitGate t₀ pauliXComplexMat u0
    let uHx : QubitSpace n := hadamardAll n (ket xStar)
    let uXHx : QubitSpace n := singleQubitGate t₀ pauliXComplexMat uHx
    let ψ := circuitUnitaryPrefix (completeLoopSearchIterCircuit n xStar T) k
      (completeLoopInitState n)
    (if k % 11 = 0 ∨ k % 11 = 5 ∨ k % 11 = 10 then
      ψ ∈ Submodule.span ℂ ({completeLoopInitState n,
        twoRegProd (ket xStar) (uniformSuperposition n)} : Set (QubitSpace (n + n)))
    else if k % 11 = 1 ∨ k % 11 = 4 then
      ψ ∈ Submodule.span ℂ ({twoRegProd (uniformSuperposition n) u0,
        twoRegProd (ket xStar) u0} : Set (QubitSpace (n + n)))
    else if k % 11 = 2 ∨ k % 11 = 3 then
      ψ ∈ Submodule.span ℂ ({twoRegProd (uniformSuperposition n) ue0,
        twoRegProd (ket xStar) ue0} : Set (QubitSpace (n + n)))
    else if k % 11 = 6 ∨ k % 11 = 9 then
      ψ ∈ Submodule.span ℂ ({twoRegProd u0 (uniformSuperposition n),
        twoRegProd uHx (uniformSuperposition n)} : Set (QubitSpace (n + n)))
    else
      ψ ∈ Submodule.span ℂ ({twoRegProd ue0 (uniformSuperposition n),
        twoRegProd uXHx (uniformSuperposition n)} : Set (QubitSpace (n + n)))) ∧
    cpRank ψ ≤ 2 := by
  intro t₀ u0 ue0 uHx uXHx ψ
  have hIter : ∀ t : ℕ, (circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11)^[t]
      (completeLoopInitState n) ∈ sublayerSpan n xStar 0 := fun t ↦ by
    induction t with
    | zero => dsimp only [sublayerSpan]; simp only [true_or, ↓reduceIte]
              exact Submodule.subset_span (Set.mem_insert _ _)
    | succ t ih => rw [Function.iterate_succ_apply']
                   simpa only [sublayerSpan, true_or, or_true, ↓reduceIte] using
                     single_iteration_sublayer_span xStar ih 11 le_rfl
  have hmem : ψ ∈ sublayerSpan n xStar (k % 11) := by
    by_cases hkT : k = 11 * T
    · subst hkT; simp only [Nat.mul_mod_right, ψ, completeLoopSearchIterCircuit,
        circuitUnitaryPrefix_replicate_flatten _ 11 (completeLoopSearchCircuit_length n xStar)]
      exact hIter T
    · have hdiv : k / 11 < T := Nat.div_lt_of_lt_mul (lt_of_le_of_ne hk hkT)
      have hsplit : ψ = circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) (k % 11)
          ((circuitUnitaryPrefix (completeLoopSearchCircuit n xStar) 11)^[k / 11]
            (completeLoopInitState n)) := by
        dsimp [ψ]; rw [completeLoopSearchIterCircuit]
        nth_rw 1 [show k = 11 * (k / 11) + k % 11 by omega]
        exact circuitUnitaryPrefix_replicate_split (completeLoopSearchCircuit n xStar) 11
          (completeLoopSearchCircuit_length n xStar) hdiv (Nat.mod_lt k (by omega)).le _
      rw [hsplit]
      exact single_iteration_sublayer_span xStar (hIter (k / 11)) (k % 11)
        (Nat.mod_lt k (by omega)).le
  refine ⟨?_, cpRank_sublayerSpan_le_two hmem⟩
  dsimp only [sublayerSpan] at hmem
  simp only [show (k % 11 = 11) = False from eq_false (by omega), or_false] at hmem
  split_ifs at hmem ⊢ <;> exact hmem

theorem cpRank_completeLoop_sublayer_circuitEvolution_le_two (n : ℕ) [NeZero n]
    (xStar : Fin n → Bool) (T : ℕ) (k : ℕ)
    (hk : k ≤ (completeLoopSearchIterCircuit n xStar T).length) :
    cpRank (circuitEvolution (completeLoopSearchIterCircuit n xStar T).length
      (fun m ↦ ⇑(completeLoopSearchIterCircuit n xStar T)[m])
      (completeLoopInitState n) k hk) ≤ 2 := by
  rw [circuitEvolution_eq_unitaryPrefix]
  exact (cpRank_completeLoop_sublayer_le_two n xStar T k
    (by simpa [completeLoopSearchIterCircuit_length] using hk)).2

/-- Non-vacuous joint witness at $n = 2$ ($N = 4$ vertices, $x^\ast = |00\rangle$). -/
theorem completeLoop_witness :
    let xStar : Fin 2 → Bool := fun _ ↦ false
    let ψ₁ :=
      circuitUnitaryPrefix (completeLoopSearchCircuit 2 xStar) 11 (completeLoopInitState 2)
    let ψ₂ :=
      circuitUnitaryPrefix (completeLoopSearchIterCircuit 2 xStar 2) 22 (completeLoopInitState 2)
    Matrix.IsColStochastic (completeLoopTransitionMat 4) ∧
    IsNormalizedState (completeLoopInitState 2) ∧ cpRank (completeLoopInitState 2) = 1 ∧
    (completeLoopSearchCircuit 2 xStar).length = 11 ∧
    ψ₁ = twoRegProd (uniformSuperposition 2 - ket xStar) (uniformSuperposition 2) ∧
    cpRank ψ₁ = 2 ∧ ψ₂ = -(twoRegProd (ket xStar) (uniformSuperposition 2)) ∧
    cpRank ψ₂ = 1 ∧ IsNormalizedState ψ₂ ∧
    ∀ k ≤ 22, cpRank (circuitUnitaryPrefix (completeLoopSearchIterCircuit 2 xStar 2) k
      (completeLoopInitState 2)) ≤ 2 := by
  intro xStar ψ₁ ψ₂
  have hsqrt4 : Real.sqrt (2 ^ 2 : ℝ) = 2 := by
    rw [show (2 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhor : groverOracle {xStar} (uniformSuperposition 2) =
      uniformSuperposition 2 - ket xStar := by
    ext x; by_cases hx : x = xStar <;> simp [hx, hsqrt4]; ring
  have hdiff1 : groverDiffuser 2 (uniformSuperposition 2) = uniformSuperposition 2 := by
    rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_self]
  have hψ₁ : ψ₁ = twoRegProd (uniformSuperposition 2 - ket xStar) (uniformSuperposition 2) := by
    dsimp [ψ₁]; rw [← (twoRegEquivEdge 2).symm_apply_apply (circuitUnitaryPrefix _ _ _),
      completeLoopSearchCircuit_eq_szegedySearch, completeLoopInitState_eq_twoRegProd,
      szegedySearch_completeLoop_twoRegProd, hdiff1, hhor]
  have hdiff2 : groverDiffuser 2 (uniformSuperposition 2 - ket xStar) = ket xStar := by
    have hin : ⟪uniformSuperposition 2, uniformSuperposition 2 - ket xStar⟫_ℂ = (1 / 2 : ℂ) := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_uniformSuperposition,
        inner_uniformSuperposition_ket, hsqrt4]; norm_num
    rw [groverDiffuser_apply, hin]; module
  have hor_x : groverOracle {xStar} (ket xStar) = -ket xStar := by rw [groverOracle_ket]; simp
  have hψ₂ : ψ₂ = -(twoRegProd (ket xStar) (uniformSuperposition 2)) := by
    dsimp [ψ₂]; rw [← (twoRegEquivEdge 2).symm_apply_apply (circuitUnitaryPrefix _ _ _),
      show (22 : ℕ) = 11 * 2 by norm_num, completeLoopSearchIterCircuit_eq_szegedySearch_pow,
      Function.iterate_succ_apply', Function.iterate_one,
      show szegedySearch (completeLoopTransitionMat (2 ^ 2)) (bitVecEquivFin 2 xStar)
          (twoRegEquivEdge 2 (completeLoopInitState 2)) = twoRegEquivEdge 2 ψ₁ by
        dsimp [ψ₁]; exact (completeLoopSearchCircuit_eq_szegedySearch 2 xStar _).symm,
      hψ₁, szegedySearch_completeLoop_twoRegProd, hdiff2, hdiff1, hor_x,
      ← neg_one_smul ℂ (ket xStar), twoRegProd_smul_left, neg_one_smul]
  have hψ₁_rk : cpRank ψ₁ = 2 := by
    have hle : cpRank ψ₁ ≤ 2 := by simpa [ψ₁, completeLoopSearchIterCircuit] using
      (cpRank_completeLoop_sublayer_le_two 2 xStar 1 11 (by norm_num)).2
    have heval : ∀ a b : Bool, ψ₁.ofLp ![a, b, false, false] =
        if a = false ∧ b = false then -(1 / 4 : ℂ) else (1 / 4 : ℂ) := fun a b ↦ by
      have hne : (![a, b] = xStar) ↔ (a = false ∧ b = false) := by
        cases a <;> cases b <;> simp [xStar, funext_iff, Fin.forall_fin_two]
      rw [hψ₁, twoRegProd_apply, show (fun i : Fin 2 ↦ ![a, b, false, false] (Fin.castAdd 2 i)) =
          ![a, b] from funext fun i ↦ by fin_cases i <;> rfl,
        show (fun j : Fin 2 ↦ ![a, b, false, false] (Fin.natAdd 2 j)) = ![false, false] from
          funext fun j ↦ by fin_cases j <;> rfl]
      simp only [PiLp.sub_apply, uniformSuperposition_apply, ket_apply, hne, hsqrt4]
      split_ifs <;> norm_num
    have hne0 : ψ₁ ≠ 0 := fun h0 ↦ by
      have hv := congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp ![false, false, false, false]) h0
      rw [heval false false] at hv; simp at hv
    have hnot1 : ¬ cpRank ψ₁ ≤ 1 := by
      rw [cpRank_le_iff, hasCPRankAtMost_iff]; rintro ⟨A, hA⟩
      have hp : pureQubitState (fun i b ↦ A i b 0) = ψ₁ := by simpa [cpEval_def] using hA
      have hc : ψ₁.ofLp ![false, false, false, false] * ψ₁.ofLp ![true, true, false, false] =
          ψ₁.ofLp ![false, true, false, false] * ψ₁.ofLp ![true, false, false, false] := by
        rw [← hp, pureQubitState_apply, pureQubitState_apply, pureQubitState_apply,
          pureQubitState_apply, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four,
          Fin.prod_univ_four]; dsimp; ring
      rw [heval, heval, heval, heval] at hc; norm_num at hc
    have hpos : cpRank ψ₁ ≠ 0 := mt cpRank_eq_zero_iff.mp hne0; omega
  have hψ₂_rk : cpRank ψ₂ = 1 := by
    rw [hψ₂, ← neg_one_smul ℂ, cpRank_smul_of_ne_zero (by norm_num)]
    refine le_antisymm (cpRank_twoRegProd_le_one (by rw [cpRank_ket])
      (by rw [cpRank_uniformSuperposition]))
      (Nat.one_le_iff_ne_zero.mpr (mt cpRank_eq_zero_iff.mp fun h0 ↦ ?_))
    have hv := congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp (fun _ ↦ false)) h0
    simp [twoRegProd_apply, xStar, hsqrt4] at hv
  exact ⟨isColumnStochastic_completeLoopTransitionMat, isNormalizedState_completeLoopInitState 2,
    cpRank_completeLoopInitState_eq_one 2, completeLoopSearchCircuit_length 2 xStar, hψ₁, hψ₁_rk,
    hψ₂, hψ₂_rk, (isNormalizedState_completeLoopInitState 2).map_linearIsometryEquiv _,
    fun k hk ↦ (cpRank_completeLoop_sublayer_le_two 2 xStar 2 k hk).2⟩

end Papers.arxiv_2104_11396
