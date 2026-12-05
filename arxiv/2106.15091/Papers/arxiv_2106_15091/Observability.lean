module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2106_15091.Defs

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Output-Constrained Koopman Observability Decomposition and Time-Delay Embeddings

Formalization of the Kalman observability decomposition, projected time-delay output embeddings,
and horizon-zero output-dynamics reductions for output-constrained Koopman operator (OC-KO)
representations in *The Effect of Sensor Fusion on Data-Driven Learning of Koopman Operators*
(`arXiv:2106.15091`, Section 4, Part 2):

1. **Time-delay embedded outputs and finite-horizon observability matrices**: stacking delayed
   measurements `[h(x), h(f(x)), ..., h(f^[N](x))]` (`delayEmbeddedOutput`), finite-horizon
   observability matrices (`horizonObservabilityMatrix`), observable-first coordinate
   partitions (`observableBlockEquiv`), and the algebraic bridge
   `O_N *ᵥ ψ_o(x) = delayEmbeddedOutput h f N x` along forward-invariant sets
   (`delayEmbeddedOutput_eq_observabilityMatrix_mulVec`).
2. **Observable decomposition smooth conjugacy**: reordering
   `Matrix.exists_kalman_observable_decomposition` so observable states appear first, proving
   complete observability of `(K_o, W_{ho})` by lifting unobservable vectors into
   `Matrix.unobservableSubmodule`, and establishing the `C^∞` diffeomorphic conjugacy
   `H(u) = (Oᵀ O) u` between the observable Koopman dynamics `K_o` and projected time-delay
   embeddings `z(x) = Oᵀ delayEmbeddedOutput h f N x`, together with an eigenfunction bijection
   (`ockoopman_observable_decomp_diffeo`).
3. **Dimension obstruction and full-observability basis recovery**: impossibility of surjective
   linear maps or smooth diffeomorphisms from `ℝ^{n_o}` onto `ℝ^{(N+1)p}` when `n_o < (N + 1) * p`
   (`delayEmbedding_dim_obstruction`), and specialization when `observabilityRank K W_h = n_L`
   (`observable_full_basis_of_observabilityRank_eq`).
4. **Horizon-zero reduction and erratum repair**: exact output-space closure when
   `rank W_{ho} = n_o` using `K_o` (`output_dynamics_horizon_zero`,
   `output_dynamics_horizon_zero_eq`, `ockoopman_output_dynamics_horizon_zero`), together with a
   `2 × 2` similarity-transformed witness (`corollary2_printed_K_counterexample`) showing why
   replacing `K_o` by `K` fails.

## Main declarations

- `Papers.arxiv_2106_15091.delayEmbeddedOutput`,
  `Papers.arxiv_2106_15091.horizonObservabilityMatrix`,
  `Papers.arxiv_2106_15091.observableBlockEquiv`,
  `Papers.arxiv_2106_15091.ockoopman_observable_subsystem_eq`,
  `Papers.arxiv_2106_15091.delayEmbeddedOutput_eq_observabilityMatrix_mulVec`.
- `Papers.arxiv_2106_15091.ockoopman_observable_decomp_diffeo`,
  `Papers.arxiv_2106_15091.delayEmbedding_dim_obstruction`,
  `Papers.arxiv_2106_15091.observable_full_basis_of_observabilityRank_eq`.
- `Papers.arxiv_2106_15091.output_dynamics_horizon_zero`,
  `Papers.arxiv_2106_15091.output_dynamics_horizon_zero_eq`,
  `Papers.arxiv_2106_15091.ockoopman_output_dynamics_horizon_zero`,
  `Papers.arxiv_2106_15091.corollary2_printed_K_counterexample`.

## Source correspondence

- `sections/4_ocKoopman.tex`: motivation for time-delay embeddings and observable decomposition.
- `theorems/theorem_category.tex`:
  - (`theorem: observable constrained on output`),
    (`eq: Koopman system observable decomposition form`),
    (`eq: projected time-delay embedded output`):
    `delayEmbeddedOutput`, `horizonObservabilityMatrix`, `observableBlockEquiv`,
    `delayEmbeddedOutput_eq_observabilityMatrix_mulVec`, `ockoopman_observable_decomp_diffeo`.
  - Remark following (`theorem: observable constrained on output`):
    `delayEmbedding_dim_obstruction`.
  - First corollary following (`theorem: observable constrained on output`):
    `observable_full_basis_of_observabilityRank_eq`.
  - Second corollary following (`theorem: observable constrained on output`) (repaired):
    `output_dynamics_horizon_zero`, `output_dynamics_horizon_zero_eq`,
    `ockoopman_output_dynamics_horizon_zero`.

## Formalization Notes

- In `theorems/theorem_category.tex` (second corollary following
  `theorem: observable constrained on output`), the printed closed-loop output dynamics writes
  `W_{ho} K (W_{ho}ᵀ W_{ho})⁻¹ W_{ho}ᵀ y_k` (for `p > n_o`) and `W_{ho} K W_{ho}⁻¹ y_k`
  (for `p = n_o`), using the full Koopman matrix `K ∈ ℝ^{n_L × n_L}` instead of the observable
  subsystem matrix `K_o ∈ ℝ^{n_o × n_o}`. When `n_o < n_L`, `W_{ho} K` is not conformable
  (`n_o ≠ n_L`). Even when `n_o = n_L`, `W_{ho} = W_h T` and `K_o = T⁻¹ K T`, so `W_{ho} K W_{ho}⁻¹`
  differs from the true operator `W_{ho} K_o W_{ho}⁻¹` whenever the similarity transformation `T`
  does not commute with `K` (witnessed by `corollary2_printed_K_counterexample`).
-/

@[expose] public section

open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2106_15091

/-! ### 1. Time-Delay Embedded Outputs and Finite-Horizon Observability Matrices -/

section TimeDelayEmbeddings

/-- Time-delay embedded output vector `[h(x), h(f(x)), ..., h(f^[N](x))]` in `ℝ^{(N + 1) * p}`,
indexed via `finProdFinEquiv : Fin (N + 1) × Fin p ≃ Fin ((N + 1) * p)`. -/
def delayEmbeddedOutput {n p : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    Fin ((N + 1) * p) → ℝ :=
  fun i ↦ h (f^[((finProdFinEquiv.symm i).1 : ℕ)] x) (finProdFinEquiv.symm i).2

/-- Definitional unfolding of `delayEmbeddedOutput`. -/
theorem delayEmbeddedOutput_def {n p : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    delayEmbeddedOutput h f N x =
      fun i ↦ h (f^[((finProdFinEquiv.symm i).1 : ℕ)] x) (finProdFinEquiv.symm i).2 := rfl

/-- Entrywise evaluation of `delayEmbeddedOutput`. -/
@[simp, grind =]
theorem delayEmbeddedOutput_apply {n p : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ) (i : Fin ((N + 1) * p)) :
    delayEmbeddedOutput h f N x i =
      h (f^[((finProdFinEquiv.symm i).1 : ℕ)] x) (finProdFinEquiv.symm i).2 := rfl

/-- Block-row evaluation of `delayEmbeddedOutput` at `finProdFinEquiv (k, j)`. -/
theorem delayEmbeddedOutput_finProdFinEquiv {n p : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ)
    (k : Fin (N + 1)) (j : Fin p) :
    delayEmbeddedOutput h f N x (finProdFinEquiv (k, j)) = h (f^[(k : ℕ)] x) j := by
  simp

/-- Bridge between `delayEmbeddedOutput` and `outputTrajectory`. -/
theorem delayEmbeddedOutput_finProdFinEquiv_eq_outputTrajectory {n p : ℕ}
    (h : (Fin n → ℝ) → (Fin p → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ)
    (k : Fin (N + 1)) (j : Fin p) :
    delayEmbeddedOutput h f N x (finProdFinEquiv (k, j)) =
      outputTrajectory f h x (k : ℕ) j := by
  rw [delayEmbeddedOutput_finProdFinEquiv, outputTrajectory_def, stateTrajectory_def]

/-- Finite-horizon observability matrix stacking `Who, Who * Ko, ..., Who * Ko^N` into a
`((N + 1) * p) × n_o` matrix indexed via `finProdFinEquiv`. -/
def horizonObservabilityMatrix {n_o p : ℕ} (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ) (N : ℕ) :
    Matrix (Fin ((N + 1) * p)) (Fin n_o) ℝ :=
  Matrix.of fun i j ↦
    (Who * Ko ^ ((finProdFinEquiv.symm i).1 : ℕ)) (finProdFinEquiv.symm i).2 j

/-- Definitional unfolding of `horizonObservabilityMatrix`. -/
theorem horizonObservabilityMatrix_def {n_o p : ℕ} (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ) (N : ℕ) :
    horizonObservabilityMatrix Ko Who N =
      Matrix.of fun i j ↦
        (Who * Ko ^ ((finProdFinEquiv.symm i).1 : ℕ)) (finProdFinEquiv.symm i).2 j := rfl

/-- Entrywise evaluation of `horizonObservabilityMatrix`. -/
@[simp, grind =]
theorem horizonObservabilityMatrix_apply {n_o p : ℕ} (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ) (N : ℕ)
    (i : Fin ((N + 1) * p)) (j : Fin n_o) :
    horizonObservabilityMatrix Ko Who N i j =
      (Who * Ko ^ ((finProdFinEquiv.symm i).1 : ℕ)) (finProdFinEquiv.symm i).2 j := rfl

/-- Action of `horizonObservabilityMatrix Ko Who N` on a state vector `v : Fin n_o → ℝ`. -/
theorem horizonObservabilityMatrix_mulVec_apply {n_o p : ℕ} (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ) (N : ℕ) (v : Fin n_o → ℝ)
    (i : Fin ((N + 1) * p)) :
    (horizonObservabilityMatrix Ko Who N *ᵥ v) i =
      ((Who * Ko ^ ((finProdFinEquiv.symm i).1 : ℕ)) *ᵥ v) (finProdFinEquiv.symm i).2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Block-row evaluation of `(horizonObservabilityMatrix Ko Who N) *ᵥ v` at
`finProdFinEquiv (k, j)`. -/
theorem horizonObservabilityMatrix_mulVec_finProdFinEquiv {n_o p : ℕ}
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ) (Who : Matrix (Fin p) (Fin n_o) ℝ) (N : ℕ)
    (v : Fin n_o → ℝ) (k : Fin (N + 1)) (j : Fin p) :
    (horizonObservabilityMatrix Ko Who N *ᵥ v) (finProdFinEquiv (k, j)) =
      ((Who * Ko ^ (k : ℕ)) *ᵥ v) j := by
  rw [horizonObservabilityMatrix_mulVec_apply]
  simp

/-- Canonical block-partition equivalence `Fin n_o ⊕ Fin (nL - n_o) ≃ Fin nL` placing the `n_o`
observable coordinates before the `nL - n_o` unobservable coordinates. -/
def observableBlockEquiv {nL n_o : ℕ} (hn_o : n_o ≤ nL) :
    Fin n_o ⊕ Fin (nL - n_o) ≃ Fin nL :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn_o))

/-- Definitional unfolding of `observableBlockEquiv`. -/
theorem observableBlockEquiv_def {nL n_o : ℕ} (hn_o : n_o ≤ nL) :
    observableBlockEquiv hn_o = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn_o)) := rfl

/-- Left-summand evaluation of `observableBlockEquiv`. -/
@[simp, grind =]
theorem observableBlockEquiv_inl {nL n_o : ℕ} (hn_o : n_o ≤ nL) (i : Fin n_o) :
    observableBlockEquiv hn_o (Sum.inl i) =
      Fin.cast (Nat.add_sub_of_le hn_o) (Fin.castAdd (nL - n_o) i) := rfl

/-- Right-summand evaluation of `observableBlockEquiv`. -/
@[simp, grind =]
theorem observableBlockEquiv_inr {nL n_o : ℕ} (hn_o : n_o ≤ nL) (j : Fin (nL - n_o)) :
    observableBlockEquiv hn_o (Sum.inr j) =
      Fin.cast (Nat.add_sub_of_le hn_o) (Fin.natAdd n_o j) := rfl

private theorem eval_submatrix_mulVec_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℝ) (v : β → ℝ) :
    (A.submatrix e e) *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun b ↦ A (e a) b * v b

private theorem eval_submatrix_id_mulVec_equiv {γ α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (B : Matrix γ β ℝ) (v : β → ℝ) :
    (B.submatrix id e) *ᵥ (v ∘ e) = B *ᵥ v := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact Equiv.sum_comp e fun b ↦ B c b * v b

private theorem observableBlockEquiv_coord_eq {nL n_o : ℕ} (hn_o : n_o ≤ nL)
    (v : Fin nL → ℝ) (u : Fin n_o → ℝ) (w : Fin (nL - n_o) → ℝ)
    (hv : v ∘ Fin.cast (Nat.add_sub_of_le hn_o) = Fin.append u w) :
    v ∘ observableBlockEquiv hn_o = Sum.elim u w := by
  ext s
  have hcomp := congrFun hv (finSumFinEquiv s)
  cases s with
  | inl i => simpa [observableBlockEquiv_inl, finSumFinEquiv] using hcomp
  | inr j => simpa [observableBlockEquiv_inr, finSumFinEquiv] using hcomp

/-- Extracting the observable subsystem dynamics `ψ_o(f(x)) = K_o *ᵥ ψ_o(x)` and output law
`h(x) = W_{ho} *ᵥ ψ_o(x)` on a forward-invariant set `M` from a block-lower-triangular OC-KO
similarity transformation. -/
theorem ockoopman_observable_subsystem_eq {n p nL n_o : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (hn_o : n_o ≤ nL)
    (T : Matrix (Fin nL) (Fin nL) ℝ) (hT : IsUnit T.det)
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
    (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ)
    (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
    (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ))
    (hK : (T⁻¹ * R.K * T).submatrix (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
      Matrix.fromBlocks Ko 0 Kobar K22)
    (hWh : (R.Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0)
    (hψ : ∀ x ∈ M, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
      Fin.append (ψo x) (ψoBar x)) :
    (∀ x ∈ M, ψo (f x) = Ko *ᵥ ψo x) ∧ (∀ x ∈ M, h x = Who *ᵥ ψo x) := by
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  let e := observableBlockEquiv hn_o
  have hvec : ∀ x ∈ M, (T⁻¹ *ᵥ R.ψ x) ∘ e = Sum.elim (ψo x) (ψoBar x) :=
    fun x hx ↦ observableBlockEquiv_coord_eq hn_o _ _ _ (hψ x hx)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hk_eq : T⁻¹ *ᵥ R.ψ (f x) = (T⁻¹ * R.K * T) *ᵥ (T⁻¹ *ᵥ R.ψ x) := by
      calc
        T⁻¹ *ᵥ R.ψ (f x) = T⁻¹ *ᵥ (R.K *ᵥ R.ψ x) := by rw [R.koopman_eq x hx]
        _ = (T⁻¹ * R.K * (T * T⁻¹)) *ᵥ R.ψ x := by
          rw [hTTinv, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = (T⁻¹ * R.K * T) *ᵥ (T⁻¹ *ᵥ R.ψ x) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hsub : (T⁻¹ *ᵥ R.ψ (f x)) ∘ e =
        ((T⁻¹ * R.K * T).submatrix e e) *ᵥ ((T⁻¹ *ᵥ R.ψ x) ∘ e) := by
      rw [hk_eq, eval_submatrix_mulVec_equiv]
    rw [hvec (f x) (hf hx), hvec x hx, hK, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero] at hsub
    ext i
    simpa using congrFun hsub (Sum.inl i)
  · have hw_eq : h x = (R.Wh * T) *ᵥ (T⁻¹ *ᵥ R.ψ x) := by
      rw [R.output_eq x hx, Matrix.mulVec_mulVec, Matrix.mul_assoc R.Wh T T⁻¹,
        hTTinv, Matrix.mul_one]
    rw [hw_eq, ← eval_submatrix_id_mulVec_equiv e (R.Wh * T) (T⁻¹ *ᵥ R.ψ x), hWh,
      hvec x hx, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero]

private theorem delayEmbeddedOutput_eq_of_subsystem {n p m : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (hf : Set.MapsTo f M M) (ψ' : (Fin n → ℝ) → (Fin m → ℝ))
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin m) ℝ)
    (hψ' : ∀ x ∈ M, ψ' (f x) = A *ᵥ ψ' x) (hh : ∀ x ∈ M, h x = C *ᵥ ψ' x) (N : ℕ) :
    ∀ x ∈ M, delayEmbeddedOutput h f N x = horizonObservabilityMatrix A C N *ᵥ ψ' x := by
  have hiter : ∀ (k : ℕ) {x : Fin n → ℝ}, x ∈ M →
      f^[k] x ∈ M ∧ ψ' (f^[k] x) = (A ^ k) *ᵥ ψ' x := by
    intro k x hx
    induction k with
    | zero => simp [hx]
    | succ k ih =>
      obtain ⟨hkM, hkeq⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨hf hkM, ?_⟩
      rw [hψ' _ hkM, hkeq, Matrix.mulVec_mulVec, pow_succ']
  intro x hx
  ext i
  rw [delayEmbeddedOutput_apply, horizonObservabilityMatrix_mulVec_apply]
  obtain ⟨hkM, hkeq⟩ := hiter ((finProdFinEquiv.symm i).1 : ℕ) hx
  rw [hh _ hkM, hkeq, Matrix.mulVec_mulVec]

/-- Along any forward-invariant domain `M`, the time-delay embedded output equals the stacked
finite-horizon observability matrix times the observable coordinates `ψ_o(x)`. -/
theorem delayEmbeddedOutput_eq_observabilityMatrix_mulVec {n p nL n_o : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (hn_o : n_o ≤ nL)
    (T : Matrix (Fin nL) (Fin nL) ℝ) (hT : IsUnit T.det)
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
    (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ)
    (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
    (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ))
    (hK : (T⁻¹ * R.K * T).submatrix (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
      Matrix.fromBlocks Ko 0 Kobar K22)
    (hWh : (R.Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0)
    (hψ : ∀ x ∈ M, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
      Fin.append (ψo x) (ψoBar x)) (N : ℕ) :
    ∀ x ∈ M, delayEmbeddedOutput h f N x = horizonObservabilityMatrix Ko Who N *ᵥ ψo x := by
  obtain ⟨hKo, hWho⟩ :=
    ockoopman_observable_subsystem_eq R hf hn_o T hT Ko Kobar K22 Who ψo ψoBar hK hWh hψ
  exact delayEmbeddedOutput_eq_of_subsystem hf ψo Ko Who hKo hWho N

/-- Direct (untransformed) time-delay output identity `delayEmbeddedOutput h f N x = O_N *ᵥ R.ψ x`
for an `OCKoopmanRep` on a forward-invariant domain `M`. -/
theorem delayEmbeddedOutput_eq_observabilityMatrix_mulVec_direct {n p nL : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (N : ℕ) :
    ∀ x ∈ M, delayEmbeddedOutput h f N x = horizonObservabilityMatrix R.K R.Wh N *ᵥ R.ψ x :=
  delayEmbeddedOutput_eq_of_subsystem hf R.ψ R.K R.Wh R.koopman_eq R.output_eq N

end TimeDelayEmbeddings

/-! ### 2. Observable Canonical Decomposition and Smooth Conjugacy -/

section ObservableDecompositionConjugacy

private theorem rank_horizonObservabilityMatrix_pred_eq_of_isObservable {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin m) ℝ)
    (hobs : Matrix.IsObservable A C) :
    (horizonObservabilityMatrix A C (Nat.pred m)).rank = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero
      (by simpa using (horizonObservabilityMatrix A C 0).rank_le_card_width)
  · have hsucc : Nat.pred m + 1 = m := Nat.succ_pred_eq_of_pos hm
    let eqm : Fin (Nat.pred m + 1) ≃ Fin (Fintype.card (Fin m)) :=
      finCongr (hsucc.trans (Fintype.card_fin m).symm)
    let erow : Fin ((Nat.pred m + 1) * p) ≃ Fin (Fintype.card (Fin m)) × Fin p :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr eqm (Equiv.refl (Fin p)))
    have hsub : (Matrix.observabilityMatrix A C).submatrix erow (Equiv.refl (Fin m)) =
        horizonObservabilityMatrix A C (Nat.pred m) := by
      ext i j
      simp [erow, eqm, Matrix.observabilityMatrix_apply, horizonObservabilityMatrix_apply]
    have hrank : Matrix.observabilityRank A C = m := by
      simpa using (Matrix.observabilityRank_eq_card_iff_isObservable A C).mpr hobs
    rw [← hsub, Matrix.rank_submatrix, ← Matrix.observabilityRank_eq_rank, hrank]

private theorem isUnit_det_transpose_mul_self_of_rank_eq {q m : ℕ}
    (O : Matrix (Fin q) (Fin m) ℝ) (hO : O.rank = m) :
    IsUnit (Oᵀ * O).det := by
  have hrank : (Oᵀ * O).rank = Fintype.card (Fin m) := by
    rw [Matrix.rank_transpose_mul_self, hO, Fintype.card_fin]
  exact (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.mulVec_injective_iff_isUnit.1 ((Matrix.rank_eq_card_iff_mulVec_injective _).1 hrank))

private noncomputable def matrixLinearEquiv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toLinearMap := A.mulVecLin
  invFun := A⁻¹.mulVec
  left_inv x := by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA]
  right_inv y := by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA]

private noncomputable def matrixSmoothDiffeo {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) :
    (Fin m → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin m → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ (Fin m → ℝ) :=
  linearEquivToSmoothDiffeo (matrixLinearEquiv A hA)

private theorem matrixSmoothDiffeo_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) (u : Fin m → ℝ) :
    matrixSmoothDiffeo A hA u = A *ᵥ u := by
  rw [matrixSmoothDiffeo, linearEquivToSmoothDiffeo_apply]
  rfl

private theorem matrixSmoothDiffeo_symm_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) (v : Fin m → ℝ) :
    (matrixSmoothDiffeo A hA).symm v = A⁻¹ *ᵥ v := by
  rw [matrixSmoothDiffeo, linearEquivToSmoothDiffeo_symm_apply]
  rfl

private theorem matrixSmoothDiffeo_isSmoothConjugacy {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) :
    (matrixSmoothDiffeo A hA).IsSmoothConjugacy (B *ᵥ ·) (fun z' ↦ (A * B * A⁻¹) *ᵥ z') := by
  rw [Diffeomorph.isSmoothConjugacy_iff]
  intro u
  dsimp only
  rw [matrixSmoothDiffeo_apply, matrixSmoothDiffeo_apply, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc (A * B) A⁻¹ A, Matrix.nonsing_inv_mul A hA,
    Matrix.mul_one]

private theorem observable_subsystem_diffeo_conjugate {m p n : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (hf : Set.MapsTo f M M) (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin m) ℝ)
    (ψ' : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ' : ∀ x ∈ M, ψ' (f x) = A *ᵥ ψ' x) (hh : ∀ x ∈ M, h x = C *ᵥ ψ' x)
    (hobs : Matrix.IsObservable A C) :
    let N := Nat.pred m
    ∃ (Wψ : Matrix (Fin m) (Fin ((N + 1) * p)) ℝ)
      (H : (Fin m → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin m → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ (Fin m → ℝ)),
      let O := horizonObservabilityMatrix A C N
      let H_mat := Wψ * O
      let z : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ Wψ *ᵥ delayEmbeddedOutput h f N x
      Wψ = Oᵀ ∧
      IsUnit H_mat.det ∧
      (∀ u, H u = H_mat *ᵥ u) ∧
      (∀ v, H.symm v = H_mat⁻¹ *ᵥ v) ∧
      (∀ x ∈ M, z x = H_mat *ᵥ ψ' x) ∧
      (∀ x ∈ M, z x = H (ψ' x)) ∧
      (∀ x ∈ M, ψ' x = H.symm (z x)) ∧
      H.IsSmoothConjugacy (A *ᵥ ·) (fun z' ↦ (H_mat * A * H_mat⁻¹) *ᵥ z') ∧
      (∀ x ∈ M, z (f x) = (H_mat * A * H_mat⁻¹) *ᵥ z x) ∧
      (∀ (𝕜 : Type) [Field 𝕜] (lam : 𝕜),
        Nonempty
          ({φ₂ : (Fin m → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (fun z' ↦ (H_mat * A * H_mat⁻¹) *ᵥ z') lam φ₂} ≃
          {φ₁ : (Fin m → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (A *ᵥ ·) lam φ₁})) := by
  intro N
  let O := horizonObservabilityMatrix A C N
  let Wψ : Matrix (Fin m) (Fin ((N + 1) * p)) ℝ := Oᵀ
  let H_mat : Matrix (Fin m) (Fin m) ℝ := Wψ * O
  have hOrank : O.rank = m := rank_horizonObservabilityMatrix_pred_eq_of_isObservable A C hobs
  have hHdet : IsUnit H_mat.det := isUnit_det_transpose_mul_self_of_rank_eq O hOrank
  let H := matrixSmoothDiffeo H_mat hHdet
  have hz_eq : ∀ x ∈ M, Wψ *ᵥ delayEmbeddedOutput h f N x = H_mat *ᵥ ψ' x := by
    intro x hx
    rw [delayEmbeddedOutput_eq_of_subsystem hf ψ' A C hψ' hh N x hx, Matrix.mulVec_mulVec]
  have hconj : H.IsSmoothConjugacy (A *ᵥ ·) (fun z' ↦ (H_mat * A * H_mat⁻¹) *ᵥ z') :=
    matrixSmoothDiffeo_isSmoothConjugacy H_mat A hHdet
  refine ⟨Wψ, H, rfl, hHdet, matrixSmoothDiffeo_apply H_mat hHdet,
    matrixSmoothDiffeo_symm_apply H_mat hHdet, hz_eq, fun x hx ↦ ?_, fun x hx ↦ ?_,
    hconj, fun x hx ↦ ?_, fun 𝕜 _ lam ↦ ⟨eigenfunctionEquivOfDiffeoConjugate hconj lam⟩⟩
  · dsimp only
    rw [hz_eq x hx, matrixSmoothDiffeo_apply]
  · dsimp only
    rw [hz_eq x hx, ← matrixSmoothDiffeo_apply H_mat hHdet, H.symm_apply_apply]
  · dsimp only
    rw [hz_eq (f x) (hf hx), hψ' x hx, ← matrixSmoothDiffeo_apply H_mat hHdet,
      hconj.eq (ψ' x), matrixSmoothDiffeo_apply, ← hz_eq x hx]

private theorem pow_conjugate_eq_of_isUnit {m : ℕ} (T K : Matrix (Fin m) (Fin m) ℝ)
    (hT : IsUnit T.det) (k : ℕ) :
    T * (T⁻¹ * K * T) ^ k = K ^ k * T := by
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      T * (T⁻¹ * K * T) ^ (k + 1) = T * ((T⁻¹ * K * T) * (T⁻¹ * K * T) ^ k) := by rw [pow_succ']
      _ = (T * T⁻¹) * K * (T * (T⁻¹ * K * T) ^ k) := by simp only [Matrix.mul_assoc]
      _ = K * (K ^ k * T) := by rw [hTTinv, Matrix.one_mul, ih]
      _ = K ^ (k + 1) * T := by rw [← Matrix.mul_assoc, pow_succ']

private theorem isObservable_of_observableBlockDecomp {nL n_o p : ℕ} (hn_o : n_o ≤ nL)
    (K : Matrix (Fin nL) (Fin nL) ℝ) (Wh : Matrix (Fin p) (Fin nL) ℝ)
    (hrank : Matrix.observabilityRank K Wh = n_o)
    (T : Matrix (Fin nL) (Fin nL) ℝ) (hT : IsUnit T.det)
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
    (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ)
    (hK : (T⁻¹ * K * T).submatrix (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
      Matrix.fromBlocks Ko 0 Kobar K22)
    (hWh : (Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0) :
    Matrix.IsObservable Ko Who ∧ Matrix.observabilityRank Ko Who = n_o := by
  let e := observableBlockEquiv hn_o
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  have htop_pow : ∀ (u : Fin n_o → ℝ) (w : Fin (nL - n_o) → ℝ) (k : ℕ),
      ((((T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)) ∘ e) ∘ Sum.inl) = (Ko ^ k) *ᵥ u := by
    intro u w k
    induction k with
    | zero =>
      ext i
      simp
    | succ k ih =>
      let vk : Fin nL → ℝ := (T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)
      have hsucc : (T⁻¹ * K * T) ^ (k + 1) *ᵥ (Sum.elim u w ∘ e.symm) = (T⁻¹ * K * T) *ᵥ vk := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      have hsub : (((T⁻¹ * K * T) *ᵥ vk) ∘ e) =
          ((T⁻¹ * K * T).submatrix e e) *ᵥ (vk ∘ e) :=
        (eval_submatrix_mulVec_equiv e (T⁻¹ * K * T) vk).symm
      rw [hsucc, hsub, hK, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
      ext i
      change (Ko *ᵥ ((vk ∘ e) ∘ Sum.inl)) i = ((Ko ^ (k + 1)) *ᵥ u) i
      dsimp only [vk]
      rw [ih, Matrix.mulVec_mulVec, pow_succ']
  have hobs_eval : ∀ (u : Fin n_o → ℝ) (w : Fin (nL - n_o) → ℝ) (k : ℕ),
      (Wh * K ^ k) *ᵥ (T *ᵥ (Sum.elim u w ∘ e.symm)) = (Who * Ko ^ k) *ᵥ u := by
    intro u w k
    calc
      (Wh * K ^ k) *ᵥ (T *ᵥ (Sum.elim u w ∘ e.symm))
          = (Wh * (K ^ k * T)) *ᵥ (Sum.elim u w ∘ e.symm) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Wh * (T * (T⁻¹ * K * T) ^ k)) *ᵥ (Sum.elim u w ∘ e.symm) := by
        rw [pow_conjugate_eq_of_isUnit T K hT k]
      _ = (Wh * T) *ᵥ ((T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)) := by
        rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ((Wh * T).submatrix id e) *ᵥ
            (((T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)) ∘ e) := by
        rw [eval_submatrix_id_mulVec_equiv]
      _ = (Matrix.fromCols Who (0 : Matrix (Fin p) (Fin (nL - n_o)) ℝ)) *ᵥ
            (((T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)) ∘ e) := by
        rw [hWh]
      _ = Who *ᵥ ((((T⁻¹ * K * T) ^ k *ᵥ (Sum.elim u w ∘ e.symm)) ∘ e) ∘ Sum.inl) := by
        rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
      _ = (Who * Ko ^ k) *ᵥ u := by
        rw [htop_pow u w k, Matrix.mulVec_mulVec]
  let liftUnobs : (Fin (nL - n_o) → ℝ) →ₗ[ℝ] (Fin nL → ℝ) :=
    { toFun := fun w ↦ T *ᵥ (Sum.elim (0 : Fin n_o → ℝ) w ∘ e.symm)
      map_add' := fun w₁ w₂ ↦ by
        have hsum : Sum.elim (0 : Fin n_o → ℝ) (w₁ + w₂) ∘ e.symm =
            Sum.elim (0 : Fin n_o → ℝ) w₁ ∘ e.symm +
              Sum.elim (0 : Fin n_o → ℝ) w₂ ∘ e.symm := by
          ext i
          rcases he : e.symm i with a | b <;> simp [he]
        rw [hsum, Matrix.mulVec_add]
      map_smul' := fun c w ↦ by
        have hsm : Sum.elim (0 : Fin n_o → ℝ) (c • w) ∘ e.symm =
            c • (Sum.elim (0 : Fin n_o → ℝ) w ∘ e.symm) := by
          ext i
          rcases he : e.symm i with a | b <;> simp [he]
        rw [hsm, Matrix.mulVec_smul, RingHom.id_apply] }
  have hinj : Function.Injective liftUnobs := by
    intro w₁ w₂ hw
    have hmul : T⁻¹ *ᵥ liftUnobs w₁ = T⁻¹ *ᵥ liftUnobs w₂ := congrArg (T⁻¹ *ᵥ ·) hw
    simp only [liftUnobs, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, hTinvT,
      Matrix.one_mulVec] at hmul
    ext j
    have hj := congrFun hmul (e (Sum.inr j))
    simpa using hj
  have hle : LinearMap.range liftUnobs ≤ Matrix.unobservableSubmodule K Wh := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro k
    change (Wh * K ^ k) *ᵥ (T *ᵥ (Sum.elim (0 : Fin n_o → ℝ) w ∘ e.symm)) = 0
    rw [hobs_eval 0 w k, Matrix.mulVec_zero]
  have hfinrank_range : Module.finrank ℝ (LinearMap.range liftUnobs) = nL - n_o := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfinrank_unobs : Module.finrank ℝ (Matrix.unobservableSubmodule K Wh) = nL - n_o := by
    rw [Matrix.finrank_unobservableSubmodule_eq_sub K Wh, Fintype.card_fin, hrank]
  have heq : LinearMap.range liftUnobs = Matrix.unobservableSubmodule K Wh :=
    Submodule.eq_of_le_of_finrank_eq hle (hfinrank_range.trans hfinrank_unobs.symm)
  have hobs : Matrix.IsObservable Ko Who := by
    rw [Matrix.isObservable_iff, Submodule.eq_bot_iff]
    intro v hv
    have hvmem : T *ᵥ (Sum.elim v 0 ∘ e.symm) ∈ Matrix.unobservableSubmodule K Wh := by
      rw [Matrix.mem_unobservableSubmodule_iff]
      intro k
      rw [hobs_eval v 0 k]
      exact (Matrix.mem_unobservableSubmodule_iff.mp hv) k
    rw [← heq, LinearMap.mem_range] at hvmem
    obtain ⟨w, hw⟩ := hvmem
    have hmul : T⁻¹ *ᵥ liftUnobs w = T⁻¹ *ᵥ (T *ᵥ (Sum.elim v 0 ∘ e.symm)) :=
      congrArg (T⁻¹ *ᵥ ·) hw
    simp only [liftUnobs, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, hTinvT,
      Matrix.one_mulVec] at hmul
    ext i
    have hi := congrFun hmul (e (Sum.inl i))
    simpa using hi.symm
  refine ⟨hobs, ?_⟩
  simpa using (Matrix.observabilityRank_eq_card_iff_isObservable Ko Who).mpr hobs

private def permMatrix {m : ℕ} (σ : Fin m ≃ Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).submatrix σ id

private theorem permMatrix_mul_transpose {m : ℕ} (σ : Fin m ≃ Fin m) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [σ.injective.eq_iff, eq_comm]

private theorem permMatrix_mul_left {m : ℕ} (σ : Fin m ≃ Fin m) (A : Matrix (Fin m) (Fin m) ℝ) :
    permMatrix σ * A = A.submatrix σ id := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private theorem mul_permMatrix_transpose_right {m q : ℕ} (σ : Fin m ≃ Fin m)
    (B : Matrix (Fin q) (Fin m) ℝ) :
    B * (permMatrix σ)ᵀ = B.submatrix id σ := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private theorem fromBlocks_submatrix_sumComm {a b : ℕ}
    (M₁ : Matrix (Fin b) (Fin b) ℝ) (M₂ : Matrix (Fin b) (Fin a) ℝ)
    (M₃ : Matrix (Fin a) (Fin a) ℝ) :
    (Matrix.fromBlocks M₁ M₂ 0 M₃).submatrix (Equiv.sumComm (Fin a) (Fin b))
      (Equiv.sumComm (Fin a) (Fin b)) = Matrix.fromBlocks M₃ 0 M₂ M₁ := by
  ext (i | j) (i' | j') <;> simp

private theorem fromCols_submatrix_sumComm {p a b : ℕ} (G₁ : Matrix (Fin p) (Fin a) ℝ) :
    (Matrix.fromCols (0 : Matrix (Fin p) (Fin b) ℝ) G₁).submatrix id
      (Equiv.sumComm (Fin a) (Fin b)) = Matrix.fromCols G₁ (0 : Matrix (Fin p) (Fin b) ℝ) := by
  ext l (i | j) <;> simp

/-- **Observable canonical decomposition and smooth conjugacy for OC-KO representations**:
given an OC-KO representation `R` on a forward-invariant domain `M`, there exist an invertible
similarity transformation `T` placing the `n_o := observabilityRank R.K R.Wh` observable
coordinates first, block lower-triangular matrices `[K_o, 0; K_{ō}, K_{22}]` and
`[W_{ho}, 0]` with `(K_o, W_{ho})` completely observable, and a projection `W_ψ = Oᵀ` such that
the projected time-delay embedded output `z(x) = W_ψ *ᵥ delayEmbeddedOutput h f N x` and the
observable Koopman coordinates `ψ_o(x)` are `C^∞`-diffeomorphically conjugate via `H(u) = (Oᵀ O) u`,
yielding an exact bijection of Koopman eigenfunctions. -/
theorem ockoopman_observable_decomp_diffeo {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) :
    let n_o := Matrix.observabilityRank R.K R.Wh
    let hn_o : n_o ≤ nL := (Fintype.card_fin nL) ▸ Matrix.observabilityRank_le R.K R.Wh
    let e := observableBlockEquiv hn_o
    let N := Nat.pred n_o
    ∃ (T : Matrix (Fin nL) (Fin nL) ℝ)
      (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
      (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
      (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
      (Who : Matrix (Fin p) (Fin n_o) ℝ)
      (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
      (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ))
      (Wψ : Matrix (Fin n_o) (Fin ((N + 1) * p)) ℝ)
      (H : (Fin n_o → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin n_o → ℝ), 𝓘(ℝ, Fin n_o → ℝ)⟯ (Fin n_o → ℝ)),
      let O := horizonObservabilityMatrix Ko Who N
      let H_mat := Wψ * O
      let z : (Fin n → ℝ) → (Fin n_o → ℝ) := fun x ↦ Wψ *ᵥ delayEmbeddedOutput h f N x
      IsUnit T.det ∧
      (T⁻¹ * R.K * T).submatrix e e = Matrix.fromBlocks Ko 0 Kobar K22 ∧
      (R.Wh * T).submatrix id e = Matrix.fromCols Who 0 ∧
      (∀ x, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
        Fin.append (ψo x) (ψoBar x)) ∧
      Matrix.IsObservable Ko Who ∧
      Matrix.observabilityRank Ko Who = n_o ∧
      Wψ = Oᵀ ∧
      IsUnit H_mat.det ∧
      (∀ u, H u = H_mat *ᵥ u) ∧
      (∀ v, H.symm v = H_mat⁻¹ *ᵥ v) ∧
      (∀ x ∈ M, z x = H_mat *ᵥ ψo x) ∧
      (∀ x ∈ M, z x = H (ψo x)) ∧
      (∀ x ∈ M, ψo x = H.symm (z x)) ∧
      H.IsSmoothConjugacy (Ko *ᵥ ·) (fun z' ↦ (H_mat * Ko * H_mat⁻¹) *ᵥ z') ∧
      (∀ x ∈ M, z (f x) = (H_mat * Ko * H_mat⁻¹) *ᵥ z x) ∧
      (∀ (𝕜 : Type) [Field 𝕜] (lam : 𝕜),
        Nonempty
          ({φ₂ : (Fin n_o → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (fun z' ↦ (H_mat * Ko * H_mat⁻¹) *ᵥ z') lam φ₂} ≃
          {φ₁ : (Fin n_o → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (Ko *ᵥ ·) lam φ₁})) := by
  intro n_o hn_o e N
  let eKal := Matrix.kalmanBlockEquiv hn_o
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ :=
    Matrix.exists_kalman_observable_decomposition R.K R.Wh
  let eSwap : Fin n_o ⊕ Fin (nL - n_o) ≃ Fin nL :=
    (Equiv.sumComm (Fin n_o) (Fin (nL - n_o))).trans eKal
  let σ : Fin nL ≃ Fin nL := e.symm.trans eSwap
  let S : Matrix (Fin nL) (Fin nL) ℝ := permMatrix σ
  have hSS : S * Sᵀ = 1 := permMatrix_mul_transpose σ
  let P' : Matrix (Fin nL) (Fin nL) ℝ := S * P
  have hSdet : IsUnit S.det := Matrix.isUnit_det_of_right_inverse hSS
  have hP'det : IsUnit P'.det := by
    rw [Matrix.det_mul]
    exact hSdet.mul hPdet
  let T : Matrix (Fin nL) (Fin nL) ℝ := P'⁻¹
  have hTinv : T⁻¹ = P' := Matrix.nonsing_inv_nonsing_inv P' hP'det
  have hTdet : IsUnit T.det :=
    Matrix.isUnit_det_of_right_inverse (Matrix.nonsing_inv_mul P' hP'det)
  have hT_eq : T = P⁻¹ * Sᵀ := by
    apply Matrix.inv_eq_right_inv
    calc
      P' * (P⁻¹ * Sᵀ) = S * (P * P⁻¹) * Sᵀ := by simp only [P', Matrix.mul_assoc]
      _ = S * Sᵀ := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
      _ = 1 := hSS
  have hσe : σ ∘ e = eSwap := by
    ext s
    simp [σ]
  have hK : (T⁻¹ * R.K * T).submatrix e e = Matrix.fromBlocks M₃ 0 M₂ M₁ := by
    have hconj : T⁻¹ * R.K * T = (P * R.K * P⁻¹).submatrix σ σ := by
      calc
        T⁻¹ * R.K * T = (S * P) * R.K * (P⁻¹ * Sᵀ) := by rw [hTinv, hT_eq]
        _ = S * (P * R.K * P⁻¹) * Sᵀ := by simp only [Matrix.mul_assoc]
        _ = (P * R.K * P⁻¹).submatrix σ σ := by
          rw [permMatrix_mul_left σ, mul_permMatrix_transpose_right σ]
          ext i j
          rfl
    rw [hconj, Matrix.submatrix_submatrix, hσe]
    have heSwap : ((P * R.K * P⁻¹).submatrix eSwap eSwap) =
        ((P * R.K * P⁻¹).submatrix eKal eKal).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) :=
      rfl
    rw [heSwap, hM, fromBlocks_submatrix_sumComm]
  have hWh : (R.Wh * T).submatrix id e = Matrix.fromCols G₁ 0 := by
    have hprod : R.Wh * T = (R.Wh * P⁻¹).submatrix id σ := by
      rw [hT_eq, ← Matrix.mul_assoc, mul_permMatrix_transpose_right σ]
    rw [hprod, Matrix.submatrix_submatrix, Function.id_comp, hσe]
    have heSwap : ((R.Wh * P⁻¹).submatrix id eSwap) =
        ((R.Wh * P⁻¹).submatrix id eKal).submatrix id (Equiv.sumComm _ _) := rfl
    rw [heSwap, hG, fromCols_submatrix_sumComm]
  let ψo : (Fin n → ℝ) → (Fin n_o → ℝ) := fun x i ↦ (T⁻¹ *ᵥ R.ψ x) (e (Sum.inl i))
  let ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ) := fun x j ↦ (T⁻¹ *ᵥ R.ψ x) (e (Sum.inr j))
  have hψ : ∀ x, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
      Fin.append (ψo x) (ψoBar x) := by
    intro x
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [ψo, e, observableBlockEquiv_inl]
    · simp [ψoBar, e, observableBlockEquiv_inr]
  obtain ⟨hobs, hobs_rank⟩ :=
    isObservable_of_observableBlockDecomp hn_o R.K R.Wh rfl T hTdet M₃ M₂ M₁ G₁ hK hWh
  obtain ⟨hKo_eq, hWho_eq⟩ := ockoopman_observable_subsystem_eq R hf hn_o T hTdet
    M₃ M₂ M₁ G₁ ψo ψoBar hK hWh (fun x _ ↦ hψ x)
  obtain ⟨Wψ, H, hWψ, hHdet, hH_apply, hH_symm, hz_eq, hz_H, hψ_symm, hconj, hzf, heig⟩ :=
    observable_subsystem_diffeo_conjugate hf M₃ G₁ ψo hKo_eq hWho_eq hobs
  exact ⟨T, M₃, M₂, M₁, G₁, ψo, ψoBar, Wψ, H, hTdet, hK, hWh, hψ, hobs, hobs_rank, hWψ, hHdet,
    hH_apply, hH_symm, hz_eq, hz_H, hψ_symm, hconj, hzf, heig⟩

end ObservableDecompositionConjugacy

/-! ### 3. Dimension Obstruction and Full-Observability-Rank Basis Recovery -/

section RemarkAndCorollary1

/-- **Dimension obstruction for unprojected delay embeddings**: whenever `n_o < (N + 1) * p`,
there exists neither a surjective `ℝ`-linear map nor a smooth diffeomorphism from `ℝ^{n_o}` onto
the full time-delay space `ℝ^{(N + 1) * p}`, motivating the projection `W_ψ` back to `ℝ^{n_o}`. -/
theorem delayEmbedding_dim_obstruction {n_o N p : ℕ} (hdim : n_o < (N + 1) * p) :
    (¬ ∃ L : (Fin n_o → ℝ) →ₗ[ℝ] (Fin ((N + 1) * p) → ℝ), Function.Surjective L) ∧
      IsEmpty ((Fin n_o → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin n_o → ℝ),
        𝓘(ℝ, Fin ((N + 1) * p) → ℝ)⟯ (Fin ((N + 1) * p) → ℝ)) := by
  refine ⟨?_, ⟨fun Φ ↦ ?_⟩⟩
  · rintro ⟨L, hsurj⟩
    have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hle := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  · have dΦ := Φ.mfderivToContinuousLinearEquiv (by simp : (⊤ : ℕ∞ω) ≠ 0) (0 : Fin n_o → ℝ)
    have hfin := dΦ.toLinearEquiv.finrank_eq
    have hd1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n_o → ℝ) (0 : Fin n_o → ℝ)) = n_o :=
      Module.finrank_fin_fun ℝ
    have hd2 : Module.finrank ℝ
        (TangentSpace 𝓘(ℝ, Fin ((N + 1) * p) → ℝ) (Φ (0 : Fin n_o → ℝ))) = (N + 1) * p :=
      Module.finrank_fin_fun ℝ
    omega

/-- **Full observability rank basis recovery**: when `Matrix.observabilityRank R.K R.Wh = nL`, the
entire dictionary `R.ψ(x)` is `C^∞`-diffeomorphically conjugate to the projected time-delay
embedded output `z(x) = Oᵀ delayEmbeddedOutput h f N x` via `H(u) = (Oᵀ O) u`, so `z` forms a
complete Koopman observable basis capturing the full dynamics of `R.ψ(x)`. -/
theorem observable_full_basis_of_observabilityRank_eq {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M)
    (hrank : Matrix.observabilityRank R.K R.Wh = nL) :
    let N := Nat.pred nL
    ∃ (Wψ : Matrix (Fin nL) (Fin ((N + 1) * p)) ℝ)
      (H : (Fin nL → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin nL → ℝ), 𝓘(ℝ, Fin nL → ℝ)⟯ (Fin nL → ℝ)),
      let O := horizonObservabilityMatrix R.K R.Wh N
      let H_mat := Wψ * O
      let z : (Fin n → ℝ) → (Fin nL → ℝ) := fun x ↦ Wψ *ᵥ delayEmbeddedOutput h f N x
      Wψ = Oᵀ ∧
      IsUnit H_mat.det ∧
      (∀ u, H u = H_mat *ᵥ u) ∧
      (∀ v, H.symm v = H_mat⁻¹ *ᵥ v) ∧
      (∀ x ∈ M, z x = H_mat *ᵥ R.ψ x) ∧
      (∀ x ∈ M, z x = H (R.ψ x)) ∧
      (∀ x ∈ M, R.ψ x = H.symm (z x)) ∧
      H.IsSmoothConjugacy (R.K *ᵥ ·) (fun z' ↦ (H_mat * R.K * H_mat⁻¹) *ᵥ z') ∧
      (∀ x ∈ M, z (f x) = (H_mat * R.K * H_mat⁻¹) *ᵥ z x) ∧
      (∀ (𝕜 : Type) [Field 𝕜] (lam : 𝕜),
        Nonempty
          ({φ₂ : (Fin nL → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (fun z' ↦ (H_mat * R.K * H_mat⁻¹) *ᵥ z') lam φ₂} ≃
          {φ₁ : (Fin nL → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁})) := by
  have hobs : Matrix.IsObservable R.K R.Wh :=
    (Matrix.observabilityRank_eq_card_iff_isObservable R.K R.Wh).mp (by simpa using hrank)
  exact observable_subsystem_diffeo_conjugate hf R.K R.Wh R.ψ R.koopman_eq R.output_eq hobs

end RemarkAndCorollary1

/-! ### 4. Horizon-Zero Output Dynamics and Counterexample for the Printed `K` Formula -/

section Corollary2AndErratum

/-- **Repaired horizon-zero output dynamics (general full-column-rank case)**: when `W_{ho}` has
full column rank `n_o` (so `N = 0` suffices in the observable decomposition), `W_{ho}ᵀ * W_{ho}` is
invertible and the output evolves autonomously via the observable block `K_o` as
`h(f(x)) = (W_{ho} * K_o * (W_{ho}ᵀ * W_{ho})⁻¹ * W_{ho}ᵀ) *ᵥ h(x)` for all `x ∈ M`. -/
theorem output_dynamics_horizon_zero {n p nL n_o : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (hn_o : n_o ≤ nL)
    (T : Matrix (Fin nL) (Fin nL) ℝ) (hT : IsUnit T.det)
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
    (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
    (Who : Matrix (Fin p) (Fin n_o) ℝ)
    (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
    (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ))
    (hK : (T⁻¹ * R.K * T).submatrix (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
      Matrix.fromBlocks Ko 0 Kobar K22)
    (hWh : (R.Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0)
    (hψ : ∀ x ∈ M, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
      Fin.append (ψo x) (ψoBar x))
    (hWho_rank : Who.rank = n_o) :
    n_o ≤ p ∧
      IsUnit (Whoᵀ * Who).det ∧
      ∀ x ∈ M, h (f x) = (Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x := by
  have hle : n_o ≤ p := by
    rw [← hWho_rank]
    exact Who.rank_le_height
  have hdet : IsUnit (Whoᵀ * Who).det := isUnit_det_transpose_mul_self_of_rank_eq Who hWho_rank
  have hlinv : (Whoᵀ * Who)⁻¹ * (Whoᵀ * Who) = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨hKo, hWho⟩ :=
    ockoopman_observable_subsystem_eq R hf hn_o T hT Ko Kobar K22 Who ψo ψoBar hK hWh hψ
  refine ⟨hle, hdet, fun x hx ↦ ?_⟩
  rw [hWho (f x) (hf hx), hKo x hx, hWho x hx]
  calc
    Who *ᵥ (Ko *ᵥ ψo x) = (Who * Ko) *ᵥ ψo x := by rw [Matrix.mulVec_mulVec]
    _ = (Who * Ko * ((Whoᵀ * Who)⁻¹ * (Whoᵀ * Who))) *ᵥ ψo x := by rw [hlinv, Matrix.mul_one]
    _ = (Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ (Who *ᵥ ψo x) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- **Repaired horizon-zero output dynamics (square case `p = n_o`)**: when `W_{ho}` is square of
full rank `n_o`, `W_{ho}` is invertible and the output evolves as
`h(f(x)) = (W_{ho} * K_o * W_{ho}⁻¹) *ᵥ h(x)` for all `x ∈ M`. -/
theorem output_dynamics_horizon_zero_eq {n nL n_o : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin n_o → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (hn_o : n_o ≤ nL)
    (T : Matrix (Fin nL) (Fin nL) ℝ) (hT : IsUnit T.det)
    (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
    (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
    (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
    (Who : Matrix (Fin n_o) (Fin n_o) ℝ)
    (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
    (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ))
    (hK : (T⁻¹ * R.K * T).submatrix (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
      Matrix.fromBlocks Ko 0 Kobar K22)
    (hWh : (R.Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0)
    (hψ : ∀ x ∈ M, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
      Fin.append (ψo x) (ψoBar x))
    (hWho_rank : Who.rank = n_o) :
    IsUnit Who.det ∧ ∀ x ∈ M, h (f x) = (Who * Ko * Who⁻¹) *ᵥ h x := by
  have hWho_det : IsUnit Who.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1
      ((Matrix.rank_eq_card_iff_mulVec_injective Who).1 (by simpa using hWho_rank)))
  have hlinv : Who⁻¹ * Who = 1 := Matrix.nonsing_inv_mul Who hWho_det
  obtain ⟨hKo, hWho⟩ :=
    ockoopman_observable_subsystem_eq R hf hn_o T hT Ko Kobar K22 Who ψo ψoBar hK hWh hψ
  refine ⟨hWho_det, fun x hx ↦ ?_⟩
  rw [hWho (f x) (hf hx), hKo x hx, hWho x hx]
  calc
    Who *ᵥ (Ko *ᵥ ψo x) = (Who * Ko) *ᵥ ψo x := by rw [Matrix.mulVec_mulVec]
    _ = (Who * Ko * (Who⁻¹ * Who)) *ᵥ ψo x := by rw [hlinv, Matrix.mul_one]
    _ = (Who * Ko * Who⁻¹) *ᵥ (Who *ᵥ ψo x) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- **OC-KO level horizon-zero specialization**: whenever `R.Wh.rank = observabilityRank R.K R.Wh`,
any observable canonical decomposition of `R` satisfies `W_{ho}.rank = n_o`, so `N = 0` already
yields invertible `W_{ho}ᵀ * W_{ho}` and closed-loop output dynamics governed by `K_o`. -/
theorem ockoopman_output_dynamics_horizon_zero {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M)
    (hrank : R.Wh.rank = Matrix.observabilityRank R.K R.Wh) :
    let n_o := Matrix.observabilityRank R.K R.Wh
    let hn_o : n_o ≤ nL := (Fintype.card_fin nL) ▸ Matrix.observabilityRank_le R.K R.Wh
    let e := observableBlockEquiv hn_o
    ∃ (T : Matrix (Fin nL) (Fin nL) ℝ)
      (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
      (Kobar : Matrix (Fin (nL - n_o)) (Fin n_o) ℝ)
      (K22 : Matrix (Fin (nL - n_o)) (Fin (nL - n_o)) ℝ)
      (Who : Matrix (Fin p) (Fin n_o) ℝ)
      (ψo : (Fin n → ℝ) → (Fin n_o → ℝ))
      (ψoBar : (Fin n → ℝ) → (Fin (nL - n_o) → ℝ)),
      IsUnit T.det ∧
      (T⁻¹ * R.K * T).submatrix e e = Matrix.fromBlocks Ko 0 Kobar K22 ∧
      (R.Wh * T).submatrix id e = Matrix.fromCols Who 0 ∧
      (∀ x, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
        Fin.append (ψo x) (ψoBar x)) ∧
      Matrix.IsObservable Ko Who ∧
      Who.rank = n_o ∧
      n_o ≤ p ∧
      IsUnit (Whoᵀ * Who).det ∧
      ∀ x ∈ M, h (f x) = (Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x := by
  intro n_o hn_o e
  obtain ⟨T, Ko, Kobar, K22, Who, ψo, ψoBar, _, _, hTdet, hK, hWh, hψ, hobs, _⟩ :=
    ockoopman_observable_decomp_diffeo R hf
  have hWho_rank : Who.rank = n_o := by
    calc
      Who.rank = (Matrix.fromCols Who (0 : Matrix (Fin p) (Fin (nL - n_o)) ℝ)).rank :=
        (Matrix.rank_fromCols_zero_right Who).symm
      _ = ((R.Wh * T).submatrix id e).rank := by rw [hWh]
      _ = (R.Wh * T).rank := Matrix.rank_submatrix _ (Equiv.refl (Fin p)) e
      _ = R.Wh.rank := Matrix.rank_mul_eq_left_of_isUnit_det T R.Wh hTdet
      _ = n_o := hrank
  obtain ⟨hle, hdet, hdyn⟩ := output_dynamics_horizon_zero R hf hn_o T hTdet Ko Kobar K22 Who
    ψo ψoBar hK hWh (fun x _ ↦ hψ x) hWho_rank
  exact ⟨T, Ko, Kobar, K22, Who, ψo, ψoBar, hTdet, hK, hWh, hψ, hobs, hWho_rank, hle, hdet, hdyn⟩

/-- **Counterexample witness for the printed full-`K` formula in the horizon-zero corollary
(`p = n_o`)**: taking `n = p = n_L = n_o = 2` with `K = diag(1, 2)`, `W_h = I_2`, and the valid
similarity transformation `T = [[0, 1], [1, 0]] ≠ I_2` (`K_o = T⁻¹ K T = diag(2, 1)`,
`W_{ho} = W_h T = T`), the repaired formula using `K_o` matches `h(f(x))` everywhere, whereas
replacing `K_o` with the untransformed `R.K` fails at `x₀ = ![1, 0]`. (When `n_o < n_L`,
`W_{ho} K` is not even dimensionally conformable.) -/
theorem corollary2_printed_K_counterexample :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h 2)
      (T Ko Who : Matrix (Fin 2) (Fin 2) ℝ)
      (ψo : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ),
      Set.MapsTo f Set.univ Set.univ ∧
      Matrix.observabilityRank R.K R.Wh = 2 ∧
      IsUnit T.det ∧
      T ≠ 1 ∧
      Ko = T⁻¹ * R.K * T ∧
      Who = R.Wh * T ∧
      (∀ x, ψo x = T⁻¹ *ᵥ R.ψ x) ∧
      Matrix.IsObservable Ko Who ∧
      Who.rank = 2 ∧
      IsUnit Who.det ∧
      (∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), h (f x) = (Who * Ko * Who⁻¹) *ᵥ h x) ∧
      (Who * R.K * Who⁻¹) *ᵥ h x₀ ≠ h (f x₀) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  let Wh : Matrix (Fin 2) (Fin 2) ℝ := 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ K *ᵥ x
  let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ Wh *ᵥ x
  let R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h 2 :=
    { ψ := id
      K := K
      Wh := Wh
      koopman_eq := fun _ _ ↦ rfl
      output_eq := fun _ _ ↦ rfl }
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hTT : T * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hTdet : IsUnit T.det := Matrix.isUnit_det_of_right_inverse hTT
  have hTinv : T⁻¹ = T := Matrix.inv_eq_right_inv hTT
  have hTne : T ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num [T] at h00
  let Ko : Matrix (Fin 2) (Fin 2) ℝ := T⁻¹ * K * T
  let Who : Matrix (Fin 2) (Fin 2) ℝ := Wh * T
  let ψo : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ T⁻¹ *ᵥ x
  have hrankR : Matrix.observabilityRank R.K R.Wh = 2 := by
    have hbot : Matrix.unobservableSubmodule R.K R.Wh = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
      simpa [R, Wh] using hv0
    have hrank_eq :=
      (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot R.K R.Wh).mpr hbot
    simpa using hrank_eq
  have hWhodet : IsUnit Who.det := by simpa [Who, Wh] using hTdet
  have hobsKo : Matrix.IsObservable Ko Who := by
    rw [Matrix.isObservable_iff, Submodule.eq_bot_iff]
    intro v hv
    have hv0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
    have hinj : Function.Injective Who.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).2 hWhodet)
    exact hinj (by simpa using hv0)
  have hWho_rank : Who.rank = 2 := by
    simpa using Matrix.rank_of_isUnit Who ((Matrix.isUnit_iff_isUnit_det _).2 hWhodet)
  have hWho_eq : Who = T := by simp [Who, Wh]
  have hrepaired : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), h (f x) = (Who * Ko * Who⁻¹) *ᵥ h x := by
    intro x _
    have hmat : Who * Ko * Who⁻¹ = K := by
      calc
        Who * Ko * Who⁻¹ = (T * T) * K * (T * T) := by
          simp only [hWho_eq, Ko, hTinv, Matrix.mul_assoc]
        _ = K := by rw [hTT, Matrix.one_mul, Matrix.mul_one]
    rw [hmat]
    simp [f, h, Wh]
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hprinted_ne : (Who * R.K * Who⁻¹) *ᵥ h x₀ ≠ h (f x₀) := by
    intro heq
    have h0 := congrFun heq 0
    rw [hWho_eq, hTinv] at h0
    norm_num [R, K, T, f, h, Wh, x₀, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two] at h0
  exact ⟨f, h, R, T, Ko, Who, ψo, x₀, Set.mapsTo_univ f Set.univ, hrankR, hTdet, hTne, rfl, rfl,
    fun _ ↦ rfl, hobsKo, hWho_rank, hWhodet, hrepaired, hprinted_ne⟩

/-- **Counterexample witness for the printed full-`K` formula in the horizon-zero corollary
(`p > n_o`)**: taking `n = n_L = n_o = 2` and `p = 3` with `K = diag(1, 2)`, `W_h = [I_2; 0]`,
and `T = [[0, 1], [1, 0]] ≠ I_2`, the repaired formula
`W_{ho} K_o (W_{ho}ᵀ W_{ho})⁻¹ W_{ho}ᵀ h(x)` matches `h(f(x))` everywhere, whereas using the
untransformed `R.K` fails at `x₀ = ![1, 0]`. -/
theorem corollary2_printed_K_counterexample_gt :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → (Fin 3 → ℝ))
      (R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h 2)
      (T Ko : Matrix (Fin 2) (Fin 2) ℝ)
      (Who : Matrix (Fin 3) (Fin 2) ℝ)
      (x₀ : Fin 2 → ℝ),
      Set.MapsTo f Set.univ Set.univ ∧
      Matrix.observabilityRank R.K R.Wh = 2 ∧
      IsUnit T.det ∧
      T ≠ 1 ∧
      Ko = T⁻¹ * R.K * T ∧
      Who = R.Wh * T ∧
      Matrix.IsObservable Ko Who ∧
      Who.rank = 2 ∧
      IsUnit (Whoᵀ * Who).det ∧
      (∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
        h (f x) = (Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x) ∧
      (Who * R.K * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x₀ ≠ h (f x₀) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  let Wh : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ K *ᵥ x
  let h : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x ↦ Wh *ᵥ x
  let R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h 2 :=
    { ψ := id
      K := K
      Wh := Wh
      koopman_eq := fun _ _ ↦ rfl
      output_eq := fun _ _ ↦ rfl }
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hTT : T * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hTdet : IsUnit T.det := Matrix.isUnit_det_of_right_inverse hTT
  have hTinv : T⁻¹ = T := Matrix.inv_eq_right_inv hTT
  have hTne : T ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num [T] at h00
  let Ko : Matrix (Fin 2) (Fin 2) ℝ := T⁻¹ * K * T
  let Who : Matrix (Fin 3) (Fin 2) ℝ := Wh * T
  have hWhoTWho : Whoᵀ * Who = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Who, Wh, T, Matrix.mul_apply, Fin.sum_univ_three]
  have hGramDet : IsUnit (Whoᵀ * Who).det := by
    rw [hWhoTWho, Matrix.det_one]
    exact isUnit_one
  have hWho_rank : Who.rank = 2 := by
    have hrank_gram : (Whoᵀ * Who).rank = 2 := by
      rw [hWhoTWho]
      simp
    rwa [Matrix.rank_transpose_mul_self] at hrank_gram
  have hrankR : Matrix.observabilityRank R.K R.Wh = 2 := by
    have hbot : Matrix.unobservableSubmodule R.K R.Wh = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
      ext i
      fin_cases i
      · have h0 := congrFun hv0 0
        simpa [R, Wh, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      · have h1 := congrFun hv0 1
        simpa [R, Wh, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hrank_eq :=
      (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot R.K R.Wh).mpr hbot
    simpa using hrank_eq
  have hobsKo : Matrix.IsObservable Ko Who := by
    rw [Matrix.isObservable_iff, Submodule.eq_bot_iff]
    intro v hv
    have hv0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
    have hinj : Function.Injective Who.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective Who).1 (by simpa using hWho_rank)
    exact hinj (by simpa using hv0)
  have hWhTWh : Whᵀ * Wh = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wh, Matrix.mul_apply, Fin.sum_univ_three]
  have hrepaired : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      h (f x) = (Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x := by
    intro x _
    have hWhoT : Whoᵀ = T * Whᵀ := by
      have hTsym : Tᵀ = T := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [T]
      rw [Matrix.transpose_mul, hTsym]
    have hmat : Who * Ko * (Whoᵀ * Who)⁻¹ * Whoᵀ = Wh * K * Whᵀ := by
      rw [hWhoTWho, inv_one, Matrix.mul_one]
      calc
        Who * Ko * Whoᵀ = (Wh * (T * T)) * K * ((T * T) * Whᵀ) := by
          simp only [Who, Ko, hTinv, hWhoT, Matrix.mul_assoc]
        _ = Wh * K * Whᵀ := by rw [hTT, Matrix.mul_one, Matrix.one_mul]
    rw [hmat]
    simp only [h, f, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc (Wh * K) Whᵀ Wh, hWhTWh, Matrix.mul_one]
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hprinted_ne : (Who * R.K * (Whoᵀ * Who)⁻¹ * Whoᵀ) *ᵥ h x₀ ≠ h (f x₀) := by
    intro heq
    have h0 := congrFun heq 0
    rw [hWhoTWho, inv_one, Matrix.mul_one] at h0
    norm_num [R, K, T, f, h, Wh, Who, x₀, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] at h0
  exact ⟨f, h, R, T, Ko, Who, x₀, Set.mapsTo_univ f Set.univ, hrankR, hTdet, hTne, rfl, rfl,
    hobsKo, hWho_rank, hGramDet, hrepaired, hprinted_ne⟩

end Corollary2AndErratum

end Papers.arxiv_2106_15091
