/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, "Bayesian Optimization over Hybrid Spaces",
arXiv:2106.04682 (v1), https://arxiv.org/abs/2106.04682. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Graph Diffusion Kernel and Hamming-Graph Factorization

Formalization of the graph diffusion matrix and complete-graph / Hamming-graph factorization from
Section 4.2 of *Bayesian Optimization over Hybrid Spaces* (`arXiv:2106.04682v1`), using standard
Lean axioms:

1. **Graph diffusion matrix and heat-ODE / spectral properties**:
   `Papers.arxiv_2106_04682.graphDiffusionMatrix G β = exp (-β • L(G))`, its matrix differential
   equations, symmetry, spectral diagonalization `Φ * diag(exp (-β π)) * Φᵀ`, and strict positive
   definiteness on every finite simple graph
   (`Papers.arxiv_2106_04682.graphDiffusionMatrix_posDef`).
2. **Complete-graph closed form and Hamming box-product factorization**:
   exact evaluation of `exp (-β • L(K_c))` on finite complete graphs
   (`Papers.arxiv_2106_04682.graphDiffusionMatrix_top_apply`), binary specialization
   (`Papers.arxiv_2106_04682.graphDiffusionMatrix_top_two_apply`), identification of the Hamming
   graph with the Cartesian box product of complete graphs
   (`Papers.arxiv_2106_04682.piHammingGraph_eq_piBoxProd`), and Kronecker factorization over the
   multi-coordinate Hamming graph
   (`Papers.arxiv_2106_04682.graphDiffusionMatrix_piHammingGraph_eq_prod`).
3. **Source erratum witness**:
   exact counterexample on `Bool` for every `β : ℝ` recording the missing `1 / 2` normalization
   factor in the source paper's 1D binary closed-form formula
   (`Papers.arxiv_2106_04682.binary_dd_closed_form_erratum`).

## Main declarations

* `Papers.arxiv_2106_04682.graphDiffusionMatrix`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_def`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_zero`
* `Papers.arxiv_2106_04682.hasDerivAt_exp_smul_lapMatrix`
* `Papers.arxiv_2106_04682.hasDerivAt_graphDiffusionMatrix`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_isHermitian`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_spectral`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_posDef`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_apply`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_two_apply`
* `Papers.arxiv_2106_04682.binary_dd_closed_form_erratum`
* `Papers.arxiv_2106_04682.piHammingGraph_eq_piBoxProd`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_piHammingGraph_eq_prod`

## Source correspondence

* `files/technical_section.tex` (`arXiv:2106.04682v1`):
  - Eq. (4.3) line 33:
    `Papers.arxiv_2106_04682.hasDerivAt_exp_smul_lapMatrix`,
    `Papers.arxiv_2106_04682.hasDerivAt_graphDiffusionMatrix`.
  - Eq. (4.4)–(4.5) lines 40–41:
    `Papers.arxiv_2106_04682.graphDiffusionMatrix`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_spectral`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_posDef`.
  - Eq. (4.6) lines 50–56:
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_apply`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_top_two_apply`,
    `Papers.arxiv_2106_04682.binary_dd_closed_form_erratum`,
    `Papers.arxiv_2106_04682.piHammingGraph_eq_piBoxProd`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_piHammingGraph_eq_prod`.

## Formalization Notes

* Eq. (4.6) (`files/technical_section.tex:50-56`) omits the factor `1 / 2` from
  `exp (-β • L(K₂))`; witnessed for all `β : ℝ` by
  `Papers.arxiv_2106_04682.binary_dd_closed_form_erratum`.
-/

public section

namespace Papers.arxiv_2106_04682

open Finset Matrix NormedSpace SimpleGraph
open scoped Matrix.Norms.Operator

/-! ### 1. Matrix Graph Diffusion Kernel, ODE, Spectral Form, and Positivity -/

section GraphDiffusion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The matrix discrete diffusion kernel `exp (-β • L(G))` associated with the combinatorial graph
Laplacian `G.lapMatrix ℝ` of a finite simple graph `G` at bandwidth `β : ℝ`. -/
noncomputable def graphDiffusionMatrix (β : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp ((-β) • G.lapMatrix ℝ)

/-- Definitional unfolding of `Papers.arxiv_2106_04682.graphDiffusionMatrix`. -/
theorem graphDiffusionMatrix_def (β : ℝ) :
    graphDiffusionMatrix G β = NormedSpace.exp ((-β) • G.lapMatrix ℝ) := by
  unfold graphDiffusionMatrix
  rfl

/-- At `β = 0`, the graph diffusion matrix reduces to the identity matrix. -/
@[simp]
theorem graphDiffusionMatrix_zero : graphDiffusionMatrix G 0 = (1 : Matrix V V ℝ) := by
  simp [graphDiffusionMatrix_def]

/-- Matrix differential equation `d/dβ exp (β • L(G)) = L(G) * exp (β • L(G))`. -/
theorem hasDerivAt_exp_smul_lapMatrix (β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • G.lapMatrix ℝ))
      (G.lapMatrix ℝ * NormedSpace.exp (β • G.lapMatrix ℝ)) β :=
  hasDerivAt_exp_smul_const' (G.lapMatrix ℝ) β

/-- Matrix differential equation for the negatively scaled diffusion kernel
`d/dβ exp (-β • L(G)) = -(L(G) * exp (-β • L(G)))`. -/
theorem hasDerivAt_graphDiffusionMatrix (β : ℝ) :
    HasDerivAt (graphDiffusionMatrix G)
      (-(G.lapMatrix ℝ * graphDiffusionMatrix G β)) β := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • G.lapMatrix ℝ))
      ((-1 : ℝ) • (G.lapMatrix ℝ * NormedSpace.exp ((-β) • G.lapMatrix ℝ))) β := by
    have h1 := hasDerivAt_exp_smul_lapMatrix G (-β)
    exact h1.scomp β (hasDerivAt_neg' β)
  refine hcomp.congr_deriv ?_
  simp [graphDiffusionMatrix_def]

/-- `Papers.arxiv_2106_04682.graphDiffusionMatrix G β` is Hermitian (symmetric). -/
theorem graphDiffusionMatrix_isHermitian (β : ℝ) :
    (graphDiffusionMatrix G β).IsHermitian := by
  have hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  exact (hL.smul (IsSelfAdjoint.all (-β))).exp

/-- Spectral diagonalization of the graph diffusion matrix:
`exp (-β • L(G)) = Φ * diagonal (fun i ↦ Real.exp (-β * π i)) * Φᵀ` where `Φ` and `π` are the
unitary eigenvector matrix and real eigenvalues of `G.lapMatrix ℝ`. -/
theorem graphDiffusionMatrix_spectral (β : ℝ) :
    let hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
    let Φ : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
    graphDiffusionMatrix G β =
      Φ * Matrix.diagonal (fun i ↦ Real.exp (-β * hL.eigenvalues i)) * Φᵀ := by
  intro hL Φ
  have hstar : star Φ = Φᵀ := by
    rw [Matrix.star_eq_conjTranspose]
    exact Matrix.conjTranspose_eq_transpose_of_trivial Φ
  have hmul : Φ * Φᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hmul' : Φᵀ * Φ = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hU_unit : IsUnit Φ := ⟨⟨Φ, Φᵀ, hmul, hmul'⟩, rfl⟩
  have hinv : Φ⁻¹ = Φᵀ := Matrix.inv_eq_right_inv hmul
  have hconj : (-β) • G.lapMatrix ℝ =
      Φ * Matrix.diagonal (fun i ↦ -β * hL.eigenvalues i) * Φ⁻¹ := by
    conv_lhs => rw [hL.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (-β) • (Φ * Matrix.diagonal (RCLike.ofReal ∘ hL.eigenvalues) * star Φ) = _
    rw [hstar, ← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2
  rw [graphDiffusionMatrix_def, hconj, Matrix.exp_conj Φ _ hU_unit, Matrix.exp_diagonal, hinv]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Pi.exp_def, Real.exp_eq_exp_ℝ]
  · simp [hij]

/-- On every finite simple graph `G` and every `β : ℝ`,
`Papers.arxiv_2106_04682.graphDiffusionMatrix G β` is strictly positive definite. -/
theorem graphDiffusionMatrix_posDef (β : ℝ) : (graphDiffusionMatrix G β).PosDef := by
  have hL : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ
  have h := Matrix.PosDef.conjTranspose_mul_self (NormedSpace.exp ((-β / 2) • G.lapMatrix ℝ))
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))
  rw [(hL.smul (IsSelfAdjoint.all (-β / 2))).exp.eq,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
    ← add_smul, show (-β / 2 + -β / 2 : ℝ) = -β by ring] at h
  exact h

end GraphDiffusion

/-! ### 2. Complete-Graph Closed Form and Hamming Box Factorization -/

section CompleteAndHamming

private lemma allOnes_sq (α : Type*) [Fintype α] :
    (Matrix.of fun _ _ : α ↦ (1 : ℝ)) * (Matrix.of fun _ _ : α ↦ (1 : ℝ)) =
      (Fintype.card α : ℝ) • Matrix.of fun _ _ : α ↦ (1 : ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma smul_allOnes_pow_succ (α : Type*) [Fintype α] [DecidableEq α] (β : ℝ) (m : ℕ) :
    (β • Matrix.of fun _ _ : α ↦ (1 : ℝ)) ^ (m + 1) =
      (β ^ (m + 1) * (Fintype.card α : ℝ) ^ m) • Matrix.of fun _ _ : α ↦ (1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, allOnes_sq, smul_smul, smul_smul]
    congr 1
    ring

private lemma exp_smul_allOnes_apply {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (x y : α) :
    NormedSpace.exp (β • Matrix.of fun _ _ : α ↦ (1 : ℝ)) x y =
      (if x = y then 1 else 0) +
        (Real.exp (β * (Fintype.card α : ℝ)) - 1) / (Fintype.card α : ℝ) := by
  let c : ℝ := (Fintype.card α : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let J : Matrix α α ℝ := Matrix.of fun _ _ ↦ 1
  have hexp := Matrix.exp_series_hasSum_exp_apply (β • J) x y
  have hshift := (hasSum_nat_add_iff' 1).mpr hexp
  have hdiag : (∑ k ∈ Finset.range 1, (k.factorial⁻¹ : ℚ) • ((β • J) ^ k) x y) =
      if x = y then 1 else 0 := by
    rw [Finset.sum_range_one]
    simp [Matrix.one_apply]
  rw [hdiag] at hshift
  have hexp_c : HasSum (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℝ) * (β * c) ^ (n + 1))
      (Real.exp (β * c) - 1) := by
    have h0 := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (β * c)
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [div_eq_inv_mul]
  have hdiv := hexp_c.div_const c
  have hterm_eq : (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℝ) * (β * c) ^ (n + 1) / c) =
      fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℚ) • ((β • J) ^ (n + 1)) x y := by
    ext n
    rw [smul_allOnes_pow_succ α β n, Matrix.smul_apply, Matrix.of_apply, Rat.smul_def,
      smul_eq_mul, mul_one, Rat.cast_inv, Rat.cast_natCast]
    change ((n + 1).factorial⁻¹ : ℝ) * (β * c) ^ (n + 1) / c =
      ((n + 1).factorial⁻¹ : ℝ) * (β ^ (n + 1) * c ^ n)
    calc ((n + 1).factorial⁻¹ : ℝ) * (β * c) ^ (n + 1) / c
        = (((n + 1).factorial⁻¹ : ℝ) * (β ^ (n + 1) * c ^ n)) * c / c := by
          rw [mul_pow, pow_succ']; ring
      _ = ((n + 1).factorial⁻¹ : ℝ) * (β ^ (n + 1) * c ^ n) := mul_div_cancel_right₀ _ hc
  rw [hterm_eq] at hdiv
  have hsub := hshift.unique hdiv
  linarith

/-- Exact closed-form entry formula for the graph diffusion matrix `exp (-β • L(K_c))` on a
nonempty finite complete graph `(⊤ : SimpleGraph α)` with `c = Fintype.card α`. -/
theorem graphDiffusionMatrix_top_apply {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (β : ℝ) (x y : α) :
    graphDiffusionMatrix (⊤ : SimpleGraph α) β x y =
      if x = y then
        (1 + ((Fintype.card α : ℝ) - 1) * Real.exp (-(Fintype.card α : ℝ) * β)) /
          (Fintype.card α : ℝ)
      else
        (1 - Real.exp (-(Fintype.card α : ℝ) * β)) / (Fintype.card α : ℝ) := by
  let c : ℝ := (Fintype.card α : ℝ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let J : Matrix α α ℝ := Matrix.of fun _ _ ↦ 1
  have hlap : (-β) • (⊤ : SimpleGraph α).lapMatrix ℝ =
      Matrix.diagonal (fun _ ↦ -β * c) + β • J := by
    ext i j
    simp only [Matrix.smul_apply, SimpleGraph.lapMatrix_top, Matrix.sub_apply,
      Matrix.natCast_apply, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply, J, c,
      smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]; ring
  have hcomm : Commute (Matrix.diagonal fun _ : α ↦ -β * c) (β • J) := by
    have hd : (Matrix.diagonal fun _ : α ↦ -β * c) = (-β * c) • (1 : Matrix α α ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd]
    exact Commute.smul_left (Commute.one_left _) _
  rw [graphDiffusionMatrix_def, hlap, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal]
  simp only [Matrix.diagonal_mul, Pi.exp_def, ← Real.exp_eq_exp_ℝ, J, exp_smul_allOnes_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hexp_mul : Real.exp (-β * c) * Real.exp (β * c) = 1 := by
      rw [← Real.exp_add]
      simp
    have hneg_c : Real.exp (-c * β) = Real.exp (-β * c) := by congr 1; ring
    calc Real.exp (-β * c) * (1 + (Real.exp (β * c) - 1) / c)
        = (Real.exp (-β * c) * c + (Real.exp (-β * c) * Real.exp (β * c) -
            Real.exp (-β * c))) / c := by
          field_simp [hc]
      _ = (1 + (c - 1) * Real.exp (-c * β)) / c := by
          rw [hexp_mul, hneg_c]
          ring
  · simp only [hxy, ↓reduceIte]
    have hexp_mul : Real.exp (-β * c) * Real.exp (β * c) = 1 := by
      rw [← Real.exp_add]
      simp
    have hneg_c : Real.exp (-c * β) = Real.exp (-β * c) := by congr 1; ring
    calc Real.exp (-β * c) * (0 + (Real.exp (β * c) - 1) / c)
        = (Real.exp (-β * c) * Real.exp (β * c) - Real.exp (-β * c)) / c := by ring
      _ = (1 - Real.exp (-c * β)) / c := by rw [hexp_mul, hneg_c]

/-- Binary complete-graph specialization (corrected with `1 / 2` normalization): on a 2-element
discrete variable (`Fintype.card α = 2`), `exp (-β • L(K₂))` has diagonal entry
`(1 + exp (-2 * β)) / 2` and off-diagonal entry `(1 - exp (-2 * β)) / 2`. -/
theorem graphDiffusionMatrix_top_two_apply {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) (β : ℝ) (x y : α) :
    graphDiffusionMatrix (⊤ : SimpleGraph α) β x y =
      if x = y then (1 + Real.exp (-2 * β)) / 2 else (1 - Real.exp (-2 * β)) / 2 := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [graphDiffusionMatrix_top_apply β x y, hcard]
  norm_num

/-- Source discrepancy witness for binary complete-graph diffusion: on `Bool` (`K₂`) for every
`β : ℝ`, the true matrix exponential diagonal entry `exp (-β • L(K₂)) true true` equals
`(1 + exp (-2 * β)) / 2`, which differs from the unnormalized expression `1 + exp (-2 * β)` since
`1 + exp (-2 * β) > 0`. -/
theorem binary_dd_closed_form_erratum (β : ℝ) :
    graphDiffusionMatrix (⊤ : SimpleGraph Bool) β true true =
      (1 + Real.exp (-2 * β)) / 2 ∧
    graphDiffusionMatrix (⊤ : SimpleGraph Bool) β true true ≠ 1 + Real.exp (-2 * β) := by
  have hval :
      graphDiffusionMatrix (⊤ : SimpleGraph Bool) β true true =
        (1 + Real.exp (-2 * β)) / 2 := by
    rw [graphDiffusionMatrix_top_two_apply Fintype.card_bool β true true]
    simp
  have hpos : 0 < 1 + Real.exp (-2 * β) := by
    linarith [Real.exp_pos (-2 * β)]
  exact ⟨hval, by linarith⟩

/-- The dependent Hamming graph on `∀ i, α i` coincides with the Cartesian box product of the
complete graphs on the coordinate alphabets `α i`. -/
theorem piHammingGraph_eq_piBoxProd {ι : Type*} (α : ι → Type*) :
    SimpleGraph.piHammingGraph α = SimpleGraph.piBoxProd (fun i ↦ (⊤ : SimpleGraph (α i))) := by
  ext x y
  simp [SimpleGraph.piHammingGraph_adj, SimpleGraph.piBoxProd_adj]

private def coordLapMatrix {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (i : Fin m) : Matrix (∀ j, α j) (∀ j, α j) ℝ :=
  Matrix.of fun x y ↦
    if ∀ j, j ≠ i → x j = y j then (⊤ : SimpleGraph (α i)).lapMatrix ℝ (x i) (y i) else 0

private lemma lapMatrix_piHammingGraph_eq_sum {m : ℕ} (α : Fin m → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [DecidableRel (SimpleGraph.piHammingGraph α).Adj] :
    (SimpleGraph.piHammingGraph α).lapMatrix ℝ = ∑ i : Fin m, coordLapMatrix α i := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    have hdeg : (SimpleGraph.piHammingGraph α).degree x =
        ∑ i : Fin m, (Fintype.card (α i) - 1) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : (SimpleGraph.piHammingGraph α).neighborFinset x =
          (Finset.univ : Finset (Fin m)).biUnion fun i ↦
            ((Finset.univ : Finset (α i)).erase (x i)).map
              ⟨fun a ↦ Function.update x i a, Function.update_injective x i⟩ := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset,
          SimpleGraph.piHammingGraph_adj_iff_exists_update,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨i, a, ha, rfl⟩
          exact ⟨i, a, ⟨ha, trivial⟩, rfl⟩
        · rintro ⟨i, a, ⟨ha, -⟩, rfl⟩
          exact ⟨i, a, ha, rfl⟩
      rw [hnb, Finset.card_biUnion]
      · simp [Finset.card_erase_of_mem]
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun z hsi hsj ↦ ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hsi
        obtain ⟨b, -, heq⟩ := Finset.mem_map.mp hsj
        have hzi := congrFun heq i
        simp only [Function.Embedding.coeFn_mk] at hzi
        rw [Function.update_self, Function.update_of_ne hij] at hzi
        exact (Finset.mem_erase.mp ha).1 hzi.symm
    have hdiag_lhs : (SimpleGraph.piHammingGraph α).lapMatrix ℝ x x =
        ∑ i : Fin m, ((Fintype.card (α i) - 1 : ℕ) : ℝ) := by
      rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
        ite_eq_right (SimpleGraph.irrefl _), sub_zero, hdeg, Nat.cast_sum]
    rw [hdiag_lhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 < Fintype.card (α i) := Fintype.card_pos_iff.mpr ⟨x i⟩
    simp [coordLapMatrix, SimpleGraph.lapMatrix_top, Matrix.sub_apply, Matrix.natCast_apply,
      Nat.cast_sub hpos]
  · by_cases hadj : (SimpleGraph.piHammingGraph α).Adj x y
    · obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := hadj
      have hadj' : (SimpleGraph.piHammingGraph α).Adj x y := ⟨i₀, hi₀_ne, hi₀_eq⟩
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply, hadj', ↓reduceIte,
        zero_sub]
      rw [Finset.sum_eq_single i₀]
      · simp only [coordLapMatrix, Matrix.of_apply]
        rw [ite_eq_left (fun j hj ↦ hi₀_eq j hj)]
        simp [SimpleGraph.lapMatrix_top, Matrix.sub_apply, Matrix.natCast_apply, hi₀_ne]
      · intro j _ hji
        simp only [coordLapMatrix, Matrix.of_apply]
        split_ifs with hj
        · exact absurd (hj i₀ hji.symm) hi₀_ne
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte,
        sub_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [coordLapMatrix, Matrix.of_apply]
      split_ifs with hi
      · by_cases hxi : x i = y i
        · exact absurd
            (funext fun j ↦ by by_cases hji : j = i <;> [exact hji ▸ hxi; exact hi j hji]) hxy
        · exact absurd ⟨i, hxi, hi⟩ hadj
      · rfl

private lemma commute_coordLapMatrix {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (i j : Fin m) :
    Commute (coordLapMatrix α i) (coordLapMatrix α j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · ext x y
    simp only [Matrix.mul_apply, coordLapMatrix, Matrix.of_apply]
    let z₁ : ∀ k, α k := Function.update x i (y i)
    let z₂ : ∀ k, α k := Function.update x j (y j)
    have hleft : (∑ z : ∀ k, α k,
        (if ∀ k, k ≠ i → x k = z k then
          (⊤ : SimpleGraph (α i)).lapMatrix ℝ (x i) (z i) else 0) *
        (if ∀ k, k ≠ j → z k = y k then
          (⊤ : SimpleGraph (α j)).lapMatrix ℝ (z j) (y j) else 0)) =
        if ∀ k, k ≠ i → k ≠ j → x k = y k then
          (⊤ : SimpleGraph (α i)).lapMatrix ℝ (x i) (y i) *
            (⊤ : SimpleGraph (α j)).lapMatrix ℝ (x j) (y j)
        else 0 := by
      split_ifs with hxy
      · rw [Finset.sum_eq_single z₁]
        · have hz1i : z₁ i = y i := Function.update_self i (y i) x
          have hz1j : z₁ j = x j := Function.update_of_ne (Ne.symm hij) (y i) x
          have h1 : ∀ k, k ≠ i → x k = z₁ k := fun k hk ↦ (Function.update_of_ne hk (y i) x).symm
          have h2 : ∀ k, k ≠ j → z₁ k = y k := fun k hk ↦ by
            by_cases hki : k = i
            · exact hki ▸ hz1i
            · dsimp only [z₁]; rw [Function.update_of_ne hki]; exact hxy k hki hk
          rw [ite_eq_left (fun k hk ↦ h1 k hk), ite_eq_left (fun k hk ↦ h2 k hk), hz1i, hz1j]
        · intro z _ hz_ne
          split_ifs with h1 h2
          · exfalso
            apply hz_ne
            funext k
            by_cases hki : k = i
            · rw [hki]; dsimp only [z₁]; rw [Function.update_self]; exact h2 i hij
            · dsimp only [z₁]; rw [Function.update_of_ne hki]; exact (h1 k hki).symm
          · ring
          · ring
          · ring
        · intro hmem; exact absurd (Finset.mem_univ z₁) hmem
      · refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs with h1 h2
        · exfalso; exact hxy fun k hki hkj ↦ (h1 k hki).trans (h2 k hkj)
        · ring
        · ring
        · ring
    have hright : (∑ z : ∀ k, α k,
        (if ∀ k, k ≠ j → x k = z k then
          (⊤ : SimpleGraph (α j)).lapMatrix ℝ (x j) (z j) else 0) *
        (if ∀ k, k ≠ i → z k = y k then
          (⊤ : SimpleGraph (α i)).lapMatrix ℝ (z i) (y i) else 0)) =
        if ∀ k, k ≠ i → k ≠ j → x k = y k then
          (⊤ : SimpleGraph (α i)).lapMatrix ℝ (x i) (y i) *
            (⊤ : SimpleGraph (α j)).lapMatrix ℝ (x j) (y j)
        else 0 := by
      split_ifs with hxy
      · rw [Finset.sum_eq_single z₂]
        · have hz2j : z₂ j = y j := Function.update_self j (y j) x
          have hz2i : z₂ i = x i := Function.update_of_ne hij (y j) x
          have h1 : ∀ k, k ≠ j → x k = z₂ k := fun k hk ↦ (Function.update_of_ne hk (y j) x).symm
          have h2 : ∀ k, k ≠ i → z₂ k = y k := fun k hk ↦ by
            by_cases hkj : k = j
            · exact hkj ▸ hz2j
            · dsimp only [z₂]; rw [Function.update_of_ne hkj]; exact hxy k hk hkj
          rw [ite_eq_left (fun k hk ↦ h1 k hk), ite_eq_left (fun k hk ↦ h2 k hk),
            hz2i, hz2j, mul_comm]
        · intro z _ hz_ne
          split_ifs with h1 h2
          · exfalso
            apply hz_ne
            funext k
            by_cases hkj : k = j
            · rw [hkj]; dsimp only [z₂]; rw [Function.update_self]; exact h2 j (Ne.symm hij)
            · dsimp only [z₂]; rw [Function.update_of_ne hkj]; exact (h1 k hkj).symm
          · ring
          · ring
          · ring
        · intro hmem; exact absurd (Finset.mem_univ z₂) hmem
      · refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs with h1 h2
        · exfalso; exact hxy fun k hki hkj ↦ (h1 k hkj).trans (h2 k hki)
        · ring
        · ring
        · ring
    exact hleft.trans hright.symm

private lemma smul_coordLapMatrix_pow {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (i : Fin m) (c : ℝ) (k : ℕ) (x y : ∀ j, α j) :
    ((c • coordLapMatrix α i) ^ k) x y =
      if ∀ j, j ≠ i → x j = y j then
        ((c • (⊤ : SimpleGraph (α i)).lapMatrix ℝ) ^ k) (x i) (y i)
      else 0 := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      by_cases hcond : ∀ j, j ≠ i → x j = y j
      · have hxiy : x i ≠ y i := fun h ↦ hxy (funext fun j ↦ by
          by_cases hji : j = i <;> [exact hji ▸ h; exact hcond j hji])
        simp [hxiy]
      · simp [hcond]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    let S : Finset (∀ j, α j) := (Finset.univ : Finset (α i)).image (Function.update x i)
    have hsub : ∑ z : ∀ j, α j, (c • coordLapMatrix α i) x z *
          ((c • coordLapMatrix α i) ^ k) z y =
        ∑ z ∈ S, (c • coordLapMatrix α i) x z * ((c • coordLapMatrix α i) ^ k) z y := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun z _ hzS ↦ ?_).symm
      have hne : ¬ ∀ j, j ≠ i → x j = z j := by
        intro hcond
        apply hzS
        refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact hcond j hji
      simp [coordLapMatrix, hne]
    have hinj : Function.Injective (Function.update x i) := Function.update_injective x i
    rw [hsub, Finset.sum_image (fun a₁ _ a₂ _ ha ↦ hinj ha)]
    have hterm : ∀ a : α i,
        (c • coordLapMatrix α i) x (Function.update x i a) *
          ((c • coordLapMatrix α i) ^ k) (Function.update x i a) y =
        if ∀ j, j ≠ i → x j = y j then
          (c • (⊤ : SimpleGraph (α i)).lapMatrix ℝ) (x i) a *
            ((c • (⊤ : SimpleGraph (α i)).lapMatrix ℝ) ^ k) a (y i)
        else 0 := by
      intro a
      rw [ih (Function.update x i a)]
      have hx_upd : ∀ j, j ≠ i → x j = Function.update x i a j := fun j hj ↦ by
        rw [Function.update_of_ne hj]
      have hupd_y : (∀ j, j ≠ i → Function.update x i a j = y j) ↔ (∀ j, j ≠ i → x j = y j) :=
        ⟨fun h j hj ↦ (hx_upd j hj).trans (h j hj), fun h j hj ↦ (hx_upd j hj).symm.trans (h j hj)⟩
      simp only [Matrix.smul_apply, coordLapMatrix, Matrix.of_apply, Function.update_self, hupd_y]
      rw [ite_eq_left (fun j hj ↦ hx_upd j hj)]
      split_ifs <;> ring
    simp_rw [hterm]
    split_ifs with hxy
    · rw [pow_succ', Matrix.mul_apply]
    · simp

private noncomputable def coordExpMatrix {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : ℝ) (i : Fin m) : Matrix (∀ j, α j) (∀ j, α j) ℝ :=
  Matrix.of fun x y ↦
    if ∀ j, j ≠ i → x j = y j then
      graphDiffusionMatrix (⊤ : SimpleGraph (α i)) β (x i) (y i)
    else 0

private lemma exp_smul_coordLapMatrix {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : ℝ) (i : Fin m) :
    NormedSpace.exp ((-β) • coordLapMatrix α i) = coordExpMatrix α β i := by
  ext x y
  by_cases hcond : ∀ j, j ≠ i → x j = y j
  · simp only [coordExpMatrix, Matrix.of_apply, graphDiffusionMatrix_def]
    rw [ite_eq_left (fun j hj ↦ hcond j hj)]
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq ((-β) • coordLapMatrix α i)
      ((-β) • (⊤ : SimpleGraph (α i)).lapMatrix ℝ) x y (x i) (y i) fun k ↦ ?_
    rw [smul_coordLapMatrix_pow, ite_eq_left (fun j hj ↦ hcond j hj)]
  · simp only [coordExpMatrix, Matrix.of_apply]
    rw [ite_eq_right hcond]
    have h1 := Matrix.exp_series_hasSum_exp_apply ((-β) • coordLapMatrix α i) x y
    have hzero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (((-β) • coordLapMatrix α i) ^ k) x y) =
        fun _ ↦ 0 := by
      ext k
      rw [smul_coordLapMatrix_pow, ite_eq_right hcond, smul_zero]
    rw [hzero] at h1
    exact h1.unique hasSum_zero

private lemma exp_sum_smul_coordLapMatrix {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : ℝ) (s : Finset (Fin m)) (x y : ∀ j, α j) :
    NormedSpace.exp (∑ i ∈ s, (-β) • coordLapMatrix α i) x y =
      if ∀ j, j ∉ s → x j = y j then
        ∏ i ∈ s, graphDiffusionMatrix (⊤ : SimpleGraph (α i)) β (x i) (y i)
      else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, NormedSpace.exp_zero, Matrix.one_apply, Finset.prod_empty,
      Finset.notMem_empty, not_false_eq_true, forall_const]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      split_ifs with hall
      · exact absurd (funext hall) hxy
      · rfl
  | @insert i s hi ih =>
    have hcomm : Commute ((-β) • coordLapMatrix α i)
        (∑ j ∈ s, (-β) • coordLapMatrix α j) :=
      Commute.sum_right _ _ _ fun j _ ↦
        ((commute_coordLapMatrix α i j).smul_left (-β)).smul_right (-β)
    rw [Finset.sum_insert hi, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_coordLapMatrix,
      Matrix.mul_apply]
    simp_rw [ih]
    let z₀ : ∀ k, α k := Function.update x i (y i)
    have hsub : ∑ z : ∀ j, α j, coordExpMatrix α β i x z *
          (if ∀ j, j ∉ s → z j = y j then
            ∏ k ∈ s, graphDiffusionMatrix (⊤ : SimpleGraph (α k)) β (z k) (y k) else 0) =
        coordExpMatrix α β i x z₀ *
          (if ∀ j, j ∉ s → z₀ j = y j then
            ∏ k ∈ s, graphDiffusionMatrix (⊤ : SimpleGraph (α k)) β (z₀ k) (y k) else 0) := by
      refine Finset.sum_eq_single z₀ (fun z _ hz_ne ↦ ?_) fun hmem ↦
        absurd (Finset.mem_univ z₀) hmem
      by_cases h1 : ∀ j, j ≠ i → x j = z j
      · by_cases h2 : ∀ j, j ∉ s → z j = y j
        · exfalso
          apply hz_ne
          funext j
          by_cases hji : j = i
          · rw [hji]; dsimp only [z₀]; rw [Function.update_self]; exact h2 i hi
          · dsimp only [z₀]; rw [Function.update_of_ne hji]; exact (h1 j hji).symm
        · simp [h2]
      · simp [coordExpMatrix, h1]
    rw [hsub]
    have hx_z0 : ∀ j, j ≠ i → x j = z₀ j := fun j hj ↦ (Function.update_of_ne hj (y i) x).symm
    have hz0_cond : (∀ j, j ∉ s → z₀ j = y j) ↔ (∀ j, j ∉ insert i s → x j = y j) := by
      simp only [Finset.mem_insert, not_or, and_imp]
      refine ⟨fun h j hji hjs ↦ (hx_z0 j hji).trans (h j hjs), fun h j hjs ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [z₀]
      · exact (hx_z0 j hji).symm.trans (h j hji hjs)
    simp only [coordExpMatrix, Matrix.of_apply, hz0_cond]
    rw [ite_eq_left (fun j hj ↦ hx_z0 j hj)]
    split_ifs with hcond
    · rw [Finset.prod_insert hi]
      congr 1
      · simp [z₀]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        rw [← hx_z0 k hki]
    · ring

/-- Kronecker product factorization of the multi-coordinate discrete diffusion matrix over the
Hamming graph `SimpleGraph.piHammingGraph α`. -/
theorem graphDiffusionMatrix_piHammingGraph_eq_prod {m : ℕ} (α : Fin m → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [DecidableRel (SimpleGraph.piHammingGraph α).Adj] (β : ℝ) (x y : ∀ i, α i) :
    graphDiffusionMatrix (SimpleGraph.piHammingGraph α) β x y =
      ∏ i : Fin m, graphDiffusionMatrix (⊤ : SimpleGraph (α i)) β (x i) (y i) := by
  rw [graphDiffusionMatrix_def, lapMatrix_piHammingGraph_eq_sum, Finset.smul_sum,
    exp_sum_smul_coordLapMatrix]
  simp

end CompleteAndHamming

end Papers.arxiv_2106_04682
