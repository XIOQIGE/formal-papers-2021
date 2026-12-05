module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Đoàn, Federico W. Pasini, Ján Mináč, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568v2,
   https://arxiv.org/abs/2111.02568v2, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Kuramoto.Network
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2111_02568.Defs

/-!
# Circulant Twisted-State Equilibria and Complete Graph Classification

This module formalizes Section 3 and Section 3.1 of `arXiv:2111.02568v2`
(`main_final.tex`), establishing twisted-state equilibria on
symmetric circulant networks, a direct bridge to finite-graph Kuramoto dynamics, and the complete
classification of equilibrium points on complete graphs $K_N$ under standard Lean axioms:

1. **Twisted states and column-circulant spectral theory**: primitive $n$-th roots of unity
   $\omega_n = e^{2\pi \mathrm{i} / n}$, twisted-state phase configurations
   $\theta^{(j)}_k = 2\pi j k / n$, identification of `phaseVec (twistedState n j)` with the
   canonical discrete Fourier mode `Matrix.fourierMode (omegaRoot n) j`, vanishing non-DC phase
   sums, right-eigenvector action and eigenvalue reality via `Matrix.circulantEigenvalue`, and
   twisted-state equilibria in both the analytical and classical homogeneous Kuramoto models.
2. **Graph-coupled Kuramoto bridge**: exact identification of `kuramotoField (G.adjMatrix ℝ) ε`
   with `Dynamics.kuramotoNetworkRHS G 0 (fun _ _ ↦ ε)` and equivalence between
   `IsEquilibriumPoint (kuramotoField (G.adjMatrix ℝ) ε)` and
   `Dynamics.IsCoRotatingEquilibrium G 0 (fun _ _ ↦ ε) 0`.
3. **Complete classification of equilibria on complete graphs $K_N$**: the $\lambda = -1$
   eigenvector identity and analytical/classical equilibrium theorems for zero-sum unit-circle
   configurations on `(SimpleGraph.completeGraph V).adjMatrix ℝ`, rotating-frame binary phase
   reduction to $\{0, \pi\}$, the $\varepsilon$-free sine-sum equivalence, the bidirectional
   classification under $\varepsilon \neq 0$, the zero-coupling counterexample on $K_2$, and a
   joint intended-domain non-vacuity witness on the $4$-cycle and $K_3$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2111_02568`:

- `omegaRoot`, `isPrimitiveRoot_omegaRoot`, `twistedState`, `phaseVec_twistedState_apply`,
  `phaseVec_twistedState_eq_fourierMode`, `sum_phaseVec_twistedState_eq_zero`: primitive roots of
  unity, twisted-state phase configurations, and discrete Fourier mode identification.
- `circulantEigenvalue_omegaRoot_eq_sum`, `circulant_mulVec_phaseVec_twistedState`,
  `hasEigenvector_circulant_phaseVec_twistedState`, `circulantEigenvalue_im_eq_zero_of_isSymm`,
  `circulantEigenvalue_eq_ofReal_re_of_isSymm`, `isAnalyticalEquilibrium_circulant_twistedState`,
  `isEquilibriumPoint_kuramotoField_circulant_twistedState`: column-circulant spectral action via
  `Matrix.circulantEigenvalue`, symmetric eigenvalue reality, and twisted-state equilibria.
- `kuramotoField_adjMatrix_eq_kuramotoNetworkRHS`,
  `isEquilibriumPoint_kuramotoField_adjMatrix_iff_isCoRotatingEquilibrium`: interoperability with
  `Dynamics.kuramotoNetworkRHS` and `Dynamics.IsCoRotatingEquilibrium`.
- `completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero`,
  `hasEigenvector_completeGraph_adjMatrix_phaseVec_of_sum_eq_zero`,
  `isAnalyticalEquilibrium_completeGraph_of_sum_eq_zero`,
  `isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero`,
  `isEquilibriumPoint_kuramotoField_completeGraph_of_forall_sub_eq_int_mul_pi`,
  `forall_sub_eq_int_mul_pi_iff_of_eq_zero`,
  `eq_zero_or_eq_pi_of_sub_eq_int_mul_pi_of_mem_Ico`,
  `forall_sum_adjMatrix_completeGraph_sin_eq_zero_iff`,
  `isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero`,
  `isCoRotatingEquilibrium_completeGraph_iff_of_ne_zero`,
  `erratum_completeGraph_classification_zero_coupling_counterexample`,
  `circulant_completeGraph_nonvacuity_witness`: complete-graph eigenvector equilibria, full
  equilibrium classification, $\varepsilon = 0$ sharpness witness, and joint non-vacuity
  benchmarks.

## Source correspondence

Corresponds to Section 3 (`\label{sec:eq_points_circulant}`, lines 325--367) and Section 3.1
(`\label{subsec:eq_points_complete_graph}`, lines 368--428) of `arXiv:2111.02568v2`
(`main_final.tex`):
- `\label{eq:twisted_state_eq}`, column-circulant eigenvalue formula, and Section 3 unlabeled
  Proposition (lines 327--353): `omegaRoot`, `isPrimitiveRoot_omegaRoot`, `twistedState`,
  `phaseVec_twistedState_apply`, `phaseVec_twistedState_eq_fourierMode`,
  `sum_phaseVec_twistedState_eq_zero`, `circulantEigenvalue_omegaRoot_eq_sum`,
  `circulant_mulVec_phaseVec_twistedState`, `hasEigenvector_circulant_phaseVec_twistedState`,
  `circulantEigenvalue_im_eq_zero_of_isSymm`, `circulantEigenvalue_eq_ofReal_re_of_isSymm`,
  `isAnalyticalEquilibrium_circulant_twistedState`,
  `isEquilibriumPoint_kuramotoField_circulant_twistedState`.
- `\label{prop:K_N}` (lines 374--391):
  `completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero`,
  `hasEigenvector_completeGraph_adjMatrix_phaseVec_of_sum_eq_zero`,
  `isAnalyticalEquilibrium_completeGraph_of_sum_eq_zero`,
  `isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero`.
- Section 3.1 `\label{eq:K_N}` and unlabeled classification Proposition (lines 393--427):
  `forall_sub_eq_int_mul_pi_iff_of_eq_zero`,
  `eq_zero_or_eq_pi_of_sub_eq_int_mul_pi_of_mem_Ico`,
  `forall_sum_adjMatrix_completeGraph_sin_eq_zero_iff`,
  `isEquilibriumPoint_kuramotoField_completeGraph_of_forall_sub_eq_int_mul_pi`,
  `isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero`,
  `isCoRotatingEquilibrium_completeGraph_iff_of_ne_zero`,
  `erratum_completeGraph_classification_zero_coupling_counterexample`.
-/

public section

namespace Papers.arxiv_2111_02568

open PaperLib
open scoped BigOperators Matrix

/-! ### 1. Twisted States and Column-Circulant Spectral Formula -/

section CirculantTwistedStates

/-- The standard `n`-th root of unity `exp (2 * π * I / n)` in `ℂ`. -/
noncomputable def omegaRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem omegaRoot_def (n : ℕ) :
    omegaRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by rfl

@[simp]
theorem omegaRoot_ne_zero (n : ℕ) : omegaRoot n ≠ 0 := by
  rw [omegaRoot_def]
  exact Complex.exp_ne_zero _

@[simp]
theorem norm_omegaRoot (n : ℕ) : ‖omegaRoot n‖ = 1 := by
  rw [omegaRoot_def]
  have harg : 2 * Real.pi * Complex.I / (n : ℂ) =
      (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For every positive `n : ℕ` with `[NeZero n]`, `omegaRoot n` is a primitive `n`-th root of
unity in `ℂ`. -/
theorem isPrimitiveRoot_omegaRoot {n : ℕ} [NeZero n] :
    IsPrimitiveRoot (omegaRoot n) n := by
  rw [omegaRoot_def]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- For `n ≠ 0`, `omegaRoot n` satisfies `(omegaRoot n) ^ n = 1`. -/
theorem omegaRoot_pow_eq_one {n : ℕ} (hn : n ≠ 0) : omegaRoot n ^ n = 1 := by
  have : NeZero n := ⟨hn⟩
  exact isPrimitiveRoot_omegaRoot.pow_eq_one

/-- The `j`-th twisted-state phase configuration on `n` oscillators, assigning phase
`2 * π * j * k / n` to oscillator `k : Fin n`. -/
noncomputable def twistedState (n : ℕ) (j k : Fin n) : ℝ :=
  2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ)

theorem twistedState_def (n : ℕ) (j : Fin n) :
    twistedState n j = fun k : Fin n ↦ 2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
theorem twistedState_apply (n : ℕ) (j k : Fin n) :
    twistedState n j k = 2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ) := by rfl

/-- The complex phase vector of `twistedState n j` has `k`-th coordinate
`((omegaRoot n) ^ (j : ℕ)) ^ (k : ℕ)`. -/
theorem phaseVec_twistedState_apply (n : ℕ) (j k : Fin n) :
    phaseVec (twistedState n j) k = (omegaRoot n ^ (j : ℕ)) ^ (k : ℕ) := by
  rw [phaseVec_apply, twistedState_apply, omegaRoot_def, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The complex phase vector of `twistedState n j` coincides with the discrete Fourier mode
`Matrix.fourierMode (omegaRoot n) j`. -/
theorem phaseVec_twistedState_eq_fourierMode (n : ℕ) (j : Fin n) :
    phaseVec (twistedState n j) = Matrix.fourierMode (omegaRoot n) j := by
  ext k
  rw [phaseVec_twistedState_apply, Matrix.fourierMode_apply, ← pow_mul, mul_comm]

/-- For every nontrivial frequency index `j ≠ 0` in `Fin n`, the unit-circle phase vector of
`twistedState n j` has vanishing total sum. -/
theorem sum_phaseVec_twistedState_eq_zero {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) :
    ∑ k : Fin n, phaseVec (twistedState n j) k = 0 := by
  rw [phaseVec_twistedState_eq_fourierMode]
  exact Matrix.sum_fourierMode_eq_zero isPrimitiveRoot_omegaRoot hj

/-- Explicit expansion of `Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j` as
`∑ m : Fin n, (c (-m) : ℂ) * (omegaRoot n ^ (j : ℕ)) ^ (m : ℕ)`. -/
theorem circulantEigenvalue_omegaRoot_eq_sum {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j =
      ∑ m : Fin n, (c (-m) : ℂ) * (omegaRoot n ^ (j : ℕ)) ^ (m : ℕ) := by
  rw [Matrix.circulantEigenvalue_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_mul, mul_comm (j : ℕ) (m : ℕ)]

private lemma map_ofReal_circulant {n : ℕ} (c : Fin n → ℝ) :
    (Matrix.circulant c).map Complex.ofReal = Matrix.circulant (fun r ↦ (c r : ℂ)) := by
  ext p q
  simp [Matrix.circulant_apply]

/-- For any real vector `c : Fin n → ℝ` and `j : Fin n`, `phaseVec (twistedState n j)` is a
right eigenvector of `Matrix.circulant c` with eigenvalue
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j`. -/
theorem circulant_mulVec_phaseVec_twistedState {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (Matrix.circulant c).map Complex.ofReal *ᵥ phaseVec (twistedState n j) =
      Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j •
        phaseVec (twistedState n j) := by
  rw [map_ofReal_circulant, phaseVec_twistedState_eq_fourierMode]
  exact Matrix.circulant_mulVec_fourierMode (fun r ↦ (c r : ℂ))
    (omegaRoot_pow_eq_one (Fin.pos j).ne') j

/-- `phaseVec (twistedState n j)` satisfies `Module.End.HasEigenvector` for
`((Matrix.circulant c).map Complex.ofReal).mulVecLin` with eigenvalue
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j`. -/
theorem hasEigenvector_circulant_phaseVec_twistedState {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Module.End.HasEigenvector ((Matrix.circulant c).map Complex.ofReal).mulVecLin
      (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j)
      (phaseVec (twistedState n j)) := by
  have : NeZero n := ⟨(Fin.pos j).ne'⟩
  rw [map_ofReal_circulant, phaseVec_twistedState_eq_fourierMode]
  exact Matrix.hasEigenvector_circulant_fourierMode (fun r ↦ (c r : ℂ))
    (omegaRoot_pow_eq_one (Fin.pos j).ne') j

/-- Whenever `Matrix.circulant c` is symmetric, every eigenvalue
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j` has zero imaginary part. -/
theorem circulantEigenvalue_im_eq_zero_of_isSymm {n : ℕ} {c : Fin n → ℝ}
    (hc : (Matrix.circulant c).IsSymm) (j : Fin n) :
    (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j).im = 0 :=
  Matrix.circulantEigenvalue_im_eq_zero_of_isSymm c hc (omegaRoot_pow_eq_one (Fin.pos j).ne') j

/-- Whenever `Matrix.circulant c` is symmetric,
`Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j` equals the coercion of its real
part to `ℂ`. -/
theorem circulantEigenvalue_eq_ofReal_re_of_isSymm {n : ℕ} {c : Fin n → ℝ}
    (hc : (Matrix.circulant c).IsSymm) (j : Fin n) :
    Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j =
      ((Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j).re : ℂ) :=
  Complex.ext rfl (by simpa using circulantEigenvalue_im_eq_zero_of_isSymm hc j)

/-- Every twisted state `twistedState n j` of a symmetric circulant matrix `Matrix.circulant c` is
an analytical equilibrium of the homogeneous analytical Kuramoto model for all `ε : ℝ`. -/
theorem isAnalyticalEquilibrium_circulant_twistedState {n : ℕ} {c : Fin n → ℝ}
    (hc : (Matrix.circulant c).IsSymm) (j : Fin n) (ε : ℝ) :
    IsAnalyticalEquilibrium (Matrix.circulant c) ε (twistedState n j) := by
  refine isAnalyticalEquilibrium_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j).re) ?_ ε
  rw [circulant_mulVec_phaseVec_twistedState, ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

/-- Every twisted state `twistedState n j` of a symmetric circulant matrix `Matrix.circulant c` is
an equilibrium point of the homogeneous Kuramoto vector field for all `ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_circulant_twistedState {n : ℕ} {c : Fin n → ℝ}
    (hc : (Matrix.circulant c).IsSymm) (j : Fin n) (ε : ℝ) :
    IsEquilibriumPoint (kuramotoField (Matrix.circulant c) ε) (twistedState n j) := by
  refine isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec
    (μ := (Matrix.circulantEigenvalue (fun r ↦ (c r : ℂ)) (omegaRoot n) j).re) ?_ ε
  rw [circulant_mulVec_phaseVec_twistedState, ← circulantEigenvalue_eq_ofReal_re_of_isSymm hc j]

end CirculantTwistedStates

/-! ### 2. Interoperability with SimpleGraph Kuramoto Network Dynamics -/

section NetworkBridge

/-- On any finite simple graph `G` with uniform coupling `ε`, the rotating-frame homogeneous
Kuramoto vector field `kuramotoField (G.adjMatrix ℝ) ε` coincides with
`Dynamics.kuramotoNetworkRHS G 0 (fun _ _ ↦ ε)`. -/
theorem kuramotoField_adjMatrix_eq_kuramotoNetworkRHS {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (θ : V → ℝ) :
    kuramotoField (G.adjMatrix ℝ) ε θ = Dynamics.kuramotoNetworkRHS G 0 (fun _ _ ↦ ε) θ := by
  ext i
  rw [kuramotoField_apply, Dynamics.kuramotoNetworkRHS_def, Pi.zero_apply, zero_sub,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsin : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
    rw [← Real.sin_neg, neg_sub]
  linear_combination ε * G.adjMatrix ℝ i j * hsin

/-- On any finite simple graph `G` with uniform coupling `ε`, `θ₀` is an equilibrium point of
`kuramotoField (G.adjMatrix ℝ) ε` if and only if `θ₀` is a zero-frequency co-rotating equilibrium
`Dynamics.IsCoRotatingEquilibrium G 0 (fun _ _ ↦ ε) 0 θ₀`. -/
theorem isEquilibriumPoint_kuramotoField_adjMatrix_iff_isCoRotatingEquilibrium
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (θ₀ : V → ℝ) :
    IsEquilibriumPoint (kuramotoField (G.adjMatrix ℝ) ε) θ₀ ↔
      Dynamics.IsCoRotatingEquilibrium G 0 (fun _ _ ↦ ε) 0 θ₀ := by
  rw [isEquilibriumPoint_iff, kuramotoField_adjMatrix_eq_kuramotoNetworkRHS,
    Dynamics.isCoRotatingEquilibrium_iff, funext_iff]
  simp only [Pi.zero_apply]

end NetworkBridge

/-! ### 3. Complete Classification of Equilibrium Points on Complete Graphs -/

section NormalizedPiCongruence

/-- When a reference oscillator `i₀` has phase `θ₀ i₀ = 0`, all pairwise phase differences of
`θ₀` are integer multiples of `π` if and only if every oscillator phase `θ₀ j` is an integer
multiple of `π`. -/
theorem forall_sub_eq_int_mul_pi_iff_of_eq_zero {V : Type*} {θ₀ : V → ℝ} {i₀ : V}
    (h0 : θ₀ i₀ = 0) :
    (∀ i j : V, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) ↔
      ∀ j : V, ∃ k : ℤ, θ₀ j = k * Real.pi := by
  constructor
  · intro h j
    obtain ⟨k, hk⟩ := h j i₀
    rw [h0, sub_zero] at hk
    exact ⟨k, hk⟩
  · intro h i j
    obtain ⟨kᵢ, hkᵢ⟩ := h i
    obtain ⟨kⱼ, hkⱼ⟩ := h j
    refine ⟨kᵢ - kⱼ, ?_⟩
    rw [hkᵢ, hkⱼ]
    push_cast
    ring

/-- If a reference oscillator `i₀` has phase `θ₀ i₀ = 0`, all pairwise phase differences are
integer multiples of `π`, and `θ₀ j ∈ [0, 2π)`, then `θ₀ j ∈ {0, π}`. -/
theorem eq_zero_or_eq_pi_of_sub_eq_int_mul_pi_of_mem_Ico {V : Type*} {θ₀ : V → ℝ} {i₀ j : V}
    (h0 : θ₀ i₀ = 0) (h : ∀ a b : V, ∃ k : ℤ, θ₀ a - θ₀ b = k * Real.pi)
    (hj : θ₀ j ∈ Set.Ico 0 (2 * Real.pi)) :
    θ₀ j = 0 ∨ θ₀ j = Real.pi := by
  obtain ⟨k, hk⟩ := (forall_sub_eq_int_mul_pi_iff_of_eq_zero h0).mp h j
  rcases hj with ⟨hge, hlt⟩
  rw [hk] at hge hlt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left hge hpi
  have hk_lt_two : (k : ℝ) < 2 := by nlinarith
  have hk0 : 0 ≤ k := by exact_mod_cast hk_nonneg
  have hk2 : k < 2 := by exact_mod_cast hk_lt_two
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · left; simp [hk]
  · right; simp [hk]

end NormalizedPiCongruence

section CompleteGraphClassification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On the complete graph `K_V`, any phase configuration `θ₀` satisfying `∑ k, phaseVec θ₀ k = 0`
makes `phaseVec θ₀` a right eigenvector of `(SimpleGraph.completeGraph V).adjMatrix ℝ` with
eigenvalue `-1`. -/
theorem completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero {θ₀ : V → ℝ}
    (hsum : ∑ k : V, phaseVec θ₀ k = 0) :
    ((SimpleGraph.completeGraph V).adjMatrix ℝ).map Complex.ofReal *ᵥ phaseVec θ₀ =
      (-1 : ℂ) • phaseVec θ₀ := by
  ext i
  rw [SimpleGraph.adjMatrix_completeGraph_eq_of_one_sub_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
    one_mul]
  have hrow : ∑ j : V, ((Matrix.of (1 : V → V → ℝ) - 1) i j : ℂ) * phaseVec θ₀ j =
      ∑ j : V, (phaseVec θ₀ j - if i = j then phaseVec θ₀ j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hrow, Finset.sum_sub_distrib, hsum, zero_sub]
  simp

/-- When `V` is nonempty, any `θ₀` with `∑ k, phaseVec θ₀ k = 0` yields an eigenvector of
`((SimpleGraph.completeGraph V).adjMatrix ℝ).map Complex.ofReal` at eigenvalue `-1`. -/
theorem hasEigenvector_completeGraph_adjMatrix_phaseVec_of_sum_eq_zero [Nonempty V] {θ₀ : V → ℝ}
    (hsum : ∑ k : V, phaseVec θ₀ k = 0) :
    Module.End.HasEigenvector
      (((SimpleGraph.completeGraph V).adjMatrix ℝ).map Complex.ofReal).mulVecLin
      (-1 : ℂ) (phaseVec θ₀) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.mulVecLin_apply] using
      completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero hsum
  · obtain ⟨i⟩ := ‹Nonempty V›
    intro hzero
    exact phaseVec_ne_zero θ₀ i (congrFun hzero i)

/-- Any phase configuration `θ₀` on `V` with `∑ k, phaseVec θ₀ k = 0` is an analytical
equilibrium of the homogeneous analytical Kuramoto model on `SimpleGraph.completeGraph V`. -/
theorem isAnalyticalEquilibrium_completeGraph_of_sum_eq_zero {θ₀ : V → ℝ}
    (hsum : ∑ k : V, phaseVec θ₀ k = 0) (ε : ℝ) :
    IsAnalyticalEquilibrium ((SimpleGraph.completeGraph V).adjMatrix ℝ) ε θ₀ := by
  refine isAnalyticalEquilibrium_of_mulVec_phaseVec (μ := (-1 : ℝ)) ?_ ε
  simpa using completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero hsum

/-- Any phase configuration `θ₀` on `V` with `∑ k, phaseVec θ₀ k = 0` is an equilibrium point of
the homogeneous Kuramoto model on `SimpleGraph.completeGraph V` for every `ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero {θ₀ : V → ℝ}
    (hsum : ∑ k : V, phaseVec θ₀ k = 0) (ε : ℝ) :
    IsEquilibriumPoint (kuramotoField ((SimpleGraph.completeGraph V).adjMatrix ℝ) ε) θ₀ := by
  refine isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec (μ := (-1 : ℝ)) ?_ ε
  simpa using completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero hsum

/-- Any phase configuration `θ₀` whose pairwise differences are integer multiples of `π` is an
equilibrium point of the homogeneous Kuramoto model on `SimpleGraph.completeGraph V` for every
`ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_completeGraph_of_forall_sub_eq_int_mul_pi (ε : ℝ)
    {θ₀ : V → ℝ} (h : ∀ i j : V, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) :
    IsEquilibriumPoint (kuramotoField ((SimpleGraph.completeGraph V).adjMatrix ℝ) ε) θ₀ := by
  refine isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero fun i ↦ ?_
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := h i j
  have hji : θ₀ j - θ₀ i = ((-k : ℤ) : ℝ) * Real.pi := by push_cast; linarith
  rw [hji, Real.sin_int_mul_pi, mul_zero]

private lemma complex_exp_I_mul_sub_exp_neg_I_mul (x : ℂ) :
    Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x) =
      2 * Complex.I * Complex.sin x := by
  rw [mul_comm Complex.I x, Complex.exp_mul_I, show -Complex.I * x = (-x) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The complete-graph sine-sum vanishing condition holds at every vertex `i : V` if and only if
either all phase differences `θ₀ i - θ₀ j` are integer multiples of `π` or
`∑ i, phaseVec θ₀ i = 0`. -/
theorem forall_sum_adjMatrix_completeGraph_sin_eq_zero_iff (θ₀ : V → ℝ) :
    (∀ i : V, ∑ j : V, (SimpleGraph.completeGraph V).adjMatrix ℝ i j *
      Real.sin (θ₀ j - θ₀ i) = 0) ↔
      (∀ i j : V, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) ∨
        ∑ i : V, phaseVec θ₀ i = 0 := by
  have hadj_sum (i : V) :
      ∑ j : V, (SimpleGraph.completeGraph V).adjMatrix ℝ i j * Real.sin (θ₀ j - θ₀ i) =
        ∑ j : V, Real.sin (θ₀ j - θ₀ i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [SimpleGraph.adjMatrix_apply, hij]
  constructor
  · intro h
    have hsin (i : V) : ∑ j : V, Real.sin (θ₀ j - θ₀ i) = 0 := (hadj_sum i).symm.trans (h i)
    by_cases hsum : ∑ i : V, phaseVec θ₀ i = 0
    · exact Or.inr hsum
    · left
      set S : ℂ := ∑ j : V, phaseVec θ₀ j
      have hS_star : star S ≠ 0 := star_ne_zero.mpr hsum
      have hexp_eq (i : V) :
          Complex.exp (-Complex.I * (θ₀ i : ℂ)) * S =
            Complex.exp (Complex.I * (θ₀ i : ℂ)) * star S := by
        have hzero : (2 * Complex.I) * ((∑ j : V, Real.sin (θ₀ j - θ₀ i) : ℝ) : ℂ) = 0 := by
          rw [hsin i, Complex.ofReal_zero, mul_zero]
        rw [Complex.ofReal_sum, Finset.mul_sum] at hzero
        have hsum_exp : ∑ j : V, (Complex.exp (-Complex.I * (θ₀ i : ℂ)) * phaseVec θ₀ j -
            Complex.exp (Complex.I * (θ₀ i : ℂ)) * star (phaseVec θ₀ j)) = 0 := by
          refine Eq.trans ?_ hzero
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.ofReal_sin, ← complex_exp_I_mul_sub_exp_neg_I_mul, star_phaseVec_apply,
            phaseVec_apply, ← Complex.exp_add, ← Complex.exp_add]
          congr 2 <;> push_cast <;> ring
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum] at hsum_exp
        exact sub_eq_zero.mp hsum_exp
      have hexp_two (i : V) : Complex.exp (2 * Complex.I * (θ₀ i : ℂ)) = S / star S := by
        rw [eq_div_iff hS_star]
        calc
          Complex.exp (2 * Complex.I * (θ₀ i : ℂ)) * star S
              = Complex.exp (Complex.I * (θ₀ i : ℂ)) *
                  (Complex.exp (Complex.I * (θ₀ i : ℂ)) * star S) := by
                rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
          _ = Complex.exp (Complex.I * (θ₀ i : ℂ)) *
                (Complex.exp (-Complex.I * (θ₀ i : ℂ)) * S) := by rw [← hexp_eq i]
          _ = (Complex.exp (Complex.I * (θ₀ i : ℂ)) * Complex.exp (-Complex.I * (θ₀ i : ℂ))) *
                S := by ring
          _ = S := by
                rw [← Complex.exp_add,
                  show Complex.I * (θ₀ i : ℂ) + -Complex.I * (θ₀ i : ℂ) = 0 by ring,
                  Complex.exp_zero, one_mul]
      intro i j
      have hexp_diff : Complex.exp (2 * Complex.I * ((θ₀ i - θ₀ j : ℝ) : ℂ)) = 1 := by
        have harg : 2 * Complex.I * ((θ₀ i - θ₀ j : ℝ) : ℂ) =
            2 * Complex.I * (θ₀ i : ℂ) - 2 * Complex.I * (θ₀ j : ℂ) := by
          push_cast; ring
        rw [harg, Complex.exp_sub, hexp_two i, hexp_two j,
          div_self (by rw [← hexp_two i]; exact Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hcast : ((θ₀ i - θ₀ j : ℝ) : ℂ) = ((k * Real.pi : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2I
        rw [hk]
        push_cast
        ring
      exact ⟨k, Complex.ofReal_injective hcast⟩
  · rintro (h | hsum)
    · intro i
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨k, hk⟩ := h i j
      have hji : θ₀ j - θ₀ i = ((-k : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      rw [hji, Real.sin_int_mul_pi, mul_zero]
    · refine sum_sin_eq_zero_of_mulVec_phaseVec (μ := (-1 : ℝ)) ?_
      simpa using completeGraph_adjMatrix_mulVec_phaseVec_of_sum_eq_zero hsum

/-- For nonzero coupling `ε ≠ 0`, `θ₀ : V → ℝ` is an equilibrium point of the homogeneous
Kuramoto model on `SimpleGraph.completeGraph V` if and only if either all phase differences
`θ₀ i - θ₀ j` are integer multiples of `π` or `∑ i, phaseVec θ₀ i = 0`. -/
theorem isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero {ε : ℝ} (hε : ε ≠ 0)
    (θ₀ : V → ℝ) :
    IsEquilibriumPoint (kuramotoField ((SimpleGraph.completeGraph V).adjMatrix ℝ) ε) θ₀ ↔
      (∀ i j : V, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) ∨
        ∑ i : V, phaseVec θ₀ i = 0 := by
  rw [isEquilibriumPoint_kuramotoField_iff_of_ne_zero hε,
    forall_sum_adjMatrix_completeGraph_sin_eq_zero_iff]

/-- For nonzero coupling `ε ≠ 0`, `θ₀ : V → ℝ` is a zero-frequency co-rotating equilibrium
`Dynamics.IsCoRotatingEquilibrium (SimpleGraph.completeGraph V) 0 (fun _ _ ↦ ε) 0 θ₀` if and only
if either all phase differences `θ₀ i - θ₀ j` are integer multiples of `π` or
`∑ i, phaseVec θ₀ i = 0`. -/
theorem isCoRotatingEquilibrium_completeGraph_iff_of_ne_zero {ε : ℝ} (hε : ε ≠ 0)
    (θ₀ : V → ℝ) :
    Dynamics.IsCoRotatingEquilibrium (SimpleGraph.completeGraph V) 0 (fun _ _ ↦ ε) 0 θ₀ ↔
      (∀ i j : V, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) ∨
        ∑ i : V, phaseVec θ₀ i = 0 := by
  rw [← isEquilibriumPoint_kuramotoField_adjMatrix_iff_isCoRotatingEquilibrium,
    isEquilibriumPoint_kuramotoField_completeGraph_iff_of_ne_zero hε]

end CompleteGraphClassification

/-! ### 4. Zero-Coupling Counterexample and Intended-Domain Non-Vacuity Benchmarks -/

/-- At zero coupling `ε = 0` on `K_2` with `θ₀ = ![0, π / 2]`, `θ₀` is an equilibrium point of the
homogeneous Kuramoto vector field, yet neither pairwise `πℤ`-congruence nor vanishing phase sum
holds, refuting the unguarded equivalence when `ε = 0`. -/
theorem erratum_completeGraph_classification_zero_coupling_counterexample :
    let θ₀ : Fin 2 → ℝ := ![0, Real.pi / 2]
    IsEquilibriumPoint (kuramotoField ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0) θ₀ ∧
      ¬ (∀ i j : Fin 2, ∃ k : ℤ, θ₀ i - θ₀ j = k * Real.pi) ∧
      ∑ i : Fin 2, phaseVec θ₀ i ≠ 0 := by
  intro θ₀
  refine ⟨by simp, ?_, ?_⟩
  · intro h
    obtain ⟨k, hk⟩ := h 1 0
    have hdiff : Real.pi / 2 = k * Real.pi := by simpa [θ₀] using hk
    have h2k : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      push_cast
      linarith
    have h2k_int : (1 : ℤ) = 2 * k := Int.cast_injective h2k
    omega
  · intro hsum
    have hre := congrArg Complex.re hsum
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, phaseVec_apply, θ₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.one_re, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.zero_re] at hre
    have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
      rw [mul_comm, show (Real.pi : ℂ) / 2 * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    rw [hexp, Complex.I_re] at hre
    norm_num at hre

section NonVacuityWitness

/-- Joint intended-domain non-vacuity benchmark:
1. On the symmetric `4`-cycle `Matrix.circulant ![0, 1, 0, 1]`, the nontrivial twisted state
   `twistedState 4 1` (with values `0, π / 2, π, 3 * π / 2`) is both an analytical equilibrium
   and a classical Kuramoto equilibrium for every `ε : ℝ`.
2. On the complete graph `K_3`, the twisted state `twistedState 3 1` satisfies
   `∑ k, phaseVec (twistedState 3 1) k = 0` and is an analytical equilibrium, a classical
   Kuramoto equilibrium, and a `Dynamics.IsCoRotatingEquilibrium` for every `ε : ℝ`, while
   failing pairwise `πℤ`-congruence (separating the two classification branches). -/
theorem circulant_completeGraph_nonvacuity_witness :
    let c4 : Fin 4 → ℝ := ![0, 1, 0, 1]
    (Matrix.circulant c4).IsSymm ∧
      twistedState 4 1 0 = 0 ∧
      twistedState 4 1 1 = Real.pi / 2 ∧
      twistedState 4 1 2 = Real.pi ∧
      twistedState 4 1 3 = 3 * Real.pi / 2 ∧
      (∀ ε : ℝ, IsAnalyticalEquilibrium (Matrix.circulant c4) ε (twistedState 4 1)) ∧
      (∀ ε : ℝ, IsEquilibriumPoint (kuramotoField (Matrix.circulant c4) ε) (twistedState 4 1)) ∧
      ∑ k : Fin 3, phaseVec (twistedState 3 1) k = 0 ∧
      ¬ (∀ a b : Fin 3, ∃ k : ℤ, twistedState 3 1 a - twistedState 3 1 b = k * Real.pi) ∧
      (∀ ε : ℝ, IsAnalyticalEquilibrium ((SimpleGraph.completeGraph (Fin 3)).adjMatrix ℝ)
        ε (twistedState 3 1)) ∧
      (∀ ε : ℝ, IsEquilibriumPoint
        (kuramotoField ((SimpleGraph.completeGraph (Fin 3)).adjMatrix ℝ) ε)
        (twistedState 3 1)) ∧
      (∀ ε : ℝ, Dynamics.IsCoRotatingEquilibrium (SimpleGraph.completeGraph (Fin 3))
        0 (fun _ _ ↦ ε) 0 (twistedState 3 1)) := by
  intro c4
  have hc4 : (Matrix.circulant c4).IsSymm := by
    rw [Matrix.Fin.circulant_isSymm_iff]
    intro i
    fin_cases i <;> rfl
  have hsum3 : ∑ k : Fin 3, phaseVec (twistedState 3 1) k = 0 :=
    sum_phaseVec_twistedState_eq_zero (by decide)
  refine ⟨hc4, ?_, ?_, ?_, ?_, ?_, ?_, hsum3, ?_, ?_, ?_, ?_⟩
  · simp
  · simp; ring
  · simp; ring
  · simp; ring
  · exact fun ε ↦ isAnalyticalEquilibrium_circulant_twistedState hc4 1 ε
  · exact fun ε ↦ isEquilibriumPoint_kuramotoField_circulant_twistedState hc4 1 ε
  · intro hcong
    obtain ⟨k, hk⟩ := hcong 1 0
    have hdiff : 2 * Real.pi / 3 = k * Real.pi := by
      simpa [twistedState_apply] using hk
    have h3k : (2 : ℝ) = (3 * k : ℤ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      push_cast
      linarith
    have h3k_int : (2 : ℤ) = 3 * k := Int.cast_injective h3k
    omega
  · exact fun ε ↦ isAnalyticalEquilibrium_completeGraph_of_sum_eq_zero hsum3 ε
  · exact fun ε ↦ isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero hsum3 ε
  · exact fun ε ↦ (isEquilibriumPoint_kuramotoField_adjMatrix_iff_isCoRotatingEquilibrium
      (SimpleGraph.completeGraph (Fin 3)) ε (twistedState 3 1)).mp
      (isEquilibriumPoint_kuramotoField_completeGraph_of_sum_eq_zero hsum3 ε)

end NonVacuityWitness

end Papers.arxiv_2111_02568
