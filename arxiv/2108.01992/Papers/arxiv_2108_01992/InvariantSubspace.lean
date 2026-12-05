module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SpectralGraph.JohnsonSpectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Papers.arxiv_2108_01992.WilcoxFormula

/-!
# Spatial Search Model, Invariant Subspace, and Spectral Intertwining on Johnson Graphs

Formalizes Section 2 and Section 2.1 (lines 104–179) of Hajime Tanaka, Mohamed Sabri, and Renato
Portugal, *Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk*
(`arXiv:2108.01992v1`), under standard Lean axioms on
$\mathcal{H} = \ell^2(V(J(V, k)), \mathbb{C})$:
1. **Full-graph CTQW model**: `JohnsonVertex`, `JohnsonHilbert`, boundary identifications
   ($J(V, 1) \simeq_g K_V$, strong regularity of $J(V, 2)$, diameter $k$ under $2k \le |V|$),
   `vertexKet`, `markedProjMatrix`, `searchHamiltonian`, `uniformState`, `searchState`, norm
   conservation, and `successProb` with marked-vertex independence.
2. **Distance shells & $\mathcal{H}_{\mathrm{inv}}$**: `distShell`, `shellKet`, and `invSubspace`
   with metric partition, cardinality $\binom{k}{\ell}\binom{n - k}{\ell}$, orthonormality,
   dimension $k + 1$, and shell-constancy characterization.
3. **Spectral basis & intertwining**: `eigProjMatrix`, `projNormSeq`, `eigBasisKet` spanning
   `invSubspace`, $P_0 = |s\rangle\langle s|$, $|\lambda_0\rangle = |s\rangle$,
   $|w\rangle = \sum_\ell p_\ell |\lambda_\ell\rangle$, reduced matrices, `eigCoordEmbed`, exact
   operator/exponential intertwining, and $J(\mathrm{Fin}\,4, 2)$ sanity checks.

## Main declarations

- **Full-graph model**: `Papers.arxiv_2108_01992.JohnsonVertex`,
  `Papers.arxiv_2108_01992.JohnsonHilbert`, `Papers.arxiv_2108_01992.card_johnsonVertex`,
  `Papers.arxiv_2108_01992.johnsonGraphOneIsoComplete`,
  `Papers.arxiv_2108_01992.triangularGraph_isSRGWith`,
  `Papers.arxiv_2108_01992.diam_johnsonGraph_of_two_mul_le`,
  `Papers.arxiv_2108_01992.vertexKet`, `Papers.arxiv_2108_01992.markedProjMatrix`,
  `Papers.arxiv_2108_01992.searchHamiltonian`,
  `Papers.arxiv_2108_01992.isHermitian_searchHamiltonian`,
  `Papers.arxiv_2108_01992.uniformState`, `Papers.arxiv_2108_01992.norm_uniformState`,
  `Papers.arxiv_2108_01992.searchState`, `Papers.arxiv_2108_01992.norm_searchState`,
  `Papers.arxiv_2108_01992.successProb`, `Papers.arxiv_2108_01992.successProb_le_one`,
  `Papers.arxiv_2108_01992.successProb_eq_of_marked`.
- **Shells & $\mathcal{H}_{\mathrm{inv}}$**: `Papers.arxiv_2108_01992.distShell`,
  `Papers.arxiv_2108_01992.mem_distShell_iff_dist`,
  `Papers.arxiv_2108_01992.biUnion_distShell_eq_univ`,
  `Papers.arxiv_2108_01992.card_distShell`, `Papers.arxiv_2108_01992.card_distShell_pos`,
  `Papers.arxiv_2108_01992.shellKet`, `Papers.arxiv_2108_01992.orthonormal_shellKet`,
  `Papers.arxiv_2108_01992.invSubspace`, `Papers.arxiv_2108_01992.finrank_invSubspace`,
  `Papers.arxiv_2108_01992.mem_invSubspace_iff`,
  `Papers.arxiv_2108_01992.vertexKet_mem_invSubspace`,
  `Papers.arxiv_2108_01992.uniformState_mem_invSubspace`.
- **Spectral intertwining & $J(4, 2)$ checks**: `Papers.arxiv_2108_01992.eigProjMatrix`,
  `Papers.arxiv_2108_01992.sum_eigProjMatrix_eq_one`,
  `Papers.arxiv_2108_01992.sum_smul_eigProjMatrix_eq_adjMatrix`,
  `Papers.arxiv_2108_01992.norm_sq_eigProj_vertexKet`,
  `Papers.arxiv_2108_01992.norm_sq_eigProj_vertexKet_eq_factorial`,
  `Papers.arxiv_2108_01992.projNormSeq`,
  `Papers.arxiv_2108_01992.projNormSeq_eq_norm_eigProj_vertexKet`,
  `Papers.arxiv_2108_01992.projNormSeq_sq_eq_factorial`,
  `Papers.arxiv_2108_01992.eigBasisKet`, `Papers.arxiv_2108_01992.orthonormal_eigBasisKet`,
  `Papers.arxiv_2108_01992.adjMatrix_mulVec_eigBasisKet`,
  `Papers.arxiv_2108_01992.eigBasisKet_mem_invSubspace`,
  `Papers.arxiv_2108_01992.span_eigBasisKet_eq_invSubspace`,
  `Papers.arxiv_2108_01992.eigBasisKet_zero`,
  `Papers.arxiv_2108_01992.toLp_eigProjMatrix_zero_mulVec`,
  `Papers.arxiv_2108_01992.vertexKet_eq_sum_eigBasisKet`,
  `Papers.arxiv_2108_01992.redAdjMatrix`, `Papers.arxiv_2108_01992.redMarkedMatrix`,
  `Papers.arxiv_2108_01992.redSearchHamiltonian`, `Papers.arxiv_2108_01992.eigCoordEmbed`,
  `Papers.arxiv_2108_01992.adjMatrix_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.markedProjMatrix_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.searchHamiltonian_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.exp_searchHamiltonian_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.searchState_eq_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.successProb_eq_redSearchHamiltonian`,
  `Papers.arxiv_2108_01992.octaMarkedVertex`,
  `Papers.arxiv_2108_01992.card_distShell_octaMarkedVertex`,
  `Papers.arxiv_2108_01992.finrank_invSubspace_octaMarkedVertex`,
  `Papers.arxiv_2108_01992.projNormSeq_four_two_sq`,
  `Papers.arxiv_2108_01992.redAdjMatrix_four_two_diag`,
  `Papers.arxiv_2108_01992.successProb_octaMarkedVertex_zero`.

## Source correspondence

- `main.tex`, Section 2 (``, lines 104–126):
  `Papers.arxiv_2108_01992.johnsonGraphOneIsoComplete`,
  `Papers.arxiv_2108_01992.triangularGraph_isSRGWith`, `Papers.arxiv_2108_01992.vertexKet`,
  `Papers.arxiv_2108_01992.markedProjMatrix`, `Papers.arxiv_2108_01992.searchHamiltonian`,
  `Papers.arxiv_2108_01992.uniformState`, `Papers.arxiv_2108_01992.searchState`,
  `Papers.arxiv_2108_01992.successProb`, `Papers.arxiv_2108_01992.successProb_eq_of_marked`.
- `main.tex`, Section 2.1 (``, ``,
  ``, ``, lines 128–179):
  `Papers.arxiv_2108_01992.diam_johnsonGraph_of_two_mul_le`,
  `Papers.arxiv_2108_01992.distShell`, `Papers.arxiv_2108_01992.card_distShell`,
  `Papers.arxiv_2108_01992.shellKet`, `Papers.arxiv_2108_01992.invSubspace`,
  `Papers.arxiv_2108_01992.finrank_invSubspace`, `Papers.arxiv_2108_01992.mem_invSubspace_iff`,
  `Papers.arxiv_2108_01992.eigProjMatrix`, `Papers.arxiv_2108_01992.norm_sq_eigProj_vertexKet`,
  `Papers.arxiv_2108_01992.projNormSeq`, `Papers.arxiv_2108_01992.eigBasisKet`,
  `Papers.arxiv_2108_01992.span_eigBasisKet_eq_invSubspace`,
  `Papers.arxiv_2108_01992.toLp_eigProjMatrix_zero_mulVec`,
  `Papers.arxiv_2108_01992.eigBasisKet_zero`,
  `Papers.arxiv_2108_01992.vertexKet_eq_sum_eigBasisKet`,
  `Papers.arxiv_2108_01992.redAdjMatrix`,
  `Papers.arxiv_2108_01992.redMarkedMatrix`, `Papers.arxiv_2108_01992.redSearchHamiltonian`,
  `Papers.arxiv_2108_01992.eigCoordEmbed`,
  `Papers.arxiv_2108_01992.adjMatrix_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.markedProjMatrix_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.searchHamiltonian_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.exp_searchHamiltonian_mulVec_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.searchState_eq_eigCoordEmbed`,
  `Papers.arxiv_2108_01992.successProb_eq_redSearchHamiltonian`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2108_01992

/-! ### 1. Full-Graph CTQW Spatial Search Model on `SimpleGraph.johnsonGraph V k` -/

/-- Vertex type of the Johnson graph $J(V, k)$: $k$-element subsets of $V$. -/
abbrev JohnsonVertex (V : Type*) (k : ℕ) := {s : Finset V // s.card = k}
/-- Full vertex Hilbert space $\ell^2(V(J(V, k)), \mathbb{C})$ associated with $J(V, k)$. -/
abbrev JohnsonHilbert (V : Type*) (k : ℕ) := EuclideanSpace ℂ (JohnsonVertex V k)
/-- The number of vertices of $J(V, k)$ on a finite ground set $V$ is $\binom{|V|}{k}$. -/
theorem card_johnsonVertex (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (JohnsonVertex V k) = (Fintype.card V).choose k :=
  SimpleGraph.card_finset_card_eq k
/-- Canonical graph isomorphism identifying $J(V, 1)$ with the complete graph $\top$ on $V$. -/
def johnsonGraphOneIsoComplete (V : Type*) [DecidableEq V] :
    SimpleGraph.johnsonGraph V 1 ≃g (⊤ : SimpleGraph V) := SimpleGraph.johnsonGraphOneIsoTop V
theorem johnsonGraphOneIsoComplete_def (V : Type*) [DecidableEq V] :
    johnsonGraphOneIsoComplete V = SimpleGraph.johnsonGraphOneIsoTop V := rfl
/-- Whenever $2 \le |V|$, the triangular graph $J(V, 2)$ is strongly regular with parameters
$(\binom{|V|}{2}, 2(|V| - 2), |V| - 2, 4)$. -/
theorem triangularGraph_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    (h2 : 2 ≤ Fintype.card V) :
    (SimpleGraph.johnsonGraph V 2).IsSRGWith ((Fintype.card V).choose 2)
      (2 * (Fintype.card V - 2)) (Fintype.card V - 2) 4 :=
  SimpleGraph.isSRGWith_johnsonGraph_two h2
/-- Under $2k \le |V|$, the Johnson graph $J(V, k)$ has diameter $k$. -/
theorem diam_johnsonGraph_of_two_mul_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) : (SimpleGraph.johnsonGraph V k).diam = k := by
  rw [SimpleGraph.diam_johnsonGraph (by omega)]; omega

/-- Computational basis ket $|w\rangle \in \ell^2(V(J(V, k)), \mathbb{C})$ at vertex $w$. -/
def vertexKet {V : Type*} [DecidableEq V] {k : ℕ} (w : JohnsonVertex V k) : JohnsonHilbert V k :=
  EuclideanSpace.single w (1 : ℂ)
theorem vertexKet_def {V : Type*} [DecidableEq V] {k : ℕ} (w : JohnsonVertex V k) :
    vertexKet w = EuclideanSpace.single w (1 : ℂ) := rfl
@[simp, grind =] theorem vertexKet_apply {V : Type*} [DecidableEq V] {k : ℕ}
    (w v : JohnsonVertex V k) : vertexKet w v = if v = w then 1 else 0 := by
  simp [vertexKet_def, PiLp.single_apply]
/-- Every computational basis ket $|w\rangle$ has unit Euclidean norm. -/
@[simp] theorem norm_vertexKet {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : JohnsonVertex V k) : ‖vertexKet w‖ = 1 := by rw [vertexKet_def, PiLp.norm_single, norm_one]
/-- Orthonormality of computational basis kets: $\langle w | v \rangle = \delta_{w, v}$. -/
theorem inner_vertexKet {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w v : JohnsonVertex V k) : ⟪vertexKet w, vertexKet v⟫_ℂ = if w = v then 1 else 0 := by
  rw [vertexKet_def, EuclideanSpace.inner_single_left, vertexKet_apply, map_one, one_mul]
/-- Taking the inner product against $|w\rangle$ extracts $\psi(w)$. -/
@[simp] theorem inner_vertexKet_right {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : JohnsonVertex V k) (ψ : JohnsonHilbert V k) : ⟪vertexKet w, ψ⟫_ℂ = ψ w := by
  rw [vertexKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Rank-one marked-vertex oracle projector $|w\rangle\langle w|$ on $V(J(V, k))$. -/
def markedProjMatrix {V : Type*} [DecidableEq V] {k : ℕ} (w : JohnsonVertex V k) :
    Matrix (JohnsonVertex V k) (JohnsonVertex V k) ℂ := Matrix.single w w (1 : ℂ)
theorem markedProjMatrix_def {V : Type*} [DecidableEq V] {k : ℕ} (w : JohnsonVertex V k) :
    markedProjMatrix w = Matrix.single w w (1 : ℂ) := rfl
@[simp, grind =] theorem markedProjMatrix_apply {V : Type*} [DecidableEq V] {k : ℕ}
    (w u v : JohnsonVertex V k) : markedProjMatrix w u v = if u = w ∧ v = w then 1 else 0 := by
  simp [markedProjMatrix_def, Matrix.single_apply, eq_comm]
/-- The oracle projector $|w\rangle\langle w|$ is Hermitian. -/
theorem isHermitian_markedProjMatrix {V : Type*} [DecidableEq V] {k : ℕ}
    (w : JohnsonVertex V k) : (markedProjMatrix w).IsHermitian := by
  ext u v; simp [Matrix.conjTranspose_apply, and_comm]
/-- The oracle projector $|w\rangle\langle w|$ is idempotent. -/
@[simp, grind =] theorem markedProjMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : JohnsonVertex V k) : markedProjMatrix w * markedProjMatrix w = markedProjMatrix w := by
  rw [markedProjMatrix_def, Matrix.single_mul_single_same, mul_one]
/-- Action of $|w\rangle\langle w|$ on $\psi$ equals $\langle w | \psi \rangle |w\rangle$. -/
theorem toLp_markedProjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (w : JohnsonVertex V k) (ψ : JohnsonHilbert V k) :
    WithLp.toLp 2 (markedProjMatrix w *ᵥ ψ.ofLp) = ⟪vertexKet w, ψ⟫_ℂ • vertexKet w := by
  ext u; simp only [Matrix.mulVec, dotProduct, markedProjMatrix_apply, inner_vertexKet_right,
    WithLp.ofLp_smul, Pi.smul_apply, vertexKet_apply, smul_eq_mul]
  by_cases hu : u = w; · subst hu; simp
  · simp [hu]

/-- Full-graph spatial search Hamiltonian $H = -\gamma A - |w\rangle\langle w|$ on $J(V, k)$. -/
def searchHamiltonian (V : Type*) [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) : Matrix (JohnsonVertex V k) (JohnsonVertex V k) ℂ :=
  -(γ : ℂ) • (SimpleGraph.johnsonGraph V k).adjMatrix ℂ - markedProjMatrix w
theorem searchHamiltonian_def (V : Type*) [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) : searchHamiltonian V k γ w =
      -(γ : ℂ) • (SimpleGraph.johnsonGraph V k).adjMatrix ℂ - markedProjMatrix w := rfl
private lemma isHermitian_adjMatrix_complex {V : Type*} [DecidableEq V] (k : ℕ) :
    ((SimpleGraph.johnsonGraph V k).adjMatrix ℂ).IsHermitian := by
  ext u v; simp [Matrix.conjTranspose_apply, SimpleGraph.adj_comm]
/-- The spatial search Hamiltonian $H = -\gamma A - |w\rangle\langle w|$ is Hermitian. -/
theorem isHermitian_searchHamiltonian (V : Type*) [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) : (searchHamiltonian V k γ w).IsHermitian := by
  rw [searchHamiltonian_def]; refine Matrix.IsHermitian.sub ?_ (isHermitian_markedProjMatrix w)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_adjMatrix_complex k).eq]; simp

/-- Uniform superposition state $|s\rangle = \frac{1}{\sqrt{N}} \sum_{v \in V(J(V, k))} |v\rangle$
where $N = \binom{|V|}{k}$. -/
def uniformState (V : Type*) [Fintype V] (k : ℕ) : JohnsonHilbert V k :=
  WithLp.toLp 2 (fun _ : JohnsonVertex V k ↦ (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹)
theorem uniformState_def (V : Type*) [Fintype V] (k : ℕ) : uniformState V k =
    WithLp.toLp 2 (fun _ ↦ (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹) := rfl
@[simp, grind =] theorem uniformState_apply (V : Type*) [Fintype V] (k : ℕ)
    (v : JohnsonVertex V k) :
    uniformState V k v = (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹ := rfl
/-- Computational-basis expansion $|s\rangle = \frac{1}{\sqrt{\binom{|V|}{k}}} \sum_v |v\rangle$. -/
theorem uniformState_eq_smul_sum_vertexKet (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    uniformState V k = (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹ •
      ∑ v : JohnsonVertex V k, vertexKet v := by ext u; simp [WithLp.ofLp_sum, Finset.sum_apply]
/-- When $k \le |V|$, the uniform initial state $|s\rangle$ has unit Euclidean norm. -/
theorem norm_uniformState {V : Type*} [Fintype V] {k : ℕ}
    (hkn : k ≤ Fintype.card V) : ‖uniformState V k‖ = 1 := by
  have hpos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (uniformState V k)])
  rw [EuclideanSpace.norm_sq_eq]; simp only [uniformState_apply, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_johnsonVertex]; exact mul_inv_cancel₀ hpos.ne'

/-- Search state $|\psi(t)\rangle = \mathrm{e}^{-\mathrm{i} H t}|s\rangle$ at $t \in \mathbb{R}$. -/
def searchState (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) : JohnsonHilbert V k :=
  WithLp.toLp 2 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w) *ᵥ
    (uniformState V k).ofLp)
theorem searchState_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) : searchState V k γ w t = WithLp.toLp 2
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w) *ᵥ
        (uniformState V k).ofLp) := rfl
@[simp, grind =] theorem searchState_zero (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) : searchState V k γ w 0 = uniformState V k := by simp [searchState_def]
/-- Norm conservation under unitary Schrödinger evolution when $k \le |V|$. -/
theorem norm_searchState {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hkn : k ≤ Fintype.card V) (γ : ℝ) (w : JohnsonVertex V k) (t : ℝ) :
    ‖searchState V k γ w t‖ = 1 := by
  rw [searchState_def, norm_toLp_exp_neg_I_smul_mulVec
    (isHermitian_searchHamiltonian V k γ w) t, WithLp.toLp_ofLp, norm_uniformState hkn]

/-- Spatial search success probability $p_{\mathrm{succ}}(t) = |\langle w | \psi(t)\rangle|^2$. -/
def successProb (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) : ℝ := ‖⟪vertexKet w, searchState V k γ w t⟫_ℂ‖ ^ 2
theorem successProb_def (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k γ w t = ‖⟪vertexKet w, searchState V k γ w t⟫_ℂ‖ ^ 2 := rfl
/-- Pointwise amplitude form $p_{\mathrm{succ}}(t) = |\psi(t)(w)|^2$. -/
theorem successProb_eq_norm_apply_sq (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k γ w t = ‖searchState V k γ w t w‖ ^ 2 := by
  rw [successProb_def, inner_vertexKet_right]
/-- The success probability is nonnegative at all times. -/
theorem successProb_nonneg (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) : 0 ≤ successProb V k γ w t := sq_nonneg _
/-- When $k \le |V|$, the success probability is at most $1$ at all times. -/
theorem successProb_le_one {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hkn : k ≤ Fintype.card V) (γ : ℝ) (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k γ w t ≤ 1 := by
  rw [successProb_def]
  exact pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq
    (by rw [norm_vertexKet, norm_searchState hkn, mul_one]))

private lemma exp_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) (M : Matrix ι ι ℂ) :
    NormedSpace.exp (Matrix.reindex e e M) = Matrix.reindex e e (NormedSpace.exp M) := by
  let P : Matrix ι ι ℂ := Matrix.of fun i j ↦ if j = e.symm i then 1 else 0
  let Q : Matrix ι ι ℂ := Matrix.of fun i j ↦ if i = e.symm j then 1 else 0
  have hPQ : P * Q = 1 := by ext i j; simp [P, Q, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hQP : Q * P = 1 := by
    ext i j; simp only [P, Q, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e j)]; · simp
    · intro b _ hne
      simp [show ¬ j = e.symm b from fun h ↦ hne (by rw [h, Equiv.apply_symm_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hconj (X : Matrix ι ι ℂ) : Matrix.reindex e e X = P * X * P⁻¹ := by
    rw [Matrix.inv_eq_right_inv hPQ]; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, P, Q, Matrix.mul_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro a _ hne; simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro b _ hne; simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hconj M, Matrix.exp_conj P M ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, ← hconj]

/-- Marked-vertex independence of the success probability by vertex-transitivity of $J(V, k)$. -/
theorem successProb_eq_of_marked (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) (γ : ℝ)
    (w₁ w₂ : JohnsonVertex V k) (t : ℝ) :
    successProb V k γ w₁ t = successProb V k γ w₂ t := by
  obtain ⟨σ, hσ⟩ := SimpleGraph.exists_perm_johnsonGraphIso_apply w₁ w₂
  let iso := SimpleGraph.johnsonGraphIso σ k
  let e : JohnsonVertex V k ≃ JohnsonVertex V k := iso.toEquiv
  have hew : e w₁ = w₂ := hσ
  have hAdj : Matrix.reindex e e ((SimpleGraph.johnsonGraph V k).adjMatrix ℂ) =
      (SimpleGraph.johnsonGraph V k).adjMatrix ℂ := by
    ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    change (if (SimpleGraph.johnsonGraph V k).Adj (iso.symm u) (iso.symm v) then (1 : ℂ) else 0) = _
    simp only [iso.symm.map_rel_iff]
  have hMark : Matrix.reindex e e (markedProjMatrix w₁) = markedProjMatrix w₂ := by
    ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, markedProjMatrix_apply]
    have hu : e.symm u = w₁ ↔ u = w₂ := by rw [← hew, Equiv.symm_apply_eq]
    have hv : e.symm v = w₁ ↔ v = w₂ := by rw [← hew, Equiv.symm_apply_eq]
    simp [hu, hv]
  have hHam : Matrix.reindex e e ((-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w₁) =
      (-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w₂ := by
    simp only [searchHamiltonian_def, Matrix.reindex_apply, Matrix.submatrix_smul,
      Matrix.submatrix_sub]
    change (-Complex.I * (t : ℂ)) •
        (-(γ : ℂ) • Matrix.reindex e e ((SimpleGraph.johnsonGraph V k).adjMatrix ℂ) -
          Matrix.reindex e e (markedProjMatrix w₁)) = _
    rw [hAdj, hMark]
  have hAmp : searchState V k γ w₂ t w₂ = searchState V k γ w₁ t w₁ := by
    simp only [searchState_def, WithLp.ofLp_toLp, ← hHam, exp_reindex]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      uniformState_apply, show e.symm w₂ = w₁ by rw [← hew]; exact e.symm_apply_apply w₁]
    exact Equiv.sum_comp e.symm fun v ↦
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w₁) w₁ v *
        (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹
  rw [successProb_eq_norm_apply_sq, successProb_eq_norm_apply_sq, hAmp]

/-! ### 2. Distance Shells $\nu_\ell$, Orthonormal Shell Basis, and $\mathcal{H}_{\mathrm{inv}}$ -/

section DistanceShells

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Distance shell $\nu_\ell(w) = \{v \in V(J(V, k)) : \ell \le k \land |v \cap w| = k - \ell\}$
around a marked vertex $w$. -/
def distShell (w : JohnsonVertex V k) (ℓ : ℕ) : Finset (JohnsonVertex V k) :=
  Finset.univ.filter fun v ↦ ℓ ≤ k ∧ (v.1 ∩ w.1).card = k - ℓ
theorem distShell_def (w : JohnsonVertex V k) (ℓ : ℕ) :
    distShell w ℓ = Finset.univ.filter fun v ↦ ℓ ≤ k ∧ (v.1 ∩ w.1).card = k - ℓ := rfl
@[simp, grind =] theorem mem_distShell_iff {w v : JohnsonVertex V k} {ℓ : ℕ} :
    v ∈ distShell w ℓ ↔ ℓ ≤ k ∧ (v.1 ∩ w.1).card = k - ℓ := by simp [distShell_def]
/-- Metric characterization: $v \in \nu_\ell(w)$ iff `dist v w = ℓ` in $J(V, k)$. -/
theorem mem_distShell_iff_dist {w v : JohnsonVertex V k} {ℓ : ℕ} :
    v ∈ distShell w ℓ ↔ (SimpleGraph.johnsonGraph V k).dist v w = ℓ := by
  have hle : (v.1 ∩ w.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
  rw [mem_distShell_iff, SimpleGraph.dist_johnsonGraph]; omega
/-- At distance $0$, $\nu_0(w) = \{w\}$. -/
@[simp, grind =] theorem distShell_zero (w : JohnsonVertex V k) : distShell w 0 = {w} := by
  ext v; rw [mem_distShell_iff, Finset.mem_singleton]
  simp only [Nat.zero_le, Nat.sub_zero, true_and]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp [v.2]⟩
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, v.2])).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, w.2]))
/-- Distinct distance shells around $w$ are disjoint. -/
theorem disjoint_distShell (w : JohnsonVertex V k) {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (distShell w ℓ₁) (distShell w ℓ₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((mem_distShell_iff_dist.mp hv₁).symm.trans (mem_distShell_iff_dist.mp hv₂))
/-- The family `ℓ ↦ distShell w ℓ` is pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_distShell (w : JohnsonVertex V k) :
    (Set.univ : Set ℕ).PairwiseDisjoint (distShell w) :=
  fun _ _ _ _ hne ↦ disjoint_distShell w hne
/-- The distance shells $\nu_0(w), \dots, \nu_k(w)$ partition $V(J(V, k))$. -/
theorem biUnion_distShell_eq_univ (w : JohnsonVertex V k) :
    (Finset.range (k + 1)).biUnion (distShell w) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_range, mem_distShell_iff_dist, Finset.mem_univ,
    iff_true]
  exact ⟨(SimpleGraph.johnsonGraph V k).dist v w, by rw [SimpleGraph.dist_johnsonGraph]; omega, rfl⟩

private lemma union_inter_eq_left_of_sdiff {A B W : Finset V} (hA : A ⊆ W)
    (hB : B ⊆ Finset.univ \ W) : (A ∪ B) ∩ W = A := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim id fun hxB ↦ absurd hxW (Finset.mem_sdiff.mp (hB hxB)).2,
    fun hxA ↦ ⟨Or.inl hxA, hA hxA⟩⟩
private lemma union_sdiff_eq_right_of_sdiff {A B W : Finset V} (hA : A ⊆ W)
    (hB : B ⊆ Finset.univ \ W) : (A ∪ B) \ W = B := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hx, hnx⟩ ↦ hx.elim (fun hxA ↦ absurd (hA hxA) hnx) id,
    fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hB hxB)).2⟩⟩

/-- Exact cardinality $|\nu_\ell(w)| = \binom{k}{\ell}\binom{|V| - k}{\ell}$. -/
@[simp, grind =] theorem card_distShell (w : JohnsonVertex V k) (ℓ : ℕ) :
    (distShell w ℓ).card = k.choose ℓ * (Fintype.card V - k).choose ℓ := by
  by_cases hℓk : ℓ ≤ k
  · have hprod : #(w.1.powersetCard (k - ℓ) ×ˢ (Finset.univ \ w.1).powersetCard ℓ) =
        k.choose ℓ * (Fintype.card V - k).choose ℓ := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, w.2,
        Finset.card_sdiff_of_subset (Finset.subset_univ w.1), Finset.card_univ, w.2,
        Nat.choose_symm hℓk]
    rw [← hprod]
    refine (Finset.card_bij
      (fun p hp ↦ ⟨p.1 ∪ p.2, by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hp1
        obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.mp hp2
        have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (hsub2 hx2)).2 (hsub1 hx1)
        rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega⟩)
      ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hp1
      exact mem_distShell_iff.mpr ⟨hℓk, by
        change #((p.1 ∪ p.2) ∩ w.1) = k - ℓ
        rw [union_inter_eq_left_of_sdiff hsub1 (Finset.mem_powersetCard.mp hp2).1, hcard1]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hu : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := congrArg Subtype.val heq
      have hs1₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).1
      have hs2₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).1
      have hs1₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).1
      have hs2₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).1
      exact Prod.ext
        (by rw [← union_inter_eq_left_of_sdiff hs1₁ hs2₁, hu,
              union_inter_eq_left_of_sdiff hs1₂ hs2₂])
        (by rw [← union_sdiff_eq_right_of_sdiff hs1₁ hs2₁, hu,
              union_sdiff_eq_right_of_sdiff hs1₂ hs2₂])
    · intro v hv
      obtain ⟨_, hcard_inter⟩ := mem_distShell_iff.mp hv
      have hcard_sdiff : #(v.1 \ w.1) = ℓ := by
        have h := Finset.card_sdiff_add_card_inter v.1 w.1; rw [v.2, hcard_inter] at h; omega
      refine ⟨(v.1 ∩ w.1, v.1 \ w.1), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard_inter⟩,
          Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, hcard_sdiff⟩⟩, Subtype.ext ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · have hlt : k < ℓ := Nat.lt_of_not_ge hℓk
    have hemp : distShell w ℓ = ∅ := by ext v; simp [mem_distShell_iff, not_le.mpr hlt]
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt, zero_mul]

/-- When $2k \le |V|$ and $\ell \le k$, the distance shell $\nu_\ell(w)$ is nonempty. -/
theorem card_distShell_pos {w : JohnsonVertex V k} {ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) : 0 < (distShell w ℓ).card := by
  rw [card_distShell]; exact Nat.mul_pos (Nat.choose_pos hℓk) (Nat.choose_pos (by omega))

/-- Normalized shell state $|\nu_\ell\rangle = |\nu_\ell(w)|^{-1/2} \sum_{v \in \nu_\ell(w)}
|v\rangle$. -/
def shellKet (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) : JohnsonHilbert V k :=
  (((Real.sqrt (distShell w ℓ.1).card : ℝ) : ℂ))⁻¹ • ∑ v ∈ distShell w ℓ.1, vertexKet v
theorem shellKet_def (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) : shellKet w ℓ =
    (((Real.sqrt (distShell w ℓ.1).card : ℝ) : ℂ))⁻¹ • ∑ v ∈ distShell w ℓ.1, vertexKet v := rfl
@[simp, grind =] theorem shellKet_apply (w : JohnsonVertex V k) (ℓ : Fin (k + 1))
    (v : JohnsonVertex V k) : shellKet w ℓ v =
      if v ∈ distShell w ℓ.1 then (((Real.sqrt (distShell w ℓ.1).card : ℝ) : ℂ))⁻¹ else 0 := by
  simp only [shellKet_def, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    vertexKet_apply, smul_eq_mul, Finset.sum_ite_eq, mul_ite, mul_one, mul_zero]
/-- At shell index $0$, $|\nu_0\rangle = |w\rangle$. -/
@[simp] theorem shellKet_zero (w : JohnsonVertex V k) : shellKet w 0 = vertexKet w := by
  ext v; simp [shellKet_apply, vertexKet_apply]
/-- When $2k \le |V|$, $\{|\nu_\ell\rangle : 0 \le \ell \le k\}$ is an orthonormal family. -/
theorem orthonormal_shellKet {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V) :
    Orthonormal ℂ (shellKet w) := by
  refine ⟨fun ℓ ↦ ?_, fun {ℓ₁ ℓ₂} hne ↦ ?_⟩
  · have hpos : (0 : ℝ) < ((distShell w ℓ.1).card : ℝ) := by
      exact_mod_cast card_distShell_pos h2k (Nat.lt_succ_iff.mp ℓ.2)
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (shellKet w ℓ)])
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (v : JohnsonVertex V k) : ‖shellKet w ℓ v‖ ^ 2 =
        if v ∈ distShell w ℓ.1 then (((distShell w ℓ.1).card : ℝ))⁻¹ else 0 := by
      rw [shellKet_apply]; split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  · dsimp only; have hdisj := disjoint_distShell w (Fin.val_ne_of_ne hne)
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ distShell w ℓ₁.1
    · simp [shellKet_apply, hv, Finset.disjoint_left.mp hdisj hv]
    · simp [shellKet_apply, hv]

/-- Invariant subspace $\mathcal{H}_{\mathrm{inv}} = \mathrm{span}_{\mathbb{C}}\{|\nu_\ell\rangle :
0 \le \ell \le k\}$. -/
def invSubspace (w : JohnsonVertex V k) : Submodule ℂ (JohnsonHilbert V k) :=
  Submodule.span ℂ (Set.range (shellKet w))
theorem invSubspace_def (w : JohnsonVertex V k) :
    invSubspace w = Submodule.span ℂ (Set.range (shellKet w)) := rfl
/-- Every shell state $|\nu_\ell\rangle$ belongs to `invSubspace w`. -/
theorem shellKet_mem_invSubspace (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) :
    shellKet w ℓ ∈ invSubspace w := Submodule.subset_span (Set.mem_range_self ℓ)
/-- When $2k \le |V|$, $\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{inv}} = k + 1$. -/
theorem finrank_invSubspace {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V) :
    Module.finrank ℂ (invSubspace w) = k + 1 := by
  rw [invSubspace_def, finrank_span_eq_card (orthonormal_shellKet h2k).linearIndependent,
    Fintype.card_fin]
/-- Shell-constancy characterization of $\mathcal{H}_{\mathrm{inv}}$. -/
theorem mem_invSubspace_iff (w : JohnsonVertex V k) (ψ : JohnsonHilbert V k) :
    ψ ∈ invSubspace w ↔
      ∀ v₁ v₂ : JohnsonVertex V k, (v₁.1 ∩ w.1).card = (v₂.1 ∩ w.1).card → ψ v₁ = ψ v₂ := by
  refine ⟨fun hψ ↦ ?_, fun hconst ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨ℓ, rfl⟩ v₁ v₂ hinter; simp only [shellKet_apply, mem_distShell_iff, hinter]
    · intro _ _ _; rfl
    · intro x y _ _ hx hy v₁ v₂ hinter; simp [hx v₁ v₂ hinter, hy v₁ v₂ hinter]
    · intro c x _ hx v₁ v₂ hinter; simp [hx v₁ v₂ hinter]
  · have hdecomp : ψ = ∑ ℓ : Fin (k + 1), ⟪shellKet w ℓ, ψ⟫_ℂ • shellKet w ℓ := by
      ext v
      have hle : (v.1 ∩ w.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
      let d₀ : Fin (k + 1) := ⟨k - (v.1 ∩ w.1).card, by omega⟩
      have hvd₀ : v ∈ distShell w d₀.1 := mem_distShell_iff.mpr ⟨by omega, by dsimp [d₀]; omega⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single d₀]
      · have hpos : (0 : ℝ) < ((distShell w d₀.1).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨v, hvd₀⟩
        have hsqrt_ne : (((Real.sqrt (distShell w d₀.1).card : ℝ) : ℂ)) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        have hinner : ⟪shellKet w d₀, ψ⟫_ℂ =
            ((Real.sqrt (distShell w d₀.1).card : ℝ) : ℂ) * ψ v := by
          rw [PiLp.inner_apply]
          have hterm (u : JohnsonVertex V k) : inner ℂ (shellKet w d₀ u) (ψ u) =
              if u ∈ distShell w d₀.1 then
                (((Real.sqrt (distShell w d₀.1).card : ℝ) : ℂ))⁻¹ * ψ v else 0 := by
            rw [shellKet_apply]; split_ifs with hu
            · have hu_inter : (u.1 ∩ w.1).card = (v.1 ∩ w.1).card := by
                have h1 := (mem_distShell_iff.mp hu).2; dsimp [d₀] at h1; omega
              rw [hconst u v hu_inter, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]; ring
            · simp
          simp_rw [hterm]
          rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
          have hsq : (((Real.sqrt (distShell w d₀.1).card : ℝ) : ℂ)) *
              (((Real.sqrt (distShell w d₀.1).card : ℝ) : ℂ)) =
              ((distShell w d₀.1).card : ℂ) := by exact_mod_cast Real.mul_self_sqrt hpos.le
          rw [← hsq]; field_simp [hsqrt_ne]
        rw [hinner]; simp only [shellKet_apply, hvd₀, ↓reduceIte]; field_simp [hsqrt_ne]
      · intro ℓ _ hne
        simp [shellKet_apply, show v ∉ distShell w ℓ.1 from fun hvℓ ↦
          Finset.disjoint_left.mp (disjoint_distShell w (Fin.val_ne_of_ne hne)) hvℓ hvd₀]
      · exact fun h ↦ absurd (Finset.mem_univ d₀) h
    rw [hdecomp]
    exact Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (shellKet_mem_invSubspace w ℓ)
/-- The marked basis state $|w\rangle$ belongs to $\mathcal{H}_{\mathrm{inv}}$. -/
theorem vertexKet_mem_invSubspace (w : JohnsonVertex V k) : vertexKet w ∈ invSubspace w := by
  rw [← shellKet_zero w]; exact shellKet_mem_invSubspace w 0
/-- The uniform initial state $|s\rangle$ belongs to $\mathcal{H}_{\mathrm{inv}}$. -/
theorem uniformState_mem_invSubspace (w : JohnsonVertex V k) :
    uniformState V k ∈ invSubspace w := (mem_invSubspace_iff w _).mpr fun _ _ _ ↦ rfl

end DistanceShells

/-! ### 3. Spectral Projectors $P_\ell$, Eigenvector Basis, and Reduced Intertwining -/

/-- Complexified orthogonal spectral projector $P_\ell$ onto the $\lambda_\ell$-eigenspace of
`SimpleGraph.johnsonGraph V k`. -/
def eigProjMatrix (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ) :
    Matrix (JohnsonVertex V k) (JohnsonVertex V k) ℂ :=
  ((SimpleGraph.johnsonGraph V k).spectralProj
    (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ)).map Complex.ofReal
theorem eigProjMatrix_def (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ) :
    eigProjMatrix V k ℓ = ((SimpleGraph.johnsonGraph V k).spectralProj
      (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ)).map Complex.ofReal := rfl
@[simp, grind =] theorem eigProjMatrix_apply (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ)
    (u v : JohnsonVertex V k) :
    eigProjMatrix V k ℓ u v = Complex.ofReal ((SimpleGraph.johnsonGraph V k).spectralProj
      (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ) u v) := rfl
private lemma eigProjMatrix_eq_mapMatrix (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ) :
    eigProjMatrix V k ℓ = RingHom.mapMatrix Complex.ofRealHom
      ((SimpleGraph.johnsonGraph V k).spectralProj
        (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ)) := rfl
private lemma mapMatrix_adjMatrix_johnsonGraph (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    RingHom.mapMatrix Complex.ofRealHom ((SimpleGraph.johnsonGraph V k).adjMatrix ℝ) =
      (SimpleGraph.johnsonGraph V k).adjMatrix ℂ := by
  ext u v; simp [SimpleGraph.adjMatrix_apply]
/-- Every spectral projector $P_\ell$ is Hermitian. -/
theorem isHermitian_eigProjMatrix (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ) :
    (eigProjMatrix V k ℓ).IsHermitian :=
  isHermitian_map_ofReal ((SimpleGraph.johnsonGraph V k).spectralProj_isSymm _)
/-- Every spectral projector $P_\ell$ is idempotent: $P_\ell^2 = P_\ell$. -/
@[simp, grind =] theorem eigProjMatrix_mul_self (V : Type*) [Fintype V] [DecidableEq V] (k ℓ : ℕ) :
    eigProjMatrix V k ℓ * eigProjMatrix V k ℓ = eigProjMatrix V k ℓ := by
  rw [eigProjMatrix_eq_mapMatrix, ← map_mul, (SimpleGraph.johnsonGraph V k).spectralProj_mul_self]
/-- Left multiplication of $P_\ell$ by $A$ scales $P_\ell$ by $\lambda_\ell$. -/
@[simp, grind =] theorem adjMatrix_mul_eigProjMatrix (V : Type*) [Fintype V] [DecidableEq V]
    (k ℓ : ℕ) : (SimpleGraph.johnsonGraph V k).adjMatrix ℂ * eigProjMatrix V k ℓ =
      (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ : ℂ) • eigProjMatrix V k ℓ := by
  rw [← mapMatrix_adjMatrix_johnsonGraph, eigProjMatrix_eq_mapMatrix, ← map_mul,
    (SimpleGraph.johnsonGraph V k).adjMatrix_mul_spectralProj]
  ext u v; simp
/-- Ground spectral projector identity $P_0 = |s\rangle\langle s|$:
$P_0 \psi = \langle s | \psi \rangle |s\rangle$. -/
theorem toLp_eigProjMatrix_zero_mulVec (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (ψ : JohnsonHilbert V k) :
    WithLp.toLp 2 (eigProjMatrix V k 0 *ᵥ ψ.ofLp) =
      ⟪uniformState V k, ψ⟫_ℂ • uniformState V k := by
  ext u
  have hsq : (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ)) *
      (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ)) =
      (((Fintype.card V).choose k : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  simp only [Matrix.mulVec, dotProduct, eigProjMatrix_apply,
    SimpleGraph.spectralProj_johnsonGraph_zero_apply, WithLp.ofLp_smul, Pi.smul_apply,
    uniformState_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, map_inv₀,
    Complex.conj_ofReal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_assoc, ← mul_inv, hsq, Complex.ofReal_inv, mul_comm]

/-- Spectral projection norm sequence $p_\ell(n, k) = \sqrt{m_\ell(n) / \binom{n}{k}}$. -/
def projNormSeq (n k ℓ : ℕ) : ℝ :=
  Real.sqrt ((SimpleGraph.johnsonMultiplicity n ℓ : ℝ) / (n.choose k : ℝ))
theorem projNormSeq_def (n k ℓ : ℕ) : projNormSeq n k ℓ =
    Real.sqrt ((SimpleGraph.johnsonMultiplicity n ℓ : ℝ) / (n.choose k : ℝ)) := rfl
/-- `projNormSeq n k ℓ` is nonnegative. -/
theorem projNormSeq_nonneg (n k ℓ : ℕ) : 0 ≤ projNormSeq n k ℓ := Real.sqrt_nonneg _
/-- When $2k \le n$ and $\ell \le k$, $p_\ell(n, k) > 0$. -/
theorem projNormSeq_pos {n k ℓ : ℕ} (h2k : 2 * k ≤ n) (hℓk : ℓ ≤ k) : 0 < projNormSeq n k ℓ :=
  Real.sqrt_pos.mpr <| div_pos
    (Nat.cast_pos.mpr (SimpleGraph.johnsonMultiplicity_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
@[simp] theorem projNormSeq_zero (n k : ℕ) :
    projNormSeq n k 0 = (Real.sqrt (n.choose k : ℝ))⁻¹ := by
  rw [projNormSeq_def, SimpleGraph.johnsonMultiplicity_zero, Nat.cast_one,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
/-- Square of `projNormSeq`: $p_\ell(n, k)^2 = \frac{m_\ell(n)}{\binom{n}{k}}$. -/
theorem projNormSeq_sq_eq_div (n k ℓ : ℕ) :
    projNormSeq n k ℓ ^ 2 = (SimpleGraph.johnsonMultiplicity n ℓ : ℝ) / (n.choose k : ℝ) :=
  Real.sq_sqrt (by positivity)
/-- Closed-form factorial identity for $p_\ell(n, k)^2$ when $2k \le n$ and $\ell \le k$. -/
theorem projNormSeq_sq_eq_factorial {n k ℓ : ℕ} (h2k : 2 * k ≤ n) (hℓk : ℓ ≤ k) :
    projNormSeq n k ℓ ^ 2 =
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((n - 2 * ℓ + 1 : ℕ) : ℝ)) /
        ((ℓ.factorial : ℝ) * ((n - ℓ + 1).factorial : ℝ)) := by
  rw [projNormSeq_sq_eq_div, SimpleGraph.johnsonMultiplicity_cast_eq_div (by omega : 2 * ℓ ≤ n),
    Johnson.choose_cast_eq_div (by omega : k ≤ n)]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hℓ : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have hnℓ : ((n - ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 * ℓ ≤ n), Nat.cast_mul,
    Nat.cast_ofNat]; field_simp [hn, hk, hnk, hℓ, hnℓ]

/-- Reduced $(k + 1) \times (k + 1)$ diagonal adjacency matrix $\mathrm{diag}(\lambda_0, \dots,
\lambda_k)$. -/
def redAdjMatrix (n k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun ℓ : Fin (k + 1) ↦ (SimpleGraph.johnsonEigenvalue n k ℓ.1 : ℂ)
theorem redAdjMatrix_def (n k : ℕ) : redAdjMatrix n k =
    Matrix.diagonal fun ℓ : Fin (k + 1) ↦ (SimpleGraph.johnsonEigenvalue n k ℓ.1 : ℂ) := rfl
@[simp, grind =] theorem redAdjMatrix_apply (n k : ℕ) (ℓ ℓ' : Fin (k + 1)) :
    redAdjMatrix n k ℓ ℓ' =
      if ℓ = ℓ' then (SimpleGraph.johnsonEigenvalue n k ℓ.1 : ℂ) else 0 := by
  rw [redAdjMatrix_def, Matrix.diagonal_apply]
/-- `redAdjMatrix n k` is Hermitian. -/
theorem isHermitian_redAdjMatrix (n k : ℕ) : (redAdjMatrix n k).IsHermitian := by
  ext i j; by_cases h : i = j; · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Reduced $(k + 1) \times (k + 1)$ oracle matrix $(p_\ell p_{\ell'})_{\ell, \ell' = 0}^k$. -/
def redMarkedMatrix (n k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun ℓ ℓ' : Fin (k + 1) ↦ ((projNormSeq n k ℓ.1 * projNormSeq n k ℓ'.1 : ℝ) : ℂ)
theorem redMarkedMatrix_def (n k : ℕ) : redMarkedMatrix n k =
    Matrix.of fun ℓ ℓ' : Fin (k + 1) ↦ ((projNormSeq n k ℓ.1 * projNormSeq n k ℓ'.1 : ℝ) : ℂ) := rfl
@[simp, grind =] theorem redMarkedMatrix_apply (n k : ℕ) (ℓ ℓ' : Fin (k + 1)) :
    redMarkedMatrix n k ℓ ℓ' = ((projNormSeq n k ℓ.1 * projNormSeq n k ℓ'.1 : ℝ) : ℂ) := rfl
/-- `redMarkedMatrix n k` is Hermitian. -/
theorem isHermitian_redMarkedMatrix (n k : ℕ) : (redMarkedMatrix n k).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Reduced $(k + 1) \times (k + 1)$ search Hamiltonian $-\gamma A_{\mathrm{red}} -
(|w\rangle\langle w|)_{\mathrm{red}}$. -/
def redSearchHamiltonian (n k : ℕ) (γ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  -(γ : ℂ) • redAdjMatrix n k - redMarkedMatrix n k
theorem redSearchHamiltonian_def (n k : ℕ) (γ : ℝ) :
    redSearchHamiltonian n k γ = -(γ : ℂ) • redAdjMatrix n k - redMarkedMatrix n k := rfl
@[simp, grind =] theorem redSearchHamiltonian_apply (n k : ℕ) (γ : ℝ) (ℓ ℓ' : Fin (k + 1)) :
    redSearchHamiltonian n k γ ℓ ℓ' =
      -(γ : ℂ) * redAdjMatrix n k ℓ ℓ' - redMarkedMatrix n k ℓ ℓ' := by
  simp only [redSearchHamiltonian_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
/-- `redSearchHamiltonian n k γ` is Hermitian. -/
theorem isHermitian_redSearchHamiltonian (n k : ℕ) (γ : ℝ) :
    (redSearchHamiltonian n k γ).IsHermitian := by
  rw [redSearchHamiltonian_def]; refine Matrix.IsHermitian.sub ?_ (isHermitian_redMarkedMatrix n k)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_redAdjMatrix n k).eq]; simp

section SpectralIntertwining

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Mutual orthogonality $P_{\ell_1} P_{\ell_2} = 0$ for $\ell_1 \ne \ell_2 \le k$ ($2k \le |V|$).
-/
theorem eigProjMatrix_mul_eigProjMatrix_of_ne {ℓ₁ ℓ₂ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓ₁ : ℓ₁ ≤ k) (hℓ₂ : ℓ₂ ≤ k) (hne : ℓ₁ ≠ ℓ₂) :
    eigProjMatrix V k ℓ₁ * eigProjMatrix V k ℓ₂ = 0 := by
  rw [eigProjMatrix_eq_mapMatrix, eigProjMatrix_eq_mapMatrix, ← map_mul,
    (SimpleGraph.johnsonGraph V k).spectralProj_mul_spectralProj_of_ne
      (fun h ↦ hne (SimpleGraph.johnsonEigenvalue_injective_of_le h2k hℓ₁ hℓ₂ h)), map_zero]
/-- Product rule $P_{\ell_1} P_{\ell_2} = \delta_{\ell_1, \ell_2} P_{\ell_1}$ ($2k \le |V|$). -/
theorem eigProjMatrix_mul_eigProjMatrix {ℓ₁ ℓ₂ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓ₁ : ℓ₁ ≤ k) (hℓ₂ : ℓ₂ ≤ k) : eigProjMatrix V k ℓ₁ * eigProjMatrix V k ℓ₂ =
      if ℓ₁ = ℓ₂ then eigProjMatrix V k ℓ₁ else 0 := by
  by_cases h : ℓ₁ = ℓ₂; · subst h; simp
  · simp [h, eigProjMatrix_mul_eigProjMatrix_of_ne h2k hℓ₁ hℓ₂ h]
private lemma roots_toFinset_johnsonGraph_eq_image (h2k : 2 * k ≤ Fintype.card V) :
    (((SimpleGraph.johnsonGraph V k).adjMatrix ℝ).charpoly).roots.toFinset =
      Finset.univ.image
        (fun ℓ : Fin (k + 1) ↦ SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1) := by
  ext θ
  have h1 := not_iff_not.mpr ((SimpleGraph.johnsonGraph V k).adjEuclideanEigenspace_eq_bot_iff θ)
  rw [not_not, ← ne_eq] at h1
  rw [← h1, SimpleGraph.adjEuclideanEigenspace_johnsonGraph_ne_bot_iff h2k]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨ℓ, hℓk, hθ⟩ ↦ ⟨⟨ℓ, Nat.lt_succ_of_le hℓk⟩, hθ.symm⟩,
    fun ⟨ℓ, hθ⟩ ↦ ⟨ℓ.1, Nat.lt_succ_iff.mp ℓ.2, hθ.symm⟩⟩
/-- Completeness $\sum_{\ell = 0}^k P_\ell = I$ when $2k \le |V|$. -/
theorem sum_eigProjMatrix_eq_one (h2k : 2 * k ≤ Fintype.card V) :
    ∑ ℓ : Fin (k + 1), eigProjMatrix V k ℓ.1 = 1 := by
  have hreal := (SimpleGraph.johnsonGraph V k).sum_spectralProj_eq_one
  rw [roots_toFinset_johnsonGraph_eq_image h2k, Finset.sum_image] at hreal
  · have hmap := congrArg (RingHom.mapMatrix Complex.ofRealHom) hreal
    rw [map_sum, map_one] at hmap; exact hmap
  · exact fun a _ b _ heq ↦ Fin.ext (SimpleGraph.johnsonEigenvalue_injective_of_le h2k
      (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) heq)
/-- Spectral resolution $\sum_{\ell = 0}^k \lambda_\ell P_\ell = A$ when $2k \le |V|$. -/
theorem sum_smul_eigProjMatrix_eq_adjMatrix (h2k : 2 * k ≤ Fintype.card V) :
    ∑ ℓ : Fin (k + 1),
        (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1 : ℂ) • eigProjMatrix V k ℓ.1 =
      (SimpleGraph.johnsonGraph V k).adjMatrix ℂ := by
  calc ∑ ℓ : Fin (k + 1),
        (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1 : ℂ) • eigProjMatrix V k ℓ.1
      = ∑ ℓ : Fin (k + 1), (SimpleGraph.johnsonGraph V k).adjMatrix ℂ * eigProjMatrix V k ℓ.1 :=
        Finset.sum_congr rfl fun ℓ _ ↦ (adjMatrix_mul_eigProjMatrix V k ℓ.1).symm
    _ = (SimpleGraph.johnsonGraph V k).adjMatrix ℂ * ∑ ℓ : Fin (k + 1), eigProjMatrix V k ℓ.1 :=
        (Matrix.mul_sum _ _ _).symm
    _ = (SimpleGraph.johnsonGraph V k).adjMatrix ℂ := by
        rw [sum_eigProjMatrix_eq_one h2k, Matrix.mul_one]

private lemma eigProj_vertexKet_apply (ℓ : ℕ) (w u : JohnsonVertex V k) :
    (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp) u =
      Complex.ofReal (((SimpleGraph.johnsonGraph V k).spectralProj
        (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ) *ᵥ Pi.single w 1) u) := by
  simp only [Matrix.mulVec, dotProduct, eigProjMatrix_apply, vertexKet_apply, Pi.single_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v = w <;> simp [hv]
private lemma norm_sq_eigProj_vertexKet_eq_diag (ℓ : ℕ) (w : JohnsonVertex V k) :
    ‖WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)‖ ^ 2 =
      (SimpleGraph.johnsonGraph V k).spectralProj
        (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ) w w := by
  rw [← SimpleGraph.norm_sq_spectralProj_johnsonGraph_single, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun u _ ↦ by
    simp only [eigProj_vertexKet_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- Projection-expectation identity $\|P_\ell |w\rangle\|^2 = \langle w | P_\ell | w\rangle$. -/
theorem inner_vertexKet_eigProj_eq_norm_sq (ℓ : ℕ) (w : JohnsonVertex V k) :
    ⟪vertexKet w, WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)⟫_ℂ =
      ((‖WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_vertexKet_right, WithLp.ofLp_toLp, eigProj_vertexKet_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, norm_sq_eigProj_vertexKet_eq_diag]
/-- Multiplicity-ratio formula $\|P_\ell |w\rangle\|^2 = m_\ell(|V|) / \binom{|V|}{k}$ when
$2k \le |V|$ and $\ell \le k$. -/
theorem norm_sq_eigProj_vertexKet {ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k)
    (w : JohnsonVertex V k) : ‖WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)‖ ^ 2 =
      (SimpleGraph.johnsonMultiplicity (Fintype.card V) ℓ : ℝ) /
        ((Fintype.card V).choose k : ℝ) := by
  rw [norm_sq_eigProj_vertexKet_eq_diag,
    SimpleGraph.spectralProj_johnsonGraph_diag_eq_div h2k hℓk w]
/-- Factorial formula for $\|P_\ell |w\rangle\|^2$ when $2k \le |V|$ and $\ell \le k$. -/
theorem norm_sq_eigProj_vertexKet_eq_factorial {ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓk : ℓ ≤ k) (w : JohnsonVertex V k) :
    ‖WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)‖ ^ 2 =
      ((k.factorial : ℝ) * ((Fintype.card V - k).factorial : ℝ) *
          ((Fintype.card V - 2 * ℓ + 1 : ℕ) : ℝ)) /
        ((ℓ.factorial : ℝ) * ((Fintype.card V - ℓ + 1).factorial : ℝ)) := by
  rw [norm_sq_eigProj_vertexKet_eq_diag,
    SimpleGraph.spectralProj_johnsonGraph_diag_eq_factorial h2k hℓk w]
/-- When $2k \le |V|$ and $\ell \le k$, `projNormSeq (Fintype.card V) k ℓ = ‖P_ℓ |w⟩‖`. -/
theorem projNormSeq_eq_norm_eigProj_vertexKet {ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓk : ℓ ≤ k) (w : JohnsonVertex V k) : projNormSeq (Fintype.card V) k ℓ =
      ‖WithLp.toLp 2 (eigProjMatrix V k ℓ *ᵥ (vertexKet w).ofLp)‖ := by
  rw [projNormSeq_def, ← norm_sq_eigProj_vertexKet h2k hℓk w, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized spectral-projection eigenvector $|\lambda_\ell\rangle = P_\ell |w\rangle /
\|P_\ell |w\rangle\|$. -/
def eigBasisKet (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) : JohnsonHilbert V k :=
  (((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ))⁻¹ •
    WithLp.toLp 2 (eigProjMatrix V k ℓ.1 *ᵥ (vertexKet w).ofLp)
theorem eigBasisKet_def (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) :
    eigBasisKet w ℓ = (((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ))⁻¹ •
      WithLp.toLp 2 (eigProjMatrix V k ℓ.1 *ᵥ (vertexKet w).ofLp) := rfl
/-- Scaling $|\lambda_\ell\rangle$ by $p_\ell(|V|, k)$ recovers $P_\ell |w\rangle$ when
$2k \le |V|$. -/
theorem smul_eigBasisKet {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V)
    (ℓ : Fin (k + 1)) : ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) • eigBasisKet w ℓ =
      WithLp.toLp 2 (eigProjMatrix V k ℓ.1 *ᵥ (vertexKet w).ofLp) := by
  have hne : ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (projNormSeq_pos h2k (Nat.lt_succ_iff.mp ℓ.2)).ne'
  rw [eigBasisKet_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
/-- When $2k \le |V|$, $\{|\lambda_\ell\rangle : 0 \le \ell \le k\}$ is an orthonormal family. -/
theorem orthonormal_eigBasisKet {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V) :
    Orthonormal ℂ (eigBasisKet w) := by
  refine ⟨fun ℓ ↦ ?_, fun {ℓ₁ ℓ₂} hne ↦ ?_⟩
  · have hpos := projNormSeq_pos h2k (Nat.lt_succ_iff.mp ℓ.2)
    rw [eigBasisKet_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      ← projNormSeq_eq_norm_eigProj_vertexKet h2k (Nat.lt_succ_iff.mp ℓ.2) w]
    exact inv_mul_cancel₀ hpos.ne'
  · dsimp only; rw [eigBasisKet_def, eigBasisKet_def, inner_smul_left, inner_smul_right]
    suffices h0 : ⟪WithLp.toLp 2 (eigProjMatrix V k ℓ₁.1 *ᵥ (vertexKet w).ofLp),
        WithLp.toLp 2 (eigProjMatrix V k ℓ₂.1 *ᵥ (vertexKet w).ofLp)⟫_ℂ = 0 by
      rw [h0, mul_zero, mul_zero]
    have hinner_eq : ⟪WithLp.toLp 2 (eigProjMatrix V k ℓ₁.1 *ᵥ (vertexKet w).ofLp),
        WithLp.toLp 2 (eigProjMatrix V k ℓ₂.1 *ᵥ (vertexKet w).ofLp)⟫_ℂ =
        star (eigProjMatrix V k ℓ₁.1 *ᵥ (vertexKet w).ofLp) ⬝ᵥ
          (eigProjMatrix V k ℓ₂.1 *ᵥ (vertexKet w).ofLp) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      (isHermitian_eigProjMatrix V k ℓ₁.1).eq, eigProjMatrix_mul_eigProjMatrix_of_ne h2k
        (Nat.lt_succ_iff.mp ℓ₁.2) (Nat.lt_succ_iff.mp ℓ₂.2) (Fin.val_ne_of_ne hne),
      Matrix.vecMul_zero, zero_dotProduct]
/-- Each $|\lambda_\ell\rangle$ is a $\lambda_\ell(|V|, k)$-eigenvector of the adjacency matrix. -/
theorem adjMatrix_mulVec_eigBasisKet (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) :
    (SimpleGraph.johnsonGraph V k).adjMatrix ℂ *ᵥ (eigBasisKet w ℓ).ofLp =
      (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1 : ℂ) • (eigBasisKet w ℓ).ofLp := by
  rw [eigBasisKet_def, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, adjMatrix_mul_eigProjMatrix, Matrix.smul_mulVec, smul_comm]
/-- Every spectral basis vector $|\lambda_\ell\rangle$ belongs to $\mathcal{H}_{\mathrm{inv}}$. -/
theorem eigBasisKet_mem_invSubspace (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) :
    eigBasisKet w ℓ ∈ invSubspace w := by
  refine (mem_invSubspace_iff w _).mpr fun v₁ v₂ hinter ↦ ?_
  have hedist : (SimpleGraph.johnsonGraph V k).edist v₁ w =
      (SimpleGraph.johnsonGraph V k).edist v₂ w := by
    rw [SimpleGraph.edist_johnsonGraph, SimpleGraph.edist_johnsonGraph, hinter]
  obtain ⟨φ, hφv, hφw⟩ :=
    (SimpleGraph.isDistanceTransitive_johnsonGraph (w.2 ▸ w.1.card_le_univ)).2 hedist
  have h := φ.spectralProj_apply (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1) v₁ w
  rw [hφv, hφw] at h
  simp only [eigBasisKet_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eigProj_vertexKet_apply, Matrix.mulVec_single_one, Matrix.col_apply, h]
/-- When $2k \le |V|$, $\{|\lambda_\ell\rangle : 0 \le \ell \le k\}$ spans
$\mathcal{H}_{\mathrm{inv}}$. -/
theorem span_eigBasisKet_eq_invSubspace {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V) :
    Submodule.span ℂ (Set.range (eigBasisKet w)) = invSubspace w := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨ℓ, rfl⟩; exact eigBasisKet_mem_invSubspace w ℓ
  · rw [finrank_span_eq_card (orthonormal_eigBasisKet h2k).linearIndependent, Fintype.card_fin,
      finrank_invSubspace h2k]
/-- Ground eigenvector identity $|\lambda_0\rangle = |s\rangle$ deduced from
$P_0 = |s\rangle\langle s|$. -/
@[simp] theorem eigBasisKet_zero (w : JohnsonVertex V k) : eigBasisKet w 0 = uniformState V k := by
  have hpos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (w.2 ▸ w.1.card_le_univ)
  have hne : (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [eigBasisKet_def, Fin.val_zero, toLp_eigProjMatrix_zero_mulVec, projNormSeq_zero, smul_smul]
  have hinner : ⟪uniformState V k, vertexKet w⟫_ℂ =
      (((Real.sqrt ((Fintype.card V).choose k) : ℝ) : ℂ))⁻¹ := by
    rw [← inner_conj_symm, inner_vertexKet_right, uniformState_apply, map_inv₀, Complex.conj_ofReal]
  rw [hinner, Complex.ofReal_inv, inv_inv, mul_inv_cancel₀ hne, one_smul]
/-- Expansion $|w\rangle = \sum_{\ell = 0}^k p_\ell(|V|, k) |\lambda_\ell\rangle$ ($2k \le |V|$). -/
theorem vertexKet_eq_sum_eigBasisKet {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V) :
    vertexKet w =
      ∑ ℓ : Fin (k + 1), ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) • eigBasisKet w ℓ := by
  simp_rw [smul_eigBasisKet h2k]; ext u
  have hsum := congrFun (congrArg (· *ᵥ (vertexKet w).ofLp) (sum_eigProjMatrix_eq_one h2k)) u
  simpa [WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_mulVec] using hsum.symm
/-- Action $(|w\rangle\langle w|)|\lambda_\ell\rangle = p_\ell(|V|, k) |w\rangle$ ($2k \le |V|$). -/
theorem toLp_markedProjMatrix_mulVec_eigBasisKet {w : JohnsonVertex V k}
    (h2k : 2 * k ≤ Fintype.card V) (ℓ : Fin (k + 1)) :
    WithLp.toLp 2 (markedProjMatrix w *ᵥ (eigBasisKet w ℓ).ofLp) =
      ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) • vertexKet w := by
  rw [toLp_markedProjMatrix_mulVec, inner_vertexKet_right]; congr 1
  have hne : ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (projNormSeq_pos h2k (Nat.lt_succ_iff.mp ℓ.2)).ne'
  have hdiag : ((SimpleGraph.johnsonGraph V k).spectralProj
      (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1) w w : ℂ) =
      ((projNormSeq (Fintype.card V) k ℓ.1 : ℝ) : ℂ) ^ 2 := by
    rw [SimpleGraph.spectralProj_johnsonGraph_diag_eq_div h2k (Nat.lt_succ_iff.mp ℓ.2) w,
      ← projNormSeq_sq_eq_div]; push_cast; rfl
  simp only [eigBasisKet_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    eigProj_vertexKet_apply, Matrix.mulVec_single_one, Matrix.col_apply, hdiag]
  field_simp [hne]

/-- Coordinate embedding $\xi \mapsto \sum_{\ell = 0}^k \xi_\ell |\lambda_\ell\rangle$. -/
def eigCoordEmbed (w : JohnsonVertex V k) (ξ : Fin (k + 1) → ℂ) : JohnsonHilbert V k :=
  ∑ ℓ : Fin (k + 1), ξ ℓ • eigBasisKet w ℓ
theorem eigCoordEmbed_def (w : JohnsonVertex V k) (ξ : Fin (k + 1) → ℂ) :
    eigCoordEmbed w ξ = ∑ ℓ : Fin (k + 1), ξ ℓ • eigBasisKet w ℓ := rfl
/-- Every embedded vector `eigCoordEmbed w ξ` lies in `invSubspace w`. -/
theorem eigCoordEmbed_mem_invSubspace (w : JohnsonVertex V k) (ξ : Fin (k + 1) → ℂ) :
    eigCoordEmbed w ξ ∈ invSubspace w :=
  Submodule.sum_mem _ fun ℓ _ ↦ Submodule.smul_mem _ _ (eigBasisKet_mem_invSubspace w ℓ)
@[simp] theorem eigCoordEmbed_zero (w : JohnsonVertex V k) : eigCoordEmbed w 0 = 0 := by
  simp [eigCoordEmbed_def]
theorem eigCoordEmbed_add (w : JohnsonVertex V k) (ξ ζ : Fin (k + 1) → ℂ) :
    eigCoordEmbed w (ξ + ζ) = eigCoordEmbed w ξ + eigCoordEmbed w ζ := by
  simp [eigCoordEmbed_def, add_smul, Finset.sum_add_distrib]
theorem eigCoordEmbed_sub (w : JohnsonVertex V k) (ξ ζ : Fin (k + 1) → ℂ) :
    eigCoordEmbed w (ξ - ζ) = eigCoordEmbed w ξ - eigCoordEmbed w ζ := by
  simp [eigCoordEmbed_def, sub_smul, Finset.sum_sub_distrib]
theorem eigCoordEmbed_smul (w : JohnsonVertex V k) (c : ℂ) (ξ : Fin (k + 1) → ℂ) :
    eigCoordEmbed w (c • ξ) = c • eigCoordEmbed w ξ := by
  simp [eigCoordEmbed_def, mul_smul, Finset.smul_sum]
@[simp] theorem eigCoordEmbed_single (w : JohnsonVertex V k) (ℓ : Fin (k + 1)) (c : ℂ) :
    eigCoordEmbed w (Pi.single ℓ c) = c • eigBasisKet w ℓ := by
  rw [eigCoordEmbed_def, Finset.sum_eq_single ℓ]; · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · exact fun h ↦ absurd (Finset.mem_univ ℓ) h
/-- Embedding $e_0 = (1, 0, \dots, 0)^{\mathsf{T}}$ yields the uniform initial state $|s\rangle$. -/
theorem eigCoordEmbed_single_zero_one (w : JohnsonVertex V k) :
    eigCoordEmbed w (Pi.single 0 1) = uniformState V k := by
  rw [eigCoordEmbed_single, one_smul, eigBasisKet_zero]
/-- When $2k \le |V|$, `eigCoordEmbed w` preserves complex Euclidean inner products. -/
theorem inner_eigCoordEmbed {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V)
    (ξ ζ : Fin (k + 1) → ℂ) :
    ⟪eigCoordEmbed w ξ, eigCoordEmbed w ζ⟫_ℂ = ⟪WithLp.toLp 2 ξ, WithLp.toLp 2 ζ⟫_ℂ := by
  have horth := orthonormal_iff_ite.mp (orthonormal_eigBasisKet (w := w) h2k)
  simp only [eigCoordEmbed_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    PiLp.inner_apply, RCLike.inner_apply]
/-- When $2k \le |V|$, `eigCoordEmbed w` is a Euclidean isometry. -/
theorem norm_eigCoordEmbed {w : JohnsonVertex V k} (h2k : 2 * k ≤ Fintype.card V)
    (ξ : Fin (k + 1) → ℂ) : ‖eigCoordEmbed w ξ‖ = ‖WithLp.toLp 2 ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
    congrArg RCLike.re (inner_eigCoordEmbed (w := w) h2k ξ ξ)

/-- Exact intertwining of the full adjacency matrix with `redAdjMatrix` along `eigCoordEmbed`. -/
theorem adjMatrix_mulVec_eigCoordEmbed (w : JohnsonVertex V k) (ξ : Fin (k + 1) → ℂ) :
    WithLp.toLp 2 ((SimpleGraph.johnsonGraph V k).adjMatrix ℂ *ᵥ (eigCoordEmbed w ξ).ofLp) =
      eigCoordEmbed w (redAdjMatrix (Fintype.card V) k *ᵥ ξ) := by
  have hmul : (SimpleGraph.johnsonGraph V k).adjMatrix ℂ *ᵥ (eigCoordEmbed w ξ).ofLp =
      ∑ ℓ : Fin (k + 1), (ξ ℓ * (SimpleGraph.johnsonEigenvalue (Fintype.card V) k ℓ.1 : ℂ)) •
        (eigBasisKet w ℓ).ofLp := by
    rw [eigCoordEmbed_def, WithLp.ofLp_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, adjMatrix_mulVec_eigBasisKet, smul_smul]
  rw [hmul]; ext u; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, eigCoordEmbed_def, redAdjMatrix_def, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
/-- Exact intertwining of $|w\rangle\langle w|$ with `redMarkedMatrix` ($2k \le |V|$). -/
theorem markedProjMatrix_mulVec_eigCoordEmbed {w : JohnsonVertex V k}
    (h2k : 2 * k ≤ Fintype.card V) (ξ : Fin (k + 1) → ℂ) :
    WithLp.toLp 2 (markedProjMatrix w *ᵥ (eigCoordEmbed w ξ).ofLp) =
      eigCoordEmbed w (redMarkedMatrix (Fintype.card V) k *ᵥ ξ) := by
  have hmul : WithLp.toLp 2 (markedProjMatrix w *ᵥ (eigCoordEmbed w ξ).ofLp) =
      ∑ ℓ : Fin (k + 1), ξ ℓ • WithLp.toLp 2 (markedProjMatrix w *ᵥ (eigBasisKet w ℓ).ofLp) := by
    ext u; simp [eigCoordEmbed_def, WithLp.ofLp_sum, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Finset.sum_apply]
  rw [hmul]
  simp_rw [toLp_markedProjMatrix_mulVec_eigBasisKet h2k, vertexKet_eq_sum_eigBasisKet h2k,
    Finset.smul_sum]
  rw [Finset.sum_comm, eigCoordEmbed_def]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  ext u; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, redMarkedMatrix_apply, Complex.ofReal_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
/-- Exact intertwining of `searchHamiltonian` with `redSearchHamiltonian` ($2k \le |V|$). -/
theorem searchHamiltonian_mulVec_eigCoordEmbed {w : JohnsonVertex V k}
    (h2k : 2 * k ≤ Fintype.card V) (γ : ℝ) (ξ : Fin (k + 1) → ℂ) :
    WithLp.toLp 2 (searchHamiltonian V k γ w *ᵥ (eigCoordEmbed w ξ).ofLp) =
      eigCoordEmbed w (redSearchHamiltonian (Fintype.card V) k γ *ᵥ ξ) := by
  have htoLp : WithLp.toLp 2 (searchHamiltonian V k γ w *ᵥ (eigCoordEmbed w ξ).ofLp) =
      (-(γ : ℂ)) • WithLp.toLp 2
        ((SimpleGraph.johnsonGraph V k).adjMatrix ℂ *ᵥ (eigCoordEmbed w ξ).ofLp) -
        WithLp.toLp 2 (markedProjMatrix w *ᵥ (eigCoordEmbed w ξ).ofLp) := by
    rw [searchHamiltonian_def, Matrix.sub_mulVec, Matrix.smul_mulVec]; rfl
  rw [htoLp, adjMatrix_mulVec_eigCoordEmbed, markedProjMatrix_mulVec_eigCoordEmbed h2k,
    ← eigCoordEmbed_smul, ← eigCoordEmbed_sub, redSearchHamiltonian_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec]
/-- Exact intertwining of powers of `searchHamiltonian` and `redSearchHamiltonian` ($2k \le |V|$).
-/
theorem searchHamiltonian_pow_mulVec_eigCoordEmbed {w : JohnsonVertex V k}
    (h2k : 2 * k ≤ Fintype.card V) (γ : ℝ) (m : ℕ) (ξ : Fin (k + 1) → ℂ) :
    WithLp.toLp 2 ((searchHamiltonian V k γ w ^ m) *ᵥ (eigCoordEmbed w ξ).ofLp) =
      eigCoordEmbed w ((redSearchHamiltonian (Fintype.card V) k γ ^ m) *ᵥ ξ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (searchHamiltonian V k γ w ^ (m + 1)) *ᵥ (eigCoordEmbed w ξ).ofLp =
        searchHamiltonian V k γ w *ᵥ
          (WithLp.toLp 2 ((searchHamiltonian V k γ w ^ m) *ᵥ (eigCoordEmbed w ξ).ofLp)).ofLp := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow, ih, searchHamiltonian_mulVec_eigCoordEmbed h2k, Matrix.mulVec_mulVec, ← pow_succ']
/-- Exact unitary evolution intertwining of $\mathrm{e}^{-\mathrm{i} H t}$ and
$\mathrm{e}^{-\mathrm{i} H_{\mathrm{red}} t}$ along `eigCoordEmbed` ($2k \le |V|$). -/
theorem exp_searchHamiltonian_mulVec_eigCoordEmbed {w : JohnsonVertex V k}
    (h2k : 2 * k ≤ Fintype.card V) (γ t : ℝ) (ξ : Fin (k + 1) → ℂ) :
    WithLp.toLp 2 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w) *ᵥ
        (eigCoordEmbed w ξ).ofLp) =
      eigCoordEmbed w (NormedSpace.exp
        ((-Complex.I * (t : ℂ)) • redSearchHamiltonian (Fintype.card V) k γ) *ᵥ ξ) := by
  open scoped Matrix.Norms.L2Operator in
  set A := (-Complex.I * (t : ℂ)) • searchHamiltonian V k γ w
  set B := (-Complex.I * (t : ℂ)) • redSearchHamiltonian (Fintype.card V) k γ
  let L₁lin : Matrix (JohnsonVertex V k) (JohnsonVertex V k) ℂ →ₗ[ℂ] JohnsonHilbert V k :=
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ (eigCoordEmbed w ξ).ofLp)
      map_add' := fun _ _ ↦ by ext u; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext u; simp [Matrix.smul_mulVec] }
  let L₂lin : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ →ₗ[ℂ] JohnsonHilbert V k :=
    { toFun := fun N ↦ eigCoordEmbed w (N *ᵥ ξ)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, eigCoordEmbed_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, eigCoordEmbed_smul] }
  let L₁ := L₁lin.toContinuousLinearMap; let L₂ := L₂lin.toContinuousLinearMap
  have hA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL L₁
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL L₂
  have hterm : (fun b : ℕ ↦ L₁ ((b.factorial : ℂ)⁻¹ • A ^ b)) =
      (fun b : ℕ ↦ L₂ ((b.factorial : ℂ)⁻¹ • B ^ b)) := funext fun m ↦ by
    rw [map_smul, map_smul]; congr 1
    change WithLp.toLp 2 ((A ^ m) *ᵥ (eigCoordEmbed w ξ).ofLp) = eigCoordEmbed w ((B ^ m) *ᵥ ξ)
    dsimp only [A, B]; rw [smul_pow, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec,
      eigCoordEmbed_smul, ← searchHamiltonian_pow_mulVec_eigCoordEmbed h2k γ m ξ]; rfl
  rw [hterm] at hA; exact hA.unique hB
/-- Exact reduced-space formula for $|\psi(t)\rangle$ when $2k \le |V|$. -/
theorem searchState_eq_eigCoordEmbed (h2k : 2 * k ≤ Fintype.card V) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) : searchState V k γ w t = eigCoordEmbed w
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • redSearchHamiltonian (Fintype.card V) k γ) *ᵥ
        Pi.single 0 1) := by
  rw [searchState_def, ← eigCoordEmbed_single_zero_one w,
    exp_searchHamiltonian_mulVec_eigCoordEmbed h2k]
/-- Exact reduced-space formula for $p_{\mathrm{succ}}(t)$ when $2k \le |V|$. -/
theorem successProb_eq_redSearchHamiltonian (h2k : 2 * k ≤ Fintype.card V) (γ : ℝ)
    (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k γ w t = ‖∑ ℓ : Fin (k + 1), (projNormSeq (Fintype.card V) k ℓ.1 : ℂ) *
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • redSearchHamiltonian (Fintype.card V) k γ) *ᵥ
        Pi.single 0 1) ℓ‖ ^ 2 := by
  rw [successProb_def, vertexKet_eq_sum_eigBasisKet h2k, ← eigCoordEmbed_def,
    searchState_eq_eigCoordEmbed h2k, inner_eigCoordEmbed h2k]
  congr 2; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [RCLike.inner_apply, Complex.conj_ofReal]; ring

end SpectralIntertwining

/-! ### 4. Concrete Non-Vacuity Sanity Checks on the Octahedron $J(\mathrm{Fin}\,4, 2)$ -/

/-- Canonical marked $2$-subset $\{0, 1\}$ on the octahedron $J(\mathrm{Fin}\,4, 2)$. -/
def octaMarkedVertex : JohnsonVertex (Fin 4) 2 := ⟨{0, 1}, by decide⟩
theorem octaMarkedVertex_def : octaMarkedVertex = ⟨({0, 1} : Finset (Fin 4)), by decide⟩ := rfl
/-- Exact shell cardinalities $(1, 4, 1)$ around `octaMarkedVertex` on $J(\mathrm{Fin}\,4, 2)$. -/
theorem card_distShell_octaMarkedVertex :
    (distShell octaMarkedVertex 0).card = 1 ∧ (distShell octaMarkedVertex 1).card = 4 ∧
      (distShell octaMarkedVertex 2).card = 1 := by
  simp only [card_distShell, Fintype.card_fin]; decide
/-- On $J(\mathrm{Fin}\,4, 2)$, $\mathcal{H}_{\mathrm{inv}}$ has complex dimension $3$. -/
theorem finrank_invSubspace_octaMarkedVertex :
    Module.finrank ℂ (invSubspace octaMarkedVertex) = 3 := finrank_invSubspace (by decide)
/-- Exact squared projection weights $(1/6, 1/2, 1/3)$ on $J(\mathrm{Fin}\,4, 2)$. -/
theorem projNormSeq_four_two_sq :
    projNormSeq 4 2 0 ^ 2 = 1 / 6 ∧ projNormSeq 4 2 1 ^ 2 = 1 / 2 ∧
      projNormSeq 4 2 2 ^ 2 = 1 / 3 := by
  have hc : Nat.choose 4 2 = 6 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 0 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [projNormSeq_sq_eq_div, SimpleGraph.johnsonMultiplicity_def, hc.1, hc.2.1, hc.2.2] <;>
    norm_num
/-- Exact reduced diagonal adjacency entries $(4, 0, -2)$ on $J(\mathrm{Fin}\,4, 2)$. -/
theorem redAdjMatrix_four_two_diag :
    redAdjMatrix 4 2 0 0 = 4 ∧ redAdjMatrix 4 2 1 1 = 0 ∧ redAdjMatrix 4 2 2 2 = -2 := by
  simp [SimpleGraph.johnsonEigenvalue_four_two_one]; norm_num
/-- Initial success probability on $J(\mathrm{Fin}\,4, 2)$ at $t = 0$ equals $1 / 6$. -/
theorem successProb_octaMarkedVertex_zero (γ : ℝ) :
    successProb (Fin 4) 2 γ octaMarkedVertex 0 = 1 / 6 := by
  have hc : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [successProb_eq_norm_apply_sq, searchState_zero, uniformState_apply, hc, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by norm_num), one_div]; norm_num

end Papers.arxiv_2108_01992
