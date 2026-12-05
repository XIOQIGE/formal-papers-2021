module

/- Source paper provenance (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang, "Efficient and Reliable
   Overlay Networks for Decentralized Federated Learning", arXiv:2112.15486 (v1),
   https://arxiv.org/abs/2112.15486, dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/).
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2112_15486.MixingMatrix

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Network Topology Design and Spectral Condition Number Comparisons

This module formalizes Section 3 (`\label{sec:network}`) and Subsection 3.1
(`\label{sec:suboptimal-ring-er}`) of Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian,
and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"*
(`arXiv:2112.15486v1`, `CC0 1.0`, `main.tex`, lines 330–464 and
Figure `fig:lambda-plot`):

1. **Reduced Laplacian condition number (`reducedConditionNumber`)**:
   $\kappa(L) := \lambda_{\max}(L) / a(G) = \lambda_N(L) / \lambda_2(L)$, positivity and
   $\kappa(L) \ge 1$ on connected graphs with $|V| \ge 2$.
2. **Laplacian-step mixing matrix (`laplacianMixingMatrix`)**:
   $M(\theta) = I - \frac{2}{(1 + \theta)\lambda_{\max}(L)} L$ (Chow et al., 2016), symmetry,
   exact sorted eigenvalue mapping
   $\lambda_i(M(\theta)) = 1 - \frac{2}{(1 + \theta)\lambda_{\max}(L)} \lambda_i(L)$,
   validity as a mixing matrix (`IsMixingMatrix`) for $\theta \in (0, 1)$ when
   $2 \deg(i) < (1 + \theta)\lambda_{\max}(L)$, and exact mixing rate
   $\lambda(M(\theta)) = \max\{|1 + \theta - 2/\kappa(L)|/(1 + \theta),
   (1 - \theta)/(1 + \theta)\}$.
3. **Optimal mixing parameter (`optimalMixingParam`, `optimalMixingRate`)**:
   unique minimizer $\theta^\ast(\kappa) = 1/\kappa$ achieving
   $\lambda^\ast(\kappa) = (\kappa - 1)/(\kappa + 1)$ over $\theta \in [0, 1)$, strict
   monotonicity of $\lambda^\ast(\kappa)$ on $(0, \infty)$, and exact `fig:lambda-plot`
   evaluations at $\kappa = 2$ ($\theta^\ast = 1/2, \lambda^\ast = 1/3$) and $\kappa = 5$
   ($\theta^\ast = 1/5, \lambda^\ast = 2/3$), together with a full $C_4$ mixing-matrix witness.
4. **$d$-regular & Ramanujan expander condition number bound**:
   `nontrivialAdjSpectralRadius`, general $d$-regular bound
   $\kappa(L) \le (d + \lambda_1(A)) / (d - \lambda_1(A))$, `IsRamanujanGraph`, Ramanujan bound
   $\kappa(L) \le (d + 2\sqrt{d - 1}) / (d - 2\sqrt{d - 1})$, and strict antitonicity for $d \ge 3$.
5. **Comparison to Ring $C_N$ and Erdős–Rényi $G(N, p)$**:
   exact even-cycle condition number $\kappa(L(C_N)) = 4 / (2 - 2\cos(2\pi/N))$, universal quadratic
   lower bound $\kappa(L(C_N)) \ge N^2 / \pi^2$ for all $N \ge 3$ (both even and odd $N$),
   asymptotic separation $\kappa^R(L) < N^2 / \pi^2$ for large $N$, and Erdős–Rényi $G(N, p)$
   product Bernoulli expected vertex degree $(N - 1) p = \Theta(\log N)$ for $p = c \log N / N$.

## Main declarations

- **Reduced condition number**: `Papers.«arxiv-2112.15486».reducedConditionNumber`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_def`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_nonneg`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_pos`,
  `Papers.«arxiv-2112.15486».one_le_reducedConditionNumber`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_eq_div_ascLapEigenvalue`.
- **Laplacian-step mixing matrix**: `Papers.«arxiv-2112.15486».laplacianMixingMatrix`,
  `Papers.«arxiv-2112.15486».laplacianMixingMatrix_def`,
  `Papers.«arxiv-2112.15486».laplacianMixingMatrix_apply`,
  `Papers.«arxiv-2112.15486».isSymm_laplacianMixingMatrix`,
  `Papers.«arxiv-2112.15486».isHermitian_laplacianMixingMatrix`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_laplacianMixingMatrix`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_laplacianMixingMatrix_zero`,
  `Papers.«arxiv-2112.15486».isMixingMatrix_laplacianMixingMatrix`,
  `Papers.«arxiv-2112.15486».laplacianMixingRateFormula`,
  `Papers.«arxiv-2112.15486».mixingRate_laplacianMixingMatrix`.
- **Optimal parameter & $C_4$ witness**: `Papers.«arxiv-2112.15486».optimalMixingParam`,
  `Papers.«arxiv-2112.15486».optimalMixingRate`,
  `Papers.«arxiv-2112.15486».optimalMixingParam_mem_Ioo`,
  `Papers.«arxiv-2112.15486».mixingRate_laplacianMixingMatrix_opt`,
  `Papers.«arxiv-2112.15486».mixingRate_laplacianMixingMatrix_ge_opt`,
  `Papers.«arxiv-2112.15486».mixingRate_laplacianMixingMatrix_eq_opt_iff`,
  `Papers.«arxiv-2112.15486».strictMonoOn_optimalMixingRate`,
  `Papers.«arxiv-2112.15486».isMixingMatrix_laplacianMixingMatrix_cycleGraph_four`.
- **$d$-regular & Ramanujan graphs**: `Papers.«arxiv-2112.15486».nontrivialAdjSpectralRadius`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_le_of_isRegularOfDegree`,
  `Papers.«arxiv-2112.15486».IsRamanujanGraph`,
  `Papers.«arxiv-2112.15486».ramanujanKappaBound`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_le_of_isRamanujanGraph`,
  `Papers.«arxiv-2112.15486».strictAntiOn_ramanujanKappaBound`.
- **Ring $C_N$ & Erdős–Rényi $G(N, p)$**:
  `Papers.«arxiv-2112.15486».reducedConditionNumber_cycleGraph_even`,
  `Papers.«arxiv-2112.15486».reducedConditionNumber_cycleGraph_ge`,
  `Papers.«arxiv-2112.15486».exists_ramanujanKappaBound_lt_cycleGraph`,
  `Papers.«arxiv-2112.15486».EREdge`, `Papers.«arxiv-2112.15486».ERConfig`,
  `Papers.«arxiv-2112.15486».erMeasure`, `Papers.«arxiv-2112.15486».erGraph`,
  `Papers.«arxiv-2112.15486».integral_erGraph_degree`,
  `Papers.«arxiv-2112.15486».tendsto_erExpectedDegree_log_atTop`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:network}`, lines 343–424 and
  `fig:lambda-plot`): `reducedConditionNumber`, `laplacianMixingMatrix`,
  `mixingEigenvalues_laplacianMixingMatrix`, `isMixingMatrix_laplacianMixingMatrix`,
  `mixingRate_laplacianMixingMatrix`, `optimalMixingParam`, `optimalMixingRate`,
  `mixingRate_laplacianMixingMatrix_opt`, `mixingRate_laplacianMixingMatrix_ge_opt`,
  `mixingRate_laplacianMixingMatrix_eq_opt_iff`, `strictMonoOn_optimalMixingRate`,
  `nontrivialAdjSpectralRadius`, `reducedConditionNumber_le_of_isRegularOfDegree`,
  `IsRamanujanGraph`, `ramanujanKappaBound`, `reducedConditionNumber_le_of_isRamanujanGraph`,
  `strictAntiOn_ramanujanKappaBound`.
- `main.tex`, Subsection 3.1 (`\label{sec:suboptimal-ring-er}`,
  lines 431–464): `reducedConditionNumber_cycleGraph_even`, `reducedConditionNumber_cycleGraph_ge`,
  `exists_ramanujanKappaBound_lt_cycleGraph`, `erMeasure`, `erGraph`, `integral_erGraph_degree`,
  `tendsto_erExpectedDegree_log_atTop`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2112_15486

/-! ### 1. Reduced Laplacian Condition Number -/

section ReducedConditionNumber

variable {V : Type*} [Fintype V]

/-- The reduced condition number $\kappa(L) := \lambda_{\max}(L) / a(G)$ of the combinatorial
Laplacian $L$ of a finite simple graph `G`, where $a(G) = \lambda_2(L)$ is the algebraic
connectivity (defaulting to `0` when $a(G) = 0$). -/
noncomputable def reducedConditionNumber (G : SimpleGraph V) : ℝ :=
  G.maxLapEigenvalue / G.algebraicConnectivity

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».reducedConditionNumber`. -/
lemma reducedConditionNumber_def (G : SimpleGraph V) :
    reducedConditionNumber G = G.maxLapEigenvalue / G.algebraicConnectivity := rfl

/-- The reduced Laplacian condition number of every finite simple graph is nonnegative. -/
theorem reducedConditionNumber_nonneg (G : SimpleGraph V) :
    0 ≤ reducedConditionNumber G := by
  by_cases hV : 1 < Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
    rw [reducedConditionNumber_def, ← G.ascLapEigenvalue_one_eq_algebraicConnectivity]
    exact div_nonneg G.maxLapEigenvalue_nonneg (G.ascLapEigenvalue_nonneg _)
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [reducedConditionNumber_def, G.algebraicConnectivity_of_subsingleton, div_zero]

/-- On any connected finite simple graph with at least two vertices, the reduced Laplacian
condition number is strictly positive. -/
theorem reducedConditionNumber_pos {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    0 < reducedConditionNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have hmax : 0 < G.maxLapEigenvalue := ha.trans_le G.algebraicConnectivity_le_maxLapEigenvalue
  exact div_pos hmax ha

/-- On any connected finite simple graph with at least two vertices, the reduced Laplacian
condition number is at least `1`. -/
theorem one_le_reducedConditionNumber {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    1 ≤ reducedConditionNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  rw [reducedConditionNumber_def, one_le_div ha]
  exact G.algebraicConnectivity_le_maxLapEigenvalue

/-- Expression of `reducedConditionNumber G` as the ratio of the largest to second-smallest
ascending Laplacian eigenvalues $\lambda_N(L) / \lambda_2(L)$ when $|V| \ge 2$. -/
theorem reducedConditionNumber_eq_div_ascLapEigenvalue (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    reducedConditionNumber G =
      G.ascLapEigenvalue ⟨Fintype.card V - 1, by omega⟩ / G.ascLapEigenvalue ⟨1, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [reducedConditionNumber_def, G.ascLapEigenvalue_last_eq_maxLapEigenvalue,
    G.ascLapEigenvalue_one_eq_algebraicConnectivity]

end ReducedConditionNumber

/-! ### 2. Laplacian-Step Mixing Matrix (Chow et al., 2016) -/

section LaplacianMixingMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian-step mixing matrix
$M(\theta) = I - \frac{2}{(1 + \theta)\lambda_{\max}(L)} L$
(Chow et al., 2016; `arXiv:2112.15486v1`, Section 3). -/
noncomputable def laplacianMixingMatrix (G : SimpleGraph V) (θ : ℝ) : Matrix V V ℝ :=
  let _ := Classical.decRel G.Adj
  1 - (2 / ((1 + θ) * G.maxLapEigenvalue)) • G.lapMatrix ℝ

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».laplacianMixingMatrix`. -/
lemma laplacianMixingMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    laplacianMixingMatrix G θ = 1 - (2 / ((1 + θ) * G.maxLapEigenvalue)) • G.lapMatrix ℝ := by
  unfold laplacianMixingMatrix; congr!

/-- Entrywise evaluation of `Papers.«arxiv-2112.15486».laplacianMixingMatrix`. -/
@[simp, grind =]
lemma laplacianMixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (i j : V) :
    laplacianMixingMatrix G θ i j =
      (if i = j then 1 else 0) - (2 / ((1 + θ) * G.maxLapEigenvalue)) * G.lapMatrix ℝ i j := by
  rw [laplacianMixingMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The Laplacian-step mixing matrix is symmetric for every parameter `θ`. -/
theorem isSymm_laplacianMixingMatrix (G : SimpleGraph V) (θ : ℝ) :
    (laplacianMixingMatrix G θ).IsSymm := by
  classical
  ext i j
  simp [laplacianMixingMatrix_apply, eq_comm, (G.isSymm_lapMatrix ℝ).apply]

/-- The Laplacian-step mixing matrix is Hermitian for every parameter `θ`. -/
theorem isHermitian_laplacianMixingMatrix (G : SimpleGraph V) (θ : ℝ) :
    (laplacianMixingMatrix G θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_laplacianMixingMatrix G θ)

/-- Exact sorted eigenvalues of `laplacianMixingMatrix G θ` in terms of `G.ascLapEigenvalue`:
$\lambda_i(M(\theta)) = 1 - \frac{2}{(1 + \theta)\lambda_{\max}(L)} \lambda_i(L)$ for all
$-1 < \theta$. -/
theorem mixingEigenvalues_laplacianMixingMatrix (G : SimpleGraph V) {θ : ℝ} (hθ : -1 < θ) :
    mixingEigenvalues (laplacianMixingMatrix G θ) =
      fun i ↦ 1 - (2 / ((1 + θ) * G.maxLapEigenvalue)) * G.ascLapEigenvalue i := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  set c : ℝ := 2 / ((1 + θ) * G.maxLapEigenvalue)
  have hc_nonneg : 0 ≤ c := by
    have h1θ : 0 < 1 + θ := by linarith
    have hmax := G.maxLapEigenvalue_nonneg
    positivity
  let lam : Fin (Fintype.card V) → ℝ := fun i ↦ 1 - c * G.ascLapEigenvalue i
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    dsimp [lam]
    have hmono := G.ascLapEigenvalue_mono hij
    nlinarith
  have hBeig : ∀ k : Fin (Fintype.card V),
      laplacianMixingMatrix G θ *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    have hL_eig : G.lapMatrix ℝ *ᵥ ⇑(B k) = G.ascLapEigenvalue k • ⇑(B k) := by
      have h1 := (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis (e k.rev)
      have h2 : (G.isHermitian_lapMatrix ℝ).eigenvalues (e k.rev) = G.ascLapEigenvalue k := by
        rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, G.ascLapEigenvalue_apply]
      simpa [B, h2] using h1
    rw [laplacianMixingMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hL_eig, smul_smul]
    ext v
    simp [lam, c, sub_mul]
  exact mixingEigenvalues_eq_of_orthonormalBasis
    (isHermitian_laplacianMixingMatrix G θ) B lam hlam_anti hBeig

/-- The leading sorted eigenvalue of `laplacianMixingMatrix G θ` on a nonempty vertex set equals
`1` for all `-1 < θ`. -/
theorem mixingEigenvalues_laplacianMixingMatrix_zero [Nonempty V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : -1 < θ) :
    mixingEigenvalues (laplacianMixingMatrix G θ) ⟨0, Fintype.card_pos⟩ = 1 := by
  rw [mixingEigenvalues_laplacianMixingMatrix G hθ]
  dsimp only
  rw [G.ascLapEigenvalue_zero, mul_zero, sub_zero]

open scoped ComplexOrder in
/-- On a connected graph `G` with $|V| \ge 2$, `laplacianMixingMatrix G θ` is a valid mixing
matrix (`IsMixingMatrix`) for every $\theta \in (0, 1)$ satisfying the diagonal positivity
condition $2 \deg_G(i) < (1 + \theta) \lambda_{\max}(L)$ for all $i \in V$. -/
theorem isMixingMatrix_laplacianMixingMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hdeg : ∀ i : V, 2 * (G.degree i : ℝ) < (1 + θ) * G.maxLapEigenvalue) :
    IsMixingMatrix G (laplacianMixingMatrix G θ) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have hmax : 0 < G.maxLapEigenvalue := ha.trans_le G.algebraicConnectivity_le_maxLapEigenvalue
  have h1θ : 0 < 1 + θ := by linarith
  set c : ℝ := 2 / ((1 + θ) * G.maxLapEigenvalue)
  have hc_pos : 0 < c := by positivity
  rw [isMixingMatrix_iff]
  refine ⟨?_, ?_, isSymm_laplacianMixingMatrix G θ, ?_, ?_, ?_⟩
  · intro i j hij hadj
    rw [laplacianMixingMatrix_apply]
    have hLij : G.lapMatrix ℝ i j = 0 := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij, hadj]
    simp [hij, hLij]
  · intro i j hij
    rw [laplacianMixingMatrix_apply]
    rcases hij with rfl | hadj
    · have hLii : G.lapMatrix ℝ i i = (G.degree i : ℝ) := by
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
      simp only [↓reduceIte, hLii, sub_pos]
      rw [show c * (G.degree i : ℝ) = (2 * (G.degree i : ℝ)) / ((1 + θ) * G.maxLapEigenvalue)
        by dsimp [c]; ring, div_lt_one (mul_pos h1θ hmax)]
      exact hdeg i
    · have hij_ne : i ≠ j := G.ne_of_adj hadj
      have hLij : G.lapMatrix ℝ i j = -1 := by
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij_ne, hadj]
      simp [hij_ne, hLij, mul_pos h1θ hmax]
  · intro x
    have hsub : (1 : Matrix V V ℝ) - laplacianMixingMatrix G θ = c • G.lapMatrix ℝ := by
      rw [laplacianMixingMatrix_def, sub_sub_cancel]
    rw [hsub, Matrix.smul_mulVec, smul_eq_zero, or_iff_right hc_pos.ne',
      G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha_eq⟩ u v _ ↦ by rw [ha_eq]⟩
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact ⟨x v₀, funext fun u ↦ hx u v₀ (hG.preconnected u v₀)⟩
  · have hsub : (1 : Matrix V V ℝ) - laplacianMixingMatrix G θ = c • G.lapMatrix ℝ := by
      rw [laplacianMixingMatrix_def, sub_sub_cancel]
    rw [hsub]
    exact (G.posSemidef_lapMatrix ℝ).smul hc_pos.le
  · rw [isHermitian_posDef_add_one_iff (isHermitian_laplacianMixingMatrix G θ)]
    intro i
    rw [mixingEigenvalues_laplacianMixingMatrix G (by linarith)]
    dsimp only
    have hle_max : G.ascLapEigenvalue i ≤ G.maxLapEigenvalue := by
      rw [← G.ascLapEigenvalue_last_eq_maxLapEigenvalue]
      exact G.ascLapEigenvalue_mono (Nat.le_sub_one_of_lt i.isLt)
    have hprod_le :
        2 / ((1 + θ) * G.maxLapEigenvalue) * G.ascLapEigenvalue i ≤ 2 / (1 + θ) := by
      calc 2 / ((1 + θ) * G.maxLapEigenvalue) * G.ascLapEigenvalue i
          ≤ c * G.maxLapEigenvalue := mul_le_mul_of_nonneg_left hle_max hc_pos.le
        _ = 2 / (1 + θ) := by
            dsimp [c]
            field_simp [h1θ.ne', hmax.ne']
    have hdiv_lt : 2 / (1 + θ) < 2 := by
      rw [div_lt_iff₀ h1θ]
      linarith
    linarith

/-- The closed-form mixing rate function
$\lambda(\kappa, \theta) = \max\left\{\frac{|1 + \theta - 2/\kappa|}{1 + \theta},
\frac{1 - \theta}{1 + \theta}\right\}$ from Section 3 of `arXiv:2112.15486v1`. -/
noncomputable def laplacianMixingRateFormula (κ θ : ℝ) : ℝ :=
  max (|1 + θ - 2 / κ| / (1 + θ)) ((1 - θ) / (1 + θ))

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».laplacianMixingRateFormula`. -/
lemma laplacianMixingRateFormula_def (κ θ : ℝ) :
    laplacianMixingRateFormula κ θ =
      max (|1 + θ - 2 / κ| / (1 + θ)) ((1 - θ) / (1 + θ)) := rfl

/-- Exact mixing rate of `laplacianMixingMatrix G θ` on any connected graph with $|V| \ge 2$
and $\theta \in [0, 1)$ (`arXiv:2112.15486v1`, Section 3):
$\lambda(M(\theta)) = \max\{|1 + \theta - 2/\kappa(L)|/(1 + \theta), (1 - \theta)/(1 + \theta)\}$.
-/
theorem mixingRate_laplacianMixingMatrix {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    mixingRate (laplacianMixingMatrix G θ) =
      laplacianMixingRateFormula (reducedConditionNumber G) θ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hG
  have hmax : 0 < G.maxLapEigenvalue := ha.trans_le G.algebraicConnectivity_le_maxLapEigenvalue
  have h1θ : 0 < 1 + θ := by linarith
  have hcard : 1 < Fintype.card V := by omega
  rw [mixingRate_def, dite_eq_left hcard,
    mixingEigenvalues_laplacianMixingMatrix G (by linarith), laplacianMixingRateFormula_def]
  dsimp only
  congr 1
  · rw [G.ascLapEigenvalue_one_eq_algebraicConnectivity]
    have heq : 1 - 2 / ((1 + θ) * G.maxLapEigenvalue) * G.algebraicConnectivity =
        (1 + θ - 2 / reducedConditionNumber G) / (1 + θ) := by
      rw [reducedConditionNumber_def]
      field_simp [h1θ.ne', hmax.ne', ha.ne']
    rw [heq, abs_div, abs_of_pos h1θ]
  · rw [G.ascLapEigenvalue_last_eq_maxLapEigenvalue]
    have heq : 1 - 2 / ((1 + θ) * G.maxLapEigenvalue) * G.maxLapEigenvalue =
        -((1 - θ) / (1 + θ)) := by
      field_simp [h1θ.ne', hmax.ne']
      ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h1θ.le)]

end LaplacianMixingMatrix

/-! ### 3. Optimal Parameter $\theta^\ast = 1 / \kappa(L)$ and Figure 1 Evaluations -/

section OptimalParameter

/-- The optimal mixing parameter $\theta^\ast(\kappa) = 1 / \kappa$ minimizing the mixing rate
of the Laplacian-step mixing matrix (`arXiv:2112.15486v1`, Section 3). -/
noncomputable def optimalMixingParam (κ : ℝ) : ℝ := 1 / κ

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».optimalMixingParam`. -/
lemma optimalMixingParam_def (κ : ℝ) : optimalMixingParam κ = 1 / κ := rfl

/-- The optimal mixing rate $\lambda^\ast(\kappa) = (\kappa - 1) / (\kappa + 1)$ achieved at
$\theta = \theta^\ast(\kappa)$ (`arXiv:2112.15486v1`, Section 3). -/
noncomputable def optimalMixingRate (κ : ℝ) : ℝ := (κ - 1) / (κ + 1)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».optimalMixingRate`. -/
lemma optimalMixingRate_def (κ : ℝ) : optimalMixingRate κ = (κ - 1) / (κ + 1) := rfl

/-- For every `1 < κ`, `optimalMixingParam κ` lies strictly inside `(0, 1)`. -/
theorem optimalMixingParam_mem_Ioo {κ : ℝ} (hκ : 1 < κ) :
    optimalMixingParam κ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [optimalMixingParam_def, Set.mem_Ioo]
  exact ⟨one_div_pos.mpr (zero_lt_one.trans hκ), (div_lt_one (zero_lt_one.trans hκ)).mpr hκ⟩

/-- At $\theta = 1 / \kappa$, the closed-form mixing rate equals $(\kappa - 1) / (\kappa + 1)$
for every $\kappa \ge 1$. -/
theorem laplacianMixingRateFormula_opt {κ : ℝ} (hκ : 1 ≤ κ) :
    laplacianMixingRateFormula κ (optimalMixingParam κ) = optimalMixingRate κ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hκ1_pos : 0 < κ + 1 := by linarith
  rw [laplacianMixingRateFormula_def, optimalMixingParam_def, optimalMixingRate_def]
  have hleft_arg : 1 + 1 / κ - 2 / κ = (κ - 1) / κ := by
    field_simp [hκ_pos.ne']; ring
  have hleft_nonneg : 0 ≤ (κ - 1) / κ := div_nonneg (by linarith) hκ_pos.le
  rw [hleft_arg, abs_of_nonneg hleft_nonneg]
  have h1 : (κ - 1) / κ / (1 + 1 / κ) = (κ - 1) / (κ + 1) := by
    field_simp [hκ_pos.ne', hκ1_pos.ne']
  have h2 : (1 - 1 / κ) / (1 + 1 / κ) = (κ - 1) / (κ + 1) := by
    field_simp [hκ_pos.ne', hκ1_pos.ne']
  rw [h1, h2, max_self]

/-- Lower bound for `laplacianMixingRateFormula`: for every $\kappa \ge 1$ and $\theta \ge 0$,
$\lambda^\ast(\kappa) \le \lambda(\kappa, \theta)$. -/
theorem laplacianMixingRateFormula_ge_opt {κ θ : ℝ} (hκ : 1 ≤ κ) (hθ0 : 0 ≤ θ) :
    optimalMixingRate κ ≤ laplacianMixingRateFormula κ θ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hκ1_pos : 0 < κ + 1 := by linarith
  have h1θ : 0 < 1 + θ := by linarith
  rw [optimalMixingRate_def, laplacianMixingRateFormula_def]
  rcases le_total θ (1 / κ) with hle | hge
  · refine le_max_of_le_right ?_
    rw [div_le_div_iff₀ hκ1_pos h1θ]
    have hθκ : θ * κ ≤ 1 := (le_div_iff₀ hκ_pos).mp hle
    nlinarith
  · refine le_max_of_le_left ?_
    have h1θκ : 1 ≤ θ * κ := (div_le_iff₀ hκ_pos).mp hge
    have harg_nonneg : 0 ≤ 1 + θ - 2 / κ := by
      rw [sub_nonneg, div_le_iff₀ hκ_pos]
      nlinarith
    rw [abs_of_nonneg harg_nonneg, div_le_div_iff₀ hκ1_pos h1θ]
    have hclear : (1 + θ - 2 / κ) * κ = κ + θ * κ - 2 := by
      field_simp [hκ_pos.ne']
    nlinarith

/-- Uniqueness of the optimal parameter: for every $\kappa \ge 1$ and $\theta \ge 0$,
$\lambda(\kappa, \theta) = \lambda^\ast(\kappa)$ if and only if $\theta = 1 / \kappa$. -/
theorem laplacianMixingRateFormula_eq_opt_iff {κ θ : ℝ} (hκ : 1 ≤ κ) (hθ0 : 0 ≤ θ) :
    laplacianMixingRateFormula κ θ = optimalMixingRate κ ↔ θ = optimalMixingParam κ := by
  refine ⟨fun heq ↦ ?_, fun hθ ↦ hθ ▸ laplacianMixingRateFormula_opt hκ⟩
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hκ1_pos : 0 < κ + 1 := by linarith
  have h1θ : 0 < 1 + θ := by linarith
  rcases lt_trichotomy θ (1 / κ) with hlt | rfl | hgt
  · exfalso
    have hright_gt : (κ - 1) / (κ + 1) < (1 - θ) / (1 + θ) := by
      rw [div_lt_div_iff₀ hκ1_pos h1θ]
      have hθκ : θ * κ < 1 := (lt_div_iff₀ hκ_pos).mp hlt
      nlinarith
    have hle : (1 - θ) / (1 + θ) ≤ (κ - 1) / (κ + 1) := by
      rw [← optimalMixingRate_def, ← heq, laplacianMixingRateFormula_def]
      exact le_max_right _ _
    linarith
  · rfl
  · exfalso
    have h1θκ : 1 < θ * κ := (div_lt_iff₀ hκ_pos).mp hgt
    have harg_nonneg : 0 ≤ 1 + θ - 2 / κ := by
      rw [sub_nonneg, div_le_iff₀ hκ_pos]
      nlinarith
    have hleft_gt : (κ - 1) / (κ + 1) < |1 + θ - 2 / κ| / (1 + θ) := by
      rw [abs_of_nonneg harg_nonneg, div_lt_div_iff₀ hκ1_pos h1θ]
      have hclear : (1 + θ - 2 / κ) * κ = κ + θ * κ - 2 := by
        field_simp [hκ_pos.ne']
      nlinarith
    have hle : |1 + θ - 2 / κ| / (1 + θ) ≤ (κ - 1) / (κ + 1) := by
      rw [← optimalMixingRate_def, ← heq, laplacianMixingRateFormula_def]
      exact le_max_left _ _
    linarith

section GraphOptimalMixingRate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At $\theta^\ast = 1 / \kappa(L)$ (with $1 < \kappa(L)$), `laplacianMixingMatrix` achieves the
optimal mixing rate $(\kappa(L) - 1) / (\kappa(L) + 1)$. -/
theorem mixingRate_laplacianMixingMatrix_opt {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hκ : 1 < reducedConditionNumber G) :
    mixingRate (laplacianMixingMatrix G (optimalMixingParam (reducedConditionNumber G))) =
      optimalMixingRate (reducedConditionNumber G) := by
  have hmem := optimalMixingParam_mem_Ioo hκ
  rw [mixingRate_laplacianMixingMatrix hG hV hmem.1.le hmem.2,
    laplacianMixingRateFormula_opt hκ.le]

/-- For every connected graph with $|V| \ge 2$ and every $\theta \in [0, 1)$, the mixing rate of
`laplacianMixingMatrix G θ` is bounded below by `optimalMixingRate (reducedConditionNumber G)`. -/
theorem mixingRate_laplacianMixingMatrix_ge_opt {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    optimalMixingRate (reducedConditionNumber G) ≤ mixingRate (laplacianMixingMatrix G θ) := by
  rw [mixingRate_laplacianMixingMatrix hG hV hθ0 hθ1]
  exact laplacianMixingRateFormula_ge_opt (one_le_reducedConditionNumber hG hV) hθ0

/-- For every connected graph with $|V| \ge 2$ and every $\theta \in [0, 1)$,
`mixingRate (laplacianMixingMatrix G θ)` attains `optimalMixingRate (reducedConditionNumber G)`
if and only if $\theta = 1 / \kappa(L)$. -/
theorem mixingRate_laplacianMixingMatrix_eq_opt_iff {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    mixingRate (laplacianMixingMatrix G θ) = optimalMixingRate (reducedConditionNumber G) ↔
      θ = optimalMixingParam (reducedConditionNumber G) := by
  rw [mixingRate_laplacianMixingMatrix hG hV hθ0 hθ1]
  exact laplacianMixingRateFormula_eq_opt_iff (one_le_reducedConditionNumber hG hV) hθ0

end GraphOptimalMixingRate

/-- The optimal mixing rate $\lambda^\ast(\kappa) = (\kappa - 1) / (\kappa + 1)$ is strictly
increasing on $(0, \infty)$: smaller condition number $\kappa(L)$ yields faster mixing. -/
theorem strictMonoOn_optimalMixingRate :
    StrictMonoOn optimalMixingRate (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  rw [optimalMixingRate_def, optimalMixingRate_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Explicit Figure `fig:lambda-plot` evaluation at $\kappa = 2$: $\theta^\ast(2) = 1/2$. -/
theorem optimalMixingParam_two : optimalMixingParam 2 = 1 / 2 := by
  rw [optimalMixingParam_def]

/-- Explicit Figure `fig:lambda-plot` evaluation at $\kappa = 2$: $\lambda^\ast(2) = 1/3$. -/
theorem optimalMixingRate_two : optimalMixingRate 2 = 1 / 3 := by
  rw [optimalMixingRate_def]; norm_num

/-- Explicit Figure `fig:lambda-plot` evaluation at $\kappa = 5$: $\theta^\ast(5) = 1/5$. -/
theorem optimalMixingParam_five : optimalMixingParam 5 = 1 / 5 := by
  rw [optimalMixingParam_def]

/-- Explicit Figure `fig:lambda-plot` evaluation at $\kappa = 5$: $\lambda^\ast(5) = 2/3$. -/
theorem optimalMixingRate_five : optimalMixingRate 5 = 2 / 3 := by
  rw [optimalMixingRate_def]; norm_num

end OptimalParameter

/-! ### 4. $d$-Regular and Ramanujan Expander Condition Number Bound -/

section RamanujanBound

variable {V : Type*} [Fintype V]

/-- For a $d$-regular graph `G`, the nontrivial adjacency spectral radius
$\lambda_1(A) := \max_{i \ge 2} |d - \lambda_i(L)|$ (defaulting to `0` when $|V| \le 1$). -/
noncomputable def nontrivialAdjSpectralRadius (G : SimpleGraph V) (d : ℕ) : ℝ :=
  ↑((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1).sup fun i ↦
    Real.toNNReal |(d : ℝ) - G.ascLapEigenvalue i|)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».nontrivialAdjSpectralRadius`. -/
lemma nontrivialAdjSpectralRadius_def (G : SimpleGraph V) (d : ℕ) :
    nontrivialAdjSpectralRadius G d =
      ↑((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1).sup fun i ↦
        Real.toNNReal |(d : ℝ) - G.ascLapEigenvalue i|) := rfl

/-- The nontrivial adjacency spectral radius is always nonnegative. -/
theorem nontrivialAdjSpectralRadius_nonneg (G : SimpleGraph V) (d : ℕ) :
    0 ≤ nontrivialAdjSpectralRadius G d :=
  NNReal.coe_nonneg _

/-- Every non-leading ascending Laplacian eigenvalue $\lambda_i(L)$ ($i \ge 1$) satisfies
$|d - \lambda_i(L)| \le \lambda_1(A)$. -/
theorem abs_sub_ascLapEigenvalue_le_nontrivialAdjSpectralRadius (G : SimpleGraph V) (d : ℕ)
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1) :
    |(d : ℝ) - G.ascLapEigenvalue i| ≤ nontrivialAdjSpectralRadius G d := by
  have hmem : i ∈ Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 1 ≤ j.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hle := Finset.le_sup (f := fun j : Fin (Fintype.card V) ↦
    Real.toNNReal |(d : ℝ) - G.ascLapEigenvalue j|) hmem
  exact_mod_cast (Real.coe_toNNReal _ (abs_nonneg _)).symm.trans_le (NNReal.coe_le_coe.mpr hle)

/-- Condition number bound for $d$-regular graphs (`arXiv:2112.15486v1`, Section 3):
$\kappa(L) \le \frac{d + \lambda_1(A)}{d - \lambda_1(A)}$ whenever $\lambda_1(A) < d$. -/
theorem reducedConditionNumber_le_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hspec : nontrivialAdjSpectralRadius G d < (d : ℝ)) :
    reducedConditionNumber G ≤
      ((d : ℝ) + nontrivialAdjSpectralRadius G d) /
        ((d : ℝ) - nontrivialAdjSpectralRadius G d) := by
  set μ : ℝ := nontrivialAdjSpectralRadius G d
  have hμ_nn : 0 ≤ μ := nontrivialAdjSpectralRadius_nonneg G d
  have hd_pos : (0 : ℝ) < (d : ℝ) := hμ_nn.trans_lt hspec
  obtain ⟨v₀⟩ := hG.nonempty
  have hcard : 2 ≤ Fintype.card V := by
    have hlt : G.degree v₀ < Fintype.card V := by
      rw [SimpleGraph.degree]
      refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
      exact G.loopless.irrefl v₀
        ((SimpleGraph.mem_neighborFinset G v₀ v₀).mp (hsub (Finset.mem_univ v₀)))
    have hdeg : G.degree v₀ = d := hreg.degree_eq v₀
    have hd1 : 1 ≤ d := Nat.cast_pos.mp hd_pos
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1 := abs_sub_ascLapEigenvalue_le_nontrivialAdjSpectralRadius G d
    (i := ⟨1, by omega⟩) le_rfl
  rw [G.ascLapEigenvalue_one_eq_algebraicConnectivity, abs_le] at h1
  have hlast := abs_sub_ascLapEigenvalue_le_nontrivialAdjSpectralRadius G d
    (i := ⟨Fintype.card V - 1, by omega⟩) (Nat.le_sub_one_of_lt hcard)
  rw [G.ascLapEigenvalue_last_eq_maxLapEigenvalue, abs_le] at hlast
  have ha_ge : (d : ℝ) - μ ≤ G.algebraicConnectivity := by linarith [h1.2]
  have hmax_le : G.maxLapEigenvalue ≤ (d : ℝ) + μ := by linarith [hlast.1]
  have hden_pos : 0 < (d : ℝ) - μ := sub_pos.mpr hspec
  rw [reducedConditionNumber_def]
  exact div_le_div₀ (by linarith) hmax_le hden_pos ha_ge

/-- A finite simple graph `G` is a $d$-regular Ramanujan graph if `G` is $d$-regular and its
nontrivial adjacency spectral radius satisfies $\lambda_1(A) \le 2\sqrt{d - 1}$
(`arXiv:2112.15486v1`, Section 3). -/
def IsRamanujanGraph (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ nontrivialAdjSpectralRadius G d ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».IsRamanujanGraph`. -/
lemma isRamanujanGraph_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    IsRamanujanGraph G d =
      (G.IsRegularOfDegree d ∧ nontrivialAdjSpectralRadius G d ≤ 2 * Real.sqrt ((d : ℝ) - 1)) :=
  rfl

/-- Characterization of `Papers.«arxiv-2112.15486».IsRamanujanGraph`. -/
@[grind =]
theorem isRamanujanGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    IsRamanujanGraph G d ↔
      G.IsRegularOfDegree d ∧ nontrivialAdjSpectralRadius G d ≤ 2 * Real.sqrt ((d : ℝ) - 1) :=
  Iff.rfl

/-- The Ramanujan reduced-condition-number upper bound
$\frac{d + 2\sqrt{d - 1}}{d - 2\sqrt{d - 1}}$ (`arXiv:2112.15486v1`, Equation (4)). -/
noncomputable def ramanujanKappaBound (d : ℕ) : ℝ :=
  ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) - 1)) / ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1))

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».ramanujanKappaBound`. -/
lemma ramanujanKappaBound_def (d : ℕ) :
    ramanujanKappaBound d =
      ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) - 1)) / ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) := rfl

private lemma two_mul_sqrt_sub_one_lt {d : ℕ} (hd : 3 ≤ d) :
    2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub_nn : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < (d : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsub_nn]
    nlinarith
  exact (sq_lt_sq₀ (by positivity) (by linarith)).mp hsq

/-- Equation (4) (`\eqref{eq:ramanujan-kappa}`) of `arXiv:2112.15486v1`: any connected
$d$-regular Ramanujan graph ($d \ge 3$) satisfies
$\kappa(L) \le \frac{d + 2\sqrt{d - 1}}{d - 2\sqrt{d - 1}}$. -/
theorem reducedConditionNumber_le_of_isRamanujanGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.Connected) (hd : 3 ≤ d) (hRam : IsRamanujanGraph G d) :
    reducedConditionNumber G ≤ ramanujanKappaBound d := by
  have hlt : 2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := two_mul_sqrt_sub_one_lt hd
  have hspec : nontrivialAdjSpectralRadius G d < (d : ℝ) := hRam.2.trans_lt hlt
  have hle1 := reducedConditionNumber_le_of_isRegularOfDegree hG hRam.1 hspec
  rw [ramanujanKappaBound_def]
  exact hle1.trans (div_le_div₀ (by positivity) (by linarith [hRam.2])
    (sub_pos.mpr hlt) (by linarith [hRam.2]))

/-- The Ramanujan upper bound $\frac{d + 2\sqrt{d - 1}}{d - 2\sqrt{d - 1}}$ is strictly
decreasing in the degree $d$ for $d \ge 3$ (`arXiv:2112.15486v1`, Section 3). -/
theorem strictAntiOn_ramanujanKappaBound :
    StrictAntiOn ramanujanKappaBound {d : ℕ | 3 ≤ d} := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hd₁_real : (3 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd_lt : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
  set s₁ : ℝ := Real.sqrt ((d₁ : ℝ) - 1)
  set s₂ : ℝ := Real.sqrt ((d₂ : ℝ) - 1)
  have hs₁_sq : s₁ ^ 2 = (d₁ : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs₂_sq : s₂ ^ 2 = (d₂ : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs₁_gt : 1 < s₁ := by
    have hsq : (1 : ℝ) ^ 2 < s₁ ^ 2 := by rw [hs₁_sq]; linarith
    exact (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp hsq
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hrew : ∀ (x s : ℝ), s ^ 2 = x - 1 → 1 < s →
      (x + 2 * s) / (x - 2 * s) = ((s + 1) / (s - 1)) ^ 2 := fun x s hsq hs ↦ by
    have hnum : x + 2 * s = (s + 1) ^ 2 := by linarith
    have hden : x - 2 * s = (s - 1) ^ 2 := by linarith
    rw [hnum, hden, div_pow]
  rw [ramanujanKappaBound_def, ramanujanKappaBound_def,
    hrew (d₁ : ℝ) s₁ hs₁_sq hs₁_gt, hrew (d₂ : ℝ) s₂ hs₂_sq (hs₁_gt.trans hs_lt)]
  have hfrac_lt : (s₂ + 1) / (s₂ - 1) < (s₁ + 1) / (s₁ - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact (sq_lt_sq₀ (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith))).mpr hfrac_lt

end RamanujanBound

/-! ### 5. Comparison to Ring $C_N$ and Erdős–Rényi $G(N, p)$ -/

section CycleAndErdosRenyi

private lemma two_sub_two_cos_le_sq (x : ℝ) : 2 - 2 * Real.cos x ≤ x ^ 2 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h
    linarith
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma lapMatrix_mulVec_cycleGraph_apply {n : ℕ}
    (u : Fin (n + 3) → ℝ) (x : Fin (n + 3)) :
    ((SimpleGraph.cycleGraph (n + 3)).lapMatrix ℝ *ᵥ u) x =
      2 * u x - u (x - 1) - u (x + 1) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.cycleGraph_degree_three_le,
    SimpleGraph.cycleGraph_neighborFinset]
  have hne : x - 1 ≠ x + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc x, left_eq_add]
    exact ne_of_beq_false rfl
  rw [Finset.sum_pair hne]; push_cast; ring

private lemma maxLapEigenvalue_cycleGraph_ge_of_odd {k : ℕ} (hk : 1 ≤ k) :
    2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ≤
      (SimpleGraph.cycleGraph (2 * k + 1)).maxLapEigenvalue := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * k + 1 = n + 3 := ⟨2 * k - 2, by omega⟩
  rw [hn]
  set m : ℕ := n + 3
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  set α : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  let u : Fin m → ℝ := fun x ↦ Real.cos (α * (x.val : ℝ))
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [u] at h
  have hu_eig :
      (SimpleGraph.cycleGraph m).lapMatrix ℝ *ᵥ u = (2 - 2 * Real.cos α) • u := by
    ext x
    rw [lapMatrix_mulVec_cycleGraph_apply u x, Pi.smul_apply, smul_eq_mul]
    have h1 : (1 : Fin m).val = 1 := rfl
    have hsub_mod : ((x - 1 : Fin m).val : ℝ) =
        (x.val : ℝ) - 1 + (if x.val = 0 then (m : ℝ) else 0) := by
      rw [Fin.val_sub, h1]
      by_cases hx0 : x.val = 0
      · simp only [hx0, ↓reduceIte]
        rw [show (m - 1 + 0) % m = m - 1 from Nat.mod_eq_of_lt (by omega),
          Nat.cast_sub (by omega), Nat.cast_one]
        ring
      · simp only [hx0, ↓reduceIte, add_zero]
        have hxlt := x.isLt
        have hmod : (m - 1 + x.val) % m = x.val - 1 := by
          rw [show m - 1 + x.val = (x.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.cast_sub (by omega), Nat.cast_one]
    have hadd_mod : ((x + 1 : Fin m).val : ℝ) =
        (x.val : ℝ) + 1 - (if x.val = m - 1 then (m : ℝ) else 0) := by
      rw [Fin.val_add, h1]
      by_cases hxl : x.val = m - 1
      · simp only [hxl, ↓reduceIte]
        rw [show (m - 1 + 1) % m = 0 by simp [show m - 1 + 1 = m by omega],
          Nat.cast_sub (by omega), Nat.cast_one]
        ring
      · simp only [hxl, ↓reduceIte, sub_zero]
        have hxlt := x.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_one]
    have hαm : α * (m : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      dsimp [α]; field_simp [hm_ne]
    have hcos_sub : u (x - 1) = Real.cos (α * (x.val : ℝ) - α) := by
      dsimp [u]
      have harg : α * ((x - 1 : Fin m).val : ℝ) =
          (α * (x.val : ℝ) - α) + ((if x.val = 0 then (k : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hsub_mod]; split_ifs <;> simp [mul_add, mul_sub, hαm]
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hcos_add : u (x + 1) = Real.cos (α * (x.val : ℝ) + α) := by
      dsimp [u]
      have harg : α * ((x + 1 : Fin m).val : ℝ) =
          (α * (x.val : ℝ) + α) +
            ((if x.val = m - 1 then -(k : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hadd_mod]; split_ifs <;> simp [mul_add, mul_sub, hαm]; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    dsimp [u] at hcos_sub hcos_add ⊢
    rw [hcos_sub, hcos_add, Real.cos_sub, Real.cos_add]
    ring
  exact SimpleGraph.le_maxLapEigenvalue_of_eigenvector (SimpleGraph.cycleGraph m) hu_ne hu_eig

/-- Exact reduced condition number of an even cycle graph $C_N$ ($N \ge 4$ even):
$\kappa(L(C_N)) = \frac{4}{2 - 2\cos(2\pi / N)}$ (`arXiv:2112.15486v1`, Subsection 3.1). -/
theorem reducedConditionNumber_cycleGraph_even {N : ℕ} (hN : 4 ≤ N) (heven : Even N) :
    reducedConditionNumber (SimpleGraph.cycleGraph N) =
      4 / (2 - 2 * Real.cos (2 * Real.pi / (N : ℝ))) := by
  rw [reducedConditionNumber_def, SimpleGraph.maxLapEigenvalue_cycleGraph_of_even (by omega) heven,
    SimpleGraph.algebraicConnectivity_cycleGraph (by omega)]

/-- Universal quadratic lower bound for the cycle graph $C_N$ (`arXiv:2112.15486v1`,
Subsection 3.1): $\kappa(L(C_N)) \ge N^2 / \pi^2$ for every $N \ge 3$ (both even and odd $N$). -/
theorem reducedConditionNumber_cycleGraph_ge {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) ^ 2 / Real.pi ^ 2 ≤ reducedConditionNumber (SimpleGraph.cycleGraph N) := by
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have ha_eq : (SimpleGraph.cycleGraph N).algebraicConnectivity =
      2 - 2 * Real.cos (2 * Real.pi / (N : ℝ)) :=
    SimpleGraph.algebraicConnectivity_cycleGraph hN
  have ha_pos : 0 < 2 - 2 * Real.cos (2 * Real.pi / (N : ℝ)) := by
    rw [← ha_eq]
    exact ((SimpleGraph.cycleGraph N).algebraicConnectivity_pos_iff_connected).mpr (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      exact SimpleGraph.connected_cycleGraph_add_one)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨k, rfl⟩
  · rw [reducedConditionNumber_cycleGraph_even (by omega) ⟨r, rfl⟩]
    have hcos_le := two_sub_two_cos_le_sq (2 * Real.pi / ((r + r : ℕ) : ℝ))
    calc ((r + r : ℕ) : ℝ) ^ 2 / Real.pi ^ 2
        = 4 / (2 * Real.pi / ((r + r : ℕ) : ℝ)) ^ 2 := by
            field_simp [hN_pos.ne', hpi_pos.ne']; ring
      _ ≤ 4 / (2 - 2 * Real.cos (2 * Real.pi / ((r + r : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) ha_pos hcos_le
  · have hk1 : 1 ≤ k := by omega
    have hm3 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hN
    have hmax_ge := maxLapEigenvalue_cycleGraph_ge_of_odd hk1
    rw [reducedConditionNumber_def, ha_eq]
    have hangle :
        2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
          Real.pi - Real.pi / ((2 * k + 1 : ℕ) : ℝ) := by
      have hm_cast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      field_simp [hN_pos.ne']
      linarith
    have hnum_eq :
        2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) =
          2 + 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
      rw [hangle, Real.cos_pi_sub]; ring
    have hden_eq :
        2 - 2 * Real.cos (2 * Real.pi / ((2 * k + 1 : ℕ) : ℝ)) =
          (2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) *
            (2 + 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := by
      have h2 :
          2 * Real.pi / ((2 * k + 1 : ℕ) : ℝ) = 2 * (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by ring
      rw [h2, Real.cos_two_mul]; ring
    have hcos_pos : 0 < Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hpi_pos hN_pos], ?_⟩
      rw [div_lt_div_iff₀ hN_pos zero_lt_two]
      nlinarith
    have hhalf_pos : 0 < 2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
      have hmul_pos :
          0 < (2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) *
            (2 + 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := hden_eq ▸ ha_pos
      exact pos_of_mul_pos_left hmul_pos (by linarith)
    have hquot :
        (2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) /
          (2 - 2 * Real.cos (2 * Real.pi / ((2 * k + 1 : ℕ) : ℝ))) =
        1 / (2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := by
      rw [hnum_eq, hden_eq]
      have hne1 : 2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := hhalf_pos.ne'
      have hne2 : 2 + 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by linarith
      field_simp [hne1, hne2]
    have hcos_le := two_sub_two_cos_le_sq (Real.pi / ((2 * k + 1 : ℕ) : ℝ))
    calc ((2 * k + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2
        = 1 / (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) ^ 2 := by field_simp [hN_pos.ne', hpi_pos.ne']
      _ ≤ 1 / (2 - 2 * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one hhalf_pos hcos_le
      _ = (2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) /
            (2 - 2 * Real.cos (2 * Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := hquot.symm
      _ ≤ (SimpleGraph.cycleGraph (2 * k + 1)).maxLapEigenvalue /
            (2 - 2 * Real.cos (2 * Real.pi / ((2 * k + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right hmax_ge ha_pos.le

/-- Asymptotic spectral separation between $d$-regular Ramanujan expanders and cycle graphs $C_N$
(`arXiv:2112.15486v1`, Subsection 3.1): for every $d \in \mathbb{N}$, there exists $N_0$ such that
$\frac{d + 2\sqrt{d - 1}}{d - 2\sqrt{d - 1}} < \frac{N^2}{\pi^2} \le \kappa(L(C_N))$
for all $N \ge N_0$. -/
theorem exists_ramanujanKappaBound_lt_cycleGraph (d : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ramanujanKappaBound d < (N : ℝ) ^ 2 / Real.pi ^ 2 ∧
        ramanujanKappaBound d < reducedConditionNumber (SimpleGraph.cycleGraph N) := by
  let B : ℝ := max (ramanujanKappaBound d) 0
  refine ⟨Nat.ceil (Real.pi * Real.sqrt B) + 4, fun N hN ↦ ?_⟩
  have hceil : Real.pi * Real.sqrt B ≤ (Nat.ceil (Real.pi * Real.sqrt B) : ℝ) :=
    Nat.le_ceil _
  have hN_cast : (Nat.ceil (Real.pi * Real.sqrt B) : ℝ) + 4 ≤ (N : ℝ) := by
    exact_mod_cast hN
  have hlt_N : Real.pi * Real.sqrt B < (N : ℝ) := by linarith
  have hsq : (Real.pi * Real.sqrt B) ^ 2 < (N : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr hlt_N
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _)] at hsq
  have hlt1 : ramanujanKappaBound d < (N : ℝ) ^ 2 / Real.pi ^ 2 := by
    refine (le_max_left (ramanujanKappaBound d) 0).trans_lt ?_
    rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith
  exact ⟨hlt1, hlt1.trans_le (reducedConditionNumber_cycleGraph_ge (by omega))⟩

/-- Concrete non-vacuity witness on $C_4$: $\kappa(L(C_4)) = 2$. -/
theorem reducedConditionNumber_cycleGraph_four :
    reducedConditionNumber (SimpleGraph.cycleGraph 4) = 2 := by
  rw [reducedConditionNumber_cycleGraph_even (N := 4) (by norm_num) ⟨2, rfl⟩]
  rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
  norm_num

/-- Concrete non-vacuity witness on $C_4$: at optimal parameter $\theta^\ast = 1 / 2$,
`laplacianMixingMatrix (SimpleGraph.cycleGraph 4) (1 / 2)` is a valid mixing matrix with
optimal mixing rate `1 / 3`. -/
theorem isMixingMatrix_laplacianMixingMatrix_cycleGraph_four :
    IsMixingMatrix (SimpleGraph.cycleGraph 4)
      (laplacianMixingMatrix (SimpleGraph.cycleGraph 4) (1 / 2)) ∧
      mixingRate (laplacianMixingMatrix (SimpleGraph.cycleGraph 4) (1 / 2)) = 1 / 3 := by
  refine ⟨isMixingMatrix_laplacianMixingMatrix SimpleGraph.connected_cycleGraph_add_one
    (by decide) (by norm_num) (by norm_num) fun i ↦ ?_, ?_⟩
  · have hdeg : (SimpleGraph.cycleGraph 4).degree i = 2 :=
      SimpleGraph.cycleGraph_degree_three_le (n := 1)
    have hmax : (SimpleGraph.cycleGraph 4).maxLapEigenvalue = 4 :=
      SimpleGraph.maxLapEigenvalue_cycleGraph_of_even (by norm_num) ⟨2, rfl⟩
    rw [hdeg, hmax]
    norm_num
  · have hopt := mixingRate_laplacianMixingMatrix_opt (G := SimpleGraph.cycleGraph 4)
      SimpleGraph.connected_cycleGraph_add_one (by decide)
      (by rw [reducedConditionNumber_cycleGraph_four]; norm_num)
    simpa [reducedConditionNumber_cycleGraph_four, optimalMixingParam_two,
      optimalMixingRate_two] using hopt

/-- Expected vertex degree in the Erdős–Rényi random graph $G(V, p)$ (`arXiv:2112.15486v1`,
Subsection 3.1): for every finite vertex type `V`, `p : unitInterval`, and vertex `v : V`,
$\mathbb{E}_{G \sim G(V, p)}[\deg_G(v)] = (|V| - 1) p$. -/
theorem integral_erGraph_degree {V : Type*} [Fintype V] (p : unitInterval) (v : V) :
    ∫ G : SimpleGraph V, (Nat.card (G.neighborSet v) : ℝ)
      ∂(ProbabilityTheory.erdosRenyiMeasure V p) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
  classical
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  have hmeas_int : MeasureTheory.AEStronglyMeasurable
      (fun G : SimpleGraph V ↦ (Nat.card (G.neighborSet v) : ℝ))
      ((ProbabilityTheory.bernoulliHomMeasure ι p).map (SimpleGraph.edgeBoolEquiv V)) :=
    (SimpleGraph.measurableSpace_simpleGraph_eq_top V ▸ measurable_from_top).aestronglyMeasurable
  have hmeas_eq : Measurable (SimpleGraph.edgeBoolEquiv V) :=
    (SimpleGraph.edgeBoolMeasurableEquiv V).measurable
  rw [ProbabilityTheory.erdosRenyiMeasure_def,
    MeasureTheory.integral_map hmeas_eq.aemeasurable hmeas_int]
  have hdeg_eq : ∀ ω : ι → Bool,
      (Nat.card ((SimpleGraph.edgeBoolEquiv V ω).neighborSet v) : ℝ) =
        ∑ u : V, if hvu : v = u then (0 : ℝ) else
          if ω ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu⟩ then (1 : ℝ) else 0 := fun ω ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [SimpleGraph.mem_neighborSet]
    by_cases hvu : v = u
    · subst hvu; simp [SimpleGraph.irrefl]
    · have hadj : (SimpleGraph.edgeBoolEquiv V ω).Adj v u ↔
          ω ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu⟩ = true := by
        simp [SimpleGraph.edgeBoolEquiv_adj, hvu]
      simp only [hadj, hvu, ↓reduceDIte]
  simp_rw [hdeg_eq]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
  have hsingle : ∀ u : V,
      (∫ ω : ι → Bool, (if hvu : v = u then (0 : ℝ) else
        if ω ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu⟩ then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.bernoulliHomMeasure ι p)) = if v = u then 0 else (p : ℝ) := fun u ↦ by
    by_cases hvu : v = u
    · simp [hvu]
    · simp only [hvu, ↓reduceDIte, ↓reduceIte]
      let e₀ : ι := ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu⟩
      have hmap : (ProbabilityTheory.bernoulliHomMeasure ι p).map (fun ω : ι → Bool ↦ ω e₀) =
          ProbabilityTheory.bernoulliMeasure true false p := by
        rw [ProbabilityTheory.bernoulliHomMeasure_def,
          ProbabilityTheory.map_eval_bernoulliProdMeasure]
      have hint_eq :
          (∫ ω : ι → Bool, (if ω e₀ then (1 : ℝ) else 0)
            ∂(ProbabilityTheory.bernoulliHomMeasure ι p)) =
            ∫ b : Bool, (if b then (1 : ℝ) else 0)
              ∂(ProbabilityTheory.bernoulliMeasure true false p) := by
        have h1 := MeasureTheory.integral_map
          (μ := ProbabilityTheory.bernoulliHomMeasure ι p)
          (φ := fun ω : ι → Bool ↦ ω e₀)
          (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
          (measurable_pi_apply e₀).aemeasurable
          (Measurable.of_discrete
            (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).aestronglyMeasurable
        rw [hmap] at h1
        exact h1.symm
      rw [hint_eq, ProbabilityTheory.integral_bernoulliMeasure]
      simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun u _ ↦ hsingle u]
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_eq_mul_right_iff]
  left
  have hset : (Finset.univ.filter fun u : V ↦ ¬ v = u) = Finset.univ.erase v := by
    ext u; simp [eq_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Unbounded logarithmic expected degree in Erdős–Rényi graphs $G(N, c \log N / N)$ (`0 < c`)
as $N \to \infty$ (`arXiv:2112.15486v1`, Subsection 3.1). -/
theorem tendsto_erExpectedDegree_log_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) * (c * Real.log (N : ℝ) / (N : ℝ)))
      Filter.atTop Filter.atTop := by
  have hbase : Filter.Tendsto (fun N : ℕ ↦ (c / 2) * Real.log (N : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos hc)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hbase
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have hcoef : c / 2 ≤ ((N : ℝ) - 1) * c / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    nlinarith
  calc (c / 2) * Real.log (N : ℝ)
      ≤ (((N : ℝ) - 1) * c / (N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hlog_nn
    _ = ((N : ℝ) - 1) * (c * Real.log (N : ℝ) / (N : ℝ)) := by ring

end CycleAndErdosRenyi

end Papers.arxiv_2112_15486
