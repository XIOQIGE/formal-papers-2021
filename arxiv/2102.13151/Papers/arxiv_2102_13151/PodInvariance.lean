module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2102_13151.Defs

import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Proper Orthogonal Decomposition, Invariant Subspaces, Path-Graph Example, and Assumptions

This module formalizes the Proper Orthogonal Decomposition (POD) reduction, invariant subspaces of
NIMFA, affine mode control, the $3$-node path graph example of Section 1, and the four standing
assumptions of Section 3 of Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering
for epidemics on networks: a geometric approach"* (`arXiv:2102.13151v1`), under standard Lean
axioms:

1. **Proper Orthogonal Decomposition (POD)**:
   - Agitation-mode subspace $\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ (`podSubspace`),
     projection coefficients $c_l = y_l^T v$ (`podCoeff`), linear reconstruction
     $\sum_{l=1}^m c_l y_l$ (`podRecon`), exact reconstruction on $\mathcal{V}$ for orthonormal
     modes (`podRecon_podCoeff_of_mem`), and reduced $m$-dimensional POD differential equations
     (`hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn`).
2. **Invariant subspaces and affine control**:
   - Subspace invariance under $f_{\mathrm{NIMFA}}$ (`IsNimfaInvariantSubspace`), orthogonal
     complement characterization (`isNimfaInvariantSubspace_iff_inner_orthogonal_eq_zero`),
     forward invariance along NIMFA trajectories (`mem_of_isNimfaInvariantSubspace`), converse
     tangent-vector criterion (`isNimfaInvariantSubspace_of_deriv_mem`), and invariance under
     affine control (`affineControlledNimfaField_mem_podSubspace`,
     `mem_podSubspace_of_affineControlledNimfa`).
3. **Three-node path graph example**:
   - Adjacency matrix `pathGraph3Adj`, orthonormal modes `pathGraph3Modes`, subspace membership
     $v_1 = v_3$, NIMFA invariance, exact reduced POD equations, and a counterexample witnessing
     the factor-$2$ arithmetic slip in the second displayed reduced equation of Example 1.
4. **Standing assumptions of Section 3**:
   - `NimfaAssumption1`, `NimfaAssumption2`, `NimfaAssumption3`, and `NimfaAssumption4`.

## Main declarations

* `Papers.«arxiv-2102.13151».podSubspace`, `Papers.«arxiv-2102.13151».podCoeff`,
  `Papers.«arxiv-2102.13151».podRecon`, `Papers.«arxiv-2102.13151».podRecon_podCoeff_of_mem`,
  `Papers.«arxiv-2102.13151».hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn`
* `Papers.«arxiv-2102.13151».IsNimfaInvariantSubspace`,
  `Papers.«arxiv-2102.13151».mem_of_isNimfaInvariantSubspace`,
  `Papers.«arxiv-2102.13151».isNimfaInvariantSubspace_of_deriv_mem`,
  `Papers.«arxiv-2102.13151».affineControlledNimfaField`,
  `Papers.«arxiv-2102.13151».mem_podSubspace_of_affineControlledNimfa`
* `Papers.«arxiv-2102.13151».pathGraph3Adj`, `Papers.«arxiv-2102.13151».pathGraph3Modes`,
  `Papers.«arxiv-2102.13151».isNimfaInvariantSubspace_pathGraph3Modes`,
  `Papers.«arxiv-2102.13151».inner_pathGraph3Modes_zero_homogeneousNimfaField`,
  `Papers.«arxiv-2102.13151».inner_pathGraph3Modes_one_homogeneousNimfaField`,
  `Papers.«arxiv-2102.13151».pathGraph3Modes_one_erratum_counterexample`
* `Papers.«arxiv-2102.13151».NimfaAssumption1`, `Papers.«arxiv-2102.13151».NimfaAssumption2`,
  `Papers.«arxiv-2102.13151».NimfaAssumption3`, `Papers.«arxiv-2102.13151».NimfaAssumption4`

## Source correspondence

* `\label{POD_exact}`, `\label{V_invariant_span}`, `\label{jknaergdrgergregerager}`,
  `\label{aergtgrtedgtasgtsrht}` (`main.tex:87-112`): `podSubspace`, `podCoeff`, `podRecon`,
  `podCoeff_podRecon`, `podRecon_podCoeff_of_mem`, `hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn`
* `\label{example:path_graph}`, `\label{ESFSERFascsdcv}`, `\label{eargawrfawefwef}`,
  `\label{yaetvfdvdf}` (`main.tex:114-157`): `pathGraph3Adj`, `pathGraph3Modes`,
  `orthonormal_pathGraph3Modes`, `mem_podSubspace_pathGraph3Modes_iff`,
  `isNimfaInvariantSubspace_pathGraph3Modes`,
  `inner_pathGraph3Modes_zero_homogeneousNimfaField`,
  `inner_pathGraph3Modes_one_homogeneousNimfaField`,
  `pathGraph3Modes_one_erratum_counterexample`
* `\label{problem:clustering}` (`main.tex:159-163`): `IsNimfaInvariantSubspace`,
  `isNimfaInvariantSubspace_iff_inner_orthogonal_eq_zero`, `mem_of_isNimfaInvariantSubspace`,
  `isNimfaInvariantSubspace_of_deriv_mem`
* `\label{kjnbaerfgergfreg}` (`main.tex:168-172`): `affineControlledNimfaField`,
  `affineControlledNimfaField_mem_podSubspace`, `mem_podSubspace_of_affineControlledNimfa`
* `\label{assumption:delta_v_in_V}` (`main.tex:295-298`): `NimfaAssumption1`,
  `nimfaAssumption1_of_const`
* `\label{assumption:v_positive}` (`main.tex:300-302`): `NimfaAssumption2`
* `\label{assumption:spreading_rates}` (`main.tex:305-307`): `NimfaAssumption3`
* `\label{assumption:matrix_B_symmetric}` (`main.tex:311-313`): `NimfaAssumption4`

## Formalization notes

* In `\label{example:path_graph}` (`main.tex:154`), the second reduced POD equation is displayed
  as $-\delta c_2(t) + 2\sqrt{2}\beta(1 - c_2(t))c_1(t)$; substituting
  $v_1 = v_3 = c_1 / \sqrt{2}$ into $\beta(1 - v_2)(v_1 + v_3)$ gives
  $\sqrt{2}\beta(1 - c_2(t))c_1(t)$ (`inner_pathGraph3Modes_one_homogeneousNimfaField`,
  `pathGraph3Modes_one_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Proper Orthogonal Decomposition (POD) -/

/-- The subspace $\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\} \subseteq \mathbb{R}^N$ spanned by
$m$ agitation mode vectors $y_1, \dots, y_m$. -/
def podSubspace {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range y)

theorem podSubspace_def {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N)) :
    podSubspace y = Submodule.span ℝ (Set.range y) := by
  rfl

/-- Each agitation mode $y_l$ belongs to $\mathrm{span}\{y_1, \dots, y_m\}$. -/
theorem mem_podSubspace_self {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N)) (l : Fin m) :
    y l ∈ podSubspace y := by
  rw [podSubspace_def]
  exact Submodule.subset_span ⟨l, rfl⟩

/-- The $l$-th POD projection coefficient $c_l = y_l^T v = \langle y_l, v \rangle$ of a viral state
vector $v \in \mathbb{R}^N$ onto the agitation mode $y_l$. -/
noncomputable def podCoeff {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) (l : Fin m) : ℝ :=
  ⟪y l, v⟫

theorem podCoeff_def {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) :
    podCoeff y v = fun l ↦ ⟪y l, v⟫ := by
  rfl

@[simp, grind =]
theorem podCoeff_apply {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) (l : Fin m) :
    podCoeff y v l = ⟪y l, v⟫ := by
  rfl

/-- The POD linear combination $\sum_{l=1}^m c_l y_l \in \mathbb{R}^N$ reconstructing a viral state
from mode weights $c_1, \dots, c_m$. -/
def podRecon {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (c : Fin m → ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∑ l : Fin m, c l • y l

theorem podRecon_def {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N)) (c : Fin m → ℝ) :
    podRecon y c = ∑ l : Fin m, c l • y l := by
  rfl

@[simp, grind =]
theorem podRecon_apply {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (c : Fin m → ℝ) (i : Fin N) :
    podRecon y c i = ∑ l : Fin m, c l * y l i := by
  rw [podRecon_def, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- Any POD reconstruction $\sum_{l=1}^m c_l y_l$ lies in $\mathcal{V} = \mathrm{span}\{y_l\}$. -/
theorem podRecon_mem_podSubspace {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (c : Fin m → ℝ) :
    podRecon y c ∈ podSubspace y := by
  rw [podRecon_def]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (mem_podSubspace_self y l)

/-- A vector $v \in \mathbb{R}^N$ belongs to $\mathrm{span}\{y_1, \dots, y_m\}$ if and only if it
is of the form $\sum_{l=1}^m c_l y_l$ for some coefficient tuple
$c : \mathrm{Fin}\, m \to \mathbb{R}$. -/
theorem mem_podSubspace_iff_exists_podRecon {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ podSubspace y ↔ ∃ c : Fin m → ℝ, podRecon y c = v := by
  rw [podSubspace_def]
  simpa only [podRecon_def] using (Submodule.mem_span_range_iff_exists_fun ℝ (v := y) (x := v))

/-- If the agitation modes $y_1, \dots, y_m$ are orthonormal, projecting the reconstruction
$\sum_{k=1}^m c_k y_k$ onto $y_l$ recovers $c_l$. -/
theorem podCoeff_podRecon {N m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin N)}
    (hy : Orthonormal ℝ y) (c : Fin m → ℝ) (l : Fin m) :
    podCoeff y (podRecon y c) l = c l := by
  simp only [podCoeff_apply, podRecon_def, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp hy]
  simp

/-- If the agitation modes $y_1, \dots, y_m$ are orthonormal, then every vector
$v \in \mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ is exactly reconstructed by its POD
expansion $v = \sum_{l=1}^m \langle y_l, v \rangle y_l$. -/
theorem podRecon_podCoeff_of_mem {N m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin N)}
    (hy : Orthonormal ℝ y) {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ podSubspace y) :
    podRecon y (podCoeff y v) = v := by
  obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon y v).mp hv
  congr 1
  ext l
  exact podCoeff_podRecon hy c l

/-- If $y_1, \dots, y_m$ are orthonormal and $v(t) \in \mathrm{span}\{y_1, \dots, y_m\}$ is a
solution of NIMFA on $s$, then the POD coefficients $c_l(t) = y_l^T v(t)$ satisfy the reduced
system of $m$ differential equations
$\frac{dc_l(t)}{dt} = y_l^T f_{\mathrm{NIMFA}}\left(\sum_{k=1}^m c_k(t) y_k\right)$ on $s$. -/
theorem hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn {N m : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y : Fin m → EuclideanSpace ℝ (Fin N)} (hy : Orthonormal ℝ y)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hsol : IsNimfaSolutionOn δ B v s) (hv : ∀ t ∈ s, v t ∈ podSubspace y)
    (l : Fin m) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ podCoeff y (v τ) l)
      ⟪y l, nimfaField δ B (podRecon y (fun k ↦ podCoeff y (v t) k))⟫ s t := by
  have hrecon : podRecon y (fun k ↦ podCoeff y (v t) k) = v t :=
    podRecon_podCoeff_of_mem hy (hv t ht)
  rw [hrecon]
  have heq : (fun τ ↦ podCoeff y (v τ) l) = fun τ ↦ ∑ i : Fin N, y l i * v τ i := by
    ext τ
    simp only [podCoeff_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, y l i * v τ i)
      (∑ i : Fin N, y l i * nimfaField δ B (v t) i) s t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    have hvi : HasDerivWithinAt (fun τ ↦ v τ i) (nimfaField δ B (v t) i) s t := by
      change HasDerivWithinAt (EuclideanSpace.proj i ∘ v)
        (EuclideanSpace.proj i (nimfaField δ B (v t))) s t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t
        ((isNimfaSolutionOn_iff δ B v s).mp hsol t ht)
    exact hvi.const_mul (y l i)
  rw [heq]
  refine hd.congr_deriv ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Invariant subspaces of NIMFA and affine control -/

/-- A subspace $\mathcal{V} \subseteq \mathbb{R}^N$ is an invariant subspace of the NIMFA vector
field if $f_{\mathrm{NIMFA}}(v) \in \mathcal{V}$ for every $v \in \mathcal{V}$. -/
def IsNimfaInvariantSubspace {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ v ∈ V, nimfaField δ B v ∈ V

theorem isNimfaInvariantSubspace_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    IsNimfaInvariantSubspace δ B V = ∀ v ∈ V, nimfaField δ B v ∈ V := by
  rfl

@[simp, grind =]
theorem isNimfaInvariantSubspace_iff {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    IsNimfaInvariantSubspace δ B V ↔ ∀ v ∈ V, nimfaField δ B v ∈ V := by
  rfl

/-- The full Euclidean space $\mathbb{R}^N$ is always invariant under NIMFA. -/
theorem isNimfaInvariantSubspace_top {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    IsNimfaInvariantSubspace δ B ⊤ := by
  rw [isNimfaInvariantSubspace_iff]
  exact fun _ _ ↦ Submodule.mem_top

/-- A subspace $\mathcal{V} \subseteq \mathbb{R}^N$ is invariant under the NIMFA vector field if
and only if $w^T f_{\mathrm{NIMFA}}(v) = 0$ for every $v \in \mathcal{V}$ and every
$w \in \mathcal{V}^\perp$. -/
theorem isNimfaInvariantSubspace_iff_inner_orthogonal_eq_zero {N : ℕ}
    (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    IsNimfaInvariantSubspace δ B V ↔
      ∀ v ∈ V, ∀ w ∈ Vᗮ, ⟪w, nimfaField δ B v⟫ = 0 := by
  rw [isNimfaInvariantSubspace_iff]
  refine ⟨fun hinv v hv w hw ↦ (Submodule.mem_orthogonal' V w).mp hw _ (hinv v hv), fun h v hv ↦ ?_⟩
  rw [← Submodule.orthogonal_orthogonal V]
  exact (Submodule.mem_orthogonal' Vᗮ (nimfaField δ B v)).mpr fun w hw ↦ by
    rw [real_inner_comm]
    exact h v hv w hw

private theorem mem_of_nimfa_add_mem {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hinv : IsNimfaInvariantSubspace δ B V)
    {p : ℝ → EuclideanSpace ℝ (Fin N)} (hp : ∀ t, p t ∈ V)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hva : v a ∈ V)
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t) + p t) t) :
    ∀ t ∈ Icc a b, v t ∈ V := by
  let P : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := V.starProjection
  let Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - P
  have hQ_eq (x : EuclideanSpace ℝ (Fin N)) : Q x = x - P x := rfl
  have hQ_zero_iff (x : EuclideanSpace ℝ (Fin N)) : Q x = 0 ↔ x ∈ V := by
    rw [hQ_eq, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let R : ℝ := max R₀ 0 * (1 + ‖P‖)
  have hR_nonneg : 0 ≤ R := by positivity
  have hv_le_R (t : ℝ) (ht : t ∈ Icc a b) : ‖v t‖ ≤ R := by
    calc ‖v t‖ ≤ R₀ := hR₀ t ht
      _ ≤ max R₀ 0 := le_max_left _ _
      _ = max R₀ 0 * 1 := (mul_one _).symm
      _ ≤ max R₀ 0 * (1 + ‖P‖) := by gcongr; linarith [norm_nonneg P]
  have hPv_le_R (t : ℝ) (ht : t ∈ Icc a b) : ‖P (v t)‖ ≤ R := by
    calc ‖P (v t)‖ ≤ ‖P‖ * ‖v t‖ := P.le_opNorm (v t)
      _ ≤ ‖P‖ * max R₀ 0 := by gcongr; exact (hR₀ t ht).trans (le_max_left _ _)
      _ ≤ (1 + ‖P‖) * max R₀ 0 := by gcongr; linarith
      _ = R := by ring
  let B_CLM := B.toEuclideanLin.toContinuousLinearMap
  let S_CLM := (curingMatrix δ).toEuclideanLin.toContinuousLinearMap
  let L : ℝ := ‖B_CLM‖ + ‖S_CLM‖ + 2 * R * ‖B_CLM‖
  have hQv_bound (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖Q (nimfaField δ B (v t) + p t)‖ ≤ (‖Q‖ * L) * ‖Q (v t)‖ + 0 := by
    have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hP_mem : P (v t) ∈ V := Submodule.starProjection_apply_mem V (v t)
    have hQ_P : Q (nimfaField δ B (P (v t))) = 0 :=
      (hQ_zero_iff _).mpr ((isNimfaInvariantSubspace_iff δ B V).mp hinv (P (v t)) hP_mem)
    have hQ_p : Q (p t) = 0 := (hQ_zero_iff _).mpr (hp t)
    have hsub : Q (nimfaField δ B (v t) + p t) =
        Q (nimfaField δ B (v t) - nimfaField δ B (P (v t))) := by
      rw [map_add, hQ_p, add_zero, map_sub, hQ_P, sub_zero]
    rw [hsub, add_zero]
    calc ‖Q (nimfaField δ B (v t) - nimfaField δ B (P (v t)))‖
      _ ≤ ‖Q‖ * ‖nimfaField δ B (v t) - nimfaField δ B (P (v t))‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (L * ‖v t - P (v t)‖) := by
          gcongr
          exact norm_nimfaField_sub_le δ B hR_nonneg (hv_le_R t ht_Icc) (hPv_le_R t ht_Icc)
      _ = (‖Q‖ * L) * ‖Q (v t)‖ := by rw [← hQ_eq (v t), mul_assoc]
  have hQa : ‖Q (v a)‖ ≤ 0 := by
    rw [(hQ_zero_iff (v a)).mpr hva, norm_zero]
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun t ↦ Q (v t)) (f' := fun t ↦ Q (nimfaField δ B (v t) + p t))
    (a := a) (b := b) (t₀ := a) (δ := 0) (K := ‖Q‖ * L) (ε := 0)
    ⟨le_rfl, hab⟩ (Q.continuous.comp_continuousOn hv_cont)
    (fun t ht ↦ Q.hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht))
    hQa hQv_bound
  intro t ht
  rw [← hQ_zero_iff (v t), ← norm_le_zero_iff]
  simpa only [gronwallBound_ε0_δ0] using hgron t ht

/-- Forward invariance of an invariant subspace $\mathcal{V}$ along NIMFA trajectories:
if $\mathcal{V}$ is invariant under $f_{\mathrm{NIMFA}}$, $v : [a, b] \to \mathbb{R}^N$ is
continuous on $[a, b]$ ($a \le b$), $v(a) \in \mathcal{V}$, and
$\frac{dv(t)}{dt} = f_{\mathrm{NIMFA}}(v(t))$ on $(a, b)$, then $v(t) \in \mathcal{V}$ for all
$t \in [a, b]$. -/
theorem mem_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hinv : IsNimfaInvariantSubspace δ B V)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hva : v a ∈ V)
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t)) t) :
    ∀ t ∈ Icc a b, v t ∈ V :=
  mem_of_nimfa_add_mem hinv (fun _ ↦ V.zero_mem) hab hv_cont hva fun t ht ↦ by
    simpa only [add_zero] using hv_deriv t ht

/-- Forward invariance of an invariant subspace $\mathcal{V}$ along NIMFA trajectories on
$[a, \infty)$: if $\mathcal{V}$ is NIMFA-invariant, $v$ solves NIMFA on $[a, \infty)$, and
$v(a) \in \mathcal{V}$, then $v(t) \in \mathcal{V}$ for all $t \ge a$. -/
theorem mem_Ici_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hinv : IsNimfaInvariantSubspace δ B V) {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hva : v a ∈ V) (hv_sol : IsNimfaSolutionOn δ B v (Ici a)) :
    ∀ t ∈ Ici a, v t ∈ V := fun t (ht : a ≤ t) ↦
  mem_of_isNimfaInvariantSubspace hinv ht (hv_sol.continuousOn.mono Icc_subset_Ici_self) hva
    (fun _ hs ↦ hv_sol.hasDerivAt_Ioi hs.1) t ⟨ht, le_rfl⟩

/-- Converse characterization of NIMFA subspace invariance: if from every initial state
$v_0 \in \mathcal{V}$ there exists a curve $v : \mathbb{R} \to \mathbb{R}^N$ with $v(0) = v_0$,
$\frac{dv}{dt}(0) = f_{\mathrm{NIMFA}}(v_0)$, and $v(t) \in \mathcal{V}$ for all $t \in [0, 1]$,
then $\mathcal{V}$ is an invariant subspace of $f_{\mathrm{NIMFA}}$. -/
theorem isNimfaInvariantSubspace_of_deriv_mem {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h : ∀ v₀ ∈ V, ∃ v : ℝ → EuclideanSpace ℝ (Fin N),
      v 0 = v₀ ∧ HasDerivAt v (nimfaField δ B v₀) 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ V) :
    IsNimfaInvariantSubspace δ B V := by
  rw [isNimfaInvariantSubspace_iff]
  let Q : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - V.starProjection
  have hQ_zero_iff (x : EuclideanSpace ℝ (Fin N)) : Q x = 0 ↔ x ∈ V := by
    change x - V.starProjection x = 0 ↔ x ∈ V
    rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  intro v₀ hv₀
  obtain ⟨v, hv0, hderiv, hmem⟩ := h v₀ hv₀
  rw [← hQ_zero_iff]
  have hd1 : HasDerivWithinAt (fun t ↦ Q (v t)) (Q (nimfaField δ B v₀)) (Icc 0 1) 0 :=
    (Q.hasFDerivAt.comp_hasDerivAt 0 hderiv).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun t ↦ Q (v t)) 0 (Icc 0 1) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin N))).congr
      (fun t ht ↦ (hQ_zero_iff (v t)).mpr (hmem t ht)) ?_
    exact (hQ_zero_iff (v 0)).mpr (hv0 ▸ hv₀)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)

/-- The affine-controlled NIMFA vector field
$f_{\mathrm{NIMFA}}(v) + \sum_{l=1}^m g_l(t) y_l$ on $\mathbb{R}^N$. -/
noncomputable def affineControlledNimfaField {N m : ℕ} (δ : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin N))
    (g : Fin m → ℝ → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  nimfaField δ B v + ∑ l : Fin m, g l t • y l

theorem affineControlledNimfaField_def {N m : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin N)) (g : Fin m → ℝ → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    affineControlledNimfaField δ B y g t v = nimfaField δ B v + ∑ l : Fin m, g l t • y l := by
  rfl

@[simp, grind =]
theorem affineControlledNimfaField_apply {N m : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin N)) (g : Fin m → ℝ → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    affineControlledNimfaField δ B y g t v i =
      nimfaField δ B v i + ∑ l : Fin m, g l t * y l i := by
  rw [affineControlledNimfaField_def, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- If $\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ is an invariant subspace of NIMFA, then
$\mathcal{V}$ is also invariant under the affine-controlled NIMFA vector field
$f_{\mathrm{NIMFA}}(v) + \sum_{l=1}^m g_l(t) y_l$. -/
theorem affineControlledNimfaField_mem_podSubspace {N m : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y : Fin m → EuclideanSpace ℝ (Fin N)} (g : Fin m → ℝ → ℝ) (t : ℝ)
    (hinv : IsNimfaInvariantSubspace δ B (podSubspace y))
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ podSubspace y) :
    affineControlledNimfaField δ B y g t v ∈ podSubspace y := by
  rw [affineControlledNimfaField_def, ← podRecon_def y (fun l ↦ g l t)]
  exact Submodule.add_mem _ ((isNimfaInvariantSubspace_iff δ B _).mp hinv v hv)
    (podRecon_mem_podSubspace y (fun l ↦ g l t))

/-- Forward invariance of $\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ along affine-controlled
NIMFA trajectories: if $\mathcal{V}$ is NIMFA-invariant, $v : [a, b] \to \mathbb{R}^N$ is
continuous on $[a, b]$ ($a \le b$), $v(a) \in \mathcal{V}$, and
$\frac{dv(t)}{dt} = f_{\mathrm{NIMFA}}(v(t)) + \sum_{l=1}^m g_l(t) y_l$ on $(a, b)$, then
$v(t) \in \mathcal{V}$ for all $t \in [a, b]$. -/
theorem mem_podSubspace_of_affineControlledNimfa {N m : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y : Fin m → EuclideanSpace ℝ (Fin N)} {g : Fin m → ℝ → ℝ}
    (hinv : IsNimfaInvariantSubspace δ B (podSubspace y))
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hva : v a ∈ podSubspace y)
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (affineControlledNimfaField δ B y g t (v t)) t) :
    ∀ t ∈ Icc a b, v t ∈ podSubspace y :=
  mem_of_nimfa_add_mem hinv
    (fun _ ↦ Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (mem_podSubspace_self y l))
    hab hv_cont hva hv_deriv

/-- Forward invariance of $\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ along affine-controlled
NIMFA trajectories on $[a, \infty)$. -/
theorem mem_podSubspace_of_affineControlledNimfa_Ici {N m : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y : Fin m → EuclideanSpace ℝ (Fin N)} {g : Fin m → ℝ → ℝ}
    (hinv : IsNimfaInvariantSubspace δ B (podSubspace y))
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv_cont : ContinuousOn v (Ici a)) (hva : v a ∈ podSubspace y)
    (hv_deriv : ∀ t ∈ Ioi a, HasDerivAt v (affineControlledNimfaField δ B y g t (v t)) t) :
    ∀ t ∈ Ici a, v t ∈ podSubspace y := fun t (ht : a ≤ t) ↦
  mem_podSubspace_of_affineControlledNimfa hinv ht (hv_cont.mono Icc_subset_Ici_self) hva
    (fun s hs ↦ hv_deriv s hs.1) t ⟨ht, le_rfl⟩

/-! ### Three-node path graph POD reduction -/

/-- The adjacency matrix of the $3$-node path graph $1 - 2 - 3$. -/
def pathGraph3Adj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

theorem pathGraph3Adj_def :
    pathGraph3Adj = Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] := by
  rfl

/-- The two agitation modes $y_1 = \frac{1}{\sqrt{2}}(1, 0, 1)^T$ and $y_2 = (0, 1, 0)^T$ for the
$3$-node path graph. -/
noncomputable def pathGraph3Modes : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(1 : ℝ) / Real.sqrt 2, 0, 1 / Real.sqrt 2],
    WithLp.toLp 2 ![0, 1, 0]]

theorem pathGraph3Modes_def :
    pathGraph3Modes =
      ![WithLp.toLp 2 ![(1 : ℝ) / Real.sqrt 2, 0, 1 / Real.sqrt 2],
        WithLp.toLp 2 ![0, 1, 0]] := by
  rfl

@[simp, grind =]
theorem pathGraph3Modes_zero :
    pathGraph3Modes 0 = WithLp.toLp 2 ![(1 : ℝ) / Real.sqrt 2, 0, 1 / Real.sqrt 2] := by
  rfl

@[simp, grind =]
theorem pathGraph3Modes_one :
    pathGraph3Modes 1 = WithLp.toLp 2 ![0, 1, 0] := by
  rfl

/-- The two agitation modes $y_1, y_2$ of the $3$-node path graph are orthonormal. -/
theorem orthonormal_pathGraph3Modes : Orthonormal ℝ pathGraph3Modes := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_three, Fin.isValue, pathGraph3Modes_zero, pathGraph3Modes_one,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.zero_eta,
      Fin.mk_one, zero_ne_one, one_ne_zero]
  · field_simp
    linarith
  · ring
  · ring
  · ring

/-- The subspace $\mathcal{V} = \mathrm{span}\{y_1, y_2\} \subseteq \mathbb{R}^3$ consists
precisely of viral state vectors $v = (v_1, v_2, v_3)^T$ satisfying $v_1 = v_3$. -/
theorem mem_podSubspace_pathGraph3Modes_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ podSubspace pathGraph3Modes ↔ v 0 = v 2 := by
  rw [mem_podSubspace_iff_exists_podRecon]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  constructor
  · rintro ⟨c, rfl⟩
    simp [podRecon_apply, Fin.sum_univ_two]
  · intro hv
    refine ⟨![Real.sqrt 2 * v 0, v 1], ?_⟩
    ext i
    fin_cases i <;>
      simp only [podRecon_apply, Fin.sum_univ_two, Fin.isValue, pathGraph3Modes_zero,
        pathGraph3Modes_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ← hv]
    · field_simp
      ring
    · ring
    · field_simp
      ring

/-- The subspace $\mathcal{V} = \mathrm{span}\{y_1, y_2\}$ is an invariant subspace of homogeneous
NIMFA on the $3$-node path graph for all parameters $\delta, \beta \in \mathbb{R}$. -/
theorem isNimfaInvariantSubspace_pathGraph3Modes (δ β : ℝ) :
    IsNimfaInvariantSubspace (fun _ ↦ δ) (β • pathGraph3Adj) (podSubspace pathGraph3Modes) := by
  rw [isNimfaInvariantSubspace_iff]
  intro v hv
  rw [mem_podSubspace_pathGraph3Modes_iff] at hv ⊢
  simp [pathGraph3Adj_def, Fin.sum_univ_three, hv]

/-- First reduced POD differential equation on the $3$-node path graph:
$y_1^T f_{\mathrm{NIMFA}}(c_1 y_1 + c_2 y_2) =
-\delta c_1 + \sqrt{2}\beta \left(1 - \frac{1}{\sqrt{2}} c_1\right) c_2$. -/
theorem inner_pathGraph3Modes_zero_homogeneousNimfaField (δ β c₁ c₂ : ℝ) :
    ⟪pathGraph3Modes 0,
      homogeneousNimfaField δ β pathGraph3Adj (c₁ • pathGraph3Modes 0 + c₂ • pathGraph3Modes 1)⟫ =
      -δ * c₁ + Real.sqrt 2 * β * (1 - (1 / Real.sqrt 2) * c₁) * c₂ := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsqrt
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.isValue, pathGraph3Modes_zero, pathGraph3Modes_one, homogeneousNimfaField_apply,
    pathGraph3Adj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  simp only [hsqrt, hsqrt3]
  ring

/-- Second reduced POD differential equation on the $3$-node path graph:
$y_2^T f_{\mathrm{NIMFA}}(c_1 y_1 + c_2 y_2) =
-\delta c_2 + \sqrt{2}\beta (1 - c_2) c_1$. -/
theorem inner_pathGraph3Modes_one_homogeneousNimfaField (δ β c₁ c₂ : ℝ) :
    ⟪pathGraph3Modes 1,
      homogeneousNimfaField δ β pathGraph3Adj (c₁ • pathGraph3Modes 0 + c₂ • pathGraph3Modes 1)⟫ =
      -δ * c₂ + Real.sqrt 2 * β * (1 - c₂) * c₁ := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.isValue, pathGraph3Modes_zero, pathGraph3Modes_one, homogeneousNimfaField_apply,
    pathGraph3Adj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  simp only [hsqrt]
  linear_combination -δ * c₂ * hsqrt

/-- Counterexample to the displayed factor $2\sqrt{2}$ in the second reduced POD equation of
the $3$-node path graph example: at $\delta = 1 > 0$, $\beta = 1 > 0$, and physical viral state
$v = (1/2, 0, 1/2)^T = (1/\sqrt{2}) y_1 + 0 y_2 \in [0, 1]^3 \cap \mathcal{V}$, the true mode
derivative equals $1$, whereas $-\delta c_2 + 2\sqrt{2}\beta(1 - c_2)c_1 = 2 \ne 1$. -/
theorem pathGraph3Modes_one_erratum_counterexample :
    ∃ (δ β c₁ c₂ : ℝ), 0 < δ ∧ 0 < β ∧
      (∀ i : Fin 3, (c₁ • pathGraph3Modes 0 + c₂ • pathGraph3Modes 1) i ∈ Icc (0 : ℝ) 1) ∧
      ⟪pathGraph3Modes 1,
        homogeneousNimfaField δ β pathGraph3Adj
          (c₁ • pathGraph3Modes 0 + c₂ • pathGraph3Modes 1)⟫ ≠
        -δ * c₂ + 2 * Real.sqrt 2 * β * (1 - c₂) * c₁ := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hprod : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    field_simp
    exact (Real.sq_sqrt zero_le_two).symm
  refine ⟨1, 1, 1 / Real.sqrt 2, 0, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, pathGraph3Modes_zero, pathGraph3Modes_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  · rw [inner_pathGraph3Modes_one_homogeneousNimfaField]
    intro heq
    have h1 : Real.sqrt 2 * 1 * (1 - 0) * (1 / Real.sqrt 2) = 1 := by field_simp; ring
    have h2 : 2 * Real.sqrt 2 * 1 * (1 - 0) * (1 / Real.sqrt 2) = 2 := by field_simp; ring
    linarith

/-- Exact POD trajectory reduction on the $3$-node path graph (`main.tex:129-156`): if
$v : [a, \infty) \to \mathbb{R}^3$ solves homogeneous NIMFA on `pathGraph3Adj` with
$v_0(a) = v_2(a)$, then for all $t \ge a$:
1. $v_0(t) = v_2(t)$ and $v(t) \in \mathrm{span}\{y_1, y_2\}$;
2. $v(t) = c_1(t) y_1 + c_2(t) y_2$ where $c_l(t) = \langle y_l, v(t) \rangle$;
3. $(c_1, c_2)$ solves the $2$-dimensional reduced POD equations on $[a, \infty)$. -/
theorem pathGraph3_trajectory_reduction (δ β : ℝ) {v : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hva : v a 0 = v a 2)
    (hv_sol : IsNimfaSolutionOn (fun _ ↦ δ) (β • pathGraph3Adj) v (Ici a)) :
    let c₁ : ℝ → ℝ := fun t ↦ podCoeff pathGraph3Modes (v t) 0
    let c₂ : ℝ → ℝ := fun t ↦ podCoeff pathGraph3Modes (v t) 1
    (∀ t ∈ Ici a, v t 0 = v t 2 ∧ v t ∈ podSubspace pathGraph3Modes) ∧
      (∀ t ∈ Ici a, v t = c₁ t • pathGraph3Modes 0 + c₂ t • pathGraph3Modes 1) ∧
      (∀ t ∈ Ici a,
        HasDerivWithinAt c₁
          (-δ * c₁ t + Real.sqrt 2 * β * (1 - (1 / Real.sqrt 2) * c₁ t) * c₂ t)
          (Ici a) t ∧
        HasDerivWithinAt c₂ (-δ * c₂ t + Real.sqrt 2 * β * (1 - c₂ t) * c₁ t) (Ici a) t) := by
  intro c₁ c₂
  have hmem : ∀ t ∈ Ici a, v t ∈ podSubspace pathGraph3Modes :=
    mem_Ici_of_isNimfaInvariantSubspace (isNimfaInvariantSubspace_pathGraph3Modes δ β)
      ((mem_podSubspace_pathGraph3Modes_iff (v a)).mpr hva) hv_sol
  have hrecon : ∀ t ∈ Ici a, v t = c₁ t • pathGraph3Modes 0 + c₂ t • pathGraph3Modes 1 := by
    intro t ht
    have h := (podRecon_podCoeff_of_mem orthonormal_pathGraph3Modes (hmem t ht)).symm
    simpa only [podRecon_def, Fin.sum_univ_two, c₁, c₂] using h
  refine ⟨fun t ht ↦ ⟨(mem_podSubspace_pathGraph3Modes_iff (v t)).mp (hmem t ht), hmem t ht⟩,
    hrecon, fun t ht ↦ ?_⟩
  have hrecon_coe :
      podRecon pathGraph3Modes (fun k ↦ podCoeff pathGraph3Modes (v t) k) =
        c₁ t • pathGraph3Modes 0 + c₂ t • pathGraph3Modes 1 := by
    simp [podRecon_def, Fin.sum_univ_two, c₁, c₂]
  have hd0 := hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn
    orthonormal_pathGraph3Modes hv_sol hmem 0 ht
  have hd1 := hasDerivWithinAt_podCoeff_of_isNimfaSolutionOn
    orthonormal_pathGraph3Modes hv_sol hmem 1 ht
  rw [hrecon_coe, ← homogeneousNimfaField_def,
    inner_pathGraph3Modes_zero_homogeneousNimfaField] at hd0
  rw [hrecon_coe, ← homogeneousNimfaField_def,
    inner_pathGraph3Modes_one_homogeneousNimfaField] at hd1
  exact ⟨hd0, hd1⟩

/-! ### Standing assumptions for exact clustering -/

/-- Invariance of the viral state subspace $\mathcal{V} \subseteq \mathbb{R}^N$ under the diagonal
curing rate matrix $S = \mathrm{diag}(\delta_1, \dots, \delta_N)$: $S v \in \mathcal{V}$ for all
$v \in \mathcal{V}$. -/
def NimfaAssumption1 {N : ℕ} (δ : Fin N → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ v ∈ V, (curingMatrix δ).toEuclideanLin v ∈ V

theorem nimfaAssumption1_def {N : ℕ} (δ : Fin N → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    NimfaAssumption1 δ V = ∀ v ∈ V, (curingMatrix δ).toEuclideanLin v ∈ V := by
  rfl

@[simp, grind =]
theorem nimfaAssumption1_iff {N : ℕ} (δ : Fin N → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    NimfaAssumption1 δ V ↔ ∀ v ∈ V, (curingMatrix δ).toEuclideanLin v ∈ V := by
  rfl

/-- Homogeneous curing rates $\delta_i = c$ automatically satisfy `NimfaAssumption1` for every
subspace $\mathcal{V} \subseteq \mathbb{R}^N$. -/
theorem nimfaAssumption1_of_const {N : ℕ} (c : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    NimfaAssumption1 (fun _ ↦ c) V := by
  rw [nimfaAssumption1_iff]
  intro v hv
  have hsmul : (curingMatrix (fun _ : Fin N ↦ c)).toEuclideanLin v = c • v := by
    ext i
    rw [toEuclideanLin_curingMatrix_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hsmul]
  exact V.smul_mem c hv

/-- Existence of a strictly positive viral state vector $v \in \mathcal{V}$ with $v_i > 0$ for all
nodes $i = 1, \dots, N$. -/
def NimfaAssumption2 {N : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ v ∈ V, ∀ i : Fin N, 0 < v i

theorem nimfaAssumption2_def {N : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    NimfaAssumption2 V = ∃ v ∈ V, ∀ i : Fin N, 0 < v i := by
  rfl

@[simp, grind =]
theorem nimfaAssumption2_iff {N : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    NimfaAssumption2 V ↔ ∃ v ∈ V, ∀ i : Fin N, 0 < v i := by
  rfl

/-- Strict positivity of curing rates ($\delta_i > 0$) and nonnegativity of infection rates
($\beta_{ij} \ge 0$) across all nodes. -/
def NimfaAssumption3 {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i : Fin N, 0 < δ i) ∧ (∀ i j : Fin N, 0 ≤ B i j)

theorem nimfaAssumption3_def {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    NimfaAssumption3 δ B = ((∀ i : Fin N, 0 < δ i) ∧ (∀ i j : Fin N, 0 ≤ B i j)) := by
  rfl

@[simp, grind =]
theorem nimfaAssumption3_iff {N : ℕ} (δ : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    NimfaAssumption3 δ B ↔ (∀ i : Fin N, 0 < δ i) ∧ (∀ i j : Fin N, 0 ≤ B i j) := by
  rfl

/-- Symmetry and irreducibility of the infection rate matrix $B$. -/
def NimfaAssumption4 {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  B.IsSymm ∧ B.IsIrreducible

theorem nimfaAssumption4_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    NimfaAssumption4 B = (B.IsSymm ∧ B.IsIrreducible) := by
  rfl

@[simp, grind =]
theorem nimfaAssumption4_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    NimfaAssumption4 B ↔ B.IsSymm ∧ B.IsIrreducible := by
  rfl

end Papers.arxiv_2102_13151
