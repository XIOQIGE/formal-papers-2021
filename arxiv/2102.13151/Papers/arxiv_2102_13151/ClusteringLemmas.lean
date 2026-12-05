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

public import Papers.arxiv_2102_13151.SpectralInvariance

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Clustering Lemmas (Lemmas 3–5) and Appendix C Example

This module formalizes Lemmas 3, 4, and 5 and the Appendix C coordinate-dependence example from
Section 3 and Appendix C of Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering
for epidemics on networks: a geometric approach"* (`arXiv:2102.13151v1`), under standard Lean
axioms:

1. **Diagonal-product invariance (Lemma 3) and opposite-eigenvalue counterexample**:
   `HasNoOppositeNonzeroEigenvalues` (automatic for $\dim \mathcal{V}_{\neq 0} \le 1$ or
   $B \succeq 0$), unconditional orthogonality $\langle z, \mathrm{diag}(w) v \rangle = 0$ for
   $z \in \mathcal{V}_0$, full Lemma 3, and a $4$-node bipartite counterexample ($\pm 2$).
2. **Coordinate dependency on $\mathcal{V}^\perp$ (Lemma 4) and Appendix C example**:
   Linearly independent row selection, general and prefix coordinate recovery, and the
   $N = 5, m = 3$ Appendix C example (`appendixCExample5Modes`).
3. **Vanishing-node emptiness (Lemma 5)**:
   Support-indicator form (`invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem`) and
   unconditional emptiness $\mathcal{N}_{m_1 + 1} = \emptyset$ under Assumptions 1–4 and
   `IsNimfaInvariantSubspace` alone (`invariantNonzeroVanishingNodes_eq_empty`).

## Main declarations

* `Papers.«arxiv-2102.13151».HasNoOppositeNonzeroEigenvalues`,
  `Papers.«arxiv-2102.13151».inner_invariantZeroSubspace_diagVecMul_eq_zero`,
  `Papers.«arxiv-2102.13151».diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace`,
  `Papers.«arxiv-2102.13151».lemma3_oppositeEigenvalues_counterexample`
* `Papers.«arxiv-2102.13151».exists_fin_inj_linearIndependent_rows`,
  `Papers.«arxiv-2102.13151».exists_coord_linear_eq_of_linearIndependent_rows`,
  `Papers.«arxiv-2102.13151».orthogonal_tail_eq_sum_head_of_linearIndependent`,
  `Papers.«arxiv-2102.13151».appendixCExample5Modes`,
  `Papers.«arxiv-2102.13151».appendixCExample5_orthogonal_coords`
* `Papers.«arxiv-2102.13151».invariantNonzeroVanishingNodes`,
  `Papers.«arxiv-2102.13151».invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem`,
  `Papers.«arxiv-2102.13151».invariantNonzeroVanishingNodes_eq_empty`

## Source correspondence

* `\label{lemma:w_v_orth}` (`main.tex:1237-1344`): `HasNoOppositeNonzeroEigenvalues`,
  `inner_invariantZeroSubspace_diagVecMul_eq_zero`,
  `diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace`,
  `lemma3_oppositeEigenvalues_counterexample`
* `\label{lemma:w_last_entries_from_first_entries}` (`main.tex:1384-1477`), Appendix C
  (`main.tex:1497-1521`): `exists_fin_inj_linearIndependent_rows`,
  `exists_coord_linear_eq_of_linearIndependent_rows`,
  `orthogonal_tail_eq_sum_head_of_linearIndependent`, `appendixCExample5Modes`,
  `appendixCExample5_orthogonal_coords`
* `\label{lemma:N_m1plus1_empty}` (`main.tex:1532-1606`): `invariantNonzeroVanishingNodes`,
  `invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem`,
  `invariantNonzeroVanishingNodes_eq_empty`

## Formalization notes

* In `\label{lemma:w_v_orth}` (`main.tex:1271-1280`), vanishing of the quadratic form
  $z^T \Lambda_1 E_{\mathcal{V}}^T \mathrm{diag}(w) E_{\mathcal{V}} z$ only forces the
  symmetric part of $\Lambda_1 E_{\mathcal{V}}^T \mathrm{diag}(w) E_{\mathcal{V}}$ to vanish,
  i.e., $(\lambda_{\phi(k)} + \lambda_{\phi(l)}) \langle x_{\phi(k)}, \mathrm{diag}(w)
  x_{\phi(l)} \rangle = 0$. Lemma 3 fails when $B|_{\mathcal{V}}$ has opposite nonzero eigenvalues
  (`lemma3_oppositeEigenvalues_counterexample`), and holds faithfully under
  `HasNoOppositeNonzeroEigenvalues` (`diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace`).
* In `\label{lemma:w_last_entries_from_first_entries}` (`main.tex:1385`) and the Appendix C
  example (`main.tex:1498`), the $m$ coefficient vectors are indexed as
  $\chi_{N-m}, \dots, \chi_N$ instead of $\chi_{N-m+1}, \dots, \chi_N$, and the example omits
  the zero vector $\chi_3 = (0, 0)^T$ (`appendixCExample5_orthogonal_coords`).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Lemma 3: Diagonal-product invariance and opposite-eigenvalue counterexample -/

/-- The subspace $\mathcal{V}_{\neq 0}$ has no pair of opposite nonzero eigenvalues of $B$:
for any nonzero eigenvectors $u_1, u_2 \in \mathcal{V}_{\neq 0}$ of $B$ with eigenvalues
$\mu_1, \mu_2$, we have $\mu_1 + \mu_2 \ne 0$. -/
def HasNoOppositeNonzeroEigenvalues {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ ⦃μ₁ μ₂ : ℝ⦄ ⦃u₁ u₂ : EuclideanSpace ℝ (Fin N)⦄,
    u₁ ∈ invariantNonzeroSubspace B V → u₁ ≠ 0 → B.toEuclideanLin u₁ = μ₁ • u₁ →
    u₂ ∈ invariantNonzeroSubspace B V → u₂ ≠ 0 → B.toEuclideanLin u₂ = μ₂ • u₂ →
    μ₁ + μ₂ ≠ 0

theorem hasNoOppositeNonzeroEigenvalues_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : HasNoOppositeNonzeroEigenvalues B V =
      ∀ ⦃μ₁ μ₂ : ℝ⦄ ⦃u₁ u₂ : EuclideanSpace ℝ (Fin N)⦄,
        u₁ ∈ invariantNonzeroSubspace B V → u₁ ≠ 0 → B.toEuclideanLin u₁ = μ₁ • u₁ →
        u₂ ∈ invariantNonzeroSubspace B V → u₂ ≠ 0 → B.toEuclideanLin u₂ = μ₂ • u₂ →
        μ₁ + μ₂ ≠ 0 := by rfl

@[simp, grind =]
theorem hasNoOppositeNonzeroEigenvalues_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : HasNoOppositeNonzeroEigenvalues B V ↔
      ∀ ⦃μ₁ μ₂ : ℝ⦄ ⦃u₁ u₂ : EuclideanSpace ℝ (Fin N)⦄,
        u₁ ∈ invariantNonzeroSubspace B V → u₁ ≠ 0 → B.toEuclideanLin u₁ = μ₁ • u₁ →
        u₂ ∈ invariantNonzeroSubspace B V → u₂ ≠ 0 → B.toEuclideanLin u₂ = μ₂ • u₂ →
        μ₁ + μ₂ ≠ 0 := by rfl

/-- Whenever $\dim \mathcal{V}_{\neq 0} \le 1$, any two nonzero eigenvectors in
$\mathcal{V}_{\neq 0}$ are collinear and share the same nonzero eigenvalue, so
`HasNoOppositeNonzeroEigenvalues B V` holds automatically. -/
theorem hasNoOppositeNonzeroEigenvalues_of_finrank_le_one {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hdim : Module.finrank ℝ (invariantNonzeroSubspace B V) ≤ 1) :
    HasNoOppositeNonzeroEigenvalues B V := by
  rw [hasNoOppositeNonzeroEigenvalues_iff]
  intro μ₁ μ₂ u₁ u₂ hu₁ hne₁ hBu₁ hu₂ hne₂ hBu₂
  have hμ₁ : μ₁ ≠ 0 := fun h0 ↦
    hne₁ ((toEuclideanLin_eq_zero_iff_of_mem_invariantNonzeroSubspace hu₁).mp
      (by rwa [h0, zero_smul] at hBu₁))
  let S₁ : Submodule ℝ (invariantNonzeroSubspace B V) :=
    Submodule.span ℝ ({(⟨u₁, hu₁⟩ : invariantNonzeroSubspace B V)} :
      Set (invariantNonzeroSubspace B V))
  have hspan_top : S₁ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hu₁_sub : (⟨u₁, hu₁⟩ : invariantNonzeroSubspace B V) ≠ 0 :=
      fun h ↦ hne₁ (congr_arg Subtype.val h)
    have h1 : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hu₁_sub
    have hge : 1 ≤ Module.finrank ℝ (invariantNonzeroSubspace B V) := by
      rw [← h1]; exact Submodule.finrank_le S₁
    omega
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan_top ▸ Submodule.mem_top : (⟨u₂, hu₂⟩ : invariantNonzeroSubspace B V) ∈ S₁)
  have hcu : c • u₁ = u₂ := congr_arg Subtype.val hc
  have hc0 : c ≠ 0 := fun h0 ↦ hne₂ (by rw [← hcu, h0, zero_smul])
  have heq : (c * μ₁) • u₁ = (c * μ₂) • u₁ := by
    calc (c * μ₁) • u₁ = c • B.toEuclideanLin u₁ := by rw [mul_smul, hBu₁]
      _ = B.toEuclideanLin u₂ := by rw [← map_smul, hcu]
      _ = (c * μ₂) • u₁ := by rw [hBu₂, ← hcu, smul_smul, mul_comm]
  have hsub : (c * (μ₁ - μ₂)) • u₁ = 0 := by rw [mul_sub, sub_smul, heq, sub_self]
  have hμeq : μ₁ = μ₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne₁)).resolve_left hc0)
  rw [← hμeq]; rcases hμ₁.lt_or_gt with hlt | hgt <;> linarith

/-- Any positive semidefinite matrix $B$ has only strictly positive eigenvalues on
$\mathcal{V}_{\neq 0}$, hence satisfies `HasNoOppositeNonzeroEigenvalues B V`. -/
theorem hasNoOppositeNonzeroEigenvalues_of_posSemidef {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hpsd : B.PosSemidef) :
    HasNoOppositeNonzeroEigenvalues B V := by
  have heig_pos : ∀ ⦃μ : ℝ⦄ ⦃u : EuclideanSpace ℝ (Fin N)⦄,
      u ∈ invariantNonzeroSubspace B V → u ≠ 0 → B.toEuclideanLin u = μ • u → 0 < μ := by
    intro μ u hu hne hBu
    have hμ0 : μ ≠ 0 := fun h0 ↦ hne ((toEuclideanLin_eq_zero_iff_of_mem_invariantNonzeroSubspace
      hu).mp (by rwa [h0, zero_smul] at hBu))
    have hnn := hpsd.dotProduct_mulVec_nonneg (u : Fin N → ℝ)
    have hdot : star (u : Fin N → ℝ) ⬝ᵥ (B *ᵥ (u : Fin N → ℝ)) = μ * ‖u‖ ^ 2 := by
      have hmul : (B *ᵥ (u : Fin N → ℝ)) = fun i ↦ μ * u i := by
        ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
          congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hBu
      rw [hmul, EuclideanSpace.real_norm_sq_eq]
      simp only [star_trivial, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot] at hnn
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos (norm_pos_iff.mpr hne)))
      hμ0.symm
  rw [hasNoOppositeNonzeroEigenvalues_iff]
  intro μ₁ μ₂ u₁ u₂ hu₁ hne₁ hBu₁ hu₂ hne₂ hBu₂
  linarith [heig_pos hu₁ hne₁ hBu₁, heig_pos hu₂ hne₂ hBu₂]

/-- Polarized quadratic orthogonality: under `NimfaAssumption1 δ V` and
`IsNimfaInvariantSubspace δ B V`, for all $u, v \in \mathcal{V}$ and $w \in \mathcal{V}^\perp$,
$\langle B u, \mathrm{diag}(w) v \rangle + \langle B v, \mathrm{diag}(w) u \rangle = 0$. -/
theorem inner_toEuclideanLin_diagVecMul_symm_eq_zero {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hinv : IsNimfaInvariantSubspace δ B V)
    {u v : EuclideanSpace ℝ (Fin N)} (hu : u ∈ V) (hv : v ∈ V)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Vᗮ) :
    ⟪B.toEuclideanLin u, diagVecMul w v⟫ + ⟪B.toEuclideanLin v, diagVecMul w u⟫ = 0 := by
  have hq (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ V) :
      ⟪B.toEuclideanLin x, diagVecMul w x⟫ = 0 := by
    have h := inner_diagVecMul_toEuclideanLin_eq_zero h1 hinv hx hw
    rwa [inner_diagVecMul_right, diagVecMul_comm x w, real_inner_comm] at h
  have hadd := hq (u + v) (V.add_mem hu hv)
  rw [map_add, diagVecMul_add, inner_add_left, inner_add_right, inner_add_right,
    hq u hu, hq v hv, zero_add, add_zero] at hadd
  exact hadd

/-- Unconditional partial Lemma 3: under `NimfaAssumption1 δ V`, `B.IsSymm`, and
`IsNimfaInvariantSubspace δ B V`, for every $v \in \mathcal{V}_{\neq 0}$, $z \in \mathcal{V}_0$,
and $w \in \mathcal{V}^\perp$, we have $\langle z, \mathrm{diag}(w) v \rangle = 0$. -/
theorem inner_invariantZeroSubspace_diagVecMul_eq_zero {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hB : B.IsSymm) (hinv : IsNimfaInvariantSubspace δ B V)
    {v z w : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ invariantNonzeroSubspace B V) (hz : z ∈ invariantZeroSubspace B V) (hw : w ∈ Vᗮ) :
    ⟪z, diagVecMul w v⟫ = 0 := by
  obtain ⟨φ, x, _, hBx, hV, -⟩ := exists_eigenbasis_perm_of_isNimfaInvariantSubspace h1 hB hinv
  have hz' := (mem_invariantZeroSubspace_iff B V z).mp hz
  have hv_span : v ∈ Submodule.span ℝ {u | ∃ k : Fin N,
      k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) ≠ 0 ∧ x (φ k) = u} := by
    rwa [← invariantNonzeroSubspace_eq_span_eigenbasis hB hBx hV]
  refine Submodule.span_induction (p := fun u _ ↦ ⟪z, diagVecMul w u⟫ = 0) ?_ ?_ ?_ ?_ hv_span
  · rintro _ ⟨k, hk, hlam, rfl⟩
    have hxkV : x (φ k) ∈ V := by rw [hV]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    have hpol := inner_toEuclideanLin_diagVecMul_symm_eq_zero h1 hinv hxkV hz'.1 hw
    rw [hBx (φ k), hz'.2, inner_zero_left, add_zero, real_inner_smul_left] at hpol
    have h0 : ⟪x (φ k), diagVecMul w z⟫ = 0 := (mul_eq_zero.mp hpol).resolve_left hlam
    rwa [real_inner_comm, ← inner_diagVecMul_right]
  · simp
  · intro a b _ _ ha hb; rw [diagVecMul_add, inner_add_right, ha, hb, add_zero]
  · intro c a _ ha; rw [diagVecMul_smul, real_inner_smul_right, ha, mul_zero]

/-- **Lemma 3** (`\label{lemma:w_v_orth}`): Under `NimfaAssumption1 δ V`, `B.IsSymm`,
`IsNimfaInvariantSubspace δ B V`, and `HasNoOppositeNonzeroEigenvalues B V`, for all
$v \in \mathcal{V}_{\neq 0}$ and $w \in \mathcal{V}^\perp$, we have
$\mathrm{diag}(w) v \in \mathcal{V}^\perp$. -/
theorem diagVecMul_mem_orthogonal_of_invariantNonzeroSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hB : B.IsSymm) (hinv : IsNimfaInvariantSubspace δ B V)
    (hno : HasNoOppositeNonzeroEigenvalues B V)
    {v w : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ invariantNonzeroSubspace B V) (hw : w ∈ Vᗮ) :
    diagVecMul w v ∈ Vᗮ := by
  obtain ⟨φ, x, hx_orth, hBx, hV, -⟩ :=
    exists_eigenbasis_perm_of_isNimfaInvariantSubspace h1 hB hinv
  have hnz_span := invariantNonzeroSubspace_eq_span_eigenbasis hB hBx hV
  have horth_nz : ∀ u ∈ invariantNonzeroSubspace B V, ⟪u, diagVecMul w v⟫ = 0 := by
    intro u hu
    rw [hnz_span] at hu hv
    refine Submodule.span_induction (p := fun a _ ↦ ⟪a, diagVecMul w v⟫ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, hk, hlamk, rfl⟩
      refine Submodule.span_induction
        (p := fun b _ ↦ ⟪x (φ k), diagVecMul w b⟫ = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨l, hl, hlaml, rfl⟩
        have hxkV : x (φ k) ∈ V := by rw [hV]; exact Submodule.subset_span ⟨k, hk, rfl⟩
        have hxlV : x (φ l) ∈ V := by rw [hV]; exact Submodule.subset_span ⟨l, hl, rfl⟩
        have hxk_nz : x (φ k) ∈ invariantNonzeroSubspace B V := by
          rw [hnz_span]; exact Submodule.subset_span ⟨k, hk, hlamk, rfl⟩
        have hxl_nz : x (φ l) ∈ invariantNonzeroSubspace B V := by
          rw [hnz_span]; exact Submodule.subset_span ⟨l, hl, hlaml, rfl⟩
        have hsum_ne := (hasNoOppositeNonzeroEigenvalues_iff B V).mp hno hxk_nz
          (hx_orth.ne_zero _) (hBx (φ k)) hxl_nz (hx_orth.ne_zero _) (hBx (φ l))
        have hpol := inner_toEuclideanLin_diagVecMul_symm_eq_zero h1 hinv hxkV hxlV hw
        rw [hBx (φ k), hBx (φ l), real_inner_smul_left, real_inner_smul_left] at hpol
        have hsym : ⟪x (φ l), diagVecMul w (x (φ k))⟫ = ⟪x (φ k), diagVecMul w (x (φ l))⟫ := by
          rw [real_inner_comm, ← inner_diagVecMul_right]
        rw [hsym, ← add_mul] at hpol
        exact (mul_eq_zero.mp hpol).resolve_left hsum_ne
      · simp
      · intro a b _ _ ha hb; rw [diagVecMul_add, inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [diagVecMul_smul, real_inner_smul_right, ha, mul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
  refine (Submodule.mem_orthogonal' V (diagVecMul w v)).mpr fun u hu ↦ ?_
  have hu_sup : u ∈ invariantNonzeroSubspace B V ⊔ invariantZeroSubspace B V := by
    rwa [invariantNonzeroSubspace_sup_invariantZeroSubspace]
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu_sup
  have h1' : ⟪diagVecMul w v, u₁⟫ = 0 := by rw [real_inner_comm]; exact horth_nz u₁ hu₁
  have h2' : ⟪diagVecMul w v, u₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_invariantZeroSubspace_diagVecMul_eq_zero h1 hB hinv hv hu₂ hw
  rw [inner_add_right, h1', h2', add_zero]

/-- If `diagVecMul w v ∈ Vᗮ` for all $v \in \mathcal{V}_{\neq 0}$ and $w \in \mathcal{V}^\perp$,
then $\mathcal{V}_{\neq 0}$ is Hadamard-closed when $\mathcal{V}_0 = \{0\}$. -/
theorem diagVecMul_mem_invariantNonzeroSubspace_of_bot {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h0 : invariantZeroSubspace B V = ⊥)
    (hL3 : ∀ v ∈ invariantNonzeroSubspace B V, ∀ w ∈ Vᗮ, diagVecMul w v ∈ Vᗮ)
    {u v : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ invariantNonzeroSubspace B V) (hv : v ∈ invariantNonzeroSubspace B V) :
    diagVecMul u v ∈ invariantNonzeroSubspace B V := by
  have hVeq : invariantNonzeroSubspace B V = V := by
    have h := invariantNonzeroSubspace_sup_invariantZeroSubspace B V
    rwa [h0, sup_bot_eq] at h
  rw [hVeq, ← Submodule.orthogonal_orthogonal V]
  refine (Submodule.mem_orthogonal' Vᗮ (diagVecMul u v)).mpr fun w hw ↦ ?_
  rw [diagVecMul_comm u v, inner_diagVecMul_left, diagVecMul_comm v w, real_inner_comm]
  exact (Submodule.mem_orthogonal' V (diagVecMul w v)).mp (hL3 v hv w hw) u (hVeq ▸ hu)

/-- The $4 \times 4$ symmetric irreducible bipartite infection rate matrix
$\begin{pmatrix} 0 & 0 & 3 & 1 \\ 0 & 0 & 1 & 3 \\ 3 & 1 & 0 & 0 \\ 1 & 3 & 0 & 0 \end{pmatrix}$
witnessing opposite nonzero eigenvalues $\pm 2$ on $\mathcal{V} = \{(1, 1, -1, -1)^T\}^\perp$. -/
def exactClusterCounterexampleB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 3, 1], ![0, 0, 1, 3], ![3, 1, 0, 0], ![1, 3, 0, 0]]

theorem exactClusterCounterexampleB_def : exactClusterCounterexampleB =
    Matrix.of ![![0, 0, 3, 1], ![0, 0, 1, 3], ![3, 1, 0, 0], ![1, 3, 0, 0]] := by rfl

@[simp, grind =]
theorem exactClusterCounterexampleB_apply (i j : Fin 4) : exactClusterCounterexampleB i j =
    Matrix.of ![![0, 0, 3, 1], ![0, 0, 1, 3], ![3, 1, 0, 0], ![1, 3, 0, 0]] i j := by rfl

/-- The $3$-dimensional invariant subspace $\mathcal{V} = \mathrm{span}\{(1, 1, -1, -1)^T\}^\perp
\subseteq \mathbb{R}^4$ for Counterexample A. -/
noncomputable def exactClusterCounterexampleV : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (podSubspace ![WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1]])ᗮ

theorem exactClusterCounterexampleV_def : exactClusterCounterexampleV =
    (podSubspace ![WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1]])ᗮ := by rfl

private theorem vec_eq_four {α : Type*} {a b c d : α} (i : Fin 4) :
    (![a, b, c, d] : Fin 4 → α) i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else d := by
  fin_cases i <;> rfl

/-- Coordinate characterization of `exactClusterCounterexampleV`:
$v \in \mathcal{V} \iff v_0 + v_1 = v_2 + v_3$. -/
theorem mem_exactClusterCounterexampleV_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ exactClusterCounterexampleV ↔ v 0 + v 1 = v 2 + v 3 := by
  rw [exactClusterCounterexampleV_def, Submodule.mem_orthogonal']
  constructor
  · intro hv
    have h0 := hv (WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1]) (mem_podSubspace_self _ 0)
    rw [PiLp.inner_apply, Fin.sum_univ_four] at h0
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, vec_eq_four, ↓reduceIte,
      Fin.reduceEq] at h0
    linarith
  · intro hv u hu
    obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon _ u).mp hu
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, podRecon_apply, Fin.sum_univ_one,
      Matrix.cons_val_fin_one, vec_eq_four, ↓reduceIte, Fin.reduceEq]
    linear_combination c 0 * hv

/-- All four standing assumptions, `IsNimfaInvariantSubspace`, and $\mathcal{V}_0 = \bot$
hold for Counterexample A (`exactClusterCounterexampleB`, `exactClusterCounterexampleV`). -/
theorem exactClusterCounterexample_assumptions :
    NimfaAssumption1 (fun _ : Fin 4 ↦ (1 : ℝ)) exactClusterCounterexampleV ∧
    NimfaAssumption2 exactClusterCounterexampleV ∧
    NimfaAssumption3 (fun _ : Fin 4 ↦ (1 : ℝ)) exactClusterCounterexampleB ∧
    NimfaAssumption4 exactClusterCounterexampleB ∧
    IsNimfaInvariantSubspace (fun _ : Fin 4 ↦ (1 : ℝ)) exactClusterCounterexampleB
      exactClusterCounterexampleV ∧
    invariantZeroSubspace exactClusterCounterexampleB exactClusterCounterexampleV = ⊥ := by
  refine ⟨nimfaAssumption1_of_const 1 _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nimfaAssumption2_iff _).mpr
      ⟨allOnesVec 4, (mem_exactClusterCounterexampleV_iff _).mpr (by simp), fun _ ↦ by simp⟩
  · exact (nimfaAssumption3_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [exactClusterCounterexampleB_def]⟩
  · rw [nimfaAssumption4_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [exactClusterCounterexampleB_def], ?_⟩
    have hnonneg : ∀ i j : Fin 4, 0 ≤ exactClusterCounterexampleB i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [exactClusterCounterexampleB_def]
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
    intro i j; by_cases h : (i.val < 2 ↔ j.val < 2)
    · refine ⟨2, by decide, ?_⟩; rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp at h <;> norm_num [exactClusterCounterexampleB_def]
    · refine ⟨1, Nat.one_pos, ?_⟩; rw [pow_one]
      fin_cases i <;> fin_cases j <;> simp at h <;> norm_num [exactClusterCounterexampleB_def]
  · rw [isNimfaInvariantSubspace_iff]; intro v hv
    rw [mem_exactClusterCounterexampleV_iff] at hv ⊢
    simp only [nimfaField_apply, Fin.sum_univ_four, exactClusterCounterexampleB_apply,
      Matrix.of_apply, vec_eq_four, ↓reduceIte, Fin.reduceEq]
    nlinarith
  · rw [eq_bot_iff]; intro v hv; rw [mem_invariantZeroSubspace_iff] at hv
    have hrow (i : Fin 4) := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) hv.2
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      exactClusterCounterexampleB_apply, Matrix.of_apply, vec_eq_four, ↓reduceIte, Fin.reduceEq,
      PiLp.zero_apply] at h0 h1 h2 h3
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp <;> linarith

/-- **Counterexample A to Lemma 3**: Under all four standing assumptions and
`IsNimfaInvariantSubspace` with $\mathcal{V}_0 = \{0\}$, the $4$-node bipartite matrix
`exactClusterCounterexampleB` and $3$-dimensional subspace `exactClusterCounterexampleV` admit
$v \in \mathcal{V}_{\neq 0}$ and $w \in \mathcal{V}^\perp$ such that
$\mathrm{diag}(w) v \notin \mathcal{V}^\perp$. -/
theorem lemma3_oppositeEigenvalues_counterexample :
    let δ : Fin 4 → ℝ := fun _ ↦ 1
    let B := exactClusterCounterexampleB
    let V := exactClusterCounterexampleV
    NimfaAssumption1 δ V ∧ NimfaAssumption2 V ∧ NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      IsNimfaInvariantSubspace δ B V ∧ invariantZeroSubspace B V = ⊥ ∧
      ∃ v ∈ invariantNonzeroSubspace B V, ∃ w ∈ Vᗮ, diagVecMul w v ∉ Vᗮ := by
  obtain ⟨h1, h2, h3, h4, hinv, hzero⟩ := exactClusterCounterexample_assumptions
  refine ⟨h1, h2, h3, h4, hinv, hzero, ?_⟩
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), -1, 1, -1]
  let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1]
  have hv_nz : v ∈ invariantNonzeroSubspace exactClusterCounterexampleB
      exactClusterCounterexampleV := by
    rw [mem_invariantNonzeroSubspace_iff, hzero, Submodule.bot_orthogonal_eq_top]
    exact ⟨(mem_exactClusterCounterexampleV_iff v).mpr (by simp [v]), Submodule.mem_top⟩
  have hw_orth : w ∈ exactClusterCounterexampleVᗮ := by
    rw [exactClusterCounterexampleV_def, Submodule.orthogonal_orthogonal]
    exact mem_podSubspace_self _ 0
  refine ⟨v, hv_nz, w, hw_orth, fun hmem ↦ ?_⟩
  have horth := (Submodule.mem_orthogonal' exactClusterCounterexampleV (diagVecMul w v)).mp
    hmem (WithLp.toLp 2 ![(1 : ℝ), -1, -1, 1]) ((mem_exactClusterCounterexampleV_iff _).mpr
      (by simp))
  rw [PiLp.inner_apply, Fin.sum_univ_four] at horth
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, diagVecMul_apply, v, w, vec_eq_four,
    ↓reduceIte, Fin.reduceEq] at horth
  norm_num at horth

/-! ### Lemma 4: Linear coordinate dependency on subspaces and Appendix C example -/

/-- **General row-subset coordinate dependency (Lemma 4, arbitrary index subset)**:
If $b_0, \dots, b_{k-1} \in \mathbb{R}^N$ span a subspace $W \subseteq \mathbb{R}^N$ and the
$k \times k$ submatrix $M_{rj} = (b_j)_{S(r)}$ has linearly independent rows, then for every
coordinate $i \in \mathrm{Fin}\, N$ there exists $\chi \in \mathbb{R}^k$ such that
$w_i = \sum_{j=0}^{k-1} \chi_j w_{S(j)}$ for all $w \in W$. -/
theorem exists_coord_linear_eq_of_linearIndependent_rows {N k : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {b : Fin k → EuclideanSpace ℝ (Fin N)} (hspan : Submodule.span ℝ (Set.range b) = W)
    {S : Fin k → Fin N}
    (hrows : LinearIndependent ℝ (Matrix.of fun r j : Fin k ↦ b j (S r)).row)
    (i : Fin N) :
    ∃ χ : Fin k → ℝ, ∀ w ∈ W, w i = ∑ r : Fin k, χ r * w (S r) := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j ↦ b j (S r)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows)
  let row_i : Fin k → ℝ := fun j ↦ b j i
  refine ⟨Matrix.vecMul row_i M⁻¹, fun w hw ↦ ?_⟩
  rw [← hspan] at hw
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  have hMz : M *ᵥ z = fun r ↦ w (S r) := by
    ext r; rw [Matrix.mulVec, dotProduct, ← hz, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [M, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hz_eq : z = M⁻¹ *ᵥ fun r ↦ w (S r) := by
    rw [← hMz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hwi : w i = row_i ⬝ᵥ z := by
    rw [← hz, WithLp.ofLp_sum, Finset.sum_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [row_i, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [hwi, hz_eq, Matrix.dotProduct_mulVec]
  rfl

/-- **Existence of $k$ linearly independent rows**: for any linearly independent family of $k$
vectors $b_0, \dots, b_{k-1} \in \mathbb{R}^N$, the $N \times k$ matrix $E_{ij} = (b_j)_i$ has
rank $k$, so there exists an injective index map $S : \mathrm{Fin}\, k \to \mathrm{Fin}\, N$
selecting $k$ linearly independent rows of $E$. -/
theorem exists_fin_inj_linearIndependent_rows {N k : ℕ}
    {b : Fin k → EuclideanSpace ℝ (Fin N)} (hb : LinearIndependent ℝ b) :
    ∃ S : Fin k → Fin N, Function.Injective S ∧
      LinearIndependent ℝ (Matrix.of fun r j : Fin k ↦ b j (S r)).row := by
  let E : Matrix (Fin N) (Fin k) ℝ := Matrix.of fun i j ↦ b j i
  have hcol : LinearIndependent ℝ E.col := by
    rw [Fintype.linearIndependent_iff] at hb ⊢
    intro g hg; apply hb g; ext i
    simpa [E, WithLp.ofLp_sum, Finset.sum_apply, Matrix.col] using congr_fun hg i
  have hrow_top : Submodule.span ℝ (Set.range E.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℝ (Set.range E.row)
  let _ : Fintype s := ((Set.finite_range E.row).subset hs_sub).fintype
  have hs_top : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → Fin k → ℝ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hrow_top]
  let B_basis : Module.Basis s ℝ (Fin k → ℝ) := Module.Basis.mk hs_ind hs_top
  have hcard_s : Fintype.card s = k := by
    have hfin := Module.finrank_eq_card_basis B_basis
    rw [Module.finrank_pi, Fintype.card_fin] at hfin
    exact hfin.symm
  let e_s : Fin k ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_s])
  have hpick (r : Fin k) : ∃ i : Fin N, E.row i = (e_s r : Fin k → ℝ) := hs_sub (e_s r).2
  let S : Fin k → Fin N := fun r ↦ (hpick r).choose
  have hS_row (r : Fin k) : E.row (S r) = (e_s r : Fin k → ℝ) := (hpick r).choose_spec
  refine ⟨S, fun r₁ r₂ h ↦ e_s.injective (Subtype.ext (by rw [← hS_row r₁, ← hS_row r₂, h])), ?_⟩
  have hfun : (Matrix.of fun r j : Fin k ↦ b j (S r)).row = fun r ↦ (e_s r : Fin k → ℝ) := by
    ext r j; exact congr_fun (hS_row r) j
  rw [hfun]
  exact hs_ind.comp (fun r ↦ e_s r) e_s.injective

/-- **Lemma 4** (`\label{lemma:w_last_entries_from_first_entries}`): When $k + m = N$ and the
first $k$ rows of the basis matrix $E_W$ of $W = \mathrm{span}\{b_0, \dots, b_{k-1}\}$ are
linearly independent, there exist $m$ coefficient vectors $\chi : \mathrm{Fin}\, m \to
\mathrm{Fin}\, k \to \mathbb{R}$ determining the last $m$ coordinates of every $w \in W$ from
its first $k$ coordinates. -/
theorem orthogonal_tail_eq_sum_head_of_linearIndependent {N k m : ℕ} (hkm : k + m = N)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {b : Fin k → EuclideanSpace ℝ (Fin N)} (hspan : Submodule.span ℝ (Set.range b) = W)
    (hrows : LinearIndependent ℝ
      (Matrix.of fun r j : Fin k ↦ b j ((Fin.castAdd m r).cast hkm)).row) :
    ∃ χ : Fin m → Fin k → ℝ, ∀ w ∈ W, ∀ i : Fin m,
      w ((Fin.natAdd k i).cast hkm) = ∑ r : Fin k, χ i r * w ((Fin.castAdd m r).cast hkm) := by
  have hex (i : Fin m) :=
    exists_coord_linear_eq_of_linearIndependent_rows hspan hrows ((Fin.natAdd k i).cast hkm)
  choose χ hχ using hex
  exact ⟨χ, fun w hw i ↦ hχ i w hw⟩

/-- The three orthonormal agitation modes $y_1, y_2, y_3 \in \mathbb{R}^5$ of the Appendix C
example (`main.tex:1497-1521`). -/
noncomputable def appendixCExample5Modes : Fin 3 → EuclideanSpace ℝ (Fin 5) :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2, 0],
    WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2],
    WithLp.toLp 2 ![0, 0, 1, 0, 0]]

theorem appendixCExample5Modes_def : appendixCExample5Modes =
    ![WithLp.toLp 2 ![1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2, 0],
      WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2],
      WithLp.toLp 2 ![0, 0, 1, 0, 0]] := by rfl

private theorem vec_eq_three {α : Type*} {a b c : α} (i : Fin 3) :
    (![a, b, c] : Fin 3 → α) i = if i = 0 then a else if i = 1 then b else c := by
  fin_cases i <;> rfl

private theorem vec_eq_five {α : Type*} {a b c d e : α} (i : Fin 5) :
    (![a, b, c, d, e] : Fin 5 → α) i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e := by
  fin_cases i <;> rfl

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

/-- The three agitation modes of the Appendix C example are orthonormal. -/
theorem orthonormal_appendixCExample5Modes : Orthonormal ℝ appendixCExample5Modes := by
  rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      appendixCExample5Modes_def, vec_eq_three, PiLp.toLp_apply, RCLike.inner_apply,
      conj_trivial, vec_eq_five, ↓reduceIte, Fin.reduceEq] <;>
    ring_nf <;>
    norm_num [inv_sqrt_two_sq]

/-- Characterization of the orthogonal complement in the Appendix C $5$-node example:
every $w \in \mathcal{V}^\perp$ satisfies $w_2 = 0$, $w_3 = -w_0$, $w_4 = -w_1$ (0-indexed),
matching the $m = 3$ coefficient vectors $\chi = [(0, 0), (-1, 0), (0, -1)]$. -/
theorem appendixCExample5_orthogonal_coords (w : EuclideanSpace ℝ (Fin 5)) :
    w ∈ (podSubspace appendixCExample5Modes)ᗮ ↔
      let χ : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![-1, 0], ![0, -1]]
      ∀ i : Fin 3, w (Fin.natAdd 2 i) = ∑ r : Fin 2, χ i r * w (Fin.castAdd 3 r) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hw; dsimp only; intro i
    have h0 := hw (appendixCExample5Modes 0) (mem_podSubspace_self _ 0)
    have h1 := hw (appendixCExample5Modes 1) (mem_podSubspace_self _ 1)
    have h2 := hw (appendixCExample5Modes 2) (mem_podSubspace_self _ 2)
    rw [PiLp.inner_apply, Fin.sum_univ_five] at h0 h1 h2
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, appendixCExample5Modes_def,
      vec_eq_three, PiLp.toLp_apply, vec_eq_five, ↓reduceIte, Fin.reduceEq,
      zero_mul, one_mul, add_zero, zero_add] at h0 h1 h2
    have hw03 : w 0 + w 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination h0)).resolve_right (one_div_ne_zero hne)
    have hw14 : w 1 + w 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1)).resolve_right (one_div_ne_zero hne)
    fin_cases i
    · simpa [Fin.sum_univ_two] using h2
    · simp [Fin.sum_univ_two]; linarith
    · simp [Fin.sum_univ_two]; linarith
  · intro hχ u hu; dsimp only at hχ
    obtain ⟨c, rfl⟩ := (mem_podSubspace_iff_exists_podRecon _ u).mp hu
    have hc0 : w 2 = 0 := by simpa [Fin.sum_univ_two] using hχ 0
    have hc1 : w 3 = -w 0 := by simpa [Fin.sum_univ_two] using hχ 1
    have hc2 : w 4 = -w 1 := by simpa [Fin.sum_univ_two] using hχ 2
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, podRecon_apply, Fin.sum_univ_three,
      appendixCExample5Modes_def, vec_eq_three, PiLp.toLp_apply, vec_eq_five, ↓reduceIte,
      Fin.reduceEq]
    rw [hc0, hc1, hc2]; ring

/-! ### Lemma 5: Emptiness of the vanishing-node set $\mathcal{N}_{m_1 + 1}$ -/

/-- The set $\mathcal{N}_{m_1 + 1}$ of nodes $i \in \{1, \dots, N\}$ at which every vector in
$\mathcal{V}_{\neq 0}$ vanishes. -/
noncomputable def invariantNonzeroVanishingNodes {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ v ∈ invariantNonzeroSubspace B V, v i = 0

theorem invariantNonzeroVanishingNodes_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantNonzeroVanishingNodes B V =
      @Finset.filter (Fin N) (fun i ↦ ∀ v ∈ invariantNonzeroSubspace B V, v i = 0)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_invariantNonzeroVanishingNodes_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (i : Fin N) :
    i ∈ invariantNonzeroVanishingNodes B V ↔ ∀ v ∈ invariantNonzeroSubspace B V, v i = 0 := by
  classical
  change i ∈ @Finset.filter (Fin N) (fun i ↦ ∀ v ∈ invariantNonzeroSubspace B V, v i = 0)
    (Classical.decPred _) Finset.univ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Lemma 5 (indicator-membership form, faithful to Appendix C)**: Under Assumptions 1–4 and
`IsNimfaInvariantSubspace`, if the support indicator
$u_a = \mathbf{1}_{\mathcal{N} \setminus \mathcal{N}_{m_1+1}}$ belongs to
$\mathcal{V}_{\neq 0}$, then $\mathcal{N}_{m_1 + 1} = \emptyset$. -/
theorem invariantNonzeroVanishingNodes_eq_empty_of_indicator_mem {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V)
    (hua : WithLp.toLp 2 (fun i : Fin N ↦
        if i ∈ invariantNonzeroVanishingNodes B V then (0 : ℝ) else 1) ∈
      invariantNonzeroSubspace B V) :
    invariantNonzeroVanishingNodes B V = ∅ := by
  let S₀ := invariantNonzeroVanishingNodes B V
  have hB_symm : B.IsSymm := ((nimfaAssumption4_iff B).mp h4).1
  have hB_irr : B.IsIrreducible := ((nimfaAssumption4_iff B).mp h4).2
  have hB_nn : ∀ i j : Fin N, 0 ≤ B i j := ((nimfaAssumption3_iff δ B).mp h3).2
  obtain ⟨v, hvV, hv_pos⟩ := (nimfaAssumption2_iff V).mp h2
  have hv_sup : v ∈ invariantNonzeroSubspace B V ⊔ invariantZeroSubspace B V := by
    rwa [invariantNonzeroSubspace_sup_invariantZeroSubspace]
  obtain ⟨v_nz, hv_nz, v_ker, hv_ker, hv_eq⟩ := Submodule.mem_sup.mp hv_sup
  have hvker_pos : ∀ j ∈ S₀, 0 < v_ker j := fun j hj ↦ by
    have h0 := (mem_invariantNonzeroVanishingNodes_iff B V j).mp hj v_nz hv_nz
    have hs := congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x j) hv_eq
    simp only [PiLp.add_apply] at hs
    linarith [hv_pos j]
  let ua : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if i ∈ S₀ then (0 : ℝ) else 1
  let vker_a : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if i ∈ S₀ then 0 else v_ker i
  let vker_b : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if i ∈ S₀ then v_ker i else 0
  have hvker_split : v_ker = vker_a + vker_b := by
    ext i; by_cases hi : i ∈ S₀ <;> simp [vker_a, vker_b, hi]
  have hBua_mem : B.toEuclideanLin ua ∈ invariantNonzeroSubspace B V :=
    toEuclideanLin_mem_invariantNonzeroSubspace h1 hB_symm hinv hua
  have hinner_a : ⟪B.toEuclideanLin ua, vker_a⟫ = 0 := by
    have heq : ⟪B.toEuclideanLin ua, vker_a⟫ = ⟪B.toEuclideanLin ua, v_ker⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S₀
      · simp [vker_a, hi, (mem_invariantNonzeroVanishingNodes_iff B V i).mp hi _ hBua_mem]
      · simp [vker_a, hi]
    exact heq.trans (inner_eq_zero_of_mem_invariantNonzeroSubspace hBua_mem hv_ker)
  have hinner_b : ⟪ua, B.toEuclideanLin vker_b⟫ = 0 := by
    have htot : ⟪ua, B.toEuclideanLin v_ker⟫ = 0 := by
      rw [((mem_invariantZeroSubspace_iff B V v_ker).mp hv_ker).2, inner_zero_right]
    have h1' : ⟪ua, B.toEuclideanLin vker_a⟫ = 0 := by
      rwa [← inner_toEuclideanLin_left_of_isSymm hB_symm]
    rwa [hvker_split, map_add, inner_add_right, h1', zero_add] at htot
  have hsum_zero : ∑ i : Fin N, (if i ∈ S₀ then (0 : ℝ) else 1) *
      ∑ j : Fin N, B i j * (if j ∈ S₀ then v_ker j else 0) = 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, ua, vker_b, mul_comm] using hinner_b
  have hno_edge : ∀ i : Fin N, i ∉ S₀ → ∀ j ∈ S₀, B i j = 0 := fun i hi j hj ↦ by
    have hinner_nn (r s : Fin N) : 0 ≤ B r s * (if s ∈ S₀ then v_ker s else 0) := by
      by_cases hs : s ∈ S₀
      · simp only [hs, ↓reduceIte]; exact mul_nonneg (hB_nn r s) (hvker_pos s hs).le
      · simp [hs]
    have hterm_nn (r : Fin N) : 0 ≤ (if r ∈ S₀ then (0 : ℝ) else 1) *
        ∑ s : Fin N, B r s * (if s ∈ S₀ then v_ker s else 0) := by
      by_cases hr : r ∈ S₀
      · simp [hr]
      · simp only [hr, ↓reduceIte, one_mul]; exact Finset.sum_nonneg fun s _ ↦ hinner_nn r s
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nn r).mp
      hsum_zero i (Finset.mem_univ i)
    simp only [hi, ↓reduceIte, one_mul] at hrow
    have hent := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hinner_nn i s).mp
      hrow j (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at hent
    exact (mul_eq_zero.mp hent).resolve_right (hvker_pos j hj).ne'
  by_contra hne
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  by_cases hall : ∀ i : Fin N, i ∈ S₀
  · have hvker_all (j : Fin N) : 0 < v_ker j := hvker_pos j (hall j)
    have hrow0 : ∑ k : Fin N, B j₀ k * v_ker k = 0 := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congr_arg (fun x : EuclideanSpace ℝ (Fin N) ↦ x j₀)
          ((mem_invariantZeroSubspace_iff B V v_ker).mp hv_ker).2
    have hBij0 (k : Fin N) : B j₀ k = 0 := by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg
        fun s _ ↦ mul_nonneg (hB_nn j₀ s) (hvker_all s).le).mp hrow0 k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hk).resolve_right (hvker_all k).ne'
    obtain ⟨k, hk_pos, hpow⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hB_nn).mp hB_irr j₀ j₀
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    rw [pow_succ', Matrix.mul_apply] at hpow
    have hzero_sum : ∑ l : Fin N, B j₀ l * (B ^ m) l j₀ = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hBij0 l, zero_mul]
    linarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨k, _, hpow⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hB_nn).mp hB_irr i₀ j₀
    have hpow_zero : ∀ m : ℕ, ∀ i : Fin N, i ∉ S₀ → ∀ j ∈ S₀, (B ^ m) i j = 0 := by
      intro m; induction m with
      | zero => intro i hi j hj; simp [pow_zero, show i ≠ j from fun h ↦ hi (h ▸ hj)]
      | succ m ih =>
        intro i hi j hj; rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : l ∈ S₀
        · rw [hno_edge i hi l hl, zero_mul]
        · rw [ih l hl j hj, mul_zero]
    linarith [hpow_zero k i₀ hi₀ j₀ hj₀]

/-- **Lemma 5 (unconditional form, `\label{lemma:N_m1plus1_empty}`)**: Under Assumptions 1–4 and
`IsNimfaInvariantSubspace δ B V` alone (without requiring Hadamard closure of
$\mathcal{V}_{\neq 0}$), we have $\mathcal{N}_{m_1 + 1} = \emptyset$. -/
theorem invariantNonzeroVanishingNodes_eq_empty {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h2 : NimfaAssumption2 V)
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V) :
    invariantNonzeroVanishingNodes B V = ∅ := by
  have hB_symm : B.IsSymm := ((nimfaAssumption4_iff B).mp h4).1
  have hB_irr : B.IsIrreducible := ((nimfaAssumption4_iff B).mp h4).2
  have hB_nn : ∀ i j : Fin N, 0 ≤ B i j := ((nimfaAssumption3_iff δ B).mp h3).2
  obtain ⟨v, hvV, hv_pos⟩ := (nimfaAssumption2_iff V).mp h2
  have hv_sup : v ∈ invariantNonzeroSubspace B V ⊔ invariantZeroSubspace B V := by
    rwa [invariantNonzeroSubspace_sup_invariantZeroSubspace]
  obtain ⟨v_nz, hv_nz, v_ker, hv_ker, hv_eq⟩ := Submodule.mem_sup.mp hv_sup
  have hBv_mem : B.toEuclideanLin v ∈ invariantNonzeroSubspace B V := by
    have hBv_eq : B.toEuclideanLin v = B.toEuclideanLin v_nz := by
      rw [← hv_eq, map_add, ((mem_invariantZeroSubspace_iff B V v_ker).mp hv_ker).2, add_zero]
    rw [hBv_eq]
    exact toEuclideanLin_mem_invariantNonzeroSubspace h1 hB_symm hinv hv_nz
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hrow0 : ∑ j : Fin N, B i j * v j = 0 := by
    have h0 := (mem_invariantNonzeroVanishingNodes_iff B V i).mp hi (B.toEuclideanLin v) hBv_mem
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using h0
  have hBij0 (j : Fin N) : B i j = 0 := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ mul_nonneg (hB_nn i k) (hv_pos k).le).mp hrow0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).resolve_right (hv_pos j).ne'
  obtain ⟨k, hk_pos, hpow⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hB_nn).mp hB_irr i i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [pow_succ', Matrix.mul_apply] at hpow
  have hzero_sum : ∑ l : Fin N, B i l * (B ^ m) l i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [hBij0 l, zero_mul]
  linarith

end Papers.arxiv_2102_13151
