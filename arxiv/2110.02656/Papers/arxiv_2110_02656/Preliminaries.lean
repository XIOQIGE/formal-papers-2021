module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulong Wei, Rong-hua Li, Weihua Yang,
   "Biharmonic distance of graphs", arXiv:2110.02656, https://arxiv.org/abs/2110.02656. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments

/-!
# Terminology and Preliminaries for Biharmonic Distance of Graphs

Foundational definitions and preliminary results on graph Laplacian spectra, spanning-tree
cofactors, Moore–Penrose pseudoinverse Laplacians, biharmonic distance, and the biharmonic index of
finite simple graphs, proved under standard Lean axioms:

1. **Vertex-difference vectors**: `deltaVec u v` ($\delta_{uv} = \delta_u - \delta_v$), coordinate
   formulas, antisymmetry, cocycle additivity, zero-sum property, and symmetric quadratic form
   evaluation $\delta_{uv}^\top M \delta_{uv} = M_{uu} + M_{vv} - 2 M_{uv}$.
2. **Zero Laplacian eigenvalue multiplicity & ascending eigenbasis**: multiplicity of $0$ in
   `SimpleGraph.ascLapEigenvalue` and `(G.lapMatrix ℝ).charpoly`, connected specializations,
   `lapEigenbasis G` with $z_1 = \frac{1}{\sqrt{n}}\mathbf{1}$ on every nonempty graph, constancy
   of $z_1$ on connected graphs, and Parseval $\sum_{k=2}^n (z_k(u) - z_k(v))^2 = 2$ for $u \ne v$.
3. **Complete graph spectrum & Matrix-Tree Theorem**: spectrum $\{0, n, \dots, n\}$ of $K_n$, Das's
   spectral characterization of $K_n$, bridge `lapMatrix_eq_weightedLapMatrix_one`, cofactor and
   deleted-minor Matrix-Tree identities, and spanning-tree positivity on connected graphs.
4. **Pseudoinverse Laplacian, biharmonic distance, and biharmonic index**: `lapPseudoInv G`,
   `lapPseudoInvSq G` ($(L^+)^2 = (L^2)^+$), spectral expansions and eigenvalues of $L^+$,
   `biharmonicDistSq`, `biharmonicDist`, metric axioms, `biharmonicIndex`, and `Iso` invariance.

## Main declarations

- `deltaVec`, `deltaVec_def`, `deltaVec_eq_sub`, `deltaVec_apply`, `deltaVec_self`, `deltaVec_symm`,
  `deltaVec_add_deltaVec`, `sum_deltaVec`, `dotProduct_deltaVec_left`, `dotProduct_deltaVec_right`,
  `dotProduct_deltaVec_mulVec_deltaVec`.
- `card_ascLapEigenvalue_eq_zero`, `rootMultiplicity_zero_charpoly_lapMatrix`,
  `card_ascLapEigenvalue_eq_zero_of_connected`, `ascLapEigenvalue_eq_zero_iff_of_connected`,
  `ascLapEigenvalue_pos_of_connected`, `lapEigenbasis`, `lapMatrix_mulVec_lapEigenbasis`,
  `lapEigenbasis_zero_apply`, `lapMatrix_eq_sum_vecMulVec`, `eigenvector_zero_eq_of_connected`,
  `eigenvector_zero_sq_of_connected`, `sum_sq_sub_filter_one_le_of_const_zero`,
  `sum_sq_sub_of_connected`, `sum_sq_sub_lapEigenbasis`.
- `eq_top_iff_nonempty_iso_completeGraph`, `Iso.ascLapEigenvalue_eq`,
  `ascLapEigenvalue_top_of_one_le`, `ascLapEigenvalue_eq_card_of_iso_completeGraph`,
  `forall_ascLapEigenvalue_eq_iff_iso_completeGraph`, `lapMatrix_eq_weightedLapMatrix_one`,
  `finite_spanningTree`, `adjugate_lapMatrix_eq_card_spanningTree`,
  `adjugate_lapMatrix_eq_fintypeCard_spanningTree`, `cofactor_lapMatrix_eq_card_spanningTree`,
  `det_submatrix_eraseOrderEmb_self_lapMatrix`, `card_spanningTree_pos_of_connected`.
- `lapPseudoInv`, `lapPseudoInvSq`, `lapPseudoInv_eq_pinv`,
  `lapPseudoInv_eq_hermitianPseudoInverse`,
  `isSymm_lapPseudoInv`, `isHermitian_lapPseudoInv`, `posSemidef_lapPseudoInv`,
  `isSymm_lapPseudoInvSq`, `isHermitian_lapPseudoInvSq`, `posSemidef_lapPseudoInvSq`,
  `isMoorePenroseInverse_lapMatrix_lapPseudoInv`, `lapMatrix_mul_lapPseudoInv_comm`,
  `lapPseudoInv_mulVec_one`, `lapPseudoInvSq_mulVec_one`, `lapPseudoInvSq_eq_pinv_sq`,
  `lapPseudoInv_eq_sum_vecMulVec`, `lapPseudoInvSq_eq_sum_vecMulVec`, `trace_lapPseudoInv`,
  `trace_lapPseudoInvSq`, `ascEigenvalues_lapPseudoInv`, `biharmonicDistSq`, `biharmonicDist`,
  `biharmonicDistSq_eq_dotProduct`, `biharmonicDistSq_eq_norm_sq`, `biharmonicDistSq_nonneg`,
  `biharmonicDist_eq_norm`, `biharmonicDist_sq`, `biharmonicDist_nonneg`, `biharmonicDist_self`,
  `biharmonicDist_symm`, `biharmonicDist_triangle`, `biharmonicDist_eq_zero_iff`,
  `biharmonicDist_pos_of_ne`, `Iso.biharmonicDistSq_eq`, `Iso.biharmonicDist_eq`, `biharmonicIndex`,
  `biharmonicIndex_eq_sum_biharmonicDistSq`, `biharmonicIndex_nonneg`, `Iso.biharmonicIndex_eq`.

## Source correspondence

Corresponds to Section 2 (``, lines 108–175, plus line 177) of
`Biharmonic-Distance.tex`:
- Line 113 ($\delta_{uv} = \delta_u - \delta_v$): `deltaVec` and quadratic APIs.
- Lemma 2.1 (``, lines 116–120): `card_ascLapEigenvalue_eq_zero`,
  `rootMultiplicity_zero_charpoly_lapMatrix`, `ascLapEigenvalue_pos_of_connected`.
- Lines 122–127 & 177: `lapEigenbasis`, `lapMatrix_mulVec_lapEigenbasis`,
  `lapEigenbasis_zero_apply`, `lapMatrix_eq_sum_vecMulVec`,
  `sum_sq_sub_filter_one_le_of_const_zero`.
- Lemma 2.2 (``, lines 131–134): `forall_ascLapEigenvalue_eq_iff_iso_completeGraph`.
- Lemma 2.3 (``, lines 136–139): `adjugate_lapMatrix_eq_card_spanningTree`,
  `cofactor_lapMatrix_eq_card_spanningTree`, `card_spanningTree_pos_of_connected`.
- Lines 141–151 & Eq. (``, line 146): `lapPseudoInv`, `lapPseudoInvSq`,
  `lapPseudoInvSq_eq_pinv_sq`, `lapPseudoInv_eq_sum_vecMulVec`, `ascEigenvalues_lapPseudoInv`.
- Definition 2.4 (``, Eq. ``, lines 160–168): `biharmonicDistSq`,
  `biharmonicDist`, `biharmonicDist_sq`, metric axioms, and `biharmonicDist_eq_zero_iff`.
- Definition 2.5 (``, lines 170–174): `biharmonicIndex` and `Iso.biharmonicIndex_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2110_02656

/-! ### 1. Elementary Vertex-Difference Vector $\delta_{uv} = \delta_u - \delta_v$ -/

section DeltaVec

/-- Elementary vertex-difference vector $\delta_{uv} = \delta_u - \delta_v$ in $\mathbb{R}^V$. -/
noncomputable def deltaVec {V : Type*} (u v : V) : V → ℝ :=
  let _ := Classical.decEq V
  Pi.single u 1 - Pi.single v 1

/-- Definitional unfolding of `deltaVec`. -/
theorem deltaVec_def {V : Type*} (u v : V) :
    deltaVec u v = (let _ := Classical.decEq V; Pi.single u 1 - Pi.single v 1) := by
  unfold deltaVec; rfl

/-- Expression for `deltaVec u v` as `Pi.single u 1 - Pi.single v 1` under `[DecidableEq V]`. -/
theorem deltaVec_eq_sub {V : Type*} [DecidableEq V] (u v : V) :
    deltaVec u v = Pi.single u 1 - Pi.single v 1 := by
  ext x; simp only [deltaVec, Pi.sub_apply, Pi.single_apply]; congr 1 <;> split_ifs <;> rfl

/-- Pointwise evaluation of `deltaVec u v` at a vertex `x`. -/
@[simp, grind =]
theorem deltaVec_apply {V : Type*} [DecidableEq V] (u v x : V) :
    deltaVec u v x = (if x = u then (1 : ℝ) else 0) - (if x = v then (1 : ℝ) else 0) := by
  rw [deltaVec_eq_sub, Pi.sub_apply, Pi.single_apply, Pi.single_apply]

/-- For distinct vertices `u ≠ v`, `deltaVec u v u = 1`. -/
theorem deltaVec_apply_left_of_ne {V : Type*} {u v : V} (huv : u ≠ v) : deltaVec u v u = 1 := by
  classical simp [huv]

/-- For distinct vertices `u ≠ v`, `deltaVec u v v = -1`. -/
theorem deltaVec_apply_right_of_ne {V : Type*} {u v : V} (huv : u ≠ v) : deltaVec u v v = -1 := by
  classical simp [huv.symm]

/-- At any vertex `x` distinct from both `u` and `v`, `deltaVec u v x = 0`. -/
theorem deltaVec_apply_of_ne {V : Type*} {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    deltaVec u v x = 0 := by classical simp [hxu, hxv]

/-- The difference vector `deltaVec u u` at identical endpoints is identically zero. -/
@[simp, grind =]
theorem deltaVec_self {V : Type*} (u : V) : deltaVec u u = 0 := by
  classical rw [deltaVec_eq_sub, sub_self]

/-- `deltaVec u v` vanishes if and only if `u = v`. -/
@[simp]
theorem deltaVec_eq_zero_iff {V : Type*} {u v : V} : deltaVec u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ by_contra fun huv ↦ ?_, fun h ↦ h ▸ deltaVec_self u⟩
  have hu := congr_fun h u
  rw [deltaVec_apply_left_of_ne huv, Pi.zero_apply] at hu
  exact one_ne_zero hu

/-- Antisymmetry of the vertex-difference vector: `deltaVec v u = -deltaVec u v`. -/
theorem deltaVec_symm {V : Type*} (u v : V) : deltaVec v u = -deltaVec u v := by
  classical rw [deltaVec_eq_sub, deltaVec_eq_sub, neg_sub]

/-- Cocycle additivity: `deltaVec u v + deltaVec v w = deltaVec u w`. -/
theorem deltaVec_add_deltaVec {V : Type*} (u v w : V) :
    deltaVec u v + deltaVec v w = deltaVec u w := by
  classical simp only [deltaVec_eq_sub, sub_add_sub_cancel]

/-- The coordinates of `deltaVec u v` sum to `0` over any finite vertex type. -/
@[simp, grind =]
theorem sum_deltaVec {V : Type*} [Fintype V] (u v : V) : ∑ x : V, deltaVec u v x = 0 := by
  classical simp

/-- Left dot product with `deltaVec u v` extracts the coordinate difference `x u - x v`. -/
@[simp, grind =]
theorem dotProduct_deltaVec_left {V : Type*} [Fintype V] (u v : V) (x : V → ℝ) :
    deltaVec u v ⬝ᵥ x = x u - x v := by classical simp [deltaVec_eq_sub, sub_dotProduct]

/-- Right dot product with `deltaVec u v` extracts the coordinate difference `x u - x v`. -/
@[simp, grind =]
theorem dotProduct_deltaVec_right {V : Type*} [Fintype V] (x : V → ℝ) (u v : V) :
    x ⬝ᵥ deltaVec u v = x u - x v := by rw [dotProduct_comm, dotProduct_deltaVec_left]

/-- Evaluating the quadratic form of a symmetric matrix `M` on `deltaVec u v` yields
`M u u + M v v - 2 * M u v`. -/
theorem dotProduct_deltaVec_mulVec_deltaVec {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) (u v : V) :
    deltaVec u v ⬝ᵥ (M *ᵥ deltaVec u v) = M u u + M v v - 2 * M u v := by
  rw [dotProduct_deltaVec_left, Matrix.mulVec, Matrix.mulVec, dotProduct_deltaVec_right,
    dotProduct_deltaVec_right]
  have hvu : M v u = M u v := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM u) v
  linarith

end DeltaVec

/-! ### 2. Multiplicity of Zero as a Laplacian Eigenvalue -/

section ZeroMultiplicity

private lemma lapMatrix_congr_decidable {V R : Type*} [Fintype V] [AddGroupWithOne R]
    (G : SimpleGraph V) (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @SimpleGraph.lapMatrix V R _ G r₁ d₁ _ = @SimpleGraph.lapMatrix V R _ G r₂ d₂ _ := by
  rw [Subsingleton.elim d₁ d₂, Subsingleton.elim r₁ r₂]

/-- The multiplicity of `0` in `G.ascLapEigenvalue` equals `Fintype.card G.ConnectedComponent`. -/
theorem card_ascLapEigenvalue_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.ascLapEigenvalue i = 0)).card =
      Fintype.card G.ConnectedComponent := by
  classical
  let hH := G.isHermitian_lapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hbij :
      (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.ascLapEigenvalue i = 0)).card =
        (Finset.univ.filter (fun v : V ↦ ¬ 0 < hH.eigenvalues v)).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro i hi
      have hi0 := (G.ascLapEigenvalue_apply i).symm.trans (Finset.mem_filter.mp hi).2
      have hev : hH.eigenvalues (e i) = 0 := by simpa [Matrix.IsHermitian.eigenvalues, e] using hi0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    · intro v hv
      have hv0 : hH.eigenvalues v = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hv).2) (G.lapMatrix_eigenvalues_nonneg v)
      refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
      rw [G.ascLapEigenvalue_apply]; simpa [Matrix.IsHermitian.eigenvalues, e] using hv0
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun v : V ↦ 0 < hH.eigenvalues v)
  rw [Finset.card_univ, ← G.posEigenvalueCount_def,
    G.posEigenvalueCount_eq_card_sub_card_connectedComponent] at hadd
  have hcc_le : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
    rw [G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
    simpa [Module.finrank_pi] using Submodule.finrank_le (G.lapMatrix ℝ).toLin'.ker
  rw [hbij]
  simp only [Fintype.card_eq_nat_card] at hadd hcc_le ⊢
  omega

/-- The root multiplicity of `0` in `(G.lapMatrix ℝ).charpoly` equals
`Fintype.card G.ConnectedComponent`. -/
theorem rootMultiplicity_zero_charpoly_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly.rootMultiplicity 0 = Fintype.card G.ConnectedComponent := by
  let hH := G.isHermitian_lapMatrix ℝ
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues₀]
  have hcnt :
      Multiset.count (0 : ℝ) (Multiset.map (RCLike.ofReal ∘ hH.eigenvalues₀) Finset.univ.val) =
        (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.ascLapEigenvalue i = 0)).card := by
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map]
    change (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 0 = hH.eigenvalues₀ j)).card = _
    refine Finset.card_bij (fun j _ ↦ j.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [G.ascLapEigenvalue_apply, Fin.rev_rev, ← (Finset.mem_filter.mp hj).2]
    · intro i hi
      have hi0 := (G.ascLapEigenvalue_apply i).symm.trans (Finset.mem_filter.mp hi).2
      exact ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.symm⟩, Fin.rev_rev i⟩
  rw [hcnt, card_ascLapEigenvalue_eq_zero]
  simp only [Fintype.card_eq_nat_card]

/-- For a connected finite simple graph, the multiplicity of `0` in `G.ascLapEigenvalue` is `1`. -/
theorem card_ascLapEigenvalue_eq_zero_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.ascLapEigenvalue i = 0)).card = 1 := by
  rw [card_ascLapEigenvalue_eq_zero]
  simpa [Nat.card_eq_fintype_card] using G.card_connectedComponent_eq_one_iff.mpr hconn

/-- For a connected finite simple graph, `0` has root multiplicity `1` in
`(G.lapMatrix ℝ).charpoly`. -/
theorem rootMultiplicity_zero_charpoly_lapMatrix_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.lapMatrix ℝ).charpoly.rootMultiplicity 0 = 1 := by
  rw [rootMultiplicity_zero_charpoly_lapMatrix]
  simpa [Nat.card_eq_fintype_card] using G.card_connectedComponent_eq_one_iff.mpr hconn

/-- On a connected finite simple graph, `G.ascLapEigenvalue i = 0` if and only if `i.val = 0`. -/
theorem ascLapEigenvalue_eq_zero_iff_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : Fin (Fintype.card V)) :
    G.ascLapEigenvalue i = 0 ↔ i.val = 0 := by
  have : Nonempty V := hconn.nonempty
  refine ⟨fun hi0 ↦ by_contra fun hne ↦ ?_, fun hi ↦ ?_⟩
  · have h1le : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hne
    have h1lt : 1 < Fintype.card V := lt_of_le_of_lt h1le i.isLt
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1lt
    linarith [hconn.ascLapEigenvalue_one_pos, G.ascLapEigenvalue_mono (a := ⟨1, h1lt⟩) h1le]
  · rw [show i = ⟨0, Fintype.card_pos⟩ from Fin.ext hi, G.ascLapEigenvalue_zero]

/-- On a connected finite simple graph, `G.ascLapEigenvalue i > 0` whenever `1 ≤ i.val`. -/
theorem ascLapEigenvalue_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {i : Fin (Fintype.card V)} (hi : 1 ≤ i.val) :
    0 < G.ascLapEigenvalue i :=
  lt_of_le_of_ne (G.ascLapEigenvalue_nonneg i)
    (Ne.symm (mt (ascLapEigenvalue_eq_zero_iff_of_connected hconn i).mp (by omega)))

end ZeroMultiplicity

/-! ### 3. Ascending Orthonormal Laplacian Eigenbasis and Parseval Identity -/

section LapEigenbasis

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simpa [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply] using
        congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private noncomputable def lapEigenbasisDescPos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < Fintype.card V) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
    (hL_symm.restrict_invariant hW_inv).eigenvectorBasis hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [Bvec, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte,
        inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2,
        mul_zero]
    · have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceIte,
        inner_smul_left, starRingEnd_apply, star_trivial, horth, mul_zero]
    · simp only [Bvec, hj, ↓reduceDIte, show i = j from Fin.ext (by omega), ↓reduceIte,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hones_sq, c]
      have : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  exact OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge

/-- An ascending orthonormal eigenbasis of `EuclideanSpace ℝ V` for `G.lapMatrix ℝ` indexed by
`Fin (Fintype.card V)`, pairing each vector with `G.ascLapEigenvalue k` and setting index `0` to
$(1 / \sqrt{|V|}) \mathbf{1}$ on every nonempty graph (connected or disconnected). -/
noncomputable def lapEigenbasis {V : Type*} [Fintype V] (G : SimpleGraph V) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  if hpos : 0 < Fintype.card V then
    (lapEigenbasisDescPos G hpos).reindex Fin.revPerm
  else
    let _ := Classical.decEq V
    (EuclideanSpace.basisFun V ℝ).reindex (Fintype.equivFin V)

/-- On any nonempty finite vertex type, `lapEigenbasis G ⟨0, Fintype.card_pos⟩` takes the constant
value `1 / Real.sqrt (Fintype.card V)` at every vertex `v`, even when `G` is disconnected. -/
theorem lapEigenbasis_zero_apply {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (v : V) :
    lapEigenbasis G ⟨0, Fintype.card_pos⟩ v = 1 / Real.sqrt (Fintype.card V) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have h1 : lapEigenbasis G ⟨0, Fintype.card_pos⟩ =
      (lapEigenbasisDescPos G hpos).reindex Fin.revPerm ⟨0, Fintype.card_pos⟩ := by
    unfold lapEigenbasis; split_ifs; rfl
  rw [h1, OrthonormalBasis.reindex_apply]
  change lapEigenbasisDescPos G hpos (Fin.rev ⟨0, Fintype.card_pos⟩) v = _
  dsimp [lapEigenbasisDescPos]; rw [OrthonormalBasis.coe_mk]
  simp

/-- Each vector `lapEigenbasis G k` is an eigenvector of `G.lapMatrix ℝ` with eigenvalue
`G.ascLapEigenvalue k`. -/
theorem lapMatrix_mulVec_lapEigenbasis {V : Type*} [Fintype V] [instDecEq : DecidableEq V]
    (G : SimpleGraph V) [instDecAdj : DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    G.lapMatrix ℝ *ᵥ ⇑(lapEigenbasis G k) = G.ascLapEigenvalue k • ⇑(lapEigenbasis G k) := by
  have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
  have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
  let dC : DecidableEq V := Classical.decEq V
  let rC : DecidableRel G.Adj := Classical.decRel G.Adj
  let Lc : Matrix V V ℝ := @SimpleGraph.lapMatrix V ℝ _ G rC dC _
  have hL_eq : @SimpleGraph.lapMatrix V ℝ _ G instDecAdj instDecEq _ = Lc :=
    lapMatrix_congr_decidable (R := ℝ) G instDecEq dC instDecAdj rC
  let hHc : Lc.IsHermitian := @SimpleGraph.isHermitian_lapMatrix V ℝ _ G rC dC _ _
  let n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let Llin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin Lc
  have hL_symm : Llin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHc
  have hL_ones : Llin ones = 0 := PiLp.ext fun x ↦ by
    simpa [Llin, Lc, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (@SimpleGraph.lapMatrix_mulVec_one_eq_zero V ℝ _ G rC dC _) x
  have hW_inv : ∀ v ∈ W, Llin v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let hLW_symm : (Llin.restrict hW_inv).IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := hne; have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let lam : Fin n → ℝ := fun j ↦ if hj : j.val < n - 1 then lamW ⟨j.val, hj⟩ else 0
  let Bdesc := lapEigenbasisDescPos G hpos
  have hBk : ∀ j : Fin n, Bdesc j = if hj : j.val < n - 1 then
      (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V) else (1 / Real.sqrt (n : ℝ)) • ones := fun j ↦ by
    dsimp [Bdesc, lapEigenbasisDescPos]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ j : Fin n, Lc *ᵥ ⇑(Bdesc j) = lam j • ⇑(Bdesc j) := fun j ↦ by
    rw [hBk j]
    by_cases hj : j.val < n - 1
    · simp only [lam, hj, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨j.val, hj⟩))
    · simp only [lam, hj, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp
        (show Llin ((1 / Real.sqrt (n : ℝ)) • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd :=
      (@SimpleGraph.posSemidef_lapMatrix V ℝ _ G rC dC _ _ _ _ _).dotProduct_mulVec_nonneg u
    have heig : Lc *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    change 0 ≤ star u ⬝ᵥ (Lc *ᵥ u) at hpsd
    rwa [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hpsd
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      have hij' : (⟨i.val, hi⟩ : Fin (n - 1)) ≤ ⟨j.val, hj⟩ := hij
      exact hLW_symm.eigenvalues_antitone hm hij'
    · by_cases hi : i.val < n - 1 <;> simp [lam, hi, hj, hlamW_nn]
  have hlap_k : lapEigenbasis G k = Bdesc k.rev := by
    have h1 : lapEigenbasis G k = (lapEigenbasisDescPos G hpos).reindex Fin.revPerm k := by
      unfold lapEigenbasis; split_ifs; rfl
    rw [h1, OrthonormalBasis.reindex_apply]; rfl
  rw [hL_eq, hlap_k, hBeig k.rev, G.ascLapEigenvalue_apply]
  have heig0 : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (G.isHermitian_lapMatrix ℝ) Bdesc lam hlam_anti
      fun j ↦ by rw [lapMatrix_congr_decidable (R := ℝ) G _ dC _ rC]; exact hBeig j
  rw [heig0]

/-- Every basis vector `lapEigenbasis G k` at index `1 ≤ k.val` has coordinate sum `0`. -/
theorem sum_lapEigenbasis_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : Fin (Fintype.card V)} (hk : 1 ≤ k.val) : ∑ v : V, lapEigenbasis G k v = 0 := by
  have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hne : i₀ ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
  have horth : ⟪lapEigenbasis G i₀, lapEigenbasis G k⟫_ℝ = 0 := by
    rw [orthonormal_iff_ite.mp (lapEigenbasis G).orthonormal i₀ k]; simp [hne]
  rw [PiLp.inner_apply] at horth
  simp only [i₀, lapEigenbasis_zero_apply, RCLike.inner_apply, conj_trivial] at horth
  rw [← Finset.sum_mul] at horth
  exact (mul_eq_zero.mp horth).resolve_right
    (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos)))

private lemma vecMulVec_mulVec_orthonormal {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (k j : ι) :
    Matrix.vecMulVec ⇑(z k) ⇑(z k) *ᵥ ⇑(z j) = if k = j then ⇑(z j) else 0 := by
  ext x
  have horth := orthonormal_iff_ite.mp z.orthonormal k j
  rw [PiLp.inner_apply] at horth
  simp only [RCLike.inner_apply, conj_trivial] at horth
  have hdot : ⇑(z k) ⬝ᵥ ⇑(z j) = if k = j then (1 : ℝ) else 0 := by
    simpa [dotProduct, mul_comm] using horth
  have hmul : (Matrix.vecMulVec ⇑(z k) ⇑(z k) *ᵥ ⇑(z j)) x = z k x * (⇑(z k) ⬝ᵥ ⇑(z j)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [hmul, hdot]; by_cases hkj : k = j <;> simp [hkj]

private lemma matrix_eq_sum_vecMulVec_of_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    {A : Matrix V V ℝ} (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (hz : ∀ k : ι, A *ᵥ ⇑(z k) = μ k • ⇑(z k)) :
    A = ∑ k : ι, μ k • Matrix.vecMulVec ⇑(z k) ⇑(z k) := by
  classical
  refine Matrix.toEuclideanLin.injective (z.toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis]
  refine PiLp.ext fun x ↦ ?_
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; rw [hz j, Matrix.sum_mulVec]
  have hsum : (∑ k : ι, (μ k • Matrix.vecMulVec ⇑(z k) ⇑(z k)) *ᵥ ⇑(z j)) =
      ∑ k : ι, if k = j then μ k • ⇑(z j) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mulVec, vecMulVec_mulVec_orthonormal, smul_ite, smul_zero]
  rw [hsum, Finset.sum_ite_eq' Finset.univ j]; simp

private lemma trace_vecMulVec_orthonormal {V ι : Type*} [Fintype V] [Fintype ι]
    (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (k : ι) :
    (Matrix.vecMulVec ⇑(z k) ⇑(z k)).trace = 1 := by
  have hnorm : ‖z k‖ ^ 2 = 1 := by rw [z.orthonormal.1 k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq, Real.norm_eq_abs] using hnorm

/-- Spectral outer-product decomposition $L = \sum_{k=1}^n \lambda_k z_k z_k^\top$ of
`G.lapMatrix ℝ` in any orthonormal Laplacian eigenbasis matching `G.ascLapEigenvalue`. -/
theorem lapMatrix_eq_sum_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k)) :
    G.lapMatrix ℝ =
      ∑ k : Fin (Fintype.card V), G.ascLapEigenvalue k • Matrix.vecMulVec ⇑(z k) ⇑(z k) :=
  matrix_eq_sum_vecMulVec_of_orthonormalBasis z G.ascLapEigenvalue hz

/-- On a connected graph `G`, the initial eigenvector `z ⟨0, hpos⟩` in any orthonormal Laplacian
eigenbasis matching `G.ascLapEigenvalue` is constant across all vertices. -/
theorem eigenvector_zero_eq_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    {hpos : 0 < Fintype.card V} (u v : V) : z ⟨0, hpos⟩ u = z ⟨0, hpos⟩ v := by
  have : Nonempty V := hconn.nonempty
  have hker : G.lapMatrix ℝ *ᵥ ⇑(z ⟨0, hpos⟩) = 0 := by
    rw [hz ⟨0, hpos⟩, show (⟨0, hpos⟩ : Fin (Fintype.card V)) = ⟨0, Fintype.card_pos⟩ from rfl,
      G.ascLapEigenvalue_zero, zero_smul]
  exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) u v (hconn u v)

/-- On a connected graph `G`, `(z ⟨0, hpos⟩ u) ^ 2 = 1 / Fintype.card V` for any orthonormal
Laplacian eigenbasis `z` matching `G.ascLapEigenvalue`. -/
theorem eigenvector_zero_sq_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    {hpos : 0 < Fintype.card V} (u : V) :
    (z ⟨0, hpos⟩ u) ^ 2 = 1 / (Fintype.card V : ℝ) := by
  have hnorm : ‖z ⟨0, hpos⟩‖ ^ 2 = 1 := by rw [z.orthonormal.1 ⟨0, hpos⟩, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hconst : ∀ x : V, (z ⟨0, hpos⟩ x) ^ 2 = (z ⟨0, hpos⟩ u) ^ 2 := fun x ↦ by
    rw [eigenvector_zero_eq_of_connected hconn z hz x u]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnorm
  exact eq_one_div_of_mul_eq_one_right hnorm

/-- Full Parseval identity for `deltaVec u v` (`u ≠ v`) in any orthonormal basis of
`EuclideanSpace ℝ V`: $\sum_k (z_k(u) - z_k(v))^2 = 2$. -/
theorem sum_sq_sub_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {u v : V} (huv : u ≠ v) :
    ∑ k : ι, (z k u - z k v) ^ 2 = 2 := by
  classical
  let d : EuclideanSpace ℝ V := WithLp.toLp 2 (deltaVec u v)
  have hrepr : ∀ k : ι, z.repr d k = z k u - z k v := fun k ↦ by
    rw [z.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_deltaVec_left u v ⇑(z k)
  calc ∑ k : ι, (z k u - z k v) ^ 2
      = ∑ k : ι, (z.repr d k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k]
    _ = ‖z.repr d‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    _ = ‖d‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∑ x : V, (deltaVec u v x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [d, Real.norm_eq_abs]
    _ = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        deltaVec_apply_left_of_ne huv, deltaVec_apply_right_of_ne huv]
      have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, (deltaVec u v x) ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [deltaVec_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            (Finset.mem_erase.mp hx).1, zero_pow two_ne_zero]
      rw [hrest]; norm_num

/-- General non-harmonic Parseval identity: for any orthonormal basis `z` indexed by
`Fin (Fintype.card V)` whose index-`0` vector is constant across vertices, any distinct vertices
`u ≠ v` satisfy $\sum_{k=2}^n (z_k(u) - z_k(v))^2 = 2$. -/
theorem sum_sq_sub_filter_one_le_of_const_zero {V : Type*} [Fintype V]
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {hpos : 0 < Fintype.card V} (hz₀ : ∀ x y : V, z ⟨0, hpos⟩ x = z ⟨0, hpos⟩ y)
    {u v : V} (huv : u ≠ v) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
      (z k u - z k v) ^ 2 = 2 := by
  have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val) =
      Finset.univ.erase ⟨0, hpos⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun hk ↦ ⟨fun h0 ↦ by rw [h0] at hk; simp at hk, trivial⟩,
      fun ⟨hne, _⟩ ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (Fin.ext h0)⟩
  rw [hfilt]
  have hfull := sum_sq_sub_orthonormalBasis z huv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin (Fintype.card V))),
    hz₀ u v, sub_self, zero_pow two_ne_zero, zero_add] at hfull
  exact hfull

/-- Non-harmonic Parseval identity on a connected graph `G` for any orthonormal Laplacian
eigenbasis `z` matching `G.ascLapEigenvalue`. -/
theorem sum_sq_sub_of_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    {u v : V} (huv : u ≠ v) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
      (z k u - z k v) ^ 2 = 2 :=
  sum_sq_sub_filter_one_le_of_const_zero z (hpos := Fintype.card_pos_iff.mpr ⟨u⟩)
    (eigenvector_zero_eq_of_connected hconn z hz) huv

/-- Non-harmonic Parseval identity for `lapEigenbasis G` on an arbitrary (possibly disconnected)
graph `G`: for any distinct vertices `u ≠ v`, $\sum_{k=2}^n (z_k(u) - z_k(v))^2 = 2$. -/
theorem sum_sq_sub_lapEigenbasis {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
      (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 = 2 := by
  have : Nonempty V := ⟨u⟩
  refine sum_sq_sub_filter_one_le_of_const_zero (lapEigenbasis G) (hpos := Fintype.card_pos)
    (fun x y ↦ ?_) huv
  rw [lapEigenbasis_zero_apply, lapEigenbasis_zero_apply]

end LapEigenbasis

/-! ### 4. Complete Graph Spectrum and Spectral Characterization of $K_n$ -/

section CompleteGraphSpectrum

/-- `G = ⊤` if and only if `G` is isomorphic to `SimpleGraph.completeGraph (Fin (Fintype.card V))`.
-/
theorem eq_top_iff_nonempty_iso_completeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G = ⊤ ↔ Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) := by
  refine ⟨fun htop ↦ htop ▸ ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin V)⟩, fun ⟨φ⟩ ↦ ?_⟩
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  exact fun u v huv ↦ φ.map_rel_iff.mp (φ.injective.ne huv)

/-- Graph isomorphisms preserve the ascending Laplacian eigenvalues. -/
theorem Iso.ascLapEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i : Fin (Fintype.card V)) :
    G.ascLapEigenvalue i = H.ascLapEigenvalue (finCongr (Fintype.card_congr e.toEquiv) i) := by
  classical
  have hlist : List.ofFn (G.isHermitian_lapMatrix ℝ).eigenvalues₀ =
      List.ofFn (H.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
    rw [← (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, e.charpoly_lapMatrix_eq]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hget := congrArg (fun l : List ℝ ↦ l[i.rev.val]?) hlist
  have hiW : i.rev.val < Fintype.card W := hcard ▸ i.rev.isLt
  simp only [List.getElem?_ofFn, i.rev.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  rw [G.ascLapEigenvalue_apply, H.ascLapEigenvalue_apply, hget]
  congr 1; ext; simp [Fin.val_rev, hcard]

/-- Every ascending Laplacian eigenvalue of `⊤ : SimpleGraph V` at `1 ≤ i.val` equals `|V|`. -/
theorem ascLapEigenvalue_top_of_one_le {V : Type*} [Fintype V] {i : Fin (Fintype.card V)}
    (hi : 1 ≤ i.val) : (⊤ : SimpleGraph V).ascLapEigenvalue i = Fintype.card V := by
  classical
  let z := lapEigenbasis (⊤ : SimpleGraph V)
  have heig := lapMatrix_mulVec_lapEigenbasis (⊤ : SimpleGraph V) i
  have hsum : ∑ v : V, z i v = 0 := sum_lapEigenbasis_eq_zero (⊤ : SimpleGraph V) hi
  have htop_mul : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ ⇑(z i) = (Fintype.card V : ℝ) • ⇑(z i) := by
    rw [SimpleGraph.lapMatrix_top, Matrix.sub_mulVec]
    ext v
    have h1 : (Matrix.of (1 : V → V → ℝ) *ᵥ ⇑(z i)) v = ∑ w : V, z i w := by
      simp [Matrix.mulVec, dotProduct]
    have h2 : (((Fintype.card V : Matrix V V ℝ) *ᵥ ⇑(z i)) v) = (Fintype.card V : ℝ) * z i v := by
      have hm : (Fintype.card V : Matrix V V ℝ) = (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) := by
        ext a b
        change Matrix.diagonal (fun _ : V ↦ (Fintype.card V : ℝ)) a b = _
        by_cases hab : a = b <;> simp [hab]
      rw [hm, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
    rw [Pi.sub_apply, h1, hsum, sub_zero, h2, Pi.smul_apply, smul_eq_mul]
  rw [htop_mul] at heig
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp ((WithLp.ofLp_eq_zero 2).ne.2 (z.orthonormal.ne_zero i))
  have hv := congr_fun heig v₀
  simp only [Pi.smul_apply, smul_eq_mul] at hv
  exact mul_right_cancel₀ hv₀ hv.symm

/-- Every ascending Laplacian eigenvalue at `1 ≤ i.val` of a graph isomorphic to
`SimpleGraph.completeGraph (Fin (Fintype.card V))` equals `Fintype.card V`. -/
theorem ascLapEigenvalue_eq_card_of_iso_completeGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hiso : Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))))
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.val) : G.ascLapEigenvalue i = Fintype.card V := by
  rw [(eq_top_iff_nonempty_iso_completeGraph G).mpr hiso]; exact ascLapEigenvalue_top_of_one_le hi

/-- Spectral characterization of complete graphs: for any finite simple graph `G` with at least one
edge, $\lambda_2(G) = \dots = \lambda_n(G)$ holds if and only if `G` is isomorphic to
`SimpleGraph.completeGraph (Fin (Fintype.card V))`. -/
theorem forall_ascLapEigenvalue_eq_iff_iso_completeGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : G.edgeSet.Nonempty) :
    (∀ i j : Fin (Fintype.card V), 1 ≤ i.val → 1 ≤ j.val →
      G.ascLapEigenvalue i = G.ascLapEigenvalue j) ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) := by
  classical
  refine ⟨fun heq ↦ ?_, fun hiso i j hi hj ↦ by
    rw [ascLapEigenvalue_eq_card_of_iso_completeGraph hiso hi,
      ascLapEigenvalue_eq_card_of_iso_completeGraph hiso hj]⟩
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨u₀, v₀, hadj₀⟩ : ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
    induction e₀ using Sym2.ind with | _ a b => exact ⟨a, b, G.mem_edgeSet.mp he₀⟩
  have : Nontrivial V := ⟨u₀, v₀, hadj₀.ne⟩
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hpos : 0 < Fintype.card V := by omega
  let i₀ : Fin (Fintype.card V) := ⟨0, hpos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, hn2⟩
  let c : ℝ := G.ascLapEigenvalue i₁
  have hlam_eq : ∀ k ∈ Finset.univ.erase i₀, G.ascLapEigenvalue k = c := fun k hk ↦
    heq k i₁ (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)) le_rfl
  let z := lapEigenbasis G
  have hL_decomp := lapMatrix_eq_sum_vecMulVec G z (lapMatrix_mulVec_lapEigenbasis G)
  have htr : (G.lapMatrix ℝ).trace = ((Fintype.card V - 1 : ℕ) : ℝ) * c := by
    rw [hL_decomp, Matrix.trace_sum]
    have htr_term : ∀ k : Fin (Fintype.card V),
        (G.ascLapEigenvalue k • Matrix.vecMulVec ⇑(z k) ⇑(z k)).trace = G.ascLapEigenvalue k :=
      fun k ↦ by rw [Matrix.trace_smul, trace_vecMulVec_orthonormal z k, smul_eq_mul, mul_one]
    simp_rw [htr_term]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), G.ascLapEigenvalue_zero, zero_add,
      Finset.sum_congr rfl hlam_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdeg_u₀ : 0 < G.degree u₀ :=
    Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u₀ v₀).mpr hadj₀⟩
  have htr_pos : 0 < (G.lapMatrix ℝ).trace := by
    rw [G.trace_lapMatrix_eq_sum_degree]
    exact Finset.sum_pos' (fun v _ ↦ Nat.cast_nonneg _)
      ⟨u₀, Finset.mem_univ u₀, Nat.cast_pos.mpr hdeg_u₀⟩
  have hc_pos : 0 < c := pos_of_mul_pos_right (htr ▸ htr_pos) (Nat.cast_nonneg _)
  rw [← eq_top_iff_nonempty_iso_completeGraph, SimpleGraph.eq_top_iff_forall_ne_adj]
  intro u v huv
  have horth_uv : ∑ k : Fin (Fintype.card V), z k u * z k v = 0 := by
    let eu : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single u 1)
    let ev : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single v 1)
    have hrepr : ∀ (w : V) (k : Fin (Fintype.card V)),
        z.repr (WithLp.toLp 2 (Pi.single w 1)) k = z k w := fun w k ↦ by
      rw [z.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, single_dotProduct, one_mul]
    calc ∑ k : Fin (Fintype.card V), z k u * z k v
        = ⟪z.repr eu, z.repr ev⟫_ℝ := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, hrepr u k, hrepr v k, mul_comm]
      _ = ⟪eu, ev⟫_ℝ := z.repr.inner_map_map eu ev
      _ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; simp [eu, ev, huv.symm]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hz0_prod : z i₀ u * z i₀ v = 1 / (Fintype.card V : ℝ) := by
    simp only [z, i₀, lapEigenbasis_zero_apply]
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hn_pos.le]
  have herase_uv : ∑ k ∈ Finset.univ.erase i₀, z k u * z k v = -(1 / (Fintype.card V : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hz0_prod] at horth_uv; linarith
  have hLuv : G.lapMatrix ℝ u v = -c / (Fintype.card V : ℝ) := by
    have hentry := congr_fun (congr_fun hL_decomp u) v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hentry
    rw [hentry, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), G.ascLapEigenvalue_zero,
      zero_mul, zero_add, Finset.sum_congr rfl (fun k hk ↦ by rw [hlam_eq k hk]),
      ← Finset.mul_sum, herase_uv]; ring
  have hLuv_neg : G.lapMatrix ℝ u v < 0 := by
    rw [hLuv, neg_div]; exact neg_lt_zero.mpr (div_pos hc_pos hn_pos)
  by_contra hnot_adj
  have hLuv_zero : G.lapMatrix ℝ u v = 0 := by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv, SimpleGraph.adjMatrix_apply, hnot_adj]
  linarith

end CompleteGraphSpectrum

/-! ### 5. Kirchhoff's Matrix-Tree Theorem -/

section MatrixTree

/-- `G.lapMatrix R` agrees with the unit-weight `SimpleGraph.weightedLapMatrix G 1`. -/
theorem lapMatrix_eq_weightedLapMatrix_one {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix R = SimpleGraph.weightedLapMatrix G 1 := by
  ext i j; rw [SimpleGraph.weightedLapMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.one_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, sub_zero, G.degree_eq_sum_if_adj]
    exact Finset.sum_congr rfl fun k _ ↦ if_congr (G.adj_comm i k) rfl rfl
  · by_cases hadj : G.Adj i j <;>
      simp [hij, hadj, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

/-- The type of spanning trees `G.SpanningTree` of a graph on a finite vertex type is finite. -/
theorem finite_spanningTree {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.SpanningTree := by cases nonempty_fintype V; exact inferInstance

/-- Kirchhoff's Matrix-Tree Theorem (adjugate form): `(G.lapMatrix ℝ).adjugate j i` equals
`Nat.card G.SpanningTree`. -/
theorem adjugate_lapMatrix_eq_card_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (G.lapMatrix ℝ).adjugate j i = (Nat.card G.SpanningTree : ℝ) := by
  rw [lapMatrix_eq_weightedLapMatrix_one G,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) j i]
  have h1 : ∀ F : G.SpanningTree, (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical,
      SimpleGraph.sym2Weight (1 : V → V → ℝ) e) = 1 := fun _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]

/-- Kirchhoff's Matrix-Tree Theorem (`Fintype.card` form). -/
theorem adjugate_lapMatrix_eq_fintypeCard_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.SpanningTree] (i j : V) :
    (G.lapMatrix ℝ).adjugate j i = (Fintype.card G.SpanningTree : ℝ) := by
  rw [adjugate_lapMatrix_eq_card_spanningTree G i j, Nat.card_eq_fintype_card]

/-- Kirchhoff's Matrix-Tree Theorem (signed deleted-minor form) on a linearly ordered vertex type.
-/
theorem cofactor_lapMatrix_eq_card_spanningTree {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (-1 : ℝ) ^ (SimpleGraph.ordRank i + SimpleGraph.ordRank j) *
      ((G.lapMatrix ℝ).submatrix (SimpleGraph.eraseOrderEmb i)
        (SimpleGraph.eraseOrderEmb j)).det = (Nat.card G.SpanningTree : ℝ) := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    add_comm (SimpleGraph.ordRank j) (SimpleGraph.ordRank i), ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  simp [adjugate_lapMatrix_eq_card_spanningTree G i j]

/-- Principal minor specialization of Kirchhoff's Matrix-Tree Theorem. -/
theorem det_submatrix_eraseOrderEmb_self_lapMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.lapMatrix ℝ).submatrix (SimpleGraph.eraseOrderEmb v)
      (SimpleGraph.eraseOrderEmb v)).det = (Nat.card G.SpanningTree : ℝ) := by
  simpa [← two_mul, pow_mul] using cofactor_lapMatrix_eq_card_spanningTree G v v

/-- Every connected finite simple graph admits at least one spanning tree. -/
theorem card_spanningTree_pos_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : 0 < Nat.card G.SpanningTree := by
  have : Finite G.SpanningTree := finite_spanningTree G
  have : Nonempty G.SpanningTree := hconn.nonempty_spanningTree
  exact Nat.card_pos

end MatrixTree

/-! ### 6. Pseudoinverse Laplacian $L^+$, $L^{2+}$, and Spectral Decompositions -/

section PseudoinverseLaplacian

/-- The Moore–Penrose pseudoinverse Laplacian $L^+$ of a finite simple graph `G`. -/
noncomputable def lapPseudoInv {V : Type*} [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj; (G.lapMatrix ℝ).pinv

/-- Definitional unfolding of `lapPseudoInv`. -/
theorem lapPseudoInv_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lapPseudoInv G =
      (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj; (G.lapMatrix ℝ).pinv) := by
  unfold lapPseudoInv; rfl

/-- The squared pseudoinverse Laplacian $L^{2+} = (L^+)^2$ of a finite simple graph `G`. -/
noncomputable def lapPseudoInvSq {V : Type*} [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ :=
  lapPseudoInv G * lapPseudoInv G

/-- Definitional unfolding of `lapPseudoInvSq`. -/
theorem lapPseudoInvSq_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lapPseudoInvSq G = lapPseudoInv G * lapPseudoInv G := by
  unfold lapPseudoInvSq; rfl

/-- Product expansion `lapPseudoInvSq G = lapPseudoInv G * lapPseudoInv G`. -/
theorem lapPseudoInvSq_eq_mul {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lapPseudoInvSq G = lapPseudoInv G * lapPseudoInv G := lapPseudoInvSq_def G

/-- Under `[DecidableEq V]`, `lapPseudoInvSq G = (lapPseudoInv G) ^ 2`. -/
theorem lapPseudoInvSq_eq_sq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    lapPseudoInvSq G = (lapPseudoInv G) ^ 2 := (sq (lapPseudoInv G)).symm

/-- Under `[DecidableEq V]` and `[DecidableRel G.Adj]`, `lapPseudoInv G = (G.lapMatrix ℝ).pinv`. -/
@[simp, grind =]
theorem lapPseudoInv_eq_pinv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : lapPseudoInv G = (G.lapMatrix ℝ).pinv := by
  rw [lapPseudoInv_def]; exact congrArg Matrix.pinv (lapMatrix_congr_decidable (R := ℝ) G _ _ _ _)

/-- `lapPseudoInv G` agrees with `(G.lapMatrix ℝ).hermitianPseudoInverse`. -/
theorem lapPseudoInv_eq_hermitianPseudoInverse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapPseudoInv G = (G.lapMatrix ℝ).hermitianPseudoInverse := by
  rw [lapPseudoInv_eq_pinv]
  have hMP := Matrix.isMoorePenroseInverse_pinv (G.lapMatrix ℝ)
  exact Matrix.eq_hermitianPseudoInverse_of_penrose (G.isHermitian_lapMatrix ℝ)
    hMP.1 hMP.2.1 hMP.2.2.1 hMP.2.2.2

/-- `lapPseudoInv G` is the Moore–Penrose `{1,2,3,4}`-inverse of `G.lapMatrix ℝ`. -/
theorem isMoorePenroseInverse_lapMatrix_lapPseudoInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.IsMoorePenroseInverse (G.lapMatrix ℝ) (lapPseudoInv G) := by
  rw [lapPseudoInv_eq_pinv]; exact Matrix.isMoorePenroseInverse_pinv (G.lapMatrix ℝ)

/-- First Moore–Penrose equation `L * L^+ * L = L` for `lapPseudoInv G`. -/
theorem lapMatrix_mul_lapPseudoInv_mul_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * lapPseudoInv G * G.lapMatrix ℝ = G.lapMatrix ℝ :=
  (isMoorePenroseInverse_lapMatrix_lapPseudoInv G).1

/-- Second Moore–Penrose equation `L^+ * L * L^+ = L^+` for `lapPseudoInv G`. -/
theorem lapPseudoInv_mul_lapMatrix_mul_lapPseudoInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapPseudoInv G * G.lapMatrix ℝ * lapPseudoInv G = lapPseudoInv G :=
  (isMoorePenroseInverse_lapMatrix_lapPseudoInv G).2.1

/-- `lapPseudoInv G` is Hermitian. -/
theorem isHermitian_lapPseudoInv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInv G).IsHermitian := by
  classical
  rw [lapPseudoInv_eq_hermitianPseudoInverse]
  exact Matrix.isHermitian_hermitianPseudoInverse (G.lapMatrix ℝ)

/-- `lapPseudoInv G` is symmetric. -/
theorem isSymm_lapPseudoInv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInv G).IsSymm := Matrix.isHermitian_iff_isSymm.mp (isHermitian_lapPseudoInv G)

/-- `lapPseudoInv G` is positive semidefinite. -/
theorem posSemidef_lapPseudoInv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInv G).PosSemidef := by
  classical
  rw [lapPseudoInv_eq_hermitianPseudoInverse]
  exact Matrix.posSemidef_hermitianPseudoInverse (G.posSemidef_lapMatrix ℝ)

/-- `lapPseudoInvSq G` is symmetric. -/
theorem isSymm_lapPseudoInvSq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInvSq G).IsSymm := by
  rw [Matrix.IsSymm, lapPseudoInvSq_eq_mul, Matrix.transpose_mul, (isSymm_lapPseudoInv G).eq]

/-- `lapPseudoInvSq G` is Hermitian. -/
theorem isHermitian_lapPseudoInvSq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInvSq G).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_lapPseudoInvSq G)

/-- `lapPseudoInvSq G` is positive semidefinite. -/
theorem posSemidef_lapPseudoInvSq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapPseudoInvSq G).PosSemidef := by
  have hmul : lapPseudoInvSq G = (lapPseudoInv G)ᴴ * lapPseudoInv G := by
    rw [lapPseudoInvSq_eq_mul, (isHermitian_lapPseudoInv G).eq]
  rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self (lapPseudoInv G)

/-- `G.lapMatrix ℝ` and `lapPseudoInv G` commute. -/
theorem lapMatrix_mul_lapPseudoInv_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ * lapPseudoInv G = lapPseudoInv G * G.lapMatrix ℝ := by
  rw [lapPseudoInv_eq_hermitianPseudoInverse]
  exact (Matrix.commute_hermitianPseudoInverse (G.lapMatrix ℝ)).eq

/-- `lapPseudoInv G` annihilates the all-ones vector: `lapPseudoInv G *ᵥ 1 = 0`. -/
@[simp]
theorem lapPseudoInv_mulVec_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lapPseudoInv G *ᵥ (1 : V → ℝ) = 0 := by
  classical
  rw [← lapPseudoInv_mul_lapMatrix_mul_lapPseudoInv G, Matrix.mul_assoc,
    lapMatrix_mul_lapPseudoInv_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    G.lapMatrix_mulVec_one_eq_zero ℝ, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- `lapPseudoInvSq G` annihilates the all-ones vector: `lapPseudoInvSq G *ᵥ 1 = 0`. -/
@[simp]
theorem lapPseudoInvSq_mulVec_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lapPseudoInvSq G *ᵥ (1 : V → ℝ) = 0 := by
  rw [lapPseudoInvSq_eq_mul, ← Matrix.mulVec_mulVec, lapPseudoInv_mulVec_one, Matrix.mulVec_zero]

/-- Every row of `lapPseudoInvSq G` sums to `0`. -/
theorem sum_lapPseudoInvSq_row_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    ∑ v : V, lapPseudoInvSq G u v = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (lapPseudoInvSq_mulVec_one G) u

/-- Identity $(L^+)^2 = (L^2)^+$ equating `lapPseudoInvSq G` with `((G.lapMatrix ℝ) ^ 2).pinv`. -/
theorem lapPseudoInvSq_eq_pinv_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapPseudoInvSq G = ((G.lapMatrix ℝ) ^ 2).pinv := by
  symm
  rw [lapPseudoInvSq_eq_sq, Matrix.pinv_eq_iff_isMoorePenroseInverse,
    Matrix.isMoorePenroseInverse_iff]
  let L := G.lapMatrix ℝ; let P := lapPseudoInv G
  have hcomm : L * P = P * L := lapMatrix_mul_lapPseudoInv_comm G
  have hLPL : L * P * L = L := lapMatrix_mul_lapPseudoInv_mul_lapMatrix G
  have hPLP : P * L * P = P := lapPseudoInv_mul_lapMatrix_mul_lapPseudoInv G
  have hLP_herm : (L * P).IsHermitian := (isMoorePenroseInverse_lapMatrix_lapPseudoInv G).2.2.1
  have hL2P2 : L ^ 2 * P ^ 2 = (L * P) * (L * P) := by
    calc L ^ 2 * P ^ 2 = L * ((L * P) * P) := by simp only [sq, Matrix.mul_assoc]
      _ = L * ((P * L) * P) := by rw [hcomm]
      _ = (L * P) * (L * P) := by simp only [Matrix.mul_assoc]
  have hP2L2 : P ^ 2 * L ^ 2 = (L * P) * (L * P) := by
    calc P ^ 2 * L ^ 2 = P * ((P * L) * L) := by simp only [sq, Matrix.mul_assoc]
      _ = P * ((L * P) * L) := by rw [← hcomm]
      _ = (P * L) * (P * L) := by simp only [Matrix.mul_assoc]
      _ = (L * P) * (L * P) := by rw [hcomm]
  have hLP_sq_herm : ((L * P) * (L * P)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hLP_herm.eq]
  refine ⟨?_, ?_, hL2P2 ▸ hLP_sq_herm, hP2L2 ▸ hLP_sq_herm⟩
  · calc L ^ 2 * P ^ 2 * L ^ 2 = (L * P) * (L * P * L) * L := by
          rw [hL2P2, sq]; simp only [Matrix.mul_assoc]
      _ = L ^ 2 := by rw [hLPL, hLPL, sq]
  · calc P ^ 2 * L ^ 2 * P ^ 2 = (P * L) * (P * L * P) * P := by
          rw [hP2L2, sq, hcomm]; simp only [Matrix.mul_assoc]
      _ = P ^ 2 := by rw [hPLP, hPLP, sq]

/-- Action of `lapPseudoInv G` on any orthonormal Laplacian eigenbasis `z` of a connected graph. -/
theorem lapPseudoInv_mulVec_eigenvector_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    (k : Fin (Fintype.card V)) :
    lapPseudoInv G *ᵥ ⇑(z k) =
      (if 1 ≤ k.val then (G.ascLapEigenvalue k)⁻¹ else 0) • ⇑(z k) := by
  by_cases hk : 1 ≤ k.val
  · simp only [hk, ↓reduceIte]
    have hlam_ne : G.ascLapEigenvalue k ≠ 0 := (ascLapEigenvalue_pos_of_connected hconn hk).ne'
    calc lapPseudoInv G *ᵥ ⇑(z k)
        = (G.ascLapEigenvalue k)⁻¹ • (lapPseudoInv G *ᵥ (G.lapMatrix ℝ *ᵥ ⇑(z k))) := by
          rw [hz k, Matrix.mulVec_smul, inv_smul_smul₀ hlam_ne]
      _ = (G.ascLapEigenvalue k)⁻¹ • ((G.ascLapEigenvalue k)⁻¹ •
            ((lapPseudoInv G * G.lapMatrix ℝ * G.lapMatrix ℝ) *ᵥ ⇑(z k))) := by
          conv_lhs => enter [2, 2, 2]; rw [← inv_smul_smul₀ hlam_ne ⇑(z k), ← hz k]
          simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (G.ascLapEigenvalue k)⁻¹ • ⇑(z k) := by
          rw [← lapMatrix_mul_lapPseudoInv_comm G, lapMatrix_mul_lapPseudoInv_mul_lapMatrix,
            hz k, inv_smul_smul₀ hlam_ne]
  · simp only [hk, ↓reduceIte, zero_smul]
    have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
    rw [show k = ⟨0, hpos⟩ from Fin.ext (Nat.eq_zero_of_not_pos (by omega))]
    obtain ⟨v₀⟩ := hconn.nonempty
    have hconst : ⇑(z ⟨0, hpos⟩) = z ⟨0, hpos⟩ v₀ • (1 : V → ℝ) := by
      ext x; simp [eigenvector_zero_eq_of_connected hconn z hz x v₀]
    rw [hconst, Matrix.mulVec_smul, lapPseudoInv_mulVec_one, smul_zero]

/-- Spectral decomposition $L^+ = \sum_{k=2}^n \lambda_k^{-1} z_k z_k^\top$ of `lapPseudoInv G` on
a connected graph `G` in any orthonormal Laplacian eigenbasis matching `G.ascLapEigenvalue`. -/
theorem lapPseudoInv_eq_sum_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k)) :
    lapPseudoInv G =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ • Matrix.vecMulVec ⇑(z k) ⇑(z k) := by
  rw [matrix_eq_sum_vecMulVec_of_orthonormalBasis z _
    (lapPseudoInv_mulVec_eigenvector_of_connected hconn z hz), Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Spectral decomposition $L^{2+} = \sum_{k=2}^n \lambda_k^{-2} z_k z_k^\top$ of
`lapPseudoInvSq G` on a connected graph `G` in any orthonormal Laplacian eigenbasis matching
`G.ascLapEigenvalue`. -/
theorem lapPseudoInvSq_eq_sum_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k)) :
    lapPseudoInvSq G =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        ((G.ascLapEigenvalue k)⁻¹ ^ 2) • Matrix.vecMulVec ⇑(z k) ⇑(z k) := by
  have heig_sq : ∀ k : Fin (Fintype.card V), lapPseudoInvSq G *ᵥ ⇑(z k) =
      (if 1 ≤ k.val then (G.ascLapEigenvalue k)⁻¹ ^ 2 else 0) • ⇑(z k) := fun k ↦ by
    rw [lapPseudoInvSq_eq_mul, ← Matrix.mulVec_mulVec,
      lapPseudoInv_mulVec_eigenvector_of_connected hconn z hz k, Matrix.mulVec_smul,
      lapPseudoInv_mulVec_eigenvector_of_connected hconn z hz k, smul_smul]
    split_ifs <;> simp [sq]
  rw [matrix_eq_sum_vecMulVec_of_orthonormalBasis z _ heig_sq, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- On a connected graph `G`, `G.lapMatrix ℝ * lapPseudoInv G = Matrix.centeringProj V`. -/
theorem lapMatrix_mul_lapPseudoInv_eq_centeringProj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.lapMatrix ℝ * lapPseudoInv G = Matrix.centeringProj V := by
  let z := lapEigenbasis G
  refine Matrix.toEuclideanLin.injective (z.toBasis.ext fun k ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis]; refine PiLp.ext fun x ↦ ?_
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  have hact : ((G.lapMatrix ℝ * lapPseudoInv G) *ᵥ ⇑(z k)) x =
      ((if 1 ≤ k.val then (G.ascLapEigenvalue k)⁻¹ * G.ascLapEigenvalue k else 0) • ⇑(z k)) x := by
    rw [← Matrix.mulVec_mulVec,
      lapPseudoInv_mulVec_eigenvector_of_connected hconn z (lapMatrix_mulVec_lapEigenbasis G) k,
      Matrix.mulVec_smul, lapMatrix_mulVec_lapEigenbasis G k, smul_smul]
    change (((if 1 ≤ k.val then (G.ascLapEigenvalue k)⁻¹ else 0) * G.ascLapEigenvalue k) •
      ⇑(z k)) x = _
    split_ifs <;> simp
  rw [hact]
  by_cases hk : 1 ≤ k.val
  · have hsum : ∑ v : V, z k v = 0 := sum_lapEigenbasis_eq_zero G hk
    simp only [hk, ↓reduceIte, inv_mul_cancel₀ (ascLapEigenvalue_pos_of_connected hconn hk).ne',
      one_smul, Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hsum]
  · have : Nonempty V := hconn.nonempty
    have hk0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos (by omega))
    have hconst : ⇑(z ⟨0, Fintype.card_pos⟩) =
        (1 / Real.sqrt (Fintype.card V) : ℝ) • (1 : V → ℝ) := by
      ext v
      simp only [z, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact lapEigenbasis_zero_apply G v
    simp only [hk, ↓reduceIte, zero_smul, Pi.zero_apply]
    rw [hk0, hconst, Matrix.mulVec_smul, Matrix.centeringProj_mulVec_one, smul_zero, Pi.zero_apply]

/-- On a connected graph `G`, `lapPseudoInv G *ᵥ deltaVec u v` solves `L *ᵥ f = deltaVec u v`. -/
theorem lapMatrix_mulVec_lapPseudoInv_deltaVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (u v : V) :
    G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ deltaVec u v) = deltaVec u v := by
  rw [Matrix.mulVec_mulVec, lapMatrix_mul_lapPseudoInv_eq_centeringProj hconn]
  exact Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V (sum_deltaVec u v)

/-- On a connected graph `G`, `(lapPseudoInv G).trace = ∑_{k ≥ 1} (G.ascLapEigenvalue k)⁻¹`. -/
theorem trace_lapPseudoInv {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    (lapPseudoInv G).trace =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ := by
  classical
  rw [lapPseudoInv_eq_sum_vecMulVec hconn (lapEigenbasis G) (lapMatrix_mulVec_lapEigenbasis G),
    Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.trace_smul, trace_vecMulVec_orthonormal, smul_eq_mul, mul_one]

/-- On a connected graph `G`, `(lapPseudoInvSq G).trace = ∑_{k ≥ 1} (G.ascLapEigenvalue k)⁻¹ ^ 2`.
-/
theorem trace_lapPseudoInvSq {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    (lapPseudoInvSq G).trace =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ ^ 2 := by
  classical
  rw [lapPseudoInvSq_eq_sum_vecMulVec hconn (lapEigenbasis G) (lapMatrix_mulVec_lapEigenbasis G),
    Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.trace_smul, trace_vecMulVec_orthonormal, smul_eq_mul, mul_one]

/-- On a connected graph `G`, the ascending eigenvalues of `lapPseudoInv G` are
$0, \lambda_n^{-1}, \lambda_{n-1}^{-1}, \dots, \lambda_2^{-1}$. -/
theorem ascEigenvalues_lapPseudoInv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (k : Fin (Fintype.card V)) :
    (isHermitian_lapPseudoInv G).eigenvalues₀ k.rev =
      if hk : 1 ≤ k.val then
        (G.ascLapEigenvalue ⟨Fintype.card V - k.val,
          Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk⟩)⁻¹
      else 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Nat.zero_lt_of_lt k.isLt
  let σ : Fin n ≃ Fin n :=
    { toFun := fun m ↦ if hm : m.val = 0 then ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
        else ⟨m.val - 1, by omega⟩
      invFun := fun j ↦ if hj : j.val < n - 1 then ⟨j.val + 1, by omega⟩ else ⟨0, hn_pos⟩
      left_inv := fun m ↦ by
        by_cases hm : m.val = 0
        · ext; simp [hm]
        · have hlt : m.val - 1 < n - 1 := by have := m.isLt; omega
          ext; simp [hm, hlt]; omega
      right_inv := fun j ↦ by
        by_cases hj : j.val < n - 1
        · ext; simp [hj]
        · ext; simp [hj]; omega }
  let B := (lapEigenbasis G).reindex σ
  let lam : Fin n → ℝ := fun j ↦
    if hj : j.val < n - 1 then (G.ascLapEigenvalue ⟨j.val + 1, by omega⟩)⁻¹ else 0
  have hBeig : ∀ j : Fin n, lapPseudoInv G *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    rw [show B j = lapEigenbasis G (σ.symm j) from OrthonormalBasis.reindex_apply _ _ _,
      lapPseudoInv_mulVec_eigenvector_of_connected hconn (lapEigenbasis G)
        (lapMatrix_mulVec_lapEigenbasis G) (σ.symm j)]
    by_cases hj : j.val < n - 1
    · rw [show σ.symm j = ⟨j.val + 1, by omega⟩ by simp [σ, hj]]; simp [lam, hj]
    · rw [show σ.symm j = ⟨0, hn_pos⟩ by simp [σ, hj]]; simp [lam, hj]
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      have hle_ij : (⟨i.val + 1, by omega⟩ : Fin n) ≤ ⟨j.val + 1, by omega⟩ :=
        Nat.add_le_add_right hij 1
      exact inv_anti₀ (ascLapEigenvalue_pos_of_connected hconn (by simp))
        (G.ascLapEigenvalue_mono hle_ij)
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact inv_nonneg.mpr (G.ascLapEigenvalue_nonneg _)
      · simp [lam, hi, hj]
  rw [eigenvalues₀_eq_of_orthonormalBasis_antitone (isHermitian_lapPseudoInv G) B lam hlam_anti
    hBeig]
  by_cases hk : 1 ≤ k.val
  · have hrev_lt : k.rev.val < n - 1 := by simp [Fin.val_rev, n]; omega
    simp only [lam, hrev_lt, ↓reduceDIte, hk]; congr 2; ext; simp [Fin.val_rev, n]; omega
  · have hrev_nlt : ¬ k.rev.val < n - 1 := by simp [Fin.val_rev, n]; omega
    simp only [lam, hrev_nlt, ↓reduceDIte, hk]

end PseudoinverseLaplacian

/-! ### 7. Biharmonic Distance, Metric Structure, and Isomorphism Invariance -/

section BiharmonicDistance

/-- The squared biharmonic distance $d_B^2(u, v) = L_{uu}^{2+} + L_{vv}^{2+} - 2 L_{uv}^{2+}$. -/
noncomputable def biharmonicDistSq {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ :=
  lapPseudoInvSq G u u + lapPseudoInvSq G v v - 2 * lapPseudoInvSq G u v

/-- Definitional unfolding of `biharmonicDistSq`. -/
theorem biharmonicDistSq_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDistSq G u v =
      lapPseudoInvSq G u u + lapPseudoInvSq G v v - 2 * lapPseudoInvSq G u v := by
  unfold biharmonicDistSq; rfl

/-- The biharmonic distance $d_B(u, v) = \sqrt{L_{uu}^{2+} + L_{vv}^{2+} - 2 L_{uv}^{2+}}$. -/
noncomputable def biharmonicDist {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ :=
  Real.sqrt (biharmonicDistSq G u v)

/-- Definitional unfolding of `biharmonicDist`. -/
theorem biharmonicDist_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDist G u v = Real.sqrt (biharmonicDistSq G u v) := by
  unfold biharmonicDist; rfl

/-- Quadratic form representation `biharmonicDistSq G u v = δ_{uv}ᵀ L^{2+} δ_{uv}`. -/
theorem biharmonicDistSq_eq_dotProduct {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDistSq G u v = deltaVec u v ⬝ᵥ (lapPseudoInvSq G *ᵥ deltaVec u v) :=
  (biharmonicDistSq_def G u v).trans
    (dotProduct_deltaVec_mulVec_deltaVec (isSymm_lapPseudoInvSq G) u v).symm

/-- Euclidean norm-squared representation `biharmonicDistSq G u v = ‖L^+ δ_{uv}‖₂ ^ 2`. -/
theorem biharmonicDistSq_eq_norm_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDistSq G u v = ‖WithLp.toLp 2 (lapPseudoInv G *ᵥ deltaVec u v)‖ ^ 2 := by
  rw [biharmonicDistSq_eq_dotProduct, lapPseudoInvSq_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_lapPseudoInv G).eq,
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq, Real.norm_eq_abs]

/-- Squared biharmonic distance is nonnegative for all vertex pairs. -/
theorem biharmonicDistSq_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    0 ≤ biharmonicDistSq G u v := by rw [biharmonicDistSq_eq_norm_sq]; positivity

/-- Euclidean norm representation `biharmonicDist G u v = ‖L^+ δ_{uv}‖₂`. -/
theorem biharmonicDist_eq_norm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDist G u v = ‖WithLp.toLp 2 (lapPseudoInv G *ᵥ deltaVec u v)‖ := by
  rw [biharmonicDist_def, biharmonicDistSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Squaring `biharmonicDist G u v` recovers `biharmonicDistSq G u v`. -/
@[simp]
theorem sq_biharmonicDist_eq_biharmonicDistSq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) : (biharmonicDist G u v) ^ 2 = biharmonicDistSq G u v := by
  rw [biharmonicDist_def, Real.sq_sqrt (biharmonicDistSq_nonneg G u v)]

/-- Fundamental squared biharmonic distance equation
$d_B^2(u, v) = L_{uu}^{2+} + L_{vv}^{2+} - 2 L_{uv}^{2+}$. -/
theorem biharmonicDist_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (biharmonicDist G u v) ^ 2 =
      lapPseudoInvSq G u u + lapPseudoInvSq G v v - 2 * lapPseudoInvSq G u v :=
  (sq_biharmonicDist_eq_biharmonicDistSq G u v).trans (biharmonicDistSq_def G u v)

/-- Biharmonic distance is nonnegative. -/
theorem biharmonicDist_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    0 ≤ biharmonicDist G u v := by rw [biharmonicDist_eq_norm]; exact norm_nonneg _

/-- Squared biharmonic distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem biharmonicDistSq_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    biharmonicDistSq G u u = 0 := by
  rw [biharmonicDistSq_eq_norm_sq, deltaVec_self, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero,
    zero_pow two_ne_zero]

/-- Biharmonic distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem biharmonicDist_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    biharmonicDist G u u = 0 := by
  rw [biharmonicDist_eq_norm, deltaVec_self, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero]

/-- Symmetry of squared biharmonic distance. -/
theorem biharmonicDistSq_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDistSq G u v = biharmonicDistSq G v u := by
  rw [biharmonicDistSq_eq_norm_sq, biharmonicDistSq_eq_norm_sq, deltaVec_symm v u,
    Matrix.mulVec_neg, WithLp.toLp_neg, norm_neg]

/-- Symmetry of biharmonic distance: $d_B(u, v) = d_B(v, u)$. -/
theorem biharmonicDist_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    biharmonicDist G u v = biharmonicDist G v u := by
  rw [biharmonicDist_def, biharmonicDist_def, biharmonicDistSq_symm]

/-- Triangle inequality for biharmonic distance: $d_B(u, w) \le d_B(u, v) + d_B(v, w)$. -/
theorem biharmonicDist_triangle {V : Type*} [Fintype V] (G : SimpleGraph V) (u v w : V) :
    biharmonicDist G u w ≤ biharmonicDist G u v + biharmonicDist G v w := by
  rw [biharmonicDist_eq_norm, biharmonicDist_eq_norm, biharmonicDist_eq_norm,
    ← deltaVec_add_deltaVec u v w, Matrix.mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Nullity of squared biharmonic distance on a connected graph. -/
theorem biharmonicDistSq_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) : biharmonicDistSq G u v = 0 ↔ u = v := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ biharmonicDistSq_self G u⟩
  rw [biharmonicDistSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  have hvec : lapPseudoInv G *ᵥ deltaVec u v = 0 := congrArg WithLp.ofLp h0
  have hd : deltaVec u v = 0 := by
    rw [← lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v, hvec, Matrix.mulVec_zero]
  exact deltaVec_eq_zero_iff.mp hd

/-- Metric nullity of biharmonic distance on a connected graph: `biharmonicDist G u v = 0 ↔ u = v`.
-/
theorem biharmonicDist_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) : biharmonicDist G u v = 0 ↔ u = v := by
  rw [biharmonicDist_def, Real.sqrt_eq_zero (biharmonicDistSq_nonneg G u v),
    biharmonicDistSq_eq_zero_iff hconn u v]

/-- On a connected graph, distinct vertices have strictly positive biharmonic distance. -/
theorem biharmonicDist_pos_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) : 0 < biharmonicDist G u v :=
  lt_of_le_of_ne (biharmonicDist_nonneg G u v)
    (Ne.symm (mt (biharmonicDist_eq_zero_iff hconn u v).mp huv))

private lemma pinv_reindex_self {V W : Type*} [Fintype V] [Fintype W] (σ : V ≃ W)
    (A : Matrix V V ℝ) : (A.reindex σ σ).pinv = A.pinv.reindex σ σ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hMP := Matrix.isMoorePenroseInverse_pinv A
  have hmul : ∀ M N : Matrix V V ℝ, M.reindex σ σ * N.reindex σ σ = (M * N).reindex σ σ :=
    fun M N ↦ Matrix.ext fun i j ↦ Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  have hherm : ∀ {M : Matrix V V ℝ}, M.IsHermitian → (M.reindex σ σ).IsHermitian := fun hM ↦
    Matrix.ext fun i j ↦ by
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hM.apply (σ.symm i) (σ.symm j)
  exact ⟨by rw [hmul, hmul, hMP.1], by rw [hmul, hmul, hMP.2.1],
    by rw [hmul]; exact hherm hMP.2.2.1, by rw [hmul]; exact hherm hMP.2.2.2⟩

private lemma reindex_lapMatrix_iso_real {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv = H.lapMatrix ℝ := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hdeg : G.degree (e.toEquiv.symm u) = H.degree u := e.symm.degree_eq u
  have heq : (e.toEquiv.symm u = e.toEquiv.symm v) ↔ (u = v) := e.toEquiv.symm.injective.eq_iff
  have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_rel_iff
  congr 1
  · by_cases h : u = v <;> simp [h, hdeg, mt heq.mp]
  · by_cases h : H.Adj u v <;> simp [h, hadj.mpr, mt hadj.mp]

/-- Graph isomorphisms intertwine the entries of `lapPseudoInv`. -/
theorem Iso.lapPseudoInv_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    lapPseudoInv G u v = lapPseudoInv H (e u) (e v) := by
  classical
  rw [lapPseudoInv_eq_pinv, lapPseudoInv_eq_pinv, ← reindex_lapMatrix_iso_real e,
    pinv_reindex_self, Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1 <;> exact (e.toEquiv.symm_apply_apply _).symm

/-- Graph isomorphisms intertwine the entries of `lapPseudoInvSq`. -/
theorem Iso.lapPseudoInvSq_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    lapPseudoInvSq G u v = lapPseudoInvSq H (e u) (e v) := by
  rw [lapPseudoInvSq_eq_mul, lapPseudoInvSq_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv e.toEquiv _ _ fun w ↦ ?_
  rw [Iso.lapPseudoInv_apply e u w, Iso.lapPseudoInv_apply e w v]; rfl

/-- Graph isomorphism invariance of squared biharmonic distance. -/
theorem Iso.biharmonicDistSq_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    biharmonicDistSq G u v = biharmonicDistSq H (e u) (e v) := by
  simp only [biharmonicDistSq_def, Iso.lapPseudoInvSq_apply e]

/-- Graph isomorphism invariance of biharmonic distance. -/
theorem Iso.biharmonicDist_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    biharmonicDist G u v = biharmonicDist H (e u) (e v) := by
  rw [biharmonicDist_def, biharmonicDist_def, Iso.biharmonicDistSq_eq e]

end BiharmonicDistance

/-! ### 8. Biharmonic Index and Complete-Graph Verification -/

section BiharmonicIndex

/-- The biharmonic index $B(G) = \frac{1}{2} \sum_{u \in V} \sum_{v \in V} d_B^2(u, v)$ of a finite
simple graph `G`. -/
noncomputable def biharmonicIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (biharmonicDist G u v) ^ 2

/-- Definitional unfolding of `biharmonicIndex`. -/
theorem biharmonicIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    biharmonicIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (biharmonicDist G u v) ^ 2 := by
  unfold biharmonicIndex; rfl

/-- Expression for `biharmonicIndex G` in terms of `biharmonicDistSq`. -/
theorem biharmonicIndex_eq_sum_biharmonicDistSq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    biharmonicIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, biharmonicDistSq G u v := by
  simp_rw [biharmonicIndex_def, sq_biharmonicDist_eq_biharmonicDistSq]

/-- The biharmonic index of every finite simple graph is nonnegative. -/
theorem biharmonicIndex_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ biharmonicIndex G := by rw [biharmonicIndex_def]; positivity

/-- Graph isomorphism invariance of the biharmonic index. -/
theorem Iso.biharmonicIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    biharmonicIndex G = biharmonicIndex H := by
  rw [biharmonicIndex_def, biharmonicIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by rw [Iso.biharmonicDist_eq e u v]; rfl

/-- Concrete benchmark evaluation on the connected complete graph `⊤ : SimpleGraph (Fin 2)`:
$d_B(0, 1) = \frac{\sqrt{2}}{2}$ and $B(K_2) = \frac{1}{2}$. -/
theorem biharmonicDist_top_fin_two :
    biharmonicDist (⊤ : SimpleGraph (Fin 2)) 0 1 = Real.sqrt 2 / 2 ∧
      biharmonicIndex (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  let z := lapEigenbasis (⊤ : SimpleGraph (Fin 2))
  have hsq := lapPseudoInvSq_eq_sum_vecMulVec hconn z
    (lapMatrix_mulVec_lapEigenbasis (⊤ : SimpleGraph (Fin 2)))
  have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card (Fin 2)) ↦ 1 ≤ k.val) =
      ({⟨1, by decide⟩} : Finset (Fin (Fintype.card (Fin 2)))) := by ext k; fin_cases k <;> simp
  have hlam1 : (⊤ : SimpleGraph (Fin 2)).ascLapEigenvalue ⟨1, by decide⟩ = 2 := by
    simpa using ascLapEigenvalue_top_of_one_le (V := Fin 2) (i := ⟨1, by decide⟩) le_rfl
  have hz_diff : (z ⟨1, by decide⟩ 0 - z ⟨1, by decide⟩ 1) ^ 2 = 2 := by
    have hp := sum_sq_sub_lapEigenbasis (⊤ : SimpleGraph (Fin 2)) (u := 0) (v := 1) (by decide)
    rwa [hfilt, Finset.sum_singleton] at hp
  have hd_sq : biharmonicDistSq (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 / 2 := by
    rw [biharmonicDistSq_eq_dotProduct, hsq, hfilt, Finset.sum_singleton, hlam1,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_deltaVec_mulVec_deltaVec (by rw [Matrix.IsSymm, Matrix.transpose_vecMulVec])]
    simp only [Matrix.vecMulVec_apply]; nlinarith [hz_diff]
  have hd : biharmonicDist (⊤ : SimpleGraph (Fin 2)) 0 1 = Real.sqrt 2 / 2 := by
    rw [biharmonicDist_def, hd_sq, Real.sqrt_div zero_le_one, Real.sqrt_one,
      div_eq_mul_inv, ← Real.sqrt_inv]
    have h1 : (1 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using h1
  refine ⟨hd, ?_⟩
  rw [biharmonicIndex_eq_sum_biharmonicDistSq, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, biharmonicDistSq_self, biharmonicDistSq_self,
    biharmonicDistSq_symm _ 1 0, hd_sq]
  norm_num

end BiharmonicIndex

end Papers.arxiv_2110_02656
