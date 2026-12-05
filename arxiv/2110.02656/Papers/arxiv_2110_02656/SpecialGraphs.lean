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

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2110_02656.DistanceCharacterizations

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Biharmonic Distance of Special Graph Families

Applications of the spectral characterization of `biharmonicDist` to graph complements, Cartesian
products, finite abelian Cayley graphs, and hypercubes $Q_n$, proved under standard Lean axioms.

## Main declarations

- Complements (`lapMatrix_compl`, `ascLapEigenvalue_compl`,
  `biharmonicDist_compl_eq_sqrt_sum_eigenbasis`, `biharmonicDist_compl_eq_sqrt_sum_lapEigenbasis`).
- Cartesian products (`vecKron`, `lapMatrix_boxProd`, `lapMatrix_boxProd_mulVec_vecKron`,
  `kronOrthonormalBasis`, `charpoly_lapMatrix_boxProd`, `roots_charpoly_lapMatrix_boxProd`,
  `connected_boxProd_iff`, `ascLapEigenvalue_add_pos_iff_of_connected`,
  `biharmonicDist_boxProd_eq_sqrt_sum_eigenbasis`,
  `biharmonicDist_boxProd_eq_sqrt_sum_lapEigenbasis`).
- Cayley graphs (`groupCharEquivAddChar`, `groupCharFinset`, `cayleyAdjEig`,
  `adjMatrix_mulCayley_mulVec_char`, `charpoly_adjMatrix_mulCayley_complex`,
  `isRegularOfDegree_mulCayley`, `lapMatrix_mulCayley_eq`, `lapMatrix_mulCayley_mulVec_char`,
  `biharmonicDistSq_mulCayley`, `biharmonicDist_mulCayley`,
  `cayley_literal_formula_counterexample_zmod2`, `cayley_complex_square_counterexample_zmod3`).
- Hypercubes $Q_n$ (`hypercubeGraph`, `connected_hypercubeGraph`, `hypercubeGenFinset`,
  `hypercubeGraph_iso_mulCayley`, `hypercubeChar`, `hypercubeChar_bijective`,
  `cayleyAdjEig_hypercubeChar`, `biharmonicDistSq_hypercubeGraph`, `biharmonicDist_hypercubeGraph`,
  `biharmonicDist_hypercubeGraph_eq_sqrt_two_div`,
  `hypercube_literal_formula_counterexample_one`, `hypercube_literal_formula_counterexample_two`).

## Source correspondence

Corresponds to Section 5 (``, lines 447–524) of `Biharmonic-Distance.tex`:
- Theorem 5.1 (``): `lapMatrix_compl`, `ascLapEigenvalue_compl`,
  `biharmonicDist_compl_eq_sqrt_sum_eigenbasis`, `biharmonicDist_compl_eq_sqrt_sum_lapEigenbasis`.
- Lemma 5.2 (``) & Theorem 5.3 (``): `vecKron`, `lapMatrix_boxProd`,
  `lapMatrix_boxProd_mulVec_vecKron`, `kronOrthonormalBasis`, `charpoly_lapMatrix_boxProd`,
  `roots_charpoly_lapMatrix_boxProd`, `connected_boxProd_iff`,
  `biharmonicDist_boxProd_eq_sqrt_sum_eigenbasis`,
  `biharmonicDist_boxProd_eq_sqrt_sum_lapEigenbasis`.
- Lemma 5.4 (``), line 490, & Theorem 5.5 (``):
  `adjMatrix_mulCayley_mulVec_char`, `charpoly_adjMatrix_mulCayley_complex`,
  `isRegularOfDegree_mulCayley`, `lapMatrix_mulCayley_eq`, `lapMatrix_mulCayley_mulVec_char`,
  `biharmonicDist_mulCayley`, `cayley_literal_formula_counterexample_zmod2`,
  `cayley_complex_square_counterexample_zmod3`.
- Remark 5.1 (``) & Corollary 5.6 (``): `hypercubeGraph`,
  `hypercubeGenFinset`, `hypercubeGraph_iso_mulCayley`, `hypercubeChar`,
  `hypercubeChar_bijective`, `cayleyAdjEig_hypercubeChar`, `biharmonicDist_hypercubeGraph`,
  `hypercube_literal_formula_counterexample_one`, `hypercube_literal_formula_counterexample_two`.

## Formalization Notes

1. `arXiv:2110.02656`, Section 5.3, Theorem 5.5 (``, lines 491–494) omits $|\Gamma|^{-1}$
   inside the square root and writes $(\chi(u) - \chi(v))^2$ instead of $|\chi(u) - \chi(v)|^2$:
   `cayley_literal_formula_counterexample_zmod2` ($K_2$: $\sqrt{2}/2$ vs $1$) and
   `cayley_complex_square_counterexample_zmod3` ($K_3$: $d_B^2 = 2/9$ vs $-2/3 < 0$).
2. `arXiv:2110.02656`, Section 5.3, Corollary 5.6 (``, lines 512–523) omits $2^{-n}$:
   `hypercube_literal_formula_counterexample_one` ($Q_1$: $\sqrt{2}/2$ vs $1$) and
   `hypercube_literal_formula_counterexample_two` ($Q_2$: $\sqrt{5}/4$ vs $\sqrt{5}/2$).
-/

public section

open scoped BigOperators InnerProductSpace Kronecker Matrix Polynomial

namespace Papers.arxiv_2110_02656

/-! ### 0. Private Spectral Helpers -/

section SpectralHelpers

private lemma charpoly_eq_prod_of_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (A : Matrix V V ℝ) (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    (lam : ι → ℝ) (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    A.charpoly = ∏ k : ι, (Polynomial.X - Polynomial.C (lam k)) := by
  classical
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by ext i j; simp [LinearMap.toMatrix_apply,
    T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal lam := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = lam j • B j := PiLp.ext fun x ↦ by
      simpa [T, Matrix.toLpLin_apply] using congr_fun (hBeig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  rw [← hT_std, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T B.toBasis, hT_B,
    Matrix.charpoly_diagonal]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [charpoly_eq_prod_of_orthonormalBasis A B lam hBeig, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]; simp
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma vecMulVec_mulVec_orthonormal {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (k j : ι) :
    Matrix.vecMulVec ⇑(z k) ⇑(z k) *ᵥ ⇑(z j) = if k = j then ⇑(z j) else 0 := by
  ext x; have horth := orthonormal_iff_ite.mp z.orthonormal k j
  rw [PiLp.inner_apply] at horth; simp only [RCLike.inner_apply, conj_trivial] at horth
  have hdot : ⇑(z k) ⬝ᵥ ⇑(z j) = if k = j then (1 : ℝ) else 0 := by
    simpa [dotProduct, mul_comm] using horth
  rw [show (Matrix.vecMulVec ⇑(z k) ⇑(z k) *ᵥ ⇑(z j)) x = z k x * (⇑(z k) ⬝ᵥ ⇑(z j)) by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc], hdot]
  by_cases hkj : k = j <;> simp [hkj]

private lemma matrix_eq_sum_vecMulVec_of_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    {A : Matrix V V ℝ} (z : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (hz : ∀ k : ι, A *ᵥ ⇑(z k) = μ k • ⇑(z k)) :
    A = ∑ k : ι, μ k • Matrix.vecMulVec ⇑(z k) ⇑(z k) := by
  classical
  refine Matrix.toEuclideanLin.injective (z.toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis]; refine PiLp.ext fun x ↦ ?_
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; rw [hz j, Matrix.sum_mulVec]
  have hsum : (∑ k : ι, (μ k • Matrix.vecMulVec ⇑(z k) ⇑(z k)) *ᵥ ⇑(z j)) =
      ∑ k : ι, if k = j then μ k • ⇑(z j) else 0 := Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_orthonormal, smul_ite, smul_zero]
  rw [hsum, Finset.sum_ite_eq' Finset.univ j]; simp

private lemma biharmonicDistSq_eq_sum_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (hBeig : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(B k) = lam k • ⇑(B k)) (u v : V) :
    biharmonicDistSq G u v =
      ∑ k ∈ Finset.univ.filter (fun k : ι ↦ lam k ≠ 0), (lam k)⁻¹ ^ 2 * (B k u - B k v) ^ 2 := by
  classical
  have hP_eig : ∀ k : ι, lapPseudoInv G *ᵥ ⇑(B k) =
      (if lam k ≠ 0 then (lam k)⁻¹ else 0) • ⇑(B k) := fun k ↦ by
    by_cases hk : lam k ≠ 0
    · split_ifs
      calc lapPseudoInv G *ᵥ ⇑(B k)
          = (lam k)⁻¹ • (lapPseudoInv G *ᵥ (G.lapMatrix ℝ *ᵥ ⇑(B k))) := by
            rw [hBeig k, Matrix.mulVec_smul, inv_smul_smul₀ hk]
        _ = (lam k)⁻¹ • ((lam k)⁻¹ •
              ((lapPseudoInv G * G.lapMatrix ℝ * G.lapMatrix ℝ) *ᵥ ⇑(B k))) := by
            conv_lhs => enter [2, 2, 2]; rw [← inv_smul_smul₀ hk ⇑(B k), ← hBeig k]
            simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (lam k)⁻¹ • ⇑(B k) := by
            rw [← lapMatrix_mul_lapPseudoInv_comm G, lapMatrix_mul_lapPseudoInv_mul_lapMatrix,
              hBeig k, inv_smul_smul₀ hk]
    · split_ifs; rw [zero_smul]; obtain ⟨v₀⟩ := hconn.nonempty
      have hker : G.lapMatrix ℝ *ᵥ ⇑(B k) = 0 := by rw [hBeig k, not_not.mp hk, zero_smul]
      have hconst : ⇑(B k) = B k v₀ • (1 : V → ℝ) := by
        ext x; simpa using (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) x v₀
          (hconn.preconnected x v₀)
      rw [hconst, Matrix.mulVec_smul, lapPseudoInv_mulVec_one, smul_zero]
  have hQ_eig : ∀ k : ι, lapPseudoInvSq G *ᵥ ⇑(B k) =
      (if lam k ≠ 0 then (lam k)⁻¹ ^ 2 else 0) • ⇑(B k) := fun k ↦ by
    rw [lapPseudoInvSq_eq_mul, ← Matrix.mulVec_mulVec, hP_eig k, Matrix.mulVec_smul,
      hP_eig k, smul_smul]; by_cases hk : lam k ≠ 0 <;> simp [hk, sq]
  have hQ_decomp : lapPseudoInvSq G = ∑ k ∈ Finset.univ.filter (fun k : ι ↦ lam k ≠ 0),
      ((lam k)⁻¹ ^ 2) • Matrix.vecMulVec ⇑(B k) ⇑(B k) := by
    rw [matrix_eq_sum_vecMulVec_of_orthonormalBasis B _ hQ_eig, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [biharmonicDistSq_eq_dotProduct, hQ_decomp, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_deltaVec_mulVec_deltaVec (by rw [Matrix.IsSymm, Matrix.transpose_vecMulVec])]
  simp only [Matrix.vecMulVec_apply]; ring

end SpectralHelpers

/-! ### 1. Complement of a Graph -/

section GraphComplement

private lemma degree_compl_real {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (Gᶜ.degree u : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree u : ℝ) := by
  rw [SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.degree_eq_sum_if_adj]
  have hterm : ∀ v : V, (if Gᶜ.Adj u v then (1 : ℝ) else 0) =
      (1 : ℝ) - (if u = v then 1 else 0) - (if G.Adj u v then 1 else 0) := fun v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  simp_rw [hterm, Finset.sum_sub_distrib]; simp

/-- Laplacian matrix of the complement graph $G^c$:
$L(G^c) = |V| I - L(G) - J$, where $J$ is the all-ones matrix. -/
theorem lapMatrix_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Gᶜ.lapMatrix ℝ = (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) -
      G.lapMatrix ℝ - Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
  ext u v; simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, mul_one, degree_compl_real G u]
    ring
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

private noncomputable def complIdxEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun k := if hk : k.val = 0 then ⟨0, k.pos⟩ else ⟨n - k.val, Nat.sub_lt k.pos (by omega)⟩
  invFun k := if hk : k.val = 0 then ⟨0, k.pos⟩ else ⟨n - k.val, Nat.sub_lt k.pos (by omega)⟩
  left_inv k := by
    by_cases hk : k.val = 0; · simp only [hk, ↓reduceDIte]; ext; simp [hk]
    · have hne : n - k.val ≠ 0 := by have := k.isLt; omega
      simp only [hk, ↓reduceDIte, hne]; ext; dsimp; omega
  right_inv k := by
    by_cases hk : k.val = 0; · simp only [hk, ↓reduceDIte]; ext; simp [hk]
    · have hne : n - k.val ≠ 0 := by have := k.isLt; omega
      simp only [hk, ↓reduceDIte, hne]; ext; dsimp; omega

private lemma complIdxEquiv_apply_zero (n : ℕ) (hn : 0 < n) :
    complIdxEquiv n ⟨0, hn⟩ = ⟨0, hn⟩ := by simp [complIdxEquiv]

private lemma complIdxEquiv_apply_ne {n : ℕ} {k : Fin n} (hk : k.val ≠ 0) :
    complIdxEquiv n k = ⟨n - k.val, Nat.sub_lt k.pos (Nat.pos_of_ne_zero hk)⟩ := by
  simp [complIdxEquiv, hk]

private lemma compl_eigenvector_of_const_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    {hpos : 0 < Fintype.card V}
    (hz0 : ∀ x, z ⟨0, hpos⟩ x = 1 / Real.sqrt (Fintype.card V))
    (k : Fin (Fintype.card V)) :
    Gᶜ.lapMatrix ℝ *ᵥ ⇑(z k) =
      (if k.val = 0 then 0 else (Fintype.card V : ℝ) - G.ascLapEigenvalue k) • ⇑(z k) := by
  by_cases hk : k.val = 0
  · split_ifs; rw [zero_smul]; have hk0 : k = ⟨0, hpos⟩ := Fin.ext hk
    have hconst : ⇑(z k) = (1 / Real.sqrt (Fintype.card V) : ℝ) • (1 : V → ℝ) := by
      ext x; simp [hk0, hz0 x]
    rw [hconst, Matrix.mulVec_smul, Gᶜ.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  · split_ifs
    have hne0 : (⟨0, hpos⟩ : Fin (Fintype.card V)) ≠ k := fun h ↦ hk (congrArg Fin.val h).symm
    have horth : ⟪z ⟨0, hpos⟩, z k⟫_ℝ = 0 := by
      rw [orthonormal_iff_ite.mp z.orthonormal ⟨0, hpos⟩ k]; simp [hne0]
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial, hz0, ← Finset.sum_mul] at horth
    have hsum : ∑ x : V, z k x = 0 := (mul_eq_zero.mp horth).resolve_right
      (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos)))
    have hJ : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ ⇑(z k) = 0 := by
      ext x; simp [Matrix.mulVec, dotProduct, hsum]
    rw [lapMatrix_compl, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hz k, hJ, sub_zero, sub_smul]

/-- Ascending Laplacian eigenvalues of the complement graph $G^c$:
for every $1 \le k < |V|$, $\lambda_k(G^c) = |V| - \lambda_{|V| - k}(G)$ in 0-based indexing. -/
theorem ascLapEigenvalue_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : Fin (Fintype.card V)} (hk : 1 ≤ k.val) :
    Gᶜ.ascLapEigenvalue k = (Fintype.card V : ℝ) -
      G.ascLapEigenvalue ⟨Fintype.card V - k.val, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) hk⟩ := by
  classical
  have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt k.isLt
  have : Nonempty V := Fintype.card_pos_iff.mp hpos; let z := lapEigenbasis G
  have heig := compl_eigenvector_of_const_zero G z (lapMatrix_mulVec_lapEigenbasis G)
    (lapEigenbasis_zero_apply G)
  have hnonneg : ∀ m : Fin (Fintype.card V), m.val ≠ 0 →
      0 ≤ (Fintype.card V : ℝ) - G.ascLapEigenvalue m := fun m hm ↦ by
    have hpsd := (Gᶜ.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg ⇑(z m)
    have hm_eig := heig m; simp only [hm, ↓reduceIte] at hm_eig
    have hnorm : ⇑(z m) ⬝ᵥ ⇑(z m) = 1 := by
      have h1 : ‖z m‖ ^ 2 = 1 := by rw [z.orthonormal.1 m, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, sq, Real.norm_eq_abs] using h1
    change 0 ≤ star ⇑(z m) ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ ⇑(z m)) at hpsd
    rw [star_trivial, hm_eig, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hpsd; exact hpsd
  let e := (complIdxEquiv (Fintype.card V)).trans Fin.revPerm; let B := z.reindex e
  let lam : Fin (Fintype.card V) → ℝ := fun j ↦ if j.rev.val = 0 then 0
    else (Fintype.card V : ℝ) - G.ascLapEigenvalue (complIdxEquiv (Fintype.card V) j.rev)
  have hBeig : ∀ j : Fin (Fintype.card V), Gᶜ.lapMatrix ℝ *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    rw [show B j = z (e.symm j) from OrthonormalBasis.reindex_apply z e j]
    change Gᶜ.lapMatrix ℝ *ᵥ ⇑(z (complIdxEquiv (Fintype.card V) j.rev)) = _
    rw [heig]; dsimp only [lam]
    by_cases hj : j.rev.val = 0
    · have h0 : (complIdxEquiv (Fintype.card V) j.rev).val = 0 := by
        rw [show j.rev = ⟨0, hpos⟩ from Fin.ext hj, complIdxEquiv_apply_zero (Fintype.card V) hpos]
      split_ifs; rfl
    · have hne : (complIdxEquiv (Fintype.card V) j.rev).val ≠ 0 := by
        rw [complIdxEquiv_apply_ne hj]; dsimp; have := j.rev.isLt; omega
      split_ifs with h0
      · exact absurd h0 hne
      · rfl
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    have hrev_le : j.rev.val ≤ i.rev.val := Fin.rev_le_rev.mpr hij; dsimp only [lam]
    by_cases hj : j.rev.val = 0
    · by_cases hi : i.rev.val = 0
      · split_ifs; exact le_rfl
      · split_ifs; refine hnonneg _ ?_
        rw [complIdxEquiv_apply_ne hi]; dsimp; have := i.rev.isLt; omega
    · have hi : i.rev.val ≠ 0 := by omega
      split_ifs; have hjlt := j.rev.isLt; have hilt := i.rev.isLt
      have hsub_le : complIdxEquiv (Fintype.card V) i.rev ≤
          complIdxEquiv (Fintype.card V) j.rev := by
        rw [complIdxEquiv_apply_ne hj, complIdxEquiv_apply_ne hi]; exact Fin.mk_le_mk.mpr (by omega)
      linarith [G.ascLapEigenvalue_mono hsub_le]
  rw [Gᶜ.ascLapEigenvalue_apply,
    eigenvalues₀_eq_of_orthonormalBasis_antitone (Gᶜ.isHermitian_lapMatrix ℝ) B lam hlam_anti hBeig]
  have hk0 : k.val ≠ 0 := by omega
  dsimp only [lam]; simp only [Fin.rev_rev, hk0, ↓reduceIte, complIdxEquiv_apply_ne hk0]

/-- Spectral formula for the biharmonic distance in a connected complement graph $G^c$ with
respect to any orthonormal eigenbasis `z` of $L(G)$ whose index-$0$ vector is the constant unit
vector $|V|^{-1/2}\mathbf{1}$. -/
theorem biharmonicDist_compl_eq_sqrt_sum_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : Gᶜ.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    (hz0 : ∀ x, z ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ x =
      1 / Real.sqrt (Fintype.card V)) (u v : V) :
    biharmonicDist Gᶜ u v =
      Real.sqrt (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        ((Fintype.card V : ℝ) - G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦
    if k.val = 0 then 0 else (Fintype.card V : ℝ) - G.ascLapEigenvalue k
  have hlam_ne : ∀ k : Fin (Fintype.card V), lam k ≠ 0 ↔ 1 ≤ k.val := fun k ↦ by
    dsimp only [lam]; by_cases hk : 1 ≤ k.val
    · have hk0 : k.val ≠ 0 := by omega
      have hσ : 1 ≤ Fintype.card V - k.val := by have := k.isLt; omega
      have hk_rev_lt : Fintype.card V - k.val < Fintype.card V := Nat.sub_lt hpos hk
      have hc := ascLapEigenvalue_compl G (k := ⟨Fintype.card V - k.val, hk_rev_lt⟩) hσ
      have heig_pos := ascLapEigenvalue_pos_of_connected hconn
        (i := ⟨Fintype.card V - k.val, hk_rev_lt⟩) hσ
      have hk_eq : (⟨Fintype.card V - (Fintype.card V - k.val),
          Nat.sub_lt hpos hσ⟩ : Fin (Fintype.card V)) = k := Fin.ext (Nat.sub_sub_self k.isLt.le)
      rw [hk_eq] at hc; simp only [hk0, ↓reduceIte]; exact iff_of_true (by linarith) hk
    · have hk0 : k.val = 0 := by omega
      simp only [hk0, ↓reduceIte]; exact iff_of_false (by simp) (by omega)
  have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ lam k ≠ 0) =
      Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val) := by ext k; simp [hlam_ne k]
  rw [biharmonicDist_def, biharmonicDistSq_eq_sum_orthonormalBasis hconn z lam
    (compl_eigenvector_of_const_zero G z hz hz0) u v, hfilt]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k.val ≠ 0 := by have := (Finset.mem_filter.mp hk).2; omega
  dsimp only [lam]; simp only [hk0, ↓reduceIte]

/-- Spectral formula for the biharmonic distance in a connected complement graph $G^c$ specialized
to the canonical eigenbasis `lapEigenbasis G`. -/
theorem biharmonicDist_compl_eq_sqrt_sum_lapEigenbasis {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : Gᶜ.Connected) (u v : V) :
    biharmonicDist Gᶜ u v =
      Real.sqrt (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        ((Fintype.card V : ℝ) - G.ascLapEigenvalue k)⁻¹ ^ 2 *
          (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2) := by
  classical
  have : Nonempty V := hconn.nonempty
  exact biharmonicDist_compl_eq_sqrt_sum_eigenbasis hconn (lapEigenbasis G)
    (lapMatrix_mulVec_lapEigenbasis G) (lapEigenbasis_zero_apply G) u v

end GraphComplement

/-! ### 2. Cartesian Product of Two Graphs -/

section CartesianProduct

/-- Vector Kronecker product `(x ⊗ y)(u₁, u₂) = x(u₁) * y(u₂)`. -/
@[expose] def vecKron {V₁ V₂ : Type*} (x : V₁ → ℝ) (y : V₂ → ℝ) : V₁ × V₂ → ℝ :=
  fun p ↦ x p.1 * y p.2

/-- Definitional unfolding of `vecKron`. -/
theorem vecKron_def {V₁ V₂ : Type*} (x : V₁ → ℝ) (y : V₂ → ℝ) :
    vecKron x y = fun p ↦ x p.1 * y p.2 := rfl

/-- Pointwise evaluation of `vecKron`. -/
@[simp, grind =]
theorem vecKron_apply {V₁ V₂ : Type*} (x : V₁ → ℝ) (y : V₂ → ℝ) (p : V₁ × V₂) :
    vecKron x y p = x p.1 * y p.2 := rfl

private lemma kronecker_mulVec_vecKron {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) (x : V₁ → ℝ) (y : V₂ → ℝ) :
    (A ⊗ₖ B) *ᵥ vecKron x y = vecKron (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨i₁, i₂⟩; simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, vecKron_apply,
    Fintype.sum_prod_type]
  calc ∑ j₁ : V₁, ∑ j₂ : V₂, A i₁ j₁ * B i₂ j₂ * (x j₁ * y j₂)
      = ∑ j₁ : V₁, ∑ j₂ : V₂, (A i₁ j₁ * x j₁) * (B i₂ j₂ * y j₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ j₁ : V₁, A i₁ j₁ * x j₁) * (∑ j₂ : V₂, B i₂ j₂ * y j₂) := by rw [Finset.sum_mul_sum]

/-- Laplacian matrix of a Cartesian box product of two finite simple graphs:
$L(G_1 \square G_2) = L(G_1) \otimes I_{n_2} + I_{n_1} \otimes L(G_2)$. -/
theorem lapMatrix_boxProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj] :
    (G₁ □ G₂).lapMatrix ℝ =
      G₁.lapMatrix ℝ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) ⊗ₖ G₂.lapMatrix ℝ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [SimpleGraph.lapMatrix, Matrix.add_apply, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply, SimpleGraph.boxProd_adj]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2
    have hdeg : ((G₁ □ G₂).degree (i₁, i₂) : ℝ) = (G₁.degree i₁ : ℝ) + (G₂.degree i₂ : ℝ) := by
      exact_mod_cast G₁.degree_boxProd (H := G₂) (i₁, i₂)
    simp only [↓reduceIte, SimpleGraph.irrefl, false_and, or_self, sub_zero, mul_one, one_mul]
    convert hdeg
  · subst h1; by_cases hadj : G₂.Adj i₂ j₂ <;> simp [h2, hadj]
  · subst h2; by_cases hadj : G₁.Adj i₁ j₁ <;> simp [h1, hadj]
  · simp [h1, h2]

/-- Vector Kronecker product of Laplacian eigenvectors of $G_1$ and $G_2$ is an eigenvector of
$L(G_1 \square G_2)$ with eigenvalue $\mu_1 + \mu_2$. -/
theorem lapMatrix_boxProd_mulVec_vecKron {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    {x : V₁ → ℝ} {y : V₂ → ℝ} {μ₁ μ₂ : ℝ}
    (hx : G₁.lapMatrix ℝ *ᵥ x = μ₁ • x) (hy : G₂.lapMatrix ℝ *ᵥ y = μ₂ • y) :
    (G₁ □ G₂).lapMatrix ℝ *ᵥ vecKron x y = (μ₁ + μ₂) • vecKron x y := by
  rw [lapMatrix_boxProd, Matrix.add_mulVec, kronecker_mulVec_vecKron, kronecker_mulVec_vecKron,
    Matrix.one_mulVec, Matrix.one_mulVec, hx, hy]
  ext ⟨u₁, u₂⟩; simp only [Pi.add_apply, Pi.smul_apply, vecKron_apply, smul_eq_mul]; ring

/-- Tensor product of two orthonormal bases `z₁` of `EuclideanSpace ℝ V₁` and `z₂` of
`EuclideanSpace ℝ V₂`, yielding an orthonormal basis of `EuclideanSpace ℝ (V₁ × V₂)`. -/
noncomputable def kronOrthonormalBasis {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι₁] [Fintype ι₂] (z₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (z₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) :
    OrthonormalBasis (ι₁ × ι₂) ℝ (EuclideanSpace ℝ (V₁ × V₂)) := by
  classical
  let bvec : ι₁ × ι₂ → EuclideanSpace ℝ (V₁ × V₂) := fun p ↦
    WithLp.toLp 2 (vecKron ⇑(z₁ p.1) ⇑(z₂ p.2))
  have horth : Orthonormal ℝ bvec := by
    rw [orthonormal_iff_ite]; intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, bvec, vecKron_apply, Fintype.sum_prod_type]
    have hprod : ∑ u₁ : V₁, ∑ u₂ : V₂, (z₁ j₁ u₁ * z₂ j₂ u₂) * (z₁ i₁ u₁ * z₂ i₂ u₂) =
        ⟪z₁ i₁, z₁ j₁⟫_ℝ * ⟪z₂ i₂, z₂ j₂⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hprod, orthonormal_iff_ite.mp z₁.orthonormal i₁ j₁,
      orthonormal_iff_ite.mp z₂.orthonormal i₂ j₂]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  have hcard : Fintype.card (ι₁ × ι₂) = Module.finrank ℝ (EuclideanSpace ℝ (V₁ × V₂)) := by
    have h1 : Fintype.card ι₁ = Fintype.card V₁ := by
      simpa [finrank_euclideanSpace] using (Module.finrank_eq_card_basis z₁.toBasis).symm
    have h2 : Fintype.card ι₂ = Fintype.card V₂ := by
      simpa [finrank_euclideanSpace] using (Module.finrank_eq_card_basis z₂.toBasis).symm
    rw [Fintype.card_prod, h1, h2, finrank_euclideanSpace, Fintype.card_prod]
  exact OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

/-- Pointwise evaluation of `kronOrthonormalBasis`. -/
theorem kronOrthonormalBasis_apply {V₁ V₂ ι₁ ι₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι₁] [Fintype ι₂] (z₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (z₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) (i : ι₁) (j : ι₂) (u₁ : V₁) (u₂ : V₂) :
    kronOrthonormalBasis z₁ z₂ (i, j) (u₁, u₂) = z₁ i u₁ * z₂ j u₂ := by
  dsimp [kronOrthonormalBasis]; rw [OrthonormalBasis.coe_mk]; rfl

/-- Characteristic polynomial factorization for the Laplacian matrix of $G_1 \square G_2$:
its eigenvalues counted with multiplicity are `G₁.ascLapEigenvalue i + G₂.ascLapEigenvalue j`. -/
theorem charpoly_lapMatrix_boxProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel (G₁ □ G₂).Adj] :
    ((G₁ □ G₂).lapMatrix ℝ).charpoly =
      ∏ p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂),
        (Polynomial.X - Polynomial.C (G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2)) := by
  classical
  let B := kronOrthonormalBasis (lapEigenbasis G₁) (lapEigenbasis G₂)
  have hBeig : ∀ p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂),
      (G₁ □ G₂).lapMatrix ℝ *ᵥ ⇑(B p) =
        (G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2) • ⇑(B p) := fun p ↦ by
    have hBp : ⇑(B p) = vecKron ⇑(lapEigenbasis G₁ p.1) ⇑(lapEigenbasis G₂ p.2) := by
      ext ⟨u₁, u₂⟩; exact kronOrthonormalBasis_apply _ _ p.1 p.2 u₁ u₂
    rw [hBp]; exact lapMatrix_boxProd_mulVec_vecKron
      (lapMatrix_mulVec_lapEigenbasis G₁ p.1) (lapMatrix_mulVec_lapEigenbasis G₂ p.2)
  exact charpoly_eq_prod_of_orthonormalBasis ((G₁ □ G₂).lapMatrix ℝ) B _ hBeig

/-- Multiset of Laplacian eigenvalues (roots of the characteristic polynomial) of $G_1 \square G_2$.
-/
theorem roots_charpoly_lapMatrix_boxProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel (G₁ □ G₂).Adj] :
    ((G₁ □ G₂).lapMatrix ℝ).charpoly.roots =
      Multiset.map (fun p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) ↦
        G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2) Finset.univ.val := by
  rw [charpoly_lapMatrix_boxProd, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]; simp

/-- A Cartesian box product $G_1 \square G_2$ is connected if and only if both factors are
connected. -/
theorem connected_boxProd_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    (G₁ □ G₂).Connected ↔ G₁.Connected ∧ G₂.Connected := SimpleGraph.connected_boxProd

/-- On a connected Cartesian product $G_1 \square G_2$, the product Laplacian eigenvalue
$\lambda_i(G_1) + \lambda_j(G_2)$ is strictly positive if and only if $(i, j) \ne (0, 0)$ in
0-based indexing. -/
theorem ascLapEigenvalue_add_pos_iff_of_connected {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hconn : (G₁ □ G₂).Connected)
    (p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂)) :
    0 < G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2 ↔ p.1.val ≠ 0 ∨ p.2.val ≠ 0 := by
  obtain ⟨hconn₁, hconn₂⟩ := connected_boxProd_iff.mp hconn
  have hz1 := ascLapEigenvalue_eq_zero_iff_of_connected hconn₁ p.1
  have hz2 := ascLapEigenvalue_eq_zero_iff_of_connected hconn₂ p.2
  constructor
  · intro hpos; by_contra h0
    have h01 : p.1.val = 0 := by by_contra hne; exact h0 (Or.inl hne)
    have h02 : p.2.val = 0 := by by_contra hne; exact h0 (Or.inr hne)
    rw [hz1.mpr h01, hz2.mpr h02, add_zero] at hpos; exact lt_irrefl 0 hpos
  · rintro (h | h)
    · linarith [ascLapEigenvalue_pos_of_connected hconn₁ (Nat.one_le_iff_ne_zero.mpr h),
        G₂.ascLapEigenvalue_nonneg p.2]
    · linarith [ascLapEigenvalue_pos_of_connected hconn₂ (Nat.one_le_iff_ne_zero.mpr h),
        G₁.ascLapEigenvalue_nonneg p.1]

/-- Spectral formula for the biharmonic distance in a connected Cartesian product $G_1 \square G_2$
with respect to arbitrary orthonormal Laplacian eigenbases `z₁` of $G_1$ and `z₂` of $G_2$
(omitting the zero-eigenvalue index `(0, 0)`). -/
theorem biharmonicDist_boxProd_eq_sqrt_sum_eigenbasis {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hconn : (G₁ □ G₂).Connected)
    (z₁ : OrthonormalBasis (Fin (Fintype.card V₁)) ℝ (EuclideanSpace ℝ V₁))
    (hz₁ : ∀ i, G₁.lapMatrix ℝ *ᵥ ⇑(z₁ i) = G₁.ascLapEigenvalue i • ⇑(z₁ i))
    (z₂ : OrthonormalBasis (Fin (Fintype.card V₂)) ℝ (EuclideanSpace ℝ V₂))
    (hz₂ : ∀ j, G₂.lapMatrix ℝ *ᵥ ⇑(z₂ j) = G₂.ascLapEigenvalue j • ⇑(z₂ j))
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    biharmonicDist (G₁ □ G₂) (u₁, u₂) (v₁, v₂) = Real.sqrt (∑ p ∈ Finset.univ.filter
        (fun p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) ↦ p.1.val ≠ 0 ∨ p.2.val ≠ 0),
      (G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2)⁻¹ ^ 2 *
        (vecKron ⇑(z₁ p.1) ⇑(z₂ p.2) (u₁, u₂) -
          vecKron ⇑(z₁ p.1) ⇑(z₂ p.2) (v₁, v₂)) ^ 2) := by
  classical
  let _ : DecidableRel (G₁ □ G₂).Adj := Classical.decRel _
  let B := kronOrthonormalBasis z₁ z₂
  let lam : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) → ℝ := fun p ↦
    G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2
  have hBeig : ∀ p, (G₁ □ G₂).lapMatrix ℝ *ᵥ ⇑(B p) = lam p • ⇑(B p) := fun p ↦ by
    have hBp : ⇑(B p) = vecKron ⇑(z₁ p.1) ⇑(z₂ p.2) := by
      ext ⟨x₁, x₂⟩; exact kronOrthonormalBasis_apply z₁ z₂ p.1 p.2 x₁ x₂
    rw [hBp]; exact lapMatrix_boxProd_mulVec_vecKron (hz₁ p.1) (hz₂ p.2)
  have hfilt : Finset.univ.filter
      (fun p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) ↦ lam p ≠ 0) = Finset.univ.filter
        (fun p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) ↦ p.1.val ≠ 0 ∨ p.2.val ≠ 0) := by
    ext p
    have hnonneg := add_nonneg (G₁.ascLapEigenvalue_nonneg p.1) (G₂.ascLapEigenvalue_nonneg p.2)
    have hpos_iff : lam p ≠ 0 ↔ 0 < lam p := ⟨fun h ↦ lt_of_le_of_ne hnonneg h.symm, ne_of_gt⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpos_iff]
    exact ascLapEigenvalue_add_pos_iff_of_connected hconn p
  rw [biharmonicDist_def,
    biharmonicDistSq_eq_sum_orthonormalBasis hconn B lam hBeig (u₁, u₂) (v₁, v₂), hfilt]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show B p (u₁, u₂) = vecKron ⇑(z₁ p.1) ⇑(z₂ p.2) (u₁, u₂) from
      kronOrthonormalBasis_apply z₁ z₂ p.1 p.2 u₁ u₂,
    show B p (v₁, v₂) = vecKron ⇑(z₁ p.1) ⇑(z₂ p.2) (v₁, v₂) from
      kronOrthonormalBasis_apply z₁ z₂ p.1 p.2 v₁ v₂]

/-- Spectral formula for the biharmonic distance in a connected Cartesian product $G_1 \square G_2$
specialized to `lapEigenbasis G₁` and `lapEigenbasis G₂`. -/
theorem biharmonicDist_boxProd_eq_sqrt_sum_lapEigenbasis {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hconn : (G₁ □ G₂).Connected)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    biharmonicDist (G₁ □ G₂) (u₁, u₂) (v₁, v₂) = Real.sqrt (∑ p ∈ Finset.univ.filter
        (fun p : Fin (Fintype.card V₁) × Fin (Fintype.card V₂) ↦ p.1.val ≠ 0 ∨ p.2.val ≠ 0),
      (G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2)⁻¹ ^ 2 *
        (vecKron ⇑(lapEigenbasis G₁ p.1) ⇑(lapEigenbasis G₂ p.2) (u₁, u₂) -
          vecKron ⇑(lapEigenbasis G₁ p.1) ⇑(lapEigenbasis G₂ p.2) (v₁, v₂)) ^ 2) := by
  classical
  exact biharmonicDist_boxProd_eq_sqrt_sum_eigenbasis hconn (lapEigenbasis G₁)
    (lapMatrix_mulVec_lapEigenbasis G₁) (lapEigenbasis G₂) (lapMatrix_mulVec_lapEigenbasis G₂)
    u₁ v₁ u₂ v₂

end CartesianProduct

/-! ### 3. Cayley Graphs of Finite Abelian Groups -/

section CayleyGraph

open scoped ComplexConjugate

/-- Equivalence between complex characters `Γ →* ℂˣ` of a commutative group `Γ` and
`AddChar (Additive Γ) ℂ`. -/
@[expose] def groupCharEquivAddChar {Γ : Type*} [CommGroup Γ] :
    (Γ →* ℂˣ) ≃ AddChar (Additive Γ) ℂ where
  toFun χ := ⟨fun a ↦ (χ a.toMul : ℂ), by simp, fun _ _ ↦ by simp⟩
  invFun ψ :=
    { toFun := fun g ↦ ⟨ψ (Additive.ofMul g), ψ (Additive.ofMul g⁻¹),
        by rw [← ψ.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one, ψ.map_zero_eq_one],
        by rw [← ψ.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one, ψ.map_zero_eq_one]⟩
      map_one' := by ext; simp
      map_mul' := fun g₁ g₂ ↦ by ext; simp [AddChar.map_add_eq_mul] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `groupCharEquivAddChar χ` at `a : Additive Γ`. -/
@[simp, grind =]
theorem groupCharEquivAddChar_apply {Γ : Type*} [CommGroup Γ] (χ : Γ →* ℂˣ) (a : Additive Γ) :
    groupCharEquivAddChar χ a = (χ a.toMul : ℂ) := rfl

/-- Evaluation of `groupCharEquivAddChar.symm ψ` at `g : Γ`. -/
@[simp, grind =]
theorem groupCharEquivAddChar_symm_apply {Γ : Type*} [CommGroup Γ]
    (ψ : AddChar (Additive Γ) ℂ) (g : Γ) :
    ((groupCharEquivAddChar.symm ψ g : ℂˣ) : ℂ) = ψ (Additive.ofMul g) := rfl

private lemma groupCharEquivAddChar_symm_one {Γ : Type*} [CommGroup Γ] :
    groupCharEquivAddChar.symm (1 : AddChar (Additive Γ) ℂ) = (1 : Γ →* ℂˣ) := by ext g; simp

private lemma groupCharEquivAddChar_symm_eq_one_iff {Γ : Type*} [CommGroup Γ]
    (ψ : AddChar (Additive Γ) ℂ) : groupCharEquivAddChar.symm ψ = (1 : Γ →* ℂˣ) ↔ ψ = 1 := by
  rw [← groupCharEquivAddChar_symm_one (Γ := Γ)]; exact groupCharEquivAddChar.symm.injective.eq_iff

/-- Finite set of all complex characters `Γ →* ℂˣ` of a finite abelian group `Γ`, constructed
canonically from `AddChar (Additive Γ) ℂ`. -/
noncomputable def groupCharFinset (Γ : Type*) [CommGroup Γ] [Fintype Γ] : Finset (Γ →* ℂˣ) :=
  let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  (Finset.univ : Finset (AddChar (Additive Γ) ℂ)).map groupCharEquivAddChar.symm.toEmbedding

/-- Definitional unfolding of `groupCharFinset`. -/
theorem groupCharFinset_def (Γ : Type*) [CommGroup Γ] [Fintype Γ] :
    groupCharFinset Γ = (let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
      (Finset.univ : Finset (AddChar (Additive Γ) ℂ)).map groupCharEquivAddChar.symm.toEmbedding) :=
  by unfold groupCharFinset; rfl

/-- Every character `χ : Γ →* ℂˣ` belongs to `groupCharFinset Γ`. -/
theorem mem_groupCharFinset {Γ : Type*} [CommGroup Γ] [Fintype Γ] (χ : Γ →* ℂˣ) :
    χ ∈ groupCharFinset Γ := by
  rw [groupCharFinset_def]; dsimp; rw [Finset.mem_map]
  exact ⟨groupCharEquivAddChar χ, Finset.mem_univ _, groupCharEquivAddChar.left_inv χ⟩

/-- The number of complex characters of a finite abelian group `Γ` equals `Fintype.card Γ`. -/
theorem card_groupCharFinset (Γ : Type*) [CommGroup Γ] [Fintype Γ] :
    (groupCharFinset Γ).card = Fintype.card Γ := by
  let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  let _ : Fintype (Additive Γ) := Fintype.ofFinite (Additive Γ)
  rw [groupCharFinset_def]; dsimp; rw [Finset.card_map, Finset.card_univ]
  have hsub : ∀ (i₁ i₂ : Fintype (AddChar (Additive Γ) ℂ)),
      @Fintype.card _ i₁ = @Fintype.card _ i₂ := fun i₁ i₂ ↦ by rw [Subsingleton.elim i₁ i₂]
  calc @Fintype.card (AddChar (Additive Γ) ℂ) _ = @Fintype.card (AddChar (Additive Γ) ℂ) _ :=
        hsub _ _
    _ = Fintype.card (Additive Γ) := AddChar.card_eq
    _ = Fintype.card Γ := Fintype.card_congr Additive.toMul

/-- Adjacency eigenvalue $\alpha_\chi = \sum_{s \in S} \chi(s)$ associated to a character
$\chi : \Gamma \to \mathbb{C}^*$ on a Cayley generator set $S$. -/
@[expose] noncomputable def cayleyAdjEig {Γ : Type*} [CommGroup Γ] (S : Finset Γ)
    (χ : Γ →* ℂˣ) : ℂ := ∑ s ∈ S, (χ s : ℂ)

/-- Definitional unfolding of `cayleyAdjEig`. -/
theorem cayleyAdjEig_def {Γ : Type*} [CommGroup Γ] (S : Finset Γ) (χ : Γ →* ℂˣ) :
    cayleyAdjEig S χ = ∑ s ∈ S, (χ s : ℂ) := rfl

private lemma norm_char_eq_one {Γ : Type*} [CommGroup Γ] [Finite Γ] (χ : Γ →* ℂˣ) (g : Γ) :
    ‖(χ g : ℂ)‖ = 1 := by
  have : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  simpa using (groupCharEquivAddChar χ).norm_apply (Additive.ofMul g)

/-- When $S$ is closed under inversion on a finite abelian group $\Gamma$, $\alpha_\chi$ has
imaginary part $0$ for every character $\chi$. -/
theorem cayleyAdjEig_im_eq_zero {Γ : Type*} [CommGroup Γ] [Finite Γ] {S : Finset Γ}
    (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (χ : Γ →* ℂˣ) : (cayleyAdjEig S χ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, cayleyAdjEig_def, map_sum]
  refine Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS_inv s hs) (fun _ _ _ _ h ↦ inv_injective h)
    (fun s hs ↦ ⟨s⁻¹, hS_inv s hs, inv_inv s⟩) (fun s _ ↦ ?_)
  have hconj : star (χ s : ℂ) = (χ s : ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_char_eq_one χ s, one_pow, Complex.ofReal_one]
  simpa [Complex.star_def] using hconj

/-- When $S$ is closed under inversion, `cayleyAdjEig S χ` equals the coercion of its real part.
-/
theorem cayleyAdjEig_eq_re {Γ : Type*} [CommGroup Γ] [Finite Γ] {S : Finset Γ}
    (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (χ : Γ →* ℂˣ) :
    cayleyAdjEig S χ = ((cayleyAdjEig S χ).re : ℂ) :=
  Complex.ext rfl (by simp [cayleyAdjEig_im_eq_zero hS_inv χ])

private lemma neighborFinset_mulCayley {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) (g : Γ) :
    (SimpleGraph.mulCayley (S : Set Γ)).neighborFinset g = S.image (fun s ↦ g * s) := by
  ext h; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.mulCayley_adj, Finset.mem_coe,
    Finset.mem_image]
  constructor
  · rintro ⟨_, hh | hh⟩
    · exact ⟨g⁻¹ * h, hh, mul_inv_cancel_left g h⟩
    · exact ⟨g⁻¹ * h, by simpa using hS_inv (h⁻¹ * g) hh, mul_inv_cancel_left g h⟩
  · rintro ⟨s, hs, rfl⟩; have hs1 : s ≠ 1 := fun h1 ↦ hS_one (h1 ▸ hs)
    exact ⟨fun hEq ↦ hs1 (by simpa using congrArg (g⁻¹ * ·) hEq.symm), Or.inl (by simpa using hs)⟩

/-- Every character $\chi : \Gamma \to \mathbb{C}^*$ is an eigenvector of the complex adjacency
matrix of the Cayley graph $G(\Gamma, S)$ with eigenvalue $\alpha_\chi$. -/
theorem adjMatrix_mulCayley_mulVec_char {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) (χ : Γ →* ℂˣ) :
    (SimpleGraph.mulCayley (S : Set Γ)).adjMatrix ℂ *ᵥ (fun g ↦ (χ g : ℂ)) =
      cayleyAdjEig S χ • (fun g ↦ (χ g : ℂ)) := by
  ext g; rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_mulCayley S hS_inv hS_one g,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel h), Pi.smul_apply, smul_eq_mul,
    cayleyAdjEig_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [map_mul, Units.val_mul, mul_comm (χ g : ℂ)]

private noncomputable def charOrthonormalBasis (Γ : Type*) [CommGroup Γ] [Fintype Γ] :
    let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
    OrthonormalBasis (AddChar (Additive Γ) ℂ) ℂ (EuclideanSpace ℂ Γ) := by
  let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  let _ : Fintype (Additive Γ) := Fintype.ofFinite (Additive Γ)
  let n : ℕ := Fintype.card Γ; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  let bvec : AddChar (Additive Γ) ℂ → EuclideanSpace ℂ Γ := fun ψ ↦
    WithLp.toLp 2 (fun g ↦ c * ψ (Additive.ofMul g))
  have horth : Orthonormal ℂ bvec := by
    rw [orthonormal_iff_ite]; intro ψ₁ ψ₂; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, bvec]
    have hc_mul : star c * c = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hc_real : star c = c := by simp [c]
      rw [hc_real, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn_pos.le,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hsum : ∑ g : Γ, (c * ψ₂ (Additive.ofMul g)) *
        (starRingEnd ℂ) (c * ψ₁ (Additive.ofMul g)) = ⟪(ψ₁ : Additive Γ → ℂ), ψ₂⟫ₙ_[ℂ] := by
      rw [RCLike.wInner_cWeight_eq_smul_wInner_one, RCLike.wInner_one_eq_sum]
      simp only [RCLike.inner_apply]
      have hn_card : (Fintype.card (Additive Γ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Fintype.card_congr Additive.toMul
      rw [← NNRat.cast_smul_eq_nnqsmul ℂ, NNRat.cast_inv, NNRat.cast_natCast, hn_card, smul_eq_mul]
      have hreidx : ∑ a : Additive Γ, ψ₂ a * (starRingEnd ℂ) (ψ₁ a) =
          ∑ g : Γ, ψ₂ (Additive.ofMul g) * (starRingEnd ℂ) (ψ₁ (Additive.ofMul g)) :=
        Fintype.sum_equiv Additive.toMul _ _ fun _ ↦ rfl
      rw [hreidx, Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← hc_mul, Complex.star_def, map_mul]; ring
    exact hsum.trans (AddChar.wInner_cWeight_eq_boole ψ₁ ψ₂)
  have hcard : Fintype.card (AddChar (Additive Γ) ℂ) = Module.finrank ℂ (EuclideanSpace ℂ Γ) := by
    rw [AddChar.card_eq, finrank_euclideanSpace]; exact Fintype.card_congr Additive.toMul
  exact OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

private lemma charOrthonormalBasis_apply {Γ : Type*} [CommGroup Γ] [Fintype Γ]
    (ψ : AddChar (Additive Γ) ℂ) (g : Γ) : charOrthonormalBasis Γ ψ g =
      (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) * ψ (Additive.ofMul g) := by
  dsimp [charOrthonormalBasis]; rw [OrthonormalBasis.coe_mk]

/-- Complex characteristic polynomial of the adjacency matrix of the Cayley graph $G(\Gamma, S)$,
showing its eigenvalues with multiplicity are $\alpha_\chi$ for $\chi \in \widehat{\Gamma}$. -/
theorem charpoly_adjMatrix_mulCayley_complex {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) :
    ((SimpleGraph.mulCayley (S : Set Γ)).adjMatrix ℂ).charpoly =
      ∏ χ ∈ groupCharFinset Γ, (Polynomial.X - Polynomial.C (cayleyAdjEig S χ)) := by
  let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  let B := charOrthonormalBasis Γ; let A := (SimpleGraph.mulCayley (S : Set Γ)).adjMatrix ℂ
  let T : Module.End ℂ (EuclideanSpace ℂ Γ) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun Γ ℂ).toBasis
      (EuclideanSpace.basisFun Γ ℂ).toBasis T = A := by ext i j; simp [LinearMap.toMatrix_apply,
    T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T =
      Matrix.diagonal (fun ψ ↦ cayleyAdjEig S (groupCharEquivAddChar.symm ψ)) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have heig : A *ᵥ ⇑(B j) = cayleyAdjEig S (groupCharEquivAddChar.symm j) • ⇑(B j) := by
      have hvec : ⇑(B j) = (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) •
          (fun g ↦ (groupCharEquivAddChar.symm j g : ℂ)) := by
        ext g; simp [B, charOrthonormalBasis_apply]
      rw [hvec, Matrix.mulVec_smul, adjMatrix_mulCayley_mulVec_char S hS_inv hS_one, smul_comm]
    have hTj : T (B j) = cayleyAdjEig S (groupCharEquivAddChar.symm j) • B j :=
      PiLp.ext fun x ↦ by simpa [T, Matrix.toLpLin_apply] using congr_fun heig x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  rw [show ((SimpleGraph.mulCayley (S : Set Γ)).adjMatrix ℂ) = A from rfl, ← hT_std,
    LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T B.toBasis, hT_B,
    Matrix.charpoly_diagonal, groupCharFinset_def]
  dsimp; rw [Finset.prod_map]; refine Finset.prod_congr (by congr 1) fun _ _ ↦ rfl

/-- Every finite abelian Cayley graph $G(\Gamma, S)$ with $S = S^{-1}$ and $1 \notin S$ is
$|S|$-regular. -/
theorem isRegularOfDegree_mulCayley {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) :
    (SimpleGraph.mulCayley (S : Set Γ)).IsRegularOfDegree S.card := by
  intro g; change (SimpleGraph.mulCayley (S : Set Γ)).degree g = S.card
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_mulCayley S hS_inv hS_one g,
    Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel h)]

/-- Laplacian matrix of a finite abelian Cayley graph: $L = |S| I - A$. -/
theorem lapMatrix_mulCayley_eq {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) {R : Type*} [Ring R] :
    (SimpleGraph.mulCayley (S : Set Γ)).lapMatrix R =
      (S.card : R) • (1 : Matrix Γ Γ R) - (SimpleGraph.mulCayley (S : Set Γ)).adjMatrix R := by
  rw [SimpleGraph.lapMatrix, (isRegularOfDegree_mulCayley S hS_inv hS_one).degMatrix_eq R]
  congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.natCast_apply, hij]

/-- Every character $\chi : \Gamma \to \mathbb{C}^*$ is an eigenvector of the complex Laplacian
matrix of $G(\Gamma, S)$ with eigenvalue $|S| - \alpha_\chi$. -/
theorem lapMatrix_mulCayley_mulVec_char {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S) (χ : Γ →* ℂˣ) :
    (SimpleGraph.mulCayley (S : Set Γ)).lapMatrix ℂ *ᵥ (fun g ↦ (χ g : ℂ)) =
      ((S.card : ℂ) - cayleyAdjEig S χ) • (fun g ↦ (χ g : ℂ)) := by
  rw [lapMatrix_mulCayley_eq S hS_inv hS_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, adjMatrix_mulCayley_mulVec_char S hS_inv hS_one, sub_smul]

/-- Repaired squared biharmonic distance formula on a connected finite abelian Cayley graph
$G(\Gamma, S)$:
$$d_B^2(u, v) = |\Gamma|^{-1} \sum_{1_\chi \ne \chi \in \widehat{\Gamma}}
  (|S| - \mathrm{Re}(\alpha_\chi))^{-2} \|\chi(u) - \chi(v)\|^2.$$ -/
theorem biharmonicDistSq_mulCayley {Γ : Type*} [CommGroup Γ] [Fintype Γ] (S : Finset Γ)
    (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S)
    (hconn : (SimpleGraph.mulCayley (S : Set Γ)).Connected) (u v : Γ) :
    biharmonicDistSq (SimpleGraph.mulCayley (S : Set Γ)) u v = (Fintype.card Γ : ℝ)⁻¹ *
      ∑ χ ∈ (groupCharFinset Γ).filter (· ≠ 1),
        ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ‖(χ u : ℂ) - (χ v : ℂ)‖ ^ 2 := by
  classical
  let _ : Finite (Additive Γ) := Finite.of_equiv Γ Additive.ofMul
  let G := SimpleGraph.mulCayley (S : Set Γ)
  let L_ℂ := (G.lapMatrix ℝ).map Complex.ofRealHom
  let P_ℂ := (lapPseudoInv G).map Complex.ofRealHom
  let Q_ℂ := (lapPseudoInvSq G).map Complex.ofRealHom
  have hL_ℂ_eq : L_ℂ = G.lapMatrix ℂ := by
    ext i j; simp only [L_ℂ, Matrix.map_apply, Complex.ofRealHom_eq_coe, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj]
  have hQ_eq : Q_ℂ = P_ℂ * P_ℂ := by rw [← Matrix.map_mul, ← lapPseudoInvSq_eq_mul]
  have hcomm : L_ℂ * P_ℂ = P_ℂ * L_ℂ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, lapMatrix_mul_lapPseudoInv_comm G]
  have hLPL : L_ℂ * P_ℂ * L_ℂ = L_ℂ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, lapMatrix_mul_lapPseudoInv_mul_lapMatrix G]
  have hP_one : P_ℂ *ᵥ (1 : Γ → ℂ) = 0 := by
    have h0 := congrArg (fun f : Γ → ℝ ↦ fun g : Γ ↦ (f g : ℂ)) (lapPseudoInv_mulVec_one G)
    ext g; simpa [P_ℂ, Matrix.mulVec, dotProduct] using congr_fun h0 g
  let B := charOrthonormalBasis Γ; let lam : AddChar (Additive Γ) ℂ → ℝ := fun ψ ↦
    (S.card : ℝ) - (cayleyAdjEig S (groupCharEquivAddChar.symm ψ)).re
  have hBeig : ∀ ψ, L_ℂ *ᵥ ⇑(B ψ) = (lam ψ : ℂ) • ⇑(B ψ) := fun ψ ↦ by
    have hvec : ⇑(B ψ) = (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) •
        (fun g ↦ (groupCharEquivAddChar.symm ψ g : ℂ)) := by
      ext g; simp [B, charOrthonormalBasis_apply]
    have hre : ((S.card : ℂ) - cayleyAdjEig S (groupCharEquivAddChar.symm ψ)) = (lam ψ : ℂ) := by
      rw [cayleyAdjEig_eq_re hS_inv (groupCharEquivAddChar.symm ψ)]; simp [lam]
    rw [hL_ℂ_eq, hvec, Matrix.mulVec_smul, lapMatrix_mulCayley_mulVec_char S hS_inv hS_one,
      smul_comm, hre]
  have hlam_zero : ∀ ψ, lam ψ = 0 ↔ ψ = 1 := fun ψ ↦ by
    constructor
    · intro h0; have hL0 : L_ℂ *ᵥ ⇑(B ψ) = 0 := by rw [hBeig ψ, h0, Complex.ofReal_zero, zero_smul]
      have hRe : G.lapMatrix ℝ *ᵥ (fun g ↦ (B ψ g).re) = 0 := by
        ext g; simpa [L_ℂ, Matrix.mulVec, dotProduct] using congrArg Complex.re (congr_fun hL0 g)
      have hIm : G.lapMatrix ℝ *ᵥ (fun g ↦ (B ψ g).im) = 0 := by
        ext g; simpa [L_ℂ, Matrix.mulVec, dotProduct] using congrArg Complex.im (congr_fun hL0 g)
      have hconst : ∀ g : Γ, B ψ g = B ψ 1 := fun g ↦ Complex.ext
        ((G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hRe) g 1 (hconn g 1))
        ((G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hIm) g 1 (hconn g 1))
      have hc_ne : (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)))
      ext a; have hg := hconst a.toMul
      simp only [B, charOrthonormalBasis_apply, ofMul_toMul, ofMul_one,
        AddChar.map_zero_eq_one, mul_one] at hg
      exact mul_left_cancel₀ hc_ne (hg.trans (mul_one _).symm)
    · rintro rfl; simp [lam, cayleyAdjEig_def]
  have hP_eig : ∀ ψ, P_ℂ *ᵥ ⇑(B ψ) = (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹) • ⇑(B ψ) :=
    fun ψ ↦ by
      by_cases h1 : ψ = 1
      · subst h1; simp only [↓reduceIte, zero_smul]
        have hconst : ⇑(B 1) = (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) • (1 : Γ → ℂ) := by
          ext g; simp [B, charOrthonormalBasis_apply]
        rw [hconst, Matrix.mulVec_smul, hP_one, smul_zero]
      · have hne : (lam ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (hlam_zero ψ).mp h1)
        simp only [h1, ↓reduceIte]
        calc P_ℂ *ᵥ ⇑(B ψ) = (lam ψ : ℂ)⁻¹ • (P_ℂ *ᵥ (L_ℂ *ᵥ ⇑(B ψ))) := by
              rw [hBeig ψ, Matrix.mulVec_smul, inv_smul_smul₀ hne]
          _ = (lam ψ : ℂ)⁻¹ • ((lam ψ : ℂ)⁻¹ • ((P_ℂ * L_ℂ * L_ℂ) *ᵥ ⇑(B ψ))) := by
              conv_lhs => enter [2, 2, 2]; rw [← inv_smul_smul₀ hne ⇑(B ψ), ← hBeig ψ]
              simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (lam ψ : ℂ)⁻¹ • ⇑(B ψ) := by rw [← hcomm, hLPL, hBeig ψ, inv_smul_smul₀ hne]
  have hQ_eig : ∀ ψ, Q_ℂ *ᵥ ⇑(B ψ) = (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2) • ⇑(B ψ) :=
    fun ψ ↦ by rw [hQ_eq, ← Matrix.mulVec_mulVec, hP_eig ψ, Matrix.mulVec_smul, hP_eig ψ, smul_smul]
               by_cases h1 : ψ = 1 <;> simp [h1, sq]
  let d : EuclideanSpace ℂ Γ := WithLp.toLp 2 (fun g ↦ (deltaVec u v g : ℂ))
  have hQd : WithLp.toLp 2 (Q_ℂ *ᵥ ⇑d) = ∑ ψ : AddChar (Additive Γ) ℂ,
      (⟪B ψ, d⟫_ℂ * (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2)) • B ψ := by
    have hd_ofLp : ⇑d = ∑ ψ : AddChar (Additive Γ) ℂ, ⟪B ψ, d⟫_ℂ • ⇑(B ψ) := by
      have hd_repr : d = ∑ ψ : AddChar (Additive Γ) ℂ, ⟪B ψ, d⟫_ℂ • B ψ := by
        simpa only [B.repr_apply_apply] using (B.sum_repr' d).symm
      simpa [WithLp.ofLp_sum] using congrArg WithLp.ofLp hd_repr
    have hmul : Q_ℂ *ᵥ ⇑d = ∑ ψ : AddChar (Additive Γ) ℂ, ⟪B ψ, d⟫_ℂ • (Q_ℂ *ᵥ ⇑(B ψ)) := by
      rw [hd_ofLp, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun ψ _ ↦ Matrix.mulVec_smul _ _ _
    apply PiLp.ext; intro g; change (Q_ℂ *ᵥ ⇑d) g = WithLp.ofLp (∑ ψ : AddChar (Additive Γ) ℂ,
      (⟪B ψ, d⟫_ℂ * (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2)) • B ψ) g
    rw [hmul, WithLp.ofLp_sum]
    simp only [hQ_eig, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  have hinner_d : ⟪d, WithLp.toLp 2 (Q_ℂ *ᵥ ⇑d)⟫_ℂ = ((biharmonicDistSq G u v : ℝ) : ℂ) := by
    rw [biharmonicDistSq_eq_dotProduct, PiLp.inner_apply]; simp only [RCLike.inner_apply, d]
    simp_rw [Complex.conj_ofReal]
    have hQmul : ∀ g : Γ, (Q_ℂ *ᵥ fun x ↦ (deltaVec u v x : ℂ)) g =
        (((lapPseudoInvSq G *ᵥ deltaVec u v) g : ℝ) : ℂ) := fun g ↦ by
      simp [Q_ℂ, Matrix.mulVec, dotProduct]
    simp_rw [hQmul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1; simp [dotProduct, mul_comm]
  have hparseval : ⟪d, WithLp.toLp 2 (Q_ℂ *ᵥ ⇑d)⟫_ℂ = ∑ ψ : AddChar (Additive Γ) ℂ,
      (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2) * (((‖B ψ u - B ψ v‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hQd, inner_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_; rw [inner_smul_right]
    have hcoeff : ⟪B ψ, d⟫_ℂ * ⟪d, B ψ⟫_ℂ = (((‖B ψ u - B ψ v‖ ^ 2 : ℝ) : ℂ)) := by
      have hBd : ⟪B ψ, d⟫_ℂ = star (B ψ u - B ψ v) := by
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, d]
        have hterm : ∀ g : Γ, (deltaVec u v g : ℂ) * (starRingEnd ℂ) (B ψ g) =
            (if g = u then (starRingEnd ℂ) (B ψ g) else 0) -
              (if g = v then (starRingEnd ℂ) (B ψ g) else 0) := fun g ↦ by
          rw [deltaVec_apply]; by_cases huv : u = v
          · subst huv; by_cases hgu : g = u <;> simp [hgu]
          · by_cases hgu : g = u <;> by_cases hgv : g = v <;> simp [hgu, hgv, huv, Ne.symm huv]
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← map_sub]; rfl
      rw [← inner_conj_symm d (B ψ), mul_comm]; change (starRingEnd ℂ) ⟪B ψ, d⟫_ℂ * ⟪B ψ, d⟫_ℂ = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hBd,
        Complex.star_def, RCLike.norm_conj]
    calc (⟪B ψ, d⟫_ℂ * (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2)) * ⟪d, B ψ⟫_ℂ
        = (if ψ = 1 then (0 : ℂ) else (lam ψ : ℂ)⁻¹ ^ 2) * (⟪B ψ, d⟫_ℂ * ⟪d, B ψ⟫_ℂ) := by ring
      _ = _ := by rw [hcoeff]
  have hre := congrArg Complex.re (hinner_d.symm.trans hparseval)
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  have hsum_real : biharmonicDistSq G u v = ∑ ψ ∈
      (Finset.univ : Finset (AddChar (Additive Γ) ℂ)).filter (· ≠ 1),
        (lam ψ)⁻¹ ^ 2 * ‖B ψ u - B ψ v‖ ^ 2 := by
    rw [hre, Finset.sum_filter]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_; by_cases h1 : ψ = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum_real]
  have hfilt_map : (groupCharFinset Γ).filter (· ≠ 1) =
      ((Finset.univ : Finset (AddChar (Additive Γ) ℂ)).filter (· ≠ 1)).map
        groupCharEquivAddChar.symm.toEmbedding := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, hne⟩ ↦ ⟨groupCharEquivAddChar χ, fun h1 ↦ hne (groupCharEquivAddChar.injective
        (h1.trans (by ext a; simp))), groupCharEquivAddChar.left_inv χ⟩,
      fun ⟨ψ, hne, h⟩ ↦ h ▸ ⟨mem_groupCharFinset _, fun h1 ↦
        hne ((groupCharEquivAddChar_symm_eq_one_iff ψ).mp h1)⟩⟩
  rw [hfilt_map, Finset.sum_map, Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have hsub : B ψ u - B ψ v = (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) *
      ((groupCharEquivAddChar.symm ψ u : ℂ) - (groupCharEquivAddChar.symm ψ v : ℂ)) := by
    simp [B, charOrthonormalBasis_apply, mul_sub]
  rw [hsub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show (((Real.sqrt (Fintype.card Γ : ℝ))⁻¹) ^ 2) = (Fintype.card Γ : ℝ)⁻¹ by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
  dsimp [lam]; ring

/-- Repaired biharmonic distance formula on a connected finite abelian Cayley graph
$G(\Gamma, S)$:
$$d_B(u, v) = \left(|\Gamma|^{-1} \sum_{1_\chi \ne \chi \in \widehat{\Gamma}}
  (|S| - \mathrm{Re}(\alpha_\chi))^{-2} \|\chi(u) - \chi(v)\|^2\right)^{1/2}.$$ -/
theorem biharmonicDist_mulCayley {Γ : Type*} [CommGroup Γ] [Fintype Γ] (S : Finset Γ)
    (hS_inv : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : Γ) ∉ S)
    (hconn : (SimpleGraph.mulCayley (S : Set Γ)).Connected) (u v : Γ) :
    biharmonicDist (SimpleGraph.mulCayley (S : Set Γ)) u v = Real.sqrt ((Fintype.card Γ : ℝ)⁻¹ *
      ∑ χ ∈ (groupCharFinset Γ).filter (· ≠ 1),
        ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ‖(χ u : ℂ) - (χ v : ℂ)‖ ^ 2) := by
  rw [biharmonicDist_def, biharmonicDistSq_mulCayley S hS_inv hS_one hconn u v]

private lemma card_groupCharFinset_ne_one_zmod (m : ℕ) [NeZero m] :
    ((groupCharFinset (Multiplicative (ZMod m))).filter (· ≠ 1)).card = m - 1 := by
  have hfilt : (groupCharFinset (Multiplicative (ZMod m))).filter (· ≠ 1) =
      (groupCharFinset (Multiplicative (ZMod m))).erase 1 := by
    ext χ; simp [Finset.mem_erase, and_comm]
  rw [hfilt, Finset.card_erase_of_mem (mem_groupCharFinset 1), card_groupCharFinset,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private def zmodMulCayleyIsoTop {m : ℕ} (S : Finset (Multiplicative (ZMod m)))
    (hS : ∀ a b : ZMod m, a ≠ b → Multiplicative.ofAdd (-a) * Multiplicative.ofAdd b ∈ S ∨
        Multiplicative.ofAdd (-b) * Multiplicative.ofAdd a ∈ S) :
    SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod m))) ≃g (⊤ : SimpleGraph (ZMod m)) where
  toFun x := x.toAdd; invFun i := Multiplicative.ofAdd i; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.top_adj, SimpleGraph.mulCayley_adj, Finset.mem_coe]
    constructor
    · intro hab; refine ⟨fun h ↦ hab (congrArg Multiplicative.ofAdd h), ?_⟩
      obtain ⟨a', rfl⟩ := Multiplicative.ofAdd.surjective a
      obtain ⟨b', rfl⟩ := Multiplicative.ofAdd.surjective b
      simpa only [toAdd_ofAdd, ← ofAdd_neg] using
        hS a' b' fun h ↦ hab (congrArg Multiplicative.ofAdd h)
    · rintro ⟨hab, _⟩ h; exact hab (congrArg Multiplicative.toAdd h)

/-- Counterexample to the literal unnormalized formula on $\Gamma = (\mathbb{Z}/2\mathbb{Z}, +)$
written multiplicatively with $S = \{1\}$ (isomorphic to $K_2$, connected): $d_B(0, 1) =
\sqrt{2}/2$, whereas omitting the $|\Gamma|^{-1} = 1/2$ factor evaluates to $1$. -/
theorem cayley_literal_formula_counterexample_zmod2 :
    let S : Finset (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd (1 : ZMod 2)}
    let G := SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod 2)))
    let u : Multiplicative (ZMod 2) := 1
    let v : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Multiplicative (ZMod 2)) ∉ S ∧ G.Connected ∧
      biharmonicDist G u v = Real.sqrt 2 / 2 ∧
      Real.sqrt (∑ χ ∈ (groupCharFinset (Multiplicative (ZMod 2))).filter (· ≠ 1),
        ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)).re ^ 2) = 1 ∧
      biharmonicDist G u v ≠
        Real.sqrt (∑ χ ∈ (groupCharFinset (Multiplicative (ZMod 2))).filter (· ≠ 1),
          ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)).re ^ 2) := by
  classical
  let S : Finset (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd (1 : ZMod 2)}
  let G := SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod 2)))
  let u : Multiplicative (ZMod 2) := 1; let v : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hS_inv : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    rw [Finset.mem_singleton] at hs; subst hs; rw [Finset.mem_singleton, ← ofAdd_neg]; decide
  have hS_one : (1 : Multiplicative (ZMod 2)) ∉ S := by
    rw [Finset.mem_singleton, ← ofAdd_zero]; exact Multiplicative.ofAdd.injective.ne (by decide)
  let e := zmodMulCayleyIsoTop S fun a b hne ↦ Or.inl (by
    rw [← ofAdd_add, Finset.mem_singleton, Multiplicative.ofAdd.injective.eq_iff]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide)
  have hconn : G.Connected :=
    (SimpleGraph.connected_top (V := ZMod 2)).map e.symm.toHom e.symm.surjective
  have hd : biharmonicDist G u v = Real.sqrt 2 / 2 := by
    rw [Iso.biharmonicDist_eq e u v, biharmonicDist_top_of_ne (by decide : e u ≠ e v), ZMod.card]
    norm_num
  have hterm : ∀ χ ∈ (groupCharFinset (Multiplicative (ZMod 2))).filter (· ≠ 1),
      ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)).re ^ 2 = 1 := by
    intro χ hχ; have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2; let ζ : ℂ := (χ v : ℂ)
    have hsq : ζ ^ 2 = 1 := by
      have hv2 : v ^ 2 = 1 := by
        rw [← ofAdd_nsmul]; exact congrArg Multiplicative.ofAdd (by decide : 2 • (1 : ZMod 2) = 0)
      calc ζ ^ 2 = ((χ (v ^ 2) : ℂˣ) : ℂ) := by simp [ζ, map_pow]
        _ = 1 := by rw [hv2, map_one, Units.val_one]
    have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ hχ_ne <| by
      apply MonoidHom.ext; intro x; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases a; exacts [map_one χ, Units.ext hζ1]
    have hζ : ζ = -1 := (sq_eq_one_iff.mp hsq).resolve_left hζ_ne
    have hα : cayleyAdjEig S χ = -1 := by simp [cayleyAdjEig_def, S, v, ζ, hζ]
    rw [Finset.card_singleton, hα, show (χ u : ℂ) = 1 by simp [u],
      show (χ v : ℂ) = ζ from rfl, hζ]; norm_num
  have hlit : Real.sqrt (∑ χ ∈ (groupCharFinset (Multiplicative (ZMod 2))).filter (· ≠ 1),
      ((S.card : ℝ) - (cayleyAdjEig S χ).re)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)).re ^ 2) = 1 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_groupCharFinset_ne_one_zmod 2,
      nsmul_eq_mul, mul_one]; norm_num
  refine ⟨hS_inv, hS_one, hconn, hd, hlit, ?_⟩; rw [hd, hlit]; intro heq
  have hsq := congrArg (· ^ 2) heq; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Counterexample to the unconjugated complex square in the literal Cayley biharmonic formula on
$\Gamma = (\mathbb{Z}/3\mathbb{Z}, +)$ written multiplicatively with $S = \{1, 2\}$ (isomorphic to
$K_3$, connected): $d_B^2(1, 2) = 2/9$ and $d_B(1, 2) = \sqrt{2}/3$, whereas the literal complex
sum evaluates to $-2/3 < 0$. -/
theorem cayley_complex_square_counterexample_zmod3 :
    let S : Finset (Multiplicative (ZMod 3)) :=
      {Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)}
    let G := SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod 3)))
    let u : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    let v : Multiplicative (ZMod 3) := Multiplicative.ofAdd (2 : ZMod 3)
    (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Multiplicative (ZMod 3)) ∉ S ∧ G.Connected ∧
      biharmonicDistSq G u v = 2 / 9 ∧ biharmonicDist G u v = Real.sqrt 2 / 3 ∧
      (∑ χ ∈ (groupCharFinset (Multiplicative (ZMod 3))).filter (· ≠ 1),
        ((S.card : ℂ) - cayleyAdjEig S χ)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)) ^ 2) = (-2 / 3 : ℂ) := by
  classical
  let S : Finset (Multiplicative (ZMod 3)) :=
    {Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)}
  let G := SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod 3)))
  let u : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let v : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  have hS_inv : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, S] at hs ⊢
    rcases hs with rfl | rfl
    · right; rw [← ofAdd_neg]; decide
    · left; rw [← ofAdd_neg]; decide
  have hS_one : (1 : Multiplicative (ZMod 3)) ∉ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton, S, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff]; decide
  let e := zmodMulCayleyIsoTop S fun a b hne ↦ Or.inl (by
    rw [← ofAdd_add, Finset.mem_insert, Finset.mem_singleton, Multiplicative.ofAdd.injective.eq_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide)
  have hconn : G.Connected :=
    (SimpleGraph.connected_top (V := ZMod 3)).map e.symm.toHom e.symm.surjective
  have hd : biharmonicDist G u v = Real.sqrt 2 / 3 := by
    rw [Iso.biharmonicDist_eq e u v, biharmonicDist_top_of_ne (by decide : e u ≠ e v), ZMod.card]
    norm_num
  have hdsq : biharmonicDistSq G u v = 2 / 9 := by
    rw [← sq_biharmonicDist_eq_biharmonicDistSq, hd, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne12 : u ≠ v := Multiplicative.ofAdd.injective.ne (by decide)
  have hterm : ∀ χ ∈ (groupCharFinset (Multiplicative (ZMod 3))).filter (· ≠ 1),
      ((S.card : ℂ) - cayleyAdjEig S χ)⁻¹ ^ 2 * ((χ u : ℂ) - (χ v : ℂ)) ^ 2 = (-1 / 3 : ℂ) := by
    intro χ hχ; have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2; let ζ : ℂ := (χ u : ℂ)
    have hcube : ζ ^ 3 = 1 := by
      have hu3 : u ^ 3 = 1 := by
        rw [← ofAdd_nsmul]; exact congrArg Multiplicative.ofAdd (by decide : 3 • (1 : ZMod 3) = 0)
      calc ζ ^ 3 = ((χ (u ^ 3) : ℂˣ) : ℂ) := by simp [ζ, map_pow]
        _ = 1 := by rw [hu3, map_one, Units.val_one]
    have hv_sq : v = u ^ 2 := by
      rw [← ofAdd_nsmul]; exact congrArg Multiplicative.ofAdd (by decide : (2 : ZMod 3) = 2 • 1)
    have hχv : (χ v : ℂ) = ζ ^ 2 := by simp [hv_sq, ζ, map_pow]
    have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ hχ_ne <| by
      apply MonoidHom.ext; intro x; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases a
      · exact map_one χ
      · exact Units.ext hζ1
      · exact Units.ext (by
          change (χ (Multiplicative.ofAdd (2 : ZMod 3)) : ℂ) = 1
          rw [show Multiplicative.ofAdd (2 : ZMod 3) = u ^ 2 from hv_sq, map_pow,
            Units.val_pow_eq_pow_val]; change ζ ^ 2 = 1; rw [hζ1, one_pow])
    have hcyc : ζ ^ 2 + ζ + 1 = 0 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hcube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne)
    have hα : cayleyAdjEig S χ = -1 := by
      rw [cayleyAdjEig_def, Finset.sum_pair hne12]; simp only [ζ, hχv]; linear_combination hcyc
    have hdiff_sq : ((χ u : ℂ) - (χ v : ℂ)) ^ 2 = -3 := by
      change (ζ - (χ v : ℂ)) ^ 2 = -3; rw [hχv]
      calc (ζ - ζ ^ 2) ^ 2 = ζ ^ 2 - 2 * ζ ^ 3 + ζ * ζ ^ 3 := by ring
        _ = (ζ ^ 2 + ζ + 1) - 3 := by rw [hcube]; ring
        _ = -3 := by rw [hcyc]; ring
    rw [Finset.card_pair hne12, hα, hdiff_sq]; norm_num
  refine ⟨hS_inv, hS_one, hconn, hdsq, hd, ?_⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_groupCharFinset_ne_one_zmod 3,
    nsmul_eq_mul]; norm_num

end CayleyGraph

/-! ### 4. The $n$-Dimensional Hypercube $Q_n$ -/

section Hypercube

/-- The $n$-dimensional hypercube graph $Q_n$ on binary vectors `Fin n → ZMod 2`, where two
vertices are adjacent if and only if they differ in exactly one coordinate. -/
@[expose] def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → ZMod 2) where
  Adj u v := ∃! i : Fin n, u i ≠ v i
  symm.symm _ _ := fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi.symm, fun j hj ↦ huniq j hj.symm⟩
  loopless.irrefl _ := fun ⟨_, hi, _⟩ ↦ hi rfl

/-- Definitional unfolding of `hypercubeGraph`. -/
theorem hypercubeGraph_def (n : ℕ) : hypercubeGraph n =
    { Adj := fun u v ↦ ∃! i : Fin n, u i ≠ v i
      symm.symm := fun _ _ ⟨i, hi, huniq⟩ ↦ ⟨i, hi.symm, fun j hj ↦ huniq j hj.symm⟩
      loopless.irrefl := fun _ ⟨_, hi, _⟩ ↦ hi rfl } := rfl

/-- Adjacency criterion in the $n$-dimensional hypercube `hypercubeGraph n`. -/
@[simp, grind =]
theorem hypercubeGraph_adj (n : ℕ) (u v : Fin n → ZMod 2) :
    (hypercubeGraph n).Adj u v ↔ ∃! i : Fin n, u i ≠ v i := Iff.rfl

/-- Decidable adjacency relation for `hypercubeGraph n`. -/
instance instDecidableRelHypercubeGraphAdj (n : ℕ) : DecidableRel (hypercubeGraph n).Adj :=
  fun u v ↦ decidable_of_iff (∃ i : Fin n, u i ≠ v i ∧ ∀ j : Fin n, j ≠ i → u j = v j)
    ⟨fun ⟨i, hi, hrest⟩ ↦ ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ hj (hrest j hne)⟩,
     fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ hj (huniq j hne)⟩⟩

/-- Every $n$-dimensional hypercube graph $Q_n$ ($n \ge 0$) is connected. -/
theorem connected_hypercubeGraph (n : ℕ) : (hypercubeGraph n).Connected := by
  have heq : hypercubeGraph n = SimpleGraph.boxPower n (⊤ : SimpleGraph (ZMod 2)) := by
    ext u v; simp only [hypercubeGraph_adj, SimpleGraph.boxPower_adj, SimpleGraph.top_adj]
    exact ⟨fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ hj (huniq j hne)⟩,
      fun ⟨i, hi, hrest⟩ ↦ ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ hj (hrest j hne)⟩⟩
  rw [heq]; exact SimpleGraph.boxPower_connected (SimpleGraph.connected_top (V := ZMod 2))

/-- Standard generating set $S = \{e^1, \dots, e^n\}$ of the hypercube as a Cayley graph over
$(\mathbb{Z}/2\mathbb{Z})^n$. -/
@[expose] def hypercubeGenFinset (n : ℕ) : Finset (Multiplicative (Fin n → ZMod 2)) :=
  Finset.univ.image (fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))

/-- Definitional unfolding of `hypercubeGenFinset`. -/
theorem hypercubeGenFinset_def (n : ℕ) : hypercubeGenFinset n =
    Finset.univ.image (fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))) := rfl

private lemma single_one_zmod2_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))) := by
  intro i j hij
  have hij' : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = Pi.single j (1 : ZMod 2) :=
    Multiplicative.ofAdd.injective hij
  by_contra hne; have h0 := congr_fun hij' i; simp [hne] at h0

/-- Membership characterization for `hypercubeGenFinset`. -/
theorem mem_hypercubeGenFinset_iff (n : ℕ) (s : Multiplicative (Fin n → ZMod 2)) :
    s ∈ hypercubeGenFinset n ↔
      ∃ i : Fin n, Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) = s := by
  simp [hypercubeGenFinset_def]

/-- Cardinality of `hypercubeGenFinset n` is `n`. -/
theorem card_hypercubeGenFinset (n : ℕ) : (hypercubeGenFinset n).card = n := by
  rw [hypercubeGenFinset_def, Finset.card_image_of_injective _ (single_one_zmod2_injective n),
    Finset.card_univ, Fintype.card_fin]

private lemma hypercubeGenFinset_inv_mem (n : ℕ) {s : Multiplicative (Fin n → ZMod 2)}
    (hs : s ∈ hypercubeGenFinset n) : s⁻¹ ∈ hypercubeGenFinset n := by
  rw [mem_hypercubeGenFinset_iff] at hs ⊢; obtain ⟨i, rfl⟩ := hs; refine ⟨i, ?_⟩
  rw [← ofAdd_neg]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]

private lemma one_notMem_hypercubeGenFinset (n : ℕ) :
    (1 : Multiplicative (Fin n → ZMod 2)) ∉ hypercubeGenFinset n := by
  rw [mem_hypercubeGenFinset_iff]; rintro ⟨i, hi⟩; rw [← ofAdd_zero] at hi
  have h0 := congr_fun (Multiplicative.ofAdd.injective hi) i; simp at h0

/-- Canonical graph isomorphism between the $n$-dimensional hypercube `hypercubeGraph n` and the
Cayley graph `SimpleGraph.mulCayley (hypercubeGenFinset n : Set _)`. -/
def hypercubeGraph_iso_mulCayley (n : ℕ) : hypercubeGraph n ≃g
    SimpleGraph.mulCayley (hypercubeGenFinset n : Set (Multiplicative (Fin n → ZMod 2))) where
  toFun := Multiplicative.ofAdd; invFun := Multiplicative.toAdd
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, SimpleGraph.mulCayley_adj, Finset.mem_coe]
    have hmul_iff : ∀ a b : Fin n → ZMod 2,
        (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b ∈ hypercubeGenFinset n ↔
          ∃ i : Fin n, a i ≠ b i ∧ ∀ j : Fin n, j ≠ i → a j = b j := fun a b ↦ by
      rw [mem_hypercubeGenFinset_iff, ← ofAdd_neg, ← ofAdd_add]
      refine exists_congr fun i ↦ ?_; rw [Multiplicative.ofAdd.injective.eq_iff, funext_iff]
      constructor
      · intro h; refine ⟨?_, fun j hj ↦ ?_⟩
        · have hi := h i; simp only [Pi.single_eq_same, Pi.add_apply, Pi.neg_apply] at hi
          intro heq; rw [heq, neg_add_cancel] at hi; exact absurd hi (by decide)
        · have hji := h j; simp only [Pi.single_eq_of_ne hj, Pi.add_apply, Pi.neg_apply] at hji
          exact neg_add_eq_zero.mp hji.symm
      · rintro ⟨hi, hrest⟩ j; by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same, Pi.add_apply, Pi.neg_apply]
          generalize a j = aj at hi ⊢; generalize b j = bj at hi ⊢
          fin_cases aj <;> fin_cases bj <;> first | exact absurd rfl hi | decide
        · simp only [Pi.single_eq_of_ne hj, Pi.add_apply, Pi.neg_apply]
          rw [hrest j hj, neg_add_cancel]
    constructor
    · rintro ⟨_, h | h⟩
      · obtain ⟨i, hi, hrest⟩ := (hmul_iff u v).mp h
        exact ⟨i, hi, fun j hj ↦ by_contra fun h' ↦ hj (hrest j h')⟩
      · obtain ⟨i, hi, hrest⟩ := (hmul_iff v u).mp h
        exact ⟨i, hi.symm, fun j hj ↦ by_contra fun h' ↦ hj (hrest j h').symm⟩
    · rintro ⟨i, hi, huniq⟩; refine ⟨fun h ↦ hi (congr_fun (Multiplicative.ofAdd.injective h) i),
        Or.inl ((hmul_iff u v).mpr ⟨i, hi, fun j hj ↦ by_contra fun h ↦ hj (huniq j h)⟩)⟩

private lemma neg_one_pow_zmod2_val_add (a b : ZMod 2) :
    (-1 : ℂˣ) ^ (a + b).val = (-1 : ℂˣ) ^ a.val * (-1 : ℂˣ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]; have hk := Nat.div_add_mod (a.val + b.val) 2
  conv_rhs => rw [← hk, pow_add, pow_mul, show (-1 : ℂˣ) ^ 2 = 1 by ext; simp, one_pow, one_mul]

/-- Character $\chi_I(v) = (-1)^{\sum_{i \in I} v_i}$ of $(\mathbb{Z}/2\mathbb{Z})^n$ associated
to a coordinate subset $I \subseteq \{0, \dots, n - 1\}$. -/
@[expose] def hypercubeChar {n : ℕ} (I : Finset (Fin n)) :
    Multiplicative (Fin n → ZMod 2) →* ℂˣ where
  toFun x := (-1 : ℂˣ) ^ (∑ i ∈ I, (x.toAdd i).val)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply]
    have hexp : ∀ s : Finset (Fin n), (-1 : ℂˣ) ^ (∑ i ∈ s, (x.toAdd i + y.toAdd i).val) =
        (-1 : ℂˣ) ^ (∑ i ∈ s, (x.toAdd i).val) * (-1 : ℂˣ) ^ (∑ i ∈ s, (y.toAdd i).val) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
          pow_add, pow_add, pow_add, neg_one_pow_zmod2_val_add, ih]; ac_rfl
    exact hexp I

/-- Definitional unfolding of `hypercubeChar`. -/
theorem hypercubeChar_def {n : ℕ} (I : Finset (Fin n)) (x : Multiplicative (Fin n → ZMod 2)) :
    hypercubeChar I x = (-1 : ℂˣ) ^ (∑ i ∈ I, (x.toAdd i).val) := rfl

/-- Complex evaluation of `hypercubeChar I`. -/
theorem hypercubeChar_apply {n : ℕ} (I : Finset (Fin n)) (x : Multiplicative (Fin n → ZMod 2)) :
    (hypercubeChar I x : ℂ) = (-1 : ℂ) ^ (∑ i ∈ I, (x.toAdd i).val) := by simp [hypercubeChar_def]

/-- Complex evaluation of `hypercubeChar I` at `Multiplicative.ofAdd v`. -/
theorem hypercubeChar_ofAdd {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ZMod 2) :
    (hypercubeChar I (Multiplicative.ofAdd v) : ℂ) = (-1 : ℂ) ^ (∑ i ∈ I, (v i).val) := by
  simp [hypercubeChar_apply]

private lemma sum_single_zmod2_val {n : ℕ} (s : Finset (Fin n)) (k : Fin n) :
    (-1 : ℂ) ^ (∑ i ∈ s, ((Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) i).val) =
      if k ∈ s then (-1 : ℂ) else 1 := by
  have hterm : ∀ i : Fin n, ((Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) i).val =
      if i = k then 1 else 0 := fun i ↦ by
    by_cases hi : i = k
    · subst hi; simp only [Pi.single_eq_same, ↓reduceIte]; decide
    · simp [hi]
  simp_rw [hterm, Finset.sum_ite_eq']; split_ifs <;> simp

/-- Every character of $(\mathbb{Z}/2\mathbb{Z})^n$ is uniquely of the form `hypercubeChar I` for
a subset $I \subseteq \{0, \dots, n - 1\}$. -/
theorem hypercubeChar_bijective (n : ℕ) : Function.Bijective (hypercubeChar (n := n)) := by
  classical
  let eGen : Fin n → Multiplicative (Fin n → ZMod 2) := fun i ↦
    Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))
  constructor
  · intro I J hIJ; ext k
    have hk := congr_arg (fun χ : Multiplicative (Fin n → ZMod 2) →* ℂˣ ↦ (χ (eGen k) : ℂ)) hIJ
    simp only [eGen, hypercubeChar_ofAdd, sum_single_zmod2_val] at hk
    by_cases hI : k ∈ I <;> by_cases hJ : k ∈ J <;> simp_all <;> norm_num at hk
  · intro χ; let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (χ (eGen i) : ℂ) = -1
    refine ⟨I, ?_⟩
    have hagree : ∀ k : Fin n, χ (eGen k) = hypercubeChar I (eGen k) := fun k ↦ by
      apply Units.ext
      have hsq : (χ (eGen k) : ℂ) ^ 2 = 1 := by
        have he2 : eGen k ^ 2 = 1 := by
          simp only [eGen, ← ofAdd_nsmul]; congr 1; ext j; by_cases hj : j = k
          · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, Nat.cast_ofNat,
              mul_one, Pi.zero_apply]; decide
          · simp [hj]
        calc (χ (eGen k) : ℂ) ^ 2 = ((χ (eGen k ^ 2) : ℂˣ) : ℂ) := by simp [map_pow]
          _ = 1 := by rw [he2, map_one, Units.val_one]
      have hhc : (hypercubeChar I (eGen k) : ℂ) = if k ∈ I then (-1 : ℂ) else 1 := by
        dsimp [eGen]; rw [hypercubeChar_ofAdd, sum_single_zmod2_val]
      rw [hhc]; rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have hnot : k ∉ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, h1]; norm_num
        simp [h1, hnot]
      · have hmem : k ∈ I := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hm1]
        simp [hm1, hmem]
    apply MonoidHom.ext; intro x; obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hx_prod : Multiplicative.ofAdd v = ∏ k : Fin n, eGen k ^ (v k).val := by
      have hsum : v = ∑ k : Fin n, (v k).val • (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) := by
        ext j; simp only [Finset.sum_apply]
        have hterm : ∀ k : Fin n, ((v k).val • (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2)) j =
            if j = k then v j else 0 := fun k ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [nsmul_eq_mul]
          · simp [hjk]
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hsum]
      rw [ofAdd_sum]; exact Finset.prod_congr rfl fun k _ ↦ by rw [ofAdd_nsmul]
    rw [hx_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, map_pow, hagree k]

private lemma hypercubeChar_eq_one_iff {n : ℕ} (I : Finset (Fin n)) :
    hypercubeChar I = 1 ↔ I = ∅ := by
  have h0 : hypercubeChar (∅ : Finset (Fin n)) = 1 := by
    apply MonoidHom.ext; intro x; simp [hypercubeChar_def]
  rw [← h0, (hypercubeChar_bijective n).1.eq_iff]

/-- Cayley adjacency eigenvalue of the $n$-dimensional hypercube at subset character
`hypercubeChar I`: $\alpha_I = n - 2|I|$. -/
theorem cayleyAdjEig_hypercubeChar {n : ℕ} (I : Finset (Fin n)) :
    cayleyAdjEig (hypercubeGenFinset n) (hypercubeChar I) = (n : ℂ) - 2 * (I.card : ℂ) := by
  classical
  rw [cayleyAdjEig_def, hypercubeGenFinset_def,
    Finset.sum_image (fun _ _ _ _ h ↦ single_one_zmod2_injective n h)]
  have hterm : ∀ j : Fin n,
      (hypercubeChar I (Multiplicative.ofAdd (Pi.single j (1 : ZMod 2))) : ℂ) =
        if j ∈ I then (-1 : ℂ) else 1 := fun j ↦ by rw [hypercubeChar_ofAdd, sum_single_zmod2_val]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have hcomp : (Finset.univ.filter (fun j : Fin n ↦ j ∉ I)).card = n - I.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (· ∈ I)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin] at hadd; omega
  rw [hcomp, Nat.cast_sub (by simpa using Finset.card_le_univ I)]; ring

/-- Repaired squared biharmonic distance formula on the $n$-dimensional hypercube $Q_n$:
$$d_B^2(u, v) = \frac{1}{2^{n+1}} \sum_{\emptyset \ne I \subseteq \{1,\dots,n\}}
  |I|^{-2} \left(1 - (-1)^{\sum_{i \in I} (u_i + v_i)}\right).$$ -/
theorem biharmonicDistSq_hypercubeGraph (n : ℕ) (u v : Fin n → ZMod 2) :
    biharmonicDistSq (hypercubeGraph n) u v = ((2 : ℝ) ^ (n + 1))⁻¹ *
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val))) := by
  classical
  let e := hypercubeGraph_iso_mulCayley n; rw [Iso.biharmonicDistSq_eq e u v]
  have hconn : (SimpleGraph.mulCayley (hypercubeGenFinset n :
      Set (Multiplicative (Fin n → ZMod 2)))).Connected :=
    (connected_hypercubeGraph n).map e.toHom e.surjective
  rw [biharmonicDistSq_mulCayley (hypercubeGenFinset n) (fun _ hs ↦ hypercubeGenFinset_inv_mem n hs)
    (one_notMem_hypercubeGenFinset n) hconn (e u) (e v)]
  have hcardG : (Fintype.card (Multiplicative (Fin n → ZMod 2)) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast; rfl
  have hfilt : (groupCharFinset (Multiplicative (Fin n → ZMod 2))).filter (· ≠ 1) =
      ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).map
        ⟨hypercubeChar, (hypercubeChar_bijective n).1⟩ := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, hne⟩; obtain ⟨I, rfl⟩ := (hypercubeChar_bijective n).2 χ
      exact ⟨I, Finset.nonempty_iff_ne_empty.mpr (mt (hypercubeChar_eq_one_iff I).mpr hne), rfl⟩
    · rintro ⟨I, hI, rfl⟩; exact ⟨mem_groupCharFinset _,
        mt (hypercubeChar_eq_one_iff I).mp (Finset.nonempty_iff_ne_empty.mp hI)⟩
  rw [hcardG, hfilt, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
  dsimp [e, hypercubeGraph_iso_mulCayley]
  have hterm : ∀ I : Finset (Fin n), (((hypercubeGenFinset n).card : ℝ) -
        (cayleyAdjEig (hypercubeGenFinset n) (hypercubeChar I)).re)⁻¹ ^ 2 *
      ‖(hypercubeChar I (Multiplicative.ofAdd u) : ℂ) -
        (hypercubeChar I (Multiplicative.ofAdd v) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) * (((I.card : ℝ)⁻¹ ^ 2) *
          (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) := fun I ↦ by
    have hre : (cayleyAdjEig (hypercubeGenFinset n) (hypercubeChar I)).re =
        (n : ℝ) - 2 * (I.card : ℝ) := by rw [cayleyAdjEig_hypercubeChar I]; norm_cast
    rw [card_hypercubeGenFinset, hre, show (n : ℝ) - ((n : ℝ) - 2 * (I.card : ℝ)) =
        2 * (I.card : ℝ) by ring]
    let a : ℕ := ∑ i ∈ I, (u i).val; let b : ℕ := ∑ i ∈ I, (v i).val
    have hnorm : ‖(hypercubeChar I (Multiplicative.ofAdd u) : ℂ) -
        (hypercubeChar I (Multiplicative.ofAdd v) : ℂ)‖ ^ 2 =
        2 * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val))) := by
      rw [hypercubeChar_ofAdd, hypercubeChar_ofAdd]
      have hreal : (-1 : ℂ) ^ a - (-1 : ℂ) ^ b = (((-1 : ℝ) ^ a - (-1 : ℝ) ^ b : ℝ) : ℂ) := by
        norm_cast
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show ∑ i ∈ I, ((u i).val + (v i).val) = a + b from Finset.sum_add_distrib, pow_add]
      have ha2 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hb2 : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linarith [ha2, hb2]
    rw [hnorm, mul_inv, mul_pow]; ring
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I, ← Finset.mul_sum, ← mul_assoc, pow_succ]; ring

/-- Repaired combinatorial formula for the biharmonic distance on the $n$-dimensional hypercube
$Q_n$:
$$d_B(u, v) = \frac{1}{\sqrt{2^{n+1}}} \left( \sum_{\emptyset \ne I \subseteq \{1,\dots,n\}}
  |I|^{-2} \left(1 - (-1)^{\sum_{i \in I} (u_i + v_i)}\right) \right)^{1/2}.$$ -/
theorem biharmonicDist_hypercubeGraph (n : ℕ) (u v : Fin n → ZMod 2) :
    biharmonicDist (hypercubeGraph n) u v = (1 / Real.sqrt ((2 : ℝ) ^ (n + 1))) *
      Real.sqrt (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) := by
  rw [biharmonicDist_def, biharmonicDistSq_hypercubeGraph n u v,
    Real.sqrt_mul (inv_nonneg.mpr (by positivity)), Real.sqrt_inv, one_div]

/-- Equivalent prefactor form $\frac{\sqrt{2}}{2\sqrt{2^n}}$ of `biharmonicDist_hypercubeGraph`,
displaying the factor $2^{-n/2}$ missing from the literal paper formula. -/
theorem biharmonicDist_hypercubeGraph_eq_sqrt_two_div (n : ℕ) (u v : Fin n → ZMod 2) :
    biharmonicDist (hypercubeGraph n) u v = (Real.sqrt 2 / (2 * Real.sqrt ((2 : ℝ) ^ n))) *
      Real.sqrt (∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) := by
  rw [biharmonicDist_hypercubeGraph n u v]; congr 1; rw [pow_succ', Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsn : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp; rw [Real.sq_sqrt (by norm_num)]

/-- Counterexample on $Q_1$ showing that the literal hypercube biharmonic formula (with prefactor
$\sqrt{2}/2$ instead of $1/\sqrt{2^{1+1}} = 1/2$) gives $1 \ne \sqrt{2}/2 = d_B(0, 1)$. -/
theorem hypercube_literal_formula_counterexample_one :
    let u : Fin 1 → ZMod 2 := fun _ ↦ 0
    let v : Fin 1 → ZMod 2 := fun _ ↦ 1
    biharmonicDist (hypercubeGraph 1) u v = Real.sqrt 2 / 2 ∧
      (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
          (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty,
        ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) = 1 ∧
      biharmonicDist (hypercubeGraph 1) u v ≠
        (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
            (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty,
          ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) := by
  let u : Fin 1 → ZMod 2 := fun _ ↦ 0; let v : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hfilt : (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty = {Finset.univ} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by ext y; rw [Fin.eq_zero y]; simp [Fin.eq_zero x ▸ hx],
      by rintro rfl; exact ⟨0, Finset.mem_univ 0⟩⟩
  have hsum : ∑ I ∈ (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty,
      ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val))) = 2 := by
    rw [hfilt, Finset.sum_singleton]; simp [u, v, (by decide : (1 : ZMod 2).val = 1)]; norm_num
  have hd : biharmonicDist (hypercubeGraph 1) u v = Real.sqrt 2 / 2 := by
    rw [biharmonicDist_hypercubeGraph 1 u v, hsum,
      show (2 : ℝ) ^ (1 + 1) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hlit : (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
      (Finset.univ : Finset (Finset (Fin 1))).filter Finset.Nonempty,
      ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) = 1 := by
    rw [hsum, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨hd, hlit, ?_⟩; rw [hd, hlit]; intro heq
  have hsq := congrArg (· ^ 2) heq; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Counterexample on $Q_2$ ($C_4$) showing that the literal hypercube biharmonic formula (with
prefactor $\sqrt{2}/2$ instead of $1/\sqrt{2^{2+1}} = 1/(2\sqrt{2})$) gives
$\sqrt{5}/2 \ne \sqrt{5}/4 = d_B((0, 0), (1, 0))$. -/
theorem hypercube_literal_formula_counterexample_two :
    let u : Fin 2 → ZMod 2 := ![0, 0]
    let v : Fin 2 → ZMod 2 := ![1, 0]
    biharmonicDist (hypercubeGraph 2) u v = Real.sqrt 5 / 4 ∧
      (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
          (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
        ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) =
          Real.sqrt 5 / 2 ∧
      biharmonicDist (hypercubeGraph 2) u v ≠
        (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
            (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
          ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) := by
  let u : Fin 2 → ZMod 2 := ![0, 0]; let v : Fin 2 → ZMod 2 := ![1, 0]
  let f : Finset (Fin 2) → ℝ := fun I ↦
    ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))
  have hpow : ∑ I ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty, f I =
      5 / 2 := by
    rw [show (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty =
      {{0}, {1}, {0, 1}} from by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    have h0 : f {0} = 2 := by simp [f, u, v, hval1]; norm_num
    have h1 : f {1} = 0 := by simp [f, u, v]
    have h01 : f {0, 1} = 1 / 2 := by
      simp [f, u, v, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
        Finset.card_pair (by decide : (0 : Fin 2) ≠ 1), hval1]; norm_num
    rw [h0, h1, h01]; norm_num
  have hd : biharmonicDist (hypercubeGraph 2) u v = Real.sqrt 5 / 4 := by
    rw [biharmonicDist_hypercubeGraph 2 u v]; change (1 / Real.sqrt ((2 : ℝ) ^ (2 + 1))) *
      Real.sqrt (∑ I ∈ _, f I) = _
    rw [hpow, one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num),
      show ((2 : ℝ) ^ (2 + 1))⁻¹ * (5 / 2 : ℝ) = 5 / (4 ^ 2 : ℝ) by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlit : (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈
      (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty,
      ((I.card : ℝ)⁻¹ ^ 2) * (1 - (-1 : ℝ) ^ (∑ i ∈ I, ((u i).val + (v i).val)))) =
      Real.sqrt 5 / 2 := by
    change (Real.sqrt 2 / 2) * Real.sqrt (∑ I ∈ _, f I) = _
    rw [hpow, div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num)]; norm_num
  refine ⟨hd, hlit, ?_⟩; rw [hd, hlit]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith

end Hypercube

end Papers.arxiv_2110_02656
