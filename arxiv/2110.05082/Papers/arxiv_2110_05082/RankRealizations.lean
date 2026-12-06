module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05082.RankAndParabolicity
public import Papers.arxiv_2110_05082.TwoEqReaction

/-!
# Constructive Rank Realizations, Two-Equation Bridge, and Sharpness Witnesses

Constructs explicit reaction-diffusion realizations of the asymptotic rank
formula of Theorem 1 and Hypothesis 2 (`arXiv:2110.05082v1`,
`210111_CMMF_LLNCS_eng_preprint.tex`, lines 138–151) for all
$n \ge 2$ and $K \ge 2$, connects the $n = 2$ reaction matrix `(8)` to
`IsDetailedBalanceSystem`, proves sharpness of the non-degeneracy hypothesis, and constructs a
non-reversible $3 \times 3$ cyclic witness with complex eigenvalues:

1. **Path-graph detailed-balance realizations for all $n, K \ge 2$**: constructs the path-graph
   Laplacian `pathLaplacian n`, the detailed-balance reaction matrix `pathReactionMatrix n`, and
   the diagonal basis transport matrices `basisTransportMatrix n K`, proving that they satisfy
   all detailed-balance (and hence weighted-dissipative) hypotheses and achieve exact rank
   $\mathrm{rank}(M) = \min(n - 1, K)$ (equivalently $n - 1$ if $n \le K$ and $K$ otherwise) for
   every $n \ge 2$ and $K \ge 2$ (including $n = 3, 4, 5$ and $K = 2, 3, 4, 5$).
2. **Two-equation detailed-balance bridge (eq. `(8)`)**: proves that for $a, b, k > 0$,
   `twoEqReactionMatrix a b k` satisfies `IsDetailedBalanceSystem` with positive diagonal weights
   $p = (a k, b)^{\mathsf{T}}$.
3. **Sharpness / erratum counterexample**: proves `errata_general_equalTransport_rank_zero`,
   showing that without non-degeneracy of the shifted transport velocities $\{\Psi_i h_1\}_{i=1}^K$,
   choosing $D_i = 0$ satisfies all detailed-balance and diagonal-transport assumptions while
   yielding $\mathrm{rank}(M) = 0 \neq \min(n - 1, K)$.
4. **Non-reversible cyclic $3 \times 3$ witness (`cyclicThreeReactionMatrix`)**: proves that the
   cyclic mass-transfer matrix $[[-1, 1, 0], [0, -1, 1], [1, 0, -1]]$ is Metzler with
   characteristic polynomial $X (X^2 + 3 X + 3)$ (no nonzero real eigenvalues), admits no
   positive diagonal detailed-balance weights `p` making `-(diagonal p * A)` positive
   semidefinite, yet satisfies weighted dissipativity, parabolicity `(-M).PosSemidef`, and
   exact rank `M.rank = 2 = min(3 - 1, 3)` for $K = 3$.

## Main declarations

* `Papers.arxiv_2110_05082.pathEdgeVec`, `Papers.arxiv_2110_05082.pathLaplacian`,
  `Papers.arxiv_2110_05082.pathReactionMatrix`,
  `Papers.arxiv_2110_05082.basisTransportMatrix`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_pathReaction_eq_min`.
* `Papers.arxiv_2110_05082.isDetailedBalanceSystem_twoEqReactionMatrix`,
  `Papers.arxiv_2110_05082.errata_general_equalTransport_rank_zero`.
* `Papers.arxiv_2110_05082.cyclicThreeReactionMatrix`,
  `Papers.arxiv_2110_05082.charpoly_cyclicThreeReactionMatrix`,
  `Papers.arxiv_2110_05082.not_exists_detailedBalance_cyclicThreeReactionMatrix`,
  `Papers.arxiv_2110_05082.cyclicThree_parabolicity_and_rank`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex` (`arXiv:2110.05082v1`):
* Section 1, line 91 and Section 3, line 207 (non-symmetric $n = 3, K = 3$ systems with
  complex eigenvalues): `Papers.arxiv_2110_05082.cyclicThreeReactionMatrix`,
  `Papers.arxiv_2110_05082.cyclicThree_parabolicity_and_rank`.
* Section 2, Theorem 1 (lines 138–146) and Hypothesis 2 (lines 150–151):
  `Papers.arxiv_2110_05082.pathEdgeVec`, `Papers.arxiv_2110_05082.pathLaplacian`,
  `Papers.arxiv_2110_05082.pathReactionMatrix`,
  `Papers.arxiv_2110_05082.basisTransportMatrix`,
  `Papers.arxiv_2110_05082.rank_dispersionMatrix_pathReaction_eq_min`.
* Section 3, eq. `(8)` (lines 162–175):
  `Papers.arxiv_2110_05082.isDetailedBalanceSystem_twoEqReactionMatrix`.

## Formalization Notes

Theorem 1 (lines 138–146) and Hypothesis 2 (lines 150–151) omit the
non-degeneracy condition on the shifted transport velocities $\{\Psi_i h_1\}_{i=1}^K$;
`Papers.arxiv_2110_05082.errata_general_equalTransport_rank_zero` exhibits a counterexample with
$D_i = 0$ where $\mathrm{rank}(M) = 0$.
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix

/-! ### 1. Path-graph realizations for all `n, K ≥ 2` -/

section PathRealizations

/-- Edge incidence difference vector `e_r - e_{r+1}` in `Fin n → ℝ` for `r : Fin (n - 1)`. -/
@[expose, nolint defsWithUnderscore]
def pathEdgeVec (n : ℕ) (r : Fin (n - 1)) : Fin n → ℝ :=
  Pi.single ⟨r.1, by omega⟩ 1 - Pi.single ⟨r.1 + 1, by omega⟩ 1

theorem pathEdgeVec_def (n : ℕ) (r : Fin (n - 1)) :
    pathEdgeVec n r = Pi.single ⟨r.1, by omega⟩ 1 - Pi.single ⟨r.1 + 1, by omega⟩ 1 := rfl

/-- Path-graph Laplacian `L_n = ∑_{r=0}^{n-2} (e_r - e_{r+1})(e_r - e_{r+1})^T` on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def pathLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ r : Fin (n - 1), Matrix.vecMulVec (pathEdgeVec n r) (pathEdgeVec n r)

theorem pathLaplacian_def (n : ℕ) :
    pathLaplacian n =
      ∑ r : Fin (n - 1), Matrix.vecMulVec (pathEdgeVec n r) (pathEdgeVec n r) := rfl

/-- Symmetric detailed-balance reaction matrix `A_n = -pathLaplacian n` on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def pathReactionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(pathLaplacian n)

theorem pathReactionMatrix_def (n : ℕ) :
    pathReactionMatrix n = -(pathLaplacian n) := rfl

/-- Diagonal transport matrices `D_i = diag(δ_{i, r} · 1_{r + 1 < n})` for `i : Fin K`. -/
@[expose, nolint defsWithUnderscore]
def basisTransportMatrix (n K : ℕ) (i : Fin K) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun r : Fin n ↦ if r.1 = i.1 ∧ r.1 + 1 < n then (1 : ℝ) else 0)

theorem basisTransportMatrix_def (n K : ℕ) (i : Fin K) :
    basisTransportMatrix n K i =
      Matrix.diagonal (fun r : Fin n ↦ if r.1 = i.1 ∧ r.1 + 1 < n then (1 : ℝ) else 0) := rfl

private lemma posSemidef_pathLaplacian (n : ℕ) : (pathLaplacian n).PosSemidef := by
  refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ ?_
  simpa only [Pi.star_def, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (pathEdgeVec n r)

private lemma dotProduct_pathLaplacian_mulVec (n : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ (pathLaplacian n *ᵥ x) =
      ∑ r : Fin (n - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) ^ 2 := by
  simp only [pathLaplacian, Matrix.sum_mulVec, dotProduct_sum, Matrix.vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hd : pathEdgeVec n r ⬝ᵥ x = x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩ := by
    simp only [pathEdgeVec, dotProduct, Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [dotProduct_comm x (pathEdgeVec n r), hd, sq]

private lemma pathLaplacian_mulVec_eq_zero_iff (n : ℕ) (x : Fin n → ℝ) :
    pathLaplacian n *ᵥ x = 0 ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro hx
    have hsum : ∑ r : Fin (n - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) ^ 2 = 0 := by
      rw [← dotProduct_pathLaplacian_mulVec, hx, dotProduct_zero]
    have hstep : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = x ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          have hsq0 : (x ⟨k, by omega⟩ - x ⟨k + 1, hk⟩) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsum
              ⟨k, by omega⟩ (Finset.mem_univ _)
          have heq : x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          exact heq.symm.trans (ih (by omega))
    intro i j
    exact (hstep i.1 i.isLt).trans (hstep j.1 j.isLt).symm
  · intro hconst
    rw [← (posSemidef_pathLaplacian n).dotProduct_mulVec_zero_iff]
    simp only [star_trivial, dotProduct_pathLaplacian_mulVec]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hconst ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩, sub_self,
      sq, zero_mul]

private lemma pathReactionMatrix_isDetailedBalance {n : ℕ} (hn : 2 ≤ n) :
    IsDetailedBalanceSystem (pathReactionMatrix n) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (n : ℝ)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL0 : pathLaplacian n *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    (pathLaplacian_mulVec_eq_zero_iff n _).mpr fun _ _ ↦ rfl
  have hLsym : (pathLaplacian n)ᵀ = pathLaplacian n :=
    (posSemidef_pathLaplacian n).isHermitian.isSymm
  refine ⟨⟨?_, ?_, ?_⟩, fun _ ↦ zero_lt_one, ?_⟩
  · simp [pathReactionMatrix, Matrix.neg_mulVec, hL0]
  · simp only [pathReactionMatrix, Matrix.transpose_neg, hLsym, Matrix.neg_mulVec]
    have hconst : (fun _ : Fin n ↦ (n : ℝ)⁻¹) = (n : ℝ)⁻¹ • (fun _ : Fin n ↦ (1 : ℝ)) := by
      ext; simp
    rw [hconst, Matrix.mulVec_smul, hL0, smul_zero, neg_zero]
  · simp [dotProduct, hn_pos.ne']
  · have hdiag : Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.diagonal_one
    simpa [pathReactionMatrix, hdiag] using posSemidef_pathLaplacian n

private lemma pathReactionMatrix_isHyperplaneInverse {n : ℕ} (hn : 2 ≤ n) :
    IsHyperplaneInverse (pathReactionMatrix n) (fun _ ↦ (n : ℝ)⁻¹)
      (drazinInverse (pathReactionMatrix n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set A := pathReactionMatrix n
  set L := pathLaplacian n
  have hL : L.PosSemidef := posSemidef_pathLaplacian n
  have hLsym : Lᵀ = L := hL.isHermitian.isSymm
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (-(pathLaplacian n))ᵀ = -(pathLaplacian n)
    rw [Matrix.transpose_neg, hLsym]
  have hker_eq : LinearMap.ker A.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    change A *ᵥ x = 0 ↔ ∃ c : ℝ, c • (fun _ : Fin n ↦ (1 : ℝ)) = x
    simp only [A, pathReactionMatrix, Matrix.neg_mulVec, neg_eq_zero,
      pathLaplacian_mulVec_eq_zero_iff]
    constructor
    · intro hx
      refine ⟨x ⟨0, by omega⟩, ?_⟩
      ext i
      simpa using (hx i ⟨0, by omega⟩).symm
    · rintro ⟨c, rfl⟩ i j
      rfl
  have hrange_eq : LinearMap.range A.mulVecLin =
      {y : Fin n → ℝ | y ⬝ᵥ (fun _ : Fin n ↦ (n : ℝ)⁻¹) = 0} := by
    let hdotLin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y ⬝ᵥ (fun _ : Fin n ↦ (n : ℝ)⁻¹)
        map_add' := fun x y ↦ add_dotProduct x y _
        map_smul' := fun c x ↦ smul_dotProduct c x _ }
    have horth : LinearMap.range A.mulVecLin ≤ LinearMap.ker hdotLin := by
      rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      dsimp only [hdotLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      have hpair := (pathReactionMatrix_isDetailedBalance hn).toBiorthogonalNullPair
      exact hpair.dotProduct_mulVec_eq_zero x
    have hsurj : LinearMap.range hdotLin = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • (fun _ : Fin n ↦ (1 : ℝ)), ?_⟩
      dsimp only [hdotLin, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (n : ℝ) (r * (n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
    have hdot_rn := hdotLin.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi ℝ] at hdot_rn
    have hA_rn := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hker_eq, Module.finrank_pi ℝ] at hA_rn
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) = 1 := by
      refine finrank_span_singleton ?_
      intro h0
      have h1 : (1 : ℝ) = 0 := congrFun h0 ⟨0, by omega⟩
      exact one_ne_zero h1
    have hdim_eq : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker hdotLin) := by omega
    have hsub_eq := Submodule.eq_of_le_of_finrank_eq horth hdim_eq
    ext y
    have hy_iff := Set.ext_iff.mp (congrArg SetLike.coe hsub_eq) y
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, hdotLin, LinearMap.coe_mk, AddHom.coe_mk,
      Set.mem_ofPred_eq] using hy_iff
  intro y hy
  have hy_mem : y ∈ Set.range A.mulVec := by
    change y ∈ (LinearMap.range A.mulVecLin : Set (Fin n → ℝ))
    rw [hrange_eq]
    exact hy
  exact hA_herm.mulVec_drazinInverse_mulVec_of_mem_range hy_mem

private lemma rank_shiftedVelocityMatrix_basisTransport {n K : ℕ} (hn : 2 ≤ n) (_hK : 2 ≤ K) :
    (shiftedVelocityMatrix (basisTransportMatrix n K)
      (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (n : ℝ)⁻¹)).rank = min (n - 1) K := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let h₁ : Fin n → ℝ := fun _ ↦ 1
  let h₁s : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  let D := basisTransportMatrix n K
  let U := shiftedVelocityMatrix D h₁ h₁s
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_fin] using
      rank_shiftedVelocityMatrix_le_min
        (pathReactionMatrix_isDetailedBalance hn).toBiorthogonalNullPair D
  · let m := min (n - 1) K
    have hm_le_n : m + 1 ≤ n := by omega
    have hm_le_K : m ≤ K := Nat.min_le_right _ _
    have hcol : ∀ (j : Fin m) (r : Fin n),
        U r ⟨j.1, lt_of_lt_of_le j.2 hm_le_K⟩ =
          (if r.1 = j.1 then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
      intro j r
      have hj_lt : j.1 + 1 < n := by omega
      have hv : driftVelocity D h₁ h₁s ⟨j.1, lt_of_lt_of_le j.2 hm_le_K⟩ = (n : ℝ)⁻¹ := by
        simp only [driftVelocity_def, D, basisTransportMatrix, h₁, h₁s, Matrix.mulVec,
          Matrix.diagonal_apply, dotProduct, mul_one, ite_mul, zero_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hsum : (∑ x : Fin n, if x.1 = j.1 ∧ x.1 + 1 < n then (n : ℝ)⁻¹ else 0) =
            ∑ x : Fin n, if x = (⟨j.1, by omega⟩ : Fin n) then (n : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hxj : x.1 = j.1
          · have hx_eq : x = (⟨j.1, by omega⟩ : Fin n) := Fin.ext hxj
            simp [hx_eq, hj_lt]
          · have hx_ne : x ≠ (⟨j.1, by omega⟩ : Fin n) := fun h ↦ hxj (congrArg Fin.val h)
            simp [hxj, hx_ne]
        simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [U, shiftedVelocityMatrix_def, Matrix.of_apply, shiftedTransportMatrix_def,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hv]
      simp only [D, basisTransportMatrix, h₁, Matrix.mulVec, Matrix.diagonal_apply, dotProduct,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hrj : r.1 = j.1
      · simp [hrj, hj_lt]
      · simp [hrj]
    let emb : (Fin m → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
      { toFun := fun c i ↦ if hi : i.1 < m then c ⟨i.1, hi⟩ else 0
        map_add' := fun c₁ c₂ ↦ by
          ext i
          by_cases hi : i.1 < m <;> simp [hi]
        map_smul' := fun a c ↦ by
          ext i
          by_cases hi : i.1 < m <;> simp [hi] }
    let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := U.mulVecLin.comp emb
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hsum_emb : ∀ (w : Fin K → ℝ),
          (∑ i : Fin K, w i * if hi : i.1 < m then c ⟨i.1, hi⟩ else 0) =
            ∑ j : Fin m, w ⟨j.1, lt_of_lt_of_le j.2 hm_le_K⟩ * c j := by
        intro w
        have hite : (∑ i : Fin K, w i * if hi : i.1 < m then c ⟨i.1, hi⟩ else 0) =
            ∑ i : Fin K, if i.1 < m then w i * (if hi : i.1 < m then c ⟨i.1, hi⟩ else 0)
              else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i.1 < m <;> simp [hi]
        rw [hite, ← Finset.sum_filter]
        symm
        refine Finset.sum_bij
          (fun (j : Fin m) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hm_le_K⟩ : Fin K))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin K → ℕ) hab))
          (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ ↦ by simp [j.2])
      have hlast : (U *ᵥ (fun i : Fin K ↦ if hi : i.1 < m then c ⟨i.1, hi⟩ else 0))
          ⟨n - 1, by omega⟩ = 0 := congrFun hc ⟨n - 1, by omega⟩
      simp only [Matrix.mulVec, dotProduct] at hlast
      have hsum_c : ∑ j : Fin m, c j = 0 := by
        rw [hsum_emb] at hlast
        have hsplit : (∑ j : Fin m, U ⟨n - 1, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hm_le_K⟩ * c j) =
            (∑ j : Fin m, c j) * (-(n : ℝ)⁻¹) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_ne : n - 1 ≠ j.1 := by omega
          rw [hcol j ⟨n - 1, by omega⟩]
          simp only [hj_ne, ↓reduceIte, zero_sub]
          ring
        rw [hsplit] at hlast
        exact (mul_eq_zero.mp hlast).resolve_right (neg_ne_zero.mpr (inv_ne_zero hn_pos.ne'))
      ext j
      have hj_eval : (U *ᵥ (fun i : Fin K ↦ if hi : i.1 < m then c ⟨i.1, hi⟩ else 0))
          ⟨j.1, by omega⟩ = 0 := congrFun hc ⟨j.1, by omega⟩
      simp only [Matrix.mulVec, dotProduct] at hj_eval
      rw [hsum_emb] at hj_eval
      have hsplit_j : (∑ l : Fin m, U ⟨j.1, by omega⟩ ⟨l.1, lt_of_lt_of_le l.2 hm_le_K⟩ * c l) =
          c j - (∑ l : Fin m, c l) * (n : ℝ)⁻¹ := by
        calc ∑ l : Fin m, U ⟨j.1, by omega⟩ ⟨l.1, lt_of_lt_of_le l.2 hm_le_K⟩ * c l
            = ∑ l : Fin m, ((if j.1 = l.1 then (1 : ℝ) else 0) * c l - c l * (n : ℝ)⁻¹) := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [hcol l ⟨j.1, by omega⟩]
                ring
          _ = (∑ l : Fin m, if j = l then c l else 0) - (∑ l : Fin m, c l) * (n : ℝ)⁻¹ := by
                rw [Finset.sum_sub_distrib, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                by_cases hjl : j = l
                · subst hjl; simp
                · have hval : j.1 ≠ l.1 := fun h ↦ hjl (Fin.ext h)
                  simp [hjl, hval]
          _ = c j - (∑ l : Fin m, c l) * (n : ℝ)⁻¹ := by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsplit_j, hsum_c, zero_mul, sub_zero] at hj_eval
      exact hj_eval
    have hrange_le : LinearMap.range f ≤ LinearMap.range U.mulVecLin :=
      LinearMap.range_comp_le_range _ _
    have hdim_f : Module.finrank ℝ (LinearMap.range f) = m := by
      rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_pi ℝ, Fintype.card_fin]
    have hmono := Submodule.finrank_mono hrange_le
    rw [hdim_f] at hmono
    exact hmono

/-- **Constructive realization of Theorem 1 and Hypothesis 2 for all `n, K ≥ 2`**: for every
`n ≥ 2` and `K ≥ 2` (in particular `n = 3, 4, 5` and `K = 2, 3, 4, 5`), `pathReactionMatrix n`
and `basisTransportMatrix n K` satisfy all detailed-balance hypotheses and achieve exact rank
`rank(M) = if n ≤ K then n - 1 else K`. -/
theorem rank_dispersionMatrix_pathReaction_eq_min {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) :
    let A := pathReactionMatrix n
    let D := basisTransportMatrix n K
    let h₁ : Fin n → ℝ := fun _ ↦ 1
    let h₁s : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    let M := dispersionMatrix D (drazinInverse A) h₁ h₁s
    (-M).PosSemidef ∧
      M.rank = min (n - 1) K ∧
      M.rank = if n ≤ K then n - 1 else K := by
  intro A D h₁ h₁s M
  have hdb := pathReactionMatrix_isDetailedBalance hn
  have hG := pathReactionMatrix_isHyperplaneInverse hn
  have hcomm : ∀ i : Fin K,
      Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * D i =
        (D i)ᵀ * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
    intro i
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp [D, basisTransportMatrix]
    · simp [D, basisTransportMatrix, hrs]
  have hfull := rank_shiftedVelocityMatrix_basisTransport hn hK
  refine ⟨posSemidef_neg_dispersionMatrix hdb.toIsWeightedDissipativeSystem hG D hcomm, ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      rank_dispersionMatrix_eq_min hdb.toIsWeightedDissipativeSystem hdb.ker_symmPart_le_ker
        hG D hcomm (by simpa [Fintype.card_fin] using hfull)
  · simpa [Fintype.card_fin] using
      rank_dispersionMatrix_piecewise hdb.toIsWeightedDissipativeSystem hdb.ker_symmPart_le_ker
        hG D hcomm (by simpa [Fintype.card_fin] using hfull)

end PathRealizations

/-! ### 2. Two-equation detailed-balance bridge and non-degeneracy sharpness -/

section TwoEqBridgeAndSharpness

/-- For $a, b, k > 0$, `twoEqReactionMatrix a b k` satisfies `IsDetailedBalanceSystem` with
positive diagonal detailed-balance weights `p = ![a * k, b]`. -/
theorem isDetailedBalanceSystem_twoEqReactionMatrix {a b k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    IsDetailedBalanceSystem (twoEqReactionMatrix a b k) ![a * k, b]
      (twoEqRightNullvec a b) (twoEqLeftNullvec a b k) := by
  have habk : a + b * k ≠ 0 := (add_pos ha (mul_pos hb hk)).ne'
  refine ⟨isBiorthogonalNullPair_twoEqReactionMatrix habk, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp [mul_pos ha hk, hb]
  · have hmat : -(Matrix.diagonal ![a * k, b] * twoEqReactionMatrix a b k) =
        k • Matrix.vecMulVec ![a, -b] ![a, -b] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmat]
    simpa only [Pi.star_def, star_trivial] using
      (Matrix.posSemidef_vecMulVec_self_star ![a, -b]).smul hk.le

/-- **Sharpness / erratum witness for Theorem 1 and Hypothesis 2**: for any
`n ≥ 2` and `K ≥ 2`, `pathReactionMatrix n` with zero transport matrices `D_i = 0` satisfies all
detailed-balance and diagonal-transport assumptions, yet `dispersionMatrix = 0` has rank
`0 ≠ if n ≤ K then n - 1 else K`. -/
theorem errata_general_equalTransport_rank_zero {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) :
    let A := pathReactionMatrix n
    let D : Fin K → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ 0
    let h₁ : Fin n → ℝ := fun _ ↦ 1
    let h₁s : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    let M := dispersionMatrix D (drazinInverse A) h₁ h₁s
    IsDetailedBalanceSystem A (fun _ ↦ 1) h₁ h₁s ∧
      IsHyperplaneInverse A h₁s (drazinInverse A) ∧
      M = 0 ∧ M.rank = 0 ∧ M.rank ≠ (if n ≤ K then n - 1 else K) := by
  intro A D h₁ h₁s M
  have hM0 : M = 0 := by
    ext i j
    simp [M, dispersionMatrix_apply, shiftedTransportMatrix_def, driftVelocity_def, D]
  have hrk0 : M.rank = 0 := by rw [hM0, Matrix.rank_zero]
  refine ⟨pathReactionMatrix_isDetailedBalance hn,
    pathReactionMatrix_isHyperplaneInverse hn, hM0, hrk0, ?_⟩
  rw [hrk0]
  split_ifs <;> omega

end TwoEqBridgeAndSharpness

/-! ### 3. Non-reversible cyclic `3 × 3` witness (`K = 3`) -/

section CyclicThreeWitness

open Polynomial

/-- Non-reversible cyclic `3 × 3` mass-transfer matrix `[[-1, 1, 0], [0, -1, 1], [1, 0, -1]]`
with eigenvalues `0` and `-3/2 ± i * √3 / 2`. -/
@[expose, nolint defsWithUnderscore]
def cyclicThreeReactionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]]

theorem cyclicThreeReactionMatrix_def :
    cyclicThreeReactionMatrix = Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]] := rfl

theorem cyclicThreeReactionMatrix_isMetzler : cyclicThreeReactionMatrix.IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cyclicThreeReactionMatrix] at hij ⊢

/-- Characteristic polynomial `X * (X ^ 2 + 3 * X + 3)` of `cyclicThreeReactionMatrix`. -/
theorem charpoly_cyclicThreeReactionMatrix :
    cyclicThreeReactionMatrix.charpoly = X * (X ^ 2 + C 3 * X + C 3) := by
  have hdet : cyclicThreeReactionMatrix.charpoly = (X + 1) ^ 3 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [cyclicThreeReactionMatrix]
    ring
  rw [hdet, show (C (3 : ℝ) : ℝ[X]) = 3 from map_ofNat C 3]
  ring

/-- Every real eigenvalue of `cyclicThreeReactionMatrix` is `0`: its two nonzero eigenvalues are
strictly non-real (`-3/2 ± i * √3 / 2`, negative real part `-3/2`). -/
theorem cyclicThreeReactionMatrix_no_nonzero_real_eigenvalue :
    ∀ μ : ℝ, cyclicThreeReactionMatrix.charpoly.eval μ = 0 → μ = 0 := by
  intro μ hμ
  simp only [charpoly_cyclicThreeReactionMatrix, eval_mul, eval_X, eval_add, eval_pow,
    eval_C] at hμ
  rcases mul_eq_zero.mp hμ with h0 | hquad
  · exact h0
  · exfalso
    have hpos : 0 < μ ^ 2 + 3 * μ + 3 := by nlinarith [sq_nonneg (μ + 3 / 2)]
    linarith

/-- `cyclicThreeReactionMatrix` admits NO positive diagonal weights `p` satisfying
`IsDetailedBalanceSystem` (`-(diagonal p * A)` cannot be symmetric PSD). -/
theorem not_exists_detailedBalance_cyclicThreeReactionMatrix :
    ¬ ∃ p : Fin 3 → ℝ, (∀ r : Fin 3, 0 < p r) ∧
      (-(Matrix.diagonal p * cyclicThreeReactionMatrix)).PosSemidef := by
  rintro ⟨p, hp, hpsd⟩
  have hsym : (-(Matrix.diagonal p * cyclicThreeReactionMatrix))ᵀ =
      -(Matrix.diagonal p * cyclicThreeReactionMatrix) :=
    hpsd.isHermitian.isSymm
  have h01 := congrFun (congrFun hsym 1) 0
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three, cyclicThreeReactionMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h01
  norm_num at h01
  linarith [hp 0]

private lemma cyclicThree_isBiorthogonalNullPair :
    IsBiorthogonalNullPair cyclicThreeReactionMatrix
      (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [cyclicThreeReactionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;>
      simp [cyclicThreeReactionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [dotProduct]

private lemma cyclicThree_isHyperplaneInverse :
    IsHyperplaneInverse cyclicThreeReactionMatrix (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹)
      ((1 / 3 : ℝ) • cyclicThreeReactionMatrixᵀ) := by
  intro y hy
  have hsum : y 0 + y 1 + y 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hy
    linarith
  ext i
  fin_cases i <;>
    simp [cyclicThreeReactionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    linarith

/-- **Non-reversible `3 × 3` realization (`K = 3`)**: `cyclicThreeReactionMatrix` is Metzler,
has no nonzero real eigenvalues, admits no detailed-balance weights, and yet with
`D = basisTransportMatrix 3 3` satisfies parabolicity `(-M).PosSemidef` and
`M.rank = 2 = min(3 - 1, 3)`. -/
theorem cyclicThree_parabolicity_and_rank :
    let A := cyclicThreeReactionMatrix
    let D := basisTransportMatrix 3 3
    let G := (1 / 3 : ℝ) • Aᵀ
    let h₁ : Fin 3 → ℝ := fun _ ↦ 1
    let h₁s : Fin 3 → ℝ := fun _ ↦ (3 : ℝ)⁻¹
    let M := dispersionMatrix D G h₁ h₁s
    A.IsMetzler ∧
      (∀ μ : ℝ, A.charpoly.eval μ = 0 → μ = 0) ∧
      (¬ ∃ p : Fin 3 → ℝ, (∀ r : Fin 3, 0 < p r) ∧
        (-(Matrix.diagonal p * A)).PosSemidef) ∧
      IsWeightedDissipativeSystem A (fun _ ↦ 1) h₁ h₁s ∧
      (-M).PosSemidef ∧
      M.rank = 2 := by
  intro A D G h₁ h₁s M
  have hM : A.IsMetzler := cyclicThreeReactionMatrix_isMetzler
  have hpair : IsBiorthogonalNullPair A h₁ h₁s := cyclicThree_isBiorthogonalNullPair
  have hh₁ : ∀ r : Fin 3, 0 < h₁ r := fun _ ↦ zero_lt_one
  have hh₁s : ∀ r : Fin 3, 0 < h₁s r := fun _ ↦ by norm_num
  have hG : IsHyperplaneInverse A h₁s G := cyclicThree_isHyperplaneInverse
  have hD : ∀ i : Fin 3, (D i).IsDiag := fun i ↦ Matrix.isDiag_diagonal _
  have hfull : (shiftedVelocityMatrix D h₁ h₁s).rank = min (3 - 1) 3 :=
    rank_shiftedVelocityMatrix_basisTransport (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
  have hwd : IsWeightedDissipativeSystem A (fun _ ↦ 1) h₁ h₁s := by
    have hwd' := isWeightedDissipativeSystem_of_isMetzler hM hpair hh₁ hh₁s
    have hpeq : (fun r : Fin 3 ↦ h₁s r / h₁ r) = (3 : ℝ)⁻¹ • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      ext r; simp [h₁, h₁s]
    refine ⟨hpair, fun _ ↦ zero_lt_one, ?_⟩
    have hS3 : -(Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * A +
          Aᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ))) =
        (3 : ℝ) • (-(Matrix.diagonal (fun r : Fin 3 ↦ h₁s r / h₁ r) * A +
          Aᵀ * Matrix.diagonal (fun r : Fin 3 ↦ h₁s r / h₁ r))) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply, h₁, h₁s] <;>
        ring
    rw [hS3]
    exact hwd'.posSemidef_neg_symmPart.smul (by norm_num)
  have hrk := theorem_one_th_main_of_isMetzler (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    hM hpair hh₁ hh₁s hG D hD hfull
  norm_num at hrk
  exact ⟨hM, cyclicThreeReactionMatrix_no_nonzero_real_eigenvalue,
    not_exists_detailedBalance_cyclicThreeReactionMatrix, hwd,
    posSemidef_neg_dispersionMatrix_of_isMetzler hM hpair hh₁ hh₁s hG D hD, hrk⟩

end CyclicThreeWitness

end Papers.arxiv_2110_05082
