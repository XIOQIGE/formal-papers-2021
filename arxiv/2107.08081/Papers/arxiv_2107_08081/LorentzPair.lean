module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.JacobianDiscriminant
public import Papers.arxiv_2107_08081.OrthogonalPair
import Papers.arxiv_2107_08081.CommutingOperators

/-!
# The Lorentz Symmetric Pair $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$ (§2.3.3, §2.6.3, §2.9.2)

This file formalizes the Lorentz specialization $q = 1$, $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$,
across §2.3.3, §2.6.3, and §2.9.2 of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`). All proofs use only standard Lean axioms.

## Main declarations

* `lorentzPEquiv`, `lorentzKEquiv`, `wedgeMat`, `lorentz_mapA_eq_wedge`, `lorentz_mapB_apply`,
  `lorentz_opF_apply`, `lorentz_ker_and_rank_mapA`, `lorentz_charpoly_opF`, `lorentz_polyP_eq`,
  `lorentz_discriminant_eq`, `lorentz_charpoly_opG`, `lorentz_charpoly_ad`: §2.3.3 Lorentz formulas.
* `lorentzPhi`, `lorentz_rootSpaces_and_multiplicity`, `lorentz_pRootSpace_eq`,
  `mem_lorentzCentralizerK_iff`: §2.6.3 root-space maps $\varphi_\pm$, $\mu(\pm\lambda) = p - 1$,
  $\mathfrak{p}_\lambda = (\mathbb{R}x)^\perp$, and stabilizer
  $\mathfrak{m} = \{Z \in \mathfrak{so}(p) \mid Z x = 0\}$.
* `lorentzBasicInvariant`, `lorentzCartanPoly`, `lorentz_jacPoly_eq`, `lorentz_gradNormSq_eq`,
  `lorentz_gradNormSq_ne_discriminant`: §2.9.2 basic invariant $Q(x) = \frac{1}{2}\|x\|^2$,
  $J(x_0) = x_0$, $\|\nabla Q(x)\|^2 = \|x\|^2$, and $\|\nabla Q\|^2 \ne D$ for $p \ge 3$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### §2.3.3, §2.6.3, and §2.9.2 The Lorentz pair $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$ -/

/-- Linear equivalence identifying `Fin p → ℝ` with `p × 1` column matrices. -/
def vecToColEquiv (p : ℕ) : (Fin p → ℝ) ≃ₗ[ℝ] Matrix (Fin p) (Fin 1) ℝ where
  toFun v := Matrix.of fun i _ ↦ v i
  invFun B i := B i 0
  left_inv _ := by rfl
  right_inv B := Matrix.ext fun i j ↦ by fin_cases j; rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Linear isometry identifying `EuclideanSpace ℝ (Fin p)` with `(soPQPair p 1).p`
(`main.tex:960-961`). -/
def lorentzPEquiv (p : ℕ) : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] (soPQPair p 1).p :=
  LinearEquiv.isometryOfInner
    ((EuclideanSpace.equiv (Fin p) ℝ).toLinearEquiv.trans
      ((vecToColEquiv p).trans (soPQPEquiv p 1)))
    fun x y ↦ by
      change ⟪soPQPEquiv p 1 (Matrix.of fun i _ ↦ x.ofLp i),
        soPQPEquiv p 1 (Matrix.of fun i _ ↦ y.ofLp i)⟫_ℝ = ⟪x, y⟫_ℝ
      rw [inner_soPQPEquiv, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

@[simp]
theorem lorentzPEquiv_mat {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (lorentzPEquiv p x).1.mat =
      Matrix.fromBlocks 0 (Matrix.of fun i (_ : Fin 1) ↦ x i)
        (Matrix.of fun (_ : Fin 1) i ↦ x i) 0 := by
  have h : (lorentzPEquiv p x).1.mat =
      (soPQPEquiv p 1 (vecToColEquiv p (EuclideanSpace.equiv (Fin p) ℝ x))).1.mat := rfl
  rw [h, soPQPEquiv_mat]
  apply Matrix.ext; intro r s
  rcases r with i | j <;> rcases s with i' | j' <;>
    simp <;> rfl

/-- Embedding `LieAlgebra.Orthogonal.so (Fin p) ℝ ≃ₗ[ℝ] (soPQPair p 1).kSub` (`so(1) = 0`,
`main.tex:960-965`). -/
def lorentzKEquiv (p : ℕ) : LieAlgebra.Orthogonal.so (Fin p) ℝ ≃ₗ[ℝ] (soPQPair p 1).kSub where
  toFun A := soPQKEquiv p 1 (A, 0)
  invFun Z := ((soPQKEquiv p 1).symm Z).1
  left_inv A := by simp
  right_inv Z := by
    have h2 : ((soPQKEquiv p 1).symm Z).2 = 0 := by
      let D := ((soPQKEquiv p 1).symm Z).2
      apply Subtype.ext; apply Matrix.ext; intro i j
      fin_cases i; fin_cases j
      have hd := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin 1) ℝ _).mp D.2) 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd
      change D.1 0 0 = 0
      linarith
    calc soPQKEquiv p 1 (((soPQKEquiv p 1).symm Z).1, 0)
        = soPQKEquiv p 1 (((soPQKEquiv p 1).symm Z).1, ((soPQKEquiv p 1).symm Z).2) := by rw [h2]
      _ = Z := (soPQKEquiv p 1).apply_symm_apply Z
  map_add' A₁ A₂ := by
    change soPQKEquiv p 1 (A₁ + A₂, 0) = soPQKEquiv p 1 (A₁, 0) + soPQKEquiv p 1 (A₂, 0)
    rw [← map_add]; congr 1; simp
  map_smul' c A := by
    change soPQKEquiv p 1 (c • A, 0) = c • soPQKEquiv p 1 (A, 0)
    rw [← map_smul]; congr 1; simp

@[simp]
theorem lorentzKEquiv_mat {p : ℕ} (A : LieAlgebra.Orthogonal.so (Fin p) ℝ) :
    (lorentzKEquiv p A).1.mat = Matrix.fromBlocks A.1 0 0 0 := by
  have h : (lorentzKEquiv p A).1.mat = (soPQKEquiv p 1 (A, 0)).1.mat := rfl
  rw [h, soPQKEquiv_mat, ZeroMemClass.coe_zero]

/-- Skew-symmetric wedge matrix `(x ∧ y)_{i, j} = x_i y_j - x_j y_i` in `so(p)`
(`main.tex:963-965`). -/
def wedgeMat {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) : LieAlgebra.Orthogonal.so (Fin p) ℝ :=
  ⟨Matrix.of fun i j ↦ x i * y j - x j * y i, by
    rw [LieAlgebra.Orthogonal.mem_so]
    apply Matrix.ext; intro i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    ring⟩

private lemma fromBlocks_sub {m n α : Type*} [AddCommGroup α]
    (A₁ A₂ : Matrix m m α) (B₁ B₂ : Matrix m n α)
    (C₁ C₂ : Matrix n m α) (D₁ D₂ : Matrix n n α) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

/-- §2.3.3 (`main.tex:962-965`): `[x, y] = x ∧ y`, i.e. `A(x) y = x ∧ y`. -/
theorem lorentz_mapA_eq_wedge {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    (soPQPair p 1).mapA (lorentzPEquiv p x) (lorentzPEquiv p y) =
      lorentzKEquiv p (wedgeMat x y) := by
  apply Subtype.ext; apply SoPQ.ext
  rw [SymmetricLiePair.coe_mapA_apply, SoPQ.mat_lie, lorentzPEquiv_mat, lorentzPEquiv_mat,
    lorentzKEquiv_mat]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_sub, sub_zero, Matrix.fromBlocks_inj, true_and]
  exact ⟨Matrix.ext fun i j ↦ by simp [wedgeMat, Matrix.mul_apply, mul_comm (y i)],
    Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]⟩

theorem lorentz_mapB_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (A : LieAlgebra.Orthogonal.so (Fin p) ℝ) :
    (soPQPair p 1).mapB (lorentzPEquiv p x) (lorentzKEquiv p A) =
      lorentzPEquiv p (WithLp.toLp 2 (-(A.1 *ᵥ x.ofLp))) := by
  apply Subtype.ext; apply SoPQ.ext
  rw [SymmetricLiePair.coe_mapB_apply, SoPQ.mat_lie, lorentzPEquiv_mat, lorentzKEquiv_mat,
    lorentzPEquiv_mat]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    fromBlocks_sub, sub_zero, zero_sub, Matrix.fromBlocks_inj, true_and]
  refine ⟨?_, ?_, trivial⟩
  · apply Matrix.ext; intro i j; fin_cases j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · apply Matrix.ext; intro i j; fin_cases i
    have hA_skew := (LieAlgebra.Orthogonal.mem_so (Fin p) ℝ A.1).mp A.2
    have hA_anti : ∀ k : Fin p, A.1 k j = -A.1 j k := fun k ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA_skew j) k
    simp only [Matrix.mul_apply, Matrix.of_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
    calc ∑ k : Fin p, x k * A.1 k j = ∑ k : Fin p, x k * (-A.1 j k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hA_anti k]
      _ = -∑ k : Fin p, A.1 j k * x k := by rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring

/-- §2.3.3 (`main.tex:971-973`): `f(x) y = ‖x‖² y - ⟪x, y⟫ x`. -/
theorem lorentz_opF_apply {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    (soPQPair p 1).opF (lorentzPEquiv p x) (lorentzPEquiv p y) =
      lorentzPEquiv p (‖x‖ ^ 2 • y - ⟪x, y⟫_ℝ • x) := by
  rw [SymmetricLiePair.opF_apply, lorentz_mapA_eq_wedge, lorentz_mapB_apply]
  congr 1; ext i
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, wedgeMat, Matrix.of_apply, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Finset.sum_mul]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- §2.3.3 (`main.tex:966-969`): for `x ≠ 0`, `ker A(x) = ℝ ∙ x` and `rank A(x) = p - 1`. -/
theorem lorentz_ker_and_rank_mapA {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    LinearMap.ker ((soPQPair p 1).mapA (lorentzPEquiv p x)) =
      ℝ ∙ (lorentzPEquiv p x) ∧
    Module.finrank ℝ (LinearMap.range ((soPQPair p 1).mapA (lorentzPEquiv p x))) = p - 1 := by
  have hx_norm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hker : LinearMap.ker ((soPQPair p 1).mapA (lorentzPEquiv p x)) =
      ℝ ∙ (lorentzPEquiv p x) := by
    rw [← (soPQPair p 1).ker_opF_eq_ker_mapA]
    refine le_antisymm (fun Y hY ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · obtain ⟨y, rfl⟩ := (lorentzPEquiv p).surjective Y
      rw [LinearMap.mem_ker, lorentz_opF_apply, ← map_zero (lorentzPEquiv p).toLinearMap] at hY
      have hy := sub_eq_zero.mp ((lorentzPEquiv p).injective hY)
      have hy_eq : y = (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x := by
        apply smul_right_injective _ hx_norm; dsimp only
        rw [smul_smul, mul_div_cancel₀ _ hx_norm, hy]
      rw [hy_eq, LinearIsometryEquiv.map_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · exact SetLike.mem_coe.mpr <| LinearMap.mem_ker.mpr <| by
        rw [lorentz_opF_apply, real_inner_self_eq_norm_sq, sub_self, map_zero]
  refine ⟨hker, ?_⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ((soPQPair p 1).mapA (lorentzPEquiv p x))
  have hne : lorentzPEquiv p x ≠ 0 :=
    fun h0 ↦ hx ((lorentzPEquiv p).injective (h0.trans (map_zero _).symm))
  have hp_pos : 1 ≤ p := by
    by_contra hp0; have hpz : p = 0 := by omega
    subst hpz; exact hx (Subsingleton.elim x 0)
  rw [hker, finrank_span_singleton hne, (finrank_soPQ_kSub_and_p p 1).2, mul_one] at hrk
  omega

/-- §2.3.3 (`main.tex:978-980`): for `1 ≤ p` and all `x ∈ ℝᵖ`,
`det(t I_p - f(x)) = t (t - ‖x‖²)^{p - 1}`. -/
theorem lorentz_charpoly_opF {p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin p)) :
    ((soPQPair p 1).opF (lorentzPEquiv p x)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (‖x‖ ^ 2)) ^ (p - 1) := by
  have hp_dim : Module.finrank ℝ (soPQPair p 1).p = p := by
    rw [(finrank_soPQ_kSub_and_p p 1).2, mul_one]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, norm_zero, zero_pow two_ne_zero, map_zero, sub_zero]
    have hop0 : (soPQPair p 1).opF 0 = 0 := by
      apply LinearMap.ext; intro y; apply Subtype.ext
      rw [(soPQPair p 1).opF_apply, (soPQPair p 1).coe_mapB_apply, (soPQPair p 1).coe_mapA_apply]
      simp
    rw [hop0, LinearMap.charpoly_zero, hp_dim, ← pow_succ']
    congr 1; omega
  · let v₀ : (soPQPair p 1).p := lorentzPEquiv p x
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ hx ((lorentzPEquiv p).injective (h0.trans (map_zero _).symm))
    let W : Fin 2 → Submodule ℝ (soPQPair p 1).p := ![ℝ ∙ v₀, (ℝ ∙ v₀)ᗮ]
    let c : Fin 2 → ℝ := ![0, ‖x‖ ^ 2]
    have horth : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).Pairwise
        fun i j ↦ ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
      intro i _ j _ hij u hu v hv; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Submodule.inner_right_of_mem_orthogonal hu hv
      · rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hv hu
      · exact absurd rfl hij
    have hspan : (⨆ i ∈ (Finset.univ : Finset (Fin 2)), W i) = ⊤ := by
      have heq : (⨆ i ∈ (Finset.univ : Finset (Fin 2)), W i) = (ℝ ∙ v₀) ⊔ (ℝ ∙ v₀)ᗮ := by
        refine le_antisymm (iSup₂_le fun i _ ↦ ?_)
          (sup_le (le_biSup W (Finset.mem_univ 0)) (le_biSup W (Finset.mem_univ 1)))
        fin_cases i
        · exact le_sup_left
        · exact le_sup_right
      rw [heq]; apply Submodule.eq_top_of_finrank_eq
      have ho : ∀ u ∈ (ℝ ∙ v₀), ∀ v ∈ (ℝ ∙ v₀)ᗮ, ⟪u, v⟫_ℝ = 0 :=
        fun _ hu _ hv ↦ Submodule.inner_right_of_mem_orthogonal hu hv
      rw [← (orthogonalSupEquivProd _ _ ho).finrank_eq, Module.finrank_prod,
        Submodule.finrank_add_finrank_orthogonal]
    have hT : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ u ∈ W i,
        (soPQPair p 1).opF v₀ u = c i • u := by
      intro i _ u hu; fin_cases i
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
        change (soPQPair p 1).opF (lorentzPEquiv p x) (r • lorentzPEquiv p x) = 0 • _
        rw [map_smul, lorentz_opF_apply, real_inner_self_eq_norm_sq, sub_self, map_zero,
          smul_zero, zero_smul]
      · obtain ⟨y, rfl⟩ := (lorentzPEquiv p).surjective u
        have hxy0 : ⟪x, y⟫_ℝ = 0 := by
          have h1 : ⟪v₀, lorentzPEquiv p y⟫_ℝ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
          rwa [(lorentzPEquiv p).inner_map_map] at h1
        change (soPQPair p 1).opF (lorentzPEquiv p x) (lorentzPEquiv p y) =
          (‖x‖ ^ 2) • lorentzPEquiv p y
        rw [lorentz_opF_apply, hxy0, zero_smul, sub_zero, LinearIsometryEquiv.map_smul]
    rw [charpoly_eq_prod_pow_of_pairwise_orthogonal_smul Finset.univ W c horth hspan _ hT,
      Fin.prod_univ_two]
    change (Polynomial.X - Polynomial.C 0) ^ Module.finrank ℝ (ℝ ∙ v₀) *
      (Polynomial.X - Polynomial.C (‖x‖ ^ 2)) ^ Module.finrank ℝ (ℝ ∙ v₀)ᗮ = _
    rw [map_zero, sub_zero, finrank_span_singleton hv₀, pow_one]
    congr 2
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    rw [finrank_span_singleton hv₀, hp_dim] at hadd; omega

/-- §2.3.3 (`main.tex:985-992`): for `1 ≤ p` and `k ≤ p - 1`,
`P_k(x) = (p - 1).choose k * ‖x‖ ^ (2 * k)`. -/
theorem lorentz_polyP_eq {p k : ℕ} (hp : 1 ≤ p) (hk : k ≤ p - 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    (soPQPair p 1).polyP k (lorentzPEquiv p x) =
      ((p - 1).choose k : ℝ) * ‖x‖ ^ (2 * k) := by
  have hp_dim : Module.finrank ℝ (soPQPair p 1).p = p := by
    rw [(finrank_soPQ_kSub_and_p p 1).2, mul_one]
  rw [SymmetricLiePair.polyP_def, hp_dim, lorentz_charpoly_opF hp x,
    show p - k = (p - 1 - k) + 1 by omega, Polynomial.coeff_X_mul,
    show Polynomial.X - Polynomial.C (‖x‖ ^ 2) = Polynomial.X + Polynomial.C (-(‖x‖ ^ 2)) by
      rw [map_neg, sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow, show p - 1 - (p - 1 - k) = k by omega,
    Nat.choose_symm hk]
  rw [neg_eq_neg_one_mul (‖x‖ ^ 2), mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, ← pow_mul, mul_comm]

/-- §2.3.3 & §2.6.3 (`main.tex:991, 1243`): `D(x) = P_{p - 1}(x) = ‖x‖^{2(p - 1)}`. -/
theorem lorentz_discriminant_eq {p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin p)) :
    (soPQPair p 1).discriminant (soPQCartan hp) (lorentzPEquiv p x) = ‖x‖ ^ (2 * (p - 1)) := by
  rw [SymmetricLiePair.discriminant_def, (finrank_soPQ_kSub_and_p p 1).2, mul_one,
    finrank_soPQCartan hp, lorentz_polyP_eq hp le_rfl x, Nat.choose_self, Nat.cast_one, one_mul]

private lemma lorentz_choose_two_identity {p : ℕ} (hp : 1 ≤ p) :
    (p - 1) * (p - 2) + 2 * (p - 1) = p * (p - 1) := by
  rcases eq_or_lt_of_le hp with rfl | _
  · rfl
  · have hsub : p - 2 + 2 = p := by omega
    calc (p - 1) * (p - 2) + 2 * (p - 1) = (p - 1) * (p - 2 + 2) := by ring
      _ = p * (p - 1) := by rw [hsub, mul_comm]

private lemma lorentz_finrank_ker_ad {p : ℕ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ (SoPQ p 1) (lorentzPEquiv p x : SoPQ p 1))) =
      1 + (p - 1) * (p - 2) / 2 := by
  have hv_ne : lorentzPEquiv p x ≠ 0 :=
    fun h0 ↦ hx ((lorentzPEquiv p).injective (h0.trans (map_zero _).symm))
  have hrkF := LinearMap.finrank_range_add_finrank_ker ((soPQPair p 1).opF (lorentzPEquiv p x))
  rw [(soPQPair p 1).ker_opF_eq_ker_mapA, (lorentz_ker_and_rank_mapA hx).1,
    finrank_span_singleton hv_ne, (finrank_soPQ_kSub_and_p p 1).2, mul_one] at hrkF
  have hrkB := LinearMap.finrank_range_add_finrank_ker ((soPQPair p 1).mapB (lorentzPEquiv p x))
  rw [← (soPQPair p 1).finrank_range_opF_eq_finrank_range_mapB,
    show Module.finrank ℝ (LinearMap.range ((soPQPair p 1).opF (lorentzPEquiv p x))) = p - 1 by
      omega,
    (finrank_soPQ_kSub_and_p p 1).1, show 1 * (1 - 1) / 2 = 0 from rfl, add_zero] at hrkB
  have h2 := lorentz_choose_two_identity hp
  have hkerB : Module.finrank ℝ (LinearMap.ker ((soPQPair p 1).mapB (lorentzPEquiv p x))) =
      (p - 1) * (p - 2) / 2 := by omega
  have horth_kp : ∀ u ∈
      (LinearMap.ker ((soPQPair p 1).mapB (lorentzPEquiv p x))).map (soPQPair p 1).kSub.subtype,
      ∀ v ∈ (LinearMap.ker ((soPQPair p 1).mapA (lorentzPEquiv p x))).map
        (soPQPair p 1).p.subtype, ⟪u, v⟫_ℝ = 0 := by
    rintro _ ⟨z, _, rfl⟩ _ ⟨y, _, rfl⟩
    exact (soPQPair p 1).inner_eq_zero_of_mem_k_mem_p z.2 y.2
  have hk_eq : LinearMap.ker (LieAlgebra.ad ℝ (SoPQ p 1) (lorentzPEquiv p x : SoPQ p 1)) ⊓
      (soPQPair p 1).kSub =
      (LinearMap.ker ((soPQPair p 1).mapB (lorentzPEquiv p x))).map
        (soPQPair p 1).kSub.subtype := by
    ext ξ; simp only [Submodule.mem_inf, LinearMap.mem_ker, LieAlgebra.ad_apply, Submodule.mem_map,
      Submodule.subtype_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨ξ, h2⟩, Subtype.ext ?_, rfl⟩, fun ⟨z, hz, hξ⟩ ↦ ⟨?_, hξ ▸ z.2⟩⟩
    · rw [SymmetricLiePair.coe_mapB_apply, ZeroMemClass.coe_zero]; exact h1
    · rw [← hξ, ← SymmetricLiePair.coe_mapB_apply]; exact congrArg Subtype.val hz
  have hp_eq : LinearMap.ker (LieAlgebra.ad ℝ (SoPQ p 1) (lorentzPEquiv p x : SoPQ p 1)) ⊓
      (soPQPair p 1).p =
      (LinearMap.ker ((soPQPair p 1).mapA (lorentzPEquiv p x))).map (soPQPair p 1).p.subtype := by
    ext ξ; simp only [Submodule.mem_inf, LinearMap.mem_ker, LieAlgebra.ad_apply, Submodule.mem_map,
      Submodule.subtype_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨ξ, h2⟩, Subtype.ext ?_, rfl⟩, fun ⟨y, hy, hξ⟩ ↦ ⟨?_, hξ ▸ y.2⟩⟩
    · rw [SymmetricLiePair.coe_mapA_apply, ZeroMemClass.coe_zero]; exact h1
    · rw [← hξ, ← SymmetricLiePair.coe_mapA_apply]; exact congrArg Subtype.val hy
  rw [(soPQPair p 1).ker_ad_eq_sup_inf (lorentzPEquiv p x), hk_eq, hp_eq,
    ← (orthogonalSupEquivProd _ _ horth_kp).finrank_eq, Module.finrank_prod,
    ((LinearMap.ker ((soPQPair p 1).mapB _)).equivMapOfInjective _
      Subtype.val_injective).finrank_eq.symm,
    ((LinearMap.ker ((soPQPair p 1).mapA _)).equivMapOfInjective _
      Subtype.val_injective).finrank_eq.symm,
    hkerB, (lorentz_ker_and_rank_mapA hx).1, finrank_span_singleton hv_ne, add_comm]

/-- §2.3.3 (`main.tex:994-997`): for `1 ≤ p` and all `x ∈ ℝᵖ`,
`det(t I_k - g(x)) = t^{(p - 1)(p - 2) / 2} (t - ‖x‖²)^{p - 1}`. -/
theorem lorentz_charpoly_opG {p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin p)) :
    ((soPQPair p 1).opG (lorentzPEquiv p x)).charpoly =
      Polynomial.X ^ ((p - 1) * (p - 2) / 2) *
        (Polynomial.X - Polynomial.C (‖x‖ ^ 2)) ^ (p - 1) := by
  have hrel := (soPQPair p 1).X_pow_mul_charpoly_opF_eq (lorentzPEquiv p x)
  rw [(finrank_soPQ_kSub_and_p p 1).1, (finrank_soPQ_kSub_and_p p 1).2, mul_one,
    show 1 * (1 - 1) / 2 = 0 from rfl, add_zero, lorentz_charpoly_opF hp x,
    ← mul_assoc, ← pow_succ] at hrel
  have h2 := lorentz_choose_two_identity hp
  have hexp : p * (p - 1) / 2 + 1 = p + (p - 1) * (p - 2) / 2 := by omega
  rw [hexp, pow_add, mul_assoc] at hrel
  exact (mul_left_cancel₀ (pow_ne_zero p Polynomial.X_ne_zero) hrel).symm

/-- §2.6.3 (`main.tex:1230-1231`): for `x = ξ e_0` (`ξ ≠ 0`),
`φ_±(y) = ± (1 / ξ) (x ∧ y) + y` on `(ℝ x)ᗮ`. -/
def lorentzPhi {p : ℕ} (sgn : ℝ) (x : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) :
    (ℝ ∙ x)ᗮ →ₗ[ℝ] SoPQ p 1 where
  toFun y := (sgn / ξ) • (lorentzKEquiv p (wedgeMat x y.1) : SoPQ p 1) +
    (lorentzPEquiv p y.1 : SoPQ p 1)
  map_add' y₁ y₂ := by
    have hw : wedgeMat x (y₁.1 + y₂.1) = wedgeMat x y₁.1 + wedgeMat x y₂.1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j; simp [wedgeMat]; ring
    simp only [Submodule.coe_add, hw, map_add, smul_add]
    abel
  map_smul' c y := by
    have hw : wedgeMat x (c • y.1) = c • wedgeMat x y.1 := by
      apply Subtype.ext; apply Matrix.ext; intro i j; simp [wedgeMat]; ring
    simp only [SetLike.val_smul, RingHom.id_apply, hw, map_smul, smul_add]
    module

theorem lorentzPhi_injective {p : ℕ} (sgn : ℝ) (x : EuclideanSpace ℝ (Fin p)) (ξ : ℝ) :
    Function.Injective (lorentzPhi sgn x ξ) := by
  intro y₁ y₂ h
  have hp := congrArg (soPQPair p 1).projP h
  simp only [lorentzPhi, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    (soPQPair p 1).projP_of_mem_kSub (lorentzKEquiv p _).2, smul_zero, zero_add] at hp
  have hp' : lorentzPEquiv p y₁.1 = lorentzPEquiv p y₂.1 := by
    apply Subtype.ext
    have h1 := (soPQPair p 1).coe_projP_of_mem_p (lorentzPEquiv p y₁.1).2
    have h2 := (soPQPair p 1).coe_projP_of_mem_p (lorentzPEquiv p y₂.1).2
    exact h1.symm.trans ((congrArg Subtype.val hp).trans h2)
  exact Subtype.ext ((lorentzPEquiv p).injective hp')

theorem lorentz_ad_lorentzPhi {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hx_norm : ‖x‖ ^ 2 = ξ ^ 2) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (y : (ℝ ∙ x)ᗮ) :
    ⁅(lorentzPEquiv p x : SoPQ p 1), lorentzPhi sgn x ξ y⁆ =
      (sgn * ξ) • lorentzPhi sgn x ξ y := by
  have hxy0 : ⟪x, y.1⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  have hbr1 : ⁅(lorentzPEquiv p x : SoPQ p 1), (lorentzPEquiv p y.1 : SoPQ p 1)⁆ =
      (lorentzKEquiv p (wedgeMat x y.1) : SoPQ p 1) := by
    simpa [SymmetricLiePair.coe_mapA_apply] using congrArg Subtype.val (lorentz_mapA_eq_wedge x y.1)
  have hbr2 : ⁅(lorentzPEquiv p x : SoPQ p 1), (lorentzKEquiv p (wedgeMat x y.1) : SoPQ p 1)⁆ =
      ξ ^ 2 • (lorentzPEquiv p y.1 : SoPQ p 1) := by
    have hop := congrArg Subtype.val (lorentz_opF_apply x y.1)
    rw [SymmetricLiePair.coe_opF_apply, hbr1, hx_norm, hxy0, zero_smul, sub_zero,
      LinearIsometryEquiv.map_smul, Submodule.coe_smul_of_tower] at hop
    exact hop
  dsimp only [lorentzPhi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lie_add, lie_smul, hbr2, hbr1, smul_add, smul_smul, smul_smul]
  have hc1 : (sgn / ξ) * ξ ^ 2 = sgn * ξ := by field_simp [hξ]
  have hc2 : (sgn * ξ) * (sgn / ξ) = 1 := by
    have hmul : (sgn * ξ) * (sgn / ξ) = sgn ^ 2 := by field_simp [hξ]
    rw [hmul, hsgn]
  rw [hc1, hc2, one_smul, add_comm]

/-- §2.3.3 & §2.6.3 (`main.tex:1000-1005, 1246-1249`): for `1 ≤ p` and all `x ∈ ℝᵖ`,
`det(t I_g - ad x) = t^{1 + (p - 1)(p - 2) / 2} (t - ‖x‖)^{p - 1} (t + ‖x‖)^{p - 1}`. -/
theorem lorentz_charpoly_ad {p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin p)) :
    (LieAlgebra.ad ℝ (SoPQ p 1) (lorentzPEquiv p x : SoPQ p 1)).charpoly =
      Polynomial.X ^ (1 + (p - 1) * (p - 2) / 2) *
        (Polynomial.X - Polynomial.C ‖x‖) ^ (p - 1) *
        (Polynomial.X + Polynomial.C ‖x‖) ^ (p - 1) := by
  have hg_dim : Module.finrank ℝ (SoPQ p 1) = p * (p - 1) / 2 + p := by
    rw [(soPQPair p 1).finrank_eq_add, (finrank_soPQ_kSub_and_p p 1).1,
      (finrank_soPQ_kSub_and_p p 1).2, mul_one, show 1 * (1 - 1) / 2 = 0 from rfl, add_zero]
  have h2 := lorentz_choose_two_identity hp
  have hexp : 1 + (p - 1) * (p - 2) / 2 + (p - 1) + (p - 1) = p * (p - 1) / 2 + p := by omega
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, ZeroMemClass.coe_zero, map_zero, LinearMap.charpoly_zero, norm_zero, map_zero,
      sub_zero, add_zero, hg_dim, ← hexp, pow_add, pow_add]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let X₀ : SoPQ p 1 := (lorentzPEquiv p x : SoPQ p 1)
    let T := LieAlgebra.ad ℝ (SoPQ p 1) X₀
    have hTsymm : T.IsSymmetric := (soPQPair p 1).ad_isSymmetric (lorentzPEquiv p x)
    let W₀ : Submodule ℝ (SoPQ p 1) := LinearMap.ker T
    let W₁ : Submodule ℝ (SoPQ p 1) := LinearMap.range (lorentzPhi 1 x ‖x‖)
    let W₂ : Submodule ℝ (SoPQ p 1) := LinearMap.range (lorentzPhi (-1) x ‖x‖)
    let W : Fin 3 → Submodule ℝ (SoPQ p 1) := ![W₀, W₁, W₂]
    let c : Fin 3 → ℝ := ![0, ‖x‖, -‖x‖]
    have hT_W : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ u ∈ W i, T u = c i • u := by
      intro i _ u hu
      fin_cases i
      · simpa [W, c, W₀] using LinearMap.mem_ker.mp hu
      · obtain ⟨y, rfl⟩ := hu
        simpa [W, c, W₁, T, X₀] using
          lorentz_ad_lorentzPhi hnorm_pos.ne' rfl 1 (by norm_num) y
      · obtain ⟨y, rfl⟩ := hu
        simpa [W, c, W₂, T, X₀] using
          lorentz_ad_lorentzPhi hnorm_pos.ne' rfl (-1) (by norm_num) y
    have horth : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
        fun i j ↦ ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
      intro i _ j _ hij u hu v hv
      have hci_ne : c i ≠ c j := by
        have hc0 : c ⟨0, by omega⟩ = 0 := rfl
        have hc1 : c ⟨1, by omega⟩ = ‖x‖ := rfl
        have hc2 : c ⟨2, by omega⟩ = -‖x‖ := rfl
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · intro h; rw [hc0, hc1] at h; linarith
        · intro h; rw [hc0, hc2] at h; linarith
        · intro h; rw [hc1, hc0] at h; linarith
        · exact absurd rfl hij
        · intro h; rw [hc1, hc2] at h; linarith
        · intro h; rw [hc2, hc0] at h; linarith
        · intro h; rw [hc2, hc1] at h; linarith
        · exact absurd rfl hij
      have hsymm_uv : c i * ⟪u, v⟫_ℝ = c j * ⟪u, v⟫_ℝ := by
        calc c i * ⟪u, v⟫_ℝ = ⟪c i • u, v⟫_ℝ := (real_inner_smul_left u v (c i)).symm
          _ = ⟪T u, v⟫_ℝ := by rw [hT_W i (Finset.mem_univ i) u hu]
          _ = ⟪u, T v⟫_ℝ := hTsymm u v
          _ = ⟪u, c j • v⟫_ℝ := by rw [hT_W j (Finset.mem_univ j) v hv]
          _ = c j * ⟪u, v⟫_ℝ := real_inner_smul_right u v (c j)
      exact (mul_eq_zero.mp (show (c i - c j) * ⟪u, v⟫_ℝ = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hci_ne)
    have hdim_orth : Module.finrank ℝ (ℝ ∙ x)ᗮ = p - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
      rw [finrank_span_singleton hx, finrank_euclideanSpace, Fintype.card_fin] at hadd
      omega
    have hdim1 : Module.finrank ℝ W₁ = p - 1 := by
      rw [← (LinearEquiv.ofInjective _ (lorentzPhi_injective 1 x ‖x‖)).finrank_eq, hdim_orth]
    have hdim2 : Module.finrank ℝ W₂ = p - 1 := by
      rw [← (LinearEquiv.ofInjective _ (lorentzPhi_injective (-1) x ‖x‖)).finrank_eq, hdim_orth]
    have hdim0 : Module.finrank ℝ W₀ = 1 + (p - 1) * (p - 2) / 2 := lorentz_finrank_ker_ad hp hx
    have hspan : (⨆ i ∈ (Finset.univ : Finset (Fin 3)), W i) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h01 : ∀ u ∈ W₀, ∀ v ∈ W₁, ⟪u, v⟫_ℝ = 0 :=
        horth (Finset.mem_univ 0) (Finset.mem_univ 1) (by decide)
      have h012 : ∀ u ∈ W₀ ⊔ W₁, ∀ v ∈ W₂, ⟪u, v⟫_ℝ = 0 := by
        intro u hu v hv
        obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hu
        rw [inner_add_left,
          horth (Finset.mem_univ 0) (Finset.mem_univ 2) (by decide) u₀ hu₀ v hv,
          horth (Finset.mem_univ 1) (Finset.mem_univ 2) (by decide) u₁ hu₁ v hv, add_zero]
      have hsup_eq : (⨆ i ∈ (Finset.univ : Finset (Fin 3)), W i) = (W₀ ⊔ W₁) ⊔ W₂ := by
        refine le_antisymm (iSup₂_le fun i _ ↦ ?_) (sup_le (sup_le (le_biSup W (Finset.mem_univ 0))
          (le_biSup W (Finset.mem_univ 1))) (le_biSup W (Finset.mem_univ 2)))
        fin_cases i
        · exact le_trans le_sup_left le_sup_left
        · exact le_trans le_sup_right le_sup_left
        · exact le_sup_right
      rw [hsup_eq, ← (orthogonalSupEquivProd _ _ h012).finrank_eq, Module.finrank_prod,
        ← (orthogonalSupEquivProd _ _ h01).finrank_eq, Module.finrank_prod,
        hdim0, hdim1, hdim2, hexp, hg_dim]
    rw [charpoly_eq_prod_pow_of_pairwise_orthogonal_smul Finset.univ W c horth hspan T hT_W,
      Fin.prod_univ_three]
    change (Polynomial.X - Polynomial.C 0) ^ Module.finrank ℝ W₀ *
        (Polynomial.X - Polynomial.C ‖x‖) ^ Module.finrank ℝ W₁ *
        (Polynomial.X - Polynomial.C (-‖x‖)) ^ Module.finrank ℝ W₂ = _
    rw [map_zero, sub_zero, map_neg, sub_neg_eq_add, hdim0, hdim1, hdim2, mul_assoc]

/-! ### §2.6.3 Explicit restricted root spaces and centralizer for $\mathfrak{so}(p, 1)$ -/

/-- Basis vector `e₀ = (1, 0, ..., 0)` of `EuclideanSpace ℝ (Fin p)` (`1 ≤ p`). -/
def lorentzE0 {p : ℕ} (hp : 1 ≤ p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single ⟨0, hp⟩ 1

/-- Root linear form `λ(ξ e₀) = ξ` on `soPQCartan hp` (`main.tex:1224-1225`). -/
def lorentzRootForm {p : ℕ} (hp : 1 ≤ p) : Module.Dual ℝ (soPQCartan hp) where
  toFun u := u.1.1.mat (Sum.inl ⟨0, hp⟩) (Sum.inr 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp]
theorem lorentzRootForm_diag {p : ℕ} (hp : 1 ≤ p) (x : Fin 1 → ℝ) :
    lorentzRootForm hp ⟨soPQDiagMap hp x, ⟨x, rfl⟩⟩ = x 0 := by
  simp [lorentzRootForm, soPQDiagMap_mat, soPQDiagB_apply]

theorem soPQDiagMap_one_eq_smul_e0 {p : ℕ} (hp : 1 ≤ p) (x : Fin 1 → ℝ) :
    soPQDiagMap hp x = lorentzPEquiv p (x 0 • lorentzE0 hp) := by
  apply Subtype.ext; apply SoPQ.ext
  rw [soPQDiagMap_mat, lorentzPEquiv_mat]
  apply Matrix.ext; intro r s
  rcases r with i | j <;> rcases s with i' | j'
  · rfl
  · fin_cases j'
    by_cases hi : i = ⟨0, hp⟩
    · subst hi; simp [soPQDiagB_apply, lorentzE0]
    · simp [soPQDiagB_apply, lorentzE0, hi, show (i : ℕ) ≠ 0 from fun hv ↦ hi (Fin.ext hv)]
  · fin_cases j
    by_cases hi : i' = ⟨0, hp⟩
    · subst hi; simp [soPQDiagB_apply, lorentzE0]
    · simp [soPQDiagB_apply, lorentzE0, hi, show (i' : ℕ) ≠ 0 from fun hv ↦ hi (Fin.ext hv)]
  · rfl

/-- §2.6.3 (`main.tex:1232-1235`): for `x = ξ e₀` (`ξ ≠ 0`),
`g_{±λ} = range (lorentzPhi (±1) x ξ)` and `μ(±λ) = p - 1`. -/
theorem lorentz_rootSpaces_and_multiplicity {p : ℕ} (hp : 1 ≤ p) {ξ : ℝ} (hξ : ξ ≠ 0) :
    let x := ξ • lorentzE0 hp
    (soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp) =
      LinearMap.range (lorentzPhi 1 x ξ) ∧
    (soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp) =
      LinearMap.range (lorentzPhi (-1) x ξ) ∧
    (soPQPair p 1).multiplicity (soPQCartan hp) (lorentzRootForm hp) = p - 1 := by
  intro x
  have he0_norm : ‖lorentzE0 hp‖ = 1 := by simp [lorentzE0]
  have hx_norm : ‖x‖ ^ 2 = ξ ^ 2 := by rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hx_ne : x ≠ 0 := smul_ne_zero hξ (by intro h; have := norm_eq_zero.mpr h; linarith)
  have hdim_orth : Module.finrank ℝ (ℝ ∙ x)ᗮ = p - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
    rw [finrank_span_singleton hx_ne, finrank_euclideanSpace, Fintype.card_fin] at hadd
    omega
  have hle_pos : LinearMap.range (lorentzPhi 1 x ξ) ≤
      (soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp) := by
    rintro _ ⟨y, rfl⟩; rw [(soPQPair p 1).mem_rootSpace_iff]; rintro ⟨_, ⟨t, rfl⟩⟩
    rw [lorentzRootForm_diag]; change ⁅(soPQDiagMap hp t : SoPQ p 1), _⁆ = _
    rw [soPQDiagMap_one_eq_smul_e0 hp t]
    have ht : t 0 • lorentzE0 hp = (t 0 / ξ) • x := by
      dsimp only [x]; rw [smul_smul, div_mul_cancel₀ _ hξ]
    rw [ht, LinearIsometryEquiv.map_smul, Submodule.coe_smul_of_tower, smul_lie,
      lorentz_ad_lorentzPhi hξ hx_norm 1 (by norm_num) y, one_mul, smul_smul,
      div_mul_cancel₀ _ hξ]
  have hle_neg : LinearMap.range (lorentzPhi (-1) x ξ) ≤
      (soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp) := by
    rintro _ ⟨y, rfl⟩; rw [(soPQPair p 1).mem_rootSpace_iff]; rintro ⟨_, ⟨t, rfl⟩⟩
    rw [LinearMap.neg_apply, lorentzRootForm_diag]; change ⁅(soPQDiagMap hp t : SoPQ p 1), _⁆ = _
    rw [soPQDiagMap_one_eq_smul_e0 hp t]
    have ht : t 0 • lorentzE0 hp = (t 0 / ξ) • x := by
      dsimp only [x]; rw [smul_smul, div_mul_cancel₀ _ hξ]
    rw [ht, LinearIsometryEquiv.map_smul, Submodule.coe_smul_of_tower, smul_lie,
      lorentz_ad_lorentzPhi hξ hx_norm (-1) (by norm_num) y, smul_smul]
    congr 1; field_simp [hξ]
  have hdim_r1 : Module.finrank ℝ (LinearMap.range (lorentzPhi 1 x ξ)) = p - 1 := by
    rw [← (LinearEquiv.ofInjective _ (lorentzPhi_injective 1 x ξ)).finrank_eq, hdim_orth]
  have hdim_r2 : Module.finrank ℝ (LinearMap.range (lorentzPhi (-1) x ξ)) = p - 1 := by
    rw [← (LinearEquiv.ofInjective _ (lorentzPhi_injective (-1) x ξ)).finrank_eq, hdim_orth]
  have hcent_dim : Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) 0) =
      1 + (p - 1) * (p - 2) / 2 := by
    have hker_eq : (soPQPair p 1).rootSpace (soPQCartan hp) 0 =
        LinearMap.ker (LieAlgebra.ad ℝ (SoPQ p 1) (lorentzPEquiv p x : SoPQ p 1)) := by
      ext η
      rw [(soPQPair p 1).mem_rootSpace_iff, LinearMap.mem_ker]
      constructor
      · intro h
        have hx_map : lorentzPEquiv p x = soPQDiagMap hp (fun _ ↦ ξ) :=
          (soPQDiagMap_one_eq_smul_e0 hp (fun _ ↦ ξ)).symm
        simpa [hx_map] using h ⟨soPQDiagMap hp (fun _ ↦ ξ), ⟨fun _ ↦ ξ, rfl⟩⟩
      · intro h ⟨_, ⟨t, rfl⟩⟩
        rw [LinearMap.zero_apply, zero_smul]
        change ⁅(soPQDiagMap hp t : SoPQ p 1), η⁆ = 0
        rw [soPQDiagMap_one_eq_smul_e0 hp t]
        have ht : t 0 • lorentzE0 hp = (t 0 / ξ) • x := by
          dsimp only [x]; rw [smul_smul, div_mul_cancel₀ _ hξ]
        rw [ht, LinearIsometryEquiv.map_smul, Submodule.coe_smul_of_tower, smul_lie,
          show ⁅(lorentzPEquiv p x : SoPQ p 1), η⁆ = 0 from h, smul_zero]
    rw [hker_eq]
    exact lorentz_finrank_ker_ad hp hx_ne
  have hlam_ne : lorentzRootForm hp ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 ⟨soPQDiagMap hp (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩⟩
    simp [lorentzRootForm_diag] at h1
  have hpm_ne : lorentzRootForm hp ≠ -lorentzRootForm hp := fun heq ↦ hlam_ne <|
    LinearMap.ext fun u ↦ by
      have hu := LinearMap.congr_fun heq u
      simp only [LinearMap.neg_apply, LinearMap.zero_apply] at hu ⊢; linarith
  have horth01 : ∀ u ∈ (soPQPair p 1).rootSpace (soPQCartan hp) 0,
      ∀ v ∈ (soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp), ⟪u, v⟫_ℝ = 0 :=
    fun _ hu _ hv ↦ (soPQPair p 1).inner_eq_zero_of_mem_rootSpace hlam_ne.symm hu hv
  have horth012 : ∀ u ∈ (soPQPair p 1).rootSpace (soPQCartan hp) 0 ⊔
      (soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp),
      ∀ v ∈ (soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp), ⟪u, v⟫_ℝ = 0 := by
    intro u hu v hv
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_left,
      (soPQPair p 1).inner_eq_zero_of_mem_rootSpace (neg_ne_zero.mpr hlam_ne).symm hu₀ hv,
      (soPQPair p 1).inner_eq_zero_of_mem_rootSpace hpm_ne hu₁ hv, add_zero]
  have hle_tot : Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) 0) +
      Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp)) +
      Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp)) ≤
      p * (p - 1) / 2 + p := by
    have hsup := Submodule.finrank_le
      (((soPQPair p 1).rootSpace (soPQCartan hp) 0 ⊔
        (soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp)) ⊔
        (soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp))
    rw [← (orthogonalSupEquivProd _ _ horth012).finrank_eq, Module.finrank_prod,
      ← (orthogonalSupEquivProd _ _ horth01).finrank_eq, Module.finrank_prod,
      (soPQPair p 1).finrank_eq_add, (finrank_soPQ_kSub_and_p p 1).1,
      (finrank_soPQ_kSub_and_p p 1).2, mul_one, show 1 * (1 - 1) / 2 = 0 from rfl, add_zero] at hsup
    exact hsup
  have hge1 : p - 1 ≤
      Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp)) :=
    hdim_r1 ▸ Submodule.finrank_mono hle_pos
  have hge2 : p - 1 ≤
      Module.finrank ℝ ((soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp)) :=
    hdim_r2 ▸ Submodule.finrank_mono hle_neg
  have h2 := lorentz_choose_two_identity hp
  have hexp : 1 + (p - 1) * (p - 2) / 2 + (p - 1) + (p - 1) = p * (p - 1) / 2 + p := by omega
  rw [hcent_dim] at hle_tot
  have heq1 : Module.finrank ℝ
      ((soPQPair p 1).rootSpace (soPQCartan hp) (lorentzRootForm hp)) = p - 1 := by omega
  have heq2 : Module.finrank ℝ
      ((soPQPair p 1).rootSpace (soPQCartan hp) (-lorentzRootForm hp)) = p - 1 := by omega
  refine ⟨(Submodule.eq_of_le_of_finrank_eq hle_pos (hdim_r1.trans heq1.symm)).symm,
    (Submodule.eq_of_le_of_finrank_eq hle_neg (hdim_r2.trans heq2.symm)).symm, heq1⟩

/-- §2.6.3 (`main.tex:1236-1238`): `p_λ = (ℝ e₀)ᗮ`. -/
theorem lorentz_pRootSpace_eq {p : ℕ} (hp : 1 ≤ p) :
    (soPQPair p 1).pRootSpace (soPQCartan hp) (lorentzRootForm hp) =
      (ℝ ∙ lorentzPEquiv p (lorentzE0 hp))ᗮ := by
  ext Y
  obtain ⟨y, rfl⟩ := (lorentzPEquiv p).surjective Y
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, (lorentzPEquiv p).inner_map_map]
  constructor
  · intro hy
    have h1 := hy ⟨soPQDiagMap hp (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩⟩
    rw [lorentzRootForm_diag, one_pow, one_smul] at h1
    change (soPQPair p 1).opF (soPQDiagMap hp (fun _ ↦ 1)) (lorentzPEquiv p y) = _ at h1
    rw [soPQDiagMap_one_eq_smul_e0 hp, one_smul, lorentz_opF_apply] at h1
    have hsub := (lorentzPEquiv p).injective h1
    have hnorm1 : ‖lorentzE0 hp‖ ^ 2 = 1 := by simp [lorentzE0]
    rw [hnorm1, one_smul] at hsub
    have hzero : ⟪lorentzE0 hp, y⟫_ℝ • lorentzE0 hp = 0 := by
      calc ⟪lorentzE0 hp, y⟫_ℝ • lorentzE0 hp = y - (y - ⟪lorentzE0 hp, y⟫_ℝ • lorentzE0 hp) := by
            abel
        _ = y - y := by rw [hsub]
        _ = 0 := sub_self y
    have he0_ne : lorentzE0 hp ≠ 0 := by
      intro h0; have := norm_eq_zero.mpr h0; simp [lorentzE0] at this
    exact (smul_eq_zero.mp hzero).resolve_right he0_ne
  · intro horth ⟨_, ⟨t, rfl⟩⟩
    rw [lorentzRootForm_diag]
    change (soPQPair p 1).opF (soPQDiagMap hp t) (lorentzPEquiv p y) = _
    rw [soPQDiagMap_one_eq_smul_e0 hp t, lorentz_opF_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, horth, mul_zero, zero_smul, sub_zero,
      norm_smul, show ‖lorentzE0 hp‖ = 1 by simp [lorentzE0], mul_one, Real.norm_eq_abs, sq_abs,
      LinearIsometryEquiv.map_smul]

/-- §2.6.3 (`main.tex:1239-1241`): `𝔪 = {Z ∈ so(p) | Z e₀ = 0}`. -/
theorem mem_lorentzCentralizerK_iff {p : ℕ} (hp : 1 ≤ p)
    (A : LieAlgebra.Orthogonal.so (Fin p) ℝ) :
    lorentzKEquiv p A ∈ (soPQPair p 1).centralizerK (soPQCartan hp) ↔
      A.1 *ᵥ (lorentzE0 hp).ofLp = 0 := by
  constructor
  · intro h
    have h1 : ⁅(soPQDiagMap hp (fun _ ↦ 1) : SoPQ p 1), (lorentzKEquiv p A : SoPQ p 1)⁆ = 0 :=
      h ⟨soPQDiagMap hp (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩⟩
    rw [soPQDiagMap_one_eq_smul_e0 hp, one_smul] at h1
    have hmapB : (soPQPair p 1).mapB (lorentzPEquiv p (lorentzE0 hp)) (lorentzKEquiv p A) = 0 :=
      Subtype.ext (by rw [SymmetricLiePair.coe_mapB_apply, ZeroMemClass.coe_zero]; exact h1)
    rw [lorentz_mapB_apply, ← map_zero (lorentzPEquiv p).toLinearMap] at hmapB
    exact neg_eq_zero.mp (congrArg WithLp.ofLp ((lorentzPEquiv p).injective hmapB))
  · intro h0 ⟨_, ⟨t, rfl⟩⟩
    change ⁅(soPQDiagMap hp t : SoPQ p 1), (lorentzKEquiv p A : SoPQ p 1)⁆ = 0
    rw [soPQDiagMap_one_eq_smul_e0 hp t, LinearIsometryEquiv.map_smul,
      Submodule.coe_smul_of_tower, smul_lie]
    have hmapB := congrArg Subtype.val (lorentz_mapB_apply (lorentzE0 hp) A)
    rw [SymmetricLiePair.coe_mapB_apply, h0, neg_zero] at hmapB
    have hzero : ⁅(lorentzPEquiv p (lorentzE0 hp) : SoPQ p 1), (lorentzKEquiv p A : SoPQ p 1)⁆ =
        0 := by simpa using hmapB
    rw [hzero, smul_zero]

/-! ### §2.9.2 Invariant `Q(x) = ‖x‖² / 2`, Jacobian `J(x₁) = x₁`, and discrepancy `‖∇Q‖² ≠ D` -/

/-- Basic `SO(p)`-invariant polynomial `Q(x) = (1 / 2) ∑_i x_i²` on `ℝᵖ` (`main.tex:1499`). -/
def lorentzBasicInvariant (p : ℕ) : MvPolynomial (Fin p) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) * ∑ i : Fin p, MvPolynomial.X i ^ 2

/-- Restriction `q(x_0) = (1 / 2) x_0²` of `Q` to `𝔞 ≃ ℝ` (`main.tex:1503`). -/
def lorentzCartanPoly : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ ↦ MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2

/-- §2.9.2 (`main.tex:1506-1510`): `J(x_0) = x_0` and `J(x_0)² = x_0²`. -/
theorem lorentz_jacPoly_eq (x : Fin 1 → ℝ) :
    MvPolynomial.eval x (jacPoly lorentzCartanPoly) = x 0 ∧
      (MvPolynomial.eval x (jacPoly lorentzCartanPoly)) ^ 2 = (x 0) ^ 2 := by
  have hj : MvPolynomial.eval x (jacPoly lorentzCartanPoly) = x 0 := by
    rw [jacPoly_def, Matrix.det_fin_one, Matrix.of_apply]
    simp only [lorentzCartanPoly, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_mul,
      MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_natCast]
    ring
  exact ⟨hj, by rw [hj]⟩

/-- §2.9.2 (`main.tex:1515`): `∑_i (∂_i Q(x))² = ‖x‖²` for all `x ∈ ℝᵖ`. -/
theorem lorentz_gradNormSq_eq (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    (∑ i : Fin p, (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i (lorentzBasicInvariant p))) ^ 2)
      = ‖x‖ ^ 2 := by
  have hpderiv (i : Fin p) :
      MvPolynomial.pderiv i (lorentzBasicInvariant p) = MvPolynomial.X i := by
    simp only [lorentzBasicInvariant, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
        show 2 - 1 = 1 from rfl, pow_one]
      have h2 : MvPolynomial.C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin p) ℝ) = 1 := by
        have hc : (2 : MvPolynomial (Fin p) ℝ) = MvPolynomial.C (2 : ℝ) := by
          simpa using (map_ofNat MvPolynomial.C 2).symm
        rw [hc, ← map_mul]; norm_num
      linear_combination MvPolynomial.X i * h2
    · intro r _ hri; rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hri, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  simp_rw [hpderiv, MvPolynomial.eval_X]; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm

/-- §2.9.2 & §2.10 (`main.tex:1515-1518`): for `3 ≤ p`, `‖∇Q(x)‖² ≠ D(x)` on `so(p, 1)`
(since `‖x‖² ≠ ‖x‖^{2(p - 1)}` at `x = 2 e₀`). -/
theorem lorentz_gradNormSq_ne_discriminant {p : ℕ} (hp : 3 ≤ p) :
    ∃ x : EuclideanSpace ℝ (Fin p),
      (∑ i : Fin p,
        (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i (lorentzBasicInvariant p))) ^ 2) ≠
      (soPQPair p 1).discriminant (soPQCartan (by omega : 1 ≤ p)) (lorentzPEquiv p x) := by
  let x : EuclideanSpace ℝ (Fin p) := (2 : ℝ) • lorentzE0 (by omega : 1 ≤ p)
  refine ⟨x, ?_⟩
  rw [lorentz_gradNormSq_eq, lorentz_discriminant_eq (by omega)]
  have hx_norm : ‖x‖ = 2 := by
    rw [norm_smul, Real.norm_ofNat, show ‖lorentzE0 (by omega : 1 ≤ p)‖ = 1 by simp [lorentzE0],
      mul_one]
  rw [hx_norm]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (p - 1) = m + 4 := ⟨2 * (p - 1) - 4, by omega⟩
  rw [hm, pow_add]; have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith

end Papers.arxiv_2107_08081

end
