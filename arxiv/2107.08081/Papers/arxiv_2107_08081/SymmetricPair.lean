module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2107_08081.Covariants
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Symmetric Lie Pairs, Cartan Decompositions, and Sum-of-Squares Characteristic Coefficients

This file formalizes the general symmetric-pair theory of §2 (introduction, Proposition, Remark),
§2.1 (*Un complément*), and the §2.5 eigenvalue correspondence of Mustapha Raïs, *Discriminants et
Sommes de carrés* (arXiv:2107.08081v1). All proofs use only standard Lean axioms.

## Main declarations

* `SymmetricLiePair`, `SymmetricLiePair.ofInvariantBilin`, `SymmetricLiePair.ofKillingForm`:
  a finite-dimensional real inner product Lie algebra `g` with an isometric Lie involution `θ`
  such that `ad x` is symmetric on `p` and skew-symmetric on `k`, plus Killing-form constructors.
* `SymmetricLiePair.k`, `SymmetricLiePair.kSub`, `SymmetricLiePair.p`, `SymmetricLiePair.projK`,
  `SymmetricLiePair.projP`, `SymmetricLiePair.isCompl_kSub_p`,
  `SymmetricLiePair.orthogonal_kSub_eq_p`, `SymmetricLiePair.orthogonal_p_eq_kSub`,
  `SymmetricLiePair.finrank_eq_add`: Cartan decomposition `g = k ⊕ p` and projections.
* `SymmetricLiePair.mapA`, `SymmetricLiePair.mapB`, `SymmetricLiePair.opF`,
  `SymmetricLiePair.opG`, `SymmetricLiePair.adjoint_mapA`, `SymmetricLiePair.adjoint_mapB`,
  `SymmetricLiePair.opF_isSymmetric`, `SymmetricLiePair.opG_isSymmetric`,
  `SymmetricLiePair.X_pow_mul_charpoly_opF_eq`: operators `A(x), B(x), f(x), g(x)` and their
  characteristic polynomial commutation identity.
* `exteriorPower_map_adjoint`, `trace_exteriorPower_map_eq_coeff_charpoly`,
  `SymmetricLiePair.polyP`, `SymmetricLiePair.polyQ`, `SymmetricLiePair.polyP_eq_polyQ`,
  `SymmetricLiePair.polyP_eq_trace_exteriorPower`, `SymmetricLiePair.polyP_eq_sum_norm_sq`,
  `SymmetricLiePair.polyP_eq_hilbertSchmidtNormSq`, `SymmetricLiePair.polyP_eq_sum_sq_minors`,
  `SymmetricLiePair.exists_sum_sq_homogeneous_mvPolynomial_polyP`: Raïs's Proposition and Remark.
* `SymmetricLiePair.ker_opF_eq_ker_mapA`,
  `SymmetricLiePair.finrank_range_opF_eq_finrank_range_mapA`,
  `SymmetricLiePair.finrank_range_opF_eq_finrank_range_mapB`,
  `SymmetricLiePair.polyP_eq_zero_iff_finrank_range_opF_lt`,
  `SymmetricLiePair.polyP_eq_zero_iff_finrank_range_mapB_lt`, `SymmetricLiePair.KLie`,
  `SymmetricLiePair.adjointDerivedRep`, `SymmetricLiePair.polyP_eq_domokosPoly`: §2.1 rank-drop
  characterization and identification of `P_k` with Domokos's `domokosPoly`.
* `SymmetricLiePair.ad_isSymmetric`, `SymmetricLiePair.ker_ad_eq_sup_inf`,
  `SymmetricLiePair.ad_eigenvector_iff`, `SymmetricLiePair.opF_and_opG_of_ad_eigenvector`,
  `SymmetricLiePair.ad_eigenvector_of_opF_eigenvector`: §2.5 eigenvalue correspondence.

## Source correspondence

* `\section{Ma contribution}` (lines 591–709): `SymmetricLiePair`, `ofKillingForm`,
  Cartan decomposition, `mapA`/`mapB`/`opF`/`opG`, Proposition, and Remark.
* `\subsection{Un complément :}` (lines 711–734): rank-drop criteria and
  `polyP_eq_domokosPoly`.
* `\subsection{Cas général}` (lines 1078–1102): eigenvalue correspondence of `ad x`,
  `f(x)`, and `g(x)`.
-/

public section

namespace Papers.arxiv_2107_08081

open Matrix Module Set Set.powersetCard
open scoped InnerProductSpace RealInnerProductSpace

/-! ### General exterior-power adjoint and characteristic-polynomial trace lemmas -/

section ExteriorPowerCharpoly

/-- The adjoint of the `k`-th exterior power `exteriorPower.map k T` is the `k`-th exterior power
of `T.adjoint`. -/
theorem exteriorPower_map_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (T : E →ₗ[ℝ] F) :
    (_root_.exteriorPower.map k T).adjoint = _root_.exteriorPower.map k T.adjoint := by
  refine _root_.exteriorPower.linearMap_ext_inner_ιMulti fun v w ↦ ?_
  rw [LinearMap.adjoint_inner_left, _root_.exteriorPower.map_apply_ιMulti,
    _root_.exteriorPower.map_apply_ιMulti, _root_.exteriorPower.inner_ιMulti_ιMulti,
    _root_.exteriorPower.inner_ιMulti_ιMulti]
  congr 1
  ext i j
  simp [LinearMap.adjoint_inner_left]

/-- For a linear endomorphism `T` of a finite-dimensional real vector space `E` and
`k ≤ finrank ℝ E`, the trace of `exteriorPower.map k T` equals
`(-1) ^ k * T.charpoly.coeff (finrank ℝ E - k)`. -/
theorem trace_exteriorPower_map_eq_coeff_charpoly {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    LinearMap.trace ℝ (⋀[ℝ]^k E) (_root_.exteriorPower.map k T) =
      (-1 : ℝ) ^ k * T.charpoly.coeff (Module.finrank ℝ E - k) := by
  classical
  let n := Module.finrank ℝ E
  let b : Basis (Fin n) ℝ E := Module.finBasis ℝ E
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b T
  have hchar : T.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix T b).symm
  have hcoeff := Matrix.charpoly_coeff_eq_sum_minors M k (by simpa [n] using hk)
  rw [hchar, show Module.finrank ℝ E = Fintype.card (Fin n) by simp [n], hcoeff, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    LinearMap.trace_eq_matrix_trace ℝ (b.exteriorPower k), Matrix.trace]
  let eEquiv : powersetCard (Fin n) k ≃ {s // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
    { toFun := fun s ↦ ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard k)]
  refine Fintype.sum_equiv eEquiv _ _ fun s ↦ ?_
  rw [Matrix.diag_apply, Basis.toMatrix_exteriorPower_map]
  have htr :
      (Matrix.of fun i j : Fin k ↦
        M (ofFinEmbEquiv.symm s j) (ofFinEmbEquiv.symm s i)).det =
      (M.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm s)).det := by
    rw [← Matrix.det_transpose]; congr 1
  rw [htr]
  let s' : Finset (Fin n) := s.val
  let e : Fin k ≃ ↥s' := (Set.powersetCard.orderIsoOfFin s).toEquiv
  have hsub :
      M.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm s) =
      (M.submatrix (Subtype.val : ↥s' → Fin n) (Subtype.val : ↥s' → Fin n)).submatrix e e := by
    ext i j
    simp [Matrix.submatrix_apply, e, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Set.powersetCard.orderIsoOfFin]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self e]
  rfl

end ExteriorPowerCharpoly

/-! ### Symmetric Lie pairs and Cartan decomposition -/

/-- A symmetric Lie pair on a finite-dimensional real inner product Lie algebra `g`: an isometric
Lie algebra involution `θ` whose `-1`-eigenspace `p` acts symmetrically and whose `+1`-eigenspace
`k` acts skew-symmetrically via the adjoint representation. -/
structure SymmetricLiePair (g : Type*) [TauCeti.NormedLieRing g]
    [LieAlgebra.InnerProductLieAlgebra ℝ g] [FiniteDimensional ℝ g] where
  /-- The Cartan involution `θ : g ≃ₗ⁅ℝ⁆ g`. -/
  theta : g ≃ₗ⁅ℝ⁆ g
  /-- `θ` is an involution: `θ (θ x) = x`. -/
  theta_involutive : ∀ x : g, theta (theta x) = x
  /-- `θ` preserves the inner product on `g`. -/
  inner_theta : ∀ x y : g, ⟪theta x, theta y⟫_ℝ = ⟪x, y⟫_ℝ
  /-- For `x ∈ p` (`θ x = -x`), `ad x` is symmetric with respect to the inner product. -/
  inner_bracket_selfAdjoint : ∀ x ξ η : g, theta x = -x → ⟪⁅x, ξ⁆, η⟫_ℝ = ⟪ξ, ⁅x, η⁆⟫_ℝ
  /-- For `z ∈ k` (`θ z = z`), `ad z` is skew-symmetric with respect to the inner product. -/
  inner_bracket_skewAdjoint : ∀ z ξ η : g, theta z = z → ⟪⁅z, ξ⁆, η⟫_ℝ = -⟪ξ, ⁅z, η⁆⟫_ℝ

namespace SymmetricLiePair

variable {g : Type*} [TauCeti.NormedLieRing g] [LieAlgebra.InnerProductLieAlgebra ℝ g]
  [FiniteDimensional ℝ g]

/-- Construct a `SymmetricLiePair g` from an involution `θ` and an `ad`-invariant, `θ`-invariant
bilinear form `B` satisfying `⟪x, y⟫_ℝ = -B x (θ y)` (symmetry of `B` follows automatically). -/
@[expose]
def ofInvariantBilin (theta : g ≃ₗ⁅ℝ⁆ g) (theta_involutive : ∀ x : g, theta (theta x) = x)
    (B : LinearMap.BilinForm ℝ g)
    (hB_inv : ∀ a b c : g, B ⁅a, b⁆ c + B b ⁅a, c⁆ = 0)
    (hB_theta : ∀ a b : g, B (theta a) (theta b) = B a b)
    (hinner : ∀ x y : g, ⟪x, y⟫_ℝ = -B x (theta y)) :
    SymmetricLiePair g where
  theta := theta
  theta_involutive := theta_involutive
  inner_theta x y := by rw [hinner, hinner, hB_theta]
  inner_bracket_selfAdjoint x ξ η hx := by
    rw [hinner, hinner]
    have hinv : -B ⁅x, ξ⁆ (theta η) = B ξ ⁅x, theta η⁆ := by linarith [hB_inv x ξ (theta η)]
    have hlie : ⁅x, theta η⁆ = -theta ⁅x, η⁆ := by
      have h1 : theta ⁅x, η⁆ = -⁅x, theta η⁆ := by rw [theta.map_lie, hx, neg_lie]
      rw [h1, neg_neg]
    rw [hinv, hlie, map_neg]
  inner_bracket_skewAdjoint z ξ η hz := by
    rw [hinner, hinner]
    have hinv : -B ⁅z, ξ⁆ (theta η) = B ξ ⁅z, theta η⁆ := by linarith [hB_inv z ξ (theta η)]
    have hlie : ⁅z, theta η⁆ = theta ⁅z, η⁆ := by rw [theta.map_lie, hz]
    rw [hinv, hlie, neg_neg]

/-- Construct a `SymmetricLiePair g` from a Cartan involution `θ` when the inner product is
`⟪x, y⟫_ℝ = -killingForm ℝ g x (θ y)`. -/
noncomputable def ofKillingForm (theta : g ≃ₗ⁅ℝ⁆ g)
    (theta_involutive : ∀ x : g, theta (theta x) = x)
    (hinner : ∀ x y : g, ⟪x, y⟫_ℝ = -killingForm ℝ g x (theta y)) :
    SymmetricLiePair g :=
  ofInvariantBilin theta theta_involutive (killingForm ℝ g)
    (fun a b c ↦ by
      have h := LieModule.traceForm_apply_lie_apply' (R := ℝ) (L := g) (M := g) a b c
      change killingForm ℝ g ⁅a, b⁆ c = -killingForm ℝ g b ⁅a, c⁆ at h
      linarith)
    (fun a b ↦ LieAlgebra.killingForm_of_equiv_apply theta a b)
    hinner

variable (P : SymmetricLiePair g)

/-- The `+1`-eigenspace `k = {z ∈ g | θ z = z}` as a Lie subalgebra of `g`. -/
def k : LieSubalgebra ℝ g where
  carrier := {z : g | P.theta z = z}
  zero_mem' := map_zero P.theta
  add_mem' {x y} hx hy := by change P.theta (x + y) = x + y; rw [map_add, hx, hy]
  smul_mem' c {x} hx := by change P.theta (c • x) = c • x; rw [map_smul, hx]
  lie_mem' {x y} hx hy := by change P.theta ⁅x, y⁆ = ⁅x, y⁆; rw [P.theta.map_lie, hx, hy]

@[simp, grind =] theorem mem_k {z : g} : z ∈ P.k ↔ P.theta z = z := by rfl

/-- The `+1`-eigenspace `k` as a real submodule of `g`. -/
def kSub : Submodule ℝ g := P.k.toSubmodule

theorem kSub_def : P.kSub = P.k.toSubmodule := by rfl

@[simp, grind =] theorem mem_kSub {z : g} : z ∈ P.kSub ↔ P.theta z = z := by rfl

/-- The `-1`-eigenspace `p = {x ∈ g | θ x = -x}` as a real submodule of `g`. -/
def p : Submodule ℝ g where
  carrier := {x : g | P.theta x = -x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by change P.theta (x + y) = -(x + y); rw [map_add, hx, hy, neg_add]
  smul_mem' c {x} hx := by change P.theta (c • x) = -(c • x); rw [map_smul, hx, smul_neg]

@[simp, grind =] theorem mem_p {x : g} : x ∈ P.p ↔ P.theta x = -x := by rfl

theorem bracket_mem_k_of_mem_k {z₁ z₂ : g} (h₁ : z₁ ∈ P.kSub) (h₂ : z₂ ∈ P.kSub) :
    ⁅z₁, z₂⁆ ∈ P.kSub := by
  rw [P.mem_kSub, P.theta.map_lie, P.mem_kSub.mp h₁, P.mem_kSub.mp h₂]

theorem bracket_mem_p_of_mem_k_mem_p {z x : g} (hz : z ∈ P.kSub) (hx : x ∈ P.p) :
    ⁅z, x⁆ ∈ P.p := by
  rw [P.mem_p, P.theta.map_lie, P.mem_kSub.mp hz, P.mem_p.mp hx, lie_neg]

theorem bracket_mem_p_of_mem_p_mem_k {x z : g} (hx : x ∈ P.p) (hz : z ∈ P.kSub) :
    ⁅x, z⁆ ∈ P.p := by
  rw [P.mem_p, P.theta.map_lie, P.mem_p.mp hx, P.mem_kSub.mp hz, neg_lie]

theorem bracket_mem_k_of_mem_p {x y : g} (hx : x ∈ P.p) (hy : y ∈ P.p) :
    ⁅x, y⁆ ∈ P.kSub := by
  rw [P.mem_kSub, P.theta.map_lie, P.mem_p.mp hx, P.mem_p.mp hy, neg_lie, lie_neg, neg_neg]

/-- `k` and `p` are mutually orthogonal under the inner product of `g`. -/
theorem inner_eq_zero_of_mem_k_mem_p {z x : g} (hz : z ∈ P.kSub) (hx : x ∈ P.p) :
    ⟪z, x⟫_ℝ = 0 := by
  have h := P.inner_theta z x
  rw [P.mem_kSub.mp hz, P.mem_p.mp hx, inner_neg_right] at h
  linarith

/-- Orthogonal projection `g →ₗ[ℝ] P.kSub`, sending `ξ` to `(1 / 2) • (ξ + θ ξ)`. -/
noncomputable def projK : g →ₗ[ℝ] P.kSub where
  toFun ξ := ⟨(1 / 2 : ℝ) • (ξ + P.theta ξ), by
    rw [P.mem_kSub, map_smul, map_add, P.theta_involutive, add_comm]⟩
  map_add' ξ η := Subtype.ext <| by simp only [Submodule.coe_add, map_add]; module
  map_smul' c ξ := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul]; module

/-- Orthogonal projection `g →ₗ[ℝ] P.p`, sending `ξ` to `(1 / 2) • (ξ - θ ξ)`. -/
noncomputable def projP : g →ₗ[ℝ] P.p where
  toFun ξ := ⟨(1 / 2 : ℝ) • (ξ - P.theta ξ), by
    rw [P.mem_p, map_smul, map_sub, P.theta_involutive, ← smul_neg, neg_sub]⟩
  map_add' ξ η := Subtype.ext <| by simp only [Submodule.coe_add, map_add]; module
  map_smul' c ξ := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul]; module

@[simp, grind =]
theorem coe_projK_apply (ξ : g) : (P.projK ξ : g) = (1 / 2 : ℝ) • (ξ + P.theta ξ) := by rfl

@[simp, grind =]
theorem coe_projP_apply (ξ : g) : (P.projP ξ : g) = (1 / 2 : ℝ) • (ξ - P.theta ξ) := by rfl

@[grind =]
theorem projK_add_projP (ξ : g) : (P.projK ξ : g) + (P.projP ξ : g) = ξ := by
  rw [coe_projK_apply, coe_projP_apply]; module

theorem coe_projK_of_mem_kSub {z : g} (hz : z ∈ P.kSub) : (P.projK z : g) = z := by
  rw [coe_projK_apply, P.mem_kSub.mp hz]; module

@[simp]
theorem projK_of_mem_p {x : g} (hx : x ∈ P.p) : P.projK x = 0 :=
  Subtype.ext <| by rw [coe_projK_apply, P.mem_p.mp hx, ZeroMemClass.coe_zero]; module

@[simp]
theorem projP_of_mem_kSub {z : g} (hz : z ∈ P.kSub) : P.projP z = 0 :=
  Subtype.ext <| by rw [coe_projP_apply, P.mem_kSub.mp hz, ZeroMemClass.coe_zero]; module

theorem coe_projP_of_mem_p {x : g} (hx : x ∈ P.p) : (P.projP x : g) = x := by
  rw [coe_projP_apply, P.mem_p.mp hx]; module

/-- `g` is the direct sum of `P.kSub` and `P.p`. -/
theorem isCompl_kSub_p : IsCompl P.kSub P.p := by
  refine ⟨Submodule.disjoint_def.mpr fun ξ hξk hξp ↦ ?_, codisjoint_iff.mpr ?_⟩
  · have h1 : ξ = -ξ := (P.mem_kSub.mp hξk).symm.trans (P.mem_p.mp hξp)
    have h2 : (2 : ℝ) • ξ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · refine eq_top_iff.mpr fun ξ _ ↦ ?_
    rw [← P.projK_add_projP ξ]
    exact Submodule.add_mem_sup (P.projK ξ).2 (P.projP ξ).2

/-- The orthogonal complement of `k` in `g` is `p`. -/
theorem orthogonal_kSub_eq_p : P.kSubᗮ = P.p := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (fun x hx z hz ↦ P.inner_eq_zero_of_mem_k_mem_p hz hx)
  have hinner : ⟪(P.projK ξ : g), (P.projK ξ : g)⟫_ℝ = 0 := by
    have h0 := hξ (P.projK ξ : g) (P.projK ξ).2
    have h1 : ⟪(P.projK ξ : g), (P.projK ξ : g) + (P.projP ξ : g)⟫_ℝ = 0 := by
      rwa [P.projK_add_projP ξ]
    rwa [inner_add_right, P.inner_eq_zero_of_mem_k_mem_p (P.projK ξ).2 (P.projP ξ).2,
      add_zero] at h1
  have hK0 : (P.projK ξ : g) = 0 := inner_self_eq_zero.mp hinner
  rw [← P.projK_add_projP ξ, hK0, zero_add]
  exact (P.projP ξ).2

/-- The orthogonal complement of `p` in `g` is `k`. -/
theorem orthogonal_p_eq_kSub : P.pᗮ = P.kSub := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (fun z hz x hx ↦ ?_)
  · have hinner : ⟪(P.projP ξ : g), (P.projP ξ : g)⟫_ℝ = 0 := by
      have h0 := hξ (P.projP ξ : g) (P.projP ξ).2
      have h1 : ⟪(P.projP ξ : g), (P.projK ξ : g) + (P.projP ξ : g)⟫_ℝ = 0 := by
        rwa [P.projK_add_projP ξ]
      rwa [inner_add_right, real_inner_comm (P.projK ξ : g) (P.projP ξ : g),
        P.inner_eq_zero_of_mem_k_mem_p (P.projK ξ).2 (P.projP ξ).2, zero_add] at h1
    have hP0 : (P.projP ξ : g) = 0 := inner_self_eq_zero.mp hinner
    rw [← P.projK_add_projP ξ, hP0, add_zero]
    exact (P.projK ξ).2
  · rw [real_inner_comm]; exact P.inner_eq_zero_of_mem_k_mem_p hz hx

/-- Dimension identity `dim g = dim k + dim p`. -/
theorem finrank_eq_add : Module.finrank ℝ g = Module.finrank ℝ P.kSub + Module.finrank ℝ P.p := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P.kSub P.p
  rw [P.isCompl_kSub_p.sup_eq_top, P.isCompl_kSub_p.inf_eq_bot, finrank_top, finrank_bot,
    add_zero] at h
  exact h

/-! ### The operators `A(x), B(x), f(x), g(x)` -/

/-- The restricted adjoint operator `A(x) : p →ₗ[ℝ] k`, sending `y` to `⁅x, y⁆`. -/
def mapA (x : P.p) : P.p →ₗ[ℝ] P.kSub where
  toFun y := ⟨⁅(x : g), (y : g)⁆, P.bracket_mem_k_of_mem_p x.2 y.2⟩
  map_add' y₁ y₂ := Subtype.ext <| by simp [lie_add]
  map_smul' c y := Subtype.ext <| by simp [lie_smul]

/-- The restricted adjoint operator `B(x) : k →ₗ[ℝ] p`, sending `z` to `⁅x, z⁆`. -/
def mapB (x : P.p) : P.kSub →ₗ[ℝ] P.p where
  toFun z := ⟨⁅(x : g), (z : g)⁆, P.bracket_mem_p_of_mem_p_mem_k x.2 z.2⟩
  map_add' z₁ z₂ := Subtype.ext <| by simp [lie_add]
  map_smul' c z := Subtype.ext <| by simp [lie_smul]

@[simp, grind =] theorem coe_mapA_apply (x y : P.p) : (P.mapA x y : g) = ⁅(x : g), (y : g)⁆ := by
  rfl

@[simp, grind =]
theorem coe_mapB_apply (x : P.p) (z : P.kSub) : (P.mapB x z : g) = ⁅(x : g), (z : g)⁆ := by rfl

/-- `B(x)` is the Hilbert-space adjoint of `A(x)`. -/
@[simp, grind =]
theorem adjoint_mapA (x : P.p) : (P.mapA x).adjoint = P.mapB x :=
  ((LinearMap.eq_adjoint_iff (P.mapB x) (P.mapA x)).mpr fun z y ↦
    P.inner_bracket_selfAdjoint (x : g) (z : g) (y : g) x.2).symm

/-- `A(x)` is the Hilbert-space adjoint of `B(x)`. -/
@[simp, grind =]
theorem adjoint_mapB (x : P.p) : (P.mapB x).adjoint = P.mapA x := by
  rw [← P.adjoint_mapA x, LinearMap.adjoint_adjoint]

/-- The symmetric operator `f(x) = B(x) ∘ A(x) : p →ₗ[ℝ] p`, equal to `(ad x)²|_p`. -/
def opF (x : P.p) : P.p →ₗ[ℝ] P.p := P.mapB x ∘ₗ P.mapA x

/-- The symmetric operator `g(x) = A(x) ∘ B(x) : k →ₗ[ℝ] k`, equal to `(ad x)²|_k`. -/
def opG (x : P.p) : P.kSub →ₗ[ℝ] P.kSub := P.mapA x ∘ₗ P.mapB x

theorem opF_def (x : P.p) : P.opF x = P.mapB x ∘ₗ P.mapA x := by rfl
theorem opG_def (x : P.p) : P.opG x = P.mapA x ∘ₗ P.mapB x := by rfl

@[simp, grind =] theorem opF_apply (x y : P.p) : P.opF x y = P.mapB x (P.mapA x y) := by rfl
@[simp, grind =] theorem opG_apply (x : P.p) (z : P.kSub) : P.opG x z = P.mapA x (P.mapB x z) := by
  rfl

@[grind =]
theorem coe_opF_apply (x y : P.p) : (P.opF x y : g) = ⁅(x : g), ⁅(x : g), (y : g)⁆⁆ := by rfl

@[grind =]
theorem coe_opG_apply (x : P.p) (z : P.kSub) : (P.opG x z : g) = ⁅(x : g), ⁅(x : g), (z : g)⁆⁆ := by
  rfl

theorem opF_isSymmetric (x : P.p) : (P.opF x).IsSymmetric := fun y₁ y₂ ↦ by
  rw [opF_apply, opF_apply, ← P.adjoint_mapA x, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

theorem opG_isSymmetric (x : P.p) : (P.opG x).IsSymmetric := fun z₁ z₂ ↦ by
  rw [opG_apply, opG_apply, ← P.adjoint_mapB x, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

theorem inner_opF_self_eq_norm_sq (x y : P.p) : ⟪P.opF x y, y⟫_ℝ = ‖P.mapA x y‖ ^ 2 := by
  rw [opF_apply, ← P.adjoint_mapA x, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem inner_opG_self_eq_norm_sq (x : P.p) (z : P.kSub) :
    ⟪P.opG x z, z⟫_ℝ = ‖P.mapB x z‖ ^ 2 := by
  rw [opG_apply, ← P.adjoint_mapB x, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

theorem inner_opF_self_nonneg (x y : P.p) : 0 ≤ ⟪P.opF x y, y⟫_ℝ := by
  rw [P.inner_opF_self_eq_norm_sq]; exact sq_nonneg _

theorem inner_opG_self_nonneg (x : P.p) (z : P.kSub) : 0 ≤ ⟪P.opG x z, z⟫_ℝ := by
  rw [P.inner_opG_self_eq_norm_sq]; exact sq_nonneg _

/-- Characteristic polynomial identity relating `f(x) = B(x) ∘ A(x)` and `g(x) = A(x) ∘ B(x)`:
`t^s det(t I_p - f(x)) = t^r det(t I_k - g(x))`. -/
theorem X_pow_mul_charpoly_opF_eq (x : P.p) :
    Polynomial.X ^ Module.finrank ℝ P.kSub * (P.opF x).charpoly =
      Polynomial.X ^ Module.finrank ℝ P.p * (P.opG x).charpoly :=
  LinearMap.X_pow_finrank_mul_charpoly_comp_comm (P.mapA x) (P.mapB x)

/-! ### Characteristic coefficients `P_k`, `Q_k`, Raïs's Proposition, and Remark -/

/-- The signed characteristic polynomial coefficient `P_k(x)` of `f(x)`. -/
noncomputable def polyP (k : ℕ) (x : P.p) : ℝ :=
  (-1 : ℝ) ^ k * (P.opF x).charpoly.coeff (Module.finrank ℝ P.p - k)

/-- The signed characteristic polynomial coefficient `Q_k(x)` of `g(x)`. -/
noncomputable def polyQ (k : ℕ) (x : P.p) : ℝ :=
  (-1 : ℝ) ^ k * (P.opG x).charpoly.coeff (Module.finrank ℝ P.kSub - k)

theorem polyP_def (k : ℕ) (x : P.p) :
    P.polyP k x = (-1 : ℝ) ^ k * (P.opF x).charpoly.coeff (Module.finrank ℝ P.p - k) := by rfl

theorem polyQ_def (k : ℕ) (x : P.p) :
    P.polyQ k x = (-1 : ℝ) ^ k * (P.opG x).charpoly.coeff (Module.finrank ℝ P.kSub - k) := by rfl

/-- For `k ≤ min (dim p) (dim k)`, `P_k(x) = Q_k(x)`. -/
theorem polyP_eq_polyQ {k : ℕ}
    (hk : k ≤ min (Module.finrank ℝ P.p) (Module.finrank ℝ P.kSub)) (x : P.p) :
    P.polyP k x = P.polyQ k x := by
  rw [polyP_def, polyQ_def]
  congr 1
  have hr : k ≤ Module.finrank ℝ P.p := le_trans hk (min_le_left _ _)
  have hs : k ≤ Module.finrank ℝ P.kSub := le_trans hk (min_le_right _ _)
  have hidx : Module.finrank ℝ P.p - k + Module.finrank ℝ P.kSub =
      Module.finrank ℝ P.kSub - k + Module.finrank ℝ P.p := by omega
  have h := congrArg (fun q : Polynomial ℝ ↦
    q.coeff (Module.finrank ℝ P.p - k + Module.finrank ℝ P.kSub)) (P.X_pow_mul_charpoly_opF_eq x)
  rw [Polynomial.coeff_X_pow_mul] at h
  rw [hidx, Polynomial.coeff_X_pow_mul] at h
  exact h

/-- `P_k(x)` equals the trace of `∧^k f(x)` on `∧^k p`. -/
theorem polyP_eq_trace_exteriorPower {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = LinearMap.trace ℝ (⋀[ℝ]^k P.p) (_root_.exteriorPower.map k (P.opF x)) :=
  (trace_exteriorPower_map_eq_coeff_charpoly (P.opF x) hk).symm

/-- Raïs's Proposition (equation 2.2): for any linearly ordered orthonormal basis `a` of `p` and
`k ≤ dim p`, `P_k(x) = ∑_I ‖(∧^k A(x))(a_I)‖²`. -/
theorem polyP_eq_sum_norm_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a : OrthonormalBasis ι ℝ P.p) {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = ∑ I : powersetCard ι k,
      ‖_root_.exteriorPower.map k (P.mapA x) ((a.exteriorPower k) I)‖ ^ 2 := by
  classical
  let e := a.exteriorPower k
  rw [P.polyP_eq_trace_exteriorPower hk, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, e.repr_apply_apply, P.opF_def, _root_.exteriorPower.map_comp,
    LinearMap.comp_apply, ← P.adjoint_mapA x, ← exteriorPower_map_adjoint,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- `P_k(x)` equals the squared Hilbert–Schmidt norm of `∧^k A(x)`. -/
theorem polyP_eq_hilbertSchmidtNormSq {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = hilbertSchmidtNormSq (_root_.exteriorPower.map k (P.mapA x)) := by
  let a := stdOrthonormalBasis ℝ P.p
  rw [P.polyP_eq_sum_norm_sq a hk, hilbertSchmidtNormSq_eq_sum_norm_sq (a.exteriorPower k)]

/-- `P_k(x)` equals the squared Hilbert–Schmidt norm of `∧^k B(x)`. -/
theorem polyP_eq_hilbertSchmidtNormSq_mapB {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = hilbertSchmidtNormSq (_root_.exteriorPower.map k (P.mapB x)) := by
  rw [P.polyP_eq_hilbertSchmidtNormSq hk, hilbertSchmidtNormSq_exteriorPower_map_adjoint,
    P.adjoint_mapA]

/-- Raïs's Remark: in linearly ordered orthonormal bases `a` of `p` and `b` of `k`, `P_k(x)` is
the sum of squares of all `k × k` minors of the matrix of `A(x)`. -/
theorem polyP_eq_sum_sq_minors {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] [LinearOrder κ] (a : OrthonormalBasis ι ℝ P.p) (b : OrthonormalBasis κ ℝ P.kSub)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x =
      ∑ I : powersetCard ι k, ∑ J : powersetCard κ k,
        ((LinearMap.toMatrix a.toBasis b.toBasis (P.mapA x)).submatrix
          (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det ^ 2 := by
  rw [P.polyP_eq_hilbertSchmidtNormSq hk,
    hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors (P.mapA x) a b k]

/-- Raïs's Proposition and Remark (polynomial form): for `k ≤ r = dim p` and an orthonormal basis
`a` of `p`, `P_k` is represented in coordinates `a.repr x` as the sum of squares of
`C(r, k) * C(s, k)` homogeneous polynomials of degree `k` (homogeneous of degree `2k`). -/
theorem exists_sum_sq_homogeneous_mvPolynomial_polyP
    (a : OrthonormalBasis (Fin (Module.finrank ℝ P.p)) ℝ P.p)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) :
    ∃ q : powersetCard (Fin (Module.finrank ℝ P.p)) k ×
        powersetCard (Fin (Module.finrank ℝ P.kSub)) k →
        MvPolynomial (Fin (Module.finrank ℝ P.p)) ℝ,
      (∀ ij, (q ij).IsHomogeneous k) ∧
      (∑ ij, q ij ^ 2).IsHomogeneous (2 * k) ∧
      ∀ x : P.p, P.polyP k x = MvPolynomial.eval (a.repr x) (∑ ij, q ij ^ 2) := by
  let r := Module.finrank ℝ P.p
  let s := Module.finrank ℝ P.kSub
  let b : OrthonormalBasis (Fin s) ℝ P.kSub := stdOrthonormalBasis ℝ P.kSub
  let M : powersetCard (Fin r) k × powersetCard (Fin s) k →
      Matrix (Fin k) (Fin k) (MvPolynomial (Fin r) ℝ) :=
    fun ⟨I, J⟩ ↦ Matrix.of fun u v ↦
      ∑ l : Fin r,
        MvPolynomial.C ⟪b (ofFinEmbEquiv.symm J u), P.mapA (a l) (a (ofFinEmbEquiv.symm I v))⟫_ℝ *
          MvPolynomial.X l
  let q : powersetCard (Fin r) k × powersetCard (Fin s) k → MvPolynomial (Fin r) ℝ :=
    fun ij ↦ (M ij).det
  have hhom : ∀ ij, (q ij).IsHomogeneous k := fun ⟨I, J⟩ ↦ by
    dsimp only [q]
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    have hprod : (∏ v : Fin k, M (I, J) (σ v) v).IsHomogeneous k := by
      have h1 : ∀ v ∈ (Finset.univ : Finset (Fin k)), (M (I, J) (σ v) v).IsHomogeneous 1 :=
        fun v _ ↦ by
          dsimp only [M, Matrix.of_apply]
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦
            MvPolynomial.isHomogeneous_C_mul_X _ l
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun v ↦ M (I, J) (σ v) v)
        (fun _ ↦ 1) h1
    simpa [Units.smul_def, zsmul_eq_mul, zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin r) ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hprod
  refine ⟨q, hhom, MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ ↦ by
      simpa [two_mul, pow_two] using (hhom ij).mul (hhom ij), fun x ↦ ?_⟩
  rw [P.polyP_eq_sum_sq_minors a b hk, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_pow]
  congr 1
  dsimp only [q]
  rw [RingHom.map_det (MvPolynomial.eval (a.repr x)) (M (I, J))]
  congr 1
  ext u v
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  dsimp only [M]
  rw [Matrix.of_apply, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hx : x = ∑ l : Fin r, a.repr x l • a l := (a.sum_repr x).symm
  have hlin : P.mapA x (a (ofFinEmbEquiv.symm I v)) =
      ∑ l : Fin r, a.repr x l • P.mapA (a l) (a (ofFinEmbEquiv.symm I v)) := by
    let y : g := (a (ofFinEmbEquiv.symm I v) : g)
    apply Subtype.ext
    rw [coe_mapA_apply, Submodule.coe_sum]
    conv_lhs => rw [hx, Submodule.coe_sum]
    have hsum : ⁅∑ l : Fin r, ((a.repr x l • a l : P.p) : g), y⁆ =
        ∑ l : Fin r, ⁅((a.repr x l • a l : P.p) : g), y⁆ := by
      have h := congrArg Neg.neg
        (map_sum (LieAlgebra.ad ℝ g y)
          (fun l : Fin r ↦ ((a.repr x l • a l : P.p) : g)) Finset.univ)
      simp only [LieAlgebra.ad_apply, ← Finset.sum_neg_distrib] at h
      simpa only [lie_skew] using h
    rw [hsum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [y, SetLike.val_smul, smul_lie, coe_mapA_apply]
  rw [hlin, inner_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_smul_right, mul_comm]

/-! ### §2.1 Rank-drop characterization and bridge to Domokos polynomials -/

theorem ker_opF_eq_ker_mapA (x : P.p) : LinearMap.ker (P.opF x) = LinearMap.ker (P.mapA x) := by
  rw [P.opF_def, ← P.adjoint_mapA x, LinearMap.ker_adjoint_comp_self]

theorem finrank_range_opF_eq_finrank_range_mapA (x : P.p) :
    Module.finrank ℝ (LinearMap.range (P.opF x)) =
      Module.finrank ℝ (LinearMap.range (P.mapA x)) := by
  have hF := LinearMap.finrank_range_add_finrank_ker (P.opF x)
  have hA := LinearMap.finrank_range_add_finrank_ker (P.mapA x)
  rw [P.ker_opF_eq_ker_mapA x] at hF
  omega

theorem finrank_range_opF_eq_finrank_range_mapB (x : P.p) :
    Module.finrank ℝ (LinearMap.range (P.opF x)) =
      Module.finrank ℝ (LinearMap.range (P.mapB x)) := by
  rw [P.finrank_range_opF_eq_finrank_range_mapA, ← P.adjoint_mapA x,
    LinearMap.finrank_range_adjoint]

/-- §2.1 rank criterion: `P_k(x) = 0` if and only if `rank f(x) < k`. -/
theorem polyP_eq_zero_iff_finrank_range_opF_lt {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = 0 ↔ Module.finrank ℝ (LinearMap.range (P.opF x)) < k := by
  rw [P.polyP_eq_hilbertSchmidtNormSq hk, hilbertSchmidtNormSq_eq_zero_iff,
    exteriorPower_map_eq_zero_iff_finrank_range_lt, P.finrank_range_opF_eq_finrank_range_mapA]

/-- §2.1 orbit-dimension criterion: `P_k(x) = 0` if and only if `rank B(x) < k` (equivalently,
the tangent space `⁅x, k⁆` to the `K`-orbit `K·x` has dimension `< k`). -/
theorem polyP_eq_zero_iff_finrank_range_mapB_lt {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = 0 ↔ Module.finrank ℝ (LinearMap.range (P.mapB x)) < k := by
  rw [P.polyP_eq_zero_iff_finrank_range_opF_lt hk, P.finrank_range_opF_eq_finrank_range_mapB]

/-- Wrapper equipping `P.k` with the inner product restricted from `g`, yielding a diamond-free
`LieAlgebra.InnerProductLieAlgebra ℝ` carrier for the Lie algebra `k`. -/
@[expose]
def KLie (P : SymmetricLiePair g) : Type _ := P.k

namespace KLie

variable {P : SymmetricLiePair g}

noncomputable instance instAddCommGroup : AddCommGroup P.KLie := inferInstanceAs (AddCommGroup P.k)
noncomputable instance instModule : Module ℝ P.KLie := inferInstanceAs (Module ℝ P.k)
noncomputable instance instLieRing : LieRing P.KLie := inferInstanceAs (LieRing P.k)
noncomputable instance instLieAlgebra : LieAlgebra ℝ P.KLie := inferInstanceAs (LieAlgebra ℝ P.k)

/-- Underlying element of `g` for a term of `P.KLie`. -/
def val (z : P.KLie) : g := (z : P.k).1

theorem mem_kSub (z : P.KLie) : z.val ∈ P.kSub := (z : P.k).2

@[ext] theorem ext {z w : P.KLie} (h : z.val = w.val) : z = w := Subtype.ext h

@[simp, grind =] theorem val_zero : (0 : P.KLie).val = 0 := by rfl
@[simp, grind =] theorem val_add (z w : P.KLie) : (z + w).val = z.val + w.val := by rfl
@[simp, grind =] theorem val_neg (z : P.KLie) : (-z).val = -z.val := by rfl
@[simp, grind =] theorem val_smul (c : ℝ) (z : P.KLie) : (c • z).val = c • z.val := by rfl
@[simp, grind =] theorem val_lie (z w : P.KLie) : ⁅z, w⁆.val = ⁅z.val, w.val⁆ := by rfl

noncomputable instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ P.KLie where
  inner z w := ⟪z.val, w.val⟫_ℝ
  conj_inner_symm z w := by simpa using real_inner_comm z.val w.val
  re_inner_nonneg z := by simp
  add_left z₁ z₂ w := by rw [val_add]; exact inner_add_left z₁.val z₂.val w.val
  smul_left z w c := by
    change ⟪(c • z).val, w.val⟫_ℝ = _
    rw [val_smul, real_inner_smul_left, conj_trivial]
  definite z hz := KLie.ext <| by rw [val_zero]; exact inner_self_eq_zero.mp hz

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup P.KLie :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ P.KLie :=
  InnerProductSpace.ofCore _

noncomputable instance instNormedLieRing : TauCeti.NormedLieRing P.KLie where
noncomputable instance instNormedLieAlgebra : TauCeti.NormedLieAlgebra ℝ P.KLie where
noncomputable instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ P.KLie where

@[grind =] theorem inner_def (z w : P.KLie) : ⟪z, w⟫_ℝ = ⟪z.val, w.val⟫_ℝ := by rfl

/-- Canonical linear isometry equivalence `P.KLie ≃ₗᵢ[ℝ] P.kSub`. -/
noncomputable def toKSubEquiv : P.KLie ≃ₗᵢ[ℝ] P.kSub :=
  ({ toFun := fun z ↦ ⟨z.val, z.mem_kSub⟩
     invFun := fun z ↦ ⟨z.1, z.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : P.KLie ≃ₗ[ℝ] P.kSub).isometryOfInner fun z w ↦ by
    rw [KLie.inner_def]; rfl

@[simp, grind =] theorem coe_toKSubEquiv_apply (z : P.KLie) : (toKSubEquiv z : g) = z.val := by rfl

instance instFiniteDimensional : FiniteDimensional ℝ P.KLie :=
  toKSubEquiv.toLinearEquiv.symm.finiteDimensional

end KLie

/-- Derived adjoint representation of `k` on `p`, sending `z : P.KLie` to `y ↦ ⁅z, y⁆`. -/
def adjointDerivedRep : P.KLie →ₗ[ℝ] Module.End ℝ P.p where
  toFun z :=
    { toFun := fun y ↦ ⟨⁅z.val, (y : g)⁆, P.bracket_mem_p_of_mem_k_mem_p z.mem_kSub y.2⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by simp [lie_add]
      map_smul' := fun c y ↦ Subtype.ext <| by simp [lie_smul] }
  map_add' z₁ z₂ := LinearMap.ext fun y ↦ Subtype.ext <| by simp [add_lie]
  map_smul' c z := LinearMap.ext fun y ↦ Subtype.ext <| by simp [smul_lie]

@[simp, grind =]
theorem coe_adjointDerivedRep_apply (z : P.KLie) (y : P.p) :
    (P.adjointDerivedRep z y : g) = ⁅z.val, (y : g)⁆ := by rfl

/-- Bridge to §2.2: for every `k ≤ dim p` and `x ∈ p`, Raïs's characteristic coefficient `P_k(x)`
coincides with Domokos's invariant polynomial `domokosPoly P.adjointDerivedRep k x`. -/
theorem polyP_eq_domokosPoly {k : ℕ} (hk : k ≤ Module.finrank ℝ P.p) (x : P.p) :
    P.polyP k x = domokosPoly P.adjointDerivedRep k x := by
  have horb : orbitalMap P.adjointDerivedRep x =
      (LinearIsometryEquiv.neg ℝ (E := P.p)).toLinearMap ∘ₗ P.mapB x ∘ₗ
        (KLie.toKSubEquiv (P := P)).toLinearMap := by
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    rw [orbitalMap_apply, coe_adjointDerivedRep_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change ⁅z.val, (x : g)⁆ = -(P.mapB x (KLie.toKSubEquiv z) : g)
    rw [coe_mapB_apply, KLie.coe_toKSubEquiv_apply, lie_skew]
  have hext : _root_.exteriorPower.map k (orbitalMap P.adjointDerivedRep x) =
      (exteriorPowerIso k (LinearIsometryEquiv.neg ℝ (E := P.p))).toLinearMap ∘ₗ
        _root_.exteriorPower.map k (P.mapB x) ∘ₗ
        (exteriorPowerIso k (KLie.toKSubEquiv (P := P))).toLinearMap := by
    rw [horb, _root_.exteriorPower.map_comp, _root_.exteriorPower.map_comp]
    ext ω
    simp [LinearMap.comp_apply]
  rw [P.polyP_eq_hilbertSchmidtNormSq_mapB hk, domokosPoly_def, domokosCovariant_def, hext,
    hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_def,
    hilbertSchmidtInner_comp_linearIsometryEquiv]

/-! ### §2.5 Eigenvalue correspondence of `ad x`, `f(x)`, and `g(x)` -/

/-- For `x ∈ p`, `ad x : g →ₗ[ℝ] g` is symmetric. -/
theorem ad_isSymmetric (x : P.p) : (LieAlgebra.ad ℝ g (x : g)).IsSymmetric :=
  fun ξ η ↦ P.inner_bracket_selfAdjoint (x : g) ξ η x.2

/-- §2.5 (`λ = 0`): `ker (ad x)` decomposes as `(ker (ad x) ∩ k) ⊕ (ker (ad x) ∩ p)`. -/
theorem ker_ad_eq_sup_inf (x : P.p) :
    LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) =
      (LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.kSub) ⊔
        (LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.p) := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (sup_le inf_le_left inf_le_left)
  have h1 : ⁅(x : g), ξ⁆ = 0 := hξ
  have htheta : ⁅(x : g), P.theta ξ⁆ = 0 := by
    have h2 : P.theta ⁅(x : g), ξ⁆ = 0 := by rw [h1, map_zero]
    rw [P.theta.map_lie, P.mem_p.mp x.2, neg_lie, neg_eq_zero] at h2
    exact h2
  have hK : (P.projK ξ : g) ∈ LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) := by
    change ⁅(x : g), (1 / 2 : ℝ) • (ξ + P.theta ξ)⁆ = 0
    rw [lie_smul, lie_add, h1, htheta, add_zero, smul_zero]
  have hP : (P.projP ξ : g) ∈ LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) := by
    change ⁅(x : g), (1 / 2 : ℝ) • (ξ - P.theta ξ)⁆ = 0
    rw [lie_smul, lie_sub, h1, htheta, sub_zero, smul_zero]
  rw [← P.projK_add_projP ξ]
  exact Submodule.add_mem_sup ⟨hK, (P.projK ξ).2⟩ ⟨hP, (P.projP ξ).2⟩

/-- The two Cartan summands of `ker (ad x)` are disjoint (and orthogonal). -/
theorem disjoint_ker_ad_kSub_p (x : P.p) :
    Disjoint (LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.kSub)
      (LinearMap.ker (LieAlgebra.ad ℝ g (x : g)) ⊓ P.p) :=
  P.isCompl_kSub_p.disjoint.mono inf_le_right inf_le_right

/-- §2.5 eigenvector characterization: `z + y` (`z ∈ k, y ∈ p`) is a `λ`-eigenvector of `ad x`
if and only if `B(x) z = λ y` and `A(x) y = λ z`. -/
theorem ad_eigenvector_iff (x : P.p) (z : P.kSub) (y : P.p) (lam : ℝ) :
    ⁅(x : g), (z : g) + (y : g)⁆ = lam • ((z : g) + (y : g)) ↔
      P.mapB x z = lam • y ∧ P.mapA x y = lam • z := by
  constructor
  · intro h
    rw [lie_add, smul_add] at h
    have hP := congrArg P.projP h
    have hK := congrArg P.projK h
    rw [map_add, map_add, map_smul, map_smul] at hP hK
    rw [P.projP_of_mem_kSub (P.bracket_mem_k_of_mem_p x.2 y.2), P.projP_of_mem_kSub z.2,
      smul_zero, add_zero, zero_add] at hP
    rw [P.projK_of_mem_p (P.bracket_mem_p_of_mem_p_mem_k x.2 z.2), P.projK_of_mem_p y.2,
      smul_zero, zero_add, add_zero] at hK
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · have hP' := congrArg Subtype.val hP
      rwa [P.coe_projP_of_mem_p (P.bracket_mem_p_of_mem_p_mem_k x.2 z.2),
        SetLike.val_smul, P.coe_projP_of_mem_p y.2] at hP'
    · have hK' := congrArg Subtype.val hK
      rwa [P.coe_projK_of_mem_kSub (P.bracket_mem_k_of_mem_p x.2 y.2),
        SetLike.val_smul, P.coe_projK_of_mem_kSub z.2] at hK'
  · rintro ⟨hB, hA⟩
    rw [lie_add, ← P.coe_mapB_apply x z, ← P.coe_mapA_apply x y, hB, hA, SetLike.val_smul,
      SetLike.val_smul, smul_add, add_comm]

/-- §2.5 forward direction: if `z + y` (`z ∈ k, y ∈ p`) is a `λ`-eigenvector of `ad x`, then
`f(x) y = λ² y` and `g(x) z = λ² z`. -/
theorem opF_and_opG_of_ad_eigenvector (x : P.p) (z : P.kSub) (y : P.p) (lam : ℝ)
    (h : ⁅(x : g), (z : g) + (y : g)⁆ = lam • ((z : g) + (y : g))) :
    P.opF x y = lam ^ 2 • y ∧ P.opG x z = lam ^ 2 • z := by
  obtain ⟨hB, hA⟩ := (P.ad_eigenvector_iff x z y lam).mp h
  exact ⟨by rw [opF_apply, hA, map_smul, hB, smul_smul, sq],
    by rw [opG_apply, hB, map_smul, hA, smul_smul, sq]⟩

/-- §2.5 converse direction: if `f(x) y = μ y` with `μ > 0` and `y ≠ 0`, then setting
`z = (1 / √μ) A(x) y` produces nonzero eigenvectors `z + y` and `-z + y` of `ad x` with
eigenvalues `√μ` and `-√μ`. -/
theorem ad_eigenvector_of_opF_eigenvector (x y : P.p) {μ : ℝ}
    (hμ : 0 < μ) (hy : y ≠ 0) (heig : P.opF x y = μ • y) :
    let z : P.kSub := (1 / Real.sqrt μ) • P.mapA x y
    (z : g) + (y : g) ≠ 0 ∧
      ⁅(x : g), (z : g) + (y : g)⁆ = Real.sqrt μ • ((z : g) + (y : g)) ∧
      -(z : g) + (y : g) ≠ 0 ∧
      ⁅(x : g), -(z : g) + (y : g)⁆ = (-Real.sqrt μ) • (-(z : g) + (y : g)) := by
  intro z
  have hsq_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hB : P.mapB x z = Real.sqrt μ • y := by
    dsimp only [z]
    rw [map_smul, ← opF_apply, heig, smul_smul]
    congr 1
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hsq_ne, Real.mul_self_sqrt hμ.le]
  have hA : P.mapA x y = Real.sqrt μ • z := by
    dsimp only [z]
    rw [smul_smul, one_div, mul_inv_cancel₀ hsq_ne, one_smul]
  have hne_pos : (z : g) + (y : g) ≠ 0 := fun h0 ↦ by
    have hP := congrArg (fun v : g ↦ (P.projP v : g)) h0
    rw [map_add, map_zero, ZeroMemClass.coe_zero, Submodule.coe_add, P.projP_of_mem_kSub z.2,
      ZeroMemClass.coe_zero, zero_add, P.coe_projP_of_mem_p y.2] at hP
    exact hy (Subtype.ext hP)
  have hne_neg : -(z : g) + (y : g) ≠ 0 := fun h0 ↦ by
    have hP := congrArg (fun v : g ↦ (P.projP v : g)) h0
    rw [map_add, map_neg, map_zero, ZeroMemClass.coe_zero, Submodule.coe_add, Submodule.coe_neg,
      P.projP_of_mem_kSub z.2, ZeroMemClass.coe_zero, neg_zero, zero_add,
      P.coe_projP_of_mem_p y.2] at hP
    exact hy (Subtype.ext hP)
  have heig_pos : ⁅(x : g), (z : g) + (y : g)⁆ = Real.sqrt μ • ((z : g) + (y : g)) :=
    (P.ad_eigenvector_iff x z y (Real.sqrt μ)).mpr ⟨hB, hA⟩
  have heig_neg : ⁅(x : g), -(z : g) + (y : g)⁆ = (-Real.sqrt μ) • (-(z : g) + (y : g)) := by
    have hneg := (P.ad_eigenvector_iff x (-z) y (-Real.sqrt μ)).mpr
      ⟨by rw [map_neg, hB, neg_smul], by rw [hA, neg_smul, smul_neg, neg_neg]⟩
    simpa [Submodule.coe_neg] using hneg
  exact ⟨hne_pos, heig_pos, hne_neg, heig_neg⟩

end SymmetricLiePair

end Papers.arxiv_2107_08081
