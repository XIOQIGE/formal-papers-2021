module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.MaxwellCalladine
public import Mathlib.RepresentationTheory.Character

/-!
# Symmetric Frameworks and the Symmetry-Extended Maxwell Rule

This module formalizes Section 2.2 (``, lines 250--421) and the Fowler--Guest
symmetry-extended Maxwell equation in Section 2.3 (``, lines 430--435) of
Schulze, Millar, Mazurek, and Baker (`arXiv:2108.06620v1`):

* **Internal, vertex, and external representations**: undirected bar permutation representation
  `edgePermRep` ($P_E$), vertex permutation representation `vertexPermRep` ($P_V$), external
  representation `EuclideanGeometry.velocityRep` ($P_V \otimes T$), intertwining of `rigidityOp`,
  and unshifted-component trace formulas for $\Gamma(v)$, $\Gamma(e)$, and
  $\Gamma(P_V \otimes T) = \Gamma(v) \times \Gamma_T$.
* **Translation and rotation sub-representations**: invariant subspaces `translationSubmodule`
  ($\mathcal{T}$) and `rotationSubmodule` ($\mathcal{R}$) decomposing `trivialFlexSubmodule`,
  plane rotation representation `rotRep` with character $\Gamma_R(g) = \det T(g)$, and trace
  identity on trivial motions $\Gamma_T + \Gamma_R$.
* **Fowler--Guest symmetry-extended Maxwell rule**: `mechanismRep` ($\Gamma(m)$), `selfStressRep`
  ($\Gamma(s)$), Equation (4) (`symmetry_extended_maxwell_rule`, ``), and the
  isostatic necessary condition Equation (2) (`IsIsostatic.edgePermRep_character_eq`,
  ``).

## Main declarations

* `Papers.arxiv_2108_06620.smulEdge`, `Papers.arxiv_2108_06620.edgePermRep`,
  `Papers.arxiv_2108_06620.vertexPermRep`, `Papers.arxiv_2108_06620.rotRep`.
* `Papers.arxiv_2108_06620.rigidityOp_comp_velocityRep`,
  `Papers.arxiv_2108_06620.vertexPermRep_character`,
  `Papers.arxiv_2108_06620.edgePermRep_character`,
  `Papers.arxiv_2108_06620.velocityRep_character`,
  `Papers.arxiv_2108_06620.rotRep_character`.
* `Papers.arxiv_2108_06620.translationSubmodule`,
  `Papers.arxiv_2108_06620.rotationSubmodule`,
  `Papers.arxiv_2108_06620.isCompl_translation_rotation_submoduleOf`.
* `Papers.arxiv_2108_06620.mechanismRep`, `Papers.arxiv_2108_06620.selfStressRep`,
  `Papers.arxiv_2108_06620.symmetry_extended_maxwell_rule`,
  `Papers.arxiv_2108_06620.IsIsostatic.edgePermRep_character_eq`.

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Sections 2.2--2.3:
  - Internal/external representations and intertwining (lines 255--262, 418): `edgePermRep`,
    `vertexPermRep`, `rigidityOp_comp_velocityRep`, `vertexPermRep_character`,
    `edgePermRep_character`, `velocityRep_character`.
  - Translation/rotation splitting and Equation (2) (``, lines 406--420):
    `translationSubmodule`, `rotationSubmodule`, `isCompl_translation_rotation_submoduleOf`,
    `rotRep_character`, `IsIsostatic.edgePermRep_character_eq`.
  - Equation (4) (``, lines 430--435): `symmetry_extended_maxwell_rule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry
open scoped InnerProductSpace Matrix

/-! ### Internal, vertex, and external representations and intertwining -/

section Representations

variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- Induced symmetry action of $g \in \Gamma$ on undirected bars $e \in E(G)$. -/
def smulEdge {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (g : Γ) (e : G.edgeSet) :
    G.edgeSet :=
  ⟨Sym2.map (g • ·) e.1, by
    rcases e with ⟨e, he⟩
    revert he
    refine Sym2.ind (fun i j he ↦ ?_) e
    exact G.mem_edgeSet.mpr (hG g (G.mem_edgeSet.mp he))⟩

@[simp, grind =]
theorem smulEdge_mk {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (g : Γ) {i j : V}
    (he : s(i, j) ∈ G.edgeSet) :
    smulEdge hG g ⟨s(i, j), he⟩ =
      ⟨s(g • i, g • j), G.mem_edgeSet.mpr (hG g (G.mem_edgeSet.mp he))⟩ := by
  rfl

@[simp]
theorem smulEdge_one {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (e : G.edgeSet) :
    smulEdge hG 1 e = e := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.ind (fun i j he ↦ ?_) e
  simp

@[simp]
theorem smulEdge_mul {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (g₁ g₂ : Γ)
    (e : G.edgeSet) :
    smulEdge hG (g₁ * g₂) e = smulEdge hG g₁ (smulEdge hG g₂ e) := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.ind (fun i j he ↦ ?_) e
  simp [mul_smul]

theorem smulEdge_bijective {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (g : Γ) :
    Function.Bijective (smulEdge hG g) :=
  ⟨fun e₁ e₂ h ↦ by
    simpa [← smulEdge_mul] using congr_arg (smulEdge hG g⁻¹) h,
   fun e ↦ ⟨smulEdge hG g⁻¹ e, by simp [← smulEdge_mul]⟩⟩

/-- Vertex permutation representation $P_V \colon \Gamma_0 \to \mathrm{GL}(\mathbb{R}^{V_0})$
sending $g$ to $f \mapsto (i \mapsto f(g^{-1} \cdot i))$. -/
def vertexPermRep (V₀ Γ₀ : Type*) [Group Γ₀] [MulAction Γ₀ V₀] :
    Representation ℝ Γ₀ (V₀ → ℝ) where
  toFun g :=
    { toFun := fun f i ↦ f (g⁻¹ • i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f i; simp
  map_mul' g₁ g₂ := by ext f i; simp [mul_smul]

@[simp, grind =]
theorem vertexPermRep_apply (g : Γ) (f : V → ℝ) (i : V) :
    vertexPermRep V Γ g f i = f (g⁻¹ • i) := by
  rfl

/-- Internal bar-permutation representation $P_E \colon \Gamma \to \mathrm{GL}(\mathbb{R}^{E(G)})$
sending $g$ to $\omega \mapsto (e \mapsto \omega(g^{-1} \cdot e))$. -/
def edgePermRep {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) :
    Representation ℝ Γ (G.edgeSet → ℝ) where
  toFun g :=
    { toFun := fun ω e ↦ ω (smulEdge hG g⁻¹ e)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ω e; simp
  map_mul' g₁ g₂ := by ext ω e; simp [mul_inv_rev, smulEdge_mul]

@[simp, grind =]
theorem edgePermRep_apply {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (g : Γ)
    (ω : G.edgeSet → ℝ) (e : G.edgeSet) :
    edgePermRep hG g ω e = ω (smulEdge hG g⁻¹ e) := by
  rfl

/-- `symEdgeStrainLinearEquivEdgeSet G` intertwines `symEdgeRep hG` with `edgePermRep hG`. -/
theorem symEdgeStrainLinearEquivEdgeSet_comp_symEdgeRep {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) (g : Γ) :
    (symEdgeStrainLinearEquivEdgeSet G).toLinearMap ∘ₗ symEdgeRep hG g =
      edgePermRep hG g ∘ₗ (symEdgeStrainLinearEquivEdgeSet G).toLinearMap := by
  ext ω ⟨e, he⟩
  revert he
  refine Sym2.ind (fun i j he ↦ ?_) e
  have hij : G.Adj i j := G.mem_edgeSet.mp he
  have h1 := symEdgeStrainLinearEquivEdgeSet_apply G (symEdgeRep hG g ω) i j hij
  have h2 := symEdgeStrainLinearEquivEdgeSet_apply G ω (g⁻¹ • i) (g⁻¹ • j) (hG g⁻¹ hij)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, edgePermRep_apply, smulEdge_mk]
  exact h1.trans h2.symm

/-- **Intertwining of the rigidity operator** (Section 2.2, line 262):
$R(G, p) \circ (P_V \otimes T)(g) = P_E(g) \circ R(G, p)$ for every $g \in \Gamma$. -/
theorem rigidityOp_comp_velocityRep {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    rigidityOp G p ∘ₗ velocityRep V τ g = edgePermRep hG g ∘ₗ rigidityOp G p := by
  rw [rigidityOp_def, LinearMap.comp_assoc, symRigidityMap_comp_velocityRep hG hτ hp g,
    ← LinearMap.comp_assoc, symEdgeStrainLinearEquivEdgeSet_comp_symEdgeRep hG g,
    LinearMap.comp_assoc]

/-- `rigidityOp G p` intertwines `velocityRep V τ g` and `edgePermRep hG g`. -/
theorem isIntertwining_rigidityOp {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    LinearMap.IsIntertwining (velocityRep V τ g) (edgePermRep hG g) (rigidityOp G p) :=
  (rigidityOp_comp_velocityRep hG hτ hp g).symm

/-- Character $\Gamma(v)(g)$ equals the number of vertices unshifted by $g$. -/
theorem vertexPermRep_character [Fintype V] [DecidableEq V] (g : Γ) :
    (vertexPermRep V Γ).character g =
      ((Finset.univ.filter fun i : V ↦ g • i = i).card : ℝ) := by
  change LinearMap.trace ℝ (V → ℝ) (vertexPermRep V Γ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ V), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    vertexPermRep_apply, Pi.single_apply]
  have hiff : ∀ i : V, (g⁻¹ • i = i) ↔ g • i = i := fun i ↦
    ⟨fun h ↦ by simpa using (congr_arg (g • ·) h).symm,
     fun h ↦ by simpa using (congr_arg (g⁻¹ • ·) h).symm⟩
  simp_rw [hiff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : g • i = i <;> simp [hi]

/-- Character $\Gamma(e)(g)$ equals the number of bars unshifted by $g$. -/
theorem edgePermRep_character {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] (hG : IsGraphSymmetry Γ G) (g : Γ) :
    (edgePermRep hG).character g =
      ((Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card : ℝ) := by
  change LinearMap.trace ℝ (G.edgeSet → ℝ) (edgePermRep hG g) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ G.edgeSet), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    edgePermRep_apply, Pi.single_apply]
  have hiff : ∀ e : G.edgeSet, (smulEdge hG g⁻¹ e = e) ↔ smulEdge hG g e = e := fun e ↦
    ⟨fun h ↦ by simpa [← smulEdge_mul] using (congr_arg (smulEdge hG g) h).symm,
     fun h ↦ by simpa [← smulEdge_mul] using (congr_arg (smulEdge hG g⁻¹) h).symm⟩
  simp_rw [hiff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : smulEdge hG g e = e <;> simp [he]

/-- Character factorization $\Gamma(P_V \otimes T) = \Gamma(v) \times \Gamma_T$
(Section 2.2, line 418). -/
theorem velocityRep_character [Finite V] (τ : Representation ℝ Γ Plane) (g : Γ) :
    (velocityRep V τ).character g = (vertexPermRep V Γ).character g * τ.character g := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let bPlane : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bVel : Module.Basis (Σ _ : V, Fin 2) ℝ (V → Plane) := Pi.basis fun _ : V ↦ bPlane
  change LinearMap.trace ℝ (V → Plane) (velocityRep V τ g) = _
  rw [vertexPermRep_character, LinearMap.trace_eq_matrix_trace ℝ bVel, Matrix.trace]
  have htr : τ.character g = ∑ c : Fin 2, LinearMap.toMatrix bPlane bPlane (τ g) c c := by
    change LinearMap.trace ℝ Plane (τ g) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ bPlane, Matrix.trace]
    rfl
  rw [Fintype.sum_sigma]
  have hterm : ∀ i : V,
      (∑ c : Fin 2, LinearMap.toMatrix bVel bVel (velocityRep V τ g) ⟨i, c⟩ ⟨i, c⟩) =
        if g • i = i then τ.character g else 0 := by
    intro i
    by_cases hi : g • i = i
    · have hinv : g⁻¹ • i = i := by simpa using (congr_arg (g⁻¹ • ·) hi).symm
      simp only [hi, ↓reduceIte, htr]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [bVel, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, hinv]
    · have hinv : g⁻¹ • i ≠ i := fun h ↦ hi (by simpa using (congr_arg (g • ·) h).symm)
      simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
      simp only [bVel, Pi.basis_repr, velocityRep_apply, Pi.basis_apply, Pi.single_apply, hinv,
        ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  simp_rw [Matrix.diag_apply, hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

end Representations

/-! ### Translation and rotation sub-representations on the plane -/

section TrivialMotionDecomposition

variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- Linear map $J(x_0, x_1) = (-x_1, x_0)$ generating 2D infinitesimal rotations around $0$. -/
noncomputable def planarRotLin : Plane →ₗ[ℝ] Plane where
  toFun := planarRotationMotion
  map_add' x y := by
    ext i
    fin_cases i
    · simp [planarRotationMotion_apply_zero, add_comm]
    · simp [planarRotationMotion_apply_one]
  map_smul' c x := by
    ext i
    fin_cases i
    · simp [planarRotationMotion_apply_zero]
    · simp [planarRotationMotion_apply_one]

@[simp]
theorem planarRotLin_apply (x : Plane) : planarRotLin x = planarRotationMotion x := by
  rfl

theorem planarRotLin_mem_skewSymmetric : planarRotLin ∈ skewSymmetricLinearSubmodule Plane := by
  rw [mem_skewSymmetricLinearSubmodule_iff, isSkewSymmetricLinearMap_iff]
  intro x y
  simp [PiLp.inner_apply, Fin.sum_univ_two, planarRotationMotion_apply_zero,
    planarRotationMotion_apply_one]

/-- Nonzero generator of the 1-dimensional space `skewSymmetricLinearSubmodule Plane`. -/
noncomputable def planarRotGen : skewSymmetricLinearSubmodule Plane :=
  ⟨planarRotLin, planarRotLin_mem_skewSymmetric⟩

@[simp]
theorem coe_planarRotGen : (planarRotGen : Plane →ₗ[ℝ] Plane) = planarRotLin := by
  rfl

private theorem eq_smul_planarRotGen (A : skewSymmetricLinearSubmodule Plane) :
    A = (A.1 (EuclideanSpace.single 0 1) 1) • planarRotGen := by
  have hskew := isSkewSymmetricLinearMap_iff.mp A.2
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  have h00 : A.1 e₀ 0 = 0 := by
    have h := A.2.inner_self_eq_zero e₀
    simpa [e₀, EuclideanSpace.inner_single_right] using h
  have h11 : A.1 e₁ 1 = 0 := by
    have h := A.2.inner_self_eq_zero e₁
    simpa [e₁, EuclideanSpace.inner_single_right] using h
  have h01 : A.1 e₁ 0 = -A.1 e₀ 1 := by
    have h := hskew e₁ e₀
    have h' : A.1 e₁ 0 + A.1 e₀ 1 = 0 := by
      simpa [e₀, e₁, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] using h
    linarith
  ext x i
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext c; fin_cases c <;> simp [e₀, e₁]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, Submodule.coe_smul_of_tower, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, coe_planarRotGen, planarRotLin_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h00, mul_zero, zero_add,
      planarRotationMotion_apply_zero]
    change x 1 * A.1 e₁ 0 = A.1 e₀ 1 * -x 1
    rw [h01]
    ring
  · simp only [Fin.mk_one, Fin.isValue, h11, mul_zero, add_zero,
      planarRotationMotion_apply_one]
    change x 0 * A.1 e₀ 1 = A.1 e₀ 1 * x 0
    ring

/-- Representation $\Gamma_{\mathrm{R}}$ on 2D skew-symmetric maps via conjugation
$A \mapsto \tau(g) A \tau(g^{-1})$. -/
noncomputable def rotRep {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ) :
    Representation ℝ Γ (skewSymmetricLinearSubmodule Plane) where
  toFun g := conjSkewSymmetricLinearMap hτ g
  map_one' := by ext A x; simp
  map_mul' g₁ g₂ := by ext A x; simp [mul_inv_rev]

@[simp, grind =]
theorem coe_rotRep_apply {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    (g : Γ) (A : skewSymmetricLinearSubmodule Plane) (x : Plane) :
    ((rotRep hτ g A : skewSymmetricLinearSubmodule Plane) : Plane →ₗ[ℝ] Plane) x =
      τ g (A.1 (τ g⁻¹ x)) := by
  rfl

/-- For any orthogonal representation $\tau$ on $\mathbb{R}^2$, $\Gamma_{\mathrm{R}}(g) =
\det(\tau(g))$ (`+1` on proper rotations and `-1` on reflections). -/
theorem rotRep_character {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    (g : Γ) :
    (rotRep hτ).character g = LinearMap.det (τ g) := by
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ planarRotGen) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hf
    have hval := congr_arg (fun B : skewSymmetricLinearSubmodule Plane ↦
      B.1 (EuclideanSpace.single 0 1) 1) hf
    simpa [planarRotationMotion_apply_one] using hval
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ planarRotGen)) := by
    rintro A -
    rw [eq_smul_planarRotGen A]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  let bSkew : Module.Basis (Fin 1) ℝ (skewSymmetricLinearSubmodule Plane) :=
    Module.Basis.mk hli hsp
  let bPlane : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hact : rotRep hτ g planarRotGen = LinearMap.det (τ g) • planarRotGen := by
    rw [eq_smul_planarRotGen (rotRep hτ g planarRotGen)]
    congr 1
    let e₀ : Plane := EuclideanSpace.single 0 1
    let e₁ : Plane := EuclideanSpace.single 1 1
    have hcoeff : (rotRep hτ g planarRotGen).1 e₀ 1 =
        ⟪e₁, τ g (planarRotGen.1 (τ g⁻¹ e₀))⟫_ℝ := by
      simp [e₁, EuclideanSpace.inner_single_left]
    rw [hcoeff, hτ.inner_map_right_eq_inv g]
    have he0 : τ g⁻¹ e₀ = ⟪τ g e₀, e₀⟫_ℝ • e₀ + ⟪τ g e₁, e₀⟫_ℝ • e₁ := by
      ext c
      fin_cases c
      · have h := (hτ.inner_map_left_eq_inv g e₀ e₀).symm
        simpa [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
      · have h := (hτ.inner_map_left_eq_inv g e₁ e₀).symm
        simpa [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
    have he1 : τ g⁻¹ e₁ = ⟪τ g e₀, e₁⟫_ℝ • e₀ + ⟪τ g e₁, e₁⟫_ℝ • e₁ := by
      ext c
      fin_cases c
      · have h := (hτ.inner_map_left_eq_inv g e₀ e₁).symm
        simpa [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
      · have h := (hτ.inner_map_left_eq_inv g e₁ e₁).symm
        simpa [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
    rw [he0, he1, ← LinearMap.det_toMatrix bPlane (τ g), Matrix.det_fin_two]
    simp [bPlane, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, e₀, e₁, PiLp.inner_apply,
      Fin.sum_univ_two, planarRotationMotion_apply_zero, planarRotationMotion_apply_one]
    ring
  have hb0 : bSkew 0 = planarRotGen := Module.Basis.mk_apply hli hsp 0
  change LinearMap.trace ℝ (skewSymmetricLinearSubmodule Plane) (rotRep hτ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ bSkew, Matrix.trace]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  rw [hb0, hact, ← hb0, map_smul, bSkew.repr_self]
  simp

/-- Subspace $\mathcal{T} \subseteq (\mathbb{R}^2)^V$ of infinitesimal translations. -/
def translationSubmodule (V : Type*) : Submodule ℝ (V → Plane) where
  carrier := {u | ∃ b : Plane, ∀ i : V, u i = b}
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  add_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ ⟨b₁ + b₂, fun i ↦ by simp [h₁ i, h₂ i]⟩
  smul_mem' := fun c _ ⟨b, h⟩ ↦ ⟨c • b, fun i ↦ by simp [h i]⟩

@[simp]
theorem mem_translationSubmodule_iff {u : V → Plane} :
    u ∈ translationSubmodule V ↔ ∃ b : Plane, ∀ i : V, u i = b := by
  rfl

/-- Subspace $\mathcal{R}_p \subseteq (\mathbb{R}^2)^V$ of infinitesimal rotations about $0$. -/
def rotationSubmodule (p : V → Plane) : Submodule ℝ (V → Plane) where
  carrier := {u | ∃ A : skewSymmetricLinearSubmodule Plane, ∀ i : V, u i = A.1 (p i)}
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  add_mem' := fun ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ↦ ⟨A₁ + A₂, fun i ↦ by simp [h₁ i, h₂ i]⟩
  smul_mem' := fun c _ ⟨A, h⟩ ↦ ⟨c • A, fun i ↦ by simp [h i]⟩

@[simp]
theorem mem_rotationSubmodule_iff {p u : V → Plane} :
    u ∈ rotationSubmodule p ↔
      ∃ A : skewSymmetricLinearSubmodule Plane, ∀ i : V, u i = A.1 (p i) := by
  rfl

theorem translationSubmodule_le_trivialFlexSubmodule (p : V → Plane) :
    translationSubmodule V ≤ trivialFlexSubmodule p := by
  intro u hu
  obtain ⟨b, hb⟩ := mem_translationSubmodule_iff.mp hu
  exact ⟨fun x ↦ (0 : Plane →ₗ[ℝ] Plane) x + b,
    isInfinitesimalRigidMotion_of_skewSymmetric_add_const
      (skewSymmetricLinearSubmodule Plane).zero_mem b,
    by ext i; simp [restrictToConfig_apply, hb i]⟩

theorem rotationSubmodule_le_trivialFlexSubmodule (p : V → Plane) :
    rotationSubmodule p ≤ trivialFlexSubmodule p := by
  intro u hu
  obtain ⟨A, hA⟩ := mem_rotationSubmodule_iff.mp hu
  exact ⟨fun x ↦ A.1 x + 0, isInfinitesimalRigidMotion_of_skewSymmetric_add_const A.2 0,
    by ext i; simp [restrictToConfig_apply, hA i]⟩

theorem le_comap_translationSubmodule_velocityRep (τ : Representation ℝ Γ Plane) (g : Γ) :
    translationSubmodule V ≤ (translationSubmodule V).comap (velocityRep V τ g) := by
  intro u hu
  obtain ⟨b, hb⟩ := mem_translationSubmodule_iff.mp hu
  rw [Submodule.mem_comap, mem_translationSubmodule_iff]
  exact ⟨τ g b, fun i ↦ by simp [hb]⟩

theorem le_comap_rotationSubmodule_velocityRep {τ : Representation ℝ Γ Plane}
    (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    rotationSubmodule p ≤ (rotationSubmodule p).comap (velocityRep V τ g) := by
  intro u hu
  obtain ⟨A, hA⟩ := mem_rotationSubmodule_iff.mp hu
  rw [Submodule.mem_comap, mem_rotationSubmodule_iff]
  exact ⟨rotRep hτ g A, fun i ↦ by simp [velocityRep_apply, hA, hp.apply_inv_smul]⟩

/-- Direct-sum decomposition $\mathcal{M}_{\mathrm{triv}} = \mathcal{T} \oplus \mathcal{R}_p$
when $p(V)$ affinely spans $\mathbb{R}^2$ (Section 2.2, line 406). -/
theorem isCompl_translation_rotation_submoduleOf {p : V → Plane}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    IsCompl ((translationSubmodule V).submoduleOf (trivialFlexSubmodule p))
      ((rotationSubmodule p).submoduleOf (trivialFlexSubmodule p)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro ⟨u, hu⟩ ⟨huT, huR⟩
    change u ∈ translationSubmodule V at huT
    change u ∈ rotationSubmodule p at huR
    obtain ⟨b, hb⟩ := mem_translationSubmodule_iff.mp huT
    obtain ⟨A, hA⟩ := mem_rotationSubmodule_iff.mp huR
    have hEq : ∀ j : V, A.1 (p j) + (0 : Plane) = (0 : Plane →ₗ[ℝ] Plane) (p j) + b := by
      intro j
      simpa [hb j] using (hA j).symm
    have hinj := restrictToConfig_injective_of_affineSpan_eq_top hspan
    let v₁ : infinitesimalRigidMotionSubmodule Plane :=
      ⟨fun x ↦ A.1 x + 0, isInfinitesimalRigidMotion_of_skewSymmetric_add_const A.2 0⟩
    let v₂ : infinitesimalRigidMotionSubmodule Plane :=
      ⟨fun x ↦ (0 : Plane →ₗ[ℝ] Plane) x + b,
        isInfinitesimalRigidMotion_of_skewSymmetric_add_const
          (skewSymmetricLinearSubmodule Plane).zero_mem b⟩
    have hv : v₁ = v₂ := hinj (funext fun j ↦ hEq j)
    have hb0 : b = 0 := by
      have h0 := congr_fun (congr_arg Subtype.val hv) 0
      simpa [v₁, v₂] using h0.symm
    apply Subtype.ext
    funext i
    change u i = 0
    rw [hb i, hb0]
  · rw [eq_top_iff]
    rintro ⟨u, v, hv, rfl⟩ -
    obtain ⟨A, hA, b, hvb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    have huT_mem : (fun _ : V ↦ b) ∈ translationSubmodule V :=
      mem_translationSubmodule_iff.mpr ⟨b, fun _ ↦ rfl⟩
    have huR_mem : (fun i : V ↦ A (p i)) ∈ rotationSubmodule p :=
      mem_rotationSubmodule_iff.mpr ⟨⟨A, hA⟩, fun _ ↦ rfl⟩
    have huT : (fun _ : V ↦ b) ∈ trivialFlexSubmodule p :=
      translationSubmodule_le_trivialFlexSubmodule p huT_mem
    have huR : (fun i : V ↦ A (p i)) ∈ trivialFlexSubmodule p :=
      rotationSubmodule_le_trivialFlexSubmodule p huR_mem
    refine Submodule.mem_sup.mpr ⟨⟨fun _ ↦ b, huT⟩, huT_mem, ⟨fun i ↦ A (p i), huR⟩,
      huR_mem, ?_⟩
    ext i
    simp [restrictToConfig_apply, hvb (p i), add_comm]

/-- Trace of the external representation restricted to `trivialFlexSubmodule p` equals
$\Gamma_{\mathrm{T}}(g) + \Gamma_{\mathrm{R}}(g)$. -/
theorem trace_restrict_trivialFlexSubmodule {τ : Representation ℝ Γ Plane}
    (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (g : Γ) :
    LinearMap.trace ℝ (trivialFlexSubmodule p)
      ((velocityRep V τ g).restrict (le_comap_trivialFlexSubmodule_velocityRep hτ hp g)) =
      τ.character g + (rotRep hτ).character g := by
  let φ : trivialFlexSubmodule p ≃ₗ[ℝ] skewSymmetricLinearSubmodule Plane × Plane :=
    (trivialFlexLinearEquivOfAffineSpanEqTop hspan).symm.trans
      (infinitesimalRigidMotionLinearEquiv Plane)
  have hconj : φ.conj
      ((velocityRep V τ g).restrict (le_comap_trivialFlexSubmodule_velocityRep hτ hp g)) =
      LinearMap.prodMap (rotRep hτ g) (τ g) := by
    apply LinearMap.ext
    rintro ⟨A, b⟩
    let v : infinitesimalRigidMotionSubmodule Plane :=
      (infinitesimalRigidMotionLinearEquiv Plane).symm (A, b)
    have hv_res : trivialFlexLinearEquivOfAffineSpanEqTop hspan
        ⟨conjRigidMotion τ g v.1, v.2.conjRigidMotion hτ g⟩ =
        ((velocityRep V τ g).restrict (le_comap_trivialFlexSubmodule_velocityRep hτ hp g))
          (trivialFlexLinearEquivOfAffineSpanEqTop hspan v) := by
      apply Subtype.ext
      exact restrictToConfig_conjRigidMotion hp g v.1
    have hcalc : φ (((velocityRep V τ g).restrict
          (le_comap_trivialFlexSubmodule_velocityRep hτ hp g))
            (trivialFlexLinearEquivOfAffineSpanEqTop hspan v)) =
        (rotRep hτ g A, τ g b) := by
      simp only [φ, LinearEquiv.trans_apply, ← hv_res, LinearEquiv.symm_apply_apply,
        infinitesimalRigidMotionLinearEquiv_conjRigidMotion hτ g v]
      simp [v, rotRep]
    simpa [φ, v, LinearEquiv.conj_apply] using hcalc
  have : FiniteDimensional ℝ (skewSymmetricLinearSubmodule Plane) :=
    FiniteDimensional.of_finrank_pos (by simp [finrank_skewSymmetricLinearSubmodule])
  rw [← LinearMap.trace_conj' _ φ, hconj, LinearMap.trace_prodMap', add_comm]
  rfl

end TrivialMotionDecomposition

/-! ### Mechanism and self-stress representations and Fowler--Guest rule -/

section SymmetryExtendedMaxwell

variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- Representation on `MechanismSpace G p` ($\Gamma(m)$) induced by `velocityRep V τ`. -/
noncomputable def mechanismRep {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) :
    Representation ℝ Γ (MechanismSpace G p) where
  toFun g :=
    ((trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p)).mapQ
      ((trivialFlexSubmodule p).submoduleOf (infinitesimalFlexSubmodule G p))
      ((velocityRep V τ g).restrict (le_comap_infinitesimalFlexSubmodule_velocityRep hG hτ hp g))
      (fun ⟨_, _⟩ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp g hu)
  map_one' := by
    ext ⟨u, hu⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, one_apply_eq_self]
    congr 1
    ext i
    simp
  map_mul' g₁ g₂ := by
    ext ⟨u, hu⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, mul_apply_eq_comp]
    congr 1
    ext i
    simp

/-- `selfStressSubmodule G p` is invariant under `edgePermRep hG` for any symmetric framework. -/
theorem le_comap_selfStressSubmodule_edgePermRep [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    selfStressSubmodule G p ≤ (selfStressSubmodule G p).comap (edgePermRep hG g) := by
  classical
  intro ω hω
  rw [Submodule.mem_comap]
  rw [mem_selfStressSubmodule_iff, isSelfStress_iff_forall_sum_rigidityOp_eq_zero] at hω ⊢
  intro u
  have hbij := Fintype.sum_bijective (smulEdge hG g⁻¹) (smulEdge_bijective hG g⁻¹)
    (fun e ↦ ω (smulEdge hG g⁻¹ e) * rigidityOp G p u e)
    (fun e' ↦ ω e' * rigidityOp G p (velocityRep V τ g⁻¹ u) e')
  refine (hbij fun e ↦ ?_).trans (hω (velocityRep V τ g⁻¹ u))
  have hcomm := congr_fun (DFunLike.congr_fun (rigidityOp_comp_velocityRep hG hτ hp g⁻¹) u)
    (smulEdge hG g⁻¹ e)
  simp only [LinearMap.comp_apply, edgePermRep_apply, inv_inv, ← smulEdge_mul, mul_inv_cancel,
    smulEdge_one] at hcomm
  rw [hcomm]

/-- Representation on `selfStressSubmodule G p` ($\Gamma(s)$) restricted from `edgePermRep hG`. -/
noncomputable def selfStressRep [Fintype V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) :
    Representation ℝ Γ (selfStressSubmodule G p) :=
  (edgePermRep hG).subrepresentation (selfStressSubmodule G p)
    (le_comap_selfStressSubmodule_edgePermRep hG hτ hp)

@[simp, grind =]
theorem coe_selfStressRep_apply [Fintype V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) (ω : selfStressSubmodule G p) :
    ((selfStressRep hG hτ hp g ω : selfStressSubmodule G p) : G.edgeSet → ℝ) =
      edgePermRep hG g ω.1 := by
  rfl

/-- `cokerEquivSelfStress G p` intertwines `cokerEndo` of `rigidityOp G p` with `selfStressRep`. -/
theorem conj_cokerEndo_rigidityOp_eq_selfStressRep [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    (cokerEquivSelfStress G p).conj (isIntertwining_rigidityOp hG hτ hp g).cokerEndo =
      selfStressRep hG hτ hp g := by
  apply LinearMap.ext
  intro ω
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cokerEquivSelfStress_symm_apply, LinearMap.IsIntertwining.cokerEndo_mk]
  change (cokerEquivSelfStress G p) (Submodule.Quotient.mk (selfStressRep hG hτ hp g ω).1) = _
  rw [← cokerEquivSelfStress_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Symmetry-extended Maxwell rule** (``, Fowler--Guest, Section 2.3):
$\Gamma(m)(g) - \Gamma(s)(g) = \Gamma(v)(g)\Gamma_{\mathrm{T}}(g) - \Gamma(e)(g) -
(\Gamma_{\mathrm{T}}(g) + \Gamma_{\mathrm{R}}(g))$. -/
theorem symmetry_extended_maxwell_rule [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (g : Γ) :
    (mechanismRep hG hτ hp).character g - (selfStressRep hG hτ hp).character g =
      (vertexPermRep V Γ).character g * τ.character g - (edgePermRep hG).character g -
        (τ.character g + (rotRep hτ).character g) := by
  classical
  let hf := isIntertwining_rigidityOp hG hτ hp g
  have hR₀ : trivialFlexSubmodule p ≤ LinearMap.ker (rigidityOp G p) := by
    rw [ker_rigidityOp, infinitesimalFlexSubmodule_def]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  have hAR₀ : ∀ u ∈ trivialFlexSubmodule p, velocityRep V τ g u ∈ trivialFlexSubmodule p :=
    fun _ hu ↦ velocityRep_mem_trivialFlexSubmodule hτ hp g hu
  have htr := hf.trace_relKerEndo_sub_cokerEndo hR₀ hAR₀
  let eKer : LinearMap.ker (rigidityOp G p) ≃ₗ[ℝ] infinitesimalFlexSubmodule G p :=
    LinearEquiv.ofEq _ _ (ker_rigidityOp G p)
  let eMech : (LinearMap.ker (rigidityOp G p) ⧸
      (trivialFlexSubmodule p).submoduleOf (LinearMap.ker (rigidityOp G p))) ≃ₗ[ℝ]
      MechanismSpace G p :=
    Submodule.Quotient.equiv _ _ eKer (by
      ext ⟨u, hu⟩
      simp only [Submodule.mem_map_equiv]
      rfl)
  have hmech_conj : eMech.conj (hf.relKerEndo hAR₀) = mechanismRep hG hτ hp g := by
    ext ⟨u, hu⟩; rfl
  have hmech_tr : (mechanismRep hG hτ hp).character g =
      LinearMap.trace ℝ _ (hf.relKerEndo hAR₀) := by
    change LinearMap.trace ℝ _ (mechanismRep hG hτ hp g) = _
    rw [← hmech_conj, LinearMap.trace_conj']
  have hstress_tr : (selfStressRep hG hτ hp).character g =
      LinearMap.trace ℝ _ hf.cokerEndo := by
    change LinearMap.trace ℝ _ (selfStressRep hG hτ hp g) = _
    rw [← conj_cokerEndo_rigidityOp_eq_selfStressRep hG hτ hp g, LinearMap.trace_conj']
  rw [hmech_tr, hstress_tr, htr, trace_restrict_trivialFlexSubmodule hτ hp hspan g,
    ← velocityRep_character τ g]
  rfl

/-- **Necessary character condition for isostaticity** (``, Section 2.2): if
$(G, p)$ is isostatic, $\Gamma(e) = \Gamma(v) \times \Gamma_{\mathrm{T}} -
(\Gamma_{\mathrm{T}} + \Gamma_{\mathrm{R}})$. -/
theorem IsIsostatic.edgePermRep_character_eq [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (hiso : IsIsostatic G p) (g : Γ) :
    (edgePermRep hG).character g =
      (vertexPermRep V Γ).character g * τ.character g -
        (τ.character g + (rotRep hτ).character g) := by
  classical
  rw [isIsostatic_iff, mechanismDim_def, selfStressDim_def] at hiso
  have hm_sub : Subsingleton (MechanismSpace G p) :=
    Subsingleton.intro fun x y ↦
      (finrank_zero_iff_forall_zero.mp hiso.1 x).trans
        (finrank_zero_iff_forall_zero.mp hiso.1 y).symm
  have hs_sub : Subsingleton (selfStressSubmodule G p) :=
    Subsingleton.intro fun x y ↦
      (finrank_zero_iff_forall_zero.mp hiso.2 x).trans
        (finrank_zero_iff_forall_zero.mp hiso.2 y).symm
  have hm0 : (mechanismRep hG hτ hp).character g = 0 := by
    change LinearMap.trace ℝ _ _ = 0
    rw [Subsingleton.elim (mechanismRep hG hτ hp g) 0, map_zero]
  have hs0 : (selfStressRep hG hτ hp).character g = 0 := by
    change LinearMap.trace ℝ _ _ = 0
    rw [Subsingleton.elim (selfStressRep hG hτ hp g) 0, map_zero]
  have hfg := symmetry_extended_maxwell_rule hG hτ hp hspan g
  linarith

end SymmetryExtendedMaxwell

end Papers.arxiv_2108_06620
