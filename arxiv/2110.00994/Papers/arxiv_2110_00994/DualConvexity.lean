module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "A convex dual
   formulation for a large class of non-convex models in variational optimization",
   arXiv:2110.00994 (v2), https://arxiv.org/abs/2110.00994. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00994.PolarDuality
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Section 1: Finite-Dimensional Resolvent, Conjugate `F*`, and Strong Convexity of `G` (`v2`)

This module formalizes Parts 1–3 of the Section 1 convex duality theory on finite-dimensional
subspaces $U_h \subseteq W_0^{1,2}(\Omega)$ from Fabio Silva Botelho, *"A convex dual formulation
for a large class of non-convex models in variational optimization"* (`arXiv:2110.00994v2`):

1. **Galerkin resolvent** $(\gamma\nabla^2 + K)^{-1}$ on $U_h$ (`quadFResolvent`).
2. **Legendre conjugate $F^*$**: Bregman identity, Gateaux derivative, and convexity.
3. **Strong convexity of $G$ and Gateaux derivative of $G^*$** when $2\alpha\beta < K$.

## Source correspondence

- `main.tex`, lines 72--93 (Section 1).
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped Topology

/-! ### Part 1: Finite-Dimensional Resolvent `quadFResolvent` -/

/-- Under $\gamma \ge 0$ and $\gamma\nabla^2 + K > \mathbf{0}$ on $U_h$, any $u \in U_h$ with
$u = 0$ in $L^2(\Omega)$ satisfies $u = 0$ in $U_h$. -/
theorem eq_zero_of_primalValue_eq_zero {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hγ : 0 ≤ γ) (hpos : HasPosDefQuadF γ K Uh)
    {u : Uh} (hu : primalValue u.1 = 0) : u = 0 := by
  by_contra hne
  have hlt := hasPosDefQuadF_iff.mp hpos u hne
  rw [quadFBilin_def, hu, inner_zero_left, mul_zero, zero_sub, real_inner_self_eq_norm_sq] at hlt
  linarith [mul_nonneg hγ (sq_nonneg ‖primalGradient u.1‖)]

/-- Under $\gamma \ge 0$ and $\gamma\nabla^2 + K > \mathbf{0}$ on $U_h$, the value map
$u \mapsto u|_{L^2(\Omega)}$ is injective on $U_h$. -/
theorem primalValue_injective_of_hasPosDefQuadF {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hγ : 0 ≤ γ) (hpos : HasPosDefQuadF γ K Uh) :
    Function.Injective (fun u : Uh ↦ primalValue u.1) := by
  intro u v huv
  dsimp only at huv
  have hsub : primalValue (u - v).1 = 0 := by
    rw [Submodule.coe_sub, primalValue_sub, huv, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_primalValue_eq_zero hγ hpos hsub)

/-- Linear map $u \mapsto \langle (\gamma\nabla^2 + K) u, \cdot \rangle$ from $U_h$ to its algebraic
dual. -/
noncomputable def quadFBilinLinear {Omega : Opens Euclidean3} (γ K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Uh →ₗ[ℝ] Module.Dual ℝ Uh where
  toFun u :=
    { toFun := fun φ ↦ quadFBilin γ K u.1 φ.1
      map_add' := fun φ₁ φ₂ ↦ quadFBilin_add_right γ K u.1 φ₁.1 φ₂.1
      map_smul' := fun c φ ↦ by
        simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
        exact quadFBilin_smul_right γ K c u.1 φ.1 }
  map_add' u₁ u₂ := by ext φ; exact quadFBilin_add_left γ K u₁.1 u₂.1 φ.1
  map_smul' c u := by
    ext φ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    exact quadFBilin_smul_left γ K c u.1 φ.1

@[simp]
theorem quadFBilinLinear_apply {Omega : Opens Euclidean3} (γ K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (u φ : Uh) :
    quadFBilinLinear γ K Uh u φ = quadFBilin γ K u.1 φ.1 := by
  rfl

private noncomputable def dualInnerLinear {Omega : Opens Euclidean3}
    (Uh : Submodule ℝ (PrimalSpace Omega)) (g : DualSpace Omega) : Module.Dual ℝ Uh where
  toFun φ := inner ℝ g (primalValue φ.1)
  map_add' φ₁ φ₂ := by rw [Submodule.coe_add, primalValue_add, inner_add_right]
  map_smul' c φ := by
    simp only [SetLike.val_smul, primalValue_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]

private theorem quadFBilinLinear_injective {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh) :
    Function.Injective (quadFBilinLinear γ K Uh) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hne
  have hlt := hasPosDefQuadF_iff.mp hpos u hne
  have hev : (quadFBilinLinear γ K Uh u) u = 0 := by rw [hu]; rfl
  change quadFBilin γ K u.1 u.1 = 0 at hev
  linarith

/-- Nonnegativity of `quadFBilin γ K u u` for all `u ∈ Uh` under `HasPosDefQuadF γ K Uh`. -/
theorem quadFBilin_nonneg_of_hasPosDefQuadF {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh) (u : Uh) :
    0 ≤ quadFBilin γ K u.1 u.1 := by
  by_cases hu : u = 0
  · subst hu; simp only [ZeroMemClass.coe_zero, quadFBilin_zero_left, le_refl]
  · exact (hasPosDefQuadF_iff.mp hpos u hu).le

/-- Existence and uniqueness of the finite-dimensional Galerkin resolvent solution
$u \in U_h$ to $(\gamma\nabla^2 + K) u = g$ on $U_h$. -/
theorem existsUnique_isQuadFResolvent {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g : DualSpace Omega) :
    ∃! u : Uh, IsQuadFResolvent γ K Uh g u := by
  have hinj := quadFBilinLinear_injective hpos
  have hflip : (quadFBilinLinear γ K Uh).flip = quadFBilinLinear γ K Uh := by
    ext u φ; exact quadFBilin_symm γ K φ.1 u.1
  have hsurj : Function.Surjective (quadFBilinLinear γ K Uh) := by
    rw [← hflip]; exact (LinearMap.flip_surjective_iff₁ (B := quadFBilinLinear γ K Uh)).mpr hinj
  rcases hsurj (dualInnerLinear Uh g) with ⟨u, hu⟩
  refine ⟨u, isQuadFResolvent_iff.mpr (fun φ ↦ LinearMap.congr_fun hu φ), fun w hw ↦ ?_⟩
  apply hinj; ext φ
  exact ((isQuadFResolvent_iff.mp hw) φ).trans (LinearMap.congr_fun hu φ).symm

/-- Finite-dimensional Galerkin resolvent operator $(\gamma\nabla^2 + K)^{-1} : L^2(\Omega) \to
U_h$ under $\gamma\nabla^2 + K > \mathbf{0}$. -/
noncomputable def quadFResolvent {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g : DualSpace Omega) : Uh :=
  (existsUnique_isQuadFResolvent hpos g).choose

/-- For every $g \in L^2(\Omega)$, `quadFResolvent hpos g` solves
$(\gamma\nabla^2 + K) u = g$ on $U_h$. -/
theorem isQuadFResolvent_quadFResolvent {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g : DualSpace Omega) :
    IsQuadFResolvent γ K Uh g (quadFResolvent hpos g) :=
  (existsUnique_isQuadFResolvent hpos g).choose_spec.1

/-- Uniqueness characterization of `quadFResolvent`. -/
theorem eq_quadFResolvent_of_isQuadFResolvent {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) {g : DualSpace Omega} {u : Uh}
    (hu : IsQuadFResolvent γ K Uh g u) : u = quadFResolvent hpos g :=
  (existsUnique_isQuadFResolvent hpos g).choose_spec.2 u hu

@[simp]
theorem quadFResolvent_zero {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) : quadFResolvent hpos 0 = 0 :=
  (eq_quadFResolvent_of_isQuadFResolvent hpos (isQuadFResolvent_iff.mpr fun _ ↦ by
    simp only [ZeroMemClass.coe_zero, quadFBilin_zero_left, inner_zero_left])).symm

theorem quadFResolvent_add {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g₁ g₂ : DualSpace Omega) :
    quadFResolvent hpos (g₁ + g₂) = quadFResolvent hpos g₁ + quadFResolvent hpos g₂ :=
  (eq_quadFResolvent_of_isQuadFResolvent hpos (isQuadFResolvent_iff.mpr fun φ ↦ by
    have h1 := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g₁) φ
    have h2 := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g₂) φ
    rw [Submodule.coe_add, quadFBilin_add_left, inner_add_left, h1, h2])).symm

theorem quadFResolvent_sub {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g₁ g₂ : DualSpace Omega) :
    quadFResolvent hpos (g₁ - g₂) = quadFResolvent hpos g₁ - quadFResolvent hpos g₂ :=
  (eq_quadFResolvent_of_isQuadFResolvent hpos (isQuadFResolvent_iff.mpr fun φ ↦ by
    have h1 := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g₁) φ
    have h2 := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g₂) φ
    rw [Submodule.coe_sub, quadFBilin_sub_left, inner_sub_left, h1, h2])).symm

theorem quadFResolvent_smul {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (c : ℝ) (g : DualSpace Omega) :
    quadFResolvent hpos (c • g) = c • quadFResolvent hpos g :=
  (eq_quadFResolvent_of_isQuadFResolvent hpos (isQuadFResolvent_iff.mpr fun φ ↦ by
    have hg := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g) φ
    rw [SetLike.val_smul, quadFBilin_smul_left, real_inner_smul_left, hg])).symm

private theorem inner_primalValue_quadFResolvent_comm {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g h : DualSpace Omega) :
    inner ℝ (primalValue (quadFResolvent hpos g).1) h =
      inner ℝ g (primalValue (quadFResolvent hpos h).1) := by
  have hg := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos g)
    (quadFResolvent hpos h)
  have hh := isQuadFResolvent_iff.mp (isQuadFResolvent_quadFResolvent hpos h)
    (quadFResolvent hpos g)
  rw [quadFBilin_symm] at hh
  rw [real_inner_comm, ← hh, hg]

/-! ### Part 2: Conjugate $F^*$, Bregman Expansion, Gateaux Derivative, and Convexity -/

/-- Exact quadratic decomposition of $\langle u, v_1^*\rangle_{L^2} - F(u)$ around a resolvent
solution $u_{\mathrm{res}} \in U_h$ of $(\gamma\nabla^2 + K) u_{\mathrm{res}} = v_1^* - f$. -/
theorem quadF_conjugate_quadratic_expansion {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) (u : Uh) :
    inner ℝ (primalValue u.1) v1Star - quadF γ K f u.1 =
      (1 / 2) * quadFBilin γ K uRes.1 uRes.1 -
        (1 / 2) * quadFBilin γ K (uRes.1 - u.1) (uRes.1 - u.1) := by
  have htest := isQuadFResolvent_iff.mp hres u
  rw [real_inner_comm, inner_sub_right] at htest
  rw [quadF_eq_half_quadFBilin_add_inner, quadFBilin_sub_left, quadFBilin_sub_right,
    quadFBilin_sub_right, quadFBilin_symm γ K u.1 uRes.1]
  linear_combination -htest

/-- Explicit evaluation of $F^*(v_1^*)$ at any resolvent state $u_{\mathrm{res}} \in U_h$
solving $(\gamma\nabla^2 + K) u_{\mathrm{res}} = v_1^* - f$. -/
theorem conjugateFStar_eq_of_isQuadFResolvent {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh)
    {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) :
    conjugateFStar γ K f Uh v1Star = (1 / 2) * quadFBilin γ K uRes.1 uRes.1 ∧
      conjugateFStar γ K f Uh v1Star = (1 / 2) * inner ℝ (primalValue uRes.1) (v1Star - f) := by
  have hval : conjugateFStar γ K f Uh v1Star = (1 / 2) * quadFBilin γ K uRes.1 uRes.1 := by
    rw [conjugateFStar_def]
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _) ?_ ?_
    · rintro _ ⟨u, rfl⟩
      dsimp only
      rw [quadF_conjugate_quadratic_expansion hres u]
      have hnonneg : 0 ≤ (1 / 2) * quadFBilin γ K (uRes - u).1 (uRes - u).1 :=
        mul_nonneg (by norm_num) (quadFBilin_nonneg_of_hasPosDefQuadF hpos (uRes - u))
      rw [Submodule.coe_sub] at hnonneg
      exact sub_le_self _ hnonneg
    · intro r hr
      refine ⟨inner ℝ (primalValue uRes.1) v1Star - quadF γ K f uRes.1, ⟨uRes, rfl⟩, ?_⟩
      simpa only [quadF_conjugate_quadratic_expansion hres uRes, sub_self, quadFBilin_zero_left,
        mul_zero, sub_zero] using hr
  exact ⟨hval, by rw [hval, isQuadFResolvent_iff.mp hres uRes, real_inner_comm]⟩

/-- Exact Fenchel–Young / Bregman deficit identity for $F^*$. -/
theorem conjugateFStar_sub_inner_add_quadF {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh)
    {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) (u : Uh) :
    conjugateFStar γ K f Uh v1Star - inner ℝ (primalValue u.1) v1Star + quadF γ K f u.1 =
      (1 / 2) * quadFBilin γ K (uRes.1 - u.1) (uRes.1 - u.1) := by
  rw [(conjugateFStar_eq_of_isQuadFResolvent hpos hres).1]
  linear_combination -(quadF_conjugate_quadratic_expansion hres u)

private theorem inner_add_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b c d : E) (t : ℝ) (hcomm : inner ℝ b c = inner ℝ a d) :
    inner ℝ (a + t • b) (c + t • d) =
      inner ℝ a c + 2 * inner ℝ a d * t + inner ℝ b d * t ^ 2 := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, conj_trivial, hcomm]
  ring

private theorem conjugateFStar_add_smul_eq {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh)
    {f v1Star ψ : DualSpace Omega} {uRes wψ : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes)
    (hw : IsQuadFResolvent γ K Uh ψ wψ)
    (hcomm : inner ℝ (primalValue wψ.1) (v1Star - f) = inner ℝ (primalValue uRes.1) ψ) (t : ℝ) :
    conjugateFStar γ K f Uh (v1Star + t • ψ) =
      (1 / 2) * inner ℝ (primalValue uRes.1) (v1Star - f) +
        inner ℝ (primalValue uRes.1) ψ * t +
        ((1 / 2) * inner ℝ (primalValue wψ.1) ψ) * t ^ 2 := by
  have hsub : (v1Star + t • ψ) - f = (v1Star - f) + t • ψ := by abel
  have hrest : IsQuadFResolvent γ K Uh ((v1Star + t • ψ) - f) (uRes + t • wψ) := by
    rw [isQuadFResolvent_iff]; intro φ
    rw [Submodule.coe_add, SetLike.val_smul, hsub, quadFBilin_add_left, quadFBilin_smul_left,
      inner_add_left, real_inner_smul_left, isQuadFResolvent_iff.mp hres φ,
      isQuadFResolvent_iff.mp hw φ]
  have heq := (conjugateFStar_eq_of_isQuadFResolvent hpos hrest).2
  rw [Submodule.coe_add, SetLike.val_smul, primalValue_add, primalValue_smul, hsub,
    inner_add_smul_add_smul _ _ _ _ t hcomm] at heq
  rw [heq]; ring

/-- Gateaux directional differentiability of $t \mapsto F^*(v_1^* + t\psi)$ at $t = 0$. -/
theorem hasDerivAt_conjugateFStar {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) (ψ : DualSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ conjugateFStar γ K f Uh (v1Star + t • ψ))
      (inner ℝ (primalValue uRes.1) ψ) 0 := by
  set wψ := quadFResolvent hpos ψ
  have hcomm : inner ℝ (primalValue wψ.1) (v1Star - f) = inner ℝ (primalValue uRes.1) ψ := by
    rw [eq_quadFResolvent_of_isQuadFResolvent hpos hres,
      inner_primalValue_quadFResolvent_comm hpos ψ (v1Star - f), real_inner_comm]
  have hpoly : (fun t : ℝ ↦ conjugateFStar γ K f Uh (v1Star + t • ψ)) =
      fun t : ℝ ↦ (1 / 2) * inner ℝ (primalValue uRes.1) (v1Star - f) +
        inner ℝ (primalValue uRes.1) ψ * t +
        ((1 / 2) * inner ℝ (primalValue wψ.1) ψ) * t ^ 2 := by
    ext t
    exact conjugateFStar_add_smul_eq hpos hres (isQuadFResolvent_quadFResolvent hpos ψ) hcomm t
  rw [hpoly]
  have h0 := hasDerivAt_const (0 : ℝ) ((1 / 2) * inner ℝ (primalValue uRes.1) (v1Star - f))
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (inner ℝ (primalValue uRes.1) ψ)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * inner ℝ (primalValue wψ.1) ψ)
  convert (h0.add h1).add h2 using 1
  · ext t; simp only [Pi.add_apply, id_eq]
  · simp

private theorem bddAbove_conjugateFStar_range {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (f v1Star : DualSpace Omega) :
    BddAbove (Set.range fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - quadF γ K f u.1) := by
  let r := quadFResolvent hpos (v1Star - f)
  refine ⟨(1 / 2) * quadFBilin γ K r.1 r.1, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [quadF_conjugate_quadratic_expansion (isQuadFResolvent_quadFResolvent hpos (v1Star - f)) u]
  have hnonneg : 0 ≤ (1 / 2) * quadFBilin γ K (r - u).1 (r - u).1 :=
    mul_nonneg (by norm_num) (quadFBilin_nonneg_of_hasPosDefQuadF hpos (r - u))
  rw [Submodule.coe_sub] at hnonneg
  exact sub_le_self _ hnonneg

/-- Convexity of the Legendre conjugate $F^*$ on $L^2(\Omega)$. -/
theorem convexOn_conjugateFStar {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (f : DualSpace Omega) :
    ConvexOn ℝ Set.univ (conjugateFStar γ K f Uh) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  rw [conjugateFStar_def, conjugateFStar_def, conjugateFStar_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have hcomb : inner ℝ (primalValue u.1) (a • v + b • w) - quadF γ K f u.1 =
      a * (inner ℝ (primalValue u.1) v - quadF γ K f u.1) +
        b * (inner ℝ (primalValue u.1) w - quadF γ K f u.1) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (quadF γ K f u.1) * hab
  have hv' := mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_conjugateFStar_range hpos f v) ⟨u, rfl⟩) ha
  have hw' := mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_conjugateFStar_range hpos f w) ⟨u, rfl⟩) hb
  simpa only [smul_eq_mul] using le_trans (le_of_eq hcomb) (add_le_add hv' hw')

/-! ### Part 3: Strong Convexity of $G$ and Gateaux Derivative of $G^*$ -/

/-- Lower bound on the quartic potential Bregman difference on a bounded domain
$\Omega \subset \mathbb{R}^3$. -/
theorem primal_quartic_diff_ge {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {α β : ℝ} (hα : 0 ≤ α)
    (u w : PrimalSpace Omega) :
    -(α * β) * ‖primalValue (w - u)‖ ^ 2 ≤
      (α / 2) * ∫ x, ((primalValue w x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) -
        (α / 2) * ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) -
        2 * α * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue (w - u) x
          ∂(domainMeasure Omega) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hu2 := memLp_primalValue_sq_two hOmega u
  have hw2 := memLp_primalValue_sq_two hOmega w
  have hud := memLp_primalValue_mul hOmega u (w - u)
  have hint_w : Integrable (fun x ↦ ((primalValue w x) ^ 2 - β) ^ 2) (domainMeasure Omega) :=
    (hw2.sub (memLp_const β)).integrable_sq
  have hint_u : Integrable (fun x ↦ ((primalValue u x) ^ 2 - β) ^ 2) (domainMeasure Omega) :=
    (hu2.sub (memLp_const β)).integrable_sq
  have hint_lin : Integrable (fun x ↦ 4 * (((primalValue u x) ^ 2 - β) * primalValue u x *
      primalValue (w - u) x)) (domainMeasure Omega) :=
    (((hu2.sub (memLp_const β)).integrable_mul hud).const_mul 4).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hmono : ∫ x, -2 * β * (primalValue (w - u) x) ^ 2 ∂(domainMeasure Omega) ≤
      ∫ x, ((((primalValue w x) ^ 2 - β) ^ 2 - ((primalValue u x) ^ 2 - β) ^ 2) -
        4 * (((primalValue u x) ^ 2 - β) * primalValue u x * primalValue (w - u) x))
        ∂(domainMeasure Omega) := by
    refine integral_mono_ae (((Lp.memLp (primalValue (w - u))).integrable_sq).const_mul _)
      ((hint_w.sub hint_u).sub hint_lin) ?_
    filter_upwards [Lp.coeFn_sub (primalValue w) (primalValue u)] with x hx
    have hwx : primalValue w x = primalValue u x + primalValue (w - u) x := by
      rw [primalValue_sub, hx, Pi.sub_apply]; ring
    rw [hwx]
    have hid : (((primalValue u x + primalValue (w - u) x) ^ 2 - β) ^ 2 -
        ((primalValue u x) ^ 2 - β) ^ 2) -
        4 * (((primalValue u x) ^ 2 - β) * primalValue u x * primalValue (w - u) x) =
        -2 * β * (primalValue (w - u) x) ^ 2 + (primalValue (w - u) x) ^ 2 *
          ((2 * primalValue u x + primalValue (w - u) x) ^ 2 + 2 * (primalValue u x) ^ 2) := by
      ring
    exact hid ▸ le_add_of_nonneg_right (by positivity)
  have h1 := integral_sub hint_w hint_u
  have h2 := integral_sub (hint_w.sub hint_u) hint_lin
  dsimp only [Pi.sub_apply] at h1 h2
  rw [h2, h1, integral_const_mul, integral_const_mul, integral_primalValue_sq] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (div_nonneg hα zero_le_two)]

/-- Strong-convexity lower bound for $G$ on a bounded domain $\Omega \subset \mathbb{R}^3$. -/
theorem primalG_strong_convex_diff {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {α β K : ℝ} (hα : 0 ≤ α)
    (u w : PrimalSpace Omega) :
    ((K - 2 * α * β) / 2) * ‖primalValue (w - u)‖ ^ 2 ≤
      primalG α β K w - primalG α β K u - firstVarG α β K u (w - u) := by
  have hq := primal_quartic_diff_ge hOmega (β := β) hα u w
  have hk : (K / 2) * ‖primalValue (w - u)‖ ^ 2 =
      (K / 2) * ∫ x, (primalValue w x) ^ 2 ∂(domainMeasure Omega) -
        (K / 2) * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) -
        K * inner ℝ (primalValue u) (primalValue (w - u)) := by
    rw [integral_primalValue_sq, integral_primalValue_sq, primalValue_sub, norm_sub_sq_real,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (primalValue w) (primalValue u)]
    ring
  rw [primalG_def, primalG_def, firstVarG_def]
  linarith [hq, hk]

/-- When $2\alpha\beta < K$ and $\delta G(u_0) = \hat{v}_1^*$ on $U_h$ with $u_0 \in A_h^+$,
$G^*(\hat{v}_1^*)$ is attained at $u_0$. -/
theorem conjugateGStar_eq_of_strongConvex {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    (hα : 0 ≤ α) (hK_strong : 2 * α * β < K) {Uh : Submodule ℝ (PrimalSpace Omega)}
    {u0 : Uh} (hu0 : u0 ∈ stabilitySetAPlusSub γ α β Uh) {v1Hat : DualSpace Omega}
    (hstat : ∀ φ : Uh, firstVarG α β K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat) :
    conjugateGStar γ α β K Uh v1Hat =
      inner ℝ (primalValue u0.1) v1Hat - primalG α β K u0.1 := by
  rw [conjugateGStar_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨inner ℝ (primalValue u0.1) v1Hat - primalG α β K u0.1, ⟨u0, hu0, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨u, _, rfl⟩
    have hdiff := primalG_strong_convex_diff hOmega (β := β) (K := K) hα u0.1 u.1
    have hf := hstat (u - u0)
    rw [Submodule.coe_sub, primalValue_sub, inner_sub_left] at hf
    have hpos_term : 0 ≤ ((K - 2 * α * β) / 2) * ‖primalValue (u.1 - u0.1)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro r hr
    exact ⟨inner ℝ (primalValue u0.1) v1Hat - primalG α β K u0.1, ⟨u0, hu0, rfl⟩, hr⟩

private theorem mul_le_quad_add_div {c x y : ℝ} (hc : 0 < c) :
    x * y ≤ c * x ^ 2 + y ^ 2 / (4 * c) := by
  have h4c : 0 < 4 * c := by positivity
  rw [← sub_nonneg]
  have hdiv : c * x ^ 2 + y ^ 2 / (4 * c) - x * y = (2 * c * x - y) ^ 2 / (4 * c) := by
    field_simp [hc.ne']; ring
  exact hdiv ▸ div_nonneg (sq_nonneg _) h4c.le

private theorem conjugateGStar_upper_pt_of_strongConvex {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    (hα : 0 ≤ α) (hK_strong : 2 * α * β < K) {Uh : Submodule ℝ (PrimalSpace Omega)}
    {u0 : Uh} (hu0 : u0 ∈ stabilitySetAPlusSub γ α β Uh) {v1Hat : DualSpace Omega}
    (hstat : ∀ φ : Uh, firstVarG α β K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat)
    (ψ : DualSpace Omega) (t : ℝ) (u : Uh) :
    inner ℝ (primalValue u.1) (v1Hat + t • ψ) - primalG α β K u.1 ≤
      conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue u0.1) ψ +
        (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2 := by
  have hc : 0 < (K - 2 * α * β) / 2 := by linarith
  have hG0 := conjugateGStar_eq_of_strongConvex hOmega hα hK_strong hu0 hstat
  have hdiff := primalG_strong_convex_diff hOmega (β := β) (K := K) hα u0.1 u.1
  have hf := hstat (u - u0)
  rw [Submodule.coe_sub, primalValue_sub, inner_sub_left] at hf
  rw [hf] at hdiff
  have hquad_u : inner ℝ (primalValue u.1) v1Hat - primalG α β K u.1 ≤
      conjugateGStar γ α β K Uh v1Hat -
        ((K - 2 * α * β) / 2) * ‖primalValue (u.1 - u0.1)‖ ^ 2 := by linarith
  have hval : primalValue u.1 = primalValue u0.1 + primalValue (u.1 - u0.1) := by
    rw [primalValue_sub]; abel
  have hlin : inner ℝ (primalValue u.1) (v1Hat + t • ψ) - primalG α β K u.1 =
      (inner ℝ (primalValue u.1) v1Hat - primalG α β K u.1) +
        t * inner ℝ (primalValue u0.1) ψ + t * inner ℝ (primalValue (u.1 - u0.1)) ψ := by
    rw [inner_add_right]; conv_lhs => lhs; rhs; rw [hval, inner_add_left]
    rw [real_inner_smul_right, real_inner_smul_right]; ring
  have hcs : t * inner ℝ (primalValue (u.1 - u0.1)) ψ ≤
      ‖primalValue (u.1 - u0.1)‖ * (|t| * ‖ψ‖) := by
    calc t * inner ℝ (primalValue (u.1 - u0.1)) ψ
        ≤ |t| * |inner ℝ (primalValue (u.1 - u0.1)) ψ| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |t| * (‖primalValue (u.1 - u0.1)‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ‖primalValue (u.1 - u0.1)‖ * (|t| * ‖ψ‖) := by ring
  have hquad : ‖primalValue (u.1 - u0.1)‖ * (|t| * ‖ψ‖) ≤
      ((K - 2 * α * β) / 2) * ‖primalValue (u.1 - u0.1)‖ ^ 2 +
        (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2 := by
    have h := mul_le_quad_add_div (x := ‖primalValue (u.1 - u0.1)‖) (y := |t| * ‖ψ‖) hc
    have ht2 : (|t| * ‖ψ‖) ^ 2 / (4 * ((K - 2 * α * β) / 2)) =
        (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2 := by rw [mul_pow, sq_abs]; ring
    exact h.trans_eq (by rw [ht2])
  linarith [hlin, hquad_u, hcs, hquad]

/-- Under $2\alpha\beta < K$, $u_0 \in A_h^+$, and $\delta G(u_0) = \hat{v}_1^*$ on $U_h$,
$G^*$ is Gateaux differentiable at $\hat{v}_1^*$ in every direction $\psi \in L^2(\Omega)$. -/
theorem conjugateGStar_hasDerivAt_of_strongConvex {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    (hα : 0 ≤ α) (hK_strong : 2 * α * β < K) {Uh : Submodule ℝ (PrimalSpace Omega)}
    {u0 : Uh} (hu0 : u0 ∈ stabilitySetAPlusSub γ α β Uh) {v1Hat : DualSpace Omega}
    (hstat : ∀ φ : Uh, firstVarG α β K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat)
    (ψ : DualSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ conjugateGStar γ α β K Uh (v1Hat + t • ψ))
      (inner ℝ (primalValue u0.1) ψ) 0 := by
  have hG0 := conjugateGStar_eq_of_strongConvex hOmega hα hK_strong hu0 hstat
  have hbounds : ∀ t : ℝ, conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue u0.1) ψ ≤
      conjugateGStar γ α β K Uh (v1Hat + t • ψ) ∧
      conjugateGStar γ α β K Uh (v1Hat + t • ψ) ≤
        conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue u0.1) ψ +
          (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2 := by
    intro t
    have hbdd : BddAbove ((fun u : Uh ↦ inner ℝ (primalValue u.1) (v1Hat + t • ψ) -
        primalG α β K u.1) '' stabilitySetAPlusSub γ α β Uh) := by
      refine ⟨conjugateGStar γ α β K Uh v1Hat + t * inner ℝ (primalValue u0.1) ψ +
        (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      exact conjugateGStar_upper_pt_of_strongConvex hOmega hα hK_strong hu0 hstat ψ t u
    refine ⟨?_, ?_⟩
    · rw [hG0, conjugateGStar_def]
      have hle := le_csSup hbdd ⟨u0, hu0, rfl⟩
      dsimp only at hle
      rw [inner_add_right, real_inner_smul_right] at hle; linarith
    · rw [conjugateGStar_def]
      refine csSup_le ⟨_, ⟨u0, hu0, rfl⟩⟩ ?_
      rintro _ ⟨u, _, rfl⟩
      exact conjugateGStar_upper_pt_of_strongConvex hOmega hα hK_strong hu0 hstat ψ t u
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (conjugateGStar γ α β K Uh (v1Hat + (0 + t) • ψ) -
      conjugateGStar γ α β K Uh v1Hat) - inner ℝ (primalValue u0.1) ψ‖) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * |t|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      rcases hbounds t with ⟨hlo, hhi⟩
      rw [zero_add, Real.norm_eq_abs, smul_eq_mul]
      have hslope : t⁻¹ * (conjugateGStar γ α β K Uh (v1Hat + t • ψ) -
          conjugateGStar γ α β K Uh v1Hat) - inner ℝ (primalValue u0.1) ψ =
          (conjugateGStar γ α β K Uh (v1Hat + t • ψ) - conjugateGStar γ α β K Uh v1Hat -
            t * inner ℝ (primalValue u0.1) ψ) / t := by
        rw [sub_div, inv_mul_eq_div, mul_div_cancel_left₀ _ ht]
      have hdiff_nonneg : 0 ≤ conjugateGStar γ α β K Uh (v1Hat + t • ψ) -
          conjugateGStar γ α β K Uh v1Hat - t * inner ℝ (primalValue u0.1) ψ := by linarith
      have hdiff_le : conjugateGStar γ α β K Uh (v1Hat + t • ψ) -
          conjugateGStar γ α β K Uh v1Hat - t * inner ℝ (primalValue u0.1) ψ ≤
          (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * |t| * |t| := by
        have hle0 : conjugateGStar γ α β K Uh (v1Hat + t • ψ) -
            conjugateGStar γ α β K Uh v1Hat - t * inner ℝ (primalValue u0.1) ψ ≤
            (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * t ^ 2 := by linarith
        exact hle0.trans_eq (by rw [← sq_abs t]; ring)
      rw [hslope, abs_div, abs_of_nonneg hdiff_nonneg]
      calc (conjugateGStar γ α β K Uh (v1Hat + t • ψ) - conjugateGStar γ α β K Uh v1Hat -
              t * inner ℝ (primalValue u0.1) ψ) / |t|
          ≤ ((‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * |t| * |t|) / |t| :=
            div_le_div_of_nonneg_right hdiff_le (abs_nonneg t)
        _ = (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * |t| := by
            have habs_pos : |t| ≠ 0 := abs_ne_zero.mpr ht; field_simp [habs_pos]
    · have hcont : Continuous (fun t : ℝ ↦ (‖ψ‖ ^ 2 / (4 * ((K - 2 * α * β) / 2))) * |t|) :=
        continuous_const.mul continuous_abs
      exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend


end Papers.arxiv_2110_00994
