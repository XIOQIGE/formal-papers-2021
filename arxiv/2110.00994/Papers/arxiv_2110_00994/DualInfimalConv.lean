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

public import Papers.arxiv_2110_00994.DualAttainment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Section 1: Infimal Convolution, Strong Duality, and Sharp Convexity of `J*` (`v2`)

Parts 5--6 of the Section 1 finite-dimensional convex duality theory on $U_h \subseteq
W_0^{1,2}(\Omega)$ from Fabio Silva Botelho (`arXiv:2110.00994v2`, `main.tex`, lines 72--93):
infimal-convolution representation of $J^*$, global strong duality, lower boundedness of $J$, and
sharp convexity under $0 \in A_h^+$.
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

private theorem coe_zero_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)} :
    ((0 : Uh) : PrimalSpace Omega) = 0 := rfl

private theorem coe_add_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u + v).1 = u.1 + v.1 := rfl

private theorem coe_sub_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u - v).1 = u.1 - v.1 := rfl

private theorem coe_smul_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (c : ℝ) (u : Uh) : (c • u).1 = c • u.1 := rfl

private theorem coe_combo_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (a b : ℝ) (u v : Uh) : (a • u + b • v).1 = a • u.1 + b • v.1 := rfl

private noncomputable def primalValueLinear {Omega : Opens Euclidean3} :
    PrimalSpace Omega →ₗ[ℝ] DualSpace Omega where
  toFun u := primalValue u
  map_add' u v := primalValue_add u v
  map_smul' c u := by rw [primalValue_smul, RingHom.id_apply]

private theorem secondVarJ_eq_split {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (γ α β : ℝ)
    (u φ : PrimalSpace Omega) :
    secondVarJ γ α β u φ =
      γ * ‖primalGradient φ‖ ^ 2 +
        6 * α * ∫ x, (primalValue u x) ^ 2 * (primalValue φ x) ^ 2 ∂(domainMeasure Omega) -
        2 * α * β * ‖primalValue φ‖ ^ 2 := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have h1 : Integrable (fun x ↦ 6 * α * ((primalValue u x) ^ 2 * (primalValue φ x) ^ 2))
      (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega u).integrable_mul
      (memLp_primalValue_sq_two hOmega φ)).const_mul (6 * α)
  have h2 : Integrable (fun x ↦ (-2 * α * β) * (primalValue φ x) ^ 2) (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega φ).integrable (by norm_num)).const_mul (-2 * α * β)
  have hcongr : ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) =
      ∫ x, (6 * α * ((primalValue u x) ^ 2 * (primalValue φ x) ^ 2) +
        (-2 * α * β) * (primalValue φ x) ^ 2) ∂(domainMeasure Omega) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [secondVarJ_def, integral_norm_primalGradient_sq, hcongr, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_primalValue_sq]; ring

/-! ### Part 5: Infimal-Convolution Formula and Strong Duality -/

private theorem dualJStar_eq_bregman_arith {cF ip qF pG breg pJ : ℝ}
    (hF : cF - ip + qF = breg) (hJ : pJ = -qF + pG) :
    cF - (ip - pG) = breg + pJ := by
  linarith

private theorem dualJStar_eq_bregman_of_attains {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh)
    {f v1Star : DualSpace Omega} {uRes uMax : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes)
    (hatt : conjugateGStar γ α β K Uh v1Star =
      inner ℝ (primalValue uMax.1) v1Star - primalG α β K uMax.1) :
    dualJStar γ α β K f Uh v1Star =
      (1 / 2) * quadFBilin γ K (uRes.1 - uMax.1) (uRes.1 - uMax.1) + primalJ γ α β f uMax.1 := by
  have hF := conjugateFStar_sub_inner_add_quadF hpos hres uMax
  have hJ := primalJ_eq_neg_quadF_add_primalG γ α β K f uMax.1
  rw [dualJStar_def, hatt]
  exact dualJStar_eq_bregman_arith hF hJ

private theorem dualJStar_le_bregman_arith {cF cG ip qF pG breg pJ : ℝ}
    (hle : ip - pG ≤ cG) (hF : cF - ip + qF = breg) (hJ : pJ = -qF + pG) :
    cF - cG ≤ breg + pJ := by
  linarith

/-- Upper bound for $J^*(v_1^*)$ in terms of the quadratic Bregman divergence around the resolvent
state $u_{\mathrm{res}}$ plus $J(u)$ for any $u \in A_h^+$. -/
theorem dualJStar_le_bregman_add_primalJ {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hα : 0 ≤ α) (hK : 0 < K)
    (hpos : HasPosDefQuadF γ K Uh) {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) {u : Uh}
    (hu : u ∈ stabilitySetAPlusSub γ α β Uh) :
    dualJStar γ α β K f Uh v1Star ≤
      (1 / 2) * quadFBilin γ K (uRes.1 - u.1) (uRes.1 - u.1) + primalJ γ α β f u.1 := by
  have hle : inner ℝ (primalValue u.1) v1Star - primalG α β K u.1 ≤
      conjugateGStar γ α β K Uh v1Star := by
    rw [conjugateGStar_def]
    exact le_csSup (bddAbove_conjugateGStar_image γ α β hα hK Uh v1Star) ⟨u, hu, rfl⟩
  have hF := conjugateFStar_sub_inner_add_quadF hpos hres u
  have hJ := primalJ_eq_neg_quadF_add_primalG γ α β K f u.1
  rw [dualJStar_def]
  exact dualJStar_le_bregman_arith hle hF hJ

/-- Infimal-convolution Bregman representation of $J^*(v_1^*)$ over $A_h^+$ for any resolvent
state $u_{\mathrm{res}}$ solving $(\gamma\nabla^2 + K) u_{\mathrm{res}} = v_1^* - f$. -/
theorem dualJStar_eq_sInf_bregman_add_primalJ_of_isQuadFResolvent {Omega : Opens Euclidean3}
    {γ α β K : ℝ} {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) {f v1Star : DualSpace Omega} {uRes : Uh}
    (hres : IsQuadFResolvent γ K Uh (v1Star - f) uRes) :
    dualJStar γ α β K f Uh v1Star =
      sInf ((fun u : Uh ↦
        (1 / 2) * quadFBilin γ K (uRes.1 - u.1) (uRes.1 - u.1) + primalJ γ α β f u.1) ''
          stabilitySetAPlusSub γ α β Uh) := by
  rcases exists_isMax_conjugateGStar hOmega hγ hα hK hpos hne v1Star with ⟨uMax, huMax, hatt⟩
  have hlb : ∀ y ∈ (fun u : Uh ↦
      (1 / 2) * quadFBilin γ K (uRes.1 - u.1) (uRes.1 - u.1) + primalJ γ α β f u.1) ''
        stabilitySetAPlusSub γ α β Uh, dualJStar γ α β K f Uh v1Star ≤ y := by
    rintro _ ⟨u, hu, rfl⟩
    exact dualJStar_le_bregman_add_primalJ hα hK hpos hres hu
  exact le_antisymm (le_csInf (hne.image _) hlb)
    (csInf_le ⟨dualJStar γ α β K f Uh v1Star, hlb⟩
      ⟨uMax, huMax, (dualJStar_eq_bregman_of_attains hpos hres hatt).symm⟩)

/-- Infimal-convolution Bregman representation of $J^*(v_1^*)$ over $A_h^+$ using
`quadFResolvent hpos (v1Star - f)`. -/
theorem dualJStar_eq_sInf_bregman_add_primalJ {Omega : Opens Euclidean3}
    {γ α β K : ℝ} {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) (f v1Star : DualSpace Omega) :
    dualJStar γ α β K f Uh v1Star =
      sInf ((fun u : Uh ↦
        (1 / 2) * quadFBilin γ K
          ((quadFResolvent hpos (v1Star - f)).1 - u.1)
          ((quadFResolvent hpos (v1Star - f)).1 - u.1) +
        primalJ γ α β f u.1) '' stabilitySetAPlusSub γ α β Uh) :=
  dualJStar_eq_sInf_bregman_add_primalJ_of_isQuadFResolvent hOmega hγ hα hK hpos hne
    (isQuadFResolvent_quadFResolvent hpos (v1Star - f))

private theorem exists_isQuadFResolvent_dualSpace_of_equiv {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] Uh)
    (hγ : 0 ≤ γ) (hpos : HasPosDefQuadF γ K Uh) (u : Uh) :
    ∃ g : DualSpace Omega, IsQuadFResolvent γ K Uh g u := by
  let f : (Fin n → ℝ) →ₗ[ℝ] DualSpace Omega :=
    (primalValueLinear.comp Uh.subtype).comp e.toLinearMap
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    e.injective (primalValue_injective_of_hasPosDefQuadF hγ hpos hab)
  let eW := LinearEquiv.ofInjective f hf_inj
  have : FiniteDimensional ℝ (LinearMap.range f) := eW.finiteDimensional
  let b := stdOrthonormalBasis ℝ (LinearMap.range f)
  let ℓ := ((quadFBilinLinear γ K Uh u).comp e.toLinearMap).comp eW.symm.toLinearMap
  refine ⟨∑ i, ℓ (b i) • (b i : DualSpace Omega), isQuadFResolvent_iff.mpr fun φ ↦ ?_⟩
  let v := e.symm φ
  have hsum_y : ∑ i, inner ℝ (b i) (eW v) * ℓ (b i) = ℓ (eW v) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg ℓ (b.sum_repr' (eW v))
  have hℓ : ℓ (eW v) = quadFBilin γ K u.1 φ.1 := by
    simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_coe, eW.symm_apply_apply,
      quadFBilinLinear_apply, v, e.apply_symm_apply]
  have heWv : (eW v : DualSpace Omega) = primalValue φ.1 := by
    change primalValue (e v).1 = primalValue φ.1; rw [e.apply_symm_apply]
  have hterm : ∀ i, inner ℝ (b i) (eW v) * ℓ (b i) =
      inner ℝ (ℓ (b i) • (b i : DualSpace Omega)) (eW v : DualSpace Omega) := fun i ↦ by
    rw [real_inner_smul_left, mul_comm]
    congr 1
  calc quadFBilin γ K u.1 φ.1 = ℓ (eW v) := hℓ.symm
    _ = ∑ i, inner ℝ (b i) (eW v) * ℓ (b i) := hsum_y.symm
    _ = ∑ i, inner ℝ (ℓ (b i) • (b i : DualSpace Omega)) (eW v : DualSpace Omega) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = inner ℝ (∑ i, ℓ (b i) • (b i : DualSpace Omega)) (primalValue φ.1) := by
        rw [← sum_inner, heWv]

/-- Every element $u \in U_h$ is represented as the Galerkin resolvent solution to
$(\gamma\nabla^2 + K) u = g$ on $U_h$ for some $g \in L^2(\Omega)$. -/
theorem exists_isQuadFResolvent_dualSpace {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hγ : 0 ≤ γ) (hpos : HasPosDefQuadF γ K Uh) (u : Uh) :
    ∃ g : DualSpace Omega, IsQuadFResolvent γ K Uh g u :=
  exists_isQuadFResolvent_dualSpace_of_equiv (Module.finBasis ℝ Uh).equivFun.symm hγ hpos u

/-- Equality of global infima between the dual functional $J^*$ on $L^2(\Omega)$ and the
primal functional $J$ on $A_h^+$. -/
theorem sInf_range_dualJStar_eq_sInf_primalJ_on_APlus {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty) (f : DualSpace Omega) :
    sInf (Set.range (dualJStar γ α β K f Uh)) =
      sInf (primalJ γ α β f '' (Subtype.val '' stabilitySetAPlusSub γ α β Uh)) := by
  have hup : ∀ u ∈ stabilitySetAPlusSub γ α β Uh,
      ∃ v : DualSpace Omega, dualJStar γ α β K f Uh v ≤ primalJ γ α β f u.1 := fun u hu ↦ by
    rcases exists_isQuadFResolvent_dualSpace hγ hpos u with ⟨g, hg⟩
    have hres : IsQuadFResolvent γ K Uh ((f + g) - f) u := by rwa [add_sub_cancel_left]
    exact ⟨f + g, by simpa only [sub_self, quadFBilin_zero_left, mul_zero, zero_add] using
      dualJStar_le_bregman_add_primalJ hα hK hpos hres hu⟩
  set S_primal : ℝ := sInf (primalJ γ α β f '' (Subtype.val '' stabilitySetAPlusSub γ α β Uh))
  by_cases hSJ : BddBelow (primalJ γ α β f '' (Subtype.val '' stabilitySetAPlusSub γ α β Uh))
  · have hlow : ∀ v : DualSpace Omega, S_primal ≤ dualJStar γ α β K f Uh v := fun v ↦ by
      rw [dualJStar_eq_sInf_bregman_add_primalJ hOmega hγ hα hK hpos hne f v]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      set q : ℝ := (1 / 2) * quadFBilin γ K ((quadFResolvent hpos (v - f)).1 - u.1)
        ((quadFResolvent hpos (v - f)).1 - u.1)
      have hnonneg : 0 ≤ q := by
        have h0 := quadFBilin_nonneg_of_hasPosDefQuadF hpos (quadFResolvent hpos (v - f) - u)
        rw [coe_sub_uh] at h0
        exact mul_nonneg (by norm_num) h0
      have hle_u : S_primal ≤ primalJ γ α β f u.1 := csInf_le hSJ ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      exact hle_u.trans (le_add_of_nonneg_left hnonneg)
    have hS_bdd : BddBelow (Set.range (dualJStar γ α β K f Uh)) := by
      refine ⟨S_primal, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact hlow v
    refine le_antisymm
      (le_csInf ((hne.image _).image _) ?_)
      (le_csInf (Set.range_nonempty _) ?_)
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rcases hup u hu with ⟨v, hv⟩
      exact (csInf_le hS_bdd ⟨v, rfl⟩).trans hv
    · rintro _ ⟨v, rfl⟩
      exact hlow v
  · have hnot : ¬ BddBelow (Set.range (dualJStar γ α β K f Uh)) := fun ⟨m, hm⟩ ↦ hSJ <| by
      refine ⟨m, ?_⟩
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rcases hup u hu with ⟨v, hv⟩
      exact (hm ⟨v, rfl⟩).trans hv
    dsimp only [S_primal]
    rw [Real.sInf_of_not_bddBelow hnot, Real.sInf_of_not_bddBelow hSJ]

private theorem bddBelow_primalJ_arith {c μ fnorm gTerm qTerm ip : ℝ}
    (hgrad : 0 ≤ gTerm) (hmono : c * μ - 1 / 2 * fnorm ≤ qTerm - ip) :
    c * μ - (1 / 2) * fnorm ≤ gTerm + qTerm - ip := by
  linarith

/-- On a bounded open domain $\Omega \subset \mathbb{R}^3$ with $\gamma \ge 0$ and $\alpha > 0$,
the primal functional $J$ is bounded below on all of $W_0^{1,2}(\Omega)$. -/
theorem bddBelow_range_primalJ {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < α) (f : DualSpace Omega) :
    BddBelow (Set.range (primalJ γ α β f)) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  refine ⟨-(β / 2 + 1 / (8 * α)) * (domainMeasure Omega).real Set.univ - (1 / 2) * ‖f‖ ^ 2, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hgrad : 0 ≤ (γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) :=
    mul_nonneg (div_nonneg hγ zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc : Integrable (fun _ : Euclidean3 ↦ -(β / 2 + 1 / (8 * α))) (domainMeasure Omega) :=
    integrable_const _
  have hf2i : Integrable (fun x ↦ (1 / 2) * (f x) ^ 2) (domainMeasure Omega) :=
    ((Lp.memLp f).integrable_sq).const_mul (1 / 2)
  have hq : Integrable (fun x ↦ (α / 2) * ((primalValue u x) ^ 2 - β) ^ 2) (domainMeasure Omega) :=
    (((memLp_primalValue_sq_two hOmega u).sub (memLp_const β)).integrable_sq).const_mul (α / 2)
  have huf : Integrable (fun x ↦ primalValue u x * f x) (domainMeasure Omega) :=
    (Lp.memLp (primalValue u)).integrable_mul (Lp.memLp f)
  have hmono := integral_mono (hc.sub hf2i) (hq.sub huf) fun x ↦ by
    have hid : (α / 2) * ((primalValue u x) ^ 2 - β) ^ 2 - primalValue u x * f x -
        (-(β / 2 + 1 / (8 * α)) - (1 / 2) * (f x) ^ 2) =
        (α / 2) * ((primalValue u x) ^ 2 - β - 1 / (2 * α)) ^ 2 +
          (1 / 2) * (primalValue u x - f x) ^ 2 := by field_simp [hα.ne']; ring
    dsimp only [Pi.sub_apply]
    rw [← sub_nonneg, hid]; positivity
  have hf2 : ∫ x, (f x) ^ 2 ∂(domainMeasure Omega) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_dualSpace_eq_integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ sq _)
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_sub hc hf2i, integral_const, smul_eq_mul, mul_comm, integral_const_mul,
    hf2, integral_sub hq huf, integral_const_mul, ← inner_dualSpace_eq_integral] at hmono
  rw [primalJ_def]
  exact bddBelow_primalJ_arith hgrad hmono

/-! ### Part 6: Sharp Section 1 Repair under $0 \in A_h^+$ -/

private theorem secondVarJ_zero_left {Omega : Opens Euclidean3} (γ α β : ℝ)
    (d : PrimalSpace Omega) :
    secondVarJ γ α β 0 d = γ * ‖primalGradient d‖ ^ 2 - 2 * α * β * ‖primalValue d‖ ^ 2 := by
  rw [secondVarJ_def, primalValue_zero, integral_norm_primalGradient_sq]
  have hpot : ∫ x, (6 * α * ((0 : DualSpace Omega) x) ^ 2 - 2 * α * β) * (primalValue d x) ^ 2
        ∂(domainMeasure Omega) = (-2 * α * β) * ‖primalValue d‖ ^ 2 := by
    rw [← integral_primalValue_sq d, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx; rw [hx, Pi.zero_apply]; ring
  rw [hpot]; ring

/-- On a bounded domain $\Omega \subset \mathbb{R}^3$ with $\alpha \ge 0$, if $0 \in A_h^+$,
then every $u \in U_h$ belongs to $A_h^+$. -/
theorem mem_stabilitySetAPlusSub_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hα : 0 ≤ α) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh) (u : Uh) :
    u ∈ stabilitySetAPlusSub γ α β Uh := by
  rw [mem_stabilitySetAPlusSub_iff]; intro φ
  have h0 := (mem_stabilitySetAPlusSub_iff.mp h0_A) φ
  rw [coe_zero_uh, secondVarJ_zero_left] at h0; rw [secondVarJ_eq_split hOmega]
  have hpos_term : 0 ≤ 6 * α * ∫ x, (primalValue u.1 x) ^ 2 * (primalValue φ.1 x) ^ 2
      ∂(domainMeasure Omega) := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [add_sub_right_comm]
  exact le_add_of_le_of_nonneg h0 hpos_term

private theorem firstVarJ_smul_right {Omega : Opens Euclidean3} (γ α β : ℝ)
    (f : DualSpace Omega) (z : PrimalSpace Omega) (c : ℝ) (φ : PrimalSpace Omega) :
    firstVarJ γ α β f z (c • φ) = c * firstVarJ γ α β f z φ := by
  rw [firstVarJ_def, firstVarJ_def, primalGradient_smul, primalValue_smul, inner_smul_right,
    real_inner_smul_left]
  have hcongr : ∫ x, ((primalValue z x) ^ 2 - β) * primalValue z x * (c • primalValue φ) x
        ∂(domainMeasure Omega) =
      c * ∫ x, ((primalValue z x) ^ 2 - β) * primalValue z x * primalValue φ x
        ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (primalValue φ)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr]; ring

private theorem primalJ_subgradient_arith {γ α β Gw Gu Gd Gip Pw Pu Pip Vd fw fu fd : ℝ}
    (hq : -(α * β) * Vd ≤ (α / 2) * Pw - (α / 2) * Pu - 2 * α * Pip)
    (hgrad : (γ / 2) * Gd = (γ / 2) * Gw - (γ / 2) * Gu - γ * Gip)
    (hlin : fw - fu = fd)
    (h0 : 0 ≤ γ * Gd - 2 * α * β * Vd) :
    γ * Gip + 2 * α * Pip - fd ≤
      ((γ / 2) * Gw + (α / 2) * Pw - fw) - ((γ / 2) * Gu + (α / 2) * Pu - fu) := by
  linarith

private theorem primalJ_subgradient_raw {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hα : 0 ≤ α) (f : DualSpace Omega) (u w : PrimalSpace Omega)
    (h0_le : 0 ≤ γ * ‖primalGradient (w - u)‖ ^ 2 - 2 * α * β * ‖primalValue (w - u)‖ ^ 2) :
    firstVarJ γ α β f u (w - u) ≤ primalJ γ α β f w - primalJ γ α β f u := by
  have hq := primal_quartic_diff_ge hOmega (β := β) hα u w
  have hgrad : (γ / 2) * ‖primalGradient (w - u)‖ ^ 2 =
      (γ / 2) * ∫ x, ‖primalGradient w x‖ ^ 2 ∂(domainMeasure Omega) -
        (γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) -
        γ * inner ℝ (primalGradient u) (primalGradient (w - u)) := by
    rw [integral_norm_primalGradient_sq, integral_norm_primalGradient_sq, primalGradient_sub,
      norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (primalGradient w) (primalGradient u)]; ring
  have hlin : inner ℝ (primalValue w) f - inner ℝ (primalValue u) f =
      inner ℝ (primalValue (w - u)) f := by rw [primalValue_sub, inner_sub_left]
  rw [primalJ_def, primalJ_def, firstVarJ_def]
  exact primalJ_subgradient_arith hq hgrad hlin h0_le

private theorem primalJ_subgradient_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hα : 0 ≤ α) (f : DualSpace Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh) (u w : Uh) :
    firstVarJ γ α β f u.1 (w.1 - u.1) ≤ primalJ γ α β f w.1 - primalJ γ α β f u.1 := by
  have h0_le : 0 ≤ γ * ‖primalGradient (w.1 - u.1)‖ ^ 2 -
      2 * α * β * ‖primalValue (w.1 - u.1)‖ ^ 2 := by
    have h0 := (mem_stabilitySetAPlusSub_iff.mp h0_A) (w - u)
    rw [coe_zero_uh, coe_sub_uh, secondVarJ_zero_left] at h0
    exact h0
  exact primalJ_subgradient_raw hOmega hα f u.1 w.1 h0_le

private theorem convex_combo_of_subgrad_arith {jz jx jy dx a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : b * dx ≤ jx - jz) (h2 : (-a) * dx ≤ jy - jz) :
    jz ≤ a * jx + b * jy := by
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  linear_combination hsum - jz * hab

private theorem convex_split_left_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) {a b : ℝ} (hab : a + b = 1) :
    x - (a • x + b • y) = b • (x - y) := by
  have hx : x = (a + b) • x := by rw [hab, one_smul]
  conv_lhs => lhs; rw [hx]
  module

private theorem convex_split_right_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) {a b : ℝ} (hab : a + b = 1) :
    y - (a • x + b • y) = (-a) • (x - y) := by
  have hy : y = (a + b) • y := by rw [hab, one_smul]
  conv_lhs => lhs; rw [hy]
  module

/-- Under $0 \in A_h^+$, $\alpha \ge 0$, and bounded $\Omega$, the primal functional
$u \mapsto J(u)$ is convex on $U_h$. -/
theorem convexOn_primalJ_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ}
    (hα : 0 ≤ α) (f : DualSpace Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh) :
    ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β f u.1) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : Uh := a • x + b • y
  have hxz : x.1 - z.1 = b • (x.1 - y.1) := by
    rw [show z.1 = a • x.1 + b • y.1 from rfl]
    exact convex_split_left_gen x.1 y.1 hab
  have hyz : y.1 - z.1 = (-a) • (x.1 - y.1) := by
    rw [show z.1 = a • x.1 + b • y.1 from rfl]
    exact convex_split_right_gen x.1 y.1 hab
  have h1 := primalJ_subgradient_of_zero_mem hOmega hα f h0_A z x
  have h2 := primalJ_subgradient_of_zero_mem hOmega hα f h0_A z y
  rw [hxz, firstVarJ_smul_right] at h1; rw [hyz, firstVarJ_smul_right] at h2
  simp only [smul_eq_mul]
  exact convex_combo_of_subgrad_arith ha hb hab h1 h2

/-- The sign-compatibility set $C_h^+ = \{u \in U_h : u f \ge 0 \text{ a.e.}\}$ is convex. -/
theorem convex_admissibleCPlusSub {Omega : Opens Euclidean3} (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Convex ℝ (admissibleCPlusSub f Uh) := by
  intro u hu v hv a b ha hb _
  rw [mem_admissibleCPlusSub_iff, mem_admissibleCPlus_iff] at hu hv ⊢
  rw [coe_add_uh, coe_smul_uh, coe_smul_uh, primalValue_add, primalValue_smul, primalValue_smul]
  filter_upwards [hu, hv, Lp.coeFn_add (a • primalValue u.1) (b • primalValue v.1),
    Lp.coeFn_smul a (primalValue u.1), Lp.coeFn_smul b (primalValue v.1)] with x hux hvx hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hid : (a * primalValue u.1 x + b * primalValue v.1 x) * f x =
      a * (primalValue u.1 x * f x) + b * (primalValue v.1 x * f x) := by ring
  rw [hid]
  exact add_nonneg (mul_nonneg ha hux) (mul_nonneg hb hvx)

/-- Under $0 \in A_h^+$, $\alpha \ge 0$, and bounded $\Omega$, the constrained primal domain
$E_h^+ = A_h^+ \cap C_h^+$ is convex. -/
theorem convex_admissibleEPlusSub_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ} (hα : 0 ≤ α)
    (f : DualSpace Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh) :
    Convex ℝ (admissibleEPlusSub γ α β f Uh) := by
  have heq : admissibleEPlusSub γ α β f Uh = admissibleCPlusSub f Uh := by
    ext u; simp only [mem_admissibleEPlusSub_iff, and_iff_right_iff_imp]
    exact fun _ ↦ mem_stabilitySetAPlusSub_of_zero_mem hOmega hα h0_A u
  rw [heq]
  exact convex_admissibleCPlusSub f Uh

private theorem quadFBilin_convex_combo_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsubL : ∀ x y z, B (x - y) z = B x z - B y z)
    (hsubR : ∀ x y z, B x (y - z) = B x y - B x z)
    (hsmulL : ∀ c x y, B (c • x) y = c * B x y)
    (hsmulR : ∀ c x y, B x (c • y) = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    (w₁ w₂ : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hw : 0 ≤ B (w₁ - w₂) (w₁ - w₂)) :
    B (a • w₁ + b • w₂) (a • w₁ + b • w₂) ≤ a * B w₁ w₁ + b * B w₂ w₂ := by
  have hnonneg : 0 ≤ a * b * B (w₁ - w₂) (w₁ - w₂) := mul_nonneg (mul_nonneg ha hb) hw
  simp only [haddL, haddR, hsubL, hsubR, hsmulL, hsmulR] at hnonneg ⊢
  rw [hsymm w₂ w₁] at hnonneg ⊢
  have hid : (a * B w₁ w₁ + b * B w₂ w₂) -
      (a * (a * B w₁ w₁ + b * B w₁ w₂) + b * (a * B w₁ w₂ + b * B w₂ w₂)) -
      a * b * (B w₁ w₁ - B w₁ w₂ - (B w₁ w₂ - B w₂ w₂)) =
      (a * B w₁ w₁ + b * B w₂ w₂) * (1 - (a + b)) := by ring
  rw [hab, sub_self, mul_zero, sub_eq_zero] at hid
  linarith

private theorem quadFBilin_convex_combo {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hpos : HasPosDefQuadF γ K Uh)
    (w₁ w₂ : Uh) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    quadFBilin γ K (a • w₁.1 + b • w₂.1) (a • w₁.1 + b • w₂.1) ≤
      a * quadFBilin γ K w₁.1 w₁.1 + b * quadFBilin γ K w₂.1 w₂.1 := by
  have h0 := quadFBilin_nonneg_of_hasPosDefQuadF hpos (w₁ - w₂)
  rw [coe_sub_uh] at h0
  exact quadFBilin_convex_combo_gen (quadFBilin γ K)
    (quadFBilin_add_left γ K) (quadFBilin_add_right γ K)
    (quadFBilin_sub_left γ K) (quadFBilin_sub_right γ K)
    (quadFBilin_smul_left γ K) (quadFBilin_smul_right γ K)
    (quadFBilin_symm γ K) w₁.1 w₂.1 ha hb hab h0

private theorem sub_combo_eq_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v₁ v₂ f : V) {a b : ℝ} (hab : a + b = 1) :
    (a • v₁ + b • v₂) - f = a • (v₁ - f) + b • (v₂ - f) := by
  have hf : f = a • f + b • f := by rw [← add_smul, hab, one_smul]
  conv_lhs => rhs; rw [hf]
  module

private theorem diff_combo_eq_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r₁ r₂ u₁ u₂ : V) (a b : ℝ) :
    (a • r₁ + b • r₂) - (a • u₁ + b • u₂) = a • (r₁ - u₁) + b • (r₂ - u₂) := by
  module

private theorem dualJStar_convex_arith {dab d1 d2 qab q1 q2 jab j1 j2 a b : ℝ}
    (hdt : dab ≤ (1 / 2) * qab + jab) (hq : qab ≤ a * q1 + b * q2)
    (hj : jab ≤ a * j1 + b * j2) (hd1 : d1 = (1 / 2) * q1 + j1)
    (hd2 : d2 = (1 / 2) * q2 + j2) :
    dab ≤ a * d1 + b * d2 := by
  have hq' := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hid : a * d1 + b * d2 = (1 / 2) * (a * q1 + b * q2) + (a * j1 + b * j2) := by
    rw [hd1, hd2]; ring
  linarith

private theorem isQuadFResolvent_combo {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (f v₁ v₂ : DualSpace Omega)
    {a b : ℝ} (hab : a + b = 1) {r₁ r₂ : Uh}
    (hres₁ : IsQuadFResolvent γ K Uh (v₁ - f) r₁)
    (hres₂ : IsQuadFResolvent γ K Uh (v₂ - f) r₂) :
    IsQuadFResolvent γ K Uh ((a • v₁ + b • v₂) - f) (a • r₁ + b • r₂) := by
  rw [isQuadFResolvent_iff]; intro φ
  rw [coe_combo_uh a b r₁ r₂, sub_combo_eq_gen v₁ v₂ f hab, quadFBilin_add_left,
    quadFBilin_smul_left, quadFBilin_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, isQuadFResolvent_iff.mp hres₁ φ, isQuadFResolvent_iff.mp hres₂ φ]

private theorem diff_combo_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (r₁ r₂ u₁ u₂ : Uh) (a b : ℝ) :
    (a • r₁ + b • r₂).1 - (a • u₁ + b • u₂).1 = a • (r₁.1 - u₁.1) + b • (r₂.1 - u₂.1) := by
  rw [coe_combo_uh a b r₁ r₂, coe_combo_uh a b u₁ u₂]
  exact diff_combo_eq_gen r₁.1 r₂.1 u₁.1 u₂.1 a b

private theorem dualJStar_convex_step {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hα : 0 ≤ α) (hK : 0 < K)
    (hpos : HasPosDefQuadF γ K Uh) (f v₁ v₂ : DualSpace Omega)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (r₁ r₂ u₁ u₂ : Uh)
    (hres₁ : IsQuadFResolvent γ K Uh (v₁ - f) r₁)
    (hres₂ : IsQuadFResolvent γ K Uh (v₂ - f) r₂)
    (hatt₁ : conjugateGStar γ α β K Uh v₁ =
      inner ℝ (primalValue u₁.1) v₁ - primalG α β K u₁.1)
    (hatt₂ : conjugateGStar γ α β K Uh v₂ =
      inner ℝ (primalValue u₂.1) v₂ - primalG α β K u₂.1)
    (hu_mem : a • u₁ + b • u₂ ∈ stabilitySetAPlusSub γ α β Uh)
    (hJ_le : primalJ γ α β f (a • u₁ + b • u₂).1 ≤
      a * primalJ γ α β f u₁.1 + b * primalJ γ α β f u₂.1) :
    dualJStar γ α β K f Uh (a • v₁ + b • v₂) ≤
      a * dualJStar γ α β K f Uh v₁ + b * dualJStar γ α β K f Uh v₂ := by
  have hres_ab := isQuadFResolvent_combo f v₁ v₂ hab hres₁ hres₂
  have hdual₁ := dualJStar_eq_bregman_of_attains hpos hres₁ hatt₁
  have hdual₂ := dualJStar_eq_bregman_of_attains hpos hres₂ hatt₂
  have hdual_t := dualJStar_le_bregman_add_primalJ hα hK hpos hres_ab hu_mem
  rw [diff_combo_uh r₁ r₂ u₁ u₂ a b] at hdual_t
  have hq_conv := quadFBilin_convex_combo hpos (r₁ - u₁) (r₂ - u₂) ha hb hab
  rw [coe_sub_uh r₁ u₁, coe_sub_uh r₂ u₂] at hq_conv
  exact dualJStar_convex_arith hdual_t hq_conv hJ_le hdual₁ hdual₂

/-- Sharp Section 1 convexity repair: under $0 \in A_h^+$, $\gamma \ge 0$, $\alpha \ge 0$,
$K > 0$, $\gamma\nabla^2 + K > \mathbf{0}$, and finite-dimensional $U_h$, the dual functional
$J^*$ is globally convex on $L^2(\Omega)$. -/
theorem convexOn_dualJStar_of_zero_mem {Omega : Opens Euclidean3} {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh) (f : DualSpace Omega) :
    ConvexOn ℝ Set.univ (dualJStar γ α β K f Uh) := by
  have hne : (stabilitySetAPlusSub γ α β Uh).Nonempty := ⟨0, h0_A⟩
  have hJ_conv := convexOn_primalJ_of_zero_mem hOmega hα f h0_A
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  rcases exists_isMax_conjugateGStar hOmega hγ hα hK hpos hne v₁ with ⟨u₁, _, hatt₁⟩
  rcases exists_isMax_conjugateGStar hOmega hγ hα hK hpos hne v₂ with ⟨u₂, _, hatt₂⟩
  have hJ_le : primalJ γ α β f (a • u₁ + b • u₂).1 ≤
      a * primalJ γ α β f u₁.1 + b * primalJ γ α β f u₂.1 := by
    simpa only [smul_eq_mul] using hJ_conv.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
  simpa only [smul_eq_mul] using
    dualJStar_convex_step hα hK hpos f v₁ v₂ ha hb hab
      (quadFResolvent hpos (v₁ - f)) (quadFResolvent hpos (v₂ - f)) u₁ u₂
      (isQuadFResolvent_quadFResolvent hpos (v₁ - f))
      (isQuadFResolvent_quadFResolvent hpos (v₂ - f))
      hatt₁ hatt₂ (mem_stabilitySetAPlusSub_of_zero_mem hOmega hα h0_A (a • u₁ + b • u₂)) hJ_le

end Papers.arxiv_2110_00994
