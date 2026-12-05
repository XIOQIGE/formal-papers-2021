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

public import Papers.arxiv_2110_00994.DualInfimalConv
public import Papers.arxiv_2110_00994.ShellPoincare
public import Papers.arxiv_2110_00994.RadialBump
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 2: Main Duality Principle and Nonzero Non-Vacuity (`v2`)

This module formalizes Section 2 (Theorem 2.1) of Fabio Silva Botelho, *"A convex dual formulation
for a large class of non-convex models in variational optimization"* (`arXiv:2110.00994v2`):

1. **Sound components at a dual critical point** (valid without $0 \in A_h^+$):
   - `Papers.arxiv_2110_00994.conjugateGStar_attained_at_u0_of_isDualCriticalPoint`:
     $u_0 \in A_h^+$ attains the supremum defining $G^*(\hat{v}_1^*)$.
   - `Papers.arxiv_2110_00994.zero_duality_gap_of_isDualCriticalPoint`:
     zero duality gap $J^*(\hat{v}_1^*) = J(u_0)$.
   - `Papers.arxiv_2110_00994.firstVarG_eq_inner_of_isDualCriticalPoint`:
     when $u_0 \in (A_h^+)^0$, $\delta G(u_0) = \hat{v}_1^*$ on $U_h$.
   - `Papers.arxiv_2110_00994.firstVarJ_eq_zero_of_isDualCriticalPoint`:
     when $u_0 \in (A_h^+)^0$, primal stationarity $\delta J(u_0) = \mathbf{0}$ on $U_h$.
2. **Sharp repaired Theorem 2.1 under $0 \in A_h^+$** (`main_duality_principle`):
   - `Papers.arxiv_2110_00994.main_duality_principle`: primal stationarity, constrained global
     minimization over $E_h^+$, dual global minimization over $L^2(\Omega)$, and zero duality gap.
3. **Nonzero non-vacuity on $B(0, 1) \subset \mathbb{R}^3$**:
   - `Papers.arxiv_2110_00994.nonvacuous_main_duality_principle_on_ball3`: explicit nonzero
     instantiation with $u_0 \ne 0$, $\hat{v}_1^* \ne 0$, $f \ne 0$, and
     $0, u_0 \in (A_h^+)^0$.

## Source correspondence

- `main.tex`, lines 183--236 (Section 2, Theorem 2.1).
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Auxiliary Pure-Real and Subspace Helpers -/

private theorem coe_zero_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)} :
    ((0 : Uh) : PrimalSpace Omega) = 0 := rfl

private theorem coe_sub_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u - v).1 = u.1 - v.1 := rfl

private theorem coe_add_smul_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) (t : ℝ) : (u + t • v).1 = u.1 + t • v.1 := rfl

private theorem coe_combo_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (a b : ℝ) (u v : Uh) : (a • u + b • v).1 = a • u.1 + b • v.1 := rfl

private theorem convex_combo_eq_add_sub_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : (1 - t) • x + t • y = x + t • (y - x) := by
  module

private theorem add_zero_smul_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) : x + (0 : ℝ) • y = x := by
  simp

private theorem dualJStar_gap_arith {cF cG ip qF pG pJ : ℝ}
    (hF : cF - ip + qF = 0) (hG : cG = ip - pG) (hJ : pJ = -qF + pG) :
    cF - cG = pJ := by
  linarith

private theorem firstVarJ_vanish_arith {fj qb ipf ipv fg : ℝ}
    (h1 : fj = -(qb + ipf) + fg) (h2 : qb = ipv - ipf) (h3 : fg = ipv) :
    fj = 0 := by
  linarith

private theorem slope_le_diff_of_convex_arith {gt g0 gu t : ℝ} (ht : 0 < t)
    (hconv : gt ≤ (1 - t) * g0 + t * gu) :
    t⁻¹ * (gt - g0) ≤ gu - g0 := by
  have hmul : gt - g0 ≤ t * (gu - g0) := by linarith
  exact (inv_mul_le_iff₀ ht).mpr hmul

private theorem localMin_diff_arith {a b c d : ℝ} (hle : a - b ≤ c - d) :
    d - c ≤ b - a := by
  linarith

private theorem pos_of_lt_of_add_le_add_left {g p0 pu : ℝ} (h0 : 0 < g + p0) (hle : p0 ≤ pu) :
    0 < g + pu := by
  linarith

/-! ### Stationarity, Attainment, and Zero Duality Gap at a Dual Critical Point -/

/-- At a dual critical point $(\hat{v}_1^*, u_0)$ with $A_h^+ \ne \emptyset$, the Gateaux
derivative of $G^*$ at $\hat{v}_1^*$ equals $\langle u_0, \cdot\rangle_{L^2}$, so $u_0 \in A_h^+$
and $u_0$ attains the supremum defining $G^*(\hat{v}_1^*)$. -/
theorem conjugateGStar_attained_at_u0_of_isDualCriticalPoint {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0) :
    u0 ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Hat =
        inner ℝ (primalValue u0.1) v1Hat - primalG α β K u0.1 := by
  have hderiv : ∀ ψ : DualSpace Omega,
      HasDerivAt (fun t : ℝ ↦ conjugateGStar γ α β K Uh (v1Hat + t • ψ))
        (inner ℝ (primalValue u0.1) ψ) 0 := fun ψ ↦ by
    have hF := hasDerivAt_conjugateFStar hpos hcrit.resolvent_u0 ψ
    have hJ := hcrit.hasDerivAt_dualJStar_zero ψ
    convert hF.sub hJ using 1
    · ext t
      simp only [Pi.sub_apply, dualJStar_def]
      ring
    · simp only [sub_zero]
  exact conjugateGStar_attained_of_hasDerivAt hOmega hγ hα hK hpos hne hderiv

/-- Zero duality gap $J^*(\hat{v}_1^*) = J(u_0)$ at any dual critical point $(\hat{v}_1^*, u_0)$
when $A_h^+ \ne \emptyset$. -/
theorem zero_duality_gap_of_isDualCriticalPoint {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    (hne : (stabilitySetAPlusSub γ α β Uh).Nonempty)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0) :
    dualJStar γ α β K f Uh v1Hat = primalJ γ α β f u0 := by
  have hG := (conjugateGStar_attained_at_u0_of_isDualCriticalPoint hOmega hγ hα hK hpos hne hcrit).2
  have hF := conjugateFStar_sub_inner_add_quadF hpos hcrit.resolvent_u0 u0
  rw [sub_self, quadFBilin_zero_left, mul_zero] at hF
  have hJ := primalJ_eq_neg_quadF_add_primalG γ α β K f u0.1
  rw [dualJStar_def]
  exact dualJStar_gap_arith hF hG hJ

private theorem hasDerivAt_const_add_mul (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  have h0 := hasDerivAt_const (0 : ℝ) a
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const b
  convert h0.add h1 using 1
  · ext t; simp only [Pi.add_apply, id_eq]
  · simp only [zero_add, one_mul]

private theorem inner_primalValue_add_smul {Omega : Opens Euclidean3}
    (u φ : PrimalSpace Omega) (v : DualSpace Omega) (t : ℝ) :
    inner ℝ (primalValue (u + t • φ)) v =
      inner ℝ (primalValue u) v + t * inner ℝ (primalValue φ) v := by
  rw [primalValue_add, primalValue_smul, inner_add_left, inner_smul_left, conj_trivial]

private theorem hasDerivAt_inner_primalValue {Omega : Opens Euclidean3}
    (u φ : PrimalSpace Omega) (v : DualSpace Omega) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (primalValue (u + t • φ)) v)
      (inner ℝ (primalValue φ) v) 0 := by
  have heq : (fun t : ℝ ↦ inner ℝ (primalValue (u + t • φ)) v) =
      fun t : ℝ ↦ inner ℝ (primalValue u) v + t * inner ℝ (primalValue φ) v :=
    funext (inner_primalValue_add_smul u φ v)
  exact heq ▸ hasDerivAt_const_add_mul _ _

/-- At a dual critical point $(\hat{v}_1^*, u_0)$ whose primal state lies in the strict stability
interior $u_0 \in (A_h^+)^0$, the first variation of $G$ satisfies
$\langle \delta G(u_0), \phi\rangle = \langle \phi, \hat{v}_1^*\rangle_{L^2}$ for all
$\phi \in U_h$. -/
theorem firstVarG_eq_inner_of_isDualCriticalPoint {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0)
    (hu0_int : u0 ∈ stabilitySetAPlusInteriorSub γ α β Uh) :
    ∀ φ : Uh, firstVarG α β K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat := by
  intro φ
  have hne : (stabilitySetAPlusSub γ α β Uh).Nonempty :=
    ⟨u0, stabilitySetAPlusInteriorSub_subset γ α β Uh hu0_int⟩
  have hG := (conjugateGStar_attained_at_u0_of_isDualCriticalPoint hOmega hγ hα hK hpos hne hcrit).2
  obtain ⟨ε, hε, hmem⟩ := exists_pos_mem_stabilitySetAPlusSub_add_smul hOmega hα hu0_int φ
  let Φ : ℝ → ℝ := fun t ↦ primalG α β K (u0.1 + t • φ.1) -
    inner ℝ (primalValue (u0.1 + t • φ.1)) v1Hat
  have hmin : IsLocalMin Φ 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hε) fun t ht ↦ ?_
    have htabs : |t| < ε := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hu_mem : u0 + t • φ ∈ stabilitySetAPlusSub γ α β Uh := hmem t htabs
    have hle := le_csSup (bddAbove_conjugateGStar_image γ α β hα hK Uh v1Hat)
      ⟨u0 + t • φ, hu_mem, rfl⟩
    dsimp only at hle
    rw [← conjugateGStar_def, hG, coe_add_smul_uh u0 φ t] at hle
    change Φ 0 ≤ Φ t
    dsimp only [Φ]
    rw [add_zero_smul_gen u0.1 φ.1]
    exact localMin_diff_arith hle
  have hΦ_deriv : HasDerivAt Φ (firstVarG α β K u0.1 φ.1 - inner ℝ (primalValue φ.1) v1Hat) 0 :=
    (hasDerivAt_primalG hOmega α β K u0.1 φ.1).sub
      (hasDerivAt_inner_primalValue u0.1 φ.1 v1Hat)
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hΦ_deriv)

/-- At a dual critical point $(\hat{v}_1^*, u_0)$ with $u_0 \in (A_h^+)^0$, the primal first
variation vanishes on $U_h$: $\delta J(u_0) = \mathbf{0}$. -/
theorem firstVarJ_eq_zero_of_isDualCriticalPoint {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K) (hpos : HasPosDefQuadF γ K Uh)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0)
    (hu0_int : u0 ∈ stabilitySetAPlusInteriorSub γ α β Uh) :
    ∀ φ : Uh, firstVarJ γ α β f u0.1 φ.1 = 0 := by
  intro φ
  have h1 := firstVarJ_eq_neg_quadFDeriv_add_firstVarG γ α β K f u0.1 φ.1
  have h2 := isQuadFResolvent_iff.mp hcrit.resolvent_u0 φ
  rw [real_inner_comm, inner_sub_right] at h2
  have h3 := firstVarG_eq_inner_of_isDualCriticalPoint hOmega hγ hα hK hpos hcrit hu0_int φ
  exact firstVarJ_vanish_arith h1 h2 h3

/-! ### Sharp Repaired Theorem 2.1 under $0 \in A_h^+$ -/

private theorem primalJ_u0_le_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β : ℝ} (hα : 0 ≤ α)
    {f : DualSpace Omega} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh)
    {u0 : Uh} (hstat : ∀ φ : Uh, firstVarJ γ α β f u0.1 φ.1 = 0) (u : Uh) :
    primalJ γ α β f u0.1 ≤ primalJ γ α β f u.1 := by
  have hconv := convexOn_primalJ_of_zero_mem hOmega hα f h0_A
  have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t⁻¹ * (primalJ γ α β f (u0.1 + t • (u.1 - u0.1)) - primalJ γ α β f u0.1) ≤
        primalJ γ α β f u.1 - primalJ γ α β f u0.1 := fun t ht ↦ by
    have hcombo : ((1 - t) • u0 + t • u).1 = u0.1 + t • (u.1 - u0.1) := by
      rw [coe_combo_uh (1 - t) t u0 u]
      exact convex_combo_eq_add_sub_gen u0.1 u.1 t
    have hconv2 := hconv.2
    have hle := hconv2 (Set.mem_univ u0) (Set.mem_univ u)
      (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1.le (by ring)
    simp only [smul_eq_mul] at hle
    rw [hcombo] at hle
    exact slope_le_diff_of_convex_arith ht.1 hle
  have htend : Tendsto (fun t : ℝ ↦
        t⁻¹ * (primalJ γ α β f (u0.1 + t • (u.1 - u0.1)) - primalJ γ α β f u0.1))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := (hasDerivAt_primalJ hOmega γ α β f u0.1 (u.1 - u0.1)).tendsto_slope_zero_right
    have h0 : firstVarJ γ α β f u0.1 (u.1 - u0.1) = 0 := by
      rw [← coe_sub_uh u u0]
      exact hstat (u - u0)
    rw [h0] at hd
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hd
  have hnonneg : 0 ≤ primalJ γ α β f u.1 - primalJ γ α β f u0.1 :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hslope_le)
  exact sub_nonneg.mp hnonneg

private theorem sInf_image_val_eq_of_min {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {S : Set Uh} {g : PrimalSpace Omega → ℝ}
    {u0 : Uh} (hu0 : u0 ∈ S) (hmin : ∀ u : Uh, g u0.1 ≤ g u.1) :
    g u0.1 = sInf (g '' (Subtype.val '' S)) := by
  symm
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨g u0.1, ⟨u0.1, ⟨u0, hu0, rfl⟩, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
    exact hmin u
  · intro r hr
    exact ⟨g u0.1, ⟨u0.1, ⟨u0, hu0, rfl⟩, rfl⟩, hr⟩

/-- **Theorem 2.1 (Main Duality Principle, sharp form under $0 \in A_h^+$)**:
If $(\hat{v}_1^*, u_0)$ is a dual critical point with $u_0 \in E_h^+ \cap (A_h^+)^0$ and
$0 \in A_h^+$ on a finite-dimensional subspace $U_h \subseteq W_0^{1,2}(\Omega)$ satisfying
$\gamma\nabla^2 + K > \mathbf{0}$, then $\delta J(u_0) = \mathbf{0}$ on $U_h$ and
$$J(u_0) = \inf_{u \in E_h^+} J(u) = \inf_{v_1^* \in L^2(\Omega)} J^*(v_1^*)
  = J^*(\hat{v}_1^*).$$ -/
theorem main_duality_principle {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ α β K : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (_hβ : 0 ≤ β) (hK : 0 < K)
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ α β Uh)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0)
    (hu0_E : u0 ∈ admissibleEPlusSub γ α β f Uh)
    (hu0_int : u0 ∈ stabilitySetAPlusInteriorSub γ α β Uh) :
    (∀ φ : Uh, firstVarJ γ α β f u0.1 φ.1 = 0) ∧
      primalJ γ α β f u0 =
        sInf (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) ∧
      primalJ γ α β f u0 = sInf (Set.range (dualJStar γ α β K f Uh)) ∧
      primalJ γ α β f u0 = dualJStar γ α β K f Uh v1Hat := by
  have hstat := firstVarJ_eq_zero_of_isDualCriticalPoint hOmega hγ.le hα.le hK hpos hcrit hu0_int
  have hgap := zero_duality_gap_of_isDualCriticalPoint hOmega hγ.le hα.le hK hpos ⟨0, h0_A⟩ hcrit
  have hmin_all : ∀ u : Uh, primalJ γ α β f u0.1 ≤ primalJ γ α β f u.1 :=
    primalJ_u0_le_of_zero_mem hOmega hα.le h0_A hstat
  have hminE := sInf_image_val_eq_of_min hu0_E hmin_all
  have hminA := sInf_image_val_eq_of_min
    (stabilitySetAPlusInteriorSub_subset γ α β Uh hu0_int) hmin_all
  have hdual_eq := sInf_range_dualJStar_eq_sInf_primalJ_on_APlus hOmega hγ.le hα.le hK hpos
    ⟨0, h0_A⟩ f
  exact ⟨hstat, hminE, hminA.trans hdual_eq.symm, hgap.symm⟩

/-! ### Nonzero Non-Vacuity on $B(0, 1) \subset \mathbb{R}^3$ -/

private theorem ball3_quarter_measure_pos :
    0 < (domainMeasure (ballDomain 0 1)).real (Metric.ball (0 : Euclidean3) (1 / 4)) := by
  have hsub : Metric.ball (0 : Euclidean3) (1 / 4 : ℝ) ⊆ (ballDomain 0 1 : Set Euclidean3) :=
    coe_ballDomain 0 1 ▸ Metric.ball_subset_ball (by norm_num)
  have hOmega : Bornology.IsBounded (ballDomain 0 1 : Set Euclidean3) :=
    (isRegularDomain_ballDomain 0 zero_lt_one).isBounded
  have : IsFiniteMeasure (domainMeasure (ballDomain 0 1)) :=
    isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hpos : 0 < (domainMeasure (ballDomain 0 1)) (Metric.ball (0 : Euclidean3) (1 / 4)) := by
    rw [domainMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub]
    exact Metric.measure_ball_pos volume 0 (by norm_num)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

private theorem integral_primalValue_sq_pos_of_ae_on_quarterBall
    {u : PrimalSpace (ballDomain 0 1)} {negLap : DualSpace (ballDomain 0 1)}
    (hball_ae : ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
      x ∈ Metric.ball (0 : Euclidean3) (1 / 4) → primalValue u x = 1 ∧ negLap x = 0) :
    0 < ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure (ballDomain 0 1)) := by
  have hOmega : Bornology.IsBounded (ballDomain 0 1 : Set Euclidean3) :=
    (isRegularDomain_ballDomain 0 zero_lt_one).isBounded
  have : IsFiniteMeasure (domainMeasure (ballDomain 0 1)) :=
    isFiniteMeasure_domainMeasure_of_isBounded hOmega
  let B : Set Euclidean3 := Metric.ball (0 : Euclidean3) (1 / 4)
  have hint_ind : Integrable (Set.indicator B (fun _ : Euclidean3 ↦ (1 : ℝ)))
      (domainMeasure (ballDomain 0 1)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball
  have hint_sq : Integrable (fun x ↦ (primalValue u x) ^ 2) (domainMeasure (ballDomain 0 1)) :=
    (Lp.memLp (primalValue u)).integrable_sq
  have hmono : ∫ x, Set.indicator B (fun _ : Euclidean3 ↦ (1 : ℝ)) x
        ∂(domainMeasure (ballDomain 0 1)) ≤
      ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure (ballDomain 0 1)) := by
    refine integral_mono_ae hint_ind hint_sq ?_
    filter_upwards [hball_ae] with x hx
    by_cases hmem : x ∈ B
    · rw [Set.indicator_of_mem hmem, (hx hmem).1, one_pow]
    · rw [Set.indicator_of_notMem hmem]
      exact sq_nonneg _
  have hind_eq : ∫ x, Set.indicator B (fun _ : Euclidean3 ↦ (1 : ℝ)) x
      ∂(domainMeasure (ballDomain 0 1)) = (domainMeasure (ballDomain 0 1)).real B := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  exact ball3_quarter_measure_pos.trans_le (hind_eq ▸ hmono)

private theorem nonvac_K_gt_three {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) :
    3 < γ * a / b + 3 :=
  lt_add_of_pos_left 3 (div_pos (mul_pos hγ ha) hb)

private theorem nonvac_K_mul_sub_eq {γ a b : ℝ} (hb : b ≠ 0) :
    (γ * a / b + 3) * b - γ * a = 3 * b := by
  field_simp [hb]
  ring

private theorem nonvac_quad_pos {t b : ℝ} (ht : t ≠ 0) (hb : 0 < b) :
    0 < t * (t * (3 * b)) := by
  have h3b : 0 < 3 * b := by linarith
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hmul : t * (t * (3 * b)) = t ^ 2 * (3 * b) := by ring
  rw [hmul]
  exact mul_pos hsq h3b

private theorem nonvac_C_pos {P a b c4 : ℝ} (hP : b ≤ P * a) (ha : 0 < a) (hb : 0 < b)
    (hc4 : 0 ≤ c4) :
    0 < ((2 * P + 1) * a + 2 * (c4 - b)) / b := by
  have hnum : 0 < (2 * P + 1) * a + 2 * (c4 - b) := by linarith
  exact div_pos hnum hb

private theorem nonvac_firstVarG_coeff_eq {γ a b c4 K : ℝ} (hb : b ≠ 0) :
    2 * (c4 - b) + K * b = ((K - γ * a / b) + (γ * a + 2 * (c4 - b)) / b) * b := by
  field_simp [hb]
  ring

private theorem nonvac_v1_sub_f_coeff_eq {γ a b K : ℝ} (hb : b ≠ 0) :
    K * b - γ * a = (K - γ * a / b) * b := by
  field_simp [hb]

private theorem nonvac_v1_coeff_pos {γ a b K C : ℝ} (hK : K = γ * a / b + 3) (hC : 0 < C) :
    0 < (K - γ * a / b) + C := by
  linarith

private theorem firstVarG_smul_self_eq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (K t : ℝ)
    (u : PrimalSpace Omega) :
    firstVarG 1 1 K u (t • u) =
      t * (2 * (∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega) -
          ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega)) +
        K * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega)) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hu4 : Integrable (fun x ↦ (primalValue u x) ^ 4) (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega u).integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hu2 : Integrable (fun x ↦ (primalValue u x) ^ 2) (domainMeasure Omega) :=
    (Lp.memLp (primalValue u)).integrable_sq
  have hint_congr :
      ∫ x, ((primalValue u x) ^ 2 - 1) * primalValue u x * primalValue (t • u) x
        ∂(domainMeasure Omega) =
      t * ∫ x, ((primalValue u x) ^ 4 - (primalValue u x) ^ 2) ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul t (primalValue u)] with x hx
    rw [primalValue_smul, hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [firstVarG_def, hint_congr, integral_sub hu4 hu2, primalValue_smul, inner_smul_right,
    real_inner_self_eq_norm_sq, ← integral_primalValue_sq u]
  ring

private theorem span_singleton_hasPosDefQuadF {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) {γ K a b : ℝ}
    (ha : a = ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega))
    (hb : b = ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega))
    (hb_pos : 0 < b) (hK : K = γ * a / b + 3) :
    HasPosDefQuadF γ K (Submodule.span ℝ {u}) := by
  rw [hasPosDefQuadF_iff]
  intro φ hφ
  rcases Submodule.mem_span_singleton.mp φ.2 with ⟨t, ht⟩
  have ht0 : t ≠ 0 := fun htz ↦
    hφ (Subtype.ext (by rw [← ht, htz, zero_smul, ZeroMemClass.coe_zero]))
  rw [← ht, quadFBilin_smul_left, quadFBilin_smul_right, quadFBilin_def,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← integral_primalValue_sq u, ← integral_norm_primalGradient_sq u, ← ha, ← hb, hK]
  change 0 < t * (t * ((γ * a / b + 3) * b - γ * a))
  rw [nonvac_K_mul_sub_eq hb_pos.ne']
  exact nonvac_quad_pos ht0 hb_pos

private theorem mem_stabilitySetAPlusInteriorSub_of_zero_mem {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {γ : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)}
    (h0_int : (0 : Uh) ∈ stabilitySetAPlusInteriorSub γ 1 1 Uh) (u0 : Uh) :
    u0 ∈ stabilitySetAPlusInteriorSub γ 1 1 Uh := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  rw [mem_stabilitySetAPlusInteriorSub_iff]
  intro φ hφ
  have h0_pos := (mem_stabilitySetAPlusInteriorSub_iff.mp h0_int) φ hφ
  rw [coe_zero_uh, secondVarJ_def, primalValue_zero] at h0_pos
  rw [secondVarJ_def]
  have hint0 : Integrable (fun x ↦ (6 * 1 * ((0 : DualSpace Omega) x) ^ 2 - 2 * 1 * 1) *
      (primalValue φ.1 x) ^ 2) (domainMeasure Omega) := by
    refine (((Lp.memLp (primalValue φ.1)).integrable_sq).const_mul (-2)).congr ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [hx, Pi.zero_apply]
    ring
  have hintu : Integrable (fun x ↦ (6 * 1 * (primalValue u0.1 x) ^ 2 - 2 * 1 * 1) *
      (primalValue φ.1 x) ^ 2) (domainMeasure Omega) :=
    ((((memLp_primalValue_sq_two hOmega u0.1).const_mul 6).sub
      (memLp_const 2)).integrable_mul (memLp_primalValue_sq_two hOmega φ.1)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hmono : ∫ x, (6 * 1 * ((0 : DualSpace Omega) x) ^ 2 - 2 * 1 * 1) *
        (primalValue φ.1 x) ^ 2 ∂(domainMeasure Omega) ≤
      ∫ x, (6 * 1 * (primalValue u0.1 x) ^ 2 - 2 * 1 * 1) *
        (primalValue φ.1 x) ^ 2 ∂(domainMeasure Omega) := by
    refine integral_mono_ae hint0 hintu ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [hx, Pi.zero_apply]
    have hnn : 0 ≤ 6 * (primalValue u0.1 x) ^ 2 * (primalValue φ.1 x) ^ 2 := by positivity
    linarith
  exact pos_of_lt_of_add_le_add_left h0_pos hmono

private theorem span_singleton_isQuadFResolvent {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) {γ K a b : ℝ} (hb_pos : 0 < b)
    (ha : a = ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega))
    (hb : b = ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega))
    {f v1Hat : DualSpace Omega}
    (hvsub : v1Hat - f = (K - γ * a / b) • primalValue u) :
    IsQuadFResolvent γ K (Submodule.span ℝ {u}) (v1Hat - f)
      ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ := by
  rw [isQuadFResolvent_iff]
  intro φ
  rcases Submodule.mem_span_singleton.mp φ.2 with ⟨t, ht⟩
  change quadFBilin γ K u φ.1 = inner ℝ (v1Hat - f) (primalValue φ.1)
  rw [← ht, quadFBilin_smul_right, quadFBilin_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← integral_primalValue_sq u,
    ← integral_norm_primalGradient_sq u, ← ha, ← hb, hvsub, primalValue_smul,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    ← integral_primalValue_sq u, ← hb]
  change t * (K * b - γ * a) = (K - γ * a / b) * (t * b)
  rw [nonvac_v1_sub_f_coeff_eq hb_pos.ne']
  ring

private theorem span_singleton_firstVarG_eq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (u : PrimalSpace Omega) {γ K a b c4 C : ℝ} (hb_pos : 0 < b)
    (hb : b = ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega))
    (hc4 : c4 = ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega))
    (hC : C = (γ * a + 2 * (c4 - b)) / b)
    {v1Hat : DualSpace Omega} (hv1 : v1Hat = ((K - γ * a / b) + C) • primalValue u) :
    ∀ φ : Submodule.span ℝ {u},
      firstVarG 1 1 K (⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ :
        Submodule.span ℝ {u}).1 φ.1 = inner ℝ (primalValue φ.1) v1Hat := by
  intro φ
  rcases Submodule.mem_span_singleton.mp φ.2 with ⟨t, ht⟩
  change firstVarG 1 1 K u φ.1 = inner ℝ (primalValue φ.1) v1Hat
  rw [← ht, firstVarG_smul_self_eq hOmega K t u, ← hb, ← hc4, hv1, primalValue_smul,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
    ← integral_primalValue_sq u, ← hb, hC]
  change t * (2 * (c4 - b) + K * b) = t * (((K - γ * a / b) + (γ * a + 2 * (c4 - b)) / b) * b)
  rw [nonvac_firstVarG_coeff_eq hb_pos.ne']

private theorem span_singleton_isDualCriticalPoint {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {γ K : ℝ} (hK_strong : 2 * (1 : ℝ) * 1 < K)
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh)
    {f v1Hat : DualSpace Omega} {u0 : Uh}
    (hu0_A : u0 ∈ stabilitySetAPlusSub γ 1 1 Uh)
    (hres_u0 : IsQuadFResolvent γ K Uh (v1Hat - f) u0)
    (hstat_G : ∀ φ : Uh, firstVarG 1 1 K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat) :
    IsDualCriticalPoint γ 1 1 K f Uh v1Hat u0 := by
  refine ⟨hres_u0, fun ψ ↦ ?_⟩
  have hF := hasDerivAt_conjugateFStar hpos hres_u0 ψ
  have hG := conjugateGStar_hasDerivAt_of_strongConvex hOmega (by norm_num) hK_strong
    hu0_A hstat_G ψ
  convert hF.sub hG using 1
  · ext t
    simp only [Pi.sub_apply, dualJStar_def]
  · simp only [sub_self]

private theorem span_singleton_mem_admissibleCPlusSub {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 : Uh}
    (hu0 : u0.1 = u) {C : ℝ} (hC : 0 ≤ C) {f : DualSpace Omega}
    (hf : f = C • primalValue u) :
    u0 ∈ admissibleCPlusSub f Uh := by
  rw [mem_admissibleCPlusSub_iff, mem_admissibleCPlus_iff, hu0, hf]
  filter_upwards [Lp.coeFn_smul C (primalValue u)] with x hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  have hid : primalValue u x * (C * primalValue u x) = C * (primalValue u x) ^ 2 := by ring
  rw [hid]
  exact mul_nonneg hC (sq_nonneg _)

/-- Nonzero non-vacuity of Theorem 2.1 (`main_duality_principle`): on the open unit ball
$\Omega = B(0, 1) \subset \mathbb{R}^3$, there exist positive parameters
$\gamma, \alpha, \beta, K > 0$, a finite-dimensional subspace $U_h \subseteq W_0^{1,2}(\Omega)$
satisfying $\gamma\nabla^2 + K > \mathbf{0}$, nonzero dual vectors $f, \hat{v}_1^* \in
L^2(\Omega)$, and a nonzero critical state $u_0 \in U_h$ satisfying $0 \in (A_h^+)^0$,
$u_0 \in E_h^+ \cap (A_h^+)^0$, and all conclusions of `main_duality_principle`. -/
theorem nonvacuous_main_duality_principle_on_ball3 :
    let Omega := ballDomain 0 1
    ∃ (γ α β K : ℝ) (Uh : Submodule ℝ (PrimalSpace Omega))
      (f v1Hat : DualSpace Omega) (u0 : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧
      HasPosDefQuadF γ K Uh ∧
      (0 : Uh) ∈ stabilitySetAPlusInteriorSub γ α β Uh ∧
      IsDualCriticalPoint γ α β K f Uh v1Hat u0 ∧
      u0 ≠ 0 ∧ v1Hat ≠ 0 ∧ f ≠ 0 ∧
      u0 ∈ admissibleEPlusSub γ α β f Uh ∩ stabilitySetAPlusInteriorSub γ α β Uh ∧
      (∀ φ : Uh, firstVarJ γ α β f u0.1 φ.1 = 0) ∧
      primalJ γ α β f u0 =
        sInf (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) ∧
      primalJ γ α β f u0 = sInf (Set.range (dualJStar γ α β K f Uh)) ∧
      primalJ γ α β f u0 = dualJStar γ α β K f Uh v1Hat := by
  let Omega := ballDomain 0 1
  have hReg : IsRegularDomain Omega := isRegularDomain_ballDomain 0 zero_lt_one
  have hOmega : Bornology.IsBounded (Omega : Set Euclidean3) := hReg.isBounded
  have hP_nonneg : 0 ≤ poincareConstant Omega :=
    (integral_primalValue_sq_le_poincareConstant_mul_gradient_sq hOmega).1
  obtain ⟨u, _, _, hball_ae, _, hu_ne⟩ := exists_fixed_radialBump_ballDomain
  let Uh : Submodule ℝ (PrimalSpace Omega) := Submodule.span ℝ {u}
  have hfin : FiniteDimensional ℝ Uh := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u)
  let a : ℝ := ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega)
  let b : ℝ := ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega)
  let c4 : ℝ := ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega)
  have ha_pos : 0 < a := (primalGradient_ne_zero_of_ne_zero hu_ne).2
  have hb_pos : 0 < b := integral_primalValue_sq_pos_of_ae_on_quarterBall hball_ae
  have hc4_nn : 0 ≤ c4 := integral_nonneg fun _ ↦ by positivity
  have hP_le : b ≤ poincareConstant Omega * a :=
    (integral_primalValue_sq_le_poincareConstant_mul_gradient_sq hOmega).2 u
  let γ : ℝ := 2 * poincareConstant Omega + 1
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let K : ℝ := γ * a / b + 3
  have hK_gt3 : 3 < K := nonvac_K_gt_three hγ ha_pos hb_pos
  have hK : 0 < K := by linarith
  have hK_strong : 2 * (1 : ℝ) * 1 < K := by linarith
  have hpos : HasPosDefQuadF γ K Uh :=
    span_singleton_hasPosDefQuadF u rfl rfl hb_pos rfl
  have h0_int : (0 : Uh) ∈ stabilitySetAPlusInteriorSub γ 1 1 Uh :=
    zero_mem_stabilitySetAPlusInteriorSub_of_gt_poincareConstant hOmega
      (by norm_num) (by dsimp [γ]; linarith) Uh
  have h0_A : (0 : Uh) ∈ stabilitySetAPlusSub γ 1 1 Uh :=
    stabilitySetAPlusInteriorSub_subset γ 1 1 Uh h0_int
  let u0 : Uh := ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩
  have hu0_ne : u0 ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
  have hu0_int : u0 ∈ stabilitySetAPlusInteriorSub γ 1 1 Uh :=
    mem_stabilitySetAPlusInteriorSub_of_zero_mem hOmega h0_int u0
  have hu0_A : u0 ∈ stabilitySetAPlusSub γ 1 1 Uh :=
    stabilitySetAPlusInteriorSub_subset γ 1 1 Uh hu0_int
  let C : ℝ := (γ * a + 2 * (c4 - b)) / b
  have hC_pos : 0 < C := nonvac_C_pos hP_le ha_pos hb_pos hc4_nn
  let f : DualSpace Omega := C • primalValue u
  let v1Hat : DualSpace Omega := (K - γ * a / b) • primalValue u + f
  have hv1_eq : v1Hat = ((K - γ * a / b) + C) • primalValue u := by
    dsimp only [v1Hat, f]
    rw [add_smul]
  have hres_u0 : IsQuadFResolvent γ K Uh (v1Hat - f) u0 :=
    span_singleton_isQuadFResolvent u hb_pos rfl rfl (add_sub_cancel_right _ f)
  have hstat_G : ∀ φ : Uh, firstVarG 1 1 K u0.1 φ.1 = inner ℝ (primalValue φ.1) v1Hat :=
    span_singleton_firstVarG_eq hOmega u hb_pos rfl rfl rfl hv1_eq
  have hcrit : IsDualCriticalPoint γ 1 1 K f Uh v1Hat u0 :=
    span_singleton_isDualCriticalPoint hOmega hK_strong hpos hu0_A hres_u0 hstat_G
  have hu0_E : u0 ∈ admissibleEPlusSub γ 1 1 f Uh :=
    mem_admissibleEPlusSub_iff.mpr ⟨hu0_A,
      span_singleton_mem_admissibleCPlusSub u rfl hC_pos.le rfl⟩
  have hval_ne : primalValue u ≠ 0 := fun h0 ↦ by
    have hb0 : b = 0 := by
      dsimp only [b]
      rw [integral_primalValue_sq, h0, norm_zero, sq, mul_zero]
    exact hb_pos.ne' hb0
  have hf_ne : f ≠ 0 := smul_ne_zero hC_pos.ne' hval_ne
  have hv1_ne : v1Hat ≠ 0 := by
    rw [hv1_eq]
    exact smul_ne_zero (nonvac_v1_coeff_pos rfl hC_pos).ne' hval_ne
  have hmain := main_duality_principle hOmega hγ zero_lt_one zero_le_one hK hpos h0_A hcrit
    hu0_E hu0_int
  exact ⟨γ, 1, 1, K, Uh, f, v1Hat, u0, hReg, hfin, hγ, zero_lt_one, zero_lt_one, hK, hpos,
    h0_int, hcrit, hu0_ne, hv1_ne, hf_ne, ⟨hu0_E, hu0_int⟩,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end Papers.arxiv_2110_00994
