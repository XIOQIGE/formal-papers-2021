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
public import Papers.arxiv_2110_00994.RadialBump

/-!
# Refutation of Dual Convexity of $J^*$ without $0 \in A_h^+$ (`v2`)

This module proves `Papers.arxiv_2110_00994.errata_not_convexOn_dualJStar_without_zero_mem`,
refuting the Section 1 claim (`main.tex`, lines 179--180) that
$J^*$ is convex on $Y^* = L^2(\Omega)$ without requiring the origin stability condition
$0 \in A_h^+$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti

/-! ### Private Vector-Space, Submodule, and Pure-Real Helpers -/

private theorem vec_midpoint_neg_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
  module

private theorem sub_eq_neg_add_gen {V : Type*} [AddCommGroup V] (v g : V) :
    v - g = (-g) + v := by
  abel

private theorem neg_sub_eq_neg_sub_gen {V : Type*} [AddCommGroup V] (v g : V) :
    -v - g = (-g) - v := by
  abel

private theorem inner_neg_neg_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : inner ℝ (-x) (-y) = inner ℝ x y := by
  rw [inner_neg_left, inner_neg_right, neg_neg]

private theorem span_singleton_decomp {V : Type*} [AddCommGroup V] [Module ℝ V] {u0 : V}
    (e0 : Submodule.span ℝ ({u0} : Set V)) (he0 : e0.1 = u0)
    (φ : Submodule.span ℝ ({u0} : Set V)) :
    ∃ c : ℝ, φ = c • e0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp φ.2
  refine ⟨c, Subtype.ext ?_⟩
  rw [SetLike.val_smul, he0]
  exact hc.symm

private theorem coe_zero_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)} :
    (0 : Uh).1 = (0 : PrimalSpace Omega) :=
  rfl

private theorem coe_neg_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u : Uh) : (-u).1 = -u.1 :=
  rfl

private theorem coe_add_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u + v).1 = u.1 + v.1 :=
  rfl

private theorem coe_sub_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (u v : Uh) : (u - v).1 = u.1 - v.1 :=
  rfl

private theorem coe_smul_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (c : ℝ) (u : Uh) : (c • u).1 = c • u.1 :=
  rfl

private theorem sq_sq_arith (v : ℝ) : (v ^ 2) ^ 2 = v ^ 4 := by
  ring

private theorem secondVarJ_zero_integrand_arith (α β v : ℝ) :
    (6 * α * (0 : ℝ) ^ 2 - 2 * α * β) * v ^ 2 = (-2 * α * β) * v ^ 2 := by
  ring

private theorem secondVarJ_zero_left_arith (γ α β g v : ℝ) :
    γ * g + (-2 * α * β) * v = γ * g - 2 * α * β * v := by
  ring

private theorem secondVarJ_smul_integrand_arith (α β d c v : ℝ) :
    (6 * α * (d * v) ^ 2 - 2 * α * β) * (c * v) ^ 2 =
      (6 * α * d ^ 2 * c ^ 2) * v ^ 4 - (2 * α * β * c ^ 2) * v ^ 2 := by
  ring

private theorem secondVarJ_smul_arith (γ α β a b c4 d c : ℝ) :
    γ * (c ^ 2 * a) + (6 * α * d ^ 2 * c ^ 2 * c4 - 2 * α * β * c ^ 2 * b) =
      c ^ 2 * (γ * a + 6 * α * d ^ 2 * c4 - 2 * α * β * b) := by
  ring

private theorem quadFBilin_smul_arith (c val : ℝ) :
    c * (c * val) = c ^ 2 * val := by
  ring

private theorem quadFBilin_add_arith (bb ba aa : ℝ) :
    bb + ba + (ba + aa) = bb + 2 * ba + aa := by
  ring

private theorem quadFBilin_sub_arith (bb ba aa : ℝ) :
    bb - ba - (ba - aa) = bb - 2 * ba + aa := by
  ring

private theorem conjugateFStar_midpoint_arith (bb ba aa : ℝ) :
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (bb + 2 * ba + aa)) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (bb - 2 * ba + aa)) - (1 / 2 : ℝ) * bb =
      (1 / 2 : ℝ) * aa := by
  ring

private theorem not_nonneg_neg_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ (0 ≤ -a - 2 * b) := by
  linarith

private theorem one_bump_params_arith {a b c4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4) :
    let β := a / b + 1
    let K := max (1 * a / b) (2 * β) + 1
    let M := max 1 (β * b / (3 * c4))
    0 < β ∧ 0 < K ∧ 2 * 1 * β < K ∧ 0 < K * b - 1 * a ∧
      1 * a - 2 * 1 * β * b = -a - 2 * b ∧
      0 < M ∧ 0 ≤ 1 * a + 6 * 1 * M ^ 2 * c4 - 2 * 1 * β * b := by
  intro β K M
  have hβ : 0 < β := by dsimp [β]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have h2βK : 2 * 1 * β < K := by
    dsimp [K]
    linarith [le_max_right (1 * a / b) (2 * β)]
  have haK : 1 * a / b < K := by
    dsimp [K]
    linarith [le_max_left (1 * a / b) (2 * β)]
  have hKb : 0 < K * b - 1 * a := by
    have hmul : (1 * a / b) * b < K * b := mul_lt_mul_of_pos_right haK hb
    rw [div_mul_cancel₀ _ hb.ne'] at hmul
    linarith
  have hneg : 1 * a - 2 * 1 * β * b = -a - 2 * b := by
    dsimp [β]
    field_simp [hb.ne']
    ring
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM_ge : β * b / (3 * c4) ≤ M ^ 2 := le_trans (le_max_right _ _) hM2
  have hmulc4 : 2 * β * b ≤ 6 * M ^ 2 * c4 := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 6 * c4)
    have h2 : β * b / (3 * c4) * (6 * c4) = 2 * β * b := by
      field_simp [hc4.ne']
      ring
    linarith
  exact ⟨hβ, hK, h2βK, hKb, hneg, hM_pos, by linarith⟩

private theorem dualJStar_midpoint_lt_arith
    {fPos fNeg f0 gPos gNeg g0 C wNormSq t : ℝ}
    (hf : (1 / 2 : ℝ) * fPos + (1 / 2 : ℝ) * fNeg - f0 = (1 / 2 : ℝ) * (t ^ 2 * C))
    (hgPos : t * wNormSq + g0 ≤ gPos) (hgNeg : t * wNormSq + g0 ≤ gNeg)
    (hw : 0 < wNormSq) (ht : t = wNormSq / (|C| + 1)) :
    (1 / 2 : ℝ) * (fPos - gPos) + (1 / 2 : ℝ) * (fNeg - gNeg) < f0 - g0 := by
  have hC_pos : 0 < |C| + 1 := by positivity
  have ht_pos : 0 < t := by rw [ht]; exact div_pos hw hC_pos
  have hC_le : C ≤ |C| + 1 := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have ht_C : t * C ≤ wNormSq := by
    have h1 : t * C ≤ t * (|C| + 1) := mul_le_mul_of_nonneg_left hC_le ht_pos.le
    have h2 : t * (|C| + 1) = wNormSq := by rw [ht, div_mul_cancel₀ _ hC_pos.ne']
    linarith
  have hsq : t ^ 2 * C = t * (t * C) := by ring
  have hmul : t * (t * C) ≤ t * wNormSq := mul_le_mul_of_nonneg_left ht_C ht_pos.le
  have htw_pos : 0 < t * wNormSq := mul_pos ht_pos hw
  linarith

/-! ### Private Functional Identities on Primal and Dual Spaces -/

private theorem secondVarJ_zero_left {Omega : Opens Euclidean3} (γ α β : ℝ)
    (φ : PrimalSpace Omega) :
    secondVarJ γ α β 0 φ =
      γ * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) -
        2 * α * β * ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) := by
  rw [secondVarJ_def, primalValue_zero]
  have hcongr :
      ∫ x, (6 * α * ((0 : DualSpace Omega) x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
        ∂(domainMeasure Omega) =
      (-2 * α * β) * ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [hx, Pi.zero_apply]
    exact secondVarJ_zero_integrand_arith α β (primalValue φ x)
  rw [hcongr]
  exact secondVarJ_zero_left_arith γ α β _ _

private theorem secondVarJ_neg_left {Omega : Opens Euclidean3} (γ α β : ℝ)
    (u φ : PrimalSpace Omega) :
    secondVarJ γ α β (-u) φ = secondVarJ γ α β u φ := by
  rw [secondVarJ_def, secondVarJ_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (primalValue u)] with x hx
  rw [primalValue_neg, hx, Pi.neg_apply, neg_sq]

private theorem primalG_neg {Omega : Opens Euclidean3} (α β K : ℝ) (u : PrimalSpace Omega) :
    primalG α β K (-u) = primalG α β K u := by
  rw [primalG_def, primalG_def]
  have h1 : ∫ x, ((primalValue (-u) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
      ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (primalValue u)] with x hx
    rw [primalValue_neg, hx, Pi.neg_apply, neg_sq]
  have h2 : ∫ x, (primalValue (-u) x) ^ 2 ∂(domainMeasure Omega) =
      ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) := by
    rw [integral_primalValue_sq, integral_primalValue_sq, primalValue_neg, norm_neg]
  rw [h1, h2]

private theorem secondVarJ_smul_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    (γ α β a b c4 : ℝ) (u0 : PrimalSpace Omega)
    (ha : ∫ x, ‖primalGradient u0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc4 : ∫ x, (primalValue u0 x) ^ 4 ∂(domainMeasure Omega) = c4) (d c : ℝ) :
    secondVarJ γ α β (d • u0) (c • u0) =
      c ^ 2 * (γ * a + 6 * α * d ^ 2 * c4 - 2 * α * β * b) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hgrad : ∫ x, ‖primalGradient (c • u0) x‖ ^ 2 ∂(domainMeasure Omega) = c ^ 2 * a := by
    rw [integral_norm_primalGradient_sq, primalGradient_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← integral_norm_primalGradient_sq, ha]
  have hint4 : Integrable (fun x ↦ (primalValue u0 x) ^ 4) (domainMeasure Omega) :=
    ((memLp_primalValue_sq_two hOmega u0).integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ sq_sq_arith (primalValue u0 x))
  have hint2 : Integrable (fun x ↦ (primalValue u0 x) ^ 2) (domainMeasure Omega) :=
    (Lp.memLp (primalValue u0)).integrable_sq
  have h4 := hint4.const_mul (6 * α * d ^ 2 * c ^ 2)
  have h2 := hint2.const_mul (2 * α * β * c ^ 2)
  have hcongr :
      ∫ x, (6 * α * (primalValue (d • u0) x) ^ 2 - 2 * α * β) * (primalValue (c • u0) x) ^ 2
        ∂(domainMeasure Omega) =
      ∫ x, (6 * α * d ^ 2 * c ^ 2) * (primalValue u0 x) ^ 4 -
        (2 * α * β * c ^ 2) * (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul d (primalValue u0), Lp.coeFn_smul c (primalValue u0)]
      with x hdx hcx
    rw [primalValue_smul, primalValue_smul, hdx, Pi.smul_apply, smul_eq_mul,
      hcx, Pi.smul_apply, smul_eq_mul]
    exact secondVarJ_smul_integrand_arith α β d c (primalValue u0 x)
  have hsub := integral_sub h4 h2
  simp only [integral_const_mul] at hsub
  have hpot :
      ∫ x, (6 * α * (primalValue (d • u0) x) ^ 2 - 2 * α * β) * (primalValue (c • u0) x) ^ 2
        ∂(domainMeasure Omega) =
      6 * α * d ^ 2 * c ^ 2 * c4 - 2 * α * β * c ^ 2 * b := by
    rw [hcongr, hsub, hc4, hb]
  rw [secondVarJ_def, hgrad, hpot]
  exact secondVarJ_smul_arith γ α β a b c4 d c

private theorem quadFBilin_smul_bump {Omega : Opens Euclidean3} (γ K a b : ℝ)
    (u0 : PrimalSpace Omega)
    (ha : ∫ x, ‖primalGradient u0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) = b) (c : ℝ) :
    quadFBilin γ K (c • u0) (c • u0) = c ^ 2 * (K * b - γ * a) := by
  have h0 : quadFBilin γ K u0 u0 = K * b - γ * a := by
    rw [quadFBilin_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← integral_primalValue_sq, ← integral_norm_primalGradient_sq, hb, ha]
  rw [quadFBilin_smul_left, quadFBilin_smul_right, h0]
  exact quadFBilin_smul_arith c (K * b - γ * a)

private theorem hasPosDefQuadF_of_one_bump {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 : Uh)
    (hspan : ∀ φ : Uh, ∃ c : ℝ, φ = c • e0)
    {γ K a b : ℝ} (hpos_coeff : 0 < K * b - γ * a)
    (ha : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b) :
    HasPosDefQuadF γ K Uh := by
  rw [hasPosDefQuadF_iff]
  intro φ hφ
  obtain ⟨c, rfl⟩ := hspan φ
  have hc : c ≠ 0 := fun h0 ↦ hφ (by rw [h0, zero_smul])
  rw [coe_smul_uh c e0, quadFBilin_smul_bump γ K a b e0.1 ha hb c]
  exact mul_pos (sq_pos_of_ne_zero hc) hpos_coeff

private theorem quadFBilin_add_self {Omega : Opens Euclidean3} (γ K : ℝ)
    (b a : PrimalSpace Omega) :
    quadFBilin γ K (b + a) (b + a) =
      quadFBilin γ K b b + 2 * quadFBilin γ K b a + quadFBilin γ K a a := by
  rw [quadFBilin_add_left, quadFBilin_add_right, quadFBilin_add_right, quadFBilin_symm γ K a b]
  exact quadFBilin_add_arith _ _ _

private theorem quadFBilin_sub_self {Omega : Opens Euclidean3} (γ K : ℝ)
    (b a : PrimalSpace Omega) :
    quadFBilin γ K (b - a) (b - a) =
      quadFBilin γ K b b - 2 * quadFBilin γ K b a + quadFBilin γ K a a := by
  rw [quadFBilin_sub_left, quadFBilin_sub_right, quadFBilin_sub_right, quadFBilin_symm γ K a b]
  exact quadFBilin_sub_arith _ _ _

private theorem quadFBilin_smul_self {Omega : Opens Euclidean3} (γ K c : ℝ)
    (u : PrimalSpace Omega) :
    quadFBilin γ K (c • u) (c • u) = c ^ 2 * quadFBilin γ K u u := by
  rw [quadFBilin_smul_left, quadFBilin_smul_right]
  exact quadFBilin_smul_arith c (quadFBilin γ K u u)

private theorem conjugateFStar_midpoint_quadFBilin {Omega : Opens Euclidean3} (γ K : ℝ)
    (b a : PrimalSpace Omega) :
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * quadFBilin γ K (b + a) (b + a)) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * quadFBilin γ K (b - a) (b - a)) -
      (1 / 2 : ℝ) * quadFBilin γ K b b =
      (1 / 2 : ℝ) * quadFBilin γ K a a := by
  rw [quadFBilin_add_self, quadFBilin_sub_self]
  exact conjugateFStar_midpoint_arith _ _ _

private theorem conjugateFStar_midpoint_sub {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) (g w : DualSpace Omega) (t : ℝ) :
    (1 / 2 : ℝ) * conjugateFStar γ K g Uh (t • w) +
      (1 / 2 : ℝ) * conjugateFStar γ K g Uh (-(t • w)) -
      conjugateFStar γ K g Uh 0 =
      (1 / 2 : ℝ) * (t ^ 2 * quadFBilin γ K (quadFResolvent hpos w).1
        (quadFResolvent hpos w).1) := by
  have hFpos :=
    (conjugateFStar_eq_of_isQuadFResolvent hpos
      (isQuadFResolvent_quadFResolvent hpos (t • w - g))).1
  have hFneg :=
    (conjugateFStar_eq_of_isQuadFResolvent hpos
      (isQuadFResolvent_quadFResolvent hpos (-(t • w) - g))).1
  have hF0 :=
    (conjugateFStar_eq_of_isQuadFResolvent hpos
      (isQuadFResolvent_quadFResolvent hpos (0 - g))).1
  rw [sub_eq_neg_add_gen (t • w) g, quadFResolvent_add hpos (-g) (t • w),
    coe_add_uh (quadFResolvent hpos (-g)) (quadFResolvent hpos (t • w))] at hFpos
  rw [neg_sub_eq_neg_sub_gen (t • w) g, quadFResolvent_sub hpos (-g) (t • w),
    coe_sub_uh (quadFResolvent hpos (-g)) (quadFResolvent hpos (t • w))] at hFneg
  rw [zero_sub g] at hF0
  rw [hFpos, hFneg, hF0, conjugateFStar_midpoint_quadFBilin,
    quadFResolvent_smul hpos t w, coe_smul_uh t (quadFResolvent hpos w),
    quadFBilin_smul_self]

private theorem conjugateGStar_smul_ge {Omega : Opens Euclidean3} {γ α β K : ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) {Uh : Submodule ℝ (PrimalSpace Omega)}
    {uMax : Uh} (huMax : uMax ∈ stabilitySetAPlusSub γ α β Uh)
    (hatt : conjugateGStar γ α β K Uh 0 =
      inner ℝ (primalValue uMax.1) 0 - primalG α β K uMax.1) (t : ℝ) :
    t * ‖primalValue uMax.1‖ ^ 2 + conjugateGStar γ α β K Uh 0 ≤
      conjugateGStar γ α β K Uh (t • primalValue uMax.1) ∧
    t * ‖primalValue uMax.1‖ ^ 2 + conjugateGStar γ α β K Uh 0 ≤
      conjugateGStar γ α β K Uh (-(t • primalValue uMax.1)) := by
  have hG0 : -primalG α β K uMax.1 = conjugateGStar γ α β K Uh 0 := by
    rw [hatt, inner_zero_right, zero_sub]
  have hnegMax : -uMax ∈ stabilitySetAPlusSub γ α β Uh := by
    rw [mem_stabilitySetAPlusSub_iff]
    intro φ
    rw [coe_neg_uh uMax, secondVarJ_neg_left]
    exact (mem_stabilitySetAPlusSub_iff.mp huMax) φ
  refine ⟨?_, ?_⟩
  · have hle := le_csSup (bddAbove_conjugateGStar_image γ α β hα hK Uh
      (t • primalValue uMax.1)) ⟨uMax, huMax, rfl⟩
    rw [← conjugateGStar_def] at hle
    dsimp only at hle
    have hlhs :
        t * ‖primalValue uMax.1‖ ^ 2 + conjugateGStar γ α β K Uh 0 =
          inner ℝ (primalValue uMax.1) (t • primalValue uMax.1) -
            primalG α β K uMax.1 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_add_neg, hG0]
    exact le_trans (le_of_eq hlhs) hle
  · have hle := le_csSup (bddAbove_conjugateGStar_image γ α β hα hK Uh
      (-(t • primalValue uMax.1))) ⟨-uMax, hnegMax, rfl⟩
    rw [← conjugateGStar_def] at hle
    dsimp only at hle
    have hlhs :
        t * ‖primalValue uMax.1‖ ^ 2 + conjugateGStar γ α β K Uh 0 =
          inner ℝ (primalValue (-uMax).1) (-(t • primalValue uMax.1)) -
            primalG α β K (-uMax).1 := by
      rw [coe_neg_uh uMax, primalValue_neg, primalG_neg, inner_neg_neg_gen,
        real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_add_neg, hG0]
    exact le_trans (le_of_eq hlhs) hle

private theorem dualJStar_midpoint_lt_of_uMax {Omega : Opens Euclidean3} {γ α β K : ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh]
    (hpos : HasPosDefQuadF γ K Uh) {uMax : Uh} (huMax : uMax ∈ stabilitySetAPlusSub γ α β Uh)
    (hw_ne : primalValue uMax.1 ≠ 0)
    (hatt : conjugateGStar γ α β K Uh 0 =
      inner ℝ (primalValue uMax.1) 0 - primalG α β K uMax.1) :
    ∃ v1Star : DualSpace Omega, v1Star ≠ 0 ∧
      ∀ g : DualSpace Omega,
        (1 / 2 : ℝ) * dualJStar γ α β K g Uh v1Star +
          (1 / 2 : ℝ) * dualJStar γ α β K g Uh (-v1Star) <
            dualJStar γ α β K g Uh 0 := by
  let w : DualSpace Omega := primalValue uMax.1
  let C : ℝ := quadFBilin γ K (quadFResolvent hpos w).1 (quadFResolvent hpos w).1
  let t : ℝ := ‖w‖ ^ 2 / (|C| + 1)
  have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
  have ht_pos : 0 < t := div_pos hw_sq (by positivity)
  refine ⟨t • w, smul_ne_zero ht_pos.ne' hw_ne, fun g ↦ ?_⟩
  rw [dualJStar_def, dualJStar_def, dualJStar_def]
  have hf := conjugateFStar_midpoint_sub hpos g w t
  have hg := conjugateGStar_smul_ge hα hK huMax hatt t
  exact dualJStar_midpoint_lt_arith hf hg.1 hg.2 hw_sq rfl

private theorem not_convexOn_of_midpoint_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} {v : E}
    (hlt : (1 / 2 : ℝ) * F v + (1 / 2 : ℝ) * F (-v) < F 0) :
    ¬ ConvexOn ℝ Set.univ F := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ v) (Set.mem_univ (-v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [vec_midpoint_neg_zero v] at hineq
  simp only [smul_eq_mul] at hineq
  exact not_le_of_gt hlt hineq

private theorem exists_span_singleton_subspace {Omega : Opens Euclidean3}
    (u0 : PrimalSpace Omega) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (e0 : Uh),
      FiniteDimensional ℝ Uh ∧ e0.1 = u0 ∧ ∀ φ : Uh, ∃ c : ℝ, φ = c • e0 := by
  refine ⟨Submodule.span ℝ {u0}, ⟨u0, Submodule.subset_span (Set.mem_singleton u0)⟩,
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u0), rfl, ?_⟩
  exact span_singleton_decomp _ rfl

private theorem exists_one_bump_params {a b c4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4) :
    ∃ β K M : ℝ,
      0 < β ∧ 0 < K ∧ 2 * 1 * β < K ∧ 0 < K * b - 1 * a ∧
      1 * a - 2 * 1 * β * b = -a - 2 * b ∧
      0 < M ∧ 0 ≤ 1 * a + 6 * 1 * M ^ 2 * c4 - 2 * 1 * β * b :=
  ⟨_, _, _, one_bump_params_arith ha hb hc4⟩

private theorem one_bump_stability_nonempty {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 : Uh)
    (hspan : ∀ φ : Uh, ∃ c : ℝ, φ = c • e0) {γ α β a b c4 M : ℝ}
    (ha_eq : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb_eq : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc4_eq : ∫ x, (primalValue e0.1 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hM_stab : 0 ≤ γ * a + 6 * α * M ^ 2 * c4 - 2 * α * β * b) :
    (stabilitySetAPlusSub γ α β Uh).Nonempty := by
  refine ⟨M • e0, ?_⟩
  rw [mem_stabilitySetAPlusSub_iff]
  intro φ
  obtain ⟨c, rfl⟩ := hspan φ
  rw [coe_smul_uh M e0, coe_smul_uh c e0,
    secondVarJ_smul_bump hOmega γ α β a b c4 e0.1 ha_eq hb_eq hc4_eq M c]
  exact mul_nonneg (sq_nonneg c) hM_stab

private theorem one_bump_zero_not_mem {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 : Uh) {γ α β a b : ℝ}
    (ha_eq : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb_eq : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hneg : ¬ (0 ≤ γ * a - 2 * α * β * b)) :
    (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh := fun h0_A ↦ by
  have hle := (mem_stabilitySetAPlusSub_iff.mp h0_A) e0
  rw [coe_zero_uh, secondVarJ_zero_left, ha_eq, hb_eq] at hle
  exact hneg hle

private theorem exists_dualJStar_midpoint_lt_of_uh {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    [FiniteDimensional ℝ Uh] {γ α β K : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hK : 0 < K)
    (hposF : HasPosDefQuadF γ K Uh) (hAne : (stabilitySetAPlusSub γ α β Uh).Nonempty)
    (hnot0 : (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh) :
    ∃ v1Star : DualSpace Omega, v1Star ≠ 0 ∧
      ∀ g : DualSpace Omega,
        (1 / 2 : ℝ) * dualJStar γ α β K g Uh v1Star +
          (1 / 2 : ℝ) * dualJStar γ α β K g Uh (-v1Star) <
            dualJStar γ α β K g Uh 0 := by
  obtain ⟨uMax, huMax, hatt⟩ := exists_isMax_conjugateGStar hReg.isBounded hγ
    hα hK hposF hAne (0 : DualSpace Omega)
  have huMax_ne : uMax ≠ 0 := fun h0 ↦ hnot0 (h0 ▸ huMax)
  have hw_ne : primalValue uMax.1 ≠ 0 :=
    fun h0 ↦ huMax_ne (eq_zero_of_primalValue_eq_zero hγ hposF h0)
  exact dualJStar_midpoint_lt_of_uMax hα hK hposF huMax hw_ne hatt

private theorem not_convexOn_dualJStar_of_midpoint {Omega : Opens Euclidean3}
    {γ α β K : ℝ} {g : DualSpace Omega} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (v1Star : DualSpace Omega)
    (hlt : (1 / 2 : ℝ) * dualJStar γ α β K g Uh v1Star +
      (1 / 2 : ℝ) * dualJStar γ α β K g Uh (-v1Star) < dualJStar γ α β K g Uh 0) :
    ¬ ConvexOn ℝ Set.univ (dualJStar γ α β K g Uh) :=
  not_convexOn_of_midpoint_lt hlt

private theorem not_convexOn_dualJStar_of_bump {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u0 : PrimalSpace Omega) {a b c4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4)
    (ha_eq : ∫ x, ‖primalGradient u0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb_eq : ∫ x, (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc4_eq : ∫ x, (primalValue u0 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hf_ne : primalValue u0 ≠ 0) :
    ∃ (γ α β K : ℝ) (Uh : Submodule ℝ (PrimalSpace Omega)) (f v1Star : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      (stabilitySetAPlusSub γ α β Uh).Nonempty ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      f ≠ 0 ∧ v1Star ≠ 0 ∧
      (1 / 2 : ℝ) * dualJStar γ α β K f Uh v1Star +
        (1 / 2 : ℝ) * dualJStar γ α β K f Uh (-v1Star) <
          dualJStar γ α β K f Uh 0 ∧
      ∀ g : DualSpace Omega, ¬ ConvexOn ℝ Set.univ (dualJStar γ α β K g Uh) := by
  obtain ⟨Uh, e0, hfin, he0, hspan⟩ := exists_span_singleton_subspace u0
  obtain ⟨β, K, M, hβ, hK, h2βK, hKb, hneg, _, hM_stab⟩ := exists_one_bump_params ha hb hc4
  have ha_e0 : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a := by
    rw [he0, ha_eq]
  have hb_e0 : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b := by
    rw [he0, hb_eq]
  have hc4_e0 : ∫ x, (primalValue e0.1 x) ^ 4 ∂(domainMeasure Omega) = c4 := by
    rw [he0, hc4_eq]
  have hposF : HasPosDefQuadF 1 K Uh := hasPosDefQuadF_of_one_bump e0 hspan hKb ha_e0 hb_e0
  have hAne : (stabilitySetAPlusSub (1 : ℝ) 1 β Uh).Nonempty :=
    one_bump_stability_nonempty hReg.isBounded e0 hspan ha_e0 hb_e0 hc4_e0 hM_stab
  have hneg_not : ¬ (0 ≤ 1 * a - 2 * 1 * β * b) := by
    rw [hneg]
    exact not_nonneg_neg_sum ha hb
  have hnot0 : (0 : Uh) ∉ stabilitySetAPlusSub (1 : ℝ) 1 β Uh :=
    one_bump_zero_not_mem e0 ha_e0 hb_e0 hneg_not
  obtain ⟨v1Star, hv1_ne, hmid⟩ := @exists_dualJStar_midpoint_lt_of_uh Omega hReg Uh hfin
    1 1 β K zero_le_one zero_le_one hK hposF hAne hnot0
  refine ⟨1, 1, β, K, Uh, primalValue u0, v1Star, hReg, hfin, zero_lt_one, zero_lt_one,
    hβ, hK, h2βK, hposF, hAne, hnot0, hf_ne, hv1_ne, hmid (primalValue u0), ?_⟩
  intro g
  exact not_convexOn_dualJStar_of_midpoint v1Star (hmid g)

/-! ### Main Section 1 Dual Non-Convexity Refutation -/

/-- Refutation of unconditioned dual convexity when $0 \notin A_h^+$:
on $\Omega = B(0, 1) \subset \mathbb{R}^3$ with a one-dimensional radial bump subspace
$U_h = \mathrm{span}\{u_0\} \subset W_0^{1,2}(\Omega)$, all standing hypotheses hold
($\gamma, \alpha, \beta, K > 0$, $2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$,
$A_h^+$ nonempty, and $f \ne 0$), yet $0 \notin A_h^+$ and there exists $v_1^* \ne 0$
satisfying $\frac{1}{2}J^*(v_1^*) + \frac{1}{2}J^*(-v_1^*) < J^*(0)$, so $J^*$ is not convex
on $L^2(\Omega)$ for any forcing $g \in L^2(\Omega)$. -/
theorem errata_not_convexOn_dualJStar_without_zero_mem :
    let Omega := ballDomain 0 1
    ∃ (γ α β K : ℝ) (Uh : Submodule ℝ (PrimalSpace Omega)) (f v1Star : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      (stabilitySetAPlusSub γ α β Uh).Nonempty ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      f ≠ 0 ∧ v1Star ≠ 0 ∧
      (1 / 2 : ℝ) * dualJStar γ α β K f Uh v1Star +
        (1 / 2 : ℝ) * dualJStar γ α β K f Uh (-v1Star) <
          dualJStar γ α β K f Uh 0 ∧
      ∀ g : DualSpace Omega, ¬ ConvexOn ℝ Set.univ (dualJStar γ α β K g Uh) := by
  obtain ⟨u, _, a, b, c4, ha, hb, hc4, _, ha_eq, hb_eq, hc4_eq, _, _, _, _, _, _, hval_ne⟩ :=
    exists_four_disjoint_congruent_bumps_ballDomain
  exact not_convexOn_dualJStar_of_bump (isRegularDomain_ballDomain 0 zero_lt_one) (u 0)
    ha hb hc4 (ha_eq 0) (hb_eq 0) (hc4_eq 0) (hval_ne 0)

end Papers.arxiv_2110_00994
