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

public import Papers.arxiv_2110_00994.DualConvexity
public import Papers.arxiv_2110_00994.RadialBump

/-!
# Formalization Notes: Origin Stability, Non-Convexity, and Second-Variation Sign (`v2`)

This module proves genuine-carrier counterexamples and refutations for Section 1 and Section 2 of
Fabio Silva Botelho, *"A convex dual formulation for a large class of non-convex models in
variational optimization"* (`arXiv:2110.00994v2`):

1. **Failure of $0 \in A_h^+$ unconditionally (`exists_beta_not_zero_mem_stabilitySetAPlusSub`)**:
   on any nontrivial subspace $U_h \subseteq W_0^{1,2}(\Omega)$, choosing $\beta > 0$ sufficiently
   large forces $0 \notin A_h^+$.
2. **Non-convexity of $E_h^+$ without $0 \in A_h^+$ (`main.tex`, line 224)**:
   `Papers.arxiv_2110_00994.errata_not_convex_admissibleEPlusSub_without_zero_mem` constructs an
   explicit two-bump finite-dimensional subspace $U_h \subset W_0^{1,2}(B(0, 1))$ satisfying all
   standing Section 1 hypotheses with $2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$, and
   $f \ne 0$, where $0 \notin A_h^+$ and $E_h^+ = A_h^+ \cap C_h^+$ fails to be convex.
3. **Non-convexity of $J$ without $0 \in A_h^+$**:
   `Papers.arxiv_2110_00994.errata_not_convexOn_primalJ_without_zero_mem` exhibits an explicit
   midpoint violation $\frac{1}{2}J(t e_0) + \frac{1}{2}J(-t e_0) < J(0)$ with $f \ne 0$.
4. **Sign failure of $\delta^2 J(\hat{u}) - 6\alpha\hat{\lambda}^2 \ge 0$ (`main.tex`, lines 169
   and 176)**:
   `Papers.arxiv_2110_00994.errata_secondVarJ_sub_hessian_mul_neg` constructs a 1D subspace
   $U_h \subset W_0^{1,2}(B(0, 1))$ with $2\alpha\beta < K$ and $\gamma\nabla^2 + K > \mathbf{0}$,
   boundary stability point $\hat{u} = 0 \in A_h^+ \setminus (A_h^+)^0$, and nontrivial multiplier
   $\hat{\lambda} \ne 0$ satisfying all $G_2$ stationarity equations (`main.tex`, lines 108--149),
   $\delta^2 J(\hat{u})[\hat{\lambda}] = 0$, and positive pointwise denominator, yet
   $\delta^2 J(\hat{u})[\hat{\lambda}] - 6\alpha\int_\Omega \hat{\lambda}^4\,dx < 0$.
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Private Pure-Real and Vector-Space Helpers -/

private theorem vec_midpoint_add_cancel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℝ) (e0 e1 : V) :
    (1 / 2 : ℝ) • (M • e0 + M • e1) + (1 / 2 : ℝ) • ((-M) • e0 + M • e1) = M • e1 := by
  module

private theorem vec_smul_midpoint_symm_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : ℝ) (v : V) :
    (1 / 2 : ℝ) • (t • v) + (1 / 2 : ℝ) • ((-t) • v) = 0 := by
  module

private theorem vec_zero_smul_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : ℝ) (e0 e1 : V) :
    (0 : ℝ) • e0 + M • e1 = M • e1 := by
  module

private theorem vec_one_smul_add_zero_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e0 e1 : V) :
    (1 : ℝ) • e0 + (0 : ℝ) • e1 = e0 := by
  module

private theorem span_pair_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u0 u1 : V} (e0 e1 : Submodule.span ℝ ({u0, u1} : Set V))
    (he0 : e0.1 = u0) (he1 : e1.1 = u1) (φ : Submodule.span ℝ ({u0, u1} : Set V)) :
    ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1 := by
  obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp φ.2
  refine ⟨c0, c1, Subtype.ext ?_⟩
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, he0, he1]
  exact hc.symm

private theorem coe_linearComb_uh {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 e1 : Uh) (c0 c1 : ℝ) :
    (c0 • e0 + c1 • e1 : Uh).1 = c0 • e0.1 + c1 • e1.1 := by
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul]

private theorem integrable_primalValue_pow_two {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) :
    Integrable (fun x ↦ (primalValue u x) ^ 2) (domainMeasure Omega) :=
  (Lp.memLp (primalValue u)).integrable_sq

private theorem integrable_primalValue_pow_four {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    Integrable (fun x ↦ (primalValue u x) ^ 4) (domainMeasure Omega) :=
  ((memLp_primalValue_sq_two hOmega u).integrable_sq).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

private theorem secondVarJ_zero_left_arith (γ α β g v : ℝ) :
    γ * g + (-2 * α * β) * v = γ * g - 2 * α * β * v := by
  ring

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
    ring
  rw [hcongr]
  exact secondVarJ_zero_left_arith γ α β _ _

private theorem zero_not_mem_stabilitySetAPlusSub_arith {γ α a b : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 < b) :
    let β := γ * a / (2 * α * b) + 1
    0 < β ∧ γ * a - 2 * α * β * b < 0 := by
  intro β
  have hden : 0 < 2 * α * b := by positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hval : γ * a - 2 * α * β * b = -(2 * α * b) := by
    dsimp [β]
    field_simp [hden.ne']
    ring
  exact ⟨hβ, by linarith⟩

/-! ### Part 1: Failure of $0 \in A_h^+$ for Large $\beta$ -/

/-- On any open domain $\Omega \subset \mathbb{R}^3$ and any subspace
$U_h \subseteq W_0^{1,2}(\Omega)$ containing a function with nonzero $L^2(\Omega)$ value, for
all $\gamma \ge 0$ and $\alpha > 0$ there exists $\beta > 0$ such that $0 \notin A_h^+$. -/
theorem exists_beta_not_zero_mem_stabilitySetAPlusSub {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (hw : ∃ w : Uh, primalValue w.1 ≠ 0)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh := by
  rcases hw with ⟨w, hw_ne⟩
  have ha_nn : 0 ≤ ∫ x, ‖primalGradient w.1 x‖ ^ 2 ∂(domainMeasure Omega) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hb_pos : 0 < ∫ x, (primalValue w.1 x) ^ 2 ∂(domainMeasure Omega) := by
    rw [integral_primalValue_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)
  obtain ⟨hβ, hneg⟩ := zero_not_mem_stabilitySetAPlusSub_arith hγ hα ha_nn hb_pos
  refine ⟨_, hβ, fun h0_A ↦ ?_⟩
  have h0 := (mem_stabilitySetAPlusSub_iff.mp h0_A) w
  rw [ZeroMemClass.coe_zero, secondVarJ_zero_left] at h0
  linarith

/-! ### Part 2: Two-Bump Subspace Setup and Non-Convexity of $E_h^+$ and $J$ -/

private theorem quadFBilin_linearComb_arith (γ K a b c0 c1 : ℝ) :
    c0 * (c0 * (K * b - γ * a) + c1 * 0) + c1 * (c0 * 0 + c1 * (K * b - γ * a)) =
      (K * b - γ * a) * (c0 ^ 2 + c1 ^ 2) := by
  ring

private theorem quadFBilin_bump_linearComb {Omega : Opens Euclidean3} (γ K a b : ℝ)
    {e0 e1 : PrimalSpace Omega}
    (ha0 : ∫ x, ‖primalGradient e0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (ha1 : ∫ x, ‖primalGradient e1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb0 : ∫ x, (primalValue e0 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hb1 : ∫ x, (primalValue e1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hiv : inner ℝ (primalValue e0) (primalValue e1) = 0)
    (hig : inner ℝ (primalGradient e0) (primalGradient e1) = 0) (c0 c1 : ℝ) :
    quadFBilin γ K (c0 • e0 + c1 • e1) (c0 • e0 + c1 • e1) =
      (K * b - γ * a) * (c0 ^ 2 + c1 ^ 2) := by
  have h00 : quadFBilin γ K e0 e0 = K * b - γ * a := by
    rw [quadFBilin_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← integral_primalValue_sq, ← integral_norm_primalGradient_sq, hb0, ha0]
  have h11 : quadFBilin γ K e1 e1 = K * b - γ * a := by
    rw [quadFBilin_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← integral_primalValue_sq, ← integral_norm_primalGradient_sq, hb1, ha1]
  have h01 : quadFBilin γ K e0 e1 = 0 := by
    rw [quadFBilin_def, hiv, hig, mul_zero, mul_zero, sub_zero]
  simp only [quadFBilin_add_left, quadFBilin_add_right, quadFBilin_smul_left,
    quadFBilin_smul_right]
  rw [quadFBilin_symm γ K e1 e0, h00, h11, h01]
  exact quadFBilin_linearComb_arith γ K a b c0 c1

private theorem gradient_norm_sq_linearComb_arith (c0 c1 a : ℝ) :
    |c0| ^ 2 * a + 2 * (c0 * (c1 * 0)) + |c1| ^ 2 * a = (c0 ^ 2 + c1 ^ 2) * a := by
  rw [sq_abs, sq_abs]
  ring

private theorem disjoint_secondVarJ_integrand_eq (α β d0 d1 c0 c1 v0 v1 : ℝ)
    (hdisj : v0 = 0 ∨ v1 = 0) :
    (6 * α * (d0 * v0 + d1 * v1) ^ 2 - 2 * α * β) * (c0 * v0 + c1 * v1) ^ 2 =
      (6 * α * d0 ^ 2 * c0 ^ 2 * v0 ^ 4 - 2 * α * β * c0 ^ 2 * v0 ^ 2) +
        (6 * α * d1 ^ 2 * c1 ^ 2 * v1 ^ 4 - 2 * α * β * c1 ^ 2 * v1 ^ 2) := by
  rcases hdisj with h0 | h1
  · rw [h0]; ring
  · rw [h1]; ring

private theorem secondVarJ_linearComb_arith (γ α β a b c4 d0 d1 c0 c1 : ℝ) :
    γ * ((c0 ^ 2 + c1 ^ 2) * a) +
      ((6 * α * d0 ^ 2 * c0 ^ 2 * c4 - 2 * α * β * c0 ^ 2 * b) +
        (6 * α * d1 ^ 2 * c1 ^ 2 * c4 - 2 * α * β * c1 ^ 2 * b)) =
      c0 ^ 2 * (γ * a + 6 * α * d0 ^ 2 * c4 - 2 * α * β * b) +
        c1 ^ 2 * (γ * a + 6 * α * d1 ^ 2 * c4 - 2 * α * β * b) := by
  ring

private theorem secondVarJ_bump_linearComb {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (γ α β a b c4 : ℝ)
    {e0 e1 : PrimalSpace Omega}
    (hdisj : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0 x = 0 ∨ primalValue e1 x = 0)
    (ha0 : ∫ x, ‖primalGradient e0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (ha1 : ∫ x, ‖primalGradient e1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb0 : ∫ x, (primalValue e0 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hb1 : ∫ x, (primalValue e1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc0 : ∫ x, (primalValue e0 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hc1 : ∫ x, (primalValue e1 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hig : inner ℝ (primalGradient e0) (primalGradient e1) = 0)
    (d0 d1 c0 c1 : ℝ) :
    secondVarJ γ α β (d0 • e0 + d1 • e1) (c0 • e0 + c1 • e1) =
      c0 ^ 2 * (γ * a + 6 * α * d0 ^ 2 * c4 - 2 * α * β * b) +
        c1 ^ 2 * (γ * a + 6 * α * d1 ^ 2 * c4 - 2 * α * β * b) := by
  have hgrad : ∫ x, ‖primalGradient (c0 • e0 + c1 • e1) x‖ ^ 2 ∂(domainMeasure Omega) =
      (c0 ^ 2 + c1 ^ 2) * a := by
    rw [integral_norm_primalGradient_sq, primalGradient_add, primalGradient_smul,
      primalGradient_smul, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, inner_smul_left, inner_smul_right, hig,
      ← integral_norm_primalGradient_sq e0, ← integral_norm_primalGradient_sq e1, ha0, ha1]
    exact gradient_norm_sq_linearComb_arith c0 c1 a
  have h0_4 := (integrable_primalValue_pow_four hOmega e0).const_mul (6 * α * d0 ^ 2 * c0 ^ 2)
  have h0_2 := (integrable_primalValue_pow_two e0).const_mul (2 * α * β * c0 ^ 2)
  have h1_4 := (integrable_primalValue_pow_four hOmega e1).const_mul (6 * α * d1 ^ 2 * c1 ^ 2)
  have h1_2 := (integrable_primalValue_pow_two e1).const_mul (2 * α * β * c1 ^ 2)
  have hcongr :
      ∫ x, (6 * α * (primalValue (d0 • e0 + d1 • e1) x) ^ 2 - 2 * α * β) *
          (primalValue (c0 • e0 + c1 • e1) x) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, (6 * α * d0 ^ 2 * c0 ^ 2 * (primalValue e0 x) ^ 4 -
            2 * α * β * c0 ^ 2 * (primalValue e0 x) ^ 2) +
          (6 * α * d1 ^ 2 * c1 ^ 2 * (primalValue e1 x) ^ 4 -
            2 * α * β * c1 ^ 2 * (primalValue e1 x) ^ 2) ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (d0 • primalValue e0) (d1 • primalValue e1),
      Lp.coeFn_add (c0 • primalValue e0) (c1 • primalValue e1),
      Lp.coeFn_smul d0 (primalValue e0), Lp.coeFn_smul d1 (primalValue e1),
      Lp.coeFn_smul c0 (primalValue e0), Lp.coeFn_smul c1 (primalValue e1), hdisj]
      with x had hbc hd0 hd1 hc0' hc1' hdisjx
    rw [primalValue_add, primalValue_add, primalValue_smul, primalValue_smul,
      primalValue_smul, primalValue_smul, had, Pi.add_apply, hbc, Pi.add_apply,
      hd0, Pi.smul_apply, smul_eq_mul, hd1, Pi.smul_apply, smul_eq_mul,
      hc0', Pi.smul_apply, smul_eq_mul, hc1', Pi.smul_apply, smul_eq_mul]
    exact disjoint_secondVarJ_integrand_eq α β d0 d1 c0 c1
      (primalValue e0 x) (primalValue e1 x) hdisjx
  have hA := integral_add (h0_4.sub h0_2) (h1_4.sub h1_2)
  have hB := integral_sub h0_4 h0_2
  have hC := integral_sub h1_4 h1_2
  simp only [Pi.sub_apply, integral_const_mul] at hA hB hC
  have hpot :
      ∫ x, (6 * α * (primalValue (d0 • e0 + d1 • e1) x) ^ 2 - 2 * α * β) *
          (primalValue (c0 • e0 + c1 • e1) x) ^ 2 ∂(domainMeasure Omega) =
        (6 * α * d0 ^ 2 * c0 ^ 2 * c4 - 2 * α * β * c0 ^ 2 * b) +
          (6 * α * d1 ^ 2 * c1 ^ 2 * c4 - 2 * α * β * c1 ^ 2 * b) := by
    rw [hcongr, hA, hB, hC, hc0, hb0, hc1, hb1]
  rw [secondVarJ_def, hgrad, hpot]
  exact secondVarJ_linearComb_arith γ α β a b c4 d0 d1 c0 c1

private theorem bump_params_arith {a b c4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4) :
    let β := a / b + 1
    let K := max (a / b) (2 * β) + 1
    let M := max 1 (β * b / (3 * c4))
    0 < β ∧ 0 < K ∧ 2 * 1 * β < K ∧ 0 < K * b - 1 * a ∧
      1 * a - 2 * 1 * β * b = -a - 2 * b ∧
      0 < M ∧ 0 ≤ 1 * a + 6 * 1 * M ^ 2 * c4 - 2 * 1 * β * b := by
  intro β K M
  have hβ : 0 < β := by dsimp [β]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have h2βK : 2 * 1 * β < K := by
    dsimp [K]
    linarith [le_max_right (a / b) (2 * β)]
  have haK : a / b < K := by
    dsimp [K]
    linarith [le_max_left (a / b) (2 * β)]
  have hKb : 0 < K * b - 1 * a := by
    have hmul : (a / b) * b < K * b := mul_lt_mul_of_pos_right haK hb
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

private theorem linearComb_mem_admissibleCPlus {Omega : Opens Euclidean3}
    {e0 e1 : PrimalSpace Omega}
    (hdisj : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0 x = 0 ∨ primalValue e1 x = 0)
    (d0 : ℝ) {d1 : ℝ} (hd1 : 0 ≤ d1) :
    d0 • e0 + d1 • e1 ∈ admissibleCPlus (primalValue e1) := by
  rw [mem_admissibleCPlus_iff]
  filter_upwards [Lp.coeFn_add (d0 • primalValue e0) (d1 • primalValue e1),
    Lp.coeFn_smul d0 (primalValue e0), Lp.coeFn_smul d1 (primalValue e1), hdisj]
    with x had hd0x hd1x hdisjx
  rw [primalValue_add, primalValue_smul, primalValue_smul, had, Pi.add_apply,
    hd0x, Pi.smul_apply, smul_eq_mul, hd1x, Pi.smul_apply, smul_eq_mul]
  rcases hdisjx with h0 | h1
  · rw [h0, mul_zero, zero_add]
    have heq : d1 * primalValue e1 x * primalValue e1 x = d1 * (primalValue e1 x) ^ 2 := by ring
    rw [heq]
    exact mul_nonneg hd1 (sq_nonneg _)
  · rw [h1, mul_zero]

private theorem hasPosDefQuadF_of_two_bumps {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 e1 : Uh)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1)
    {γ K a b : ℝ} (hpos_coeff : 0 < K * b - γ * a)
    (ha0 : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (ha1 : ∫ x, ‖primalGradient e1.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb0 : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hb1 : ∫ x, (primalValue e1.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hiv : inner ℝ (primalValue e0.1) (primalValue e1.1) = 0)
    (hig : inner ℝ (primalGradient e0.1) (primalGradient e1.1) = 0) :
    HasPosDefQuadF γ K Uh := by
  rw [hasPosDefQuadF_iff]
  intro φ hφ
  obtain ⟨c0, c1, rfl⟩ := hspan φ
  have hnot0 : 0 < c0 ^ 2 + c1 ^ 2 := by
    by_contra hle
    have h00 : c0 ^ 2 + c1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hc0 : c0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c1])
    have hc1 : c1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c0])
    apply hφ
    rw [hc0, hc1, zero_smul, zero_smul, add_zero]
  rw [coe_linearComb_uh e0 e1 c0 c1,
    quadFBilin_bump_linearComb γ K a b ha0 ha1 hb0 hb1 hiv hig c0 c1]
  exact mul_pos hpos_coeff hnot0

private theorem not_nonneg_neg_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ (0 ≤ -a - 2 * b) := by
  linarith

private theorem linearComb_mem_admissibleEPlusSub {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 e1 : Uh)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1)
    {γ α β a b c4 d0 d1 : ℝ}
    (hdisj : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0.1 x = 0 ∨ primalValue e1.1 x = 0)
    (ha0 : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (ha1 : ∫ x, ‖primalGradient e1.1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb0 : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hb1 : ∫ x, (primalValue e1.1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc0 : ∫ x, (primalValue e0.1 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hc1 : ∫ x, (primalValue e1.1 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hig : inner ℝ (primalGradient e0.1) (primalGradient e1.1) = 0)
    (hd0_stab : 0 ≤ γ * a + 6 * α * d0 ^ 2 * c4 - 2 * α * β * b)
    (hd1_stab : 0 ≤ γ * a + 6 * α * d1 ^ 2 * c4 - 2 * α * β * b)
    (hd1_nn : 0 ≤ d1) :
    (d0 • e0 + d1 • e1 : Uh) ∈ admissibleEPlusSub γ α β (primalValue e1.1) Uh := by
  rw [mem_admissibleEPlusSub_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_stabilitySetAPlusSub_iff]
    intro φ
    obtain ⟨c0, c1, rfl⟩ := hspan φ
    rw [coe_linearComb_uh e0 e1 d0 d1, coe_linearComb_uh e0 e1 c0 c1,
      secondVarJ_bump_linearComb hOmega γ α β a b c4 hdisj ha0 ha1 hb0 hb1 hc0 hc1 hig
        d0 d1 c0 c1]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hd0_stab) (mul_nonneg (sq_nonneg _) hd1_stab)
  · rw [mem_admissibleCPlusSub_iff, coe_linearComb_uh e0 e1 d0 d1]
    exact linearComb_mem_admissibleCPlus hdisj d0 hd1_nn

private theorem mid_secondVarJ_neg_arith {a b c4 M β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hneg : 1 * a - 2 * 1 * β * b = -a - 2 * b) :
    ¬ (0 ≤ 1 ^ 2 * (1 * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) +
      0 ^ 2 * (1 * a + 6 * 1 * M ^ 2 * c4 - 2 * 1 * β * b)) := by
  linarith

private structure FourBumpProps {Omega : Opens Euclidean3} (u : Fin 4 → PrimalSpace Omega)
    (a b c4 : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc4 : 0 < c4
  ha_eq : ∀ i, ∫ x, ‖primalGradient (u i) x‖ ^ 2 ∂(domainMeasure Omega) = a
  hb_eq : ∀ i, ∫ x, (primalValue (u i) x) ^ 2 ∂(domainMeasure Omega) = b
  hc4_eq : ∀ i, ∫ x, (primalValue (u i) x) ^ 4 ∂(domainMeasure Omega) = c4
  hdisj : ∀ i j, i ≠ j → ∀ᵐ x ∂(domainMeasure Omega),
    primalValue (u i) x = 0 ∨ primalValue (u j) x = 0
  hiv : ∀ i j, i ≠ j → inner ℝ (primalValue (u i)) (primalValue (u j)) = 0
  hig : ∀ i j, i ≠ j → inner ℝ (primalGradient (u i)) (primalGradient (u j)) = 0
  hu_ne : ∀ i, u i ≠ 0
  hval_ne : ∀ i, primalValue (u i) ≠ 0

private theorem exists_four_bump_props :
    ∃ (u : Fin 4 → PrimalSpace (ballDomain 0 1)) (a b c4 : ℝ), FourBumpProps u a b c4 := by
  obtain ⟨u, _, a, b, c4, ha, hb, hc4, _, ha_eq, hb_eq, hc4_eq, hdisj, _, hiv, hig, _,
    hu_ne, hval_ne⟩ := exists_four_disjoint_congruent_bumps_ballDomain
  exact ⟨u, a, b, c4, ⟨ha, hb, hc4, ha_eq, hb_eq, hc4_eq, hdisj, hiv, hig, hu_ne, hval_ne⟩⟩

private structure SpanPairProps {Omega : Opens Euclidean3} (u0 u1 : PrimalSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (e0 e1 : Uh) : Prop where
  fin : FiniteDimensional ℝ Uh
  coe0 : e0.1 = u0
  coe1 : e1.1 = u1
  ne0 : e0 ≠ 0
  span : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1

private theorem exists_span_pair_subspace {Omega : Opens Euclidean3} (u0 u1 : PrimalSpace Omega)
    (hu0_ne : u0 ≠ 0) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (e0 e1 : Uh),
      SpanPairProps u0 u1 Uh e0 e1 := by
  refine ⟨Submodule.span ℝ {u0, u1},
    ⟨u0, Submodule.subset_span (Set.mem_insert u0 {u1})⟩,
    ⟨u1, Submodule.subset_span (Set.mem_insert_of_mem u0 (Set.mem_singleton _))⟩,
    ⟨FiniteDimensional.span_of_finite ℝ (Set.Finite.insert u0 (Set.finite_singleton u1)),
      rfl, rfl, fun h ↦ hu0_ne (congrArg Subtype.val h), span_pair_decomp _ _ rfl rfl⟩⟩

private structure BumpRateBounds (a b c4 β K M t : ℝ) : Prop where
  hβ : 0 < β
  hK : 0 < K
  h2βK : 2 * 1 * β < K
  hKb : 0 < K * b - 1 * a
  hneg : 1 * a - 2 * 1 * β * b = -a - 2 * b
  hM_pos : 0 < M
  hM_stab : 0 ≤ 1 * a + 6 * 1 * M ^ 2 * c4 - 2 * 1 * β * b
  ht_pos : 0 < t
  ht_le1 : t ≤ 1
  ht_le_d : t ≤ (a + 2 * b) / (2 * c4)

private theorem exists_bump_rate_bounds {a b c4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4) :
    ∃ β K M t : ℝ, BumpRateBounds a b c4 β K M t := by
  obtain ⟨hβ, hK, h2βK, hKb, hneg, hM_pos, hM_stab⟩ := bump_params_arith ha hb hc4
  have hd : 0 < a + 2 * b := by linarith
  have ht_pos : 0 < min 1 ((a + 2 * b) / (2 * c4)) :=
    lt_min zero_lt_one (div_pos hd (by positivity))
  exact ⟨_, _, _, min 1 ((a + 2 * b) / (2 * c4)),
    ⟨hβ, hK, h2βK, hKb, hneg, hM_pos, hM_stab, ht_pos, min_le_left _ _, min_le_right _ _⟩⟩

private structure BumpIntegralProps {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (e0 e1 : Uh) (a b c4 : ℝ) : Prop where
  ha0 : ∫ x, ‖primalGradient e0.1 x‖ ^ 2 ∂(domainMeasure Omega) = a
  ha1 : ∫ x, ‖primalGradient e1.1 x‖ ^ 2 ∂(domainMeasure Omega) = a
  hb0 : ∫ x, (primalValue e0.1 x) ^ 2 ∂(domainMeasure Omega) = b
  hb1 : ∫ x, (primalValue e1.1 x) ^ 2 ∂(domainMeasure Omega) = b
  hc0 : ∫ x, (primalValue e0.1 x) ^ 4 ∂(domainMeasure Omega) = c4
  hc1 : ∫ x, (primalValue e1.1 x) ^ 4 ∂(domainMeasure Omega) = c4
  hdisj : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0.1 x = 0 ∨ primalValue e1.1 x = 0
  hiv : inner ℝ (primalValue e0.1) (primalValue e1.1) = 0
  hig : inner ℝ (primalGradient e0.1) (primalGradient e1.1) = 0
  hv1_ne : primalValue e1.1 ≠ 0

private theorem span_bump_integral_props {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : PrimalSpace Omega} {e0 e1 : Uh}
    (he0 : e0.1 = u0) (he1 : e1.1 = u1) {a b c4 : ℝ}
    (ha0 : ∫ x, ‖primalGradient u0 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (ha1 : ∫ x, ‖primalGradient u1 x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb0 : ∫ x, (primalValue u0 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hb1 : ∫ x, (primalValue u1 x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc0 : ∫ x, (primalValue u0 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hc1 : ∫ x, (primalValue u1 x) ^ 4 ∂(domainMeasure Omega) = c4)
    (hdisj : ∀ᵐ x ∂(domainMeasure Omega), primalValue u0 x = 0 ∨ primalValue u1 x = 0)
    (hiv : inner ℝ (primalValue u0) (primalValue u1) = 0)
    (hig : inner ℝ (primalGradient u0) (primalGradient u1) = 0)
    (hv1_ne : primalValue u1 ≠ 0) :
    BumpIntegralProps e0 e1 a b c4 := by
  rw [← he0] at ha0 hb0 hc0 hdisj hiv hig
  rw [← he1] at ha1 hb1 hc1 hdisj hiv hig hv1_ne
  exact ⟨ha0, ha1, hb0, hb1, hc0, hc1, hdisj, hiv, hig, hv1_ne⟩

private theorem not_convex_admissibleEPlusSub_of_params {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (hfin : FiniteDimensional ℝ Uh) (e0 e1 : Uh)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1)
    {a b c4 β K M t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : BumpRateBounds a b c4 β K M t) (hC : BumpIntegralProps e0 e1 a b c4) :
    ∃ (γ α β' K' : ℝ) (f : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β' ∧ 0 < K' ∧ 2 * α * β' < K' ∧
      HasPosDefQuadF γ K' Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β' Uh ∧
      ¬ Convex ℝ (admissibleEPlusSub γ α β' f Uh) := by
  have hposF : HasPosDefQuadF 1 K Uh :=
    hasPosDefQuadF_of_two_bumps e0 e1 hspan hP.hKb hC.ha0 hC.ha1 hC.hb0 hC.hb1 hC.hiv hC.hig
  have hnot0_A : (0 : Uh) ∉ stabilitySetAPlusSub 1 1 β Uh := fun h0_A ↦ by
    have hle := (mem_stabilitySetAPlusSub_iff.mp h0_A) e0
    have h0_coe : (0 : Uh).1 = (0 : PrimalSpace Omega) := rfl
    rw [h0_coe, secondVarJ_zero_left, hC.ha0, hC.hb0, hP.hneg] at hle
    exact not_nonneg_neg_sum ha hb hle
  have hnegM_stab : 0 ≤ 1 * a + 6 * 1 * (-M) ^ 2 * c4 - 2 * 1 * β * b := by
    rw [neg_sq]
    exact hP.hM_stab
  have huPlus : (M • e0 + M • e1 : Uh) ∈ admissibleEPlusSub 1 1 β (primalValue e1.1) Uh :=
    linearComb_mem_admissibleEPlusSub hReg.isBounded e0 e1 hspan hC.hdisj hC.ha0 hC.ha1 hC.hb0
      hC.hb1 hC.hc0 hC.hc1 hC.hig hP.hM_stab hP.hM_stab hP.hM_pos.le
  have huMinus : ((-M) • e0 + M • e1 : Uh) ∈ admissibleEPlusSub 1 1 β (primalValue e1.1) Uh :=
    linearComb_mem_admissibleEPlusSub hReg.isBounded e0 e1 hspan hC.hdisj hC.ha0 hC.ha1 hC.hb0
      hC.hb1 hC.hc0 hC.hc1 hC.hig hnegM_stab hP.hM_stab hP.hM_pos.le
  refine ⟨1, 1, β, K, primalValue e1.1, hReg, hfin, zero_lt_one, zero_lt_one, hP.hβ, hP.hK,
    hP.h2βK, hposF, hC.hv1_ne, hnot0_A, fun hconv ↦ ?_⟩
  have hmid_mem := hconv huPlus huMinus (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [vec_midpoint_add_cancel M e0 e1] at hmid_mem
  have hsec_nonneg :=
    (mem_stabilitySetAPlusSub_iff.mp (mem_admissibleEPlusSub_iff.mp hmid_mem).1) e0
  have hu_eq : (M • e1 : Uh).1 = (0 : ℝ) • e0.1 + M • e1.1 := by
    rw [SetLike.val_smul]
    exact (vec_zero_smul_add_smul M e0.1 e1.1).symm
  have hφ_eq : e0.1 = (1 : ℝ) • e0.1 + (0 : ℝ) • e1.1 :=
    (vec_one_smul_add_zero_smul e0.1 e1.1).symm
  rw [hφ_eq, hu_eq, secondVarJ_bump_linearComb hReg.isBounded 1 1 β a b c4 hC.hdisj hC.ha0
    hC.ha1 hC.hb0 hC.hb1 hC.hc0 hC.hc1 hC.hig 0 M 1 0] at hsec_nonneg
  exact mid_secondVarJ_neg_arith ha hb hP.hneg hsec_nonneg

private theorem pack_uh_eplus {Omega : Opens Euclidean3}
    (Uh : Submodule ℝ (PrimalSpace Omega))
    (h : ∃ (γ α β K : ℝ) (f : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      ¬ Convex ℝ (admissibleEPlusSub γ α β f Uh)) :
    ∃ (Uh' : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ) (f : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh' ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh' ∧
      f ≠ 0 ∧
      (0 : Uh') ∉ stabilitySetAPlusSub γ α β Uh' ∧
      ¬ Convex ℝ (admissibleEPlusSub γ α β f Uh') :=
  ⟨Uh, h⟩

/-- Refutation of `main.tex`, line 224 ("we may infer that $E^+$ is convex") when $0 \notin A_h^+$:
on the two-bump finite-dimensional subspace $U_h = \mathrm{span}\{e_0, e_1\} \subset
W_0^{1,2}(B(0, 1))$, all standing Section 1 hypotheses hold with $2\alpha\beta < K$,
$\gamma\nabla^2 + K > \mathbf{0}$, and $f = e_1 \ne 0$, yet $0 \notin A_h^+$ and $E_h^+$ is not
convex. -/
theorem errata_not_convex_admissibleEPlusSub_without_zero_mem :
    let Omega := ballDomain 0 1
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ) (f : DualSpace Omega),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      ¬ Convex ℝ (admissibleEPlusSub γ α β f Uh) := by
  have hReg : IsRegularDomain (ballDomain 0 1) := isRegularDomain_ballDomain 0 zero_lt_one
  obtain ⟨u, a, b, c4, hB⟩ := exists_four_bump_props
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  obtain ⟨Uh, e0, e1, hS⟩ := exists_span_pair_subspace (u 0) (u 1) (hB.hu_ne 0)
  obtain ⟨β, K, M, t, hP⟩ := exists_bump_rate_bounds hB.ha hB.hb hB.hc4
  have hC := span_bump_integral_props hS.coe0 hS.coe1 (hB.ha_eq 0) (hB.ha_eq 1) (hB.hb_eq 0)
    (hB.hb_eq 1) (hB.hc4_eq 0) (hB.hc4_eq 1) (hB.hdisj 0 1 h01) (hB.hiv 0 1 h01)
    (hB.hig 0 1 h01) (hB.hval_ne 1)
  exact pack_uh_eplus Uh
    (not_convex_admissibleEPlusSub_of_params hReg hS.fin e0 e1 hS.span hB.ha hB.hb hP hC)

private theorem primalJ_zero_cubic_term {Omega : Opens Euclidean3} (α : ℝ)
    (e0 : PrimalSpace Omega) :
    2 * α * ∫ x, primalValue (0 : PrimalSpace Omega) x * (primalValue e0 x) ^ 3
      ∂(domainMeasure Omega) = 0 := by
  have hint0 : ∫ x, primalValue (0 : PrimalSpace Omega) x * (primalValue e0 x) ^ 3
      ∂(domainMeasure Omega) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [primalValue_zero, hx, Pi.zero_apply, zero_mul]
  rw [hint0, mul_zero]

private theorem primalJ_smul_bump_eq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {Uh : Submodule ℝ (PrimalSpace Omega)} (γ α β : ℝ) (f : DualSpace Omega)
    (e0 : Uh) {sec0 c4 : ℝ}
    (hsec : secondVarJ γ α β 0 e0.1 = sec0)
    (hc4 : ∫ x, (primalValue e0.1 x) ^ 4 ∂(domainMeasure Omega) = c4) (s : ℝ) :
    primalJ γ α β f (s • e0).1 =
      primalJ γ α β f (0 : Uh).1 + firstVarJ γ α β f 0 e0.1 * s +
        ((1 / 2) * sec0) * s ^ 2 + 0 * s ^ 3 + ((α / 2) * c4) * s ^ 4 := by
  have hJ0 : primalJ γ α β f (0 : PrimalSpace Omega) = primalJ γ α β f (0 : Uh).1 := rfl
  rw [SetLike.val_smul, ← zero_add (s • e0.1),
    primalJ_add_smul_eq_poly hOmega γ α β f 0 e0.1 s,
    hJ0, hsec, hc4, primalJ_zero_cubic_term α e0.1]

private theorem primalJ_midpoint_arith {a b c4 t j0 f1 jPos jNeg : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4)
    (ht_pos : 0 < t) (ht_le1 : t ≤ 1) (ht_le_d : t ≤ (a + 2 * b) / (2 * c4))
    (hjP : jPos = j0 + f1 * t + ((1 / 2) * (-(a + 2 * b))) * t ^ 2 +
      0 * t ^ 3 + ((1 / 2) * c4) * t ^ 4)
    (hjN : jNeg = j0 + f1 * (-t) + ((1 / 2) * (-(a + 2 * b))) * (-t) ^ 2 +
      0 * (-t) ^ 3 + ((1 / 2) * c4) * (-t) ^ 4) :
    (1 / 2 : ℝ) * jPos + (1 / 2 : ℝ) * jNeg < j0 := by
  have ht2_le_t : t ^ 2 ≤ t := by nlinarith
  have hct_le : c4 * t ≤ (a + 2 * b) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht_le_d hc4.le
    have h2 : c4 * ((a + 2 * b) / (2 * c4)) = (a + 2 * b) / 2 := by field_simp [hc4.ne']
    linarith
  have hdiff : (1 / 2 : ℝ) * jPos + (1 / 2 : ℝ) * jNeg - j0 =
      (t ^ 2 / 2) * (c4 * t ^ 2 - (a + 2 * b)) := by
    rw [hjP, hjN]
    ring
  have hneg_fac : c4 * t ^ 2 - (a + 2 * b) < 0 := by nlinarith
  have ht2_pos : 0 < t ^ 2 / 2 := by positivity
  have hprod_neg : (t ^ 2 / 2) * (c4 * t ^ 2 - (a + 2 * b)) < 0 :=
    mul_neg_of_pos_of_neg ht2_pos hneg_fac
  linarith

private theorem not_convexOn_primalJ_of_midpoint {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {γ α β : ℝ} {f : DualSpace Omega}
    (e0 : Uh) (t : ℝ)
    (hlt : (1 / 2 : ℝ) * primalJ γ α β f (t • e0).1 +
        (1 / 2 : ℝ) * primalJ γ α β f ((-t) • e0).1 <
      primalJ γ α β f (0 : Uh).1) :
    ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β f u.1) := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ (t • e0)) (Set.mem_univ ((-t) • e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [vec_smul_midpoint_symm_zero t e0] at hineq
  simp only [smul_eq_mul] at hineq
  exact not_le_of_gt hlt hineq

private theorem not_convexOn_primalJ_of_params {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) {Uh : Submodule ℝ (PrimalSpace Omega)}
    (hfin : FiniteDimensional ℝ Uh) (e0 e1 : Uh) (he0_ne : e0 ≠ 0)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1)
    {a b c4 β K M t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4)
    (hP : BumpRateBounds a b c4 β K M t)
    (hC : BumpIntegralProps e0 e1 a b c4) :
    ∃ (γ α β' K' : ℝ) (f : DualSpace Omega) (e0' : Uh) (t' : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β' ∧ 0 < K' ∧ 2 * α * β' < K' ∧
      HasPosDefQuadF γ K' Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β' Uh ∧
      e0' ≠ 0 ∧ 0 < t' ∧
      (1 / 2 : ℝ) * primalJ γ α β' f (t' • e0').1 +
          (1 / 2 : ℝ) * primalJ γ α β' f ((-t') • e0').1 <
        primalJ γ α β' f (0 : Uh).1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β' f u.1) := by
  have hposF : HasPosDefQuadF 1 K Uh :=
    hasPosDefQuadF_of_two_bumps e0 e1 hspan hP.hKb hC.ha0 hC.ha1 hC.hb0 hC.hb1 hC.hiv hC.hig
  have hsec_d : secondVarJ 1 1 β 0 e0.1 = -(a + 2 * b) := by
    rw [secondVarJ_zero_left, hC.ha0, hC.hb0, hP.hneg]
    ring
  have hnot0_A : (0 : Uh) ∉ stabilitySetAPlusSub 1 1 β Uh := fun h0_A ↦ by
    have hle := (mem_stabilitySetAPlusSub_iff.mp h0_A) e0
    have h0_coe : (0 : Uh).1 = (0 : PrimalSpace Omega) := rfl
    rw [h0_coe, secondVarJ_zero_left, hC.ha0, hC.hb0, hP.hneg] at hle
    exact not_nonneg_neg_sum ha hb hle
  have hJ_pos := primalJ_smul_bump_eq hReg.isBounded 1 1 β (primalValue e1.1) e0 hsec_d hC.hc0 t
  have hJ_neg :=
    primalJ_smul_bump_eq hReg.isBounded 1 1 β (primalValue e1.1) e0 hsec_d hC.hc0 (-t)
  have hJ_lt := primalJ_midpoint_arith ha hb hc4 hP.ht_pos hP.ht_le1 hP.ht_le_d hJ_pos hJ_neg
  exact ⟨1, 1, β, K, primalValue e1.1, e0, t, hReg, hfin, zero_lt_one, zero_lt_one, hP.hβ, hP.hK,
    hP.h2βK, hposF, hC.hv1_ne, hnot0_A, he0_ne, hP.ht_pos, hJ_lt,
    not_convexOn_primalJ_of_midpoint e0 t hJ_lt⟩

private theorem pack_uh_primalJ {Omega : Opens Euclidean3}
    (Uh : Submodule ℝ (PrimalSpace Omega))
    (h : ∃ (γ α β K : ℝ) (f : DualSpace Omega) (e0 : Uh) (t : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      e0 ≠ 0 ∧ 0 < t ∧
      (1 / 2 : ℝ) * primalJ γ α β f (t • e0).1 +
          (1 / 2 : ℝ) * primalJ γ α β f ((-t) • e0).1 <
        primalJ γ α β f (0 : Uh).1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β f u.1)) :
    ∃ (Uh' : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ) (f : DualSpace Omega)
        (e0 : Uh') (t : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh' ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh' ∧
      f ≠ 0 ∧
      (0 : Uh') ∉ stabilitySetAPlusSub γ α β Uh' ∧
      e0 ≠ 0 ∧ 0 < t ∧
      (1 / 2 : ℝ) * primalJ γ α β f (t • e0).1 +
          (1 / 2 : ℝ) * primalJ γ α β f ((-t) • e0).1 <
        primalJ γ α β f (0 : Uh').1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh' ↦ primalJ γ α β f u.1) :=
  ⟨Uh, h⟩

private theorem not_convexOn_primalJ_of_uh {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u : Fin 4 → PrimalSpace Omega)
    {a b c4 : ℝ} (hB : FourBumpProps u a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {e0 e1 : Uh} (hS : SpanPairProps (u 0) (u 1) Uh e0 e1) :
    ∃ (γ α β' K' : ℝ) (f : DualSpace Omega) (e0' : Uh) (t' : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β' ∧ 0 < K' ∧ 2 * α * β' < K' ∧
      HasPosDefQuadF γ K' Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β' Uh ∧
      e0' ≠ 0 ∧ 0 < t' ∧
      (1 / 2 : ℝ) * primalJ γ α β' f (t' • e0').1 +
          (1 / 2 : ℝ) * primalJ γ α β' f ((-t') • e0').1 <
        primalJ γ α β' f (0 : Uh).1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β' f u.1) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  obtain ⟨β, K, M, t, hP⟩ := exists_bump_rate_bounds hB.ha hB.hb hB.hc4
  have hC := span_bump_integral_props hS.coe0 hS.coe1 (hB.ha_eq 0) (hB.ha_eq 1) (hB.hb_eq 0)
    (hB.hb_eq 1) (hB.hc4_eq 0) (hB.hc4_eq 1) (hB.hdisj 0 1 h01) (hB.hiv 0 1 h01)
    (hB.hig 0 1 h01) (hB.hval_ne 1)
  exact not_convexOn_primalJ_of_params hReg hS.fin e0 e1 hS.ne0 hS.span hB.ha hB.hb hB.hc4 hP hC

private theorem not_convexOn_primalJ_of_bundle {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u : Fin 4 → PrimalSpace Omega)
    {a b c4 : ℝ} (hB : FourBumpProps u a b c4) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ) (f : DualSpace Omega)
        (e0 : Uh) (t : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      e0 ≠ 0 ∧ 0 < t ∧
      (1 / 2 : ℝ) * primalJ γ α β f (t • e0).1 +
          (1 / 2 : ℝ) * primalJ γ α β f ((-t) • e0).1 <
        primalJ γ α β f (0 : Uh).1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β f u.1) := by
  obtain ⟨Uh, e0, e1, hS⟩ := exists_span_pair_subspace (u 0) (u 1) (hB.hu_ne 0)
  exact pack_uh_primalJ Uh (not_convexOn_primalJ_of_uh hReg u hB hS)

/-- Refutation of convexity of the primal functional $J$ on $U_h$ when $0 \notin A_h^+$:
under all standing Section 1 hypotheses with $2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$,
and $f \ne 0$, for small $t > 0$ we have $\frac{1}{2}J(t e_0) + \frac{1}{2}J(-t e_0) < J(0)$, so
$J$ is not convex on $U_h$. -/
theorem errata_not_convexOn_primalJ_without_zero_mem :
    let Omega := ballDomain 0 1
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ) (f : DualSpace Omega)
        (e0 : Uh) (t : ℝ),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      f ≠ 0 ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      e0 ≠ 0 ∧ 0 < t ∧
      (1 / 2 : ℝ) * primalJ γ α β f (t • e0).1 +
          (1 / 2 : ℝ) * primalJ γ α β f ((-t) • e0).1 <
        primalJ γ α β f (0 : Uh).1 ∧
      ¬ ConvexOn ℝ Set.univ (fun u : Uh ↦ primalJ γ α β f u.1) := by
  obtain ⟨u, a, b, c4, hB⟩ := exists_four_bump_props
  exact not_convexOn_primalJ_of_bundle (isRegularDomain_ballDomain 0 zero_lt_one) u hB

/-! ### Part 3: Sign Failure of $\delta^2 J(\hat{u}) -
  6\alpha\hat{\lambda}^2 \ge 0$ (`main.tex:169, 176`) -/

private theorem sobolev_exp_three_six_errata :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclidean3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have h6 : (6 : ℝ≥0∞) = ↑(6 : ℝ≥0) := rfl
  have h3 : (3 : ℝ≥0∞) = ↑(3 : ℝ≥0) := rfl
  have h2 : (2 : ℝ≥0∞) = ↑(2 : ℝ≥0) := rfl
  rw [h6, h3, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by norm_num)

private theorem poincare_rhs_arith (S G V : ℝ) :
    S ^ 2 * G * V = (S ^ 2 * V) * G := by
  ring

private theorem exists_poincare_const_ballDomain :
    let Omega := ballDomain 0 1
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : PrimalSpace Omega,
        ∫ x, (primalValue φ x) ^ 2 ∂(domainMeasure Omega) ≤
          C * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) := by
  let Omega := ballDomain 0 1
  let C : ℝ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclidean3) (2 : ℝ≥0∞).toReal : ℝ) ^ 2 *
      (volume : Measure Euclidean3).real ((Omega : Set Euclidean3) ∩ Set.univ) ^
        (1 - 2 / (6 : ℝ≥0∞).toReal)
  refine ⟨C, by dsimp [C]; positivity, fun φ ↦ ?_⟩
  have hp6 : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hq : (2 : ℝ≥0∞) ≤ 6 := by norm_num
  have hexp := sobolev_exp_three_six_errata
  have hS := W1p.eLpNorm_value_le_mul_enorm_gradient hp6 hexp
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 φ.2)
  have hbd : Bornology.IsBounded (Omega : Set Euclidean3) :=
    (isRegularDomain_ballDomain 0 zero_lt_one).isBounded
  have hAfin : (volume : Measure Euclidean3) ((Omega : Set Euclidean3) ∩ Set.univ) ≠ ⊤ := by
    rw [Set.inter_univ]; exact hbd.measure_lt_top.ne
  have hvA : ∀ᵐ x ∂(volume : Measure Euclidean3).restrict (Omega : Set Euclidean3),
      x ∉ (Set.univ : Set Euclidean3) →
        W1p.value (φ : W1p (volume : Measure Euclidean3) Omega 2) x = 0 :=
    Filter.Eventually.of_forall fun x hx ↦ False.elim (hx (Set.mem_univ x))
  have hle := W1p.integral_value_sq_le_of_eLpNorm_le hq hS hAfin hvA
  rw [← primalValue_def, ← primalGradient_def, ← integral_norm_primalGradient_sq φ] at hle
  exact hle.trans_eq (poincare_rhs_arith _ _ _)

private theorem boundary_mode_params_arith {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let β := a / (2 * b)
    let K := a / b + 7
    0 < β ∧ 0 < K ∧ 2 * 1 * β < K ∧ 0 < K * b - 1 * a ∧
      1 * a - 2 * 1 * β * b = 0 ∧ K - 2 * 1 * β = 7 := by
  intro β K
  have hβ : 0 < β := by dsimp [β]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have h2β : 2 * 1 * β = a / b := by
    dsimp [β]
    field_simp [hb.ne']
  have h2βK : 2 * 1 * β < K := by dsimp [K]; linarith
  have hKb_eq : K * b - 1 * a = 7 * b := by
    dsimp [K]
    field_simp [hb.ne']
    ring
  have hKb : 0 < K * b - 1 * a := by linarith
  have hstab : 1 * a - 2 * 1 * β * b = 0 := by
    dsimp [β]
    field_simp [hb.ne']
    ring
  have hKdiff : K - 2 * 1 * β = 7 := by dsimp [K]; linarith [h2β]
  exact ⟨hβ, hK, h2βK, hKb, hstab, hKdiff⟩

private theorem quadFBilin_span1_arith (c v : ℝ) :
    c * (c * v) = c ^ 2 * v := by
  ring

private theorem secondVarJ_span1_arith {β a b : ℝ} (c : ℝ)
    (h0 : 1 * a - 2 * 1 * β * b = 0) :
    1 * (c ^ 2 * a) - 2 * 1 * β * (c ^ 2 * b) = 0 := by
  have hid : 1 * (c ^ 2 * a) - 2 * 1 * β * (c ^ 2 * b) =
      c ^ 2 * (1 * a - 2 * 1 * β * b) := by
    ring
  rw [hid, h0, mul_zero]

private theorem secondVarJ_u_smul_integrand_arith (β t φx ux : ℝ) :
    (6 * 1 * (t * φx) ^ 2 - 2 * 1 * β) * ux ^ 2 =
      (t ^ 2 * (6 * 1)) * (φx ^ 2 * ux ^ 2) + (-2 * 1 * β) * ux ^ 2 := by
  ring

private theorem half_secondVarJ_u_smul_arith {β a b A B t : ℝ}
    (h0 : 1 * a - 2 * 1 * β * b = 0)
    (hA : A = 1 * a + ((t ^ 2 * (6 * 1)) * B + (-2 * 1 * β) * b)) :
    (1 / 2 : ℝ) * A = t ^ 2 * ((1 / 2 : ℝ) * (6 * 1 * B)) := by
  linarith

private theorem denom_pointwise_pos_arith {β K u0 vx : ℝ}
    (hdiff : K - 2 * 1 * β = 7) (hu0 : u0 = 0) (hv0 : 0 ≤ vx) (hv1 : vx ≤ 1) :
    0 < 6 * 1 * u0 ^ 2 - 2 * 1 * β - 6 * 1 * vx ^ 2 + K := by
  have hu0_sq : 6 * 1 * u0 ^ 2 = 0 := by rw [hu0]; ring
  have hv2 : vx ^ 2 ≤ 1 := by nlinarith
  linarith

private theorem final_neg_arith {c4 : ℝ} (hc4 : 0 < c4) :
    (0 : ℝ) - 6 * 1 * c4 < 0 := by
  linarith

private theorem vec_add_smul_span1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : V) (t c : ℝ) : u + t • (c • u) = (1 + t * c) • u := by
  module

private theorem integral_pow_even_pos_of_ball_one {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {u : PrimalSpace Omega} {k : ℕ} (hk_even : Even k)
    (hint : Integrable (fun x ↦ (primalValue u x) ^ k) (domainMeasure Omega))
    (hball_sub : Metric.ball (0 : Euclidean3) (1 / 4) ⊆ (Omega : Set Euclidean3))
    (hball_ae : ∀ᵐ x ∂(domainMeasure Omega),
      x ∈ Metric.ball (0 : Euclidean3) (1 / 4) → primalValue u x = 1) :
    0 < ∫ x, (primalValue u x) ^ k ∂(domainMeasure Omega) := by
  have : IsFiniteMeasure (domainMeasure Omega) :=
    isFiniteMeasure_domainMeasure_of_isBounded hOmega
  let S : Set Euclidean3 := Metric.ball 0 (1 / 4)
  have hmeas_pos : 0 < (domainMeasure Omega) S := by
    rw [domainMeasure_def, Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr hball_sub]
    exact Metric.measure_ball_pos volume 0 (by norm_num)
  have hreal_pos : 0 < (domainMeasure Omega).real S :=
    ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)
  have hle_set : ∫ _ in S, (1 : ℝ) ∂(domainMeasure Omega) ≤
      ∫ x in S, (primalValue u x) ^ k ∂(domainMeasure Omega) := by
    refine setIntegral_mono_on_ae (integrable_const (1 : ℝ)).integrableOn hint.integrableOn
      measurableSet_ball ?_
    filter_upwards [hball_ae] with x hx hmem
    rw [hx hmem, one_pow]
  have hle_full : ∫ x in S, (primalValue u x) ^ k ∂(domainMeasure Omega) ≤
      ∫ x, (primalValue u x) ^ k ∂(domainMeasure Omega) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ hk_even.pow_nonneg _)
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle_set
  exact lt_of_lt_of_le hreal_pos (hle_set.trans hle_full)

private structure RadialBumpProps {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) (a b c4 : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc4 : 0 < c4
  ha_eq : ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) = a
  hb_eq : ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = b
  hc4_eq : ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega) = c4
  hrange : ∀ᵐ x ∂(domainMeasure Omega), 0 ≤ primalValue u x ∧ primalValue u x ≤ 1
  hu_ne : u ≠ 0

private theorem exists_radialBump_props :
    ∃ (u : PrimalSpace (ballDomain 0 1)) (a b c4 : ℝ), RadialBumpProps u a b c4 := by
  have hbd : Bornology.IsBounded (ballDomain 0 1 : Set Euclidean3) :=
    (isRegularDomain_ballDomain 0 zero_lt_one).isBounded
  obtain ⟨C, _, hpoin⟩ := exists_poincare_const_ballDomain
  obtain ⟨u, _, hrange_ae, hball_ae, _, hu_ne⟩ := exists_fixed_radialBump_ballDomain
  have hball_sub : Metric.ball (0 : Euclidean3) (1 / 4) ⊆ (ballDomain 0 1 : Set Euclidean3) := by
    intro x hx
    rw [coe_ballDomain, Metric.mem_ball]
    rw [Metric.mem_ball] at hx
    linarith
  have hball_val_ae : ∀ᵐ x ∂(domainMeasure (ballDomain 0 1)),
      x ∈ Metric.ball (0 : Euclidean3) (1 / 4) → primalValue u x = 1 :=
    hball_ae.mono fun _ hx hm ↦ (hx hm).1
  have hb_pos : 0 < ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure (ballDomain 0 1)) :=
    integral_pow_even_pos_of_ball_one hbd (by decide : Even 2)
      (integrable_primalValue_pow_two u) hball_sub hball_val_ae
  have hc4_pos : 0 < ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure (ballDomain 0 1)) :=
    integral_pow_even_pos_of_ball_one hbd (by decide : Even 4)
      (integrable_primalValue_pow_four hbd u) hball_sub hball_val_ae
  have ha_nn : 0 ≤ ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure (ballDomain 0 1)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hbCa := hpoin u
  have ha_pos : 0 < ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure (ballDomain 0 1)) := by
    by_contra ha_le
    have ha0 : ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure (ballDomain 0 1)) = 0 :=
      le_antisymm (not_lt.mp ha_le) ha_nn
    rw [ha0, mul_zero] at hbCa
    linarith
  exact ⟨u, _, _, _, ⟨ha_pos, hb_pos, hc4_pos, rfl, rfl, rfl, hrange_ae, hu_ne⟩⟩

private structure SpanSingletonProps {Omega : Opens Euclidean3} (u : PrimalSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (lam : Uh) : Prop where
  fin : FiniteDimensional ℝ Uh
  coe : lam.1 = u
  ne : lam ≠ 0
  span : ∀ φ : Uh, ∃ c : ℝ, φ.1 = c • u

private theorem exists_span_singleton_subspace {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) (hu_ne : u ≠ 0) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (lam : Uh), SpanSingletonProps u Uh lam := by
  refine ⟨Submodule.span ℝ ({u} : Set (PrimalSpace Omega)),
    ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩,
    ⟨FiniteDimensional.span_of_finite ℝ (Set.finite_singleton u), rfl,
      fun h ↦ hu_ne (congrArg Subtype.val h), fun φ ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp φ.2
  exact ⟨c, hc.symm⟩

private structure BoundaryRateBounds (a b β K : ℝ) : Prop where
  hβ : 0 < β
  hK : 0 < K
  h2βK : 2 * 1 * β < K
  hKb : 0 < K * b - 1 * a
  hstab : 1 * a - 2 * 1 * β * b = 0
  hKdiff : K - 2 * 1 * β = 7

private theorem exists_boundary_rate_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ β K : ℝ, BoundaryRateBounds a b β K := by
  obtain ⟨hβ, hK, h2βK, hKb, hstab, hKdiff⟩ := boundary_mode_params_arith ha hb
  exact ⟨_, _, ⟨hβ, hK, h2βK, hKb, hstab, hKdiff⟩⟩

private theorem hasPosDefQuadF_span_singleton {Omega : Opens Euclidean3}
    {u : PrimalSpace Omega} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (hspan : ∀ φ : Uh, ∃ c : ℝ, φ.1 = c • u) {K a b : ℝ}
    (ha : ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = b)
    (hKb : 0 < K * b - 1 * a) :
    HasPosDefQuadF 1 K Uh := by
  rw [hasPosDefQuadF_iff]
  intro φ hφ
  obtain ⟨c, hc⟩ := hspan φ
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    apply hφ
    exact Subtype.ext (by rw [hc, hc0, zero_smul, ZeroMemClass.coe_zero])
  have huu : quadFBilin 1 K u u = K * b - 1 * a := by
    rw [quadFBilin_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← integral_primalValue_sq, ← integral_norm_primalGradient_sq, ha, hb]
  rw [hc, quadFBilin_smul_left, quadFBilin_smul_right, huu, quadFBilin_span1_arith]
  exact mul_pos (sq_pos_of_ne_zero hc_ne) hKb

private theorem secondVarJ_zero_smul {Omega : Opens Euclidean3} {β a b : ℝ}
    {u : PrimalSpace Omega}
    (ha : ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = b)
    (h0 : 1 * a - 2 * 1 * β * b = 0) (c : ℝ) :
    secondVarJ 1 1 β 0 (c • u) = 0 := by
  have hgrad : ∫ x, ‖primalGradient (c • u) x‖ ^ 2 ∂(domainMeasure Omega) = c ^ 2 * a := by
    rw [integral_norm_primalGradient_sq, primalGradient_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← integral_norm_primalGradient_sq, ha]
  have hval : ∫ x, (primalValue (c • u) x) ^ 2 ∂(domainMeasure Omega) = c ^ 2 * b := by
    rw [integral_primalValue_sq, primalValue_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← integral_primalValue_sq, hb]
  rw [secondVarJ_zero_left, hgrad, hval]
  exact secondVarJ_span1_arith c h0

private theorem firstVarG_zero_left {Omega : Opens Euclidean3} (α β K : ℝ)
    (φ : PrimalSpace Omega) :
    firstVarG α β K 0 φ = 0 := by
  rw [firstVarG_def, primalValue_zero, inner_zero_left, mul_zero, add_zero]
  have hint0 : ∫ x, (((0 : DualSpace Omega) x) ^ 2 - β) * (0 : DualSpace Omega) x *
      primalValue φ x ∂(domainMeasure Omega) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    rw [hx, Pi.zero_apply]
    ring
  rw [hint0, mul_zero]

private theorem comp_ae_zero {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (lam : Uh) :
    ∀ᵐ x ∂(domainMeasure Omega),
      (primalValue lam.1 x) ^ 2 * primalValue (0 : Uh).1 x = 0 := by
  have hval0 : primalValue (0 : Uh).1 = 0 := by
    rw [ZeroMemClass.coe_zero, primalValue_zero]
  rw [hval0]
  filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private theorem hasDerivAt_lagrangianG2_lam_zero {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u : PrimalSpace Omega}
    (hspan : ∀ φ : Uh, ∃ c : ℝ, φ.1 = c • u) {β K : ℝ}
    (hsec : ∀ c : ℝ, secondVarJ 1 1 β 0 (c • u) = 0)
    {lam : Uh} (hlam : lam.1 = u) (φ : Uh) :
    HasDerivAt
      (fun t : ℝ ↦ lagrangianG2 1 1 β K (0 : DualSpace Omega) (0 : Uh).1 (lam.1 + t • φ.1))
      0 0 := by
  obtain ⟨c, hc⟩ := hspan φ
  have hconst :
      (fun t : ℝ ↦ lagrangianG2 1 1 β K (0 : DualSpace Omega) (0 : Uh).1 (lam.1 + t • φ.1)) =
        fun _ ↦ inner ℝ (primalValue (0 : Uh).1) (0 : DualSpace Omega) -
          primalG 1 β K (0 : Uh).1 := by
    ext t
    have hadd : lam.1 + t • φ.1 = (1 + t * c) • u := by
      rw [hlam, hc]
      exact vec_add_smul_span1 u t c
    rw [lagrangianG2_def, ZeroMemClass.coe_zero, hadd, hsec (1 + t * c), mul_zero, add_zero]
  rw [hconst]
  exact hasDerivAt_const 0 _

private theorem hasDerivAt_lagrangianG2_u_zero {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {β K a b : ℝ}
    {u φ : PrimalSpace Omega}
    (ha : ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) = a)
    (hb : ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = b)
    (h0 : 1 * a - 2 * 1 * β * b = 0) :
    HasDerivAt (fun t : ℝ ↦ lagrangianG2 1 1 β K 0 (0 + t • φ) u) 0 0 := by
  have : IsFiniteMeasure (domainMeasure Omega) :=
    isFiniteMeasure_domainMeasure_of_isBounded hOmega
  let B : ℝ := ∫ x, (primalValue φ x) ^ 2 * (primalValue u x) ^ 2 ∂(domainMeasure Omega)
  have h1 : Integrable (fun x ↦ (primalValue φ x) ^ 2 * (primalValue u x) ^ 2)
      (domainMeasure Omega) :=
    (memLp_primalValue_sq_two hOmega φ).integrable_mul (memLp_primalValue_sq_two hOmega u)
  have h2 : Integrable (fun x ↦ (-2 * 1 * β) * (primalValue u x) ^ 2)
      (domainMeasure Omega) :=
    (integrable_primalValue_pow_two u).const_mul (-2 * 1 * β)
  have hsec (t : ℝ) :
      (1 / 2 : ℝ) * secondVarJ 1 1 β (0 + t • φ) u = t ^ 2 * ((1 / 2 : ℝ) * (6 * 1 * B)) := by
    have hcongr :
        ∫ x, (6 * 1 * (primalValue (0 + t • φ) x) ^ 2 - 2 * 1 * β) *
            (primalValue u x) ^ 2 ∂(domainMeasure Omega) =
          ∫ x, ((t ^ 2 * (6 * 1)) * ((primalValue φ x) ^ 2 * (primalValue u x) ^ 2) +
            (-2 * 1 * β) * (primalValue u x) ^ 2) ∂(domainMeasure Omega) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul t (primalValue φ)] with x hsm
      rw [zero_add, primalValue_smul, hsm, Pi.smul_apply, smul_eq_mul]
      exact secondVarJ_u_smul_integrand_arith β t (primalValue φ x) (primalValue u x)
    have hadd := integral_add (h1.const_mul (t ^ 2 * (6 * 1))) h2
    rw [integral_const_mul, integral_const_mul, hb] at hadd
    have hsec_eq : secondVarJ 1 1 β (0 + t • φ) u =
        1 * a + ((t ^ 2 * (6 * 1)) * B + (-2 * 1 * β) * b) := by
      rw [secondVarJ_def, ha, hcongr, hadd]
    exact half_secondVarJ_u_smul_arith h0 hsec_eq
  have hG := (hasDerivAt_primalG hOmega 1 β K 0 φ).neg
  rw [firstVarG_zero_left, neg_zero] at hG
  have hQ := (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((1 / 2 : ℝ) * (6 * 1 * B))
  convert hG.add hQ using 1
  · ext t
    rw [lagrangianG2_def, inner_zero_right, zero_sub, hsec t]
    rfl
  · simp

private theorem denom_pointwise_pos_ae {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u : PrimalSpace Omega}
    (hrange : ∀ᵐ x ∂(domainMeasure Omega), 0 ≤ primalValue u x ∧ primalValue u x ≤ 1)
    {β K : ℝ} (hdiff : K - 2 * 1 * β = 7) {lam : Uh} (hlam : lam.1 = u) :
    ∀ᵐ x ∂(domainMeasure Omega),
      0 < 6 * 1 * (primalValue (0 : Uh).1 x) ^ 2 - 2 * 1 * β -
        6 * 1 * (primalValue lam.1 x) ^ 2 + K := by
  have hval0 : primalValue (0 : Uh).1 = 0 := by
    rw [ZeroMemClass.coe_zero, primalValue_zero]
  rw [hval0, hlam]
  filter_upwards [hrange, Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hrx hx0
  have hu0x : (0 : DualSpace Omega) x = 0 := by rw [hx0, Pi.zero_apply]
  exact denom_pointwise_pos_arith hdiff hu0x hrx.1 hrx.2

private theorem secondVarJ_sub_hessian_mul_neg_of_params {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u : PrimalSpace Omega)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {lam : Uh}
    (hS : SpanSingletonProps u Uh lam) {a b c4 β K : ℝ}
    (hR : RadialBumpProps u a b c4) (hB : BoundaryRateBounds a b β K) :
    ∃ (γ α β' K' : ℝ) (v1Star : DualSpace Omega) (uHat lam' : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β' ∧ 0 < K' ∧ 2 * α * β' < K' ∧
      HasPosDefQuadF γ K' Uh ∧
      uHat ∈ stabilitySetAPlusSub γ α β' Uh ∧
      conjugateGStar γ α β' K' Uh v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β' K' uHat.1 ∧
      lagrangianG2 γ α β' K' v1Star uHat.1 lam'.1 = conjugateGStar γ α β' K' Uh v1Star ∧
      lam' ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam'.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β' uHat.1 lam'.1 = 0 ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β' K' v1Star uHat.1 (lam'.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β' K' v1Star (uHat.1 + t • φ.1) lam'.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β' -
          6 * α * (primalValue lam'.1 x) ^ 2 + K') ∧
      secondVarJ γ α β' uHat.1 lam'.1 -
        6 * α * ∫ x, (primalValue lam'.1 x) ^ 4 ∂(domainMeasure Omega) < 0 := by
  have hposF : HasPosDefQuadF 1 K Uh :=
    hasPosDefQuadF_span_singleton hS.span hR.ha_eq hR.hb_eq hB.hKb
  have hsec_smul : ∀ c : ℝ, secondVarJ 1 1 β 0 (c • u) = 0 :=
    secondVarJ_zero_smul hR.ha_eq hR.hb_eq hB.hstab
  have huHat_A : (0 : Uh) ∈ stabilitySetAPlusSub 1 1 β Uh := by
    rw [mem_stabilitySetAPlusSub_iff]
    intro φ
    obtain ⟨c, hc⟩ := hS.span φ
    rw [ZeroMemClass.coe_zero, hc, hsec_smul c]
  have hGstar : conjugateGStar 1 1 β K Uh (0 : DualSpace Omega) =
      inner ℝ (primalValue (0 : Uh).1) (0 : DualSpace Omega) - primalG 1 β K (0 : Uh).1 := by
    refine conjugateGStar_eq_of_strongConvex hReg.isBounded zero_le_one hB.h2βK huHat_A fun φ ↦ ?_
    rw [ZeroMemClass.coe_zero, firstVarG_zero_left, inner_zero_right]
  have hsec_lam : secondVarJ 1 1 β (0 : Uh).1 lam.1 = 0 := by
    have hlam1 : lam.1 = (1 : ℝ) • u := by rw [hS.coe, one_smul]
    rw [ZeroMemClass.coe_zero, hlam1]
    exact hsec_smul 1
  have hG2_eq : lagrangianG2 1 1 β K (0 : DualSpace Omega) (0 : Uh).1 lam.1 =
      conjugateGStar 1 1 β K Uh (0 : DualSpace Omega) := by
    rw [lagrangianG2_def, hsec_lam, mul_zero, add_zero, hGstar]
  have hcomp_ae := comp_ae_zero lam
  have hderiv_lam := hasDerivAt_lagrangianG2_lam_zero (K := K) hS.span hsec_smul hS.coe
  have hderiv_u : ∀ φ : Uh,
      HasDerivAt
        (fun t : ℝ ↦ lagrangianG2 1 1 β K (0 : DualSpace Omega) ((0 : Uh).1 + t • φ.1) lam.1)
        0 0 := fun φ ↦ by
    rw [ZeroMemClass.coe_zero, hS.coe]
    exact hasDerivAt_lagrangianG2_u_zero hReg.isBounded hR.ha_eq hR.hb_eq hB.hstab
  have hdenom_ae := denom_pointwise_pos_ae hR.hrange hB.hKdiff hS.coe
  have hfinal_lt : secondVarJ 1 1 β (0 : Uh).1 lam.1 -
      6 * 1 * ∫ x, (primalValue lam.1 x) ^ 4 ∂(domainMeasure Omega) < 0 := by
    rw [hsec_lam, hS.coe, hR.hc4_eq]
    exact final_neg_arith hR.hc4
  exact ⟨1, 1, β, K, 0, 0, lam, hReg, hS.fin, zero_lt_one, zero_lt_one, hB.hβ, hB.hK, hB.h2βK,
    hposF, huHat_A, hGstar, hG2_eq, hS.ne, hcomp_ae, hsec_lam, hderiv_lam, hderiv_u, hdenom_ae,
    hfinal_lt⟩

private theorem pack_uh_secondVarJ {Omega : Opens Euclidean3}
    (Uh : Submodule ℝ (PrimalSpace Omega))
    (h : ∃ (γ α β K : ℝ) (v1Star : DualSpace Omega) (uHat lam : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      uHat ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β K uHat.1 ∧
      lagrangianG2 γ α β K v1Star uHat.1 lam.1 = conjugateGStar γ α β K Uh v1Star ∧
      lam ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β uHat.1 lam.1 = 0 ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star uHat.1 (lam.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star (uHat.1 + t • φ.1) lam.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β -
          6 * α * (primalValue lam.1 x) ^ 2 + K) ∧
      secondVarJ γ α β uHat.1 lam.1 -
        6 * α * ∫ x, (primalValue lam.1 x) ^ 4 ∂(domainMeasure Omega) < 0) :
    ∃ (Uh' : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ)
        (v1Star : DualSpace Omega) (uHat lam : Uh'),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh' ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh' ∧
      uHat ∈ stabilitySetAPlusSub γ α β Uh' ∧
      conjugateGStar γ α β K Uh' v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β K uHat.1 ∧
      lagrangianG2 γ α β K v1Star uHat.1 lam.1 = conjugateGStar γ α β K Uh' v1Star ∧
      lam ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β uHat.1 lam.1 = 0 ∧
      (∀ φ : Uh',
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star uHat.1 (lam.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh',
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star (uHat.1 + t • φ.1) lam.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β -
          6 * α * (primalValue lam.1 x) ^ 2 + K) ∧
      secondVarJ γ α β uHat.1 lam.1 -
        6 * α * ∫ x, (primalValue lam.1 x) ^ 4 ∂(domainMeasure Omega) < 0 :=
  ⟨Uh, h⟩

private theorem secondVarJ_sub_hessian_mul_neg_of_uh {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u : PrimalSpace Omega) {a b c4 : ℝ}
    (hR : RadialBumpProps u a b c4) {Uh : Submodule ℝ (PrimalSpace Omega)} {lam : Uh}
    (hS : SpanSingletonProps u Uh lam) :
    ∃ (γ α β K : ℝ) (v1Star : DualSpace Omega) (uHat lam' : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      uHat ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β K uHat.1 ∧
      lagrangianG2 γ α β K v1Star uHat.1 lam'.1 = conjugateGStar γ α β K Uh v1Star ∧
      lam' ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam'.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β uHat.1 lam'.1 = 0 ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star uHat.1 (lam'.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star (uHat.1 + t • φ.1) lam'.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β -
          6 * α * (primalValue lam'.1 x) ^ 2 + K) ∧
      secondVarJ γ α β uHat.1 lam'.1 -
        6 * α * ∫ x, (primalValue lam'.1 x) ^ 4 ∂(domainMeasure Omega) < 0 := by
  obtain ⟨β, K, hB⟩ := exists_boundary_rate_bounds hR.ha hR.hb
  exact secondVarJ_sub_hessian_mul_neg_of_params hReg u hS hR hB

private theorem secondVarJ_sub_hessian_mul_neg_of_bundle {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) (u : PrimalSpace Omega) {a b c4 : ℝ}
    (hR : RadialBumpProps u a b c4) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ)
        (v1Star : DualSpace Omega) (uHat lam : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      uHat ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β K uHat.1 ∧
      lagrangianG2 γ α β K v1Star uHat.1 lam.1 = conjugateGStar γ α β K Uh v1Star ∧
      lam ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β uHat.1 lam.1 = 0 ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star uHat.1 (lam.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star (uHat.1 + t • φ.1) lam.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β -
          6 * α * (primalValue lam.1 x) ^ 2 + K) ∧
      secondVarJ γ α β uHat.1 lam.1 -
        6 * α * ∫ x, (primalValue lam.1 x) ^ 4 ∂(domainMeasure Omega) < 0 := by
  obtain ⟨Uh, lam, hS⟩ := exists_span_singleton_subspace u hR.hu_ne
  exact pack_uh_secondVarJ Uh (secondVarJ_sub_hessian_mul_neg_of_uh hReg u hR hS)

/-- Refutation of the positivity claim in `main.tex`, lines 169 and 176
($\delta^2 J(\hat{u}) - 6\alpha\hat{\lambda}^2 \ge \mathbf{0}$ when
$\hat{\lambda}^2\hat{u} = 0$): on $\Omega = B(0, 1)$ and $U_h = \mathrm{span}\{u\} \subset
W_0^{1,2}(\Omega)$, with $\gamma, \alpha, \beta, K > 0$, $2\alpha\beta < K$, and
$\gamma\nabla^2 + K > \mathbf{0}$, the boundary stability point
$\hat{u} = 0 \in A_h^+ \setminus (A_h^+)^0$ attains $G^*(0)$ and, with $\hat{\lambda} = u \ne 0$,
satisfies all $G_2$ stationarity equations (`main.tex`, lines 108--149),
$\hat{\lambda}^2\hat{u} = 0$, $\delta^2 J(\hat{u})[\hat{\lambda}] = 0$, and positive pointwise
denominator, yet $\delta^2 J(\hat{u})[\hat{\lambda}] - 6\alpha\int_\Omega \hat{\lambda}^4\,dx
< 0$. -/
theorem errata_secondVarJ_sub_hessian_mul_neg :
    let Omega := ballDomain 0 1
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (γ α β K : ℝ)
        (v1Star : DualSpace Omega) (uHat lam : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      uHat ∈ stabilitySetAPlusSub γ α β Uh ∧
      conjugateGStar γ α β K Uh v1Star =
        inner ℝ (primalValue uHat.1) v1Star - primalG α β K uHat.1 ∧
      lagrangianG2 γ α β K v1Star uHat.1 lam.1 = conjugateGStar γ α β K Uh v1Star ∧
      lam ≠ 0 ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        (primalValue lam.1 x) ^ 2 * primalValue uHat.1 x = 0) ∧
      secondVarJ γ α β uHat.1 lam.1 = 0 ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star uHat.1 (lam.1 + t • φ.1)) 0 0) ∧
      (∀ φ : Uh,
        HasDerivAt
          (fun t : ℝ ↦ lagrangianG2 γ α β K v1Star (uHat.1 + t • φ.1) lam.1) 0 0) ∧
      (∀ᵐ x ∂(domainMeasure Omega),
        0 < 6 * α * (primalValue uHat.1 x) ^ 2 - 2 * α * β -
          6 * α * (primalValue lam.1 x) ^ 2 + K) ∧
      secondVarJ γ α β uHat.1 lam.1 -
        6 * α * ∫ x, (primalValue lam.1 x) ^ 4 ∂(domainMeasure Omega) < 0 := by
  obtain ⟨u, a, b, c4, hR⟩ := exists_radialBump_props
  exact secondVarJ_sub_hessian_mul_neg_of_bundle (isRegularDomain_ballDomain 0 zero_lt_one) u hR

end Papers.arxiv_2110_00994
