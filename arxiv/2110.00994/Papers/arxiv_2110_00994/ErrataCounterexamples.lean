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
public import Papers.arxiv_2110_00994.RadialBump

/-!
# Case-2 Refutation of Theorem 2.1 without $0 \in A_h^+$ (`v2`)

This module proves `Papers.arxiv_2110_00994.errata_main_duality_principle_false_without_zero_mem`,
refuting the Section 2 Theorem 2.1 global minimization claims (`main.tex`, lines 187--196) of Fabio
Silva Botelho (*"A convex dual formulation for a large class of non-convex models in variational
optimization"*, `arXiv:2110.00994v2`) when the origin stability condition $0 \in A_h^+$ is omitted.

On $\Omega = B(0, 1) \subset \mathbb{R}^3$ and a two-dimensional span $U_h$ of three disjoint
congruent smooth bumps $e_0, e_1, e_2 \in W_0^{1,2}(\Omega)$, all Theorem 2.1 hypotheses hold
($2\alpha\beta < K$, $\gamma\nabla^2 + K > \mathbf{0}$ on $U_h$, $u_0 \in E_h^+ \cap (A_h^+)^0$,
dual stationarity at $\hat{v}_1^*$, and $u_0, u_1, \hat{v}_1^*, f \ne 0$), yet $0 \notin A_h^+$
and $u_1 \in E_h^+ \cap (A_h^+)^0$ satisfies $J(u_1) < J(u_0)$, so both global infima over
$E_h^+$ and of $J^*$ over $L^2(\Omega)$ are strictly less than $J(u_0)$. Verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00994

open Filter MeasureTheory TopologicalSpace
open scoped Topology

/-! ### Private Vector-Space and Pure-Real Arithmetic Helpers -/

private theorem coe_combo2_uh {Omega : Opens Euclidean3} {Uh : Submodule ℝ (PrimalSpace Omega)}
    (e0 e1 : Uh) (c0 c1 : ℝ) :
    (c0 • e0 + c1 • e1 : Uh).1 = c0 • e0.1 + c1 • e1.1 := by
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul]

private theorem span_pair_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u0 u1 : V} (e0 e1 : Submodule.span ℝ ({u0, u1} : Set V))
    (he0 : e0.1 = u0) (he1 : e1.1 = u1) (φ : Submodule.span ℝ ({u0, u1} : Set V)) :
    ∃ c0 c1 : ℝ, φ = c0 • e0 + c1 • e1 := by
  obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp φ.2
  refine ⟨c0, c1, Subtype.ext ?_⟩
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, he0, he1]
  exact hc.symm

private theorem ne_zero_pair_of_linearComb {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u0 u1 φ : V} {c0 c1 : ℝ} (hφ : φ ≠ 0) (heq : φ = c0 • u0 + c1 • u1) :
    c0 ≠ 0 ∨ c1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ
  rw [heq, h.1, h.2, zero_smul, zero_smul, add_zero]

private theorem vec_u0_coord_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V] (e0 e1 e2 : V) :
    e0 + (2 : ℝ) • e1 = (1 : ℝ) • e0 + (2 : ℝ) • e1 + (0 : ℝ) • e2 := by
  module

private theorem vec_u1_coord_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V] (e0 e1 e2 : V) :
    (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2 =
      (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + (1 : ℝ) • e2 := by
  module

private theorem vec_span_to_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e0 e1 e2 : V) (c0 c1 : ℝ) :
    c0 • (e0 + (2 : ℝ) • e1) + c1 • ((-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2) =
      (c0 - 3 / 2 * c1) • e0 + (2 * c0 + 3 / 2 * c1) • e1 + c1 • e2 := by
  module

private theorem vec_zero_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V] (e0 e1 e2 : V) :
    (0 : V) = (0 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 := by
  module

private theorem vec_e0_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V] (e0 e1 e2 : V) :
    e0 = (1 : ℝ) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 := by
  module

private theorem vec_e1_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V] (e0 e1 e2 : V) :
    e1 = (0 : ℝ) • e0 + (1 : ℝ) • e1 + (0 : ℝ) • e2 := by
  module

private theorem vec_f_to_lin3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℝ) (v0 v1 v2 : V) :
    k • ((7 : ℝ) • v1 + (9 / 2 : ℝ) • v2) =
      (0 : ℝ) • v0 + (7 * k) • v1 + ((9 / 2) * k) • v2 := by
  module

private theorem uh_span_coe_lin3 {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {Uh : Submodule ℝ (PrimalSpace Omega)}
    {u0 u1 : Uh} (hu0 : u0.1 = e0 + (2 : ℝ) • e1)
    (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2) (c0 c1 : ℝ) :
    (c0 • u0 + c1 • u1 : Uh).1 =
      (c0 - 3 / 2 * c1) • e0 + (2 * c0 + 3 / 2 * c1) • e1 + c1 • e2 := by
  rw [coe_combo2_uh u0 u1 c0 c1, hu0, hu1]
  exact vec_span_to_lin3 e0 e1 e2 c0 c1

private theorem inner_lin3_arith (b d0 d1 d2 c0 c1 c2 : ℝ) :
    c0 * (d0 * b + d1 * 0 + d2 * 0) + c1 * (d0 * 0 + d1 * b + d2 * 0) +
      c2 * (d0 * 0 + d1 * 0 + d2 * b) =
      b * (d0 * c0 + d1 * c1 + d2 * c2) := by
  ring

private theorem quadFBilin_lin3_arith (γ K a b d0 d1 d2 c0 c1 c2 : ℝ) :
    K * (b * (d0 * c0 + d1 * c1 + d2 * c2)) - γ * (a * (d0 * c0 + d1 * c1 + d2 * c2)) =
      (K * b - γ * a) * (d0 * c0 + d1 * c1 + d2 * c2) := by
  ring

private theorem secondVarJ_lin3_arith (γ α β a b c4 d0 d1 d2 c0 c1 c2 : ℝ) :
    γ * (a * (c0 * c0 + c1 * c1 + c2 * c2)) +
      ((6 * α * d0 ^ 2 * c0 ^ 2 * c4 - 2 * α * β * c0 ^ 2 * b) +
        (6 * α * d1 ^ 2 * c1 ^ 2 * c4 - 2 * α * β * c1 ^ 2 * b) +
        (6 * α * d2 ^ 2 * c2 ^ 2 * c4 - 2 * α * β * c2 ^ 2 * b)) =
      c0 ^ 2 * (γ * a + 6 * α * d0 ^ 2 * c4 - 2 * α * β * b) +
        c1 ^ 2 * (γ * a + 6 * α * d1 ^ 2 * c4 - 2 * α * β * b) +
        c2 ^ 2 * (γ * a + 6 * α * d2 ^ 2 * c4 - 2 * α * β * b) := by
  ring

private theorem firstVarJ_lin3_arith (γ α β a b c4 d0 d1 d2 c0 c1 c2 f0 f1 f2 : ℝ) :
    γ * (a * (d0 * c0 + d1 * c1 + d2 * c2)) +
      2 * α *
        ((d0 ^ 3 * c0 * c4 - β * d0 * c0 * b) + (d1 ^ 3 * c1 * c4 - β * d1 * c1 * b) +
          (d2 ^ 3 * c2 * c4 - β * d2 * c2 * b)) -
      b * (c0 * f0 + c1 * f1 + c2 * f2) =
      γ * a * (d0 * c0 + d1 * c1 + d2 * c2) +
        2 * α * (c4 * (d0 ^ 3 * c0 + d1 ^ 3 * c1 + d2 ^ 3 * c2) -
          β * b * (d0 * c0 + d1 * c1 + d2 * c2)) -
        b * (c0 * f0 + c1 * f1 + c2 * f2) := by
  ring

private theorem primalJ_lin3_arith (γ α β a b c4 d0 d1 d2 f0 f1 f2 C0 : ℝ) :
    (γ / 2) * (a * (d0 * d0 + d1 * d1 + d2 * d2)) +
      (α / 2) * (C0 + ((d0 ^ 4 * c4 - 2 * β * d0 ^ 2 * b) +
        (d1 ^ 4 * c4 - 2 * β * d1 ^ 2 * b) + (d2 ^ 4 * c4 - 2 * β * d2 ^ 2 * b))) -
      b * (d0 * f0 + d1 * f1 + d2 * f2) =
      (α / 2) * C0 + ((γ / 2) * a * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) +
        (α / 2) * ((d0 ^ 4 + d1 ^ 4 + d2 ^ 4) * c4 - 2 * β * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) * b) -
        b * (d0 * f0 + d1 * f1 + d2 * f2)) := by
  ring

private theorem firstVarG_of_firstVarJ_zero_arith {fj fg qf ivf ivv : ℝ}
    (hfj0 : fj = 0) (hfj : fj = -(qf + ivf) + fg) (hqf : qf = ivv - ivf) :
    fg = ivv := by
  linarith

private theorem le_half_quad_add_primalJ_arith {m q j : ℝ} (hq : 0 ≤ q) (hj : m ≤ j) :
    m ≤ (1 / 2 : ℝ) * q + j := by
  linarith

private theorem disjoint3_secondVarJ_integrand_eq (α β d0 d1 d2 c0 c1 c2 v0 v1 v2 : ℝ)
    (h01 : v0 = 0 ∨ v1 = 0) (h02 : v0 = 0 ∨ v2 = 0) (h12 : v1 = 0 ∨ v2 = 0) :
    (6 * α * (d0 * v0 + d1 * v1 + d2 * v2) ^ 2 - 2 * α * β) *
        (c0 * v0 + c1 * v1 + c2 * v2) ^ 2 =
      (6 * α * d0 ^ 2 * c0 ^ 2 * v0 ^ 4 - 2 * α * β * c0 ^ 2 * v0 ^ 2) +
        (6 * α * d1 ^ 2 * c1 ^ 2 * v1 ^ 4 - 2 * α * β * c1 ^ 2 * v1 ^ 2) +
        (6 * α * d2 ^ 2 * c2 ^ 2 * v2 ^ 4 - 2 * α * β * c2 ^ 2 * v2 ^ 2) := by
  rcases h01 with rfl | rfl
  · rcases h12 with rfl | rfl <;> ring
  · rcases h02 with rfl | rfl <;> ring

private theorem disjoint3_firstVarJ_integrand_eq (β d0 d1 d2 c0 c1 c2 v0 v1 v2 : ℝ)
    (h01 : v0 = 0 ∨ v1 = 0) (h02 : v0 = 0 ∨ v2 = 0) (h12 : v1 = 0 ∨ v2 = 0) :
    ((d0 * v0 + d1 * v1 + d2 * v2) ^ 2 - β) * (d0 * v0 + d1 * v1 + d2 * v2) *
        (c0 * v0 + c1 * v1 + c2 * v2) =
      (d0 ^ 3 * c0 * v0 ^ 4 - β * d0 * c0 * v0 ^ 2) +
        (d1 ^ 3 * c1 * v1 ^ 4 - β * d1 * c1 * v1 ^ 2) +
        (d2 ^ 3 * c2 * v2 ^ 4 - β * d2 * c2 * v2 ^ 2) := by
  rcases h01 with rfl | rfl
  · rcases h12 with rfl | rfl <;> ring
  · rcases h02 with rfl | rfl <;> ring

private theorem disjoint3_primalJ_integrand_eq (β d0 d1 d2 v0 v1 v2 : ℝ)
    (h01 : v0 = 0 ∨ v1 = 0) (h02 : v0 = 0 ∨ v2 = 0) (h12 : v1 = 0 ∨ v2 = 0) :
    ((d0 * v0 + d1 * v1 + d2 * v2) ^ 2 - β) ^ 2 =
      β ^ 2 + ((d0 ^ 4 * v0 ^ 4 - 2 * β * d0 ^ 2 * v0 ^ 2) +
        (d1 ^ 4 * v1 ^ 4 - 2 * β * d1 ^ 2 * v1 ^ 2) +
        (d2 ^ 4 * v2 ^ 4 - 2 * β * d2 ^ 2 * v2 ^ 2)) := by
  rcases h01 with rfl | rfl
  · rcases h12 with rfl | rfl <;> ring
  · rcases h02 with rfl | rfl <;> ring

private theorem disjoint3_prod_nonneg (d0 d1 d2 f0 f1 f2 v0 v1 v2 : ℝ)
    (h01 : v0 = 0 ∨ v1 = 0) (h02 : v0 = 0 ∨ v2 = 0) (h12 : v1 = 0 ∨ v2 = 0)
    (hf0 : f0 = 0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    0 ≤ (d0 * v0 + d1 * v1 + d2 * v2) * (f0 * v0 + f1 * v1 + f2 * v2) := by
  subst hf0
  rcases h01 with rfl | rfl
  · rcases h12 with rfl | rfl
    · simp only [mul_zero, zero_add]
      nlinarith [sq_nonneg v2, mul_nonneg hd2 hf2]
    · simp only [mul_zero, zero_add, add_zero]
      nlinarith [sq_nonneg v1, mul_nonneg hd1 hf1]
  · rcases h02 with rfl | rfl
    · simp only [mul_zero, zero_add]
      nlinarith [sq_nonneg v2, mul_nonneg hd2 hf2]
    · simp only [mul_zero, zero_mul, add_zero]
      exact le_refl (0 : ℝ)

private theorem params_arith {a b c4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc4 : 0 < c4) :
    0 < c4 / a ∧ (0 : ℝ) < 1 ∧ 0 < 5 * c4 / (2 * b) ∧ 0 < 6 * c4 / b ∧
      2 * 1 * (5 * c4 / (2 * b)) < 6 * c4 / b ∧
      (6 * c4 / b) * b - (c4 / a) * a = 5 * c4 ∧ 0 < 5 * c4 := by
  have hγ : 0 < c4 / a := div_pos hc4 ha
  have hβ : 0 < 5 * c4 / (2 * b) := by positivity
  have hK : 0 < 6 * c4 / b := by positivity
  have h2βK : 2 * 1 * (5 * c4 / (2 * b)) < 6 * c4 / b := by
    have hdiff : 6 * c4 / b - 2 * 1 * (5 * c4 / (2 * b)) = c4 / b := by
      field_simp [hb.ne']
      ring
    linarith [div_pos hc4 hb]
  have hKb : (6 * c4 / b) * b - (c4 / a) * a = 5 * c4 := by
    field_simp [ha.ne', hb.ne']
    ring
  exact ⟨hγ, zero_lt_one, hβ, hK, h2βK, hKb, by positivity⟩

private theorem hasPosDefQuadF_arith {c4 c0 c1 : ℝ} (hc4 : 0 < c4)
    (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    0 < 5 * c4 * ((c0 - 3 / 2 * c1) * (c0 - 3 / 2 * c1) +
      (2 * c0 + 3 / 2 * c1) * (2 * c0 + 3 / 2 * c1) + c1 * c1) := by
  have hsum : 0 < (c0 - 3 / 2 * c1) * (c0 - 3 / 2 * c1) +
      (2 * c0 + 3 / 2 * c1) * (2 * c0 + 3 / 2 * c1) + c1 * c1 := by
    by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := hne.resolve_right (not_not.mpr hc1)
      rw [hc1]
      have h0 : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0
      nlinarith
    · have h1 : 0 < c1 ^ 2 := sq_pos_of_ne_zero hc1
      nlinarith [sq_nonneg (c0 - 3 / 2 * c1), sq_nonneg (2 * c0 + 3 / 2 * c1)]
  exact mul_pos (by positivity) hsum

private theorem zero_secondVarJ_u0_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc4 : 0 < c4) :
    let γ := c4 / a
    let β := 5 * c4 / (2 * b)
    ¬ (0 ≤ 1 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) +
      2 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) +
      0 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b)) := by
  intro γ β
  have heq : 1 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) +
      2 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) +
      0 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) = -20 * c4 := by
    dsimp [γ, β]
    field_simp [ha, hb]
    ring
  linarith

private theorem u0_secondVarJ_pos_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc4 : 0 < c4) {c0 c1 : ℝ} (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    let γ := c4 / a
    let β := 5 * c4 / (2 * b)
    0 < (c0 - 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * 1 ^ 2 * c4 - 2 * 1 * β * b) +
      (2 * c0 + 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * 2 ^ 2 * c4 - 2 * 1 * β * b) +
      c1 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) := by
  intro γ β
  have heq : (c0 - 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * 1 ^ 2 * c4 - 2 * 1 * β * b) +
      (2 * c0 + 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * 2 ^ 2 * c4 - 2 * 1 * β * b) +
      c1 ^ 2 * (γ * a + 6 * 1 * 0 ^ 2 * c4 - 2 * 1 * β * b) =
      (c4 / 82) * ((82 * c0 + 57 * c1) ^ 2 + 482 * c1 ^ 2) := by
    dsimp [γ, β]
    field_simp [ha, hb]
    ring
  have hpos : 0 < (82 * c0 + 57 * c1) ^ 2 + 482 * c1 ^ 2 := by
    by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := hne.resolve_right (not_not.mpr hc1)
      rw [hc1, mul_zero, add_zero]
      have h0 : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0
      nlinarith
    · have h1 : 0 < c1 ^ 2 := sq_pos_of_ne_zero hc1
      nlinarith [sq_nonneg (82 * c0 + 57 * c1)]
  rw [heq]
  exact mul_pos (div_pos hc4 (by norm_num)) hpos

private theorem u1_secondVarJ_pos_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc4 : 0 < c4) {c0 c1 : ℝ} (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    let γ := c4 / a
    let β := 5 * c4 / (2 * b)
    0 < (c0 - 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * (-3 / 2 : ℝ) ^ 2 * c4 - 2 * 1 * β * b) +
      (2 * c0 + 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * (3 / 2 : ℝ) ^ 2 * c4 - 2 * 1 * β * b) +
      c1 ^ 2 * (γ * a + 6 * 1 * 1 ^ 2 * c4 - 2 * 1 * β * b) := by
  intro γ β
  have heq :
      (c0 - 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * (-3 / 2 : ℝ) ^ 2 * c4 - 2 * 1 * β * b) +
        (2 * c0 + 3 / 2 * c1) ^ 2 * (γ * a + 6 * 1 * (3 / 2 : ℝ) ^ 2 * c4 - 2 * 1 * β * b) +
        c1 ^ 2 * (γ * a + 6 * 1 * 1 ^ 2 * c4 - 2 * 1 * β * b) =
      c4 * ((19 / 2) * (c0 - 3 / 2 * c1) ^ 2 + (19 / 2) * (2 * c0 + 3 / 2 * c1) ^ 2 +
        2 * c1 ^ 2) := by
    dsimp [γ, β]
    field_simp [ha, hb]
    ring
  have hpos : 0 < (19 / 2) * (c0 - 3 / 2 * c1) ^ 2 + (19 / 2) * (2 * c0 + 3 / 2 * c1) ^ 2 +
      2 * c1 ^ 2 := by
    by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := hne.resolve_right (not_not.mpr hc1)
      rw [hc1]
      have h0 : 0 < c0 ^ 2 := sq_pos_of_ne_zero hc0
      nlinarith
    · have h1 : 0 < c1 ^ 2 := sq_pos_of_ne_zero hc1
      nlinarith [sq_nonneg (c0 - 3 / 2 * c1), sq_nonneg (2 * c0 + 3 / 2 * c1)]
  rw [heq]
  exact mul_pos hc4 hpos

private theorem resolvent_u0_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p0 p1 p2 : ℝ) :
    let γ := c4 / a
    let K := 6 * c4 / b
    (K * b - γ * a) * (1 * p0 + 2 * p1 + 0 * p2) =
      (5 * c4 / b) * (b * (1 * p0 + 2 * p1 + 0 * p2)) := by
  intro γ K
  dsimp [γ, K]
  field_simp [ha, hb]
  ring

private theorem firstVarJ_u0_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c0 c1 : ℝ) :
    let γ := c4 / a
    let β := 5 * c4 / (2 * b)
    γ * a * (1 * (c0 - 3 / 2 * c1) + 2 * (2 * c0 + 3 / 2 * c1) + 0 * c1) +
      2 * 1 * (c4 * (1 ^ 3 * (c0 - 3 / 2 * c1) + 2 ^ 3 * (2 * c0 + 3 / 2 * c1) + 0 ^ 3 * c1) -
        β * b * (1 * (c0 - 3 / 2 * c1) + 2 * (2 * c0 + 3 / 2 * c1) + 0 * c1)) -
      b * ((c0 - 3 / 2 * c1) * 0 + (2 * c0 + 3 / 2 * c1) * (7 * (c4 / b)) +
        c1 * ((9 / 2) * (c4 / b))) = 0 := by
  intro γ β
  dsimp [γ, β]
  field_simp [ha, hb]
  ring

private theorem primalJ_u1_lt_u0_arith {a b c4 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc4 : 0 < c4) (C0 : ℝ) :
    let γ := c4 / a
    let β := 5 * c4 / (2 * b)
    (1 / 2) * C0 + ((γ / 2) * a * ((-3 / 2 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2 + 1 ^ 2) +
      (1 / 2) * (((-3 / 2 : ℝ) ^ 4 + (3 / 2 : ℝ) ^ 4 + 1 ^ 4) * c4 -
        2 * β * ((-3 / 2 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2 + 1 ^ 2) * b) -
      b * ((-3 / 2 : ℝ) * 0 + (3 / 2 : ℝ) * (7 * (c4 / b)) + 1 * ((9 / 2) * (c4 / b)))) <
    (1 / 2) * C0 + ((γ / 2) * a * (1 ^ 2 + 2 ^ 2 + 0 ^ 2) +
      (1 / 2) * ((1 ^ 4 + 2 ^ 4 + 0 ^ 4) * c4 - 2 * β * (1 ^ 2 + 2 ^ 2 + 0 ^ 2) * b) -
      b * (1 * 0 + 2 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b)))) := by
  intro γ β
  have hdiff :
      ((1 / 2) * C0 + ((γ / 2) * a * (1 ^ 2 + 2 ^ 2 + 0 ^ 2) +
        (1 / 2) * ((1 ^ 4 + 2 ^ 4 + 0 ^ 4) * c4 - 2 * β * (1 ^ 2 + 2 ^ 2 + 0 ^ 2) * b) -
        b * (1 * 0 + 2 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b))))) -
      ((1 / 2) * C0 + ((γ / 2) * a * ((-3 / 2 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2 + 1 ^ 2) +
        (1 / 2) * (((-3 / 2 : ℝ) ^ 4 + (3 / 2 : ℝ) ^ 4 + 1 ^ 4) * c4 -
          2 * β * ((-3 / 2 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2 + 1 ^ 2) * b) -
        b * ((-3 / 2 : ℝ) * 0 + (3 / 2 : ℝ) * (7 * (c4 / b)) +
          1 * ((9 / 2) * (c4 / b))))) = (79 / 16) * c4 := by
    dsimp [γ, β]
    field_simp [ha, hb]
    ring
  linarith

private theorem nonzero_of_b_mul_pos {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (h0 : b * s = 0) :
    False := by
  linarith [mul_pos hb hs]

private theorem inner_f_e1_pos_arith {b c4 : ℝ} (hb : 0 < b) (hc4 : 0 < c4)
    (h0 : b * (0 * 0 + 1 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b))) = 0) : False := by
  have heq : b * (0 * 0 + 1 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b))) = 7 * c4 := by
    field_simp [hb.ne']; ring
  linarith

private theorem inner_v1Hat_e0_pos_arith {b c4 : ℝ} (hb : 0 < b) (hc4 : 0 < c4)
    (h0 : (5 * c4 / b) * (b * (1 * 1 + 0 * 2 + 0 * 0)) +
      b * (1 * 0 + 0 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b))) = 0) : False := by
  have heq : (5 * c4 / b) * (b * (1 * 1 + 0 * 2 + 0 * 0)) +
      b * (1 * 0 + 0 * (7 * (c4 / b)) + 0 * ((9 / 2) * (c4 / b))) = 5 * c4 := by
    field_simp [hb.ne']; ring
  linarith

/-! ### Private Three-Bump Integrals and Energy Computations -/

private structure ThreeBumpProps {Omega : Opens Euclidean3} (e0 e1 e2 : PrimalSpace Omega)
    (a b c4 : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc4 : 0 < c4
  ha0 : ∫ x, ‖primalGradient e0 x‖ ^ 2 ∂(domainMeasure Omega) = a
  ha1 : ∫ x, ‖primalGradient e1 x‖ ^ 2 ∂(domainMeasure Omega) = a
  ha2 : ∫ x, ‖primalGradient e2 x‖ ^ 2 ∂(domainMeasure Omega) = a
  hb0 : ∫ x, (primalValue e0 x) ^ 2 ∂(domainMeasure Omega) = b
  hb1 : ∫ x, (primalValue e1 x) ^ 2 ∂(domainMeasure Omega) = b
  hb2 : ∫ x, (primalValue e2 x) ^ 2 ∂(domainMeasure Omega) = b
  hc0 : ∫ x, (primalValue e0 x) ^ 4 ∂(domainMeasure Omega) = c4
  hc1 : ∫ x, (primalValue e1 x) ^ 4 ∂(domainMeasure Omega) = c4
  hc2 : ∫ x, (primalValue e2 x) ^ 4 ∂(domainMeasure Omega) = c4
  hdisj01 : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0 x = 0 ∨ primalValue e1 x = 0
  hdisj02 : ∀ᵐ x ∂(domainMeasure Omega), primalValue e0 x = 0 ∨ primalValue e2 x = 0
  hdisj12 : ∀ᵐ x ∂(domainMeasure Omega), primalValue e1 x = 0 ∨ primalValue e2 x = 0
  hiv01 : inner ℝ (primalValue e0) (primalValue e1) = 0
  hiv02 : inner ℝ (primalValue e0) (primalValue e2) = 0
  hiv12 : inner ℝ (primalValue e1) (primalValue e2) = 0
  hig01 : inner ℝ (primalGradient e0) (primalGradient e1) = 0
  hig02 : inner ℝ (primalGradient e0) (primalGradient e2) = 0
  hig12 : inner ℝ (primalGradient e1) (primalGradient e2) = 0

private theorem exists_three_bump_props_ballDomain :
    ∃ (e0 e1 e2 : PrimalSpace (ballDomain 0 1)) (a b c4 : ℝ),
      ThreeBumpProps e0 e1 e2 a b c4 := by
  obtain ⟨e, _, a, b, c4, ha, hb, hc4, _, ha_eq, hb_eq, hc4_eq, hdisj, _, hiv, hig, _, _, _⟩ :=
    exists_four_disjoint_congruent_bumps_ballDomain
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  exact ⟨e 0, e 1, e 2, a, b, c4,
    ⟨ha, hb, hc4, ha_eq 0, ha_eq 1, ha_eq 2, hb_eq 0, hb_eq 1, hb_eq 2,
      hc4_eq 0, hc4_eq 1, hc4_eq 2, hdisj 0 1 h01, hdisj 0 2 h02, hdisj 1 2 h12,
      hiv 0 1 h01, hiv 0 2 h02, hiv 1 2 h12, hig 0 1 h01, hig 0 2 h02, hig 1 2 h12⟩⟩

private structure SpanCounterexampleProps {Omega : Opens Euclidean3}
    (e0 e1 e2 : PrimalSpace Omega) (Uh : Submodule ℝ (PrimalSpace Omega))
    (u0 u1 : Uh) : Prop where
  fin : FiniteDimensional ℝ Uh
  hu0 : u0.1 = e0 + (2 : ℝ) • e1
  hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2
  hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1

private theorem exists_span_counterexample_subspace {Omega : Opens Euclidean3}
    (e0 e1 e2 : PrimalSpace Omega) :
    ∃ (Uh : Submodule ℝ (PrimalSpace Omega)) (u0 u1 : Uh),
      SpanCounterexampleProps e0 e1 e2 Uh u0 u1 := by
  let u0_val := e0 + (2 : ℝ) • e1
  let u1_val := (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2
  let Uh := Submodule.span ℝ ({u0_val, u1_val} : Set (PrimalSpace Omega))
  have hfin : FiniteDimensional ℝ Uh :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.insert u0_val (Set.finite_singleton u1_val))
  let u0 : Uh := ⟨u0_val, Submodule.subset_span (Set.mem_insert u0_val {u1_val})⟩
  let u1 : Uh :=
    ⟨u1_val, Submodule.subset_span (Set.mem_insert_of_mem u0_val (Set.mem_singleton u1_val))⟩
  exact ⟨Uh, u0, u1, ⟨hfin, rfl, rfl, span_pair_decomp u0 u1 rfl rfl⟩⟩

private theorem integrable_primalValue_pow_two {Omega : Opens Euclidean3}
    (u : PrimalSpace Omega) :
    Integrable (fun x ↦ (primalValue u x) ^ 2) (domainMeasure Omega) :=
  (Lp.memLp (primalValue u)).integrable_sq

private theorem integrable_primalValue_pow_four {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega) :
    Integrable (fun x ↦ (primalValue u x) ^ 4) (domainMeasure Omega) :=
  ((memLp_primalValue_sq_two hOmega u).integrable_sq).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)

private theorem integrable_bump_quad_sub_sq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) (u : PrimalSpace Omega)
    (A B : ℝ) :
    Integrable (fun x ↦ A * (primalValue u x) ^ 4 - B * (primalValue u x) ^ 2)
      (domainMeasure Omega) :=
  ((integrable_primalValue_pow_four hOmega u).const_mul A).sub
    ((integrable_primalValue_pow_two u).const_mul B)

private theorem integral_bump_quad_sub_sq {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {u : PrimalSpace Omega}
    {b c4 : ℝ} (hb : ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = b)
    (hc4 : ∫ x, (primalValue u x) ^ 4 ∂(domainMeasure Omega) = c4) (A B : ℝ) :
    ∫ x, (A * (primalValue u x) ^ 4 - B * (primalValue u x) ^ 2) ∂(domainMeasure Omega) =
      A * c4 - B * b := by
  have h4 := (integrable_primalValue_pow_four hOmega u).const_mul A
  have h2 := (integrable_primalValue_pow_two u).const_mul B
  rw [integral_sub h4 h2, integral_const_mul, integral_const_mul, hc4, hb]

private theorem primalValue_lin3_ae {Omega : Opens Euclidean3} (e0 e1 e2 : PrimalSpace Omega)
    (d0 d1 d2 : ℝ) :
    ∀ᵐ x ∂(domainMeasure Omega),
      primalValue (d0 • e0 + d1 • e1 + d2 • e2) x =
        d0 * primalValue e0 x + d1 * primalValue e1 x + d2 * primalValue e2 x := by
  filter_upwards
    [Lp.coeFn_add (d0 • primalValue e0 + d1 • primalValue e1) (d2 • primalValue e2),
      Lp.coeFn_add (d0 • primalValue e0) (d1 • primalValue e1),
      Lp.coeFn_smul d0 (primalValue e0), Lp.coeFn_smul d1 (primalValue e1),
      Lp.coeFn_smul d2 (primalValue e2)] with x ha1 ha2 hs0 hs1 hs2
  rw [primalValue_add, primalValue_add, primalValue_smul, primalValue_smul, primalValue_smul,
    ha1, Pi.add_apply, ha2, Pi.add_apply, hs0, Pi.smul_apply, smul_eq_mul,
    hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul]

private theorem dualSpace_lin3_ae {Omega : Opens Euclidean3} (v0 v1 v2 : DualSpace Omega)
    (f0 f1 f2 : ℝ) :
    ∀ᵐ x ∂(domainMeasure Omega),
      (f0 • v0 + f1 • v1 + f2 • v2) x = f0 * v0 x + f1 * v1 x + f2 * v2 x := by
  filter_upwards
    [Lp.coeFn_add (f0 • v0 + f1 • v1) (f2 • v2), Lp.coeFn_add (f0 • v0) (f1 • v1),
      Lp.coeFn_smul f0 v0, Lp.coeFn_smul f1 v1, Lp.coeFn_smul f2 v2]
    with x ha1 ha2 hs0 hs1 hs2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs0, Pi.smul_apply, smul_eq_mul,
    hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul]

private theorem inner_primalValue_lin3_dual {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (d0 d1 d2 c0 c1 c2 : ℝ) :
    inner ℝ (primalValue (d0 • e0 + d1 • e1 + d2 • e2))
        (c0 • primalValue e0 + c1 • primalValue e1 + c2 • primalValue e2) =
      b * (d0 * c0 + d1 * c1 + d2 * c2) := by
  have h00 : inner ℝ (primalValue e0) (primalValue e0) = b := by
    rw [real_inner_self_eq_norm_sq, ← integral_primalValue_sq, hB.hb0]
  have h11 : inner ℝ (primalValue e1) (primalValue e1) = b := by
    rw [real_inner_self_eq_norm_sq, ← integral_primalValue_sq, hB.hb1]
  have h22 : inner ℝ (primalValue e2) (primalValue e2) = b := by
    rw [real_inner_self_eq_norm_sq, ← integral_primalValue_sq, hB.hb2]
  have h10 : inner ℝ (primalValue e1) (primalValue e0) = 0 := by
    rw [real_inner_comm, hB.hiv01]
  have h20 : inner ℝ (primalValue e2) (primalValue e0) = 0 := by
    rw [real_inner_comm, hB.hiv02]
  have h21 : inner ℝ (primalValue e2) (primalValue e1) = 0 := by
    rw [real_inner_comm, hB.hiv12]
  simp only [primalValue_add, primalValue_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [h00, h11, h22, hB.hiv01, hB.hiv02, hB.hiv12, h10, h20, h21]
  exact inner_lin3_arith b d0 d1 d2 c0 c1 c2

private theorem inner_primalValue_lin3 {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (d0 d1 d2 c0 c1 c2 : ℝ) :
    inner ℝ (primalValue (d0 • e0 + d1 • e1 + d2 • e2))
        (primalValue (c0 • e0 + c1 • e1 + c2 • e2)) =
      b * (d0 * c0 + d1 * c1 + d2 * c2) := by
  conv_lhs =>
    rhs
    rw [primalValue_add, primalValue_add, primalValue_smul, primalValue_smul, primalValue_smul]
  exact inner_primalValue_lin3_dual hB d0 d1 d2 c0 c1 c2

private theorem inner_primalGradient_lin3 {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (d0 d1 d2 c0 c1 c2 : ℝ) :
    inner ℝ (primalGradient (d0 • e0 + d1 • e1 + d2 • e2))
        (primalGradient (c0 • e0 + c1 • e1 + c2 • e2)) =
      a * (d0 * c0 + d1 * c1 + d2 * c2) := by
  have h00 : inner ℝ (primalGradient e0) (primalGradient e0) = a := by
    rw [real_inner_self_eq_norm_sq, ← integral_norm_primalGradient_sq, hB.ha0]
  have h11 : inner ℝ (primalGradient e1) (primalGradient e1) = a := by
    rw [real_inner_self_eq_norm_sq, ← integral_norm_primalGradient_sq, hB.ha1]
  have h22 : inner ℝ (primalGradient e2) (primalGradient e2) = a := by
    rw [real_inner_self_eq_norm_sq, ← integral_norm_primalGradient_sq, hB.ha2]
  have h10 : inner ℝ (primalGradient e1) (primalGradient e0) = 0 := by
    rw [real_inner_comm, hB.hig01]
  have h20 : inner ℝ (primalGradient e2) (primalGradient e0) = 0 := by
    rw [real_inner_comm, hB.hig02]
  have h21 : inner ℝ (primalGradient e2) (primalGradient e1) = 0 := by
    rw [real_inner_comm, hB.hig12]
  simp only [primalGradient_add, primalGradient_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [h00, h11, h22, hB.hig01, hB.hig02, hB.hig12, h10, h20, h21]
  exact inner_lin3_arith a d0 d1 d2 c0 c1 c2

private theorem quadFBilin_lin3 {Omega : Opens Euclidean3} {e0 e1 e2 : PrimalSpace Omega}
    {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4) (γ K d0 d1 d2 c0 c1 c2 : ℝ) :
    quadFBilin γ K (d0 • e0 + d1 • e1 + d2 • e2) (c0 • e0 + c1 • e1 + c2 • e2) =
      (K * b - γ * a) * (d0 * c0 + d1 * c1 + d2 * c2) := by
  rw [quadFBilin_def, inner_primalValue_lin3 hB, inner_primalGradient_lin3 hB]
  exact quadFBilin_lin3_arith γ K a b d0 d1 d2 c0 c1 c2

private theorem secondVarJ_lin3 {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {e0 e1 e2 : PrimalSpace Omega}
    {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4) (γ α β d0 d1 d2 c0 c1 c2 : ℝ) :
    secondVarJ γ α β (d0 • e0 + d1 • e1 + d2 • e2) (c0 • e0 + c1 • e1 + c2 • e2) =
      c0 ^ 2 * (γ * a + 6 * α * d0 ^ 2 * c4 - 2 * α * β * b) +
        c1 ^ 2 * (γ * a + 6 * α * d1 ^ 2 * c4 - 2 * α * β * b) +
        c2 ^ 2 * (γ * a + 6 * α * d2 ^ 2 * c4 - 2 * α * β * b) := by
  have hgrad :
      ∫ x, ‖primalGradient (c0 • e0 + c1 • e1 + c2 • e2) x‖ ^ 2 ∂(domainMeasure Omega) =
        a * (c0 * c0 + c1 * c1 + c2 * c2) := by
    rw [integral_norm_primalGradient_sq, ← real_inner_self_eq_norm_sq,
      inner_primalGradient_lin3 hB]
  have hi0 := integrable_bump_quad_sub_sq hOmega e0 (6 * α * d0 ^ 2 * c0 ^ 2) (2 * α * β * c0 ^ 2)
  have hi1 := integrable_bump_quad_sub_sq hOmega e1 (6 * α * d1 ^ 2 * c1 ^ 2) (2 * α * β * c1 ^ 2)
  have hi2 := integrable_bump_quad_sub_sq hOmega e2 (6 * α * d2 ^ 2 * c2 ^ 2) (2 * α * β * c2 ^ 2)
  have hcongr :
      ∫ x, (6 * α * (primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - 2 * α * β) *
          (primalValue (c0 • e0 + c1 • e1 + c2 • e2) x) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, (6 * α * d0 ^ 2 * c0 ^ 2 * (primalValue e0 x) ^ 4 -
            2 * α * β * c0 ^ 2 * (primalValue e0 x) ^ 2) +
          (6 * α * d1 ^ 2 * c1 ^ 2 * (primalValue e1 x) ^ 4 -
            2 * α * β * c1 ^ 2 * (primalValue e1 x) ^ 2) +
          (6 * α * d2 ^ 2 * c2 ^ 2 * (primalValue e2 x) ^ 4 -
            2 * α * β * c2 ^ 2 * (primalValue e2 x) ^ 2) ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [primalValue_lin3_ae e0 e1 e2 d0 d1 d2,
      primalValue_lin3_ae e0 e1 e2 c0 c1 c2, hB.hdisj01, hB.hdisj02, hB.hdisj12]
      with x hdx hcx h01 h02 h12
    rw [hdx, hcx]
    exact disjoint3_secondVarJ_integrand_eq α β d0 d1 d2 c0 c1 c2
      (primalValue e0 x) (primalValue e1 x) (primalValue e2 x) h01 h02 h12
  have hA := integral_add (hi0.add hi1) hi2
  have hB' := integral_add hi0 hi1
  dsimp only [Pi.add_apply] at hA hB'
  have hpot :
      ∫ x, (6 * α * (primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - 2 * α * β) *
          (primalValue (c0 • e0 + c1 • e1 + c2 • e2) x) ^ 2 ∂(domainMeasure Omega) =
        (6 * α * d0 ^ 2 * c0 ^ 2 * c4 - 2 * α * β * c0 ^ 2 * b) +
          (6 * α * d1 ^ 2 * c1 ^ 2 * c4 - 2 * α * β * c1 ^ 2 * b) +
          (6 * α * d2 ^ 2 * c2 ^ 2 * c4 - 2 * α * β * c2 ^ 2 * b) := by
    rw [hcongr, hA, hB', integral_bump_quad_sub_sq hOmega hB.hb0 hB.hc0,
      integral_bump_quad_sub_sq hOmega hB.hb1 hB.hc1,
      integral_bump_quad_sub_sq hOmega hB.hb2 hB.hc2]
  rw [secondVarJ_def, hgrad, hpot]
  exact secondVarJ_lin3_arith γ α β a b c4 d0 d1 d2 c0 c1 c2

private theorem firstVarJ_lin3 {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {e0 e1 e2 : PrimalSpace Omega}
    {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (γ α β d0 d1 d2 c0 c1 c2 f0 f1 f2 : ℝ) :
    firstVarJ γ α β (f0 • primalValue e0 + f1 • primalValue e1 + f2 • primalValue e2)
        (d0 • e0 + d1 • e1 + d2 • e2) (c0 • e0 + c1 • e1 + c2 • e2) =
      γ * a * (d0 * c0 + d1 * c1 + d2 * c2) +
        2 * α * (c4 * (d0 ^ 3 * c0 + d1 ^ 3 * c1 + d2 ^ 3 * c2) -
          β * b * (d0 * c0 + d1 * c1 + d2 * c2)) -
        b * (c0 * f0 + c1 * f1 + c2 * f2) := by
  have hi0 := integrable_bump_quad_sub_sq hOmega e0 (d0 ^ 3 * c0) (β * d0 * c0)
  have hi1 := integrable_bump_quad_sub_sq hOmega e1 (d1 ^ 3 * c1) (β * d1 * c1)
  have hi2 := integrable_bump_quad_sub_sq hOmega e2 (d2 ^ 3 * c2) (β * d2 * c2)
  have hcongr :
      ∫ x, ((primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - β) *
          primalValue (d0 • e0 + d1 • e1 + d2 • e2) x *
          primalValue (c0 • e0 + c1 • e1 + c2 • e2) x ∂(domainMeasure Omega) =
        ∫ x, (d0 ^ 3 * c0 * (primalValue e0 x) ^ 4 - β * d0 * c0 * (primalValue e0 x) ^ 2) +
          (d1 ^ 3 * c1 * (primalValue e1 x) ^ 4 - β * d1 * c1 * (primalValue e1 x) ^ 2) +
          (d2 ^ 3 * c2 * (primalValue e2 x) ^ 4 - β * d2 * c2 * (primalValue e2 x) ^ 2)
          ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [primalValue_lin3_ae e0 e1 e2 d0 d1 d2,
      primalValue_lin3_ae e0 e1 e2 c0 c1 c2, hB.hdisj01, hB.hdisj02, hB.hdisj12]
      with x hdx hcx h01 h02 h12
    rw [hdx, hcx]
    exact disjoint3_firstVarJ_integrand_eq β d0 d1 d2 c0 c1 c2
      (primalValue e0 x) (primalValue e1 x) (primalValue e2 x) h01 h02 h12
  have hA := integral_add (hi0.add hi1) hi2
  have hB' := integral_add hi0 hi1
  dsimp only [Pi.add_apply] at hA hB'
  have hpot :
      ∫ x, ((primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - β) *
          primalValue (d0 • e0 + d1 • e1 + d2 • e2) x *
          primalValue (c0 • e0 + c1 • e1 + c2 • e2) x ∂(domainMeasure Omega) =
        (d0 ^ 3 * c0 * c4 - β * d0 * c0 * b) + (d1 ^ 3 * c1 * c4 - β * d1 * c1 * b) +
          (d2 ^ 3 * c2 * c4 - β * d2 * c2 * b) := by
    rw [hcongr, hA, hB', integral_bump_quad_sub_sq hOmega hB.hb0 hB.hc0,
      integral_bump_quad_sub_sq hOmega hB.hb1 hB.hc1,
      integral_bump_quad_sub_sq hOmega hB.hb2 hB.hc2]
  rw [firstVarJ_def, inner_primalGradient_lin3 hB, inner_primalValue_lin3_dual hB, hpot]
  exact firstVarJ_lin3_arith γ α β a b c4 d0 d1 d2 c0 c1 c2 f0 f1 f2

private theorem primalJ_lin3 {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) {e0 e1 e2 : PrimalSpace Omega}
    {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (γ α β d0 d1 d2 f0 f1 f2 : ℝ) :
    primalJ γ α β (f0 • primalValue e0 + f1 • primalValue e1 + f2 • primalValue e2)
        (d0 • e0 + d1 • e1 + d2 • e2) =
      (α / 2) * ∫ _ : Euclidean3, β ^ 2 ∂(domainMeasure Omega) +
        ((γ / 2) * a * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) +
          (α / 2) * ((d0 ^ 4 + d1 ^ 4 + d2 ^ 4) * c4 -
            2 * β * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) * b) -
          b * (d0 * f0 + d1 * f1 + d2 * f2)) := by
  have : IsFiniteMeasure (domainMeasure Omega) := isFiniteMeasure_domainMeasure_of_isBounded hOmega
  have hgrad :
      ∫ x, ‖primalGradient (d0 • e0 + d1 • e1 + d2 • e2) x‖ ^ 2 ∂(domainMeasure Omega) =
        a * (d0 * d0 + d1 * d1 + d2 * d2) := by
    rw [integral_norm_primalGradient_sq, ← real_inner_self_eq_norm_sq,
      inner_primalGradient_lin3 hB]
  have hc : Integrable (fun _ : Euclidean3 ↦ β ^ 2) (domainMeasure Omega) := integrable_const _
  have hi0 := integrable_bump_quad_sub_sq hOmega e0 (d0 ^ 4) (2 * β * d0 ^ 2)
  have hi1 := integrable_bump_quad_sub_sq hOmega e1 (d1 ^ 4) (2 * β * d1 ^ 2)
  have hi2 := integrable_bump_quad_sub_sq hOmega e2 (d2 ^ 4) (2 * β * d2 ^ 2)
  have hcongr :
      ∫ x, ((primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
        ∫ x, β ^ 2 + ((d0 ^ 4 * (primalValue e0 x) ^ 4 - 2 * β * d0 ^ 2 * (primalValue e0 x) ^ 2) +
          (d1 ^ 4 * (primalValue e1 x) ^ 4 - 2 * β * d1 ^ 2 * (primalValue e1 x) ^ 2) +
          (d2 ^ 4 * (primalValue e2 x) ^ 4 - 2 * β * d2 ^ 2 * (primalValue e2 x) ^ 2))
          ∂(domainMeasure Omega) := by
    refine integral_congr_ae ?_
    filter_upwards [primalValue_lin3_ae e0 e1 e2 d0 d1 d2, hB.hdisj01, hB.hdisj02, hB.hdisj12]
      with x hdx h01 h02 h12
    rw [hdx]
    exact disjoint3_primalJ_integrand_eq β d0 d1 d2
      (primalValue e0 x) (primalValue e1 x) (primalValue e2 x) h01 h02 h12
  have hS := integral_add hc ((hi0.add hi1).add hi2)
  have hA := integral_add (hi0.add hi1) hi2
  have hB' := integral_add hi0 hi1
  dsimp only [Pi.add_apply] at hS hA hB'
  have hpot :
      ∫ x, ((primalValue (d0 • e0 + d1 • e1 + d2 • e2) x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) =
        ∫ _ : Euclidean3, β ^ 2 ∂(domainMeasure Omega) +
          ((d0 ^ 4 * c4 - 2 * β * d0 ^ 2 * b) + (d1 ^ 4 * c4 - 2 * β * d1 ^ 2 * b) +
            (d2 ^ 4 * c4 - 2 * β * d2 ^ 2 * b)) := by
    rw [hcongr, hS, hA, hB', integral_bump_quad_sub_sq hOmega hB.hb0 hB.hc0,
      integral_bump_quad_sub_sq hOmega hB.hb1 hB.hc1,
      integral_bump_quad_sub_sq hOmega hB.hb2 hB.hc2]
  rw [primalJ_def, hgrad, hpot, inner_primalValue_lin3_dual hB]
  exact primalJ_lin3_arith γ α β a b c4 d0 d1 d2 f0 f1 f2 _

private theorem lin3_mem_admissibleCPlus {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {d0 d1 d2 f0 f1 f2 : ℝ} (hf0 : f0 = 0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    d0 • e0 + d1 • e1 + d2 • e2 ∈
      admissibleCPlus (f0 • primalValue e0 + f1 • primalValue e1 + f2 • primalValue e2) := by
  rw [mem_admissibleCPlus_iff]
  filter_upwards [primalValue_lin3_ae e0 e1 e2 d0 d1 d2,
    dualSpace_lin3_ae (primalValue e0) (primalValue e1) (primalValue e2) f0 f1 f2,
    hB.hdisj01, hB.hdisj02, hB.hdisj12] with x hdx hfx h01 h02 h12
  rw [hdx, hfx]
  exact disjoint3_prod_nonneg d0 d1 d2 f0 f1 f2
    (primalValue e0 x) (primalValue e1 x) (primalValue e2 x) h01 h02 h12 hf0 hf1 hf2 hd1 hd2

/-! ### Private Counterexample Assembly Helpers -/

private theorem hasPosDefQuadF_three_bump {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1) :
    HasPosDefQuadF (c4 / a) (6 * c4 / b) Uh := by
  rw [hasPosDefQuadF_iff]
  intro φ hφ
  obtain ⟨c0, c1, heq⟩ := hspan φ
  have hne := ne_zero_pair_of_linearComb hφ heq
  have hKb := (params_arith hB.ha hB.hb hB.hc4).2.2.2.2.2.1
  rw [heq, uh_span_coe_lin3 hu0 hu1 c0 c1, quadFBilin_lin3 hB, hKb]
  exact hasPosDefQuadF_arith hB.hc4 hne

private theorem zero_not_mem_stabilitySetAPlusSub_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 : Uh} (hu0 : u0.1 = e0 + (2 : ℝ) • e1) :
    (0 : Uh) ∉ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh := by
  intro h0
  have hle := (mem_stabilitySetAPlusSub_iff.mp h0) u0
  have h0_coe : (0 : Uh).1 = (0 : PrimalSpace Omega) := rfl
  rw [h0_coe, vec_zero_lin3 e0 e1 e2, hu0, vec_u0_coord_lin3 e0 e1 e2,
    secondVarJ_lin3 hOmega hB] at hle
  exact zero_secondVarJ_u0_arith hB.ha.ne' hB.hb.ne' hB.hc4 hle

private theorem u0_mem_stabilitySetAPlusInteriorSub_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1) :
    u0 ∈ stabilitySetAPlusInteriorSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh := by
  rw [mem_stabilitySetAPlusInteriorSub_iff]
  intro φ hφ
  obtain ⟨c0, c1, heq⟩ := hspan φ
  have hne := ne_zero_pair_of_linearComb hφ heq
  rw [heq, hu0, vec_u0_coord_lin3 e0 e1 e2, uh_span_coe_lin3 hu0 hu1 c0 c1,
    secondVarJ_lin3 hOmega hB]
  exact u0_secondVarJ_pos_arith hB.ha.ne' hB.hb.ne' hB.hc4 hne

private theorem u1_mem_stabilitySetAPlusInteriorSub_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1) :
    u1 ∈ stabilitySetAPlusInteriorSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh := by
  rw [mem_stabilitySetAPlusInteriorSub_iff]
  intro φ hφ
  obtain ⟨c0, c1, heq⟩ := hspan φ
  have hne := ne_zero_pair_of_linearComb hφ heq
  rw [heq, hu1, vec_u1_coord_lin3 e0 e1 e2, uh_span_coe_lin3 hu0 hu1 c0 c1,
    secondVarJ_lin3 hOmega hB]
  exact u1_secondVarJ_pos_arith hB.ha.ne' hB.hb.ne' hB.hc4 hne

private theorem resolvent_u0_three_bump {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1)
    {f v1Hat : DualSpace Omega} (hv1_eq : v1Hat = (5 * c4 / b) • primalValue u0.1 + f) :
    IsQuadFResolvent (c4 / a) (6 * c4 / b) Uh (v1Hat - f) u0 := by
  rw [isQuadFResolvent_iff]
  intro φ
  obtain ⟨c0, c1, heq⟩ := hspan φ
  have hv1f : v1Hat - f = (5 * c4 / b) • primalValue u0.1 := by
    rw [hv1_eq]
    exact add_sub_cancel_right ((5 * c4 / b) • primalValue u0.1) f
  have hu0' : u0.1 = (1 : ℝ) • e0 + (2 : ℝ) • e1 + (0 : ℝ) • e2 :=
    hu0.trans (vec_u0_coord_lin3 e0 e1 e2)
  have hφ' : φ.1 = (c0 - 3 / 2 * c1) • e0 + (2 * c0 + 3 / 2 * c1) • e1 + c1 • e2 := by
    rw [heq]
    exact uh_span_coe_lin3 hu0 hu1 c0 c1
  have hL : quadFBilin (c4 / a) (6 * c4 / b) u0.1 φ.1 =
      (6 * c4 / b * b - c4 / a * a) *
        (1 * (c0 - 3 / 2 * c1) + 2 * (2 * c0 + 3 / 2 * c1) + 0 * c1) := by
    rw [hu0', hφ']
    exact quadFBilin_lin3 hB (c4 / a) (6 * c4 / b) 1 2 0 (c0 - 3 / 2 * c1)
      (2 * c0 + 3 / 2 * c1) c1
  have hR : inner ℝ (v1Hat - f) (primalValue φ.1) =
      (5 * c4 / b) * (b * (1 * (c0 - 3 / 2 * c1) + 2 * (2 * c0 + 3 / 2 * c1) + 0 * c1)) := by
    rw [hv1f, real_inner_smul_left, hu0', hφ']
    exact congrArg ((5 * c4 / b) * ·)
      (inner_primalValue_lin3 hB 1 2 0 (c0 - 3 / 2 * c1) (2 * c0 + 3 / 2 * c1) c1)
  exact hL.trans ((resolvent_u0_arith hB.ha.ne' hB.hb.ne' (c0 - 3 / 2 * c1)
    (2 * c0 + 3 / 2 * c1) c1).trans hR.symm)

private theorem firstVarJ_u0_zero_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1)
    {f : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2) :
    ∀ φ : Uh, firstVarJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 φ.1 = 0 := by
  intro φ
  obtain ⟨c0, c1, heq⟩ := hspan φ
  have hu0' : u0.1 = (1 : ℝ) • e0 + (2 : ℝ) • e1 + (0 : ℝ) • e2 :=
    hu0.trans (vec_u0_coord_lin3 e0 e1 e2)
  have hφ' : φ.1 = (c0 - 3 / 2 * c1) • e0 + (2 * c0 + 3 / 2 * c1) • e1 + c1 • e2 := by
    rw [heq]
    exact uh_span_coe_lin3 hu0 hu1 c0 c1
  rw [hu0', hφ', hf_eq, firstVarJ_lin3 hOmega hB]
  exact firstVarJ_u0_arith hB.ha.ne' hB.hb.ne' c0 c1

private theorem isDualCriticalPoint_three_bump_of_data {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh] {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1)
    (hpos : HasPosDefQuadF (c4 / a) (6 * c4 / b) Uh)
    (hu0_A : u0 ∈ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh)
    {f v1Hat : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2)
    (hv1_eq : v1Hat = (5 * c4 / b) • primalValue u0.1 + f) :
    IsDualCriticalPoint (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh v1Hat u0 := by
  have h2αβK : 2 * 1 * (5 * c4 / (2 * b)) < 6 * c4 / b :=
    (params_arith hB.ha hB.hb hB.hc4).2.2.2.2.1
  have hres := resolvent_u0_three_bump hB hu0 hu1 hspan hv1_eq
  have hfirst := firstVarJ_u0_zero_three_bump hOmega hB hu0 hu1 hspan hf_eq
  have hstat : ∀ φ : Uh,
      firstVarG 1 (5 * c4 / (2 * b)) (6 * c4 / b) u0.1 φ.1 =
        inner ℝ (primalValue φ.1) v1Hat := by
    intro φ
    have h1 := firstVarJ_eq_neg_quadFDeriv_add_firstVarG (c4 / a) 1 (5 * c4 / (2 * b))
      (6 * c4 / b) f u0.1 φ.1
    have h3 := isQuadFResolvent_iff.mp hres φ
    rw [real_inner_comm, inner_sub_right] at h3
    exact firstVarG_of_firstVarJ_zero_arith (hfirst φ) h1 h3
  refine ⟨hres, fun ψ ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ dualJStar (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh
        (v1Hat + t • ψ)) =
      fun t : ℝ ↦ conjugateFStar (c4 / a) (6 * c4 / b) f Uh (v1Hat + t • ψ) -
        conjugateGStar (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) Uh (v1Hat + t • ψ) :=
    funext fun t ↦ dualJStar_def _ _ _ _ _ _ _
  have hsub := (hasDerivAt_conjugateFStar hpos hres ψ).sub
    (conjugateGStar_hasDerivAt_of_strongConvex hOmega zero_le_one h2αβK hu0_A hstat ψ)
  rw [sub_self] at hsub
  rw [hfun]
  exact hsub

private structure NonzeroDualProps {Omega : Opens Euclidean3}
    {Uh : Submodule ℝ (PrimalSpace Omega)} (f v1Hat : DualSpace Omega) (u0 u1 : Uh) : Prop where
  hu0_ne : u0 ≠ 0
  hu1_ne : u1 ≠ 0
  hv1_ne : v1Hat ≠ 0
  hf_ne : f ≠ 0

private theorem nonzero_dual_data_three_bump {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    {f v1Hat : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2)
    (hv1_eq : v1Hat = (5 * c4 / b) • primalValue u0.1 + f) :
    NonzeroDualProps f v1Hat u0 u1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have hval0 : inner ℝ (primalValue u0.1) (primalValue u0.1) = 0 := by
      rw [h0, ZeroMemClass.coe_zero, primalValue_zero, inner_zero_left]
    rw [hu0, vec_u0_coord_lin3 e0 e1 e2, inner_primalValue_lin3 hB] at hval0
    exact nonzero_of_b_mul_pos hB.hb (by norm_num) hval0
  · intro h0
    have hval0 : inner ℝ (primalValue u1.1) (primalValue u1.1) = 0 := by
      rw [h0, ZeroMemClass.coe_zero, primalValue_zero, inner_zero_left]
    rw [hu1, vec_u1_coord_lin3 e0 e1 e2, inner_primalValue_lin3 hB] at hval0
    exact nonzero_of_b_mul_pos hB.hb (by norm_num) hval0
  · intro h0
    have hip0 : inner ℝ (primalValue e0) v1Hat = 0 := by rw [h0, inner_zero_right]
    rw [hv1_eq, inner_add_right, real_inner_smul_right, vec_e0_lin3 e0 e1 e2, hu0,
      vec_u0_coord_lin3 e0 e1 e2, inner_primalValue_lin3 hB, hf_eq,
      inner_primalValue_lin3_dual hB] at hip0
    exact inner_v1Hat_e0_pos_arith hB.hb hB.hc4 hip0
  · intro h0
    have hip0 : inner ℝ (primalValue e1) f = 0 := by rw [h0, inner_zero_right]
    rw [vec_e1_lin3 e0 e1 e2, hf_eq, inner_primalValue_lin3_dual hB] at hip0
    exact inner_f_e1_pos_arith hB.hb hB.hc4 hip0

private structure InfInequalitiesProps {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (f : DualSpace Omega) (u0 : Uh) : Prop where
  hbdd_E : BddBelow (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh))
  hbdd_dual : BddBelow (Set.range (dualJStar γ α β K f Uh))
  hsInf_E_lt : sInf (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) <
    primalJ γ α β f u0.1
  hsInf_dual_lt : sInf (Set.range (dualJStar γ α β K f Uh)) < primalJ γ α β f u0.1

private theorem inf_inequalities_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} [FiniteDimensional ℝ Uh] {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hpos : HasPosDefQuadF (c4 / a) (6 * c4 / b) Uh)
    {f : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2)
    (hu1_E : u1 ∈ admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh) :
    InfInequalitiesProps (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) Uh f u0 := by
  have hpar := params_arith hB.ha hB.hb hB.hc4
  have hJ_lt : primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u1.1 <
      primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 := by
    rw [hu0, hu1, vec_u0_coord_lin3 e0 e1 e2, vec_u1_coord_lin3 e0 e1 e2, hf_eq,
      primalJ_lin3 hOmega hB, primalJ_lin3 hOmega hB]
    exact primalJ_u1_lt_u0_arith hB.ha.ne' hB.hb.ne' hB.hc4 _
  have hbdd_range :=
    bddBelow_range_primalJ hOmega (β := 5 * c4 / (2 * b)) hpar.1.le zero_lt_one f
  have hbdd_E : BddBelow (primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f ''
      (Subtype.val '' admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh)) :=
    hbdd_range.mono (Set.image_subset_range _ _)
  have hbdd_A : BddBelow (primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f ''
      (Subtype.val '' stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh)) :=
    hbdd_range.mono (Set.image_subset_range _ _)
  have hu1_A : u1 ∈ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh :=
    (mem_admissibleEPlusSub_iff.mp hu1_E).1
  have hne_A : (stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh).Nonempty := ⟨u1, hu1_A⟩
  have hbdd_dual : BddBelow (Set.range (dualJStar (c4 / a) 1 (5 * c4 / (2 * b))
      (6 * c4 / b) f Uh)) := by
    obtain ⟨m, hm⟩ := hbdd_range
    refine ⟨m, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [dualJStar_eq_sInf_bregman_add_primalJ hOmega hpar.1.le zero_le_one hpar.2.2.2.1 hpos
      hne_A f v]
    refine le_csInf (hne_A.image _) ?_
    rintro _ ⟨u, _, rfl⟩
    have hq0 := quadFBilin_nonneg_of_hasPosDefQuadF hpos (quadFResolvent hpos (v - f) - u)
    rw [Submodule.coe_sub] at hq0
    exact le_half_quad_add_primalJ_arith hq0 (hm ⟨u.1, rfl⟩)
  have hsInf_E_lt :
      sInf (primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f ''
        (Subtype.val '' admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh)) <
      primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 :=
    lt_of_le_of_lt (csInf_le hbdd_E ⟨u1.1, ⟨u1, hu1_E, rfl⟩, rfl⟩) hJ_lt
  have hsInf_dual_lt :
      sInf (Set.range (dualJStar (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh)) <
      primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 := by
    rw [sInf_range_dualJStar_eq_sInf_primalJ_on_APlus hOmega hpar.1.le zero_le_one
      hpar.2.2.2.1 hpos hne_A f]
    exact lt_of_le_of_lt (csInf_le hbdd_A ⟨u1.1, ⟨u1, hu1_A, rfl⟩, rfl⟩) hJ_lt
  exact ⟨hbdd_E, hbdd_dual, hsInf_E_lt, hsInf_dual_lt⟩

private theorem exists_dual_data_three_bump {Omega : Opens Euclidean3}
    (e0 e1 e2 : PrimalSpace Omega) (b c4 : ℝ) {Uh : Submodule ℝ (PrimalSpace Omega)} (u0 : Uh) :
    ∃ f v1Hat : DualSpace Omega,
      f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
        ((9 / 2) * (c4 / b)) • primalValue e2 ∧
      v1Hat = (5 * c4 / b) • primalValue u0.1 + f :=
  ⟨_, _, rfl, rfl⟩

private theorem admissibleEPlusSub_three_bump {Omega : Opens Euclidean3}
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u0 u1 : Uh}
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hu0_A : u0 ∈ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh)
    (hu1_A : u1 ∈ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh)
    {f : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2) :
    u0 ∈ admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh ∧
    u1 ∈ admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh := by
  have hf1_nn : 0 ≤ 7 * (c4 / b) := mul_nonneg (by norm_num) (div_nonneg hB.hc4.le hB.hb.le)
  have hf2_nn : 0 ≤ (9 / 2) * (c4 / b) := mul_nonneg (by norm_num) (div_nonneg hB.hc4.le hB.hb.le)
  have hu0_C : u0 ∈ admissibleCPlusSub f Uh := by
    rw [mem_admissibleCPlusSub_iff, hu0, vec_u0_coord_lin3 e0 e1 e2, hf_eq]
    exact lin3_mem_admissibleCPlus hB rfl hf1_nn hf2_nn (by norm_num) (by norm_num)
  have hu1_C : u1 ∈ admissibleCPlusSub f Uh := by
    rw [mem_admissibleCPlusSub_iff, hu1, vec_u1_coord_lin3 e0 e1 e2, hf_eq]
    exact lin3_mem_admissibleCPlus hB rfl hf1_nn hf2_nn (by norm_num) (by norm_num)
  exact ⟨mem_admissibleEPlusSub_iff.mpr ⟨hu0_A, hu0_C⟩,
    mem_admissibleEPlusSub_iff.mpr ⟨hu1_A, hu1_C⟩⟩

private structure CritAndMemProps {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (f v1Hat : DualSpace Omega) (u0 u1 : Uh) : Prop where
  hpos : HasPosDefQuadF γ K Uh
  hnot0_A : (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh
  hcrit : IsDualCriticalPoint γ α β K f Uh v1Hat u0
  hu0_E : u0 ∈ admissibleEPlusSub γ α β f Uh
  hu0_int : u0 ∈ stabilitySetAPlusInteriorSub γ α β Uh
  hu1_E : u1 ∈ admissibleEPlusSub γ α β f Uh
  hu1_int : u1 ∈ stabilitySetAPlusInteriorSub γ α β Uh

private theorem counterexample_crit_and_mem_three_bump {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3))
    {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ} (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (Uh : Submodule ℝ (PrimalSpace Omega)) [FiniteDimensional ℝ Uh] (u0 u1 : Uh)
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1)
    {f v1Hat : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2)
    (hv1_eq : v1Hat = (5 * c4 / b) • primalValue u0.1 + f) :
    CritAndMemProps (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) Uh f v1Hat u0 u1 := by
  have hpos := hasPosDefQuadF_three_bump hB hu0 hu1 hspan
  have hnot0_A := zero_not_mem_stabilitySetAPlusSub_three_bump hOmega hB hu0
  have hu0_int := u0_mem_stabilitySetAPlusInteriorSub_three_bump hOmega hB hu0 hu1 hspan
  have hu1_int := u1_mem_stabilitySetAPlusInteriorSub_three_bump hOmega hB hu0 hu1 hspan
  have hu0_A := stabilitySetAPlusInteriorSub_subset _ _ _ Uh hu0_int
  have hu1_A := stabilitySetAPlusInteriorSub_subset _ _ _ Uh hu1_int
  have hcrit :=
    isDualCriticalPoint_three_bump_of_data hOmega hB hu0 hu1 hspan hpos hu0_A hf_eq hv1_eq
  have hE := admissibleEPlusSub_three_bump hB hu0 hu1 hu0_A hu1_A hf_eq
  exact ⟨hpos, hnot0_A, hcrit, hE.1, hu0_int, hE.2, hu1_int⟩

private theorem counterexample_fixed_params_three_bump {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ}
    (hB : ThreeBumpProps e0 e1 e2 a b c4)
    (Uh : Submodule ℝ (PrimalSpace Omega)) [hfin : FiniteDimensional ℝ Uh] (u0 u1 : Uh)
    (hu0 : u0.1 = e0 + (2 : ℝ) • e1) (hu1 : u1.1 = (-3 / 2 : ℝ) • e0 + (3 / 2 : ℝ) • e1 + e2)
    (hspan : ∀ φ : Uh, ∃ c0 c1 : ℝ, φ = c0 • u0 + c1 • u1)
    {f v1Hat : DualSpace Omega}
    (hf_eq : f = (0 : ℝ) • primalValue e0 + (7 * (c4 / b)) • primalValue e1 +
      ((9 / 2) * (c4 / b)) • primalValue e2)
    (hv1_eq : v1Hat = (5 * c4 / b) • primalValue u0.1 + f) :
    IsRegularDomain Omega ∧
    FiniteDimensional ℝ Uh ∧
    0 < c4 / a ∧ (0 : ℝ) < 1 ∧ 0 < 5 * c4 / (2 * b) ∧ 0 < 6 * c4 / b ∧
    2 * 1 * (5 * c4 / (2 * b)) < 6 * c4 / b ∧
    HasPosDefQuadF (c4 / a) (6 * c4 / b) Uh ∧
    (0 : Uh) ∉ stabilitySetAPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh ∧
    IsDualCriticalPoint (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh v1Hat u0 ∧
    u0 ∈ admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh ∩
      stabilitySetAPlusInteriorSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh ∧
    u1 ∈ admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh ∩
      stabilitySetAPlusInteriorSub (c4 / a) 1 (5 * c4 / (2 * b)) Uh ∧
    u0 ≠ 0 ∧ u1 ≠ 0 ∧ v1Hat ≠ 0 ∧ f ≠ 0 ∧
    BddBelow (primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f ''
      (Subtype.val '' admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh)) ∧
    BddBelow (Set.range (dualJStar (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh)) ∧
    sInf (primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f ''
      (Subtype.val '' admissibleEPlusSub (c4 / a) 1 (5 * c4 / (2 * b)) f Uh)) <
      primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 ∧
    sInf (Set.range (dualJStar (c4 / a) 1 (5 * c4 / (2 * b)) (6 * c4 / b) f Uh)) <
      primalJ (c4 / a) 1 (5 * c4 / (2 * b)) f u0.1 :=
  let hOmega := hReg.isBounded
  let hpar := params_arith hB.ha hB.hb hB.hc4
  let hCM := counterexample_crit_and_mem_three_bump hOmega hB Uh u0 u1 hu0 hu1 hspan hf_eq hv1_eq
  let hNZ := nonzero_dual_data_three_bump hB hu0 hu1 hf_eq hv1_eq
  let hInf := inf_inequalities_three_bump hOmega hB hu0 hu1 hCM.hpos hf_eq hCM.hu1_E
  ⟨hReg, hfin, hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, hpar.2.2.2.2.1,
    hCM.hpos, hCM.hnot0_A, hCM.hcrit, ⟨hCM.hu0_E, hCM.hu0_int⟩, ⟨hCM.hu1_E, hCM.hu1_int⟩,
    hNZ.hu0_ne, hNZ.hu1_ne, hNZ.hv1_ne, hNZ.hf_ne,
    hInf.hbdd_E, hInf.hbdd_dual, hInf.hsInf_E_lt, hInf.hsInf_dual_lt⟩

private theorem counterexample_of_three_bumps {Omega : Opens Euclidean3}
    (hReg : IsRegularDomain Omega) {e0 e1 e2 : PrimalSpace Omega} {a b c4 : ℝ}
    (hB : ThreeBumpProps e0 e1 e2 a b c4) :
    ∃ (γ α β K : ℝ) (Uh : Submodule ℝ (PrimalSpace Omega))
        (f v1Hat : DualSpace Omega) (u0 u1 : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      IsDualCriticalPoint γ α β K f Uh v1Hat u0 ∧
      u0 ∈ admissibleEPlusSub γ α β f Uh ∩ stabilitySetAPlusInteriorSub γ α β Uh ∧
      u1 ∈ admissibleEPlusSub γ α β f Uh ∩ stabilitySetAPlusInteriorSub γ α β Uh ∧
      u0 ≠ 0 ∧ u1 ≠ 0 ∧ v1Hat ≠ 0 ∧ f ≠ 0 ∧
      BddBelow (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) ∧
      BddBelow (Set.range (dualJStar γ α β K f Uh)) ∧
      sInf (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) <
        primalJ γ α β f u0.1 ∧
      sInf (Set.range (dualJStar γ α β K f Uh)) < primalJ γ α β f u0.1 :=
  (exists_span_counterexample_subspace e0 e1 e2).elim fun Uh hU ↦
    hU.elim fun u0 hu0 ↦ hu0.elim fun u1 hS ↦
      (exists_dual_data_three_bump e0 e1 e2 b c4 u0).elim fun f hf ↦
        hf.elim fun v1Hat hv ↦
          ⟨c4 / a, 1, 5 * c4 / (2 * b), 6 * c4 / b, Uh, f, v1Hat, u0, u1,
            counterexample_fixed_params_three_bump hReg hB Uh (hfin := hS.fin) u0 u1 hS.hu0
              hS.hu1 hS.hspan hv.1 hv.2⟩

/-! ### Main Case-2 Refutation Theorem -/

/-- **Case-2 Refutation of Theorem 2.1 (`main.tex`, lines 187--196) without $0 \in A_h^+$**:
on $\Omega = B(0, 1) \subset \mathbb{R}^3$ and a two-dimensional subspace
$U_h \subset W_0^{1,2}(\Omega)$ spanned by linear combinations of three disjoint congruent smooth
bumps, all standing and local hypotheses of Theorem 2.1 hold ($2\alpha\beta < K$,
$\gamma\nabla^2 + K > \mathbf{0}$ on $U_h$, $(\hat{v}_1^*, u_0)$ is a dual critical point with
$u_0 \in E_h^+ \cap (A_h^+)^0$, and $u_0, u_1, \hat{v}_1^*, f \ne 0$), yet $0 \notin A_h^+$ and
both global infima $\inf_{u \in E_h^+} J(u)$ and $\inf_{v_1^* \in L^2} J^*(v_1^*)$ are strictly
less than $J(u_0)$ (despite both being bounded below). -/
theorem errata_main_duality_principle_false_without_zero_mem :
    let Omega := ballDomain 0 1
    ∃ (γ α β K : ℝ) (Uh : Submodule ℝ (PrimalSpace Omega))
        (f v1Hat : DualSpace Omega) (u0 u1 : Uh),
      IsRegularDomain Omega ∧
      FiniteDimensional ℝ Uh ∧
      0 < γ ∧ 0 < α ∧ 0 < β ∧ 0 < K ∧ 2 * α * β < K ∧
      HasPosDefQuadF γ K Uh ∧
      (0 : Uh) ∉ stabilitySetAPlusSub γ α β Uh ∧
      IsDualCriticalPoint γ α β K f Uh v1Hat u0 ∧
      u0 ∈ admissibleEPlusSub γ α β f Uh ∩ stabilitySetAPlusInteriorSub γ α β Uh ∧
      u1 ∈ admissibleEPlusSub γ α β f Uh ∩ stabilitySetAPlusInteriorSub γ α β Uh ∧
      u0 ≠ 0 ∧ u1 ≠ 0 ∧ v1Hat ≠ 0 ∧ f ≠ 0 ∧
      BddBelow (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) ∧
      BddBelow (Set.range (dualJStar γ α β K f Uh)) ∧
      sInf (primalJ γ α β f '' (Subtype.val '' admissibleEPlusSub γ α β f Uh)) <
        primalJ γ α β f u0.1 ∧
      sInf (Set.range (dualJStar γ α β K f Uh)) < primalJ γ α β f u0.1 :=
  exists_three_bump_props_ballDomain.elim fun _ he0 ↦
    he0.elim fun _ he1 ↦ he1.elim fun _ he2 ↦ he2.elim fun _ ha ↦
      ha.elim fun _ hb ↦ hb.elim fun _ hB ↦
        counterexample_of_three_bumps (isRegularDomain_ballDomain 0 zero_lt_one) hB

end Papers.arxiv_2110_00994
