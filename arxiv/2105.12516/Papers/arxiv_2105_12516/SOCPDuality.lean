module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Second-Order Cone Programming Duality

This module formalizes Appendix A of Mohammad Khosravi and
Roy S. Smith, *On Robustness of Kernel-Based Regularized System Identification*
(`arXiv:2105.12516`), establishing conic duality for the two-cone second-order cone program `(P)`
(`\eqref{eqn:app_SOCP}`) and its dual `(D)` (`\eqref{eqn:app_SOCP_dual}`) over `EuclideanSpace`:

1. **Product Lorentz cone and dual equality operator**:
   `Papers.arxiv_2105_12516.SocpConeSpace`, `Papers.arxiv_2105_12516.socpCone`, self-duality
   `Papers.arxiv_2105_12516.isSelfDual_socpCone`, the continuous linear operator
   `Papers.arxiv_2105_12516.socpDualOp`, its explicit Hilbert adjoint
   `Papers.arxiv_2105_12516.socpDualOp_adjoint_apply`, and the conic cost vector
   `Papers.arxiv_2105_12516.socpConicCost`.
2. **Primal `(P)` and dual `(D)` programs**: `Papers.arxiv_2105_12516.socpPrimalFeasible`,
   `Papers.arxiv_2105_12516.socpDualFeasible`, `Papers.arxiv_2105_12516.socpPrimalOptVal`,
   `Papers.arxiv_2105_12516.socpDualOptVal`, `Papers.arxiv_2105_12516.IsSocpPrimalOptimal`,
   `Papers.arxiv_2105_12516.IsSocpDualOptimal`, `Papers.arxiv_2105_12516.HasSocpPrimalSlater`,
   and `Papers.arxiv_2105_12516.HasSocpDualSlater`.
3. **Exact conic-duality bridge**: identification of `(D)` and `(P)` with
   `ProperCone.primalFeasible` and `ProperCone.dualFeasible` for
   `Papers.arxiv_2105_12516.socpCone` and `Papers.arxiv_2105_12516.socpDualOp`.
4. **Weak duality, Slater strong duality, and KKT optimality**: unconditional weak duality,
   repaired dual-Slater strong duality and primal attainment
   `Papers.arxiv_2105_12516.HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove`,
   primal-Slater strong duality and dual attainment
   `Papers.arxiv_2105_12516.HasSocpPrimalSlater.exists_isSocpDualOptimal_of_dualFeasible_nonempty`
   and combined Slater KKT complementary slackness `Papers.arxiv_2105_12516.socp_kkt_iff` and
   `Papers.arxiv_2105_12516.exists_socp_kkt_of_slater`.
5. **Counterexample and non-vacuity witness**:
   `Papers.arxiv_2105_12516.erratum_appendixA_dual_bounded_primal_infeasible` and
   `Papers.arxiv_2105_12516.socp_strong_duality_witness`.

## Main declarations

- `Papers.arxiv_2105_12516.SocpConeSpace`, `Papers.arxiv_2105_12516.socpCone`,
  `Papers.arxiv_2105_12516.isSelfDual_socpCone`, `Papers.arxiv_2105_12516.mem_socpCone_iff`,
  `Papers.arxiv_2105_12516.mem_interior_socpCone_iff`, `Papers.arxiv_2105_12516.socpDualOp`,
  `Papers.arxiv_2105_12516.socpDualOp_adjoint_apply`, `Papers.arxiv_2105_12516.socpConicCost`.
- `Papers.arxiv_2105_12516.socpPrimalFeasible`, `Papers.arxiv_2105_12516.socpDualFeasible`,
  `Papers.arxiv_2105_12516.socpPrimalOptVal`, `Papers.arxiv_2105_12516.socpDualOptVal`,
  `Papers.arxiv_2105_12516.IsSocpPrimalOptimal`, `Papers.arxiv_2105_12516.IsSocpDualOptimal`,
  `Papers.arxiv_2105_12516.HasSocpPrimalSlater`, `Papers.arxiv_2105_12516.HasSocpDualSlater`.
- `Papers.arxiv_2105_12516.socpDualFeasible_eq_primalFeasible`,
  `Papers.arxiv_2105_12516.neg_mem_dualFeasible_iff_mem_socpPrimalFeasible`,
  `Papers.arxiv_2105_12516.hasSocpDualSlater_iff_hasPrimalSlater`,
  `Papers.arxiv_2105_12516.hasSocpPrimalSlater_iff_hasDualSlater`.
- `Papers.arxiv_2105_12516.socp_weak_duality_of_mem`,
  `Papers.arxiv_2105_12516.socpDualOptVal_le_socpPrimalOptVal`,
  `Papers.arxiv_2105_12516.HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove`,
  `Papers.arxiv_2105_12516.HasSocpPrimalSlater.exists_isSocpDualOptimal_of_dualFeasible_nonempty`,
  `Papers.arxiv_2105_12516.socp_kkt_iff`, `Papers.arxiv_2105_12516.exists_socp_kkt_of_slater`.
- `Papers.arxiv_2105_12516.erratum_appendixA_dual_bounded_primal_infeasible`,
  `Papers.arxiv_2105_12516.socp_strong_duality_witness`.

## Source correspondence

- `appendixA.tex`:
  Primal problem `(P)` (`\eqref{eqn:app_SOCP}`, lines 2–19):
  `Papers.arxiv_2105_12516.socpPrimalFeasible`, `Papers.arxiv_2105_12516.socpPrimalOptVal`,
  `Papers.arxiv_2105_12516.IsSocpPrimalOptimal`, `Papers.arxiv_2105_12516.HasSocpPrimalSlater`.
- Dual problem `(D)` (`\eqref{eqn:app_SOCP_dual}`, lines 20–40):
  `Papers.arxiv_2105_12516.SocpConeSpace`, `Papers.arxiv_2105_12516.socpCone`,
  `Papers.arxiv_2105_12516.socpDualOp`, `Papers.arxiv_2105_12516.socpDualFeasible`,
  `Papers.arxiv_2105_12516.socpDualOptVal`, `Papers.arxiv_2105_12516.IsSocpDualOptimal`,
  `Papers.arxiv_2105_12516.HasSocpDualSlater`.
- Duality statements (line 41): `Papers.arxiv_2105_12516.socp_weak_duality_of_mem`,
  `Papers.arxiv_2105_12516.socpDualOptVal_le_socpPrimalOptVal`,
  `Papers.arxiv_2105_12516.HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove`,
  `Papers.arxiv_2105_12516.HasSocpPrimalSlater.exists_isSocpDualOptimal_of_dualFeasible_nonempty`,
  `Papers.arxiv_2105_12516.exists_socp_kkt_of_slater`.

## Formalization Notes

- `appendixA.tex` (line 41): the text asserts that whenever the
  dual problem `(D)` is feasible and bounded, the primal problem `(P)` is also feasible and
  bounded. This statement discrepancy omits dual Slater strict feasibility
  (`Papers.arxiv_2105_12516.HasSocpDualSlater`): in `n = 1, m = 2, k = 1` with `A = [1; 0]`,
  `d = (0, 1)`, `a = 1`, `B = 0`, `b = 0`, `c = 0`, the dual `(D)` is feasible with constant
  objective value `0` (hence bounded), whereas the primal constraint `‖A x - d‖ ≤ aᵀ x`
  (`√(x₀² + 1) ≤ x₀`) is infeasible
  (`Papers.arxiv_2105_12516.erratum_appendixA_dual_bounded_primal_infeasible`). Adding
  `Papers.arxiv_2105_12516.HasSocpDualSlater` repairs the claim
  (`Papers.arxiv_2105_12516.HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove`).
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma inner_transpose_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Mᵀ.toEuclideanLin z, x⟫_ℝ = ⟪z, M.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  calc
    ∑ i : Fin n, x.ofLp i * (Mᵀ *ᵥ z.ofLp) i
        = (Mᵀ *ᵥ z.ofLp) ⬝ᵥ x.ofLp := by simp only [dotProduct, mul_comm]
    _ = (z.ofLp ᵥ* M) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
    _ = z.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := (Matrix.dotProduct_mulVec z.ofLp M x.ofLp).symm
    _ = ∑ i : Fin m, (M *ᵥ x.ofLp) i * z.ofLp i := by simp only [dotProduct, mul_comm]

/-! ### Product Lorentz cone, dual equality operator, and conic cost vector -/

section ConicSpace

/-- Ambient `L²` Hilbert space `(ℝ × ℝᵐ) × (ℝ × ℝᵏ)` carrying the dual SOCP variables
`((s, z), (t, w))`. -/
abbrev SocpConeSpace (m k : ℕ) : Type :=
  WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ×
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)))

/-- Product of two Lorentz second-order cones in `Papers.arxiv_2105_12516.SocpConeSpace m k`. -/
noncomputable def socpCone (m k : ℕ) : ProperCone ℝ (SocpConeSpace m k) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).prodLp
    (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k)))

/-- Definitional equality for `Papers.arxiv_2105_12516.socpCone`. -/
lemma socpCone_def (m k : ℕ) :
    socpCone m k = (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).prodLp
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k))) := rfl

/-- Membership in `Papers.arxiv_2105_12516.socpCone m k` means `‖z‖ ≤ s` and `‖w‖ ≤ t`. -/
@[simp, grind =] lemma mem_socpCone_iff {m k : ℕ} {u : SocpConeSpace m k} :
    u ∈ socpCone m k ↔ ‖u.fst.snd‖ ≤ u.fst.fst ∧ ‖u.snd.snd‖ ≤ u.snd.fst := by
  rw [socpCone_def, ProperCone.mem_prodLp_iff, ProperCone.mem_secondOrderCone_iff,
    ProperCone.mem_secondOrderCone_iff]

/-- The topological interior of `Papers.arxiv_2105_12516.socpCone m k` consists of
`((s, z), (t, w))` with `‖z‖ < s` and `‖w‖ < t`. -/
theorem mem_interior_socpCone_iff {m k : ℕ} {u : SocpConeSpace m k} :
    u ∈ interior (socpCone m k : Set (SocpConeSpace m k)) ↔
      ‖u.fst.snd‖ < u.fst.fst ∧ ‖u.snd.snd‖ < u.snd.fst := by
  rw [socpCone_def, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_secondOrderCone_iff,
    ProperCone.mem_interior_secondOrderCone_iff]

/-- `Papers.arxiv_2105_12516.socpCone m k` equals its inner dual cone in
`Papers.arxiv_2105_12516.SocpConeSpace m k`. -/
@[simp] theorem innerDual_socpCone (m k : ℕ) :
    ProperCone.innerDual (socpCone m k : Set (SocpConeSpace m k)) = socpCone m k := by
  rw [socpCone_def, ProperCone.innerDual_prodLp, ProperCone.innerDual_secondOrderCone,
    ProperCone.innerDual_secondOrderCone]

/-- `Papers.arxiv_2105_12516.socpCone m k` is self-dual. -/
theorem isSelfDual_socpCone (m k : ℕ) : (socpCone m k).IsSelfDual :=
  ProperCone.isSelfDual_iff.mpr (innerDual_socpCone m k)

/-- `Papers.arxiv_2105_12516.socpCone m k` is salient. -/
theorem isSalient_socpCone (m k : ℕ) : (socpCone m k).IsSalient :=
  (isSelfDual_socpCone m k).isSalient

/-- `Papers.arxiv_2105_12516.socpCone m k` is solid. -/
theorem isSolid_socpCone (m k : ℕ) : (socpCone m k).IsSolid :=
  (isSelfDual_socpCone m k).isSolid

/-- `Papers.arxiv_2105_12516.socpCone m k` is regular. -/
theorem isRegular_socpCone (m k : ℕ) : (socpCone m k).IsRegular :=
  (isSelfDual_socpCone m k).isRegular

/-- Continuous linear operator mapping `((s, z), (t, w))` to
`s • a + Aᵀ.toEuclideanLin z + t • b + Bᵀ.toEuclideanLin w`. -/
noncomputable def socpDualOp {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    SocpConeSpace m k →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
      (WithLp.fstL 2 ℝ _ _)).smulRight a +
    Aᵀ.toEuclideanLin.toContinuousLinearMap.comp
      ((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp (WithLp.fstL 2 ℝ _ _)) +
    ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
      (WithLp.sndL 2 ℝ _ _)).smulRight b +
    Bᵀ.toEuclideanLin.toContinuousLinearMap.comp
      ((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp (WithLp.sndL 2 ℝ _ _))

/-- Definitional equality for `Papers.arxiv_2105_12516.socpDualOp`. -/
lemma socpDualOp_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    socpDualOp A B a b =
      ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
          (WithLp.fstL 2 ℝ _ _)).smulRight a +
        Aᵀ.toEuclideanLin.toContinuousLinearMap.comp
          ((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp (WithLp.fstL 2 ℝ _ _)) +
        ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
          (WithLp.sndL 2 ℝ _ _)).smulRight b +
        Bᵀ.toEuclideanLin.toContinuousLinearMap.comp
          ((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp (WithLp.sndL 2 ℝ _ _)) := rfl

/-- Evaluation formula for `Papers.arxiv_2105_12516.socpDualOp`. -/
@[simp, grind =] lemma socpDualOp_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (u : SocpConeSpace m k) :
    socpDualOp A B a b u =
      u.fst.fst • a + Aᵀ.toEuclideanLin u.fst.snd +
        u.snd.fst • b + Bᵀ.toEuclideanLin u.snd.snd := rfl

/-- Exact Hilbert-space adjoint formula for `Papers.arxiv_2105_12516.socpDualOp`. -/
@[simp, grind =] theorem socpDualOp_adjoint_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b x : EuclideanSpace ℝ (Fin n)) :
    (socpDualOp A B a b).adjoint x =
      WithLp.toLp 2 (WithLp.toLp 2 (⟪a, x⟫_ℝ, A.toEuclideanLin x),
        WithLp.toLp 2 (⟪b, x⟫_ℝ, B.toEuclideanLin x)) := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, socpDualOp_apply]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_smul_left, RCLike.inner_apply, conj_trivial]
  rw [inner_transpose_toEuclideanLin A u.fst.snd x,
    inner_transpose_toEuclideanLin B u.snd.snd x]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  ring

/-- Conic cost vector `((0, -d), (0, 0))` in `Papers.arxiv_2105_12516.SocpConeSpace m k` whose
inner product with `((s, z), (t, w))` equals `-⟪d, z⟫_ℝ`. -/
noncomputable def socpConicCost {m : ℕ} (k : ℕ) (d : EuclideanSpace ℝ (Fin m)) :
    SocpConeSpace m k :=
  WithLp.toLp 2 (WithLp.toLp 2 ((0 : ℝ), -d),
    WithLp.toLp 2 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))

/-- Definitional equality for `Papers.arxiv_2105_12516.socpConicCost`. -/
lemma socpConicCost_def {m : ℕ} (k : ℕ) (d : EuclideanSpace ℝ (Fin m)) :
    socpConicCost k d =
      WithLp.toLp 2 (WithLp.toLp 2 ((0 : ℝ), -d),
        WithLp.toLp 2 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin k)))) := rfl

/-- Inner product of `Papers.arxiv_2105_12516.socpConicCost k d` with `u` equals
`-⟪d, u.fst.snd⟫_ℝ`. -/
lemma inner_socpConicCost_left {m k : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (u : SocpConeSpace m k) :
    ⟪socpConicCost k d, u⟫_ℝ = -⟪d, u.fst.snd⟫_ℝ := by
  rw [socpConicCost_def, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp

/-- Dual slack identity `socpConicCost k d - (socpDualOp A B a b).adjoint (-x)` as an explicit
element of `Papers.arxiv_2105_12516.SocpConeSpace m k`. -/
lemma socpConicCost_sub_adjoint_neg {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpConicCost k d - (socpDualOp A B a b).adjoint (-x) =
      WithLp.toLp 2 (WithLp.toLp 2 (⟪a, x⟫_ℝ, A.toEuclideanLin x - d),
        WithLp.toLp 2 (⟪b, x⟫_ℝ, B.toEuclideanLin x)) := by
  rw [socpDualOp_adjoint_apply, socpConicCost_def]
  refine prodLp_ext (prodLp_ext ?_ ?_) (prodLp_ext ?_ ?_)
  · simp [inner_neg_right]
  · simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_snd, map_neg,
      sub_neg_eq_add, neg_add_eq_sub]
  · simp [inner_neg_right]
  · simp

end ConicSpace

/-! ### Primal `(P)` and dual `(D)` SOCP problems -/

section SocpPrograms

/-- Primal feasible set `{x | ‖A x - d‖ ≤ ⟪a, x⟫_ℝ ∧ ‖B x‖ ≤ ⟪b, x⟫_ℝ}` of `(P)`. -/
def socpPrimalFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖A.toEuclideanLin x - d‖ ≤ ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ ≤ ⟪b, x⟫_ℝ}

/-- Definitional set equality for `Papers.arxiv_2105_12516.socpPrimalFeasible`. -/
lemma socpPrimalFeasible_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    socpPrimalFeasible A B a b d =
      {x | ‖A.toEuclideanLin x - d‖ ≤ ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ ≤ ⟪b, x⟫_ℝ} := rfl

/-- Membership in `Papers.arxiv_2105_12516.socpPrimalFeasible A B a b d` means
`‖A x - d‖ ≤ ⟪a, x⟫_ℝ` and `‖B x‖ ≤ ⟪b, x⟫_ℝ`. -/
@[simp, grind =] lemma mem_socpPrimalFeasible_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ socpPrimalFeasible A B a b d ↔
      ‖A.toEuclideanLin x - d‖ ≤ ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ ≤ ⟪b, x⟫_ℝ := .rfl

/-- Dual feasible set `{u | socpDualOp A B a b u = c ∧ u ∈ socpCone m k}` of `(D)`. -/
def socpDualFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    Set (SocpConeSpace m k) :=
  {u | socpDualOp A B a b u = c ∧ u ∈ socpCone m k}

/-- Definitional set equality for `Papers.arxiv_2105_12516.socpDualFeasible`. -/
lemma socpDualFeasible_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    socpDualFeasible A B a b c = {u | socpDualOp A B a b u = c ∧ u ∈ socpCone m k} := rfl

/-- Membership in `Papers.arxiv_2105_12516.socpDualFeasible A B a b c` means
`socpDualOp A B a b u = c` and `u ∈ socpCone m k`. -/
@[simp, grind =] lemma mem_socpDualFeasible_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    {u : SocpConeSpace m k} :
    u ∈ socpDualFeasible A B a b c ↔ socpDualOp A B a b u = c ∧ u ∈ socpCone m k := .rfl

/-- Coordinatewise characterization of `Papers.arxiv_2105_12516.socpDualFeasible`. -/
theorem mem_socpDualFeasible_iff_coords {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    {u : SocpConeSpace m k} :
    u ∈ socpDualFeasible A B a b c ↔
      Aᵀ.toEuclideanLin u.fst.snd + Bᵀ.toEuclideanLin u.snd.snd +
        u.fst.fst • a + u.snd.fst • b = c ∧
        ‖u.fst.snd‖ ≤ u.fst.fst ∧ ‖u.snd.snd‖ ≤ u.snd.fst := by
  rw [mem_socpDualFeasible_iff, socpDualOp_apply, mem_socpCone_iff]
  constructor <;> rintro ⟨heq, h1, h2⟩ <;> exact ⟨by rw [← heq]; abel, h1, h2⟩

/-- Explicit tuple characterization of `Papers.arxiv_2105_12516.socpDualFeasible`. -/
theorem mem_socpDualFeasible_toLp_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (s t : ℝ) (z : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin k)) :
    WithLp.toLp 2 (WithLp.toLp 2 (s, z), WithLp.toLp 2 (t, w)) ∈
        socpDualFeasible A B a b c ↔
      Aᵀ.toEuclideanLin z + Bᵀ.toEuclideanLin w + s • a + t • b = c ∧
        ‖z‖ ≤ s ∧ ‖w‖ ≤ t := by
  rw [mem_socpDualFeasible_iff_coords]
  simp

/-- Primal optimal value `inf_{x ∈ socpPrimalFeasible A B a b d} ⟪c, x⟫_ℝ` in `EReal` (`⊤` when
infeasible). -/
noncomputable def socpPrimalOptVal {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) : EReal :=
  sInf ((fun x ↦ (⟪c, x⟫_ℝ : EReal)) '' socpPrimalFeasible A B a b d)

/-- Definitional `sInf` formula for `Papers.arxiv_2105_12516.socpPrimalOptVal`. -/
lemma socpPrimalOptVal_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    socpPrimalOptVal A B a b c d =
      sInf ((fun x ↦ (⟪c, x⟫_ℝ : EReal)) '' socpPrimalFeasible A B a b d) := rfl

/-- When the primal feasible set is empty, `Papers.arxiv_2105_12516.socpPrimalOptVal` equals
`⊤`. -/
theorem socpPrimalOptVal_eq_top_of_empty {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (h : socpPrimalFeasible A B a b d = ∅) :
    socpPrimalOptVal A B a b c d = ⊤ := by
  simp [socpPrimalOptVal_def, h]

/-- Universal lower-bound characterization of `Papers.arxiv_2105_12516.socpPrimalOptVal` in
`EReal`. -/
theorem le_socpPrimalOptVal_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {v : EReal} :
    v ≤ socpPrimalOptVal A B a b c d ↔
      ∀ x ∈ socpPrimalFeasible A B a b d, v ≤ (⟪c, x⟫_ℝ : EReal) := by
  rw [socpPrimalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every primal feasible point upper-bounds `Papers.arxiv_2105_12516.socpPrimalOptVal`. -/
theorem socpPrimalOptVal_le_of_mem {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c x : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} (hx : x ∈ socpPrimalFeasible A B a b d) :
    socpPrimalOptVal A B a b c d ≤ (⟪c, x⟫_ℝ : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Nonemptiness of the primal feasible set implies `socpPrimalOptVal < ⊤`. -/
theorem socpPrimalOptVal_lt_top_of_nonempty {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} (hP : (socpPrimalFeasible A B a b d).Nonempty) :
    socpPrimalOptVal A B a b c d < ⊤ :=
  let ⟨x, hx⟩ := hP; (socpPrimalOptVal_le_of_mem hx).trans_lt (EReal.coe_lt_top ⟪c, x⟫_ℝ)

/-- Dual optimal value `sup_{u ∈ socpDualFeasible A B a b c} ⟪d, u.fst.snd⟫_ℝ` in `EReal` (`⊥`
when infeasible). -/
noncomputable def socpDualOptVal {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) : EReal :=
  sSup ((fun u : SocpConeSpace m k ↦ (⟪d, u.fst.snd⟫_ℝ : EReal)) '' socpDualFeasible A B a b c)

/-- Definitional `sSup` formula for `Papers.arxiv_2105_12516.socpDualOptVal`. -/
lemma socpDualOptVal_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    socpDualOptVal A B a b c d =
      sSup ((fun u : SocpConeSpace m k ↦ (⟪d, u.fst.snd⟫_ℝ : EReal)) ''
        socpDualFeasible A B a b c) := rfl

/-- When the dual feasible set is empty, `Papers.arxiv_2105_12516.socpDualOptVal` equals `⊥`. -/
theorem socpDualOptVal_eq_bot_of_empty {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (h : socpDualFeasible A B a b c = ∅) :
    socpDualOptVal A B a b c d = ⊥ := by
  simp [socpDualOptVal_def, h]

/-- Universal upper-bound characterization of `Papers.arxiv_2105_12516.socpDualOptVal` in
`EReal`. -/
theorem socpDualOptVal_le_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {v : EReal} :
    socpDualOptVal A B a b c d ≤ v ↔
      ∀ u ∈ socpDualFeasible A B a b c, (⟪d, u.fst.snd⟫_ℝ : EReal) ≤ v := by
  rw [socpDualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Every dual feasible point lower-bounds `Papers.arxiv_2105_12516.socpDualOptVal`. -/
theorem le_socpDualOptVal_of_mem {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {u : SocpConeSpace m k}
    (hu : u ∈ socpDualFeasible A B a b c) :
    (⟪d, u.fst.snd⟫_ℝ : EReal) ≤ socpDualOptVal A B a b c d :=
  le_sSup ⟨u, hu, rfl⟩

/-- Nonemptiness of the dual feasible set implies `⊥ < socpDualOptVal`. -/
theorem bot_lt_socpDualOptVal_of_nonempty {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} (hD : (socpDualFeasible A B a b c).Nonempty) :
    ⊥ < socpDualOptVal A B a b c d :=
  let ⟨u, hu⟩ := hD
  (EReal.bot_lt_coe ⟪d, u.fst.snd⟫_ℝ).trans_le (le_socpDualOptVal_of_mem hu)

/-- A vector `x` is primal optimal for `(P)` if it is primal feasible and minimizes `⟪c, x⟫_ℝ`
over `Papers.arxiv_2105_12516.socpPrimalFeasible A B a b d`. -/
def IsSocpPrimalOptimal {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ socpPrimalFeasible A B a b d ∧
    ∀ x' ∈ socpPrimalFeasible A B a b d, ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2105_12516.IsSocpPrimalOptimal`. -/
lemma isSocpPrimalOptimal_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsSocpPrimalOptimal A B a b c d x =
      (x ∈ socpPrimalFeasible A B a b d ∧
        ∀ x' ∈ socpPrimalFeasible A B a b d, ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ) := rfl

/-- Characterization of `Papers.arxiv_2105_12516.IsSocpPrimalOptimal`. -/
@[simp, grind =] lemma isSocpPrimalOptimal_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsSocpPrimalOptimal A B a b c d x ↔
      x ∈ socpPrimalFeasible A B a b d ∧
        ∀ x' ∈ socpPrimalFeasible A B a b d, ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ := .rfl

/-- Characterization of primal optimality by attainment of
`Papers.arxiv_2105_12516.socpPrimalOptVal`. -/
theorem isSocpPrimalOptimal_iff_socpPrimalOptVal_eq {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsSocpPrimalOptimal A B a b c d x ↔
      x ∈ socpPrimalFeasible A B a b d ∧
        socpPrimalOptVal A B a b c d = (⟪c, x⟫_ℝ : EReal) := by
  rw [isSocpPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (socpPrimalOptVal_le_of_mem hx)
    (le_socpPrimalOptVal_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ socpPrimalOptVal_le_of_mem hx')⟩⟩

/-- A point `u` is dual optimal for `(D)` if it is dual feasible and maximizes `⟪d, u.fst.snd⟫_ℝ`
over `Papers.arxiv_2105_12516.socpDualFeasible A B a b c`. -/
def IsSocpDualOptimal {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (u : SocpConeSpace m k) : Prop :=
  u ∈ socpDualFeasible A B a b c ∧
    ∀ u' ∈ socpDualFeasible A B a b c, ⟪d, u'.fst.snd⟫_ℝ ≤ ⟪d, u.fst.snd⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2105_12516.IsSocpDualOptimal`. -/
lemma isSocpDualOptimal_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (u : SocpConeSpace m k) :
    IsSocpDualOptimal A B a b c d u =
      (u ∈ socpDualFeasible A B a b c ∧
        ∀ u' ∈ socpDualFeasible A B a b c, ⟪d, u'.fst.snd⟫_ℝ ≤ ⟪d, u.fst.snd⟫_ℝ) := rfl

/-- Characterization of `Papers.arxiv_2105_12516.IsSocpDualOptimal`. -/
@[simp, grind =] lemma isSocpDualOptimal_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (u : SocpConeSpace m k) :
    IsSocpDualOptimal A B a b c d u ↔
      u ∈ socpDualFeasible A B a b c ∧
        ∀ u' ∈ socpDualFeasible A B a b c, ⟪d, u'.fst.snd⟫_ℝ ≤ ⟪d, u.fst.snd⟫_ℝ := .rfl

/-- Characterization of dual optimality by attainment of
`Papers.arxiv_2105_12516.socpDualOptVal`. -/
theorem isSocpDualOptimal_iff_socpDualOptVal_eq {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    {u : SocpConeSpace m k} :
    IsSocpDualOptimal A B a b c d u ↔
      u ∈ socpDualFeasible A B a b c ∧
        socpDualOptVal A B a b c d = (⟪d, u.fst.snd⟫_ℝ : EReal) := by
  rw [isSocpDualOptimal_iff]
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, le_antisymm
    (socpDualOptVal_le_iff.mpr fun u' hu' ↦ EReal.coe_le_coe_iff.mpr (hle u' hu'))
    (le_socpDualOptVal_of_mem hu)⟩,
    fun ⟨hu, heq⟩ ↦ ⟨hu, fun u' hu' ↦ EReal.coe_le_coe_iff.mp (heq ▸ le_socpDualOptVal_of_mem hu')⟩⟩

/-- Primal Slater strict feasibility for `(P)`: existence of `x` with `‖A x - d‖ < ⟪a, x⟫_ℝ` and
`‖B x‖ < ⟪b, x⟫_ℝ`. -/
def HasSocpPrimalSlater {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ x, ‖A.toEuclideanLin x - d‖ < ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ < ⟪b, x⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2105_12516.HasSocpPrimalSlater`. -/
lemma hasSocpPrimalSlater_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    HasSocpPrimalSlater A B a b d =
      (∃ x, ‖A.toEuclideanLin x - d‖ < ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ < ⟪b, x⟫_ℝ) := rfl

/-- Characterization of `Papers.arxiv_2105_12516.HasSocpPrimalSlater`. -/
@[simp, grind =] lemma hasSocpPrimalSlater_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    HasSocpPrimalSlater A B a b d ↔
      ∃ x, ‖A.toEuclideanLin x - d‖ < ⟪a, x⟫_ℝ ∧ ‖B.toEuclideanLin x‖ < ⟪b, x⟫_ℝ := .rfl

/-- Primal Slater strict feasibility implies nonemptiness of
`Papers.arxiv_2105_12516.socpPrimalFeasible`. -/
theorem HasSocpPrimalSlater.socpPrimalFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (h : HasSocpPrimalSlater A B a b d) :
    (socpPrimalFeasible A B a b d).Nonempty :=
  let ⟨x, h1, h2⟩ := h; ⟨x, h1.le, h2.le⟩

/-- Dual Slater strict feasibility for `(D)`: existence of `u ∈ interior (socpCone m k)` with
`socpDualOp A B a b u = c`. -/
def HasSocpDualSlater {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ u, socpDualOp A B a b u = c ∧ u ∈ interior (socpCone m k : Set (SocpConeSpace m k))

/-- Definitional equality for `Papers.arxiv_2105_12516.HasSocpDualSlater`. -/
lemma hasSocpDualSlater_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    HasSocpDualSlater A B a b c =
      (∃ u, socpDualOp A B a b u = c ∧
        u ∈ interior (socpCone m k : Set (SocpConeSpace m k))) := rfl

/-- Characterization of `Papers.arxiv_2105_12516.HasSocpDualSlater`. -/
@[simp, grind =] lemma hasSocpDualSlater_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    HasSocpDualSlater A B a b c ↔
      ∃ u, socpDualOp A B a b u = c ∧
        u ∈ interior (socpCone m k : Set (SocpConeSpace m k)) := .rfl

/-- Coordinatewise characterization of `Papers.arxiv_2105_12516.HasSocpDualSlater`: existence of
`(s, t, z, w)` with `Aᵀ z + Bᵀ w + s • a + t • b = c`, `‖z‖ < s`, and `‖w‖ < t`. -/
theorem hasSocpDualSlater_iff_coords {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    HasSocpDualSlater A B a b c ↔
      ∃ (s t : ℝ) (z : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin k)),
        Aᵀ.toEuclideanLin z + Bᵀ.toEuclideanLin w + s • a + t • b = c ∧
          ‖z‖ < s ∧ ‖w‖ < t := by
  rw [hasSocpDualSlater_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, heq, hu⟩
    rw [mem_interior_socpCone_iff] at hu
    refine ⟨u.fst.fst, u.snd.fst, u.fst.snd, u.snd.snd, ?_, hu.1, hu.2⟩
    rw [socpDualOp_apply] at heq
    rw [← heq]; abel
  · rintro ⟨s, t, z, w, heq, hz, hw⟩
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (s, z), WithLp.toLp 2 (t, w)), ?_, ?_⟩
    · rw [socpDualOp_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [← heq]; abel
    · rw [mem_interior_socpCone_iff]; simp [hz, hw]

/-- Dual Slater strict feasibility implies nonemptiness of
`Papers.arxiv_2105_12516.socpDualFeasible`. -/
theorem HasSocpDualSlater.socpDualFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} (h : HasSocpDualSlater A B a b c) :
    (socpDualFeasible A B a b c).Nonempty :=
  let ⟨u, heq, hu⟩ := h; ⟨u, heq, interior_subset hu⟩

end SocpPrograms

/-! ### Exact conic-duality bridge to `ProperCone` -/

section ConicBridge

/-- Identification of the dual SOCP feasible set `(D)` with
`(socpCone m k).primalFeasible (socpDualOp A B a b) c`. -/
theorem socpDualFeasible_eq_primalFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    socpDualFeasible A B a b c = (socpCone m k).primalFeasible (socpDualOp A B a b) c := by
  ext u
  rw [mem_socpDualFeasible_iff, ProperCone.mem_primalFeasible_iff, and_comm]

/-- Identification of primal SOCP feasibility `(P)` with dual feasibility of `-x` in the
conic program for `(socpCone m k, socpDualOp A B a b, socpConicCost k d)`. -/
theorem neg_mem_dualFeasible_iff_mem_socpPrimalFeasible {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    -x ∈ (socpCone m k).dualFeasible (socpDualOp A B a b) (socpConicCost k d) ↔
      x ∈ socpPrimalFeasible A B a b d := by
  rw [ProperCone.mem_dualFeasible_iff, innerDual_socpCone, socpConicCost_sub_adjoint_neg,
    mem_socpCone_iff, mem_socpPrimalFeasible_iff]
  simp

/-- Dual-variable form of
`Papers.arxiv_2105_12516.neg_mem_dualFeasible_iff_mem_socpPrimalFeasible`. -/
theorem mem_dualFeasible_iff_neg_mem_socpPrimalFeasible {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ (socpCone m k).dualFeasible (socpDualOp A B a b) (socpConicCost k d) ↔
      -y ∈ socpPrimalFeasible A B a b d := by
  simpa using neg_mem_dualFeasible_iff_mem_socpPrimalFeasible A B a b d (-y)

/-- The dual SOCP feasible set `(D)` is closed. -/
theorem isClosed_socpDualFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    IsClosed (socpDualFeasible A B a b c) := by
  rw [socpDualFeasible_eq_primalFeasible]
  exact (socpCone m k).isClosed_primalFeasible (socpDualOp A B a b) c

/-- The dual SOCP feasible set `(D)` is convex. -/
theorem convex_socpDualFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (socpDualFeasible A B a b c) := by
  rw [socpDualFeasible_eq_primalFeasible]
  exact (socpCone m k).convex_primalFeasible (socpDualOp A B a b) c

/-- The primal SOCP feasible set `(P)` is closed. -/
theorem isClosed_socpPrimalFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    IsClosed (socpPrimalFeasible A B a b d) := by
  have hpre : socpPrimalFeasible A B a b d =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) ⁻¹'
        (socpCone m k).dualFeasible (socpDualOp A B a b) (socpConicCost k d) := by
    ext x
    exact (neg_mem_dualFeasible_iff_mem_socpPrimalFeasible A B a b d x).symm
  rw [hpre]
  exact ((socpCone m k).isClosed_dualFeasible (socpDualOp A B a b)
    (socpConicCost k d)).preimage continuous_neg

/-- The primal SOCP feasible set `(P)` is convex. -/
theorem convex_socpPrimalFeasible {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (socpPrimalFeasible A B a b d) := by
  have himg : socpPrimalFeasible A B a b d =
      (-LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ''
        (socpCone m k).dualFeasible (socpDualOp A B a b) (socpConicCost k d) := by
    ext x
    simp only [Set.mem_image, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
    refine ⟨fun hx ↦ ⟨-x, (neg_mem_dualFeasible_iff_mem_socpPrimalFeasible A B a b d x).mpr hx,
      neg_neg x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (mem_dualFeasible_iff_neg_mem_socpPrimalFeasible A B a b d y).mp hy
  rw [himg]
  exact ((socpCone m k).convex_dualFeasible (socpDualOp A B a b)
    (socpConicCost k d)).linear_image _

/-- Equivalence between `Papers.arxiv_2105_12516.HasSocpDualSlater` and
`ProperCone.HasPrimalSlater` for `(socpCone m k, socpDualOp A B a b, c)`. -/
theorem hasSocpDualSlater_iff_hasPrimalSlater {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    HasSocpDualSlater A B a b c ↔ (socpCone m k).HasPrimalSlater (socpDualOp A B a b) c := by
  rw [hasSocpDualSlater_iff, ProperCone.hasPrimalSlater_iff]
  exact exists_congr fun _ ↦ and_comm

/-- Equivalence between `Papers.arxiv_2105_12516.HasSocpPrimalSlater` and
`ProperCone.HasDualSlater` for `(socpCone m k, socpDualOp A B a b, socpConicCost k d)`. -/
theorem hasSocpPrimalSlater_iff_hasDualSlater {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    HasSocpPrimalSlater A B a b d ↔
      (socpCone m k).HasDualSlater (socpDualOp A B a b) (socpConicCost k d) := by
  rw [hasSocpPrimalSlater_iff, ProperCone.hasDualSlater_iff, innerDual_socpCone]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨-x, ?_⟩
    rw [socpConicCost_sub_adjoint_neg, mem_interior_socpCone_iff]
    simpa using ⟨hx1, hx2⟩
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    have hy' : socpConicCost k d - (socpDualOp A B a b).adjoint (-(-y)) ∈
        interior (socpCone m k : Set (SocpConeSpace m k)) := by simpa using hy
    rw [socpConicCost_sub_adjoint_neg, mem_interior_socpCone_iff] at hy'
    simpa using hy'

/-- Exact relation between the conic primal optimal value and `-socpDualOptVal`. -/
theorem primalOptVal_socpDualOp_eq_neg_socpDualOptVal {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b c : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m)) :
    (socpCone m k).primalOptVal (socpDualOp A B a b) c (socpConicCost k d) =
      -socpDualOptVal A B a b c d := by
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg, socpDualOptVal_le_iff]
    intro u hu
    rw [EReal.le_neg]
    calc
      (socpCone m k).primalOptVal (socpDualOp A B a b) c (socpConicCost k d)
          ≤ (⟪socpConicCost k d, u⟫_ℝ : EReal) :=
        ProperCone.primalOptVal_le_of_mem
          (socpDualFeasible_eq_primalFeasible A B a b c ▸ hu)
      _ = -(⟪d, u.fst.snd⟫_ℝ : EReal) := by rw [inner_socpConicCost_left, EReal.coe_neg]
  · rw [ProperCone.le_primalOptVal_iff]
    intro u hu
    rw [EReal.neg_le, ← EReal.coe_neg, inner_socpConicCost_left, neg_neg]
    exact le_socpDualOptVal_of_mem ((socpDualFeasible_eq_primalFeasible A B a b c).symm ▸ hu)

/-- Exact relation between the conic dual optimal value and `-socpPrimalOptVal`. -/
theorem dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b c : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m)) :
    (socpCone m k).dualOptVal (socpDualOp A B a b) c (socpConicCost k d) =
      -socpPrimalOptVal A B a b c d := by
  refine le_antisymm ?_ ?_
  · rw [ProperCone.dualOptVal_le_iff]
    intro y hy
    rw [EReal.le_neg]
    have hy' : -y ∈ socpPrimalFeasible A B a b d :=
      (mem_dualFeasible_iff_neg_mem_socpPrimalFeasible A B a b d y).mp hy
    calc
      socpPrimalOptVal A B a b c d ≤ (⟪c, -y⟫_ℝ : EReal) := socpPrimalOptVal_le_of_mem hy'
      _ = -(⟪c, y⟫_ℝ : EReal) := by rw [inner_neg_right, EReal.coe_neg]
  · rw [EReal.neg_le, le_socpPrimalOptVal_iff]
    intro x hx
    rw [EReal.neg_le]
    calc
      -(⟪c, x⟫_ℝ : EReal) = (⟪c, -x⟫_ℝ : EReal) := by rw [inner_neg_right, EReal.coe_neg]
      _ ≤ (socpCone m k).dualOptVal (socpDualOp A B a b) c (socpConicCost k d) :=
        ProperCone.le_dualOptVal_of_mem
          ((neg_mem_dualFeasible_iff_mem_socpPrimalFeasible A B a b d x).mpr hx)

/-- Equivalence between `Papers.arxiv_2105_12516.IsSocpDualOptimal` and conic
`ProperCone.IsPrimalOptimal`. -/
theorem isSocpDualOptimal_iff_isPrimalOptimal {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b c : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m))
    (u : SocpConeSpace m k) :
    IsSocpDualOptimal A B a b c d u ↔
      (socpCone m k).IsPrimalOptimal (socpDualOp A B a b) c (socpConicCost k d) u := by
  rw [isSocpDualOptimal_iff, ProperCone.isPrimalOptimal_iff,
    ← socpDualFeasible_eq_primalFeasible]
  refine and_congr_right fun _ ↦ forall₂_congr fun u' _ ↦ ?_
  simp only [inner_socpConicCost_left, neg_le_neg_iff]

/-- Equivalence between `Papers.arxiv_2105_12516.IsSocpPrimalOptimal` at `x` and conic
`ProperCone.IsDualOptimal` at `-x`. -/
theorem isSocpPrimalOptimal_iff_isDualOptimal_neg {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (a b c : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsSocpPrimalOptimal A B a b c d x ↔
      (socpCone m k).IsDualOptimal (socpDualOp A B a b) c (socpConicCost k d) (-x) := by
  rw [isSocpPrimalOptimal_iff, ProperCone.isDualOptimal_iff,
    neg_mem_dualFeasible_iff_mem_socpPrimalFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hx' := h (-y') ((mem_dualFeasible_iff_neg_mem_socpPrimalFeasible A B a b d y').mp hy')
    rw [inner_neg_right] at hx' ⊢
    linarith
  · have hy' := h (-x') ((neg_mem_dualFeasible_iff_mem_socpPrimalFeasible A B a b d x').mpr hx')
    simp only [inner_neg_right] at hy'
    linarith

end ConicBridge

/-! ### Weak duality, strong duality, and KKT complementary slackness -/

section DualityTheorems

/-- Conic slack pairing identity for `(socpCone m k, socpDualOp A B a b, socpConicCost k d)`. -/
theorem inner_socpSlack_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (u : SocpConeSpace m k) :
    ⟪u, socpConicCost k d - (socpDualOp A B a b).adjoint (-x)⟫_ℝ =
      (u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ) +
        (u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ) := by
  rw [socpConicCost_sub_adjoint_neg, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [real_inner_comm u.fst.snd (A.toEuclideanLin x - d),
    real_inner_comm u.snd.snd (B.toEuclideanLin x)]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  ring

/-- Exact SOCP duality gap identity: for any `x` and any `u` satisfying
`socpDualOp A B a b u = c`, `⟪c, x⟫_ℝ - ⟪d, u.fst.snd⟫_ℝ` decomposes as the sum of the two
Lorentz cone slack pairings. -/
theorem socp_duality_gap_identity {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {u : SocpConeSpace m k}
    (hu : socpDualOp A B a b u = c) :
    ⟪c, x⟫_ℝ - ⟪d, u.fst.snd⟫_ℝ =
      (u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ) +
        (u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ) := by
  rw [← hu, socpDualOp_apply]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [inner_transpose_toEuclideanLin A u.fst.snd x,
    inner_transpose_toEuclideanLin B u.snd.snd x,
    inner_sub_left,
    real_inner_comm (x := u.fst.snd) (y := A.toEuclideanLin x),
    real_inner_comm (x := u.snd.snd) (y := B.toEuclideanLin x)]
  ring

/-- Nonnegativity of each Lorentz cone slack pairing for primal feasible `x` and `u ∈ socpCone`. -/
theorem socp_slack_nonneg_of_mem {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {u : SocpConeSpace m k}
    (hx : x ∈ socpPrimalFeasible A B a b d) (hu : u ∈ socpCone m k) :
    0 ≤ u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ ∧
      0 ≤ u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ := by
  rw [mem_socpPrimalFeasible_iff] at hx
  rw [mem_socpCone_iff] at hu
  have hcs1 : -(‖A.toEuclideanLin x - d‖ * ‖u.fst.snd‖) ≤
      ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ :=
    (abs_le.mp (abs_real_inner_le_norm (A.toEuclideanLin x - d) u.fst.snd)).1
  have hmul1 : ‖A.toEuclideanLin x - d‖ * ‖u.fst.snd‖ ≤ u.fst.fst * ⟪a, x⟫_ℝ := by
    rw [mul_comm u.fst.fst ⟪a, x⟫_ℝ]
    exact mul_le_mul hx.1 hu.1 (norm_nonneg _) ((norm_nonneg _).trans hx.1)
  have hcs2 : -(‖B.toEuclideanLin x‖ * ‖u.snd.snd‖) ≤ ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ :=
    (abs_le.mp (abs_real_inner_le_norm (B.toEuclideanLin x) u.snd.snd)).1
  have hmul2 : ‖B.toEuclideanLin x‖ * ‖u.snd.snd‖ ≤ u.snd.fst * ⟪b, x⟫_ℝ := by
    rw [mul_comm u.snd.fst ⟪b, x⟫_ℝ]
    exact mul_le_mul hx.2 hu.2 (norm_nonneg _) ((norm_nonneg _).trans hx.2)
  exact ⟨by linarith, by linarith⟩

/-- Pointwise weak SOCP duality: `⟪d, u.fst.snd⟫_ℝ ≤ ⟪c, x⟫_ℝ` for every primal feasible `x` and
dual feasible `u`. -/
theorem socp_weak_duality_of_mem {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {u : SocpConeSpace m k}
    (hx : x ∈ socpPrimalFeasible A B a b d) (hu : u ∈ socpDualFeasible A B a b c) :
    ⟪d, u.fst.snd⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  have hgap := socp_duality_gap_identity (d := d) (x := x) hu.1
  have hslack := socp_slack_nonneg_of_mem hx hu.2
  linarith

/-- Unconditional weak SOCP duality in `EReal`: `socpDualOptVal ≤ socpPrimalOptVal`. -/
theorem socpDualOptVal_le_socpPrimalOptVal {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a b c : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin m)) :
    socpDualOptVal A B a b c d ≤ socpPrimalOptVal A B a b c d := by
  rw [← EReal.neg_le_neg_iff, ← primalOptVal_socpDualOp_eq_neg_socpDualOptVal,
    ← dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal]
  exact (socpCone m k).dualOptVal_le_primalOptVal (socpDualOp A B a b) c (socpConicCost k d)

/-- Primal feasibility upper-bounds `socpDualOptVal` away from `⊤`. -/
theorem socpDualOptVal_lt_top_of_socpPrimalFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hP : (socpPrimalFeasible A B a b d).Nonempty) :
    socpDualOptVal A B a b c d < ⊤ :=
  (socpDualOptVal_le_socpPrimalOptVal A B a b c d).trans_lt
    (socpPrimalOptVal_lt_top_of_nonempty hP)

/-- Dual feasibility lower-bounds `socpPrimalOptVal` away from `⊥`. -/
theorem bot_lt_socpPrimalOptVal_of_socpDualFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hD : (socpDualFeasible A B a b c).Nonempty) :
    ⊥ < socpPrimalOptVal A B a b c d :=
  (bot_lt_socpDualOptVal_of_nonempty hD).trans_le
    (socpDualOptVal_le_socpPrimalOptVal A B a b c d)

/-- **Dual-Slater strong SOCP duality**: `HasSocpDualSlater A B a b c` implies zero duality gap
`socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d` in `EReal`. -/
theorem HasSocpDualSlater.socpDualOptVal_eq_socpPrimalOptVal {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hD : HasSocpDualSlater A B a b c) :
    socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d := by
  rw [← neg_inj, ← primalOptVal_socpDualOp_eq_neg_socpDualOptVal,
    ← dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal]
  exact ((hasSocpDualSlater_iff_hasPrimalSlater A B a b c).mp
    hD).dualOptVal_eq_primalOptVal.symm

/-- **Dual-Slater primal attainment**: under `HasSocpDualSlater A B a b c` and
`socpDualOptVal A B a b c d < ⊤`, there exists a primal optimal `x*` attaining
`(⟪c, x*⟫_ℝ : EReal) = socpDualOptVal A B a b c d`. -/
theorem HasSocpDualSlater.exists_isSocpPrimalOptimal_of_socpDualOptVal_lt_top {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hD : HasSocpDualSlater A B a b c) (hfin : socpDualOptVal A B a b c d < ⊤) :
    ∃ x, IsSocpPrimalOptimal A B a b c d x ∧
      (⟪c, x⟫_ℝ : EReal) = socpDualOptVal A B a b c d := by
  have hbot : ⊥ < (socpCone m k).primalOptVal (socpDualOp A B a b) c (socpConicCost k d) := by
    rw [primalOptVal_socpDualOp_eq_neg_socpDualOptVal, ← EReal.neg_top, EReal.neg_lt_neg_iff]
    exact hfin
  obtain ⟨y, hyOpt, hyEq⟩ := ((hasSocpDualSlater_iff_hasPrimalSlater A B a b c).mp
    hD).exists_isDualOptimal_of_bot_lt_primalOptVal hbot
  refine ⟨-y, (isSocpPrimalOptimal_iff_isDualOptimal_neg A B a b c d (-y)).mpr
    (by simpa using hyOpt), ?_⟩
  rw [inner_neg_right, EReal.coe_neg, ← neg_inj, neg_neg,
    ← primalOptVal_socpDualOp_eq_neg_socpDualOptVal]
  exact hyEq

/-- Under dual Slater strict feasibility and nonempty primal feasible set, a primal optimal
solution exists and attains `socpDualOptVal`. -/
theorem HasSocpDualSlater.exists_isSocpPrimalOptimal_of_socpPrimalFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hD : HasSocpDualSlater A B a b c) (hP : (socpPrimalFeasible A B a b d).Nonempty) :
    ∃ x, IsSocpPrimalOptimal A B a b c d x ∧
      (⟪c, x⟫_ℝ : EReal) = socpDualOptVal A B a b c d :=
  hD.exists_isSocpPrimalOptimal_of_socpDualOptVal_lt_top
    (socpDualOptVal_lt_top_of_socpPrimalFeasible_nonempty hP)

/-- **Repaired dual-to-primal duality theorem** (`appendixA.tex:41`): if `(D)` satisfies dual
Slater strict feasibility `HasSocpDualSlater A B a b c` and is bounded above (`∃ M : ℝ, ∀ u ∈
socpDualFeasible A B a b c, ⟪d, u.fst.snd⟫_ℝ ≤ M`), then `(P)` is feasible and bounded below,
zero duality gap `socpDualOptVal = socpPrimalOptVal` holds, and there exists a primal optimal
`x*` attaining `⟪c, x*⟫_ℝ = socpDualOptVal`. -/
theorem HasSocpDualSlater.exists_isSocpPrimalOptimal_of_bddAbove {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hD : HasSocpDualSlater A B a b c)
    (hbdd : ∃ M : ℝ, ∀ u ∈ socpDualFeasible A B a b c, ⟪d, u.fst.snd⟫_ℝ ≤ M) :
    (socpPrimalFeasible A B a b d).Nonempty ∧
      (∃ m₀ : ℝ, ∀ x ∈ socpPrimalFeasible A B a b d, m₀ ≤ ⟪c, x⟫_ℝ) ∧
      socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d ∧
      ∃ x, IsSocpPrimalOptimal A B a b c d x ∧
        (⟪c, x⟫_ℝ : EReal) = socpDualOptVal A B a b c d := by
  obtain ⟨M, hM⟩ := hbdd
  have hfin : socpDualOptVal A B a b c d < ⊤ :=
    (socpDualOptVal_le_iff.mpr fun u hu ↦ EReal.coe_le_coe_iff.mpr (hM u hu)).trans_lt
      (EReal.coe_lt_top M)
  obtain ⟨xstar, hxOpt, hxEq⟩ := hD.exists_isSocpPrimalOptimal_of_socpDualOptVal_lt_top hfin
  exact ⟨⟨xstar, hxOpt.1⟩, ⟨⟪c, xstar⟫_ℝ, hxOpt.2⟩,
    hD.socpDualOptVal_eq_socpPrimalOptVal, xstar, hxOpt, hxEq⟩

/-- **Primal-Slater strong SOCP duality**: `HasSocpPrimalSlater A B a b d` implies zero duality
gap `socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d` in `EReal`. -/
theorem HasSocpPrimalSlater.socpDualOptVal_eq_socpPrimalOptVal {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hP : HasSocpPrimalSlater A B a b d) :
    socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d := by
  rw [← neg_inj, ← primalOptVal_socpDualOp_eq_neg_socpDualOptVal,
    ← dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal]
  exact ((hasSocpPrimalSlater_iff_hasDualSlater A B a b d).mp
    hP).dualOptVal_eq_primalOptVal.symm

/-- **Primal-Slater dual attainment**: under `HasSocpPrimalSlater A B a b d` and
`⊥ < socpPrimalOptVal A B a b c d`, there exists a dual optimal `u*` attaining
`(⟪d, u*.fst.snd⟫_ℝ : EReal) = socpPrimalOptVal A B a b c d`. -/
theorem HasSocpPrimalSlater.exists_isSocpDualOptimal_of_bot_lt_socpPrimalOptVal {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hP : HasSocpPrimalSlater A B a b d) (hfin : ⊥ < socpPrimalOptVal A B a b c d) :
    ∃ u, IsSocpDualOptimal A B a b c d u ∧
      (⟪d, u.fst.snd⟫_ℝ : EReal) = socpPrimalOptVal A B a b c d := by
  have htop : (socpCone m k).dualOptVal (socpDualOp A B a b) c (socpConicCost k d) < ⊤ := by
    rw [dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal, ← EReal.neg_bot, EReal.neg_lt_neg_iff]
    exact hfin
  obtain ⟨u, huOpt, huEq⟩ := ((hasSocpPrimalSlater_iff_hasDualSlater A B a b d).mp
    hP).exists_isPrimalOptimal_of_dualOptVal_lt_top htop
  refine ⟨u, (isSocpDualOptimal_iff_isPrimalOptimal A B a b c d u).mpr huOpt, ?_⟩
  rw [← neg_inj, ← EReal.coe_neg, ← inner_socpConicCost_left,
    ← dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal]
  exact huEq

/-- Under primal Slater strict feasibility and nonempty dual feasible set, a dual optimal
solution exists and attains `socpPrimalOptVal`. -/
theorem HasSocpPrimalSlater.exists_isSocpDualOptimal_of_dualFeasible_nonempty {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hP : HasSocpPrimalSlater A B a b d) (hD : (socpDualFeasible A B a b c).Nonempty) :
    ∃ u, IsSocpDualOptimal A B a b c d u ∧
      (⟪d, u.fst.snd⟫_ℝ : EReal) = socpPrimalOptVal A B a b c d :=
  hP.exists_isSocpDualOptimal_of_bot_lt_socpPrimalOptVal
    (bot_lt_socpPrimalOptVal_of_socpDualFeasible_nonempty hD)

/-- Under primal Slater strict feasibility and a finite lower bound on `(P)`, a dual optimal
solution exists and attains `socpPrimalOptVal`. -/
theorem HasSocpPrimalSlater.exists_isSocpDualOptimal_of_bddBelow {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin k) (Fin n) ℝ}
    {a b c : EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin m)}
    (hP : HasSocpPrimalSlater A B a b d)
    (hbdd : ∃ m₀ : ℝ, ∀ x ∈ socpPrimalFeasible A B a b d, m₀ ≤ ⟪c, x⟫_ℝ) :
    ∃ u, IsSocpDualOptimal A B a b c d u ∧
      (⟪d, u.fst.snd⟫_ℝ : EReal) = socpPrimalOptVal A B a b c d :=
  let ⟨m₀, hm₀⟩ := hbdd
  hP.exists_isSocpDualOptimal_of_bot_lt_socpPrimalOptVal
    ((EReal.bot_lt_coe m₀).trans_le
      (le_socpPrimalOptVal_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hm₀ x hx)))

/-- **SOCP KKT complementary slackness theorem**: `x` is primal optimal, `u` is dual optimal,
and zero duality gap `socpDualOptVal = socpPrimalOptVal` holds iff `x` is primal feasible, `u`
is dual feasible, and the total cone slack pairing vanishes. -/
theorem socp_kkt_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {u : SocpConeSpace m k} :
    (IsSocpPrimalOptimal A B a b c d x ∧ IsSocpDualOptimal A B a b c d u ∧
        socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d) ↔
      (x ∈ socpPrimalFeasible A B a b d ∧ u ∈ socpDualFeasible A B a b c ∧
        (u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ) +
          (u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ) = 0) := by
  rw [isSocpPrimalOptimal_iff_isDualOptimal_neg, isSocpDualOptimal_iff_isPrimalOptimal,
    ← neg_mem_dualFeasible_iff_mem_socpPrimalFeasible, socpDualFeasible_eq_primalFeasible,
    ← inner_socpSlack_eq A B a b d x u]
  have hval : (socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d) ↔
      ((socpCone m k).primalOptVal (socpDualOp A B a b) c (socpConicCost k d) =
        (socpCone m k).dualOptVal (socpDualOp A B a b) c (socpConicCost k d)) := by
    rw [primalOptVal_socpDualOp_eq_neg_socpDualOptVal,
      dualOptVal_socpDualOp_eq_neg_socpPrimalOptVal, neg_inj, eq_comm]
  rw [hval]
  have hkkt := ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff
    (K := socpCone m k) (A := socpDualOp A B a b) (b := c) (c := socpConicCost k d)
    (x := u) (y := -x)
  tauto

/-- Componentwise SOCP KKT complementary slackness: each Lorentz cone slack pairing vanishes
individually. -/
theorem socp_kkt_split_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {u : SocpConeSpace m k} :
    (IsSocpPrimalOptimal A B a b c d x ∧ IsSocpDualOptimal A B a b c d u ∧
        socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d) ↔
      (x ∈ socpPrimalFeasible A B a b d ∧ u ∈ socpDualFeasible A B a b c ∧
        u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ = 0 ∧
        u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ = 0) := by
  rw [socp_kkt_iff]
  refine ⟨fun ⟨hx, hu, hsum⟩ ↦ ?_, fun ⟨hx, hu, h1, h2⟩ ↦ ⟨hx, hu, by linarith⟩⟩
  have hslack := socp_slack_nonneg_of_mem hx hu.2
  exact ⟨hx, hu, by linarith, by linarith⟩

/-- **Combined Slater SOCP KKT theorem**: when both primal and dual Slater conditions hold, the
common optimal value is finite and attained by a primal–dual optimal pair `(x, u)` satisfying
complementary slackness on both second-order cones. -/
theorem exists_socp_kkt_of_slater {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin n) ℝ} {a b c : EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin m)} (hP : HasSocpPrimalSlater A B a b d)
    (hD : HasSocpDualSlater A B a b c) :
    ⊥ < socpDualOptVal A B a b c d ∧
      socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d ∧
      socpPrimalOptVal A B a b c d < ⊤ ∧
      ∃ x u, IsSocpPrimalOptimal A B a b c d x ∧ IsSocpDualOptimal A B a b c d u ∧
        u.fst.fst * ⟪a, x⟫_ℝ + ⟪A.toEuclideanLin x - d, u.fst.snd⟫_ℝ = 0 ∧
        u.snd.fst * ⟪b, x⟫_ℝ + ⟪B.toEuclideanLin x, u.snd.snd⟫_ℝ = 0 := by
  have hbot : ⊥ < socpDualOptVal A B a b c d :=
    bot_lt_socpDualOptVal_of_nonempty hD.socpDualFeasible_nonempty
  have heq : socpDualOptVal A B a b c d = socpPrimalOptVal A B a b c d :=
    hP.socpDualOptVal_eq_socpPrimalOptVal
  have htop : socpPrimalOptVal A B a b c d < ⊤ :=
    socpPrimalOptVal_lt_top_of_nonempty hP.socpPrimalFeasible_nonempty
  obtain ⟨x, hxOpt, _⟩ :=
    hD.exists_isSocpPrimalOptimal_of_socpPrimalFeasible_nonempty hP.socpPrimalFeasible_nonempty
  obtain ⟨u, huOpt, _⟩ :=
    hP.exists_isSocpDualOptimal_of_dualFeasible_nonempty hD.socpDualFeasible_nonempty
  obtain ⟨_, _, h1, h2⟩ := socp_kkt_split_iff.mp ⟨hxOpt, huOpt, heq⟩
  exact ⟨hbot, heq, htop, x, u, hxOpt, huOpt, h1, h2⟩

end DualityTheorems

/-! ### Erratum counterexample and non-vacuity witness -/

section CounterexampleAndWitness

/-- **Counterexample to `appendixA.tex:41`**: with positive dimensions `n = 1, m = 2, k = 1`,
`A = [1; 0]`, `d = (0, 1)`, `a = 1`, `B = 0`, `b = 0`, `c = 0`, the dual `(D)` is nonempty and has
constant objective value `0` (hence bounded above and below), yet dual Slater strict feasibility
fails and the primal `(P)` is infeasible (`socpPrimalFeasible A B a b d = ∅`). -/
theorem erratum_appendixA_dual_bounded_primal_infeasible :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (socpDualFeasible A B a b c).Nonempty ∧
      (∀ u ∈ socpDualFeasible A B a b c, ⟪d, u.fst.snd⟫_ℝ = 0) ∧
      socpDualOptVal A B a b c d = (0 : EReal) ∧
      socpPrimalFeasible A B a b d = ∅ ∧
      socpPrimalOptVal A B a b c d = ⊤ ∧
      ¬ HasSocpDualSlater A B a b c := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  set B : Matrix (Fin 1) (Fin 1) ℝ := 0
  set a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set b : EuclideanSpace ℝ (Fin 1) := 0
  set c : EuclideanSpace ℝ (Fin 1) := 0
  set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hzero : (0 : SocpConeSpace 2 1) ∈ socpDualFeasible A B a b c := by
    rw [mem_socpDualFeasible_iff]
    exact ⟨map_zero _, (socpCone 2 1).zero_mem⟩
  have hd_val : ∀ u : SocpConeSpace 2 1,
      socpDualOp A B a b u = c → ‖u.fst.snd‖ ≤ u.fst.fst → ⟪d, u.fst.snd⟫_ℝ = 0 := by
    intro u heq hcone
    have hcoord0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [socpDualOp_apply] at hcoord0
    have hA0 : (Aᵀ.toEuclideanLin u.fst.snd).ofLp 0 = u.fst.snd.ofLp 0 := by
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hB0 : (Bᵀ.toEuclideanLin u.snd.snd).ofLp 0 = 0 := by
      simp [B]
    have hsum : u.fst.fst + u.fst.snd.ofLp 0 = 0 := by
      simpa [a, b, c, hA0, hB0] using hcoord0
    have hsq : ‖u.fst.snd‖ ^ 2 ≤ u.fst.fst ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcone 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    have hu0 : u.fst.snd.ofLp 0 = -u.fst.fst := by linarith
    rw [hu0, neg_sq] at hsq
    have hu1_sq : u.fst.snd.ofLp 1 ^ 2 = 0 := by linarith [sq_nonneg (u.fst.snd.ofLp 1)]
    have hu1 : u.fst.snd.ofLp 1 = 0 := sq_eq_zero_iff.mp hu1_sq
    simp [d, PiLp.inner_apply, Fin.sum_univ_two, hu1]
  have hconst : ∀ u ∈ socpDualFeasible A B a b c, ⟪d, u.fst.snd⟫_ℝ = 0 := fun u hu ↦
    hd_val u hu.1 (mem_socpCone_iff.mp hu.2).1
  have hdual_val : socpDualOptVal A B a b c d = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [socpDualOptVal_le_iff]
      intro u hu
      rw [hconst u hu]
      exact le_rfl
    · have hle := le_socpDualOptVal_of_mem (d := d) hzero
      rwa [hconst 0 hzero] at hle
  have hprimal_empty : socpPrimalFeasible A B a b d = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_socpPrimalFeasible_iff, not_and]
    intro h1 _
    have hx_nonneg : 0 ≤ x.ofLp 0 := by
      have ha_eq : ⟪a, x⟫_ℝ = x.ofLp 0 := by simp [a, PiLp.inner_apply]
      linarith [norm_nonneg (A.toEuclideanLin x - d)]
    have hsq : ‖A.toEuclideanLin x - d‖ ^ 2 ≤ ⟪a, x⟫_ℝ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hnorm_sq : ‖A.toEuclideanLin x - d‖ ^ 2 = x.ofLp 0 ^ 2 + 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [A, d, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have ha_eq : ⟪a, x⟫_ℝ = x.ofLp 0 := by simp [a, PiLp.inner_apply]
    rw [hnorm_sq, ha_eq] at hsq
    linarith
  have hnot_slater : ¬ HasSocpDualSlater A B a b c := by
    rintro ⟨u, heq, hu⟩
    rw [mem_interior_socpCone_iff] at hu
    have hcoord0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [socpDualOp_apply] at hcoord0
    have hA0 : (Aᵀ.toEuclideanLin u.fst.snd).ofLp 0 = u.fst.snd.ofLp 0 := by
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hB0 : (Bᵀ.toEuclideanLin u.snd.snd).ofLp 0 = 0 := by
      simp [B]
    have hsum : u.fst.fst + u.fst.snd.ofLp 0 = 0 := by
      simpa [a, b, c, hA0, hB0] using hcoord0
    have hlt_sq : ‖u.fst.snd‖ ^ 2 < u.fst.fst ^ 2 :=
      pow_lt_pow_left₀ hu.1 (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hlt_sq
    have hu0 : u.fst.snd.ofLp 0 = -u.fst.fst := by linarith
    rw [hu0, neg_sq] at hlt_sq
    linarith [sq_nonneg (u.fst.snd.ofLp 1)]
  exact ⟨⟨0, hzero⟩, hconst, hdual_val, hprimal_empty,
    socpPrimalOptVal_eq_top_of_empty A B a b c d hprimal_empty, hnot_slater⟩

/-- **Concrete `n = 1, m = 1, k = 1` strong-duality witness**: with `A = B = 1`, `a = b = 2`,
`c = 1`, `d = 1`, both `HasSocpPrimalSlater` and `HasSocpDualSlater` hold, and both primal and
dual optima are attained at `x* = 1/3` and `((1/3, 1/3), (0, 0))` with equal nonzero optimal value
`1/3`. -/
theorem socp_strong_duality_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 3]
    let uStar : SocpConeSpace 1 1 :=
      WithLp.toLp 2 (WithLp.toLp 2 (1 / 3, WithLp.toLp 2 ![1 / 3]),
        WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin 1))))
    HasSocpPrimalSlater A B a b d ∧
      HasSocpDualSlater A B a b c ∧
      IsSocpPrimalOptimal A B a b c d xStar ∧
      IsSocpDualOptimal A B a b c d uStar ∧
      socpDualOptVal A B a b c d = ((1 / 3 : ℝ) : EReal) ∧
      socpPrimalOptVal A B a b c d = ((1 / 3 : ℝ) : EReal) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 3]
  set uStar : SocpConeSpace 1 1 :=
    WithLp.toLp 2 (WithLp.toLp 2 (1 / 3, WithLp.toLp 2 ![1 / 3]),
      WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin 1))))
  have hnorm_one (r : ℝ) : ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hP_slater : HasSocpPrimalSlater A B a b d := by
    refine ⟨WithLp.toLp 2 ![1], ?_, ?_⟩
    · have hsub : A.toEuclideanLin (WithLp.toLp 2 ![1]) - d = WithLp.toLp 2 ![0] := by
        ext i; fin_cases i; simp [A, d]
      rw [hsub, hnorm_one, abs_zero]
      simp [a, PiLp.inner_apply]
    · have hB1 : B.toEuclideanLin (WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![1] := by
        ext i; fin_cases i; simp [B]
      rw [hB1, hnorm_one, abs_one]
      simp [b, PiLp.inner_apply]
  have hD_slater : HasSocpDualSlater A B a b c := by
    rw [hasSocpDualSlater_iff_coords]
    refine ⟨1 / 4, 1 / 4, 0, 0, ?_, by norm_num, by norm_num⟩
    ext i; fin_cases i
    simp only [map_zero, zero_add, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, a, b, c, Matrix.cons_val_fin_one]
    norm_num
  have hxStar_feas : xStar ∈ socpPrimalFeasible A B a b d := by
    rw [mem_socpPrimalFeasible_iff]
    have hsub : A.toEuclideanLin xStar - d = WithLp.toLp 2 ![-(2 / 3)] := by
      ext i; fin_cases i
      simp [A, xStar, d]
      norm_num
    have hBx : B.toEuclideanLin xStar = WithLp.toLp 2 ![1 / 3] := by
      ext i; fin_cases i
      simp [B, xStar]
    rw [hsub, hBx, hnorm_one, hnorm_one]
    simp only [a, b, xStar, PiLp.inner_apply, Fin.sum_univ_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have huStar_feas : uStar ∈ socpDualFeasible A B a b c := by
    rw [mem_socpDualFeasible_toLp_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      simp only [A, B, a, b, c, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply,
        map_zero, add_zero, zero_smul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one]
      norm_num
    · rw [hnorm_one]; norm_num
    · simp
  have hcompl :
      (uStar.fst.fst * ⟪a, xStar⟫_ℝ + ⟪A.toEuclideanLin xStar - d, uStar.fst.snd⟫_ℝ) +
        (uStar.snd.fst * ⟪b, xStar⟫_ℝ + ⟪B.toEuclideanLin xStar, uStar.snd.snd⟫_ℝ) = 0 := by
    have hA_eq : A.toEuclideanLin xStar - d = WithLp.toLp 2 ![-(2 / 3)] := by
      ext i; fin_cases i
      simp [A, xStar, d]
      norm_num
    rw [hA_eq]
    simp only [uStar, a, b, xStar, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.inner_apply,
      Fin.sum_univ_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial,
      WithLp.ofLp_zero, Pi.zero_apply, zero_mul]
    norm_num
  obtain ⟨hxOpt, huOpt, hgap⟩ := socp_kkt_iff.mpr ⟨hxStar_feas, huStar_feas, hcompl⟩
  have hdual_eq : socpDualOptVal A B a b c d = ((1 / 3 : ℝ) : EReal) := by
    rw [(isSocpDualOptimal_iff_socpDualOptVal_eq.mp huOpt).2]
    simp [d, uStar, PiLp.inner_apply]
  have hprimal_eq : socpPrimalOptVal A B a b c d = ((1 / 3 : ℝ) : EReal) := by
    rw [← hgap, hdual_eq]
  exact ⟨hP_slater, hD_slater, hxOpt, huOpt, hdual_eq, hprimal_eq⟩

end CounterexampleAndWitness

end Papers.arxiv_2105_12516

end
