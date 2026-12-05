module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh,
   Xianfu Wang, "Projecting onto rectangular matrices with prescribed row and column sums",
   arXiv:2105.12222 (v3), https://arxiv.org/abs/2105.12222. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12222.MarginalOperator

/-!
# Metric Projections onto Hilbert–Schmidt Marginal Fibers

Formalization of the second half of Section 2 of Bauschke, Singh, and Wang,
*Projecting onto rectangular matrices with prescribed row and column sums* (`arXiv:2105.12222v3`):

1. **Range projections** (Corollary 2.7): explicit closed-form formulas for
   $P_{\mathrm{ran}\,\mathcal{A}} = \mathcal{A}\mathcal{A}^\dagger$ and
   $P_{\mathrm{ran}\,\mathcal{A}^*} = \mathcal{A}^\dagger\mathcal{A}$ in all four cases.
2. **Main projection theorem** (Theorem 2.8, and Remark 2.9): closed-form metric projection
$P_C(T)$ onto
   $C = \mathcal{A}^{-1}(P_{\mathrm{ran}\,\mathcal{A}}(s, r))$ in all four cases and unified via
   $\delta(\xi)$, together with the consistent specialization
   $(s, r) \in \mathrm{ran}\,\mathcal{A}$.
3. **Self-space corollaries** (Corollaries 2.10 & 2.11): projections onto $\{T \in \mathcal{H}
\mid Te = \gamma e,\;
   T^* f = \gamma f\}$ and $\{T \in \mathcal{H} \mid Te = e = T^* e\}$, including the
   infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witness showing
   $\gamma\,\mathrm{Id} \notin \mathcal{H}$ for $\gamma \ne 0$.

## Main declarations

- `starProjection_range_marginalOp_of_ne_zero`,
  `starProjection_range_adjoint_marginalOp_of_ne_zero`,
  `starProjection_range_marginalOp_of_left_zero`,
  `starProjection_range_marginalOp_of_right_zero`,
  `starProjection_range_marginalOp_of_eq_zero`,
  `starProjection_range_adjoint_marginalOp_of_left_zero`,
  `starProjection_range_adjoint_marginalOp_of_right_zero`,
  `starProjection_range_adjoint_marginalOp_of_eq_zero`: Corollary 2.7.
- `marginalFiber`, `marginalFiber_nonempty`, `marginalFiber_eq_of_mem_range`,
  `metricProj_marginalFiber_of_ne_zero`, `metricProj_marginalFiber_of_left_zero`,
  `metricProj_marginalFiber_of_right_zero`, `metricProj_marginalFiber_of_eq_zero`,
  `metricProj_marginalFiber_unified`: Theorem 2.8 & Remark 2.9.
- `eigenMarginalSet`, `eigenMarginalSet_nonempty`,
  `metricProj_eigenMarginalSet`, `metricProj_eigenMarginalSet_toContinuousLinearMap`,
  `metricProj_eigenMarginalSet_of_finiteDimensional`,
  `not_isHilbertSchmidt_smul_id_lp_nat_real`,
  `metricProj_fixedMarginalSet`: Corollaries 2.10 & 2.11.

## Source correspondence

- `\label{c:ranges}` (Corollary 2.7): `starProjection_range_*`.
- `\label{t:210416b}` (Theorem 2.8) & Remark 2.9:
  `marginalFiber_*`, `metricProj_marginalFiber_*`.
- `\label{c:thinkbig}` (Corollary 2.10): `eigenMarginalSet_nonempty`,
  `metricProj_eigenMarginalSet`, `metricProj_eigenMarginalSet_toContinuousLinearMap`,
  `metricProj_eigenMarginalSet_of_finiteDimensional`.
- `\label{c:abstractTakouda}` (Corollary 2.11): `metricProj_fixedMarginalSet`.

## Formalization notes

See `README.md#formalization-notes` regarding Corollary 2.10: on an
infinite-dimensional real Hilbert space $X$ (such as $\ell^2(\mathbb{N}, \mathbb{R})$) and
$\gamma \ne 0$, the scalar operator $\gamma\,\mathrm{Id}$ is not Hilbert–Schmidt
(`not_isHilbertSchmidt_smul_id_lp_nat_real`), so the proof's witness $\gamma\,\mathrm{Id} \in C$
requires finite dimensionality; nevertheless $C \ne \varnothing$ unconditionally via a rank-two
witness (`eigenMarginalSet_nonempty`) and the projection formula holds unconditionally on bounded
operators (`metricProj_eigenMarginalSet_toContinuousLinearMap`) and in expanded Hilbert–Schmidt
form (`metricProj_eigenMarginalSet`).
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2105_12222

section RangeProjectionsAndFibers

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-! ### Orthogonal projections onto `ran A` and `ran A*` -/

/-- Orthogonal projection instance on `ran (marginalOp e f)`. -/
instance instHasOrthogonalProjectionRangeMarginalOp (e : X) (f : Y) :
    (marginalOp e f).range.HasOrthogonalProjection := by
  have : CompleteSpace (marginalOp e f).range := (isClosed_range_marginalOp e f).completeSpace_coe
  infer_instance

/-- Orthogonal projection instance on `ran (marginalOp e f)*`. -/
instance instHasOrthogonalProjectionRangeAdjointMarginalOp (e : X) (f : Y) :
    (marginalOp e f).adjoint.range.HasOrthogonalProjection := by
  have : CompleteSpace (marginalOp e f).adjoint.range :=
    ((marginalOp e f).isClosed_range_adjoint_of_isClosed_range
      (isClosed_range_marginalOp e f)).completeSpace_coe
  infer_instance

/-- Helper identifying `P_{ran A*}(T)` with `A†(A(T))`. -/
private lemma starProjection_range_adjoint_marginalOp_eq_moorePenrose (e : X) (f : Y)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp e f).adjoint.range.starProjection T =
      (marginalOp e f).moorePenrose (isClosed_range_marginalOp e f) ((marginalOp e f) T) := by
  have hA := isClosed_range_marginalOp e f
  have hrange : (marginalOp e f).adjoint.range = (marginalOp e f).kerᗮ :=
    (marginalOp e f).range_adjoint_eq_orthogonal_ker_of_isClosed_range hA
  have hcomp := DFunLike.congr_fun
    ((marginalOp e f).moorePenrose_comp_eq_starProjection_ker_orthogonal hA) T
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp]
  have hM :
      ∀ (M₁ M₂ : Submodule ℝ (TauCeti.HilbertSchmidtOp ℝ X Y))
        (h₁ : M₁.HasOrthogonalProjection) (h₂ : M₂.HasOrthogonalProjection),
        M₁ = M₂ → @Submodule.starProjection ℝ _ _ _ _ M₁ h₁ T =
          @Submodule.starProjection ℝ _ _ _ _ M₂ h₂ T := by
    rintro M₁ _ h₁ h₂ rfl
    have : h₁ = h₂ := Subsingleton.elim h₁ h₂
    rw [this]
  exact hM _ _ _ _ hrange

/-- Closed-form orthogonal projection onto `ran (marginalOp e f)` when `e ≠ 0` and `f ≠ 0`:
`P_{ran A}(y, x) = (y - ((⟪f, y⟫ - ⟪e, x⟫) / (‖e‖² + ‖f‖²)) • f,
x - ((⟪e, x⟫ - ⟪f, y⟫) / (‖e‖² + ‖f‖²)) • e)`. -/
theorem starProjection_range_marginalOp_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0)
    (p : WithLp 2 (Y × X)) :
    (marginalOp e f).range.starProjection p =
      WithLp.toLp 2
        (p.fst - ((⟪f, p.fst⟫_ℝ - ⟪e, p.snd⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • f,
         p.snd - ((⟪e, p.snd⟫_ℝ - ⟪f, p.fst⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • e) := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  have hsum : ‖e‖ ^ 2 + ‖f‖ ^ 2 ≠ 0 := by positivity
  rw [← (marginalOp e f).apply_moorePenrose_eq_starProjection (isClosed_range_marginalOp e f),
    moorePenrose_marginalOp_of_ne_zero he hf]
  apply WithLp.ofLp_injective 2
  rw [map_add, map_smul, map_smul, map_sub, map_sub, map_smul, map_smul,
    marginalOp_hsRankOne, marginalOp_hsRankOne, marginalOp_hsRankOne]
  ext
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.smul_fst, Prod.fst_sub, real_inner_self_eq_norm_sq,
      smul_sub, smul_smul]
    have hex : ⟪p.snd, e⟫_ℝ = ⟪e, p.snd⟫_ℝ := real_inner_comm e p.snd
    rw [hex]
    have hcoeff1 : (‖e‖ ^ 2)⁻¹ * ‖e‖ ^ 2 = 1 := inv_mul_cancel₀ he2
    have hcoeff2 :
        -((‖e‖ ^ 2)⁻¹ * (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖e‖ ^ 2) +
          ((‖f‖ ^ 2)⁻¹ * ⟪e, p.snd⟫_ℝ -
            (‖f‖ ^ 2)⁻¹ * (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖e‖ ^ 2) =
          -((⟪f, p.fst⟫_ℝ - ⟪e, p.snd⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) := by
      field_simp [he2, hf2, hsum]
      ring
    rw [hcoeff1, one_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← sub_smul, ← add_smul,
      hcoeff2, neg_smul, ← sub_eq_add_neg]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, real_inner_self_eq_norm_sq,
      smul_sub, smul_smul]
    have hfy : ⟪p.fst, f⟫_ℝ = ⟪f, p.fst⟫_ℝ := real_inner_comm f p.fst
    rw [hfy]
    have hcoeff1 : (‖f‖ ^ 2)⁻¹ * ‖f‖ ^ 2 = 1 := inv_mul_cancel₀ hf2
    have hcoeff2 :
        ((‖e‖ ^ 2)⁻¹ * ⟪f, p.fst⟫_ℝ -
            (‖e‖ ^ 2)⁻¹ * (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2) +
          -((‖f‖ ^ 2)⁻¹ * (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2) =
          -((⟪e, p.snd⟫_ℝ - ⟪f, p.fst⟫_ℝ) / (‖e‖ ^ 2 + ‖f‖ ^ 2)) := by
      field_simp [he2, hf2, hsum]
      ring
    rw [hcoeff1, one_smul]
    have hrearr :
        (((‖e‖ ^ 2)⁻¹ * ⟪f, p.fst⟫_ℝ) • e -
            ((‖e‖ ^ 2)⁻¹ * (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2) • e) +
          (p.snd - ((‖f‖ ^ 2)⁻¹ * (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2) • e) =
        p.snd +
          (((‖e‖ ^ 2)⁻¹ * ⟪f, p.fst⟫_ℝ -
              (‖e‖ ^ 2)⁻¹ * (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2) +
            -((‖f‖ ^ 2)⁻¹ * (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) * ‖f‖ ^ 2)) • e := by
      rw [add_smul, sub_smul, neg_smul]
      abel
    rw [hrearr, hcoeff2, neg_smul, ← sub_eq_add_neg]

/-- Closed-form orthogonal projection onto `ran (marginalOp e f)*` when `e ≠ 0` and `f ≠ 0`:
`P_{ran A*}(T) = ‖e‖⁻² (T e) ⊗ e + ‖f‖⁻² f ⊗ (T* f) - (⟪f, T e⟫ / (‖e‖² ‖f‖²)) f ⊗ e`. -/
theorem starProjection_range_adjoint_marginalOp_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp e f).adjoint.range.starProjection T =
      (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e +
        (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) -
        (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) • hsRankOne f e := by
  rw [starProjection_range_adjoint_marginalOp_eq_moorePenrose,
    moorePenrose_marginalOp_of_ne_zero he hf]
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  have hsum : ‖e‖ ^ 2 + ‖f‖ ^ 2 ≠ 0 := by positivity
  have hinner : ⟪e, T.toContinuousLinearMap.adjoint f⟫_ℝ = ⟪f, T.toContinuousLinearMap e⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [marginalOp_apply_fst, marginalOp_apply_snd, hinner, smul_sub, smul_smul]
  have hcoeff :
      -((‖e‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2))) +
        -((‖f‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2))) =
        -(⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) := by
    field_simp [he2, hf2, hsum]
    ring
  calc ((‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e -
          ((‖e‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2))) •
            hsRankOne f e) +
        ((‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) -
          ((‖f‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2))) •
            hsRankOne f e)
      = (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e +
          (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) +
          (-((‖e‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2))) +
            -((‖f‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)))) •
            hsRankOne f e := by
        rw [add_smul, neg_smul, neg_smul]
        abel
    _ = (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e +
          (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) -
          (⟪f, T.toContinuousLinearMap e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) • hsRankOne f e := by
        rw [hcoeff, neg_smul, ← sub_eq_add_neg]

/-- Orthogonal projection onto `ran (marginalOp 0 f)` when `f ≠ 0`: `p ↦ (0, p.snd)`. -/
theorem starProjection_range_marginalOp_of_left_zero {f : Y} (hf : f ≠ 0)
    (p : WithLp 2 (Y × X)) :
    (marginalOp (0 : X) f).range.starProjection p = WithLp.toLp 2 (0, p.snd) := by
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  rw [← (marginalOp (0 : X) f).apply_moorePenrose_eq_starProjection
      (isClosed_range_marginalOp (0 : X) f),
    moorePenrose_marginalOp_of_left_zero hf, map_smul, marginalOp_hsRankOne]
  apply WithLp.ofLp_injective 2
  ext
  · simp
  · simp only [WithLp.ofLp_smul, Prod.smul_snd, real_inner_self_eq_norm_sq, smul_smul,
      inv_mul_cancel₀ hf2, one_smul]

/-- Orthogonal projection onto `ran (marginalOp e 0)` when `e ≠ 0`: `p ↦ (p.fst, 0)`. -/
theorem starProjection_range_marginalOp_of_right_zero {e : X} (he : e ≠ 0)
    (p : WithLp 2 (Y × X)) :
    (marginalOp e (0 : Y)).range.starProjection p = WithLp.toLp 2 (p.fst, 0) := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  rw [← (marginalOp e (0 : Y)).apply_moorePenrose_eq_starProjection
      (isClosed_range_marginalOp e (0 : Y)),
    moorePenrose_marginalOp_of_right_zero he, map_smul, marginalOp_hsRankOne]
  apply WithLp.ofLp_injective 2
  ext
  · simp only [WithLp.ofLp_smul, Prod.smul_fst, real_inner_self_eq_norm_sq, smul_smul,
      inv_mul_cancel₀ he2, one_smul]
  · simp

/-- Orthogonal projection onto `ran (marginalOp 0 0)` is `0`. -/
theorem starProjection_range_marginalOp_of_eq_zero (p : WithLp 2 (Y × X)) :
    (marginalOp (0 : X) (0 : Y)).range.starProjection p = 0 := by
  rw [← (marginalOp (0 : X) (0 : Y)).apply_moorePenrose_eq_starProjection
      (isClosed_range_marginalOp (0 : X) (0 : Y)),
    moorePenrose_marginalOp_of_eq_zero, map_zero]

/-- Orthogonal projection onto `ran (marginalOp 0 f)*` when `f ≠ 0`. -/
theorem starProjection_range_adjoint_marginalOp_of_left_zero {f : Y} (hf : f ≠ 0)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp (0 : X) f).adjoint.range.starProjection T =
      (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) := by
  rw [starProjection_range_adjoint_marginalOp_eq_moorePenrose,
    moorePenrose_marginalOp_of_left_zero hf]
  rfl

/-- Orthogonal projection onto `ran (marginalOp e 0)*` when `e ≠ 0`. -/
theorem starProjection_range_adjoint_marginalOp_of_right_zero {e : X} (he : e ≠ 0)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp e (0 : Y)).adjoint.range.starProjection T =
      (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e := by
  rw [starProjection_range_adjoint_marginalOp_eq_moorePenrose,
    moorePenrose_marginalOp_of_right_zero he]
  rfl

/-- Orthogonal projection onto `ran (marginalOp 0 0)*` is `0`. -/
theorem starProjection_range_adjoint_marginalOp_of_eq_zero
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp (0 : X) (0 : Y)).adjoint.range.starProjection T = 0 := by
  rw [starProjection_range_adjoint_marginalOp_eq_moorePenrose,
    moorePenrose_marginalOp_of_eq_zero]

/-! ### Metric projection onto the least-squares marginal fiber -/

/-- The least-squares marginal fiber `C = A⁻¹(P_{ran A}(s, r))` in `HilbertSchmidtOp ℝ X Y`. -/
def marginalFiber (e : X) (f : Y) (s : Y) (r : X) :
    Set (TauCeti.HilbertSchmidtOp ℝ X Y) :=
  (marginalOp e f) ⁻¹' {(marginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))}

/-- Definitional unfolding of `marginalFiber`. -/
theorem marginalFiber_def (e : X) (f : Y) (s : Y) (r : X) :
    marginalFiber e f s r =
      (marginalOp e f) ⁻¹' {(marginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))} := rfl

/-- Membership characterization of `marginalFiber`: `T ∈ C` iff `T e = s̄` and `T* f = r̄`. -/
theorem mem_marginalFiber_iff (e : X) (f : Y) (s : Y) (r : X)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    T ∈ marginalFiber e f s r ↔
      T.toContinuousLinearMap e =
          ((marginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))).fst ∧
        T.toContinuousLinearMap.adjoint f =
          ((marginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))).snd := by
  simp only [marginalFiber_def, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' := congrArg WithLp.ofLp h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨h1, h2⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext h1 h2

/-- When `(s, r) ∈ ran A` (the consistent case), `marginalFiber e f s r` is simply
`{T | T e = s ∧ T* f = r}`. -/
theorem marginalFiber_eq_of_mem_range {e : X} {f : Y} {s : Y} {r : X}
    (hsr : WithLp.toLp 2 (s, r) ∈ (marginalOp e f).range) :
    marginalFiber e f s r =
      {T : TauCeti.HilbertSchmidtOp ℝ X Y |
        T.toContinuousLinearMap e = s ∧ T.toContinuousLinearMap.adjoint f = r} := by
  ext T
  rw [mem_marginalFiber_iff, Submodule.starProjection_eq_self_iff.mpr hsr]
  rfl

/-- `marginalFiber e f s r` is always nonempty. -/
theorem marginalFiber_nonempty (e : X) (f : Y) (s : Y) (r : X) :
    (marginalFiber e f s r).Nonempty :=
  preimage_starProjection_range_nonempty (marginalOp e f) (isClosed_range_marginalOp e f)
    (WithLp.toLp 2 (s, r))

/-- Explicit metric projection formula onto `marginalFiber e f s r` when `e ≠ 0` and `f ≠ 0`. -/
theorem metricProj_marginalFiber_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0)
    (s : Y) (r : X) (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    Optimization.metricProj (marginalFiber e f s r) T =
      T - (‖e‖ ^ 2)⁻¹ • (hsRankOne (T.toContinuousLinearMap e - s) e -
            (⟪f, T.toContinuousLinearMap e - s⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) -
        (‖f‖ ^ 2)⁻¹ • (hsRankOne f (T.toContinuousLinearMap.adjoint f - r) -
            (⟪e, T.toContinuousLinearMap.adjoint f - r⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) •
              hsRankOne f e) := by
  rw [marginalFiber_def,
    metricProj_preimage_starProjection_range (marginalOp e f) (isClosed_range_marginalOp e f),
    moorePenrose_marginalOp_of_ne_zero he hf]
  simp only [WithLp.sub_fst, WithLp.sub_snd, marginalOp_apply_fst, marginalOp_apply_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  abel

/-- Metric projection onto `marginalFiber 0 f s r` when `f ≠ 0`. -/
theorem metricProj_marginalFiber_of_left_zero {f : Y} (hf : f ≠ 0) (s : Y) (r : X)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    Optimization.metricProj (marginalFiber (0 : X) f s r) T =
      T - (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f - r) := by
  rw [marginalFiber_def,
    metricProj_preimage_starProjection_range (marginalOp (0 : X) f)
      (isClosed_range_marginalOp (0 : X) f),
    moorePenrose_marginalOp_of_left_zero hf]
  rfl

/-- Metric projection onto `marginalFiber e 0 s r` when `e ≠ 0`. -/
theorem metricProj_marginalFiber_of_right_zero {e : X} (he : e ≠ 0) (s : Y) (r : X)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    Optimization.metricProj (marginalFiber e (0 : Y) s r) T =
      T - (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e - s) e := by
  rw [marginalFiber_def,
    metricProj_preimage_starProjection_range (marginalOp e (0 : Y))
      (isClosed_range_marginalOp e (0 : Y)),
    moorePenrose_marginalOp_of_right_zero he]
  rfl

/-- Metric projection onto `marginalFiber 0 0 s r` is the identity. -/
theorem metricProj_marginalFiber_of_eq_zero (s : Y) (r : X)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    Optimization.metricProj (marginalFiber (0 : X) (0 : Y) s r) T = T := by
  rw [marginalFiber_def,
    metricProj_preimage_starProjection_range (marginalOp (0 : X) (0 : Y))
      (isClosed_range_marginalOp (0 : X) (0 : Y)),
    moorePenrose_marginalOp_of_eq_zero, sub_zero]

/-- Unified metric projection formula onto `marginalFiber e f s r` across all four cases using
`auxDelta`. -/
theorem metricProj_marginalFiber_unified (e : X) (f : Y) (s : Y) (r : X)
    (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    Optimization.metricProj (marginalFiber e f s r) T =
      T - (auxDelta (‖e‖ ^ 2))⁻¹ • (hsRankOne (T.toContinuousLinearMap e - s) e -
            (⟪f, T.toContinuousLinearMap e - s⟫_ℝ / auxDelta (‖e‖ ^ 2 + ‖f‖ ^ 2)) •
              hsRankOne f e) -
        (auxDelta (‖f‖ ^ 2))⁻¹ • (hsRankOne f (T.toContinuousLinearMap.adjoint f - r) -
            (⟪e, T.toContinuousLinearMap.adjoint f - r⟫_ℝ / auxDelta (‖e‖ ^ 2 + ‖f‖ ^ 2)) •
              hsRankOne f e) := by
  rw [marginalFiber_def,
    metricProj_preimage_starProjection_range (marginalOp e f) (isClosed_range_marginalOp e f),
    moorePenrose_marginalOp_unified e f]
  simp only [WithLp.sub_fst, WithLp.sub_snd, marginalOp_apply_fst, marginalOp_apply_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  abel

end RangeProjectionsAndFibers

/-! ### Self-space corollaries (`Y = X`) -/

section SelfSpaceCorollaries

variable {X : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The affine constraint set `{T ∈ H | T e = γ • e ∧ T* f = γ • f}` on `HilbertSchmidtOp ℝ X X`. -/
def eigenMarginalSet (e f : X) (γ : ℝ) : Set (TauCeti.HilbertSchmidtOp ℝ X X) :=
  {T | T.toContinuousLinearMap e = γ • e ∧ T.toContinuousLinearMap.adjoint f = γ • f}

/-- Definitional unfolding of `eigenMarginalSet`. -/
theorem eigenMarginalSet_def (e f : X) (γ : ℝ) :
    eigenMarginalSet e f γ =
      {T | T.toContinuousLinearMap e = γ • e ∧ T.toContinuousLinearMap.adjoint f = γ • f} := rfl

@[simp, grind =]
theorem mem_eigenMarginalSet_iff {e f : X} {γ : ℝ} {T : TauCeti.HilbertSchmidtOp ℝ X X} :
    T ∈ eigenMarginalSet e f γ ↔
      T.toContinuousLinearMap e = γ • e ∧ T.toContinuousLinearMap.adjoint f = γ • f := Iff.rfl

/-- `eigenMarginalSet e f γ` is always nonempty for `e ≠ 0`, `f ≠ 0`, even in infinite dimensions
(the explicit rank-two witness `γ • (E + F - F ∘ E)` lies in `HilbertSchmidtOp ℝ X X`). -/
theorem eigenMarginalSet_nonempty {e f : X} (he : e ≠ 0) (hf : f ≠ 0) (γ : ℝ) :
    (eigenMarginalSet e f γ).Nonempty := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  set E : TauCeti.HilbertSchmidtOp ℝ X X := (‖e‖ ^ 2)⁻¹ • hsRankOne e e
  set F : TauCeti.HilbertSchmidtOp ℝ X X := (‖f‖ ^ 2)⁻¹ • hsRankOne f f
  refine ⟨γ • (E + F - (⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) • hsRankOne f e), ?_, ?_⟩
  · simp only [E, F, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      smul_apply, sub_apply, add_apply, hsRankOne_apply, real_inner_self_eq_norm_sq, smul_smul]
    rw [inv_mul_cancel₀ he2, one_smul]
    have hc : (‖f‖ ^ 2)⁻¹ * ⟪f, e⟫_ℝ - ⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2) * ‖e‖ ^ 2 = 0 := by
      field_simp [he2, hf2]
      ring
    rw [add_sub_assoc, ← sub_smul, hc, zero_smul, add_zero]
  · simp only [E, F, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      map_smul, map_sub, map_add, smul_apply, sub_apply, add_apply,
      toContinuousLinearMap_hsRankOne, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, smul_smul]
    rw [inv_mul_cancel₀ hf2, one_smul]
    have hc : (‖e‖ ^ 2)⁻¹ * ⟪e, f⟫_ℝ - ⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2) * ‖f‖ ^ 2 = 0 := by
      rw [real_inner_comm e f]
      field_simp [he2, hf2]
      ring
    have hrearr :
        ((‖e‖ ^ 2)⁻¹ * ⟪e, f⟫_ℝ) • e + f - (⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2) * ‖f‖ ^ 2) • e =
          f + ((‖e‖ ^ 2)⁻¹ * ⟪e, f⟫_ℝ - ⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2) * ‖f‖ ^ 2) • e := by
      rw [sub_smul]
      abel
    rw [hrearr, hc, zero_smul, add_zero]

/-- On any real Hilbert space `X`, the rank-one projection `E = ‖e‖⁻² (e ⊗ e)` equals `P_{ℝ e}`. -/
theorem toContinuousLinearMap_inv_norm_sq_hsRankOne_self {e : X} (he : e ≠ 0) :
    ((‖e‖ ^ 2)⁻¹ • hsRankOne e e).toContinuousLinearMap =
      (Submodule.span ℝ ({e} : Set X)).starProjection := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_hsRankOne_self, smul_smul, inv_mul_cancel₀ he2, one_smul]

/-- For any real Hilbert space `X`, nonzero `e, f : X`, and `γ : ℝ`, setting `E = P_{ℝ e}` and
`F = P_{ℝ f}`, the metric projection onto `{T ∈ H | T e = γ e ∧ T* f = γ f}` has underlying
bounded linear operator `γ • 1 + (1 - F) ∘ (T - γ • 1) ∘ (1 - E)`. -/
theorem metricProj_eigenMarginalSet_toContinuousLinearMap {e f : X} (he : e ≠ 0) (hf : f ≠ 0)
    (γ : ℝ) (T : TauCeti.HilbertSchmidtOp ℝ X X) :
    let E : X →L[ℝ] X := (Submodule.span ℝ ({e} : Set X)).starProjection
    let F : X →L[ℝ] X := (Submodule.span ℝ ({f} : Set X)).starProjection
    (Optimization.metricProj (eigenMarginalSet e f γ) T).toContinuousLinearMap =
      γ • ContinuousLinearMap.id ℝ X +
        (ContinuousLinearMap.id ℝ X - F) ∘L
          (T.toContinuousLinearMap - γ • ContinuousLinearMap.id ℝ X) ∘L
          (ContinuousLinearMap.id ℝ X - E) := by
  intro E F
  have hmem_ran : WithLp.toLp 2 (γ • e, γ • f) ∈ (marginalOp e f).range := by
    obtain ⟨S, hSe, hSf⟩ := eigenMarginalSet_nonempty he hf γ
    exact ⟨S, WithLp.ofLp_injective 2 (Prod.ext hSe hSf)⟩
  have hC : eigenMarginalSet e f γ = marginalFiber e f (γ • e) (γ • f) :=
    (marginalFiber_eq_of_mem_range hmem_ran).symm
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  have hsum : ‖e‖ ^ 2 + ‖f‖ ^ 2 ≠ 0 := by positivity
  have hE : E = (‖e‖ ^ 2)⁻¹ • (hsRankOne e e).toContinuousLinearMap := by
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_inv_norm_sq_hsRankOne_self he]
  have hF : F = (‖f‖ ^ 2)⁻¹ • (hsRankOne f f).toContinuousLinearMap := by
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_inv_norm_sq_hsRankOne_self hf]
  rw [hC, metricProj_marginalFiber_of_ne_zero he hf]
  ext x
  have hinner_eq :
      ⟪e, T.toContinuousLinearMap.adjoint f - γ • f⟫_ℝ =
        ⟪f, T.toContinuousLinearMap e - γ • e⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (T.toContinuousLinearMap e) f, real_inner_comm e f]
  have hE_x : E x = ((‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ) • e := by
    rw [hE]
    simp [smul_smul]
  have hF_apply : ∀ z : X, F z = ((‖f‖ ^ 2)⁻¹ * ⟪f, z⟫_ℝ) • f := fun z ↦ by
    rw [hF]
    simp [smul_smul]
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, hsRankOne_apply, hinner_eq, hE_x, hF_apply]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, smul_sub, smul_smul]
  have h_adj_fx :
      ⟪T.toContinuousLinearMap.adjoint f, x⟫_ℝ = ⟪f, T.toContinuousLinearMap x⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [h_adj_fx]
  have hc_e : (‖e‖ ^ 2)⁻¹ * (⟪e, x⟫_ℝ * γ) = γ * ((‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ) := by ring
  rw [hc_e]
  have hlhs_f :
      ((‖f‖ ^ 2)⁻¹ * (⟪f, T.toContinuousLinearMap x⟫_ℝ - γ * ⟪f, x⟫_ℝ)) • f =
        ((‖f‖ ^ 2)⁻¹ * ⟪f, T.toContinuousLinearMap x⟫_ℝ) • f -
          ((‖f‖ ^ 2)⁻¹ * (γ * ⟪f, x⟫_ℝ)) • f := by
    rw [mul_sub, sub_smul]
  have hrhs_expand :
      ((‖f‖ ^ 2)⁻¹ *
          (⟪f, T.toContinuousLinearMap x⟫_ℝ -
            (‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ * ⟪f, T.toContinuousLinearMap e⟫_ℝ -
            (γ * ⟪f, x⟫_ℝ - γ * ((‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ) * ⟪f, e⟫_ℝ))) • f =
        ((‖f‖ ^ 2)⁻¹ * ⟪f, T.toContinuousLinearMap x⟫_ℝ) • f -
          ((‖f‖ ^ 2)⁻¹ * (γ * ⟪f, x⟫_ℝ)) • f -
          ((‖e‖ ^ 2)⁻¹ * ((⟪f, T.toContinuousLinearMap e⟫_ℝ - γ * ⟪f, e⟫_ℝ) /
              (‖e‖ ^ 2 + ‖f‖ ^ 2) * ⟪e, x⟫_ℝ)) • f -
          ((‖f‖ ^ 2)⁻¹ * ((⟪f, T.toContinuousLinearMap e⟫_ℝ - γ * ⟪f, e⟫_ℝ) /
              (‖e‖ ^ 2 + ‖f‖ ^ 2) * ⟪e, x⟫_ℝ)) • f := by
    have hscal :
        (‖f‖ ^ 2)⁻¹ *
            (⟪f, T.toContinuousLinearMap x⟫_ℝ -
              (‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ * ⟪f, T.toContinuousLinearMap e⟫_ℝ -
              (γ * ⟪f, x⟫_ℝ - γ * ((‖e‖ ^ 2)⁻¹ * ⟪e, x⟫_ℝ) * ⟪f, e⟫_ℝ)) =
          (‖f‖ ^ 2)⁻¹ * ⟪f, T.toContinuousLinearMap x⟫_ℝ -
            (‖f‖ ^ 2)⁻¹ * (γ * ⟪f, x⟫_ℝ) -
            (‖e‖ ^ 2)⁻¹ * ((⟪f, T.toContinuousLinearMap e⟫_ℝ - γ * ⟪f, e⟫_ℝ) /
              (‖e‖ ^ 2 + ‖f‖ ^ 2) * ⟪e, x⟫_ℝ) -
            (‖f‖ ^ 2)⁻¹ * ((⟪f, T.toContinuousLinearMap e⟫_ℝ - γ * ⟪f, e⟫_ℝ) /
              (‖e‖ ^ 2 + ‖f‖ ^ 2) * ⟪e, x⟫_ℝ) := by
      field_simp [he2, hf2, hsum]
      ring
    rw [hscal, sub_smul, sub_smul, sub_smul]
  rw [hlhs_f, hrhs_expand]
  abel

/-- For any real Hilbert space `X`, nonzero `e, f : X`, and `γ : ℝ`, setting
`E = ‖e‖⁻² (e ⊗ e)`, `F = ‖f‖⁻² (f ⊗ f)`, `IminusE = 1 - P_{ℝ e}`, and `IminusF = 1 - P_{ℝ f}`,
the metric projection onto `{T ∈ H | T e = γ e ∧ T* f = γ f}` inside `HilbertSchmidtOp ℝ X X` is
`γ • (E + F - (⟪f, e⟫ / (‖e‖² ‖f‖²)) • (f ⊗ e)) + (1 - P_{ℝ f}) ∘ T ∘ (1 - P_{ℝ e})`. -/
theorem metricProj_eigenMarginalSet {e f : X} (he : e ≠ 0) (hf : f ≠ 0)
    (γ : ℝ) (T : TauCeti.HilbertSchmidtOp ℝ X X) :
    let E : TauCeti.HilbertSchmidtOp ℝ X X := (‖e‖ ^ 2)⁻¹ • hsRankOne e e
    let F : TauCeti.HilbertSchmidtOp ℝ X X := (‖f‖ ^ 2)⁻¹ • hsRankOne f f
    let IminusE : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - (Submodule.span ℝ ({e} : Set X)).starProjection
    let IminusF : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - (Submodule.span ℝ ({f} : Set X)).starProjection
    Optimization.metricProj (eigenMarginalSet e f γ) T =
      γ • (E + F - (⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) • hsRankOne f e) +
        TauCeti.HilbertSchmidtOp.postComp IminusF
          (TauCeti.HilbertSchmidtOp.preComp IminusE T) := by
  intro E F IminusE IminusF
  apply TauCeti.OperatorGauge.Carrier.ext
  have h10 := metricProj_eigenMarginalSet_toContinuousLinearMap he hf γ T
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  have hE : E.toContinuousLinearMap = (Submodule.span ℝ ({e} : Set X)).starProjection :=
    toContinuousLinearMap_inv_norm_sq_hsRankOne_self he
  have hF : F.toContinuousLinearMap = (Submodule.span ℝ ({f} : Set X)).starProjection :=
    toContinuousLinearMap_inv_norm_sq_hsRankOne_self hf
  rw [h10]
  ext x
  have hFE :
      ((Submodule.span ℝ ({f} : Set X)).starProjection
          ((Submodule.span ℝ ({e} : Set X)).starProjection x)) =
        (⟪f, e⟫_ℝ / (‖e‖ ^ 2 * ‖f‖ ^ 2)) • (hsRankOne f e).toContinuousLinearMap x := by
    rw [← hE, ← hF]
    simp only [E, F, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      smul_apply, hsRankOne_apply, real_inner_smul_right, smul_smul]
    congr 1
    field_simp [he2, hf2]
  simp only [IminusE, IminusF, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp,
    hE, hF, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul, smul_add, smul_sub]
  rw [hFE]
  abel

/-- On a finite-dimensional real Hilbert space `X`, the identity operator belongs to
`HilbertSchmidtOp ℝ X X` and the metric projection onto `{T ∈ H | T e = γ e ∧ T* f = γ f}` equals
`γ • idHS + (1 - P_{ℝ f}) ∘ (T - γ • idHS) ∘ (1 - P_{ℝ e})` inside `HilbertSchmidtOp ℝ X X`. -/
theorem metricProj_eigenMarginalSet_of_finiteDimensional [FiniteDimensional ℝ X]
    {e f : X} (he : e ≠ 0) (hf : f ≠ 0) (γ : ℝ) (T : TauCeti.HilbertSchmidtOp ℝ X X) :
    let idHS : TauCeti.HilbertSchmidtOp ℝ X X :=
      TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (ContinuousLinearMap.id ℝ X)
        (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _)
    let IminusE : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - (Submodule.span ℝ ({e} : Set X)).starProjection
    let IminusF : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - (Submodule.span ℝ ({f} : Set X)).starProjection
    Optimization.metricProj (eigenMarginalSet e f γ) T =
      γ • idHS +
        TauCeti.HilbertSchmidtOp.postComp IminusF
          (TauCeti.HilbertSchmidtOp.preComp IminusE (T - γ • idHS)) := by
  intro idHS IminusE IminusF
  apply TauCeti.OperatorGauge.Carrier.ext
  have h10 := metricProj_eigenMarginalSet_toContinuousLinearMap he hf γ T
  rw [h10]
  ext x
  simp only [idHS, IminusE, IminusF,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]

/-- On `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`), for every nonzero scalar `γ : ℝ`, the scalar operator
`γ • id` is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_smul_id_lp_nat_real {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ (γ • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsHilbertSchmidt := by
  intro hHS
  have hid : (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsHilbertSchmidt := by
    have hsmul := hHS.smul γ⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hγ, one_smul] at hsmul
  exact TauCeti.HilbertSchmidtOp.not_isHilbertSchmidt_id_lp_nat_real hid

/-- For any real Hilbert space `X` and nonzero `e : X`, setting `E = ‖e‖⁻² (e ⊗ e)` and
`C = {T ∈ H | T e = e ∧ T* e = e}`, we have `P_C(T) = E + (1 - P_{ℝ e}) ∘ T ∘ (1 - P_{ℝ e})`
for every `T ∈ H`. -/
theorem metricProj_fixedMarginalSet {e : X} (he : e ≠ 0)
    (T : TauCeti.HilbertSchmidtOp ℝ X X) :
    let E : TauCeti.HilbertSchmidtOp ℝ X X := (‖e‖ ^ 2)⁻¹ • hsRankOne e e
    let IminusE : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - (Submodule.span ℝ ({e} : Set X)).starProjection
    Optimization.metricProj (eigenMarginalSet e e 1) T =
      E + TauCeti.HilbertSchmidtOp.postComp IminusE
        (TauCeti.HilbertSchmidtOp.preComp IminusE T) := by
  intro E IminusE
  apply TauCeti.OperatorGauge.Carrier.ext
  have h10 := metricProj_eigenMarginalSet_toContinuousLinearMap he he 1 T
  have hE : E.toContinuousLinearMap = (Submodule.span ℝ ({e} : Set X)).starProjection :=
    toContinuousLinearMap_inv_norm_sq_hsRankOne_self he
  rw [h10]
  simp only [one_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp, hE]
  ext x
  simp only [IminusE, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub]
  have hstar :
      (Submodule.span ℝ ({e} : Set X)).starProjection
          ((Submodule.span ℝ ({e} : Set X)).starProjection x) =
        (Submodule.span ℝ ({e} : Set X)).starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)
  rw [hstar]
  abel

end SelfSpaceCorollaries

end Papers.arxiv_2105_12222
