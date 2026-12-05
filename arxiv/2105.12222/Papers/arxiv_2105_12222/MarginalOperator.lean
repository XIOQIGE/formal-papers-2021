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

public import Papers.arxiv_2105_12222.Foundations

/-!
# Hilbert–Schmidt Marginal Operator and Its Moore–Penrose Inverse

Formalization of the first half of Section 2 of Bauschke, Singh, and Wang,
*Projecting onto rectangular matrices with prescribed row and column sums* (`arXiv:2105.12222v3`).

Given real Hilbert spaces $X$ and $Y$ and fixed vectors $e \in X$, $f \in Y$, we define the
continuous linear operator
$$
  \mathcal{A} : \mathcal{H} \to Y \oplus_2 X,
  \qquad T \mapsto (T e, T^* f),
$$
where $\mathcal{H}$ (`TauCeti.HilbertSchmidtOp ℝ X Y`) is the Hilbert space of
Hilbert–Schmidt operators from $X$ to $Y$, and prove:

1. **Operator norm** (Proposition 2.1): $\|\mathcal{A}\| = \sqrt{\|e\|^2 + \|f\|^2}$ when
   $e \ne 0$ and $f \ne 0$, and for all $(e, f) \in X \times Y$ whenever $X$ and $Y$ are
   nontrivial.
2. **Closed range** (Proposition 2.2): complete four-case classification
   of $\mathrm{ran}\,\mathcal{A}$ and unconditional closedness `isClosed_range_marginalOp`.
3. **Adjoint** (Proposition 2.3):
   $\mathcal{A}^*(y, x) = y \otimes e + f \otimes x$.
4. **Moore–Penrose inverse** (Theorems 2.4 & 2.5, and
   Corollary 2.6): explicit closed-form formulas for $\mathcal{A}^\dagger(y, x)$ in all four
   cases and unified via $\delta(\xi)$.

## Main declarations

- `marginalOp`, `marginalOp_apply`, `norm_marginalOp_le`,
  `norm_marginalOp_eq_of_ne_zero`, `norm_marginalOp_eq_of_nontrivial`: operator definition and norm.
- `range_marginalOp_of_eq_zero`, `range_marginalOp_of_left_zero`,
  `range_marginalOp_of_right_zero`, `range_marginalOp_of_ne_zero`,
  `isClosed_range_marginalOp`: Proposition 2.2.
- `adjoint_marginalOp_apply`: Proposition 2.3.
- `moorePenrose_marginalOp_of_ne_zero`, `moorePenrose_marginalOp_of_left_zero`,
  `moorePenrose_marginalOp_of_right_zero`, `moorePenrose_marginalOp_of_eq_zero`,
  `moorePenrose_marginalOp_unified`: Theorems 2.4–2.5 & Corollary 2.6.

## Source correspondence

- `\label{e:defA}`: `marginalOp`.
- Proposition 2.1 (lines 825–852): `norm_marginalOp_eq_of_nontrivial`,
  `norm_marginalOp_eq_of_ne_zero`.
- `\label{p:therange}` (Proposition 2.2): `range_marginalOp_*`,
  `isClosed_range_marginalOp`.
- `\label{p:A^*}` (Proposition 2.3): `adjoint_marginalOp_apply`.
- `\label{t:Adagger}` (Theorem 2.4): `moorePenrose_marginalOp_of_ne_zero`.
- `\label{t:rest}` (Theorem 2.5): `moorePenrose_marginalOp_of_left_zero`,
  `moorePenrose_marginalOp_of_right_zero`, `moorePenrose_marginalOp_of_eq_zero`.
- Corollary 2.6 (lines 1264–1275): `moorePenrose_marginalOp_unified`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2105_12222

section MarginalOperator

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The marginal evaluation operator `A(T) = (T e, T* f)` from `HilbertSchmidtOp ℝ X Y` into the
Hilbert direct sum `WithLp 2 (Y × X)`. -/
def marginalOp (e : X) (f : Y) :
    TauCeti.HilbertSchmidtOp ℝ X Y →L[ℝ] WithLp 2 (Y × X) :=
  LinearMap.mkContinuous
    { toFun T := WithLp.toLp 2 (T.toContinuousLinearMap e, T.toContinuousLinearMap.adjoint f)
      map_add' S T := by
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' c T := by
        apply WithLp.ofLp_injective 2
        ext <;> simp }
    (√(‖e‖ ^ 2 + ‖f‖ ^ 2)) fun T ↦ by
      have hsq :
          ‖(WithLp.toLp 2 (T.toContinuousLinearMap e,
              T.toContinuousLinearMap.adjoint f) : WithLp 2 (Y × X))‖ ^ 2 ≤
            (√(‖e‖ ^ 2 + ‖f‖ ^ 2) * ‖T‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow,
          Real.sq_sqrt (by positivity)]
        have h1 : ‖T.toContinuousLinearMap e‖ ≤ ‖T‖ * ‖e‖ :=
          (T.toContinuousLinearMap.le_opNorm e).trans
            (mul_le_mul_of_nonneg_right (opNorm_le_norm_hilbertSchmidtOp T) (norm_nonneg e))
        have h2 : ‖T.toContinuousLinearMap.adjoint f‖ ≤ ‖T‖ * ‖f‖ := by
          have hadj : ‖T.toContinuousLinearMap.adjoint‖ = ‖T.toContinuousLinearMap‖ :=
            ContinuousLinearMap.adjoint.norm_map T.toContinuousLinearMap
          calc ‖T.toContinuousLinearMap.adjoint f‖
              ≤ ‖T.toContinuousLinearMap.adjoint‖ * ‖f‖ :=
                T.toContinuousLinearMap.adjoint.le_opNorm f
            _ = ‖T.toContinuousLinearMap‖ * ‖f‖ := by rw [hadj]
            _ ≤ ‖T‖ * ‖f‖ :=
                mul_le_mul_of_nonneg_right (opNorm_le_norm_hilbertSchmidtOp T) (norm_nonneg f)
        have h1sq : ‖T.toContinuousLinearMap e‖ ^ 2 ≤ (‖T‖ * ‖e‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2sq : ‖T.toContinuousLinearMap.adjoint f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Definitional evaluation of `marginalOp`. -/
@[simp, grind =]
theorem marginalOp_apply (e : X) (f : Y) (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    marginalOp e f T =
      WithLp.toLp 2 (T.toContinuousLinearMap e, T.toContinuousLinearMap.adjoint f) := rfl

@[simp]
theorem marginalOp_apply_fst (e : X) (f : Y) (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp e f T).fst = T.toContinuousLinearMap e := rfl

@[simp]
theorem marginalOp_apply_snd (e : X) (f : Y) (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (marginalOp e f T).snd = T.toContinuousLinearMap.adjoint f := rfl

/-- Evaluation of `marginalOp e f` on a rank-one operator `v ⊗ u`. -/
theorem marginalOp_hsRankOne (e : X) (f : Y) (v : Y) (u : X) :
    marginalOp e f (hsRankOne v u) =
      WithLp.toLp 2 (⟪u, e⟫_ℝ • v, ⟪v, f⟫_ℝ • u) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [InnerProductSpace.adjoint_rankOne]

/-- Upper bound `‖marginalOp e f‖ ≤ √(‖e‖² + ‖f‖²)`. -/
theorem norm_marginalOp_le (e : X) (f : Y) :
    ‖marginalOp e f‖ ≤ √(‖e‖ ^ 2 + ‖f‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Exact operator norm `‖marginalOp e f‖ = √(‖e‖² + ‖f‖²)` when `e ≠ 0` and `f ≠ 0`, proved via
the rank-one witness `T = f ⊗ e`. -/
theorem norm_marginalOp_eq_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0) :
    ‖marginalOp e f‖ = √(‖e‖ ^ 2 + ‖f‖ ^ 2) := by
  refine le_antisymm (norm_marginalOp_le e f) ?_
  set T : TauCeti.HilbertSchmidtOp ℝ X Y := hsRankOne f e
  have hT_norm : ‖T‖ = ‖f‖ * ‖e‖ := norm_hsRankOne f e
  have hT_pos : 0 < ‖T‖ := by
    rw [hT_norm]
    exact mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr he)
  have hAT_sq : ‖marginalOp e f T‖ ^ 2 = (‖T‖ * √(‖e‖ ^ 2 + ‖f‖ ^ 2)) ^ 2 := by
    rw [marginalOp_hsRankOne, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      mul_pow ‖T‖ (√(‖e‖ ^ 2 + ‖f‖ ^ 2)) 2, Real.sq_sqrt (by positivity), hT_norm]
    ring
  have hAT : ‖marginalOp e f T‖ = ‖T‖ * √(‖e‖ ^ 2 + ‖f‖ ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hAT_sq
  have hle : ‖T‖ * √(‖e‖ ^ 2 + ‖f‖ ^ 2) ≤ ‖marginalOp e f‖ * ‖T‖ := by
    rw [← hAT]
    exact (marginalOp e f).le_opNorm T
  nlinarith

/-- Exact operator norm `‖marginalOp e f‖ = √(‖e‖² + ‖f‖²)` for all `(e, f) ∈ X × Y` whenever
both Hilbert spaces `X` and `Y` are nontrivial. -/
theorem norm_marginalOp_eq_of_nontrivial [Nontrivial X] [Nontrivial Y] (e : X) (f : Y) :
    ‖marginalOp e f‖ = √(‖e‖ ^ 2 + ‖f‖ ^ 2) := by
  by_cases he : e = 0
  · by_cases hf : f = 0
    · subst he hf
      refine le_antisymm ?_ (by simp)
      simpa using norm_marginalOp_le (0 : X) (0 : Y)
    · subst he
      refine le_antisymm (norm_marginalOp_le (0 : X) f) ?_
      obtain ⟨u, hu⟩ := exists_ne (0 : X)
      set T : TauCeti.HilbertSchmidtOp ℝ X Y := hsRankOne f u
      have hT_pos : 0 < ‖T‖ := by
        rw [norm_hsRankOne]
        exact mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hu)
      have hAT_sq : ‖marginalOp (0 : X) f T‖ ^ 2 = (‖T‖ * ‖f‖) ^ 2 := by
        rw [marginalOp_hsRankOne, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
          inner_zero_right, zero_smul, norm_zero, zero_pow two_ne_zero, zero_add,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_hsRankOne]
        ring
      have hAT : ‖marginalOp (0 : X) f T‖ = ‖T‖ * ‖f‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hAT_sq
      have hle : ‖T‖ * ‖f‖ ≤ ‖marginalOp (0 : X) f‖ * ‖T‖ := by
        rw [← hAT]
        exact (marginalOp (0 : X) f).le_opNorm T
      have hnorm : ‖f‖ ≤ ‖marginalOp (0 : X) f‖ := by nlinarith
      simpa [Real.sqrt_sq (norm_nonneg f)] using hnorm
  · by_cases hf : f = 0
    · subst hf
      refine le_antisymm (norm_marginalOp_le e (0 : Y)) ?_
      obtain ⟨v, hv⟩ := exists_ne (0 : Y)
      set T : TauCeti.HilbertSchmidtOp ℝ X Y := hsRankOne v e
      have hT_pos : 0 < ‖T‖ := by
        rw [norm_hsRankOne]
        exact mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr he)
      have hAT_sq : ‖marginalOp e (0 : Y) T‖ ^ 2 = (‖T‖ * ‖e‖) ^ 2 := by
        rw [marginalOp_hsRankOne, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
          inner_zero_right, zero_smul, norm_zero, zero_pow two_ne_zero, add_zero,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_hsRankOne]
        ring
      have hAT : ‖marginalOp e (0 : Y) T‖ = ‖T‖ * ‖e‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hAT_sq
      have hle : ‖T‖ * ‖e‖ ≤ ‖marginalOp e (0 : Y)‖ * ‖T‖ := by
        rw [← hAT]
        exact (marginalOp e (0 : Y)).le_opNorm T
      have hnorm : ‖e‖ ≤ ‖marginalOp e (0 : Y)‖ := by nlinarith
      simpa [Real.sqrt_sq (norm_nonneg e)] using hnorm
    · exact norm_marginalOp_eq_of_ne_zero he hf

/-! ### Range classification and closedness -/

/-- If `e = 0` and `f = 0`, then `ran (marginalOp 0 0) = ⊥`. -/
theorem range_marginalOp_of_eq_zero :
    (marginalOp (0 : X) (0 : Y)).range = ⊥ := by
  ext p
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_bot]
  constructor
  · rintro ⟨T, rfl⟩
    apply WithLp.ofLp_injective 2
    ext <;> simp
  · rintro rfl
    exact ⟨0, map_zero _⟩

/-- If `e = 0` and `f ≠ 0`, then `ran (marginalOp 0 f) = {p | p.fst = 0}`. -/
theorem range_marginalOp_of_left_zero {f : Y} (hf : f ≠ 0) :
    ((marginalOp (0 : X) f).range : Set (WithLp 2 (Y × X))) =
      {p | p.fst = 0} := by
  ext p
  simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, rfl⟩
    simp
  · intro hp1
    have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
    refine ⟨(‖f‖ ^ 2)⁻¹ • hsRankOne f p.snd, ?_⟩
    apply WithLp.ofLp_injective 2
    rw [map_smul, marginalOp_hsRankOne]
    ext
    · simp [hp1]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_real_eq_id, id_eq, smul_smul, inv_mul_cancel₀ hf2, one_smul, WithLp.ofLp_snd]

/-- If `e ≠ 0` and `f = 0`, then `ran (marginalOp e 0) = {p | p.snd = 0}`. -/
theorem range_marginalOp_of_right_zero {e : X} (he : e ≠ 0) :
    ((marginalOp e (0 : Y)).range : Set (WithLp 2 (Y × X))) =
      {p | p.snd = 0} := by
  ext p
  simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, rfl⟩
    simp
  · intro hp2
    have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
    refine ⟨(‖e‖ ^ 2)⁻¹ • hsRankOne p.fst e, ?_⟩
    apply WithLp.ofLp_injective 2
    rw [map_smul, marginalOp_hsRankOne]
    ext
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_real_eq_id, id_eq, smul_smul, inv_mul_cancel₀ he2, one_smul, WithLp.ofLp_fst]
    · simp [hp2]

/-- If `e ≠ 0` and `f ≠ 0`, then `ran (marginalOp e f) = {(f, -e)}ᗮ`. -/
theorem range_marginalOp_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0) :
    (marginalOp e f).range =
      (Submodule.span ℝ ({WithLp.toLp 2 (f, -e)} : Set (WithLp 2 (Y × X))))ᗮ := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  ext p
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  have hinner_iff :
      ⟪WithLp.toLp 2 (f, -e), p⟫_ℝ = 0 ↔ ⟪f, p.fst⟫_ℝ = ⟪e, p.snd⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_left]
    constructor <;> intro h <;> linarith
  rw [hinner_iff]
  constructor
  · rintro ⟨T, rfl⟩
    simp only [marginalOp_apply_fst, marginalOp_apply_snd]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  · intro hbal
    by_cases h0 : ⟪e, p.snd⟫_ℝ = 0
    · have hfy : ⟪f, p.fst⟫_ℝ = 0 := hbal.trans h0
      have h0' : ⟪p.snd, e⟫_ℝ = 0 := by rwa [real_inner_comm]
      have hfy' : ⟪p.fst, f⟫_ℝ = 0 := by rwa [real_inner_comm]
      refine ⟨(‖f‖ ^ 2)⁻¹ • hsRankOne f p.snd + (‖e‖ ^ 2)⁻¹ • hsRankOne p.fst e, ?_⟩
      apply WithLp.ofLp_injective 2
      rw [map_add, map_smul, map_smul, marginalOp_hsRankOne, marginalOp_hsRankOne]
      ext
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, h0',
          zero_smul, smul_zero, zero_add, real_inner_self_eq_norm_sq, smul_smul,
          inv_mul_cancel₀ he2, one_smul, WithLp.ofLp_fst]
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, hfy',
          zero_smul, smul_zero, add_zero, real_inner_self_eq_norm_sq, smul_smul,
          inv_mul_cancel₀ hf2, one_smul, WithLp.ofLp_snd]
    · set ζ : ℝ := (⟪e, p.snd⟫_ℝ)⁻¹
      have hfy_ne : ⟪f, p.fst⟫_ℝ ≠ 0 := by rwa [hbal]
      have h1 : ⟪p.snd, e⟫_ℝ = ⟪e, p.snd⟫_ℝ := real_inner_comm e p.snd
      have h2 : ⟪p.fst, f⟫_ℝ = ⟪f, p.fst⟫_ℝ := real_inner_comm f p.fst
      refine ⟨ζ • hsRankOne p.fst p.snd, ?_⟩
      apply WithLp.ofLp_injective 2
      rw [map_smul, marginalOp_hsRankOne]
      ext
      · simp only [WithLp.ofLp_smul, Prod.smul_fst, h1, smul_smul, ζ, inv_mul_cancel₀ h0,
          one_smul, WithLp.ofLp_fst]
      · simp only [WithLp.ofLp_smul, Prod.smul_snd, h2, ← hbal, smul_smul, ζ,
          inv_mul_cancel₀ hfy_ne, one_smul, WithLp.ofLp_snd]

/-- The range of `marginalOp e f` is always a closed subspace of `WithLp 2 (Y × X)`. -/
theorem isClosed_range_marginalOp (e : X) (f : Y) :
    IsClosed ((marginalOp e f).range : Set (WithLp 2 (Y × X))) := by
  by_cases he : e = 0
  · subst he
    by_cases hf : f = 0
    · subst hf
      rw [range_marginalOp_of_eq_zero]
      exact isClosed_singleton
    · rw [range_marginalOp_of_left_zero hf]
      exact isClosed_eq (WithLp.continuous_fst 2 Y X) continuous_const
  · by_cases hf : f = 0
    · subst hf
      rw [range_marginalOp_of_right_zero he]
      exact isClosed_eq (WithLp.continuous_snd 2 Y X) continuous_const
    · rw [range_marginalOp_of_ne_zero he hf]
      exact Submodule.isClosed_orthogonal _

/-! ### Adjoint of `marginalOp` -/

/-- The Hilbert-space adjoint of `marginalOp e f` sends `(y, x)` to `y ⊗ e + f ⊗ x`. -/
theorem adjoint_marginalOp_apply (e : X) (f : Y) (p : WithLp 2 (Y × X)) :
    (marginalOp e f).adjoint p = hsRankOne p.fst e + hsRankOne f p.snd := by
  refine ext_inner_left ℝ fun T ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd, marginalOp_apply_fst, marginalOp_apply_snd,
    inner_add_right, inner_hsRankOne_right, inner_hsRankOne_right]
  have h2 : ⟪T.toContinuousLinearMap.adjoint f, p.snd⟫_ℝ =
      ⟪T.toContinuousLinearMap p.snd, f⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [h2]

/-! ### Moore–Penrose inverse of `marginalOp` -/

/-- Closed-form formula for the Moore–Penrose inverse of `marginalOp e f` when `e ≠ 0` and
`f ≠ 0`. -/
theorem moorePenrose_marginalOp_of_ne_zero {e : X} {f : Y} (he : e ≠ 0) (hf : f ≠ 0)
    (p : WithLp 2 (Y × X)) :
    (marginalOp e f).moorePenrose (isClosed_range_marginalOp e f) p =
      (‖e‖ ^ 2)⁻¹ • (hsRankOne p.fst e -
          (⟪f, p.fst⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) +
        (‖f‖ ^ 2)⁻¹ • (hsRankOne f p.snd -
          (⟪e, p.snd⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) := by
  set y : Y := p.fst
  set x : X := p.snd
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  have hsum : ‖e‖ ^ 2 + ‖f‖ ^ 2 ≠ 0 := by positivity
  set v : Y := (‖e‖ ^ 2)⁻¹ • (y - (⟪f, y⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • f)
  set u : X := (‖f‖ ^ 2)⁻¹ • (x - (⟪e, x⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • e)
  have hfv : ⟪f, v⟫_ℝ = ⟪f, y⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2) := by
    dsimp only [v]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [he2, hsum]
    ring
  have heu : ⟪e, u⟫_ℝ = ⟪e, x⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2) := by
    dsimp only [u]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hf2, hsum]
    ring
  have hy_eq : ‖e‖ ^ 2 • v + ⟪f, v⟫_ℝ • f = y := by
    rw [hfv]
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ he2, one_smul, sub_add_cancel]
  have hx_eq : ‖f‖ ^ 2 • u + ⟪e, u⟫_ℝ • e = x := by
    rw [heu]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hf2, one_smul, sub_add_cancel]
  set q : WithLp 2 (Y × X) := WithLp.toLp 2 (v, u)
  set T : TauCeti.HilbertSchmidtOp ℝ X Y := (marginalOp e f).adjoint q
  have hT_eq : T = hsRankOne v e + hsRankOne f u := adjoint_marginalOp_apply e f q
  have hT_rhs :
      T = (‖e‖ ^ 2)⁻¹ • (hsRankOne y e -
            (⟪f, y⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) +
          (‖f‖ ^ 2)⁻¹ • (hsRankOne f x -
            (⟪e, x⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) := by
    rw [hT_eq]
    dsimp only [v, u]
    rw [hsRankOne_smul_left, hsRankOne_sub_left, hsRankOne_smul_left,
      hsRankOne_smul_right, hsRankOne_sub_right, hsRankOne_smul_right]
  have hnorm_eq : (marginalOp e f).adjoint ((marginalOp e f) T) = (marginalOp e f).adjoint p := by
    rw [adjoint_marginalOp_apply, adjoint_marginalOp_apply, hT_eq, map_add,
      marginalOp_hsRankOne, marginalOp_hsRankOne]
    have h1 :
        (WithLp.toLp 2 (⟪e, e⟫_ℝ • v, ⟪v, f⟫_ℝ • e) +
            WithLp.toLp 2 (⟪u, e⟫_ℝ • f, ⟪f, f⟫_ℝ • u) : WithLp 2 (Y × X)).fst =
          ‖e‖ ^ 2 • v + ⟪e, u⟫_ℝ • f := by
      simp [real_inner_comm u e]
    have h2 :
        (WithLp.toLp 2 (⟪e, e⟫_ℝ • v, ⟪v, f⟫_ℝ • e) +
            WithLp.toLp 2 (⟪u, e⟫_ℝ • f, ⟪f, f⟫_ℝ • u) : WithLp 2 (Y × X)).snd =
          ⟪f, v⟫_ℝ • e + ‖f‖ ^ 2 • u := by
      simp [real_inner_comm v f]
    rw [h1, h2, hsRankOne_add_left, hsRankOne_add_right, hsRankOne_smul_left (‖e‖ ^ 2) v e,
      hsRankOne_smul_left ⟪e, u⟫_ℝ f e, hsRankOne_smul_right ⟪f, v⟫_ℝ f e,
      hsRankOne_smul_right (‖f‖ ^ 2) f u]
    have hrhs :
        hsRankOne p.fst e + hsRankOne f p.snd =
          (‖e‖ ^ 2 • hsRankOne v e + ⟪f, v⟫_ℝ • hsRankOne f e) +
            (‖f‖ ^ 2 • hsRankOne f u + ⟪e, u⟫_ℝ • hsRankOne f e) := by
      change hsRankOne y e + hsRankOne f x = _
      rw [← hy_eq, ← hx_eq, hsRankOne_add_left, hsRankOne_add_right,
        hsRankOne_smul_left (‖e‖ ^ 2) v e, hsRankOne_smul_left ⟪f, v⟫_ℝ f e,
        hsRankOne_smul_right (‖f‖ ^ 2) f u, hsRankOne_smul_right ⟪e, u⟫_ℝ f e]
    rw [hrhs]
    abel
  have hT_mem_orth : T ∈ (marginalOp e f).kerᗮ := by
    rw [ContinuousLinearMap.orthogonal_ker]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ q)
  have hleast : ∀ S : TauCeti.HilbertSchmidtOp ℝ X Y,
      ‖marginalOp e f T - p‖ ≤ ‖marginalOp e f S - p‖ := by
    have hzero : (marginalOp e f).adjoint (p - marginalOp e f T) = 0 := by
      rw [map_sub, hnorm_eq, sub_self]
    have hrev := ((marginalOp e f).forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero p T).mpr
      hzero
    intro S
    simpa only [norm_sub_rev] using hrev S
  have hT_eq_mp : T = (marginalOp e f).moorePenrose (isClosed_range_marginalOp e f) p := by
    have hA := isClosed_range_marginalOp e f
    have : CompleteSpace (marginalOp e f).range := hA.completeSpace_coe
    have hAT : marginalOp e f T = marginalOp e f ((marginalOp e f).moorePenrose hA p) := by
      rw [((marginalOp e f).norm_sub_le_iff_apply_eq_starProjection T p).mp hleast,
        (marginalOp e f).apply_moorePenrose_eq_starProjection hA p]
    have hdiff_ker : T - (marginalOp e f).moorePenrose hA p ∈ (marginalOp e f).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hAT, sub_self]
    have hdiff_orth : T - (marginalOp e f).moorePenrose hA p ∈ (marginalOp e f).kerᗮ :=
      Submodule.sub_mem _ hT_mem_orth ((marginalOp e f).moorePenrose_apply_mem_ker_orthogonal hA p)
    have hzero : T - (marginalOp e f).moorePenrose hA p = 0 :=
      Submodule.disjoint_def.mp (marginalOp e f).ker.orthogonal_disjoint _ hdiff_ker hdiff_orth
    exact sub_eq_zero.mp hzero
  rw [← hT_eq_mp, hT_rhs]

/-- If `e = 0` and `f ≠ 0`, then `(marginalOp 0 f).moorePenrose _ p = (1 / ‖f‖²) • (f ⊗ p.snd)`. -/
theorem moorePenrose_marginalOp_of_left_zero {f : Y} (hf : f ≠ 0) (p : WithLp 2 (Y × X)) :
    (marginalOp (0 : X) f).moorePenrose (isClosed_range_marginalOp 0 f) p =
      (‖f‖ ^ 2)⁻¹ • hsRankOne f p.snd := by
  have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
  set A := marginalOp (0 : X) f
  have hA := isClosed_range_marginalOp (0 : X) f
  set B : WithLp 2 (Y × X) →L[ℝ] TauCeti.HilbertSchmidtOp ℝ X Y :=
    LinearMap.mkContinuous
      { toFun q := (‖f‖ ^ 2)⁻¹ • hsRankOne f q.snd
        map_add' q₁ q₂ := by
          rw [WithLp.add_snd, hsRankOne_add_right, smul_add]
        map_smul' c q := by
          rw [WithLp.smul_snd, hsRankOne_smul_right, RingHom.id_apply, smul_comm] }
      (‖f‖⁻¹) fun q ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, norm_inv, norm_pow,
          Real.norm_of_nonneg (norm_nonneg f), norm_hsRankOne]
        have hq : ‖q.snd‖ ≤ ‖q‖ := by
          have hsq : ‖q.snd‖ ^ 2 ≤ ‖q‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            linarith [sq_nonneg ‖q.fst‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
        calc (‖f‖ ^ 2)⁻¹ * (‖f‖ * ‖q.snd‖)
            = ‖f‖⁻¹ * ‖q.snd‖ := by field_simp [hfpos.ne']
          _ ≤ ‖f‖⁻¹ * ‖q‖ := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hfpos.le)
  have hAB : ∀ q : WithLp 2 (Y × X), A (B q) = WithLp.toLp 2 (0, q.snd) := fun q ↦ by
    apply WithLp.ofLp_injective 2
    change (A ((‖f‖ ^ 2)⁻¹ • hsRankOne f q.snd)).ofLp = (0, q.snd)
    rw [map_smul, marginalOp_hsRankOne]
    ext
    · simp
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, real_inner_self_eq_norm_sq, smul_smul,
        inv_mul_cancel₀ hf2, one_smul]
  have hBA : ∀ T : TauCeti.HilbertSchmidtOp ℝ X Y,
      B (A T) = (‖f‖ ^ 2)⁻¹ • hsRankOne f (T.toContinuousLinearMap.adjoint f) := fun _ ↦ rfl
  have hmp : LinearMap.IsMoorePenroseInverse A.toLinearMap B.toLinearMap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun T ↦ ?_
      change A (B (A T)) = A T
      rw [hAB]
      apply WithLp.ofLp_injective 2
      ext <;> simp [A]
    · refine LinearMap.ext fun q ↦ ?_
      change B (A (B q)) = B q
      rw [hAB]
      rfl
    · intro q₁ q₂
      change ⟪A (B q₁), q₂⟫_ℝ = ⟪q₁, A (B q₂)⟫_ℝ
      rw [hAB, hAB, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp
    · intro S T
      change ⟪B (A S), T⟫_ℝ = ⟪S, B (A T)⟫_ℝ
      rw [hBA, hBA, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm T (hsRankOne f _), inner_hsRankOne_right T, inner_hsRankOne_right S,
        ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm f]
  have hBeq : B = A.moorePenrose hA :=
    (A.eq_moorePenrose_iff_isMoorePenroseInverse hA B).mp hmp
  exact (DFunLike.congr_fun hBeq p).symm

/-- If `e ≠ 0` and `f = 0`, then `(marginalOp e 0).moorePenrose _ p = (1 / ‖e‖²) • (p.fst ⊗ e)`. -/
theorem moorePenrose_marginalOp_of_right_zero {e : X} (he : e ≠ 0) (p : WithLp 2 (Y × X)) :
    (marginalOp e (0 : Y)).moorePenrose (isClosed_range_marginalOp e 0) p =
      (‖e‖ ^ 2)⁻¹ • hsRankOne p.fst e := by
  have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  set A := marginalOp e (0 : Y)
  have hA := isClosed_range_marginalOp e (0 : Y)
  set B : WithLp 2 (Y × X) →L[ℝ] TauCeti.HilbertSchmidtOp ℝ X Y :=
    LinearMap.mkContinuous
      { toFun q := (‖e‖ ^ 2)⁻¹ • hsRankOne q.fst e
        map_add' q₁ q₂ := by
          rw [WithLp.add_fst, hsRankOne_add_left, smul_add]
        map_smul' c q := by
          rw [WithLp.smul_fst, hsRankOne_smul_left, RingHom.id_apply, smul_comm] }
      (‖e‖⁻¹) fun q ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, norm_inv, norm_pow,
          Real.norm_of_nonneg (norm_nonneg e), norm_hsRankOne]
        have hq : ‖q.fst‖ ≤ ‖q‖ := by
          have hsq : ‖q.fst‖ ^ 2 ≤ ‖q‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            linarith [sq_nonneg ‖q.snd‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
        calc (‖e‖ ^ 2)⁻¹ * (‖q.fst‖ * ‖e‖)
            = ‖e‖⁻¹ * ‖q.fst‖ := by field_simp [hepos.ne']
          _ ≤ ‖e‖⁻¹ * ‖q‖ := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hepos.le)
  have hAB : ∀ q : WithLp 2 (Y × X), A (B q) = WithLp.toLp 2 (q.fst, 0) := fun q ↦ by
    apply WithLp.ofLp_injective 2
    change (A ((‖e‖ ^ 2)⁻¹ • hsRankOne q.fst e)).ofLp = (q.fst, 0)
    rw [map_smul, marginalOp_hsRankOne]
    ext
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, real_inner_self_eq_norm_sq, smul_smul,
        inv_mul_cancel₀ he2, one_smul]
    · simp
  have hBA : ∀ T : TauCeti.HilbertSchmidtOp ℝ X Y,
      B (A T) = (‖e‖ ^ 2)⁻¹ • hsRankOne (T.toContinuousLinearMap e) e := fun _ ↦ rfl
  have hmp : LinearMap.IsMoorePenroseInverse A.toLinearMap B.toLinearMap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun T ↦ ?_
      change A (B (A T)) = A T
      rw [hAB]
      apply WithLp.ofLp_injective 2
      ext <;> simp [A]
    · refine LinearMap.ext fun q ↦ ?_
      change B (A (B q)) = B q
      rw [hAB]
      rfl
    · intro q₁ q₂
      change ⟪A (B q₁), q₂⟫_ℝ = ⟪q₁, A (B q₂)⟫_ℝ
      rw [hAB, hAB, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp
    · intro S T
      change ⟪B (A S), T⟫_ℝ = ⟪S, B (A T)⟫_ℝ
      rw [hBA, hBA, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm T (hsRankOne _ e), inner_hsRankOne_right T, inner_hsRankOne_right S,
        real_inner_comm (T.toContinuousLinearMap e)]
  have hBeq : B = A.moorePenrose hA :=
    (A.eq_moorePenrose_iff_isMoorePenroseInverse hA B).mp hmp
  exact (DFunLike.congr_fun hBeq p).symm

/-- If `e = 0` and `f = 0`, then `(marginalOp 0 0).moorePenrose _ p = 0`. -/
theorem moorePenrose_marginalOp_of_eq_zero (p : WithLp 2 (Y × X)) :
    (marginalOp (0 : X) (0 : Y)).moorePenrose (isClosed_range_marginalOp 0 0) p = 0 := by
  set A := marginalOp (0 : X) (0 : Y)
  have hA := isClosed_range_marginalOp (0 : X) (0 : Y)
  have hA0 : A = 0 := by
    ext T
    apply WithLp.ofLp_injective 2
    ext <;> simp [A]
  have hmp : LinearMap.IsMoorePenroseInverse A.toLinearMap
      (0 : WithLp 2 (Y × X) →L[ℝ] TauCeti.HilbertSchmidtOp ℝ X Y).toLinearMap := by
    rw [hA0]
    exact ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have h0eq : (0 : WithLp 2 (Y × X) →L[ℝ] TauCeti.HilbertSchmidtOp ℝ X Y) = A.moorePenrose hA :=
    (A.eq_moorePenrose_iff_isMoorePenroseInverse hA 0).mp hmp
  exact (DFunLike.congr_fun h0eq p).symm

/-- Unified formula for `(marginalOp e f).moorePenrose` covering all four cases of `(e, f)` via
`auxDelta`. -/
theorem moorePenrose_marginalOp_unified (e : X) (f : Y) (p : WithLp 2 (Y × X)) :
    (marginalOp e f).moorePenrose (isClosed_range_marginalOp e f) p =
      (auxDelta (‖e‖ ^ 2))⁻¹ • (hsRankOne p.fst e -
          (⟪f, p.fst⟫_ℝ / auxDelta (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) +
        (auxDelta (‖f‖ ^ 2))⁻¹ • (hsRankOne f p.snd -
          (⟪e, p.snd⟫_ℝ / auxDelta (‖e‖ ^ 2 + ‖f‖ ^ 2)) • hsRankOne f e) := by
  by_cases he : e = 0
  · subst he
    by_cases hf : f = 0
    · subst hf
      simp [moorePenrose_marginalOp_of_eq_zero]
    · have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
      simp [moorePenrose_marginalOp_of_left_zero hf, auxDelta_of_ne_zero hf2]
  · by_cases hf : f = 0
    · subst hf
      have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
      simp [moorePenrose_marginalOp_of_right_zero he, auxDelta_of_ne_zero he2]
    · have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
      have hf2 : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)
      have hsum : ‖e‖ ^ 2 + ‖f‖ ^ 2 ≠ 0 := by positivity
      rw [moorePenrose_marginalOp_of_ne_zero he hf, auxDelta_of_ne_zero he2,
        auxDelta_of_ne_zero hf2, auxDelta_of_ne_zero hsum]

end MarginalOperator

end Papers.arxiv_2105_12222
