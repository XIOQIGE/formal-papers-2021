module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Invertibility properties
   of operator matrices on Hilbert spaces", arXiv:2112.02350, https://arxiv.org/abs/2112.02350,
   DOI: https://doi.org/10.1007/s43036-023-00268-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2112_02350.Defs

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Separable Hilbert Building Blocks and Orthogonal Kernel-Range Splits

Separable complex Hilbert-space basis isomorphisms with $\ell^2(\mathbb{N}, \mathbb{C})$, the
Section 1 notation-discrepancy counterexamples (`main.tex:52` vs. `\label{KATOZATVOREN}`), separable
infinite-codimension isometries and $2 \times 2$ row/column block equivalences, invariant
transfer under block-diagonal conjugation, and the finite-$L^2$ (`PiLp 2`) orthogonal
kernel-to-corange split setup for Section 2 of Nikola Sarajlija, *Invertibility properties of
operator matrices on Hilbert spaces* (`arXiv:2112.02350`).

## Main declarations

- `Papers.arxiv_2112_02350.nonempty_linearIsometryEquiv_lp_nat`,
  `Papers.arxiv_2112_02350.nonempty_prod_lp_linearIsometryEquiv`,
  `Papers.arxiv_2112_02350.nonempty_lp_prod_linearIsometryEquiv`
- `Papers.arxiv_2112_02350.exists_counterexample_literal_kato_deficiency`,
  `Papers.arxiv_2112_02350.exists_nullity_adjoint_eq_zero_and_not_isClosed_range`
- `Papers.arxiv_2112_02350.exists_isometry_closed_range_not_cofg`,
  `Papers.arxiv_2112_02350.exists_row_col_continuousLinearEquiv`
- `Papers.arxiv_2112_02350.conj_equiv_prodMap_invariants`
- `Papers.arxiv_2112_02350.kerToCorangeOp`,
  `Papers.arxiv_2112_02350.piLpProdEquiv`,
  `Papers.arxiv_2112_02350.liftKerToCorangeEntry`,
  `Papers.arxiv_2112_02350.liftKerToCorangeOp`,
  `Papers.arxiv_2112_02350.diagRangeEquiv`,
  `Papers.arxiv_2112_02350.kerOrthogonalSplitEquiv`,
  `Papers.arxiv_2112_02350.rangeOrthogonalSplitEquiv`
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

universe u v u₁ u₂ u₃ u₄

/-! ### 1. Separable Hilbert Isomorphisms and Section 1 Notation-Discrepancy Counterexamples -/

section SeparableHilbertIso

private lemma not_finiteDimensional_lp_nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun hfin ↦ by
  have := hfin
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := HilbertBasis.ofRepr (.refl ℂ _)
  have : Finite ℕ := b.orthonormal.linearIndependent.finite_of_isNoetherian
  exact not_finite ℕ

/-- Every infinite-dimensional separable complex Hilbert space is linearly isometrically
equivalent to $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem nonempty_linearIsometryEquiv_lp_nat
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  obtain ⟨b⟩ := ContinuousLinearMap.exists_hilbertBasis_nat_of_separable_infinite (𝕜 := ℂ) hH
  exact ⟨b.repr⟩

/-- For any separable complex Hilbert space `U` and any infinite-dimensional separable complex
Hilbert space `V`, the $L^2$ product `WithLp 2 (U × lp (fun _ : ℕ ↦ ℂ) 2)` is linearly
isometrically equivalent to `V`. -/
theorem nonempty_prod_lp_linearIsometryEquiv
    (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [SeparableSpace U]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [SeparableSpace V] (hV : ¬ FiniteDimensional ℂ V) :
    Nonempty (WithLp 2 (U × lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℂ] V) := by
  let eProd := (WithLp.prodContinuousLinearEquiv 2 ℂ U (lp (fun _ : ℕ ↦ ℂ) 2)).symm
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)
  have : SeparableSpace (WithLp 2 (U × lp (fun _ : ℕ ↦ ℂ) 2)) :=
    eProd.surjective.denseRange.separableSpace eProd.continuous
  have hW_inf : ¬ FiniteDimensional ℂ (WithLp 2 (U × lp (fun _ : ℕ ↦ ℂ) 2)) := fun hfin ↦ by
    have := hfin
    exact not_finiteDimensional_lp_nat
      (Module.Finite.of_surjective (WithLp.sndL 2 ℂ U (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap
        fun f ↦ ⟨WithLp.toLp 2 (0, f), rfl⟩)
  obtain ⟨bW⟩ := ContinuousLinearMap.exists_hilbertBasis_nat_of_separable_infinite (𝕜 := ℂ) hW_inf
  obtain ⟨eV⟩ := nonempty_linearIsometryEquiv_lp_nat hV
  exact ⟨bW.repr.trans eV.symm⟩

/-- For any separable complex Hilbert space `U` and any infinite-dimensional separable complex
Hilbert space `V`, `V` is linearly isometrically equivalent to
`WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × U)`. -/
theorem nonempty_lp_prod_linearIsometryEquiv
    (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [SeparableSpace U]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [SeparableSpace V] (hV : ¬ FiniteDimensional ℂ V) :
    Nonempty (V ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × U)) := by
  obtain ⟨e⟩ := nonempty_prod_lp_linearIsometryEquiv U hV
  exact ⟨e.symm.trans (LinearIsometryEquiv.withLpProdComm 2 ℂ U (lp (fun _ : ℕ ↦ ℂ) 2))⟩

private def lpHarmonicRaw (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : ℂ :=
  ((k : ℂ) + 1)⁻¹ * f k

private lemma norm_lpHarmonicRaw_le (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ‖lpHarmonicRaw f k‖ ≤ ‖f k‖ := by
  simp only [lpHarmonicRaw, norm_mul, norm_inv]
  have hk1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
    have heq : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc ‖((k : ℂ) + 1)‖⁻¹ * ‖f k‖ ≤ 1 * ‖f k‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk1) (norm_nonneg _)
    _ = ‖f k‖ := one_mul _

private lemma memℓp_lpHarmonicRaw (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (lpHarmonicRaw f) 2 := by
  have hf := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
  refine memℓp_gen (hf.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k ↦ ?_)
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_lpHarmonicRaw_le f k) (by norm_num)

private def lpHarmonicOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨lpHarmonicRaw f, memℓp_lpHarmonicRaw f⟩
      map_add' := fun f g ↦ lp.ext <| funext fun k ↦ by
        change lpHarmonicRaw (f + g) k = lpHarmonicRaw f k + lpHarmonicRaw g k
        simp [lpHarmonicRaw, mul_add]
      map_smul' := fun c f ↦ lp.ext <| funext fun k ↦ by
        change lpHarmonicRaw (c • f) k = c * lpHarmonicRaw f k
        simp [lpHarmonicRaw, mul_left_comm] }
    1
    fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg f)
        fun s ↦ ?_
      have htsum : (∑' k : ℕ, ‖f k‖ ^ (2 : ℝ≥0∞).toReal) = ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.hasSum_norm (by norm_num) f).tsum_eq
      calc (∑ k ∈ s, ‖(⟨lpHarmonicRaw f, memℓp_lpHarmonicRaw f⟩ : lp (fun _ : ℕ ↦ ℂ) 2) k‖ ^
            (2 : ℝ≥0∞).toReal)
          ≤ ∑ k ∈ s, ‖f k‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_le_sum fun k _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (norm_lpHarmonicRaw_le f k) (by norm_num)
        _ ≤ ∑' k : ℕ, ‖f k‖ ^ (2 : ℝ≥0∞).toReal :=
            Summable.sum_le_tsum s (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              ⟨_, lp.hasSum_norm (by norm_num) f⟩
        _ = ‖f‖ ^ (2 : ℝ≥0∞).toReal := htsum

private lemma lpHarmonicOp_spec :
    lpHarmonicOp.nullity = 0 ∧ (adjoint lpHarmonicOp).nullity = 0 ∧
      ¬ IsClosed (lpHarmonicOp.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let bNat : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := HilbertBasis.ofRepr (.refl ℂ _)
  have hne (k : ℕ) : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have happly (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
      lpHarmonicOp f k = ((k : ℂ) + 1)⁻¹ * f k := rfl
  have hT_single (k : ℕ) :
      lpHarmonicOp (lp.single 2 k 1) = ((k : ℂ) + 1)⁻¹ • lp.single 2 k (1 : ℂ) := by
    refine lp.ext (funext fun m ↦ ?_)
    by_cases hmk : m = k
    · subst hmk; simp [happly, lp.single_apply]
    · simp [hmk, happly, lp.single_apply]
  have hker0 : lpHarmonicOp.ker = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    refine lp.ext (funext fun k ↦ ?_)
    have hk : ((k : ℂ) + 1)⁻¹ * f k = 0 := by
      have h0 : lpHarmonicOp f = 0 := hf
      simpa [happly] using congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g k) h0
    exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero (hne k))
  have hadj_ker0 : (adjoint lpHarmonicOp).ker = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    refine lp.ext (funext fun k ↦ ?_)
    have hb_eq : bNat k = lp.single 2 k 1 := bNat.repr.injective (by rw [bNat.repr_self]; rfl)
    have h0 : ⟪bNat k, adjoint lpHarmonicOp y⟫_ℂ = 0 := by
      have hy0 : adjoint lpHarmonicOp y = 0 := hy
      simp [hy0]
    rw [ContinuousLinearMap.adjoint_inner_right, hb_eq, hT_single k, ← hb_eq, inner_smul_left,
      ← bNat.repr_apply_apply] at h0
    have hrepr : bNat.repr y k = y k := rfl
    rw [hrepr, mul_eq_zero, map_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero (hne k))
  refine ⟨(nullity_eq_zero_iff lpHarmonicOp).mpr hker0,
    (nullity_eq_zero_iff (adjoint lpHarmonicOp)).mpr hadj_ker0, fun hcl ↦ ?_⟩
  let e := lpHarmonicOp.orthogonalKerEquivRange hcl
  let L : lpHarmonicOp.range →L[ℂ] (lpHarmonicOp.ker)ᗮ := e.symm
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ‖L‖
  let ek : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k 1
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  let u : (lpHarmonicOp.ker)ᗮ := ⟨ek, by simp [hker0]⟩
  have hu_eq : L (e u) = u := e.symm_apply_apply u
  have h1 : (1 : ℝ) ≤ ‖L‖ * ‖((k : ℂ) + 1)‖⁻¹ := by
    calc (1 : ℝ) = ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ := hek_norm.symm
      _ = ‖L (e u)‖ := by rw [hu_eq]; rfl
      _ ≤ ‖L‖ * ‖(e u : lp (fun _ : ℕ ↦ ℂ) 2)‖ := L.le_opNorm (e u)
      _ = ‖L‖ * ‖lpHarmonicOp ek‖ := by rw [lpHarmonicOp.orthogonalKerEquivRange_apply hcl u]
      _ = ‖L‖ * ‖((k : ℂ) + 1)⁻¹ • ek‖ := by rw [hT_single k]
      _ = ‖L‖ * ‖((k : ℂ) + 1)‖⁻¹ := by rw [norm_smul, norm_inv, hek_norm, mul_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_norm : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
  rw [hk_norm] at h1
  have h2 : (k : ℝ) + 1 ≤ ‖L‖ := by
    have := mul_le_mul_of_nonneg_right h1 hk_pos.le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one] at this
  linarith

/-- Concrete Section 1 notation-discrepancy witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the diagonal
operator $e_k \mapsto (k + 1)^{-1} e_k$ has `T.nullity = 0`, finite adjoint nullity
`(adjoint T).nullity < ⊤`, and non-closed range `¬ IsClosed (T.range : Set _)`. -/
theorem exists_counterexample_literal_kato_deficiency :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      T.nullity = 0 ∧ (adjoint T).nullity < ⊤ ∧
        ¬ IsClosed (T.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  obtain ⟨h1, h2, h3⟩ := lpHarmonicOp_spec
  exact ⟨lpHarmonicOp, h1, by simp [h2], h3⟩

/-- **Section 1 Notation-Discrepancy Counterexample (`main.tex:52` vs. `\label{KATOZATVOREN}`)**:
on every infinite-dimensional separable complex Hilbert space `H`, there exists a bounded linear
operator `T : H →L[ℂ] H` with `T.nullity = 0`, `(adjoint T).nullity = 0`, and non-closed range
`¬ IsClosed (T.range : Set H)`. -/
theorem exists_nullity_adjoint_eq_zero_and_not_isClosed_range
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ T : H →L[ℂ] H,
      T.nullity = 0 ∧ (adjoint T).nullity = 0 ∧ ¬ IsClosed (T.range : Set H) := by
  obtain ⟨Φ⟩ := nonempty_linearIsometryEquiv_lp_nat hH
  obtain ⟨hker0, hadj_ker0, hnot_cl0⟩ := lpHarmonicOp_spec
  let T : H →L[ℂ] H :=
    (Φ.symm.toContinuousLinearEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H).comp
      (lpHarmonicOp.comp (Φ.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [nullity_equiv_comp, nullity_comp_equiv]
    exact hker0
  · have hadj : adjoint T =
        (Φ.symm.toContinuousLinearEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H).comp
          ((adjoint lpHarmonicOp).comp
            (Φ.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪Φ.symm (lpHarmonicOp (Φ x)), y⟫_ℂ =
        ⟪x, Φ.symm (adjoint lpHarmonicOp (Φ y))⟫_ℂ
      rw [← Φ.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        ← ContinuousLinearMap.adjoint_inner_right, ← Φ.symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply]
    rw [hadj, nullity_equiv_comp, nullity_comp_equiv]
    exact hadj_ker0
  · intro hclT
    apply hnot_cl0
    have hset : (lpHarmonicOp.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
        (Φ.symm : lp (fun _ : ℕ ↦ ℂ) 2 → H) ⁻¹' (T.range : Set H) := by
      ext z
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, T, ContinuousLinearMap.comp_apply]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨Φ.symm w, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨Φ x, Φ.symm.injective hx⟩⟩
      change Φ.symm (lpHarmonicOp (Φ (Φ.symm w))) = Φ.symm z
      rw [Φ.apply_symm_apply, hw]
    rw [hset]
    exact hclT.preimage Φ.symm.continuous

end SeparableHilbertIso

/-! ### 2. Separable Hilbert Operator Building Blocks -/

section BuildingBlocks

private def inlWithLpLI (U : Type u) (W : Type v)
    [SeminormedAddCommGroup U] [Module ℂ U] [SeminormedAddCommGroup W] [Module ℂ W] :
    U →ₗᵢ[ℂ] WithLp 2 (U × W) where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 (u, 0)
      map_add' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> simp
      map_smul' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> simp }
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

private def inrWithLpLI (U : Type u) (W : Type v)
    [SeminormedAddCommGroup U] [Module ℂ U] [SeminormedAddCommGroup W] [Module ℂ W] :
    W →ₗᵢ[ℂ] WithLp 2 (U × W) where
  toLinearMap :=
    { toFun := fun w ↦ WithLp.toLp 2 (0, w)
      map_add' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> simp
      map_smul' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> simp }
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- For any separable complex Hilbert space `U` and any infinite-dimensional separable complex
Hilbert space `V`, there exists a bounded linear operator `J : U →L[ℂ] V` with trivial kernel,
closed range, and infinite codimension (`¬ J.range.CoFG`, `J.deficiency = ⊤`). -/
theorem exists_isometry_closed_range_not_cofg
    (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] [SeparableSpace U]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [SeparableSpace V] (hV : ¬ FiniteDimensional ℂ V) :
    ∃ J : U →L[ℂ] V,
      LinearMap.ker (J : U →ₗ[ℂ] V) = ⊥ ∧ IsClosed (J.range : Set V) ∧
        ¬ J.range.CoFG ∧ J.deficiency = ⊤ := by
  obtain ⟨Φ⟩ := nonempty_prod_lp_linearIsometryEquiv U hV
  let J_li : U →ₗᵢ[ℂ] V := Φ.toLinearIsometry.comp (inlWithLpLI U (lp (fun _ : ℕ ↦ ℂ) 2))
  let J : U →L[ℂ] V := J_li.toContinuousLinearMap
  have hker : LinearMap.ker (J : U →ₗ[ℂ] V) = ⊥ := LinearMap.ker_eq_bot.mpr J_li.injective
  have hclosed : IsClosed (J.range : Set V) := by
    rw [LinearMap.coe_range]
    exact J_li.isometry.isUniformInducing.isComplete_range.isClosed
  have hnot_cofg : ¬ J.range.CoFG := fun hcofg ↦ by
    have : FiniteDimensional ℂ (V ⧸ J.range) := hcofg
    let Q : V →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      (WithLp.sndL 2 ℂ U (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap.comp Φ.symm.toLinearEquiv.toLinearMap
    have hle : J.range ≤ LinearMap.ker Q := by
      rintro _ ⟨u, rfl⟩
      simp [Q, J, J_li, inlWithLpLI]
    let qbar : (V ⧸ J.range) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := J.range.liftQ Q hle
    have hsurj : Function.Surjective qbar := fun f ↦
      ⟨Submodule.Quotient.mk (Φ (WithLp.toLp 2 (0, f))), by simp [qbar, Q]⟩
    exact not_finiteDimensional_lp_nat (Module.Finite.of_surjective qbar hsurj)
  exact ⟨J, hker, hclosed, hnot_cofg, (J.deficiency_eq_top_iff).mpr hnot_cofg⟩

/-- Given separable complex Hilbert spaces `U_mid, V_mid` and infinite-dimensional separable
complex Hilbert spaces `U_end, V_start`, there exist bounded operators `R₁ : U_mid →L[ℂ] V_start`,
`R₂ : U_end →L[ℂ] V_start`, and `C₂ : U_end →L[ℂ] V_mid` together with a linear isometric
equivalence `e : WithLp 2 (U_mid × U_end) ≃ₗᵢ[ℂ] WithLp 2 (V_start × V_mid)` acting by
`u ↦ (R₁ u.fst + R₂ u.snd, C₂ u.snd)`. -/
theorem exists_row_col_continuousLinearEquiv
    (U_mid : Type u₁) [NormedAddCommGroup U_mid] [InnerProductSpace ℂ U_mid]
    [CompleteSpace U_mid] [SeparableSpace U_mid]
    (V_mid : Type u₂) [NormedAddCommGroup V_mid] [InnerProductSpace ℂ V_mid]
    [CompleteSpace V_mid] [SeparableSpace V_mid]
    {U_end : Type u₃} [NormedAddCommGroup U_end] [InnerProductSpace ℂ U_end]
    [CompleteSpace U_end] [SeparableSpace U_end]
    {V_start : Type u₄} [NormedAddCommGroup V_start] [InnerProductSpace ℂ V_start]
    [CompleteSpace V_start] [SeparableSpace V_start]
    (hU : ¬ FiniteDimensional ℂ U_end) (hV : ¬ FiniteDimensional ℂ V_start) :
    ∃ (R₁ : U_mid →L[ℂ] V_start) (R₂ : U_end →L[ℂ] V_start) (C₂ : U_end →L[ℂ] V_mid)
      (e : WithLp 2 (U_mid × U_end) ≃ₗᵢ[ℂ] WithLp 2 (V_start × V_mid)),
      ∀ u : WithLp 2 (U_mid × U_end),
        e u = WithLp.toLp 2 (R₁ u.fst + R₂ u.snd, C₂ u.snd) := by
  obtain ⟨ΦU⟩ := nonempty_lp_prod_linearIsometryEquiv V_mid hU
  obtain ⟨ΦV⟩ := nonempty_prod_lp_linearIsometryEquiv U_mid hV
  let P₁ : U_end →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (WithLp.fstL 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) V_mid).comp
      (ΦU.toContinuousLinearEquiv : U_end →L[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × V_mid))
  let C₂ : U_end →L[ℂ] V_mid :=
    (WithLp.sndL 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) V_mid).comp
      (ΦU.toContinuousLinearEquiv : U_end →L[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × V_mid))
  let R₁ : U_mid →L[ℂ] V_start :=
    (ΦV.toLinearIsometry.comp (inlWithLpLI U_mid (lp (fun _ : ℕ ↦ ℂ) 2))).toContinuousLinearMap
  let G : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] V_start :=
    (ΦV.toLinearIsometry.comp (inrWithLpLI U_mid (lp (fun _ : ℕ ↦ ℂ) 2))).toContinuousLinearMap
  let R₂ : U_end →L[ℂ] V_start := G.comp P₁
  let e : WithLp 2 (U_mid × U_end) ≃ₗᵢ[ℂ] WithLp 2 (V_start × V_mid) :=
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℂ U_mid) ΦU).trans
      (((LinearIsometryEquiv.withLpProdAssoc 2 ℂ U_mid (lp (fun _ : ℕ ↦ ℂ) 2) V_mid).symm).trans
        (LinearIsometryEquiv.withLpProdCongr 2 ΦV (.refl ℂ V_mid)))
  refine ⟨R₁, R₂, C₂, e, fun u ↦ ?_⟩
  have hsplit : WithLp.toLp 2 (u.fst, (ΦU u.snd).fst) =
      inlWithLpLI U_mid (lp (fun _ : ℕ ↦ ℂ) 2) u.fst +
        inrWithLpLI U_mid (lp (fun _ : ℕ ↦ ℂ) 2) (ΦU u.snd).fst := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    ext <;> simp [inlWithLpLI, inrWithLpLI]
  change WithLp.toLp 2 (ΦV (WithLp.toLp 2 (u.fst, (ΦU u.snd).fst)), (ΦU u.snd).snd) = _
  rw [hsplit, map_add]
  rfl

end BuildingBlocks

/-! ### 3. Block-Diagonal Invariant Transfer and Orthogonal `ker`/`range` Splits -/

section EquivProdMapTransfer

/-- If `T : X →L[ℂ] Y` is intertwined via `φ : X ≃L[ℂ] E₁ × E₂` and `ψ : Y ≃L[ℂ] F₁ × F₂`
with `(e₁, S)` where `e₁ : E₁ ≃L[ℂ] F₁` is an isomorphism, then `T` and `S` share `nullity`,
`deficiency`, closed-range property, semi-Fredholm/Fredholm properties, `index`, and
`extendedIndex`. -/
theorem conj_equiv_prodMap_invariants
    {X Y E₁ E₂ F₁ F₂ : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (φ : X ≃L[ℂ] E₁ × E₂) (ψ : Y ≃L[ℂ] F₁ × F₂) (e₁ : E₁ ≃L[ℂ] F₁)
    (S : E₂ →L[ℂ] F₂) {T : X →L[ℂ] Y}
    (hT : ∀ x : X, ψ (T x) = (e₁ (φ x).1, S (φ x).2)) :
    T.nullity = S.nullity ∧
      T.deficiency = S.deficiency ∧
      (IsClosed (T.range : Set Y) ↔ IsClosed (S.range : Set F₂)) ∧
      (T.IsUpperSemiFredholm ↔ S.IsUpperSemiFredholm) ∧
      (T.IsLowerSemiFredholm ↔ S.IsLowerSemiFredholm) ∧
      (T.IsFredholm ↔ S.IsFredholm) ∧
      T.index = S.index ∧
      T.extendedIndex = S.extendedIndex := by
  have hker_mem (x : X) : x ∈ T.ker ↔ (φ x).1 = 0 ∧ (φ x).2 ∈ S.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ψ.map_eq_zero_iff, hT x,
      Prod.mk_eq_zero, e₁.map_eq_zero_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  let eK : T.ker ≃ₗ[ℂ] S.ker :=
    { toFun := fun x ↦ ⟨(φ x.1).2, ((hker_mem x.1).mp x.2).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      invFun := fun v ↦ ⟨φ.symm (0, v.1), (hker_mem _).mpr (by simp [v.2])⟩
      left_inv := fun x ↦ Subtype.ext <| φ.injective <| by
        rw [φ.apply_symm_apply]
        exact Prod.ext (((hker_mem x.1).mp x.2).1.symm) rfl
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hrange_mem (y : Y) : y ∈ T.range ↔ (ψ y).2 ∈ S.range := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨(φ x).2, ?_⟩, fun ⟨u₂, hu₂⟩ ↦ ?_⟩
    · rw [ContinuousLinearMap.coe_coe] at hx ⊢
      rw [← hx, hT x]
    · rw [ContinuousLinearMap.coe_coe] at hu₂
      refine ⟨φ.symm (e₁.symm (ψ y).1, u₂), ψ.injective ?_⟩
      rw [ContinuousLinearMap.coe_coe, hT, φ.apply_symm_apply, e₁.apply_symm_apply, hu₂]
  have hle₁ : T.range ≤ LinearMap.ker (S.range.mkQ.comp
      ((LinearMap.snd ℂ F₁ F₂).comp ψ.toLinearMap)) := fun y hy ↦ by
    simpa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
      (hrange_mem y).mp hy
  let fQ := T.range.liftQ (S.range.mkQ.comp ((LinearMap.snd ℂ F₁ F₂).comp ψ.toLinearMap)) hle₁
  let eC : (Y ⧸ T.range) ≃ₗ[ℂ] (F₂ ⧸ S.range) :=
    LinearEquiv.ofBijective fQ
      ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective T.range q₁
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective T.range q₂
        rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub] at hq
        change fQ (Submodule.Quotient.mk (y₁ - y₂)) = 0 at hq
        simp only [fQ, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hq
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        exact (hrange_mem _).mpr hq,
      fun q ↦ by
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective S.range q
        exact ⟨Submodule.Quotient.mk (ψ.symm (0, y₂)), by simp [fQ]⟩⟩
  have hnullity : T.nullity = S.nullity := by
    rw [ContinuousLinearMap.nullity_def, ContinuousLinearMap.nullity_def,
      LinearMap.nullity_def, LinearMap.nullity_def]
    exact congrArg Cardinal.toENat eK.rank_eq
  have hdeficiency : T.deficiency = S.deficiency := by
    rw [ContinuousLinearMap.deficiency_def, ContinuousLinearMap.deficiency_def,
      LinearMap.deficiency_def, LinearMap.deficiency_def]
    exact congrArg Cardinal.toENat eC.rank_eq
  have hclosed_iff : IsClosed (T.range : Set Y) ↔ IsClosed (S.range : Set F₂) := by
    have hset : (T.range : Set Y) = (fun y : Y ↦ (ψ y).2) ⁻¹' (S.range : Set F₂) := by
      ext y; exact hrange_mem y
    refine ⟨fun hT_cl ↦ ?_, fun hS_cl ↦ ?_⟩
    · have hsub : (S.range : Set F₂) = (fun y₂ : F₂ ↦ ψ.symm (0, y₂)) ⁻¹' (T.range : Set Y) := by
        ext y₂; simp [hset]
      rw [hsub]
      exact hT_cl.preimage (ψ.symm.continuous.comp (continuous_const.prodMk continuous_id))
    · rw [hset]
      exact hS_cl.preimage (continuous_snd.comp ψ.continuous)
  have hker_fin : FiniteDimensional ℂ T.ker ↔ FiniteDimensional ℂ S.ker :=
    ⟨fun h ↦ by
      have := h; exact FiniteDimensional.of_injective eK.symm.toLinearMap eK.symm.injective,
      fun h ↦ by have := h; exact FiniteDimensional.of_injective eK.toLinearMap eK.injective⟩
  have hcoker_fin : T.range.CoFG ↔ S.range.CoFG :=
    ⟨fun h ↦ by
      have := h; exact FiniteDimensional.of_injective eC.symm.toLinearMap eC.symm.injective,
      fun h ↦ by have := h; exact FiniteDimensional.of_injective eC.toLinearMap eC.injective⟩
  have hup : T.IsUpperSemiFredholm ↔ S.IsUpperSemiFredholm := by
    rw [ContinuousLinearMap.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
      ContinuousLinearMap.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
      hclosed_iff, hker_fin]
  have hlow : T.IsLowerSemiFredholm ↔ S.IsLowerSemiFredholm := by
    rw [ContinuousLinearMap.isLowerSemiFredholm_iff_cofg_range,
      ContinuousLinearMap.isLowerSemiFredholm_iff_cofg_range, hcoker_fin]
  have hfred : T.IsFredholm ↔ S.IsFredholm := by
    rw [ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
      ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm, hup, hlow]
  have hidx : T.index = S.index := by
    rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
      eK.finrank_eq, eC.finrank_eq]
  have hext : T.extendedIndex = S.extendedIndex := by
    classical
    by_cases hk : FiniteDimensional ℂ S.ker <;> by_cases hc : S.range.CoFG <;>
      simp [ContinuousLinearMap.extendedIndex_def, hk, hc, hker_fin.mpr, hcoker_fin.mpr,
        mt hker_fin.mp, mt hcoker_fin.mp, hidx]
  exact ⟨hnullity, hdeficiency, hclosed_iff, hup, hlow, hfred, hidx, hext⟩

end EquivProdMapTransfer

section KerToCorangeMap

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- The strictly upper-triangular reduced operator
`PiLp 2 (fun i ↦ (D i).ker) →L[ℂ] PiLp 2 (fun i ↦ ((D i).range)ᗮ)` associated to `W`. -/
def kerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    PiLp 2 (fun i ↦ (D i).ker) →L[ℂ] PiLp 2 (fun i ↦ ((D i).range)ᗮ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ ((D i).range)ᗮ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n, if hij : i < j then
        (W i j hij).comp (PiLp.proj (p := 2) (β := fun k ↦ (D k).ker) j)
      else 0)

/-- Definitional unfolding of `kerToCorangeOp`. -/
theorem kerToCorangeOp_def (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    kerToCorangeOp D W =
      (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ ((D i).range)ᗮ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin n, if hij : i < j then
            (W i j hij).comp (PiLp.proj (p := 2) (β := fun k ↦ (D k).ker) j)
          else 0) := by
  unfold kerToCorangeOp
  rfl

@[simp, grind =]
theorem kerToCorangeOp_apply (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (v : PiLp 2 (fun i ↦ (D i).ker)) (i : Fin n) :
    kerToCorangeOp D W v i = ∑ j : Fin n, if hij : i < j then W i j hij (v j) else 0 := by
  rw [kerToCorangeOp_def]
  change (∑ j : Fin n, if hij : i < j then
    (W i j hij).comp (PiLp.proj (p := 2) (β := fun k ↦ (D k).ker) j) else 0) v = _
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

end KerToCorangeMap

section OrthogonalKerRangeDiag

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- Coordinatewise $L^2$ equivalence identifying `PiLp 2 (fun i ↦ WithLp 2 (A i × B i))` with
`WithLp 2 (PiLp 2 A × PiLp 2 B)`. -/
def piLpProdEquiv {ι : Type*} [Fintype ι] (A B : ι → Type u)
    [∀ i, SeminormedAddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, SeminormedAddCommGroup (B i)] [∀ i, Module ℂ (B i)] :
    PiLp 2 (fun i ↦ WithLp 2 (A i × B i)) ≃ₗᵢ[ℂ] WithLp 2 (PiLp 2 A × PiLp 2 B) where
  toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ (z i).fst), WithLp.toLp 2 (fun i ↦ (z i).snd))
      map_add' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> rfl
      map_smul' := fun _ _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; ext <;> rfl
      invFun := fun p ↦ WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (p.fst i, p.snd i))
      left_inv := fun z ↦ PiLp.ext fun i ↦ WithLp.toLp_ofLp 2 (z i)
      right_inv := fun p ↦ by rw [← WithLp.toLp_ofLp 2 p]; rfl }
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.toLp 2 (fun i ↦ (z i).fst) : PiLp 2 A)‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun i ↦ (z i).snd) : PiLp 2 B)‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (WithLp.prod_norm_sq_eq_of_L2 (z i)).symm

@[simp, grind =]
theorem piLpProdEquiv_fst_apply {ι : Type*} [Fintype ι] (A B : ι → Type u)
    [∀ i, SeminormedAddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, SeminormedAddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (z : PiLp 2 (fun i ↦ WithLp 2 (A i × B i))) (i : ι) :
    (piLpProdEquiv A B z).fst i = (z i).fst := by
  unfold piLpProdEquiv
  rfl

@[simp, grind =]
theorem piLpProdEquiv_snd_apply {ι : Type*} [Fintype ι] (A B : ι → Type u)
    [∀ i, SeminormedAddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, SeminormedAddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (z : PiLp 2 (fun i ↦ WithLp 2 (A i × B i))) (i : ι) :
    (piLpProdEquiv A B z).snd i = (z i).snd := by
  unfold piLpProdEquiv
  rfl

@[simp, grind =]
theorem piLpProdEquiv_symm_apply {ι : Type*} [Fintype ι] (A B : ι → Type u)
    [∀ i, SeminormedAddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, SeminormedAddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (p : WithLp 2 (PiLp 2 A × PiLp 2 B)) (i : ι) :
    (piLpProdEquiv A B).symm p i = WithLp.toLp 2 (p.fst i, p.snd i) := by
  unfold piLpProdEquiv
  rfl

/-- Lift a kernel-to-corange operator `W i j hij : (D j).ker →L[ℂ] ((D i).range)ᗮ` to an ambient
entry `H j →L[ℂ] H i` via orthogonal projection onto `(D j).ker` followed by inclusion of
`((D i).range)ᗮ`. -/
def liftKerToCorangeEntry (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (i j : Fin n) (hij : i < j) : H j →L[ℂ] H i :=
  let : CompleteSpace (D j).ker := (D j).isClosed_ker.completeSpace_coe
  ((D i).range)ᗮ.subtypeL.comp ((W i j hij).comp (D j).ker.orthogonalProjectionOnto)

/-- Definitional unfolding of `liftKerToCorangeEntry`. -/
theorem liftKerToCorangeEntry_def (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (i j : Fin n) (hij : i < j) :
    liftKerToCorangeEntry D W i j hij =
      let : CompleteSpace (D j).ker := (D j).isClosed_ker.completeSpace_coe
      ((D i).range)ᗮ.subtypeL.comp ((W i j hij).comp (D j).ker.orthogonalProjectionOnto) := by
  unfold liftKerToCorangeEntry
  rfl

@[simp, grind =]
theorem liftKerToCorangeEntry_apply (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (i j : Fin n) (hij : i < j) (x : H j) :
    liftKerToCorangeEntry D W i j hij x =
      let : CompleteSpace (D j).ker := (D j).isClosed_ker.completeSpace_coe
      (W i j hij ((D j).ker.orthogonalProjectionOnto x) : H i) := by
  rw [liftKerToCorangeEntry_def]
  rfl

/-- Evaluation of `liftKerToCorangeEntry D W i j hij` on an element of `(D j).ker`. -/
theorem liftKerToCorangeEntry_apply_ker (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (i j : Fin n) (hij : i < j) (v : (D j).ker) :
    liftKerToCorangeEntry D W i j hij (v : H j) = (W i j hij v : H i) := by
  let : CompleteSpace (D j).ker := (D j).isClosed_ker.completeSpace_coe
  simp [liftKerToCorangeEntry_apply]

/-- Evaluation of `liftKerToCorangeEntry D W i j hij` on `((D j).ker)ᗮ` vanishes. -/
theorem liftKerToCorangeEntry_apply_orthogonal_ker (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (i j : Fin n) (hij : i < j) (u : ((D j).ker)ᗮ) :
    liftKerToCorangeEntry D W i j hij (u : H j) = 0 := by
  let : CompleteSpace (D j).ker := (D j).isClosed_ker.completeSpace_coe
  have horth : (D j).ker.orthogonalProjectionOnto (u : H j) = 0 :=
    (D j).ker.orthogonalProjectionOnto_apply_of_mem_orthogonal u.2
  simp [liftKerToCorangeEntry_apply, horth]

/-- The ambient upper-triangular operator `PiLp 2 H →L[ℂ] PiLp 2 H` with diagonal `D` and
off-diagonal entries `liftKerToCorangeEntry D W i j hij`. -/
def liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    PiLp 2 H →L[ℂ] PiLp 2 H :=
  (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (D i).comp (PiLp.proj (p := 2) (β := H) i) +
        ∑ j : Fin n, if hij : i < j then
          (liftKerToCorangeEntry D W i j hij).comp (PiLp.proj (p := 2) (β := H) j)
        else 0)

/-- Definitional unfolding of `liftKerToCorangeOp`. -/
theorem liftKerToCorangeOp_def (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    liftKerToCorangeOp D W =
      (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          (D i).comp (PiLp.proj (p := 2) (β := H) i) +
            ∑ j : Fin n, if hij : i < j then
              (liftKerToCorangeEntry D W i j hij).comp (PiLp.proj (p := 2) (β := H) j)
            else 0) := by
  unfold liftKerToCorangeOp
  rfl

@[simp, grind =]
theorem liftKerToCorangeOp_apply (D : ∀ i, H i →L[ℂ] H i)
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (x : PiLp 2 H) (i : Fin n) :
    liftKerToCorangeOp D W x i =
      D i (x i) +
        ∑ j : Fin n, if hij : i < j then liftKerToCorangeEntry D W i j hij (x j) else 0 := by
  rw [liftKerToCorangeOp_def]
  change ((D i).comp (PiLp.proj (p := 2) (β := H) i) +
    ∑ j : Fin n, if hij : i < j then
      (liftKerToCorangeEntry D W i j hij).comp (PiLp.proj (p := 2) (β := H) j)
    else 0) x = _
  rw [add_apply, sum_apply]
  refine congrArg (D i (x i) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs <;> rfl

/-- Any bounded operator `T : PiLp 2 H →L[ℂ] PiLp 2 H` acting coordinatewise via `D` and
`liftKerToCorangeEntry D W` coincides with `liftKerToCorangeOp D W`. -/
theorem eq_liftKerToCorangeOp {D : ∀ i, H i →L[ℂ] H i}
    {W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)}
    {T : PiLp 2 H →L[ℂ] PiLp 2 H}
    (hT : ∀ (x : PiLp 2 H) (i : Fin n),
      T x i = D i (x i) + ∑ j : Fin n,
        if hij : i < j then liftKerToCorangeEntry D W i j hij (x j) else 0) :
    T = liftKerToCorangeOp D W :=
  ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦
    (hT x i).trans (liftKerToCorangeOp_apply _ _ _ _).symm

/-- Coordinatewise continuous linear equivalence `PiLp 2 (fun i ↦ ((D i).ker)ᗮ) ≃L[ℂ]
PiLp 2 (fun i ↦ (D i).range)` induced by `(D i).orthogonalKerEquivRange (hclosed i)`. -/
def diagRangeEquiv (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) :
    PiLp 2 (fun i ↦ ((D i).ker)ᗮ) ≃L[ℂ] PiLp 2 (fun i ↦ (D i).range) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ ((D i).ker)ᗮ)).trans
    ((ContinuousLinearEquiv.piCongrRight fun i ↦ (D i).orthogonalKerEquivRange (hclosed i)).trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ (D i).range)).symm)

/-- Definitional unfolding of `diagRangeEquiv`. -/
theorem diagRangeEquiv_def (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) :
    diagRangeEquiv D hclosed =
      (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ ((D i).ker)ᗮ)).trans
        ((ContinuousLinearEquiv.piCongrRight fun i ↦
          (D i).orthogonalKerEquivRange (hclosed i)).trans
          (PiLp.continuousLinearEquiv 2 ℂ (fun i ↦ (D i).range)).symm) := by
  unfold diagRangeEquiv
  rfl

@[simp, grind =]
theorem diagRangeEquiv_apply (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (u : PiLp 2 (fun i ↦ ((D i).ker)ᗮ)) (i : Fin n) :
    diagRangeEquiv D hclosed u i = (D i).orthogonalKerEquivRange (hclosed i) (u i) := by
  rw [diagRangeEquiv_def]
  rfl

@[simp, grind =]
theorem diagRangeEquiv_symm_apply (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (y : PiLp 2 (fun i ↦ (D i).range)) (i : Fin n) :
    (diagRangeEquiv D hclosed).symm y i =
      ((D i).orthogonalKerEquivRange (hclosed i)).symm (y i) := by
  rw [diagRangeEquiv_def]
  rfl

/-- Domain linear isometric equivalence splitting `PiLp 2 H` orthogonally into
`PiLp 2 (fun i ↦ ((D i).ker)ᗮ)` and `PiLp 2 (fun i ↦ (D i).ker)`. -/
def kerOrthogonalSplitEquiv (D : ∀ i, H i →L[ℂ] H i) :
    PiLp 2 H ≃ₗᵢ[ℂ]
      WithLp 2 (PiLp 2 (fun i ↦ ((D i).ker)ᗮ) × PiLp 2 (fun i ↦ (D i).ker)) :=
  let : ∀ i, CompleteSpace (D i).ker := fun i ↦ (D i).isClosed_ker.completeSpace_coe
  (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    (D i).ker.orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdComm 2 ℂ (D i).ker ((D i).ker)ᗮ)).trans
    (piLpProdEquiv (fun i ↦ ((D i).ker)ᗮ) (fun i ↦ (D i).ker))

/-- Definitional unfolding of `kerOrthogonalSplitEquiv`. -/
theorem kerOrthogonalSplitEquiv_def (D : ∀ i, H i →L[ℂ] H i) :
    kerOrthogonalSplitEquiv D =
      let : ∀ i, CompleteSpace (D i).ker := fun i ↦ (D i).isClosed_ker.completeSpace_coe
      (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
        (D i).ker.orthogonalDecomposition.trans
          (LinearIsometryEquiv.withLpProdComm 2 ℂ (D i).ker ((D i).ker)ᗮ)).trans
        (piLpProdEquiv (fun i ↦ ((D i).ker)ᗮ) (fun i ↦ (D i).ker)) := by
  unfold kerOrthogonalSplitEquiv
  rfl

@[simp, grind =]
theorem kerOrthogonalSplitEquiv_fst_apply (D : ∀ i, H i →L[ℂ] H i) (x : PiLp 2 H) (i : Fin n) :
    (kerOrthogonalSplitEquiv D x).fst i = ((D i).ker)ᗮ.orthogonalProjectionOnto (x i) := by
  let : ∀ j, CompleteSpace (D j).ker := fun j ↦ (D j).isClosed_ker.completeSpace_coe
  simp [kerOrthogonalSplitEquiv_def]

@[simp, grind =]
theorem kerOrthogonalSplitEquiv_snd_apply (D : ∀ i, H i →L[ℂ] H i) (x : PiLp 2 H) (i : Fin n) :
    (kerOrthogonalSplitEquiv D x).snd i =
      let : CompleteSpace (D i).ker := (D i).isClosed_ker.completeSpace_coe
      (D i).ker.orthogonalProjectionOnto (x i) := by
  let : ∀ j, CompleteSpace (D j).ker := fun j ↦ (D j).isClosed_ker.completeSpace_coe
  simp [kerOrthogonalSplitEquiv_def]

@[simp, grind =]
theorem kerOrthogonalSplitEquiv_symm_apply (D : ∀ i, H i →L[ℂ] H i)
    (p : WithLp 2 (PiLp 2 (fun i ↦ ((D i).ker)ᗮ) × PiLp 2 (fun i ↦ (D i).ker))) (i : Fin n) :
    (kerOrthogonalSplitEquiv D).symm p i = (p.fst i : H i) + (p.snd i : H i) := by
  let : ∀ j, CompleteSpace (D j).ker := fun j ↦ (D j).isClosed_ker.completeSpace_coe
  simp [kerOrthogonalSplitEquiv_def, add_comm]

/-- Codomain linear isometric equivalence splitting `PiLp 2 H` orthogonally into
`PiLp 2 (fun i ↦ (D i).range)` and `PiLp 2 (fun i ↦ ((D i).range)ᗮ)` when each `D i` has closed
range. -/
def rangeOrthogonalSplitEquiv (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) :
    PiLp 2 H ≃ₗᵢ[ℂ]
      WithLp 2 (PiLp 2 (fun i ↦ (D i).range) × PiLp 2 (fun i ↦ ((D i).range)ᗮ)) :=
  let : ∀ i, CompleteSpace (D i).range := fun i ↦ (hclosed i).completeSpace_coe
  (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦ (D i).range.orthogonalDecomposition).trans
    (piLpProdEquiv (fun i ↦ (D i).range) (fun i ↦ ((D i).range)ᗮ))

/-- Definitional unfolding of `rangeOrthogonalSplitEquiv`. -/
theorem rangeOrthogonalSplitEquiv_def (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) :
    rangeOrthogonalSplitEquiv D hclosed =
      let : ∀ i, CompleteSpace (D i).range := fun i ↦ (hclosed i).completeSpace_coe
      (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦ (D i).range.orthogonalDecomposition).trans
        (piLpProdEquiv (fun i ↦ (D i).range) (fun i ↦ ((D i).range)ᗮ)) := by
  unfold rangeOrthogonalSplitEquiv
  rfl

@[simp, grind =]
theorem rangeOrthogonalSplitEquiv_fst_apply (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) (y : PiLp 2 H) (i : Fin n) :
    (rangeOrthogonalSplitEquiv D hclosed y).fst i =
      let : CompleteSpace (D i).range := (hclosed i).completeSpace_coe
      (D i).range.orthogonalProjectionOnto (y i) := by
  let : ∀ j, CompleteSpace (D j).range := fun j ↦ (hclosed j).completeSpace_coe
  simp [rangeOrthogonalSplitEquiv_def]

@[simp, grind =]
theorem rangeOrthogonalSplitEquiv_snd_apply (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) (y : PiLp 2 H) (i : Fin n) :
    (rangeOrthogonalSplitEquiv D hclosed y).snd i =
      ((D i).range)ᗮ.orthogonalProjectionOnto (y i) := by
  let : ∀ j, CompleteSpace (D j).range := fun j ↦ (hclosed j).completeSpace_coe
  simp [rangeOrthogonalSplitEquiv_def]

@[simp, grind =]
theorem rangeOrthogonalSplitEquiv_symm_apply (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (q : WithLp 2 (PiLp 2 (fun i ↦ (D i).range) × PiLp 2 (fun i ↦ ((D i).range)ᗮ))) (i : Fin n) :
    (rangeOrthogonalSplitEquiv D hclosed).symm q i = (q.fst i : H i) + (q.snd i : H i) := by
  let : ∀ j, CompleteSpace (D j).range := fun j ↦ (hclosed j).completeSpace_coe
  simp [rangeOrthogonalSplitEquiv_def]

end OrthogonalKerRangeDiag

end

end Papers.arxiv_2112_02350
