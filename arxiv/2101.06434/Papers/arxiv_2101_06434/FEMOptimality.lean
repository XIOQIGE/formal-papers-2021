module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantVCycle
public import Papers.arxiv_2101_06434.GeometricProjector
public import Papers.arxiv_2101_06434.LagrangeSymbolSpectral
public import Papers.arxiv_2101_06434.LinearInterpSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.PathConnected

/-!
# End-to-End TGM Optimality for $\mathbb{Q}_r$ Lagrangian FEM Symbols (Section 5.4)

Formalization of Section 5.4 (`\label{sec:V-cycle_Qp}`, lines 1703–1736) of Bolten, Donatelli,
Ferrari, and Furci (`arXiv:2101.06434v2`): end-to-end verification of `SatisfiesSingleZeroSymbol`
and Conditions `(i)`, `(ii)`, `(iii)` (for even-degree linear interpolation `r = 2 * m`), odd-degree
and geometric projector determinant order-4 / order-`2(r+1)` limits, uniform two-grid
approximation bounds, and damped-Richardson TGM contraction `< 1` for both `linInterpSymbol r` and
`geomProjectorSymbol r` across all polynomial degrees `r ≥ 1`, under standard Lean axioms.

## Main declarations

* `isTrigPolySymbol_lagrangeStiffnessSymbol`, `isTrigPolySymbol_linInterpSymbol`: trigonometric
  polynomial proofs for $\mathbf{f}_{\mathbb{Q}_r}$ and $\mathbf{p}_{L_r}$.
* `satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol`,
  `minHermitianEigenvalue_lagrangeStiffnessSymbol_eq`,
  `exists_lagrangeStiffnessSymbol_minEigenvalue_bounds`: connection from Theorem 5.1
  (`\label{thm:order_zero}`) to `SatisfiesSingleZeroSymbol` and `minHermitianEigenvalue` for all
  `r ≥ 1`.
* `satisfiesSymbolConditionI_linInterpSymbol`, `satisfiesSymbolConditionII_linInterpSymbol`,
  `maxHermitianEigenvalue_symbolProjector_linInterpSymbol_even`,
  `satisfiesSymbolConditionIII_linInterpSymbol_even`: Conditions `(i)`, `(ii)` (all `r ≥ 1`) and
  Condition `(iii)` (`r = 2 * m`, `m ≥ 1`) for $\mathbf{p}_{L_r}$.
* `det_linInterpSymbol_odd_add_pi_mul_conjTranspose_re_eq`,
  `tendsto_det_linInterpSymbol_odd_div`, `det_geomProjectorSymbol_add_pi_mul_conjTranspose_re_eq`,
  `tendsto_det_geomProjectorSymbol_div`: odd-degree (`r = 2 * m + 1`) order-4 and general
  geometric-projector order-`2(r+1)` determinant limits at `θ₀ = 0`.
* `exists_approxProperty_lagrange_linInterp`, `exists_approxProperty_lagrange_geom`,
  `exists_tgm_contraction_lagrange_shifted`: uniform two-grid approximation property
  `SatisfiesApproxProperty` on `blockCirculant (2 * k)` for all `k, r ≥ 1` and uniform
  damped-Richardson TGM contraction `< 1` on $\theta_0$-avoiding positive-definite grids.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Section 5.4: TGM Optimality for $\mathbb{Q}_r$ Stiffness with `linInterpSymbol` and
`geomProjectorSymbol` -/

section FEMTwoGridOptimality

/-- `lagrangeStiffnessSymbol r` is a matrix-valued trigonometric polynomial symbol for every
`r : ℕ`. -/
theorem isTrigPolySymbol_lagrangeStiffnessSymbol (r : ℕ) :
    IsTrigPolySymbol (lagrangeStiffnessSymbol r) :=
  (isTrigPolySymbol_iff _).mpr
    ⟨{-1, 0, 1}, fun s ↦ lagrangeStiffnessCoeff r s, lagrangeStiffnessSymbol_eq_sum_trigPoly r⟩

/-- `linInterpSymbol r` is a matrix-valued trigonometric polynomial symbol for every `r : ℕ`. -/
theorem isTrigPolySymbol_linInterpSymbol (r : ℕ) :
    IsTrigPolySymbol (linInterpSymbol r) :=
  (isTrigPolySymbol_iff _).mpr
    ⟨{-1, 0, 1}, fun s ↦ linInterpCoeff s r, linInterpSymbol_eq_sum r⟩

/-- Canonical unit nullvector $q_0 = r^{-1/2} \mathbf{1}_r \in \mathbb{C}^r$ of
$\mathbf{f}_{\mathbb{Q}_r}(0)$. -/
noncomputable def femUnitOnes (r : ℕ) : Fin r → ℂ :=
  ((Real.sqrt r : ℂ)⁻¹) • (1 : Fin r → ℂ)

/-- Unfolded definition of `femUnitOnes`. -/
theorem femUnitOnes_def (r : ℕ) :
    femUnitOnes r = ((Real.sqrt r : ℂ)⁻¹) • (1 : Fin r → ℂ) := by rfl

/-- `‖WithLp.toLp 2 (femUnitOnes r)‖ = 1` for every `r ≥ 1`. -/
theorem norm_femUnitOnes (r : ℕ) [NeZero r] :
    ‖WithLp.toLp 2 (femUnitOnes r)‖ = 1 := by
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hsq : ‖WithLp.toLp 2 (femUnitOnes r)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ α : Fin r, ‖femUnitOnes r α‖ ^ 2 = (r : ℝ)⁻¹ := fun α ↦ by
      simp only [femUnitOnes_def, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hr.le]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hr.ne']
  have h1 : ‖WithLp.toLp 2 (femUnitOnes r)‖ ^ 2 = 1 ^ 2 := by rw [hsq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1

/-- `lagrangeStiffnessSymbol r` satisfies `SatisfiesSingleZeroSymbol` at `θ₀ = 0` with unit
nullvector `femUnitOnes r` for every `r ≥ 1`. -/
theorem satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol (r : ℕ) [NeZero r] :
    SatisfiesSingleZeroSymbol (lagrangeStiffnessSymbol r) 0 (femUnitOnes r) := by
  rw [satisfiesSingleZeroSymbol_iff]
  refine ⟨periodic_lagrangeStiffnessSymbol r, continuous_lagrangeStiffnessSymbol r,
    posSemidef_lagrangeStiffnessSymbol r, norm_femUnitOnes r, ?_, ?_, ?_⟩
  · rw [femUnitOnes_def, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
      lagrangeStiffnessSymbol_zero_mulVec_one, smul_zero]
  · intro v hv
    rcases (lagrangeStiffnessSymbol_zero_mulVec_eq_zero_iff r v).mp hv with ⟨c, rfl⟩
    have hr_ne : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos r)))
    refine ⟨c * (Real.sqrt r : ℂ), ?_⟩
    rw [femUnitOnes_def, smul_smul, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
    rfl
  · intro θ hθ
    exact posDef_lagrangeStiffnessSymbol_of_ne_two_pi_int_mul r fun m hm ↦
      hθ m (by linarith)

/-- `minHermitianEigenvalue (lagrangeStiffnessSymbol r θ)` coincides with
`lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩` for every `r ≥ 1`. -/
theorem minHermitianEigenvalue_lagrangeStiffnessSymbol_eq (r : ℕ) [NeZero r] (θ : ℝ) :
    minHermitianEigenvalue (lagrangeStiffnessSymbol r θ) =
      lagrangeSymbolEigenvalue r θ ⟨0, NeZero.pos r⟩ := by
  let hH := isHermitian_lagrangeStiffnessSymbol r θ
  rw [minHermitianEigenvalue_of_isHermitian hH, lagrangeSymbolEigenvalue_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  have h0_le : ∀ i : Fin r,
      hH.eigenvalues₀ ((Fin.rev (⟨0, NeZero.pos r⟩ : Fin r)).cast (Fintype.card_fin r).symm) ≤
        hH.eigenvalues i := fun i ↦ by
    have hp_eq : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := rfl
    rw [hp_eq]
    refine hH.eigenvalues₀_antitone ?_
    rw [← Fin.val_fin_le, Fin.val_cast, Fin.val_rev]
    dsimp
    have hlt : (e.symm i).val < r := (e.symm i).isLt.trans_eq (Fintype.card_fin r)
    omega
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ h0_le i)
  let i₀ : Fin r := e ((Fin.rev (⟨0, NeZero.pos r⟩ : Fin r)).cast (Fintype.card_fin r).symm)
  have he_i0 : hH.eigenvalues i₀ =
      hH.eigenvalues₀ ((Fin.rev (⟨0, NeZero.pos r⟩ : Fin r)).cast (Fintype.card_fin r).symm) := by
    change hH.eigenvalues₀ (e.symm i₀) = _
    rw [e.symm_apply_apply]
  rw [← he_i0]
  exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ i₀)

/-- Two-sided order-2 bounds on `minHermitianEigenvalue (lagrangeStiffnessSymbol r θ)` for all
`r ≥ 1`. -/
theorem exists_lagrangeStiffnessSymbol_minEigenvalue_bounds (r : ℕ) [NeZero r] :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ θ : ℝ,
      C₁ * (2 - 2 * Real.cos θ) ≤ minHermitianEigenvalue (lagrangeStiffnessSymbol r θ) ∧
      minHermitianEigenvalue (lagrangeStiffnessSymbol r θ) ≤ C₂ * (2 - 2 * Real.cos θ) := by
  rcases exists_lagrangeSymbolEigenvalue_zero_bounds r with ⟨C₁, C₂, hC₁, hle, hbd⟩
  refine ⟨C₁, C₂, hC₁, hle, fun θ ↦ ?_⟩
  rw [minHermitianEigenvalue_lagrangeStiffnessSymbol_eq r θ]
  exact hbd θ

/-- Uniform Condition `(i)` for `linInterpSymbol r` (`r : ℕ`). -/
theorem satisfiesSymbolConditionI_linInterpSymbol (r : ℕ) :
    SatisfiesSymbolConditionI (linInterpSymbol r) :=
  (satisfiesSymbolConditionI_iff _).mpr fun θ ↦ by
    rw [symbolGram_def]
    exact posDef_linInterpSymbol_gram r θ

/-- Uniform Condition `(ii)` for `linInterpSymbol r` at `θ₀ = 0` with `q₀ = c • 1` (`c : ℂ`). -/
theorem satisfiesSymbolConditionII_linInterpSymbol (r : ℕ) (c : ℂ) :
    SatisfiesSymbolConditionII (linInterpSymbol r) 0 (c • (1 : Fin r → ℂ)) := by
  refine satisfiesSymbolConditionII_of_mulVec (satisfiesSymbolConditionI_linInterpSymbol r)
    ⟨4, ?_⟩ ?_
  · rw [mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
      linInterpSymbol_zero_mulVec_one, smul_comm]
  · rw [zero_add, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
      linInterpSymbol_pi_mulVec_one, smul_zero]

/-- **Section 5.4(1) Even-degree projector spectral norm identity**: for every even degree
`r = 2 * m` (`m ≥ 1`), the Hermitian idempotent `symbolProjector (linInterpSymbol (2 * m)) θ`
has `maxHermitianEigenvalue (symbolProjector (linInterpSymbol (2 * m)) θ) = 1` for all `θ : ℝ`
(proved via idempotence `S(θ)^2 = S(θ)` restricting eigenvalues to `{0, 1}` together with
continuity on connected `ℝ` and `S(0) *ᵥ 1 = 1`). -/
theorem maxHermitianEigenvalue_symbolProjector_linInterpSymbol_even (m : ℕ) [NeZero m]
    (θ : ℝ) :
    maxHermitianEigenvalue (symbolProjector (linInterpSymbol (2 * m)) θ) = 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have : NeZero (2 * m) := ⟨by omega⟩
  let S : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    symbolProjector (linInterpSymbol (2 * m))
  have hS_idem : ∀ t : ℝ, S t * S t = S t := fun t ↦ by
    change symbolProjector (linInterpSymbol (2 * m)) t *
        symbolProjector (linInterpSymbol (2 * m)) t =
      symbolProjector (linInterpSymbol (2 * m)) t
    rw [symbolProjector_def, symbolGram_def]
    exact linInterpSymbol_two_mul_projector_mul_self m t
  have hS_cont : Continuous S :=
    continuous_symbolProjector (continuous_linInterpSymbol (2 * m))
      (satisfiesSymbolConditionI_linInterpSymbol (2 * m))
  have hmax_cont : Continuous fun t : ℝ ↦ maxHermitianEigenvalue (S t) :=
    continuous_maxHermitianEigenvalue hS_cont (isHermitian_symbolProjector _)
  have hbin : ∀ t : ℝ,
      maxHermitianEigenvalue (S t) = 0 ∨ maxHermitianEigenvalue (S t) = 1 := fun t ↦ by
    obtain ⟨v, hv1, hv_eig, _⟩ :=
      exists_unit_eigenvector_maxHermitianEigenvalue
        (isHermitian_symbolProjector (linInterpSymbol (2 * m)) t)
    set μ : ℝ := maxHermitianEigenvalue (S t)
    have hSv : S t *ᵥ v = (μ : ℂ) • v := hv_eig
    have hSSv : (S t * S t) *ᵥ v = ((μ ^ 2 : ℝ) : ℂ) • v := by
      rw [← mulVec_mulVec, hSv, mulVec_smul, hSv, smul_smul, ← Complex.ofReal_mul, ← sq]
    rw [hS_idem t, hSv] at hSSv
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      rw [h0, WithLp.toLp_zero, norm_zero] at hv1; norm_num at hv1
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    have hci := congrFun hSSv i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    have hc_eq : ((μ : ℂ)) * v i = ((μ ^ 2 : ℝ) : ℂ) * v i := hci
    have hmu_c : (μ : ℂ) = ((μ ^ 2 : ℝ) : ℂ) := mul_right_cancel₀ hi hc_eq
    have hmu_r : μ = μ ^ 2 := Complex.ofReal_inj.mp hmu_c
    have hfac : μ * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hmax0 : maxHermitianEigenvalue (S 0) = 1 := by
    have hii : SatisfiesSymbolConditionII (linInterpSymbol (2 * m)) 0 (femUnitOnes (2 * m)) := by
      rw [femUnitOnes_def]
      exact satisfiesSymbolConditionII_linInterpSymbol (2 * m) ((Real.sqrt (2 * m : ℕ) : ℂ)⁻¹)
    have hray := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq
      (isHermitian_symbolProjector (linInterpSymbol (2 * m)) 0) (femUnitOnes (2 * m))
    have h1 : RCLike.re (star (femUnitOnes (2 * m)) ⬝ᵥ femUnitOnes (2 * m)) = 1 := by
      have hn := hermitianNormSq_one (I := Fin (2 * m)) (𝕜 := ℂ) (femUnitOnes (2 * m))
      rw [hermitianNormSq_def, one_mulVec, norm_femUnitOnes (2 * m), one_pow] at hn
      exact hn
    rw [(satisfiesSymbolConditionII_iff _ _ _).mp hii, h1, norm_femUnitOnes (2 * m), one_pow,
      mul_one] at hray
    rcases hbin 0 with h0 | h1'
    · exfalso; linarith
    · exact h1'
  have hconn : IsConnected (Set.range fun t : ℝ ↦ maxHermitianEigenvalue (S t)) :=
    isConnected_range hmax_cont
  by_contra hne
  have h0 : maxHermitianEigenvalue (S θ) = 0 := (hbin θ).resolve_right hne
  have hmem0 : (0 : ℝ) ∈ Set.range fun t : ℝ ↦ maxHermitianEigenvalue (S t) := ⟨θ, h0⟩
  have hmem1 : (1 : ℝ) ∈ Set.range fun t : ℝ ↦ maxHermitianEigenvalue (S t) := ⟨0, hmax0⟩
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.range fun t : ℝ ↦ maxHermitianEigenvalue (S t) :=
    hconn.isPreconnected.Icc_subset hmem0 hmem1
  have hhalf : (1 / 2 : ℝ) ∈ Set.range fun t : ℝ ↦ maxHermitianEigenvalue (S t) :=
    hIcc ⟨by norm_num, by norm_num⟩
  rcases hhalf with ⟨t_half, ht_half⟩
  rcases hbin t_half with ht0 | ht1 <;> linarith

/-- **Section 5.4(1) Even-degree Condition `(iii)`**: for every `m ≥ 1`,
`linInterpSymbol (2 * m)` satisfies Condition `(iii)` with `lagrangeStiffnessSymbol (2 * m)` at
`θ₀ = 0` along the eigenbranch converging to `femUnitOnes (2 * m)` with limit `c = 0`. -/
theorem satisfiesSymbolConditionIII_linInterpSymbol_even (m : ℕ) [NeZero m] :
    SatisfiesSymbolConditionIII (lagrangeStiffnessSymbol (2 * m)) (linInterpSymbol (2 * m)) 0
      (femUnitOnes (2 * m)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  rw [satisfiesSymbolConditionIII_iff]
  let S : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    symbolProjector (linInterpSymbol (2 * m))
  let q₀ : Fin (2 * m) → ℂ := femUnitOnes (2 * m)
  let v : ℝ → Fin (2 * m) → ℂ := fun θ ↦ S θ *ᵥ q₀
  let w : ℝ → Fin (2 * m) → ℂ := fun θ ↦ ((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)⁻¹ • v θ
  have hS_idem : ∀ θ : ℝ, S θ * S θ = S θ := fun θ ↦ by
    change symbolProjector (linInterpSymbol (2 * m)) θ *
        symbolProjector (linInterpSymbol (2 * m)) θ =
      symbolProjector (linInterpSymbol (2 * m)) θ
    rw [symbolProjector_def, symbolGram_def]
    exact linInterpSymbol_two_mul_projector_mul_self m θ
  have hS_cont : Continuous S :=
    continuous_symbolProjector (continuous_linInterpSymbol (2 * m))
      (satisfiesSymbolConditionI_linInterpSymbol (2 * m))
  have hv_cont : Continuous v := by
    refine continuous_pi fun i ↦ ?_
    simp only [v, mulVec, dotProduct]
    induction (Finset.univ : Finset (Fin (2 * m))) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s hj ih =>
      simp only [Finset.sum_cons]
      exact (((continuous_apply j).comp ((continuous_apply i).comp hS_cont)).mul
        continuous_const).add ih
  have hv0 : v 0 = q₀ := by
    have hii : SatisfiesSymbolConditionII (linInterpSymbol (2 * m)) 0 q₀ := by
      change SatisfiesSymbolConditionII (linInterpSymbol (2 * m)) 0 (femUnitOnes (2 * m))
      rw [femUnitOnes_def]
      exact satisfiesSymbolConditionII_linInterpSymbol (2 * m) ((Real.sqrt (2 * m : ℕ) : ℂ)⁻¹)
    exact (satisfiesSymbolConditionII_iff _ _ _).mp hii
  have hnorm_cont : Continuous fun θ : ℝ ↦ ‖WithLp.toLp 2 (v θ)‖ :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hv_cont)
  have hnorm0 : ‖WithLp.toLp 2 (v 0)‖ = 1 := by
    rw [hv0]
    exact norm_femUnitOnes (2 * m)
  have hnorm_tendsto : Tendsto (fun θ : ℝ ↦ ‖WithLp.toLp 2 (v θ)‖) (𝓝 0) (𝓝 1) := by
    rw [← hnorm0]
    exact hnorm_cont.tendsto 0
  refine ⟨w, fun _ ↦ (1 : ℝ), 0, ?_, ?_, ?_⟩
  · filter_upwards [hnorm_tendsto.eventually (Ioi_mem_nhds zero_lt_one)] with θ hθ_pos
    have hne : ‖WithLp.toLp 2 (v θ)‖ ≠ 0 := hθ_pos.ne'
    refine ⟨?_, ?_⟩
    · change ‖WithLp.toLp 2 (((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)⁻¹ • v θ)‖ = 1
      rw [WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hθ_pos.le, inv_mul_cancel₀ hne]
    · change S θ *ᵥ (((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)⁻¹ • (S θ *ᵥ q₀)) =
        ((1 : ℝ) : ℂ) • (((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)⁻¹ • (S θ *ᵥ q₀))
      rw [mulVec_smul, mulVec_mulVec, hS_idem θ, Complex.ofReal_one, one_smul]
  · have hinv_tendsto :
        Tendsto (fun θ : ℝ ↦ ((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)⁻¹) (𝓝 0) (𝓝 1) := by
      have hc : Tendsto (fun θ : ℝ ↦ ((‖WithLp.toLp 2 (v θ)‖ : ℝ) : ℂ)) (𝓝 0) (𝓝 (1 : ℂ)) := by
        rw [← Complex.ofReal_one]
        exact (Complex.continuous_ofReal.tendsto 1).comp hnorm_tendsto
      simpa only [inv_one] using hc.inv₀ one_ne_zero
    have hv_tendsto : Tendsto v (𝓝 0) (𝓝 q₀) := by
      rw [← hv0]
      exact hv_cont.tendsto 0
    simpa only [one_smul] using hinv_tendsto.smul hv_tendsto
  · have hzero : (fun θ : ℝ ↦ (1 - (1 : ℝ)) /
        minHermitianEigenvalue (lagrangeStiffnessSymbol (2 * m) θ)) = fun _ ↦ 0 := by
      funext θ
      rw [sub_self, zero_div]
    rw [hzero]
    exact tendsto_const_nhds

/-- **Section 5.4(1) Two-grid approximation property for linear interpolation (`r ≥ 1`)**: for
every polynomial degree `r ≥ 1`, there exists `γ > 0` independent of `k` such that
`SatisfiesApproxProperty (blockCirculant (2 * k) (lagrangeStiffnessSymbol r))
  (circulantProjector k (linInterpSymbol r)) γ` holds for all `k ≥ 1`. (Verified cleanly for ALL
degrees `r ≥ 1` via Repaired Theorem 4.1B + the universal Rayleigh bound, avoiding any simple-`1`
restriction on `s(0)`!) -/
theorem exists_approxProperty_lagrange_linInterp (r : ℕ) [NeZero r] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) (lagrangeStiffnessSymbol r))
        (circulantProjector k (linInterpSymbol r)) γ := by
  rcases exists_lagrangeStiffnessSymbol_minEigenvalue_bounds r with ⟨c₁, _, hc₁, _, hquad⟩
  have hp_trig := isTrigPolySymbol_linInterpSymbol r
  have hp_i := satisfiesSymbolConditionI_linInterpSymbol r
  have hp0 : linInterpSymbol r 0 *ᵥ femUnitOnes r = (4 : ℂ) • femUnitOnes r := by
    rw [femUnitOnes_def, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
      linInterpSymbol_zero_mulVec_one, smul_comm]
  have hppi : linInterpSymbol r (0 + Real.pi) *ᵥ femUnitOnes r = 0 := by
    rw [zero_add, femUnitOnes_def, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
      linInterpSymbol_pi_mulVec_one, smul_zero]
  rcases re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos hp_trig hp_i
      (norm_femUnitOnes r) hp0 hppi with ⟨C₀, hC₀_nn, hp_vec⟩
  exact satisfiesApproxProperty_of_quadratic_zero_and_vec_bound
    (isTrigPolySymbol_lagrangeStiffnessSymbol r)
    (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol r)
    hc₁ (fun θ ↦ by simpa only [sub_zero] using (hquad θ).1) hp_trig.continuous hp_trig.periodic
    hp_i hC₀_nn (fun θ ↦ by simpa only [sub_zero] using hp_vec θ)

/-- **Section 5.4(2) Two-grid approximation property for the geometric FEM projector (`r ≥ 1`)**:
for every polynomial degree `r ≥ 1`, there exists `γ > 0` independent of `k` such that
`SatisfiesApproxProperty (blockCirculant (2 * k) (lagrangeStiffnessSymbol r))
  (circulantProjector k (geomProjectorSymbol r)) γ` holds for all `k ≥ 1`. -/
theorem exists_approxProperty_lagrange_geom (r : ℕ) [NeZero r] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) (lagrangeStiffnessSymbol r))
        (circulantProjector k (geomProjectorSymbol r)) γ := by
  rcases exists_lagrangeStiffnessSymbol_minEigenvalue_bounds r with ⟨c₁, _, hc₁, _, hquad⟩
  have hp_trig := isTrigPolySymbol_geomProjectorSymbol r
  have hp_i := satisfiesSymbolConditionI_geomProjectorSymbol r
  have hp0 : geomProjectorSymbol r 0 *ᵥ femUnitOnes r = (2 : ℂ) • femUnitOnes r := by
    rw [femUnitOnes_def, mulVec_smul, geomProjectorSymbol_zero_mulVec_one, smul_comm]
  have hppi : geomProjectorSymbol r (0 + Real.pi) *ᵥ femUnitOnes r = 0 := by
    rw [zero_add, femUnitOnes_def, mulVec_smul, geomProjectorSymbol_pi_mulVec_one, smul_zero]
  rcases re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos hp_trig hp_i
      (norm_femUnitOnes r) hp0 hppi with ⟨C₀, hC₀_nn, hp_vec⟩
  exact satisfiesApproxProperty_of_quadratic_zero_and_vec_bound
    (isTrigPolySymbol_lagrangeStiffnessSymbol r)
    (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol r)
    hc₁ (fun θ ↦ by simpa only [sub_zero] using (hquad θ).1) hp_trig.continuous hp_trig.periodic
    hp_i hC₀_nn (fun θ ↦ by simpa only [sub_zero] using hp_vec θ)

/-- General helper: uniform spectral norm bound `‖blockCirculant n f‖ ≤ M` for any continuous
`2π`-periodic symbol `f`. -/
private lemma exists_opNorm_blockCirculant_bound {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, [NeZero n] → ‖blockCirculant n f‖ ≤ M := by
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (continuous_norm.comp hf_cont).continuousOn
  refine ⟨‖f t_M‖ + 1, by positivity, fun n _ ↦ ?_⟩
  refine opNorm_blockCirculant_le n (fun i ↦ ?_) (by positivity)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let t := fourierGridPoint n i
  let m : ℤ := ⌊t / (2 * Real.pi)⌋
  let t_red : ℝ := t - (m : ℝ) * (2 * Real.pi)
  have hmem : t_red ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)), sub_le_iff_le_add'.mpr ?_⟩
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
  have hper : f t = f t_red := by
    rw [show t = t_red + (m : ℝ) * (2 * Real.pi) by dsimp only [t_red]; ring]
    exact hf_per.int_mul m t_red
  rw [hper]
  exact (isMaxOn_iff.mp ht_M t_red hmem).trans (by change ‖f t_M‖ ≤ ‖f t_M‖ + 1; linarith)

/-- **Uniform TGM contraction for $\mathbb{Q}_r$ symbols on $\theta_0$-avoiding block-circulant
grids** (for any phase-shifted symbol `f(θ) = f_{ℚ_r}(θ - θ₀)` whose grid avoids `θ₀ mod 2π`,
so `blockCirculant (2 * k) f` is strictly `PosDef`; note unshifted `θ₀ = 0` hits
`fourierGridPoint 0 = 0`, matching Remark 4.2 in `CirculantSymbolDefs.lean`): damped Richardson
TGM contraction is uniformly `< 1` in `k ≥ 1` for both `p_L` and `p_G`
(shifted by `θ₀`). -/
theorem exists_tgm_contraction_lagrange_shifted (r : ℕ) [NeZero r] (θ₀ : ℝ)
    (useGeom : Bool) :
    let f : ℝ → Matrix (Fin r) (Fin r) ℂ := fun θ ↦ lagrangeStiffnessSymbol r (θ - θ₀)
    let p : ℝ → Matrix (Fin r) (Fin r) ℂ := fun θ ↦
      if useGeom then geomProjectorSymbol r (θ - θ₀) else linInterpSymbol r (θ - θ₀)
    ∃ σ ω : ℝ, 0 < ω ∧ σ < 1 ∧
      ∀ k : ℕ, [NeZero k] →
        (∀ (j : Fin (2 * k)) (m : ℤ), fourierGridPoint (2 * k) j ≠ θ₀ + (m : ℝ) * (2 * Real.pi)) →
        let A := blockCirculant (2 * k) f
        let P := circulantProjector k p
        let V := 1 - ((ω : ℝ) : ℂ) • A
        A.PosDef ∧ hermitianOpNorm A (tgmIterMatrix A V 1 V 1 P) ≤ σ := by
  dsimp only
  let f : ℝ → Matrix (Fin r) (Fin r) ℂ := fun θ ↦ lagrangeStiffnessSymbol r (θ - θ₀)
  let p : ℝ → Matrix (Fin r) (Fin r) ℂ := fun θ ↦
    if useGeom then geomProjectorSymbol r (θ - θ₀) else linInterpSymbol r (θ - θ₀)
  rcases exists_lagrangeStiffnessSymbol_minEigenvalue_bounds r with ⟨c₁, _, hc₁, _, hquad⟩
  have hf_trig : IsTrigPolySymbol f :=
    (isTrigPolySymbol_lagrangeStiffnessSymbol r).shift (-θ₀)
  have hf_cont : Continuous f := hf_trig.continuous
  have hf_per : Function.Periodic f (2 * Real.pi) := hf_trig.periodic
  have hf_single : SatisfiesSingleZeroSymbol f θ₀ (femUnitOnes r) := by
    have h0 := satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol r
    rw [satisfiesSingleZeroSymbol_iff] at h0 ⊢
    refine ⟨hf_per, hf_cont, fun θ ↦ h0.2.2.1 (θ - θ₀), h0.2.2.2.1, ?_, ?_, fun θ hθ ↦ ?_⟩
    · simpa [f] using h0.2.2.2.2.1
    · intro v hv; exact h0.2.2.2.2.2.1 v (by simpa [f] using hv)
    · exact h0.2.2.2.2.2.2 (θ - θ₀) fun m hm ↦ hθ m (by linarith)
  have hp_trig : IsTrigPolySymbol p := by
    by_cases hG : useGeom
    · simp only [p, hG, ↓reduceIte]
      exact (isTrigPolySymbol_geomProjectorSymbol r).shift (-θ₀)
    · simp only [p, hG]
      exact (isTrigPolySymbol_linInterpSymbol r).shift (-θ₀)
  have hp_i : SatisfiesSymbolConditionI p := (satisfiesSymbolConditionI_iff p).mpr fun θ ↦ by
    by_cases hG : useGeom
    · simpa [p, hG, symbolGram_def, add_sub_right_comm] using
        (satisfiesSymbolConditionI_iff _).mp
          (satisfiesSymbolConditionI_geomProjectorSymbol r) (θ - θ₀)
    · simpa [p, hG, symbolGram_def, add_sub_right_comm] using
        (satisfiesSymbolConditionI_iff _).mp
          (satisfiesSymbolConditionI_linInterpSymbol r) (θ - θ₀)
  have hp_eig : (∃ μ : ℂ, p θ₀ *ᵥ femUnitOnes r = μ • femUnitOnes r) ∧
      p (θ₀ + Real.pi) *ᵥ femUnitOnes r = 0 := by
    by_cases hG : useGeom
    · refine ⟨⟨2, ?_⟩, ?_⟩
      · have hp_ev : p θ₀ = geomProjectorSymbol r 0 := by simp [p, hG]
        rw [hp_ev, femUnitOnes_def, mulVec_smul, geomProjectorSymbol_zero_mulVec_one, smul_comm]
      · have hp_ev : p (θ₀ + Real.pi) = geomProjectorSymbol r Real.pi := by simp [p, hG]
        rw [hp_ev, femUnitOnes_def, mulVec_smul, geomProjectorSymbol_pi_mulVec_one, smul_zero]
    · refine ⟨⟨4, ?_⟩, ?_⟩
      · have hp_ev : p θ₀ = linInterpSymbol r 0 := by simp [p, hG]
        rw [hp_ev, femUnitOnes_def, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
          linInterpSymbol_zero_mulVec_one, smul_comm]
      · have hp_ev : p (θ₀ + Real.pi) = linInterpSymbol r Real.pi := by simp [p, hG]
        rw [hp_ev, femUnitOnes_def, mulVec_smul, show (1 : Fin r → ℂ) = fun _ ↦ 1 from rfl,
          linInterpSymbol_pi_mulVec_one, smul_zero]
  rcases re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos hp_trig hp_i
      (norm_femUnitOnes r) hp_eig.1.choose_spec hp_eig.2 with ⟨C₀, hC₀_nn, hp_vec⟩
  have happrox := satisfiesApproxProperty_of_quadratic_zero_and_vec_bound
    hf_trig hf_single hc₁
    (fun θ ↦ by
      change c₁ * (2 - 2 * Real.cos (θ - θ₀)) ≤
        minHermitianEigenvalue (lagrangeStiffnessSymbol r (θ - θ₀))
      exact (hquad (θ - θ₀)).1)
    hp_trig.continuous hp_trig.periodic hp_i hC₀_nn hp_vec
  rcases happrox with ⟨γ, hγ_pos, happrox_k⟩
  rcases exists_opNorm_blockCirculant_bound hf_cont hf_per with ⟨M, hM_pos, hM_le⟩
  let ω : ℝ := min (1 / M) (γ / 2)
  have hω_pos : 0 < ω := lt_min (by positivity) (by positivity)
  have hω_lt : ω < 2 / M := by
    have h1 : ω ≤ 1 / M := min_le_left _ _
    have h2 : 1 / M < 2 / M := div_lt_div_of_pos_right (by norm_num) hM_pos
    exact h1.trans_lt h2
  let α : ℝ := ω * (2 - ω * M)
  have hωM_le : ω * M ≤ 1 := by
    have h1 : ω ≤ 1 / M := min_le_left _ _
    calc ω * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = 1 := div_mul_cancel₀ 1 hM_pos.ne'
  have hα_pos : 0 < α := mul_pos hω_pos (by linarith)
  have hα_le_γ : α ≤ γ := by
    have h1 : 2 - ω * M ≤ 2 := by nlinarith [mul_nonneg hω_pos.le hM_pos.le]
    have h2 : α ≤ 2 * ω := by dsimp only [α]; linarith [mul_le_mul_of_nonneg_left h1 hω_pos.le]
    have h3 : 2 * ω ≤ γ := by linarith [min_le_right (1 / M) (γ / 2)]
    linarith
  let σ : ℝ := Real.sqrt ((1 - α / γ) / (1 + α / γ))
  have hσ_lt : σ < 1 := by
    have hnum_lt : 1 - α / γ < 1 + α / γ := by linarith [div_pos hα_pos hγ_pos]
    have hnum_nn : 0 ≤ 1 - α / γ := sub_nonneg.mpr ((div_le_one hγ_pos).mpr hα_le_γ)
    have hden_pos : 0 < 1 + α / γ := by linarith [div_pos hα_pos hγ_pos]
    have hq_lt : (1 - α / γ) / (1 + α / γ) < 1 := (div_lt_one hden_pos).mpr hnum_lt
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hnum_nn hden_pos.le) hq_lt
  refine ⟨σ, ω, hω_pos, hσ_lt, fun k _ havoid ↦ ?_⟩
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
  have hA_pd : (blockCirculant (2 * k) f).PosDef :=
    (posDef_blockCirculant_iff_grid_avoid hf_single).mpr havoid
  have hP_inj : Function.Injective (circulantProjector k p).mulVec :=
    hp_i.injective_circulantProjector k
  have hP_nsurj : ¬ Function.Surjective (circulantProjector k p).mulVec := by
    intro hsurj
    let e₂ : Fin (2 * k) × Fin r ≃ Fin (2 * k * r) := finProdFinEquiv
    let e₁ : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
    let L : (Fin (k * r) → ℂ) →ₗ[ℂ] (Fin (2 * k * r) → ℂ) :=
      { toFun := fun x i ↦ ((circulantProjector k p).mulVec (x ∘ e₁)) (e₂.symm i)
        map_add' := fun x y ↦ by
          ext i
          simp only [Pi.add_apply]
          have hc : (x + y) ∘ e₁ = x ∘ e₁ + y ∘ e₁ := rfl
          rw [hc, mulVec_add, Pi.add_apply]
        map_smul' := fun c x ↦ by
          ext i
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          have hc : (c • x) ∘ e₁ = c • (x ∘ e₁) := rfl
          rw [hc, mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    have hL_surj : Function.Surjective L := fun y ↦ by
      obtain ⟨x, hx⟩ := hsurj (y ∘ e₂)
      refine ⟨x ∘ e₁.symm, funext fun i ↦ ?_⟩
      change ((circulantProjector k p).mulVec ((x ∘ e₁.symm) ∘ e₁)) (e₂.symm i) = y i
      have hcomp : (x ∘ e₁.symm) ∘ e₁ = x := by
        ext j; simp
      rw [hcomp, hx, Function.comp_apply, e₂.apply_symm_apply]
    have hdim := LinearMap.finrank_le_finrank_of_surjective hL_surj
    simp only [Module.finrank_fin_fun] at hdim
    have hkr_pos : 0 < k * r := Nat.mul_pos (NeZero.pos k) (NeZero.pos r)
    nlinarith
  have hA_norm : ‖blockCirculant (2 * k) f‖ ≤ M := hM_le (2 * k)
  exact ⟨hA_pd, (hermitianOpNorm_tgmIterMatrix_richardson_le hA_pd hA_norm hω_pos hω_lt hω_pos
    hω_lt hP_inj hP_nsurj (happrox_k k)).1⟩

/-- **Section 5.4(1) Odd-degree determinant order-4 identity**: for every odd degree
`r = 2 * m + 1`, the determinant
`((linInterpSymbol (2 * m + 1) (θ + Real.pi) *
  (linInterpSymbol (2 * m + 1) (θ + Real.pi))ᴴ).det).re`
equals `(2 - 2 * Real.cos θ) ^ 2` for all `θ : ℝ` (so its quotient by `(2 - 2 * Real.cos θ) ^ 2`
tends to `1` on `𝓝[≠] 0`). -/
theorem det_linInterpSymbol_odd_add_pi_mul_conjTranspose_re_eq (m : ℕ) (θ : ℝ) :
    ((linInterpSymbol (2 * m + 1) (θ + Real.pi) *
        (linInterpSymbol (2 * m + 1) (θ + Real.pi))ᴴ).det).re =
      (2 - 2 * Real.cos θ) ^ 2 := by
  rw [det_linInterpSymbol_odd_add_pi_mul_conjTranspose_eq_sin_pow, Complex.ofReal_re]
  have hcos : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]; ring

/-- **Section 5.4(1) Odd-degree determinant order-4 limit** (lines 1717–1728):
`((det(p_{L_{2m+1}}(θ + π) p_{L_{2m+1}}(θ + π)^H)).re) / (2 - 2 * cos θ)^2 → 1` on `𝓝[≠] 0`. -/
theorem tendsto_det_linInterpSymbol_odd_div (m : ℕ) :
    Tendsto (fun θ : ℝ ↦
      ((linInterpSymbol (2 * m + 1) (θ + Real.pi) *
          (linInterpSymbol (2 * m + 1) (θ + Real.pi))ᴴ).det).re /
        (2 - 2 * Real.cos θ) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨Real.pi / 2, by positivity, fun θ hdist hne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  have hcos_lt : Real.cos θ < 1 := by
    have hpos : 0 < |θ| := abs_pos.mpr hne
    have hlt_pi : |θ| ≤ Real.pi := hdist.le.trans (by linarith [Real.pi_pos])
    rw [← Real.cos_abs θ, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg _, hlt_pi⟩ hpos
  have h2_ne : (2 - 2 * Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [det_linInterpSymbol_odd_add_pi_mul_conjTranspose_re_eq]
  field_simp [h2_ne]

/-- **Section 5.4(2) Geometric projector determinant order-`2(r+1)` identity & limit**
(lines 1731–1735): for every `r ≥ 1`,
`((det(p_{G_r}(θ + π) p_{G_r}(θ + π)^H)).re) / (2 - 2 * cos θ)^(r + 1) = (2 : ℝ)⁻¹ ^ (r * (r + 1))`
away from `0`, so the quotient tends to `(2 : ℝ) ^ (-(r * (r + 1) : ℤ))` on `𝓝[≠] 0`. -/
theorem det_geomProjectorSymbol_add_pi_mul_conjTranspose_re_eq (r : ℕ) [NeZero r] (θ : ℝ) :
    ((geomProjectorSymbol r (θ + Real.pi) *
        (geomProjectorSymbol r (θ + Real.pi))ᴴ).det).re =
      (2 - 2 * Real.cos θ) ^ (r + 1) / (2 : ℝ) ^ (r * (r + 1)) := by
  rw [det_geomProjectorSymbol_add_pi_mul_conjTranspose, Complex.ofReal_re]

/-- **Section 5.4(2) Geometric projector determinant order-`2(r+1)` limit**:
`((det(p_{G_r}(θ + π) p_{G_r}(θ + π)^H)).re) / (2 - 2 * cos θ)^(r + 1) →
((2 : ℝ) ^ (r * (r + 1)))⁻¹` on `𝓝[≠] 0`. -/
theorem tendsto_det_geomProjectorSymbol_div (r : ℕ) [NeZero r] :
    Tendsto (fun θ : ℝ ↦
      ((geomProjectorSymbol r (θ + Real.pi) *
          (geomProjectorSymbol r (θ + Real.pi))ᴴ).det).re /
        (2 - 2 * Real.cos θ) ^ (r + 1)) (𝓝[≠] 0) (𝓝 (((2 : ℝ) ^ (r * (r + 1)))⁻¹)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨Real.pi / 2, by positivity, fun θ hdist hne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  have hcos_lt : Real.cos θ < 1 := by
    have hpos : 0 < |θ| := abs_pos.mpr hne
    have hlt_pi : |θ| ≤ Real.pi := hdist.le.trans (by linarith [Real.pi_pos])
    rw [← Real.cos_abs θ, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg _, hlt_pi⟩ hpos
  have h2_ne : (2 - 2 * Real.cos θ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by linarith)
  rw [det_geomProjectorSymbol_add_pi_mul_conjTranspose_re_eq]
  field_simp [h2_ne]

end FEMTwoGridOptimality

end Papers.arxiv_2101_06434

