module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.AlphaBetaGamma
public import Papers.arxiv_2105_09292.CentroidApplications
public import Papers.arxiv_2105_09292.CurrentAlgebras

/-!
# Genuine-Carrier Non-Vacuity Witnesses and Errata Counterexamples

Constructs joint non-vacuity witnesses for the standing hypotheses of Sections 2, 3, 4.1, and 4.2
(including Proposition 4.12) of Feng–Zhao–Chen (`arXiv:2105.09292`) and proves compiling,
genuine-carrier counterexamples for Corollary 2.5, Proposition 4.4, Lemma 4.10, and
Proposition 4.11 (with Corollary 4.5 in `RankCounterexample.lean`).
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

noncomputable section

/-! ### Joint non-vacuity witnesses for Sections 2, 3, 4.1, and 4.2 -/

private def h3SignWeights (i : Fin 3) : ℚ := if i = 2 then 1 else -1

private theorem h3SignWeights_ne_zero (i : Fin 3) : h3SignWeights i ≠ 0 := by
  fin_cases i <;> norm_num [h3SignWeights]

private theorem h3SignWeights_compat (i j k : Fin 3) (h : h3Coeff i j k ≠ 0) :
    h3SignWeights k = h3SignWeights i * h3SignWeights j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [h3Coeff_def, h3SignWeights]

@[instance_reducible] private def h3SignAut :
    let _ := curH3; ConformalAut ℚ (curGrading (Fin 3)) :=
  curScaleAut h3Coeff h3Coeff_skew h3Coeff_jacobi
    h3SignWeights h3SignWeights_ne_zero h3SignWeights_compat

private theorem h3SignAut_ne_one :
    let _ := curH3; h3SignAut ≠ 1 := by
  dsimp only; let _ := curH3; intro h
  have h1 : h3SignAut.toLinearEquiv (curBasis 0 0) = curBasis 0 0 := by rw [h]; rfl
  change curScaleMap h3SignWeights (curBasis 0 0) = curBasis 0 0 at h1
  rw [curScaleMap_curBasis] at h1
  have h2 := DFunLike.congr_fun h1 (0, 0)
  norm_num [h3SignWeights, curBasis_apply] at h2

/-- Joint non-vacuity witness for Section 2 (`CDer_{σ,τ}(R)` with commuting `σ ≠ 1, τ`). -/
theorem nonvacuity_section2 :
    let _ := curH3; ∃ (σ τ : ConformalAut ℚ (curGrading (Fin 3)))
      (d : ConformalLinearMap ℚ (curGrading (Fin 3)) (curGrading (Fin 3))),
      lambdaBracket (curGrading (Fin 3)) (curBasis 0 0) (curBasis 0 1) ≠ 0 ∧
      σ * τ = τ * σ ∧ σ ≠ 1 ∧ d ∈ cderSigmaTauSubmodule (curGrading (Fin 3)) σ τ ∧ d ≠ 0 := by
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨h3SignAut, 1, curZeroModeMap T, curH3_nonabelian, by simp, h3SignAut_ne_one, ?_, ?_⟩
  · exact (curZeroModeMap_mem_cderSigma h3Coeff h3Coeff_skew h3Coeff_jacobi
      h3SignWeights h3SignWeights_ne_zero h3SignWeights_compat T).mpr fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [Fin.sum_univ_three, h3Coeff_def, h3SignWeights, T]
  · intro h
    have h1 := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 0)
    change ((curZeroModeMap T).nMap 0 (curBasis 0 0)) (0, 0) = 0 at h1
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at h1
    norm_num [T] at h1

/-- Joint non-vacuity witness for Section 3 (`CDer_σ^+(R)` nonzero on non-abelian `Cur(h_3)`). -/
theorem nonvacuity_section3 :
    let _ := curH3; ∃ (σ : ConformalAut ℚ (curGrading (Fin 3)))
      (d : ConformalLinearMap ℚ (curGrading (Fin 3)) (curGrading (Fin 3))),
      lambdaBracket (curGrading (Fin 3)) (curBasis 0 0) (curBasis 0 1) ≠ 0 ∧
      σ ≠ 1 ∧ d ∈ cderSigmaPlusSubmodule (curGrading (Fin 3)) σ ∧ d ≠ 0 := by
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨h3SignAut, curZeroModeMap T, curH3_nonabelian, h3SignAut_ne_one, ⟨?_, ?_⟩, ?_⟩
  · exact (curZeroModeMap_mem_cderSigma h3Coeff h3Coeff_skew h3Coeff_jacobi
      h3SignWeights h3SignWeights_ne_zero h3SignWeights_compat T).mpr fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [Fin.sum_univ_three, h3Coeff_def, h3SignWeights, T]
  · ext n x : 1
    simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
    induction x using CurSpace.induction_linear with
    | zero => simp | add a b ha hb => simp [map_add, ha, hb]
    | single pi r =>
      rcases pi with ⟨p, j⟩
      have hsmul : ∀ z : CurSpace (Fin 3), h3SignAut (r • z) = r • h3SignAut z := fun z ↦ by
        rw [← algebraMap_smul ℚ[X] r, h3SignAut.toLinearEquiv.map_smul, algebraMap_smul ℚ[X] r]
      change h3SignAut (((curZeroModeMap T).nMap n) (r • curBasis p j)) =
        ((curZeroModeMap T).nMap n) (h3SignAut (r • curBasis p j))
      rw [((curZeroModeMap T).nMap n).map_smul, hsmul, hsmul,
        ((curZeroModeMap T).nMap n).map_smul]; congr 1
      change curScaleMap h3SignWeights (curModeEndo T n (curBasis p j)) =
        curModeEndo T n (curScaleMap h3SignWeights (curBasis p j))
      simp only [curScaleMap_curBasis, map_smul, curModeEndo_curBasis]
      by_cases hnp : n ≤ p
      · simp only [hnp, ↓reduceIte, map_smul, map_sum, curScaleMap_curBasis, Finset.smul_sum,
          smul_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine congrArg (fun a : ℚ ↦ a • curBasis (p - n) k) ?_
        fin_cases j <;> fin_cases k <;> norm_num [h3SignWeights, T]
      · simp [hnp]
  · intro h
    have h1 := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 0)
    change ((curZeroModeMap T).nMap 0 (curBasis 0 0)) (0, 0) = 0 at h1
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at h1
    norm_num [T] at h1

/-- Joint non-vacuity witness for Section 4.1 (non-abelian, centerless `Cur(aff)` with
nonzero conformal derivations). -/
theorem nonvacuity_section4_1 :
    let _ := curAff; ∃ d : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)),
      lambdaBracket (curGrading (Fin 2)) (curBasis 0 0) (curBasis 0 1) ≠ 0 ∧
      center (curGrading (Fin 2)) = ⊥ ∧ d ∈ cderSubmodule (curGrading (Fin 2)) ∧ d ≠ 0 := by
  let _ := curAff
  let T : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨curZeroModeMap T, curAff_nonabelian, curAff_center_eq_bot, ?_, ?_⟩
  · exact (curZeroModeMap_mem_cderSubmodule_iff T).mpr
      ((curZeroModeMap_mem_cderAlphaBetaGamma affCoeff affCoeff_skew affCoeff_jacobi 1 1 1 T).mpr
        fun i j k ↦ by
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            norm_num [Fin.sum_univ_two, affCoeff_def, T])
  · intro h
    have h1 := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 1)
    change ((curZeroModeMap T).nMap 0 (curBasis 0 0)) (0, 1) = 0 at h1
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at h1
    norm_num [T] at h1

/-- Joint non-vacuity witness for Section 4.2 (`CDer_{(α,β,γ)}(R)` on non-abelian `Cur(h_3)`). -/
theorem nonvacuity_section4_2 :
    let _ := curH3
    ∃ (α β γ : ℚ) (d : ConformalLinearMap ℚ (curGrading (Fin 3)) (curGrading (Fin 3))),
      α ≠ 0 ∧ lambdaBracket (curGrading (Fin 3)) (curBasis 0 0) (curBasis 0 1) ≠ 0 ∧
      d ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) α β γ ∧ d ≠ 0 := by
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦ if i = j then 1 else 0
  refine ⟨2, 1, 1, curZeroModeMap T, by norm_num, curH3_nonabelian, ?_, ?_⟩
  · exact (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 2 1 1 T).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T]
  · intro h
    have h1 := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 0)
    change ((curZeroModeMap T).nMap 0 (curBasis 0 0)) (0, 0) = 0 at h1
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at h1
    norm_num [T] at h1

/-- Joint non-vacuity witness for Proposition 4.12 on non-abelian
`Cur(h_3)` at `δ = 2`. -/
theorem nonvacuity_prop_4_12 :
    let _ := curH3
    ∃ d₁ d₂ : ConformalLinearMap ℚ (curGrading (Fin 3)) (curGrading (Fin 3)),
      lambdaBracket (curGrading (Fin 3)) (curBasis 0 0) (curBasis 0 1) ≠ 0 ∧
      (2 : ℚ) ≠ 0 ∧
      d₁ ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 2 1 (-1) ∧
      d₁ ∈ cderLinearSigmaTauSubmodule (curGrading (Fin 3)) LinearMap.id (-LinearMap.id) ∧
      d₁ ≠ 0 ∧
      d₂ ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 2 1 1 ∧
      d₂ ∈ cderLinearSigmaTauSubmodule (curGrading (Fin 3))
        ((Polynomial.C (2 : ℚ)⁻¹ : ℚ[X]) • LinearMap.id)
        ((Polynomial.C (2 : ℚ)⁻¹ : ℚ[X]) • LinearMap.id) ∧
      d₂ ≠ 0 := by
  let _ := curH3
  let T₁ : Fin 3 → Fin 3 → ℚ := fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  let T₂ : Fin 3 → Fin 3 → ℚ := fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 2 ∧ j = 2 then 1 else 0
  have h1 : curZeroModeMap T₁ ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 2 1 (-1) :=
    (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 2 1 (-1) T₁).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T₁]
  have h2 : curZeroModeMap T₂ ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 2 1 1 :=
    (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 2 1 1 T₂).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T₂]
  refine ⟨curZeroModeMap T₁, curZeroModeMap T₂, curH3_nonabelian, by norm_num, h1, ?_, ?_,
    h2, ?_, ?_⟩
  · rw [← (prop_4_12_part1 (curGrading (Fin 3)) (2 : ℚ) (by norm_num)).2]; exact h1
  · intro h
    have hz := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 2)
    change ((curZeroModeMap T₁).nMap 0 (curBasis 0 0)) (0, 2) = 0 at hz
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at hz; norm_num [T₁] at hz
  · rw [← prop_4_12_part2 (curGrading (Fin 3)) (2 : ℚ) (by norm_num)]; exact h2
  · intro h
    have hz := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 0)
    change ((curZeroModeMap T₂).nMap 0 (curBasis 0 0)) (0, 0) = 0 at hz
    rw [curZeroModeMap_nMap_zero_curBasis, curBasis_sum_apply] at hz; norm_num [T₂] at hz

/-! ### Errata Counterexamples (`arXiv:2105.09292`) -/

private def d6WeightsInt (i : Fin 6) : ℤ := if i = 0 ∨ i = 5 then 1 else -1
private def d6Weights (i : Fin 6) : ℚ := (d6WeightsInt i : ℚ)

private theorem d6Weights_ne_zero (i : Fin 6) : d6Weights i ≠ 0 := by
  fin_cases i <;> norm_num [d6Weights, d6WeightsInt]

private theorem d6Weights_compat (i j k : Fin 6) (h : d6Coeff i j k ≠ 0) :
    d6Weights k = d6Weights i * d6Weights j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt]

@[instance_reducible] private def d6Sigma :
    let _ := curD6; ConformalAut ℚ (curGrading (Fin 6)) :=
  curScaleAut d6Coeff d6Coeff_skew d6Coeff_jacobi d6Weights d6Weights_ne_zero d6Weights_compat

theorem cur_sum_slice {ι : Type*} [Fintype ι] (y : CurSpace ι) (r : ℕ) (g : ι → ℚ) :
    ∑ su ∈ y.support, (if su.1 = r then g su.2 * y (r, su.2) else 0) =
      ∑ u : ι, g u * y (r, u) := by
  classical
  have hrhs : ∑ u : ι, g u * y (r, u) =
      ∑ u ∈ Finset.univ.filter (fun u : ι ↦ y (r, u) ≠ 0), g u * y (r, u) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu; simp [hu]
  rw [← Finset.sum_filter, hrhs]
  refine Finset.sum_nbij' Prod.snd (fun u ↦ (r, u)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, u⟩ hsu
    simp only [Finset.mem_filter, CurSpace.mem_support_iff] at hsu ⊢
    exact ⟨Finset.mem_univ _, by simpa [hsu.2] using hsu.1⟩
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨CurSpace.mem_support_iff.mpr hu, rfl⟩
  · rintro ⟨s, u⟩ hsu; simp only [Finset.mem_filter] at hsu; exact Prod.ext hsu.2.symm rfl
  · intro _ _; rfl
  · intro _ _; rfl

theorem curNProd_zero_basis_left {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (i v : ι) (p : ℕ) (y : CurSpace ι) :
    (curNProd c 0 (curBasis 0 i) y) (p, v) = ∑ u : ι, c i u v * y (p, u) := by
  conv_lhs => rw [← CurSpace.sum_single y]
  rw [map_sum, cur_finset_sum_apply, ← cur_sum_slice y p]
  refine Finset.sum_congr rfl fun ⟨s, u⟩ _ ↦ ?_
  simp only [map_smul, curNProd_curBasis, curBasisNProd_def, zero_le, Nat.zero_add, true_and,
    ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, CurSpace.smul_apply,
    curBasis_sum_apply]
  by_cases hsp : s = p
  · subst hsp; simp [mul_comm]
  · simp [hsp]

theorem curNProd_basis_zero_right {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (r p : ℕ) (j v : ι) (y : CurSpace ι) : (curNProd c r y (curBasis 0 j)) (p, v) =
      if p = 0 then (-1 : ℚ) ^ r * (r.factorial : ℚ) * ∑ u : ι, c u j v * y (r, u) else 0 := by
  conv_lhs => rw [← CurSpace.sum_single y]
  rw [map_sum, LinearMap.sum_apply, cur_finset_sum_apply]
  by_cases hp0 : p = 0
  · subst hp0; simp only [↓reduceIte, ← cur_sum_slice y r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨s, u⟩ _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, curBasisNProd_def]
    by_cases hsr : s = r
    · subst hsr
      simp only [le_refl, add_zero, and_self, ↓reduceIte, tsub_self, Nat.choose_self, Nat.cast_one,
        mul_one, CurSpace.smul_apply, curBasis_sum_apply]
      ring
    · have hnot : ¬ (s ≤ r ∧ r ≤ s) := by omega
      simp [hnot, hsr]
  · simp only [hp0, ↓reduceIte]; apply Finset.sum_eq_zero; intro ⟨s, u⟩ _
    simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, curBasisNProd_def]
    split_ifs with h1
    · have hne : s + 0 - r ≠ p := by omega
      simp only [CurSpace.smul_apply, curBasis_sum_apply, hne, ↓reduceIte, mul_zero]
    · simp

private theorem d6Sigma_comm_of_mem_cderSigma :
    let _ := curD6; ∀ d ∈ cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma,
      ConformalLinearMap.compAutLeft (curGrading (Fin 6)) d6Sigma d =
        ConformalLinearMap.compAutRight (curGrading (Fin 6)) d d6Sigma := by
  dsimp only
  let _ := curD6
  intro d hd
  rw [cur_cderSigmaSubmodule_iff_at_zero] at hd
  have hrel : ∀ (i j v : Fin 6) (m p : ℕ),
      ∑ k : Fin 6, d6Coeff i j k * d.nMap m (curBasis 0 k) (p, v) = (if p = 0 then
          ∑ r ∈ Finset.range (m + 1),
            ((m.factorial : ℚ) * ((m - r).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ r * d6Weights j) *
              ∑ u : Fin 6, d6Coeff u j v * d.nMap (m - r) (curBasis 0 i) (r, u) else 0) +
        ∑ u : Fin 6, d6Coeff i u v * d.nMap m (curBasis 0 j) (p, u) := by
    intro i j v m p
    have hd2 : d.evalOnConfPolyRight (curGrading (Fin 6))
          (lambdaBracket (curGrading (Fin 6)) (curBasis 0 i) (curBasis 0 j)) =
        bracketRightPoly (curGrading (Fin 6)) (d.evalLambda (curBasis 0 i))
            (d6Sigma.toLinearEquiv (curBasis 0 j)) +
          Superalgebra.koszulSign 0 0 • bracketRightVarPoly (curGrading (Fin 6))
            ((1 : ConformalAut ℚ (curGrading (Fin 6))).toLinearEquiv (curBasis 0 i))
            (d.evalLambda (curBasis 0 j)) :=
      hd.2 (curBasis 0 j) (by rw [curGrading_zero]; trivial : curBasis 0 i ∈ curGrading (Fin 6) 0)
    have hb := DFunLike.congr_fun (DFunLike.congr_fun hd2 (m, 0)) (p, v)
    simp only [Superalgebra.koszulSign_zero_left, one_smul, Finsupp.coe_add, Pi.add_apply,
      ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, bracketRightPoly_apply,
      ConformalLinearMap.evalLambda_apply, bracketRightVarPoly_apply, CurSpace.add_apply,
      CurSpace.smul_apply, cur_finset_sum_apply, ConformalAut.one_apply] at hb
    change (m.factorial : ℚ)⁻¹ *
        d.nMap m (curNProd d6Coeff 0 (curBasis 0 i) (curBasis 0 j)) (p, v) =
      (∑ r ∈ Finset.range (m + 1), (r.factorial : ℚ)⁻¹ * 1 * (curNProd d6Coeff (r + 0)
            (((m - r).factorial : ℚ)⁻¹ • d.nMap (m - r) (curBasis 0 i))
            (curScaleMap d6Weights (curBasis 0 j))) (p, v)) +
      (curNProd d6Coeff 0 (curBasis 0 i) ((m.factorial : ℚ)⁻¹ • d.nMap m (curBasis 0 j)))
        (p, v) at hb
    rw [curNProd_curBasis, curBasisNProd_zero_zero, map_sum, cur_finset_sum_apply,
      curScaleMap_curBasis] at hb
    simp only [map_smul, CurSpace.smul_apply, curNProd_zero_basis_left] at hb
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmul := congrArg (fun x : ℚ ↦ (m.factorial : ℚ) * x) hb
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, mul_add,
      ← mul_assoc (m.factorial : ℚ), mul_inv_cancel₀ hm_ne, one_mul, Finset.mul_sum] at hmul
    refine Eq.trans ?_ (hmul.trans ?_)
    · rfl
    · congr 1; by_cases hp0 : p = 0
      · subst hp0
        simp only [↓reduceIte, add_zero, LinearMap.smul_apply, CurSpace.smul_apply,
          curNProd_basis_zero_right]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        field_simp [hrne]
      · simp only [hp0, ↓reduceIte, add_zero, LinearMap.smul_apply, CurSpace.smul_apply,
          curNProd_basis_zero_right, mul_zero, Finset.sum_const_zero]
  have hstep : ∀ (m p : ℕ), (p = 0 → ∀ m' r k u, 1 ≤ r →
        d6Weights u * d.nMap m' (curBasis 0 k) (r, u) =
          d6Weights k * d.nMap m' (curBasis 0 k) (r, u)) →
      ∀ k u : Fin 6, d6Weights u * d.nMap m (curBasis 0 k) (p, u) =
          d6Weights k * d.nMap m (curBasis 0 k) (p, u) := by
    intro m p hprev; have hcollapse : ∀ i j v : Fin 6,
        (∀ u : Fin 6, d6Coeff u j v ≠ 0 → d6Weights u ≠ d6Weights i) →
        ∑ k : Fin 6, d6Coeff i j k * d.nMap m (curBasis 0 k) (p, v) = (if p = 0 then
            d6Weights j * ∑ u : Fin 6, d6Coeff u j v * d.nMap m (curBasis 0 i) (0, u) else 0) +
          ∑ u : Fin 6, d6Coeff i u v * d.nMap m (curBasis 0 j) (p, u) := by
      intro i j v hguard; rw [hrel i j v m p]; congr 1; split_ifs with hp0
      · subst hp0; rw [Finset.sum_eq_single 0]
        · have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          simp only [Nat.sub_zero, pow_zero, mul_one, mul_inv_cancel₀ hm_ne, one_mul]
        · intro r _ hr0; have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
          suffices hz : ∑ u : Fin 6, d6Coeff u j v * d.nMap (m - r) (curBasis 0 i) (r, u) = 0 by
            rw [hz, mul_zero]
          apply Finset.sum_eq_zero; intro u _; by_cases hc0 : d6Coeff u j v = 0
          · simp [hc0]
          · have hneq := hguard u hc0; have hwt := hprev rfl (m - r) r i u hr1
            have hx0 : d.nMap (m - r) (curBasis 0 i) (r, u) = 0 := by
              have hdiff : (d6Weights u - d6Weights i) *
                  d.nMap (m - r) (curBasis 0 i) (r, u) = 0 := by linarith
              exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hneq)
            simp [hx0]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos m)))
      · rfl
    have h5k : ∀ v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), d.nMap m (curBasis 0 5) (p, v) = 0 := by
      have h5_via_0 : ∀ v : Fin 6, (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) →
          d.nMap m (curBasis 0 5) (p, v) = 0 := by
        intro v hv
        have h := hcollapse 0 5 v (by
          intro x; fin_cases x <;> fin_cases v <;>
            norm_num [d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt])
        rcases hv with rfl | rfl | rfl | rfl <;>
          simp only [Fin.sum_univ_six, d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt] at h <;>
          · by_cases hp0 : p = 0
            · subst hp0; norm_num at h; linarith
            · simp [hp0] at h; linarith
      intro v hv; fin_cases hv
      · have h := hcollapse 1 5 1 (by
          intro x; fin_cases x <;> norm_num [d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt])
        simp only [Fin.sum_univ_six, d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt] at h
        by_cases hp0 : p = 0; · subst hp0; norm_num at h; linarith
        · simp [hp0] at h; linarith
      · exact h5_via_0 1 (Or.inl rfl)
      · exact h5_via_0 2 (Or.inr (Or.inl rfl))
      · exact h5_via_0 3 (Or.inr (Or.inr (Or.inl rfl)))
      · exact h5_via_0 4 (Or.inr (Or.inr (Or.inr rfl)))
    have hk0 : ∀ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), d.nMap m (curBasis 0 k) (p, 0) = 0 := by
      intro k hk
      have h := hcollapse k 0 0 (by
        intro u; fin_cases u <;> norm_num [d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt])
      rcases (by simpa using hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        · simp only [Fin.sum_univ_six, d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt] at h
          by_cases hp0 : p = 0; · subst hp0; norm_num at h; linarith
          · simp [hp0] at h; linarith
    have h0_pair : ∀ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), d.nMap m (curBasis 0 k) (p, 5) = 0 ∧
        d.nMap m (curBasis 0 0) (p, if k = 1 then 2 else if k = 2 then 1
          else if k = 3 then 4 else 3) = 0 := by
      intro k hk
      have hguard1 : ∀ u : Fin 6, d6Coeff u 0 5 ≠ 0 → d6Weights u ≠ d6Weights k := by
        intro u hu; fin_cases u <;> norm_num [d6Coeff_def, d6PosInt_def] at hu
      have hguard2 : ∀ u : Fin 6, d6Coeff u k 5 ≠ 0 → d6Weights u ≠ d6Weights 0 := by
        intro u hu
        have hpos : d6PosInt u k 5 - d6PosInt k u 5 ≠ 0 := fun h ↦
          hu (by simp [d6Coeff_def, h])
        have hwInt : d6WeightsInt u ≠ d6WeightsInt 0 := by
          rcases (by simpa using hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
            rfl | rfl | rfl | rfl <;> revert u hpos <;> decide
        exact fun h ↦ hwInt (by simpa [d6Weights] using h)
      have ha := hcollapse k 0 5 hguard1
      have hb := hcollapse 0 k 5 hguard2
      rcases (by simpa using hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        · simp only [Fin.sum_univ_six, d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt] at ha hb
          simp only [Fin.reduceEq, ↓reduceIte]
          by_cases hp0 : p = 0
          · subst hp0; norm_num at ha hb; exact ⟨by linarith, by linarith⟩
          · simp [hp0] at ha hb; exact ⟨by linarith, by linarith⟩
    have h01 : d.nMap m (curBasis 0 0) (p, 1) = 0 := by
      simpa using (h0_pair 2 (by decide)).2
    have h02 : d.nMap m (curBasis 0 0) (p, 2) = 0 := by
      simpa using (h0_pair 1 (by decide)).2
    have h03 : d.nMap m (curBasis 0 0) (p, 3) = 0 := by
      simpa using (h0_pair 4 (by decide)).2
    have h04 : d.nMap m (curBasis 0 0) (p, 4) = 0 := by
      simpa using (h0_pair 3 (by decide)).2
    have hzero : ∀ k u : Fin 6,
        ((k = 5 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
          (u = 0 ∧ (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)) ∨
          (u = 5 ∧ (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)) ∨
          (k = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4))) →
        d.nMap m (curBasis 0 k) (p, u) = 0 := by
      rintro k u (⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
          ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩) <;>
        first
          | (apply h5k; decide)
          | (apply hk0; decide)
          | exact (h0_pair 1 (by decide)).1 | exact (h0_pair 2 (by decide)).1
          | exact (h0_pair 3 (by decide)).1 | exact (h0_pair 4 (by decide)).1
          | exact h01 | exact h02 | exact h03 | exact h04
    intro k u
    by_cases hw : d6Weights u = d6Weights k
    · rw [hw]
    · suffices hz : d.nMap m (curBasis 0 k) (p, u) = 0 by rw [hz, mul_zero, mul_zero]
      have hne : d6WeightsInt u ≠ d6WeightsInt k := fun h ↦ hw (by simp [d6Weights, h])
      refine hzero k u ?_
      revert k u hne; decide
  have hpos : ∀ (m r : ℕ) (k u : Fin 6), 1 ≤ r → d6Weights u * d.nMap m (curBasis 0 k) (r, u) =
        d6Weights k * d.nMap m (curBasis 0 k) (r, u) := by
    intro m r k u hr; obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 1 r']; exact hstep m (r' + 1) (fun h ↦ absurd h (Nat.succ_ne_zero r')) k u
  have hall : ∀ (m p : ℕ) (k u : Fin 6), d6Weights u * d.nMap m (curBasis 0 k) (p, u) =
        d6Weights k * d.nMap m (curBasis 0 k) (p, u) := by
    intro m p k u; cases p with
    | zero => exact hstep m 0 (fun _ ↦ hpos) k u
    | succ p' => exact hpos m (p' + 1) k u (by omega)
  have hbasis0 : ∀ (m : ℕ) (k : Fin 6),
      d6Sigma (d.nMap m (curBasis 0 k)) = d.nMap m (d6Sigma (curBasis 0 k)) := by
    intro m k
    have hd6k : d6Sigma (curBasis 0 k) = d6Weights k • curBasis 0 k :=
      curScaleMap_curBasis d6Weights 0 k
    rw [hd6k, map_smul]
    change curScaleMap d6Weights (d.nMap m (curBasis 0 k)) = d6Weights k • d.nMap m (curBasis 0 k)
    ext ⟨p, u⟩
    change curScaleMap d6Weights (d.nMap m (curBasis 0 k)) (p, u) =
      (d6Weights k • d.nMap m (curBasis 0 k)) (p, u)
    set y := d.nMap m (curBasis 0 k); conv_lhs => rw [← CurSpace.sum_single y]
    rw [map_sum, cur_finset_sum_apply, CurSpace.smul_apply]
    have hterm : ∀ su ∈ y.support, (curScaleMap d6Weights (y su • curBasis su.1 su.2)) (p, u) =
          if su = (p, u) then d6Weights u * y (p, u) else 0 := by
      intro su _
      simp only [(curScaleMap d6Weights).map_smul, curScaleMap_curBasis, smul_smul,
        CurSpace.smul_apply, curBasis_apply]
      by_cases hsu : su = (p, u)
      · subst hsu; simp [mul_comm]
      · have hne : ¬ (su.1 = p ∧ su.2 = u) := fun ⟨h1, h2⟩ ↦ hsu (Prod.ext h1 h2)
        simp [hsu, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem; · exact hall m p k u
    · simp [CurSpace.notMem_support_iff.mp hmem]
  have hd6_smul : ∀ (c : ℚ) (z : CurSpace (Fin 6)), d6Sigma (c • z) = c • d6Sigma z := fun c z ↦ by
    rw [← algebraMap_smul ℚ[X] c, d6Sigma.toLinearEquiv.map_smul, algebraMap_smul ℚ[X] c]
  have hbasis : ∀ (m q : ℕ) (k : Fin 6),
      d6Sigma (d.nMap m (curBasis q k)) = d.nMap m (d6Sigma (curBasis q k)) := by
    intro m q k; induction q generalizing m with
    | zero => exact hbasis0 m k
    | succ q ihq =>
      have hcomm_add : ∀ z : CurSpace (Fin 6), d.nMap m ((Polynomial.X : ℚ[X]) • z) =
          (Polynomial.X : ℚ[X]) • d.nMap m z +
            if m = 0 then 0 else ((m : ℚ) • d.nMap (m - 1) z) := fun z ↦ by
        have hc := d.partial_comm m z
        calc d.nMap m ((Polynomial.X : ℚ[X]) • z) = (Polynomial.X : ℚ[X]) • d.nMap m z -
                ((Polynomial.X : ℚ[X]) • d.nMap m z - d.nMap m ((Polynomial.X : ℚ[X]) • z)) :=
                  by abel
          _ = _ := by rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
      rw [← curPartial_curBasis, ← curX_smul_eq, hcomm_add, d6Sigma.toLinearEquiv.map_smul,
        hcomm_add, map_add, d6Sigma.toLinearEquiv.map_smul, ihq m]; congr 1
      split_ifs; · simp
      · rw [hd6_smul, ihq (m - 1)]
  ext n a : 1
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
  induction a using CurSpace.induction_linear with
  | zero => simp | add x y hx hy => simp [map_add, hx, hy]
  | single qk r =>
    have h1 : d6Sigma.toLinearEquiv (d.nMap n (r • curBasis qk.1 qk.2)) =
        r • d6Sigma (d.nMap n (curBasis qk.1 qk.2)) := by rw [(d.nMap n).map_smul, hd6_smul]
    have h2 : d.nMap n (d6Sigma.toLinearEquiv (r • curBasis qk.1 qk.2)) =
        r • d.nMap n (d6Sigma (curBasis qk.1 qk.2)) := by
      change d.nMap n (d6Sigma (r • curBasis qk.1 qk.2)) = _; rw [hd6_smul, (d.nMap n).map_smul]
    exact h1.trans ((congrArg (fun z ↦ r • z) (hbasis n qk.1 qk.2)).trans h2.symm)

private def d6D1Int (i j : Fin 6) : ℤ :=
  if (i = 1 ∧ j = 3) ∨ (i = 4 ∧ j = 2) then 1 else 0

private def d6D2Int (i j : Fin 6) : ℤ :=
  if (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 1) then 1 else 0

private def d6D3Int (i j : Fin 6) : ℤ :=
  if (i = 1 ∧ j = 1) ∨ (i = 4 ∧ j = 4) then -1
  else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0

private def d6D1 (i j : Fin 6) : ℚ := (d6D1Int i j : ℚ)
private def d6D2 (i j : Fin 6) : ℚ := (d6D2Int i j : ℚ)
private def d6D3 (i j : Fin 6) : ℚ := (d6D3Int i j : ℚ)

private theorem d6D1_mem_cderSigma :
    let _ := curD6
    curZeroModeMap d6D1 ∈ cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma := by
  let _ := curD6
  have hD1Int : ∀ i j k : Fin 6, ∑ r : Fin 6, (d6PosInt i j r - d6PosInt j i r) * d6D1Int r k =
      ∑ r : Fin 6, (d6D1Int i r * d6WeightsInt j * (d6PosInt r j k - d6PosInt j r k) +
        d6D1Int j r * (d6PosInt i r k - d6PosInt r i k)) := by decide
  exact (curZeroModeMap_mem_cderSigma d6Coeff d6Coeff_skew d6Coeff_jacobi
    d6Weights d6Weights_ne_zero d6Weights_compat d6D1).mpr fun i j k ↦ by
    have hc := congrArg (Int.cast : ℤ → ℚ) (hD1Int i j k)
    dsimp only [d6Weights, d6D1]; simp only [d6Coeff_def]; push_cast at hc ⊢; exact hc

private theorem d6D2_mem_cderSigma :
    let _ := curD6
    curZeroModeMap d6D2 ∈ cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma := by
  let _ := curD6
  have hD2Int : ∀ i j k : Fin 6, ∑ r : Fin 6, (d6PosInt i j r - d6PosInt j i r) * d6D2Int r k =
      ∑ r : Fin 6, (d6D2Int i r * d6WeightsInt j * (d6PosInt r j k - d6PosInt j r k) +
        d6D2Int j r * (d6PosInt i r k - d6PosInt r i k)) := by decide
  exact (curZeroModeMap_mem_cderSigma d6Coeff d6Coeff_skew d6Coeff_jacobi
    d6Weights d6Weights_ne_zero d6Weights_compat d6D2).mpr fun i j k ↦ by
    have hc := congrArg (Int.cast : ℤ → ℚ) (hD2Int i j k)
    dsimp only [d6Weights, d6D2]; simp only [d6Coeff_def]; push_cast at hc ⊢; exact hc

private theorem d6D3_mem_cder :
    let _ := curD6
    curZeroModeMap d6D3 ∈ cderSubmodule (curGrading (Fin 6)) := by
  let _ := curD6
  have hD3Int : ∀ i j k : Fin 6,
      1 * ∑ r : Fin 6, (d6PosInt i j r - d6PosInt j i r) * d6D3Int r k =
        ∑ r : Fin 6, (1 * d6D3Int i r * (d6PosInt r j k - d6PosInt j r k) +
          1 * d6D3Int j r * (d6PosInt i r k - d6PosInt r i k)) := by decide
  exact (curZeroModeMap_mem_cderSubmodule_iff d6D3).mpr
    ((curZeroModeMap_mem_cderAlphaBetaGamma d6Coeff d6Coeff_skew d6Coeff_jacobi 1 1 1 d6D3).mpr
      fun i j k ↦ by
        have hc := congrArg (Int.cast : ℤ → ℚ) (hD3Int i j k)
        dsimp only [d6D3]; simp only [d6Coeff_def]; push_cast at hc ⊢; exact hc)

private theorem d6D3_not_mem_cderSigma :
    let _ := curD6
    curZeroModeMap d6D3 ∉ cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma := by
  dsimp only; let _ := curD6; intro hmem
  have h := (curZeroModeMap_mem_cderSigma d6Coeff d6Coeff_skew d6Coeff_jacobi
    d6Weights d6Weights_ne_zero d6Weights_compat d6D3).mp hmem 1 2 5
  norm_num [Fin.sum_univ_six, d6Coeff_def, d6PosInt_def, d6Weights, d6WeightsInt, d6D3,
    d6D3Int] at h

private theorem d6_gcBracket_D1_D2_eq_D3 :
    let _ := curD6
    ConformalLinearMap.gcBracketMode (curGrading (Fin 6))
      (curZeroModeMap d6D1) (curZeroModeMap d6D2) 0 = curZeroModeMap d6D3 := by
  let _ := curD6
  rw [ConformalLinearMap.gcBracketMode_of_mem (curGrading (Fin 6))
    (cur_mem_chomGrading_zero _) (cur_mem_chomGrading_zero _) 0]
  simp only [Superalgebra.koszulSign_zero_left, one_smul]; ext n a : 1
  simp only [ConformalLinearMap.sub_nMap, ConformalLinearMap.leftCompMode_nMap,
    ConformalLinearMap.rightCompMode_nMap, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add]
  induction a using CurSpace.induction_linear with
  | zero => simp | add x y hx hy => simp only [map_add]; rw [← hx, ← hy]; abel
  | single pi r =>
    simp only [map_smul, ← smul_sub]; congr 1
    change curModeEndo d6D1 0 (curModeEndo d6D2 n (curBasis pi.1 pi.2)) -
        curModeEndo d6D2 n (curModeEndo d6D1 0 (curBasis pi.1 pi.2)) =
      curModeEndo d6D3 n (curBasis pi.1 pi.2)
    simp only [curModeEndo_curBasis, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Nat.descFactorial_zero, Nat.cast_one, one_smul]
    split_ifs with hnp
    · have hcomp : ∀ (M N : Fin 6 → Fin 6 → ℚ) (m : ℕ),
          (∑ x : Fin 6, M pi.2 x • ∑ k : Fin 6, N x k • curBasis m k) =
            ∑ k : Fin 6, (∑ x : Fin 6, M pi.2 x * N x k) • curBasis m k := fun M N m ↦ by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul]
      simp only [map_smul, map_sum, curModeEndo_curBasis, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        Nat.descFactorial_zero, Nat.cast_one, one_smul, hnp]
      have hcomp2 : (∑ x : Fin 6, d6D1 pi.2 x •
          ((pi.1.descFactorial n : ℚ) • ∑ k : Fin 6, d6D2 x k • curBasis (pi.1 - n) k)) =
          (pi.1.descFactorial n : ℚ) •
            ∑ k : Fin 6, (∑ x : Fin 6, d6D1 pi.2 x * d6D2 x k) • curBasis (pi.1 - n) k := by
        simp_rw [smul_comm (d6D1 pi.2 _)]; rw [← Finset.smul_sum, hcomp]
      rw [hcomp d6D2 d6D1 (pi.1 - n), hcomp2, ← smul_sub]; congr 1
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (pi.1 - n) k) ?_
      have hmatInt : ∀ i k : Fin 6,
          ∑ x : Fin 6, (d6D2Int i x * d6D1Int x k - d6D1Int i x * d6D2Int x k) =
            d6D3Int i k := by decide
      have hc := congrArg (Int.cast : ℤ → ℚ) (hmatInt pi.2 k)
      dsimp only [d6D1, d6D2, d6D3]; push_cast at hc ⊢; rw [← Finset.sum_sub_distrib]; exact hc
    · simp [map_sum, map_smul, curModeEndo_curBasis, hnp]

/-- **Erratum 1 counterexample (Corollary 2.5)**: on the 6-dimensional
diamond current Lie conformal algebra `Cur(d_6)` with involutive conformal automorphism `σ`,
every element of `CDer_σ(Cur(d_6))` commutes with `σ`, yet there exist `A, B ∈ CDer_σ(Cur(d_6))`
whose `0`-th bracket mode `[A_{(0)} B]` lies in `CDer(Cur(d_6))` but not in `CDer_σ(Cur(d_6))`. -/
theorem corollary_2_5_counterexample :
    let _ := curD6; ∃ (σ : ConformalAut ℚ (curGrading (Fin 6)))
      (A B : ConformalLinearMap ℚ (curGrading (Fin 6)) (curGrading (Fin 6))),
      σ ^ 2 = 1 ∧ σ ≠ 1 ∧ (∀ d ∈ cderSigmaSubmodule (curGrading (Fin 6)) σ,
        ConformalLinearMap.compAutLeft (curGrading (Fin 6)) σ d =
          ConformalLinearMap.compAutRight (curGrading (Fin 6)) d σ) ∧
      A ∈ cderSigmaSubmodule (curGrading (Fin 6)) σ ∧
      B ∈ cderSigmaSubmodule (curGrading (Fin 6)) σ ∧
      ConformalLinearMap.gcBracketMode (curGrading (Fin 6)) A B 0 ∈
        cderSubmodule (curGrading (Fin 6)) ∧
      ConformalLinearMap.gcBracketMode (curGrading (Fin 6)) A B 0 ∉
        cderSigmaSubmodule (curGrading (Fin 6)) σ := by
  let _ := curD6
  refine ⟨d6Sigma, curZeroModeMap d6D1, curZeroModeMap d6D2, ?_, ?_, d6Sigma_comm_of_mem_cderSigma,
    d6D1_mem_cderSigma, d6D2_mem_cderSigma, ?_, ?_⟩
  · rw [sq]; refine ConformalAut.ext fun a ↦ ?_
    induction a using CurSpace.induction_linear with
    | zero => simp | add x y hx hy => simp [map_add, hx, hy]
    | single pi r =>
      rcases pi with ⟨p, i⟩
      have hd6s : ∀ (c : ℚ) (z : CurSpace (Fin 6)), d6Sigma (c • z) = c • d6Sigma z := fun c z ↦ by
        rw [← algebraMap_smul ℚ[X] c, d6Sigma.toLinearEquiv.map_smul, algebraMap_smul ℚ[X] c]
      simp only [ConformalAut.mul_apply, hd6s]
      change r • curScaleMap d6Weights (curScaleMap d6Weights (curBasis p i)) = r • curBasis p i
      simp only [map_smul, curScaleMap_curBasis, smul_smul]; congr 1
      have hi : d6Weights i * d6Weights i = 1 := by
        fin_cases i <;> norm_num [d6Weights, d6WeightsInt]
      rw [hi, mul_one]
  · intro h
    have h1 : d6Sigma.toLinearEquiv (curBasis 0 1) = curBasis 0 1 := by rw [h]; rfl
    change curScaleMap d6Weights (curBasis 0 1) = curBasis 0 1 at h1
    rw [curScaleMap_curBasis] at h1
    have h2 := DFunLike.congr_fun h1 (0, 1)
    norm_num [d6Weights, d6WeightsInt, curBasis_apply] at h2
  · rw [d6_gcBracket_D1_D2_eq_D3]; exact d6D3_mem_cder
  · rw [d6_gcBracket_D1_D2_eq_D3]; exact d6D3_not_mem_cderSigma

/-- **Erratum 2 counterexample (Proposition 4.4)**: on `Cur(d_6)` with
involutive automorphism `d6Sigma` and homogeneous central element `a = curBasis 0 5`,
`A, B ∈ ker(φ_a^σ)` yet `[A_{(0)} B] ∉ CDer_σ(Cur(d_6))`, so `ker(φ_a^σ)` is not closed under
the general linear bracket `gcBracketMode` inside `Cend(Cur(d_6))`. -/
theorem prop_4_4_counterexample :
    let _ := curD6
    ∃ (σ : ConformalAut ℚ (curGrading (Fin 6))) (a : CurSpace (Fin 6))
      (A B : cderSigmaSubmodule (curGrading (Fin 6)) σ),
      σ ^ 2 = 1 ∧ σ ≠ 1 ∧ a ∈ curGrading (Fin 6) 0 ∧
      (∀ d ∈ cderSigmaSubmodule (curGrading (Fin 6)) σ,
        ConformalLinearMap.compAutLeft (curGrading (Fin 6)) σ d =
          ConformalLinearMap.compAutRight (curGrading (Fin 6)) d σ) ∧
      A ∈ LinearMap.ker (phiMap (curGrading (Fin 6)) a σ) ∧
      B ∈ LinearMap.ker (phiMap (curGrading (Fin 6)) a σ) ∧
      ConformalLinearMap.gcBracketMode (curGrading (Fin 6)) A.1 B.1 0 ∉
        (Subtype.val '' (LinearMap.ker (phiMap (curGrading (Fin 6)) a σ) :
          Set (cderSigmaSubmodule (curGrading (Fin 6)) σ))) ∧
      ConformalLinearMap.gcBracketMode (curGrading (Fin 6)) A.1 B.1 0 ∉
        cderSigmaSubmodule (curGrading (Fin 6)) σ := by
  let _ := curD6
  have hσ2' : d6Sigma ^ 2 = 1 := by
    rw [sq]; refine ConformalAut.ext fun x ↦ ?_
    induction x using CurSpace.induction_linear with
    | zero => simp | add u v hu hv => simp [map_add, hu, hv]
    | single pi r =>
      rcases pi with ⟨p, i⟩
      have hd6s : ∀ (c : ℚ) (z : CurSpace (Fin 6)), d6Sigma (c • z) = c • d6Sigma z := fun c z ↦ by
        rw [← algebraMap_smul ℚ[X] c, d6Sigma.toLinearEquiv.map_smul, algebraMap_smul ℚ[X] c]
      simp only [ConformalAut.mul_apply, hd6s]
      change r • curScaleMap d6Weights (curScaleMap d6Weights (curBasis p i)) = r • curBasis p i
      simp only [map_smul, curScaleMap_curBasis, smul_smul]; congr 1
      have hi : d6Weights i * d6Weights i = 1 := by
        fin_cases i <;> norm_num [d6Weights, d6WeightsInt]
      rw [hi, mul_one]
  have hσ1' : d6Sigma ≠ 1 := by
    intro h
    have h1 : d6Sigma.toLinearEquiv (curBasis 0 1) = curBasis 0 1 := by rw [h]; rfl
    change curScaleMap d6Weights (curBasis 0 1) = curBasis 0 1 at h1
    rw [curScaleMap_curBasis] at h1
    have h2 := DFunLike.congr_fun h1 (0, 1)
    norm_num [d6Weights, d6WeightsInt, curBasis_apply] at h2
  let A : cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma :=
    ⟨curZeroModeMap d6D1, d6D1_mem_cderSigma⟩
  let B : cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma :=
    ⟨curZeroModeMap d6D2, d6D2_mem_cderSigma⟩
  refine ⟨d6Sigma, curBasis 0 5, A, B, hσ2', hσ1', by rw [curGrading_zero]; trivial,
    d6Sigma_comm_of_mem_cderSigma, ?_, ?_, ?_, ?_⟩
  · rw [prop_4_4_mem_ker_phiMap]
    intro m; cases m with
    | zero =>
      have h5 : ∀ k : Fin 6, d6D1 5 k = 0 := fun k ↦ by fin_cases k <;> norm_num [d6D1, d6D1Int]
      simp [A, curZeroModeMap_nMap_zero_curBasis, h5]
    | succ m' => simp [A, curZeroModeMap_nMap_succ_curBasis_zero]
  · rw [prop_4_4_mem_ker_phiMap]
    intro m; cases m with
    | zero =>
      have h5 : ∀ k : Fin 6, d6D2 5 k = 0 := fun k ↦ by fin_cases k <;> norm_num [d6D2, d6D2Int]
      simp [B, curZeroModeMap_nMap_zero_curBasis, h5]
    | succ m' => simp [B, curZeroModeMap_nMap_succ_curBasis_zero]
  · rintro ⟨⟨f, hf⟩, _, heq⟩
    have hfnot : f ∉ cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma := by
      change f = _ at heq; rw [heq]
      change ConformalLinearMap.gcBracketMode (curGrading (Fin 6))
          (curZeroModeMap d6D1) (curZeroModeMap d6D2) 0 ∉
        cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma
      rw [d6_gcBracket_D1_D2_eq_D3]; exact d6D3_not_mem_cderSigma
    exact hfnot hf
  · change ConformalLinearMap.gcBracketMode (curGrading (Fin 6))
        (curZeroModeMap d6D1) (curZeroModeMap d6D2) 0 ∉
      cderSigmaSubmodule (curGrading (Fin 6)) d6Sigma
    rw [d6_gcBracket_D1_D2_eq_D3]; exact d6D3_not_mem_cderSigma

/-- **Erratum 4(a) counterexample (Lemma 4.10)**: on the 3-dimensional
Heisenberg current Lie conformal algebra `Cur(h_3)`, when `β + γ = 0` (`α = 1, β = 0, γ = 0`),
`CDer_{(1,0,0)}(Cur(h_3)) ≠ CDer_{(δ, 1, 0)}(Cur(h_3))` for every `δ : ℚ`. -/
theorem lemma_4_10_counterexample_zero_sum :
    let _ := curH3; ∀ δ : ℚ, cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 0 0 ≠
      cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) δ 1 0 := by
  dsimp only
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  intro δ h
  have hmem : curZeroModeMap T ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 0 0 :=
    (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 1 0 0 T).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T]
  rw [h] at hmem
  have h012 := (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi
    δ 1 0 T).mp hmem 0 1 2
  norm_num [Fin.sum_univ_three, h3Coeff_def, T] at h012

/-- **Erratum 4(b) counterexample (Lemma 4.10)**: on the 3-dimensional
Heisenberg current Lie conformal algebra `Cur(h_3)`, when `β = γ = 1` (`α = 1, β = 1, γ = 1`),
`CDer_{(1,1,1)}(Cur(h_3)) ≠ CDer_{(1/(1+1), 1, 0)}(Cur(h_3))`. -/
theorem lemma_4_10_counterexample_unit_beta_gamma :
    let _ := curH3; cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 1 1 ≠
      cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) ((1 : ℚ) / (1 + 1)) 1 0 := by
  dsimp only
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  intro h
  have hmem : curZeroModeMap T ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 1 1 :=
    (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 1 1 1 T).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T]
  rw [h] at hmem
  have h012 := (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi
    ((1 : ℚ) / (1 + 1)) 1 0 T).mp hmem 0 1 2
  norm_num [Fin.sum_univ_three, h3Coeff_def, T] at h012

/-- **Erratum 5 counterexample (Proposition 4.11)**: on the 3-dimensional
Heisenberg current Lie conformal algebra `Cur(h_3)`, with `σ(e) = -e`, `σ(f) = -f`, `σ(c) = c`
and `α = -1` (where `α ≠ 1` and `σ(a) - α a ∈ Z(Cur(h_3))` for all `a`),
`CDer_σ(Cur(h_3)) ≠ CDer_{(δ, 1, 0)}(Cur(h_3))` for every `δ : ℚ`. -/
theorem prop_4_11_counterexample :
    let _ := curH3; ∃ σ : ConformalAut ℚ (curGrading (Fin 3)), (-1 : ℚ) ≠ 1 ∧
      (∀ a : CurSpace (Fin 3), σ a - (-1 : ℚ) • a ∈ center (curGrading (Fin 3))) ∧
      ∀ δ : ℚ, cderSigmaSubmodule (curGrading (Fin 3)) σ ≠
        cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) δ 1 0 := by
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨h3SignAut, by norm_num, ?_, ?_⟩
  · intro a; induction a using CurSpace.induction_linear with
    | zero => simp
    | add x y hx hy =>
      have heq : h3SignAut (x + y) - (-1 : ℚ) • (x + y) =
          (h3SignAut x - (-1 : ℚ) • x) + (h3SignAut y - (-1 : ℚ) • y) := by
        rw [map_add, smul_add]; abel
      rw [heq]; exact (center (curGrading (Fin 3))).add_mem hx hy
    | single pi r =>
      rcases pi with ⟨p, i⟩
      have hlin : h3SignAut (r • curBasis p i) - (-1 : ℚ) • (r • curBasis p i) =
          (r * (h3SignWeights i + 1)) • curBasis p i := by
        have hsmul : h3SignAut (r • curBasis p i) = r • h3SignAut (curBasis p i) := by
          rw [← algebraMap_smul ℚ[X] r, h3SignAut.toLinearEquiv.map_smul, algebraMap_smul ℚ[X] r]
        rw [hsmul]
        change r • curScaleMap h3SignWeights (curBasis p i) - (-1 : ℚ) • (r • curBasis p i) = _
        rw [curScaleMap_curBasis, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
      rw [hlin]; fin_cases i <;> dsimp only
      · norm_num [h3SignWeights]
      · norm_num [h3SignWeights]
      · change (r * (h3SignWeights 2 + 1)) • curBasis p 2 ∈ center (curGrading (Fin 3))
        rw [← algebraMap_smul ℚ[X] (r * (h3SignWeights 2 + 1))]
        exact Submodule.smul_mem _ _ (curH3_basis_two_mem_center p)
  · intro δ h
    have hmem : curZeroModeMap T ∈ cderSigmaSubmodule (curGrading (Fin 3)) h3SignAut :=
      (curZeroModeMap_mem_cderSigma h3Coeff h3Coeff_skew h3Coeff_jacobi
        h3SignWeights h3SignWeights_ne_zero h3SignWeights_compat T).mpr fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, h3SignWeights, T]
    rw [h] at hmem
    have h012 := (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi
      δ 1 0 T).mp hmem 0 1 2
    norm_num [Fin.sum_univ_three, h3Coeff_def, T] at h012

end

end

end Papers.arxiv_2105_09292
