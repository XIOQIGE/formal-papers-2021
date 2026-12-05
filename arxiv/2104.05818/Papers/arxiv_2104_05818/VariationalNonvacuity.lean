module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.BoundaryConditions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 5 Variational Non-Vacuity Witness

Unconditional, non-degenerate joint-hypothesis non-vacuity witness for
`eulerLagrange_nonlocal_elastodynamics_and_bc_of_hamilton`, confirming that all regularity,
admissibility, right-differentiability, continuity, and stationary Hamilton action hypotheses
hold simultaneously on a non-trivial 1D box model.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

section VariationalNonvacuity

/-- Unconditional, non-degenerate joint-hypothesis non-vacuity witness for
`eulerLagrange_nonlocal_elastodynamics_and_bc_of_hamilton`, instantiating a 1D (`m = 0`)
box `[0, 1]` over `[0, 1]` with nonzero Hooke elasticity, nonzero mass density, nonzero
asymmetric attenuation (`cMinus = 1`, `cPlus = 2`), horizons exceeding the box length
(`ℓMinus = ℓPlus = 2`), nonzero accelerating displacement `u(t, x) = x + t^2`, nonzero
stress and adjoint divergence, and balanced body/traction loads. -/
theorem eulerLagrange_nonlocal_elastodynamics_and_bc_nonvacuity :
    let t1 : ℝ := 0
    let t2 : ℝ := 1
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let C : FourthOrderTensor (Fin 1) := isotropicElasticity 1 1
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let ℓMinus : Fin 1 → ℝ := fun _ ↦ 2
    let ℓPlus : Fin 1 → ℝ := fun _ ↦ 2
    let cMinus : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let cPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let D : Fin 1 → Bool → Set (EuclideanSpace ℝ (Fin 0)) := fun _ _ ↦ ∅
    let uBar : ℝ → Fin 1 → Bool → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ (x 0 + t ^ 2) • EuclideanSpace.single 0 1
    let ε₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![6]]
    let S₀ : ℝ := applyMatrix C ε₀ 0 0
    let bodyForce : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ (2 - S₀) • EuclideanSpace.single 0 1
    let surfaceTraction : ℝ → Fin 1 → Bool → EuclideanSpace ℝ (Fin 0) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ j upper _ ↦
        ((outwardFaceNormal j upper 0) * ((if upper then 2 else 1) * S₀)) •
          EuclideanSpace.single 0 1
    u ≠ 0 ∧ C ≠ 0 ∧ S₀ ≠ 0 ∧
    (t1 ≤ t2) ∧ (∀ k, a k < b k) ∧ IsHookeTensor C ∧
    (∀ j, 0 ≤ ℓMinus j) ∧ (∀ j, 0 ≤ ℓPlus j) ∧
    Continuous (Function.uncurry K) ∧ (∀ j, Continuous (cMinus j)) ∧
    (∀ j, Continuous (cPlus j)) ∧ ContinuousOn ρ (boxDomain a b) ∧
    (∀ j upper, IsClosed (D j upper)) ∧
    (∀ (t : ℝ) (j : Fin 1) (upper : Bool) (w : EuclideanSpace ℝ (Fin 0)),
      t ∈ Set.Ioo t1 t2 → w ∈ D j upper → u t (faceParam a b j upper w) = uBar t j upper w) ∧
    (∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t)) ∧
    (∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t) ∧
    ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2) ∧
    (∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b)) ∧
    ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) ∧
    (∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j)) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) ∧
    (∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) ∧
    (∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b)) ∧
    (∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1) (w : EuclideanSpace ℝ (Fin 0)),
      w ∈ faceBoxDomain a b j →
        ∃ I' : ℝ → ℝ,
          (∀ s ∈ Set.Ioo (a j) (b j), HasDerivWithinAt (adjointNonlocalIntOp1D
            (fun s₁ s₂ ↦ K (insertCoord j w s₁) (insertCoord j w s₂))
            (ℓMinus j) (ℓPlus j) (fun s₁ ↦ cMinus j (insertCoord j w s₁))
            (fun s₁ ↦ cPlus j (insertCoord j w s₁))
            (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord j w s₁) i j))
            (I' s) (Set.Ioi s) s) ∧
          IntervalIntegrable I' volume (a j) (b j) ∧
          (I' =ᵐ[volume.restrict (Set.Ioo (a j) (b j))] fun s ↦
            adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j
              (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j) (insertCoord j w s))) ∧
    (∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b)) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ρ p.2 • timeDeriv (timeDeriv u) p.1 p.2 -
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1))) p.2 -
        bodyForce p.1 p.2)
      (Set.Ioo t1 t2 ×ˢ openBoxDomain a b) ∧
    (∀ (j : Fin 1) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (faceBoxDomain a b j \ D j upper))) ∧
    (∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin 1) (upper : Bool) (w : EuclideanSpace ℝ (Fin 0)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      HasDerivAt (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • (φ t • η₀ x))) 0 0) := by
  intro t1 t2 a b C K ℓMinus ℓPlus cMinus cPlus ρ D uBar u ε₀ S₀ bodyForce surfaceTraction
  have he₀_0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hC : IsHookeTensor C := isHookeTensor_iff.mpr (by
    change HasMinorSymm (isotropicElasticity (1 : ℝ) (1 : ℝ) : FourthOrderTensor (Fin 1)) ∧
      HasMajorSymm (isotropicElasticity (1 : ℝ) (1 : ℝ) : FourthOrderTensor (Fin 1))
    rw [isotropicElasticity_def]
    exact ⟨hasMinorSymm_isotropicTensor ((Fintype.card (Fin 1) : ℝ) * 1) (2 * 1),
      hasMajorSymm_isotropicTensor ((Fintype.card (Fin 1) : ℝ) * 1) (2 * 1)⟩)
  have hSPD : IsSymmPosDefTensor C := isSymmPosDefTensor_isotropicElasticity zero_lt_one zero_lt_one
  have hε₀Symm : ε₀.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hε₀_ne : ε₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    norm_num [ε₀] at this
  have hS₀_pos : 0 < S₀ := by
    rw [isSymmPosDefTensor_iff] at hSPD
    have hpos := hSPD ε₀ hε₀Symm hε₀_ne
    rw [Matrix.frobenius_real_inner_eq_sum_mul] at hpos
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, ε₀] at hpos
    linarith
  have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'
  have hC_ne : C ≠ 0 := fun h ↦ hS₀_ne (by simp [S₀, applyMatrix_apply, h])
  have hu_ne : u ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) this
    norm_num [u, he₀_0] at h0
  have ht12 : t1 ≤ t2 := by norm_num [t1, t2]
  have hab : ∀ k : Fin 1, a k < b k := fun _ ↦ by norm_num [a, b]
  have hab_le : ∀ k : Fin 1, a k ≤ b k := fun k ↦ (hab k).le
  have hℓM : ∀ j : Fin 1, 0 ≤ ℓMinus j := fun _ ↦ by norm_num [ℓMinus]
  have hℓP : ∀ j : Fin 1, 0 ≤ ℓPlus j := fun _ ↦ by norm_num [ℓPlus]
  have hK : Continuous (Function.uncurry K) := continuous_const
  have hcM : ∀ j : Fin 1, Continuous (cMinus j) := fun _ ↦ continuous_const
  have hcP : ∀ j : Fin 1, Continuous (cPlus j) := fun _ ↦ continuous_const
  have hρ : ContinuousOn ρ (boxDomain a b) := continuousOn_const
  have hDClosed : ∀ j upper, IsClosed (D j upper) := fun _ _ ↦ isClosed_empty
  have hDir : ∀ (t : ℝ) (j : Fin 1) (upper : Bool) (w : EuclideanSpace ℝ (Fin 0)),
      t ∈ Set.Ioo t1 t2 → w ∈ D j upper → u t (faceParam a b j upper w) = uBar t j upper w :=
    fun _ _ _ _ _ hmem ↦ False.elim hmem
  have hcoordDeriv_u (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      coordDeriv 0 (fun y ↦ u t y 0) x = 1 := by
    rw [coordDeriv_def]
    have hfn : (fun s ↦ u t (updateCoord x 0 s) 0) = fun s ↦ s + t ^ 2 := funext fun s ↦ by
      simp [u, updateCoord_apply_same]
    rw [hfn]
    exact ((hasDerivAt_id (x 0)).add_const (t ^ 2)).deriv
  have hpart_u (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      nonlocalPartDeriv K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0) (cMinus 0) (cPlus 0) 0
        (fun y ↦ u t y 0) x = 6 := by
    rw [nonlocalPartDeriv_def]
    simp only [K, ℓMinus, ℓPlus, cMinus, cPlus, hcoordDeriv_u, one_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hstrain_u (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x = ε₀ := by
    ext i j
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [nonlocalStrain_apply, hpart_u]
    simp only [ε₀, Matrix.of_apply, Matrix.cons_val_zero]
    ring
  have hstress_u (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x =
        applyMatrix C ε₀ := by
    rw [nonlocalStress_def, hstrain_u]
  have huAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t) := fun t _ ↦ by
    rw [isAdmissibleNonlocalDisp_iff]
    refine ⟨fun i j x ↦ ?_, fun i j x ↦ ?_, fun i j x ↦ ?_⟩
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      have hfn : (fun s ↦ u t (updateCoord x 0 s) 0) = fun s ↦ s + t ^ 2 := funext fun s ↦ by
        simp [u, updateCoord_apply_same]
      rw [hfn]
      exact ((hasDerivAt_id (x 0)).add_const (t ^ 2)).differentiableAt
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp [K, hcoordDeriv_u]
    · obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      simp [K, hcoordDeriv_u]
  have huDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t := by
    intro t _ x
    exact (((hasDerivAt_const t (x 0)).fun_add (hasDerivAt_pow 2 t)).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).differentiableAt
  have htd1 (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      timeDeriv u t x = (2 * t) • EuclideanSpace.single 0 1 := by
    rw [timeDeriv_def]
    have hg : HasDerivAt (fun τ ↦ x 0 + τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (x 0)).fun_add (hasDerivAt_pow 2 t)
    exact (hg.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).deriv
  have htd2 (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      timeDeriv (timeDeriv u) t x = (2 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [timeDeriv_def]
    have hfn : (fun τ ↦ timeDeriv u τ x) =
        fun τ ↦ (2 * τ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun τ ↦ htd1 τ x
    rw [hfn]
    have hg : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact (hg.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).deriv
  have hu2Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t := by
    intro x _ t _
    rw [htd2 t x]
    have hfn : (fun τ ↦ timeDeriv u τ x) =
        fun τ ↦ (2 * τ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun τ ↦ htd1 τ x
    rw [hfn]
    have hg : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact hg.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hU_const : ∃ E₀ : ℝ, ∀ t x,
      nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x =
        E₀ := by
    refine ⟨hookeStoredEnergy C ε₀, fun t x ↦ ?_⟩
    rw [nonlocalEnergyDensity_def, hstrain_u]
  rcases hU_const with ⟨E₀, hE₀⟩
  have hUuu : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2) := by
    have hfn : (fun t ↦ nonlocalTotalEnergy C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
        cMinus cPlus (boxDomain a b) (u t)) = fun _ ↦ ∫ _ in boxDomain a b, E₀ :=
      funext fun t ↦ by simp [nonlocalTotalEnergy_def, hE₀]
    rw [hfn]; exact continuousOn_const
  have hUu_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b) := by
    intro t _
    have hfn : nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
        cMinus cPlus (u t) = fun _ ↦ E₀ := funext fun x ↦ hE₀ t x
    rw [hfn]
    exact integrableOn_const (hs := (isCompact_boxDomain a b).measure_lt_top.ne)
  have hbfCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) := continuousOn_const
  have htracCont : ∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j) := fun _ _ ↦ continuousOn_const
  have huCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd).add
      (continuous_fst.pow 2)).smul continuous_const).continuousOn
  have hu1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv u p.1 p.2) =
        fun p ↦ (2 * p.1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun p ↦ htd1 p.1 p.2
    rw [hfn]
    exact ((continuous_const.mul continuous_fst).smul continuous_const).continuousOn
  have hu2Cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ timeDeriv (timeDeriv u) p.1 p.2) =
        fun _ ↦ (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun p ↦ htd2 p.1 p.2
    rw [hfn]; exact continuousOn_const
  have hVu : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2) := by
    simp_rw [boxExternalWork_def]
    have hcompBox := isCompact_boxDomain a b
    have hcompFace := isCompact_faceBoxDomain a b
    have hb : ContinuousOn (fun t ↦ ∫ x in boxDomain a b, ⟪bodyForce t x, u t x⟫_ℝ)
        (Set.Icc t1 t2) :=
      continuousOn_setIntegral_of_isCompact_box hcompBox ht12 (hbfCont.inner huCont)
    have hf : ∀ (j : Fin 1) (upper : Bool), ContinuousOn
        (fun t ↦ ∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction t j upper w, u t (faceParam a b j upper w)⟫_ℝ) (Set.Icc t1 t2) := by
      intro j upper
      refine continuousOn_setIntegral_of_isCompact_box (hcompFace j) ht12
        ((htracCont j upper).inner ?_)
      have hface : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦
          u p.1 (faceParam a b j upper p.2)) :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          ((continuous_faceParam a b j upper).comp continuous_snd)).add
            (continuous_fst.pow 2)).smul continuous_const)
      exact hface.continuousOn
    exact hb.add (continuousOn_finsetSum Finset.univ fun j _ ↦ (hf j true).add (hf j false))
  have hσJointCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) := by
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2) =
        fun _ ↦ applyMatrix C ε₀ := funext fun p ↦ hstress_u p.1 p.2
    rw [hfn]; exact continuousOn_const
  let σ₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ S₀
  have hσ₁_eq (t : ℝ) (w : EuclideanSpace ℝ (Fin 0)) (s₁ : ℝ) :
      zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
        cMinus cPlus (u t)) (insertCoord 0 w s₁) 0 0 = σ₁ s₁ := by
    rw [zeroOutsideBox_def]
    by_cases hs : s₁ ∈ Set.Icc (0 : ℝ) 1
    · have hmem : insertCoord 0 w s₁ ∈ boxDomain a b := by
        rw [boxDomain_def]; intro k; obtain rfl : k = 0 := Fin.eq_zero k; simpa [a, b] using hs
      rw [Set.indicator_of_mem hmem, hstress_u]
      simp [σ₁, hs, S₀]
    · have hnot : insertCoord 0 w s₁ ∉ boxDomain a b := fun hmem ↦ hs (by
        rw [boxDomain_def] at hmem; simpa [a, b] using hmem 0)
      rw [Set.indicator_of_notMem hnot]
      simp [σ₁, hs]
  have hσ₁_int (p q : ℝ) : IntervalIntegrable σ₁ volume p q := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := S₀) (hs := by
      change volume (Set.Ioc (min p q) (max p q)) ≠ ⊤
      exact measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  have hadj1D_eq (t : ℝ) (w : EuclideanSpace ℝ (Fin 0)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      adjointNonlocalIntOp1D
        (fun s₁ s₂ ↦ K (insertCoord 0 w s₁) (insertCoord 0 w s₂))
        (ℓMinus 0) (ℓPlus 0) (fun s₁ ↦ cMinus 0 (insertCoord 0 w s₁))
        (fun s₁ ↦ cPlus 0 (insertCoord 0 w s₁))
        (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord 0 w s₁) 0 0) s =
        (1 + s) * S₀ := by
    rw [adjointNonlocalIntOp1D_def]
    simp only [K, ℓMinus, ℓPlus, cMinus, cPlus, hσ₁_eq, one_mul, mul_one]
    have hsplitR : (∫ x in s..(s + 2), σ₁ x) =
        (∫ x in s..1, σ₁ x) + (∫ x in 1..(s + 2), σ₁ x) :=
      (intervalIntegral.integral_add_adjacent_intervals (hσ₁_int s 1) (hσ₁_int 1 (s + 2))).symm
    have hR1 : (∫ x in s..1, σ₁ x) = (1 - s) * S₀ := by
      rw [intervalIntegral.integral_of_le hs.2]
      have hcon : Set.EqOn σ₁ (fun _ ↦ S₀) (Set.Ioc s 1) := fun x hx ↦ by
        simp [σ₁, Set.mem_Icc, hs.1.trans hx.1.le, hx.2]
      rw [setIntegral_congr_fun measurableSet_Ioc hcon, setIntegral_const, Real.volume_real_Ioc,
        max_eq_left (sub_nonneg.mpr hs.2), smul_eq_mul]
    have hR2 : (∫ x in 1..(s + 2), σ₁ x) = 0 := by
      have hle : (1 : ℝ) ≤ s + 2 := by linarith [hs.1]
      rw [intervalIntegral.integral_of_le hle]
      have hcon : Set.EqOn σ₁ (fun _ ↦ 0) (Set.Ioc 1 (s + 2)) := fun x hx ↦ by
        have hx1 : ¬ x ≤ 1 := not_le.mpr hx.1
        simp [σ₁, Set.mem_Icc, hx1]
      rw [setIntegral_congr_fun measurableSet_Ioc hcon]; simp
    have hsplitL : (∫ x in (s - 2)..s, 2 * σ₁ x) =
        2 * ((∫ x in (s - 2)..0, σ₁ x) + (∫ x in 0..s, σ₁ x)) := by
      rw [intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hσ₁_int (s - 2) 0) (hσ₁_int 0 s)]
    have hL1 : (∫ x in (s - 2)..0, σ₁ x) = 0 := by
      have hle : s - 2 ≤ 0 := by linarith [hs.2]
      rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hcon : Set.EqOn σ₁ (fun _ ↦ 0) (Set.Ioo (s - 2) 0) := fun x hx ↦ by
        have hx0 : ¬ 0 ≤ x := not_le.mpr hx.2
        simp [σ₁, Set.mem_Icc, hx0]
      rw [setIntegral_congr_fun measurableSet_Ioo hcon]; simp
    have hL2 : (∫ x in 0..s, σ₁ x) = s * S₀ := by
      rw [intervalIntegral.integral_of_le hs.1]
      have hcon : Set.EqOn σ₁ (fun _ ↦ S₀) (Set.Ioc 0 s) := fun x hx ↦ by
        simp [σ₁, Set.mem_Icc, hx.1.le, hx.2.trans hs.2]
      rw [setIntegral_congr_fun measurableSet_Ioc hcon, setIntegral_const, Real.volume_real_Ioc,
        sub_zero, max_eq_left hs.1, smul_eq_mul]
    rw [hsplitR, hR1, hR2, hsplitL, hL1, hL2]
    ring
  have hadjOp_eq (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ boxDomain a b) :
      adjointNonlocalIntOp K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0) (cMinus 0) (cPlus 0) 0
        (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y 0 0) x =
        (1 + x 0) * S₀ := by
    have hxins : x = insertCoord 0 (0 : EuclideanSpace ℝ (Fin 0)) (x 0) := by
      ext k; obtain rfl : k = 0 := Fin.eq_zero k; simp
    have hupd (s₁ : ℝ) :
        updateCoord (insertCoord (0 : Fin 1) (0 : EuclideanSpace ℝ (Fin 0)) (x 0)) 0 s₁ =
          insertCoord 0 0 s₁ := by
      ext k; obtain rfl : k = 0 := Fin.eq_zero k; simp
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [boxDomain_def] at hx; simpa [a, b] using hx 0
    calc adjointNonlocalIntOp K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y 0 0) x
        = adjointNonlocalIntOp1D
            (fun s₁ s₂ ↦ K (insertCoord 0 0 s₁) (insertCoord 0 0 s₂))
            (ℓMinus 0) (ℓPlus 0) (fun s₁ ↦ cMinus 0 (insertCoord 0 0 s₁))
            (fun s₁ ↦ cPlus 0 (insertCoord 0 0 s₁))
            (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord 0 0 s₁) 0 0) (x 0) := by
          conv_lhs => rw [hxins]
          rw [adjointNonlocalIntOp_def, adjointNonlocalIntOp1D_def]
          simp [hupd]
      _ = (1 + x 0) * S₀ := hadj1D_eq t 0 hx0
  have hAdjCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b) := by
    intro t _ i j
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    refine ContinuousOn.congr ?_ (fun x hx ↦ hadjOp_eq t hx)
    exact ((continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mul
      continuous_const).continuousOn
  have hadjPD_eq (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ openBoxDomain a b) :
      adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0) (cMinus 0) (cPlus 0) 0
        (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y 0 0) x = S₀ := by
    have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [openBoxDomain_def] at hx; simpa [a, b] using hx 0
    have hev : (fun s ↦ adjointNonlocalIntOp K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0)
        (cMinus 0) (cPlus 0) 0
        (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y 0 0) (updateCoord x 0 s)) =ᶠ[nhds (x 0)]
        fun s ↦ (1 + s) * S₀ := by
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx0) fun s hs ↦ ?_
      have hmem : updateCoord x 0 s ∈ boxDomain a b := by
        rw [boxDomain_def]; intro k; obtain rfl : k = 0 := Fin.eq_zero k
        simpa [a, b, updateCoord_apply_same] using Set.Ioo_subset_Icc_self hs
      have heq := hadjOp_eq t hmem
      simpa [updateCoord_apply_same] using heq
    have hd : HasDerivAt (fun s ↦ (1 + s) * S₀) S₀ (x 0) := by
      simpa using ((hasDerivAt_const (x 0) (1 : ℝ)).add (hasDerivAt_id (x 0))).mul_const S₀
    rw [adjointNonlocalPartDeriv_def, coordDeriv_def]
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hAdjDerivRight : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1) (w : EuclideanSpace ℝ (Fin 0)),
      w ∈ faceBoxDomain a b j →
        ∃ I' : ℝ → ℝ,
          (∀ s ∈ Set.Ioo (a j) (b j), HasDerivWithinAt (adjointNonlocalIntOp1D
            (fun s₁ s₂ ↦ K (insertCoord j w s₁) (insertCoord j w s₂))
            (ℓMinus j) (ℓPlus j) (fun s₁ ↦ cMinus j (insertCoord j w s₁))
            (fun s₁ ↦ cPlus j (insertCoord j w s₁))
            (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord j w s₁) i j))
            (I' s) (Set.Ioi s) s) ∧
          IntervalIntegrable I' volume (a j) (b j) ∧
          (I' =ᵐ[volume.restrict (Set.Ioo (a j) (b j))] fun s ↦
            adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j
              (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j) (insertCoord j w s)) := by
    intro t _ i j w _
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    refine ⟨fun _ ↦ S₀, fun s hs ↦ ?_, intervalIntegrable_const, ?_⟩
    · have hev : adjointNonlocalIntOp1D
          (fun s₁ s₂ ↦ K (insertCoord 0 w s₁) (insertCoord 0 w s₂))
          (ℓMinus 0) (ℓPlus 0) (fun s₁ ↦ cMinus 0 (insertCoord 0 w s₁))
          (fun s₁ ↦ cPlus 0 (insertCoord 0 w s₁))
          (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord 0 w s₁) 0 0) =ᶠ[nhds s]
          fun r ↦ (1 + r) * S₀ := by
        refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (by simpa [a, b] using hs))
          fun r hr ↦ hadj1D_eq t w (Set.Ioo_subset_Icc_self hr)
      have hd : HasDerivAt (fun r ↦ (1 + r) * S₀) S₀ s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).mul_const S₀
      exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      have hopen : insertCoord 0 w s ∈ openBoxDomain a b := by
        rw [openBoxDomain_def]; intro k; obtain rfl : k = 0 := Fin.eq_zero k; simpa using hs
      exact (hadjPD_eq t hopen).symm
  have hPartDerivInt : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin 1),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b) := by
    intro t _ i j
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    have hae : (fun y ↦ adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus 0) (fun _ ↦ ℓPlus 0)
        (cMinus 0) (cPlus 0) 0
        (fun z ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) z 0 0) y) =ᵐ[volume.restrict (boxDomain a b)]
        fun _ ↦ S₀ := by
      have hbox_eq : volume.restrict (boxDomain a b) = volume.restrict (openBoxDomain a b) :=
        Measure.restrict_congr_set (boxDomain_ae_eq_openBoxDomain a b)
      rw [hbox_eq]
      exact ae_restrict_of_forall_mem (isOpen_openBoxDomain a b).measurableSet fun x hx ↦
        hadjPD_eq t hx
    exact (integrableOn_const (C := S₀)
      (hs := (isCompact_boxDomain a b).measure_lt_top.ne)).congr_fun_ae hae.symm
  have hadjDiv_eq (t : ℝ) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ openBoxDomain a b) :
      adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
        (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x = S₀ • EuclideanSpace.single 0 1 := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [adjointNonlocalDiv_apply]
    simp [hadjPD_eq t hx]
  have htrac_eq (t : ℝ) (j : Fin 1) (upper : Bool) (w : EuclideanSpace ℝ (Fin 0)) :
      adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
        cMinus cPlus (outwardFaceNormal j upper)
        (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
        (faceParam a b j upper w) = surfaceTraction t j upper w := by
    obtain rfl : j = 0 := Fin.eq_zero j
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [adjointNonlocalNormalTraction_apply]
    have hmem : faceParam a b 0 upper w ∈ boxDomain a b := by
      rw [boxDomain_def]; intro k; obtain rfl : k = 0 := Fin.eq_zero k
      cases upper <;> simp [a, b, faceParam_def]
    simp only [Fin.sum_univ_one, hadjOp_eq t hmem, surfaceTraction, PiLp.smul_apply, smul_eq_mul,
      he₀_0, mul_one]
    congr 1
    cases upper <;> simp [faceParam_def, a, b]
    norm_num
  have hBulkResCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        ρ p.2 • timeDeriv (timeDeriv u) p.1 p.2 -
          adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
            (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1))) p.2 -
          bodyForce p.1 p.2)
      (Set.Ioo t1 t2 ×ˢ openBoxDomain a b) := by
    refine ContinuousOn.congr (f := fun _ ↦ 0) continuousOn_const fun p hp ↦ ?_
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp [ρ, htd2 p.1 p.2, hadjDiv_eq p.1 hp.2, bodyForce]
  have hTracResCont : ∀ (j : Fin 1) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (faceBoxDomain a b j \ D j upper)) := by
    intro j upper
    refine ContinuousOn.congr (f := fun _ ↦ 0) continuousOn_const fun p _ ↦ ?_
    simp [htrac_eq p.1 j upper p.2]
  have hStat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin 1) (upper : Bool) (w : EuclideanSpace ℝ (Fin 0)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      HasDerivAt (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • (φ t • η₀ x))) 0 0 := by
    intro φ η₀ hφ hφSupp hφSub hη₀ hη₀DerivOut _
    have hd := hasDerivAt_boxHamiltonAction_sep_eq_ibp ht12 hab_le hC hℓM hℓP
      hK hcM hcP hρ huAdm huDiffT hUuu hUu_int hVu hbfCont htracCont huCont hu1Cont hu2Cont
      hu2Diff hσJointCont hAdjCont hAdjDerivRight hPartDerivInt hφ hφSupp hφSub hη₀ hη₀DerivOut
    have hzero : (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin 1,
            ((∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j true)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j true w) - surfaceTraction t j true w,
                  φ t • η₀ (faceParam a b j true w)⟫_ℝ) +
              (∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j false)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j false w) - surfaceTraction t j false w,
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ)))) = 0 := by
      have hbulk0 : ∀ t : ℝ, (∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
            bodyForce t x, φ t • η₀ x⟫_ℝ) = 0 := fun t ↦ by
        rw [Measure.restrict_congr_set (boxDomain_ae_eq_openBoxDomain a b)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hres : ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
            bodyForce t x = 0 := by
          ext i; obtain rfl : i = 0 := Fin.eq_zero i
          simp [ρ, htd2 t x, hadjDiv_eq t hx, bodyForce]
        simp [hres]
      have htrac0 : ∀ t : ℝ, ∀ j : Fin 1, ∀ upper : Bool,
          (∫ w in faceBoxDomain a b j,
            ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
              cMinus cPlus (outwardFaceNormal j upper)
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
              (faceParam a b j upper w) - surfaceTraction t j upper w,
              φ t • η₀ (faceParam a b j upper w)⟫_ℝ) = 0 := fun t j upper ↦ by
        refine setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
        simp [htrac_eq t j upper w]
      simp [hbulk0, htrac0]
    rwa [hzero] at hd
  exact ⟨hu_ne, hC_ne, hS₀_ne, ht12, hab, hC, hℓM, hℓP, hK, hcM, hcP, hρ, hDClosed, hDir,
    huAdm, huDiffT, hUuu, hUu_int, hVu, hbfCont, htracCont, huCont, hu1Cont, hu2Cont, hu2Diff,
    hσJointCont, hAdjCont, hAdjDerivRight, hPartDerivInt, hBulkResCont, hTracResCont, hStat⟩

end VariationalNonvacuity

end Papers.arxiv_2104_05818
