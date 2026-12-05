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

public import Papers.arxiv_2104_05818.PiecewiseAdjointIBP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nonlocal Natural Traction Boundary Conditions and Full Hamilton–Euler–Lagrange Derivation

Derivation of the nonlocal natural traction / essential boundary conditions (`Eq. (30)`) and
simultaneous derivation of both the strong-form nonlocal elastodynamic
governing equation (`Eq. (29)`) and `Eq. (30)` directly from Hamilton's
principle (`Eqs. (27)–(28)`).

## Main declarations

- `eulerLagrange_nonlocal_natural_traction_bc_of_notMem`,
  `eulerLagrange_nonlocal_natural_traction_bc_on_open`,
  `eulerLagrange_nonlocal_natural_traction_bc_on_face_of_notMem`,
  `eulerLagrange_nonlocal_natural_traction_bc`.
- `eulerLagrange_nonlocal_elastodynamics_and_bc_of_hamilton`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: GDE}`
  (`Main.tex:347–380`, Eqs. (27)–(33)) and `\label{sec: Appendix_B}` (`Main.tex:657–710`,
  Eqs. (48)–(54)):
  - `\label{eq: extended_hamiltons_principle1}`–`\label{eq: extended_hamiltons_principle2}`,
    `\label{eq: BCs}`
    (`eulerLagrange_nonlocal_natural_traction_bc`,
    `eulerLagrange_nonlocal_elastodynamics_and_bc_of_hamilton`).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Nonlocal Natural Traction Boundary Conditions (`Eq. (30)`) -/

section NaturalBoundaryConditions

/-- On the open Neumann face `openFaceBoxDomain a b j \ D j upper`, vanishing of the
Euler–Lagrange first variation for variations vanishing on `D` implies `Ĩ_{n̂} · σ = t̄`. -/
theorem eulerLagrange_nonlocal_natural_traction_bc_of_notMem {m : ℕ} {t1 t2 : ℝ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k < b k)
    {C : FourthOrderTensor (Fin (m + 1))}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (D : Fin (m + 1) → Bool → Set (EuclideanSpace ℝ (Fin m)))
    (hDClosed : ∀ j upper, IsClosed (D j upper))
    (hBulk : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x)
    (hTracResCont : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (openFaceBoxDomain a b j \ D j upper)))
    (hstat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ)))) = 0) :
    ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ openFaceBoxDomain a b j → w ∉ D j upper →
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
          (faceParam a b j upper w) = surfaceTraction t j upper w := by
  intro t j₀ upper₀ w ht hwOpen hwD
  have ht12 : t1 ≤ t2 := le_of_lt (lt_trans ht.1 ht.2)
  let U : Set (EuclideanSpace ℝ (Fin m)) := openFaceBoxDomain a b j₀ \ D j₀ upper₀
  have hUOpen : IsOpen U := (isOpen_openFaceBoxDomain a b j₀).sdiff (hDClosed j₀ upper₀)
  let Rface : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun τ v ↦
    adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
      cMinus cPlus (outwardFaceNormal j₀ upper₀)
      (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
        (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
      (faceParam a b j₀ upper₀ v) - surfaceTraction τ j₀ upper₀ v
  suffices hzero : Rface t w = 0 from sub_eq_zero.mp hzero
  ext i₀
  refine duBoisReymond_scalar_of_open hUOpen
    ((PiLp.continuous_apply 2 _ i₀).comp_continuousOn
      ((hTracResCont j₀ upper₀).comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ Set.mk_mem_prod ht hv)) (fun ψ hψ hψSupp hψSub ↦ ?_) w ⟨hwOpen, hwD⟩
  let η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦
    (faceCutoff (a j₀) (b j₀) upper₀ (x j₀) * ψ (removeCoord j₀ x)) •
      EuclideanSpace.single i₀ (1 : ℝ)
  have hη₀Smooth : ContDiff ℝ (⊤ : ℕ∞) η₀ := by
    have hx_j₀ : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x j₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j₀).contDiff
    have hcut : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          faceCutoff (a j₀) (b j₀) upper₀ (x j₀)) :=
      (contDiff_faceCutoff (a j₀) (b j₀) upper₀).comp hx_j₀
    have hrem : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ψ (removeCoord j₀ x)) :=
      hψ.comp (contDiff_removeCoord j₀)
    exact (hcut.mul hrem).smul contDiff_const
  have hη₀DerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0 := fun i j x hxj ↦ by
    rw [coordDeriv_def]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hfn : (fun s : ℝ ↦ η₀ (updateCoord x j s) i) =
          fun s : ℝ ↦ faceCutoff (a j) (b j) upper₀ s *
            (ψ (removeCoord j x) * (EuclideanSpace.single i₀ (1 : ℝ) :
              EuclideanSpace ℝ (Fin (m + 1))) i) := funext fun s ↦ by
        simp only [η₀, PiLp.smul_apply, smul_eq_mul, updateCoord_apply_same,
          removeCoord_updateCoord_same]
        ring
      rw [hfn, deriv_mul_const_field,
        deriv_faceCutoff_eq_zero_of_notMem_Ioo (hab j) upper₀ hxj, zero_mul]
    · have hnotFace : removeCoord j₀ x ∉ openFaceBoxDomain a b j₀ :=
        removeCoord_notMem_openFaceBoxDomain_of_ne a b hjj₀ hxj
      have hnotSupp : removeCoord j₀ x ∉ tsupport ψ := fun h ↦ hnotFace (hψSub h).1
      have hopen_pre :
          (fun s : ℝ ↦ removeCoord j₀ (updateCoord x j s)) ⁻¹' (tsupport ψ)ᶜ ∈ nhds (x j) := by
        refine ((contDiff_removeCoord j₀).continuous.comp
          (continuous_updateCoord x j)).continuousAt.preimage_mem_nhds ?_
        refine (isClosed_tsupport ψ).isOpen_compl.mem_nhds ?_
        simpa [updateCoord_self] using hnotSupp
      have hev : (fun s : ℝ ↦ η₀ (updateCoord x j s) i) =ᶠ[nhds (x j)] fun _ ↦ 0 := by
        refine Filter.mem_of_superset hopen_pre fun s (hs : removeCoord j₀ (updateCoord x j s) ∉
            tsupport ψ) ↦ ?_
        have hψ0 : ψ (removeCoord j₀ (updateCoord x j s)) = 0 :=
          image_eq_zero_of_notMem_tsupport hs
        simp [η₀, hψ0]
      exact ((hasDerivAt_const (x j) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hη₀_other : ∀ (j : Fin (m + 1)) (upper : Bool) (v : EuclideanSpace ℝ (Fin m)),
      (j ≠ j₀ ∨ upper ≠ upper₀) → η₀ (faceParam a b j upper v) = 0 := fun j upper v hne ↦ by
    rcases hne with hjj₀ | huu₀
    · have hxj : (faceParam a b j upper v) j ∉ Set.Ioo (a j) (b j) := by
        simp only [faceParam_def, insertCoord_apply_same]
        cases upper
        · exact fun h ↦ lt_irrefl (a j) h.1
        · exact fun h ↦ lt_irrefl (b j) h.2
      have hnotFace : removeCoord j₀ (faceParam a b j upper v) ∉ openFaceBoxDomain a b j₀ :=
        removeCoord_notMem_openFaceBoxDomain_of_ne a b hjj₀ hxj
      have hψ0 : ψ (removeCoord j₀ (faceParam a b j upper v)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnotFace (hψSub h).1
      simp [η₀, hψ0]
    · by_cases hjj₀ : j = j₀
      · subst hjj₀
        have heq : (faceParam a b j upper v) j =
            if upper₀ then a j else b j := by
          simp only [faceParam_def, insertCoord_apply_same]
          cases upper <;> cases upper₀ <;> simp_all
        simp only [η₀, heq, faceCutoff_eq_opposite (hab j) upper₀, zero_mul, zero_smul]
      · have hxj : (faceParam a b j upper v) j ∉ Set.Ioo (a j) (b j) := by
          simp only [faceParam_def, insertCoord_apply_same]
          cases upper
          · exact fun h ↦ lt_irrefl (a j) h.1
          · exact fun h ↦ lt_irrefl (b j) h.2
        have hnotFace : removeCoord j₀ (faceParam a b j upper v) ∉ openFaceBoxDomain a b j₀ :=
          removeCoord_notMem_openFaceBoxDomain_of_ne a b hjj₀ hxj
        have hψ0 : ψ (removeCoord j₀ (faceParam a b j upper v)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hnotFace (hψSub h).1
        simp [η₀, hψ0]
  have hη₀_target : ∀ v : EuclideanSpace ℝ (Fin m),
      η₀ (faceParam a b j₀ upper₀ v) = ψ v • EuclideanSpace.single i₀ (1 : ℝ) := fun v ↦ by
    simp only [η₀, faceParam_def, insertCoord_apply_same, removeCoord_insertCoord]
    rw [faceCutoff_eq_target (hab j₀) upper₀, one_mul]
  have hη₀Dir : ∀ (j : Fin (m + 1)) (upper : Bool) (v : EuclideanSpace ℝ (Fin m)),
      v ∈ D j upper → η₀ (faceParam a b j upper v) = 0 := fun j upper v hvD ↦ by
    by_cases hj : j = j₀
    · subst hj
      by_cases hu : upper = upper₀
      · subst hu
        rw [hη₀_target]
        have hnot : v ∉ tsupport ψ := fun h ↦ (hψSub h).2 hvD
        simp [image_eq_zero_of_notMem_tsupport hnot]
      · exact hη₀_other j upper v (Or.inr hu)
    · exact hη₀_other j upper v (Or.inl hj)
  let f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun τ v ↦ Rface τ v i₀ * ψ v
  have hf_zero_out : ∀ τ v, v ∉ tsupport ψ → f τ v = 0 := fun τ v hv ↦ by
    have hψv : ψ v = 0 := image_eq_zero_of_notMem_tsupport hv
    simp [f, hψv]
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.Ioo t1 t2 ×ˢ Set.univ) := by
    intro p hp
    by_cases hv : p.2 ∈ U
    · have hmem : p ∈ Set.Ioo t1 t2 ×ˢ U := ⟨hp.1, hv⟩
      have hopen : IsOpen (Set.Ioo t1 t2 ×ˢ U) := isOpen_Ioo.prod hUOpen
      have hc : ContinuousOn (Function.uncurry f) (Set.Ioo t1 t2 ×ˢ U) :=
        ((PiLp.continuous_apply 2 _ i₀).comp_continuousOn (hTracResCont j₀ upper₀)).mul
          (hψ.continuous.comp continuous_snd).continuousOn
      exact (hc.continuousAt (hopen.mem_nhds hmem)).continuousWithinAt
    · have hnot : p.2 ∉ tsupport ψ := fun h ↦ hv (hψSub h)
      have hnhds : Set.univ ×ˢ (tsupport ψ)ᶜ ∈ nhds p := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
      have hev : Function.uncurry f =ᶠ[nhds p] 0 :=
        Filter.mem_of_superset hnhds fun q hq ↦ hf_zero_out q.1 q.2 hq.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hgCont_univ : ContinuousOn (fun τ ↦ ∫ v, f τ v) (Set.Ioo t1 t2) :=
    continuousOn_integral_of_compact_support hψSupp.isCompact hf_cont
      fun τ v _ hv ↦ hf_zero_out τ v hv
  have hsubU : U ⊆ openFaceBoxDomain a b j₀ := Set.sdiff_subset
  have hsubFace : openFaceBoxDomain a b j₀ ⊆ faceBoxDomain a b j₀ := fun v hv ↦ by
    rw [openFaceBoxDomain_def] at hv
    rw [faceBoxDomain_def]
    exact fun r ↦ Set.Ioo_subset_Icc_self (hv r)
  have heq_U : ∀ τ : ℝ, (∫ v in U, f τ v) = ∫ v, f τ v := fun τ ↦
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦
      hf_zero_out τ v fun h ↦ hv (hψSub h)
  have heq_face : ∀ τ : ℝ, (∫ v in faceBoxDomain a b j₀, f τ v) = ∫ v, f τ v := fun τ ↦
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦
      hf_zero_out τ v fun h ↦ hv (hsubFace (hsubU (hψSub h)))
  refine duBoisReymond_real_of_open isOpen_Ioo
    (hgCont_univ.congr fun τ _ ↦ heq_U τ) (fun φ hφ hφSupp hφSub ↦ ?_) t ht
  have hstat_app := hstat φ η₀ hφ hφSupp hφSub hη₀Smooth hη₀DerivOut hη₀Dir
  have hpt_eq : ∀ τ ∈ Set.uIcc t1 t2,
      ((∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) τ x -
            adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ))) x -
            bodyForce τ x, φ τ • η₀ x⟫_ℝ) +
        ∑ j : Fin (m + 1),
          ((∫ v in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                cMinus cPlus (outwardFaceNormal j true)
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                (faceParam a b j true v) - surfaceTraction τ j true v,
                φ τ • η₀ (faceParam a b j true v)⟫_ℝ) +
            (∫ v in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                cMinus cPlus (outwardFaceNormal j false)
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                (faceParam a b j false v) - surfaceTraction τ j false v,
                φ τ • η₀ (faceParam a b j false v)⟫_ℝ))) =
      (∫ v in U, f τ v) * φ τ := fun τ _ ↦ by
    by_cases hτ : τ ∈ Set.Ioo t1 t2
    · have hbulk0 : (∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) τ x -
            adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ))) x -
            bodyForce τ x, φ τ • η₀ x⟫_ℝ) = 0 := by
        rw [setIntegral_boxDomain_eq_openBoxDomain]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hb := hBulk τ x hτ hx
        have hzero : ρ x • timeDeriv (timeDeriv u) τ x -
            adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ))) x - bodyForce τ x = 0 := by
          rw [← hb]; abel
        simp [hzero]
      have hterm : ∀ j : Fin (m + 1),
          ((∫ v in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                cMinus cPlus (outwardFaceNormal j true)
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                (faceParam a b j true v) - surfaceTraction τ j true v,
                φ τ • η₀ (faceParam a b j true v)⟫_ℝ) +
            (∫ v in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                cMinus cPlus (outwardFaceNormal j false)
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                (faceParam a b j false v) - surfaceTraction τ j false v,
                φ τ • η₀ (faceParam a b j false v)⟫_ℝ)) =
          if j = j₀ then (∫ v in U, f τ v) * φ τ else 0 := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj
          have hsingle :
              (∫ v in faceBoxDomain a b j,
                ⟪Rface τ v, φ τ • η₀ (faceParam a b j upper₀ v)⟫_ℝ) =
              (∫ v in U, f τ v) * φ τ := by
            have hpt_f : (fun v ↦ ⟪Rface τ v, φ τ • η₀ (faceParam a b j upper₀ v)⟫_ℝ) =
                fun v ↦ φ τ * f τ v := funext fun v ↦ by
              rw [hη₀_target v, real_inner_smul_right, real_inner_smul_right,
                EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
              dsimp only [f]
              ring
            rw [hpt_f, MeasureTheory.integral_const_mul, heq_face τ, heq_U τ, mul_comm]
          cases upper₀
          · dsimp only [Rface] at hsingle
            have hoth : (∫ v in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j true)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                  (faceParam a b j true v) - surfaceTraction τ j true v,
                  φ τ • η₀ (faceParam a b j true v)⟫_ℝ) = 0 := by
              simp [hη₀_other j true _ (Or.inr Bool.noConfusion)]
            rw [hoth, zero_add, hsingle]; simp
          · dsimp only [Rface] at hsingle
            have hoth : (∫ v in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j false)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
                  (faceParam a b j false v) - surfaceTraction τ j false v,
                  φ τ • η₀ (faceParam a b j false v)⟫_ℝ) = 0 := by
              simp [hη₀_other j false _ (Or.inr Bool.noConfusion)]
            rw [hoth, add_zero, hsingle]; simp
        · simp [hj, hη₀_other j true _ (Or.inl hj), hη₀_other j false _ (Or.inl hj)]
      rw [hbulk0, zero_add, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
      simp
    · have hφ0 : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hτ (hφSub h)
      simp [hφ0]
  rw [intervalIntegral.integral_congr hpt_eq, intervalIntegral.integral_of_le ht12] at hstat_app
  have heq_Ioo : (∫ τ in Set.Ioc t1 t2, (∫ v in U, f τ v) * φ τ) =
      ∫ τ in Set.Ioo t1 t2, (∫ v in U, f τ v) * φ τ := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ioc Set.Ioo_subset_Ioc_self fun τ hτ ↦ ?_
    have hφ0 : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hτ.2 (hφSub h)
    rw [hφ0, mul_zero]
  rw [← heq_Ioo]
  exact hstat_app

/-- Face-level nonlocal natural traction / essential boundary conditions (`Eq. (30)`) on the
open faces `openFaceBoxDomain a b j`. -/
theorem eulerLagrange_nonlocal_natural_traction_bc_on_open {m : ℕ} {t1 t2 : ℝ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k < b k)
    {C : FourthOrderTensor (Fin (m + 1))}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (D : Fin (m + 1) → Bool → Set (EuclideanSpace ℝ (Fin m)))
    (hDClosed : ∀ j upper, IsClosed (D j upper))
    (uBar : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (hDir : ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ D j upper → u t (faceParam a b j upper w) = uBar t j upper w)
    (hBulk : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x)
    (hTracResCont : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (openFaceBoxDomain a b j \ D j upper)))
    (hstat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ)))) = 0) :
    ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ openFaceBoxDomain a b j →
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
          (faceParam a b j upper w) = surfaceTraction t j upper w ∨
        u t (faceParam a b j upper w) = uBar t j upper w := by
  intro t j upper w ht hwOpen
  by_cases hwD : w ∈ D j upper
  · exact Or.inr (hDir t j upper w ht hwD)
  · exact Or.inl (eulerLagrange_nonlocal_natural_traction_bc_of_notMem hab D hDClosed hBulk
      hTracResCont hstat t j upper w ht hwOpen hwD)

private lemma mem_closure_openFaceBoxDomain {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hab : ∀ k, a k < b k) (j : Fin (m + 1)) {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ faceBoxDomain a b j) :
    w ∈ closure (openFaceBoxDomain a b j) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mid : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun r : Fin m ↦ (a (j.succAbove r) + b (j.succAbove r)) / 2
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖mid - w‖ + 1)))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w' : EuclideanSpace ℝ (Fin m) := (1 - δ) • w + δ • mid
  refine ⟨w', ?_, ?_⟩
  · rw [openFaceBoxDomain_def]
    rw [faceBoxDomain_def] at hw
    intro r
    have hwr := hw r
    have hlt := hab (j.succAbove r)
    have hmid : a (j.succAbove r) < mid r ∧ mid r < b (j.succAbove r) := by
      simp only [mid]
      constructor <;> linarith
    have hw'r : w' r = (1 - δ) * w r + δ * mid r := by
      simp [w', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hw'r]
    constructor <;> nlinarith [hwr.1, hwr.2, hmid.1, hmid.2]
  · have hdist : dist w w' = δ * ‖mid - w‖ := by
      have heq : w - w' = -(δ • (mid - w)) := by
        ext r
        simp only [w', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]
        ring
      rw [dist_eq_norm, heq, norm_neg, norm_smul, Real.norm_of_nonneg hδpos.le]
    rw [hdist]
    have hle1 : δ ≤ ε / (2 * (‖mid - w‖ + 1)) := min_le_right _ _
    have hpos_den : 0 < ‖mid - w‖ + 1 := by positivity
    calc δ * ‖mid - w‖ ≤ (ε / (2 * (‖mid - w‖ + 1))) * ‖mid - w‖ := by gcongr
      _ ≤ (ε / (2 * (‖mid - w‖ + 1))) * (‖mid - w‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hpos_den.ne']
      _ < ε := half_lt_self hε

/-- On the closed Neumann face `faceBoxDomain a b j \ D j upper`, continuity of the traction
residual up to `∂Ω` and density of `openFaceBoxDomain a b j \ D j upper` extend the natural
traction condition `Ĩ_{n̂} · σ = t̄` to every point `(j, upper, w)` outside `D j upper`. -/
theorem eulerLagrange_nonlocal_natural_traction_bc_on_face_of_notMem {m : ℕ} {t1 t2 : ℝ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k < b k)
    {C : FourthOrderTensor (Fin (m + 1))}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (D : Fin (m + 1) → Bool → Set (EuclideanSpace ℝ (Fin m)))
    (hDClosed : ∀ j upper, IsClosed (D j upper))
    (hBulk : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x)
    (hTracResCont : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (faceBoxDomain a b j \ D j upper)))
    (hstat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ)))) = 0) :
    ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ faceBoxDomain a b j → w ∉ D j upper →
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
          (faceParam a b j upper w) = surfaceTraction t j upper w := by
  have hsubFace : ∀ (j : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin m)),
      v ∈ openFaceBoxDomain a b j → v ∈ faceBoxDomain a b j := fun j v hv ↦ by
    rw [openFaceBoxDomain_def] at hv
    rw [faceBoxDomain_def]
    exact fun r ↦ Set.Ioo_subset_Icc_self (hv r)
  have hOpenBC := eulerLagrange_nonlocal_natural_traction_bc_of_notMem hab D hDClosed hBulk
    (fun j upper ↦ (hTracResCont j upper).mono (Set.prod_mono_right fun v hv ↦
      ⟨hsubFace j v hv.1, hv.2⟩))
    hstat
  intro t j upper w ht hwFace hwD
  let Rface : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun v ↦
    adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
      cMinus cPlus (outwardFaceNormal j upper)
      (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
        (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
      (faceParam a b j upper v) - surfaceTraction t j upper v
  let s : Set (EuclideanSpace ℝ (Fin m)) := openFaceBoxDomain a b j \ D j upper
  let tset : Set (EuclideanSpace ℝ (Fin m)) := faceBoxDomain a b j \ D j upper
  have hst : s ⊆ tset := fun v hv ↦ ⟨hsubFace j v hv.1, hv.2⟩
  have hRcont : ContinuousOn Rface tset :=
    (hTracResCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
      fun v hv ↦ Set.mk_mem_prod ht hv
  have hw_cl : w ∈ closure s := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hDc : (D j upper)ᶜ ∈ nhds w := (hDClosed j upper).isOpen_compl.mem_nhds hwD
    rcases Metric.nhds_basis_ball.mem_iff.mp hDc with ⟨δ, hδpos, hδsub⟩
    have hmin_pos : 0 < min ε δ := lt_min hε hδpos
    have hw_cl0 := mem_closure_openFaceBoxDomain hab j hwFace
    rcases Metric.mem_closure_iff.mp hw_cl0 (min ε δ) hmin_pos with ⟨v, hvOpen, hvDist⟩
    have hvBall : v ∈ Metric.ball w δ := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_lt_of_le hvDist (min_le_right _ _)
    exact ⟨v, ⟨hvOpen, hδsub hvBall⟩, lt_of_lt_of_le hvDist (min_le_left _ _)⟩
  have hContS : ContinuousWithinAt Rface s w := (hRcont w ⟨hwFace, hwD⟩).mono hst
  have hZeroS : Filter.Tendsto Rface (nhdsWithin w s) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv ↦
      (sub_eq_zero.mpr (hOpenBC t j upper v ht hv.1 hv.2)).symm)
  have : Filter.NeBot (nhdsWithin w s) := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
  exact sub_eq_zero.mp (tendsto_nhds_unique hContS hZeroS)

/-- Full closed-boundary nonlocal natural traction / essential boundary conditions (`Eq. (30)`)
at every point `(j, upper, w)` with `w ∈ faceBoxDomain a b j`. -/
theorem eulerLagrange_nonlocal_natural_traction_bc {m : ℕ} {t1 t2 : ℝ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k < b k)
    {C : FourthOrderTensor (Fin (m + 1))}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (D : Fin (m + 1) → Bool → Set (EuclideanSpace ℝ (Fin m)))
    (hDClosed : ∀ j upper, IsClosed (D j upper))
    (uBar : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (hDir : ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ D j upper → u t (faceParam a b j upper w) = uBar t j upper w)
    (hBulk : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x)
    (hTracResCont : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (faceBoxDomain a b j \ D j upper)))
    (hstat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ)))) = 0) :
    ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ faceBoxDomain a b j →
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
          (faceParam a b j upper w) = surfaceTraction t j upper w ∨
        u t (faceParam a b j upper w) = uBar t j upper w := by
  intro t j upper w ht hwFace
  by_cases hwD : w ∈ D j upper
  · exact Or.inr (hDir t j upper w ht hwD)
  · exact Or.inl (eulerLagrange_nonlocal_natural_traction_bc_on_face_of_notMem hab D hDClosed hBulk
      hTracResCont hstat t j upper w ht hwFace hwD)

end NaturalBoundaryConditions

/-! ### Section 2: Simultaneous Derivation of Bulk PDE (`Eq. (29)`) and Natural BCs (`Eq. (30)`)
from Hamilton's Principle -/

section HamiltonFullDerivation

private lemma isAdmissibleNonlocalDisp_of_contDiff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous (Function.uncurry K))
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 1 v) :
    IsAdmissibleNonlocalDisp K lMinus lPlus v := by
  have hv_diff : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hins : ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      ContDiff ℝ 1 (fun s : ℝ ↦ updateCoord x j s) := fun x j ↦ by
    have heq : (fun s : ℝ ↦ updateCoord x j s) =
        fun s : ℝ ↦ updateCoord x j 0 + s • EuclideanSpace.single j (1 : ℝ) := by
      ext s k
      by_cases hk : k = j
      · subst hk; simp [updateCoord_apply_same]
      · simp [hk, PiLp.add_apply, PiLp.smul_apply]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  refine isAdmissibleNonlocalDisp_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i j x
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (hv_diff _)).comp _
      ((hins x j).differentiable one_ne_zero (x j))
  · intro i j x
    have hvi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ v y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv
    have hcoord : Continuous (coordDeriv j (fun y ↦ v y i)) := by
      rw [show coordDeriv j (fun y ↦ v y i) =
          fun y ↦ fderiv ℝ (fun z ↦ v z i) y (EuclideanSpace.single j (1 : ℝ)) from
        funext fun y ↦ coordDeriv_eq_fderiv j ((hvi.differentiable one_ne_zero) y)]
      exact (hvi.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont : Continuous (fun s : ℝ ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s)) :=
      (hK.comp (continuous_const.prodMk (hins x j).continuous)).mul
        (hcoord.comp (hins x j).continuous)
    exact hcont.intervalIntegrable _ _
  · intro i j x
    have hvi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ v y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv
    have hcoord : Continuous (coordDeriv j (fun y ↦ v y i)) := by
      rw [show coordDeriv j (fun y ↦ v y i) =
          fun y ↦ fderiv ℝ (fun z ↦ v z i) y (EuclideanSpace.single j (1 : ℝ)) from
        funext fun y ↦ coordDeriv_eq_fderiv j ((hvi.differentiable one_ne_zero) y)]
      exact (hvi.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont : Continuous (fun s : ℝ ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s)) :=
      (hK.comp (continuous_const.prodMk (hins x j).continuous)).mul
        (hcoord.comp (hins x j).continuous)
    exact hcont.intervalIntegrable _ _

private lemma nonlocalStrain_zero_disp {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (fun _ ↦ 0) x = 0 := by
  ext i j
  rw [nonlocalStrain_apply]
  have hp : ∀ k : Fin d, nonlocalPartDeriv K (lMinus k) (lPlus k) (cMinus k) (cPlus k) k
      (fun _ ↦ (0 : ℝ)) x = 0 := fun k ↦ by
    rw [nonlocalPartDeriv_def]
    have hcd : ∀ y, coordDeriv k (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) y = 0 := fun y ↦ by
      rw [coordDeriv_def]; simp
    simp [hcd]
  simp [hp]

private lemma nonlocalStrain_smul_const {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous (Function.uncurry K))
    {η₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hη₀ : ContDiff ℝ 1 η₀)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (fun y ↦ c • η₀ y) x =
      c • nonlocalStrain K lMinus lPlus cMinus cPlus η₀ x := by
  have h0 : IsAdmissibleNonlocalDisp K lMinus lPlus (fun _ ↦ 0) :=
    isAdmissibleNonlocalDisp_of_contDiff hK contDiff_const
  have hη : IsAdmissibleNonlocalDisp K lMinus lPlus η₀ :=
    isAdmissibleNonlocalDisp_of_contDiff hK hη₀
  have h := nonlocalStrain_add_smul (cMinus := cMinus) (cPlus := cPlus) h0 hη c x
  simpa [nonlocalStrain_zero_disp] using h

private lemma continuous_nonlocalStrain_of_contDiff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓMinus ℓPlus : Fin d → ℝ}
    {cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    {η₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hη₀ : ContDiff ℝ 1 η₀) :
    Continuous (nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η₀) := by
  refine continuous_matrix fun i j ↦ ?_
  have hsum : (fun x ↦ nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
      cMinus cPlus η₀ x i j) = fun x ↦
      (1 / 2 : ℝ) * (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
          (cMinus j) (cPlus j) j (fun y ↦ η₀ y i) x +
        nonlocalPartDeriv K (fun _ ↦ ℓMinus i) (fun _ ↦ ℓPlus i)
          (cMinus i) (cPlus i) i (fun y ↦ η₀ y j) x) :=
    funext fun x ↦ nonlocalStrain_apply K _ _ cMinus cPlus η₀ x i j
  rw [hsum]
  exact continuous_const.mul
    ((continuous_nonlocalPartDeriv hK (hcM j) (hcP j) j
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη₀)).add
      (continuous_nonlocalPartDeriv hK (hcM i) (hcP i) i
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hη₀)))

/-- Helper discharging the separable-variation Hamilton's action Gateaux derivative
`hasDerivAt_boxHamiltonAction_eq_ibp_of_hasDerivRight` from `ContDiff` test functions
`φ(t) • η₀(x)`. -/
theorem hasDerivAt_boxHamiltonAction_sep_eq_ibp {m : ℕ} {t1 t2 : ℝ}
    (ht12 : t1 ≤ t2) {a b : Fin (m + 1) → ℝ} (hab_le : ∀ k, a k ≤ b k)
    {C : FourthOrderTensor (Fin (m + 1))} (hC : IsHookeTensor C)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hρ : ContinuousOn ρ (boxDomain a b))
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (huAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t))
    (huDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hUuu : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2))
    (hUu_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b))
    (hVu : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2))
    (hbfCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (htracCont : ∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j))
    (huCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t)
    (hσJointCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hAdjCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hAdjDerivRight : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)) (w : EuclideanSpace ℝ (Fin m)),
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
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j) (insertCoord j w s)))
    (hPartDerivInt : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    {φ : ℝ → ℝ} {η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hφSupp : HasCompactSupport φ)
      (hφSub : tsupport φ ⊆ Set.Ioo t1 t2)
    (hη₀ : ContDiff ℝ (⊤ : ℕ∞) η₀)
    (hη₀DerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • (φ t • η₀ x)))
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
                  φ t • η₀ (faceParam a b j false w)⟫_ℝ))))
      0 := by
  have hcompBox := isCompact_boxDomain a b
  have hcompFace := isCompact_faceBoxDomain a b
  let η : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t x ↦ φ t • η₀ x
  have hη₀_1 : ContDiff ℝ 1 η₀ := hη₀.of_le (by exact_mod_cast le_top)
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by exact_mod_cast WithTop.top_ne_zero)
  have hφ'_cont : Continuous (deriv φ) := by
    rw [show deriv φ = fun t ↦ fderiv ℝ φ t 1 from funext fun t ↦ (hφ_diff t).hasDerivAt.deriv]
    exact (hφ.continuous_fderiv (by exact_mod_cast WithTop.top_ne_zero)).clm_apply
      continuous_const
  have hηAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (η t) := fun t _ ↦
    isAdmissibleNonlocalDisp_of_contDiff hK ((contDiff_const (c := φ t)).smul hη₀_1)
  have hηDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ η τ x) t := fun t _ x ↦
    (hφ_diff t).smul_const (η₀ x)
  have hstrainη₀_cont : Continuous (nonlocalStrain K (fun j _ ↦ ℓMinus j)
      (fun j _ ↦ ℓPlus j) cMinus cPlus η₀) :=
    continuous_nonlocalStrain_of_contDiff hK hcM hcP hη₀_1
  have hUη_joint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
        cMinus cPlus (η p.1) p.2) := by
    have hpt : (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (η p.1) p.2) =
        fun p ↦ (φ p.1) ^ 2 * nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ p.2 := funext fun p ↦ by
      rw [nonlocalEnergyDensity_def, nonlocalEnergyDensity_def, hookeStoredEnergy_def,
        hookeStoredEnergy_def, nonlocalStrain_smul_const hK hη₀_1 (φ p.1) p.2,
        applyMatrix_smul_right, Matrix.frobenius_real_inner_eq_sum_mul,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Matrix.smul_apply, smul_eq_mul,
        show ∀ a b c : ℝ, (c * a) * (c * b) = c ^ 2 * (a * b) from fun _ _ _ ↦ by ring,
        ← Finset.mul_sum]
      ring
    rw [hpt]
    have hUη₀ : Continuous (fun x ↦ nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j)
        (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ x) := by
      rw [show (fun x ↦ nonlocalEnergyDensity C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus η₀ x) =
          fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            applyMatrix C (nonlocalStrain K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ x) i j *
            nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ x i j
          from funext fun x ↦ by
        rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def,
          Matrix.frobenius_real_inner_eq_sum_mul]]
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      refine Continuous.mul ?_ (hstrainη₀_cont.matrix_elem i j)
      rw [show (fun x ↦ applyMatrix C (nonlocalStrain K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ x) i j) =
          fun x ↦ ∑ a, ∑ b, C i j a b * nonlocalStrain K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ x a b from funext fun x ↦ by
        rw [applyMatrix_apply]]
      exact continuous_finsetSum Finset.univ fun a _ ↦
        continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul
          (hstrainη₀_cont.matrix_elem a b)
    exact ((hφ_cont.pow 2).comp continuous_fst).mul (hUη₀.comp continuous_snd)
  have hUηη : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K (fun j _ ↦ ℓMinus j)
      (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (η t)) (Set.Icc t1 t2) := by
    simp_rw [nonlocalTotalEnergy_def]
    exact continuousOn_setIntegral_of_isCompact_box hcompBox ht12 hUη_joint.continuousOn
  have hUη_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (η t)) (boxDomain a b) :=
    fun t _ ↦ (hUη_joint.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact hcompBox
  have hηCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b) :=
    ((hφ_cont.comp continuous_fst).smul (hη₀.continuous.comp continuous_snd)).continuousOn
  have hVη : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (η t))
      (Set.Icc t1 t2) := by
    simp_rw [boxExternalWork_def]
    have hb : ContinuousOn (fun t ↦ ∫ x in boxDomain a b, ⟪bodyForce t x, η t x⟫_ℝ)
        (Set.Icc t1 t2) :=
      continuousOn_setIntegral_of_isCompact_box hcompBox ht12 (hbfCont.inner hηCont)
    have hf : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
        (fun t ↦ ∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ) (Set.Icc t1 t2) :=
      fun j upper ↦ continuousOn_setIntegral_of_isCompact_box (hcompFace j) ht12
        ((htracCont j upper).inner (((hφ_cont.comp continuous_fst).smul
          (hη₀.continuous.comp ((continuous_faceParam a b j upper).comp
            continuous_snd))).continuousOn))
    exact hb.add (continuousOn_finsetSum Finset.univ fun j _ ↦
      (hf j true).add (hf j false))
  have htdη : ∀ τ x, timeDeriv η τ x = deriv φ τ • η₀ x := fun τ x ↦ by
    rw [timeDeriv_def]
    exact ((hφ_diff τ).hasDerivAt.smul_const (η₀ x)).deriv
  have hη1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      timeDeriv η p.1 p.2) (Set.Icc t1 t2 ×ˢ boxDomain a b) := by
    simp_rw [htdη]
    exact ((hφ'_cont.comp continuous_fst).smul (hη₀.continuous.comp continuous_snd)).continuousOn
  have hη1Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ η τ x) (timeDeriv η t x) t := fun x _ t _ ↦ by
    rw [htdη]
    exact (hφ_diff t).hasDerivAt.smul_const (η₀ x)
  have hη_t1 : ∀ x ∈ boxDomain a b, η t1 x = 0 := fun x _ ↦ by
    have ht1_not : t1 ∉ tsupport φ := fun h ↦ lt_irrefl t1 (hφSub h).1
    simp [η, image_eq_zero_of_notMem_tsupport ht1_not]
  have hη_t2 : ∀ x ∈ boxDomain a b, η t2 x = 0 := fun x _ ↦ by
    have ht2_not : t2 ∉ tsupport φ := fun h ↦ lt_irrefl t2 (hφSub h).2
    simp [η, image_eq_zero_of_notMem_tsupport ht2_not]
  have hσCont : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (nonlocalStress C K (fun j _ ↦ ℓMinus j)
      (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b) := fun t ht ↦
    hσJointCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ Set.mk_mem_prod ht hx
  have hηSmoothX : ∀ t ∈ Set.Icc t1 t2, ContDiff ℝ 1 (η t) := fun t _ ↦
    (contDiff_const (c := φ t)).smul hη₀_1
  have hηDerivOut : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1))
      (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η t y i) x = 0 := fun t _ i j x hx ↦ by
    have hfn : (fun s ↦ (φ t • η₀ (updateCoord x j s)) i) =
        fun s ↦ φ t * η₀ (updateCoord x j s) i := funext fun s ↦ by
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [coordDeriv_def, hfn, deriv_const_mul_field]
    have h0 := hη₀DerivOut i j x hx
    rw [coordDeriv_def] at h0
    rw [h0, mul_zero]
  have hStressVarCont : ContinuousOn (fun t ↦ ∫ x in boxDomain a b,
      ⟪nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x,
        nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (η t) x⟫_ℝ) (Set.Icc t1 t2) := by
    refine continuousOn_setIntegral_of_isCompact_box hcompBox ht12 ?_
    have hpt : (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ⟪nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2,
          nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (η p.1) p.2⟫_ℝ) =
        fun p ↦ φ p.1 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (u p.1) p.2 i j *
          nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η₀ p.2 i j :=
      funext fun p ↦ by
        rw [nonlocalStrain_smul_const hK hη₀_1 (φ p.1) p.2,
          Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Matrix.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm _ (φ p.1), ← Finset.mul_sum]
    rw [hpt]
    refine (hφ_cont.comp continuous_fst).continuousOn.mul
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    exact ((continuous_apply_apply i j).comp_continuousOn hσJointCont).mul
      ((hstrainη₀_cont.matrix_elem i j).continuousOn.comp
        continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ Set.mem_univ _)
  exact hasDerivAt_boxHamiltonAction_eq_ibp_of_hasDerivRight ht12 hab_le hC hℓM hℓP
    hK hcM hcP hρ huAdm hηAdm huDiffT hηDiffT hUuu hUηη hUu_int hUη_int hVu hVη hbfCont
    htracCont huCont hηCont hu1Cont hu2Cont hu2Diff hη1Cont hη1Diff hη_t1 hη_t2 hσCont
    hηSmoothX hηDerivOut hAdjCont hAdjDerivRight hPartDerivInt hStressVarCont

/-- Simultaneous derivation of the strong-form nonlocal elastodynamic equation (`Eq. (29)`) and
the closed-boundary natural traction / essential boundary conditions
(`Eq. (30)`) directly from stationary Hamilton's action (`Eqs. (27)–(28)`).
All test-variation regularity, energy, and stress-variation continuity hypotheses of
`hasDerivAt_boxHamiltonAction_eq_ibp_of_hasDerivRight` are discharged internally from smooth
separable variations `η(t, x) = φ(t) • η₀(x)`. -/
theorem eulerLagrange_nonlocal_elastodynamics_and_bc_of_hamilton {m : ℕ} {t1 t2 : ℝ}
    (ht12 : t1 ≤ t2) {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k < b k)
    {C : FourthOrderTensor (Fin (m + 1))} (hC : IsHookeTensor C)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hρ : ContinuousOn ρ (boxDomain a b))
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (D : Fin (m + 1) → Bool → Set (EuclideanSpace ℝ (Fin m)))
    (hDClosed : ∀ j upper, IsClosed (D j upper))
    (uBar : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (hDir : ∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ D j upper → u t (faceParam a b j upper w) = uBar t j upper w)
    (huAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t))
    (huDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hUuu : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2))
    (hUu_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b))
    (hVu : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2))
    (hbfCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (htracCont : ∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j))
    (huCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t)
    (hσJointCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1) p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hAdjCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hAdjDerivRight : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)) (w : EuclideanSpace ℝ (Fin m)),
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
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j) (insertCoord j w s)))
    (hPartDerivInt : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hBulkResCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ρ p.2 • timeDeriv (timeDeriv u) p.1 p.2 -
          adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
            (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1))) p.2 -
          bodyForce p.1 p.2)
      (Set.Ioo t1 t2 ×ˢ openBoxDomain a b))
    (hTracResCont : ∀ (j : Fin (m + 1)) (upper : Bool), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1)))
          (faceParam a b j upper p.2) - surfaceTraction p.1 j upper p.2)
      (Set.Ioo t1 t2 ×ˢ (faceBoxDomain a b j \ D j upper)))
    (hStat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      HasDerivAt (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • (φ t • η₀ x))) 0 0) :
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x) ∧
    (∀ (t : ℝ) (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      t ∈ Set.Ioo t1 t2 → w ∈ faceBoxDomain a b j →
        adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j upper)
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
          (faceParam a b j upper w) = surfaceTraction t j upper w ∨
        u t (faceParam a b j upper w) = uBar t j upper w) := by
  have hab_le : ∀ k, a k ≤ b k := fun k ↦ (hab k).le
  have hres_stat : ∀ (φ : ℝ → ℝ)
      (η₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) η₀ →
      (∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η₀ y i) x = 0) →
      (∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → η₀ (faceParam a b j upper w) = 0) →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • η₀ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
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
    intro φ η₀ hφ hφSupp hφSub hη₀ hη₀DerivOut hη₀Dir
    have hDerivIBP := hasDerivAt_boxHamiltonAction_sep_eq_ibp ht12 hab_le hC hℓM hℓP
      hK hcM hcP hρ huAdm huDiffT hUuu hUu_int hVu hbfCont htracCont huCont hu1Cont hu2Cont
      hu2Diff hσJointCont hAdjCont hAdjDerivRight hPartDerivInt hφ hφSupp hφSub hη₀ hη₀DerivOut
    exact hDerivIBP.unique (hStat φ η₀ hφ hφSupp hφSub hη₀ hη₀DerivOut hη₀Dir)
  have hBulk : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x := by
    refine eulerLagrange_nonlocal_elastodynamics (surfaceTraction := surfaceTraction)
      hBulkResCont fun φ ψ hφ hφSupp hφSub hψ hψSupp hψSub ↦ ?_
    have hψDerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
        x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ ψ y i) x = 0 := fun i j x hxj ↦ by
      have hnotBox : x ∉ openBoxDomain a b := fun h ↦ by
        rw [openBoxDomain_def] at h
        exact hxj (h j)
      have hnotSupp : x ∉ tsupport ψ := fun h ↦ hnotBox (hψSub h)
      have hopen_pre :
          (fun s : ℝ ↦ updateCoord x j s) ⁻¹' (tsupport ψ)ᶜ ∈ nhds (x j) := by
        refine (continuous_updateCoord x j).continuousAt.preimage_mem_nhds ?_
        refine (isClosed_tsupport ψ).isOpen_compl.mem_nhds ?_
        simpa [updateCoord_self] using hnotSupp
      have hev : (fun s : ℝ ↦ ψ (updateCoord x j s) i) =ᶠ[nhds (x j)] fun _ ↦ 0 := by
        refine Filter.mem_of_superset hopen_pre fun s hs ↦ ?_
        have hψ0 : ψ (updateCoord x j s) = 0 := image_eq_zero_of_notMem_tsupport hs
        simp [hψ0]
      rw [coordDeriv_def]
      exact ((hasDerivAt_const (x j) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hψDir : ∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
        w ∈ D j upper → ψ (faceParam a b j upper w) = 0 := fun j upper w _ ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hopen := hψSub hmem
      rw [openBoxDomain_def] at hopen
      have hopenj := hopen j
      simp only [faceParam_def, insertCoord_apply_same] at hopenj
      cases upper
      · exact lt_irrefl (a j) hopenj.1
      · exact lt_irrefl (b j) hopenj.2
    exact hres_stat φ ψ hφ hφSupp hφSub hψ hψDerivOut hψDir
  exact ⟨hBulk, eulerLagrange_nonlocal_natural_traction_bc hab D hDClosed uBar hDir
    hBulk hTracResCont hres_stat⟩

end HamiltonFullDerivation

end Papers.arxiv_2104_05818
