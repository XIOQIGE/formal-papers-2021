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

public import Papers.arxiv_2104_05818.VariationalGoverning

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Multi-Dimensional Box Integration by Parts, Hamilton's Principle, and Euler–Lagrange Equations

Multi-dimensional rectangular box-domain integration by parts (`Eqs. (50)–(54)`), the smooth
bump-function du Bois–Reymond fundamental lemma of the calculus of variations, Hamilton's
principle (`Eqs. (27)–(28)`), and the strong-form nonlocal elastodynamic governing equations and
nonlocal natural traction boundary conditions (`Eqs. (29)–(30)`).

## Main declarations

- `boxDomain`, `openBoxDomain`, `faceBoxDomain`, `openFaceBoxDomain`, `insertCoord`,
  `faceParam`, `outwardFaceNormal`, `zeroOutsideBox`, `boxBoundaryFluxInner`.
- `setIntegral_and_integrableOn_boxDomain_face_interval`,
  `setIntegral_boxDomain_eq_face_interval`,
  `integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp`,
  `integral_boxDomain_inner_stress_nonlocalStrain_eq_neg_div`.
- `duBoisReymond_real_of_open`, `duBoisReymond_scalar_of_open`, `duBoisReymond_vector_of_open`.

Hamilton's action functional, its Gateaux first variation, and the strong-form Euler–Lagrange
governing equation (`Eq. (29)`) are formalized in `Papers.arxiv_2104_05818.EulerLagrange`, and
the natural traction boundary conditions (`Eq. (30)`) in
`Papers.arxiv_2104_05818.BoundaryConditions`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`:
  - `\label{sec: GDE}` (`Main.tex:340–382`, Eqs. (27)–(33)): variational setup and du Bois–Reymond
    fundamental lemma (`duBoisReymond_real_of_open`, `duBoisReymond_scalar_of_open`,
    `duBoisReymond_vector_of_open`).
  - `\label{sec: Appendix_B}` (`Main.tex:660–710`, Eqs. (48)–(54)):
    `\label{eq: stress_step2}`–`\label{eq: final_stress_simplified}`
    (`integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp`, where
    `\bm{I}^{1-\alpha_1}_{\bm{\hat{n}}} \cdot \bm{\sigma}` in Eq. (54) denotes the nonlocal normal
    traction `\bm{\tilde{I}}_{\bm{\hat{n}}} \cdot \bm{\sigma}` of Eq. (30)).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Box Domains, Face Parameterizations, and Multi-Dimensional IBP -/

section BoxDomainGeometry

/-- Closed rectangular box domain `∏ k, [a k, b k]` in `EuclideanSpace ℝ (Fin d)`. -/
def boxDomain {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Set.Icc (a k) (b k)}
theorem boxDomain_def {d : ℕ} (a b : Fin d → ℝ) :
    boxDomain a b = {x | ∀ k, x k ∈ Set.Icc (a k) (b k)} := by rfl

/-- Open rectangular box domain `∏ k, (a k, b k)` in `EuclideanSpace ℝ (Fin d)`. -/
def openBoxDomain {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Set.Ioo (a k) (b k)}
theorem openBoxDomain_def {d : ℕ} (a b : Fin d → ℝ) :
    openBoxDomain a b = {x | ∀ k, x k ∈ Set.Ioo (a k) (b k)} := by rfl

/-- Closed `(m)`-dimensional face rectangle perpendicular to axis `j`. -/
def faceBoxDomain {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ r : Fin m, u r ∈ Set.Icc (a (j.succAbove r)) (b (j.succAbove r))}
theorem faceBoxDomain_def {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    faceBoxDomain a b j =
      {u | ∀ r : Fin m, u r ∈ Set.Icc (a (j.succAbove r)) (b (j.succAbove r))} := by rfl

/-- Open `(m)`-dimensional face rectangle perpendicular to axis `j`. -/
def openFaceBoxDomain {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ r : Fin m, u r ∈ Set.Ioo (a (j.succAbove r)) (b (j.succAbove r))}
theorem openFaceBoxDomain_def {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    openFaceBoxDomain a b j =
      {u | ∀ r : Fin m, u r ∈ Set.Ioo (a (j.succAbove r)) (b (j.succAbove r))} := by rfl

/-- Insert scalar `s` at coordinate `j` of `u : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def insertCoord {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.insertNth j s (WithLp.ofLp u))
theorem insertCoord_def {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    insertCoord j u s = WithLp.toLp 2 (Fin.insertNth j s (WithLp.ofLp u)) := by rfl

@[simp] theorem insertCoord_apply_same {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    insertCoord j u s j = s := by
  simp [insertCoord_def]

@[simp] theorem insertCoord_apply_succAbove {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) (r : Fin m) :
    insertCoord j u s (j.succAbove r) = u r := by
  simp [insertCoord_def]

@[simp] theorem updateCoord_insertCoord {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s t : ℝ) :
    updateCoord (insertCoord j u s) j t = insertCoord j u t := by
  ext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp [updateCoord_apply_same]
  · intro r
    simp [updateCoord_apply_ne]

/-- Parameterization of the lower (`upper = false`, `x j = a j`) or upper (`upper = true`,
`x j = b j`) face perpendicular to axis `j`. -/
noncomputable def faceParam {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (upper : Bool) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  insertCoord j u (if upper then b j else a j)
theorem faceParam_def {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (upper : Bool) (u : EuclideanSpace ℝ (Fin m)) :
    faceParam a b j upper u = insertCoord j u (if upper then b j else a j) := by rfl

/-- Outward unit normal vector `± e_j` on the lower (`false`) or upper (`true`) face
perpendicular to axis `j`. -/
noncomputable def outwardFaceNormal {d : ℕ} (j : Fin d) (upper : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  if upper then EuclideanSpace.single j 1 else -EuclideanSpace.single j 1
theorem outwardFaceNormal_def {d : ℕ} (j : Fin d) (upper : Bool) :
    outwardFaceNormal j upper =
      if upper then EuclideanSpace.single j 1 else -EuclideanSpace.single j 1 := by rfl

/-- Zero-extension of a tensor field outside `boxDomain a b`. -/
noncomputable def zeroOutsideBox {d : ℕ} (a b : Fin d → ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  (boxDomain a b).indicator σ
theorem zeroOutsideBox_def {d : ℕ} (a b : Fin d → ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    zeroOutsideBox a b σ = (boxDomain a b).indicator σ := by rfl

theorem zeroOutsideBox_eq_of_mem {d : ℕ} {a b : Fin d → ℝ}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxDomain a b) :
    zeroOutsideBox a b σ x = σ x :=
  Set.indicator_of_mem hx σ

theorem zeroOutsideBox_eq_zero_of_notMem {d : ℕ} {a b : Fin d → ℝ}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ boxDomain a b) :
    zeroOutsideBox a b σ x = 0 :=
  Set.indicator_of_notMem hx σ

/-- Total boundary nonlocal normal traction flux
`∫_{\partial Ω} ⟪\tilde{I}_{\hat{n}} \cdot \sigma, \eta⟫_ℝ dA` over all `2(m+1)` faces of
`boxDomain a b`. -/
noncomputable def boxBoundaryFluxInner {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (σ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∑ j : Fin (m + 1),
    ((∫ u in faceBoxDomain a b j,
        ⟪adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus
          (outwardFaceNormal j true) σ (faceParam a b j true u),
          η (faceParam a b j true u)⟫_ℝ) +
      (∫ u in faceBoxDomain a b j,
        ⟪adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus
          (outwardFaceNormal j false) σ (faceParam a b j false u),
          η (faceParam a b j false u)⟫_ℝ))
theorem boxBoundaryFluxInner_def {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (σ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) :
    boxBoundaryFluxInner a b K lMinus lPlus cMinus cPlus σ η =
      ∑ j : Fin (m + 1),
        ((∫ u in faceBoxDomain a b j,
            ⟪adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus
              (outwardFaceNormal j true) σ (faceParam a b j true u),
              η (faceParam a b j true u)⟫_ℝ) +
          (∫ u in faceBoxDomain a b j,
            ⟪adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus
              (outwardFaceNormal j false) σ (faceParam a b j false u),
              η (faceParam a b j false u)⟫_ℝ)) := by rfl

lemma isOpen_openBoxDomain {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBoxDomain a b) := by
  have heq : openBoxDomain a b =
      ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | x k ∈ Set.Ioo (a k) (b k)} := by
    ext x; simp [openBoxDomain_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)

lemma isOpen_openFaceBoxDomain {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    IsOpen (openFaceBoxDomain a b j) := by
  have heq : openFaceBoxDomain a b j =
      ⋂ r : Fin m, {u : EuclideanSpace ℝ (Fin m) |
        u r ∈ Set.Ioo (a (j.succAbove r)) (b (j.succAbove r))} := by
    ext u; simp [openFaceBoxDomain_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun r ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ r)

lemma isCompact_boxDomain {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxDomain a b) := by
  have hpi : IsCompact (Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : boxDomain a b =
      (WithLp.toLp 2) '' (Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k)) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, fun k _ ↦ hx k, ?_⟩
      ext k; rfl
    · rintro ⟨f, hf, rfl⟩ k
      exact hf k trivial
  rw [himg]
  exact hpi.image (PiLp.continuous_toLp 2 _)

lemma isCompact_faceBoxDomain {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    IsCompact (faceBoxDomain a b j) :=
  isCompact_boxDomain (fun r ↦ a (j.succAbove r)) (fun r ↦ b (j.succAbove r))

lemma measurableSet_boxDomain {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (boxDomain a b) :=
  (isCompact_boxDomain a b).measurableSet

lemma measurableSet_faceBoxDomain {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    MeasurableSet (faceBoxDomain a b j) :=
  (isCompact_faceBoxDomain a b j).measurableSet

lemma continuous_insertCoord {m : ℕ} (j : Fin (m + 1)) :
    Continuous (Function.uncurry (insertCoord j :
      EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.succAboveCases j ?_ ?_ k
  · simpa using continuous_snd
  · intro r
    have hcomp : Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).comp continuous_fst
    simpa using hcomp

lemma continuous_faceParam {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (upper : Bool) :
    Continuous (faceParam a b j upper) :=
  (continuous_insertCoord j).comp (continuous_id.prodMk continuous_const)

lemma faceParam_mem_boxDomain {m : ℕ} {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    (j : Fin (m + 1)) (upper : Bool) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ faceBoxDomain a b j) :
    faceParam a b j upper u ∈ boxDomain a b := by
  intro k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp only [faceParam_def, insertCoord_apply_same]
    cases upper <;> simp [hab j]
  · intro r
    simp only [faceParam_def, insertCoord_apply_succAbove]
    exact hu r

lemma insertCoord_mem_boxDomain_iff {m : ℕ} {a b : Fin (m + 1) → ℝ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    insertCoord j u s ∈ boxDomain a b ↔ u ∈ faceBoxDomain a b j ∧ s ∈ Set.Icc (a j) (b j) := by
  constructor
  · intro hx
    refine ⟨fun r ↦ ?_, ?_⟩
    · simpa using hx (j.succAbove r)
    · simpa using hx j
  · rintro ⟨hu, hs⟩ k
    refine Fin.succAboveCases j ?_ ?_ k
    · simpa using hs
    · intro r; simpa using hu r

/-- Fubini decomposition of an integral over `boxDomain a b` into an outer integral over the
`(m)`-dimensional face `faceBoxDomain a b j` and an inner interval integral over `(a j)..(b j)`,
together with `IntegrableOn` of the inner slice integral on `faceBoxDomain a b j`. -/
theorem setIntegral_and_integrableOn_boxDomain_face_interval {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hab : ∀ k, a k ≤ b k) (j : Fin (m + 1))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IntegrableOn f (boxDomain a b)) :
    (∫ x in boxDomain a b, f x) =
      (∫ u in faceBoxDomain a b j, ∫ s in (a j)..(b j), f (insertCoord j u s)) ∧
    IntegrableOn (fun u ↦ ∫ s in (a j)..(b j), f (insertCoord j u s)) (faceBoxDomain a b j) := by
  let e1 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  let e3 : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    MeasurableEquiv.toLp 2 (Fin m → ℝ)
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
    e1.trans (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3))
  have hemp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).trans
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))))
  have he_symm : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), e.symm p = insertCoord j p.2 p.1 :=
    fun _ ↦ rfl
  have hint_ind : Integrable ((boxDomain a b).indicator f) volume :=
    hf.integrable_indicator (measurableSet_boxDomain a b)
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      (boxDomain a b).indicator f (e.symm p)) (volume.prod volume) :=
    (hemp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_ind
  have hslice : ∀ u : EuclideanSpace ℝ (Fin m),
      (∫ s : ℝ, (boxDomain a b).indicator f (e.symm (s, u))) =
        (faceBoxDomain a b j).indicator
          (fun u ↦ ∫ s in (a j)..(b j), f (insertCoord j u s)) u := fun u ↦ by
    by_cases hu : u ∈ faceBoxDomain a b j
    · have hfun : (fun s : ℝ ↦ (boxDomain a b).indicator f (e.symm (s, u))) =
          (Set.Icc (a j) (b j)).indicator (fun s ↦ f (insertCoord j u s)) :=
        funext fun s ↦ by
          rw [he_symm]
          by_cases hs : s ∈ Set.Icc (a j) (b j)
          · have hx : insertCoord j u s ∈ boxDomain a b :=
              (insertCoord_mem_boxDomain_iff j u s).mpr ⟨hu, hs⟩
            simp [hx, hs]
          · have hx : insertCoord j u s ∉ boxDomain a b := fun h ↦
              hs ((insertCoord_mem_boxDomain_iff j u s).mp h).2
            simp [hx, hs]
      rw [hfun, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hab j), Set.indicator_of_mem hu]
    · have hfun : (fun s : ℝ ↦ (boxDomain a b).indicator f (e.symm (s, u))) = 0 :=
        funext fun s ↦ by
          rw [he_symm]
          have hx : insertCoord j u s ∉ boxDomain a b := fun h ↦
            hu ((insertCoord_mem_boxDomain_iff j u s).mp h).1
          simp [hx]
      simp [hfun, hu]
  have heq : (∫ x in boxDomain a b, f x) =
      ∫ u in faceBoxDomain a b j, ∫ s in (a j)..(b j), f (insertCoord j u s) := by
    rw [← integral_indicator (measurableSet_boxDomain a b),
      ← hemp.symm.integral_comp' ((boxDomain a b).indicator f),
      MeasureTheory.integral_prod _ hint_prod]
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun s u ↦ (boxDomain a b).indicator f (e.symm (s, u))) hint_prod
    rw [hswap]
    simp_rw [hslice]
    rw [integral_indicator (measurableSet_faceBoxDomain a b j)]
  have hint_slice : IntegrableOn
      (fun u ↦ ∫ s in (a j)..(b j), f (insertCoord j u s)) (faceBoxDomain a b j) := by
    have h1 : Integrable (fun u ↦ ∫ s : ℝ, (boxDomain a b).indicator f (e.symm (s, u))) volume :=
      hint_prod.integral_prod_right
    have hfun : (fun u ↦ ∫ s : ℝ, (boxDomain a b).indicator f (e.symm (s, u))) =
        (faceBoxDomain a b j).indicator
          (fun u ↦ ∫ s in (a j)..(b j), f (insertCoord j u s)) := funext hslice
    rw [hfun] at h1
    exact (integrable_indicator_iff (measurableSet_faceBoxDomain a b j)).mp h1
  exact ⟨heq, hint_slice⟩

private lemma integrableOn_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Fubini decomposition of an integral over `boxDomain a b` into an outer integral over the
`(m)`-dimensional face `faceBoxDomain a b j` and an inner interval integral over `(a j)..(b j)`. -/
theorem setIntegral_boxDomain_eq_face_interval {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hab : ∀ k, a k ≤ b k) (j : Fin (m + 1))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IntegrableOn f (boxDomain a b)) :
    (∫ x in boxDomain a b, f x) =
      ∫ u in faceBoxDomain a b j, ∫ s in (a j)..(b j), f (insertCoord j u s) :=
  (setIntegral_and_integrableOn_boxDomain_face_interval hab j hf).1

private lemma nonlocalPartDeriv_insertCoord_eq_1D {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    nonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j φ
        (insertCoord j u s) =
      nonlocalPartDeriv1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ φ (insertCoord j u t)) s := by
  rw [nonlocalPartDeriv_def, nonlocalPartDeriv1D_def]
  simp only [insertCoord_apply_same, updateCoord_insertCoord]
  have hder : ∀ t : ℝ, coordDeriv j φ (insertCoord j u t) =
      deriv (fun τ ↦ φ (insertCoord j u τ)) t := fun t ↦ by
    rw [coordDeriv_def]
    simp only [updateCoord_insertCoord, insertCoord_apply_same]
  simp_rw [hder]

private lemma adjointNonlocalIntOp_insertCoord_eq_1D {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    adjointNonlocalIntOp K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j ψ
        (insertCoord j u s) =
      adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t)) s := by
  rw [adjointNonlocalIntOp_def, adjointNonlocalIntOp1D_def]
  simp only [insertCoord_apply_same, updateCoord_insertCoord]

private lemma adjointNonlocalPartDeriv_insertCoord_eq_1D {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j ψ
        (insertCoord j u s) =
      deriv (adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t))) s := by
  rw [adjointNonlocalPartDeriv_def, coordDeriv_def]
  simp only [updateCoord_insertCoord, insertCoord_apply_same]
  have hfun : (fun τ ↦ adjointNonlocalIntOp K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus)
      cMinus cPlus j ψ (insertCoord j u τ)) =
      adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t)) :=
    funext fun τ ↦ adjointNonlocalIntOp_insertCoord_eq_1D K ℓMinus ℓPlus cMinus cPlus j ψ u τ
  rw [hfun]

/-- Multi-dimensional box-domain integration by parts (`Eq. (54)`): for a symmetric stress field
`σ` supported in
`boxDomain a b`, constant horizons `ℓMinus, ℓPlus ≥ 0`, continuous kernel `K` and multipliers
`cMinus, cPlus`, and smooth variation `η` whose `j`-th coordinate derivative vanishes outside
`(a j, b j)`,
`∫ x in boxDomain a b, ⟪σ x, nonlocalStrain ... η x⟫_ℝ =
  -(∫ x in boxDomain a b, ⟪adjointNonlocalDiv ... σ x, η x⟫_ℝ) + boxBoundaryFluxInner ... σ η`. -/
theorem integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp {m : ℕ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {σ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    (hσSymm : ∀ x, (σ x).IsSymm)
    (hσCont : ContinuousOn σ (boxDomain a b))
    (hσOut : ∀ x ∉ boxDomain a b, σ x = 0)
    (hη : ContDiff ℝ 1 η)
    (hηDerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η y i) x = 0)
    (hAdjCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b))
    (hAdjSliceSmooth : ∀ (i j : Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m)),
      u ∈ faceBoxDomain a b j →
        ContDiff ℝ 1 (adjointNonlocalIntOp1D
          (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
          (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
          (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j)))
    (hPartDerivCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b))
    (hStrainCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η y i)) (boxDomain a b)) :
    (∫ x in boxDomain a b,
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus η x⟫_ℝ) =
      -(∫ x in boxDomain a b,
          ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus σ x, η x⟫_ℝ) +
        boxBoundaryFluxInner a b K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus σ η := by
  have hcomp : IsCompact (boxDomain a b) := isCompact_boxDomain a b
  have hcompFace : ∀ j : Fin (m + 1), IsCompact (faceBoxDomain a b j) := isCompact_faceBoxDomain a b
  have hlhs_sum :
      (∫ x in boxDomain a b,
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x⟫_ℝ) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x in boxDomain a b, σ x i j *
          nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ η y i) x := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x⟫_ℝ =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), σ x i j *
          nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ η y i) x := fun x ↦
      frobenius_inner_stress_nonlocalStrain_eq_sum (hσSymm x) K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x
    simp_rw [hpt]
    rw [setIntegral_finset_sum Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_finset_sum Finset.univ]
      intro j _
      exact (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).mul
        (hStrainCont i j)).integrableOn_compact hcomp
    · intro i _
      refine integrableOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
      exact (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).mul
        (hStrainCont i j)).integrableOn_compact hcomp
  have hrhs_vol :
      (∫ x in boxDomain a b,
        ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ x,
          η x⟫_ℝ) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x in boxDomain a b,
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ x,
          η x⟫_ℝ =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i := fun x ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [adjointNonlocalDiv_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hpt]
    rw [setIntegral_finset_sum Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_finset_sum Finset.univ]
      intro j _
      exact ((hPartDerivCont i j).mul
        ((PiLp.continuous_apply 2 _ i).comp hη.continuous).continuousOn).integrableOn_compact hcomp
    · intro i _
      refine integrableOn_finset_sum_aux Finset.univ fun j _ ↦ ?_
      exact ((hPartDerivCont i j).mul
        ((PiLp.continuous_apply 2 _ i).comp hη.continuous).continuousOn).integrableOn_compact hcomp
  have hrhs_bdry :
      boxBoundaryFluxInner a b K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ η =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((∫ u in faceBoxDomain a b j,
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
              η (faceParam a b j true u) i) -
          (∫ u in faceBoxDomain a b j,
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
              η (faceParam a b j false u) i)) := by
    rw [boxBoundaryFluxInner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htrue :
        (∫ u in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j true) σ (faceParam a b j true u),
            η (faceParam a b j true u)⟫_ℝ) =
        ∑ i : Fin (m + 1), ∫ u in faceBoxDomain a b j,
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
            η (faceParam a b j true u) i := by
      have hpt : ∀ u : EuclideanSpace ℝ (Fin m),
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j true) σ (faceParam a b j true u),
            η (faceParam a b j true u)⟫_ℝ =
          ∑ i : Fin (m + 1),
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
              η (faceParam a b j true u) i := fun u ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointNonlocalNormalTraction_apply, RCLike.inner_apply, conj_trivial,
          Finset.sum_eq_single j]
        · simp [outwardFaceNormal_def, mul_comm]
        · intro k _ hkj
          simp [outwardFaceNormal_def, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hpt]
      rw [setIntegral_finset_sum Finset.univ]
      intro i _
      exact (((hAdjCont i j).comp (continuous_faceParam a b j true).continuousOn
          fun u hu ↦ faceParam_mem_boxDomain hab j true hu).mul
        ((PiLp.continuous_apply 2 _ i).comp
          (hη.continuous.comp (continuous_faceParam a b j true))).continuousOn).integrableOn_compact
          (hcompFace j)
    have hfalse :
        (∫ u in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j false) σ (faceParam a b j false u),
            η (faceParam a b j false u)⟫_ℝ) =
        -(∑ i : Fin (m + 1), ∫ u in faceBoxDomain a b j,
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
            η (faceParam a b j false u) i) := by
      have hpt : ∀ u : EuclideanSpace ℝ (Fin m),
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j false) σ (faceParam a b j false u),
            η (faceParam a b j false u)⟫_ℝ =
          ∑ i : Fin (m + 1),
            -(adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
              η (faceParam a b j false u) i) := fun u ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointNonlocalNormalTraction_apply, RCLike.inner_apply, conj_trivial,
          Finset.sum_eq_single j]
        · simp [outwardFaceNormal_def]; ring
        · intro k _ hkj
          simp [outwardFaceNormal_def, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hpt]
      rw [setIntegral_finset_sum Finset.univ]
      · simp_rw [MeasureTheory.integral_neg]
        rw [Finset.sum_neg_distrib]
      · intro i _
        exact ((((hAdjCont i j).comp (continuous_faceParam a b j false).continuousOn
            fun u hu ↦ faceParam_mem_boxDomain hab j false hu).mul
          ((PiLp.continuous_apply 2 _ i).comp
            (hη.continuous.comp
              (continuous_faceParam a b j false))).continuousOn).neg).integrableOn_compact
            (hcompFace j)
    rw [htrue, hfalse, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [hlhs_sum, hrhs_vol, hrhs_bdry, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_lhs : IntegrableOn (fun x ↦ σ x i j *
      nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η y i) x) (boxDomain a b) :=
    (((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hσCont)).mul
      (hStrainCont i j)).integrableOn_compact hcomp
  have hint_rhs : IntegrableOn (fun x ↦
      adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i) (boxDomain a b) :=
    ((hPartDerivCont i j).mul
      ((PiLp.continuous_apply 2 _ i).comp hη.continuous).continuousOn).integrableOn_compact hcomp
  rcases setIntegral_and_integrableOn_boxDomain_face_interval hab j hint_lhs with
    ⟨hlhs_eq, hint_lhs_slice⟩
  rcases setIntegral_and_integrableOn_boxDomain_face_interval hab j hint_rhs with
    ⟨hrhs_eq, hint_rhs_slice⟩
  have hslice_ibp : ∀ u ∈ faceBoxDomain a b j,
      (∫ s in (a j)..(b j), σ (insertCoord j u s) i j *
        nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
          (cMinus j) (cPlus j) j (fun y ↦ η y i) (insertCoord j u s)) =
      -(∫ s in (a j)..(b j),
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (insertCoord j u s) *
            η (insertCoord j u s) i) +
        (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
            η (faceParam a b j true u) i -
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
            η (faceParam a b j false u) i) := fun u hu ↦ by
    have hK1 : Continuous (Function.uncurry
        fun t t' : ℝ ↦ K (insertCoord j u t) (insertCoord j u t')) :=
      hK.comp (((continuous_insertCoord j).comp (continuous_const.prodMk continuous_fst)).prodMk
        ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_snd)))
    have hcM1 : Continuous (fun t : ℝ ↦ cMinus j (insertCoord j u t)) :=
      (hcM j).comp ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id))
    have hcP1 : Continuous (fun t : ℝ ↦ cPlus j (insertCoord j u t)) :=
      (hcP j).comp ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id))
    have hσ1 : ContinuousOn (fun t : ℝ ↦ σ (insertCoord j u t) i j) (Set.Icc (a j) (b j)) :=
      ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).comp
        ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht ↦ (insertCoord_mem_boxDomain_iff j u t).mpr ⟨hu, ht⟩
    have hσ1Out : ∀ t ∉ Set.Icc (a j) (b j), σ (insertCoord j u t) i j = 0 := fun t ht ↦ by
      have hxout : insertCoord j u t ∉ boxDomain a b := fun h ↦
        ht ((insertCoord_mem_boxDomain_iff j u t).mp h).2
      simp [hσOut _ hxout]
    have hη1 : ContDiff ℝ 1 (fun t : ℝ ↦ η (insertCoord j u t) i) := by
      have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i) :=
        ((ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).toContinuousLinearMap).contDiff
      have hins : ContDiff ℝ 1 (fun t : ℝ ↦ insertCoord j u t) := by
        have heq : (fun t : ℝ ↦ insertCoord j u t) =
            fun t : ℝ ↦ insertCoord j u 0 + t • EuclideanSpace.single j (1 : ℝ) := by
          ext t k
          refine Fin.succAboveCases j ?_ ?_ k
          · simp [insertCoord_def]
          · intro r
            simp [insertCoord_def]
        rw [heq]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact hcoord.comp (hη.comp hins)
    have hη1DerivOut : ∀ s ∉ Set.Ioo (a j) (b j),
        deriv (fun t : ℝ ↦ η (insertCoord j u t) i) s = 0 := fun s hs ↦ by
      have h1 := hηDerivOut i j (insertCoord j u s) (by simpa using hs)
      rw [coordDeriv_def] at h1
      simpa only [updateCoord_insertCoord, insertCoord_apply_same] using h1
    have h1d := integral_mul_nonlocalPartDeriv1D_eq_ibp (hab j) (hℓM j) (hℓP j)
      hK1 hcM1 hcP1 hσ1 hσ1Out hη1 hη1DerivOut (hAdjSliceSmooth i j u hu)
    simpa only [nonlocalPartDeriv_insertCoord_eq_1D, adjointNonlocalPartDeriv_insertCoord_eq_1D,
      adjointNonlocalIntOp_insertCoord_eq_1D, faceParam_def, ↓reduceIte,
      Bool.false_eq_true] using h1d
  have hint_bdry_true : IntegrableOn (fun u ↦
      adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
        η (faceParam a b j true u) i) (faceBoxDomain a b j) :=
    (((hAdjCont i j).comp (continuous_faceParam a b j true).continuousOn
        fun u hu ↦ faceParam_mem_boxDomain hab j true hu).mul
      ((PiLp.continuous_apply 2 _ i).comp
        (hη.continuous.comp (continuous_faceParam a b j true))).continuousOn).integrableOn_compact
        (hcompFace j)
  have hint_bdry_false : IntegrableOn (fun u ↦
      adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
        η (faceParam a b j false u) i) (faceBoxDomain a b j) :=
    (((hAdjCont i j).comp (continuous_faceParam a b j false).continuousOn
        fun u hu ↦ faceParam_mem_boxDomain hab j false hu).mul
      ((PiLp.continuous_apply 2 _ i).comp
        (hη.continuous.comp (continuous_faceParam a b j false))).continuousOn).integrableOn_compact
        (hcompFace j)
  rw [hlhs_eq, hrhs_eq,
    MeasureTheory.setIntegral_congr_fun (measurableSet_faceBoxDomain a b j) hslice_ibp,
    ← MeasureTheory.integral_neg, ← MeasureTheory.integral_sub hint_bdry_true hint_bdry_false]
  exact MeasureTheory.integral_add hint_rhs_slice.neg (hint_bdry_true.sub hint_bdry_false)

/-- Specialization of `integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp` when the test
displacement `η` vanishes identically on all `2(m+1)` boundary faces of `boxDomain a b`. -/
theorem integral_boxDomain_inner_stress_nonlocalStrain_eq_neg_div {m : ℕ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {σ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    (hσSymm : ∀ x, (σ x).IsSymm)
    (hσCont : ContinuousOn σ (boxDomain a b))
    (hσOut : ∀ x ∉ boxDomain a b, σ x = 0)
    (hη : ContDiff ℝ 1 η)
    (hηDerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η y i) x = 0)
    (hηBdry : ∀ (j : Fin (m + 1)) (upper : Bool) (u : EuclideanSpace ℝ (Fin m)),
      u ∈ faceBoxDomain a b j → η (faceParam a b j upper u) = 0)
    (hAdjCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b))
    (hAdjSliceSmooth : ∀ (i j : Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m)),
      u ∈ faceBoxDomain a b j →
        ContDiff ℝ 1 (adjointNonlocalIntOp1D
          (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
          (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
          (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j)))
    (hPartDerivCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b))
    (hStrainCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η y i)) (boxDomain a b)) :
    (∫ x in boxDomain a b,
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus η x⟫_ℝ) =
      -(∫ x in boxDomain a b,
          ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus σ x, η x⟫_ℝ) := by
  rw [integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp hab hℓM hℓP hK hcM hcP
    hσSymm hσCont hσOut hη hηDerivOut hAdjCont hAdjSliceSmooth hPartDerivCont hStrainCont]
  have hflux : boxBoundaryFluxInner a b K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
      cMinus cPlus σ η = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : (∫ u in faceBoxDomain a b j,
        ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j true) σ (faceParam a b j true u),
          η (faceParam a b j true u)⟫_ℝ) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      simp [hηBdry j true u hu]
    have h2 : (∫ u in faceBoxDomain a b j,
        ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus (outwardFaceNormal j false) σ (faceParam a b j false u),
          η (faceParam a b j false u)⟫_ℝ) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      simp [hηBdry j false u hu]
    rw [h1, h2, add_zero]
  rw [hflux, add_zero]

end BoxDomainGeometry

/-! ### Section 2: Smooth Bump-Function du Bois–Reymond Fundamental Lemma -/

section DuBoisReymond

private lemma duBoisReymond_pos_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hvanish : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * φ x) = 0)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hfpos : 0 < f x₀) : False := by
  have hnhds : U ∩ {x | 0 < f x} ∈ nhds x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀)
      (continuousAt_const.eventually_lt (hf.continuousAt (hU.mem_nhds hx₀)) hfpos)
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hnhds with ⟨R, hRpos, hRsub⟩
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hRpos, half_lt_self hRpos⟩
  have htsupp_sub : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact hRsub.trans Set.inter_subset_left
  have hball_sub_U : Metric.ball x₀ R ⊆ U :=
    Metric.ball_subset_closedBall.trans (hRsub.trans Set.inter_subset_left)
  have hnonneg : ∀ x ∈ U, 0 ≤ f x * b x := fun x hx ↦ by
    by_cases hxb : x ∈ Metric.closedBall x₀ R
    · exact mul_nonneg (hRsub hxb).2.le (b.nonneg' x)
    · have hzero : b x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
      simp [hzero]
  have hint_closed : IntegrableOn (fun x ↦ f x * b x) (Metric.closedBall x₀ R) :=
    ((hf.mono (hRsub.trans Set.inter_subset_left)).mul
      b.continuous.continuousOn).integrableOn_compact (isCompact_closedBall x₀ R)
  have hint_U : IntegrableOn (fun x ↦ f x * b x) U := by
    refine hint_closed.of_forall_sdiff_eq_zero hU.measurableSet (fun x hx ↦ ?_)
    have hzero : b x = 0 := image_eq_zero_of_notMem_tsupport (by rw [b.tsupport_eq]; exact hx.2)
    simp [hzero]
  have hball_pos : 0 < ∫ x in Metric.ball x₀ R, f x * b x := by
    have hae : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ R)] fun x ↦ f x * b x :=
      ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦
        hnonneg x (hball_sub_U hx)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae (hint_U.mono_set hball_sub_U)]
    have hsub_supp : Metric.ball x₀ R ⊆
        Function.support (fun x ↦ f x * b x) ∩ Metric.ball x₀ R := fun x hx ↦ by
      refine ⟨?_, hx⟩
      have hfx : 0 < f x := (hRsub (Metric.ball_subset_closedBall hx)).2
      have hbx : 0 < b x := b.pos_of_mem_ball hx
      exact mul_ne_zero hfx.ne' hbx.ne'
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hRpos⟩)
      (measure_mono hsub_supp)
  have hle : (∫ x in Metric.ball x₀ R, f x * b x) ≤ ∫ x in U, f x * b x :=
    MeasureTheory.setIntegral_mono_set hint_U
      (ae_restrict_of_forall_mem hU.measurableSet hnonneg)
      (Filter.Eventually.of_forall hball_sub_U)
  linarith [hvanish b b.contDiff b.hasCompactSupport htsupp_sub]

private lemma duBoisReymond_of_open_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hvanish : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * φ x) = 0) :
    ∀ x ∈ U, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine duBoisReymond_pos_aux hU hf.neg ?_ hx₀ (neg_pos.mpr hneg)
    intro φ hφ hsupp hsub
    have heq : (∫ x in U, (-f) x * φ x) = -(∫ x in U, f x * φ x) := by
      simp_rw [Pi.neg_apply, neg_mul]
      exact MeasureTheory.integral_neg _
    rw [heq, hvanish φ hφ hsupp hsub, neg_zero]
  · exact duBoisReymond_pos_aux hU hf hvanish hx₀ hpos

/-- One-dimensional fundamental lemma of the calculus of variations (du Bois–Reymond lemma) on
any open subset `U ⊆ ℝ`. -/
theorem duBoisReymond_real_of_open {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContinuousOn f U)
    (hvanish : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ t in U, f t * φ t) = 0) :
    ∀ t ∈ U, f t = 0 :=
  duBoisReymond_of_open_aux hU hf hvanish

/-- Scalar-valued fundamental lemma of the calculus of variations (du Bois–Reymond lemma) on
any open subset `U ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem duBoisReymond_scalar_of_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f U)
    (hvanish : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → (∫ x in U, f x * φ x) = 0) :
    ∀ x ∈ U, f x = 0 :=
  duBoisReymond_of_open_aux hU hf hvanish

/-- Vector-valued fundamental lemma of the calculus of variations (du Bois–Reymond lemma) on
any open subset `U ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem duBoisReymond_vector_of_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F U)
    (hvanish : ∀ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ x in U, ⟪F x, ψ x⟫_ℝ) = 0) :
    ∀ x ∈ U, F x = 0 := by
  intro x hx
  ext i
  refine duBoisReymond_scalar_of_open hU
    ((PiLp.continuous_apply 2 _ i).comp_continuousOn hF) (fun φ hφ hsupp hsub ↦ ?_) x hx
  let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ φ y • eᵢ
  have hψ_contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.smul contDiff_const
  have hψ_supp : HasCompactSupport ψ := hsupp.smul_right
  have hψ_tsupp : tsupport ψ ⊆ U := (tsupport_smul_subset_left φ (fun _ ↦ eᵢ)).trans hsub
  have hinner : (fun y ↦ ((fun f : EuclideanSpace ℝ (Fin d) ↦ f i) ∘ F) y * φ y) =
      fun y ↦ ⟪F y, ψ y⟫_ℝ := funext fun y ↦ by
    simp [ψ, eᵢ, PiLp.inner_apply, mul_comm]
  rw [hinner]
  exact hvanish ψ hψ_contDiff hψ_supp hψ_tsupp

end DuBoisReymond

end Papers.arxiv_2104_05818
