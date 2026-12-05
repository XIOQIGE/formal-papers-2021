module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastranj, "Lie symmetries of a third
   order PDE system", arXiv:2104.11989, https://arxiv.org/abs/2104.11989. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11989.DeterminingEqs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Partial Derivatives in Terms of Initial Taylor Coefficients

Formalizes equations `(220)`–`(225)` and `(228)`–`(234)` of Reza Dastranj, *"Lie symmetries of
a third order PDE system"*, `arXiv:2104.11989` (2021), expressing all 18 second-order partial
derivatives of `(ξ, τ, φ)` as smooth `C^∞(Ω)`-linear combinations of the 10 initial Taylor
coefficients `C(x, y, u)` (`initialTaylorCoeffs V p`).

## Main declarations

- `contDiff_initialTaylorCoeffs`, `partialY_partialX_eq`, `partialU_partialX_eq`,
  `partialU_partialY_eq`: smoothness of `C(p)` and Clairaut symmetry helpers.
- `wC`, `wScale`, `evalCoeff`, `stepWeight`: combinators for `C^∞(Ω)`-linear combinations of
  `C(p)` and open-set differentiation along smooth Pfaffian transitions.
- `wTauU`, `wXiU`, `wPhiY`, `wTauY`, `wXiY`: `C^∞(Ω)` linear coefficient maps for the five
  non-coordinate first-order partial derivatives `(215)`–`(219)`.
- `eq220`–`eq225`, `eq228`–`eq234`: explicit second-order partial derivative formulas matching
  `LieSymm.tex` lines 327–387, plus Clairaut swap variants.
- `wPhiXU`, `wPhiUU`, `wTauXU`, `wTauUU`, `wXiXU`, `wXiUU`, `wPhiXY`, `wPhiYY`, `wPhiYU`,
  `wTauXY`, `wXiXY`, `wTauYY`, `wTauYU`, `wXiYY`, `wXiYU`: smooth `C^∞(Ω)`-linear coefficient
  maps and evaluation theorems for all 15 non-coordinate second-order partial derivatives.

## Source correspondence

- `LieSymm.tex`:
  - First-order smooth linear weights (``–``, L300–323): `wTauU`,
    `wXiU`, `wPhiY`, `wTauY`, `wXiY`.
  - Second-order partial derivatives (``–``, L327–387): `eq220`–`eq225`,
    `eq228`–`eq234`, and `wPhiXU`, `wPhiUU`, `wTauXU`–`wXiYU` (with `(226)`–`(227)` imported
    from `DeterminingEqs`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. Open-set smoothness, Clairaut symmetry, and linear weight combinators -/

section SmoothAndWeights

lemma differentiableAt_of_contDiffOn {Ω : Set BasePt} (hΩ : IsOpen Ω) {f : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : BasePt} (hp : p ∈ Ω) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)

lemma contDiffAt2_of_contDiffOn {Ω : Set BasePt} (hΩ : IsOpen Ω) {f : BasePt → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : BasePt} (hp : p ∈ Ω) : ContDiffAt ℝ 2 f p :=
  (hf.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)

lemma contDiff_partialX {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) :=
  contDiffOn_univ.mp (contDiffOn_partialX isOpen_univ (contDiffOn_univ.mpr hf))

lemma contDiff_partialY {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialY f) :=
  contDiffOn_univ.mp (contDiffOn_partialY isOpen_univ (contDiffOn_univ.mpr hf))

lemma contDiff_partialU {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialU f) :=
  contDiffOn_univ.mp (contDiffOn_partialU isOpen_univ (contDiffOn_univ.mpr hf))

lemma partialY_partialX_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialY (partialX f) p = partialX (partialY f) p :=
  (partialX_partialY_comm ((hf.of_le (by simp)).contDiffAt (x := p))).symm

lemma partialU_partialX_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialU (partialX f) p = partialX (partialU f) p :=
  (partialX_partialU_comm ((hf.of_le (by simp)).contDiffAt (x := p))).symm

lemma partialU_partialY_eq {f : BasePt → ℝ} (hf : ContDiff ℝ ∞ f) (p : BasePt) :
    partialU (partialY f) p = partialY (partialU f) p :=
  (partialY_partialU_comm ((hf.of_le (by simp)).contDiffAt (x := p))).symm

/-- Smoothness (`C^∞`) of each initial Taylor coefficient component `p ↦ C(p) i` for any smooth
point vector field `V`. -/
theorem contDiff_initialTaylorCoeffs {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    (i : Fin 10) : ContDiff ℝ ∞ (fun p ↦ initialTaylorCoeffs V p i) := by
  have hξ := isSmooth_contDiff_xiOf hV
  have hτ := isSmooth_contDiff_tauOf hV
  have hφ := isSmooth_contDiff_phiOf hV
  fin_cases i
  · exact hξ
  · exact hτ
  · exact hφ
  · exact contDiff_partialX hξ
  · exact contDiff_partialX hτ
  · exact contDiff_partialX hφ
  · exact contDiff_partialU hφ
  · exact contDiff_partialX (contDiff_partialX hξ)
  · exact contDiff_partialX (contDiff_partialX hτ)
  · exact contDiff_partialX (contDiff_partialX hφ)

/-- Constant unit basis weight selecting coordinate `k : Fin 10` of `initialTaylorCoeffs`. -/
def wC (k : Fin 10) : BasePt → Fin 10 → ℝ := fun _ ↦ Pi.single k (1 : ℝ)

lemma wC_apply (k : Fin 10) (p : BasePt) (i : Fin 10) :
    wC k p i = (Pi.single k (1 : ℝ) : Fin 10 → ℝ) i := by
  unfold wC; rfl

lemma contDiffOn_wC (k : Fin 10) (Ω : Set BasePt) : ContDiffOn ℝ ∞ (wC k) Ω :=
  contDiffOn_const

lemma wC_vanish {k : Fin 10} (hk : k.1 < 7) (Ω : Set BasePt) :
    ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → wC k p i = 0 := by
  intro _ _ i hi
  have hne : i ≠ k := fun h ↦ by omega
  simp [wC, hne]

/-- Pointwise scalar-function multiplication of a 10-vector weight `w : BasePt → Fin 10 → ℝ`. -/
def wScale (a : BasePt → ℝ) (w : BasePt → Fin 10 → ℝ) : BasePt → Fin 10 → ℝ :=
  fun p ↦ a p • w p

lemma wScale_apply (a : BasePt → ℝ) (w : BasePt → Fin 10 → ℝ) (p : BasePt) (i : Fin 10) :
    wScale a w p i = a p * w p i := by
  unfold wScale; rfl

lemma contDiffOn_wScale {Ω : Set BasePt} {a : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
    ContDiffOn ℝ ∞ (wScale a w) Ω :=
  ha.smul hw

lemma wScale_vanish {Ω : Set BasePt} (a : BasePt → ℝ) {w : BasePt → Fin 10 → ℝ}
    (hw : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w p i = 0) :
    ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → wScale a w p i = 0 := by
  intro p hp i hi
  simp [wScale, hw p hp i hi]

lemma wAdd_vanish {Ω : Set BasePt} {w₁ w₂ : BasePt → Fin 10 → ℝ}
    (hw₁ : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w₁ p i = 0)
    (hw₂ : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w₂ p i = 0) :
    ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → (w₁ + w₂) p i = 0 := by
  intro p hp i hi
  simp [hw₁ p hp i hi, hw₂ p hp i hi]

lemma wSub_vanish {Ω : Set BasePt} {w₁ w₂ : BasePt → Fin 10 → ℝ}
    (hw₁ : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w₁ p i = 0)
    (hw₂ : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w₂ p i = 0) :
    ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → (w₁ - w₂) p i = 0 := by
  intro p hp i hi
  simp [hw₁ p hp i hi, hw₂ p hp i hi]

lemma wConstSmul_vanish {Ω : Set BasePt} (c : ℝ) {w : BasePt → Fin 10 → ℝ}
    (hw : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w p i = 0) :
    ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → (c • w) p i = 0 := by
  intro p hp i hi
  simp [hw p hp i hi]

/-- Dot pairing of a weight vector `w : BasePt → Fin 10 → ℝ` with `initialTaylorCoeffs V`. -/
noncomputable def evalCoeff (w : BasePt → Fin 10 → ℝ) (V : Manifold.ScalarPdeVectorField 2)
    (p : BasePt) : ℝ :=
  ∑ i : Fin 10, w p i * initialTaylorCoeffs V p i

lemma evalCoeff_def (w : BasePt → Fin 10 → ℝ) (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    evalCoeff w V p = ∑ i : Fin 10, w p i * initialTaylorCoeffs V p i := by
  unfold evalCoeff; rfl

@[simp] lemma evalCoeff_wC (k : Fin 10) (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    evalCoeff (wC k) V p = initialTaylorCoeffs V p k := by
  simp [evalCoeff, wC, Pi.single_apply]

@[simp] lemma evalCoeff_wScale (a : BasePt → ℝ) (w : BasePt → Fin 10 → ℝ)
    (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    evalCoeff (wScale a w) V p = a p * evalCoeff w V p := by
  simp only [evalCoeff, wScale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp] lemma evalCoeff_add (w₁ w₂ : BasePt → Fin 10 → ℝ) (V : Manifold.ScalarPdeVectorField 2)
    (p : BasePt) :
    evalCoeff (w₁ + w₂) V p = evalCoeff w₁ V p + evalCoeff w₂ V p := by
  simp only [evalCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] lemma evalCoeff_sub (w₁ w₂ : BasePt → Fin 10 → ℝ) (V : Manifold.ScalarPdeVectorField 2)
    (p : BasePt) :
    evalCoeff (w₁ - w₂) V p = evalCoeff w₁ V p - evalCoeff w₂ V p := by
  simp only [evalCoeff, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] lemma evalCoeff_neg (w : BasePt → Fin 10 → ℝ) (V : Manifold.ScalarPdeVectorField 2)
    (p : BasePt) :
    evalCoeff (-w) V p = -evalCoeff w V p := by
  simp only [evalCoeff, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] lemma evalCoeff_constSmul (c : ℝ) (w : BasePt → Fin 10 → ℝ)
    (V : Manifold.ScalarPdeVectorField 2) (p : BasePt) :
    evalCoeff (c • w) V p = c * evalCoeff w V p := by
  simp only [evalCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma fderiv_partialX_eq {f : BasePt → ℝ} {p : BasePt} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (Pi.single 0 1, 0) = partialX f p :=
  (Manifold.indepPartial_eq_fderiv 0 hf).symm

private lemma fderiv_partialY_eq {f : BasePt → ℝ} {p : BasePt} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (Pi.single 1 1, 0) = partialY f p :=
  (Manifold.indepPartial_eq_fderiv 1 hf).symm

private lemma fderiv_partialU_eq {f : BasePt → ℝ} {p : BasePt} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 1) = partialU f p :=
  (Manifold.depPartial_eq_fderiv hf).symm

private lemma dir_evalCoeff_of_eqOn {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q) {p : BasePt} (hp : p ∈ Ω) (δ : BasePt) :
    fderiv ℝ f p δ =
      ∑ i : Fin 10, (fderiv ℝ (fun q ↦ w q i) p δ * initialTaylorCoeffs V p i +
        w p i * fderiv ℝ (fun q ↦ initialTaylorCoeffs V q i) p δ) := by
  have heq : f =ᶠ[𝓝 p] fun q ↦ ∑ i : Fin 10, w q i * initialTaylorCoeffs V q i :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hf
  have hdw : ∀ i : Fin 10, DifferentiableAt ℝ (fun q ↦ w q i) p := fun i ↦
    differentiableAt_of_contDiffOn hΩ (contDiffOn_pi.mp hw i) hp
  have hdc : ∀ i : Fin 10, DifferentiableAt ℝ (fun q ↦ initialTaylorCoeffs V q i) p := fun i ↦
    (contDiff_initialTaylorCoeffs hV i).differentiable (by simp) p
  have hdt : ∀ i : Fin 10,
      DifferentiableAt ℝ (fun q ↦ w q i * initialTaylorCoeffs V q i) p := fun i ↦
    (hdw i).mul (hdc i)
  have hsum : fderiv ℝ (fun q ↦ ∑ i : Fin 10, w q i * initialTaylorCoeffs V q i) p =
      ∑ i : Fin 10, fderiv ℝ (fun q ↦ w q i * initialTaylorCoeffs V q i) p := by
    have hfun : (fun q ↦ ∑ i : Fin 10, w q i * initialTaylorCoeffs V q i) =
        ∑ i : Fin 10, fun q ↦ w q i * initialTaylorCoeffs V q i := by
      ext q; simp
    rw [hfun, fderiv_sum fun i _ ↦ hdt i]
  rw [heq.fderiv_eq, hsum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_mul (hdw i) (hdc i)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dir_evalCoeff_partial_eq {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q) {p : BasePt} (hp : p ∈ Ω)
    (D : (BasePt → ℝ) → BasePt → ℝ) (δ : BasePt)
    (hD : ∀ (g : BasePt → ℝ), DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p) :
    D f p = ∑ i : Fin 10,
      (D (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * D (fun q ↦ initialTaylorCoeffs V q i) p) := by
  have hdw : ∀ i, DifferentiableAt ℝ (fun q ↦ w q i) p := fun i ↦
    differentiableAt_of_contDiffOn hΩ (contDiffOn_pi.mp hw i) hp
  have hdc : ∀ i, DifferentiableAt ℝ (fun q ↦ initialTaylorCoeffs V q i) p := fun i ↦
    (contDiff_initialTaylorCoeffs hV i).differentiable (by simp) p
  have hdf : DifferentiableAt ℝ f p := by
    have heq : f =ᶠ[𝓝 p] fun q ↦ evalCoeff w V q := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hf
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hdw i).mul (hdc i)).congr_of_eventuallyEq heq
  rw [← hD f hdf, dir_evalCoeff_of_eqOn hΩ hV hw hf hp δ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD _ (hdw i), hD _ (hdc i)]

lemma partialX_evalCoeff_of_eqOn {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q) {p : BasePt} (hp : p ∈ Ω) :
    partialX f p = ∑ i : Fin 10,
      (partialX (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * partialX (fun q ↦ initialTaylorCoeffs V q i) p) :=
  dir_evalCoeff_partial_eq hΩ hV hw hf hp partialX (Pi.single 0 1, 0)
    fun _ hg ↦ fderiv_partialX_eq hg

lemma partialY_evalCoeff_of_eqOn {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q) {p : BasePt} (hp : p ∈ Ω) :
    partialY f p = ∑ i : Fin 10,
      (partialY (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * partialY (fun q ↦ initialTaylorCoeffs V q i) p) :=
  dir_evalCoeff_partial_eq hΩ hV hw hf hp partialY (Pi.single 1 1, 0)
    fun _ hg ↦ fderiv_partialY_eq hg

lemma partialU_evalCoeff_of_eqOn {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth)
    {f : BasePt → ℝ} {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q) {p : BasePt} (hp : p ∈ Ω) :
    partialU f p = ∑ i : Fin 10,
      (partialU (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * partialU (fun q ↦ initialTaylorCoeffs V q i) p) :=
  dir_evalCoeff_partial_eq hΩ hV hw hf hp partialU (0, 1)
    fun _ hg ↦ fderiv_partialU_eq hg

/-- Differentiated 10-vector weight induced by differentiating `evalCoeff w V` along a directional
operator `D` given coefficient transition rows `M i` for `D (C · i)`. -/
noncomputable def stepWeight (D : (BasePt → ℝ) → BasePt → ℝ) (M : Fin 10 → BasePt → Fin 10 → ℝ)
    (w : BasePt → Fin 10 → ℝ) (p : BasePt) (j : Fin 10) : ℝ :=
  D (fun q ↦ w q j) p + ∑ i : Fin 10, w p i * M i p j

lemma stepWeight_def (D : (BasePt → ℝ) → BasePt → ℝ) (M : Fin 10 → BasePt → Fin 10 → ℝ)
    (w : BasePt → Fin 10 → ℝ) (p : BasePt) (j : Fin 10) :
    stepWeight D M w p j = D (fun q ↦ w q j) p + ∑ i : Fin 10, w p i * M i p j := by
  unfold stepWeight; rfl

lemma contDiffOn_stepWeight {Ω : Set BasePt} {D : (BasePt → ℝ) → BasePt → ℝ}
    (hD : ∀ g : BasePt → ℝ, ContDiffOn ℝ ∞ g Ω → ContDiffOn ℝ ∞ (D g) Ω)
    {M : Fin 10 → BasePt → Fin 10 → ℝ} (hM : ∀ i, ContDiffOn ℝ ∞ (M i) Ω)
    {w : BasePt → Fin 10 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    ContDiffOn ℝ ∞ (stepWeight D M w) Ω := by
  refine contDiffOn_pi.mpr fun j ↦ ?_
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ D (fun q ↦ w q j) p) Ω := hD _ (contDiffOn_pi.mp hw j)
  have h2 : ContDiffOn ℝ ∞ (fun p ↦ ∑ i : Fin 10, w p i * M i p j) Ω :=
    ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp hw i).mul (contDiffOn_pi.mp (hM i) j)
  exact h1.add h2

lemma evalCoeff_stepWeight_core
    {V : Manifold.ScalarPdeVectorField 2} {f : BasePt → ℝ} {D : (BasePt → ℝ) → BasePt → ℝ}
    {M : Fin 10 → BasePt → Fin 10 → ℝ} {w : BasePt → Fin 10 → ℝ} {p : BasePt}
    (hprod : D f p = ∑ i : Fin 10,
      (D (fun q ↦ w q i) p * initialTaylorCoeffs V p i +
        w p i * D (fun q ↦ initialTaylorCoeffs V q i) p))
    (hstep : ∀ i : Fin 10, w p i * D (fun q ↦ initialTaylorCoeffs V q i) p =
      w p i * evalCoeff (M i) V p) :
    D f p = evalCoeff (stepWeight D M w) V p := by
  rw [hprod]
  simp only [evalCoeff, stepWeight, add_mul, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ i : Fin 10, w p i * D (fun q ↦ initialTaylorCoeffs V q i) p
      = ∑ i : Fin 10, w p i * ∑ j : Fin 10, M i p j * initialTaylorCoeffs V p j := by
        refine Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ i : Fin 10, ∑ j : Fin 10, (w p i * M i p j) * initialTaylorCoeffs V p j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j : Fin 10, (∑ i : Fin 10, w p i * M i p j) * initialTaylorCoeffs V p j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]

lemma partialX_evalCoeff_stepWeight7 {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) {f : BasePt → ℝ}
    {M : Fin 10 → BasePt → Fin 10 → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hw7 : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w p i = 0)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    (hM : ∀ p ∈ Ω, ∀ i : Fin 10, i.1 < 7 →
      partialX (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (M i) V p)
    {p : BasePt} (hp : p ∈ Ω) :
    partialX f p = evalCoeff (stepWeight partialX M w) V p :=
  evalCoeff_stepWeight_core (partialX_evalCoeff_of_eqOn hΩ hV hw hf hp) fun i ↦ by
    by_cases hi : i.1 < 7
    · rw [hM p hp i hi]
    · have hw0 : w p i = 0 := hw7 p hp i (by omega)
      simp [hw0]

lemma partialY_evalCoeff_stepWeight7 {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) {f : BasePt → ℝ}
    {M : Fin 10 → BasePt → Fin 10 → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hw7 : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w p i = 0)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    (hM : ∀ p ∈ Ω, ∀ i : Fin 10, i.1 < 7 →
      partialY (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (M i) V p)
    {p : BasePt} (hp : p ∈ Ω) :
    partialY f p = evalCoeff (stepWeight partialY M w) V p :=
  evalCoeff_stepWeight_core (partialY_evalCoeff_of_eqOn hΩ hV hw hf hp) fun i ↦ by
    by_cases hi : i.1 < 7
    · rw [hM p hp i hi]
    · have hw0 : w p i = 0 := hw7 p hp i (by omega)
      simp [hw0]

lemma partialU_evalCoeff_stepWeight7 {Ω : Set BasePt} (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : V.IsSmooth) {f : BasePt → ℝ}
    {M : Fin 10 → BasePt → Fin 10 → ℝ} {w : BasePt → Fin 10 → ℝ}
    (hw : ContDiffOn ℝ ∞ w Ω) (hw7 : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → w p i = 0)
    (hf : ∀ q ∈ Ω, f q = evalCoeff w V q)
    (hM : ∀ p ∈ Ω, ∀ i : Fin 10, i.1 < 7 →
      partialU (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (M i) V p)
    {p : BasePt} (hp : p ∈ Ω) :
    partialU f p = evalCoeff (stepWeight partialU M w) V p :=
  evalCoeff_stepWeight_core (partialU_evalCoeff_of_eqOn hΩ hV hw hf hp) fun i ↦ by
    by_cases hi : i.1 < 7
    · rw [hM p hp i hi]
    · have hw0 : w p i = 0 := hw7 p hp i (by omega)
      simp [hw0]

end SmoothAndWeights

/-! ### 2. Smooth linear weights for first-order derivatives `(215)`–`(219)` -/

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

/-- Coefficient ratio `-(3 F₃₀ / (2 F₂))` appearing in `τ_u` (`(215)`). -/
noncomputable def rTauU (p : BasePt) : ℝ := -(3 * S.F30 p / (2 * S.F2 p))

lemma contDiffOn_rTauU : ContDiffOn ℝ ∞ S.rTauU Ω :=
  ((contDiffOn_const.mul S.contDiffOn_F30).div (contDiffOn_const.mul S.contDiffOn_F2)
    fun p hp ↦ mul_ne_zero two_ne_zero (S.F2_ne_zero p hp)).neg

/-- Smooth linear weight for `τ_u` (`eq215`). -/
noncomputable def wTauU : BasePt → Fin 10 → ℝ := wScale S.rTauU (wC 4)

lemma contDiffOn_wTauU : ContDiffOn ℝ ∞ S.wTauU Ω :=
  contDiffOn_wScale S.contDiffOn_rTauU (contDiffOn_wC 4 Ω)

lemma wTauU_vanish : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → S.wTauU p i = 0 :=
  wScale_vanish S.rTauU (wC_vanish (by decide) Ω)

theorem partialU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (tauOf V) p = evalCoeff S.wTauU V p := by
  simpa [wTauU, rTauU] using S.eq215 hΩ hV hp

/-- Smooth linear weight for `ξ_u` (`eq217`). -/
noncomputable def wXiU : BasePt → Fin 10 → ℝ :=
  -(wScale S.F1 S.wTauU) - wScale (fun p ↦ 2 * S.F2 p) (wC 4)

lemma contDiffOn_wXiU : ContDiffOn ℝ ∞ S.wXiU Ω :=
  (contDiffOn_wScale S.contDiffOn_F1 S.contDiffOn_wTauU).neg.sub
    (contDiffOn_wScale (contDiffOn_const.mul S.contDiffOn_F2) (contDiffOn_wC 4 Ω))

lemma wXiU_vanish : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → S.wXiU p i = 0 :=
  wSub_vanish (fun p hp i hi ↦ by simp [wScale, S.wTauU_vanish p hp i hi])
    (wScale_vanish _ (wC_vanish (by decide) Ω))

theorem partialU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (xiOf V) p = evalCoeff S.wXiU V p := by
  rw [S.eq217 hΩ hV hp, S.partialU_tau_eq_evalCoeff hΩ hV hp]
  simp [wXiU]

/-- Smooth linear weight for `φ_y` (`eq219`). -/
noncomputable def wPhiY : BasePt → Fin 10 → ℝ := wScale S.F1 (wC 5)

lemma contDiffOn_wPhiY : ContDiffOn ℝ ∞ S.wPhiY Ω :=
  contDiffOn_wScale S.contDiffOn_F1 (contDiffOn_wC 5 Ω)

lemma wPhiY_vanish : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → S.wPhiY p i = 0 :=
  wScale_vanish S.F1 (wC_vanish (by decide) Ω)

theorem partialY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (phiOf V) p = evalCoeff S.wPhiY V p := by
  simpa [wPhiY] using S.eq219 hΩ hV hp

/-- Smooth linear weight for `τ_y` (`eq216`). -/
noncomputable def wTauY : BasePt → Fin 10 → ℝ :=
  (2 : ℝ) • wC 3 + wScale (fun p ↦ 3 * S.F1 p) (wC 4) -
    wScale (fun p ↦ partialX S.F2 p / S.F2 p) (wC 0) -
    wScale (fun p ↦ partialY S.F2 p / S.F2 p) (wC 1) -
    wScale (fun p ↦ partialU S.F2 p / S.F2 p) (wC 2) -
    wScale (fun p ↦ 3 * S.F30 p / S.F2 p) (wC 5) - wC 6

lemma contDiffOn_wTauY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauY Ω := by
  have h2x := contDiffOn_partialX hΩ S.contDiffOn_F2
  have h2y := contDiffOn_partialY hΩ S.contDiffOn_F2
  have h2u := contDiffOn_partialU hΩ S.contDiffOn_F2
  refine (((((((contDiffOn_wC 3 Ω).const_smul (2 : ℝ)).add
    (contDiffOn_wScale (contDiffOn_const.mul S.contDiffOn_F1) (contDiffOn_wC 4 Ω))).sub
    (contDiffOn_wScale (h2x.div S.contDiffOn_F2 S.F2_ne_zero) (contDiffOn_wC 0 Ω))).sub
    (contDiffOn_wScale (h2y.div S.contDiffOn_F2 S.F2_ne_zero) (contDiffOn_wC 1 Ω))).sub
    (contDiffOn_wScale (h2u.div S.contDiffOn_F2 S.F2_ne_zero) (contDiffOn_wC 2 Ω))).sub
    (contDiffOn_wScale ((contDiffOn_const.mul S.contDiffOn_F30).div S.contDiffOn_F2 S.F2_ne_zero)
      (contDiffOn_wC 5 Ω))).sub (contDiffOn_wC 6 Ω)

lemma wTauY_vanish : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → S.wTauY p i = 0 :=
  wSub_vanish (wSub_vanish (wSub_vanish (wSub_vanish (wSub_vanish
    (wAdd_vanish (wConstSmul_vanish _ (wC_vanish (by decide) Ω))
      (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω))) (wC_vanish (by decide) Ω)

theorem partialY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (tauOf V) p = evalCoeff S.wTauY V p := by
  have hF2 : S.F2 p ≠ 0 := S.F2_ne_zero p hp
  rw [S.eq216 hΩ hV hp]
  simp only [wTauY, evalCoeff_sub, evalCoeff_add, evalCoeff_constSmul, evalCoeff_wScale,
    evalCoeff_wC, initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5, initialTaylorCoeffs_6]
  field_simp [hF2]

/-- Smooth linear weight for `ξ_y` (`eq218`). -/
noncomputable def wXiY : BasePt → Fin 10 → ℝ :=
  wScale S.F1 (wC 3) + wScale (fun p ↦ S.F1 p ^ 2) (wC 4) - wScale S.F1 S.wTauY -
    wScale (partialX S.F1) (wC 0) - wScale (partialY S.F1) (wC 1) -
    wScale (partialU S.F1) (wC 2) - wScale (fun p ↦ 2 * S.F2 p) (wC 5)

lemma contDiffOn_wXiY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiY Ω := by
  have h1x := contDiffOn_partialX hΩ S.contDiffOn_F1
  have h1y := contDiffOn_partialY hΩ S.contDiffOn_F1
  have h1u := contDiffOn_partialU hΩ S.contDiffOn_F1
  refine ((((((contDiffOn_wScale S.contDiffOn_F1 (contDiffOn_wC 3 Ω)).add
    (contDiffOn_wScale (S.contDiffOn_F1.pow 2) (contDiffOn_wC 4 Ω))).sub
    (contDiffOn_wScale S.contDiffOn_F1 (S.contDiffOn_wTauY hΩ))).sub
    (contDiffOn_wScale h1x (contDiffOn_wC 0 Ω))).sub
    (contDiffOn_wScale h1y (contDiffOn_wC 1 Ω))).sub
    (contDiffOn_wScale h1u (contDiffOn_wC 2 Ω))).sub
    (contDiffOn_wScale (contDiffOn_const.mul S.contDiffOn_F2) (contDiffOn_wC 5 Ω))

lemma wXiY_vanish : ∀ p ∈ Ω, ∀ i : Fin 10, 7 ≤ i.1 → S.wXiY p i = 0 :=
  wSub_vanish (wSub_vanish (wSub_vanish (wSub_vanish (wSub_vanish
    (wAdd_vanish (wScale_vanish _ (wC_vanish (by decide) Ω))
      (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ S.wTauY_vanish))
    (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω)))
    (wScale_vanish _ (wC_vanish (by decide) Ω))) (wScale_vanish _ (wC_vanish (by decide) Ω))

theorem partialY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (xiOf V) p = evalCoeff S.wXiY V p := by
  rw [S.eq218 hΩ hV hp, S.partialY_tau_eq_evalCoeff hΩ hV hp]
  simp only [wXiY, evalCoeff_sub, evalCoeff_add, evalCoeff_wScale, evalCoeff_wC,
    initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5]

/-! ### 3. Explicit second-order partial derivatives `(220)`–`(225)`, `(228)`–`(234)` -/

private lemma partialX_mul_open {f g : BasePt → ℝ} {p : BasePt} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiff ℝ ∞ g) (hp : p ∈ Ω) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p :=
  partialX_mul (differentiableAt_of_contDiffOn hΩ hf hp) (hg.differentiable (by simp) p)

private lemma partialY_mul_open {f g : BasePt → ℝ} {p : BasePt} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiff ℝ ∞ g) (hp : p ∈ Ω) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p :=
  partialY_mul (differentiableAt_of_contDiffOn hΩ hf hp) (hg.differentiable (by simp) p)

private lemma partialU_mul_open {f g : BasePt → ℝ} {p : BasePt} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiff ℝ ∞ g) (hp : p ∈ Ω) :
    partialU (fun q ↦ f q * g q) p = partialU f p * g p + f p * partialU g p :=
  partialU_mul (differentiableAt_of_contDiffOn hΩ hf hp) (hg.differentiable (by simp) p)

/-- Equation `(220)` (``): `τ_xu = (∂_x rTauU) τ_x + rTauU τ_xx` on `Ω`. -/
theorem eq220 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (tauOf V)) p =
      partialX S.rTauU p * partialX (tauOf V) p +
        S.rTauU p * partialX (partialX (tauOf V)) p := by
  have hτ := isSmooth_contDiff_tauOf hV.1
  have heq : ∀ q ∈ Ω, partialU (tauOf V) q = S.rTauU q * partialX (tauOf V) q := fun q hq ↦
    S.eq215 hΩ hV hq
  rw [partialX_congr_open hΩ heq hp,
    partialX_mul_open hΩ S.contDiffOn_rTauU (contDiff_partialX hτ) hp]

/-- Clairaut companion to `(220)`: `τ_ux = τ_xu` on `Ω`. -/
theorem eq220_ux (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialX (tauOf V)) p =
      partialX S.rTauU p * partialX (tauOf V) p +
        S.rTauU p * partialX (partialX (tauOf V)) p := by
  rw [partialU_partialX_eq (isSmooth_contDiff_tauOf hV.1) p]
  exact S.eq220 hΩ hV hp

/-- Equation `(221)` (``): `τ_uu = (∂_u rTauU) τ_x + rTauU τ_xu` on `Ω`. -/
theorem eq221 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (tauOf V)) p =
      partialU S.rTauU p * partialX (tauOf V) p +
        S.rTauU p * partialX (partialU (tauOf V)) p := by
  have hτ := isSmooth_contDiff_tauOf hV.1
  have heq : ∀ q ∈ Ω, partialU (tauOf V) q = S.rTauU q * partialX (tauOf V) q := fun q hq ↦
    S.eq215 hΩ hV hq
  rw [partialU_congr_open hΩ heq hp,
    partialU_mul_open hΩ S.contDiffOn_rTauU (contDiff_partialX hτ) hp,
    partialU_partialX_eq hτ p]

/-- Equation `(222)` (``): `ξ_xu` in terms of `(τ_u, τ_x, τ_xu, τ_xx)` on `Ω`. -/
theorem eq222 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (xiOf V)) p =
      -partialX S.F1 p * partialU (tauOf V) p - S.F1 p * partialX (partialU (tauOf V)) p -
        2 * partialX S.F2 p * partialX (tauOf V) p -
        2 * S.F2 p * partialX (partialX (tauOf V)) p := by
  have hτ := isSmooth_contDiff_tauOf hV.1
  have dτx : DifferentiableAt ℝ (partialX (tauOf V)) p :=
    (contDiff_partialX hτ).differentiable (by simp) p
  have dτu : DifferentiableAt ℝ (partialU (tauOf V)) p :=
    (contDiff_partialU hτ).differentiable (by simp) p
  have dF1 : DifferentiableAt ℝ S.F1 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have dF2 : DifferentiableAt ℝ S.F2 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F2 hp
  have h1 : DifferentiableAt ℝ (fun q ↦ -S.F1 q * partialU (tauOf V) q) p :=
    (DifferentiableAt.fun_neg dF1).fun_mul dτu
  have h2 : DifferentiableAt ℝ (fun q ↦ (2 * S.F2 q) * partialX (tauOf V) q) p :=
    (dF2.const_mul 2).fun_mul dτx
  have heq : ∀ q ∈ Ω, partialU (xiOf V) q =
      (-S.F1 q * partialU (tauOf V) q) - ((2 * S.F2 q) * partialX (tauOf V) q) :=
    fun q hq ↦ S.eq217 hΩ hV hq
  rw [partialX_congr_open hΩ heq hp, partialX_sub h1 h2,
    partialX_mul (DifferentiableAt.fun_neg dF1) dτu, partialX_neg,
    partialX_mul (dF2.const_mul 2) dτx, partialX_smul]
  ring

/-- Clairaut companion to `(222)`: `ξ_ux = ξ_xu` on `Ω`. -/
theorem eq222_ux (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialX (xiOf V)) p =
      -partialX S.F1 p * partialU (tauOf V) p - S.F1 p * partialX (partialU (tauOf V)) p -
        2 * partialX S.F2 p * partialX (tauOf V) p -
        2 * S.F2 p * partialX (partialX (tauOf V)) p := by
  rw [partialU_partialX_eq (isSmooth_contDiff_xiOf hV.1) p]
  exact S.eq222 hΩ hV hp

/-- Equation `(223)` (``): `ξ_uu` in terms of `(τ_u, τ_x, τ_uu, τ_xu)` on `Ω`. -/
theorem eq223 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (xiOf V)) p =
      -partialU S.F1 p * partialU (tauOf V) p - S.F1 p * partialU (partialU (tauOf V)) p -
        2 * partialU S.F2 p * partialX (tauOf V) p -
        2 * S.F2 p * partialX (partialU (tauOf V)) p := by
  have hτ := isSmooth_contDiff_tauOf hV.1
  have dτx : DifferentiableAt ℝ (partialX (tauOf V)) p :=
    (contDiff_partialX hτ).differentiable (by simp) p
  have dτu : DifferentiableAt ℝ (partialU (tauOf V)) p :=
    (contDiff_partialU hτ).differentiable (by simp) p
  have dF1 : DifferentiableAt ℝ S.F1 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have dF2 : DifferentiableAt ℝ S.F2 p := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F2 hp
  have h1 : DifferentiableAt ℝ (fun q ↦ -S.F1 q * partialU (tauOf V) q) p :=
    (DifferentiableAt.fun_neg dF1).fun_mul dτu
  have h2 : DifferentiableAt ℝ (fun q ↦ (2 * S.F2 q) * partialX (tauOf V) q) p :=
    (dF2.const_mul 2).fun_mul dτx
  have heq : ∀ q ∈ Ω, partialU (xiOf V) q =
      (-S.F1 q * partialU (tauOf V) q) - ((2 * S.F2 q) * partialX (tauOf V) q) :=
    fun q hq ↦ S.eq217 hΩ hV hq
  rw [partialU_congr_open hΩ heq hp, partialU_sub h1 h2,
    partialU_mul (DifferentiableAt.fun_neg dF1) dτu, partialU_neg,
    partialU_mul (dF2.const_mul 2) dτx, partialU_smul, partialU_partialX_eq hτ p]
  ring

/-- Equation `(224)` (``): `φ_xy = F₁_x φ_x + F₁ φ_xx` on `Ω`. -/
theorem eq224 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (phiOf V)) p =
      partialX S.F1 p * partialX (phiOf V) p + S.F1 p * partialX (partialX (phiOf V)) p := by
  have hφ := isSmooth_contDiff_phiOf hV.1
  exact (partialX_congr_open hΩ (fun q hq ↦ S.eq219 hΩ hV hq) hp).trans
    (partialX_mul_open hΩ S.contDiffOn_F1 (contDiff_partialX hφ) hp)

/-- Clairaut companion to `(224)`: `φ_yx = φ_xy` on `Ω`. -/
theorem eq224_yx (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialX (phiOf V)) p =
      partialX S.F1 p * partialX (phiOf V) p + S.F1 p * partialX (partialX (phiOf V)) p := by
  rw [partialY_partialX_eq (isSmooth_contDiff_phiOf hV.1) p]
  exact S.eq224 hΩ hV hp

/-- Equation `(225)` (``): `φ_yy = F₁_y φ_x + F₁ φ_xy` on `Ω`. -/
theorem eq225 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (phiOf V)) p =
      partialY S.F1 p * partialX (phiOf V) p + S.F1 p * partialX (partialY (phiOf V)) p := by
  have hφ := isSmooth_contDiff_phiOf hV.1
  rw [partialY_congr_open hΩ (fun q hq ↦ S.eq219 hΩ hV hq) hp,
    partialY_mul_open hΩ S.contDiffOn_F1 (contDiff_partialX hφ) hp, partialY_partialX_eq hφ p]

/-- Equation `(229)` (``): `φ_yu = F₁_u φ_x + F₁ φ_xu` on `Ω`. -/
theorem eq229 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (phiOf V)) p =
      partialU S.F1 p * partialX (phiOf V) p + S.F1 p * partialX (partialU (phiOf V)) p := by
  have hφ := isSmooth_contDiff_phiOf hV.1
  rw [← partialU_partialY_eq hφ p, partialU_congr_open hΩ (fun q hq ↦ S.eq219 hΩ hV hq) hp,
    partialU_mul_open hΩ S.contDiffOn_F1 (contDiff_partialX hφ) hp, partialU_partialX_eq hφ p]

/-- Clairaut companion to `(229)`: `φ_uy = φ_yu` on `Ω`. -/
theorem eq229_uy (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialY (phiOf V)) p =
      partialU S.F1 p * partialX (phiOf V) p + S.F1 p * partialX (partialU (phiOf V)) p := by
  rw [partialU_partialY_eq (isSmooth_contDiff_phiOf hV.1) p]
  exact S.eq229 hΩ hV hp

private lemma dir_add {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p)
    {a b : BasePt → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D (fun q ↦ a q + b q) p = D a p + D b p := by
  rw [← hD _ (DifferentiableAt.fun_add ha hb), ← hD _ ha, ← hD _ hb,
    fderiv_fun_add ha hb, FunLike.coe_add]
  rfl

private lemma dir_sub {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p)
    {a b : BasePt → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D (fun q ↦ a q - b q) p = D a p - D b p := by
  rw [← hD _ (DifferentiableAt.fun_sub ha hb), ← hD _ ha, ← hD _ hb,
    fderiv_fun_sub ha hb, FunLike.coe_sub]
  rfl

private lemma dir_mul {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p)
    {a b : BasePt → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    D (fun q ↦ a q * b q) p = D a p * b p + a p * D b p := by
  rw [← hD _ (DifferentiableAt.fun_mul ha hb), ← hD _ ha, ← hD _ hb, fderiv_fun_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dir_neg {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p)
    {a : BasePt → ℝ} (ha : DifferentiableAt ℝ a p) :
    D (fun q ↦ -a q) p = -D a p := by
  rw [← hD _ (DifferentiableAt.fun_neg ha), ← hD _ ha, fderiv_fun_neg]
  rfl

private lemma dir_const {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p) (c : ℝ) :
    D (fun _ : BasePt ↦ c) p = 0 := by
  rw [← hD _ (differentiableAt_const c)]
  simp

private lemma dir_cmul {p : BasePt} {D : (BasePt → ℝ) → BasePt → ℝ} {δ : BasePt}
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p)
    (c : ℝ) {a : BasePt → ℝ} (ha : DifferentiableAt ℝ a p) :
    D (fun q ↦ c * a q) p = c * D a p := by
  rw [← hD _ (ha.const_mul c), ← hD _ ha, fderiv_const_mul ha]
  rfl

private lemma fderiv_eq216_dir (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω)
    (D : (BasePt → ℝ) → BasePt → ℝ) (δ : BasePt)
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p) :
    D (partialY (tauOf V)) p =
      2 * D (partialX (xiOf V)) p + 3 * D S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * D (partialX (tauOf V)) p -
        D (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * D (xiOf V) p -
        D (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * D (tauOf V) p -
        D (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * D (phiOf V) p -
        D (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * D (partialX (phiOf V)) p - D (partialU (phiOf V)) p := by
  have heq : ∀ q ∈ Ω, partialY (tauOf V) q = evalCoeff S.wTauY V q := fun q hq ↦
    S.partialY_tau_eq_evalCoeff hΩ hV hq
  have hd := dir_evalCoeff_partial_eq hΩ hV.1 (S.contDiffOn_wTauY hΩ) heq hp D δ hD
  have h2x := contDiffOn_partialX hΩ S.contDiffOn_F2
  have h2y := contDiffOn_partialY hΩ S.contDiffOn_F2
  have h2u := contDiffOn_partialU hΩ S.contDiffOn_F2
  have h3F30 : ContDiffOn ℝ ∞ (fun q ↦ 3 * S.F30 q) Ω := contDiffOn_const.mul S.contDiffOn_F30
  have dF1 := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have da0 : DifferentiableAt ℝ (fun q ↦ partialX S.F2 q / S.F2 q) p :=
    differentiableAt_of_contDiffOn hΩ (h2x.div S.contDiffOn_F2 S.F2_ne_zero) hp
  have da1 : DifferentiableAt ℝ (fun q ↦ partialY S.F2 q / S.F2 q) p :=
    differentiableAt_of_contDiffOn hΩ (h2y.div S.contDiffOn_F2 S.F2_ne_zero) hp
  have da2 : DifferentiableAt ℝ (fun q ↦ partialU S.F2 q / S.F2 q) p :=
    differentiableAt_of_contDiffOn hΩ (h2u.div S.contDiffOn_F2 S.F2_ne_zero) hp
  have da5 : DifferentiableAt ℝ (fun q ↦ 3 * S.F30 q / S.F2 q) p :=
    differentiableAt_of_contDiffOn hΩ (h3F30.div S.contDiffOn_F2 S.F2_ne_zero) hp
  rw [hd, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    wTauY, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    wScale_apply, wC_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    initialTaylorCoeffs_0, initialTaylorCoeffs_1, initialTaylorCoeffs_2,
    initialTaylorCoeffs_3, initialTaylorCoeffs_4, initialTaylorCoeffs_5,
    initialTaylorCoeffs_6, initialTaylorCoeffs_7, initialTaylorCoeffs_8,
    initialTaylorCoeffs_9, mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_add, zero_sub]
  rw [dir_neg hD da0, dir_neg hD da1, dir_neg hD da2, dir_const hD 2, dir_cmul hD 3 dF1,
    dir_neg hD da5, dir_const hD (-1), dir_const hD 0]
  ring

/-- Equation `(228)` (``): `τ_xy` in terms of `C` and `φ_xu` on `Ω`. -/
theorem eq228 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (tauOf V)) p =
      2 * partialX (partialX (xiOf V)) p + 3 * partialX S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * partialX (partialX (tauOf V)) p -
        partialX (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * partialX (xiOf V) p -
        partialX (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * partialX (tauOf V) p -
        partialX (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * partialX (phiOf V) p -
        partialX (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * partialX (partialX (phiOf V)) p -
        partialX (partialU (phiOf V)) p :=
  S.fderiv_eq216_dir hΩ hV hp partialX (Pi.single 0 1, 0) fun _ hg ↦ fderiv_partialX_eq hg

/-- Clairaut companion to `(228)`: `τ_yx = τ_xy` on `Ω`. -/
theorem eq228_yx (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialX (tauOf V)) p =
      2 * partialX (partialX (xiOf V)) p + 3 * partialX S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * partialX (partialX (tauOf V)) p -
        partialX (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * partialX (xiOf V) p -
        partialX (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * partialX (tauOf V) p -
        partialX (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * partialX (phiOf V) p -
        partialX (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * partialX (partialX (phiOf V)) p -
        partialX (partialU (phiOf V)) p := by
  rw [partialY_partialX_eq (isSmooth_contDiff_tauOf hV.1) p]
  exact S.eq228 hΩ hV hp

/-- Equation `(231)` (``): `τ_yy` on `Ω`. -/
theorem eq231 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (tauOf V)) p =
      2 * partialX (partialY (xiOf V)) p + 3 * partialY S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * partialX (partialY (tauOf V)) p -
        partialY (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * partialY (xiOf V) p -
        partialY (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * partialY (tauOf V) p -
        partialY (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * partialY (phiOf V) p -
        partialY (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * partialX (partialY (phiOf V)) p -
        partialY (partialU (phiOf V)) p := by
  have h := S.fderiv_eq216_dir hΩ hV hp partialY (Pi.single 1 1, 0) fun _ hg ↦ fderiv_partialY_eq hg
  rw [partialY_partialX_eq (isSmooth_contDiff_xiOf hV.1) p,
    partialY_partialX_eq (isSmooth_contDiff_tauOf hV.1) p,
    partialY_partialX_eq (isSmooth_contDiff_phiOf hV.1) p] at h
  exact h

/-- Equation `(232)` (``): `τ_yu` on `Ω`. -/
theorem eq232 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (tauOf V)) p =
      2 * partialX (partialU (xiOf V)) p + 3 * partialU S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * partialX (partialU (tauOf V)) p -
        partialU (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * partialU (xiOf V) p -
        partialU (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * partialU (tauOf V) p -
        partialU (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * partialU (phiOf V) p -
        partialU (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * partialX (partialU (phiOf V)) p -
        partialU (partialU (phiOf V)) p := by
  have h := S.fderiv_eq216_dir hΩ hV hp partialU (0, 1) fun _ hg ↦ fderiv_partialU_eq hg
  rw [partialU_partialY_eq (isSmooth_contDiff_tauOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_xiOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_tauOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_phiOf hV.1) p] at h
  exact h

/-- Clairaut companion to `(232)`: `τ_uy = τ_yu` on `Ω`. -/
theorem eq232_uy (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialY (tauOf V)) p =
      2 * partialX (partialU (xiOf V)) p + 3 * partialU S.F1 p * partialX (tauOf V) p +
        3 * S.F1 p * partialX (partialU (tauOf V)) p -
        partialU (fun q ↦ partialX S.F2 q / S.F2 q) p * xiOf V p -
        (partialX S.F2 p / S.F2 p) * partialU (xiOf V) p -
        partialU (fun q ↦ partialY S.F2 q / S.F2 q) p * tauOf V p -
        (partialY S.F2 p / S.F2 p) * partialU (tauOf V) p -
        partialU (fun q ↦ partialU S.F2 q / S.F2 q) p * phiOf V p -
        (partialU S.F2 p / S.F2 p) * partialU (phiOf V) p -
        partialU (fun q ↦ 3 * S.F30 q / S.F2 q) p * partialX (phiOf V) p -
        (3 * S.F30 p / S.F2 p) * partialX (partialU (phiOf V)) p -
        partialU (partialU (phiOf V)) p := by
  rw [partialU_partialY_eq (isSmooth_contDiff_tauOf hV.1) p]
  exact S.eq232 hΩ hV hp

private lemma fderiv_eq218_dir (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω)
    (D : (BasePt → ℝ) → BasePt → ℝ) (δ : BasePt)
    (hD : ∀ g : BasePt → ℝ, DifferentiableAt ℝ g p → fderiv ℝ g p δ = D g p) :
    D (partialY (xiOf V)) p =
      D S.F1 p * partialX (xiOf V) p + S.F1 p * D (partialX (xiOf V)) p +
        D (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * D (partialX (tauOf V)) p -
        D S.F1 p * partialY (tauOf V) p - S.F1 p * D (partialY (tauOf V)) p -
        D (partialX S.F1) p * xiOf V p - partialX S.F1 p * D (xiOf V) p -
        D (partialY S.F1) p * tauOf V p - partialY S.F1 p * D (tauOf V) p -
        D (partialU S.F1) p * phiOf V p - partialU S.F1 p * D (phiOf V) p -
        2 * D S.F2 p * partialX (phiOf V) p - 2 * S.F2 p * D (partialX (phiOf V)) p := by
  have hξ := isSmooth_contDiff_xiOf hV.1
  have hτ := isSmooth_contDiff_tauOf hV.1
  have hφ := isSmooth_contDiff_phiOf hV.1
  have dF1 := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F1 hp
  have dF2 := differentiableAt_of_contDiffOn hΩ S.contDiffOn_F2 hp
  have dF1x := differentiableAt_of_contDiffOn hΩ (contDiffOn_partialX hΩ S.contDiffOn_F1) hp
  have dF1y := differentiableAt_of_contDiffOn hΩ (contDiffOn_partialY hΩ S.contDiffOn_F1) hp
  have dF1u := differentiableAt_of_contDiffOn hΩ (contDiffOn_partialU hΩ S.contDiffOn_F1) hp
  have dξ : DifferentiableAt ℝ (xiOf V) p := hξ.differentiable (by simp) p
  have dτ : DifferentiableAt ℝ (tauOf V) p := hτ.differentiable (by simp) p
  have dφ : DifferentiableAt ℝ (phiOf V) p := hφ.differentiable (by simp) p
  have dξx : DifferentiableAt ℝ (partialX (xiOf V)) p :=
    (contDiff_partialX hξ).differentiable (by simp) p
  have dτx : DifferentiableAt ℝ (partialX (tauOf V)) p :=
    (contDiff_partialX hτ).differentiable (by simp) p
  have dτy : DifferentiableAt ℝ (partialY (tauOf V)) p :=
    (contDiff_partialY hτ).differentiable (by simp) p
  have dφx : DifferentiableAt ℝ (partialX (phiOf V)) p :=
    (contDiff_partialX hφ).differentiable (by simp) p
  have hF1sq_eq : (fun q ↦ S.F1 q ^ 2) = fun q ↦ S.F1 q * S.F1 q :=
    funext fun q ↦ sq (S.F1 q)
  have heq : partialY (xiOf V) =ᶠ[𝓝 p] fun q ↦
      S.F1 q * partialX (xiOf V) q + (S.F1 q * S.F1 q) * partialX (tauOf V) q -
        S.F1 q * partialY (tauOf V) q - partialX S.F1 q * xiOf V q -
        partialY S.F1 q * tauOf V q - partialU S.F1 q * phiOf V q -
        (2 * S.F2 q) * partialX (phiOf V) q :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun q hq ↦ by
      rw [S.eq218 hΩ hV hq]; ring
  have dF1sq : DifferentiableAt ℝ (fun q ↦ S.F1 q * S.F1 q) p :=
    DifferentiableAt.fun_mul dF1 dF1
  have d2F2 : DifferentiableAt ℝ (fun q ↦ 2 * S.F2 q) p := dF2.const_mul 2
  have t1 : DifferentiableAt ℝ (fun q ↦ S.F1 q * partialX (xiOf V) q) p :=
    DifferentiableAt.fun_mul dF1 dξx
  have t2 : DifferentiableAt ℝ (fun q ↦ (S.F1 q * S.F1 q) * partialX (tauOf V) q) p :=
    DifferentiableAt.fun_mul dF1sq dτx
  have t3 : DifferentiableAt ℝ (fun q ↦ S.F1 q * partialY (tauOf V) q) p :=
    DifferentiableAt.fun_mul dF1 dτy
  have t4 : DifferentiableAt ℝ (fun q ↦ partialX S.F1 q * xiOf V q) p :=
    DifferentiableAt.fun_mul dF1x dξ
  have t5 : DifferentiableAt ℝ (fun q ↦ partialY S.F1 q * tauOf V q) p :=
    DifferentiableAt.fun_mul dF1y dτ
  have t6 : DifferentiableAt ℝ (fun q ↦ partialU S.F1 q * phiOf V q) p :=
    DifferentiableAt.fun_mul dF1u dφ
  have t7 : DifferentiableAt ℝ (fun q ↦ (2 * S.F2 q) * partialX (phiOf V) q) p :=
    DifferentiableAt.fun_mul d2F2 dφx
  have s12 := DifferentiableAt.fun_add t1 t2
  have s13 := DifferentiableAt.fun_sub s12 t3
  have s14 := DifferentiableAt.fun_sub s13 t4
  have s15 := DifferentiableAt.fun_sub s14 t5
  have s16 := DifferentiableAt.fun_sub s15 t6
  have s17 := DifferentiableAt.fun_sub s16 t7
  have hLHS : D (partialY (xiOf V)) p =
      D (fun q ↦ S.F1 q * partialX (xiOf V) q + (S.F1 q * S.F1 q) * partialX (tauOf V) q -
        S.F1 q * partialY (tauOf V) q - partialX S.F1 q * xiOf V q -
        partialY S.F1 q * tauOf V q - partialU S.F1 q * phiOf V q -
        (2 * S.F2 q) * partialX (phiOf V) q) p := by
    rw [← hD _ ((contDiff_partialY hξ).differentiable (by simp) p), heq.fderiv_eq]
    exact hD _ s17
  rw [hLHS, dir_sub hD s16 t7, dir_sub hD s15 t6, dir_sub hD s14 t5, dir_sub hD s13 t4,
    dir_sub hD s12 t3, dir_add hD t1 t2, dir_mul hD dF1 dξx, dir_mul hD dF1sq dτx,
    dir_mul hD dF1 dτy, dir_mul hD dF1x dξ, dir_mul hD dF1y dτ, dir_mul hD dF1u dφ,
    dir_mul hD d2F2 dφx, dir_cmul hD 2 dF2, hF1sq_eq]
  ring

/-- Equation `(230)` (``): `ξ_xy` on `Ω`. -/
theorem eq230 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (xiOf V)) p =
      partialX S.F1 p * partialX (xiOf V) p + S.F1 p * partialX (partialX (xiOf V)) p +
        partialX (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * partialX (partialX (tauOf V)) p -
        partialX S.F1 p * partialY (tauOf V) p - S.F1 p * partialX (partialY (tauOf V)) p -
        partialX (partialX S.F1) p * xiOf V p - partialX S.F1 p * partialX (xiOf V) p -
        partialX (partialY S.F1) p * tauOf V p - partialY S.F1 p * partialX (tauOf V) p -
        partialX (partialU S.F1) p * phiOf V p - partialU S.F1 p * partialX (phiOf V) p -
        2 * partialX S.F2 p * partialX (phiOf V) p -
        2 * S.F2 p * partialX (partialX (phiOf V)) p :=
  S.fderiv_eq218_dir hΩ hV hp partialX (Pi.single 0 1, 0) fun _ hg ↦ fderiv_partialX_eq hg

/-- Clairaut companion to `(230)`: `ξ_yx = ξ_xy` on `Ω`. -/
theorem eq230_yx (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialX (xiOf V)) p =
      partialX S.F1 p * partialX (xiOf V) p + S.F1 p * partialX (partialX (xiOf V)) p +
        partialX (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * partialX (partialX (tauOf V)) p -
        partialX S.F1 p * partialY (tauOf V) p - S.F1 p * partialX (partialY (tauOf V)) p -
        partialX (partialX S.F1) p * xiOf V p - partialX S.F1 p * partialX (xiOf V) p -
        partialX (partialY S.F1) p * tauOf V p - partialY S.F1 p * partialX (tauOf V) p -
        partialX (partialU S.F1) p * phiOf V p - partialU S.F1 p * partialX (phiOf V) p -
        2 * partialX S.F2 p * partialX (phiOf V) p -
        2 * S.F2 p * partialX (partialX (phiOf V)) p := by
  rw [partialY_partialX_eq (isSmooth_contDiff_xiOf hV.1) p]
  exact S.eq230 hΩ hV hp

/-- Equation `(233)` (``): `ξ_yy` on `Ω`. -/
theorem eq233 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (xiOf V)) p =
      partialY S.F1 p * partialX (xiOf V) p + S.F1 p * partialX (partialY (xiOf V)) p +
        partialY (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * partialX (partialY (tauOf V)) p -
        partialY S.F1 p * partialY (tauOf V) p - S.F1 p * partialY (partialY (tauOf V)) p -
        partialY (partialX S.F1) p * xiOf V p - partialX S.F1 p * partialY (xiOf V) p -
        partialY (partialY S.F1) p * tauOf V p - partialY S.F1 p * partialY (tauOf V) p -
        partialY (partialU S.F1) p * phiOf V p - partialU S.F1 p * partialY (phiOf V) p -
        2 * partialY S.F2 p * partialX (phiOf V) p -
        2 * S.F2 p * partialX (partialY (phiOf V)) p := by
  have h := S.fderiv_eq218_dir hΩ hV hp partialY (Pi.single 1 1, 0) fun _ hg ↦ fderiv_partialY_eq hg
  rw [partialY_partialX_eq (isSmooth_contDiff_xiOf hV.1) p,
    partialY_partialX_eq (isSmooth_contDiff_tauOf hV.1) p,
    partialY_partialX_eq (isSmooth_contDiff_phiOf hV.1) p] at h
  exact h

/-- Equation `(234)` (``): `ξ_yu` on `Ω`. -/
theorem eq234 (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (xiOf V)) p =
      partialU S.F1 p * partialX (xiOf V) p + S.F1 p * partialX (partialU (xiOf V)) p +
        partialU (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * partialX (partialU (tauOf V)) p -
        partialU S.F1 p * partialY (tauOf V) p - S.F1 p * partialY (partialU (tauOf V)) p -
        partialU (partialX S.F1) p * xiOf V p - partialX S.F1 p * partialU (xiOf V) p -
        partialU (partialY S.F1) p * tauOf V p - partialY S.F1 p * partialU (tauOf V) p -
        partialU (partialU S.F1) p * phiOf V p - partialU S.F1 p * partialU (phiOf V) p -
        2 * partialU S.F2 p * partialX (phiOf V) p -
        2 * S.F2 p * partialX (partialU (phiOf V)) p := by
  have h := S.fderiv_eq218_dir hΩ hV hp partialU (0, 1) fun _ hg ↦ fderiv_partialU_eq hg
  rw [partialU_partialY_eq (isSmooth_contDiff_xiOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_xiOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_tauOf hV.1) p,
    partialU_partialX_eq (isSmooth_contDiff_phiOf hV.1) p,
    partialU_partialY_eq (isSmooth_contDiff_tauOf hV.1) p] at h
  exact h

/-- Clairaut companion to `(234)`: `ξ_uy = ξ_yu` on `Ω`. -/
theorem eq234_uy (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialY (xiOf V)) p =
      partialU S.F1 p * partialX (xiOf V) p + S.F1 p * partialX (partialU (xiOf V)) p +
        partialU (fun q ↦ S.F1 q ^ 2) p * partialX (tauOf V) p +
        S.F1 p ^ 2 * partialX (partialU (tauOf V)) p -
        partialU S.F1 p * partialY (tauOf V) p - S.F1 p * partialY (partialU (tauOf V)) p -
        partialU (partialX S.F1) p * xiOf V p - partialX S.F1 p * partialU (xiOf V) p -
        partialU (partialY S.F1) p * tauOf V p - partialY S.F1 p * partialU (tauOf V) p -
        partialU (partialU S.F1) p * phiOf V p - partialU S.F1 p * partialU (phiOf V) p -
        2 * partialU S.F2 p * partialX (phiOf V) p -
        2 * S.F2 p * partialX (partialU (phiOf V)) p := by
  rw [partialU_partialY_eq (isSmooth_contDiff_xiOf hV.1) p]
  exact S.eq234 hΩ hV hp

/-! ### 4. Smooth `C^∞(Ω)` linear weights for all second-order partial derivatives -/

/-- Smooth linear weight for `φ_xu` (`eq226`). -/
noncomputable def wPhiXU : BasePt → Fin 10 → ℝ :=
  wC 7 + wScale S.F1 (wC 8) + wScale (fun p ↦ 2 * partialX S.F1 p) (wC 4)

lemma contDiffOn_wPhiXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXU Ω :=
  ((contDiffOn_wC 7 Ω).add (contDiffOn_wScale S.contDiffOn_F1 (contDiffOn_wC 8 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul (contDiffOn_partialX hΩ S.contDiffOn_F1))
      (contDiffOn_wC 4 Ω))

theorem partialXU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (phiOf V)) p = evalCoeff S.wPhiXU V p := by
  rw [S.eq226 hΩ hV hp]
  simp only [wPhiXU, evalCoeff_add, evalCoeff_wScale, evalCoeff_wC, initialTaylorCoeffs_4,
    initialTaylorCoeffs_7, initialTaylorCoeffs_8]

/-- Transition rows `∂_x (C · i)` for the first seven initial Taylor coefficients `i < 7`. -/
noncomputable def first7DerivX : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨0, _⟩ => wC 3
  | ⟨1, _⟩ => wC 4
  | ⟨2, _⟩ => wC 5
  | ⟨3, _⟩ => wC 7
  | ⟨4, _⟩ => wC 8
  | ⟨5, _⟩ => wC 9
  | ⟨6, _⟩ => S.wPhiXU
  | _ => 0

lemma contDiffOn_first7DerivX (hΩ : IsOpen Ω) (i : Fin 10) :
    ContDiffOn ℝ ∞ (S.first7DerivX i) Ω := by
  fin_cases i
  · exact contDiffOn_wC 3 Ω
  · exact contDiffOn_wC 4 Ω
  · exact contDiffOn_wC 5 Ω
  · exact contDiffOn_wC 7 Ω
  · exact contDiffOn_wC 8 Ω
  · exact contDiffOn_wC 9 Ω
  · exact S.contDiffOn_wPhiXU hΩ
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma partialX_first7_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω)
    (i : Fin 10) (hi : i.1 < 7) :
    partialX (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.first7DerivX i) V p := by
  fin_cases i
  · exact (evalCoeff_wC 3 V p).symm
  · exact (evalCoeff_wC 4 V p).symm
  · exact (evalCoeff_wC 5 V p).symm
  · exact (evalCoeff_wC 7 V p).symm
  · exact (evalCoeff_wC 8 V p).symm
  · exact (evalCoeff_wC 9 V p).symm
  · exact S.partialXU_phi_eq_evalCoeff hΩ hV hp
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- Smooth linear weight for `τ_xu` (`eq220`). -/
noncomputable def wTauXU : BasePt → Fin 10 → ℝ := stepWeight partialX S.first7DerivX S.wTauU

lemma contDiffOn_wTauXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_first7DerivX hΩ)
    S.contDiffOn_wTauU

theorem partialXU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (tauOf V)) p = evalCoeff S.wTauXU V p :=
  partialX_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wTauU S.wTauU_vanish
    (fun _ hq ↦ S.partialU_tau_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialX_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xu` (`eq222`). -/
noncomputable def wXiXU : BasePt → Fin 10 → ℝ := stepWeight partialX S.first7DerivX S.wXiU

lemma contDiffOn_wXiXU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_first7DerivX hΩ)
    S.contDiffOn_wXiU

theorem partialXU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialU (xiOf V)) p = evalCoeff S.wXiXU V p :=
  partialX_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wXiU S.wXiU_vanish
    (fun _ hq ↦ S.partialU_xi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialX_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_uu` (`eq227`). -/
noncomputable def wPhiUU : BasePt → Fin 10 → ℝ :=
  (3 : ℝ) • S.wXiXU + wScale (fun p ↦ 2 * S.F2 p) (wC 8) +
    wScale (fun p ↦ 3 * S.F1 p) S.wTauXU +
    wScale (fun p ↦ 3 * partialU S.F1 p + 4 * partialX S.F2 p) (wC 4) +
    wScale (fun p ↦ 3 * partialX S.F1 p) S.wTauU

lemma contDiffOn_wPhiUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiUU Ω :=
  ((((S.contDiffOn_wXiXU hΩ).const_smul (3 : ℝ)).add
    (contDiffOn_wScale (contDiffOn_const.mul S.contDiffOn_F2) (contDiffOn_wC 8 Ω))).add
    (contDiffOn_wScale (contDiffOn_const.mul S.contDiffOn_F1) (S.contDiffOn_wTauXU hΩ))).add
    (contDiffOn_wScale ((contDiffOn_const.mul (contDiffOn_partialU hΩ S.contDiffOn_F1)).add
      (contDiffOn_const.mul (contDiffOn_partialX hΩ S.contDiffOn_F2))) (contDiffOn_wC 4 Ω)) |>.add
    (contDiffOn_wScale (contDiffOn_const.mul (contDiffOn_partialX hΩ S.contDiffOn_F1))
      S.contDiffOn_wTauU)

theorem partialUU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (phiOf V)) p = evalCoeff S.wPhiUU V p := by
  rw [S.eq227 hΩ hV hp, S.partialXU_xi_eq_evalCoeff hΩ hV hp,
    S.partialXU_tau_eq_evalCoeff hΩ hV hp, S.partialU_tau_eq_evalCoeff hΩ hV hp]
  simp only [wPhiUU, evalCoeff_add, evalCoeff_constSmul, evalCoeff_wScale, evalCoeff_wC,
    initialTaylorCoeffs_4, initialTaylorCoeffs_8]
  ring

/-- Transition rows `∂_u (C · i)` for the first seven initial Taylor coefficients `i < 7`. -/
noncomputable def first7DerivU : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨0, _⟩ => S.wXiU
  | ⟨1, _⟩ => S.wTauU
  | ⟨2, _⟩ => wC 6
  | ⟨3, _⟩ => S.wXiXU
  | ⟨4, _⟩ => S.wTauXU
  | ⟨5, _⟩ => S.wPhiXU
  | ⟨6, _⟩ => S.wPhiUU
  | _ => 0

lemma contDiffOn_first7DerivU (hΩ : IsOpen Ω) (i : Fin 10) :
    ContDiffOn ℝ ∞ (S.first7DerivU i) Ω := by
  fin_cases i
  · exact S.contDiffOn_wXiU
  · exact S.contDiffOn_wTauU
  · exact contDiffOn_wC 6 Ω
  · exact S.contDiffOn_wXiXU hΩ
  · exact S.contDiffOn_wTauXU hΩ
  · exact S.contDiffOn_wPhiXU hΩ
  · exact S.contDiffOn_wPhiUU hΩ
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma partialU_first7_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω)
    (i : Fin 10) (hi : i.1 < 7) :
    partialU (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.first7DerivU i) V p := by
  fin_cases i
  · exact S.partialU_xi_eq_evalCoeff hΩ hV hp
  · exact S.partialU_tau_eq_evalCoeff hΩ hV hp
  · exact (evalCoeff_wC 6 V p).symm
  · change partialU (partialX (xiOf V)) p = evalCoeff S.wXiXU V p
    rw [partialU_partialX_eq (isSmooth_contDiff_xiOf hV.1) p]
    exact S.partialXU_xi_eq_evalCoeff hΩ hV hp
  · change partialU (partialX (tauOf V)) p = evalCoeff S.wTauXU V p
    rw [partialU_partialX_eq (isSmooth_contDiff_tauOf hV.1) p]
    exact S.partialXU_tau_eq_evalCoeff hΩ hV hp
  · change partialU (partialX (phiOf V)) p = evalCoeff S.wPhiXU V p
    rw [partialU_partialX_eq (isSmooth_contDiff_phiOf hV.1) p]
    exact S.partialXU_phi_eq_evalCoeff hΩ hV hp
  · exact S.partialUU_phi_eq_evalCoeff hΩ hV hp
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- Smooth linear weight for `τ_uu` (`eq221`). -/
noncomputable def wTauUU : BasePt → Fin 10 → ℝ := stepWeight partialU S.first7DerivU S.wTauU

lemma contDiffOn_wTauUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_first7DerivU hΩ)
    S.contDiffOn_wTauU

theorem partialUU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (tauOf V)) p = evalCoeff S.wTauUU V p :=
  partialU_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wTauU S.wTauU_vanish
    (fun _ hq ↦ S.partialU_tau_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialU_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_uu` (`eq223`). -/
noncomputable def wXiUU : BasePt → Fin 10 → ℝ := stepWeight partialU S.first7DerivU S.wXiU

lemma contDiffOn_wXiUU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiUU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_first7DerivU hΩ)
    S.contDiffOn_wXiU

theorem partialUU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialU (partialU (xiOf V)) p = evalCoeff S.wXiUU V p :=
  partialU_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wXiU S.wXiU_vanish
    (fun _ hq ↦ S.partialU_xi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialU_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_xy` (`eq224`). -/
noncomputable def wPhiXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.first7DerivX S.wPhiY

lemma contDiffOn_wPhiXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_first7DerivX hΩ)
    S.contDiffOn_wPhiY

theorem partialXY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (phiOf V)) p = evalCoeff S.wPhiXY V p :=
  partialX_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wPhiY S.wPhiY_vanish
    (fun _ hq ↦ S.partialY_phi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialX_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `φ_yu` (`eq229`). -/
noncomputable def wPhiYU : BasePt → Fin 10 → ℝ := stepWeight partialU S.first7DerivU S.wPhiY

lemma contDiffOn_wPhiYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_first7DerivU hΩ)
    S.contDiffOn_wPhiY

theorem partialYU_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (phiOf V)) p = evalCoeff S.wPhiYU V p := by
  rw [← partialU_partialY_eq (isSmooth_contDiff_phiOf hV.1) p]
  exact partialU_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wPhiY S.wPhiY_vanish
    (fun _ hq ↦ S.partialY_phi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialU_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_xy` (`eq228`). -/
noncomputable def wTauXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.first7DerivX S.wTauY

lemma contDiffOn_wTauXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_first7DerivX hΩ)
    (S.contDiffOn_wTauY hΩ)

theorem partialXY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (tauOf V)) p = evalCoeff S.wTauXY V p :=
  partialX_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wTauY hΩ) S.wTauY_vanish
    (fun _ hq ↦ S.partialY_tau_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialX_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_xy` (`eq230`). -/
noncomputable def wXiXY : BasePt → Fin 10 → ℝ := stepWeight partialX S.first7DerivX S.wXiY

lemma contDiffOn_wXiXY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiXY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialX hΩ hg) (S.contDiffOn_first7DerivX hΩ)
    (S.contDiffOn_wXiY hΩ)

theorem partialXY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialX (partialY (xiOf V)) p = evalCoeff S.wXiXY V p :=
  partialX_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wXiY hΩ) S.wXiY_vanish
    (fun _ hq ↦ S.partialY_xi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialX_first7_eq_evalCoeff hΩ hV hq) hp

/-- Transition rows `∂_y (C · i)` for the first seven initial Taylor coefficients `i < 7`. -/
noncomputable def first7DerivY : Fin 10 → BasePt → Fin 10 → ℝ
  | ⟨0, _⟩ => S.wXiY
  | ⟨1, _⟩ => S.wTauY
  | ⟨2, _⟩ => S.wPhiY
  | ⟨3, _⟩ => S.wXiXY
  | ⟨4, _⟩ => S.wTauXY
  | ⟨5, _⟩ => S.wPhiXY
  | ⟨6, _⟩ => S.wPhiYU
  | _ => 0

lemma contDiffOn_first7DerivY (hΩ : IsOpen Ω) (i : Fin 10) :
    ContDiffOn ℝ ∞ (S.first7DerivY i) Ω := by
  fin_cases i
  · exact S.contDiffOn_wXiY hΩ
  · exact S.contDiffOn_wTauY hΩ
  · exact S.contDiffOn_wPhiY
  · exact S.contDiffOn_wXiXY hΩ
  · exact S.contDiffOn_wTauXY hΩ
  · exact S.contDiffOn_wPhiXY hΩ
  · exact S.contDiffOn_wPhiYU hΩ
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma partialY_first7_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω)
    (i : Fin 10) (hi : i.1 < 7) :
    partialY (fun q ↦ initialTaylorCoeffs V q i) p = evalCoeff (S.first7DerivY i) V p := by
  fin_cases i
  · exact S.partialY_xi_eq_evalCoeff hΩ hV hp
  · exact S.partialY_tau_eq_evalCoeff hΩ hV hp
  · exact S.partialY_phi_eq_evalCoeff hΩ hV hp
  · change partialY (partialX (xiOf V)) p = evalCoeff S.wXiXY V p
    rw [partialY_partialX_eq (isSmooth_contDiff_xiOf hV.1) p]
    exact S.partialXY_xi_eq_evalCoeff hΩ hV hp
  · change partialY (partialX (tauOf V)) p = evalCoeff S.wTauXY V p
    rw [partialY_partialX_eq (isSmooth_contDiff_tauOf hV.1) p]
    exact S.partialXY_tau_eq_evalCoeff hΩ hV hp
  · change partialY (partialX (phiOf V)) p = evalCoeff S.wPhiXY V p
    rw [partialY_partialX_eq (isSmooth_contDiff_phiOf hV.1) p]
    exact S.partialXY_phi_eq_evalCoeff hΩ hV hp
  · exact S.partialYU_phi_eq_evalCoeff hΩ hV hp
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- Smooth linear weight for `φ_yy` (`eq225`). -/
noncomputable def wPhiYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.first7DerivY S.wPhiY

lemma contDiffOn_wPhiYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wPhiYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_first7DerivY hΩ)
    S.contDiffOn_wPhiY

theorem partialYY_phi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (phiOf V)) p = evalCoeff S.wPhiYY V p :=
  partialY_evalCoeff_stepWeight7 hΩ hV.1 S.contDiffOn_wPhiY S.wPhiY_vanish
    (fun _ hq ↦ S.partialY_phi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialY_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_yy` (`eq231`). -/
noncomputable def wTauYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.first7DerivY S.wTauY

lemma contDiffOn_wTauYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_first7DerivY hΩ)
    (S.contDiffOn_wTauY hΩ)

theorem partialYY_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (tauOf V)) p = evalCoeff S.wTauYY V p :=
  partialY_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wTauY hΩ) S.wTauY_vanish
    (fun _ hq ↦ S.partialY_tau_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialY_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_yy` (`eq233`). -/
noncomputable def wXiYY : BasePt → Fin 10 → ℝ := stepWeight partialY S.first7DerivY S.wXiY

lemma contDiffOn_wXiYY (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiYY Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialY hΩ hg) (S.contDiffOn_first7DerivY hΩ)
    (S.contDiffOn_wXiY hΩ)

theorem partialYY_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialY (xiOf V)) p = evalCoeff S.wXiYY V p :=
  partialY_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wXiY hΩ) S.wXiY_vanish
    (fun _ hq ↦ S.partialY_xi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialY_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `τ_yu` (`eq232`). -/
noncomputable def wTauYU : BasePt → Fin 10 → ℝ := stepWeight partialU S.first7DerivU S.wTauY

lemma contDiffOn_wTauYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wTauYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_first7DerivU hΩ)
    (S.contDiffOn_wTauY hΩ)

theorem partialYU_tau_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (tauOf V)) p = evalCoeff S.wTauYU V p := by
  rw [← partialU_partialY_eq (isSmooth_contDiff_tauOf hV.1) p]
  exact partialU_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wTauY hΩ) S.wTauY_vanish
    (fun _ hq ↦ S.partialY_tau_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialU_first7_eq_evalCoeff hΩ hV hq) hp

/-- Smooth linear weight for `ξ_yu` (`eq234`). -/
noncomputable def wXiYU : BasePt → Fin 10 → ℝ := stepWeight partialU S.first7DerivU S.wXiY

lemma contDiffOn_wXiYU (hΩ : IsOpen Ω) : ContDiffOn ℝ ∞ S.wXiYU Ω :=
  contDiffOn_stepWeight (fun _ hg ↦ contDiffOn_partialU hΩ hg) (S.contDiffOn_first7DerivU hΩ)
    (S.contDiffOn_wXiY hΩ)

theorem partialYU_xi_eq_evalCoeff (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) {p : BasePt} (hp : p ∈ Ω) :
    partialY (partialU (xiOf V)) p = evalCoeff S.wXiYU V p := by
  rw [← partialU_partialY_eq (isSmooth_contDiff_xiOf hV.1) p]
  exact partialU_evalCoeff_stepWeight7 hΩ hV.1 (S.contDiffOn_wXiY hΩ) S.wXiY_vanish
    (fun _ hq ↦ S.partialY_xi_eq_evalCoeff hΩ hV hq)
    (fun _ hq ↦ S.partialU_first7_eq_evalCoeff hΩ hV hq) hp

end ThirdOrderCRSystem

end Papers.arxiv_2104_11989
