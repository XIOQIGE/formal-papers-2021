module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_15920.VariationalLGL

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Semi-Discrete Single-Element and Periodic Multi-Element Entropy Stability (`arXiv:2110.15920v2`)

Single-element semi-discrete entropy inequality, periodic multi-element entropy conservation and
entropy stability, formal counterexample for the extra outer component sum, and joint non-vacuity
witness for Section 4.5 of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 1374–1750).

## Main declarations

- `Papers.arxiv_2110_15920`: `physFaceFluxWeight_opp_eq_neg`,
  `deriv_elementDiscreteEntropy_le_paper`, `deriv_elementDiscreteEntropy_le_entropyProduction`,
  `hasDerivAt_totalElementDiscreteEntropy_periodic_ec`,
  `deriv_totalElementDiscreteEntropy_periodic_es_le`, `erratum_periodic_entropy_stray_sum_alpha`,
  `witness_fluxDiffDG_joint_nonvacuity`.

## Source correspondence (`blesdg.tex`, ll. 1374–1750)

- Sec. 4.5, Lemma 4 (Eqs. (65) and (71)):
  `physFaceFluxWeight_opp_eq_neg`, `deriv_elementDiscreteEntropy_le_paper`,
  `deriv_elementDiscreteEntropy_le_entropyProduction`.
- Sec. 4.5, Theorem 5 (Eq. (72), ll. 1730–1750):
  `hasDerivAt_totalElementDiscreteEntropy_periodic_ec`,
  `deriv_totalElementDiscreteEntropy_periodic_es_le`, `erratum_periodic_entropy_stray_sum_alpha`.

## Formalization notes

- **Extra outer component sum in Theorem 5 (Sec. 4.5, Eq. (72), ll. 1735–1737)**: documented when
  `Π > 0` by `erratum_periodic_entropy_stray_sum_alpha` (`8 > 4`) and amended in
  `hasDerivAt_totalElementDiscreteEntropy_periodic_ec` and
  `deriv_totalElementDiscreteEntropy_periodic_es_le`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Single-Element and Periodic Multi-Element Entropy Stability -/

section EntropyStability

/-- Opposing-face normal-weight identity. -/
theorem physFaceFluxWeight_opp_eq_neg {d nf nfExt : ℕ}
    {Gf : Fin d → Fin d → Fin nf → ℝ} {bfDiag : Fin d → Fin nf → ℝ}
    {GfExt : Fin d → Fin d → Fin nfExt → ℝ} {bfDiagExt : Fin d → Fin nfExt → ℝ}
    {wJ : ℝ} {nOut : Fin d → ℝ} {m : Fin nf} {mExt : Fin nfExt}
    (hInt : ∀ j : Fin d, physFaceFluxWeight Gf bfDiag m j = wJ * nOut j)
    (hExt : ∀ j : Fin d, physFaceFluxWeight GfExt bfDiagExt mExt j = wJ * (-nOut j)) (j : Fin d) :
    physFaceFluxWeight GfExt bfDiagExt mExt j = -physFaceFluxWeight Gf bfDiag m j := by
  rw [hExt j, hInt j, mul_neg]

private lemma single_es_rhs_rewrite {nf d nc : ℕ} {X : Type*}
    {GfExt : Fin d → Fin d → Fin nf → ℝ} {bfDiagExt : Fin d → Fin nf → ℝ}
    {β : (Fin nc → ℝ) → X → Fin nc → ℝ} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟surfPlus : Fin d → Fin nf → Fin nc → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
    {wJ : Fin nf → ℝ} {nOut : Fin nf → Fin d → ℝ} {qTilde_f : Fin nf → Fin nc → ℝ}
    {xf : Fin nf → X} {qExt : Fin nf → Fin nc → ℝ} {xExt : Fin nf → X}
    (hWeightExt : ∀ m j, physFaceFluxWeight GfExt bfDiagExt m j = wJ m * (-nOut m j))
    (h𝒟Plus : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight GfExt bfDiagExt m j • 𝒟surfPlus j m =
      wJ m • 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde_f m) (xf m)) :
    (∑ m : Fin nf, wJ m * (β (qExt m) (xExt m) ⬝ᵥ
        𝒟n (-nOut m) (qExt m) (xExt m) (qTilde_f m) (xf m) -
        ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m))) =
      ∑ j : Fin d, ∑ k : Fin d, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ ζ j (qExt m) (xExt m))) +
          ∑ α : Fin nc, (fun m ↦ β (qExt m) (xExt m) α) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ 𝒟surfPlus j m α))) := by
  have hm_rw : (∑ m : Fin nf, wJ m * (β (qExt m) (xExt m) ⬝ᵥ
      𝒟n (-nOut m) (qExt m) (xExt m) (qTilde_f m) (xf m) -
        ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m))) =
      ∑ m : Fin nf, ∑ j : Fin d, (physFaceFluxWeight GfExt bfDiagExt m j * ζ j (qExt m) (xExt m) +
        physFaceFluxWeight GfExt bfDiagExt m j * (β (qExt m) (xExt m) ⬝ᵥ 𝒟surfPlus j m)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      have hd := (congr_arg (fun v ↦ β (qExt m) (xExt m) ⬝ᵥ v) (h𝒟Plus m)).symm
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at hd
      have hz : wJ m * (-∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m)) =
          ∑ j : Fin d, physFaceFluxWeight GfExt bfDiagExt m j * ζ j (qExt m) (xExt m) := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hWeightExt m j]; ring
      rw [show wJ m * (β (qExt m) (xExt m) ⬝ᵥ 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde_f m) (xf m)
          - ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m)) = wJ m * (β (qExt m) (xExt m) ⬝ᵥ
          𝒟n (-nOut m) (qExt m) (xExt m) (qTilde_f m) (xf m)) +
          wJ m * (-∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m)) by ring, hd, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ add_comm _ _
  rw [hm_rw, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
  · simp only [physFaceFluxWeight_apply, Finset.sum_mul, dotProduct, one_mul,
      Matrix.mulVec_diagonal]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [show (∑ m : Fin nf, physFaceFluxWeight GfExt bfDiagExt m j * (β (qExt m) (xExt m) ⬝ᵥ
        𝒟surfPlus j m)) = ∑ k : Fin d, ∑ α : Fin nc, ∑ m : Fin nf, β (qExt m) (xExt m) α *
          (GfExt j k m * (bfDiagExt k m * 𝒟surfPlus j m α)) from by
      simp only [physFaceFluxWeight_apply, dotProduct]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        ring]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ by
      simp [dotProduct, Matrix.mulVec_diagonal]

section SingleElementPaper

variable {nv nf np d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
  {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv jv : Fin nv → ℝ}
  {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
  {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf GfExt : Fin d → Fin d → Fin nf → ℝ}
  {bfDiag bfDiagExt : Fin d → Fin nf → ℝ} {η : (Fin nc → ℝ) → X → ℝ}
  {β : (Fin nc → ℝ) → X → Fin nc → ℝ} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
  {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
  {g : (Fin nc → ℝ) → X → Fin nc → ℝ} {𝒟surf 𝒟surfPlus : Fin d → Fin nf → Fin nc → ℝ}
  {wJ : Fin nf → ℝ} {nOut : Fin nf → Fin d → ℝ}
  {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Fin nc → ℝ}
  {qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ} {xv : Fin nv → X} {xf : Fin nf → X}
  {qExt : Fin nf → Fin nc → ℝ} {xExt : Fin nf → X} {qN : ℝ → Fin nc → Fin np → ℝ} {t : ℝ}

/-- **Single-element semi-discrete entropy inequality**. -/
theorem deriv_elementDiscreteEntropy_le_paper
    (hM : IsUnit (volumeMassMatrix Vv wv jv)) (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ r : Fin nv ⊕ Fin nf, (qTilde r, Sum.elim xv xf r) ∈ Ω)
    (hqExt : ∀ m : Fin nf, (qExt m, xExt m) ∈ Ω)
    (hWeight : ∀ m j, physFaceFluxWeight Gf bfDiag m j = wJ m * nOut m j)
    (hWeightExt : ∀ m j, physFaceFluxWeight GfExt bfDiagExt m j = wJ m * (-nOut m j))
    (hwJ : ∀ m, 0 ≤ wJ m)
    (h𝒟 : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j • 𝒟surf j m =
      wJ m • 𝒟n (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
    (h𝒟Plus : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight GfExt bfDiagExt m j • 𝒟surfPlus j m =
      wJ m • 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m))
    (hNDS : ∀ m : Fin nf, IsNormalDissipativeShuffle Ω β ζ 𝒟n (nOut m))
    (hβproj : ∀ r : Fin nv ⊕ Fin nf, β (qTilde r) (Sum.elim xv xf r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv jv *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α)) r)
    (hode : ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ α) (fluctDGRHS Vv Vf wv jv Q Gv Gf
      (fun k ↦ Matrix.diagonal (bfDiag k)) 𝒟s g 𝒟surf qTilde xv xf α) t)
    (hη : ∀ r : Fin nv, DifferentiableAt ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r))
    (hβ : ∀ r : Fin nv, ∀ v, fderiv ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r) v =
      β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ v) :
    deriv (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (qN τ)) t ≤
      ∑ r : Fin nv, wv r * jv r *
          (β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r)) +
        ∑ j : Fin d, ∑ k : Fin d, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ ζ j (qExt m) (xExt m))) + ∑ α : Fin nc,
          (fun m ↦ β (qExt m) (xExt m) α) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ 𝒟surfPlus j m α))) := by
  linarith [deriv_elementDiscreteEntropy_le hM hQ hGCL hSBP hCS hq hqExt hWeight hwJ h𝒟 hNDS
    hβproj hode hη hβ, single_es_rhs_rewrite (β := β) (ζ := ζ) (𝒟n := 𝒟n)
    (qTilde_f := fun m ↦ qTilde (Sum.inr m)) hWeightExt h𝒟Plus]

/-- Single-element semi-discrete entropy inequality with the volume
source written via `entropyProduction`. -/
theorem deriv_elementDiscreteEntropy_le_entropyProduction {nd : ℕ}
    {Ω : Set ((Fin nc → ℝ) × (Fin d → ℝ))}
    {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
    {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {xv : Fin nv → Fin d → ℝ} {xf : Fin nf → Fin d → ℝ} {xExt : Fin nf → Fin d → ℝ}
    (hM : IsUnit (volumeMassMatrix Vv wv jv)) (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hres : ∀ r : Fin nv, spatialEntropyResidual β A h ζ (qTilde (Sum.inl r)) (xv r) = 0)
    (hq : ∀ r : Fin nv ⊕ Fin nf, (qTilde r, Sum.elim xv xf r) ∈ Ω)
    (hqExt : ∀ m : Fin nf, (qExt m, xExt m) ∈ Ω)
    (hWeight : ∀ m j, physFaceFluxWeight Gf bfDiag m j = wJ m * nOut m j)
    (hWeightExt : ∀ m j, physFaceFluxWeight GfExt bfDiagExt m j = wJ m * (-nOut m j))
    (hwJ : ∀ m, 0 ≤ wJ m)
    (h𝒟 : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j • 𝒟surf j m =
      wJ m • 𝒟n (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
    (h𝒟Plus : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight GfExt bfDiagExt m j • 𝒟surfPlus j m =
      wJ m • 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m))
    (hNDS : ∀ m : Fin nf, IsNormalDissipativeShuffle Ω β ζ 𝒟n (nOut m))
    (hβproj : ∀ r : Fin nv ⊕ Fin nf, β (qTilde r) (Sum.elim xv xf r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv jv *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α)) r)
    (hode : ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ α) (fluctDGRHS Vv Vf wv jv Q Gv Gf
      (fun k ↦ Matrix.diagonal (bfDiag k)) 𝒟s g 𝒟surf qTilde xv xf α) t)
    (hη : ∀ r : Fin nv, DifferentiableAt ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r))
    (hβ : ∀ r : Fin nv, ∀ v, fderiv ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r) v =
      β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ v) :
    deriv (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (qN τ)) t ≤
      ∑ r : Fin nv, wv r * jv r * entropyProduction β A h g ζ (qTilde (Sum.inl r)) (xv r) +
        ∑ j : Fin d, ∑ k : Fin d, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ ζ j (qExt m) (xExt m))) + ∑ α : Fin nc,
          (fun m ↦ β (qExt m) (xExt m) α) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ 𝒟surfPlus j m α))) := by
  have hle := deriv_elementDiscreteEntropy_le_paper hM hQ hGCL hSBP hCS hq hqExt hWeight hWeightExt
    hwJ h𝒟 h𝒟Plus hNDS hβproj hode hη hβ
  have hprod (r : Fin nv) : β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r) =
      entropyProduction β A h g ζ (qTilde (Sum.inl r)) (xv r) :=
    (entropyProduction_eq_dotProduct_of_residual_zero (hres r)).symm
  simpa only [hprod] using hle

end SingleElementPaper

section PeriodicMultiElementPaper

variable {κ : Type*} [Fintype κ] {nv nf np d nc nd : ℕ}
  {Ω : Set ((Fin nc → ℝ) × (Fin d → ℝ))} {Vv : Matrix (Fin nv) (Fin np) ℝ}
  {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv : Fin nv → ℝ} {jv : κ → Fin nv → ℝ}
  {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ} {Gv : κ → Fin d → Fin d → Fin nv → ℝ}
  {Gf : κ → Fin d → Fin d → Fin nf → ℝ} {bfDiag : Fin d → Fin nf → ℝ}
  {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ} {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ} {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {𝒟s : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ} {opp : κ × Fin nf → κ × Fin nf}
  {wJ : κ × Fin nf → ℝ} {nOut : κ × Fin nf → Fin d → ℝ} {qTilde : κ → Fin nv ⊕ Fin nf → Fin nc → ℝ}
  {xv : κ → Fin nv → Fin d → ℝ} {xf : κ → Fin nf → Fin d → ℝ} {qN : ℝ → κ → Fin nc → Fin np → ℝ}
  {t : ℝ} (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
  (hQ : ∀ m : Fin d, IsExactForConstants (Q m))
  (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
  (hSBP : ∀ m : Fin d, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
  (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
  (hres : ∀ k : κ, ∀ r : Fin nv,
    spatialEntropyResidual β A h ζ (qTilde k (Sum.inl r)) (xv k r) = 0)
  (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ Ω)
  (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
  (hn_opp : ∀ f, nOut (opp f) = -nOut f)
  (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
  (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, β (qTilde k r) (Sum.elim (xv k) (xf k) r) =
    fun α ↦ (combinedVandermonde Vv Vf *ᵥ
      (quadProj Vv wv (jv k) *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
  (hη : ∀ k : κ, ∀ r : Fin nv,
    DifferentiableAt ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r))
  (hβ : ∀ k : κ, ∀ r : Fin nv, ∀ v,
    fderiv ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
      β (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v)

include hM hQ hGCL hSBP hCS hres hq hopp hwJ_opp hn_opp hWeight hβproj hη hβ

/-- Periodic multi-element semi-discrete entropy conservation for conservative surface shuffles.
-/
theorem hasDerivAt_totalElementDiscreteEntropy_periodic_ec
    {𝒟star : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    (hSurfCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟star j))
    (hode : ∀ k : κ, ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        𝒟s g (fun j m ↦ 𝒟star j (qTilde k (Sum.inr m)) (xf k m)
          (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
          (xf (opp (k, m)).1 (opp (k, m)).2)) (qTilde k) (xv k) (xf k) α) t) :
    HasDerivAt (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
        entropyProduction β A h g ζ (qTilde k (Sum.inl r)) (xv k r)) t := by
  have hec := hasDerivAt_totalElementDiscreteEntropy_ec hM hQ hGCL hSBP hCS hSurfCS hq hopp
    hwJ_opp hn_opp hWeight hβproj hode hη hβ
  have hprod (k : κ) (r : Fin nv) : β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r))
      (xv k r) = entropyProduction β A h g ζ (qTilde k (Sum.inl r)) (xv k r) :=
    (entropyProduction_eq_dotProduct_of_residual_zero (hres k r)).symm
  simpa only [hprod] using hec

/-- Periodic multi-element semi-discrete entropy stability for normal dissipative surface
shuffles. -/
theorem deriv_totalElementDiscreteEntropy_periodic_es_le
    {𝒟surf : κ → Fin d → Fin nf → Fin nc → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    (hwJ : ∀ f, 0 ≤ wJ f)
    (h𝒟 : ∀ k m, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surf k j m = wJ (k, m) •
      𝒟n (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m) (qTilde (opp (k, m)).1
        (Sum.inr (opp (k, m)).2)) (xf (opp (k, m)).1 (opp (k, m)).2))
    (hNDS : ∀ f, IsNormalDissipativeShuffle Ω β ζ 𝒟n (nOut f))
    (hode : ∀ k : κ, ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        𝒟s g (𝒟surf k) (qTilde k) (xv k) (xf k) α) t) :
    deriv (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ)) t ≤
      ∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
        entropyProduction β A h g ζ (qTilde k (Sum.inl r)) (xv k r) := by
  have hes := deriv_totalElementDiscreteEntropy_es_le hM hQ hGCL hSBP hCS hq hopp hwJ_opp hn_opp
    hWeight hwJ h𝒟 hNDS hβproj hode hη hβ
  have hprod (k : κ) (r : Fin nv) : β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r))
      (xv k r) = entropyProduction β A h g ζ (qTilde k (Sum.inl r)) (xv k r) :=
    (entropyProduction_eq_dotProduct_of_residual_zero (hres k r)).symm
  simpa only [hprod] using hes

end PeriodicMultiElementPaper

private lemma midpoint_volumeMassMatrix_inv_eq' :
    (volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian)⁻¹ =
      Matrix.diagonal ![2⁻¹, 2] := by
  rw [midpoint_volumeMassMatrix_eq]; exact Matrix.inv_eq_left_inv (by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)

private lemma erratum_beta_proj_match (qNt : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hq : qNt = fun k α i ↦
      if α = 1 ∧ i = 0 then 1 else if k = 1 ∧ α = 0 ∧ i = 0 then 1 else 0) :
    let xv : Fin 2 → Fin 2 → ℝ := fun _ ↦ midpointVolNodes
    let xf : Fin 2 → Fin 2 → ℝ := fun _ m ↦ if m = 0 then -1 else 1
    let qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then ![0, 1] else ![1, 1]
    ∀ k : Fin 2, ∀ r : Fin 2 ⊕ Fin 2, ncModelBeta (qTilde k r) (Sum.elim (xv k) (xf k) r) =
      fun α ↦ (combinedVandermonde midpointVolVandermonde refIntervalFaceVandermonde *ᵥ
        (quadProj midpointVolVandermonde midpointVolWeights midpointVolJacobian *ᵥ fun v ↦
          ncModelBeta (fun c ↦ (midpointVolVandermonde *ᵥ qNt k c) v) (xv k v) α)) r := by
  subst hq; intro xv xf qTilde k r; ext α
  fin_cases k <;> fin_cases α <;> (rcases r with r | r <;> fin_cases r) <;>
    simp [qTilde, xv, xf, ncModelBeta_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      quadProj_apply, midpoint_volumeMassMatrix_inv_eq', midpointVolVandermonde_apply,
      refIntervalFaceVandermonde_apply, midpointVolNodes_apply, midpointVolWeights_apply,
      midpointVolJacobian_apply] <;> norm_num

private noncomputable def erratumRhs (qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 2 → ℝ)
    (xv xf : Fin 2 → Fin 2 → ℝ) (bfDiag : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ)
    (𝒟surfEC : Fin 2 → Fin 1 → Fin 2 → Fin 2 → ℝ) (k α : Fin 2) : Fin 2 → ℝ :=
  fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
    midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
    (fun _ ↦ Matrix.diagonal bfDiag) (fun _ ↦ ncModelFluctD) g (𝒟surfEC k) (qTilde k) (xv k)
    (xf k) α

private lemma erratumRhs_def (qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 2 → ℝ)
    (xv xf : Fin 2 → Fin 2 → ℝ) (bfDiag : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ)
    (𝒟surfEC : Fin 2 → Fin 1 → Fin 2 → Fin 2 → ℝ) (k α : Fin 2) :
    erratumRhs qTilde xv xf bfDiag g 𝒟surfEC k α = fluctDGRHS midpointVolVandermonde
      refIntervalFaceVandermonde midpointVolWeights midpointVolJacobian
      (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ Matrix.diagonal
      bfDiag) (fun _ ↦ ncModelFluctD) g (𝒟surfEC k) (qTilde k) (xv k) (xf k) α := rfl

private noncomputable def erratumQN (q0 rhs : Fin 2 → Fin 2 → Fin 2 → ℝ) (t τ : ℝ)
    (k α : Fin 2) : Fin 2 → ℝ := q0 k α + (τ - t) • rhs k α

private lemma erratumQN_hasDerivAt (q0 rhs : Fin 2 → Fin 2 → Fin 2 → ℝ) (t : ℝ) (k α : Fin 2) :
    HasDerivAt (fun τ ↦ erratumQN q0 rhs t τ k α) (rhs k α) t := by
  convert (hasDerivAt_const t (q0 k α)).add (((hasDerivAt_id t).sub_const t).smul_const (rhs k α))
    using 1 <;> [ext τ; simp]; rfl

private lemma erratum_elem_diff {Vv : Matrix (Fin 2) (Fin 2) ℝ} {wv jv : Fin 2 → ℝ}
    {η : (Fin 2 → ℝ) → ℝ → ℝ} {xv : Fin 2 → ℝ} {q0 rhs : Fin 2 → Fin 2 → Fin 2 → ℝ} {t : ℝ}
    (hη : ∀ q x, DifferentiableAt ℝ (fun q' ↦ η q' x) q) (k : Fin 2) : DifferentiableAt ℝ
    (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (erratumQN q0 rhs t τ k)) t := by
  simp_rw [elementDiscreteEntropy_def]
  refine DifferentiableAt.fun_sum fun r _ ↦
    ((hη _ _).comp t (differentiableAt_pi.mpr fun c ↦ ?_)).const_mul _
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.const_mul
    ((differentiableAt_pi.mp (erratumQN_hasDerivAt q0 rhs t k c).differentiableAt) i) (Vv r i)

private lemma erratum_deriv_sum (E : ℝ → Fin 2 → ℝ) (t : ℝ)
    (hE : ∀ k : Fin 2, DifferentiableAt ℝ (fun τ ↦ E τ k) t) : (∑ k : Fin 2, ∑ _α : Fin 2,
      deriv (fun τ ↦ E τ k) t) = (2 : ℝ) * deriv (fun τ ↦ ∑ k : Fin 2, E τ k) t := by
  rw [(HasDerivAt.fun_sum fun k _ ↦ (hE k).hasDerivAt).deriv]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]

/-- Counterexample for an extra outer component sum in the periodic multi-element entropy rate:
with `nc = 2` on the 2-element periodic mesh using `midpointSkewHybridOp`, `ncModelFluctD`, and
nonzero source `g = fun _ _ ↦ ![0, 1]` (`Π = 1 > 0`), all hypotheses hold, the true total
entropy rate is `4`, yet including the stray `∑ α : Fin 2` yields `8 > 4`. -/
theorem erratum_periodic_entropy_stray_sum_alpha (t : ℝ) :
    let opp : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun f ↦ (1 - f.1, 1 - f.2)
    let xv : Fin 2 → Fin 2 → ℝ := fun _ ↦ midpointVolNodes
    let xf : Fin 2 → Fin 2 → ℝ := fun _ m ↦ if m = 0 then -1 else 1
    let qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 2 → ℝ :=
      fun k _ ↦ if k = 0 then ![0, 1] else ![1, 1]
    let qN0 : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k α i ↦
      if α = 1 ∧ i = 0 then 1 else if k = 1 ∧ α = 0 ∧ i = 0 then 1 else 0
    let g : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![0, 1]
    let 𝒟surfEC : Fin 2 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun k _ m ↦
      ncModelFluctD (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2)) (xf (opp (k, m)).1 (opp (k, m)).2)
    ∃ qN : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ, qN t = qN0 ∧
      (∀ k α, HasDerivAt (fun τ ↦ qN τ k α)
        (fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
          midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
          (fun _ ↦ Matrix.diagonal (fun m ↦
            refIntervalFaceWeights m * refIntervalFaceNormals m * refIntervalFaceJacobian m))
          (fun _ ↦ ncModelFluctD) g (𝒟surfEC k) (qTilde k) (xv k) (xf k) α) t) ∧
      (∀ k r, ncModelBeta (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r) =
        1) ∧
      deriv (fun τ ↦ totalElementDiscreteEntropy midpointVolVandermonde midpointVolWeights
        (fun _ ↦ midpointVolJacobian) ncModelEntropy xv (qN τ)) t =
        ∑ k : Fin 2, ∑ r : Fin 2, midpointVolWeights r * midpointVolJacobian r *
          (ncModelBeta (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ
            g (qTilde k (Sum.inl r)) (xv k r)) ∧
      (∑ k : Fin 2, ∑ _α : Fin 2, deriv (fun τ ↦ elementDiscreteEntropy midpointVolVandermonde
          midpointVolWeights midpointVolJacobian ncModelEntropy (xv k) (qN τ k)) t >
        ∑ k : Fin 2, ∑ r : Fin 2, midpointVolWeights r * midpointVolJacobian r *
          (ncModelBeta (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ
            g (qTilde k (Sum.inl r)) (xv k r))) := by
  intro opp xv xf qTilde qN0 g 𝒟surfEC
  let wJ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  let nOut : Fin 2 × Fin 2 → Fin 1 → ℝ := fun f _ ↦ if f.2 = 0 then -1 else 1
  let bfDiag : Fin 2 → ℝ := fun m ↦
    refIntervalFaceWeights m * refIntervalFaceNormals m * refIntervalFaceJacobian m
  let rhs := erratumRhs qTilde xv xf bfDiag g 𝒟surfEC
  let qN := erratumQN qN0 rhs t
  have hqt : qN t = qN0 := by ext k α i; simp [qN, erratumQN]
  have hode : ∀ k α, HasDerivAt (fun τ ↦ qN τ k α) (fluctDGRHS midpointVolVandermonde
      refIntervalFaceVandermonde midpointVolWeights midpointVolJacobian
      (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ Matrix.diagonal
      bfDiag) (fun _ ↦ ncModelFluctD) g (𝒟surfEC k) (qTilde k) (xv k) (xf k) α) t := fun k α ↦
    (erratumQN_hasDerivAt qN0 rhs t k α).congr_deriv
      (erratumRhs_def qTilde xv xf bfDiag g 𝒟surfEC k α)
  have hM : ∀ _ : Fin 2, IsUnit (volumeMassMatrix midpointVolVandermonde midpointVolWeights
      midpointVolJacobian) := fun _ ↦ posDef_midpoint_volumeMassMatrix.isUnit
  have hQ : ∀ _ : Fin 1, IsExactForConstants midpointSkewHybridOp := fun _ ↦
    isExactForConstants_midpointSkewHybridOp
  have hGCL : ∀ _ : Fin 2, IsDiscreteGCL (fun _ : Fin 1 ↦ midpointSkewHybridOp) (fun _ _ ↦
      Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) := fun _ ↦ isDiscreteGCL_const hQ _
  have hSBP : ∀ _ : Fin 1, midpointSkewHybridOp + midpointSkewHybridOpᵀ = Matrix.fromBlocks 0 0 0
      (Matrix.diagonal bfDiag) := fun _ ↦ by
    rw [midpoint_skewHybridSBPOp_add_transpose, surfaceNormalQuad_eq_diagonal]
  have hCS := (ncModel_witnesses ![1]).2.2.2.1
  have hopp : ∀ f, opp (opp f) = f := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hn_opp : ∀ f, nOut (opp f) = -nOut f := fun ⟨a, b⟩ ↦ by
    ext i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [nOut, opp]
  have hWeight : ∀ f j, physFaceFluxWeight (fun _ _ _ ↦ 1) (fun _ ↦ bfDiag) f.2 j = wJ f *
      nOut f j := fun ⟨a, b⟩ j ↦ by fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [bfDiag,
        wJ, nOut, refIntervalFaceWeights_apply, refIntervalFaceNormals_apply,
        refIntervalFaceJacobian_apply]
  have hβproj := erratum_beta_proj_match (qN t) hqt
  have hη (k r : Fin 2) : DifferentiableAt ℝ (fun q ↦ ncModelEntropy q (xv k r)) (fun c ↦
      (midpointVolVandermonde *ᵥ qN t k c) r) := (hasFDerivAt_ncModelEntropy _ _).differentiableAt
  have hβ (k r : Fin 2) (v : Fin 2 → ℝ) : fderiv ℝ (fun q ↦ ncModelEntropy q (xv k r)) (fun c ↦
      (midpointVolVandermonde *ᵥ qN t k c) r) v = ncModelBeta (fun c ↦
        (midpointVolVandermonde *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v := fderiv_ncModelEntropy _ _ v
  have hec := hasDerivAt_totalElementDiscreteEntropy_ec hM hQ hGCL hSBP (fun _ ↦ hCS)
    (fun _ ↦ hCS) (fun _ _ ↦ Set.mem_univ _) hopp (fun _ ↦ rfl) hn_opp hWeight hβproj hode hη hβ
  have hPi (k r : Fin 2) : ncModelBeta (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ
      g (qTilde k (Sum.inl r)) (xv k r) = 1 := by
    by_cases hk : k = 0 <;> simp [qTilde, hk, g, ncModelBeta_apply, dotProduct, Fin.sum_univ_two]
  have hRHS_val : (∑ k : Fin 2, ∑ r : Fin 2, midpointVolWeights r * midpointVolJacobian r *
      (ncModelBeta (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r))) = 4 := by
    simp [hPi, midpointVolWeights_apply, midpointVolJacobian_apply]; norm_num
  have helem (k : Fin 2) : DifferentiableAt ℝ (fun τ ↦ elementDiscreteEntropy midpointVolVandermonde
      midpointVolWeights midpointVolJacobian ncModelEntropy (xv k) (qN τ k)) t :=
    erratum_elem_diff (fun q x ↦ (hasFDerivAt_ncModelEntropy q x).differentiableAt) k
  have hsum_elem := erratum_deriv_sum (fun τ k ↦ elementDiscreteEntropy midpointVolVandermonde
      midpointVolWeights midpointVolJacobian ncModelEntropy (xv k) (qN τ k)) t helem
  have htot_eq : (fun τ ↦ totalElementDiscreteEntropy midpointVolVandermonde midpointVolWeights
      (fun _ ↦ midpointVolJacobian) ncModelEntropy xv (qN τ)) = fun τ ↦ ∑ k : Fin 2,
        elementDiscreteEntropy midpointVolVandermonde midpointVolWeights midpointVolJacobian
          ncModelEntropy (xv k) (qN τ k) :=
    funext fun τ ↦ totalElementDiscreteEntropy_def _ _ _ _ _ _
  refine ⟨qN, hqt, hode, hPi, hec.deriv, ?_⟩
  rw [hsum_elem, ← htot_eq, hec.deriv, hRHS_val]; norm_num

end EntropyStability

/-! ### 2. Joint Non-Vacuity Witness -/

section JointWitness

private lemma jw_isBalanceLawOn :
    IsBalanceLawOn (fun _ q (x : Fin 1 → ℝ) ↦ ncModelA q (x 0))
      (fun _ q (x : Fin 1 → ℝ) ↦ ncModelH q (x 0)) (fun _ _ ↦ ![0, 1])
      (fun (x : Fin 1 → ℝ) t ↦ ![1 - x 0, t]) Set.univ Set.univ := by
  intro x _ t _
  have hh : HasFDerivAt (fun y : Fin 1 → ℝ ↦ ncModelH ![1 - y 0, t] (y 0))
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x := by
    rw [show (fun y : Fin 1 → ℝ ↦ ncModelH ![1 - y 0, t] (y 0)) = fun _ ↦ ![2⁻¹ * t ^ 2, 1] from by
      ext y k; fin_cases k <;> simp [ncModelH_apply]]
    exact hasFDerivAt_const _ x
  refine ⟨![0, 1], ?_, fun _ ↦ hh.differentiableAt, by dsimp only; rw [hh.fderiv]; simp⟩
  rw [hasDerivAt_pi]; intro k; fin_cases k
  · exact hasDerivAt_const t (1 - x 0)
  · exact hasDerivAt_id t

private lemma jw_isEntropyFluxCompatibleAt (q : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    IsEntropyFluxCompatibleAt (fun q' (x' : Fin 1 → ℝ) ↦ ncModelBeta q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelA q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelH q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelZeta q' (x' 0)) q x := by
  intro j
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hζ : HasFDerivAt (fun q' ↦ ncModelZeta q' (x 0))
      ((2⁻¹ * q 1 ^ 2) • p0 + ((q 0 + x 0) * q 1) • p1) q := by
    rw [show (fun q' : Fin 2 → ℝ ↦ ncModelZeta q' (x 0)) = fun q' ↦
      2⁻¹ * (p0 q' + x 0) * (p1 q' * p1 q') from by ext q'; simp [ncModelZeta_apply, p0, p1, sq]]
    exact (((p0.hasFDerivAt.add_const (x 0)).const_mul (2⁻¹ : ℝ)).mul
      (p1.hasFDerivAt.mul p1.hasFDerivAt)).congr_fderiv (by ext v; simp [p0, p1]; ring)
  have hh : HasFDerivAt (fun q' ↦ ncModelH q' (x 0)) (ContinuousLinearMap.pi ![q 1 • p1, p0])
      q := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · change HasFDerivAt (fun q' ↦ ncModelH q' (x 0) 0) _ q
      rw [show (fun q' : Fin 2 → ℝ ↦ ncModelH q' (x 0) 0) = fun q' ↦ 2⁻¹ * (p1 q' * p1 q') from by
        ext q'; simp [ncModelH_apply, p1, sq]]
      exact ((p1.hasFDerivAt.mul p1.hasFDerivAt).const_mul (2⁻¹ : ℝ)).congr_fderiv
        (by ext v; simp [p1]; ring)
    · change HasFDerivAt (fun q' ↦ ncModelH q' (x 0) 1) _ q
      simpa [ncModelH_apply, p0] using p0.hasFDerivAt.add_const (x 0)
  refine ⟨hζ.differentiableAt, hh.differentiableAt, fun α ↦ ?_⟩
  rw [hζ.fderiv, hh.fderiv]; fin_cases α
  · simp [ncModelBeta_apply, ncModelA_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1]
    ring
  · simp [ncModelBeta_apply, ncModelA_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1]

private lemma jw_spatialEntropyResidual_zero (q : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    spatialEntropyResidual (fun q' (x' : Fin 1 → ℝ) ↦ ncModelBeta q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelA q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelH q' (x' 0))
      (fun _ q' (x' : Fin 1 → ℝ) ↦ ncModelZeta q' (x' 0)) q x = 0 := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hζ : HasFDerivAt (fun y : Fin 1 → ℝ ↦ ncModelZeta q (y 0)) ((2⁻¹ * q 1 ^ 2) • p0) x := by
    rw [show (fun y : Fin 1 → ℝ ↦ ncModelZeta q (y 0)) = fun y ↦ 2⁻¹ * (q 0 + p0 y) * q 1 ^ 2 from
      by ext y; simp [ncModelZeta_apply, p0]]
    exact (((p0.hasFDerivAt.const_add (q 0)).const_mul (2⁻¹ : ℝ)).mul_const
      (q 1 ^ 2)).congr_fderiv (by ext v; simp [p0]; ring)
  have hh : HasFDerivAt (fun y : Fin 1 → ℝ ↦ ncModelH q (y 0)) (ContinuousLinearMap.pi ![0, p0])
      x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa [ncModelH_apply] using hasFDerivAt_const (2⁻¹ * q 1 ^ 2) x
    · simpa [ncModelH_apply, p0] using p0.hasFDerivAt.const_add (q 0)
  rw [spatialEntropyResidual_def, Fin.sum_univ_one, hζ.fderiv, hh.fderiv]
  simp [ncModelBeta_apply, ncModelA_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0]; ring

/-- Joint non-vacuity witness uniting `ContinuousBalanceLaw`, `CurvilinearMetrics`,
`VariationalLGL`, `DiscreteEntropyDG`, `SkewHybrid`, `FluctuationFlux`, and `FluctuationDG`. -/
theorem witness_fluxDiffDG_joint_nonvacuity (q₀ : Fin 2 → ℝ) (x₀ : Fin 1 → ℝ) (t : ℝ) :
    let A : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ q x ↦ ncModelA q (x 0)
    let h : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ q x ↦ ncModelH q (x 0)
    let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ ![0, 1]
    let q : (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ := fun x t ↦ ![1 - x 0, t]
    let η : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun q x ↦ ncModelEntropy q (x 0)
    let β : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun q x ↦ ncModelBeta q (x 0)
    let ζ : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ q x ↦ ncModelZeta q (x 0)
    let 𝒜 : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) →
        Matrix (Fin 2) (Fin 2) ℝ := fun _ p y q x ↦ ncModelFluctA p (y 0) q (x 0)
    let ℋ : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ :=
      fun _ p y q x ↦ ncModelFluctH p (y 0) q (x 0)
    let p : (Fin 1 → ℝ) → Fin 2 → ℝ := fun y ↦ ![1, y 0]
    let M : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let ξ₀ : Fin 3 → ℝ := ![1, 1, 0]
    A 0 ![1, 4] x₀ ≠ 1 ∧ IsBalanceLawOn A h g q Set.univ Set.univ ∧
      IsEntropyVarsAt η β q₀ x₀ ∧ IsEntropyFluxCompatibleAt β A h ζ q₀ x₀ ∧
      spatialEntropyResidual β A h ζ q₀ x₀ = 0 ∧ entropyProduction β A h g ζ (q x₀ t) x₀ = t ∧
      boxStrongDGVarLHS A h p q ![0] ![1] t =
        boxFluctDGVarLHS (fun j ↦ fluctuationFlux (h j) (𝒜 j) (ℋ j)) p q ![0] ![1] t ∧
      (∫ x in (fun ξ ↦ M *ᵥ ξ + ![1]) '' Set.Icc ![0] ![1], p x ⬝ᵥ g (q x t) x =
        ∫ ξ in Set.Icc ![0] ![1], M.det * (p (M *ᵥ ξ + ![1]) ⬝ᵥ
          g (q (M *ᵥ ξ + ![1]) t) (M *ᵥ ξ + ![1]))) ∧
      0 < (coordJacobian shearTwistMap ξ₀).det ∧
      (∀ j : Fin 3, ∑ k : Fin 3, fderiv ℝ (fun z ↦ geomMetric (coordJacobian shearTwistMap z).det
        (coordJacobian shearTwistInv (shearTwistMap z)) j k) ξ₀ (Pi.single k 1) = 0) ∧
      (volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian).PosDef ∧
      volumeMassMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) midpointVolWeights midpointVolJacobian =
        Matrix.diagonal (fun r ↦ midpointVolWeights r * midpointVolJacobian r) ∧
      quadProj (1 : Matrix (Fin 2) (Fin 2) ℝ) midpointVolWeights midpointVolJacobian = 1 := by
  intro A h g q η β ζ 𝒜 ℋ p M ξ₀
  have hAne : A 0 ![1, 4] x₀ ≠ 1 := fun heq ↦ by
    have h11 := congr_fun (congr_fun heq 1) 1
    simp only [A, ncModelA_apply, Matrix.one_apply, ↓reduceIte] at h11; norm_num at h11
  have hη_var : IsEntropyVarsAt η β q₀ x₀ := by
    rw [isEntropyVarsAt_iff]; exact (hasFDerivAt_ncModelEntropy q₀ (x₀ 0)).congr_fderiv (by
      ext v; dsimp only [β]; simp [ncModelBeta_apply, dotProduct, Fin.sum_univ_two])
  have hEntProd : entropyProduction β A h g ζ (q x₀ t) x₀ = t := by
    rw [entropyProduction_eq_dotProduct_of_residual_zero (jw_spatialEntropyResidual_zero _ _)]
    simp [g, q, ncModelBeta_apply, dotProduct, Fin.sum_univ_two]
  have hAcons : ∀ j : Fin 1, IsConsistentFluctMatrix Set.univ (A j) (𝒜 j) := fun j q' x' _ ↦ by
    ext r s; fin_cases r <;> fin_cases s <;> simp [A, 𝒜, ncModelA_apply, ncModelFluctA_apply]
    ring
  have hHcons : ∀ j : Fin 1, IsConsistentFluctFlux Set.univ (h j) (ℋ j) := fun j q' x' _ ↦ by
    ext r; fin_cases r <;> simp [h, ℋ, ncModelH_apply, ncModelFluctH_apply]; ring
  have hLH_diff : ∀ x ∈ Set.pi Set.univ fun i : Fin 1 ↦ Set.Ioo ((![0] : Fin 1 → ℝ) i)
      ((![1] : Fin 1 → ℝ) i), ∀ j : Fin 1, DifferentiableAt ℝ (fun r : (Fin 1 → ℝ) ×
        (Fin 1 → ℝ) ↦ ℋ j (q r.1 t) r.1 (q r.2 t) r.2) (x, x) := fun x _ j ↦ by
    rw [Fin.eq_zero j, show (fun r : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ℋ 0 (q r.1 t) r.1
        (q r.2 t) r.2) = fun _ ↦ ![2⁻¹ * t ^ 2, 1] from by
      ext r k; fin_cases k
      · simp [ℋ, q, ncModelFluctH_apply]; ring
      · simp [ℋ, q, ncModelFluctH_apply]]
    exact differentiableAt_const _
  have hvar := boxStrongDGVarLHS_eq_boxFluctDGVarLHS (Ω := Set.univ) (p := p)
    (fun _ _ ↦ Set.mem_univ _) hAcons hHcons (fun _ _ _ _ _ ↦ continuousAt_const)
    (fun _ _ _ _ _ ↦ continuousAt_const) hLH_diff fun x _ ↦ continuousAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact continuousAt_const
      · exact continuousAt_apply 0 x
  have hpull := integral_affine_pullback (M := M) (by simp [M]) ![1]
    (measurableSet_Icc (a := (![0] : Fin 1 → ℝ)) (b := ![1])) fun x ↦ p x ⬝ᵥ g (q x t) x
  have hcurv := erratum_transposed_metric_gcl ξ₀ (by simp [ξ₀])
  exact ⟨hAne, jw_isBalanceLawOn, hη_var, jw_isEntropyFluxCompatibleAt q₀ x₀,
    jw_spatialEntropyResidual_zero q₀ x₀, hEntProd, hvar, hpull, hcurv.2.1, hcurv.2.2.2.1,
    posDef_midpoint_volumeMassMatrix, volumeMassMatrix_one _ _, quadProj_one fun r ↦ by
      simp [midpointVolWeights_apply, midpointVolJacobian_apply]⟩

end JointWitness

end

end Papers.arxiv_2110_15920
