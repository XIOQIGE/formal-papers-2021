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

public import Papers.arxiv_2110_15920.AtmosECFlux
public import Papers.arxiv_2110_15920.MatrixDissipation
public import Papers.arxiv_2110_15920.WellBalanced

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Semi-Discrete Entropy-Stable Atmospheric Euler DG Synthesis (`arXiv:2110.15920v2`)

End-to-end synthesis uniting the Chandrashekar–Renac entropy-conservative volume flux (Section 4.6),
the Winters-style matrix-dissipation interface flux (Appendix A), the skew-hybridized fluctuation DG
semi-discretization (Sections 4.2–4.5), and the rotating gravitating 3D compressible atmospheric
Euler equations (Sections 2–3.2) of Waruszewski, Kozdon, Wilcox, Gibson, and Giraldo
(`arXiv:2110.15920v2`, `blesdg.tex`):

1. **Normal dissipative entropy shuffle** (`atmosInterfaceDissQuad`,
   `atmosInterfaceDissQuad_nonneg`, `isNormalDissipativeShuffle_atmosMatrixDissFlux`,
   `fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux`): combines
   `isConservativeShuffle_atmosECFlux` with `atmosMatrixDissMatrix_neg_swap` and
   `posSemidef_atmosMatrixDissMatrix` to prove `IsNormalDissipativeShuffle` and the exact quadratic
   interface entropy dissipation rate `-(1 / 2) [[β]]ᵀ H_n [[β]] ≤ 0` for `n ⬝ᵥ n = 1` and `1 < γ`.
2. **Single-element and periodic multi-element 3D atmospheric DG entropy stability**
   (`deriv_elementDiscreteEntropy_atmos_es_le`,
   `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es`,
   `deriv_totalElementDiscreteEntropy_atmos_periodic_es_le`): specializes Lemma 4 (Sec. 4.5,
   Eq. (65)) and Theorem 5 (Sec. 4.5, Eq. (72), ll. 1730–1750) to the 3D rotating, gravitating
   atmospheric Euler system, proving exact quadratic interface dissipation and monotonic total
   entropy decay `dE_tot/dt ≤ 0` under arbitrary differentiable geopotential `φ` and arbitrary
   Coriolis rotation `ω`.
3. **Coupled 3D periodic skew-hybridized DG intended-domain witness**
   (`witness_atmos_periodic_dg_ec_and_es`): instantiates both the conservative (`dE_tot/dt = 0`)
   and matrix-dissipative (`dE_tot/dt < 0`) 3D atmospheric DG theorems simultaneously on a
   non-collocated under-integrated periodic mesh with `γ = 7 / 5`, nonzero gravity, nonzero
   Coriolis force, and genuinely computed `L²` entropy projection `qTilde`.

## Main declarations

- `Papers.arxiv_2110_15920`: `atmosInterfaceDissQuad`, `atmosInterfaceDissQuad_nonneg`,
  `isNormalDissipativeShuffle_atmosMatrixDissFlux`,
  `fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux`,
  `deriv_elementDiscreteEntropy_atmos_es_le`,
  `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es`,
  `deriv_totalElementDiscreteEntropy_atmos_periodic_es_le`,
  `witness_atmos_periodic_dg_ec_and_es`.

## Source correspondence (`blesdg.tex`)

- Sec. 4.5 (Eq. (61b), Lemma 4 / Eq. (65), Theorem 5 / Eq. (72), ll. 1410–1750) combined with
  Sec. 4.6 (Eq. (76)) and App. A (Eqs. (A.1)–(A.5) and action formulas, ll. 2308–2408):
  `atmosInterfaceDissQuad`, `atmosInterfaceDissQuad_nonneg`,
  `isNormalDissipativeShuffle_atmosMatrixDissFlux`,
  `fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux`,
  `deriv_elementDiscreteEntropy_atmos_es_le`,
  `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es`,
  `deriv_totalElementDiscreteEntropy_atmos_periodic_es_le`,
  `witness_atmos_periodic_dg_ec_and_es`.

## Formalization notes

See `DiscreteEntropyDG` (extra outer component sum in Theorem 5) and `MatrixDissipation` (surface
shuffle inequality sign in Eq. (61b) and Appendix A eigenvector/sign typos).
-/

public section

namespace Papers.arxiv_2110_15920

open Set NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Normal Dissipative Shuffle and Exact Interface Entropy Dissipation -/

section NormalDissipativeShuffle

/-- Quadratic interface entropy dissipation form
`(β(q⁺, x⁺) - β(q⁻, x⁻))ᵀ H_n(q⁻, x⁻, q⁺, x⁺) (β(q⁺, x⁺) - β(q⁻, x⁻))`. -/
def atmosInterfaceDissQuad (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) : ℝ :=
  let jmpβ := atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus
  jmpβ ⬝ᵥ (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ jmpβ)

theorem atmosInterfaceDissQuad_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosInterfaceDissQuad γ φ n qMinus xMinus qPlus xPlus =
      let jmpβ := atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus
      jmpβ ⬝ᵥ (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ jmpβ) := by rfl

@[simp, grind =]
theorem atmosInterfaceDissQuad_apply (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    atmosInterfaceDissQuad γ φ n qMinus xMinus qPlus xPlus =
      (atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus) ⬝ᵥ
        (atmosMatrixDissMatrix γ φ n qMinus xMinus qPlus xPlus *ᵥ
          (atmosEntropyVars γ φ qPlus xPlus - atmosEntropyVars γ φ qMinus xMinus)) := by rfl

/-- Nonnegativity of `atmosInterfaceDissQuad` on admissible state-position pairs for `1 < γ` and
unit normal `n` (`n ⬝ᵥ n = 1`). -/
theorem atmosInterfaceDissQuad_nonneg {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {qMinus : Fin 5 → ℝ} {xMinus : Fin 3 → ℝ}
    (hMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    {qPlus : Fin 5 → ℝ} {xPlus : Fin 3 → ℝ}
    (hPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    0 ≤ atmosInterfaceDissQuad γ φ n qMinus xMinus qPlus xPlus :=
  atmosMatrixDiss_quadForm_nonneg hγ hn hMinus hPlus _

/-- **Normal Dissipative Entropy Shuffle for Atmospheric Matrix Dissipation**: for `1 < γ`, any
geopotential `φ`, and any unit normal `n` (`n ⬝ᵥ n = 1`), the Winters-style matrix-dissipation
surface flux `atmosMatrixDissFlux γ φ` satisfies `IsNormalDissipativeShuffle` on
`atmosStatePosAdmissibleSet φ`. -/
theorem isNormalDissipativeShuffle_atmosMatrixDissFlux {γ : ℝ} (hγ : 1 < γ)
    (φ : (Fin 3 → ℝ) → ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    IsNormalDissipativeShuffle (atmosStatePosAdmissibleSet φ) (atmosEntropyVars γ φ)
      (atmosEntropyFlux γ φ) (atmosMatrixDissFlux γ φ) n := by
  have heq : atmosMatrixDissFlux γ φ = fun m p y q x ↦
      (∑ i : Fin 3, m i • atmosECFlux γ φ i p y q x) -
        (2⁻¹ : ℝ) • (atmosMatrixDissMatrix γ φ m p y q x *ᵥ
          (atmosEntropyVars γ φ q x - atmosEntropyVars γ φ p y)) := by
    ext m p y q x k
    rw [atmosMatrixDissFlux_def, atmosNormalECFlux_def]
  rw [heq]
  exact isNormalDissipativeShuffle_of_matrixDiss (isConservativeShuffle_atmosECFlux hγ φ)
    (fun p y q x _ _ ↦ atmosMatrixDissMatrix_neg_swap γ φ n p y q x)
    (fun _ _ _ _ hpy hqx ↦ posSemidef_atmosMatrixDissMatrix hγ hn hpy hqx)

/-- Exact quadratic formula for the normal interface entropy production of `atmosMatrixDissFlux`:
on any admissible state-position pair, `fluctNormalInterfaceEntropyProd` equals
`-(1 / 2) * atmosInterfaceDissQuad`. -/
theorem fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} (n : Fin 3 → ℝ) {qMinus : Fin 5 → ℝ} {xMinus : Fin 3 → ℝ}
    (hMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    {qPlus : Fin 5 → ℝ} {xPlus : Fin 3 → ℝ}
    (hPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    fluctNormalInterfaceEntropyProd (atmosEntropyVars γ φ) (atmosEntropyFlux γ φ)
        (atmosMatrixDissFlux γ φ) n qMinus xMinus qPlus xPlus =
      -(2⁻¹ : ℝ) * atmosInterfaceDissQuad γ φ n qMinus xMinus qPlus xPlus := by
  have hCS := isConservativeShuffle_atmosECFlux hγ φ
  have hcons : atmosEntropyVars γ φ qMinus xMinus ⬝ᵥ
        atmosNormalECFlux γ φ n qMinus xMinus qPlus xPlus +
      atmosEntropyVars γ φ qPlus xPlus ⬝ᵥ
        atmosNormalECFlux γ φ (-n) qPlus xPlus qMinus xMinus =
      ∑ i : Fin 3, n i *
        (atmosEntropyFlux γ φ i qPlus xPlus - atmosEntropyFlux γ φ i qMinus xMinus) := by
    simp only [atmosNormalECFlux_def, dotProduct_sum, Pi.neg_apply, neg_smul, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← (hCS i).apply hMinus hPlus]; ring
  have hjmp := atmosMatrixDissFlux_interface_jump_identity γ φ n qMinus xMinus qPlus xPlus
  dsimp only at hjmp
  rw [fluctNormalInterfaceEntropyProd_apply, atmosInterfaceDissQuad_apply, hjmp, hcons]
  ring

end NormalDissipativeShuffle

/-! ### 2. Single-Element and Periodic Multi-Element 3D Atmospheric DG Entropy Stability -/

section AtmosphericDGEntropyStability

/-- **Single-Element 3D Atmospheric DG Semi-Discrete Entropy Inequality**: on a single curvilinear
skew-hybridized 3D element with `atmosECFlux γ φ` in the volume, Coriolis source `atmosSource ω`,
and `atmosMatrixDissFlux γ φ` on unit-normal faces, the volume source entropy production vanishes
and the element discrete entropy rate is bounded above purely by the exterior trace terms. -/
theorem deriv_elementDiscreteEntropy_atmos_es_le
    {nv nf np : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv jv : Fin nv → ℝ}
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin 3 → Fin 3 → Fin nv → ℝ} {Gf GfExt : Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag bfDiagExt : Fin 3 → Fin nf → ℝ}
    {𝒟surf 𝒟surfPlus : Fin 3 → Fin nf → Fin 5 → ℝ}
    {wJ : Fin nf → ℝ} {nOut : Fin nf → Fin 3 → ℝ}
    {qTilde : Fin nv ⊕ Fin nf → Fin 5 → ℝ}
    {xv : Fin nv → Fin 3 → ℝ} {xf xExt : Fin nf → Fin 3 → ℝ}
    {qExt : Fin nf → Fin 5 → ℝ} {qN : ℝ → Fin 5 → Fin np → ℝ} {t : ℝ}
    (hM : IsUnit (volumeMassMatrix Vv wv jv))
    (hQ : ∀ k : Fin 3, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin 3, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hq : ∀ r : Fin nv ⊕ Fin nf,
      (qTilde r, Sum.elim xv xf r) ∈ atmosStatePosAdmissibleSet φ)
    (hqExt : ∀ m : Fin nf, (qExt m, xExt m) ∈ atmosStatePosAdmissibleSet φ)
    (hqVol : ∀ r : Fin nv, (fun c ↦ (Vv *ᵥ qN t c) r) ∈ atmosAdmissibleSet (φ (xv r)))
    (hWeight : ∀ m j, physFaceFluxWeight Gf bfDiag m j = wJ m * nOut m j)
    (hWeightExt : ∀ m j, physFaceFluxWeight GfExt bfDiagExt m j = wJ m * (-nOut m j))
    (hwJ : ∀ m, 0 ≤ wJ m) (hnUnit : ∀ m, nOut m ⬝ᵥ nOut m = 1)
    (h𝒟 : ∀ m : Fin nf, ∑ j : Fin 3, physFaceFluxWeight Gf bfDiag m j • 𝒟surf j m =
      wJ m • atmosMatrixDissFlux γ φ (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
    (h𝒟Plus : ∀ m : Fin nf, ∑ j : Fin 3, physFaceFluxWeight GfExt bfDiagExt m j • 𝒟surfPlus j m =
      wJ m • atmosMatrixDissFlux γ φ (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m))
    (hβproj : ∀ r : Fin nv ⊕ Fin nf,
      atmosEntropyVars γ φ (qTilde r) (Sum.elim xv xf r) =
        fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv jv *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α)) r)
    (hode : ∀ α : Fin 5, HasDerivAt (fun τ ↦ qN τ α)
      (fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        (atmosECFlux γ φ) (atmosSource ω) 𝒟surf qTilde xv xf α) t) :
    deriv (fun τ ↦ elementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qN τ)) t ≤
      ∑ j : Fin 3, ∑ k : Fin 3, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal (GfExt j k) *ᵥ
          (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ atmosEntropyFlux γ φ j (qExt m) (xExt m))) +
        ∑ α : Fin 5, (fun m ↦ atmosEntropyVars γ φ (qExt m) (xExt m) α) ⬝ᵥ
          (Matrix.diagonal (GfExt j k) *ᵥ
            (Matrix.diagonal (bfDiagExt k) *ᵥ fun m ↦ 𝒟surfPlus j m α))) := by
  have hη (r : Fin nv) := (isEntropyVarsAt_atmos hγ φ (hqVol r)).hasFDerivAt.differentiableAt
  have hβ (r : Fin nv) (v : Fin 5 → ℝ) :
      fderiv ℝ (fun q ↦ atmosEntropy γ φ q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r) v =
        atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ v := by
    rw [(isEntropyVarsAt_atmos hγ φ (hqVol r)).hasFDerivAt.fderiv, dotProductCLM_apply]
  have hle := deriv_elementDiscreteEntropy_le_paper hM hQ hGCL hSBP
    (isConservativeShuffle_atmosECFlux hγ φ) hq hqExt hWeight hWeightExt hwJ h𝒟 h𝒟Plus
    (fun m ↦ isNormalDissipativeShuffle_atmosMatrixDissFlux hγ φ (hnUnit m)) hβproj hode hη hβ
  have hsrc : (∑ r : Fin nv, wv r * jv r *
      (atmosEntropyVars γ φ (qTilde (Sum.inl r)) (xv r) ⬝ᵥ
        atmosSource ω (qTilde (Sum.inl r)) (xv r))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [atmosEntropyVars_dot_atmosSource_eq_zero, mul_zero]
  rwa [hsrc, zero_add] at hle

/-- **Exact Quadratic Entropy-Dissipation Identity for Periodic 3D Atmospheric DG**: on any closed
periodic 3D skew-hybridized SBP mesh using `atmosECFlux γ φ` in the volume and
`atmosMatrixDissFlux γ φ` at element interfaces, the exact semi-discrete time derivative of total
discrete entropy equals `-(1 / 4) ∑_f w^J_f * atmosInterfaceDissQuad` regardless of the
geopotential `φ` and Coriolis rotation `ω`. -/
theorem hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es
    {κ : Type*} [Fintype κ] {nv nf np : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ}
    {wv : Fin nv → ℝ} {jv : κ → Fin nv → ℝ}
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : κ → Fin 3 → Fin 3 → Fin nv → ℝ} {Gf : κ → Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag : Fin 3 → Fin nf → ℝ} {𝒟surf : κ → Fin 3 → Fin nf → Fin 5 → ℝ}
    {opp : κ × Fin nf → κ × Fin nf} {wJ : κ × Fin nf → ℝ} {nOut : κ × Fin nf → Fin 3 → ℝ}
    {qTilde : κ → Fin nv ⊕ Fin nf → Fin 5 → ℝ}
    {xv : κ → Fin nv → Fin 3 → ℝ} {xf : κ → Fin nf → Fin 3 → ℝ}
    {qN : ℝ → κ → Fin 5 → Fin np → ℝ} {t : ℝ}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin 3, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin 3, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ atmosStatePosAdmissibleSet φ)
    (hqVol : ∀ k : κ, ∀ r : Fin nv,
      (fun c ↦ (Vv *ᵥ qN t k c) r) ∈ atmosAdmissibleSet (φ (xv k r)))
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (h𝒟 : ∀ k m, ∑ j : Fin 3, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surf k j m =
      wJ (k, m) • atmosMatrixDissFlux γ φ (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2))
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      atmosEntropyVars γ φ (qTilde k r) (Sum.elim (xv k) (xf k) r) =
        fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin 5, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        (atmosECFlux γ φ) (atmosSource ω) (𝒟surf k) (qTilde k) (xv k) (xf k) α) t) :
    HasDerivAt
      (fun τ ↦ totalElementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qN τ))
      (-(4⁻¹ : ℝ) * ∑ f : κ × Fin nf, wJ f *
        atmosInterfaceDissQuad γ φ (nOut f)
          (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
          (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2)) t := by
  have hη (k : κ) (r : Fin nv) :=
    (isEntropyVarsAt_atmos hγ φ (hqVol k r)).hasFDerivAt.differentiableAt
  have hβ (k : κ) (r : Fin nv) (v : Fin 5 → ℝ) :
      fderiv ℝ (fun q ↦ atmosEntropy γ φ q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
        atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v := by
    rw [(isEntropyVarsAt_atmos hγ φ (hqVol k r)).hasFDerivAt.fderiv, dotProductCLM_apply]
  have hclosed := hasDerivAt_totalElementDiscreteEntropy_closed hM hQ hGCL hSBP
    (isConservativeShuffle_atmosECFlux hγ φ) hq hopp hwJ_opp hn_opp hWeight h𝒟 hβproj hode hη hβ
  have hsrc : (∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
      (atmosEntropyVars γ φ (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ
        atmosSource ω (qTilde k (Sum.inl r)) (xv k r))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [atmosEntropyVars_dot_atmosSource_eq_zero, mul_zero]
  have hface (f : κ × Fin nf) :
      fluctNormalInterfaceEntropyProd (atmosEntropyVars γ φ) (atmosEntropyFlux γ φ)
        (atmosMatrixDissFlux γ φ) (nOut f)
        (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) =
      -(2⁻¹ : ℝ) * atmosInterfaceDissQuad γ φ (nOut f)
        (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) :=
    fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux hγ (nOut f)
      (by simpa using hq f.1 (Sum.inr f.2)) (by simpa using hq (opp f).1 (Sum.inr (opp f).2))
  refine hclosed.congr_deriv ?_
  rw [hsrc, zero_add]
  simp_rw [hface]
  have hmul : ∀ f : κ × Fin nf,
      wJ f * (-(2⁻¹ : ℝ) * atmosInterfaceDissQuad γ φ (nOut f)
          (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
          (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2)) =
        (wJ f * atmosInterfaceDissQuad γ φ (nOut f)
          (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
          (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2)) * (-(2⁻¹ : ℝ)) :=
    fun _ ↦ by ring
  simp_rw [hmul, ← Finset.sum_mul]
  ring

/-- **Periodic Multi-Element 3D Atmospheric DG Entropy Stability**: under nonnegative face surface
weights `0 ≤ wJ f` and unit outward normals `nOut f ⬝ᵥ nOut f = 1`, the semi-discrete 3D
skew-hybridized DG scheme with `atmosECFlux γ φ` in the volume and `atmosMatrixDissFlux γ φ` on
element faces satisfies `dE_tot/dt ≤ 0` for arbitrary geopotential `φ` and Coriolis rotation `ω`. -/
theorem deriv_totalElementDiscreteEntropy_atmos_periodic_es_le
    {κ : Type*} [Fintype κ] {nv nf np : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ}
    {wv : Fin nv → ℝ} {jv : κ → Fin nv → ℝ}
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : κ → Fin 3 → Fin 3 → Fin nv → ℝ} {Gf : κ → Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag : Fin 3 → Fin nf → ℝ} {𝒟surf : κ → Fin 3 → Fin nf → Fin 5 → ℝ}
    {opp : κ × Fin nf → κ × Fin nf} {wJ : κ × Fin nf → ℝ} {nOut : κ × Fin nf → Fin 3 → ℝ}
    {qTilde : κ → Fin nv ⊕ Fin nf → Fin 5 → ℝ}
    {xv : κ → Fin nv → Fin 3 → ℝ} {xf : κ → Fin nf → Fin 3 → ℝ}
    {qN : ℝ → κ → Fin 5 → Fin np → ℝ} {t : ℝ}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin 3, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin 3, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ atmosStatePosAdmissibleSet φ)
    (hqVol : ∀ k : κ, ∀ r : Fin nv,
      (fun c ↦ (Vv *ᵥ qN t k c) r) ∈ atmosAdmissibleSet (φ (xv k r)))
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (hwJ : ∀ f, 0 ≤ wJ f) (hnUnit : ∀ f, nOut f ⬝ᵥ nOut f = 1)
    (h𝒟 : ∀ k m, ∑ j : Fin 3, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surf k j m =
      wJ (k, m) • atmosMatrixDissFlux γ φ (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2))
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      atmosEntropyVars γ φ (qTilde k r) (Sum.elim (xv k) (xf k) r) =
        fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin 5, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        (atmosECFlux γ φ) (atmosSource ω) (𝒟surf k) (qTilde k) (xv k) (xf k) α) t) :
    deriv (fun τ ↦ totalElementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qN τ)) t ≤ 0 := by
  rw [(hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es hγ hM hQ hGCL hSBP hq hqVol hopp
    hwJ_opp hn_opp hWeight h𝒟 hβproj hode).deriv]
  have hsum_nonneg : 0 ≤ ∑ f : κ × Fin nf, wJ f *
      atmosInterfaceDissQuad γ φ (nOut f)
        (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (hwJ f)
      (atmosInterfaceDissQuad_nonneg hγ (hnUnit f)
        (by simpa using hq f.1 (Sum.inr f.2))
        (by simpa using hq (opp f).1 (Sum.inr (opp f).2)))
  linarith

end AtmosphericDGEntropyStability

/-! ### 3. Coupled 3D Periodic Skew-Hybridized DG Intended-Domain Witness -/

section PeriodicAtmosphericWitness

private noncomputable def witAtmosQN (q0 rhs : Fin 2 → Fin 5 → Fin 2 → ℝ) (t τ : ℝ)
    (k : Fin 2) (α : Fin 5) : Fin 2 → ℝ :=
  q0 k α + (τ - t) • rhs k α

private lemma witAtmosQN_hasDerivAt (q0 rhs : Fin 2 → Fin 5 → Fin 2 → ℝ) (t : ℝ)
    (k : Fin 2) (α : Fin 5) :
    HasDerivAt (fun τ ↦ witAtmosQN q0 rhs t τ k α) (rhs k α) t := by
  convert (hasDerivAt_const t (q0 k α)).add (((hasDerivAt_id t).sub_const t).smul_const (rhs k α))
    using 1
  · ext τ; simp [witAtmosQN]
  · simp

/-- **Coupled 3D Periodic Atmospheric DG Non-Vacuity Witness**: on a two-element periodic 3D mesh
using the non-collocated under-integrated `midpointSkewHybridOp`, physical specific-heat ratio
`γ = 7 / 5`, nontrivial geopotential `φ = sampleAtmosGeopotential` (`φ ≠ 0`), nontrivial rotation
`ω = sampleAtmosRotation` producing nonzero Coriolis forcing `atmosSource ω q₁ ≠ 0`, and distinct
admissible 3D states `q₁ ≠ q₂` with genuinely computed `L²` entropy projection `qTilde`:
1. The semi-discrete trajectory using `atmosECFlux` at both volume and surface interfaces satisfies
   exact discrete entropy conservation `HasDerivAt ... 0 t`.
2. The semi-discrete trajectory using `atmosECFlux` in the volume and `atmosMatrixDissFlux` at
   element interfaces satisfies strict discrete entropy dissipation `deriv ... < 0`. -/
theorem witness_atmos_periodic_dg_ec_and_es (t : ℝ) :
    let γ : ℝ := 7 / 5
    let φ := sampleAtmosGeopotential
    let ω := sampleAtmosRotation
    let Vv := midpointVolVandermonde
    let Vf := refIntervalFaceVandermonde
    let wv := midpointVolWeights
    let jv : Fin 2 → Fin 2 → ℝ := fun _ ↦ midpointVolJacobian
    let bfDiag : Fin 3 → Fin 2 → ℝ := fun m r ↦
      if m = 0 then refIntervalFaceWeights r * refIntervalFaceNormals r * refIntervalFaceJacobian r
      else 0
    let Q : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      fun m ↦ if m = 0 then midpointSkewHybridOp else 0
    let Gv : Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ j m _ ↦ if j = m then 1 else 0
    let Gf : Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ j m _ ↦ if j = m then 1 else 0
    let opp : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun f ↦ (1 - f.1, 1 - f.2)
    let xv : Fin 2 → Fin 2 → Fin 3 → ℝ := fun k v ↦ ![2 * (k : ℝ) + midpointVolNodes v, 0, 1]
    let xf : Fin 2 → Fin 2 → Fin 3 → ℝ :=
      fun k m ↦ ![2 * (k : ℝ) + (if m = 0 then -1 else 1), 0, 1]
    let q₁ : Fin 5 → ℝ := ![1, 2, 0, 0, 1431 / 100]
    let q₂ : Fin 5 → ℝ := ![1, 0, 0, 0, 1231 / 100]
    let qN₀ : Fin 2 → Fin 5 → Fin 2 → ℝ := fun k α ↦ ![(if k = 0 then q₁ else q₂) α, 0]
    let qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 5 → ℝ := fun k r ↦
      atmosConsOfEntropyVars γ (φ (Sum.elim (xv k) (xf k) r))
        (fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN₀ k c) v) (xv k v) α)) r)
    let nOut : Fin 2 × Fin 2 → Fin 3 → ℝ := fun f ↦ ![if f.2 = 0 then -1 else 1, 0, 0]
    let 𝒟surfEC : Fin 2 → Fin 3 → Fin 2 → Fin 5 → ℝ := fun k j m ↦
      atmosECFlux γ φ j (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2)
    let 𝒟surfES : Fin 2 → Fin 3 → Fin 2 → Fin 5 → ℝ := fun k j m ↦
      nOut (k, m) j • atmosMatrixDissFlux γ φ (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2)
    q₁ ≠ q₂ ∧ φ (xv 0 0) ≠ 0 ∧ atmosSource ω q₁ (xv 0 0) ≠ 0 ∧
      (∀ k r, qTilde k r = if k = 0 then q₁ else q₂) ∧
      (∃ qNEC qNES : ℝ → Fin 2 → Fin 5 → Fin 2 → ℝ,
        qNEC t = qN₀ ∧ qNES t = qN₀ ∧
        (∀ k α, HasDerivAt (fun τ ↦ qNEC τ k α)
          (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
            (atmosECFlux γ φ) (atmosSource ω) (𝒟surfEC k) (qTilde k) (xv k) (xf k) α) t) ∧
        (∀ k α, HasDerivAt (fun τ ↦ qNES τ k α)
          (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
            (atmosECFlux γ φ) (atmosSource ω) (𝒟surfES k) (qTilde k) (xv k) (xf k) α) t) ∧
        HasDerivAt
          (fun τ ↦ totalElementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qNEC τ)) 0 t ∧
        deriv
          (fun τ ↦ totalElementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qNES τ)) t < 0) := by
  intro γ φ ω Vv Vf wv jv bfDiag Q Gv Gf opp xv xf q₁ q₂ qN₀ qTilde nOut 𝒟surfEC 𝒟surfES
  have hγ : 1 < γ := by norm_num [γ]
  let xRef : Fin 3 → ℝ := ![0, 0, 1]
  have hφ_xv : ∀ k v, φ (xv k v) = φ xRef := fun _ _ ↦ by
    simp [φ, sampleAtmosGeopotential_def, xv, xRef]
  have hφ_xf : ∀ k m, φ (xf k m) = φ xRef := fun _ _ ↦ by
    simp [φ, sampleAtmosGeopotential_def, xf, xRef]
  have hφ_sum : ∀ k r, φ (Sum.elim (xv k) (xf k) r) = φ xRef := fun k r ↦ by
    rcases r with v | m
    · exact hφ_xv k v
    · exact hφ_xf k m
  have hq₁_adm : q₁ ∈ atmosAdmissibleSet (φ xRef) := by
    rw [mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₁, φ, sampleAtmosGeopotential_def, xRef]
  have hq₂_adm : q₂ ∈ atmosAdmissibleSet (φ xRef) := by
    rw [mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₂, φ, sampleAtmosGeopotential_def, xRef]
  have hqk_adm : ∀ k : Fin 2, (if k = 0 then q₁ else q₂) ∈ atmosAdmissibleSet (φ xRef) :=
    fun k ↦ by fin_cases k <;> simp [hq₁_adm, hq₂_adm]
  have hM : ∀ k : Fin 2, IsUnit (volumeMassMatrix Vv wv (jv k)) :=
    fun _ ↦ posDef_midpoint_volumeMassMatrix.isUnit
  have hVv_const (a : ℝ) : Vv *ᵥ ![a, 0] = fun _ ↦ a := by
    ext v; fin_cases v <;> simp [Vv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hVf_const (a : ℝ) : Vf *ᵥ ![a, 0] = fun _ ↦ a := by
    ext m; fin_cases m <;> simp [Vf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hqv_eval (k : Fin 2) (v : Fin 2) :
      (fun c ↦ (Vv *ᵥ qN₀ k c) v) = if k = 0 then q₁ else q₂ := by
    ext c; dsimp only [qN₀]; rw [hVv_const]
  have hβ_const (q : Fin 5 → ℝ) (y : Fin 3 → ℝ) (hy : φ y = φ xRef) :
      atmosEntropyVars γ φ q y = atmosEntropyVars γ φ q xRef := by
    simp only [atmosEntropyVars_def, hy]
  have hproj_eval (k : Fin 2) (r : Fin 2 ⊕ Fin 2) :
      (fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
        atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN₀ k c) v) (xv k v) α)) r) =
      atmosEntropyVars γ φ (if k = 0 then q₁ else q₂) xRef := by
    ext α
    have hvol : (fun v : Fin 2 ↦
        atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN₀ k c) v) (xv k v) α) =
        Vv *ᵥ ![atmosEntropyVars γ φ (if k = 0 then q₁ else q₂) xRef α, 0] := by
      rw [hVv_const]; ext v; rw [hqv_eval k v, hβ_const _ _ (hφ_xv k v)]
    rw [hvol, quadProj_mulVec_vandermonde (hM k), combinedVandermonde_mulVec, hVv_const, hVf_const]
    rcases r with v | m <;> rfl
  have hqTilde : ∀ k r, qTilde k r = if k = 0 then q₁ else q₂ := fun k r ↦ by
    dsimp only [qTilde]
    rw [hproj_eval k r, hφ_sum k r]
    exact atmosConsOfEntropyVars_atmosEntropyVars hγ (hqk_adm k) xRef
  have hβproj : ∀ k : Fin 2, ∀ r : Fin 2 ⊕ Fin 2,
      atmosEntropyVars γ φ (qTilde k r) (Sum.elim (xv k) (xf k) r) =
        fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN₀ k c) v) (xv k v) α)) r := fun k r ↦ by
    rw [hqTilde k r, hβ_const _ _ (hφ_sum k r), hproj_eval k r]
  have hQ : ∀ m : Fin 3, IsExactForConstants (Q m) := fun m ↦ by
    fin_cases m
    · exact isExactForConstants_midpointSkewHybridOp
    · simp [Q]
    · simp [Q]
  have hGCL : ∀ k : Fin 2, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)) := fun k ↦ by
    have hsum_const (j m : Fin 3) :
        Sum.elim (Gv k j m) (Gf k j m) = fun _ ↦ if j = m then 1 else 0 := by
      ext r; rcases r with v | f <;> rfl
    simpa only [hsum_const] using isDiscreteGCL_const hQ (fun j m ↦ if j = m then 1 else 0)
  have hSBP : ∀ m : Fin 3, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)) :=
    fun m ↦ by
      fin_cases m
      · change (if (0 : Fin 3) = 0 then midpointSkewHybridOp else 0) +
            (if (0 : Fin 3) = 0 then midpointSkewHybridOp else 0)ᵀ =
            Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun r ↦
              if (0 : Fin 3) = 0 then
                refIntervalFaceWeights r * refIntervalFaceNormals r * refIntervalFaceJacobian r
              else 0))
        simp only [↓reduceIte]
        rw [midpoint_skewHybridSBPOp_add_transpose, surfaceNormalQuad_eq_diagonal]
      · ext r s; rcases r with r | r <;> rcases s with s | s <;> simp [Q, bfDiag]
      · ext r s; rcases r with r | r <;> rcases s with s | s <;> simp [Q, bfDiag]
  have hq_adm : ∀ k : Fin 2, ∀ r : Fin 2 ⊕ Fin 2,
      (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ atmosStatePosAdmissibleSet φ := fun k r ↦ by
    rw [mem_atmosStatePosAdmissibleSet_iff, hqTilde k r, hφ_sum k r]
    exact hqk_adm k
  have hqVol : ∀ k : Fin 2, ∀ r : Fin 2,
      (fun c ↦ (Vv *ᵥ qN₀ k c) r) ∈ atmosAdmissibleSet (φ (xv k r)) := fun k r ↦ by
    rw [hqv_eval k r, hφ_xv k r]; exact hqk_adm k
  have hφ_diff : ∀ k : Fin 2, ∀ r : Fin 2, DifferentiableAt ℝ φ (xv k r) := fun k r ↦ by
    rw [show φ = fun y : Fin 3 → ℝ ↦ (981 / 100 : ℝ) * y 2 from
      funext fun y ↦ sampleAtmosGeopotential_def y]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      2).differentiableAt).const_mul (981 / 100)
  let wJ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  have hopp : ∀ f, opp (opp f) = f := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hwJ_opp : ∀ f, wJ (opp f) = wJ f := fun _ ↦ rfl
  have hn_opp : ∀ f, nOut (opp f) = -nOut f := fun ⟨a, b⟩ ↦ by
    ext i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [nOut, opp]
  have hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j :=
    fun ⟨a, b⟩ j ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases j <;>
        simp [Gf, bfDiag, wJ, nOut, refIntervalFaceWeights_apply, refIntervalFaceNormals_apply,
          refIntervalFaceJacobian_apply]
  have hnUnit : ∀ f, nOut f ⬝ᵥ nOut f = 1 := fun ⟨a, b⟩ ↦ by
    fin_cases a <;> fin_cases b <;> simp [nOut, dotProduct, Fin.sum_univ_three]
  have h𝒟ES : ∀ k m, ∑ j : Fin 3, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surfES k j m =
      wJ (k, m) • atmosMatrixDissFlux γ φ (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2) := fun k m ↦ by
    dsimp only [𝒟surfES]
    simp_rw [hWeight (k, m), wJ, one_mul, one_smul, smul_smul, ← Finset.sum_smul]
    have hsq : (∑ j : Fin 3, nOut (k, m) j * nOut (k, m) j) = 1 := hnUnit (k, m)
    rw [hsq, one_smul]
  let rhsEC : Fin 2 → Fin 5 → Fin 2 → ℝ := fun k α ↦
    fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
      (atmosECFlux γ φ) (atmosSource ω) (𝒟surfEC k) (qTilde k) (xv k) (xf k) α
  let rhsES : Fin 2 → Fin 5 → Fin 2 → ℝ := fun k α ↦
    fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
      (atmosECFlux γ φ) (atmosSource ω) (𝒟surfES k) (qTilde k) (xv k) (xf k) α
  let qNEC := witAtmosQN qN₀ rhsEC t
  let qNES := witAtmosQN qN₀ rhsES t
  have hEC_t : qNEC t = qN₀ := by ext k α i; simp [qNEC, witAtmosQN]
  have hES_t : qNES t = qN₀ := by ext k α i; simp [qNES, witAtmosQN]
  have hodeEC : ∀ k α, HasDerivAt (fun τ ↦ qNEC τ k α) (rhsEC k α) t :=
    witAtmosQN_hasDerivAt qN₀ rhsEC t
  have hodeES : ∀ k α, HasDerivAt (fun τ ↦ qNES τ k α) (rhsES k α) t :=
    witAtmosQN_hasDerivAt qN₀ rhsES t
  have hderivEC := hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_ec hγ hM hQ hGCL hSBP
    hq_adm (by simpa only [hEC_t] using hqVol) hφ_diff hopp hwJ_opp hn_opp hWeight
    (by simpa only [hEC_t] using hβproj) hodeEC
  have hderivES := hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_es hγ hM hQ hGCL hSBP
    hq_adm (by simpa only [hES_t] using hqVol) hopp hwJ_opp hn_opp hWeight h𝒟ES
    (by simpa only [hES_t] using hβproj) hodeES
  have hq_ne : q₁ ≠ q₂ := fun heq ↦ by
    have h1 := congr_fun heq 1; norm_num [q₁, q₂] at h1
  have hφ_ne : φ (xv 0 0) ≠ 0 := by
    rw [hφ_xv 0 0]; norm_num [φ, sampleAtmosGeopotential_def, xRef]
  have hcor_ne : atmosSource ω q₁ (xv 0 0) ≠ 0 := fun hz ↦ by
    have h2 := congr_fun hz 2
    simp only [atmosSource_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      atmosCoriolis_apply, Fin.sum_univ_three, leviCivita3_eq_source_cases, momIdx_zero, momIdx_one,
      momIdx_two, ω, sampleAtmosRotation_def, atmosVelocity_apply, q₁] at h2
    norm_num at h2
  refine ⟨hq_ne, hφ_ne, hcor_ne, hqTilde, qNEC, qNES, hEC_t, hES_t, hodeEC, hodeES, hderivEC, ?_⟩
  rw [hderivES.deriv]
  let term : Fin 2 × Fin 2 → ℝ := fun f ↦ wJ f *
    atmosInterfaceDissQuad γ φ (nOut f)
      (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
      (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2)
  have hterm_nonneg : ∀ f : Fin 2 × Fin 2, 0 ≤ term f := fun f ↦
    mul_nonneg zero_le_one (atmosInterfaceDissQuad_nonneg hγ (hnUnit f)
      (by simpa using hq_adm f.1 (Sum.inr f.2))
      (by simpa using hq_adm (opp f).1 (Sum.inr (opp f).2)))
  have hterm_pos : 0 < term (0, 1) := by
    rcases erratum_reversed_surface_shuffle with ⟨_, _, _, _, hstrict, _⟩
    have hmat_eq : atmosMatrixDissMatrix γ φ (nOut (0, 1)) q₁ (xf 0 1) q₂ (xf 1 0) =
        atmosMatrixDissMatrix γ φ ![1, 0, 0] q₁ xRef q₂ xRef := by
      ext r c
      simp only [atmosMatrixDissMatrix_apply, atmosMatrixDissAction_def, atmosWaveWeight1_def,
        atmosWaveWeight2_def, atmosWaveWeight3_def, atmosSoundSpeedStar_def,
        atmosPressureStar_def, atmosEnthalpyStar_def, atmosInvTemp_def, atmosPressure_def,
        hφ_xf 0 1, hφ_xf 1 0, show nOut (0, 1) = ![1, 0, 0] by ext i; fin_cases i <;> rfl]
    have hpos_xRef : 0 < atmosInterfaceDissQuad γ φ ![1, 0, 0] q₁ xRef q₂ xRef := by
      have hid := fluctNormalInterfaceEntropyProd_atmosMatrixDissFlux hγ (![1, 0, 0])
        (mem_atmosStatePosAdmissibleSet_iff.mpr hq₁_adm)
        (mem_atmosStatePosAdmissibleSet_iff.mpr hq₂_adm)
      rw [fluctNormalInterfaceEntropyProd_apply] at hid
      linarith [hstrict, hid]
    dsimp only [term, wJ]
    have hopp01 : opp (0, 1) = (1, 0) := rfl
    rw [one_mul, hopp01, atmosInterfaceDissQuad_apply, hqTilde 0 (Sum.inr 1), hqTilde 1 (Sum.inr 0)]
    simp only [↓reduceIte, show (1 : Fin 2) = 0 ↔ False by decide]
    rw [hβ_const q₁ _ (hφ_xf 0 1), hβ_const q₂ _ (hφ_xf 1 0), hmat_eq,
      ← atmosInterfaceDissQuad_apply]
    exact hpos_xRef
  have hsum_pos : 0 < ∑ f : Fin 2 × Fin 2, term f :=
    Finset.sum_pos' (fun f _ ↦ hterm_nonneg f) ⟨(0, 1), Finset.mem_univ _, hterm_pos⟩
  change -(4⁻¹ : ℝ) * ∑ f : Fin 2 × Fin 2, term f < 0
  linarith

end PeriodicAtmosphericWitness

end

end Papers.arxiv_2110_15920
