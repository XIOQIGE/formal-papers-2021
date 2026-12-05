module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "On a matrix element representation of special functions associated with toric
   varieties", arXiv:2112.15013, https://arxiv.org/abs/2112.15013. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, and
S. V. Oblezin, "On a matrix element representation of special functions associated with toric
varieties", arXiv:2112.15013 (v1), https://arxiv.org/abs/2112.15013. Original paper copyright (c)
2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2112_15013.MatrixElement
public import TauCeti.Topology.Algebra.Projectivization
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Complex Projective Space Example: Symplectic Quotient, Mirror Period, and QDE

Formalization of the complex projective space $\mathbb{P}^\ell = \mathbb{C}^{\ell+1} /\!/ S^1$
example from A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, *On a matrix element representation
of special functions associated with toric varieties* (`arXiv:2112.15013v1`).

## Main declarations

* `Papers.arxiv_2112_15013.projChargeMatrix`,
  `Papers.arxiv_2112_15013.toricSubtorusHom_projChargeMatrix_smul`,
  `Papers.arxiv_2112_15013.surjective_toricProj_projChargeMatrix`,
  `Papers.arxiv_2112_15013.col_pos_projChargeMatrix`,
  `Papers.arxiv_2112_15013.projKerVec`,
  `Papers.arxiv_2112_15013.projKerBasis`:
  the diagonal $S^1$ charge matrix $(1, \ldots, 1)$, diagonal circle action on
  $\mathbb{C}^{\ell+1}$, surjectivity and column-positivity checks for all $\ell \in \mathbb{N}$,
  and explicit $\mathbb{R}$-basis $\{e_k - e_{\ell+1}\}_{k=1}^\ell$ of $\ker(m)$.
* `Papers.arxiv_2112_15013.projSymplecticQuotientHomeomorph`:
  canonical homeomorphism
  $\mathbb{C}^{\ell+1} /\!/_\xi S^1 \simeq_{\mathrm{t}} \mathbb{C}\mathbb{P}^{\ell}$ for every
  positive momentum level $\xi_0 > 0$.
* `Papers.arxiv_2112_15013.projWavefunction`,
  `Papers.arxiv_2112_15013.projWavefunction_eq_integral`,
  `Papers.arxiv_2112_15013.projWavefunction_zero_eq`,
  `Papers.arxiv_2112_15013.projWavefunction_eq_toricMatrixElement`,
  `Papers.arxiv_2112_15013.toricMatrixElement_mul_eq_of_sum_eq_one`:
  one-variable mirror period wavefunction $\Psi_\lambda(e^x)$, Dirac-delta integral
  representation, closed-form benchmark at $\ell = 0$, oscillator matrix element representation
  $\langle \psi_L | e^{x \sum_{i=1}^{\ell+1} a_i H_i} | \psi_R \rangle$, and independence of
  weights $\{a_i\}$ summing to $1$.
* `Papers.arxiv_2112_15013.proj_psiR_eGen`,
  `Papers.arxiv_2112_15013.proj_psiL_prod_fGen`,
  `Papers.arxiv_2112_15013.proj_psiL_hGen_sub_hGen`,
  `Papers.arxiv_2112_15013.proj_psiL_hGen_sub_hGen_expSumH_psiR`:
  defining left and right vector constraints in $\pi_{\lambda, 1}$.
* `Papers.arxiv_2112_15013.projCasimirOp`,
  `Papers.arxiv_2112_15013.projCasimirOp_eq_zero`,
  `Papers.arxiv_2112_15013.projDiffFactor`,
  `Papers.arxiv_2112_15013.projDiffProd`,
  `Papers.arxiv_2112_15013.projWavefunction_qde`:
  vanishing Casimir-type polynomial $\mathcal{C}_{\ell+1}$ and one-dimensional quantum differential
  equation $\left\{\prod_{i=1}^{\ell+1} (\mathrm{i}\lambda_i - \partial_x) - e^x\right\}
  \Psi_\lambda(e^x) = 0$.

## Source correspondence

* Diagonal $S^1$ action on $\mathbb{C}^{\ell+1}$ and symplectic reduction
  $\mathbb{P}^\ell = \mathbb{C}^{\ell+1} /\!/ S^1$ (`main.tex`, lines 519--530):
  `projChargeMatrix`, `toricSubtorusHom_projChargeMatrix_smul`,
  `toricSubtorusHom_projChargeMatrix_exp_smul`, `toricProj_projChargeMatrix_apply`,
  `subtorusMomentumMap_projChargeMatrix_apply`, `projSymplecticQuotientHomeomorph`.
* Mirror period  and matrix element representation  (`main.tex`, lines
  530--547, 554--555): `projWavefunction`, `projWavefunction_eq_integral`,
  `toricConstraint_projChargeMatrix`, `projWavefunction_zero_eq`,
  `projWavefunction_eq_toricMatrixElement`, `projWavefunction_eq_psiL_expSumH_psiR`,
  `toricMatrixElement_mul_eq_of_sum_eq_one`.
* Defining constraints  (`main.tex`, lines 548--553): `proj_psiR_eGen`,
  `proj_psiL_prod_fGen`, `proj_psiL_hGen_sub_hGen`, `proj_psiL_hGen_sub_hGen_expSumH_psiR`.
* Trivial-acting operator $\mathcal{C}_{\ell+1}$ and quantum differential equation (`main.tex`,
  lines 555--569): `projCasimirOp`, `projCasimirOp_eq_casimirPolyRep`, `projCasimirOp_eq_zero`,
  `projDiffFactor`, `projDiffProd`, `projWavefunction_qde`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Topology PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff LinearAlgebra.Projectivization

namespace Papers.arxiv_2112_15013

/-! ### 1. Diagonal $S^1$ Charge Matrix, Torus Action, and Kernel Basis -/

section ChargeMatrixAndKernel

/-- The $1 \times (\ell + 1)$ charge matrix $(1, \ldots, 1)$ defining the diagonal $S^1$ action on
$\mathbb{C}^{\ell+1}$ whose symplectic reduction is $\mathbb{P}^\ell$. -/
def projChargeMatrix (ℓ : ℕ) : Matrix (Fin 1) (Fin (ℓ + 1)) ℕ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `projChargeMatrix`. -/
theorem projChargeMatrix_def (ℓ : ℕ) :
    projChargeMatrix ℓ = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem projChargeMatrix_apply (ℓ : ℕ) (α : Fin 1) (j : Fin (ℓ + 1)) :
    projChargeMatrix ℓ α j = 1 := by rfl

@[grind =]
theorem toricSubtorusHom_projChargeMatrix_apply (ℓ : ℕ) (θ : Fin 1 → Circle)
    (j : Fin (ℓ + 1)) :
    toricSubtorusHom (projChargeMatrix ℓ) θ j = θ 0 := by
  simp [toricSubtorusHom_apply]

/-- Diagonal $S^1$ action on $\mathbb{C}^{\ell+1}$ induced by `projChargeMatrix ℓ`:
`θ • z = fun j ↦ (θ 0 : ℂ) * z j`. -/
theorem toricSubtorusHom_projChargeMatrix_smul (ℓ : ℕ) (θ : Fin 1 → Circle)
    (z : Fin (ℓ + 1) → ℂ) :
    toricSubtorusHom (projChargeMatrix ℓ) θ • z = fun j ↦ (θ 0 : ℂ) * z j := by
  ext j
  change ((toricSubtorusHom (projChargeMatrix ℓ) θ j : Circle) : ℂ) * z j = _
  rw [toricSubtorusHom_projChargeMatrix_apply]

/-- Explicit angle parametrization of the diagonal circle action on $\mathbb{C}^{\ell+1}$:
$(z_1, \ldots, z_{\ell+1}) \mapsto (z_1 e^{\mathrm{i}\theta_0}, \ldots,
z_{\ell+1} e^{\mathrm{i}\theta_0})$. -/
theorem toricSubtorusHom_projChargeMatrix_exp_smul (ℓ : ℕ) (θ₀ : ℝ) (z : Fin (ℓ + 1) → ℂ) :
    toricSubtorusHom (projChargeMatrix ℓ) (fun _ ↦ Circle.exp θ₀) • z =
      fun j ↦ z j * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
  ext j; rw [toricSubtorusHom_projChargeMatrix_smul, Circle.coe_exp]; ring_nf

@[grind =]
theorem toricProj_projChargeMatrix_apply (ℓ : ℕ) (y : Fin (ℓ + 1) → ℝ) (α : Fin 1) :
    toricProj (projChargeMatrix ℓ) y α = ∑ j, y j := by simp [toricProj_apply]

@[grind =]
theorem subtorusMomentumMap_projChargeMatrix_apply (ℓ : ℕ) (z : Fin (ℓ + 1) → ℂ) (α : Fin 1) :
    subtorusMomentumMap (projChargeMatrix ℓ) z α = ∑ j, ‖z j‖ ^ 2 / 2 := by
  simp [subtorusMomentumMap_apply]

/-- Surjectivity of `toricProj (projChargeMatrix ℓ)` for every $\ell \in \mathbb{N}$. -/
theorem surjective_toricProj_projChargeMatrix (ℓ : ℕ) :
    Function.Surjective (toricProj (projChargeMatrix ℓ)) := fun x ↦
  ⟨Pi.single 0 (x 0), by ext α; rw [Fin.eq_zero α, toricProj_projChargeMatrix_apply]; simp⟩

/-- Column positivity of `projChargeMatrix ℓ` for every $\ell \in \mathbb{N}$. -/
theorem col_pos_projChargeMatrix (ℓ : ℕ) :
    ∀ j : Fin (ℓ + 1), ∃ α : Fin 1, 0 < projChargeMatrix ℓ α j := fun _ ↦ ⟨0, by simp⟩

/-- Dimension of $\ker(\mathrm{toricProj}\, (\mathrm{projChargeMatrix}\,\ell))$ equals $\ell$. -/
theorem finrank_ker_toricProj_projChargeMatrix (ℓ : ℕ) :
    Module.finrank ℝ (LinearMap.ker (toricProj (projChargeMatrix ℓ))) = ℓ := by
  rw [finrank_ker_toricProj (surjective_toricProj_projChargeMatrix ℓ)]; simp

/-- Characterization of $\ker(\mathrm{toricProj}\, (\mathrm{projChargeMatrix}\,\ell))$ as the
zero-sum hyperplane $\sum_{j=0}^\ell v_j = 0$. -/
@[grind =]
theorem mem_ker_toricProj_projChargeMatrix_iff {ℓ : ℕ} {v : Fin (ℓ + 1) → ℝ} :
    v ∈ LinearMap.ker (toricProj (projChargeMatrix ℓ)) ↔ ∑ j, v j = 0 := by
  rw [mem_ker_toricProj_iff]; simp

/-- Standard kernel basis vector $e_k - e_{\ell+1}$ in $\mathbb{R}^{\ell+1}$ for
$k : \mathrm{Fin}\,\ell$. -/
def projKerVec (ℓ : ℕ) (k : Fin ℓ) : Fin (ℓ + 1) → ℝ :=
  Pi.single k.castSucc 1 - Pi.single (Fin.last ℓ) 1

/-- Definitional unfolding of `projKerVec`. -/
theorem projKerVec_def (ℓ : ℕ) (k : Fin ℓ) :
    projKerVec ℓ k = Pi.single k.castSucc 1 - Pi.single (Fin.last ℓ) 1 := by rfl

@[simp, grind =]
theorem projKerVec_apply (ℓ : ℕ) (k : Fin ℓ) (j : Fin (ℓ + 1)) :
    projKerVec ℓ k j = (if j = k.castSucc then 1 else 0) - if j = Fin.last ℓ then 1 else 0 := by
  simp [projKerVec_def, Pi.single_apply]

/-- Every vector `projKerVec ℓ k` belongs to
$\ker(\mathrm{toricProj}\,(\mathrm{projChargeMatrix}\,\ell))$. -/
theorem projKerVec_mem_ker (ℓ : ℕ) (k : Fin ℓ) :
    projKerVec ℓ k ∈ LinearMap.ker (toricProj (projChargeMatrix ℓ)) := by
  rw [mem_ker_toricProj_projChargeMatrix_iff, projKerVec_def]
  simp [Finset.sum_sub_distrib]

/-- Explicit $\mathbb{R}$-basis $\{e_k - e_{\ell+1}\}_{k : \mathrm{Fin}\,\ell}$ of
$\ker(\mathrm{toricProj}\, (\mathrm{projChargeMatrix}\,\ell))$. -/
def projKerBasis (ℓ : ℕ) :
    Module.Basis (Fin ℓ) ℝ (LinearMap.ker (toricProj (projChargeMatrix ℓ))) :=
  Module.Basis.ofRepr
    { toFun := fun v ↦ Finsupp.equivFunOnFinite.symm (fun k : Fin ℓ ↦ v.1 k.castSucc)
      invFun := fun l ↦
        ⟨∑ k : Fin ℓ, l k • projKerVec ℓ k,
          Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (projKerVec_mem_ker ℓ k)⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · have hv : ∑ m : Fin (ℓ + 1), v.1 m = 0 :=
            mem_ker_toricProj_projChargeMatrix_iff.mp v.2
          rw [Fin.sum_univ_castSucc] at hv
          have hne : ∀ k : Fin ℓ, Fin.last ℓ ≠ k.castSucc :=
            fun k h ↦ (Fin.castSucc_ne_last k) h.symm
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.coe_equivFunOnFinite_symm, projKerVec_apply, ↓reduceIte]
          have hzero : ∀ k : Fin ℓ,
              v.1 k.castSucc * ((if Fin.last ℓ = k.castSucc then (1 : ℝ) else 0) - 1) =
                -v.1 k.castSucc := fun k ↦ by simp [hne k]
          simp_rw [hzero, Finset.sum_neg_distrib]; linarith
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.coe_equivFunOnFinite_symm]
          simp [Fin.castSucc_ne_last i, Fin.castSucc_inj]
      right_inv := fun l ↦ by
        ext k
        change (∑ i : Fin ℓ, l i • projKerVec ℓ i) k.castSucc = l k
        simp [Fin.castSucc_ne_last k, Fin.castSucc_inj]
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun r v ↦ by ext k; simp }

@[simp, grind =]
theorem projKerBasis_repr_apply (ℓ : ℕ)
    (v : LinearMap.ker (toricProj (projChargeMatrix ℓ))) (k : Fin ℓ) :
    (projKerBasis ℓ).repr v k = v.1 k.castSucc := by rfl

@[simp, grind =]
theorem coe_projKerBasis (ℓ : ℕ) (k : Fin ℓ) :
    ((projKerBasis ℓ k : LinearMap.ker (toricProj (projChargeMatrix ℓ))) :
        Fin (ℓ + 1) → ℝ) =
      projKerVec ℓ k := by
  change (∑ i : Fin ℓ, (Finsupp.single k (1 : ℝ)) i • projKerVec ℓ i) = projKerVec ℓ k
  simp [Finsupp.single_apply]

/-- Non-degeneracy of the kernel for every $\ell \ge 1$ (e.g., $\mathbb{C}\mathbb{P}^1$ and
$\mathbb{C}\mathbb{P}^2$). -/
theorem nontrivial_ker_toricProj_projChargeMatrix {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nontrivial (LinearMap.ker (toricProj (projChargeMatrix ℓ))) := by
  let k0 : Fin ℓ := ⟨0, hℓ⟩
  refine ⟨⟨⟨projKerVec ℓ k0, projKerVec_mem_ker ℓ k0⟩, 0, ?_⟩⟩
  intro h
  have h0 := congrFun (congrArg Subtype.val h) k0.castSucc
  have hne : k0.castSucc ≠ Fin.last ℓ := Fin.castSucc_ne_last k0
  simp [projKerVec_apply, hne] at h0

end ChargeMatrixAndKernel

/-!
### 2. Symplectic Quotient Identification
$\mathbb{C}^{\ell+1} /\!/_\xi S^1 \simeq_{\mathrm{t}} \mathbb{C}\mathbb{P}^\ell$
-/

section SymplecticQuotientHomeomorph

/-- Every point on a positive momentum level $\sum_{j=0}^\ell \|z_j\|^2 / 2 = \xi_0 > 0$ is
nonzero. -/
theorem ne_zero_of_subtorusMomentumMap_projChargeMatrix_eq {ℓ : ℕ} {ξ : Fin 1 → ℝ}
    (hξ : 0 < ξ 0) {z : Fin (ℓ + 1) → ℂ}
    (hz : subtorusMomentumMap (projChargeMatrix ℓ) z = ξ) :
    z ≠ 0 := by
  intro hz0
  have h0 := congrFun hz 0
  rw [subtorusMomentumMap_projChargeMatrix_apply, hz0] at h0
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Finset.sum_const_zero] at h0
  linarith

/-- Canonical homeomorphism between the symplectic quotient
`ToricSymplecticQuotient (projChargeMatrix ℓ) ξ` at positive level $\xi_0 > 0$ and complex
projective space `Projectivization ℂ (Fin (ℓ + 1) → ℂ)`. -/
def projSymplecticQuotientHomeomorph (ℓ : ℕ) {ξ : Fin 1 → ℝ} (hξ : 0 < ξ 0) :
    ToricSymplecticQuotient (projChargeMatrix ℓ) ξ ≃ₜ Projectivization ℂ (Fin (ℓ + 1) → ℂ) :=
  have : CompactSpace (ToricSymplecticQuotient (projChargeMatrix ℓ) ξ) :=
    compactSpace_toricSymplecticQuotient (col_pos_projChargeMatrix ℓ) ξ
  let f : {z : Fin (ℓ + 1) → ℂ // subtorusMomentumMap (projChargeMatrix ℓ) z = ξ} →
      Projectivization ℂ (Fin (ℓ + 1) → ℂ) :=
    fun z ↦ Projectivization.mk ℂ z.1 (ne_zero_of_subtorusMomentumMap_projChargeMatrix_eq hξ z.2)
  have hf_inv : ∀ z w :
      {z : Fin (ℓ + 1) → ℂ // subtorusMomentumMap (projChargeMatrix ℓ) z = ξ},
      MulAction.orbitRel (Fin 1 → Circle)
        {z : Fin (ℓ + 1) → ℂ // subtorusMomentumMap (projChargeMatrix ℓ) z = ξ} z w →
      f z = f w := by
    rintro z w ⟨θ, rfl⟩
    dsimp only [f]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(θ 0 : ℂ), ?_⟩
    rw [coe_smul_subtorusMomentumLevel, toricSubtorusHom_projChargeMatrix_smul]
    rfl
  have hbij : Function.Bijective (Quotient.lift f hf_inv) := by
    refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩
    · induction a using Quotient.inductionOn' with | h z =>
      induction b using Quotient.inductionOn' with | h w =>
      dsimp only [Quotient.lift_mk, f] at hab
      rw [Projectivization.mk_eq_mk_iff'] at hab
      obtain ⟨c, hc⟩ := hab
      have hzw : (∑ j, ‖z.1 j‖ ^ 2 / 2) = ‖c‖ ^ 2 * ∑ j, ‖w.1 j‖ ^ 2 / 2 := by
        rw [← hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
        ring
      have hz0 : ∑ j, ‖z.1 j‖ ^ 2 / 2 = ξ 0 := by
        simpa [subtorusMomentumMap_projChargeMatrix_apply] using congrFun z.2 0
      have hw0 : ∑ j, ‖w.1 j‖ ^ 2 / 2 = ξ 0 := by
        simpa [subtorusMomentumMap_projChargeMatrix_apply] using congrFun w.2 0
      rw [hz0, hw0] at hzw
      have hc_sq : ‖c‖ ^ 2 = 1 := mul_right_cancel₀ hξ.ne' (by linarith)
      have hc_norm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
      let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
      refine Quotient.sound ⟨fun _ ↦ u, Subtype.ext ?_⟩
      rw [coe_smul_subtorusMomentumLevel, toricSubtorusHom_projChargeMatrix_smul]; exact hc
    · let S : ℝ := ∑ j, ‖p.rep j‖ ^ 2 / 2
      have hS_pos : 0 < S := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p.rep_ne_zero
        have hj_norm : 0 < ‖p.rep j₀‖ := norm_pos_iff.mpr hj₀
        exact (by positivity : 0 < ‖p.rep j₀‖ ^ 2 / 2).trans_le <| Finset.single_le_sum
          (f := fun j : Fin (ℓ + 1) ↦ ‖p.rep j‖ ^ 2 / 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)
      let r : ℝ := Real.sqrt (ξ 0 / S)
      let z₁ : Fin (ℓ + 1) → ℂ := (r : ℂ) • p.rep
      have hz₁ : subtorusMomentumMap (projChargeMatrix ℓ) z₁ = ξ := by
        ext α
        rw [Fin.eq_zero α, subtorusMomentumMap_projChargeMatrix_apply]
        have hsum : (∑ j, ‖z₁ j‖ ^ 2 / 2) = r ^ 2 * S := by
          simp only [z₁, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]; ring
        rw [hsum, Real.sq_sqrt (div_nonneg hξ.le hS_pos.le), div_mul_cancel₀ _ hS_pos.ne']
      refine ⟨Quotient.mk'' ⟨z₁, hz₁⟩, ?_⟩
      dsimp only [Quotient.lift_mk, f]
      conv_rhs => rw [← p.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(r : ℂ), rfl⟩
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift f hf_inv) hbij)
    (continuous_quot_lift _ (Projectivization.continuous_mk continuous_subtype_val _))

@[simp]
theorem projSymplecticQuotientHomeomorph_mk (ℓ : ℕ) {ξ : Fin 1 → ℝ} (hξ : 0 < ξ 0)
    (z : {z : Fin (ℓ + 1) → ℂ // subtorusMomentumMap (projChargeMatrix ℓ) z = ξ}) :
    projSymplecticQuotientHomeomorph ℓ hξ (Quotient.mk'' z) =
      Projectivization.mk ℂ z.1 (ne_zero_of_subtorusMomentumMap_projChargeMatrix_eq hξ z.2) := by
  dsimp only [projSymplecticQuotientHomeomorph]; rfl

/-- For $\ell = 0$, the symplectic quotient at positive momentum level is a single point
($\mathbb{P}^0 = \mathrm{pt}$). -/
theorem subsingleton_toricSymplecticQuotient_projChargeMatrix_zero {ξ : Fin 1 → ℝ}
    (hξ : 0 < ξ 0) :
    Subsingleton (ToricSymplecticQuotient (projChargeMatrix 0) ξ) :=
  let _ : Subsingleton (Projectivization ℂ (Fin 1 → ℂ)) :=
    Projectivization.subsingleton_of_rank_le_one (by simp)
  (projSymplecticQuotientHomeomorph 0 hξ).injective.subsingleton

/-- Nonemptiness of the symplectic quotient `ToricSymplecticQuotient (projChargeMatrix ℓ) ξ` for
every $\ell \in \mathbb{N}$ and $\xi_0 > 0$. -/
theorem nonempty_toricSymplecticQuotient_projChargeMatrix (ℓ : ℕ) {ξ : Fin 1 → ℝ}
    (hξ : 0 < ξ 0) :
    Nonempty (ToricSymplecticQuotient (projChargeMatrix ℓ) ξ) :=
  ⟨(projSymplecticQuotientHomeomorph ℓ hξ).symm
    (Projectivization.mk ℂ (Pi.single 0 (1 : ℂ)) (by simp))⟩

/-- Nontriviality of the symplectic quotient `ToricSymplecticQuotient (projChargeMatrix ℓ) ξ` for
every $\ell \ge 1$ and $\xi_0 > 0$. -/
theorem nontrivial_toricSymplecticQuotient_projChargeMatrix {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ξ : Fin 1 → ℝ} (hξ : 0 < ξ 0) :
    Nontrivial (ToricSymplecticQuotient (projChargeMatrix ℓ) ξ) := by
  let p0 : Projectivization ℂ (Fin (ℓ + 1) → ℂ) :=
    Projectivization.mk ℂ (Pi.single 0 (1 : ℂ)) (by simp)
  let p1 : Projectivization ℂ (Fin (ℓ + 1) → ℂ) :=
    Projectivization.mk ℂ (Pi.single ⟨1, Nat.succ_le_succ hℓ⟩ (1 : ℂ)) (by simp)
  have hp : p0 ≠ p1 := fun h ↦ by
    rw [Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    have h0 := congrFun ha 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_zero] at h0
    norm_num at h0
  exact ⟨⟨(projSymplecticQuotientHomeomorph ℓ hξ).symm p0,
    (projSymplecticQuotientHomeomorph ℓ hξ).symm p1,
    fun heq ↦ hp ((projSymplecticQuotientHomeomorph ℓ hξ).symm.injective heq)⟩⟩

end SymplecticQuotientHomeomorph

/-! ### 3. Mirror Period `\eqref{P}` and Matrix Element `\eqref{PP}` -/

section MirrorPeriodAndMatrixElement

/-- One-variable Givental mirror period wavefunction $\Psi_{\lambda_1,\ldots,\lambda_{\ell+1}}(e^x)$
for complex projective space $\mathbb{P}^\ell$. -/
def projWavefunction (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (x : ℝ) : ℂ :=
  toricReducedWavefunction (projChargeMatrix ℓ) lam (fun _ ↦ x)

/-- Definitional unfolding of `projWavefunction`. -/
theorem projWavefunction_def (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (x : ℝ) :
    projWavefunction ℓ lam x =
      toricReducedWavefunction (projChargeMatrix ℓ) lam (fun _ ↦ x) := by rfl

/-- Integral representation `\eqref{P}` of `projWavefunction ℓ lam x` against the canonical
Dirac-delta measure `toricDeltaMeasure (projChargeMatrix ℓ) (fun _ ↦ x)`. -/
theorem projWavefunction_eq_integral (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (x : ℝ) :
    projWavefunction ℓ lam x =
      ∫ t, giventalIntegrand lam t ∂(toricDeltaMeasure (projChargeMatrix ℓ) (fun _ ↦ x)) := by
  rw [projWavefunction_def, toricReducedWavefunction_def]

/-- Explicit mirror-fiber constraint $e^{-x_0} \prod_{j=0}^\ell t_j - 1 = 0$ for
`projChargeMatrix ℓ`. -/
@[grind =]
theorem toricConstraint_projChargeMatrix (ℓ : ℕ) (x : Fin 1 → ℝ) (t : Fin (ℓ + 1) → ℝ)
    (α : Fin 1) :
    toricConstraint (projChargeMatrix ℓ) x t α = Real.exp (-x 0) * (∏ j, t j) - 1 := by
  rw [Fin.eq_zero α, toricConstraint_apply]; simp

/-- Exact topological support of `toricDeltaMeasure (projChargeMatrix ℓ) (fun _ ↦ x)` on the
positive mirror fiber $e^{-x} \prod_{j=0}^\ell t_j - 1 = 0$. -/
theorem mem_support_toricDeltaMeasure_projChargeMatrix_iff (ℓ : ℕ) (x : ℝ)
    {t : Fin (ℓ + 1) → ℝ} :
    t ∈ (toricDeltaMeasure (projChargeMatrix ℓ) (fun _ ↦ x)).support ↔
      (∀ j, 0 < t j) ∧ Real.exp (-x) * (∏ j, t j) - 1 = 0 := by
  rw [mem_support_toricDeltaMeasure_iff (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ)]; simp

/-- Coincidence of `projWavefunction ℓ lam x` with `mirrorPeriod (projChargeMatrix ℓ) lam` at
$q = e^x$. -/
theorem projWavefunction_eq_mirrorPeriod (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (x : ℝ) :
    projWavefunction ℓ lam x = mirrorPeriod (projChargeMatrix ℓ) lam (fun _ ↦ Real.exp x) := by
  rw [projWavefunction_def, mirrorPeriod_exp]

/-- Smoothness (`C^∞`) of `projWavefunction ℓ lam` as a function of $x \in \mathbb{R}$. -/
theorem contDiff_projWavefunction (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (projWavefunction ℓ lam) := by
  let diag1 : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hcomp : projWavefunction ℓ lam = toricReducedWavefunction (projChargeMatrix ℓ) lam ∘ diag1 :=
    rfl
  rw [hcomp]
  exact (contDiff_toricReducedWavefunction (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ) lam).comp diag1.contDiff

/-- Strict positivity of `(projWavefunction ℓ 0 x).re` for all $\ell \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem projWavefunction_zero_re_pos (ℓ : ℕ) (x : ℝ) :
    0 < (projWavefunction ℓ 0 x).re :=
  toricReducedWavefunction_zero_re_pos (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ) (fun _ ↦ x)

/-- Nonvanishing of `projWavefunction ℓ 0 x` for all $\ell \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem projWavefunction_zero_ne_zero (ℓ : ℕ) (x : ℝ) :
    projWavefunction ℓ 0 x ≠ 0 :=
  toricReducedWavefunction_zero_ne_zero (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ) (fun _ ↦ x)

/-- Exact coarea Jacobian of `projChargeMatrix ℓ` equals $\sqrt{\ell + 1}$. -/
theorem toricJacobian_projChargeMatrix (ℓ : ℕ) :
    toricJacobian (projChargeMatrix ℓ) = Real.sqrt ((ℓ : ℝ) + 1) := by
  let L : EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (toricEuclidProj (projChargeMatrix ℓ)).toLinearMap
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let ones : EuclideanSpace ℝ (Fin (ℓ + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hAdj : L.adjoint (b 0) = ones := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [LinearMap.adjoint_inner_left, EuclideanSpace.basisFun_inner]
    change (L x).ofLp 0 = inner ℝ ones x
    rw [PiLp.inner_apply]; simp [L, ones]
  have hgram : (Matrix.gram ℝ (fun i ↦ L.adjoint (b i))).det = (ℓ : ℝ) + 1 := by
    rw [Matrix.det_unique]
    change inner ℝ (L.adjoint (b 0)) (L.adjoint (b 0)) = (ℓ : ℝ) + 1
    rw [hAdj, PiLp.inner_apply]; simp [ones]
  have hsq : (toricJacobian (projChargeMatrix ℓ)) ^ 2 = (ℓ : ℝ) + 1 := by
    rw [toricJacobian_def]
    have h := (L.adjoint).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    change (L.adjoint).normDet ^ 2 = (Matrix.gram ℝ (fun i ↦ L.adjoint (b i))).det at h
    rw [h, hgram]
  rw [← Real.sqrt_sq (toricJacobian_nonneg (projChargeMatrix ℓ)), hsq]

@[simp]
theorem toricJacobian_projChargeMatrix_zero :
    toricJacobian (projChargeMatrix 0) = 1 := by
  simp [toricJacobian_projChargeMatrix]

/-- Closed-form benchmark evaluation for $\mathbb{P}^0 = \mathrm{pt}$ ($\ell = 0$):
$\Psi_{\lambda_0}(e^x) = \exp(\mathrm{i}\lambda_0 x - e^x)$. -/
theorem projWavefunction_zero_eq (lam : Fin 1 → ℝ) (x : ℝ) :
    projWavefunction 0 lam x =
      Complex.exp (Complex.I * (lam 0 : ℂ) * (x : ℂ) - (Real.exp x : ℂ)) := by
  let K := LinearMap.ker (toricEuclidProj (projChargeMatrix 0) :
    EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
  have hker0 : ∀ u : K, u.1.ofLp 0 = 0 := fun u ↦ by
    have hu : u.1.ofLp ∈ LinearMap.ker (toricProj (projChargeMatrix 0)) := by
      rw [LinearMap.mem_ker, ← ofLp_toricEuclidProj]
      exact congrArg WithLp.ofLp (u.2 : (toricEuclidProj (projChargeMatrix 0) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) u.1 = 0)
    rw [mem_ker_toricProj_projChargeMatrix_iff, Fin.sum_univ_one] at hu
    exact hu
  have hsub : Subsingleton K := ⟨fun u v ↦ Subtype.ext <| by
    ext α; rw [Fin.eq_zero α]; exact (hker0 u).trans (hker0 v).symm⟩
  have hvol : (volume : Measure K) Set.univ = 1 := by
    have huniv : parallelepiped (stdOrthonormalBasis ℝ K) = (Set.univ : Set K) :=
      Set.eq_univ_of_forall fun u ↦ Subsingleton.elim u 0 ▸
        (mem_parallelepiped_iff _ _).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    simpa [huniv] using (stdOrthonormalBasis ℝ K).volume_parallelepiped
  have hs0 : toricProj (projChargeMatrix 0) (fun _ ↦ x) = fun _ ↦ x := by ext α; simp
  rw [projWavefunction_def, toricReducedWavefunction_def,
    integral_toricDeltaMeasure_eq_ker (surjective_toricProj_projChargeMatrix 0) hs0,
    toricJacobian_projChargeMatrix_zero, inv_one, one_smul]
  have hconst : (fun u : K ↦ giventalIntegrand lam (orthantExp 1 ((fun _ ↦ x) + u.1.ofLp))) =
      fun _ ↦ giventalIntegrand lam (orthantExp 1 (fun _ ↦ x)) := funext fun u ↦ by
    rw [Subsingleton.elim u 0]; simp
  rw [hconst, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul,
    giventalIntegrand_orthantExp]
  simp

/-- Matrix element representation `\eqref{PP}` of `projWavefunction ℓ lam x` for any real weights
`a : Fin (ℓ + 1) → ℝ` with $\sum_{i=0}^\ell a_i = 1$. -/
theorem projWavefunction_eq_toricMatrixElement (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    (a : Fin (ℓ + 1) → ℝ) (ha : ∑ i, a i = 1) (x : ℝ) :
    projWavefunction ℓ lam x =
      toricMatrixElement (projChargeMatrix ℓ) lam (fun i ↦ x * a i) := by
  rw [toricMatrixElement_eq_toricReducedWavefunction, projWavefunction_def]
  congr 1
  ext α
  rw [toricProj_projChargeMatrix_apply, ← Finset.mul_sum, ha, mul_one]

/-- Explicit oscillator pairing form of `\eqref{PP}`:
$\Psi_\lambda(e^x) = \langle \psi_L | e^{x \sum_{i=0}^\ell a_i H_i} | \psi_R \rangle$ whenever
$\sum_{i=0}^\ell a_i = 1$. -/
theorem projWavefunction_eq_psiL_expSumH_psiR (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    (a : Fin (ℓ + 1) → ℝ) (ha : ∑ i, a i = 1) (x : ℝ) :
    projWavefunction ℓ lam x =
      psiL (projChargeMatrix ℓ) lam (expSumH lam (fun i ↦ x * a i) (Analysis.psiR (ℓ + 1))) := by
  rw [projWavefunction_eq_toricMatrixElement ℓ lam a ha x, toricMatrixElement_def]

/-- Independence of weights $\{a_i\}$ summing to $1$ in the matrix element representation
`\eqref{PP}`. -/
theorem toricMatrixElement_mul_eq_of_sum_eq_one (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    {a b : Fin (ℓ + 1) → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) (x : ℝ) :
    toricMatrixElement (projChargeMatrix ℓ) lam (fun i ↦ x * a i) =
      toricMatrixElement (projChargeMatrix ℓ) lam (fun i ↦ x * b i) := by
  rw [← projWavefunction_eq_toricMatrixElement ℓ lam a ha x,
    ← projWavefunction_eq_toricMatrixElement ℓ lam b hb x]

end MirrorPeriodAndMatrixElement

/-! ### 4. Defining Left and Right Vector Constraints `\eqref{CONSTR1}` -/

section DefiningConstraints

/-- Right vector annihilation constraint $E_i |\psi_R\rangle = -|\psi_R\rangle$ in
$\pi_{\lambda, 1}$. -/
theorem proj_psiR_eGen (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (i : Fin (ℓ + 1)) :
    piRep lam 1 (LieAlgebra.OscillatorLie.eGen ℂ i) (Analysis.psiR (ℓ + 1)) =
      -Analysis.psiR (ℓ + 1) :=
  piRep_eGen_one_psiR lam i

/-- Left vector multiplicative constraint $F_1 \cdots F_{\ell+1} |\psi_L\rangle = |\psi_L\rangle$
in $\pi_{\lambda, 1}$. -/
theorem proj_psiL_prod_fGen (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    (b : Analysis.PosOrthantSmooth (ℓ + 1)) :
    psiL (projChargeMatrix ℓ) lam
        ((((List.finRange (ℓ + 1)).map fun j ↦
          piRep lam 1 (LieAlgebra.OscillatorLie.fGen ℂ j)).prod) b) =
      psiL (projChargeMatrix ℓ) lam b := by
  simpa [projChargeMatrix_apply] using psiL_prod_fGen_pow (projChargeMatrix ℓ) lam 0 b

private lemma sum_projKerVec_smul_hGen (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (k : Fin ℓ) :
    (∑ i, (projKerVec ℓ k i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) =
      piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ k.castSucc) -
        piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ (Fin.last ℓ)) := by
  have hdiff : ∀ i : Fin (ℓ + 1),
      (projKerVec ℓ k i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i) =
        (if i = k.castSucc then piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i) else 0) -
          (if i = Fin.last ℓ then piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i) else 0) :=
    fun i ↦ by simp only [projKerVec_apply]; split_ifs <;> simp
  simp_rw [hdiff, Finset.sum_sub_distrib]; simp

/-- General test-function Cartan difference constraint $(H_k - H_{\ell+1}) |\psi_L\rangle = 0$
for $k : \mathrm{Fin}\,\ell$ under dominated logarithmic integrability on
`toricLogFiberMeasure (projChargeMatrix ℓ) 0`. -/
theorem proj_psiL_hGen_sub_hGen (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (k : Fin ℓ)
    (b : Analysis.PosOrthantSmooth (ℓ + 1)) {B : (Fin (ℓ + 1) → ℝ) → ℝ}
    (hB_int : Integrable B (toricLogFiberMeasure (projChargeMatrix ℓ) 0))
    (hb_int : Integrable
      (fun s ↦ Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) *
        b (orthantExp (ℓ + 1) s))
      (toricLogFiberMeasure (projChargeMatrix ℓ) 0))
    (hdom : ∀ s, ∀ τ ∈ Metric.ball (0 : ℝ) 1,
      ‖((piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ k.castSucc) -
          piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ (Fin.last ℓ))) b)
        (orthantExp (ℓ + 1) (s + τ • projKerVec ℓ k))‖ ≤ B s) :
    psiL (projChargeMatrix ℓ) lam
      ((piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ k.castSucc) -
        piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ (Fin.last ℓ))) b) = 0 := by
  rw [← sum_projKerVec_smul_hGen] at hdom ⊢
  exact psiL_sum_hGen_of_mem_ker (projChargeMatrix ℓ) lam (projKerVec_mem_ker ℓ k) b
    hB_int hb_int hdom

/-- Concrete Cartan-orbit right-vector constraint
$\langle \psi_L | (H_k - H_{\ell+1}) e^{\sum_i y^i H_i} | \psi_R \rangle = 0$ for every
$k : \mathrm{Fin}\,\ell$ and $y : \mathrm{Fin}\,(\ell + 1) \to \mathbb{R}$. -/
theorem proj_psiL_hGen_sub_hGen_expSumH_psiR (ℓ : ℕ) (lam y : Fin (ℓ + 1) → ℝ) (k : Fin ℓ) :
    psiL (projChargeMatrix ℓ) lam
      ((piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ k.castSucc) -
          piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ (Fin.last ℓ)))
        (expSumH lam y (Analysis.psiR (ℓ + 1)))) = 0 := by
  rw [← sum_projKerVec_smul_hGen]
  exact psiL_sum_hGen_expSumH_psiR (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ) lam y (projKerVec_mem_ker ℓ k)

end DefiningConstraints

/-! ### 5. Trivial-Acting Operator $\mathcal{C}_{\ell+1}$ & Quantum Differential Equation -/

section CasimirAndQDE

/-- Trivial-acting oscillator Casimir-type operator
$\mathcal{C}_{\ell+1} = \prod_{i=1}^{\ell+1} F_i E_i - C^{\ell+1} \prod_{i=1}^{\ell+1}
(H_i - \mathrm{i}\lambda_i)$ in the representation $\pi_{\lambda, c}$. -/
def projCasimirOp (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (c : ℂ) :
    Module.End ℂ (Analysis.PosOrthantSmooth (ℓ + 1)) :=
  ((List.finRange (ℓ + 1)).map fun i ↦
      piRep lam c (LieAlgebra.OscillatorLie.fGen ℂ i) *
        piRep lam c (LieAlgebra.OscillatorLie.eGen ℂ i)).prod -
    (piRep lam c (LieAlgebra.OscillatorLie.cGen ℂ (Fin (ℓ + 1)))) ^ (ℓ + 1) *
      ((List.finRange (ℓ + 1)).map fun i ↦
        piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ i) -
          (Complex.I * (lam i : ℂ)) •
            (1 : Module.End ℂ (Analysis.PosOrthantSmooth (ℓ + 1)))).prod

/-- Definitional unfolding of `projCasimirOp`. -/
theorem projCasimirOp_def (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (c : ℂ) :
    projCasimirOp ℓ lam c =
      ((List.finRange (ℓ + 1)).map fun i ↦
          piRep lam c (LieAlgebra.OscillatorLie.fGen ℂ i) *
            piRep lam c (LieAlgebra.OscillatorLie.eGen ℂ i)).prod -
        (piRep lam c (LieAlgebra.OscillatorLie.cGen ℂ (Fin (ℓ + 1)))) ^ (ℓ + 1) *
          ((List.finRange (ℓ + 1)).map fun i ↦
            piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ i) -
              (Complex.I * (lam i : ℂ)) •
                (1 : Module.End ℂ (Analysis.PosOrthantSmooth (ℓ + 1)))).prod := by
  rfl

private lemma list_prod_comm_mul {A : Type*} [Monoid A] {C : A} {ι : Type*} (D : ι → A)
    (hC : ∀ i, Commute C (D i)) (l : List ι) :
    (l.map fun i ↦ C * D i).prod = C ^ l.length * (l.map D).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
    have hcomm : D i * C ^ tl.length = C ^ tl.length * D i :=
      ((hC i).symm.pow_right tl.length).eq
    calc
      (C * D i) * (C ^ tl.length * (tl.map D).prod)
          = C * ((D i * C ^ tl.length) * (tl.map D).prod) := by simp only [mul_assoc]
      _ = C * C ^ tl.length * (D i * (tl.map D).prod) := by rw [hcomm]; simp only [mul_assoc]

/-- Identification of `projCasimirOp ℓ lam c` with `casimirPolyRep (projChargeMatrix ℓ) lam c 0`. -/
theorem projCasimirOp_eq_casimirPolyRep (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (c : ℂ) :
    projCasimirOp ℓ lam c = casimirPolyRep (projChargeMatrix ℓ) lam c 0 := by
  rw [projCasimirOp_def, casimirPolyRep_def]
  simp only [projChargeMatrix_apply, pow_one]
  congr 1
  rw [list_prod_comm_mul (fun i ↦ piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ i) -
      (Complex.I * (lam i : ℂ)) • 1)
    (fun i ↦ by rw [piRep_cGen]; exact Analysis.commute_orthantC (ℓ + 1) c _),
    List.length_finRange]

/-- The Casimir-type operator $\mathcal{C}_{\ell+1}$ acts identically by zero in the
representation $\pi_{\lambda, c}$. -/
@[simp, grind =]
theorem projCasimirOp_eq_zero (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (c : ℂ) :
    projCasimirOp ℓ lam c = 0 := by
  rw [projCasimirOp_eq_casimirPolyRep, casimirPolyRep_eq_zero]

/-- Single scalar differential factor $(\mathrm{i}\lambda_i - \partial_x)$ acting on
$f : \mathbb{R} \to \mathbb{C}$. -/
def projDiffFactor (lam_i : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x ↦ (Complex.I * (lam_i : ℂ)) * f x - deriv f x

/-- Definitional unfolding of `projDiffFactor`. -/
theorem projDiffFactor_def (lam_i : ℝ) (f : ℝ → ℂ) :
    projDiffFactor lam_i f = fun x ↦ (Complex.I * (lam_i : ℂ)) * f x - deriv f x := by rfl

@[simp, grind =]
theorem projDiffFactor_apply (lam_i : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    projDiffFactor lam_i f x = (Complex.I * (lam_i : ℂ)) * f x - deriv f x := by rfl

/-- Smoothness (`C^∞`) of `projDiffFactor lam_i f` whenever `f : ℝ → ℂ` is `C^∞`. -/
theorem contDiff_projDiffFactor (lam_i : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (projDiffFactor lam_i f) := by
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2
  have hderiv_eq : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦
    ((hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv.symm
  exact (contDiff_const.mul hf).sub
    (hderiv_eq ▸ (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp hdf)

/-- Composed one-dimensional differential operator
$\prod_{i=1}^{\ell+1} (\mathrm{i}\lambda_i - \partial_x)$ acting on
$f : \mathbb{R} \to \mathbb{C}$. -/
def projDiffProd (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ((List.finRange (ℓ + 1)).map fun i ↦ projDiffFactor (lam i)).foldr (fun op acc ↦ op acc) f

/-- Definitional unfolding of `projDiffProd`. -/
theorem projDiffProd_def (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (f : ℝ → ℂ) :
    projDiffProd ℓ lam f =
      ((List.finRange (ℓ + 1)).map fun i ↦ projDiffFactor (lam i)).foldr
        (fun op acc ↦ op acc) f := by rfl

/-- At $\ell = 0$, `projDiffProd 0 lam f` reduces to the single factor
`projDiffFactor (lam 0) f`. -/
@[simp]
theorem projDiffProd_zero (lam : Fin 1 → ℝ) (f : ℝ → ℂ) :
    projDiffProd 0 lam f = projDiffFactor (lam 0) f := by
  simp [projDiffProd_def, List.finRange_succ]

/-- Smoothness (`C^∞`) of `projDiffProd ℓ lam f` whenever `f : ℝ → ℂ` is `C^∞`. -/
theorem contDiff_projDiffProd (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (projDiffProd ℓ lam f) := by
  rw [projDiffProd_def]
  induction (List.finRange (ℓ + 1)) with
  | nil => exact hf
  | cons i tl ih => exact contDiff_projDiffFactor (lam i) ih

private lemma deriv_comp_const_pi {F : (Fin 1 → ℝ) → ℂ} {x : ℝ}
    (hF : DifferentiableAt ℝ F (fun _ ↦ x)) :
    deriv (fun t : ℝ ↦ F (fun _ ↦ t)) x = coordPartial 0 F (fun _ ↦ x) := by
  let diag1 : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hdiag : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (Pi.single 0 (1 : ℝ)) x := by
    have h1 : diag1 1 = Pi.single (0 : Fin 1) (1 : ℝ) := by
      ext α; rw [Fin.eq_zero α]; simp [diag1]
    exact h1 ▸ diag1.hasFDerivAt.hasDerivAt
  rw [coordPartial_apply]
  exact (hF.hasFDerivAt.comp_hasDerivAt x hdiag).deriv

private lemma gkzFactorX_projChargeMatrix_comp (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    (i : Fin (ℓ + 1)) {Φ : (Fin 1 → ℝ) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    projDiffFactor (lam i) (fun t : ℝ ↦ Φ (fun _ ↦ t)) =
      fun t : ℝ ↦ gkzFactorX (projChargeMatrix ℓ) lam i 0 Φ (fun _ ↦ t) := by
  ext t
  have hdiff : DifferentiableAt ℝ Φ (fun _ ↦ t) := hΦ.differentiable (by simp) _
  simp only [projDiffFactor_apply, gkzFactorX_apply, Nat.cast_zero, add_zero,
    Fin.sum_univ_one, projChargeMatrix_apply, Nat.cast_one, one_mul, deriv_comp_const_pi hdiff]

private lemma gkzProdX_projChargeMatrix_list (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) :
    ((List.finRange (ℓ + 1)).flatMap fun j ↦
        (List.range (projChargeMatrix ℓ 0 j)).map fun k ↦
          gkzFactorX (projChargeMatrix ℓ) lam j k) =
      (List.finRange (ℓ + 1)).map fun j ↦ gkzFactorX (projChargeMatrix ℓ) lam j 0 := by
  suffices h : ∀ l : List (Fin (ℓ + 1)),
      (l.flatMap fun j ↦ (List.range (projChargeMatrix ℓ 0 j)).map fun k ↦
          gkzFactorX (projChargeMatrix ℓ) lam j k) =
        l.map fun j ↦ gkzFactorX (projChargeMatrix ℓ) lam j 0 from h (List.finRange (ℓ + 1))
  intro l; induction l with
  | nil => rfl
  | cons j tl ih => rw [List.flatMap_cons, List.map_cons, ih]; simp [projChargeMatrix_apply]

private lemma foldr_projDiffFactor_comp (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ)
    (l : List (Fin (ℓ + 1))) {Φ : (Fin 1 → ℝ) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    (l.map fun i ↦ projDiffFactor (lam i)).foldr (fun op acc ↦ op acc)
        (fun t : ℝ ↦ Φ (fun _ ↦ t)) =
      fun t : ℝ ↦ (l.map fun i ↦ gkzFactorX (projChargeMatrix ℓ) lam i 0).foldr
        (fun op acc ↦ op acc) Φ (fun _ ↦ t) := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    have hcont : ContDiff ℝ (⊤ : ℕ∞)
        ((tl.map fun j ↦ gkzFactorX (projChargeMatrix ℓ) lam j 0).foldr
          (fun op acc ↦ op acc) Φ) := by
      clear ih; induction tl with
      | nil => exact hΦ
      | cons j rest ihr => exact contDiff_gkzFactorX (projChargeMatrix ℓ) lam j 0 ihr
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, gkzFactorX_projChargeMatrix_comp ℓ lam i hcont]

/-- **One-dimensional quantum differential equation for $\mathbb{P}^\ell$**:
$\left\{\prod_{i=1}^{\ell+1} (\mathrm{i}\lambda_i - \partial_x) - e^x\right\}
\Psi_\lambda(e^x) = 0$ for every $\ell \in \mathbb{N}$, $\lambda : \mathrm{Fin}\,(\ell + 1) \to
\mathbb{R}$, and $x \in \mathbb{R}$. -/
theorem projWavefunction_qde (ℓ : ℕ) (lam : Fin (ℓ + 1) → ℝ) (x : ℝ) :
    projDiffProd ℓ lam (projWavefunction ℓ lam) x -
      Complex.exp (x : ℂ) * projWavefunction ℓ lam x = 0 := by
  have hΨ_cont : ContDiff ℝ (⊤ : ℕ∞) (toricReducedWavefunction (projChargeMatrix ℓ) lam) :=
    contDiff_toricReducedWavefunction (surjective_toricProj_projChargeMatrix ℓ)
      (col_pos_projChargeMatrix ℓ) lam
  have hwave_eq : projWavefunction ℓ lam =
      fun t : ℝ ↦ toricReducedWavefunction (projChargeMatrix ℓ) lam (fun _ ↦ t) :=
    funext fun t ↦ projWavefunction_def ℓ lam t
  have hinter : projDiffProd ℓ lam (projWavefunction ℓ lam) x =
      gkzProdX (projChargeMatrix ℓ) lam 0 (toricReducedWavefunction (projChargeMatrix ℓ) lam)
        (fun _ ↦ x) := by
    rw [projDiffProd_def, gkzProdX_def, gkzProdX_projChargeMatrix_list, hwave_eq]
    exact congrFun (foldr_projDiffFactor_comp ℓ lam (List.finRange (ℓ + 1)) hΨ_cont) x
  rw [hinter, projWavefunction_def]
  exact toricReducedWavefunction_gkz_eq (surjective_toricProj_projChargeMatrix ℓ)
    (col_pos_projChargeMatrix ℓ) lam 0 (fun _ ↦ x)

end CasimirAndQDE

end Papers.arxiv_2112_15013
