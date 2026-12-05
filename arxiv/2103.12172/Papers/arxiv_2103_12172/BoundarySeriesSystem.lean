module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.GridPotentialDefs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2103_12172.DifferencePotentials

/-!
# Orthogonal Boundary Series and Base Subdomain Linear System

Formalizes Sections 3.2.4 and 3.2.5 of North, Tsynkov, and Turkel (`arXiv:2103.12172v1`) under
standard Lean axioms:

1. **Canonical Chebyshev basis & orthogonal series (``)**:
   $C^\infty$ smoothness, $L^2(\mathrm{measureT})$ orthonormality, infinite Cauchy series expansion
   (``), and orthogonal coefficient extraction.
2. **Base subdomain linear system $Q c = F$ & Erratum #3 (``)**:
   finite series extension (``), discrete BEP equivalence with $Q c = F$,
   flattened column indexing `baseColEquiv`, affine residual identity
   `printedSubdomainBaseMatrix_mulVec` (``), and smooth counterexamples on
   `paperBaseGridSets 3 5` and `paperBaseGridSets (11 / 10) 64` (`k = 13`).

## Main declarations

* `Papers.arxiv_2103_12172.chebyshevSideBasis`,
  `Papers.arxiv_2103_12172.contDiff_chebyshevSideBasis`,
  `Papers.arxiv_2103_12172.fourSideCauchyBasis_chebyshevSideBasis_mem_smoothCauchySubmodule`,
  `Papers.arxiv_2103_12172.integral_chebyshevSideBasis_mul_conj_measureT`,
  `Papers.arxiv_2103_12172.hasSum_chebyshevSideCauchyLp`,
  `Papers.arxiv_2103_12172.eq_of_ae_eq_sum_orthogonal`,
  `Papers.arxiv_2103_12172.eqOn_sum_chebyshevSideBasis_Icc_iff`.
* `Papers.arxiv_2103_12172.extOp_cauchySeriesReconstruct`,
  `Papers.arxiv_2103_12172.bep_cauchySeries_iff_subdomainBaseMatrix_mulVec`,
  `Papers.arxiv_2103_12172.baseColEquiv`,
  `Papers.arxiv_2103_12172.printedSubdomainBaseMatrix_mulVec`,
  `Papers.arxiv_2103_12172.printedSubdomainBaseMatrix_counterexample`,
  `Papers.arxiv_2103_12172.printedSubdomainBaseMatrix_counterexample_paperBaseGridSets_64`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 636--672) and ``
  (lines 680--716).

## Formalization Notes

* In `` (lines 707--708 of `EvanNorth-elsevier.tex`), the column formula
  omits $^{(H)}$ from `` (line 698). We prove
  `printedSubdomainBaseMatrix_mulVec` and smooth counterexamples on `paperBaseGridSets 3 5` and
  `paperBaseGridSets (11 / 10) 64` (`k = 13`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2103_12172

open scoped SquareSide

/-! ### 1. Canonical Chebyshev Basis & Orthogonal Series Representation (Section 3.2.4) -/

/-- Complex-valued $L^2(\mathrm{measureT})$-orthonormal Chebyshev basis function
$\psi_j(t) = T_j(t) / \sqrt{\|T_j\|^2}$ on $[-1, 1]$ (``). -/
noncomputable def chebyshevSideBasis (j : ℕ) (t : ℝ) : ℂ := (TauCeti.normalizedChebyshevT j t : ℂ)

/-- Definitional unfolding of `chebyshevSideBasis`. -/
theorem chebyshevSideBasis_def (j : ℕ) (t : ℝ) :
    chebyshevSideBasis j t = (TauCeti.normalizedChebyshevT j t : ℂ) := by rfl

/-- Explicit polynomial evaluation formula for `chebyshevSideBasis`. -/
@[simp, grind =]
theorem chebyshevSideBasis_apply (j : ℕ) (t : ℝ) :
    chebyshevSideBasis j t = (((Polynomial.Chebyshev.T ℝ j).eval t : ℝ) : ℂ) /
      (Real.sqrt (TauCeti.chebyshevTNormSq j) : ℂ) := by
  rw [chebyshevSideBasis_def, TauCeti.normalizedChebyshevT_def, Complex.ofReal_div]

/-- Every Chebyshev side basis function `chebyshevSideBasis j` is $C^\infty$ on `ℝ`. -/
theorem contDiff_chebyshevSideBasis (j : ℕ) : ContDiff ℝ ∞ (chebyshevSideBasis j) := by
  have hfun : TauCeti.normalizedChebyshevT j =
      fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ j).aeval t / Real.sqrt (TauCeti.chebyshevTNormSq j) :=
    funext fun t ↦ by simp [TauCeti.normalizedChebyshevT_def]
  exact Complex.ofRealCLM.contDiff.comp (hfun ▸
    ((Polynomial.Chebyshev.T ℝ j).contDiff_aeval ∞).div_const _)

/-- Every Chebyshev side basis function `chebyshevSideBasis j` is $C^4$ on `ℝ`. -/
theorem contDiff_four_chebyshevSideBasis (j : ℕ) : ContDiff ℝ 4 (chebyshevSideBasis j) :=
  (contDiff_chebyshevSideBasis j).of_le (by simp)

/-- Every four-side Cauchy basis element from `chebyshevSideBasis` lies in
`smoothCauchySubmodule`. -/
theorem fourSideCauchyBasis_chebyshevSideBasis_mem_smoothCauchySubmodule
    (s : SquareSide) (kind : Fin 2) (j : ℕ) :
    fourSideCauchyBasis chebyshevSideBasis s kind j ∈ smoothCauchySubmodule :=
  fourSideCauchyBasis_mem_smoothCauchySubmodule s kind (contDiff_four_chebyshevSideBasis j)

/-- Pairwise product integrability of `chebyshevSideBasis` wrt Chebyshev `measureT`. -/
theorem integrable_chebyshevSideBasis_mul_conj_measureT (m n : ℕ) :
    Integrable (fun t ↦ chebyshevSideBasis m t * starRingEnd ℂ (chebyshevSideBasis n t))
      Polynomial.Chebyshev.measureT := by
  have hreal := (TauCeti.memLp_normalizedChebyshevT_measureT m).integrable_mul
    (TauCeti.memLp_normalizedChebyshevT_measureT n)
  have heq : (fun t ↦ chebyshevSideBasis m t * starRingEnd ℂ (chebyshevSideBasis n t)) =
      fun t ↦ ((TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t : ℝ) : ℂ) :=
    funext fun t ↦ by
      rw [chebyshevSideBasis_def, chebyshevSideBasis_def, Complex.conj_ofReal, Complex.ofReal_mul]
  exact heq ▸ hreal.ofReal

/-- Kronecker-delta $L^2(\mathrm{measureT})$ orthonormality of `chebyshevSideBasis`. -/
theorem integral_chebyshevSideBasis_mul_conj_measureT (m n : ℕ) :
    ∫ t, chebyshevSideBasis m t * starRingEnd ℂ (chebyshevSideBasis n t)
        ∂Polynomial.Chebyshev.measureT = if m = n then 1 else 0 := by
  have heq : (fun t ↦ chebyshevSideBasis m t * starRingEnd ℂ (chebyshevSideBasis n t)) =
      fun t ↦ (algebraMap ℝ ℂ)
        (TauCeti.normalizedChebyshevT m t * TauCeti.normalizedChebyshevT n t) :=
    funext fun t ↦ by
      rw [chebyshevSideBasis_def, chebyshevSideBasis_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rfl
  rw [heq, integral_ofReal,
    TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
  by_cases hmn : m = n <;> simp [hmn]

/-- Almost-everywhere agreement between `TauCeti.chebyshevTHilbertBasis ℂ j` and
`chebyshevSideBasis j`. -/
theorem coeFn_chebyshevTHilbertBasis_ae_eq (j : ℕ) :
    ⇑(TauCeti.chebyshevTHilbertBasis ℂ j) =ᵐ[Polynomial.Chebyshev.measureT]
      chebyshevSideBasis j := by
  rw [TauCeti.coe_chebyshevTHilbertBasis]
  filter_upwards [TauCeti.coeFn_normalizedChebyshevTLp (𝕜 := ℂ) j] with t ht
  rw [ht, chebyshevSideBasis_def]; rfl

/-- **Infinite Single-Side Chebyshev Cauchy Series Representation (``)**:
every boundary Cauchy pair `(ξ₀, ξ₁)` in `Lp ℂ 2 measureT × Lp ℂ 2 measureT` expands as the
unconditionally convergent series of `c₀ j • (ψ_j, 0) + c₁ j • (0, ψ_j)`. -/
theorem hasSum_chebyshevSideCauchyLp
    (ξ : Lp ℂ 2 Polynomial.Chebyshev.measureT × Lp ℂ 2 Polynomial.Chebyshev.measureT) :
    HasSum (fun j : ℕ ↦
      (TauCeti.chebyshevTHilbertBasis ℂ).repr ξ.1 j •
          (TauCeti.chebyshevTHilbertBasis ℂ j, (0 : Lp ℂ 2 Polynomial.Chebyshev.measureT)) +
        (TauCeti.chebyshevTHilbertBasis ℂ).repr ξ.2 j •
          ((0 : Lp ℂ 2 Polynomial.Chebyshev.measureT), TauCeti.chebyshevTHilbertBasis ℂ j)) ξ := by
  let b := TauCeti.chebyshevTHilbertBasis ℂ; let E := Lp ℂ 2 Polynomial.Chebyshev.measureT
  have h0 : HasSum (fun j : ℕ ↦ (b.repr ξ.1 j • b j, (0 : E))) (ξ.1, (0 : E)) :=
    (ContinuousLinearMap.inl ℂ E E).hasSum (b.hasSum_repr ξ.1)
  have h1 : HasSum (fun j : ℕ ↦ ((0 : E), b.repr ξ.2 j • b j)) ((0 : E), ξ.2) :=
    (ContinuousLinearMap.inr ℂ E E).hasSum (b.hasSum_repr ξ.2)
  have hsum := h0.add h1
  have hterm : (fun j : ℕ ↦ (b.repr ξ.1 j • b j, (0 : E)) + ((0 : E), b.repr ξ.2 j • b j)) =
      fun j : ℕ ↦ b.repr ξ.1 j • (b j, (0 : E)) + b.repr ξ.2 j • ((0 : E), b j) := by
    ext j <;> simp
  have hrhs : (ξ.1, (0 : E)) + ((0 : E), ξ.2) = ξ := by ext <;> simp
  rwa [hterm, hrhs] at hsum

private lemma bochner_integral_finset_sum {α : Type*} {μ : Measure ℝ} (s : Finset α)
    (f : α → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ ∧ ∫ t, ∑ i ∈ s, f i t ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_a := hf a (Finset.mem_insert_self a s)
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, heq_s]⟩

/-- Orthogonal inner-product projection extracts the weighted `n`-th coefficient of a finite sum. -/
theorem integral_sum_mul_conj_orthogonal {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {w : ℕ → ℂ} {Mstar : ℕ}
    (h_int : ∀ m n : ℕ, Integrable (fun t ↦ ψ m t * starRingEnd ℂ (ψ n t)) μ)
    (h_orth : ∀ m n : ℕ, ∫ t, ψ m t * starRingEnd ℂ (ψ n t) ∂μ = if m = n then w m else 0)
    (c : Fin Mstar → ℂ) (n : Fin Mstar) :
    ∫ t, (∑ m : Fin Mstar, c m * ψ m.1 t) * starRingEnd ℂ (ψ n.1 t) ∂μ = c n * w n.1 := by
  have hfun : (fun t ↦ (∑ m : Fin Mstar, c m * ψ m.1 t) * starRingEnd ℂ (ψ n.1 t)) =
      fun t ↦ ∑ m : Fin Mstar, c m * (ψ m.1 t * starRingEnd ℂ (ψ n.1 t)) :=
    funext fun _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, (bochner_integral_finset_sum Finset.univ _
    (fun m _ ↦ (h_int m.1 n.1).const_mul (c m))).2]
  have hterm (m : Fin Mstar) :
      ∫ t, c m * (ψ m.1 t * starRingEnd ℂ (ψ n.1 t)) ∂μ = if m = n then c m * w m.1 else 0 := by
    rw [integral_const_mul, h_orth m.1 n.1]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, show m.1 ≠ n.1 from fun h ↦ hmn (Fin.ext h)]
  simp_rw [hterm]; simp

/-- **General Orthogonal Basis Coefficient Extraction**: if two finite expansions agree `μ`-a.e.
for an orthogonal family `ψ` with `w m ≠ 0` (`m < Mstar`), then `a = b`. -/
theorem eq_of_ae_eq_sum_orthogonal {μ : Measure ℝ} {ψ : ℕ → ℝ → ℂ} {w : ℕ → ℂ} {Mstar : ℕ}
    (h_int : ∀ m n : ℕ, Integrable (fun t ↦ ψ m t * starRingEnd ℂ (ψ n t)) μ)
    (h_orth : ∀ m n : ℕ, ∫ t, ψ m t * starRingEnd ℂ (ψ n t) ∂μ = if m = n then w m else 0)
    (hw : ∀ m < Mstar, w m ≠ 0) {a b : Fin Mstar → ℂ}
    (h_ae : (fun t ↦ ∑ m : Fin Mstar, a m * ψ m.1 t) =ᵐ[μ]
      (fun t ↦ ∑ m : Fin Mstar, b m * ψ m.1 t)) : a = b := by
  ext n
  have hint_eq := integral_congr_ae (μ := μ)
    (f := fun t ↦ (∑ m : Fin Mstar, a m * ψ m.1 t) * starRingEnd ℂ (ψ n.1 t))
    (g := fun t ↦ (∑ m : Fin Mstar, b m * ψ m.1 t) * starRingEnd ℂ (ψ n.1 t))
    (h_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  rw [integral_sum_mul_conj_orthogonal h_int h_orth a n,
    integral_sum_mul_conj_orthogonal h_int h_orth b n] at hint_eq
  exact mul_right_cancel₀ (hw n.1 n.2) hint_eq

/-- **Chebyshev Series Coefficient Uniqueness on `[-1, 1]`**: two finite Chebyshev expansions
agree pointwise on `Set.Icc (-1 : ℝ) 1` iff their coefficient vectors coincide. -/
theorem eqOn_sum_chebyshevSideBasis_Icc_iff {Mstar : ℕ} (a b : Fin Mstar → ℂ) :
    Set.EqOn (fun t ↦ ∑ m : Fin Mstar, a m * chebyshevSideBasis m.1 t)
        (fun t ↦ ∑ m : Fin Mstar, b m * chebyshevSideBasis m.1 t) (Set.Icc (-1) 1) ↔ a = b :=
  ⟨fun hEq ↦ eq_of_ae_eq_sum_orthogonal integrable_chebyshevSideBasis_mul_conj_measureT
    integral_chebyshevSideBasis_mul_conj_measureT (fun _ _ ↦ one_ne_zero)
    (TauCeti.ae_mem_Icc_measureT.mono fun _ ht ↦ hEq ht), fun h ↦ h ▸ Set.eqOn_refl _ _⟩

/-- Pointwise vanishing of a finite Chebyshev expansion on `[-1, 1]` is equivalent to `a = 0`. -/
theorem eqOn_sum_chebyshevSideBasis_zero_Icc_iff {Mstar : ℕ} (a : Fin Mstar → ℂ) :
    Set.EqOn (fun t ↦ ∑ m : Fin Mstar, a m * chebyshevSideBasis m.1 t) 0 (Set.Icc (-1) 1) ↔
      a = 0 := by
  rw [show (0 : ℝ → ℂ) = fun t ↦ ∑ m : Fin Mstar, (0 : Fin Mstar → ℂ) m * chebyshevSideBasis m.1 t
    from funext fun _ ↦ by simp, eqOn_sum_chebyshevSideBasis_Icc_iff]

/-! ### 2. Base Subdomain Linear System $Q c = F$ & Erratum #3 (Section 3.2.5) -/

/-- **Equation-Based Extension of Finite Boundary Series (``)**:
when every `ψ m` (`m < Mstar`) is $C^4$, `extOp ... (cauchySeriesReconstruct ψ Mstar c) f` expands
as the sum of `extOpHom` on each `fourSideCauchyBasis` mode plus `extOpInhom ... f`. -/
theorem extOp_cauchySeriesReconstruct {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    {ψ : ℕ → ℝ → ℂ} {Mstar : ℕ} (hψ : ∀ m < Mstar, ContDiff ℝ 4 (ψ m))
    (c : SquareSide × Fin 2 × Fin Mstar → ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    extOp k center halfSide nodeCoord sideIdx γ (cauchySeriesReconstruct ψ Mstar c) f =
      (∑ idx : SquareSide × Fin 2 × Fin Mstar,
        c idx • extOpHom k center halfSide nodeCoord sideIdx γ
          (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1)) +
        extOpInhom k center halfSide nodeCoord sideIdx γ f := by
  rw [extOp_eq_extOpHom_add_extOpInhom, cauchySeriesReconstruct_def,
    extOpHom_sum k center halfSide nodeCoord sideIdx γ Finset.univ c
      (fun idx ↦ fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1)
      (fun idx _ ↦ mem_smoothCauchySubmodule.mp
        (fourSideCauchyBasis_mem_smoothCauchySubmodule idx.1 idx.2.1 (hψ idx.2.2.1 idx.2.2.2)))]

/-- Matrix-vector product expansion of `subdomainBaseMatrix *ᵥ c` over basis-extension columns. -/
theorem subdomainBaseMatrix_mulVec {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ) (hh : 0 < h)
    (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (c : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar *ᵥ c =
      ∑ idx : SquareSide × Fin 2 × Fin Mstar, c idx • bepResidualOp G h k hh hk
        (extOpHom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1)) := by
  ext q
  simp only [Matrix.mulVec, dotProduct, subdomainBaseMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Under $C^4$ basis smoothness, `subdomainBaseMatrix *ᵥ c` equals
`(P_γ - I_γ) Ex^{(H)} (cauchySeriesReconstruct ψ Mstar c)`. -/
theorem subdomainBaseMatrix_mulVec_eq_bepResidualOp {M N : ℕ} (G : SubdomainGridSets M N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) {ψ : ℕ → ℝ → ℂ} {Mstar : ℕ}
    (hψ : ∀ m < Mstar, ContDiff ℝ 4 (ψ m)) (c : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar *ᵥ c =
      bepResidualOp G h k hh hk (extOpHom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
        (cauchySeriesReconstruct ψ Mstar c)) := by
  rw [subdomainBaseMatrix_mulVec, cauchySeriesReconstruct_def,
    extOpHom_sum (k : ℂ) center halfSide nodeCoord sideIdx G.gamma Finset.univ c
      (fun idx ↦ fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1)
      (fun idx _ ↦ mem_smoothCauchySubmodule.mp
        (fourSideCauchyBasis_mem_smoothCauchySubmodule idx.1 idx.2.1 (hψ idx.2.2.1 idx.2.2.2))),
    map_sum]
  simp_rw [map_smul]

/-- **Base Linear System Equivalence (``,
``)**: under `∀ m < Mstar, ContDiff ℝ 4 (ψ m)`, the extended series
trace `ξ_γ` satisfies the discrete BEP iff `c` solves `Q *ᵥ c = F`. -/
theorem bep_cauchySeries_iff_subdomainBaseMatrix_mulVec {M N : ℕ} (G : SubdomainGridSets M N)
    (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide x₀ y₀ : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) {ψ : ℕ → ℝ → ℂ} {Mstar : ℕ}
    (hψ : ∀ m < Mstar, ContDiff ℝ 4 (ψ m)) (c : SquareSide × Fin 2 × Fin Mstar → ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    (let ξ_γ := extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
        (cauchySeriesReconstruct ψ Mstar c) f;
      calderonProj G h k hh hk ξ_γ + traceGamma G.gamma
        (auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f))))
        = ξ_γ) ↔
      subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar *ᵥ c =
        subdomainBaseRHS G h k hh hk center halfSide x₀ y₀ nodeCoord sideIdx f := by
  dsimp only
  let ξH := extOpHom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
    (cauchySeriesReconstruct ψ Mstar c)
  let ξI := extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f
  let gTr := traceGamma G.gamma
    (auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f))))
  rw [subdomainBaseMatrix_mulVec_eq_bepResidualOp G h k hh hk center halfSide nodeCoord sideIdx
    hψ c, subdomainBaseRHS_def, extOp_eq_extOpHom_add_extOpInhom]
  change calderonProj G h k hh hk (ξH + ξI) + gTr = ξH + ξI ↔
    bepResidualOp G h k hh hk ξH = -bepResidualOp G h k hh hk ξI - gTr
  have hlin := map_add (bepResidualOp G h k hh hk) ξH ξI
  constructor <;> intro hEq <;> ext q
  · have hq := congr_fun hEq q; have hlq := congr_fun hlin q; rw [bepResidualOp_apply] at hlq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hq hlq ⊢; linear_combination hq - hlq
  · have hq := congr_fun hEq q; have hlq := congr_fun hlin q; rw [bepResidualOp_apply] at hlq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hq hlq ⊢; linear_combination hq + hlq

/-- Flattened column equivalence `(SquareSide × Fin 2 × Fin Mstar) ≃ Fin (2 * (4 * Mstar))`
matching `\eqref{eq:Q_construction}` and `\eqref{eq:c_construction}` (`Q^{(0)}` then `Q^{(1)}`). -/
def baseColEquiv (Mstar : ℕ) : (SquareSide × Fin 2 × Fin Mstar) ≃ Fin (2 * (4 * Mstar)) :=
  ({ toFun := fun idx ↦ (idx.2.1, (SquareSide.toFin4Equiv idx.1, idx.2.2))
     invFun := fun p ↦ (SquareSide.toFin4Equiv.symm p.2.1, p.1, p.2.2)
     left_inv := fun ⟨_, _, _⟩ ↦ by simp
     right_inv := fun ⟨_, _, _⟩ ↦ by simp } :
      (SquareSide × Fin 2 × Fin Mstar) ≃ (Fin 2 × (Fin 4 × Fin Mstar))).trans
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)

/-- Explicit formula for `baseColEquiv Mstar (s, kind, m)` in `Fin (2 * (4 * Mstar))`. -/
theorem baseColEquiv_apply (Mstar : ℕ) (s : SquareSide) (kind : Fin 2) (m : Fin Mstar) :
    baseColEquiv Mstar (s, kind, m) =
      finProdFinEquiv (kind, finProdFinEquiv (SquareSide.toFin4Equiv s, m)) := by rfl

/-- Dirichlet basis columns (`kind = 0`, submatrix `Q^{(0)}`) occupy indices `< 4 * Mstar`. -/
theorem baseColEquiv_zero_lt (Mstar : ℕ) (s : SquareSide) (m : Fin Mstar) :
    (baseColEquiv Mstar (s, 0, m)).1 < 4 * Mstar := by
  rw [baseColEquiv_apply]; let col4 := finProdFinEquiv (SquareSide.toFin4Equiv s, m)
  change (finProdFinEquiv ((0 : Fin 2), col4)).1 < 4 * Mstar; simp [finProdFinEquiv]

/-- Neumann basis columns (`kind = 1`, submatrix `Q^{(1)}`) occupy indices `≥ 4 * Mstar`. -/
theorem le_baseColEquiv_one (Mstar : ℕ) (s : SquareSide) (m : Fin Mstar) :
    4 * Mstar ≤ (baseColEquiv Mstar (s, 1, m)).1 := by
  rw [baseColEquiv_apply]; let col4 := finProdFinEquiv (SquareSide.toFin4Equiv s, m)
  change 4 * Mstar ≤ (finProdFinEquiv ((1 : Fin 2), col4)).1; simp [finProdFinEquiv]

/-- Column count of the single-subdomain base system is `8 * Mstar`. -/
theorem card_subdomainBaseCol (Mstar : ℕ) :
    Fintype.card (SquareSide × Fin 2 × Fin Mstar) = 8 * Mstar := by
  rw [Fintype.card_congr (baseColEquiv Mstar), Fintype.card_fin]; ring

/-! #### Erratum #3: Printed Column Formula Discrepancy & Concrete Counterexamples -/

/-- Entrywise affine discrepancy between `printedSubdomainBaseMatrix` (``)
and `subdomainBaseMatrix` (``). -/
theorem printedSubdomainBaseMatrix_eq_add_inhom {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ↥G.gamma) (idx : SquareSide × Fin 2 × Fin Mstar) :
    printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f q idx =
      subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar q idx +
        bepResidualOp G h k hh hk
          (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) q := by
  rw [printedSubdomainBaseMatrix_apply, subdomainBaseMatrix_apply,
    extOp_eq_extOpHom_add_extOpInhom, map_add, Pi.add_apply]

/-- **Erratum #3 Matrix-Vector Identity (``, lines 707--708)**:
multiplying `printedSubdomainBaseMatrix` by `c` shifts `subdomainBaseMatrix *ᵥ c` by
`(∑ idx, c idx) • bepResidualOp ... (extOpInhom ... f)`. -/
theorem printedSubdomainBaseMatrix_mulVec {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (c : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f *ᵥ c =
      subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar *ᵥ c +
        (∑ idx : SquareSide × Fin 2 × Fin Mstar, c idx) • bepResidualOp G h k hh hk
          (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) := by
  ext q
  simp only [Matrix.mulVec, dotProduct, printedSubdomainBaseMatrix_eq_add_inhom, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsplit (idx : SquareSide × Fin 2 × Fin Mstar) :
      (subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar q idx +
          bepResidualOp G h k hh hk
            (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) q) * c idx =
        subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar q idx * c idx +
          c idx * bepResidualOp G h k hh hk
            (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) q := by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma erratum3_disproof_of_bepResidualOp_ne_zero {M N Mstar : ℕ} (hM : 1 ≤ Mstar)
    (G : SubdomainGridSets M N) (h k : ℝ) (hh : 0 < h) (hk : k ≠ 0)
    (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (hres : bepResidualOp G h k hh hk
      (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) ≠ 0) :
    printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f ≠
        subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar ∧
      printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar
          ((2 : ℂ) • f) ≠
        printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f ∧
      ∀ c : SquareSide × Fin 2 × Fin Mstar → ℂ, ∑ idx, c idx ≠ 0 →
        printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f *ᵥ c ≠
          subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar *ᵥ c := by
  obtain ⟨q, hq⟩ : ∃ q : ↥G.gamma,
      bepResidualOp G h k hh hk
        (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) q ≠ 0 := by
    by_contra hall; push Not at hall; exact hres (funext hall)
  let idx₀ : SquareSide × Fin 2 × Fin Mstar := (.bottom, 0, ⟨0, hM⟩)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun c hsum heq ↦ ?_⟩
  · have hentry := congr_fun (congr_fun heq q) idx₀
    rw [printedSubdomainBaseMatrix_eq_add_inhom] at hentry; exact hq (by linear_combination hentry)
  · have hentry := congr_fun (congr_fun heq q) idx₀
    rw [printedSubdomainBaseMatrix_eq_add_inhom, printedSubdomainBaseMatrix_eq_add_inhom,
      extOpInhom_smul, map_smul, Pi.smul_apply, smul_eq_mul] at hentry
    exact hq (by linear_combination hentry)
  · have hmv := congr_fun
      (printedSubdomainBaseMatrix_mulVec G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f c)
      q
    rw [heq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmv
    exact mul_ne_zero hsum hq (by linear_combination -hmv)

private lemma mem_paperBaseGridSets_3_5_Mplus (p : Fin 5 × Fin 5) :
    p ∈ (paperBaseGridSets 3 5).Mplus ↔ p = ((2 : Fin 5), (2 : Fin 5)) := by
  rw [mem_paperBaseGridSets_Mplus, baseSquare_def, mem_openRect, gridPoint2D_zero, gridPoint2D_one,
    show (2 * (3 : ℝ) / (((5 : ℕ) : ℝ) + 1)) = 1 by norm_num]
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_two, mul_one]
  refine ⟨fun ⟨hx1, hx2, hy1, hy2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; norm_num⟩
  have : 1 < i ∧ i < 3 ∧ 1 < j ∧ j < 3 :=
    ⟨by exact_mod_cast (by push_cast at hx1; linarith : (1 : ℝ) < i),
     by exact_mod_cast (by push_cast at hx2; linarith : (i : ℝ) < 3),
     by exact_mod_cast (by push_cast at hy1; linarith : (1 : ℝ) < j),
     by exact_mod_cast (by push_cast at hy2; linarith : (j : ℝ) < 3)⟩
  omega

private lemma isCollaredGridSet_paperBaseGridSets_3_5 :
    IsCollaredGridSet (paperBaseGridSets 3 5) := by
  rw [isCollaredGridSet_iff]
  intro p hp; rw [mem_paperBaseGridSets_3_5_Mplus] at hp; subst hp; decide

private lemma mem_paperBaseGridSets_3_5_gamma (q : Fin 7 × Fin 7) :
    q ∈ (paperBaseGridSets 3 5).gamma ↔ 2 ≤ q.1.1 ∧ q.1.1 ≤ 4 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 4 := by
  rw [SubdomainGridSets.mem_gamma, SubdomainGridSets.mem_Nplus, SubdomainGridSets.mem_Nminus]
  refine ⟨fun ⟨⟨p, hp, hsten⟩, _⟩ ↦ ?_, fun ⟨hx1, hx2, hy1, hy2⟩ ↦ ?_⟩
  · rw [mem_paperBaseGridSets_3_5_Mplus] at hp; subst hp; simpa [inStencil3x3_iff] using hsten
  · refine ⟨⟨(2, 2), (mem_paperBaseGridSets_3_5_Mplus _).mpr rfl,
      by simp [inStencil3x3_iff, hx1, hx2, hy1, hy2]⟩, ?_⟩
    by_cases hcol : q.1.1 ≤ 3
    · exact ⟨(1, 2), by rw [SubdomainGridSets.mem_Mminus, mem_paperBaseGridSets_3_5_Mplus]; decide,
        by simp only [inStencil3x3_iff, Fin.val_one, Fin.val_two]; omega⟩
    · refine ⟨(3, 2), by rw [SubdomainGridSets.mem_Mminus, mem_paperBaseGridSets_3_5_Mplus]; decide,
        ?_⟩
      rw [inStencil3x3_iff]; change 3 ≤ q.1.1 ∧ q.1.1 ≤ 3 + 2 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 2 + 2; omega

private lemma extSideSignedDist_zero_one_apply (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    extSideSignedDist 0 1 s p = match s with
      | ⟨0, _⟩ => -p 1 - 1
      | ⟨1, _⟩ => p 0 - 1
      | ⟨2, _⟩ => p 1 - 1
      | ⟨3, _⟩ => -p 0 - 1 := by
  fin_cases s <;>
    simp [extSideSignedDist_def, extSideNormal_def, e₁_def, e₂_def,
      EuclideanSpace.inner_single_right]

private lemma extOpInhom_const_one_apply {ι : Type*} (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) (q : ↥γ) :
    extOpInhom (1 : ℂ) center halfSide nodeCoord sideIdx γ (fun _ ↦ (1 : ℂ)) q =
      let ρ := extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)
      ((ρ : ℂ) ^ 2 / 2) - ((ρ : ℂ) ^ 4 / 24) := by
  rw [extOpInhom_apply]
  have hd : deriv (fun _ : ℝ ↦ (1 : ℂ)) 0 = 0 := deriv_const 0 (1 : ℂ)
  have hi (t : ℝ) : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℂ)) t = 0 := by
    rw [iteratedDeriv_const]; simp
  dsimp only; rw [hd, hi 0, hi, normalTaylorPoly4_def]; ring

/-- **Standing-Assumption-Compliant Nonvanishing Inhomogeneous BEP Residual**:
on `G = paperBaseGridSets 3 5` (`h = 1 > 0`, `k = 1 ≠ 0`, smooth constant source `f = 1`),
`bepResidualOp G 1 1 ... (extOpInhom 1 0 1 ... (fun _ ↦ 1)) ≠ 0`. -/
theorem bepResidualOp_extOpInhom_const_one_ne_zero :
    let G := paperBaseGridSets 3 5
    let nodeCoord := baseAuxNodeCoord (M := 5) (N := 5) 3 1
    let sideIdx := fun q ↦ closestSquareSide (nodeCoord q)
    bepResidualOp G 1 1 zero_lt_one one_ne_zero
      (extOpInhom (1 : ℂ) 0 1 nodeCoord sideIdx G.gamma (fun _ ↦ (1 : ℂ))) ≠ 0 := by
  intro G nodeCoord sideIdx hzero
  let η := extOpInhom (1 : ℂ) 0 1 nodeCoord sideIdx G.gamma (fun _ ↦ (1 : ℂ))
  let w := zeroExtGamma G.gamma η
  have hη_val (a b : Fin 3) :
      let q : Fin 7 × Fin 7 := (⟨a.1 + 2, by omega⟩, ⟨b.1 + 2, by omega⟩)
      w q = if a = 1 ∧ b = 1 then (11 / 24 : ℂ) else 0 := by
    intro q
    have hq_mem : q ∈ G.gamma := (mem_paperBaseGridSets_3_5_gamma q).mpr (by dsimp only [q]; omega)
    dsimp only [w]; rw [zeroExtGamma_of_mem G.gamma η hq_mem]
    change extOpInhom (1 : ℂ) 0 1 nodeCoord sideIdx G.gamma (fun _ ↦ (1 : ℂ)) ⟨q, hq_mem⟩ = _
    rw [extOpInhom_const_one_apply]
    have hp0 : nodeCoord q 0 = -1 + (a.1 : ℝ) := by
      simp [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_zero, q]; ring
    have hp1 : nodeCoord q 1 = -1 + (b.1 : ℝ) := by
      simp [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_one, q]; ring
    have hρ : extSideSignedDist 0 1 (sideIdx q) (nodeCoord q) =
        if a = 1 ∧ b = 1 then -1 else 0 := by
      change extSideSignedDist 0 1 (closestSquareSide (nodeCoord q)) (nodeCoord q) = _
      rw [closestSquareSide_def]; dsimp only
      fin_cases a <;> fin_cases b <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hp0 hp1 ⊢ <;>
        rw [hp0, hp1] <;> norm_num <;> rw [extSideSignedDist_zero_one_apply] <;> norm_num [hp0, hp1]
    dsimp only; rw [hρ]; by_cases hab : a = 1 ∧ b = 1 <;> simp [hab]; norm_num
  let q3 (a b : Fin 3) : Fin 7 × Fin 7 := (⟨a.1 + 2, by omega⟩, ⟨b.1 + 2, by omega⟩)
  have hη_q3 (a b : Fin 3) : w (q3 a b) = if a = 1 ∧ b = 1 then (11 / 24 : ℂ) else 0 := hη_val a b
  let p₀ : Fin 5 × Fin 5 := (2, 2)
  have hw_lhs : compactHelmholtzLHS 1 ((1 : ℝ) : ℂ) w p₀ = (-11 / 9 : ℂ) := by
    rw [compactHelmholtzLHS_def,
      show (p₀.1.succ.succ, p₀.2.succ.castSucc) = q3 2 1 by decide,
      show (p₀.1.castSucc.castSucc, p₀.2.succ.castSucc) = q3 0 1 by decide,
      show (p₀.1.succ.castSucc, p₀.2.succ.succ) = q3 1 2 by decide,
      show (p₀.1.succ.castSucc, p₀.2.castSucc.castSucc) = q3 1 0 by decide,
      show (p₀.1.succ.castSucc, p₀.2.succ.castSucc) = q3 1 1 by decide,
      show (p₀.1.succ.succ, p₀.2.succ.succ) = q3 2 2 by decide,
      show (p₀.1.castSucc.castSucc, p₀.2.succ.succ) = q3 0 2 by decide,
      show (p₀.1.succ.succ, p₀.2.castSucc.castSucc) = q3 2 0 by decide,
      show (p₀.1.castSucc.castSucc, p₀.2.castSucc.castSucc) = q3 0 0 by decide]
    simp only [hη_q3]; norm_num
  have hpot_lhs := compactHelmholtzLHS_diffPotential_eq_zero G 1 1 zero_lt_one one_ne_zero η
    ((mem_paperBaseGridSets_3_5_Mplus p₀).mpr rfl)
  have heq_lhs : compactHelmholtzLHS 1 ((1 : ℝ) : ℂ) (diffPotential G 1 1 zero_lt_one one_ne_zero η)
      p₀ = compactHelmholtzLHS 1 ((1 : ℝ) : ℂ) w p₀ := by
    refine compactHelmholtzLHS_congr_stencil 1 ((1 : ℝ) : ℂ) fun q hq ↦ ?_
    have hq_mem : q ∈ G.gamma :=
      (mem_paperBaseGridSets_3_5_gamma q).mpr (by simpa [inStencil3x3_iff, p₀] using hq)
    have hres_q := congr_fun hzero ⟨q, hq_mem⟩
    rw [bepResidualOp_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, calderonProj_apply] at hres_q
    dsimp only [w]; rwa [zeroExtGamma_of_mem G.gamma η hq_mem]
  rw [heq_lhs, hw_lhs] at hpot_lhs; norm_num at hpot_lhs

/-- **Erratum #3 Counterexample Theorem (``, lines 707--708)**:
on `G = paperBaseGridSets 3 5` (`h = 1`, `k = 1`, `f = 1`, `Mstar ≥ 1`),
`printedSubdomainBaseMatrix` disagrees with `subdomainBaseMatrix`, varies with `f` (`2 • f` vs `f`),
and differs after multiplying by `c` whenever `∑ idx, c idx ≠ 0`. -/
theorem printedSubdomainBaseMatrix_counterexample {Mstar : ℕ} (hM : 1 ≤ Mstar) :
    let G := paperBaseGridSets 3 5
    let nodeCoord := baseAuxNodeCoord (M := 5) (N := 5) 3 1
    let sideIdx := fun q ↦ closestSquareSide (nodeCoord q)
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun _ ↦ 1
    IsCollaredGridSet G ∧ ContDiff ℝ ∞ f ∧
      printedSubdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
          chebyshevSideBasis Mstar f ≠
        subdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
          chebyshevSideBasis Mstar ∧
      printedSubdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
          chebyshevSideBasis Mstar ((2 : ℂ) • f) ≠
        printedSubdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
          chebyshevSideBasis Mstar f ∧
      ∀ c : SquareSide × Fin 2 × Fin Mstar → ℂ, ∑ idx, c idx ≠ 0 →
        printedSubdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
            chebyshevSideBasis Mstar f *ᵥ c ≠
          subdomainBaseMatrix G 1 1 zero_lt_one one_ne_zero 0 1 nodeCoord sideIdx
            chebyshevSideBasis Mstar *ᵥ c :=
  ⟨isCollaredGridSet_paperBaseGridSets_3_5, contDiff_const,
    erratum3_disproof_of_bepResidualOp_ne_zero hM _ 1 1 zero_lt_one one_ne_zero 0 1 _ _
      chebyshevSideBasis _ bepResidualOp_extOpInhom_const_one_ne_zero⟩

private noncomputable def benchmarkErratum3Source (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((z 0 - 1) * Real.smoothTransition (2 - 8 * ((z 0 - 1) ^ 2 + z 1 ^ 2)) : ℝ) : ℂ)

private lemma contDiff_benchmarkErratum3Source : ContDiff ℝ ∞ benchmarkErratum3Source := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  exact Complex.ofRealCLM.contDiff.comp <| (p0.contDiff.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (((p0.contDiff.sub contDiff_const).pow 2).add (p1.contDiff.pow 2)))))

private lemma benchmarkErratum3Source_eq_zero_of_ge {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 1 / 4 ≤ (z 0 - 1) ^ 2 + z 1 ^ 2) : benchmarkErratum3Source z = 0 := by
  have hst : Real.smoothTransition (2 - 8 * ((z 0 - 1) ^ 2 + z 1 ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [benchmarkErratum3Source, hst]

private lemma benchmarkErratum3Source_eq_sub_one_of_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : (z 0 - 1) ^ 2 + z 1 ^ 2 ≤ 1 / 8) :
    benchmarkErratum3Source z = ((z 0 - 1 : ℝ) : ℂ) := by
  have hst : Real.smoothTransition (2 - 8 * ((z 0 - 1) ^ 2 + z 1 ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [benchmarkErratum3Source, hst]

private lemma extOpInhom_benchmarkErratum3Source_eq_zero {ι : Type*} (k : ℂ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ)
    (hside : sideIdx q.1 ≠ 1 ∨ 1 ≤ |nodeCoord q.1 1|) :
    extOpInhom k 0 1 nodeCoord sideIdx γ benchmarkErratum3Source q = 0 := by
  rw [extOpInhom_apply]; dsimp only
  let t := extSideTangentParam 0 (sideIdx q.1) (nodeCoord q.1)
  suffices h : (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 (sideIdx q.1) + t • extSideTangent (sideIdx q.1) +
          σ • extSideNormal (sideIdx q.1))) =ᶠ[𝓝 0] 0 ∧
      (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 (sideIdx q.1) + σ • extSideTangent (sideIdx q.1))) = 0 by
    have h0 : benchmarkErratum3Source
        (extSideOrigin 0 1 (sideIdx q.1) + t • extSideTangent (sideIdx q.1)) = 0 := by
      simpa using h.1.eq_of_nhds
    have hd1 : deriv (fun σ : ℝ ↦ benchmarkErratum3Source (extSideOrigin 0 1 (sideIdx q.1) +
        t • extSideTangent (sideIdx q.1) + σ • extSideNormal (sideIdx q.1))) 0 = 0 := by
      rw [h.1.deriv_eq]; simp
    have hd2 : iteratedDeriv 2 (fun σ : ℝ ↦ benchmarkErratum3Source (extSideOrigin 0 1 (sideIdx q.1)
        + t • extSideTangent (sideIdx q.1) + σ • extSideNormal (sideIdx q.1))) 0 = 0 := by
      rw [h.1.iteratedDeriv_eq 2]; simp
    have ht2 : iteratedDeriv 2 (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 (sideIdx q.1) + σ • extSideTangent (sideIdx q.1))) t = 0 := by
      rw [h.2]; simp
    change normalTaylorPoly4 0 0 (benchmarkErratum3Source
      (extSideOrigin 0 1 (sideIdx q.1) + t • extSideTangent (sideIdx q.1))) _ _ _ = 0
    rw [h0, hd1, hd2, ht2]; simp
  by_cases hs1 : sideIdx q.1 = 1
  · have hy_ge : 1 ≤ |nodeCoord q.1 1| := hside.resolve_left (not_not.mpr hs1)
    have ht_sq : 1 ≤ t ^ 2 := by
      have ht_eq : t = nodeCoord q.1 1 := by
        dsimp only [t]; rw [hs1]
        simp [extSideTangentParam_def, extSideTangent_def, e₂_def,
          EuclideanSpace.inner_single_right]
      rw [ht_eq, ← sq_abs]; nlinarith
    rw [hs1]
    refine ⟨Filter.Eventually.of_forall fun σ ↦ benchmarkErratum3Source_eq_zero_of_ge ?_,
      funext fun σ ↦ ?_⟩
    · have hy : (extSideOrigin 0 1 1 + t • extSideTangent 1 + σ • extSideNormal 1) 1 = t := by
        simp [extSideOrigin_def, extSideNormal_def, extSideTangent_def]
      rw [hy]
      nlinarith [sq_nonneg ((extSideOrigin 0 1 1 + t • extSideTangent 1 + σ • extSideNormal 1) 0
        - 1)]
    · have hx : (extSideOrigin 0 1 1 + σ • extSideTangent 1) 0 = 1 := by
        simp [extSideOrigin_def, extSideNormal_def, extSideTangent_def]
      simp [benchmarkErratum3Source, hx]
  · generalize sideIdx q.1 = s at hs1 ⊢
    refine ⟨Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun σ hσ ↦ benchmarkErratum3Source_eq_zero_of_ge ?_,
      funext fun σ ↦ benchmarkErratum3Source_eq_zero_of_ge ?_⟩
    · have hlt : |σ| < 1 / 2 := by simpa [Real.dist_eq] using hσ
      fin_cases s <;> dsimp only at hs1 ⊢ <;> (try exact (hs1 rfl).elim) <;>
        simp only [extSideOrigin_def, extSideNormal_def, extSideTangent_def, PiLp.add_apply,
          PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, e₁_apply_zero, e₁_apply_one,
          e₂_apply_zero, e₂_apply_one, smul_eq_mul] <;> nlinarith [abs_lt.mp hlt]
    · fin_cases s <;> dsimp only at hs1 ⊢ <;> (try exact (hs1 rfl).elim) <;>
        simp only [extSideOrigin_def, extSideNormal_def, extSideTangent_def, PiLp.add_apply,
          PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, e₁_apply_zero, e₁_apply_one,
          e₂_apply_zero, e₂_apply_one, smul_eq_mul] <;> nlinarith

private lemma eq_zero_of_horizModeOp_fst_eq_zero {M : ℕ} {h k σ : ℝ} (hA : horizModeA h k σ ≠ 0)
    {v : Fin (M + 2) → ℂ} (hv0 : v 0 = 0) (hv1 : v ⟨1, by omega⟩ = 0)
    (hode : ∀ m : Fin M, (horizModeOp M h k σ v).1 m = 0) : v = 0 := by
  have hAC : (horizModeA h k σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hall (r : ℕ) : (hr : r < M + 2) → v ⟨r, hr⟩ = 0 := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr; match r with
      | 0 => exact hv0 | 1 => exact hv1
      | r' + 2 =>
        let m : Fin M := ⟨r', by omega⟩; have hm := hode m
        rw [horizModeOp_apply_fst, show v m.castSucc.castSucc = 0 from ih r' (by omega) (by omega),
          show v m.succ.castSucc = 0 from ih (r' + 1) (by omega) (by omega),
          show m.succ.succ = ⟨r' + 2, hr⟩ from rfl] at hm
        simp only [mul_zero, sub_zero, add_zero] at hm; exact (mul_eq_zero.mp hm).resolve_left hAC
  ext ⟨r, hr⟩; exact hall r hr

private lemma mem_rect64_gamma_of_collar {q : Fin 66 × Fin 66}
    (hqp : 2 ≤ q.1.1 ∧ q.1.1 ≤ 63 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 63)
    (hcol : q.1.1 ≤ 3 ∨ 62 ≤ q.1.1 ∨ q.2.1 = 2 ∨ q.2.1 = 63) :
    q ∈ (rectSubdomainGridSets 64 64 2 61 2 61).gamma := by
  let G := rectSubdomainGridSets 64 64 2 61 2 61; rw [G.mem_gamma]
  let px : ℕ := min 61 (max 2 (q.1.1 - 1)); let py : ℕ := min 61 (max 2 (q.2.1 - 1))
  have hpIn : (⟨px, by omega⟩, ⟨py, by omega⟩) ∈ G.Mplus := by
    rw [mem_rectSubdomainGridSets_Mplus]; dsimp only [px, py]; omega
  refine ⟨G.mem_Nplus_of_mem_Mplus hpIn (by rw [inStencil3x3_iff]; dsimp only [px, py]; omega), ?_⟩
  have hNm (p : Fin 64 × Fin 64) (hm : p.1.1 < 2 ∨ 61 < p.1.1 ∨ p.2.1 < 2 ∨ 61 < p.2.1)
      (hs : p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 2 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 2) :
      q ∈ G.Nminus :=
    G.mem_Nminus_of_mem_Mminus (p := p)
      (by rw [G.mem_Mminus, mem_rectSubdomainGridSets_Mplus]; omega) (by rwa [inStencil3x3_iff])
  rcases hcol with hxL | hxR | hyB | hyT
  · exact hNm (⟨1, by decide⟩, ⟨py, by omega⟩) (Or.inl (by dsimp only; omega))
      (by dsimp only [py]; omega)
  · exact hNm (⟨62, by decide⟩, ⟨py, by omega⟩) (Or.inr (Or.inl (by dsimp only; omega)))
      (by dsimp only [py]; omega)
  · exact hNm (⟨px, by omega⟩, ⟨1, by decide⟩) (Or.inr (Or.inr (Or.inl (by dsimp only; omega))))
      (by dsimp only [px]; omega)
  · exact hNm (⟨px, by omega⟩, ⟨62, by decide⟩) (Or.inr (Or.inr (Or.inr (by dsimp only; omega))))
      (by dsimp only [px]; omega)

private lemma bepResidualOp_paperBaseGridSets_64_ne_zero :
    let G := paperBaseGridSets (11 / 10) 64
    let h : ℝ := 2 * (11 / 10) / 65
    let hh : 0 < h := by norm_num
    let hk : (13 : ℝ) ≠ 0 := by norm_num
    let nodeCoord := baseAuxNodeCoord (M := 64) (N := 64) (11 / 10) h
    let sideIdx := fun q ↦ closestSquareSide (nodeCoord q)
    bepResidualOp G h 13 hh hk
      (extOpInhom (13 : ℂ) 0 1 nodeCoord sideIdx G.gamma benchmarkErratum3Source) ≠ 0 := by
  intro G h hh hk nodeCoord sideIdx hzero
  have hG_eq : G = rectSubdomainGridSets 64 64 2 61 2 61 :=
    paperBaseGridSets_eq_rectSubdomainGridSets (N := 64) (by decide)
  have hG_col : IsCollaredGridSet G := isCollaredGridSet_paperBaseGridSets (N := 64) le_rfl
  let η := extOpInhom (13 : ℂ) 0 1 nodeCoord sideIdx G.gamma benchmarkErratum3Source
  have hproj : calderonProj G h 13 hh hk η = η := funext fun q ↦ by
    have hq := congr_fun hzero q
    rw [bepResidualOp_apply, Pi.sub_apply, Pi.zero_apply] at hq; exact sub_eq_zero.mp hq
  obtain ⟨u, hu_pde, hu_tr⟩ := (discrete_bep_homo_iff hG_col h 13 hh hk η).mp hproj
  let shift (i : Fin 62) : Fin 66 := ⟨i.1 + 2, by omega⟩
  let u_sub : Fin 62 × Fin 62 → ℂ := fun q ↦ u (shift q.1, shift q.2)
  have hu_gamma_zero (q : Fin 66 × Fin 66)
      (hbox : 2 ≤ q.1.1 ∧ q.1.1 ≤ 63 ∧ 2 ≤ q.2.1 ∧ q.2.1 ≤ 63)
      (hbd : q.1.1 ≤ 3 ∨ q.2.1 = 2 ∨ q.2.1 = 63) : u q = 0 := by
    have hmem : q ∈ G.gamma :=
      hG_eq ▸ mem_rect64_gamma_of_collar hbox (hbd.imp id fun h' ↦ Or.inr h')
    have htr_q := congr_fun hu_tr ⟨q, hmem⟩; rw [traceGamma_apply] at htr_q; rw [htr_q]
    refine extOpInhom_benchmarkErratum3Source_eq_zero (13 : ℂ) nodeCoord sideIdx G.gamma
      ⟨q, hmem⟩ ?_
    rcases hbd with hx | hy2 | hy63
    · left
      have hx_neg : nodeCoord q 0 < 0 := by
        simp only [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_zero, h, Int.cast_natCast]
        have : (q.1.1 : ℝ) ≤ 3 := by exact_mod_cast hx
        linarith
      intro hs1; change closestSquareSide (nodeCoord q) = 1 at hs1
      rw [closestSquareSide_def] at hs1
      have hd3 : ¬ (|nodeCoord q 0 - 1| ≤ |nodeCoord q 0 + 1|) := by
        rw [show nodeCoord q 0 - 1 = -(1 - nodeCoord q 0) by ring, abs_neg,
          abs_of_pos (by linarith)]
        rcases le_or_gt 0 (nodeCoord q 0 + 1) with hp | hn
        · rw [abs_of_nonneg hp]; linarith
        · rw [abs_of_neg hn]; linarith
      dsimp only at hs1; simp only [hd3, and_false, ↓reduceIte] at hs1
      split_ifs at hs1 <;> exact absurd hs1 (by decide)
    · right; have : nodeCoord q 1 = -671 / 650 := by
        simp only [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_one, h, hy2]; norm_num
      rw [this]; norm_num
    · right; have : nodeCoord q 1 = 671 / 650 := by
        simp only [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_one, h, hy63]; norm_num
      rw [this]; norm_num
  have hu_sub_0 (m : Fin 62) : u_sub (m, 0) = 0 :=
    hu_gamma_zero (shift m, ⟨2, by decide⟩) (by dsimp only [shift]; omega) (Or.inr (Or.inl rfl))
  have hu_sub_last (m : Fin 62) : u_sub (m, Fin.last 61) = 0 :=
    hu_gamma_zero (shift m, ⟨63, by decide⟩) (by dsimp only [shift]; omega) (Or.inr (Or.inr rfl))
  have hu_sub_col0 (n : Fin 60) : u_sub (0, n.succ.castSucc) = 0 :=
    hu_gamma_zero (⟨2, by decide⟩, shift n.succ.castSucc)
      (by simp only [shift, Fin.val_castSucc, Fin.val_succ]; omega) (Or.inl (by dsimp only; omega))
  have hu_sub_col1 (n : Fin 60) : u_sub (1, n.succ.castSucc) = 0 :=
    hu_gamma_zero (⟨3, by decide⟩, shift n.succ.castSucc)
      (by simp only [shift, Fin.val_castSucc, Fin.val_succ]; omega) (Or.inl (by dsimp only; omega))
  have hu_sub_pde : compactHelmholtzLHS h ((13 : ℝ) : ℂ) u_sub = 0 := by
    let p64 (x : Fin 60) : Fin 64 := ⟨x.1 + 2, by omega⟩
    have hss (x : Fin 60) : shift x.succ.succ = (p64 x).succ.succ := by ext; simp [shift, p64]
    have hsc (x : Fin 60) : shift x.succ.castSucc = (p64 x).succ.castSucc := by
      ext; simp [shift, p64]
    have hcc (x : Fin 60) : shift x.castSucc.castSucc = (p64 x).castSucc.castSucc := by
      ext; simp [shift, p64]
    ext ⟨m, n⟩
    have hpde := hu_pde (p64 m, p64 n)
      (by rw [hG_eq, mem_rectSubdomainGridSets_Mplus]; dsimp only [p64]; omega)
    rw [compactHelmholtzLHS_def] at hpde ⊢; dsimp only [u_sub]
    rwa [Pi.zero_apply, hss m, hsc m, hcc m, hss n, hsc n, hcc n]
  have hzero_vec : (fun _ : Fin 60 ↦ (0 : ℂ)) = 0 := rfl
  have hmodes_zero : vertSineModes u_sub = 0 := by
    ext ℓ m
    have hode_eq := vertSineTransformInt_compactHelmholtzLHS hh.ne' 13 hu_sub_0 hu_sub_last ℓ
    rw [hu_sub_pde, show vertSineTransformInt (0 : Fin 60 × Fin 60 → ℂ) ℓ = 0 from
      funext fun r ↦ by rw [vertSineTransformInt_def]; simp [hzero_vec]] at hode_eq
    have hv0 : vertSineModes u_sub ℓ 0 = 0 := by
      rw [vertSineModes_def, show (fun n : Fin 60 ↦ u_sub (0, n.succ.castSucc)) = 0 from
        funext hu_sub_col0, Matrix.mulVec_zero, Pi.zero_apply]
    have hv1 : vertSineModes u_sub ℓ 1 = 0 := by
      rw [vertSineModes_def, show (fun n : Fin 60 ↦ u_sub (1, n.succ.castSucc)) = 0 from
        funext hu_sub_col1, Matrix.mulVec_zero, Pi.zero_apply]
    exact congr_fun (eq_zero_of_horizModeOp_fst_eq_zero
      (horizModeA_pos hh 13 (poissonTridiagEig_bounds 60 ℓ).2).ne' hv0 hv1
      fun r ↦ congr_fun hode_eq.symm r) m
  have hu_sub_eq_zero : u_sub = 0 := by
    rw [← fromVertSineModes_vertSineModes hu_sub_0 hu_sub_last, hmodes_zero]
    ext ⟨m, n⟩; simp [fromVertSineModes_def, hzero_vec]
  let qR : Fin 66 × Fin 66 := (63, 33)
  have hqR_mem : qR ∈ G.gamma :=
    hG_eq ▸ mem_rect64_gamma_of_collar (by decide) (Or.inr (Or.inl (by decide)))
  have hu_qR_zero : u qR = 0 := congr_fun hu_sub_eq_zero (61, 31)
  have hu_qR_val : u qR = (((21 / 650 : ℝ) : ℂ) ^ 3 / 6) := by
    have htr_qR := congr_fun hu_tr ⟨qR, hqR_mem⟩; rw [traceGamma_apply] at htr_qR; rw [htr_qR]
    change extOpInhom (13 : ℂ) 0 1 nodeCoord sideIdx G.gamma benchmarkErratum3Source
      ⟨qR, hqR_mem⟩ = _
    rw [extOpInhom_apply]
    have hx_qR : nodeCoord qR 0 = 671 / 650 := by
      simp only [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_zero, h, qR]; norm_num
    have hy_qR : nodeCoord qR 1 = 11 / 650 := by
      simp only [nodeCoord, baseAuxNodeCoord_def, gridPoint2D_one, h, qR]; norm_num
    have hs_qR : sideIdx qR = 1 := by
      change closestSquareSide (nodeCoord qR) = 1
      rw [closestSquareSide_def, hx_qR, hy_qR]; norm_num
    dsimp only; rw [hs_qR]
    have ht_qR : extSideTangentParam 0 1 (nodeCoord qR) = 11 / 650 := by
      simp [extSideTangentParam_def, extSideTangent_def, e₂_def,
        EuclideanSpace.inner_single_right, hy_qR]
    have hρ_qR : extSideSignedDist 0 1 1 (nodeCoord qR) = 21 / 650 := by
      rw [extSideSignedDist_zero_one_apply, hx_qR]; norm_num
    rw [ht_qR, hρ_qR]
    have htan_zero :
        (fun σ : ℝ ↦ benchmarkErratum3Source (extSideOrigin 0 1 1 + σ • extSideTangent 1)) = 0 :=
      funext fun σ ↦ by
        have hx1 : (extSideOrigin 0 1 1 + σ • extSideTangent 1) 0 = 1 := by
          simp [extSideOrigin_def, extSideNormal_def, extSideTangent_def]
        simp [benchmarkErratum3Source, hx1]
    have hnorm_lin : (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 1 + (11 / 650 : ℝ) • extSideTangent 1 + σ • extSideNormal 1))
        =ᶠ[𝓝 0] fun σ : ℝ ↦ (σ : ℂ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
        fun σ hσ ↦ ?_
      have hlt : |σ| < 1 / 4 := by simpa [Real.dist_eq] using hσ
      have hsq : σ ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
      let z := extSideOrigin 0 1 1 + (11 / 650 : ℝ) • extSideTangent 1 + σ • extSideNormal 1
      have hz0 : z 0 = 1 + σ := by
        simp [z, extSideOrigin_def, extSideNormal_def, extSideTangent_def]
      have hz1 : z 1 = 11 / 650 := by
        simp [z, extSideOrigin_def, extSideNormal_def, extSideTangent_def]
      simpa [z, hz0] using
        benchmarkErratum3Source_eq_sub_one_of_le (z := z) (by rw [hz0, hz1]; linarith)
    have hf0 : benchmarkErratum3Source
        (extSideOrigin 0 1 1 + (11 / 650 : ℝ) • extSideTangent 1) = 0 := by
      simpa using hnorm_lin.eq_of_nhds
    have hlin_deriv (s : ℝ) : deriv (fun σ : ℝ ↦ (σ : ℂ)) s = 1 := by
      change deriv (⇑Complex.ofRealCLM) s = 1; simp
    have hd1 : deriv (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 1 + (11 / 650 : ℝ) • extSideTangent 1 + σ • extSideNormal 1)) 0 = 1 := by
      rw [hnorm_lin.deriv_eq, hlin_deriv 0]
    have hd2 : iteratedDeriv 2 (fun σ : ℝ ↦ benchmarkErratum3Source
        (extSideOrigin 0 1 1 + (11 / 650 : ℝ) • extSideTangent 1 + σ • extSideNormal 1)) 0 = 0 := by
      rw [hnorm_lin.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun σ : ℝ ↦ (σ : ℂ)) = fun _ ↦ (1 : ℂ) from funext hlin_deriv]
      exact deriv_const 0 (1 : ℂ)
    have ht2 : iteratedDeriv 2
        (fun σ : ℝ ↦ benchmarkErratum3Source (extSideOrigin 0 1 1 + σ • extSideTangent 1))
        (11 / 650) = 0 := by rw [htan_zero]; simp
    rw [hf0, hd1, hd2, ht2, normalTaylorPoly4_def]; ring
  rw [hu_qR_zero] at hu_qR_val; norm_num at hu_qR_val

/-- **Erratum #3 Benchmark Grid Disproof (`paperBaseGridSets (11 / 10) 64`, `k = 13`)**:
on the benchmark auxiliary grid (`L = 11 / 10`, `N = 64`, `h = 2 * (11 / 10) / 65`, `k = 13`,
`Mstar ≥ 1`), there exists `f` (`ContDiff ℝ ∞ f`) such that `bepResidualOp ... (extOpInhom ... f)
≠ 0`, `printedSubdomainBaseMatrix ≠ subdomainBaseMatrix`, `printedSubdomainBaseMatrix` varies with
`f` (`2 • f` vs `f`), and the matrix-vector products disagree whenever `∑ idx, c idx ≠ 0`. -/
theorem printedSubdomainBaseMatrix_counterexample_paperBaseGridSets_64 {Mstar : ℕ}
    (hM : 1 ≤ Mstar) :
    let G := paperBaseGridSets (11 / 10) 64
    let h : ℝ := 2 * (11 / 10) / 65
    let hh : 0 < h := by norm_num
    let hk : (13 : ℝ) ≠ 0 := by norm_num
    let nodeCoord := baseAuxNodeCoord (M := 64) (N := 64) (11 / 10) h
    let sideIdx := fun q ↦ closestSquareSide (nodeCoord q)
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiff ℝ ∞ f ∧ IsCollaredGridSet G ∧
      bepResidualOp G h 13 hh hk (extOpInhom (13 : ℂ) 0 1 nodeCoord sideIdx G.gamma f) ≠ 0 ∧
      printedSubdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx chebyshevSideBasis Mstar f ≠
        subdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx chebyshevSideBasis Mstar ∧
      printedSubdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx
          chebyshevSideBasis Mstar ((2 : ℂ) • f) ≠
        printedSubdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx chebyshevSideBasis Mstar f ∧
      ∀ c : SquareSide × Fin 2 × Fin Mstar → ℂ, ∑ idx, c idx ≠ 0 →
        printedSubdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx
            chebyshevSideBasis Mstar f *ᵥ c ≠
          subdomainBaseMatrix G h 13 hh hk 0 1 nodeCoord sideIdx chebyshevSideBasis Mstar *ᵥ c := by
  intro G h hh hk nodeCoord sideIdx
  exact ⟨benchmarkErratum3Source, contDiff_benchmarkErratum3Source,
    isCollaredGridSet_paperBaseGridSets (N := 64) le_rfl,
    bepResidualOp_paperBaseGridSets_64_ne_zero,
    erratum3_disproof_of_bepResidualOp_ne_zero hM G h 13 hh hk 0 1 nodeCoord sideIdx
      chebyshevSideBasis benchmarkErratum3Source bepResidualOp_paperBaseGridSets_64_ne_zero⟩

end Papers.arxiv_2103_12172
