module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polynomial Chaos Expansions, Pseudo-Spectral Products, and Positivity

Formalizes the finite-dimensional polynomial chaos (PCE) infrastructure:

1. **Polynomial chaos subspaces $P_\Lambda$ and power spaces $P_\Lambda^r$** (`\eqref{eq:PL}`):
   `pceMonomial`, `pceSubspace`, `pcePowerSubspace`, nestedness under $0 \in \Lambda$ and $r \le s$,
   and the combinatoric dimension bound $\dim P_\Lambda^r \le \binom{K + r - 1}{r}$.
2. **Orthonormal PCE bases and Parseval statistics** (`\eqref{eq:orthocond}`, `\eqref{eq:PCEex}`,
   `\eqref{eq:expvar}`): `IsPceBasis`, `pceEval`, `pceCoeff`, `pceProj`, exact expectation
   $\mathbb{E}[z_\Lambda] = \widehat{z}_0$, and Parseval second-moment and variance identities.
3. **Pseudo-spectral multiplication, ratio operators, and cubic quadrature positivity**
   (`\eqref{eq:mult-assump}`, `\eqref{eq:pmatrix}`, `\eqref{eq:pmatrixproperty}`,
   `\eqref{eq:div-assump}`):
   `pceStructMatrix`, `pceMulMatrix`, `pceDivCoeff`, `pcePseudoDiv`, symmetry of $\mathcal{M}_k$
   and $\mathcal{P}(\widehat{a})$, column representation, commutativity
   $\mathcal{P}(\widehat{a}) \widehat{b} = \mathcal{P}(\widehat{b}) \widehat{a}$, projection
   $\widehat{\Pi_\Lambda[a, b]} = \mathcal{P}(\widehat{a})\widehat{b}$, quadratic-form identity,
   positive definiteness under $P_\Lambda^3$-exact positive quadrature, and first-moment
   positivity $\widehat{h}_0 > 0$.

## Main declarations

- `Papers.arxiv_2104_11268.pceMonomial`, `Papers.arxiv_2104_11268.pceSubspace`,
  `Papers.arxiv_2104_11268.pcePowerSubspace`, `Papers.arxiv_2104_11268.pcePowerSubspace_mono`,
  `Papers.arxiv_2104_11268.finrank_pceSubspace_eq`,
  `Papers.arxiv_2104_11268.finrank_pcePowerSubspace_le`.
- `Papers.arxiv_2104_11268.IsPceBasis`, `Papers.arxiv_2104_11268.IsPcePolyBasis`,
  `Papers.arxiv_2104_11268.pceEval`, `Papers.arxiv_2104_11268.pceCoeff`,
  `Papers.arxiv_2104_11268.pceProj`, `Papers.arxiv_2104_11268.integral_pceEval`,
  `Papers.arxiv_2104_11268.integral_pceEval_sq`,
  `Papers.arxiv_2104_11268.integral_sub_mean_sq_pceEval`,
  `Papers.arxiv_2104_11268.variance_pceEval`.
- `Papers.arxiv_2104_11268.pceStructMatrix`, `Papers.arxiv_2104_11268.pceMulMatrix`,
  `Papers.arxiv_2104_11268.pceMulLin`, `Papers.arxiv_2104_11268.pcePseudoProd`,
  `Papers.arxiv_2104_11268.pceDivCoeff`, `Papers.arxiv_2104_11268.pcePseudoDiv`,
  `Papers.arxiv_2104_11268.isSymm_pceStructMatrix`,
  `Papers.arxiv_2104_11268.isSymm_pceMulMatrix`,
  `Papers.arxiv_2104_11268.pceMulMatrix_col`,
  `Papers.arxiv_2104_11268.pceMulMatrix_mulVec_comm`,
  `Papers.arxiv_2104_11268.pceCoeff_pceEval_mul`,
  `Papers.arxiv_2104_11268.pceMulMatrix_mulVec_pceDivCoeff`,
  `Papers.arxiv_2104_11268.dotProduct_pceMulMatrix_mulVec`,
  `Papers.arxiv_2104_11268.posDef_pceMulMatrix_of_quadrature`,
  `Papers.arxiv_2104_11268.posDef_pceMulMatrix_of_polyQuadrature`,
  `Papers.arxiv_2104_11268.zero_idx_pos_of_posDef_pceMulMatrix`,
  `Papers.arxiv_2104_11268.zero_idx_pos_of_polyQuadrature`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex` (Section 2.1.1, Section 3):
  - `\label{eq:PL}`: `pceSubspace`, `pcePowerSubspace`, `pcePowerSubspace_mono`,
    `finrank_pceSubspace_eq`, `finrank_pceSubspace_le`, `finrank_pcePowerSubspace_le`.
  - `\label{eq:orthocond}`, `\label{eq:expvar}`: `IsPceBasis`,
    `pceEval`, `pceCoeff`, `pceProj`, `integral_pceEval`, `integral_pceEval_sq`,
    `integral_sub_mean_sq_pceEval`, `variance_pceEval`.
  - `\label{eq:mult-assump}`, `\label{eq:pmatrixproperty}`:
    `pceStructMatrix`, `pceMulMatrix`, `pceMulMatrix_col`, `pceMulMatrix_mulVec_comm`,
    `pceCoeff_pceEval_mul`.
  - `\label{eq:prod-assump}`, `\label{eq:div-assump}`: `pceDivCoeff`, `pcePseudoDiv`,
    `pceMulMatrix_mulVec_pceDivCoeff`, `pcePseudoProd_pceDivCoeff`.
  - `\label{thm:h-positivity}` & corollary: `posDef_pceMulMatrix_of_polyQuadrature`,
    `zero_idx_pos_of_posDef_pceMulMatrix`, `zero_idx_pos_of_polyQuadrature`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2104_11268

noncomputable section MonomialSubspaces

/-- Monomial $\zeta^\nu = \prod_{j=1}^d \zeta_j^{\nu_j}$ in `MvPolynomial (Fin d) ℝ` indexed by
$\nu : \mathrm{Fin}\,d \to \mathbb{N}$. -/
def pceMonomial {d : ℕ} (ν : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1

/-- Unfolded definition of `pceMonomial`. -/
theorem pceMonomial_def {d : ℕ} (ν : Fin d → ℕ) :
    pceMonomial ν = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1 := rfl

@[simp, grind =]
theorem pceMonomial_zero (d : ℕ) : pceMonomial (0 : Fin d → ℕ) = 1 := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin d → ℕ) = 0 := Finsupp.ext fun _ ↦ rfl
  rw [pceMonomial_def, h0, MvPolynomial.monomial_zero', map_one]

@[simp, grind =]
theorem eval_pceMonomial {d : ℕ} (ν : Fin d → ℕ) (ζ : Fin d → ℝ) :
    MvPolynomial.eval ζ (pceMonomial ν) = ∏ j : Fin d, ζ j ^ ν j := by
  rw [pceMonomial_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

/-- Polynomial chaos subspace $P_\Lambda = \mathrm{span}\{\zeta^\nu \mid \nu \in \Lambda\}$
inside `MvPolynomial (Fin d) ℝ`. -/
def pceSubspace {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  Submodule.span ℝ (Set.range fun ν : Λ ↦ pceMonomial ν.1)

/-- Unfolded definition of `pceSubspace`. -/
theorem pceSubspace_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pceSubspace Λ = Submodule.span ℝ (Set.range fun ν : Λ ↦ pceMonomial ν.1) := rfl

/-- Membership of each basis monomial $\zeta^\nu$ for $\nu \in \Lambda$ in $P_\Lambda$. -/
theorem pceMonomial_mem_pceSubspace {d : ℕ} {Λ : Finset (Fin d → ℕ)} {ν : Fin d → ℕ}
    (hν : ν ∈ Λ) : pceMonomial ν ∈ pceSubspace Λ := by
  rw [pceSubspace_def]
  exact Submodule.subset_span ⟨⟨ν, hν⟩, rfl⟩

/-- When $0 \in \Lambda$, the constant polynomial $1$ belongs to $P_\Lambda$. -/
theorem one_mem_pceSubspace {d : ℕ} {Λ : Finset (Fin d → ℕ)} (h0 : (0 : Fin d → ℕ) ∈ Λ) :
    (1 : MvPolynomial (Fin d) ℝ) ∈ pceSubspace Λ := by
  simpa only [pceMonomial_zero] using pceMonomial_mem_pceSubspace h0

/-- Dimension bound $\dim P_\Lambda \le |\Lambda|$. -/
theorem finrank_pceSubspace_le {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    Module.finrank ℝ (pceSubspace Λ) ≤ Λ.card := by
  classical
  rw [pceSubspace_def]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

/-- Exact dimension $\dim P_\Lambda = |\Lambda|$ (`\eqref{eq:PL}`). -/
theorem finrank_pceSubspace_eq {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    Module.finrank ℝ (pceSubspace Λ) = Λ.card := by
  rw [pceSubspace_def]
  have hli : LinearIndependent ℝ (fun ν : Λ ↦ pceMonomial ν.1) := by
    classical
    rw [linearIndependent_iff']
    intro s g hsum ν hν
    have hcoeff :=
      congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm ν.1)) hsum
    simp only [map_sum, map_zero] at hcoeff
    have hsingle : ∑ μ ∈ s, MvPolynomial.coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm ν.1)
        (g μ • pceMonomial μ.1) = g ν := by
      rw [Finset.sum_eq_single ν]
      · simp [pceMonomial_def, MvPolynomial.coeffAddMonoidHom, MvPolynomial.coeff_monomial]
      · intro μ _ hμne
        have hne : Finsupp.equivFunOnFinite.symm μ.1 ≠ Finsupp.equivFunOnFinite.symm ν.1 := by
          intro heq
          exact hμne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq))
        simp [pceMonomial_def, MvPolynomial.coeffAddMonoidHom, MvPolynomial.coeff_monomial, hne]
      · intro hnot
        exact absurd hν hnot
    rw [hsingle] at hcoeff
    exact hcoeff
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- The $r$-fold power subspace
$P_\Lambda^r = \mathrm{span}\{\prod_{j=1}^r p_j \mid p_j \in P_\Lambda\}$ inside
`MvPolynomial (Fin d) ℝ`. -/
def pcePowerSubspace {d : ℕ} (Λ : Finset (Fin d → ℕ)) (r : ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  Submodule.span ℝ { p : MvPolynomial (Fin d) ℝ |
    ∃ q : Fin r → MvPolynomial (Fin d) ℝ, (∀ j, q j ∈ pceSubspace Λ) ∧ p = ∏ j, q j }

/-- Unfolded definition of `pcePowerSubspace`. -/
theorem pcePowerSubspace_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) (r : ℕ) :
    pcePowerSubspace Λ r =
      Submodule.span ℝ { p : MvPolynomial (Fin d) ℝ |
        ∃ q : Fin r → MvPolynomial (Fin d) ℝ, (∀ j, q j ∈ pceSubspace Λ) ∧ p = ∏ j, q j } := rfl

/-- Any $r$-fold product of elements of $P_\Lambda$ lies in $P_\Lambda^r$. -/
theorem prod_mem_pcePowerSubspace {d : ℕ} {Λ : Finset (Fin d → ℕ)} {r : ℕ}
    {q : Fin r → MvPolynomial (Fin d) ℝ} (hq : ∀ j, q j ∈ pceSubspace Λ) :
    (∏ j, q j) ∈ pcePowerSubspace Λ r := by
  rw [pcePowerSubspace_def]
  exact Submodule.subset_span ⟨q, hq, rfl⟩

/-- When $0 \in \Lambda$, the constant polynomial $1$ belongs to $P_\Lambda^r$. -/
theorem one_mem_pcePowerSubspace {d : ℕ} {Λ : Finset (Fin d → ℕ)} (h0 : (0 : Fin d → ℕ) ∈ Λ)
    (r : ℕ) : (1 : MvPolynomial (Fin d) ℝ) ∈ pcePowerSubspace Λ r := by
  simpa only [Finset.prod_const_one] using
    prod_mem_pcePowerSubspace (Λ := Λ) (r := r) (q := fun _ ↦ 1) fun _ ↦ one_mem_pceSubspace h0

/-- First-power identity $P_\Lambda^1 = P_\Lambda$. -/
theorem pcePowerSubspace_one_eq {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pcePowerSubspace Λ 1 = pceSubspace Λ := by
  refine le_antisymm ?_ ?_
  · rw [pcePowerSubspace_def, Submodule.span_le]
    rintro p ⟨q, hq, rfl⟩
    rw [Fin.prod_univ_one]
    exact hq 0
  · intro p hp
    simpa only [Fin.prod_univ_one] using
      prod_mem_pcePowerSubspace (Λ := Λ) (r := 1) (q := fun _ ↦ p) fun _ ↦ hp

/-- Nestedness $P_\Lambda^r \le P_\Lambda^s$ whenever $0 \in \Lambda$ and $r \le s$. -/
theorem pcePowerSubspace_mono {d : ℕ} {Λ : Finset (Fin d → ℕ)} (h0 : (0 : Fin d → ℕ) ∈ Λ)
    {r s : ℕ} (hrs : r ≤ s) :
    pcePowerSubspace Λ r ≤ pcePowerSubspace Λ s := by
  rw [pcePowerSubspace_def, Submodule.span_le]
  rintro p ⟨q, hq, rfl⟩
  let q' : Fin s → MvPolynomial (Fin d) ℝ := fun j ↦
    if hj : (j : ℕ) < r then q ⟨j, hj⟩ else 1
  have hq' : ∀ j, q' j ∈ pceSubspace Λ := fun j ↦ by
    dsimp only [q']
    split_ifs with hj
    · exact hq ⟨j, hj⟩
    · exact one_mem_pceSubspace h0
  have hprod : ∏ j : Fin r, q j = ∏ j : Fin s, q' j := by
    let e : Fin r ↪ Fin s := ⟨Fin.castLE hrs, Fin.castLE_injective hrs⟩
    have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin s)) := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · simp only [Finset.prod_map, e, Function.Embedding.coeFn_mk]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [q', Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
    · intro j _ hjmem
      have hge : r ≤ (j : ℕ) := by
        by_contra hlt
        exact hjmem (Finset.mem_map.mpr ⟨⟨j, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp only [q', not_lt.mpr hge, ↓reduceDIte]
  rw [hprod]
  exact prod_mem_pcePowerSubspace hq'

/-- Combinatoric dimension bound $\dim P_\Lambda^r \le \binom{|\Lambda| + r - 1}{r}$. -/
theorem finrank_pcePowerSubspace_le {d : ℕ} (Λ : Finset (Fin d → ℕ)) (r : ℕ) :
    Module.finrank ℝ (pcePowerSubspace Λ r) ≤ Nat.choose (Λ.card + r - 1) r := by
  classical
  let symProd : ∀ n : ℕ, Sym Λ n → MvPolynomial (Fin d) ℝ := fun _ s ↦
    (s.1.map fun ν ↦ pceMonomial ν.1).prod
  have hprod_span : ∀ (n : ℕ) (q : Fin n → MvPolynomial (Fin d) ℝ),
      (∀ j, q j ∈ pceSubspace Λ) →
      (∏ j : Fin n, q j) ∈ Submodule.span ℝ (Set.range (symProd n)) := by
    intro n
    induction n with
    | zero =>
      intro _ _
      rw [Fin.prod_univ_zero]
      exact Submodule.subset_span ⟨Sym.nil, by simp [symProd]⟩
    | succ n ih =>
      intro q hq
      rw [Fin.prod_univ_succ]
      have h0 : q 0 ∈ Submodule.span ℝ (Set.range fun ν : Λ ↦ pceMonomial ν.1) := by
        simpa only [pceSubspace_def] using hq 0
      have htail : (∏ j : Fin n, q j.succ) ∈ Submodule.span ℝ (Set.range (symProd n)) :=
        ih (fun j ↦ q j.succ) fun j ↦ hq j.succ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ h0
      · rintro _ ⟨ν, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ htail
        · rintro _ ⟨s, rfl⟩
          exact Submodule.subset_span ⟨ν ::ₛ s, by simp [symProd, Sym.coe_cons]⟩
        · simpa only [mul_zero] using Submodule.zero_mem _
        · intro x y _ _ hx hy
          simpa only [mul_add] using Submodule.add_mem _ hx hy
        · intro c x _ hx
          simpa only [mul_smul_comm] using Submodule.smul_mem _ c hx
      · simpa only [zero_mul] using Submodule.zero_mem _
      · intro x y _ _ hx hy
        simpa only [add_mul] using Submodule.add_mem _ hx hy
      · intro c x _ hx
        simpa only [smul_mul_assoc] using Submodule.smul_mem _ c hx
  have hspan : pcePowerSubspace Λ r ≤ Submodule.span ℝ (Set.range (symProd r)) := by
    rw [pcePowerSubspace_def, Submodule.span_le]
    rintro p ⟨q, hq, rfl⟩
    exact hprod_span r q hq
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range (symProd r))) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range (symProd r))
  calc Module.finrank ℝ (pcePowerSubspace Λ r)
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (symProd r))) :=
        Submodule.finrank_mono hspan
    _ ≤ (Set.range (symProd r)).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Sym Λ r) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
    _ = Nat.choose (Λ.card + r - 1) r := by
        rw [Sym.card_sym_eq_choose, Fintype.card_coe]

end MonomialSubspaces

noncomputable section OrthogonalPceBasis

/-- Finite $L^2_\rho(\Omega)$-orthonormal polynomial chaos basis $\{\phi_k\}_{k=0}^{K-1}$ with
$\phi_0 \equiv 1$ and finite triple product moments with respect to $\rho$. -/
class IsPceBasis {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) : Prop where
  pos_dim : 0 < K
  phi_zero : ∀ ξ, φ ⟨0, pos_dim⟩ ξ = 1
  measurable : ∀ k, Measurable (φ k)
  integrable_mul : ∀ k l, Integrable (fun ξ ↦ φ k ξ * φ l ξ) ρ
  integrable_triple : ∀ k l m, Integrable (fun ξ ↦ φ k ξ * (φ l ξ * φ m ξ)) ρ
  integral_mul : ∀ k l, ∫ ξ, φ k ξ * φ l ξ ∂ρ = if k = l then 1 else 0

/-- Canonical zero index $\langle 0, K > 0 \rangle$ associated to an `IsPceBasis`. -/
def zeroIdx {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) : Fin K :=
  ⟨0, hφ.pos_dim⟩

@[simp, grind =]
theorem val_zeroIdx {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) : (zeroIdx hφ : ℕ) = 0 := rfl

/-- Constant-mode evaluation $\phi_0(\xi) = 1$ at `zeroIdx hφ`. -/
theorem phi_zeroIdx {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (ξ : Ω) : φ (zeroIdx hφ) ξ = 1 :=
  hφ.phi_zero ξ

/-- Every measure admitting an `IsPceBasis` is a probability measure: orthogonality at $k = l = 0$
forces $\rho(\Omega) = 1$. -/
theorem IsPceBasis.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) : IsProbabilityMeasure ρ := by
  let k0 := zeroIdx hφ
  have hfun : (fun ξ ↦ φ k0 ξ * φ k0 ξ) = fun _ ↦ (1 : ℝ) :=
    funext fun ξ ↦ by simp [k0, phi_zeroIdx]
  have hint1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) ρ := hfun ▸ hφ.integrable_mul k0 k0
  have hint_eq : ∫ _ : Ω, (1 : ℝ) ∂ρ = 1 := by
    simpa only [hfun, ↓reduceIte] using hφ.integral_mul k0 k0
  have hfin : ρ Set.univ ≠ ⊤ := by
    intro htop
    rcases integrable_const_iff.mp hint1 with h0 | hlt
    · norm_num at h0
    · exact hlt.measure_univ_lt_top.ne htop
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def] at hint_eq
  refine ⟨?_⟩
  have hof : ENNReal.ofReal (ρ Set.univ).toReal = 1 := by
    rw [hint_eq, ENNReal.ofReal_one]
  rwa [ENNReal.ofReal_toReal hfin] at hof

/-- Each PCE basis function $\phi_k$ is integrable against $\rho$. -/
theorem IsPceBasis.integrable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (k : Fin K) : Integrable (φ k) ρ := by
  have hfun : (fun ξ ↦ φ k ξ * φ (zeroIdx hφ) ξ) = φ k :=
    funext fun ξ ↦ by simp [phi_zeroIdx]
  exact hfun ▸ hφ.integrable_mul k (zeroIdx hφ)

/-- Mean value of each PCE basis function $\phi_k$. -/
theorem IsPceBasis.integral {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (k : Fin K) :
    ∫ ξ, φ k ξ ∂ρ = if k = zeroIdx hφ then 1 else 0 := by
  have hfun : (fun ξ ↦ φ k ξ * φ (zeroIdx hφ) ξ) = φ k :=
    funext fun ξ ↦ by simp [phi_zeroIdx]
  simpa only [hfun] using hφ.integral_mul k (zeroIdx hφ)

/-- Evaluate a truncated $K$-term polynomial chaos vector $v : \mathrm{Fin}\,K \to \mathbb{R}$ at
$\xi \in \Omega$: $\sum_{k=0}^{K-1} v_k \phi_k(\xi)$. -/
def pceEval {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (v : Fin K → ℝ) (ξ : Ω) : ℝ :=
  ∑ k : Fin K, v k * φ k ξ

/-- Unfolded definition of `pceEval`. -/
theorem pceEval_def {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (v : Fin K → ℝ) (ξ : Ω) :
    pceEval φ v ξ = ∑ k : Fin K, v k * φ k ξ := rfl

@[simp, grind =]
theorem pceEval_zero {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (ξ : Ω) :
    pceEval φ 0 ξ = 0 := by
  simp [pceEval_def]

@[simp, grind =]
theorem pceEval_add {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (u v : Fin K → ℝ) (ξ : Ω) :
    pceEval φ (u + v) ξ = pceEval φ u ξ + pceEval φ v ξ := by
  simp only [pceEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem pceEval_smul {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (c : ℝ) (v : Fin K → ℝ)
    (ξ : Ω) : pceEval φ (c • v) ξ = c * pceEval φ v ξ := by
  simp only [pceEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp, grind =]
theorem pceEval_single_zero {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (c : ℝ) (ξ : Ω) :
    pceEval φ (Pi.single (zeroIdx hφ) c) ξ = c := by
  rw [pceEval_def, Finset.sum_eq_single (zeroIdx hφ)]
  · simp [phi_zeroIdx]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ (zeroIdx hφ)) hmem

/-- $k$-th PCE Fourier coefficient
$\widehat{z}_k = \int z(\xi)\,\phi_k(\xi)\,\mathrm{d}\rho(\xi)$. -/
def pceCoeff {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (z : Ω → ℝ) (k : Fin K) : ℝ :=
  ∫ ξ, z ξ * φ k ξ ∂ρ

/-- Unfolded definition of `pceCoeff`. -/
theorem pceCoeff_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (z : Ω → ℝ) (k : Fin K) :
    pceCoeff ρ φ z k = ∫ ξ, z ξ * φ k ξ ∂ρ := rfl

/-- $K$-term orthogonal projection operator
$\Pi_\Lambda[z](\xi) = \sum_{k=0}^{K-1} \widehat{z}_k \phi_k(\xi)$. -/
def pceProj {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (z : Ω → ℝ) (ξ : Ω) : ℝ :=
  pceEval φ (pceCoeff ρ φ z) ξ

/-- Unfolded definition of `pceProj`. -/
theorem pceProj_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (z : Ω → ℝ) (ξ : Ω) :
    pceProj ρ φ z ξ = pceEval φ (pceCoeff ρ φ z) ξ := rfl

private lemma pceEval_eq_fun_sum {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) (v : Fin K → ℝ) :
    pceEval φ v = fun ξ ↦ ∑ k : Fin K, v k * φ k ξ := rfl

private lemma pceEval_mul_eq_sum {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ)
    (u v : Fin K → ℝ) (ξ : Ω) :
    pceEval φ u ξ * pceEval φ v ξ =
      ∑ k : Fin K, ∑ l : Fin K, (u k * v l) * (φ k ξ * φ l ξ) := by
  rw [pceEval_def, pceEval_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma pceEval_triple_eq_sum {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ)
    (a b c : Fin K → ℝ) (ξ : Ω) :
    pceEval φ a ξ * (pceEval φ b ξ * pceEval φ c ξ) =
      ∑ k : Fin K, ∑ l : Fin K, ∑ m : Fin K,
        (a k * b l * c m) * (φ k ξ * (φ l ξ * φ m ξ)) := by
  rw [pceEval_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pceEval_mul_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Measurability of `pceEval φ v`. -/
theorem measurable_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    Measurable (pceEval φ v) := by
  rw [pceEval_eq_fun_sum]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hφ.measurable k).const_mul _

/-- Integrability of `pceEval φ v` with respect to $\rho$. -/
theorem integrable_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    Integrable (pceEval φ v) ρ := by
  rw [pceEval_eq_fun_sum]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hφ.integrable k).const_mul (v k)

/-- Integrability of products `pceEval φ u * pceEval φ v` with respect to $\rho$. -/
theorem integrable_pceEval_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (u v : Fin K → ℝ) :
    Integrable (fun ξ ↦ pceEval φ u ξ * pceEval φ v ξ) ρ := by
  simp_rw [pceEval_mul_eq_sum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (hφ.integrable_mul k l).const_mul _

/-- Integrability of triple products `pceEval φ a * pceEval φ b * pceEval φ c`. -/
theorem integrable_pceEval_triple {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a b c : Fin K → ℝ) :
    Integrable (fun ξ ↦ pceEval φ a ξ * (pceEval φ b ξ * pceEval φ c ξ)) ρ := by
  simp_rw [pceEval_triple_eq_sum]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hφ.integrable_triple k l m).const_mul _

/-- Expectation of a truncated PCE equals its zeroth coefficient $\widehat{z}_0$. -/
theorem integral_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    ∫ ξ, pceEval φ v ξ ∂ρ = v (zeroIdx hφ) := by
  simp only [pceEval_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hφ.integrable k).const_mul _]
  simp only [integral_const_mul, hφ.integral, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Inner product of two PCE expansions equals the Euclidean inner product of their coefficient
vectors. -/
theorem integral_pceEval_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (u v : Fin K → ℝ) :
    ∫ ξ, pceEval φ u ξ * pceEval φ v ξ ∂ρ = ∑ k : Fin K, u k * v k := by
  simp_rw [pceEval_mul_eq_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ (hφ.integrable_mul k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ (hφ.integrable_mul k l).const_mul _]
  simp only [integral_const_mul, hφ.integral_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Parseval identity:
$\|z_\Lambda\|_{L^2_\rho}^2 = \|\widehat{z}\|_2^2 = \sum_{k=0}^{K-1} \widehat{z}_k^2$. -/
theorem integral_pceEval_sq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    ∫ ξ, pceEval φ v ξ ^ 2 ∂ρ = ∑ k : Fin K, v k ^ 2 := by
  simpa only [sq] using integral_pceEval_mul hφ v v

/-- Variance identity `\eqref{eq:expvar}`:
$\mathrm{Var}[z_\Lambda] = \int (z_\Lambda(\xi) - \widehat{z}_0)^2\,\mathrm{d}\rho(\xi) =
\sum_{k \ne 0} \widehat{z}_k^2$. -/
theorem integral_sub_mean_sq_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    ∫ ξ, (pceEval φ v ξ - v (zeroIdx hφ)) ^ 2 ∂ρ =
      ∑ k ∈ Finset.univ.erase (zeroIdx hφ), v k ^ 2 := by
  let w : Fin K → ℝ := fun k ↦ if k = zeroIdx hφ then 0 else v k
  have hfun : (fun ξ ↦ (pceEval φ v ξ - v (zeroIdx hφ)) ^ 2) = fun ξ ↦ pceEval φ w ξ ^ 2 := by
    ext ξ
    have hw_eq : pceEval φ w ξ = pceEval φ v ξ - v (zeroIdx hφ) := by
      rw [pceEval_def, pceEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroIdx hφ)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroIdx hφ))]
      simp only [w, ↓reduceIte, zero_mul, zero_add]
      rw [phi_zeroIdx hφ, mul_one]
      have hsub : ∑ x ∈ Finset.univ.erase (zeroIdx hφ),
          (if x = zeroIdx hφ then (0 : ℝ) else v x) * φ x ξ =
          ∑ x ∈ Finset.univ.erase (zeroIdx hφ), v x * φ x ξ :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [(Finset.mem_erase.mp hx).1]
      rw [hsub]; ring
    rw [hw_eq]
  rw [hfun, integral_pceEval_sq hφ w, ← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroIdx hφ))]
  simp only [w, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]

/-- Variance identity `\eqref{eq:expvar}` in terms of `ProbabilityTheory.variance`:
$\mathrm{Var}[z_\Lambda] = \sum_{k \ne 0} \widehat{z}_k^2$. -/
theorem variance_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    ProbabilityTheory.variance (pceEval φ v) ρ =
      ∑ k ∈ Finset.univ.erase (zeroIdx hφ), v k ^ 2 := by
  have hprob : IsProbabilityMeasure ρ := hφ.isProbabilityMeasure
  rw [ProbabilityTheory.variance_eq_integral (measurable_pceEval hφ v).aemeasurable,
    show ∫ ω, pceEval φ v ω ∂ρ = v (zeroIdx hφ) from integral_pceEval hφ v,
    integral_sub_mean_sq_pceEval hφ v]

/-- Orthogonality recovery of expansion coefficients: `pceCoeff ρ φ (pceEval φ v) = v`. -/
@[simp, grind =]
theorem pceCoeff_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    pceCoeff ρ φ (pceEval φ v) = v := by
  ext k
  rw [pceCoeff_def]
  have hsingle : (fun ξ ↦ pceEval φ v ξ * φ k ξ) =
      fun ξ ↦ pceEval φ v ξ * pceEval φ (Pi.single k 1) ξ := funext fun ξ ↦ by
    congr 1
    rw [pceEval_def, Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hsingle, integral_pceEval_mul hφ, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Idempotence of the PCE projection on $P_\Lambda$: `pceProj ρ φ (pceEval φ v) = pceEval φ v`. -/
@[simp, grind =]
theorem pceProj_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    pceProj ρ φ (pceEval φ v) = pceEval φ v := by
  funext ξ
  rw [pceProj_def, pceCoeff_pceEval hφ v]

end OrthogonalPceBasis

noncomputable section PseudoSpectralMatrices

/-- Structure-constant matrix $\mathcal{M}_k \in \mathbb{R}^{K \times K}$ with entries
$(\mathcal{M}_k)_{\ell m} = \langle \phi_k, \phi_\ell \phi_m \rangle_\rho$. -/
def pceStructMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (k : Fin K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun l m ↦ ∫ ξ, φ k ξ * (φ l ξ * φ m ξ) ∂ρ

/-- Unfolded definition of `pceStructMatrix`. -/
theorem pceStructMatrix_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (k : Fin K) :
    pceStructMatrix ρ φ k = Matrix.of fun l m ↦ ∫ ξ, φ k ξ * (φ l ξ * φ m ξ) ∂ρ := rfl

@[simp, grind =]
theorem pceStructMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (k l m : Fin K) :
    pceStructMatrix ρ φ k l m = ∫ ξ, φ k ξ * (φ l ξ * φ m ξ) ∂ρ := rfl

/-- Total symmetry of the triple-product structure tensor $(\mathcal{M}_k)_{\ell m}$. -/
theorem pceStructMatrix_comm_triple {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (k l m : Fin K) :
    pceStructMatrix ρ φ k l m = pceStructMatrix ρ φ m l k := by
  simp only [pceStructMatrix_apply]
  congr 1; ext ξ; ring

/-- Each structure-constant matrix $\mathcal{M}_k$ is symmetric. -/
theorem isSymm_pceStructMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (k : Fin K) : (pceStructMatrix ρ φ k).IsSymm := by
  ext l m
  simp only [Matrix.transpose_apply, pceStructMatrix_apply]
  congr 1; ext ξ; ring

/-- Structure-constant matrix at the constant basis index $k = 0$ equals the identity matrix. -/
@[simp, grind =]
theorem pceStructMatrix_zeroIdx {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) :
    pceStructMatrix ρ φ (zeroIdx hφ) = 1 := by
  ext l m
  simp only [pceStructMatrix_apply, phi_zeroIdx hφ, one_mul, hφ.integral_mul, Matrix.one_apply]

/-- Pseudo-spectral multiplication operator
$\mathcal{P}(\widehat{z}) = \sum_{k=0}^{K-1} \widehat{z}_k \mathcal{M}_k$. -/
def pceMulMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  ∑ k : Fin K, a k • pceStructMatrix ρ φ k

/-- Unfolded definition of `pceMulMatrix`. -/
theorem pceMulMatrix_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a : Fin K → ℝ) :
    pceMulMatrix ρ φ a = ∑ k : Fin K, a k • pceStructMatrix ρ φ k := rfl

/-- Bundled linear map $a \mapsto \mathcal{P}(a)$ into `Matrix (Fin K) (Fin K) ℝ`. -/
def pceMulLin {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) : (Fin K → ℝ) →ₗ[ℝ] Matrix (Fin K) (Fin K) ℝ where
  toFun := pceMulMatrix ρ φ
  map_add' a b := by
    simp only [pceMulMatrix_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [pceMulMatrix_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Evaluation identity `(pceMulLin ρ φ) a = pceMulMatrix ρ φ a`. -/
theorem pceMulLin_apply {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a : Fin K → ℝ) : pceMulLin ρ φ a = pceMulMatrix ρ φ a := rfl

@[simp, grind =]
theorem pceMulMatrix_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) : pceMulMatrix ρ φ 0 = 0 :=
  (pceMulLin ρ φ).map_zero

@[simp, grind =]
theorem pceMulMatrix_add {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) :
    pceMulMatrix ρ φ (a + b) = pceMulMatrix ρ φ a + pceMulMatrix ρ φ b :=
  (pceMulLin ρ φ).map_add a b

@[simp, grind =]
theorem pceMulMatrix_sub {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) :
    pceMulMatrix ρ φ (a - b) = pceMulMatrix ρ φ a - pceMulMatrix ρ φ b :=
  (pceMulLin ρ φ).map_sub a b

@[simp, grind =]
theorem pceMulMatrix_smul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (c : ℝ) (a : Fin K → ℝ) :
    pceMulMatrix ρ φ (c • a) = c • pceMulMatrix ρ φ a :=
  (pceMulLin ρ φ).map_smul c a

/-- For any vector $a \in \mathbb{R}^K$, $\mathcal{P}(a)$ is a symmetric matrix. -/
theorem isSymm_pceMulMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a : Fin K → ℝ) : (pceMulMatrix ρ φ a).IsSymm := by
  ext l m
  simp only [pceMulMatrix_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact congrArg (fun N : Matrix (Fin K) (Fin K) ℝ ↦ N l m) (isSymm_pceStructMatrix ρ φ k).eq

/-- $\mathcal{P}(\mathrm{single}\,0\,1) = I$ for any PCE basis with $\phi_0 \equiv 1$. -/
@[simp, grind =]
theorem pceMulMatrix_single_zero {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (c : ℝ) :
    pceMulMatrix ρ φ (Pi.single (zeroIdx hφ) c) = c • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  rw [pceMulMatrix_def, Finset.sum_eq_single (zeroIdx hφ)]
  · simp [pceStructMatrix_zeroIdx hφ]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ (zeroIdx hφ)) hmem

/-- Integral entry formula
$(\mathcal{P}(a))_{\ell m} = \int z_a(\xi)\phi_\ell(\xi)\phi_m(\xi)\,\mathrm{d}\rho(\xi)$. -/
theorem pceMulMatrix_apply_eq_integral {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a : Fin K → ℝ) (l m : Fin K) :
    pceMulMatrix ρ φ a l m = ∫ ξ, pceEval φ a ξ * (φ l ξ * φ m ξ) ∂ρ := by
  simp only [pceMulMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pceStructMatrix_apply]
  have hfun : (fun ξ ↦ pceEval φ a ξ * (φ l ξ * φ m ξ)) =
      fun ξ ↦ ∑ k : Fin K, a k * (φ k ξ * (φ l ξ * φ m ξ)) := by
    ext ξ; simp only [pceEval_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, integral_finsetSum Finset.univ fun k _ ↦ (hφ.integrable_triple k l m).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]

/-- Column property `\eqref{eq:pmatrixproperty}` (1): column $m$ of $\mathcal{P}(\widehat{a})$ is
$\mathcal{M}_m \widehat{a}$. -/
theorem pceMulMatrix_col {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a : Fin K → ℝ) (m : Fin K) :
    (fun l ↦ pceMulMatrix ρ φ a l m) = pceStructMatrix ρ φ m *ᵥ a := by
  ext l
  simp only [pceMulMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pceStructMatrix_comm_triple]; ring

/-- Symmetry of the bilinear product `\eqref{eq:pmatrixproperty}` (2):
$\mathcal{P}(\widehat{a}) \widehat{b} = \mathcal{P}(\widehat{b}) \widehat{a}$. -/
theorem pceMulMatrix_mulVec_comm {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) :
    pceMulMatrix ρ φ a *ᵥ b = pceMulMatrix ρ φ b *ᵥ a := by
  ext l
  simp only [Matrix.mulVec, dotProduct, pceMulMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pceStructMatrix_comm_triple]
  ring

/-- Coefficient vector of the pseudo-spectral product $\Pi_\Lambda[a, b]$:
$\widehat{\Pi_\Lambda[a, b]} = \mathcal{P}(\widehat{a}) \widehat{b}$. -/
def pcePseudoProd {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) : Fin K → ℝ :=
  pceMulMatrix ρ φ a *ᵥ b

/-- Unfolded definition of `pcePseudoProd`. -/
theorem pcePseudoProd_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) :
    pcePseudoProd ρ φ a b = pceMulMatrix ρ φ a *ᵥ b := rfl

/-- Projection formula `\eqref{eq:pmatrixproperty}` (3): the PCE coefficient vector of
$z_a(\xi) z_b(\xi)$ is $\mathcal{P}(\widehat{a}) \widehat{b}$. -/
theorem pceCoeff_pceEval_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a b : Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ a ξ * pceEval φ b ξ) = pceMulMatrix ρ φ a *ᵥ b := by
  ext l
  rw [pceCoeff_def]
  have hfun : (fun ξ ↦ pceEval φ a ξ * pceEval φ b ξ * φ l ξ) =
      fun ξ ↦ ∑ k : Fin K, ∑ m : Fin K, (a k * b m) * (φ k ξ * (φ l ξ * φ m ξ)) := by
    ext ξ; rw [pceEval_mul_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfun, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ (hφ.integrable_triple k l m).const_mul _]
  simp only [Matrix.mulVec, dotProduct, pceMulMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, pceStructMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hφ.integrable_triple k l m).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]; ring

/-- Quadratic-form integral identity:
$x^{\mathsf{T}} \mathcal{P}(h) x =
\int h_\Lambda(\xi) \, x_\Lambda(\xi)^2 \, \mathrm{d}\rho(\xi)$. -/
theorem dotProduct_pceMulMatrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (h x : Fin K → ℝ) :
    dotProduct x (pceMulMatrix ρ φ h *ᵥ x) =
      ∫ ξ, pceEval φ h ξ * pceEval φ x ξ ^ 2 ∂ρ := by
  rw [← pceCoeff_pceEval_mul hφ h x, dotProduct]
  have hint : ∀ l : Fin K,
      Integrable (fun ξ ↦ pceEval φ h ξ * pceEval φ x ξ * (x l * φ l ξ)) ρ := fun l ↦ by
    have hfun : (fun ξ ↦ pceEval φ h ξ * pceEval φ x ξ * (x l * φ l ξ)) =
        fun ξ ↦ ∑ k : Fin K, ∑ m : Fin K,
          (h k * x m * x l) * (φ k ξ * (φ m ξ * φ l ξ)) := by
      ext ξ; rw [pceEval_mul_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfun]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ (hφ.integrable_triple k m l).const_mul _
  have hterm : ∀ l : Fin K,
      x l * pceCoeff ρ φ (fun ξ ↦ pceEval φ h ξ * pceEval φ x ξ) l =
        ∫ ξ, pceEval φ h ξ * pceEval φ x ξ * (x l * φ l ξ) ∂ρ := fun l ↦ by
    rw [pceCoeff_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun l _ ↦ hint l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp_rw [← Finset.mul_sum, ← pceEval_def, sq, mul_assoc]

/-- Coefficient vector $\widehat{b / a} = \mathcal{P}(\widehat{a})^{-1}\widehat{b}$ of the
pseudo-spectral ratio `\eqref{eq:div-assump}`. -/
def pceDivCoeff {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) : Fin K → ℝ :=
  (pceMulMatrix ρ φ a)⁻¹ *ᵥ b

/-- Unfolded definition of `pceDivCoeff`. -/
theorem pceDivCoeff_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) :
    pceDivCoeff ρ φ a b = (pceMulMatrix ρ φ a)⁻¹ *ᵥ b := rfl

/-- Pseudo-spectral ratio operator $\Pi_\Lambda^\dagger[b / a](\xi) =
\sum_{k=0}^{K-1} (\mathcal{P}(\widehat{a})^{-1}\widehat{b})_k \phi_k(\xi)$. -/
def pcePseudoDiv {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) (ξ : Ω) : ℝ :=
  pceEval φ (pceDivCoeff ρ φ a b) ξ

/-- Unfolded definition of `pcePseudoDiv`. -/
theorem pcePseudoDiv_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (a b : Fin K → ℝ) (ξ : Ω) :
    pcePseudoDiv ρ φ a b ξ = pceEval φ (pceDivCoeff ρ φ a b) ξ := rfl

/-- Defining linear system `\eqref{eq:div-assump}` for the pseudo-spectral ratio:
$\mathcal{P}(\widehat{a}) \widehat{b / a} = \widehat{b}$ whenever $\mathcal{P}(\widehat{a})$
is invertible. -/
theorem pceMulMatrix_mulVec_pceDivCoeff {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    {φ : Fin K → Ω → ℝ} {a : Fin K → ℝ} (ha : IsUnit (pceMulMatrix ρ φ a).det) (b : Fin K → ℝ) :
    pceMulMatrix ρ φ a *ᵥ pceDivCoeff ρ φ a b = b := by
  rw [pceDivCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ha, Matrix.one_mulVec]

/-- Uniqueness equivalence for the pseudo-spectral ratio equation `\eqref{eq:div-assump}`:
$\mathcal{P}(\widehat{a}) c = \widehat{b} \iff c = \widehat{b / a}$. -/
theorem pceMulMatrix_mulVec_eq_iff_eq_pceDivCoeff {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} {φ : Fin K → Ω → ℝ} {a : Fin K → ℝ} (ha : IsUnit (pceMulMatrix ρ φ a).det)
    (b c : Fin K → ℝ) :
    pceMulMatrix ρ φ a *ᵥ c = b ↔ c = pceDivCoeff ρ φ a b := by
  constructor
  · intro hc
    calc c = (pceMulMatrix ρ φ a)⁻¹ *ᵥ (pceMulMatrix ρ φ a *ᵥ c) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec]
      _ = pceDivCoeff ρ φ a b := by rw [hc, pceDivCoeff_def]
  · intro hc
    rw [hc, pceMulMatrix_mulVec_pceDivCoeff ρ ha b]

/-- Functional projection identity `\eqref{eq:div-assump}`:
$\Pi_\Lambda[\Pi_\Lambda[a]\,\Pi_\Lambda^\dagger[b / a]] = \Pi_\Lambda[b]$ whenever
$\mathcal{P}(\widehat{a})$ is invertible. -/
theorem pcePseudoProd_pceDivCoeff {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) {a : Fin K → ℝ}
    (ha : IsUnit (pceMulMatrix ρ φ a).det) (b : Fin K → ℝ) :
    pceCoeff ρ φ (fun ξ ↦ pceEval φ a ξ * pcePseudoDiv ρ φ a b ξ) = b := by
  have hfun : (fun ξ ↦ pceEval φ a ξ * pcePseudoDiv ρ φ a b ξ) =
      fun ξ ↦ pceEval φ a ξ * pceEval φ (pceDivCoeff ρ φ a b) ξ := rfl
  rw [hfun, pceCoeff_pceEval_mul hφ, pceMulMatrix_mulVec_pceDivCoeff ρ ha b]

end PseudoSpectralMatrices

noncomputable section QuadraturePositivity

/-- Polynomial PCE basis over $\mathbb{R}^d$: a tuple of polynomials $\psi_k \in P_\Lambda$ whose
evaluations form an `IsPceBasis` with respect to $\rho$, with $0 \in \Lambda$. -/
class IsPcePolyBasis {d : ℕ} (ρ : Measure (Fin d → ℝ)) (Λ : Finset (Fin d → ℕ)) {K : ℕ}
    (ψ : Fin K → MvPolynomial (Fin d) ℝ) : Prop where
  zero_mem : (0 : Fin d → ℕ) ∈ Λ
  mem_subspace : ∀ k, ψ k ∈ pceSubspace Λ
  eval_isPceBasis : IsPceBasis ρ (fun k ξ ↦ (ψ k).eval ξ)

/-- Sufficient positivity criterion on an arbitrary measure space: if a positive quadrature rule
exact on quadratic and cubic products satisfies $h_\Lambda(\xi_m) > 0$ for all $m$, then
$\mathcal{P}(\widehat{h})$ is strictly positive definite. -/
theorem posDef_pceMulMatrix_of_quadrature {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K M : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (h : Fin K → ℝ)
    (ξ : Fin M → Ω) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexactSq : ∀ x : Fin K → ℝ,
      ∫ ω, pceEval φ x ω ^ 2 ∂ρ = ∑ m : Fin M, pceEval φ x (ξ m) ^ 2 * τ m)
    (hexactCubic : ∀ x : Fin K → ℝ,
      ∫ ω, pceEval φ h ω * pceEval φ x ω ^ 2 ∂ρ =
        ∑ m : Fin M, (pceEval φ h (ξ m) * pceEval φ x (ξ m) ^ 2) * τ m)
    (hhpos : ∀ m, 0 < pceEval φ h (ξ m)) :
    (pceMulMatrix ρ φ h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_pceMulMatrix ρ φ h : _) ?_
  intro x hx
  rw [star_trivial, dotProduct_pceMulMatrix_mulVec hφ h x, hexactCubic x]
  have hnorm_pos : 0 < ∑ m : Fin M, pceEval φ x (ξ m) ^ 2 * τ m := by
    rw [← hexactSq x, integral_pceEval_sq hφ x]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (x k))
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hm0 : ∃ m₀ : Fin M, 0 < pceEval φ x (ξ m₀) ^ 2 * τ m₀ := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ m : Fin M, pceEval φ x (ξ m) ^ 2 * τ m ≤ 0 :=
      Finset.sum_nonpos fun m _ ↦ hle m
    linarith
  obtain ⟨m₀, hm₀⟩ := hm0
  have hx0_pos : 0 < pceEval φ x (ξ m₀) ^ 2 := pos_of_mul_pos_left hm₀ (hτ m₀).le
  exact Finset.sum_pos'
    (fun m _ ↦ mul_nonneg (mul_nonneg (hhpos m).le (sq_nonneg _)) (hτ m).le)
    ⟨m₀, Finset.mem_univ m₀, mul_pos (mul_pos (hhpos m₀) hx0_pos) (hτ m₀)⟩

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ under any $M$-point positive quadrature rule
exact on the cubic polynomial space $P_\Lambda^3$ (`\eqref{eq:P3-exactness}`) at which
$h_\Lambda(\xi_m) > 0$. -/
theorem posDef_pceMulMatrix_of_polyQuadrature {d K M : ℕ} {ρ : Measure (Fin d → ℝ)}
    {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) (h : Fin K → ℝ)
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3,
      ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) h (ξ m)) :
    (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) h).PosDef := by
  have hP1 : ∀ v : Fin K → ℝ, (∑ k : Fin K, MvPolynomial.C (v k) * ψ k) ∈ pceSubspace Λ :=
    fun v ↦ Submodule.sum_mem _ fun k _ ↦ by
      simpa only [MvPolynomial.smul_eq_C_mul] using Submodule.smul_mem _ (v k) (hψ.mem_subspace k)
  refine posDef_pceMulMatrix_of_quadrature hψ.eval_isPceBasis h ξ τ hτ ?_ ?_ hhpos
  · intro x
    let px : MvPolynomial (Fin d) ℝ := ∑ k : Fin K, MvPolynomial.C (x k) * ψ k
    let p : MvPolynomial (Fin d) ℝ := 1 * px * px
    have hp_mem : p ∈ pcePowerSubspace Λ 3 := by
      let q : Fin 3 → MvPolynomial (Fin d) ℝ := ![1, px, px]
      have hq : ∀ j, q j ∈ pceSubspace Λ := fun j ↦ by
        fin_cases j
        · exact one_mem_pceSubspace hψ.zero_mem
        · exact hP1 x
        · exact hP1 x
      have hp_eq : p = ∏ j : Fin 3, q j := by
        simp [p, q, Fin.prod_univ_three, mul_assoc]
      rw [hp_eq]
      exact prod_mem_pcePowerSubspace hq
    have hev : ∀ ζ, p.eval ζ = pceEval (fun k ω ↦ (ψ k).eval ω) x ζ ^ 2 := fun ζ ↦ by
      simp [p, px, MvPolynomial.eval_mul, MvPolynomial.eval_C, pceEval_def, sq]
    simpa only [hev] using hexact p hp_mem
  · intro x
    let ph : MvPolynomial (Fin d) ℝ := ∑ k : Fin K, MvPolynomial.C (h k) * ψ k
    let px : MvPolynomial (Fin d) ℝ := ∑ k : Fin K, MvPolynomial.C (x k) * ψ k
    let p : MvPolynomial (Fin d) ℝ := ph * px * px
    have hp_mem : p ∈ pcePowerSubspace Λ 3 := by
      let q : Fin 3 → MvPolynomial (Fin d) ℝ := ![ph, px, px]
      have hq : ∀ j, q j ∈ pceSubspace Λ := fun j ↦ by
        fin_cases j
        · exact hP1 h
        · exact hP1 x
        · exact hP1 x
      have hp_eq : p = ∏ j : Fin 3, q j := by
        simp [p, q, Fin.prod_univ_three, mul_assoc]
      rw [hp_eq]
      exact prod_mem_pcePowerSubspace hq
    have hev : ∀ ζ, p.eval ζ = pceEval (fun k ω ↦ (ψ k).eval ω) h ζ *
        pceEval (fun k ω ↦ (ψ k).eval ω) x ζ ^ 2 := fun ζ ↦ by
      simp [p, ph, px, MvPolynomial.eval_mul, MvPolynomial.eval_C, pceEval_def, sq, mul_assoc]
    simpa only [hev] using hexact p hp_mem

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ implies strict positivity of the mean
water height $\widehat{h}_0 > 0$. -/
theorem zero_idx_pos_of_posDef_pceMulMatrix {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) {h : Fin K → ℝ}
    (hh : (pceMulMatrix ρ φ h).PosDef) :
    0 < h (zeroIdx hφ) := by
  let e0 : Fin K → ℝ := Pi.single (zeroIdx hφ) 1
  have he0 : e0 ≠ 0 := by
    intro h0
    have := congr_fun h0 (zeroIdx hφ)
    simp [e0] at this
  have hpos : 0 < dotProduct e0 (pceMulMatrix ρ φ h *ᵥ e0) := by
    simpa only [star_trivial] using hh.dotProduct_mulVec_pos he0
  have hid : dotProduct e0 (pceMulMatrix ρ φ h *ᵥ e0) = h (zeroIdx hφ) := by
    rw [dotProduct_pceMulMatrix_mulVec hφ h e0]
    simp [e0, pceEval_single_zero hφ, integral_pceEval hφ h]
  linarith

/-- If a $P_\Lambda^3$-exact positive quadrature rule sees strictly positive nodal heights, then
the mean water height $\widehat{h}_0$ is strictly positive. -/
theorem zero_idx_pos_of_polyQuadrature {d K M : ℕ} {ρ : Measure (Fin d → ℝ)}
    {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {h : Fin K → ℝ}
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3,
      ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    (hhpos : ∀ m, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) h (ξ m)) :
    0 < h (zeroIdx hψ.eval_isPceBasis) :=
  zero_idx_pos_of_posDef_pceMulMatrix hψ.eval_isPceBasis
    (posDef_pceMulMatrix_of_polyQuadrature hψ h ξ τ hτ hexact hhpos)

end QuadraturePositivity

noncomputable section PseudoSpectralProjections

/-- Functional pseudo-spectral product identity `\eqref{eq:mult-assump}` and
`\eqref{eq:pmatrixproperty}`: $\Pi_\Lambda[\Pi_\Lambda[a]\,\Pi_\Lambda[b]] =
\sum_k (\mathcal{P}(\widehat{a})\widehat{b})_k \phi_k$. -/
theorem pceProj_pceEval_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (a b : Fin K → ℝ) (ξ : Ω) :
    pceProj ρ φ (fun ω ↦ pceEval φ a ω * pceEval φ b ω) ξ =
      pceEval φ (pcePseudoProd ρ φ a b) ξ := by
  rw [pceProj_def, pceCoeff_pceEval_mul hφ a b, pcePseudoProd_def]

end PseudoSpectralProjections

end Papers.arxiv_2104_11268
